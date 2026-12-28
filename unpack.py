#!/usr/bin/env python3
"""Unpack the data of the certificates and compare all files of the Lean code with the manifests.

    python3 unpack.py              unpack the archives of all cases, then check all files
    python3 unpack.py 16           only the case of 16 lines and the common library
    python3 unpack.py --check      only check the files; also with a list of cases
    python3 unpack.py --clean      remove the unpacked files again; also with a list of cases

The data modules of the case of n lines are stored in the archives n-Lines/Certificates/*.tar.xz. Lean needs them
as .lean files in n-Lines/LeanCode/L<n>, and this program writes these files, together with the .bin files that some
of the modules read. A few modules about 14 and 15 lines are used by more than one case; their data are in
LeanCode/Certificates. The names in an archive are the paths from the folder n-Lines, or from the folder LeanCode.
The file n-Lines/Certificates/MANIFEST.sha256 holds the SHA-256 of every module and of every .bin file of the case in
its unpacked form, and LeanCode/MANIFEST.sha256 holds those of the common library, both in the format of sha256sum.
The program needs Python 3 and its standard library only.
"""
import argparse
import glob
import hashlib
import os
import re
import sys
import tarfile
from concurrent.futures import ProcessPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))


def places(part):
    """The folder of a part (a number of lines, or 0 for the common library), its manifest, and its archives."""
    folder = os.path.join(ROOT, "%d-Lines" % part if part else "LeanCode")
    data = os.path.join(folder, "Certificates")
    return folder, os.path.join(data if part else folder, "MANIFEST.sha256"), sorted(glob.glob(os.path.join(data, "*.tar.xz")))


def manifest(path):
    entries = {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            digest, name = line.rstrip("\n").split("  ", 1)
            entries[name] = digest
    return entries


def digest_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def restore(job):
    """Write one file of an archive in its original form, if it has the digest of the manifest."""
    path, name, digest, data, rows = job
    if rows:
        from unpack_rows import decode
        data = decode(data)
    if hashlib.sha256(data).hexdigest() != digest:
        return "%s differs from the manifest" % name
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path + ".part", "wb") as f:
        f.write(data)
    os.replace(path + ".part", path)
    return None


def members(part, clean, errors, count):
    """The files of the archives of a part that are not there yet; with `clean` the files are removed."""
    folder, listed, archives = places(part)
    entries = manifest(listed)
    for archive in archives:
        with tarfile.open(archive, "r:xz") as tar:
            for member in tar:
                rows = member.name.endswith(".rows")
                name = member.name[:-5] if rows else member.name
                if name not in entries or not member.isfile():
                    errors.append("%s: %s is not in the manifest" % (archive, member.name))
                    continue
                path = os.path.join(folder, *name.split("/"))
                if clean:
                    if os.path.exists(path):
                        os.remove(path)
                        count[0] += 1
                elif not (os.path.exists(path) and digest_of(path) == entries[name]):
                    count[0] += 1
                    yield path, name, entries[name], tar.extractfile(member).read(), rows


def check(job):
    path, digest = job
    if not os.path.exists(path):
        return "missing: " + os.path.relpath(path, ROOT)
    if digest_of(path) != digest:
        return "differs from the manifest: " + os.path.relpath(path, ROOT)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("cases", nargs="*", type=int, metavar="N", help="numbers of lines (default: all cases)")
    parser.add_argument("--check", action="store_true", help="only compare the files with the manifests")
    parser.add_argument("--clean", action="store_true", help="remove the unpacked files")
    parser.add_argument("--jobs", type=int, default=os.cpu_count(), help="number of processes")
    args = parser.parse_args()
    there = sorted(int(re.search(r"(\d+)-Lines$", p).group(1)) for p in glob.glob(os.path.join(ROOT, "*-Lines")))
    if [n for n in args.cases if n not in there]:
        sys.exit("This repository has the cases %s." % ", ".join(map(str, there)))
    cases = sorted(set(args.cases or there))
    print("Cases: %s." % ", ".join(map(str, cases)))
    parts = cases if args.clean and args.cases else [0] + cases
    errors, count = [], [0]
    with ProcessPoolExecutor(args.jobs) as pool:
        if not args.check:
            for part in parts:
                waiting = []
                for job in members(part, args.clean, errors, count):
                    waiting.append(pool.submit(restore, job))
                    if len(waiting) >= 8 * args.jobs:  # do not read ahead without a limit
                        errors += [e for e in [waiting.pop(0).result()] if e]
                errors += [e for e in [w.result() for w in waiting] if e]
            print("%d files %s." % (count[0], "removed" if args.clean else "written"))
        if not args.clean:
            jobs = [(os.path.join(places(part)[0], *name.split("/")), digest) for part in parts for name, digest in manifest(places(part)[1]).items()]
            errors += [e for e in pool.map(check, jobs, chunksize=16) if e]
            if not errors:
                print("All %d files agree with the manifests." % len(jobs))
    for e in errors[:20]:
        print(e, file=sys.stderr)
    if errors:
        sys.exit("%d errors." % len(errors))


if __name__ == "__main__":
    main()

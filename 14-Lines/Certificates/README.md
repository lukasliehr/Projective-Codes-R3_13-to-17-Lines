# Certificates

The computational part of the proof for 14 lines: exact data on which the Lean kernel evaluates the
checkers of [LeanCode](../../LeanCode). This folder holds the data, 955 Lean modules in 8 compressed
archives. The tables of angles and the certificates for 15 lines, which the proof for 13 lines uses,
too, are in the archive [L14](../../LeanCode/Certificates/L14.tar.xz) of the common library.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle on the finest grid (files `T…`), and the same numbers in the packed forms that the certificates use (files `LB…`, `BT…`, `CTab…`) (Section 3) | 18 | 0.69 | `L14.tabsF_good` |
| [DegreeLists](DegreeLists.tar.xz) | Inequalities for the numbers of lines with three, four, …, nine neighbours (`Cut…`), and 28 lists that do not occur by the prices of the neighbourhoods (`Empty…`) (Sections 5 and 6) | 16 | 0.18 | `L14.Cl.cut` |
| [SmallMaps](SmallMaps.tar.xz) | The small maps that do not occur in the triangulations with one of 50 lists, with one inequality for each of them (Section 8) | 31 | 0.33 | `L14.NgA05.tab1` |
| [Triangulations](Triangulations.tar.xz) | The stored searches: the common search for 60 lists (`SrF…`) and the searches for the others (`SrA…`), and the triangulations that the searches leave (`GenL`) (Sections 7 and 8) | 598 | 19.6 | `L14.SrF01.c1`, `L14.SrA05.c1` |
| [Exclusion](Exclusion.tar.xz) | The certificates for the 2,516 triangulations that do not belong to the best configuration: 2,420 with one inequality each (`CLeft…`, `CHard…`), 96 with a division into parts (`CHard…`, `CTree…`) (Section 9) | 25 | 11.2 | `L14.COut.out` |
| [BestTriangulation](BestTriangulation.tar.xz) | The division for the triangulation of the best configuration: 95,300 inequalities (`CBest_…`, `CBestLate_…`, `CBestTail_…`), and the theorems that put the parts together (`…Join`) (Section 9) | 134 | 24.8 | `L14.CBestCover.cover` |
| [Region](Region.tar.xz) | The three regions around the best configuration: weights of the angle sums (`RegData…`) and their evaluation (`RegK…`), and the 288 regions without a configuration (`CellE…`, `CellO…`) (Section 11) | 132 | 5.6 | `L14.IsX.regionA`, `L14.CBestRegions.fin` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificate: weights of the angle sums in the neighbourhood of the best configuration (`LocData`) (Section 10) | 1 | 0.003 | `L14.IsX.local_unique` |

The third column gives the number of modules, the fourth the size of the archive in MB. The modules
have 103.1 MB in unpacked form. The theorems are in the modules of the archives or in the modules of
[LeanCode](../LeanCode) that import them. The sections are those of
[AnalyticArguments](../AnalyticArguments).

A search is numbered by its group. For the group 05 of the searches for single lists, `SrA05D`
contains the states where units of the search start, `SrA05U1`, … the steps of these units, and
`SrA05` puts them together. The small maps of this group are excluded in `NgA05_0`, … and `NgA05`.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an
alphabet of 64 characters (`gen_data "…"`, `pair_certs … "…"`, `sym_parts … "…"`). It also contains
definitions that arrange them, and theorems of the form `check data = true := by decide +kernel`,
which the Lean kernel proves by evaluating a checker on the data. These modules were written by
programs. The programs are not part of this repository, and nothing in the verification depends on
them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/L14](../LeanCode/L14). From the root of the
repository:

```sh
python3 unpack.py 14
```

This writes the modules and then compares every Lean module of the case and of the common libraries with the
manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the SHA-256 of the 988 modules of the library `L14`,
of an archived module in its unpacked form. `python3 unpack.py 14 --check` only compares the modules, and
`python3 unpack.py 14 --clean` removes the unpacked modules again.

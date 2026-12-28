# Certificates

The computational part of the proof for 17 lines: exact data on which the Lean kernel evaluates the
checkers of [LeanCode](../../LeanCode). This folder holds the data, 5310 Lean modules and 1,419 data
files in 15 compressed archives.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with 16, 32 and 64 levels (files `T…`), and the same numbers in the packed forms that the certificates use (files `PT…`, `LB…`, `BT…`, `CTab…`) (Section 3) | 40 | 0.32 | `L17.T64x64.cov`, `L17.tabs_good` |
| [DegreeLists](DegreeLists.tar.xz) | Inequalities for the numbers of lines with three, four, …, nine neighbours (`Cut…`), and twelve lists that do not occur by the prices of the neighbourhoods (`Empty…`) (Section 5) | 9 | 0.09 | `L17.Cl.cut` |
| SmallMaps [1](SmallMaps-1.tar.xz) [2](SmallMaps-2.tar.xz) [3](SmallMaps-3.tar.xz) | The 255,694 small maps that do not occur in the triangulations of a family, with one inequality for each of them (Section 7) | 2073 | 47.3 | `L17.N4e0.tab` |
| Triangulations [1](Triangulations-1.tar.xz) [2](Triangulations-2.tar.xz) [3](Triangulations-3.tar.xz) | The stored searches for the three families of lists (`S3…`, `S4…`, `S5…`), the theorems that put the parts together (`Jn3`, `Jn4`, `Jn5`), and the triangulations that the searches leave (`GenL`) (Section 7) | 2728 | 84.6 | `L17.Jn3.fam`, `L17.Jn4.fam`, `L17.Jn5.fam` |
| [OneMoreLine](OneMoreLine.tar.xz) | The certificate which shows that there are no 18 lines at the angle $\arccos c_0$ (`None18D`) (Section 4) | 1 | 0.01 | `L17.none18` |
| Exclusion [1](Exclusion-1.tar.xz) [2](Exclusion-2.tar.xz) [3](Exclusion-3.tar.xz) [4](Exclusion-4.tar.xz) | The certificates for the 1,415 triangulations: 793 with one inequality each (`CLeft…`, `CHard…`), 620 with a division into parts (`CHard…`, `CHard…Tree…`), and 87,223 inequalities that lead from the two triangulations of the best configuration to neighbourhoods of the configuration (`CBest…`) (Section 9) | 268 | 141.1 | `L17.COut.out`, `L17.fin0`, `L17.fin1` |
| [Region](Region.tar.xz) | The steps from these neighbourhoods to a smaller one: weights of the angle sums (`RegData…`), and their evaluation (`RegK…`) (Section 11) | 187 | 3.3 | `L17.IsX.region0` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificate: weights of the angle sums in the neighbourhood of the best configuration, for four labelled triangulations of the hull, two up to relabelling (`LocData…`) (Section 10) | 4 | 0.006 | `L17.IsX.local_unique0` |

The third column gives the number of modules, the fourth the size of the archive. The modules have 526.0 MB in
unpacked form. The theorems are in the modules of the archives or in the modules of [LeanCode](../LeanCode)
that import them. The sections are those of [AnalyticArguments](../AnalyticArguments).

The modules of a family are numbered by its number and by the parts of the search. For the part `e0`
of the family 4, `S4e0D` contains the states where units of the search start, and `S4e0U1`, … the
steps of these units; `S4U0` puts 16 parts together. The small maps that this part of the search
uses are in `N4e0D`, the inequalities that exclude them in `N4e0X0`, … and the theorem that they do
not occur in `N4U0`.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`gen_data "…"`, `pair_certs … "…"`), or it reads them from a file (`nat% "N4e0.bin"`): 1,419 such
files are in the archives, too. It also contains definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
These modules were written by programs. The programs are not part of this repository, and nothing in the
verification depends on them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/L17](../LeanCode/L17), and the data files
beside them. From the root of the repository:

```sh
python3 unpack.py 17
```

This writes the modules and then compares every Lean module of the case and of the common libraries
with the manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the SHA-256 of the 5391 modules of the
library `L17` and of the data files, of an archived file in its unpacked form.
`python3 unpack.py 17 --check` only compares the modules, and `python3 unpack.py 17 --clean` removes
the unpacked modules again.

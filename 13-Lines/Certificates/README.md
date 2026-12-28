# Certificates

The computational part of the proof for 13 lines: exact data on which the Lean kernel evaluates the
checkers of [LeanCode](../../LeanCode). This folder holds the data, 1075 Lean modules and 352 data
files in 7 compressed archives.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with 16, 32 and 64 levels (files `T…`), and the same numbers in the packed forms that the certificates use (files `PT…`, `LB…`, `BT…`, `CTab…`) (Section 3) | 33 | 0.32 | `L13.T64.cov`, `L13.tabs_good` |
| [DegreeLists](DegreeLists.tar.xz) | Inequalities for the numbers of lines with three, four, …, nine neighbours (`Cut…`), and two lists that do not occur by the prices of the neighbourhoods (`Empty0`) (Section 5) | 4 | 0.01 | `L13.Cl.cut` |
| [SmallMaps](SmallMaps.tar.xz) | The 4,508 small maps that do not occur in the triangulations of a family, with one inequality for each of them (Section 7) | 553 | 1.3 | `L13.N4e0.tab` |
| [Triangulations](Triangulations.tar.xz) | The stored searches for the three families of lists (`S3…`, `S4…`, `S5…`), the theorems that put the parts together (`Jn3`, `Jn4`, `Jn5`), and the triangulations that the searches leave (`GenL`) (Section 7) | 453 | 2.6 | `L13.Jn3.fam`, `L13.Jn4.fam`, `L13.Jn5.fam` |
| [OneMoreLine](OneMoreLine.tar.xz) | The search and the certificates which show that there are no 14 lines at the angle $\arccos c_0$ (Section 4) | 19 | 0.77 | `L13.no14` |
| [Exclusion](Exclusion.tar.xz) | The certificates for the 195 triangulations: 84 with one inequality each (`CLeft`), 110 with a division into parts (`CHard…`), and 3,787 inequalities that lead from the triangulation of the best configuration to the neighbourhood of the configuration (`CBest`) (Section 8) | 12 | 7.2 | `L13.COut.out`, `L13.CEnd.near` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificate: weights of the angle sums in the neighbourhood of the best configuration (`LocData`) (Section 9) | 1 | 0.003 | `L13.IsX.local_unique` |

The third column gives the number of modules, the fourth the size of the archive. The modules have 20.1 MB in
unpacked form. The theorems are in the modules of the archives or in the modules of [LeanCode](../LeanCode)
that import them. The sections are those of [AnalyticArguments](../AnalyticArguments).

The modules of a family are numbered by its number and by the parts of the search. For the part `e0`
of the family 4, `S4e0D` contains the states where units of the search start, and `S4e0U1`, … the
steps of these units; `S4U0` puts 16 parts together. The small maps that this part of the search
uses are in `N4e0D`, the inequalities that exclude them in `N4e0X0`, … and the theorem that they do
not occur in `N4U0`.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`gen_data "…"`, `pair_certs … "…"`), or it reads them from a file (`nat% "N4e0.bin"`): 352 such
files are in the archives, too. It also contains definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
These modules were written by programs. The programs are not part of this repository, and nothing in the
verification depends on them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/L13](../LeanCode/L13), and the data files
beside them. From the root of the repository:

```sh
python3 unpack.py 13
```

This writes the modules and then compares every Lean module of the case and of the common libraries
with the manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the SHA-256 of the 1140 modules of the
library `L13` and of the data files, of an archived file in its unpacked form.
`python3 unpack.py 13 --check` only compares the modules, and `python3 unpack.py 13 --clean` removes
the unpacked modules again.

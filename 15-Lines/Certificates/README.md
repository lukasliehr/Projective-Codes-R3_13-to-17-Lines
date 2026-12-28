# Certificates

The computational part of the proof for 15 lines: exact data on which the Lean kernel evaluates the checkers
of [LeanCode](../../LeanCode). This folder holds the data, 377 Lean modules in 6 compressed archives.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with 16, 32 and 64 levels (files `T…`), and the same numbers in the packed forms that the certificates use (files `PT…`, `LB…`, `BT…`, `CTab…`) (Section 3) | 31 | 0.30 | `L15.T64.cov`, `L15.tabs_good` |
| [AntipodalPaths](AntipodalPaths.tar.xz) | Inequalities for paths of three edges from a point to its antipode, one table for each file `P3T…` (Section 6) | 9 | 0.002 | `L15.P3.cuts_ok` |
| [StarPrices](StarPrices.tar.xz) | Prices for the neighbourhoods of the vertices, for each of the 35 lists of numbers of neighbours that the search treats (files `P…`), and seven lists that do not occur (files `Empty…`) (Section 5) | 37 | 0.11 | `L15.P2_4_7_2_0.dict`, `L15.P4_1_8_1_1.empty` |
| [Triangulations](Triangulations.tar.xz) | The stored search for the 35 lists, and the 3,604 triangulations that it leaves (`GenL`) (Section 7) | 290 | 13.9 | `L15.G2_4_7_2_0.result`, `L15.Gen.c2_4_7_2_0` |
| [Exclusion](Exclusion.tar.xz) | The certificates for the 3,604 triangulations: those of 3,601 triangulations with one or a few inequalities each (`CLeft…`), those of two triangulations with 343 and 3,505 inequalities (`CHard…`), and 2,515 inequalities that lead from the triangulation of the best configuration to the neighbourhood of the configuration (`CBest`) (Section 8) | 9 | 2.4 | `L15.CLeft0.certs`, `L15.CHard3.certs`, `L15.CBest.c0` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificate: weights of the angle sums in the neighbourhood of the best configuration (`LocData`) (Section 9) | 1 | 0.003 | `L15.IsX.local_unique` |

The third column gives the number of modules, the fourth the size of the archive. The modules have 24.5 MB in
unpacked form. The theorems are in the modules of the archives or in the modules of [LeanCode](../LeanCode)
that import them. The sections are those of [AnalyticArguments](../AnalyticArguments).

A name such as `2_4_7_2_0` gives the numbers of lines with four, five, six, seven and eight
neighbours, here 2, 4, 7, 2 and 0. For each of the 35 lists the search has a module `Gen2_4_7_2_0D`
with its dictionary of prices and its starting positions, modules `Gen2_4_7_2_0P0`,
`Gen2_4_7_2_0P1`, … with the steps, and modules `Gen2_4_7_2_0` and `Gen2_4_7_2_0E`, which put the
results together.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`gen_data "…"`, `pair_certs … "…"`), definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
These modules were written by programs. The programs are not part of this repository, and nothing in the
verification depends on them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/L15](../LeanCode/L15). From the root of the
repository:

```sh
python3 unpack.py 15
```

This writes the modules and then compares every Lean module of the case and of the common libraries with the
manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the SHA-256 of the 393 modules of the library `L15`, of a
data module in its unpacked form. `python3 unpack.py 15 --check` only compares the modules, and
`python3 unpack.py 15 --clean` removes the unpacked modules again.

# Certificates

The computational part of the proof for 16 lines: exact data on which the Lean kernel evaluates the checkers
of [LeanCode](../../LeanCode). This folder holds the data, 127 Lean modules in 5 compressed archives.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with 16, 32 and 64 levels (files `T…`), and the same numbers in the packed forms that the certificates use (files `PT…`, `LB…`, `BT…`, `CTab…`) (Section 3) | 18 | 0.24 | `L16.T64.cov`, `L16.tabs_good` |
| [StarPrices](StarPrices.tar.xz) | Prices for the neighbourhoods of the vertices, for each of the 16 lists of numbers of neighbours that the search treats (files `P…`), and the 24 lists that do not occur (files `Empty…`) (Section 5) | 20 | 0.07 | `L16.P0_6_10_0.dict`, `L16.P0_11_0_5.empty` |
| [Triangulations](Triangulations.tar.xz) | The stored search for the 16 lists, and the 188 triangulations that it leaves (`GenL`) (Section 6) | 86 | 2.8 | `L16.G0_6_10_0.result`, `L16.Gen.c0_6_10_0` |
| [Exclusion](Exclusion.tar.xz) | The certificates for the 188 triangulations. One inequality excludes each of 186 triangulations, and a tree with 15 inequalities excludes another one (`CLeft`). For the triangulation of the best configuration a tree with 124 inequalities leads to the neighbourhood of the configuration (`CBest`) (Sections 7 and 8) | 2 | 0.09 | `L16.CLeft.certs`, `L16.CBest.c0` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificate: weights of the angle sums in the neighbourhood of the best configuration (`LocData`) (Section 9) | 1 | 0.002 | `L16.local_unique` |

The third column gives the number of modules, the fourth the size of the archive. The modules have 5.5 MB in
unpacked form. The theorems are in the modules of the archives or in the modules of [LeanCode](../LeanCode)
that import them. The sections are those of [AnalyticArguments](../AnalyticArguments).

A name such as `0_10_2_4` gives the numbers of lines with four, five, six and seven neighbours, here 0, 10, 2
and 4. For each of the 16 lists the search has a module `Gen0_10_2_4D` with its dictionary of prices and its
starting positions, modules `Gen0_10_2_4P0`, `Gen0_10_2_4P1`, … with the steps, and two modules `Gen0_10_2_4`
and `Gen0_10_2_4E`, which put the results together.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`gen_data "…"`, `pair_certs … "…"`), definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
These modules were written by programs. The programs are not part of this repository, and nothing in the
verification depends on them: Lean checks the modules as they are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/L16](../LeanCode/L16). From the root of the
repository:

```sh
python3 unpack.py 16
```

This writes the modules and then compares every Lean module of the case and of the common libraries with the
manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the SHA-256 of the 143 modules of the library `L16`, of a
data module in its unpacked form. `python3 unpack.py 16 --check` only compares the modules, and
`python3 unpack.py 16 --clean` removes the unpacked modules again.

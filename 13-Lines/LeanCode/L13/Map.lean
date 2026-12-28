import Lines.Model

/-! # 13 lines: a triangulation of the hull of the best configuration and its antipodes

Label `k + 13` is the antipode of `k`. All facets of the hull are triangles. -/

namespace L13
open Tammes Lines

theorem h26 : 26 = 13 + 13 := rfl

/-- one of each antipodal pair of faces, counterclockwise -/
def half : List (Triple 26) :=
  [(0, 3, 18), (0, 11, 15), (0, 14, 11), (0, 15, 3), (0, 18, 22), (0, 22, 14), (1, 6, 20), (1, 20, 9), (1, 24, 6), (2, 10, 24), (2, 16, 17), (2, 17, 10), (3, 4, 8),
  (3, 8, 18), (4, 20, 8), (4, 23, 20), (5, 9, 23), (5, 19, 21), (5, 23, 25), (5, 25, 19), (6, 8, 20), (6, 24, 12), (7, 22, 10), (10, 12, 24)]

/-- all 48 faces -/
def faces : List (Triple 26) := half ++ half.map fun f => (tau h26 f.2.1, tau h26 f.1, tau h26 f.2.2)

/-- one of each antipodal pair of edges, in the order of the certificate; 25 of them are contacts -/
def edgesHalf : List (Fin 26 × Fin 26) :=
  [(0, 3), (0, 11), (0, 14), (0, 15), (0, 18), (0, 22), (1, 6), (1, 9), (1, 20), (1, 24), (2, 10), (2, 16), (2, 17), (2, 24), (3, 4), (3, 8), (3, 18), (4, 8), (4, 20),
  (4, 23), (5, 9), (5, 19), (5, 21), (5, 23), (5, 25), (6, 8), (6, 12), (6, 20), (6, 24), (7, 10), (7, 21), (7, 22), (9, 23), (10, 12), (10, 24), (11, 25)]

/-- all 72 edges -/
def edges : List (Fin 26 × Fin 26) := edgesHalf ++ edgesHalf.map fun e => (tau h26 e.1, tau h26 e.2)

end L13

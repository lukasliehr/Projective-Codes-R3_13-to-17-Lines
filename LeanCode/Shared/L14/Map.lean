import Lines.Model

/-! # 14 lines: a triangulation of the hull of the best configuration and its antipodes

Label `k + 14` is the antipode of `k`. All facets of the hull are triangles. -/

namespace L14
open Tammes Lines

theorem h28 : 28 = 14 + 14 := rfl

/-- one of each antipodal pair of faces, counterclockwise -/
def half : List (Triple 28) :=
  [(0, 3, 8), (0, 8, 18), (0, 13, 23), (0, 18, 13), (0, 23, 3), (1, 4, 5), (1, 5, 12), (1, 12, 20), (1, 20, 24), (1, 24, 4), (2, 7, 22), (2, 11, 7), (2, 20, 11),
  (2, 22, 24), (2, 24, 20), (3, 12, 21), (3, 21, 8), (3, 23, 12), (4, 24, 22), (4, 27, 5), (5, 21, 12), (5, 25, 21), (5, 27, 25), (6, 9, 26), (6, 25, 9), (9, 25, 27)]

/-- all 52 faces -/
def faces : List (Triple 28) := half ++ half.map fun f => (tau h28 f.2.1, tau h28 f.1, tau h28 f.2.2)

/-- one of each antipodal pair of edges, in the order of the certificate; 26 of them are contacts -/
def edgesHalf : List (Fin 28 × Fin 28) :=
  [(0, 3), (0, 8), (0, 13), (0, 18), (0, 23), (1, 4), (1, 5), (1, 12), (1, 20), (1, 24), (2, 7), (2, 11), (2, 20), (2, 22), (2, 24), (3, 8), (3, 12), (3, 21), (3, 23),
  (4, 5), (4, 22), (4, 24), (4, 27), (5, 12), (5, 21), (5, 25), (5, 27), (6, 9), (6, 10), (6, 25), (6, 26), (7, 11), (7, 22), (7, 26), (8, 10), (9, 25), (9, 26), (9, 27),
  (11, 13)]

/-- all 78 edges -/
def edges : List (Fin 28 × Fin 28) := edgesHalf ++ edgesHalf.map fun e => (tau h28 e.1, tau h28 e.2)

end L14

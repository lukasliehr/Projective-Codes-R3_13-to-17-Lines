import Lines.Model

/-! # 15 lines: a triangulation of the hull of the best configuration and its antipodes

Label `k + 15` is the antipode of `k`. The hull has a pentagon and its antipode; they are divided into triangles by diagonals from one vertex. -/

namespace L15
open Tammes Lines

theorem h30 : 30 = 15 + 15 := rfl

/-- one of each antipodal pair of faces, counterclockwise -/
def half : List (Triple 30) :=
  [(0, 1, 2), (0, 2, 4), (0, 4, 9), (0, 5, 1), (0, 9, 10), (0, 10, 5), (1, 5, 11), (1, 6, 2), (1, 11, 6), (2, 3, 4), (2, 6, 12), (2, 7, 3), (2, 12, 7), (3, 7, 13),
  (3, 8, 4), (3, 13, 8), (4, 8, 14), (4, 14, 9), (5, 10, 28), (5, 28, 11), (6, 11, 29), (6, 29, 12), (7, 12, 25), (7, 25, 13), (8, 13, 26), (8, 26, 14), (9, 14, 27),
  (9, 27, 10)]

/-- all 56 faces -/
def faces : List (Triple 30) := half ++ half.map fun f => (tau h30 f.2.1, tau h30 f.1, tau h30 f.2.2)

/-- one of each antipodal pair of edges, in the order of the certificate; 30 of them are contacts -/
def edgesHalf : List (Fin 30 × Fin 30) :=
  [(0, 1), (0, 2), (0, 4), (0, 5), (0, 9), (0, 10), (1, 2), (1, 5), (1, 6), (1, 11), (2, 3), (2, 4), (2, 6), (2, 7), (2, 12), (3, 4), (3, 7), (3, 8), (3, 13), (4, 8),
  (4, 9), (4, 14), (5, 10), (5, 11), (5, 28), (6, 11), (6, 12), (6, 29), (7, 12), (7, 13), (7, 25), (8, 13), (8, 14), (8, 26), (9, 10), (9, 14), (9, 27), (10, 27),
  (10, 28), (11, 28), (11, 29), (12, 29)]

/-- all 84 edges -/
def edges : List (Fin 30 × Fin 30) := edgesHalf ++ edgesHalf.map fun e => (tau h30 e.1, tau h30 e.2)

end L15

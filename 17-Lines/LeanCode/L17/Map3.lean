import Lines.Model

/-! # 17 lines: a triangulation of the hull of the best configuration and its antipodes (3)

Label `k + 17` is the antipode of `k`. The hull has two pairs of quadrilaterals, so there are four triangulations (0 to 3); this is number 3. -/

namespace L17.V3
open Tammes Lines

theorem h34 : 34 = 17 + 17 := rfl

/-- one of each antipodal pair of faces, counterclockwise -/
def half : List (Triple 34) :=
  [(0, 2, 24), (0, 8, 32), (0, 11, 8), (0, 22, 11), (0, 24, 22), (0, 32, 2), (1, 12, 28), (1, 20, 21), (1, 21, 12), (1, 28, 20), (2, 20, 31), (2, 21, 20), (2, 31, 24),
  (2, 32, 21), (3, 14, 27), (3, 27, 11), (4, 6, 15), (4, 13, 6), (4, 29, 13), (5, 12, 26), (5, 26, 7), (5, 28, 12), (6, 10, 25), (6, 13, 16), (6, 16, 10), (6, 25, 15),
  (7, 26, 14), (8, 11, 27), (9, 13, 29), (9, 16, 13), (9, 31, 16), (10, 16, 31)]

/-- all 64 faces -/
def faces : List (Triple 34) := half ++ half.map fun f => (tau h34 f.2.1, tau h34 f.1, tau h34 f.2.2)

/-- one of each antipodal pair of edges, in the order of the certificate; 32 of them are contacts -/
def edgesHalf : List (Fin 34 × Fin 34) :=
  [(0, 2), (0, 8), (0, 11), (0, 22), (0, 24), (0, 32), (1, 12), (1, 20), (1, 21), (1, 28), (2, 20), (2, 21), (2, 24), (2, 31), (2, 32), (3, 4), (3, 11), (3, 14), (3, 27),
  (4, 6), (4, 13), (4, 15), (4, 29), (5, 7), (5, 12), (5, 26), (5, 28), (6, 10), (6, 13), (6, 15), (6, 16), (6, 25), (7, 14), (7, 26), (8, 11), (8, 27), (8, 32), (9, 13),
  (9, 16), (9, 29), (9, 31), (10, 16), (10, 28), (10, 31), (11, 29), (12, 30), (13, 16), (14, 33)]

/-- all 96 edges -/
def edges : List (Fin 34 × Fin 34) := edgesHalf ++ edgesHalf.map fun e => (tau h34 e.1, tau h34 e.2)

end L17.V3

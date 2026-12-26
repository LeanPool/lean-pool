/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.End
public import LeanPool.VertexGuards.Plane.Final

/-! # Vertex guards in polygons with holes

Section 12 of the preprint states the formal result for regions bounded by `h + 1` pairwise
disjoint polygons with `n` corners in total, including disconnected regions. At most `(n + h) / 3`
of these corners see the whole region. Theorem 1.2 and O'Rourke's Conjecture 5.1 are the connected
case, where `h` counts the holes. The proof combines the combinatorial bound `K` (Theorem 2.8)
with the geometric reduction `main_of_K`. -/

@[expose] public section

namespace VertexGuards

/-- At most `⌊(n + h) / 3⌋` corners guard a region satisfying `IsRegion`, where `n` is the
total corner count and `h + 1` is the number of boundary polygons. -/
theorem art_gallery_corner_guards : MainStatement := main_of_K K

end VertexGuards

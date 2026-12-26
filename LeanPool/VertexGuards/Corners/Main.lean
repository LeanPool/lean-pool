/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.End
public import LeanPool.VertexGuards.Plane.Final

/-! # Vertex guards in polygons with holes

Theorem 1.2: every region that is bounded by `h + 1` pairwise disjoint polygons with `n`
corners in all is seen by at most `(n + h) / 3` of these corners. The two halves of the proof come
together here: `K` (Theorem 2.8, in `VertexGuards/Core`) and `main_of_K` (the geometry, in
`Plane`). -/

@[expose] public section

namespace VertexGuards

/-- **Art gallery theorem for vertex guards**: `⌊(n + h) / 3⌋` corners are enough for a polygon with
`n` corners and `h` holes. The statement is `MainStatement` in `Plane/Statement.lean`. -/
theorem art_gallery_corner_guards : MainStatement := main_of_K K

end VertexGuards

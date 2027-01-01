/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Main
meta import LeanPoolLinters.Challenge

/-! # Vertex guards in polygons with holes -/

challenge_pair

/-- At most `⌊(n + h) / 3⌋` corners guard a region with `h + 1` boundary polygons. -/
public theorem art_gallery_corner_guards :
    ∀ (h : ℕ) (C : Fin (h + 1) → VertexGuards.Polygon) (P : Set VertexGuards.Pt),
      VertexGuards.IsRegion C P →
        ∃ G : Finset VertexGuards.Pt,
          (∀ g ∈ G, ∃ i j, g = (C i).corner j) ∧
          G.card ≤ ((∑ i, (C i).N) + h) / 3 ∧
          ∀ x ∈ P, ∃ g ∈ G, segment ℝ g x ⊆ P :=
  VertexGuards.art_gallery_corner_guards

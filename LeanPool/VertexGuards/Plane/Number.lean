/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Pieces
public import LeanPool.VertexGuards.Plane.Triangulation

/-! # The number of triangles of a polygon with holes

It is `n + 2 h - 2` for a connected region with `n` corners and `h` holes. In general it is
`n + 2 (h + 1) - 4 k` for `h + 1` polygons and `k` connected components. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

namespace Tiling

/-- `D` contains three sides of every triangle -/
theorem card_triangles {V : Type*} [Fintype V] [DecidableEq V] {p : V → Pt} {W : Finset (V × V)}
    (T : Tiling p W) (_hi : Function.Injective p)
    (h01 : ∀ᶠ x in Al, wind p (ind W) x = 0 ∨ wind p (ind W) x = 1) :
    T.D.card = 3 * T.triangles.card := by
  obtain ⟨R, hR, h1, h2, h3⟩ := exists_reps (T := T) T.D subset_rfl fun d hd => rho_mem hd
  have h4 : T.triangles = R.image T.tri := by
    refine Finset.Subset.antisymm (fun t ht => ?_) (Finset.image_subset_image hR)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨r, hr, hs⟩ := h2 d hd
    refine Finset.mem_image.2 ⟨r, hr, ?_⟩
    simp only [tri, hs.cor (hR hr)]
  rw [h4, h1, Finset.card_image_of_injOn]
  intro r hr r' hr' e
  refine h3 r hr r' hr' ?_
  by_contra hs
  have h5 : T.cl r = T.cl r' := by rw [← hull (hR hr), ← hull (hR hr'), e]
  obtain ⟨g, hg⟩ := exists_inTri (T.pos r' (hR hr'))
  have h6 : g ∈ T.cl r := by rw [h5]; exact InTri.cTri hg
  exact Set.disjoint_left.1 (T.apart' (hR hr) (hR hr') hs h01) h6 hg

end Tiling

variable {h : ℕ} {C : Fin (h + 1) → Polygon} {P : Set Pt}

/-- **The number of triangles.** A region that is bounded by `h + 1` polygons with `n` corners in
all and has `k` connected components has a triangulation on its own corners with
`n + 2 (h + 1) - 4 k` triangles. -/
theorem room_triangles (hR : IsRegion C P) : ∃ T : Finset (Finset Pt), IsTriangulation C P T ∧
    T.card + 4 * Nat.card (ConnectedComponents P) = (∑ i, (C i).N) + 2 * (h + 1) := by
  classical
  obtain ⟨O, hp, h1, h2, _, _, hw, hrim, ⟨T⟩⟩ := hR.exists_tiling
  refine ⟨T.triangles, T.isTriangulation hR hp hw hrim, ?_⟩
  have hI : ∀ v, O.σ v ∈ (Finset.univ : Finset (Cor C)) ↔ v ∈ (Finset.univ : Finset (Cor C)) := by
    simp
  have h3 := T.card_triangles O.inj hrim.val
  have h4 := T.count_pieces hI hrim (fun v => v.1) h1 h2
  have h5 := T.card_components hI hrim
  have h6 : T.fill T.D = P := T.cover hR.regular hw
  rw [h6] at h5
  have h7 : (Finset.univ.image fun v : Cor C => v.1) = Finset.univ := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨⟨i, 0⟩, rfl⟩
  have h8 : Fintype.card (Cor C) = ∑ i, (C i).N := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ => ZMod.card _
  rw [h7, Finset.card_univ, Finset.card_univ, Fintype.card_fin, h8] at h4
  omega

/-- **A connected region with `n` corners and `h` holes has a triangulation on its own corners with
`n + 2 h - 2` triangles.** -/
theorem connected_room_triangles (hR : IsRegion C P) (hc : IsConnected P) :
    ∃ T : Finset (Finset Pt), IsTriangulation C P T ∧ T.card + 2 = (∑ i, (C i).N) + 2 * h := by
  obtain ⟨T, h1, h2⟩ := room_triangles hR
  refine ⟨T, h1, ?_⟩
  have : ConnectedSpace P := isConnected_iff_connectedSpace.1 hc
  have h3 : Nat.card (ConnectedComponents P) = 1 := Nat.card_unique
  omega

end VertexGuards

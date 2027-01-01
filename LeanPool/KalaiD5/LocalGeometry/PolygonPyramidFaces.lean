/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.PolygonPyramids
public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Geometry.PolygonEdges
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# Two polygonal pyramids: the other `2`-faces and the stress

With the hypotheses of `PolytopeSet.natCard_edges_eq_of_polygon_pyramids`: `X` a
polytope of dimension `4` with `k + 3` vertices, `k ≥ 5`, at most `3k + 5` edges, and two facets
`G₁ ≠ G₂` with `k + 1` vertices over faces `B₁ ≤ G₁`, `B₂ ≤ G₂` of rank `3` with `k` vertices.
* `PolytopeSet.ncard_extremePoints_twoFace_eq_three_of_polygon_pyramids` (c): every `2`-face
  `T ≠ B₁` has exactly three vertices (Step 6). The vertices of `X` are those of `B₁`, the apices
  `p, q` and one more vertex `w`; `p` and `q` are adjacent to each other and to every vertex of
  `B₁` (the apex edges lemma (b)). A `2`-face `T ≠ B₁` with at least four vertices has
  two vertices `x, y ≠ w` with `[x, y]` not an edge (every vertex of a polygon has exactly two
  neighbours); then `x, y ∈ V(B₁)`, and `Face.coe_subset_of_not_isEdge` gives
  `T ⊆ B₁`, so `T = B₁`, a contradiction.
* `PolytopeSet.toricG2_eq_zero_of_polygon_pyramids` (d): `Δ₂ = k - 3` (Step 7, the only
  nontriangular `2`-face is `B₁`) and `g = f₁ + Δ₂ - 4 f₀ + 10 = (3k + 5) + (k - 3) - 4(k + 3) + 10
  = 0`. This is the definition of `g₂^tor` (the local identities lemma (c) with `v = k - 2`,
  `u = k - 1` computes the same number); all quantities are in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- The vertices of a face `G` of `X` are the vertices of `X` in `G`. -/
private theorem mem_extremePoints_face {G : Face X} {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ X := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- Two faces of a polytope, one below the other, with the same rank are equal. -/
private theorem eq_of_le_of_rank_eq (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B :=
  hAB.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega

/-- A face `G` of rank `4` with `k + 1` vertices over a face `B ≤ G` of rank `3` with `k` vertices
has exactly one vertex `p` outside `B`, and `p` is adjacent to every vertex of `B`
(the apex edges lemma (b) in the `3`-polytope `G`). -/
private theorem exists_apex (hX : PolytopeSet X) {k : ℕ} {G B : Face X}
    (hGk : (extremePoints ℝ (G : Set E)).ncard = k + 1)
    (hBk : (extremePoints ℝ (B : Set E)).ncard = k) (hBG : B ≤ G) :
    ∃ p, extremePoints ℝ (G : Set E) \ (B : Set E) = {p} ∧
      ∀ b ∈ extremePoints ℝ (B : Set E), IsEdge X p b := by
  have hGP : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hBG' : (B : Set E) ⊆ G := SetLike.coe_subset_coe.2 hBG
  let B' : Face (G : Set E) := ⟨B, B.isFaceOf.of_subset G.isFaceOf hBG'⟩
  have hsub : extremePoints ℝ (B : Set E) ⊆ extremePoints ℝ (G : Set E) := fun v hv ↦
    mem_extremePoints_face.2 ⟨hBG' (mem_extremePoints_face.1 hv).1, (mem_extremePoints_face.1 hv).2⟩
  have hdiff : extremePoints ℝ (G : Set E) \ (B : Set E) =
      extremePoints ℝ (G : Set E) \ extremePoints ℝ (B : Set E) := by
    ext v
    refine ⟨fun h ↦ ⟨h.1, fun hv ↦ h.2 (mem_extremePoints_face.1 hv).1⟩,
      fun h ↦ ⟨h.1, fun hv ↦ h.2 (mem_extremePoints_face.2 ⟨hv, ?_⟩)⟩⟩
    exact (mem_extremePoints_face.1 h.1).2
  have hone : (extremePoints ℝ (G : Set E) \ (B : Set E)).ncard = 1 := by
    rw [hdiff, ncard_sdiff hsub (hGP.extremePoints_finite.subset hsub), hGk, hBk]
    omega
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hone
  have hpG : p ∈ (G : Set E) := by
    have : p ∈ extremePoints ℝ (G : Set E) \ (B : Set E) := by rw [hp]; rfl
    exact extremePoints_subset this.1
  refine ⟨p, hp, fun b hb ↦ ?_⟩
  exact (isEdge_face_iff G hpG (hBG' (extremePoints_subset hb))).1
    (isEdge_of_diff_eq_singleton hGP B' hp hb)

/-- **Step 6, the diagonals**: under the hypotheses of `natCard_edges_eq_of_polygon_pyramids`
there is a vertex `w` such that two distinct vertices `x, y ≠ w` of `X` with `[x, y]` not an edge
are both vertices of `B₁`. The vertices of `X` are those of `B₁`, the apices `p, q` and `w`, and
the apices are adjacent to each other and to every vertex of `B₁`. -/
private theorem exists_vertex_of_polygon_pyramids (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {k : ℕ} (hk : 5 ≤ k)
    (hn : (extremePoints ℝ X).ncard = k + 3)
    (h1 : Nat.card {K : Face X // K.rank = 2} ≤ 3 * k + 5) {G₁ G₂ B₁ B₂ : Face X}
    (hG₁ : G₁.rank = 4) (hG₂ : G₂.rank = 4) (hne : G₁ ≠ G₂)
    (hG₁k : (extremePoints ℝ (G₁ : Set E)).ncard = k + 1)
    (hG₂k : (extremePoints ℝ (G₂ : Set E)).ncard = k + 1) (hB₁ : B₁.rank = 3)
    (hB₂ : B₂.rank = 3) (hB₁k : (extremePoints ℝ (B₁ : Set E)).ncard = k)
    (hB₂k : (extremePoints ℝ (B₂ : Set E)).ncard = k) (hB₁G₁ : B₁ ≤ G₁) (hB₂G₂ : B₂ ≤ G₂) :
    ∃ w, ∀ x ∈ extremePoints ℝ X, ∀ y ∈ extremePoints ℝ X, x ≠ w → y ≠ w → x ≠ y →
      ¬ IsEdge X x y → x ∈ extremePoints ℝ (B₁ : Set E) ∧ y ∈ extremePoints ℝ (B₁ : Set E) := by
  have hVfin := hX.extremePoints_finite
  obtain ⟨-, hBB, hI, hpq⟩ := natCard_edges_eq_of_polygon_pyramids hX h4 hk hn h1 hG₁ hG₂ hne
    hG₁k hG₂k hB₁ hB₂ hB₁k hB₂k hB₁G₁ hB₂G₂
  subst hBB
  obtain ⟨p, hp, hpB⟩ := exists_apex hX hG₁k hB₁k hB₁G₁
  obtain ⟨q, hq, hqB⟩ := exists_apex hX hG₂k hB₁k hB₂G₂
  have hpm : p ∈ extremePoints ℝ (G₁ : Set E) \ (B₁ : Set E) := by rw [hp]; rfl
  have hqm : q ∈ extremePoints ℝ (G₂ : Set E) \ (B₁ : Set E) := by rw [hq]; rfl
  obtain ⟨hpG₁, hpV⟩ := mem_extremePoints_face.1 hpm.1
  obtain ⟨hqG₂, hqV⟩ := mem_extremePoints_face.1 hqm.1
  have hpq' : IsEdge X p q := hpq p hpm.1 hpm.2 q hqm.1 hqm.2
  have hpne : p ≠ q := fun h ↦ hpm.2 (hI ▸ ⟨hpG₁, h ▸ hqG₂⟩)
  have hpBV : p ∉ extremePoints ℝ (B₁ : Set E) := fun h ↦ hpm.2 (mem_extremePoints_face.1 h).1
  have hqBV : q ∉ extremePoints ℝ (B₁ : Set E) := fun h ↦ hqm.2 (mem_extremePoints_face.1 h).1
  have hBsub : extremePoints ℝ (B₁ : Set E) ⊆ extremePoints ℝ X := fun v hv ↦
    (mem_extremePoints_face.1 hv).2
  -- the vertices outside `V(B₁) ∪ {p, q}` form a single vertex `w`
  set S : Set E := insert p (insert q (extremePoints ℝ (B₁ : Set E))) with hS
  have hSsub : S ⊆ extremePoints ℝ X :=
    insert_subset hpV (insert_subset hqV hBsub)
  have hBfin : (extremePoints ℝ (B₁ : Set E)).Finite := hVfin.subset hBsub
  have hScard : S.ncard = k + 2 := by
    have hqfin : (insert q (extremePoints ℝ (B₁ : Set E))).Finite := hBfin.insert q
    have hpn : p ∉ insert q (extremePoints ℝ (B₁ : Set E)) := by
      rintro (h | h)
      · exact hpne h
      · exact hpBV h
    rw [hS, ncard_insert_of_notMem hpn hqfin, ncard_insert_of_notMem hqBV hBfin, hB₁k]
  obtain ⟨w, hw⟩ := ncard_eq_one.1 (show (extremePoints ℝ X \ S).ncard = 1 by
    rw [ncard_sdiff hSsub (hVfin.subset hSsub), hn, hScard]
    omega)
  refine ⟨w, fun x hx y hy hxw hyw hxy hnot ↦ ?_⟩
  have hcover : ∀ v ∈ extremePoints ℝ X, v ≠ w →
      v = p ∨ v = q ∨ v ∈ extremePoints ℝ (B₁ : Set E) := fun v hv hvw ↦ by
    by_contra h
    have hvS : v ∈ extremePoints ℝ X \ S := by
      refine ⟨hv, fun hvS ↦ h ?_⟩
      simpa [hS] using hvS
    rw [hw] at hvS
    exact hvw hvS
  rcases hcover x hx hxw with rfl | rfl | hxB <;> rcases hcover y hy hyw with rfl | rfl | hyB
  · exact absurd rfl hxy
  · exact absurd hpq' hnot
  · exact absurd (hpB y hyB) hnot
  · exact absurd hpq'.symm hnot
  · exact absurd rfl hxy
  · exact absurd (hqB y hyB) hnot
  · exact absurd (hpB x hxB).symm hnot
  · exact absurd (hqB x hxB).symm hnot
  · exact ⟨hxB, hyB⟩

/-- **Part (c)**: under the hypotheses of
`natCard_edges_eq_of_polygon_pyramids`, every `2`-face `T ≠ B₁` of `X` has exactly three vertices.
Step 6: a `2`-face with at least four vertices has two vertices `x, y ≠ w`,
`[x, y]` not an edge (a polygon has exactly two neighbours at each vertex), hence `x, y ∈ V(B₁)`
and `T ⊆ B₁` by `Face.coe_subset_of_not_isEdge`, so `T = B₁`. -/
theorem ncard_extremePoints_twoFace_eq_three_of_polygon_pyramids (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {k : ℕ} (hk : 5 ≤ k)
    (hn : (extremePoints ℝ X).ncard = k + 3)
    (h1 : Nat.card {K : Face X // K.rank = 2} ≤ 3 * k + 5) {G₁ G₂ B₁ B₂ : Face X}
    (hG₁ : G₁.rank = 4) (hG₂ : G₂.rank = 4) (hne : G₁ ≠ G₂)
    (hG₁k : (extremePoints ℝ (G₁ : Set E)).ncard = k + 1)
    (hG₂k : (extremePoints ℝ (G₂ : Set E)).ncard = k + 1) (hB₁ : B₁.rank = 3)
    (hB₂ : B₂.rank = 3) (hB₁k : (extremePoints ℝ (B₁ : Set E)).ncard = k)
    (hB₂k : (extremePoints ℝ (B₂ : Set E)).ncard = k) (hB₁G₁ : B₁ ≤ G₁) (hB₂G₂ : B₂ ≤ G₂)
    (T : Face X) (hT : T.rank = 3) (hTB : T ≠ B₁) :
    (extremePoints ℝ (T : Set E)).ncard = 3 := by
  classical
  obtain ⟨w, hw⟩ := exists_vertex_of_polygon_pyramids hX h4 hk hn h1 hG₁ hG₂ hne hG₁k hG₂k hB₁
    hB₂ hB₁k hB₂k hB₁G₁ hB₂G₂
  have h3 := hX.three_le_ncard_extremePoints_twoFace T hT
  by_contra hr
  have hr4 : 4 ≤ (extremePoints ℝ (T : Set E)).ncard := by omega
  have hTP : PolytopeSet (T : Set E) := T.isFaceOf.polytopeSet hX
  have h2 : finrank ℝ (vectorSpan ℝ (T : Set E)) = 2 :=
    T.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hT
  have hTfin := hTP.extremePoints_finite
  -- every vertex of the polygon `T` has exactly two neighbours in `T`
  have hdeg : ∀ a ∈ extremePoints ℝ (T : Set E), {u | IsEdge (T : Set E) a u}.ncard = 2 :=
    fun a ha ↦ by
      rw [← hTP.natCard_edges_mem_eq_ncard_isEdge ha]
      exact hTP.natCard_polygon_edges_mem h2 ha
  have hNsub : ∀ a, {u | IsEdge (T : Set E) a u} ⊆ extremePoints ℝ (T : Set E) := fun a u hu ↦
    IsEdge.mem_extremePoints_right hu
  -- a vertex `a ≠ w` of `T`, adjacent to `w` if `w ∈ T`
  obtain ⟨a, ha, haw, haw'⟩ : ∃ a ∈ extremePoints ℝ (T : Set E), a ≠ w ∧
      (w ∈ extremePoints ℝ (T : Set E) → IsEdge (T : Set E) a w) := by
    by_cases hwT : w ∈ extremePoints ℝ (T : Set E)
    · have hpos : 0 < {u | IsEdge (T : Set E) w u}.ncard := by rw [hdeg w hwT]; norm_num
      obtain ⟨a, ha⟩ := nonempty_of_ncard_ne_zero hpos.ne'
      exact ⟨a, hNsub w ha, fun h ↦ (isEdge_iff_isFaceOf_segment.1 ha).1 h.symm,
        fun _ ↦ ha.symm⟩
    · obtain ⟨a, ha⟩ := nonempty_of_ncard_ne_zero (show (extremePoints ℝ (T : Set E)).ncard ≠ 0
        by omega)
      exact ⟨a, ha, fun h ↦ hwT (h ▸ ha), fun h ↦ absurd h hwT⟩
  -- a vertex `y` of `T` outside `{a} ∪ N(a)`
  have hM : (insert a {u | IsEdge (T : Set E) a u}).ncard ≤ 3 :=
    (ncard_insert_le _ _).trans (by rw [hdeg a ha])
  obtain ⟨y, hyT, hyM⟩ : ∃ y ∈ extremePoints ℝ (T : Set E),
      y ∉ insert a {u | IsEdge (T : Set E) a u} := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have := ncard_le_ncard (fun y hy ↦ hcon y hy)
      (hTfin.subset (insert_subset ha (hNsub a)))
    omega
  simp only [mem_insert_iff, mem_ofPred_eq, not_or] at hyM
  have hyw : y ≠ w := fun h ↦ hyM.2 (by subst h; exact haw' hyT)
  have haX : a ∈ extremePoints ℝ X := (mem_extremePoints_face.1 ha).2
  have hyX : y ∈ extremePoints ℝ X := (mem_extremePoints_face.1 hyT).2
  have hnot : ¬ IsEdge X a y := fun h ↦ hyM.2
    ((isEdge_face_iff T (extremePoints_subset ha) (extremePoints_subset hyT)).2 h)
  obtain ⟨haB, hyB⟩ := hw a haX y hyX haw hyw (Ne.symm hyM.1) hnot
  have hTB' : (T : Set E) ⊆ (B₁ : Set E) := Face.coe_subset_of_not_isEdge hX T hT ha hyT
    (Ne.symm hyM.1) hnot B₁.isFaceOf (extremePoints_subset haB) (extremePoints_subset hyB)
  exact hTB (eq_of_le_of_rank_eq hX (SetLike.coe_subset_coe.1 hTB') (by rw [hT, hB₁]))

/-- **Part (d)**: under the hypotheses of `natCard_edges_eq_of_polygon_pyramids`,
`Δ₂(X) = k - 3` (only `B₁` is not a triangle, by (c)) and `g₂^tor(X) = 0`
(`f₁ = 3k + 5` by `natCard_edges_eq_of_polygon_pyramids`). -/
theorem toricG2_eq_zero_of_polygon_pyramids (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {k : ℕ} (hk : 5 ≤ k)
    (hn : (extremePoints ℝ X).ncard = k + 3)
    (h1 : Nat.card {K : Face X // K.rank = 2} ≤ 3 * k + 5) {G₁ G₂ B₁ B₂ : Face X}
    (hG₁ : G₁.rank = 4) (hG₂ : G₂.rank = 4) (hne : G₁ ≠ G₂)
    (hG₁k : (extremePoints ℝ (G₁ : Set E)).ncard = k + 1)
    (hG₂k : (extremePoints ℝ (G₂ : Set E)).ncard = k + 1) (hB₁ : B₁.rank = 3)
    (hB₂ : B₂.rank = 3) (hB₁k : (extremePoints ℝ (B₁ : Set E)).ncard = k)
    (hB₂k : (extremePoints ℝ (B₂ : Set E)).ncard = k) (hB₁G₁ : B₁ ≤ G₁) (hB₂G₂ : B₂ ≤ G₂) :
    twoFaceExcess X = (k : ℤ) - 3 ∧ toricG2 X = 0 := by
  obtain ⟨hf, -⟩ := natCard_edges_eq_of_polygon_pyramids hX h4 hk hn h1 hG₁ hG₂ hne hG₁k hG₂k hB₁
    hB₂ hB₁k hB₂k hB₁G₁ hB₂G₂
  have hΔ : twoFaceExcess X = (k : ℤ) - 3 := by
    rw [twoFaceExcess, finsum_eq_single _ (⟨B₁, hB₁⟩ : {C : Face X // C.rank = 3})]
    · simp [hB₁k]
    · rintro ⟨C, hC⟩ hCB
      have := ncard_extremePoints_twoFace_eq_three_of_polygon_pyramids hX h4 hk hn h1 hG₁ hG₂ hne
        hG₁k hG₂k hB₁ hB₂ hB₁k hB₂k hB₁G₁ hB₂G₂ C hC (fun h ↦ hCB (Subtype.ext h))
      simp [this]
  refine ⟨hΔ, ?_⟩
  rw [toricG2_eq_twoFaceExcess, hΔ, hf, h4, hn]
  push_cast
  norm_num [Nat.choose]
  ring

end PolytopeSet

end KalaiD5

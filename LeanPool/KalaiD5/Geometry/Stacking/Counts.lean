/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Stacking.Faces
public import LeanPool.KalaiD5.Counting.SimplexFaces

/-!
# Face counts, facets and the stacked vertex of a stacking

Let `X` be obtained from `Y` by stacking `w` on the simplex facet `G` (`IsStacking X Y G w`), and
write `d = finrank ℝ (vectorSpan ℝ Y)`.
* `IsStacking.natCard_rank_eq` (c): `n_k(X) = n_k(Y) + [1 ≤ k ≤ d] C(d, k - 1) - [k = d]` in `ℤ`;
  `IsStacking.faceCount_eq`: `s(X) = s(Y) + 2 ^ d - 2`.
* `IsStacking.rank_eq_finrank_iff` (d): the faces of rank `d` of `X` are the facets `K ≠ G` of `Y`
  and the joins of the ridges of `G`.
* `IsStacking.setOf_isEdge_eq`, `IsStacking.convexHull_setOf_isEdge`: `N(w) = V(G)` and
  `G = conv N(w)`; `IsStacking.natCard_edges_mem`: `w` lies in exactly `d` edges (it is simple);
  `IsStacking.exists_simplex_of_facet_mem`: every facet of `X` through `w` is a simplex. The last
  two are the hypotheses of the unstacking lemma (`hsimple` and `hstar`).

The proof goes through the face list of
`IsStacking.isFaceOf_iff`, with the faces counted as subtypes of `Set E`: the faces of `X` avoiding
`w` correspond to the faces `K ≠ G, Y` of `Y` (same rank), the faces `≠ X` through `w` to the faces
`H ≠ G` of `G` (`F ↦ F ∩ Y`, inverse `H ↦ conv (H ∪ {w})`, rank `rk H + 1` by
`IsStacking.isPyramid_convexHull_insert` and `IsPyramid.finrank_vectorSpan`), and `X` has rank
`d + 1`. The faces of the simplex `G` (with `d` vertices, `IsStacking.ncard_extremePoints_facet`)
are counted by `PolytopeSet.natCard_rank_eq_choose` and
`PolytopeSet.ncard_extremePoints_face_eq_rank`; the faces of `Y` of rank `k` are split into `G`, `Y`
and the rest. The face count sums `natCard_rank_eq` over the ranks `1, …, d + 1`.

The hypothesis `hd : 2 ≤ d` is used only where it is needed: it is
dropped (a stronger statement) from `natCard_rank_eq`, `faceCount_eq`, `rank_eq_finrank_iff` and
`exists_simplex_of_facet_mem`, whose proofs never use it. It is needed for `N(w) = V(G)` (for
`d = 1`, `Y = [a, v]`, `G = {v}`, `X = [a, w]` has the edge `[w, a]` with `a ∉ V(G)`) and hence for
the other two edge statements.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Counting helpers -/

private theorem natCard_subtype_split {α : Type*} (p q : α → Prop) [Finite {x // p x}] :
    Nat.card {x // p x} = Nat.card {x // p x ∧ q x} + Nat.card {x // p x ∧ ¬ q x} := by
  classical
  have e1 : {x : {x // p x} // q x.val} ≃ {x // p x ∧ q x} :=
    Equiv.subtypeSubtypeEquivSubtypeInter p q
  have e2 : {x : {x // p x} // ¬ q x.val} ≃ {x // p x ∧ ¬ q x} :=
    Equiv.subtypeSubtypeEquivSubtypeInter p (fun x ↦ ¬ q x)
  rw [← Nat.card_congr e1, ← Nat.card_congr e2, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun x : {x // p x} ↦ q x.val)).symm

private theorem natCard_subtype_eq_one {α : Type*} (p : α → Prop) (h : ∀ x y, p x → p y → x = y)
    {a : α} (ha : p a) : Nat.card {x // p x} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y ↦ Subtype.ext (h _ _ x.property y.property)⟩, ⟨⟨a, ha⟩⟩⟩

private theorem natCard_subtype_eq_zero {α : Type*} (p : α → Prop) (h : ∀ x, ¬ p x) :
    Nat.card {x // p x} = 0 := by
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun x ↦ h x.val x.property⟩

private theorem natCard_subtype_eq_of_bij {α β : Type*} (p : α → Prop) (q : β → Prop) (f : α → β)
    (g : β → α) (hf : ∀ a, p a → q (f a)) (hg : ∀ b, q b → p (g b))
    (hgf : ∀ a, p a → g (f a) = a) (hfg : ∀ b, q b → f (g b) = b) :
    Nat.card {a // p a} = Nat.card {b // q b} :=
  Nat.card_congr
    { toFun := fun a ↦ ⟨f a.val, hf _ a.property⟩
      invFun := fun b ↦ ⟨g b.val, hg _ b.property⟩
      left_inv := fun a ↦ Subtype.ext (hgf _ a.property)
      right_inv := fun b ↦ Subtype.ext (hfg _ b.property) }

private theorem finite_of_imp {α : Type*} (p q : α → Prop) [Finite {x // p x}]
    (h : ∀ x, q x → p x) : Finite {x // q x} :=
  Finite.of_injective (fun x : {x // q x} ↦ (⟨x.val, h _ x.property⟩ : {x // p x}))
    fun _ _ e ↦ Subtype.ext (by simpa using e)

private theorem sum_choose_aux (d : ℕ) :
    (∑ k ∈ Finset.Icc 1 (d + 1), (if 1 ≤ k ∧ k ≤ d then (d.choose (k - 1) : ℤ) else 0)) =
      2 ^ d - 1 := by
  have h1 : Finset.Icc 1 (d + 1) = Finset.Ico 1 (d + 2) := rfl
  have h3 : d + 2 - 1 = d + 1 := rfl
  rw [h1, Finset.sum_Ico_eq_sum_range, h3, Finset.sum_range_succ]
  have h4 : ∀ j ∈ Finset.range d,
      (if 1 ≤ 1 + j ∧ 1 + j ≤ d then (d.choose (1 + j - 1) : ℤ) else 0) = d.choose j := fun j
        hj ↦ by
    rw [Finset.mem_range] at hj
    have : 1 ≤ 1 + j ∧ 1 + j ≤ d := by omega
    split_ifs
    rw [Nat.add_comm 1 j, Nat.add_sub_cancel]
  have h5 : ¬ (1 ≤ 1 + d ∧ 1 + d ≤ d) := by omega
  rw [Finset.sum_congr rfl h4]
  simp only [h5, ite_false, add_zero]
  have h2 := Nat.sum_range_choose d
  rw [Finset.sum_range_succ, Nat.choose_self] at h2
  have h6 : ((2 ^ d : ℕ) : ℤ) = 2 ^ d := by push_cast; rfl
  rw [← h6, ← h2]
  push_cast
  ring

/-- The nonempty faces of a polytope are those of rank `1` to `dim + 1`. -/
private theorem faceCount_eq_sum {P : Set E} (hP : PolytopeSet P) :
    faceCount P =
      ∑ k ∈ Finset.Icc 1 (finrank ℝ (vectorSpan ℝ P) + 1), Nat.card {K : Face P // K.rank = k} := by
  classical
  have := hP.finite_face
  have := Fintype.ofFinite (Face P)
  have hcard : ∀ k, Nat.card {K : Face P // K.rank = k} =
      (Finset.univ.filter fun K : Face P ↦ K.rank = k).card := fun k ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hne : ∀ K : Face P, (K : Set E).Nonempty ↔ K.rank ≠ 0 := fun K ↦ by
    rw [Ne, Face.rank_eq_zero_iff, ← Ne, ← ne_empty_iff_nonempty]
  have h1 : faceCount P = (Finset.univ.filter fun K : Face P ↦ K.rank ≠ 0).card := by
    rw [faceCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [hne]
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := Face.rank)
    (t := Finset.Icc 1 (finrank ℝ (vectorSpan ℝ P) + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcard, Finset.filter_filter]
    congr 1
    ext K
    have := (Finset.mem_Icc.1 hk).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro K hK
    have := Face.rank_le hP K
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
    rw [Finset.mem_Icc]
    omega

/-- The rank of a set, as for a face: `0` for `∅` and the affine dimension plus one otherwise. -/
private noncomputable def rk (F : Set E) : ℕ :=
  (affineSpan ℝ F).finDim.recBotCoe 0 (· + 1)

private theorem rank_eq_rk {P : Set E} (F : Face P) : F.rank = rk (F : Set E) := rfl

private theorem rk_eq {P F : Set E} (hF : IsFaceOf F P) (hne : F.Nonempty) :
    rk F = finrank ℝ (vectorSpan ℝ F) + 1 :=
  Face.rank_eq_finrank_vectorSpan_add_one (⟨F, hF⟩ : Face P) hne

private theorem rk_empty : rk (∅ : Set E) = 0 :=
  (Face.rank_eq_zero_iff (⟨∅, IsFaceOf.empty⟩ : Face (∅ : Set E))).2 rfl

/-- Faces of `P` with a property of their carrier, as a subtype of `Set E`. -/
private theorem natCard_face_eq (P : Set E) (r : Set E → Prop) :
    Nat.card {F : Face P // r F} = Nat.card {F : Set E // IsFaceOf F P ∧ r F} :=
  Nat.card_congr
    { toFun := fun F ↦ ⟨F, F.val.isFaceOf, F.property⟩
      invFun := fun F ↦ ⟨⟨F, F.property.1⟩, F.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem finite_isFaceOf {P : Set E} (hP : PolytopeSet P) (r : Set E → Prop) :
    Finite {F : Set E // IsFaceOf F P ∧ r F} := by
  have := hP.finite_face
  exact Finite.of_injective (fun F : {F : Set E // IsFaceOf F P ∧ r F} ↦ (⟨F,
      F.property.1⟩ : Face P))
    fun F G hFG ↦ Subtype.ext (congrArg Face.carrier hFG)

namespace IsStacking

variable {X Y G : Set E} {w : E}

/-! ### Ranks -/

/-- The simplex facet `G` is a polytope. -/
private theorem polytopeSet_facet (h : IsStacking X Y G w) : PolytopeSet G :=
  h.isFaceOf_facet.polytopeSet h.polytopeSet

private theorem nonempty_self (h : IsStacking X Y G w) : Y.Nonempty :=
  h.nonempty_facet.mono h.facet_subset

/-- `G` has rank `d`. -/
private theorem rk_facet (h : IsStacking X Y G w) : rk G = finrank ℝ (vectorSpan ℝ Y) := by
  obtain ⟨K, hK, hrk⟩ := h.isFacet
  rw [← hrk, rank_eq_rk, hK]

/-- `Y` has rank `d + 1`. -/
private theorem rk_self (h : IsStacking X Y G w) : rk Y = finrank ℝ (vectorSpan ℝ Y) + 1 :=
  rk_eq (IsFaceOf.self h.polytopeSet.convex) h.nonempty_self

/-- `X` has rank `d + 1`. -/
private theorem rk_stacking (h : IsStacking X Y G w) : rk X = finrank ℝ (vectorSpan ℝ Y) + 1 := by
  rw [rk_eq (IsFaceOf.self h.polytopeSet_self.convex) ⟨w, h.mem_self⟩, h.finrank_vectorSpan_eq]

/-- `d ≥ 1`: `G` is nonempty of rank `d`. -/
private theorem one_le_finrank (h : IsStacking X Y G w) : 1 ≤ finrank ℝ (vectorSpan ℝ Y) := by
  have := rk_eq h.isFaceOf_facet h.nonempty_facet
  rw [h.rk_facet] at this
  omega

/-- `dim G + 1 = d`. -/
private theorem finrank_facet (h : IsStacking X Y G w) :
    finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ Y) := by
  have := rk_eq h.isFaceOf_facet h.nonempty_facet
  rw [h.rk_facet] at this
  omega

/-- The join of a face `H ≠ G` of `G` has rank `rk H + 1`. -/
private theorem rk_convexHull_insert (h : IsStacking X Y G w) {H : Set E} (hH : IsFaceOf H G)
    (hHG : H ≠ G) : rk (convexHull ℝ (insert w H)) = rk H + 1 := by
  have hJ := h.isFaceOf_convexHull_insert hH hHG
  have hwJ : w ∈ convexHull ℝ (insert w H) := subset_convexHull ℝ _ (mem_insert _ _)
  rw [rk_eq hJ ⟨w, hwJ⟩]
  rcases H.eq_empty_or_nonempty with rfl | hne
  · rw [insert_empty_eq, convexHull_singleton, vectorSpan_singleton, finrank_bot, rk_empty]
  · rw [(h.isPyramid_convexHull_insert hH).finrank_vectorSpan hne,
      rk_eq (hH.trans h.isFaceOf_facet) hne]

/-! ### Counting the faces of rank `k` -/

/-- A face `F ≠ X` of `X` through `w` has trace `F ∩ Y` a face of `G`. -/
private theorem isFaceOf_inter_facet (h : IsStacking X Y G w) {F : Set E} (hF : IsFaceOf F X)
    (hw : w ∈ F) (hFX : F ≠ X) : IsFaceOf (F ∩ Y) G :=
  (hF.inter_of_subset h.polytopeSet.convex h.subset).of_subset h.isFaceOf_facet
    (h.inter_subset_facet ⟨F, hF⟩ hw hFX).1

/-- The faces `F ≠ X` of `X` of rank `k` through `w` are the joins of the faces `H ≠ G` of `G`
with `rk H + 1 = k`. -/
private theorem natCard_join (h : IsStacking X Y G w) (k : ℕ) :
    Nat.card {F : Set E // ((IsFaceOf F X ∧ rk F = k) ∧ w ∈ F) ∧ ¬ F = X} =
      Nat.card {H : Set E // IsFaceOf H G ∧ H ≠ G ∧ rk H + 1 = k} := by
  refine natCard_subtype_eq_of_bij _ _ (fun F ↦ F ∩ Y) (fun H ↦ convexHull ℝ (insert w H))
    ?_ ?_ ?_ ?_
  · rintro F ⟨⟨⟨hF, hk⟩, hw⟩, hFX⟩
    have hFJ := h.eq_convexHull_insert_inter hF hw
    have hH := h.isFaceOf_inter_facet hF hw hFX
    have hne := (h.inter_subset_facet ⟨F, hF⟩ hw hFX).2
    refine ⟨hH, hne, ?_⟩
    rw [← h.rk_convexHull_insert hH hne, ← hFJ, hk]
  · rintro H ⟨hH, hHG, hk⟩
    have hJ := h.isFaceOf_convexHull_insert hH hHG
    refine ⟨⟨⟨hJ, by rw [h.rk_convexHull_insert hH hHG, hk]⟩,
      subset_convexHull ℝ _ (mem_insert _ _)⟩, fun hJX ↦ hHG ?_⟩
    have e := h.convexHull_insert_inter hH
    rw [hJX, inter_eq_right.2 h.subset] at e
    exact Subset.antisymm hH.isExtreme.subset (e ▸ h.facet_subset)
  · rintro F ⟨⟨⟨hF, -⟩, hw⟩, -⟩
    exact (h.eq_convexHull_insert_inter hF hw).symm
  · rintro H ⟨hH, -⟩
    exact h.convexHull_insert_inter hH

/-- The faces of `X` of rank `k` are counted by the faces of `Y` other than `G`, `Y`, the joins
of the faces `H ≠ G` of `G` and `X` itself. -/
private theorem natCard_stacking (h : IsStacking X Y G w) (k : ℕ) :
    Nat.card {F : Set E // IsFaceOf F X ∧ rk F = k} =
      Nat.card {F : Set E // IsFaceOf F Y ∧ F ≠ G ∧ F ≠ Y ∧ rk F = k} +
        Nat.card {H : Set E // IsFaceOf H G ∧ H ≠ G ∧ rk H + 1 = k} +
          (if k = finrank ℝ (vectorSpan ℝ Y) + 1 then 1 else 0) := by
  have := finite_isFaceOf h.polytopeSet_self (fun F ↦ rk F = k)
  rw [natCard_subtype_split (fun F : Set E ↦ IsFaceOf F X ∧ rk F = k) (fun F ↦ w ∈ F)]
  have := finite_of_imp (fun F : Set E ↦ IsFaceOf F X ∧ rk F = k)
    (fun F ↦ (IsFaceOf F X ∧ rk F = k) ∧ w ∈ F) fun _ hF ↦ hF.1
  rw [natCard_subtype_split (fun F : Set E ↦ (IsFaceOf F X ∧ rk F = k) ∧ w ∈ F) (fun F ↦ F = X)]
  have hcX : Nat.card {F : Set E // ((IsFaceOf F X ∧ rk F = k) ∧ w ∈ F) ∧ F = X} =
      if k = finrank ℝ (vectorSpan ℝ Y) + 1 then 1 else 0 := by
    split_ifs with hk
    · exact natCard_subtype_eq_one _ (fun F F' hF hF' ↦ hF.2.trans hF'.2.symm)
        (a := X) ⟨⟨⟨IsFaceOf.self h.polytopeSet_self.convex, by rw [h.rk_stacking, hk]⟩,
          h.mem_self⟩, rfl⟩
    · refine natCard_subtype_eq_zero _ fun F hF ↦ hk ?_
      rw [← hF.1.1.2, hF.2, h.rk_stacking]
  have hcJ := h.natCard_join k
  have hcA : Nat.card {F : Set E // (IsFaceOf F X ∧ rk F = k) ∧ ¬ w ∈ F} =
      Nat.card {F : Set E // IsFaceOf F Y ∧ F ≠ G ∧ F ≠ Y ∧ rk F = k} := by
    refine natCard_subtype_eq_of_bij _ _ id id ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · rintro F ⟨⟨hF, hk⟩, hw⟩
      exact ⟨h.isFaceOf_of_notMem hF hw, fun e ↦ h.not_isFaceOf_facet (e ▸ hF),
        fun e ↦ h.not_isFaceOf_self (e ▸ hF), hk⟩
    · rintro F ⟨hF, hFG, hFY, hk⟩
      exact ⟨⟨h.isFaceOf_of_ne ⟨F, hF⟩ hFG hFY, hk⟩, fun hw ↦ h.notMem (hF.isExtreme.subset hw)⟩
  rw [hcX, hcJ, hcA]
  omega

/-- The faces of `Y` of rank `k` are counted by the faces other than `G`, `Y`, and `G`, `Y`. -/
private theorem natCard_self (h : IsStacking X Y G w) (k : ℕ) :
    Nat.card {F : Set E // IsFaceOf F Y ∧ rk F = k} =
      Nat.card {F : Set E // IsFaceOf F Y ∧ F ≠ G ∧ F ≠ Y ∧ rk F = k} +
        (if k = finrank ℝ (vectorSpan ℝ Y) then 1 else 0) +
          (if k = finrank ℝ (vectorSpan ℝ Y) + 1 then 1 else 0) := by
  have := finite_isFaceOf h.polytopeSet (fun F ↦ rk F = k)
  rw [natCard_subtype_split (fun F : Set E ↦ IsFaceOf F Y ∧ rk F = k) (fun F ↦ F = G)]
  have := finite_of_imp (fun F : Set E ↦ IsFaceOf F Y ∧ rk F = k)
    (fun F ↦ (IsFaceOf F Y ∧ rk F = k) ∧ ¬ F = G) fun _ hF ↦ hF.1
  rw [natCard_subtype_split (fun F : Set E ↦ (IsFaceOf F Y ∧ rk F = k) ∧ ¬ F = G) (fun F ↦ F = Y)]
  have hGY : G ≠ Y := fun e ↦ by
    have := h.rk_facet
    rw [e, h.rk_self] at this
    omega
  have hcG : Nat.card {F : Set E // (IsFaceOf F Y ∧ rk F = k) ∧ F = G} =
      if k = finrank ℝ (vectorSpan ℝ Y) then 1 else 0 := by
    split_ifs with hk
    · exact natCard_subtype_eq_one _ (fun F F' hF hF' ↦ hF.2.trans hF'.2.symm) (a := G)
        ⟨⟨h.isFaceOf_facet, by rw [h.rk_facet, hk]⟩, rfl⟩
    · refine natCard_subtype_eq_zero _ fun F hF ↦ hk ?_
      rw [← hF.1.2, hF.2, h.rk_facet]
  have hcY : Nat.card {F : Set E // ((IsFaceOf F Y ∧ rk F = k) ∧ ¬ F = G) ∧ F = Y} =
      if k = finrank ℝ (vectorSpan ℝ Y) + 1 then 1 else 0 := by
    split_ifs with hk
    · exact natCard_subtype_eq_one _ (fun F F' hF hF' ↦ hF.2.trans hF'.2.symm) (a := Y)
        ⟨⟨⟨IsFaceOf.self h.polytopeSet.convex, by rw [h.rk_self, hk]⟩, hGY.symm⟩, rfl⟩
    · refine natCard_subtype_eq_zero _ fun F hF ↦ hk ?_
      rw [← hF.1.1.2, hF.2, h.rk_self]
  have hcA : Nat.card {F : Set E // ((IsFaceOf F Y ∧ rk F = k) ∧ ¬ F = G) ∧ ¬ F = Y} =
      Nat.card {F : Set E // IsFaceOf F Y ∧ F ≠ G ∧ F ≠ Y ∧ rk F = k} := by
    refine natCard_subtype_eq_of_bij _ _ id id ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · rintro F ⟨⟨⟨hF, hk⟩, hFG⟩, hFY⟩
      exact ⟨hF, hFG, hFY, hk⟩
    · rintro F ⟨hF, hFG, hFY, hk⟩
      exact ⟨⟨⟨hF, hk⟩, hFG⟩, hFY⟩
  rw [hcG, hcY, hcA]
  omega

/-- The faces of the simplex `G` of rank `j`: the faces other than `G`, and `G` itself. -/
private theorem natCard_facet (h : IsStacking X Y G w) (j : ℕ) :
    (finrank ℝ (vectorSpan ℝ Y)).choose j =
      Nat.card {H : Set E // IsFaceOf H G ∧ H ≠ G ∧ rk H = j} +
        (if j = finrank ℝ (vectorSpan ℝ Y) then 1 else 0) := by
  have hGP := h.polytopeSet_facet
  have hn : (extremePoints ℝ G).ncard = finrank ℝ (vectorSpan ℝ G) + 1 := by
    rw [h.ncard_extremePoints_facet, h.finrank_facet]
  have hc := hGP.natCard_rank_eq_choose hn j
  rw [h.finrank_facet] at hc
  have e : Nat.card {K : Face G // K.rank = j} =
      Nat.card {F : Set E // IsFaceOf F G ∧ rk F = j} := natCard_face_eq G (fun F ↦ rk F = j)
  rw [← hc, e]
  have := finite_isFaceOf hGP (fun F ↦ rk F = j)
  rw [natCard_subtype_split (fun F : Set E ↦ IsFaceOf F G ∧ rk F = j) (fun F ↦ F = G)]
  have hcG : Nat.card {F : Set E // (IsFaceOf F G ∧ rk F = j) ∧ F = G} =
      if j = finrank ℝ (vectorSpan ℝ Y) then 1 else 0 := by
    split_ifs with hk
    · exact natCard_subtype_eq_one _ (fun F F' hF hF' ↦ hF.2.trans hF'.2.symm) (a := G)
        ⟨⟨IsFaceOf.self hGP.convex, by rw [h.rk_facet, hk]⟩, rfl⟩
    · refine natCard_subtype_eq_zero _ fun F hF ↦ hk ?_
      rw [← hF.1.2, hF.2, h.rk_facet]
  have hcA : Nat.card {F : Set E // (IsFaceOf F G ∧ rk F = j) ∧ ¬ F = G} =
      Nat.card {H : Set E // IsFaceOf H G ∧ H ≠ G ∧ rk H = j} := by
    refine natCard_subtype_eq_of_bij _ _ id id ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · rintro F ⟨⟨hF, hk⟩, hFG⟩
      exact ⟨hF, hFG, hk⟩
    · rintro F ⟨hF, hFG, hk⟩
      exact ⟨⟨hF, hk⟩, hFG⟩
  rw [hcG, hcA, add_comm]

/-- **Face numbers of a stacking**: in `ℤ`, for every `k`,
`n_k(X) = n_k(Y) + [1 ≤ k ≤ d] C(d, k - 1) - [k = d]`, where `d = dim Y`. The binomial term counts
the joins of rank `k`, that is the faces `H ≠ G` of the simplex `G` (which has `d` vertices) of
rank `k - 1`; `-[k = d]` removes `G`; at `k = d + 1` the removal of `Y` and the addition of `X`
cancel. The only natural-number subtraction is the guarded index `k - 1`. The hypothesis `d ≥ 2` is
not needed. -/
theorem natCard_rank_eq (h : IsStacking X Y G w) (k : ℕ) :
    (Nat.card {F : Face X // F.rank = k} : ℤ) = Nat.card {F : Face Y // F.rank = k} +
      (if 1 ≤ k ∧ k ≤ finrank ℝ (vectorSpan ℝ Y) then
        ((finrank ℝ (vectorSpan ℝ Y)).choose (k - 1) : ℤ) else 0) -
      (if k = finrank ℝ (vectorSpan ℝ Y) then 1 else 0) := by
  have hX := h.natCard_stacking k
  have hY := h.natCard_self k
  have eX : Nat.card {F : Face X // F.rank = k} = Nat.card {F : Set E // IsFaceOf F X ∧ rk F = k} :=
    natCard_face_eq X (fun F ↦ rk F = k)
  have eY : Nat.card {F : Face Y // F.rank = k} = Nat.card {F : Set E // IsFaceOf F Y ∧ rk F = k} :=
    natCard_face_eq Y (fun F ↦ rk F = k)
  rw [eX, eY, hX, hY]
  clear hX hY eX eY
  have hd := h.one_le_finrank
  have hc := h.natCard_facet
  rcases k with _ | j
  · have hb : Nat.card {H : Set E // IsFaceOf H G ∧ H ≠ G ∧ rk H + 1 = 0} = 0 :=
      natCard_subtype_eq_zero _ fun H hH ↦ by omega
    rw [hb]
    generalize finrank ℝ (vectorSpan ℝ Y) = d at hd ⊢
    simp only [Nat.cast_ite, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    split_ifs <;> omega
  · have hb : Nat.card {H : Set E // IsFaceOf H G ∧ H ≠ G ∧ rk H + 1 = j + 1} =
        Nat.card {H : Set E // IsFaceOf H G ∧ H ≠ G ∧ rk H = j} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ by simp)
    rw [hb, Nat.add_sub_cancel]
    have hcj := hc j
    generalize finrank ℝ (vectorSpan ℝ Y) = d at hd hcj ⊢
    have h1 : j = d → d.choose j = 1 := fun e ↦ e ▸ Nat.choose_self _
    have h2 : d < j → d.choose j = 0 := Nat.choose_eq_zero_of_lt
    simp only [Nat.cast_ite, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    split_ifs at hcj ⊢ <;> omega

/-- **Face count of a stacking**:
`s(X) = s(Y) + 2 ^ d - 2` in `ℤ`, where `d = dim Y`. The nonempty faces of `X` are the `s(Y) - 2`
nonempty faces of `Y` other than `G` and `Y`, the `2 ^ d - 1` joins of the faces `H ≠ G` of the
simplex `G`, and `X`; summing `natCard_rank_eq` over the ranks `1, …, d + 1` gives the same count.
The hypothesis `d ≥ 2` is not needed. -/
theorem faceCount_eq (h : IsStacking X Y G w) :
    (faceCount X : ℤ) = faceCount Y + 2 ^ finrank ℝ (vectorSpan ℝ Y) - 2 := by
  rw [faceCount_eq_sum h.polytopeSet_self, faceCount_eq_sum h.polytopeSet,
    h.finrank_vectorSpan_eq]
  push_cast
  rw [Finset.sum_congr rfl fun k _ ↦ h.natCard_rank_eq k, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_choose_aux]
  have hd := h.one_le_finrank
  have h1 : (∑ k ∈ Finset.Icc 1 (finrank ℝ (vectorSpan ℝ Y) + 1),
      (if k = finrank ℝ (vectorSpan ℝ Y) then (1 : ℤ) else 0)) = 1 := by
    rw [Finset.sum_ite_eq' (Finset.Icc 1 (finrank ℝ (vectorSpan ℝ Y) + 1))
      (finrank ℝ (vectorSpan ℝ Y)) (fun _ ↦ (1 : ℤ))]
    split_ifs with hc
    · rfl
    · exact absurd (Finset.mem_Icc.2 ⟨hd, by omega⟩) hc
  rw [h1]
  ring

/-! ### Facets and the stacked vertex -/

/-- **Facets of a stacking**: the faces of `X` of rank
`d = dim X` are the facets `K ≠ G` of `Y` and the joins `conv (R ∪ {w})` of the ridges `R` of `G`,
the faces of `G` of rank `d - 1` (stated as `rk R + 1 = d`). The hypothesis `d ≥ 2` is not
needed. -/
theorem rank_eq_finrank_iff (h : IsStacking X Y G w) (F : Face X) :
    F.rank = finrank ℝ (vectorSpan ℝ Y) ↔
      (∃ K : Face Y, K.rank = finrank ℝ (vectorSpan ℝ Y) ∧ (K : Set E) ≠ G ∧
          (F : Set E) = K) ∨
        ∃ R : Face G, R.rank + 1 = finrank ℝ (vectorSpan ℝ Y) ∧
          (F : Set E) = convexHull ℝ (insert w (R : Set E)) := by
  constructor
  · intro hrk
    rcases h.isFaceOf_iff.1 F.isFaceOf with ⟨hFY, -, -⟩ | ⟨H, hH, hHG, hF⟩ | hFX
    · exact Or.inl ⟨⟨F, hFY⟩, hrk, fun e ↦ h.not_isFaceOf_facet (e ▸ F.isFaceOf), rfl⟩
    · refine Or.inr ⟨⟨H, hH⟩, ?_, hF⟩
      have e1 := h.rk_convexHull_insert hH hHG
      have e2 : rk F.carrier = _ := hrk
      rw [hF] at e2
      change rk H + 1 = _
      omega
    · have e2 : rk F.carrier = _ := hrk
      rw [hFX, h.rk_stacking] at e2
      omega
  · rintro (⟨K, hK, -, hFK⟩ | ⟨R, hR, hFR⟩)
    · rw [Face.rank_eq_of_coe_eq hFK]
      exact hK
    · have hR' : rk R.carrier + 1 = _ := hR
      have hRG : R.carrier ≠ G := fun e ↦ by
        have := h.rk_facet
        rw [← e] at this
        omega
      change rk F.carrier = _
      have hFR' : F.carrier = convexHull ℝ (insert w R.carrier) := hFR
      rw [hFR', h.rk_convexHull_insert R.isFaceOf hRG]
      exact hR'

/-- **The neighbours of the stacked vertex**: the edges
`[w, u]` of `X` at `w` are the segments to the vertices `u` of `G`, so `N(w) = V(G)`. A face of
rank `2` through `w` is a face of `X` other than `X` (as `d + 1 ≥ 3`), so it is the join of a face
`H ≠ G` of `G` with `rk H = 1`, a vertex `u` of `G`, and then `[w, u]` is the face. -/
theorem setOf_isEdge_eq (h : IsStacking X Y G w) (hd : 2 ≤ finrank ℝ (vectorSpan ℝ Y)) :
    {u | IsEdge X w u} = extremePoints ℝ G := by
  ext u
  constructor
  · intro hu
    obtain ⟨E2, hE2, hEseg⟩ := hu
    have hrk2 : rk (segment ℝ w u) = 2 := by
      rw [← hEseg]
      exact hE2
    have hseg : IsFaceOf (segment ℝ w u) X := hEseg ▸ E2.isFaceOf
    rcases h.isFaceOf_iff.1 hseg with ⟨hFY, -, -⟩ | ⟨H, hH, hHG, hJ⟩ | hX
    · exact absurd (hFY.isExtreme.subset (left_mem_segment ℝ w u)) h.notMem
    · have e1 := h.rk_convexHull_insert hH hHG
      rw [← hJ, hrk2] at e1
      have hrk1 : (⟨H, hH⟩ : Face G).rank = 1 := by
        change rk H = 1
        omega
      obtain ⟨v, hv, hHv⟩ := (Face.rank_eq_one_iff h.polytopeSet_facet ⟨H, hH⟩).1 hrk1
      have hHv' : H = {v} := hHv
      rw [hHv', convexHull_pair] at hJ
      have h1 : u ∈ segment ℝ w v := by
        rw [← hJ]
        exact right_mem_segment ℝ w u
      have h2 : v ∈ segment ℝ w u := by
        rw [hJ]
        exact right_mem_segment ℝ w v
      have huv : u = v :=
        (wbtw_swap_right_iff ℝ w).1 ⟨mem_segment_iff_wbtw.1 h1, mem_segment_iff_wbtw.1 h2⟩
      exact huv ▸ hv
    · have := h.rk_stacking
      rw [← hX, hrk2] at this
      omega
  · intro hu
    have hface : IsFaceOf {u} G := ⟨convex_singleton u, isExtreme_singleton.2 hu⟩
    have hne : ({u} : Set E) ≠ G := fun e ↦ by
      have hn := h.ncard_extremePoints_facet
      rw [← e, extremePoints_singleton, ncard_singleton] at hn
      omega
    have hwu : w ≠ u := fun e ↦ h.notMem (e ▸ h.facet_subset hu.1)
    have hJ := h.isFaceOf_convexHull_insert hface hne
    have e : convexHull ℝ (insert w ({u} : Set E)) = segment ℝ w u := convexHull_pair w u
    exact isEdge_iff_isFaceOf_segment.2 ⟨hwu, e ▸ hJ⟩

/-- The simplex facet `G` is the convex hull of the neighbours of the stacked vertex:
`G = conv N(w)`. -/
theorem convexHull_setOf_isEdge (h : IsStacking X Y G w) (hd : 2 ≤ finrank ℝ (vectorSpan ℝ Y)) :
    convexHull ℝ {u | IsEdge X w u} = G := by
  rw [h.setOf_isEdge_eq hd]
  exact h.polytopeSet_facet.convexHull_extremePoints

/-- The stacked vertex is simple (the hypothesis `hsimple` of the unstacking lemma): it lies in
exactly `d = dim X` edges, namely the `d = C(d, 1)` joins of the vertices of the simplex `G`. -/
theorem natCard_edges_mem (h : IsStacking X Y G w) (hd : 2 ≤ finrank ℝ (vectorSpan ℝ Y)) :
    Nat.card {F : Face X // F.rank = 2 ∧ w ∈ (F : Set E)} = finrank ℝ (vectorSpan ℝ X) := by
  rw [h.finrank_vectorSpan_eq]
  have e1 : Nat.card {F : Face X // F.rank = 2 ∧ w ∈ (F : Set E)} =
      Nat.card {F : Set E // IsFaceOf F X ∧ (rk F = 2 ∧ w ∈ F)} :=
    natCard_face_eq X (fun F ↦ rk F = 2 ∧ w ∈ F)
  have e2 : Nat.card {F : Set E // IsFaceOf F X ∧ (rk F = 2 ∧ w ∈ F)} =
      Nat.card {F : Set E // ((IsFaceOf F X ∧ rk F = 2) ∧ w ∈ F) ∧ ¬ F = X} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun F ↦ by
      constructor
      · rintro ⟨hF, hk, hw⟩
        refine ⟨⟨⟨hF, hk⟩, hw⟩, fun hFX ↦ ?_⟩
        have := h.rk_stacking
        rw [← hFX, hk] at this
        omega
      · rintro ⟨⟨⟨hF, hk⟩, hw⟩, -⟩
        exact ⟨hF, hk, hw⟩)
  have e3 : Nat.card {H : Set E // IsFaceOf H G ∧ H ≠ G ∧ rk H + 1 = 2} =
      Nat.card {H : Set E // IsFaceOf H G ∧ H ≠ G ∧ rk H = 1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ by simp)
  rw [e1, e2, h.natCard_join 2, e3]
  have hc := h.natCard_facet 1
  rw [Nat.choose_one_right] at hc
  split_ifs at hc <;> omega

/-- **Facets through the stacked vertex are simplices** (the
hypothesis `hstar` of the unstacking lemma): a facet `F` of `X` through `w` is the join of a ridge
`R` of `G`; it is the pyramid over `R` with apex `w`, so its vertices are `w` and the `d - 1`
vertices of `R` (`ncard_extremePoints_face_eq_rank` for the simplex `G`), and a polytope with
`dim + 1` vertices is a simplex (`exists_affineSimplex_of_ncard_extremePoints_eq`). The hypothesis
`d ≥ 2` is not needed. -/
theorem exists_simplex_of_facet_mem (h : IsStacking X Y G w) (F : Face X)
    (hF : F.rank = finrank ℝ (vectorSpan ℝ X)) (hw : w ∈ (F : Set E)) :
    ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), (F : Set E) = s.closedInterior := by
  rw [h.finrank_vectorSpan_eq] at hF
  rcases (h.rank_eq_finrank_iff F).1 hF with ⟨K, -, -, hFK⟩ | ⟨R, hR, hFR⟩
  · have hwK : w ∈ (K : Set E) := by
      rw [← hFK]
      exact hw
    exact absurd (K.isFaceOf.isExtreme.subset hwK) h.notMem
  · have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet h.polytopeSet_self
    have hpyr : IsPyramid (convexHull ℝ (insert w (R : Set E))) (R : Set E) w :=
      h.isPyramid_convexHull_insert R.isFaceOf
    have hGn : (extremePoints ℝ G).ncard = finrank ℝ (vectorSpan ℝ G) + 1 := by
      rw [h.ncard_extremePoints_facet, h.finrank_facet]
    have hRn := h.polytopeSet_facet.ncard_extremePoints_face_eq_rank hGn R
    have hwR : w ∉ extremePoints ℝ (R : Set E) := fun hw' ↦
      h.notMem (h.facet_subset (R.isFaceOf.isExtreme.subset (extremePoints_subset hw')))
    have hfin : (extremePoints ℝ (R : Set E)).Finite :=
      (R.isFaceOf.polytopeSet h.polytopeSet_facet).extremePoints_finite
    have hfr : finrank ℝ (vectorSpan ℝ (F : Set E)) + 1 = finrank ℝ (vectorSpan ℝ Y) := by
      have : rk (F : Set E) = finrank ℝ (vectorSpan ℝ (F : Set E)) + 1 := rk_eq F.isFaceOf ⟨w, hw⟩
      have hF' : rk (F : Set E) = _ := hF
      omega
    have hn : (extremePoints ℝ (F : Set E)).ncard = finrank ℝ (vectorSpan ℝ (F : Set E)) + 1 := by
      rw [hfr]
      have hFR' : (F : Set E) = convexHull ℝ (insert w (R : Set E)) := hFR
      rw [hFR', hpyr.extremePoints_eq, ncard_insert_of_notMem hwR hfin, hRn]
      exact hR
    obtain ⟨s, -, hs⟩ := hFP.exists_affineSimplex_of_ncard_extremePoints_eq hn
    exact ⟨_, s, hs.symm⟩

end IsStacking

end KalaiD5

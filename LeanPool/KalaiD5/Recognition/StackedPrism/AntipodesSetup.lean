/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.MissingFacetsProportional
public import LeanPool.KalaiD5.Recognition.StackedPrism.Labels

/-!
# Strict pairs after stacking on a prism: circuits, facets of the dependency body, active labels

Setting: `F` is a polytope with core point `0` in a finite-dimensional real vector space `W`; its
vertices are labelled by `ev : Option (Fin 4 ⊕ Fin (p + 1)) ≃ extremePoints ℝ F` (`none` is `w`,
`some (inl s)` is `g_{s+1}`, `some (inr s)` is `b_{s+1}`) and its facets by
`e : Option (Bool × Fin 4) ≃ {G : Face F // G.rank = finrank ℝ W}` (`none` is `T`,
`some (false, t)` is `R_{t+1}`, `some (true, t)` is `S_{t+1}`), with incidences given by the table
`stackedPrismInc p` (`hinc`). These are the outputs of `IsStacking.exists_stackedPrism_labels`.
We write `ν k = facetNormal F (e k)`, `K = depBody ν` and `γ_k = depCoord ν k`. A label `k` is
*active* if it vanishes on some facet of `K`; this predicate is spelled out in the statements, in
the hypothesis form of `mem_depBody_of_active_nonneg`.

* `minimal_isPosCircuit_depCoord_iff_stackedPrismInc` (Step 2): the minimal positive circuits of
  the `γ_k` are exactly the missing sets `{k | ¬ stackedPrismInc p u k}` of the vertex labels `u`
  (`minimal_isPosCircuit_depCoord_iff`, through the bijection `ev`).
* `exists_zeroSet_eq_singleton_of_stackedPrismInc` (Step 2): for `dim W = 4` and `1 ≤ p ≤ 3`, every
  facet `L` of `K` has a singleton zero set `z(L)` (`exists_zeroSet_eq_singleton_of_facet`). Its
  hypotheses become finite statements about `stackedPrismInc`, checked by `interval_cases p` and
  `decide`: no missing set is a singleton (so every `γ_k ≠ 0`, `depCoord_eq_zero_iff`), two
  two-element missing sets sharing a label are equal (the matching circuits `{R_s, S_s}`,
  `s > m`), and two distinct unmatched labels lie in a common missing set.
* `exists_zeroSet_eq_singleton_of_active_stackedPrismInc` (Step 3): under the same hypotheses, an
  active label `k` is the exact zero set `{k}` of a point of `K`. The facet `L` on which `k`
  vanishes has `z(L) = {k}`, and it is nonempty since `dim K₀ = 9 - 4 - 1 = 4`
  (`finrank_depDir_add`), so `exists_mem_zeroSet_eq_of_face` applies.
* `exists_missing_subset_active_stackedPrismInc` (Step 3): every active label lies in the missing
  set of some vertex label all of whose labels are active. The active `γ_k` positively span `K₀*`
  (`exists_nonneg_sum_depCoord_active`); a minimal positive circuit of the active subfamily through
  `k` (`exists_minimal_isPosCircuit_mem`) is one of the whole family
  (`minimal_isPosCircuit_image_val`), hence a missing set.

Step 0 (intrinsic coordinates and the labels) is `exists_core_of_stackedPrism` and
`IsStacking.exists_stackedPrism_labels`, applied in Steps 4-5; the count of Step 1 is
`PolytopeSet.card_le_natCard_isStrictlyAntipodal_of_labels` (`LocalGeometry/StrictPairCount.lean`).

The table is checked separately at each possible value of `p`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

/-! ### Finite facts about the table -/

/-- No missing set of the table is a singleton. -/
private theorem stackedPrismInc_missing_ne_singleton {p : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) :
    ∀ u i, ¬ ∀ j, (¬ stackedPrismInc p u j ↔ j = i) := by
  interval_cases p <;> decide

private abbrev PrismVertex (p : ℕ) := Option (Fin 4 ⊕ Fin (p + 1))
private abbrev PrismFacet := Option (Bool × Fin 4)

private def missingPair (p : ℕ) (u : PrismVertex p) (i k : PrismFacet) : Prop :=
  ∀ j, ¬ stackedPrismInc p u j ↔ j = i ∨ j = k

private instance (p : ℕ) (u : PrismVertex p) (i k : PrismFacet) :
    Decidable (missingPair p u i k) := by
  unfold missingPair
  infer_instance

private def otherPairsAgree (p : ℕ) (i k : PrismFacet) : Prop :=
  ∀ u' k', k' ≠ i → missingPair p u' i k' → k = k'

private instance (p : ℕ) (i k : PrismFacet) : Decidable (otherPairsAgree p i k) := by
  unfold otherPairsAgree
  infer_instance

/-- Two two-element missing sets of the table sharing the label `i` are equal. -/
private theorem stackedPrismInc_missing_pair_eq {p : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) :
    ∀ u i k, k ≠ i → missingPair p u i k → otherPairsAgree p i k := by
  interval_cases p <;> decide

private def unmatched (p : ℕ) (i : PrismFacet) : Prop :=
  ∀ k u, ¬ missingPair p u i k

private instance (p : ℕ) (i : PrismFacet) : Decidable (unmatched p i) := by
  unfold unmatched
  infer_instance

/-- Two distinct labels of the table, neither in a two-element missing set, lie in a common
missing set. -/
private theorem stackedPrismInc_exists_missing_of_unmatched {p : ℕ} (hp : 1 ≤ p) (hp3 : p ≤ 3) :
    ∀ i j, i ≠ j → unmatched p i → unmatched p j →
      ∃ u, ¬ stackedPrismInc p u i ∧ ¬ stackedPrismInc p u j := by
  interval_cases p <;> decide

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}

omit [FiniteDimensional ℝ W] in
/-- The missing set of a vertex `v = ev u` is the missing set of `u` in the table. -/
private theorem setOf_notMem_eq {p : ℕ} (ev : Option (Fin 4 ⊕ Fin (p + 1)) ≃ extremePoints ℝ F)
    (e : Option (Bool × Fin 4) ≃ {G : Face F // G.rank = finrank ℝ W})
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k)
    {v : W} (hv : v ∈ extremePoints ℝ F) :
    {k | v ∉ ((e k : Face F) : Set W)} = {k | ¬ stackedPrismInc p (ev.symm ⟨v, hv⟩) k} := by
  ext k
  simp only [mem_ofPred_eq, ← hinc, Equiv.apply_symm_apply]

/-- Step 2 for the stacked prism: the minimal positive circuits of the coordinate normals `γ_k` are
exactly the missing sets `{k | ¬ stackedPrismInc p u k}` of the vertex labels `u`. -/
theorem minimal_isPosCircuit_depCoord_iff_stackedPrismInc (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p : ℕ}
    (ev : Option (Fin 4 ⊕ Fin (p + 1)) ≃ extremePoints ℝ F)
    (e : Option (Bool × Fin 4) ≃ {G : Face F // G.rank = finrank ℝ W})
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k)
    (S : Set (Option (Bool × Fin 4))) :
    Minimal (IsPosCircuit (depCoord fun i ↦ facetNormal F ((e i : Face F) : Set W))) S ↔
      ∃ u, S = {k | ¬ stackedPrismInc p u k} := by
  rw [minimal_isPosCircuit_depCoord_iff e hF h0 S]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨ev.symm ⟨v, hv⟩, setOf_notMem_eq ev e hinc hv⟩
  · rintro ⟨u, rfl⟩
    refine ⟨ev u, (ev u).property, ?_⟩
    ext k
    simp only [mem_ofPred_eq, hinc]

/-- Step 2 for the stacked prism: if
`dim W = 4` and `1 ≤ p ≤ 3`, every facet `L` of the dependency body `K` has a singleton zero set
`z(L)`. The hypotheses of `exists_zeroSet_eq_singleton_of_facet` are `q = 9 ≥ d + 2`, and three
finite facts about the table: no missing set is a singleton (so `γ_k ≠ 0`), the two-element
missing sets are pairwise disjoint, and two distinct unmatched labels share a missing set. -/
theorem exists_zeroSet_eq_singleton_of_stackedPrismInc (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p : ℕ}
    (ev : Option (Fin 4 ⊕ Fin (p + 1)) ≃ extremePoints ℝ F)
    (e : Option (Bool × Fin 4) ≃ {G : Face F // G.rank = finrank ℝ W})
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k)
    (hd : finrank ℝ W = 4) (hp : 1 ≤ p) (hp3 : p ≤ 3)
    (L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)))
    (hL : L.rank =
      finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)))) :
    ∃ k, {j | ∀ z ∈ (L : Set (Option (Bool × Fin 4) → ℝ)), z j = 0} = {k} := by
  have hmin := minimal_isPosCircuit_depCoord_iff_stackedPrismInc hF h0 ev e hinc
  -- a two-element set `{i, k}` is the missing set of `u`, in the form of the finite facts
  have hpair : ∀ u i k, ({i, k} : Set (Option (Bool × Fin 4))) = {j | ¬ stackedPrismInc p u j} ↔
      ∀ j, ¬ stackedPrismInc p u j ↔ j = i ∨ j = k := fun u i k ↦ by
    simp only [Set.ext_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
    exact forall_congr' fun _ ↦ Iff.comm
  refine exists_zeroSet_eq_singleton_of_facet e hF h0 ?_ ?_ ?_ ?_ L hL
  · simp [hd]
  · intro i hi
    obtain ⟨v, hv, hvi⟩ := (depCoord_eq_zero_iff e hF h0 i).1 hi
    rw [setOf_notMem_eq ev e hinc hv, Set.ext_iff] at hvi
    exact stackedPrismInc_missing_ne_singleton hp hp3 _ i fun j ↦ hvi j
  · intro i k k' hk hk' hki hk'i
    obtain ⟨u, hu⟩ := (hmin _).1 hk
    obtain ⟨u', hu'⟩ := (hmin _).1 hk'
    exact stackedPrismInc_missing_pair_eq hp hp3 u i k hki ((hpair u i k).1 hu) u' k' hk'i
      ((hpair u' i k').1 hu')
  · intro i j hij hi hj
    obtain ⟨u, hui, huj⟩ := stackedPrismInc_exists_missing_of_unmatched hp hp3 i j hij
      (fun k u h ↦ hi k ((hmin _).2 ⟨u, (hpair u i k).2 h⟩))
      (fun k u h ↦ hj k ((hmin _).2 ⟨u, (hpair u j k).2 h⟩))
    exact ⟨_, (hmin _).2 ⟨u, rfl⟩, hui, huj⟩

/-- Step 3: if `dim W = 4`
and `1 ≤ p ≤ 3`, every active label `k` (one vanishing on some facet `L` of the dependency body
`K`) is the exact zero set `{k}` of a point of `K`. By Step 2, `z(L) = {k}`; `L` is nonempty since
its rank `dim K₀ = 9 - 4 - 1` is positive, so `exists_mem_zeroSet_eq_of_face` applies. -/
theorem exists_zeroSet_eq_singleton_of_active_stackedPrismInc (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p : ℕ}
    (ev : Option (Fin 4 ⊕ Fin (p + 1)) ≃ extremePoints ℝ F)
    (e : Option (Bool × Fin 4) ≃ {G : Face F // G.rank = finrank ℝ W})
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k)
    (hd : finrank ℝ W = 4) (hp : 1 ≤ p) (hp3 : p ≤ 3) (k : Option (Bool × Fin 4))
    (hk : ∃ L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)),
      L.rank = finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W))) ∧
      ∀ y ∈ (L : Set (Option (Bool × Fin 4) → ℝ)), y k = 0) :
    ∃ z ∈ depBody (fun i ↦ facetNormal F ((e i : Face F) : Set W)), {j | z j = 0} = {k} := by
  obtain ⟨L, hL, hLk⟩ := hk
  obtain ⟨k', hk'⟩ := exists_zeroSet_eq_singleton_of_stackedPrismInc hF h0 ev e hinc hd hp hp3 L hL
  have hkk' : k ∈ ({k'} : Set (Option (Bool × Fin 4))) := by
    rw [← hk']
    exact hLk
  rw [mem_singleton_iff.1 hkk']
  have hne : (L : Set (Option (Bool × Fin 4) → ℝ)).Nonempty := by
    obtain ⟨q, hq, hpos⟩ := exists_pos_mem_depBody e hF h0
    have hdim := finrank_depDir_add e hF h0
    rw [vectorSpan_depBody hq hpos] at hL
    simp only [hd, Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin] at hdim
    rw [← ne_empty_iff_nonempty]
    intro hemp
    have := (Face.rank_eq_zero_iff L).2 hemp
    omega
  obtain ⟨z, hzL, hz⟩ := exists_mem_zeroSet_eq_of_face _ L hne
  exact ⟨z, L.isFaceOf.isExtreme.subset hzL, hz.trans hk'⟩

/-- Step 3: every active label `k` lies in
the missing set of some vertex label `u` all of whose labels are active. The coordinate normals of
the active labels positively span `K₀*` (`exists_nonneg_sum_depCoord_active`), so `k` lies in a
minimal positive circuit of the active subfamily (`exists_minimal_isPosCircuit_mem`), which is a
minimal positive circuit of the whole family (`minimal_isPosCircuit_image_val`), hence a missing
set by Step 2. -/
theorem exists_missing_subset_active_stackedPrismInc (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p : ℕ}
    (ev : Option (Fin 4 ⊕ Fin (p + 1)) ≃ extremePoints ℝ F)
    (e : Option (Bool × Fin 4) ≃ {G : Face F // G.rank = finrank ℝ W})
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face F) : Set W) ↔ stackedPrismInc p u k)
    (k : Option (Bool × Fin 4))
    (hk : ∃ L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)),
      L.rank = finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W))) ∧
      ∀ y ∈ (L : Set (Option (Bool × Fin 4) → ℝ)), y k = 0) :
    ∃ u, ¬ stackedPrismInc p u k ∧ ∀ j, ¬ stackedPrismInc p u j →
      ∃ L : Face (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W)),
        L.rank =
          finrank ℝ (vectorSpan ℝ (depBody fun i ↦ facetNormal F ((e i : Face F) : Set W))) ∧
        ∀ y ∈ (L : Set (Option (Bool × Fin 4) → ℝ)), y j = 0 := by
  classical
  set ν : Option (Bool × Fin 4) → Module.Dual ℝ W :=
    fun i ↦ facetNormal F ((e i : Face F) : Set W) with hν
  set s : Set (Option (Bool × Fin 4)) := {j | ∃ L : Face (depBody ν),
    L.rank = finrank ℝ (vectorSpan ℝ (depBody ν)) ∧
    ∀ y ∈ (L : Set (Option (Bool × Fin 4) → ℝ)), y j = 0} with hs
  -- the coordinate normals of the active labels positively span `K₀*`
  have hspan : ∀ φ : Module.Dual ℝ (depDir ν), ∃ c : s → ℝ, (∀ i, 0 ≤ c i) ∧
      φ = ∑ i, c i • (fun i : s ↦ depCoord ν i) i := by
    intro φ
    obtain ⟨c, hc0, hcs, hφ⟩ := exists_nonneg_sum_depCoord_active e hF h0 φ
    refine ⟨fun i ↦ c i, fun i ↦ hc0 i, ?_⟩
    rw [hφ]
    exact Finset.sum_congr_set s _ _ (fun _ _ ↦ rfl) fun j hj ↦ by
      by_cases hcj : c j = 0
      · rw [hcj, zero_smul]
      · exact absurd (hcs j hcj) hj
  obtain ⟨S, hS, hkS⟩ := exists_minimal_isPosCircuit_mem hspan ⟨k, hk⟩
  obtain ⟨u, hu⟩ :=
    (minimal_isPosCircuit_depCoord_iff_stackedPrismInc hF h0 ev e hinc _).1
      (minimal_isPosCircuit_image_val hS)
  refine ⟨u, ?_, fun j hj ↦ ?_⟩
  · have : k ∈ Subtype.val '' S := ⟨_, hkS, rfl⟩
    rw [hu] at this
    exact this
  · have : j ∈ Subtype.val '' S := by
      rw [hu]
      exact hj
    obtain ⟨⟨j', hj'⟩, -, rfl⟩ := this
    exact hj'

end PolytopeSet

end KalaiD5

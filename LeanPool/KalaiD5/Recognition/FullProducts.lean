/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.Geometry.SimplexProductType
public import LeanPool.KalaiD5.LocalGeometry.ExactZeroSets
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicCore
public import LeanPool.KalaiD5.LocalGeometry.MissingFacets

/-!
# The dependency body of a product of two simplices

In the setting (S), with the facets indexed by `e : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G // G.rank =
finrank ℝ W}` and a vertex map `ω` with the incidence `ω (i, j) ∉ e k ↔ k = inl i ∨ k = inr j`
(the conclusion of `exists_facetEquiv_of_combEquiv_simplexModel_prod`), and `ν k = facetNormal F
(e k)`:

* `exists_mem_depDir_sign` (a): `depDir ν` contains `τ` positive on the `inl` group and negative
  on the `inr` group;
* `exists_zeroSet_eq_inl`, `exists_zeroSet_eq_inr` (b): some point of `depBody ν` has zero set
  `inl '' S`, respectively `inr '' S`, with `S` nonempty.

No dimension hypothesis is taken: `depDir ν ≠ ⊥` follows from `finrank W ≤ p + q`
(`finrank_le_natCard_facets_mem` at the vertex `ω (0, 0)`, which lies in exactly `p + q` facets)
and `finrank_depDir_add`. The sign argument: every `τ ∈ depDir ν`
satisfies `∑ k, (1 - ν k v) τ k = 0` for each vertex `v` (`sum_smul_depCoord_eq_zero_iff`), and
`1 - ν k v > 0` exactly off the facets through `v`. The map `ω` is taken as a function; its
bijectivity is not used.

# Full products of two simplices, bound form

* `card_disjoint_nonempty_pairs`: `U_j = 3 ^ j - 2 ^ (j + 1) + 1`.
* `PolytopeSet.le_faceCount_sub_self_of_combEquiv_simplexModel_prod` (Steps 3-4): in the setting
  (S), `(U_r + 1) (U_s + 1) ≤ s(F - F)` for `F` of type `Δ_p × Δ_q`, `r = p + 1`, `s = q + 1`.
  The families (i)-(iii) of pairs `(A_{IJ}, A_{I'J'})` inject into the subtype of
  `faceCount_sub_self_eq_one_add_natCard_exists_mem_depBody`. That `A_{IJ} ≠ F` when `I` or `J` is
  not full is derived from the missing sets (`A_{IJ}` lies in a facet, which misses the core point
  `0`).
* `CentralAt.le_faceCount_of_isFullFacet_of_combEquiv_simplexModel_prod`: `s(Q) = 2 s(F) + s(F - F)`
  in intrinsic coordinates.
* `CentralAt.two_hundred_forty_three_le_faceCount_of_combEquiv_three_one`,
  `CentralAt.two_hundred_sixty_seven_le_faceCount_of_combEquiv_two_two`: the values `243` and
  `267`. No dimension hypothesis is taken.
-/

@[expose] public section

open Module Set Pointwise

namespace KalaiD5

namespace PolytopeSet

section Generic

variable {ι : Type*} [Fintype ι]

/-- Moving from a strictly positive point `p` of the dependency body along a direction `τ ∈ K₀`
that is positive on the nonempty set `P` and negative off it reaches a point of the body that
vanishes somewhere on `P` and nowhere off `P`. -/
private theorem exists_mem_depBody_zero_subset {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ν : ι → V} {p τ : ι → ℝ} (hp : p ∈ depBody ν) (hpos : ∀ k, 0 < p k) (hτ : τ ∈ depDir ν)
    {P : ι → Prop} (hP : ∃ k, P k) (hτP : ∀ k, P k → 0 < τ k) (hτN : ∀ k, ¬ P k → τ k < 0) :
    ∃ z ∈ depBody ν, (∃ k, P k ∧ z k = 0) ∧ ∀ k, z k = 0 → P k := by
  classical
  obtain ⟨k0, hk0⟩ := hP
  obtain ⟨k1, hk1, hmin⟩ := Finset.exists_min_image (Finset.univ.filter P)
    (fun k ↦ p k / τ k) ⟨k0, by simpa using hk0⟩
  have hPk1 : P k1 := by simpa using hk1
  set σ : ℝ := p k1 / τ k1 with hσ
  have hσpos : 0 < σ := div_pos (hpos k1) (hτP k1 hPk1)
  have hle : ∀ k, P k → σ * τ k ≤ p k := fun k hk ↦ by
    have := hmin k (by simpa using hk)
    rw [le_div_iff₀ (hτP k hk)] at this
    linarith
  rw [mem_depDir_iff] at hτ
  refine ⟨p - σ • τ, ⟨fun k ↦ ?_, ?_, ?_⟩, ⟨k1, hPk1, ?_⟩, fun k hk ↦ ?_⟩
  · by_cases hk : P k
    · simpa [sub_nonneg] using hle k hk
    · have := hτN k hk
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hpos k]
  · simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, smul_eq_mul,
      mul_smul, ← Finset.smul_sum, hp.2.1, hτ.1, smul_zero, sub_zero]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hp.2.2, hτ.2, mul_zero, sub_zero]
  · have := (hτP k1 hPk1).ne'
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hσ]
    field_simp
    ring
  · by_contra hPk
    have := hτN k hPk
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk
    nlinarith [hpos k]

end Generic

section SimplexProduct

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}
  {p q : ℕ} (e : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = finrank ℝ W})

/-- A vertex `v` lies in the facet `e k` iff the facet normal `ν k` takes the value `1` at `v`, and
otherwise `ν k v < 1`. -/
private theorem facetNormal_lt_one_iff (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {x : W} (hx : x ∈ F) (k : Fin (p + 1) ⊕ Fin
      (q + 1)) :
    x ∉ ((e k : Face F) : Set W) ↔ facetNormal F ((e k : Face F) : Set W) x < 1 := by
  have hG := coe_eq_setOf_facetNormal hF h0 (e k).property
  have hle := facetNormal_le_one hF h0 (e k).property x hx
  rw [lt_iff_le_and_ne, and_iff_right hle]
  constructor
  · intro h h1
    exact h (hG.superset ⟨hx, h1⟩)
  · intro h hmem
    exact h (hG.subset hmem).2

/-- The vertex `ω (0, 0)` lies in exactly `p + q` of the `p + q + 2` facets, so `finrank W ≤ p + q`
and the direction space `K₀` is nontrivial. -/
private theorem exists_ne_zero_mem_depDir (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {ω : Fin (p + 1) × Fin (q + 1) → Set.extremePoints ℝ F}
    (hρω : ∀ i j k, (ω (i, j) : W) ∉ ((e k : Face F) : Set W) ↔ k = Sum.inl i ∨ k = Sum.inr j) :
    ∃ τ ∈ depDir fun k ↦ facetNormal F ((e k : Face F) : Set W), τ ≠ 0 := by
  classical
  have hfin : finrank ℝ (vectorSpan ℝ F) = finrank ℝ W := by
    rw [vectorSpan_eq_top_of_core h0, finrank_top]
  have h1 := hF.finrank_le_natCard_facets_mem (ω (0, 0)).property
  rw [hfin] at h1
  have hcount : Nat.card {G : Face F // G.rank = finrank ℝ W ∧ (ω (0, 0) : W) ∈ (G : Set W)} =
      p + q := by
    have hequiv : {G : Face F // G.rank = finrank ℝ W ∧ (ω (0, 0) : W) ∈ (G : Set W)} ≃
        {k : Fin (p + 1) ⊕ Fin (q + 1) // ¬ (k = Sum.inl 0 ∨ k = Sum.inr 0)} :=
      ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
        (e.symm.subtypeEquiv (p := fun x : {G : Face F // G.rank = finrank ℝ W} ↦
          (ω (0, 0) : W) ∈ ((x : Face F) : Set W))
          (q := fun k ↦ ¬ (k = Sum.inl 0 ∨ k = Sum.inr 0)) fun x ↦ by
            rw [← hρω 0 0 (e.symm x), Equiv.apply_symm_apply]; exact not_not.symm))
    rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : Finset.univ.filter (fun k : Fin (p + 1) ⊕ Fin (q + 1) ↦
        ¬ (k = Sum.inl 0 ∨ k = Sum.inr 0)) = Finset.univ \ {Sum.inl 0, Sum.inr 0} := by
      ext k
      simp
    rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_sum, Finset.card_pair (by simp)]
    simp only [Fintype.card_fin]
    omega
  have h2 := finrank_depDir_add e hF h0
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h2
  rw [hcount] at h1
  have hpos : 0 < finrank ℝ (depDir fun k ↦ facetNormal F ((e k : Face F) : Set W)) := by omega
  obtain ⟨τ, hτ, hne⟩ := Submodule.ne_bot_iff _ |>.1
    (fun h ↦ hpos.ne' (by rw [h]; simp) : depDir (fun k ↦ facetNormal F ((e k : Face F) : Set
      W)) ≠ ⊥)
  exact ⟨τ, hτ, hne⟩

/-- Every `τ ∈ K₀` satisfies `a τ (inl i) + b τ (inr j) = 0` with `a, b > 0`: the identity
`∑ k, (1 - ν k v) τ k = 0` at `v = ω (i, j)`, where `1 - ν k v` is zero off the two facets
`e (inl i)`, `e (inr j)` missing `v`, and positive on them. -/
private theorem exists_pos_mul_add_mul_eq_zero (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {ω : Fin (p + 1) × Fin (q + 1) → Set.extremePoints ℝ F}
    (hρω : ∀ i j k, (ω (i, j) : W) ∉ ((e k : Face F) : Set W) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    {τ : Fin (p + 1) ⊕ Fin (q + 1) → ℝ}
    (hτ : τ ∈ depDir fun k ↦ facetNormal F ((e k : Face F) : Set W))
    (i : Fin (p + 1)) (j : Fin (q + 1)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * τ (Sum.inl i) + b * τ (Sum.inr j) = 0 := by
  classical
  set ν : Fin (p + 1) ⊕ Fin (q + 1) → Module.Dual ℝ W :=
    fun k ↦ facetNormal F ((e k : Face F) : Set W) with hν
  have hv : (ω (i, j) : W) ∈ F := extremePoints_subset (ω (i, j)).property
  have hdep : ∑ k, (1 - ν k (ω (i, j) : W)) • depCoord ν k = 0 :=
    (sum_smul_depCoord_eq_zero_iff ν _).2 ⟨-(ω (i, j) : W), 1, fun k ↦ by simp [sub_eq_add_neg]⟩
  have hsum : ∑ k, (1 - ν k (ω (i, j) : W)) * τ k = 0 := by
    have := congrArg (fun f : Module.Dual ℝ (depDir ν) ↦ f ⟨τ, hτ⟩) hdep
    simpa [LinearMap.sum_apply] using this
  have hlt : ∀ k, k = Sum.inl i ∨ k = Sum.inr j → 0 < 1 - ν k (ω (i, j) : W) := fun k hk ↦
    sub_pos.2 ((facetNormal_lt_one_iff e hF h0 hv k).1 ((hρω i j k).2 hk))
  rw [Finset.sum_eq_add (Sum.inl i) (Sum.inr j) (by simp) ?_ (by simp) (by simp)] at hsum
  · exact ⟨_, _, hlt _ (Or.inl rfl), hlt _ (Or.inr rfl), hsum⟩
  · intro k _ hk
    have hmem : (ω (i, j) : W) ∈ ((e k : Face F) : Set W) := by
      by_contra h
      rcases (hρω i j k).1 h with rfl | rfl <;> simp at hk
    have h1 := (coe_eq_setOf_facetNormal hF h0 (e k).property).subset hmem
    simp [hν, h1.2]

/-- A real-number sign argument: if `s i * t j < 0` for all `i, j`, then after possibly replacing
`(s, t)` by `(-s, -t)`, all `s i` are positive and all `t j` negative. -/
private theorem exists_sign_of_mul_neg {m n : ℕ} {s : Fin (m + 1) → ℝ} {t : Fin (n + 1) → ℝ}
    (h : ∀ i j, s i * t j < 0) :
    (∀ i, 0 < s i) ∧ (∀ j, t j < 0) ∨ (∀ i, s i < 0) ∧ (∀ j, 0 < t j) := by
  rcases lt_or_gt_of_ne (show s 0 ≠ 0 from fun h0 ↦ by simpa [h0] using h 0 0) with hs | hs
  · refine Or.inr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have ht : 0 < t 0 := by nlinarith [h 0 0]
      nlinarith [h i 0]
    · nlinarith [h 0 j]
  · refine Or.inl ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have ht : t 0 < 0 := by nlinarith [h 0 0]
      nlinarith [h i 0]
    · nlinarith [h 0 j]

/-- In the setting (S) with facets indexed by
`Fin (p + 1) ⊕ Fin (q + 1)` and the incidence `hρω` of
`exists_facetEquiv_of_combEquiv_simplexModel_prod`, the direction space `K₀` of the dependency
body contains `τ` with `τ (inl i) > 0` and `τ (inr j) < 0` for all `i, j`. No dimension hypothesis
is needed: `K₀ ≠ 0` by `finrank_depDir_add` and `finrank_le_natCard_facets_mem`. -/
theorem exists_mem_depDir_sign {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {F : Set W} (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p q : ℕ}
    (e : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = finrank ℝ W})
    {ω : Fin (p + 1) × Fin (q + 1) → Set.extremePoints ℝ F}
    (hρω : ∀ i j k, (ω (i, j) : W) ∉ ((e k : Face F) : Set W) ↔ k = Sum.inl i ∨ k = Sum.inr j) :
    ∃ τ ∈ depDir fun k ↦ facetNormal F ((e k : Face F) : Set W),
      (∀ i, 0 < τ (Sum.inl i)) ∧ ∀ j, τ (Sum.inr j) < 0 := by
  obtain ⟨τ, hτ, hne⟩ := exists_ne_zero_mem_depDir e hF h0 hρω
  have key := exists_pos_mul_add_mul_eq_zero e hF h0 hρω hτ
  -- the two groups vanish together, hence not at all
  have hl : ∀ i j, τ (Sum.inl i) = 0 → τ (Sum.inr j) = 0 := fun i j hi ↦ by
    obtain ⟨a, b, -, hb, hab⟩ := key i j
    rw [hi, mul_zero, zero_add] at hab
    exact (mul_eq_zero.1 hab).resolve_left hb.ne'
  have hr : ∀ i j, τ (Sum.inr j) = 0 → τ (Sum.inl i) = 0 := fun i j hj ↦ by
    obtain ⟨a, b, ha, -, hab⟩ := key i j
    rw [hj, mul_zero, add_zero] at hab
    exact (mul_eq_zero.1 hab).resolve_left ha.ne'
  have hl0 : ∀ i, τ (Sum.inl i) ≠ 0 := fun i hi ↦ hne (by
    ext k
    rcases k with i' | j
    · exact hr i' 0 (hl i 0 hi)
    · exact hl i j hi)
  have hr0 : ∀ j, τ (Sum.inr j) ≠ 0 := fun j hj ↦ hne (by
    ext k
    rcases k with i | j'
    · exact hr i j hj
    · exact hl 0 j' (hr 0 j hj))
  have hst : ∀ i j, τ (Sum.inl i) * τ (Sum.inr j) < 0 := fun i j ↦ by
    obtain ⟨a, b, ha, hb, hab⟩ := key i j
    have hsq := mul_pos hb (mul_self_pos.2 (hr0 j))
    by_contra hnn
    replace hnn := not_lt.1 hnn
    nlinarith [mul_nonneg ha.le hnn, congrArg (· * τ (Sum.inr j)) hab]
  rcases exists_sign_of_mul_neg hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨τ, hτ, h1, h2⟩
  · exact ⟨-τ, (depDir _).neg_mem hτ, fun i ↦ by simpa using h1 i, fun j ↦ by simpa using h2 j⟩

/-- First group: the dependency body contains a point whose
exact zero set is `inl '' S` for a nonempty `S ⊆ Fin (p + 1)`. -/
theorem exists_zeroSet_eq_inl {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {F : Set W} (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p q : ℕ}
    (e : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = finrank ℝ W})
    {ω : Fin (p + 1) × Fin (q + 1) → Set.extremePoints ℝ F}
    (hρω : ∀ i j k, (ω (i, j) : W) ∉ ((e k : Face F) : Set W) ↔ k = Sum.inl i ∨ k = Sum.inr j) :
    ∃ S : Finset (Fin (p + 1)), S.Nonempty ∧
      ∃ z ∈ depBody fun k ↦ facetNormal F ((e k : Face F) : Set W),
        {k | z k = 0} = Sum.inl '' (S : Set (Fin (p + 1))) := by
  classical
  obtain ⟨τ, hτ, hτl, hτr⟩ := exists_mem_depDir_sign hF h0 e hρω
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  obtain ⟨z, hz, ⟨k, hk, hzk⟩, hzP⟩ := exists_mem_depBody_zero_subset hp hpos hτ
    (P := fun k ↦ k.isLeft = true) (by exact ⟨Sum.inl 0, rfl⟩)
    (fun k hk ↦ by rcases k with i | j <;> simp_all)
    (fun k hk ↦ by rcases k with i | j <;> simp_all)
  have hne : ∃ i, z (Sum.inl i) = 0 := by
    rcases k with i | j
    · exact ⟨i, hzk⟩
    · simp at hk
  refine ⟨Finset.univ.filter fun i ↦ z (Sum.inl i) = 0, ?_, z, hz, ?_⟩
  · obtain ⟨i, hi⟩ := hne
    exact ⟨i, by simpa using hi⟩
  · ext k
    rcases k with i | j
    · simp
    · simp only [mem_ofPred_eq, mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by simpa using hzP _ h, fun ⟨_, _, h⟩ ↦ by simp at h⟩

/-- Second group: the dependency body contains a point whose
exact zero set is `inr '' S` for a nonempty `S ⊆ Fin (q + 1)`. -/
theorem exists_zeroSet_eq_inr {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {F : Set W} (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p q : ℕ}
    (e : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = finrank ℝ W})
    {ω : Fin (p + 1) × Fin (q + 1) → Set.extremePoints ℝ F}
    (hρω : ∀ i j k, (ω (i, j) : W) ∉ ((e k : Face F) : Set W) ↔ k = Sum.inl i ∨ k = Sum.inr j) :
    ∃ S : Finset (Fin (q + 1)), S.Nonempty ∧
      ∃ z ∈ depBody fun k ↦ facetNormal F ((e k : Face F) : Set W),
        {k | z k = 0} = Sum.inr '' (S : Set (Fin (q + 1))) := by
  classical
  obtain ⟨τ, hτ, hτl, hτr⟩ := exists_mem_depDir_sign hF h0 e hρω
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  obtain ⟨z, hz, ⟨k, hk, hzk⟩, hzP⟩ := exists_mem_depBody_zero_subset hp hpos
    ((depDir _).neg_mem hτ)
    (P := fun k ↦ k.isRight = true) (by exact ⟨Sum.inr 0, rfl⟩)
    (fun k hk ↦ by rcases k with i | j <;> simp_all)
    (fun k hk ↦ by rcases k with i | j <;> simp_all)
  have hne : ∃ j, z (Sum.inr j) = 0 := by
    rcases k with i | j
    · simp at hk
    · exact ⟨j, hzk⟩
  refine ⟨Finset.univ.filter fun j ↦ z (Sum.inr j) = 0, ?_, z, hz, ?_⟩
  · obtain ⟨j, hj⟩ := hne
    exact ⟨j, by simpa using hj⟩
  · ext k
    rcases k with i | j
    · simp only [mem_ofPred_eq, mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by simpa using hzP _ h, fun ⟨_, _, h⟩ ↦ by simp at h⟩
    · simp

end SimplexProduct

end PolytopeSet

section DisjointPairs

open Finset (univ)

/-- Ordered pairs of disjoint subsets of `α` correspond to maps `α → Fin 3` (first, second,
neither). -/
private def disjointPairsEquiv (α : Type*) [Fintype α] [DecidableEq α] :
    {IJ : Finset α × Finset α // Disjoint IJ.1 IJ.2} ≃ (α → Fin 3) where
  toFun IJ a := if a ∈ IJ.val.1 then 1 else if a ∈ IJ.val.2 then 2 else 0
  invFun f := ⟨(univ.filter (f · = 1), univ.filter (f · = 2)), by
    rw [Finset.disjoint_filter]; intro a _ h; rw [h]; decide⟩
  left_inv := by
    rintro ⟨⟨I, J⟩, h⟩
    refine Subtype.ext (Prod.ext (Finset.ext fun a ↦ ?_) (Finset.ext fun a ↦ ?_)) <;>
    · have hIJ : a ∈ I → a ∉ J := fun h' ↦ Finset.disjoint_left.1 h h'
      by_cases hI : a ∈ I <;> by_cases hJ : a ∈ J <;> simp_all
  right_inv f := by
    funext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize f a = x
    fin_cases x <;> simp

/-- A `j`-element set has `U_j = 3 ^ j - 2 ^ (j + 1) + 1` ordered
pairs of disjoint nonempty subsets (in `ℤ`). Inclusion-exclusion on the `3 ^ j` ordered pairs of
disjoint subsets: `2 ^ j` have the first empty, `2 ^ j` the second, and one both. -/
theorem card_disjoint_nonempty_pairs (j : ℕ) :
    (((Finset.univ : Finset (Finset (Fin j) × Finset (Fin j))).filter fun IJ ↦
      IJ.1.Nonempty ∧ IJ.2.Nonempty ∧ Disjoint IJ.1 IJ.2).card : ℤ) = 3 ^ j - 2 ^ (j + 1) + 1 := by
  set D := (Finset.univ : Finset (Finset (Fin j) × Finset (Fin j))).filter fun IJ ↦
    Disjoint IJ.1 IJ.2
  have hD : D.card = 3 ^ j := by
    rw [← Fintype.card_subtype, Fintype.card_congr (disjointPairsEquiv _), Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not (s := D)
    fun IJ ↦ IJ.1.Nonempty ∧ IJ.2.Nonempty
  have h1 : D.filter (fun IJ ↦ IJ.1.Nonempty ∧ IJ.2.Nonempty) =
      (Finset.univ : Finset (Finset (Fin j) × Finset (Fin j))).filter fun IJ ↦
        IJ.1.Nonempty ∧ IJ.2.Nonempty ∧ Disjoint IJ.1 IJ.2 := by
    rw [Finset.filter_filter]
    congr 1
    ext
    tauto
  -- the pairs with an empty member are disjoint
  have h2 : D.filter (fun IJ ↦ ¬ (IJ.1.Nonempty ∧ IJ.2.Nonempty)) =
      univ.filter (fun IJ : Finset (Fin j) × Finset (Fin j) ↦ IJ.1 = ∅) ∪
        univ.filter (fun IJ : Finset (Fin j) × Finset (Fin j) ↦ IJ.2 = ∅) := by
    ext ⟨I, J⟩
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_and_or,
      Finset.not_nonempty_iff_eq_empty]
    constructor
    · exact fun h ↦ h.2
    · rintro (rfl | rfl) <;> simp
  have h3 := Finset.card_union_add_card_inter
    (univ.filter (fun IJ : Finset (Fin j) × Finset (Fin j) ↦ IJ.1 = ∅))
    (univ.filter (fun IJ : Finset (Fin j) × Finset (Fin j) ↦ IJ.2 = ∅))
  rw [← Finset.filter_and] at h3
  have hA : (univ.filter (fun IJ : Finset (Fin j) × Finset (Fin j) ↦ IJ.1 = ∅)).card = 2 ^ j := by
    rw [show univ.filter (fun IJ : Finset (Fin j) × Finset (Fin j) ↦ IJ.1 = ∅) =
      {∅} ×ˢ Finset.univ by
      ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, and_true], Finset.card_product]
    simp
  have hB : (univ.filter (fun IJ : Finset (Fin j) × Finset (Fin j) ↦ IJ.2 = ∅)).card = 2 ^ j := by
    rw [show univ.filter (fun IJ : Finset (Fin j) × Finset (Fin j) ↦ IJ.2 = ∅) =
      Finset.univ ×ˢ {∅} by
      ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton], Finset.card_product]
    simp
  have hC : (univ.filter (fun IJ : Finset (Fin j) × Finset (Fin j) ↦
      IJ.1 = ∅ ∧ IJ.2 = ∅)).card = 1 := by
    rw [show univ.filter (fun IJ : Finset (Fin j) × Finset (Fin j) ↦ IJ.1 = ∅ ∧ IJ.2 = ∅) =
      {(∅, ∅)} by ext ⟨I, J⟩; simp]
    simp
  rw [h1, h2, hD] at hsplit
  rw [hA, hB, hC] at h3
  have : (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j := by ring
  zify at hsplit h3
  rw [this]
  linarith

/-- Ordered pairs of disjoint nonempty subsets of `Fin j`, as a type. -/
abbrev DisjointNonemptyPairs (j : ℕ) : Type :=
  {IJ : Finset (Fin j) × Finset (Fin j) // IJ.1.Nonempty ∧ IJ.2.Nonempty ∧ Disjoint IJ.1 IJ.2}

/-- The type `DisjointNonemptyPairs j` has `U_j = 3 ^ j - 2 ^ (j + 1) + 1` elements. -/
theorem natCard_disjointNonemptyPairs (j : ℕ) :
    (Nat.card (DisjointNonemptyPairs j) : ℤ) = 3 ^ j - 2 ^ (j + 1) + 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert card_disjoint_nonempty_pairs j

/-- The index data of the three families (i)-(iii) in the count of the full simplex product:
a quadruple `((I, J), (I', J'))` standing for the pair of faces `(A_{IJ}, A_{I'J'})`. -/
def productPairIndices {m n : ℕ} (S : Finset (Fin m)) (S' : Finset (Fin n)) :
    (DisjointNonemptyPairs m × DisjointNonemptyPairs n) ⊕
        (DisjointNonemptyPairs n ⊕ DisjointNonemptyPairs m) →
      (Finset (Fin m) × Finset (Fin n)) × (Finset (Fin m) × Finset (Fin n))
  | .inl (a, b) => ((a.val.1, b.val.1), (a.val.2, b.val.2))
  | .inr (.inl b) => ((S, b.val.1), (S, b.val.2))
  | .inr (.inr a) => ((a.val.1, S'), (a.val.2, S'))

/-- The three families are injective with pairwise disjoint images, since `S` and `S'` are
nonempty and so not disjoint from themselves. -/
theorem productPairIndices_injective {m n : ℕ} {S : Finset (Fin m)} {S' : Finset (Fin n)}
    (hS : S.Nonempty) (hS' : S'.Nonempty) : Function.Injective (productPairIndices S S') := by
  have hSS : ¬ Disjoint S S := by simpa using hS.ne_empty
  have hSS' : ¬ Disjoint S' S' := by simpa using hS'.ne_empty
  rintro (⟨⟨⟨I, I'⟩, hI⟩, ⟨⟨J, J'⟩, hJ⟩⟩ | ⟨⟨J, J'⟩, hJ⟩ | ⟨⟨I, I'⟩, hI⟩)
    (⟨⟨⟨K, K'⟩, hK⟩, ⟨⟨L, L'⟩, hL⟩⟩ | ⟨⟨L, L'⟩, hL⟩ | ⟨⟨K, K'⟩, hK⟩) h <;>
    simp only [productPairIndices, Prod.mk.injEq] at h <;> obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h <;>
    subst_vars <;> first | rfl | (exfalso; dsimp only at *; simp_all)

/-- Each quadruple of `productPairIndices` has nonempty index sets, neither pair is full (some
index lies outside `R_I ∪ C_J`), and the intersection `(I ∩ I', J ∩ J')` is `(∅, ∅)`, `(S, ∅)` or
`(∅, S')`. -/
theorem productPairIndices_spec {m n : ℕ} {S : Finset (Fin m)} {S' : Finset (Fin n)}
    (hS : S.Nonempty) (hS' : S'.Nonempty)
    (x : (DisjointNonemptyPairs m × DisjointNonemptyPairs n) ⊕
      (DisjointNonemptyPairs n ⊕ DisjointNonemptyPairs m)) :
    let IJ := (productPairIndices S S' x).1
    let IJ' := (productPairIndices S S' x).2
    (IJ.1.Nonempty ∧ IJ.2.Nonempty) ∧ (IJ'.1.Nonempty ∧ IJ'.2.Nonempty) ∧
      (∃ k, k ∉ Sum.inl '' (IJ.1 : Set (Fin m)) ∪ Sum.inr '' (IJ.2 : Set (Fin n))) ∧
      (∃ k, k ∉ Sum.inl '' (IJ'.1 : Set (Fin m)) ∪ Sum.inr '' (IJ'.2 : Set (Fin n))) ∧
      (IJ.1 ∩ IJ'.1 = ∅ ∧ IJ.2 ∩ IJ'.2 = ∅ ∨ IJ.1 ∩ IJ'.1 = S ∧ IJ.2 ∩ IJ'.2 = ∅ ∨
        IJ.1 ∩ IJ'.1 = ∅ ∧ IJ.2 ∩ IJ'.2 = S') := by
  rcases x with ⟨⟨⟨I, I'⟩, hI, hI', hII⟩, ⟨⟨J, J'⟩, hJ, hJ', hJJ⟩⟩ | ⟨⟨J, J'⟩, hJ, hJ', hJJ⟩ |
    ⟨⟨I, I'⟩, hI, hI', hII⟩ <;> dsimp only [productPairIndices] at *
  · obtain ⟨i, hi⟩ := hI
    obtain ⟨i', hi'⟩ := hI'
    refine ⟨⟨⟨i, hi⟩, hJ⟩, ⟨⟨i', hi'⟩, hJ'⟩, ⟨Sum.inl i', ?_⟩, ⟨Sum.inl i, ?_⟩,
      Or.inl ⟨Finset.disjoint_iff_inter_eq_empty.1 hII, Finset.disjoint_iff_inter_eq_empty.1 hJJ⟩⟩
    · simpa using Finset.disjoint_right.1 hII hi'
    · simpa using Finset.disjoint_left.1 hII hi
  · obtain ⟨j, hj⟩ := hJ
    obtain ⟨j', hj'⟩ := hJ'
    refine ⟨⟨hS, ⟨j, hj⟩⟩, ⟨hS, ⟨j', hj'⟩⟩, ⟨Sum.inr j', ?_⟩, ⟨Sum.inr j, ?_⟩,
      Or.inr (Or.inl ⟨Finset.inter_self S, Finset.disjoint_iff_inter_eq_empty.1 hJJ⟩)⟩
    · simpa using Finset.disjoint_right.1 hJJ hj'
    · simpa using Finset.disjoint_left.1 hJJ hj
  · obtain ⟨i, hi⟩ := hI
    obtain ⟨i', hi'⟩ := hI'
    refine ⟨⟨⟨i, hi⟩, hS'⟩, ⟨⟨i', hi'⟩, hS'⟩, ⟨Sum.inl i', ?_⟩, ⟨Sum.inl i, ?_⟩,
      Or.inr (Or.inr ⟨Finset.disjoint_iff_inter_eq_empty.1 hII, Finset.inter_self S'⟩)⟩
    · simpa using Finset.disjoint_right.1 hII hi'
    · simpa using Finset.disjoint_left.1 hII hi

/-- `(R_I ∪ C_J) ∩ (R_{I'} ∪ C_{J'}) = R_{I ∩ I'} ∪ C_{J ∩ J'}`. -/
theorem inter_image_inl_union_image_inr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I I' : Finset α) (J J' : Finset β) :
    (Sum.inl '' (I : Set α) ∪ Sum.inr '' (J : Set β)) ∩
        (Sum.inl '' (I' : Set α) ∪ Sum.inr '' (J' : Set β)) =
      Sum.inl '' ((I ∩ I' : Finset α) : Set α) ∪ Sum.inr '' ((J ∩ J' : Finset β) : Set β) := by
  ext (a | b) <;> simp

/-- `R_I ∪ C_J` determines `(I, J)`. -/
theorem image_inl_union_image_inr_inj {α β : Type*} {I I' : Finset α} {J J' : Finset β}
    (h : Sum.inl '' (I : Set α) ∪ Sum.inr '' (J : Set β) =
      Sum.inl '' (I' : Set α) ∪ Sum.inr '' (J' : Set β)) :
    I = I' ∧ J = J' := by
  constructor
  · ext i
    simpa using congrArg (Sum.inl i ∈ ·) h
  · ext j
    simpa using congrArg (Sum.inr j ∈ ·) h

end DisjointPairs

namespace PolytopeSet

/-- The lower bound for the full simplex product: in the setting (S), a polytope `F` with core
point `0` of type `Δ_p × Δ_q` (`r = p + 1`, `s = q + 1`) has `s(F - F) ≥ (U_r + 1) (U_s + 1)`,
with `U_r + 1 = 3 ^ (p + 1) - 2 ^ (p + 2) + 2`. By the missing-facets count,
`s(F - F) = 1 + |𝒫|`, and the families (i)-(iii) of pairs `(A_{IJ}, A_{I'J'})` inject into `𝒫`:
their zero-set intersections `∅`, `R_S`, `C_{S'}` are exact zero sets of the dependency body
(`exists_pos_mem_depBody`). A face `A_{IJ}` with `I` or `J`
not full lies in a facet, which misses the core point `0`, so `A_{IJ} ≠ F`. -/
theorem le_faceCount_sub_self_of_combEquiv_simplexModel_prod {W : Type*} [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W} (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hT : CombEquiv F (simplexModel p ×ˢ simplexModel q)) :
    (3 ^ (p + 1) - 2 ^ (p + 2) + 2) * (3 ^ (q + 1) - 2 ^ (q + 2) + 2) ≤
      (faceCount (F - F) : ℤ) := by
  classical
  obtain ⟨hdim, ρ, ω, hρω⟩ := hF.exists_facetEquiv_of_combEquiv_simplexModel_prod hp hq hT
  have hW : finrank ℝ W = p + q := by
    rw [← hdim, vectorSpan_eq_top_of_core h0, finrank_top]
  let e : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = finrank ℝ W} :=
    ρ.trans (Equiv.subtypeEquivRight fun G ↦ by rw [hW])
  have hρω' : ∀ i j k, (ω (i, j) : W) ∉ ((e k : Face F) : Set W) ↔
      k = Sum.inl i ∨ k = Sum.inr j := hρω
  -- the faces `A_{IJ}` (junk values for empty index sets)
  have hA : ∀ IJ : Finset (Fin (p + 1)) × Finset (Fin (q + 1)), ∃ A : Face F,
      IJ.1.Nonempty → IJ.2.Nonempty → (A : Set W).Nonempty ∧
        {k | ¬ (A : Set W) ⊆ ((e k : Face F) : Set W)} =
          Sum.inl '' (IJ.1 : Set (Fin (p + 1))) ∪ Sum.inr '' (IJ.2 : Set (Fin (q + 1))) := by
    intro IJ
    by_cases h : IJ.1.Nonempty ∧ IJ.2.Nonempty
    · obtain ⟨A, hA⟩ := hF.exists_face_missing_eq hρω h.1 h.2
      exact ⟨A, fun _ _ ↦ hA⟩
    · exact ⟨⟨F, IsFaceOf.self hF.convex⟩, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  choose A hA using hA
  -- a face inside a facet is not `F`: every facet misses the core point `0`
  have hAne : ∀ IJ : Finset (Fin (p + 1)) × Finset (Fin (q + 1)), IJ.1.Nonempty →
      IJ.2.Nonempty →
      (∃ k, k ∉ Sum.inl '' (IJ.1 : Set (Fin (p + 1))) ∪ Sum.inr '' (IJ.2 : Set (Fin (q + 1)))) →
      (A IJ : Set W) ≠ F := by
    rintro IJ h1 h2 ⟨k, hk⟩ hAF
    have hsub : (A IJ : Set W) ⊆ ((e k : Face F) : Set W) := by
      by_contra h
      exact hk (by rw [← (hA IJ h1 h2).2]; exact h)
    rw [hAF] at hsub
    have := (coe_eq_setOf_facetNormal hF h0 (e k).property).subset (hsub (zero_mem_of_core h0))
    simp at this
  -- the zero sets `∅`, `R_S` and `C_{S'}`
  obtain ⟨z0, hz0, hpos⟩ := exists_pos_mem_depBody e hF h0
  obtain ⟨S, hS, zS, hzS, hzSeq⟩ := exists_zeroSet_eq_inl hF h0 e (ω := fun x ↦ ω x) hρω'
  obtain ⟨S', hS', zS', hzS', hzSeq'⟩ := exists_zeroSet_eq_inr hF h0 e (ω := fun x ↦ ω x) hρω'
  -- `A` is injective on pairs of nonempty index sets
  have hAinj : ∀ IJ IJ' : Finset (Fin (p + 1)) × Finset (Fin (q + 1)), IJ.1.Nonempty →
      IJ.2.Nonempty → IJ'.1.Nonempty → IJ'.2.Nonempty → A IJ = A IJ' → IJ = IJ' := by
    intro IJ IJ' h1 h2 h1' h2' hAA
    have := (hA IJ h1 h2).2
    rw [hAA, (hA IJ' h1' h2').2] at this
    obtain ⟨ha, hb⟩ := image_inl_union_image_inr_inj this
    exact Prod.ext ha.symm hb.symm
  have := hF.finite_face
  rw [faceCount_sub_self_eq_one_add_natCard_exists_mem_depBody e hF h0]
  refine le_trans ?_ (Nat.cast_le.2 (Nat.add_le_add_left (Nat.card_le_card_of_injective
    (fun x ↦ ⟨(A (productPairIndices S S' x).1, A (productPairIndices S S' x).2), ?mem⟩)
    ?inj) 1))
  case mem =>
    obtain ⟨⟨h1, h2⟩, ⟨h1', h2'⟩, hk, hk', hcase⟩ := productPairIndices_spec hS hS' x
    refine ⟨⟨(hA _ h1 h2).1, hAne _ h1 h2 hk⟩, ⟨(hA _ h1' h2').1, hAne _ h1' h2' hk'⟩, ?_⟩
    rw [(hA _ h1 h2).2, (hA _ h1' h2').2, inter_image_inl_union_image_inr]
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
    · refine ⟨z0, hz0, ?_⟩
      ext k
      simp [(hpos k).ne']
    · exact ⟨zS, hzS, by simpa using hzSeq⟩
    · exact ⟨zS', hzS', by simpa using hzSeq'⟩
  case inj =>
    intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, ⟨h1', h2'⟩, -⟩ := productPairIndices_spec hS hS' x
    obtain ⟨⟨g1, g2⟩, ⟨g1', g2'⟩, -⟩ := productPairIndices_spec hS hS' y
    exact productPairIndices_injective hS hS' (Prod.ext (hAinj _ _ h1 h2 g1 g2 h.1)
      (hAinj _ _ h1' h2' g1' g2' h.2))
  rw [Nat.card_sum, Nat.card_sum, Nat.card_prod]
  push_cast
  rw [natCard_disjointNonemptyPairs, natCard_disjointNonemptyPairs]
  apply le_of_eq
  ring

end PolytopeSet

section FullFacet

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Full products of two simplices, bound form**.
Let `F` be a full facet of a centred centrally symmetric full-dimensional polytope `Q`, of
type `Δ_p × Δ_q` with `p, q ≥ 1` (`r = p + 1`, `s = q + 1`). Then
`s(Q) ≥ 2 (2 ^ r - 1) (2 ^ s - 1) + (U_r + 1) (U_s + 1)
  = 3 ^ (r + s - 1) + 6 (3 ^ (r - 1) - 2 ^ r + 1) (3 ^ (s - 1) - 2 ^ s + 1)`.
The counts of `F` and `F - F` are taken in intrinsic coordinates with core point `0`. No dimension
hypothesis is taken. -/
theorem CentralAt.le_faceCount_of_isFullFacet_of_combEquiv_simplexModel_prod
    [FiniteDimensional ℝ E] {Q : Set E} (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hT : CombEquiv (F : Set E) (simplexModel p ×ˢ simplexModel q)) :
    3 ^ (p + q + 1) + 6 * (3 ^ p - 2 ^ (p + 1) + 1) * (3 ^ q - 2 ^ (q + 1) + 1) ≤
      (faceCount Q : ℤ) := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  obtain ⟨-, -, ω, -⟩ := hFp.exists_facetEquiv_of_combEquiv_simplexModel_prod hp hq hT
  have hne : (F : Set E).Nonempty := ⟨_, extremePoints_subset (ω (0, 0)).property⟩
  obtain ⟨T, hTinj, himage, hF', h0⟩ := hFp.exists_injective_core_preimage hne
  have hT' : CombEquiv (T ⁻¹' (F : Set E)) (simplexModel p ×ˢ simplexModel q) := by
    have := combEquiv_image_of_injective T hTinj (T ⁻¹' (F : Set E))
    rw [himage] at this
    exact this.trans hT
  have hsF : faceCount (F : Set E) = faceCount (T ⁻¹' (F : Set E)) := by
    conv_lhs => rw [← himage]
    exact faceCount_image_of_injective T hTinj _
  have hsD : faceCount ((F : Set E) - (F : Set E)) =
      faceCount (T ⁻¹' (F : Set E) - T ⁻¹' (F : Set E)) := by
    conv_lhs => rw [← himage]
    exact faceCount_image_sub_image T hTinj _
  have hD := hF'.le_faceCount_sub_self_of_combEquiv_simplexModel_prod h0 hp hq hT'
  have hcount := PolytopeSet.faceCount_of_combEquiv_simplexModel_prod hT'
  rw [hc.faceCount_of_isFullFacet hQ hfull hF, hsF, hsD]
  push_cast
  rw [hcount]
  -- the count of disjoint subset pairs with `r = p + 1`, `s = q + 1`
  have hb : (2 : ℤ) * (2 ^ (p + 1) - 1) * (2 ^ (q + 1) - 1) +
      (3 ^ (p + 1) - 2 ^ (p + 2) + 2) * (3 ^ (q + 1) - 2 ^ (q + 2) + 2) =
      3 ^ (p + q + 1) + 6 * (3 ^ p - 2 ^ (p + 1) + 1) * (3 ^ q - 2 ^ (q + 1) + 1) := by
    ring
  linarith

/-- Bound form: a centred centrally symmetric
full-dimensional polytope with a full facet of type `Δ_3 × I` has at least `243` nonempty faces.
No dimension hypothesis is taken: the facet type forces `dim E = 5`. -/
theorem CentralAt.two_hundred_forty_three_le_faceCount_of_combEquiv_three_one
    [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) {F : Face P} (hF : IsFullFacet F)
    (hT : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) : 243 ≤ faceCount P := by
  have := hc.le_faceCount_of_isFullFacet_of_combEquiv_simplexModel_prod hP hfull hF
    (by norm_num) le_rfl hT
  norm_num at this
  exact_mod_cast this

/-- Bound form: a centred centrally symmetric
full-dimensional polytope with a full facet of type `Δ_2 × Δ_2` has at least `267` nonempty faces.
No dimension hypothesis is taken: the facet type forces `dim E = 5`. -/
theorem CentralAt.two_hundred_sixty_seven_le_faceCount_of_combEquiv_two_two
    [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) {F : Face P} (hF : IsFullFacet F)
    (hT : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) : 267 ≤ faceCount P := by
  have := hc.le_faceCount_of_isFullFacet_of_combEquiv_simplexModel_prod hP hfull hF
    (by norm_num) (by norm_num) hT
  norm_num at this
  exact_mod_cast this

end FullFacet

end KalaiD5

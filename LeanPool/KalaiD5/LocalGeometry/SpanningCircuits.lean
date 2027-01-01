/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.MissingFacets
public import LeanPool.KalaiD5.LocalGeometry.MissingFacetsSpan
public import LeanPool.KalaiD5.LocalGeometry.PositiveCircuits

/-!
# Spanning circuits

General: no dimension-four or dimension-five content.

* `linearIndepOn_of_minimal_isPosCircuit`, `finrank_span_add_one_of_minimal_isPosCircuit`: a proper
  subfamily of a minimal positive circuit `S` is independent, and `S` spans dimension `|S| - 1`.
* Setting (S) of `MissingFacetsSpan.lean` (`ν i = facetNormal F (G i)`, `G i = (e i : Face F)`; the
  affine hull of the dependency body `K` is `depMap ν z = (0, 1)`): `sum_one_sub_mul_eq_one` and
  `pos_of_missing_subset` are (a); `existsUnique_depMap_eq_forall_missing_ne_eq_zero` is (b), via
  the
  generic private lemmas `existsUnique_of_minimal` and `eq_sum_smul_of_forall` (the
  affine-combination identity); `exists_mem_depBody_zeroSet` is (c).
* `PolytopeSet.mem_depBody_of_active_nonneg`: a point of the affine hull of `K` that is nonnegative
  on every active label lies in `K`.

The hypotheses `hcard` (`|Z_v| = dim K₀ + 1`, without subtraction) and `hK` supply no
conclusion; they are checked in the applications.
-/

@[expose] public section

open Module Set

namespace KalaiD5

section Circuits

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] {γ : ι → V}

/-- If `μ ≥ 0` is a positive dependency with support `S`, and `c` is a dependency supported in `S`
and vanishing at some point of `S`, then `μ - θ c`, for the largest `θ` keeping it nonnegative,
is a positive dependency whose support is a positive circuit properly contained in `S`. This is
the proof of (a) below. -/
private theorem exists_isPosCircuit_ssubset {S : Set ι} (hS : IsPosCircuit γ S) {c : ι → ℝ}
    (hc : ∑ i, c i • γ i = 0) (hcS : ∀ i, c i ≠ 0 → i ∈ S) (hne : ∃ i, c i ≠ 0)
    (hj : ∃ j ∈ S, c j = 0) : ∃ S', IsPosCircuit γ S' ∧ S' ⊂ S := by
  classical
  obtain ⟨μ, hμ0, hμS, -, hμ⟩ := hS
  wlog hpos : ∃ i, 0 < c i generalizing c
  · push Not at hpos
    obtain ⟨i, hi⟩ := hne
    refine this (c := -c) (by simp [hc]) (fun i hi ↦ hcS i (by simpa using hi)) ⟨i, by simpa
      using hi⟩
      (by simpa using hj) ⟨i, ?_⟩
    have := (hpos i).lt_of_ne hi
    simpa using this
  obtain ⟨i₁, hi₁⟩ := hpos
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i ↦ 0 < c i)
    (fun i ↦ μ i / c i) ⟨i₁, by simpa using hi₁⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hmin
  have hμi₀ : 0 < μ i₀ := by
    have : μ i₀ ≠ 0 := by rw [← mem_ofPred_eq (p := fun i ↦ μ i ≠ 0), hμS]; exact hcS i₀ hi₀.ne'
    exact (hμ0 i₀).lt_of_ne' this
  set θ : ℝ := μ i₀ / c i₀ with hθ
  have hθ0 : 0 < θ := div_pos hμi₀ hi₀
  have hμ'0 : ∀ i, 0 ≤ μ i - θ * c i := fun i ↦ by
    by_cases hci : 0 < c i
    · have := hmin i hci
      rw [le_div_iff₀ hci] at this
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hθ0.le (not_lt.1 hci)
      linarith [hμ0 i]
  have hi₀' : μ i₀ - θ * c i₀ = 0 := by
    rw [hθ]
    field_simp
    ring
  obtain ⟨j, hjS, hcj⟩ := hj
  have hjS' : μ j - θ * c j ≠ 0 := by
    rw [hcj, mul_zero, sub_zero, ← mem_ofPred_eq (p := fun i ↦ μ i ≠ 0), hμS]
    exact hjS
  refine ⟨{i | μ i - θ * c i ≠ 0}, ⟨fun i ↦ μ i - θ * c i, hμ'0, rfl, ⟨j, hjS'⟩, ?_⟩, ?_⟩
  · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hμ, hc]
    simp
  · refine ssubset_of_subset_of_ne (fun i hi ↦ ?_) fun h ↦ ?_
    · by_contra hiS
      have hμi : μ i = 0 := by
        by_contra h
        exact hiS (hμS ▸ h)
      have hci : c i = 0 := by
        by_contra h
        exact hiS (hcS i h)
      exact hi (by simp [hμi, hci])
    · have : i₀ ∈ {i | μ i - θ * c i ≠ 0} := by
        rw [h, ← hμS]
        exact hμi₀.ne'
      exact this hi₀'

/-- Every proper subfamily of a minimal positive circuit is linearly
independent. A relation `∑ c i • γ i = 0` on `T ⊂ S`, extended by zero, can be subtracted from the
positive dependency of `S` until a coefficient vanishes, which gives a smaller positive circuit. -/
theorem linearIndepOn_of_minimal_isPosCircuit {S T : Set ι} (hS : Minimal (IsPosCircuit γ) S)
    (hT : T ⊂ S) : LinearIndepOn ℝ γ T := by
  rw [linearIndepOn_iff]
  intro l hl hlc
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Finsupp.ext h)
  have hlT : ∀ j, l j ≠ 0 → j ∈ T := fun j hj ↦ hl (Finsupp.mem_support_iff.2 hj)
  obtain ⟨j, hjS, hjT⟩ := exists_of_ssubset hT
  obtain ⟨S', hS', hSS'⟩ := exists_isPosCircuit_ssubset hS.prop (c := ⇑l)
    (by simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hlc)
    (fun k hk ↦ hT.subset (hlT k hk)) ⟨i, hi⟩ ⟨j, hjS, by_contra fun h ↦ hjT (hlT j h)⟩
  exact hSS'.not_ge (hS.2 hS' hSS'.le)

/-- A minimal positive circuit `S` spans a space of dimension
`|S| - 1`. Removing one `i ∈ S` does not change the span, as `γ i` is a combination of the others
by the positive dependency, and the others are independent by (a). -/
theorem finrank_span_add_one_of_minimal_isPosCircuit {S : Set ι}
    (hS : Minimal (IsPosCircuit γ) S) :
    finrank ℝ (Submodule.span ℝ (γ '' S)) + 1 = S.ncard := by
  classical
  obtain ⟨μ, hμ0, hμS, ⟨i, hi⟩, hμ⟩ := hS.prop
  have hiS : i ∈ S := hμS ▸ hi
  set T : Set ι := S \ {i} with hTdef
  have hTS : T ⊂ S := sdiff_singleton_ssubset.2 hiS
  have : Fintype T := Fintype.ofFinite T
  have hind := linearIndepOn_of_minimal_isPosCircuit hS hTS
  have hspan : Submodule.span ℝ (γ '' S) = Submodule.span ℝ (γ '' T) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (image_mono hTS.subset))
    rintro _ ⟨k, hk, rfl⟩
    by_cases hki : k = i
    · subst hki
      have hsum := hμ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
      have hμk : μ k ≠ 0 := by rw [← hμS] at hk; exact hk
      have : γ k = -(μ k)⁻¹ • ∑ j ∈ Finset.univ.erase k, μ j • γ j := by
        calc γ k = (μ k)⁻¹ • (μ k • γ k) := by rw [smul_smul, inv_mul_cancel₀ hμk, one_smul]
          _ = _ := by rw [eq_neg_of_add_eq_zero_left hsum, smul_neg, neg_smul]
      rw [this]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦ ?_)
      by_cases hμj : μ j = 0
      · simp [hμj]
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ⟨?_, ?_⟩, rfl⟩)
        · exact hμS ▸ hμj
        · exact (Finset.ne_of_mem_erase hj)
    · exact Submodule.subset_span ⟨k, ⟨hk, hki⟩, rfl⟩
  rw [hspan, Set.image_eq_range, finrank_span_eq_card hind, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, hTdef, ncard_sdiff_singleton_add_one hiS]

end Circuits

section Generic

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {ι : Type*} [Fintype ι]
  {ν : ι → Module.Dual ℝ W} {Z : Set ι} {a : ι → ℝ}

private theorem mem_depBody_iff {z : ι → ℝ} :
    z ∈ depBody ν ↔ (∀ i, 0 ≤ z i) ∧ depMap ν z = (0, 1) := by
  simp [depBody, Prod.ext_iff]

/-- For any finite family `ν` of functionals, `x : W` and `z` with
`∑ z i • ν i = 0` and `∑ z i = 1`, `∑ i, (1 - ν i x) * z i = 1`. -/
theorem sum_one_sub_mul_eq_one (ν : ι → Module.Dual ℝ W) (x : W) {z : ι → ℝ}
    (hz : depMap ν z = (0, 1)) : ∑ i, (1 - ν i x) * z i = 1 := by
  rw [depMap_apply, Prod.mk.injEq] at hz
  have h := congrArg (fun φ : Module.Dual ℝ W ↦ φ x) hz.1
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
  have h' : ∑ i, ν i x * z i = 0 := by simpa [mul_comm] using h
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hz.2, h', sub_zero]

/-- If the coordinate normals of `Z` form a minimal positive circuit with `|Z| = dim K₀ + 1`, a
point of the direction space `K₀` vanishing on `Z ∖ {k}` is `0`. The `n = dim K₀` normals `γ_j`,
`j ∈ Z ∖ {k}`, are independent (`linearIndepOn_of_minimal_isPosCircuit`), so span `K₀*`. -/
private theorem eq_zero_of_forall_eq_zero (hmin : Minimal (IsPosCircuit (depCoord ν)) Z)
    (hcard : Z.ncard = finrank ℝ (depDir ν) + 1) {k : ι} (hk : k ∈ Z) {t : ι → ℝ}
    (ht : t ∈ depDir ν) (h0 : ∀ j ∈ Z, j ≠ k → t j = 0) : t = 0 := by
  classical
  set T : Set ι := Z \ {k} with hTdef
  have hTZ : T ⊂ Z := sdiff_singleton_ssubset.2 hk
  have : Fintype T := Fintype.ofFinite T
  have hind := linearIndepOn_of_minimal_isPosCircuit hmin hTZ
  have hTcard : Fintype.card T = finrank ℝ (Module.Dual ℝ (depDir ν)) := by
    rw [Subspace.dual_finrank_eq, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have : T.ncard + 1 = Z.ncard := ncard_sdiff_singleton_add_one hk (Z.toFinite)
    omega
  have hspan := LinearIndependent.span_eq_top_of_card_eq_finrank' hind hTcard
  have hker : Submodule.span ℝ (range fun j : T ↦ depCoord ν j) ≤
      LinearMap.ker (Module.Dual.eval ℝ (depDir ν) ⟨t, ht⟩) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact h0 j j.property.1 j.property.2
  have hall : ∀ φ : Module.Dual ℝ (depDir ν), φ ⟨t, ht⟩ = 0 := fun φ ↦ by
    have := hker (hspan ▸ Submodule.mem_top (x := φ))
    simpa using this
  exact congrArg Subtype.val ((Module.forall_dual_apply_eq_zero_iff ℝ (⟨t, ht⟩ : depDir ν)).1 hall)

/-- With `Z` as in `eq_zero_of_forall_eq_zero`, and an
affine point `p` (`depMap ν p = (0, 1)`), there is exactly one `z` with `depMap ν z = (0, 1)`
vanishing on `Z ∖ {k}`. The map `t ↦ (γ_j t)_{j ∈ Z ∖ {k}}` from `K₀` to `ℝ^{Z ∖ {k}}` is injective
between spaces of equal dimension, hence bijective, and `z = p + t` with `γ_j t = -p_j`. -/
private theorem existsUnique_of_minimal (hmin : Minimal (IsPosCircuit (depCoord ν)) Z)
    (hcard : Z.ncard = finrank ℝ (depDir ν) + 1) {k : ι} (hk : k ∈ Z) {p : ι → ℝ}
    (hp : depMap ν p = (0, 1)) :
    ∃! z : ι → ℝ, depMap ν z = (0, 1) ∧ ∀ j ∈ Z, j ≠ k → z j = 0 := by
  classical
  set T : Set ι := Z \ {k} with hTdef
  have : Fintype T := Fintype.ofFinite T
  set Φ : depDir ν →ₗ[ℝ] (T → ℝ) := LinearMap.pi fun j : T ↦ depCoord ν j with hΦ
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    have := eq_zero_of_forall_eq_zero hmin hcard hk t.property fun j hj hjk ↦
      congrFun ht ⟨j, hj, hjk⟩
    exact Subtype.ext this
  have hdim : finrank ℝ (depDir ν) = finrank ℝ (T → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have : T.ncard + 1 = Z.ncard := ncard_sdiff_singleton_add_one hk (Z.toFinite)
    omega
  obtain ⟨t, ht⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
    fun j : T ↦ -p j
  refine ⟨p + t, ⟨?_, fun j hj hjk ↦ ?_⟩, fun z ⟨hz, hz0⟩ ↦ ?_⟩
  · rw [map_add, hp, (mem_depDir_iff.1 t.property |> fun h ↦ (by simpa [Prod.ext_iff] using h :
    depMap ν t = 0)),
      add_zero]
  · have := congrFun ht ⟨j, hj, hjk⟩
    simp only [hΦ, LinearMap.pi_apply, depCoord_apply] at this
    simp [this]
  · have hzp : z - p ∈ depDir ν := by
      rw [depDir, LinearMap.mem_ker, map_sub, hz, hp, sub_self]
    have htp : t.val ∈ depDir ν := t.property
    have h := eq_zero_of_forall_eq_zero hmin hcard hk (sub_mem hzp htp) fun j hj hjk ↦ by
      have := congrFun ht ⟨j, hj, hjk⟩
      simp only [hΦ, LinearMap.pi_apply, depCoord_apply] at this
      simp [hz0 j hj hjk, this]
    exact sub_eq_iff_eq_add'.1 (sub_eq_zero.1 h)

/-- With the weights `a` of (a) (`a j = 0` off `Z`, and `∑ a j * z j = 1`
whenever `depMap ν z = (0, 1)`), the point `λ^{(k)}` vanishing on `Z ∖ {k}` has `a k * λ^{(k)}_k
= 1`.
-/
private theorem mul_diag_eq_one (ha0 : ∀ j, j ∉ Z → a j = 0)
    (hsum : ∀ z : ι → ℝ, depMap ν z = (0, 1) → ∑ j, a j * z j = 1) {l : ι → ι → ℝ} {k : ι}
    (hl : depMap ν (l k) = (0, 1) ∧ ∀ j ∈ Z, j ≠ k → l k j = 0) : a k * l k k = 1 := by
  have h : ∑ j, a j * l k j = a k * l k k := by
    refine Finset.sum_eq_single (f := fun j ↦ a j * l k j) k (fun j _ hjk ↦ ?_)
      fun h ↦ absurd (Finset.mem_univ k) h
    by_cases hj : j ∈ Z
    · rw [hl.2 j hj hjk, mul_zero]
    · rw [ha0 j hj, zero_mul]
  rw [← h]
  exact hsum (l k) hl.1

/-- The affine-combination identity (b): if `λ^{(k)}` (`k ∈ Z`) are the
points of `depMap ν z = (0, 1)` vanishing on `Z ∖ {k}`, every such `z` equals
`∑ k, (a k * z k) • λ^{(k)}`, the sum of weights being `1` by (a). Both sides lie in the affine
space and agree on `Z`, so their difference lies in `K₀` and vanishes on `Z`. -/
private theorem eq_sum_smul_of_forall (hmin : Minimal (IsPosCircuit (depCoord ν)) Z)
    (hcard : Z.ncard = finrank ℝ (depDir ν) + 1) (ha0 : ∀ j, j ∉ Z → a j = 0)
    (hsum : ∀ z : ι → ℝ, depMap ν z = (0, 1) → ∑ j, a j * z j = 1) {l : ι → ι → ℝ}
    (hl : ∀ k ∈ Z, depMap ν (l k) = (0, 1) ∧ ∀ j ∈ Z, j ≠ k → l k j = 0) {z : ι → ℝ}
    (hz : depMap ν z = (0, 1)) : z = ∑ k, (a k * z k) • l k := by
  have hmap : depMap ν (∑ k, (a k * z k) • l k) = (0, 1) := by
    rw [map_sum]
    have : ∀ k, depMap ν ((a k * z k) • l k) = (a k * z k) • ((0 : Module.Dual ℝ W), (1 : ℝ)) :=
      fun k ↦ by
        rw [map_smul]
        by_cases hk : k ∈ Z
        · rw [(hl k hk).1]
        · simp [ha0 k hk]
    simp only [this, ← Finset.sum_smul, hsum z hz, one_smul]
  have hdiff : z - ∑ k, (a k * z k) • l k ∈ depDir ν := by
    rw [depDir, LinearMap.mem_ker, map_sub, hz, hmap, sub_self]
  obtain ⟨k₀, hk₀⟩ := hmin.prop.nonempty
  refine sub_eq_zero.1 (eq_zero_of_forall_eq_zero hmin hcard hk₀ hdiff fun G hG _ ↦ ?_)
  rw [Pi.sub_apply, sub_eq_zero, Finset.sum_apply]
  have hGG := mul_diag_eq_one ha0 hsum (hl G hG)
  rw [Finset.sum_eq_single G]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_comm (z G), ← mul_assoc, hGG, one_mul]
  · intro k _ hkG
    by_cases hk : k ∈ Z
    · simp [(hl k hk).2 G hG hkG.symm]
    · simp [ha0 k hk]
  · exact fun h ↦ absurd (Finset.mem_univ G) h

/-- Generic form of (c). The average `zb` of the points `λ^{(k)}`, `k ∈ Z ∖ J`,
lies in the convex set `K`; it vanishes exactly on `J` among the labels of `Z` (the `λ^{(k)}` are
nonnegative, with `λ^{(k)}_k = 1 / a k > 0`). If `zb i = 0` for `i ∉ Z`, then every `λ^{(k)}`
vanishes at `i`, so each `t ∈ K₀` vanishing on `J` has `γ_i t = 0`: the point `zb + t` is, by
`eq_sum_smul_of_forall`, a combination of the `λ^{(k)}`, `k ∈ Z ∖ J`. Finite-dimensional duality
(`FiniteDimensional.mem_span_of_iInf_ker_le_ker`) puts `γ_i` in the span of the `γ_j`, `j ∈ J`. -/
private theorem exists_mem_depBody_zeroSet_aux (hmin : Minimal (IsPosCircuit (depCoord ν)) Z)
    (hcard : Z.ncard = finrank ℝ (depDir ν) + 1) (ha0 : ∀ j, j ∉ Z → a j = 0)
    (hapos : ∀ j ∈ Z, 0 < a j) (hsum : ∀ z : ι → ℝ, depMap ν z = (0, 1) → ∑ j, a j * z j = 1)
    (hconv : Convex ℝ (depBody ν)) {p : ι → ℝ} (hp : depMap ν p = (0, 1)) {J : Set ι} (hJ : J ⊂ Z)
    (hK : ∀ k ∈ Z, k ∉ J → ∀ z : ι → ℝ, depMap ν z = (0, 1) → (∀ j ∈ Z, j ≠ k → z j = 0) →
      z ∈ depBody ν) :
    ∃ z ∈ depBody ν, (∀ j ∈ Z, (z j = 0 ↔ j ∈ J)) ∧
      ∀ i ∉ Z, depCoord ν i ∉ Submodule.span ℝ (depCoord ν '' J) → z i ≠ 0 := by
  classical
  have hex : ∀ k ∈ Z, ∃ l : ι → ℝ, depMap ν l = (0, 1) ∧ ∀ j ∈ Z, j ≠ k → l j = 0 :=
    fun k hk ↦ (existsUnique_of_minimal hmin hcard hk hp).exists
  choose! l hl using hex
  set s : Finset ι := Finset.univ.filter fun k ↦ k ∈ Z ∧ k ∉ J with hs
  have hmem : ∀ k, k ∈ s ↔ k ∈ Z ∧ k ∉ J := fun k ↦ by simp [hs]
  have hsne : s.Nonempty := by
    obtain ⟨k, hkZ, hkJ⟩ := exists_of_ssubset hJ
    exact ⟨k, (hmem k).2 ⟨hkZ, hkJ⟩⟩
  have hlK : ∀ k ∈ s, l k ∈ depBody ν := fun k hk ↦
    hK k ((hmem k).1 hk).1 ((hmem k).1 hk).2 (l k) (hl k ((hmem k).1 hk).1).1
      (hl k ((hmem k).1 hk).1).2
  have hlnn : ∀ k ∈ s, ∀ i, 0 ≤ l k i := fun k hk i ↦ (mem_depBody_iff.1 (hlK k hk)).1 i
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 hsne.card_pos
  set zb : ι → ℝ := ∑ k ∈ s, (s.card : ℝ)⁻¹ • l k with hzb
  have hzmem : zb ∈ depBody ν :=
    hconv.sum_mem (fun _ _ ↦ inv_nonneg.2 hc.le) (by simp [Finset.sum_const, hc.ne']) hlK
  have hzi : ∀ i, zb i = (s.card : ℝ)⁻¹ * ∑ k ∈ s, l k i := fun i ↦ by
    simp [hzb, Finset.sum_apply, Finset.mul_sum]
  have hzero : ∀ j ∈ Z, zb j = 0 ↔ j ∈ J := by
    intro j hj
    constructor
    · intro hj0
      by_contra hjJ
      have hjs : j ∈ s := (hmem j).2 ⟨hj, hjJ⟩
      have hdiag := mul_diag_eq_one ha0 hsum (hl j hj)
      have hpos : 0 < l j j := (mul_pos_iff_of_pos_left (hapos j hj)).1 (by rw [hdiag]; exact
        one_pos)
      have hle := Finset.single_le_sum (f := fun k ↦ l k j) (fun k hk ↦ hlnn k hk j) hjs
      rw [hzi] at hj0
      have := (mul_eq_zero.1 hj0).resolve_left (inv_pos.2 hc).ne'
      linarith
    · intro hjJ
      rw [hzi, Finset.sum_eq_zero, mul_zero]
      intro k hk
      exact (hl k ((hmem k).1 hk).1).2 j (hJ.subset hjJ) fun h ↦ ((hmem k).1 hk).2 (h ▸ hjJ)
  refine ⟨zb, hzmem, hzero, fun i hiZ hspan hzi0 ↦ hspan ?_⟩
  rw [Set.image_eq_range]
  refine FiniteDimensional.mem_span_of_iInf_ker_le_ker fun t ht ↦ ?_
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at ht
  rw [LinearMap.mem_ker, depCoord_apply]
  have hli : ∀ k ∈ s, l k i = 0 := by
    rw [hzi] at hzi0
    have := (mul_eq_zero.1 hzi0).resolve_left (inv_pos.2 hc).ne'
    exact fun k hk ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ hlnn k hk i).1 this k hk
  have hmap : depMap ν (zb + t.val) = (0, 1) := by
    rw [map_add, (mem_depBody_iff.1 hzmem).2, LinearMap.mem_ker.1 t.property, add_zero]
  have hid := congrFun (eq_sum_smul_of_forall hmin hcard ha0 hsum hl hmap) i
  rw [Finset.sum_apply, Finset.sum_eq_zero] at hid
  · simpa [(mem_depBody_iff.1 hzmem), hzi0] using hid
  · intro k _
    by_cases hkZ : k ∈ Z
    · by_cases hkJ : k ∈ J
      · have h1 := (hzero k hkZ).2 hkJ
        have h2 := ht ⟨k, hkJ⟩
        rw [depCoord_apply] at h2
        simp [h1, h2]
      · rw [Pi.smul_apply, hli k ((hmem k).2 ⟨hkZ, hkJ⟩), smul_zero]
    · simp [ha0 k hkZ]

end Generic

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}
  {ι : Type*} [Fintype ι] (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})

/-- The facet normals `ν i = facetNormal F (G i)` with `G i = (e i : Face F)`. -/
local notation "ν" => fun i ↦ facetNormal F ((e i : Face F) : Set W)

omit [Fintype ι] in
/-- A point `x ∈ F` lies in the facet `G i` iff `ν i x = 1`. -/
private theorem mem_facet_iff_eq_one (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {x : W} (hx : x ∈ F) (i : ι) :
    x ∈ ((e i : Face F) : Set W) ↔ facetNormal F ((e i : Face F) : Set W) x = 1 := by
  have hG := coe_eq_setOf_facetNormal hF h0 (e i).property
  exact ⟨fun h ↦ (hG.subset h).2, fun h ↦ hG.superset ⟨hx, h⟩⟩

/-- If `x ∈ F` lies in every facet except possibly `G i` and the
facets `G j`, `j ∈ J`, with `i ∉ J`, then every `z` with `∑ z j • ν j = 0` and `∑ z j = 1` that
vanishes on `J` has `z i > 0`. By `sum_one_sub_mul_eq_one` the sum `∑ (1 - ν j x) * z j = 1` reduces
to its term at `i`, and `1 - ν i x ≥ 0`. The hypothesis `i ∉ J` is implied by the
others (otherwise the sum vanishes), and is not used. -/
theorem pos_of_missing_subset (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {x : W} (hx : x ∈ F) {J : Set ι} {i : ι} (_hi : i ∉ J)
    (hJ : {j | x ∉ ((e j : Face F) : Set W)} ⊆ insert i J) {z : ι → ℝ}
    (hz : depMap ν z = (0, 1))
    (hzJ : ∀ j ∈ J, z j = 0) : 0 < z i := by
  have hsum := sum_one_sub_mul_eq_one ν x hz
  have hterm : ∀ j ∈ Finset.univ, j ≠ i →
      (1 - facetNormal F ((e j : Face F) : Set W) x) * z j = 0 := by
    intro j _ hji
    by_cases hxj : x ∈ ((e j : Face F) : Set W)
    · rw [(mem_facet_iff_eq_one e hF h0 hx j).1 hxj, sub_self, zero_mul]
    · rcases hJ hxj with h | h
      · exact absurd h hji
      · rw [hzJ j h, mul_zero]
  rw [Finset.sum_eq_single i hterm fun h ↦ absurd (Finset.mem_univ i) h] at hsum
  have hle := facetNormal_le_one hF h0 (e i).property x hx
  by_contra hneg
  have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hle) (not_lt.1 hneg)
  linarith

/-- The hypotheses of the generic lemmas for the missing set `Z_v = {j | v ∉ G j}` of a vertex `v`
of `F`: `Z_v` is a minimal positive circuit of the coordinate normals, of size `dim K₀ + 1`
(`hcard`, through `finrank_depDir_add`), and `1 - ν j v` vanishes off `Z_v` and is positive on
it. -/
private theorem missing_data (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {v : W} (hv : v ∈ extremePoints ℝ F)
    (hcard : ({j | v ∉ ((e j : Face F) : Set W)} : Set ι).ncard + finrank ℝ W =
      Fintype.card ι) :
    Minimal (IsPosCircuit (depCoord ν))
        {j | v ∉ ((e j : Face F) : Set W)} ∧
      ({j | v ∉ ((e j : Face F) : Set W)} : Set ι).ncard =
        finrank ℝ (depDir ν) + 1 ∧
      (∀ j, j ∉ {j | v ∉ ((e j : Face F) : Set W)} →
        1 - facetNormal F ((e j : Face F) : Set W) v = 0) ∧
      ∀ j ∈ {j | v ∉ ((e j : Face F) : Set W)},
        0 < 1 - facetNormal F ((e j : Face F) : Set W) v := by
  have hvF : v ∈ F := extremePoints_subset hv
  refine ⟨(minimal_isPosCircuit_depCoord_iff e hF h0 _).2 ⟨v, hv, rfl⟩, ?_, fun j hj ↦ ?_,
    fun j hj ↦ ?_⟩
  · have := finrank_depDir_add e hF h0
    omega
  · have : v ∈ ((e j : Face F) : Set W) := not_not.1 hj
    rw [(mem_facet_iff_eq_one e hF h0 hvF j).1 this, sub_self]
  · have h1 := facetNormal_le_one hF h0 (e j).property v hvF
    have h2 : facetNormal F ((e j : Face F) : Set W) v ≠ 1 := fun h ↦
      hj ((mem_facet_iff_eq_one e hF h0 hvF j).2 h)
    linarith [h1.lt_of_ne h2]

/-- For a vertex `v` of `F` with `|Z_v| = dim K₀ + 1` (`hcard`, with
`Z_v` the missing set, `|Z_v| + d = q`) and `k ∈ Z_v`, there is exactly one `z` with
`∑ z j • ν j = 0`, `∑ z j = 1` vanishing on `Z_v ∖ {k}`. -/
theorem existsUnique_depMap_eq_forall_missing_ne_eq_zero (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {v : W} (hv : v ∈ extremePoints ℝ F)
    (hcard : ({j | v ∉ ((e j : Face F) : Set W)} : Set ι).ncard + finrank ℝ W =
      Fintype.card ι) {k : ι} (hk : v ∉ ((e k : Face F) : Set W)) :
    ∃! z : ι → ℝ, depMap ν z = (0, 1) ∧
      ∀ j, v ∉ ((e j : Face F) : Set W) → j ≠ k → z j = 0 := by
  obtain ⟨hmin, hc, -, -⟩ := missing_data e hF h0 hv hcard
  obtain ⟨p, hp, -⟩ := exists_pos_mem_depBody e hF h0
  exact existsUnique_of_minimal hmin hc hk (mem_depBody_iff.1 hp).2

/-- In the situation of (b), let `J ⊊ Z_v` and suppose the point
`λ^{(k)}` of (b) lies in `K` for every `k ∈ Z_v ∖ J` (`hK`). Their average `z` lies in `K`, vanishes
on `Z_v` exactly on `J`, and does not vanish at a label `i ∉ Z_v` if `γ_i` is not in the span of
`γ_j`, `j ∈ J` (first criterion), or if `Z_u ⊆ J ∪ {i}` for some `u ∈ F` (second criterion, by (a)).
-/
theorem exists_mem_depBody_zeroSet (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {v : W} (hv : v ∈ extremePoints ℝ F)
    (hcard : ({j | v ∉ ((e j : Face F) : Set W)} : Set ι).ncard + finrank ℝ W =
      Fintype.card ι) {J : Set ι} (hJ : J ⊂ {j | v ∉ ((e j : Face F) : Set W)})
    (hK : ∀ k ∉ J, v ∉ ((e k : Face F) : Set W) →
      ∀ z : ι → ℝ, depMap ν z = (0, 1) →
      (∀ j, v ∉ ((e j : Face F) : Set W) → j ≠ k → z j = 0) →
      z ∈ depBody ν) :
    ∃ z ∈ depBody ν,
      (∀ j, v ∉ ((e j : Face F) : Set W) → (z j = 0 ↔ j ∈ J)) ∧
      ∀ i, v ∈ ((e i : Face F) : Set W) →
        (depCoord ν i ∉
            Submodule.span ℝ
              (depCoord ν '' J) ∨
          ∃ u ∈ F, {j | u ∉ ((e j : Face F) : Set W)} ⊆ insert i J) → z i ≠ 0 := by
  obtain ⟨hmin, hc, ha0, hapos⟩ := missing_data e hF h0 hv hcard
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  obtain ⟨z, hz, hzJ, hzi⟩ := exists_mem_depBody_zeroSet_aux hmin hc ha0 hapos
    (a := fun j ↦ 1 - facetNormal F ((e j : Face F) : Set W) v)
    (fun z hz ↦ sum_one_sub_mul_eq_one _ v hz) (polytopeSet_depBody hp hpos).convex
    (mem_depBody_iff.1 hp).2 hJ fun k hk hkJ z hz hz0 ↦ hK k hkJ hk z hz hz0
  refine ⟨z, hz, hzJ, fun i hi h ↦ ?_⟩
  have hiZ : i ∉ {j | v ∉ ((e j : Face F) : Set W)} := fun h' ↦ h' hi
  rcases h with h | ⟨u, hu, hsub⟩
  · exact hzi i hiZ h
  · have hiJ : i ∉ J := fun h' ↦ hiZ (hJ.subset h')
    exact (pos_of_missing_subset e hF h0 hu hiJ hsub (mem_depBody_iff.1 hz).2
      fun j hj ↦ (hzJ j (hJ.subset hj)).2 hj).ne'

/-- A point `z` of the affine hull of the dependency body `K`
(`∑ z i • ν i = 0`, `∑ z i = 1`) that is nonnegative on every active label (a label vanishing on
some facet of `K`) lies in `K`. If some `z i < 0`, move from a strictly positive `p ∈ K` towards `z`
until the first coordinate reaches `0`, at `z* = p + s (z - p) ∈ K`. The face `K_{z(z*)}` is not `K`
(`setOf_forall_mem_depBody_eq_zero`), so lies in a facet `M`, and a label vanishing on `M`
(`exists_mem_zeroSet_of_facet`) is active and vanishes at `z*`, but `z*_i ≥ (1 - s) p_i > 0`. -/
theorem mem_depBody_of_active_nonneg (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {z : ι → ℝ}
    (hz : depMap ν z = (0, 1))
    (hact : ∀ i, (∃ L : Face (depBody ν),
        L.rank = finrank ℝ (vectorSpan ℝ
          (depBody ν)) ∧
        ∀ y ∈ (L : Set (ι → ℝ)), y i = 0) → 0 ≤ z i) :
    z ∈ depBody ν := by
  classical
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  refine mem_depBody_iff.2 ⟨?_, hz⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨j, hj⟩ := hneg
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i ↦ z i < 0)
    (fun i ↦ p i / (p i - z i)) ⟨j, by simpa using hj⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hmin
  have hden : ∀ i, z i < 0 → 0 < p i - z i := fun i hi ↦ by linarith [hpos i]
  set s : ℝ := p i₀ / (p i₀ - z i₀) with hs
  have hs0 : 0 < s := div_pos (hpos i₀) (hden i₀ hi₀)
  have hs1 : s < 1 := (div_lt_one (hden i₀ hi₀)).2 (by linarith)
  set zs : ι → ℝ := p + s • (z - p) with hzs
  have hzsi : ∀ i, zs i = (1 - s) * p i + s * z i := fun i ↦ by
    simp only [hzs, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hzs0 : ∀ i, 0 ≤ zs i := fun i ↦ by
    rw [hzsi]
    by_cases hi : z i < 0
    · have := (le_div_iff₀ (hden i hi)).1 (hmin i hi)
      nlinarith
    · nlinarith [hpos i, not_lt.1 hi]
  have hzsi₀ : zs i₀ = 0 := by
    rw [hzsi, hs]
    field_simp [(hden i₀ hi₀).ne']
    ring
  have hzsK : zs ∈ depBody ν := by
    refine mem_depBody_iff.2 ⟨hzs0, ?_⟩
    rw [hzs, map_add, map_smul, map_sub, hz, (mem_depBody_iff.1 hp).2, sub_self, smul_zero,
      add_zero]
  have hface := isFaceOf_depBody_zeroFace ν
    {i | zs i = 0} ⟨zs, hzsK, rfl⟩
  set L : Face (depBody ν) := ⟨_, hface⟩ with hL
  have hzsL : zs ∈ (L : Set (ι → ℝ)) := ⟨hzsK, fun i hi ↦ hi⟩
  have hLne : (L : Set (ι → ℝ)) ≠ depBody ν := by
    intro h
    have h1 := setOf_forall_mem_depBody_eq_zero e hF h0
    have : i₀ ∈ {i | ∀ z ∈ depBody ν, z i = 0} := by
      intro y hy
      rw [← h] at hy
      exact hy.2 i₀ hzsi₀
    rw [h1] at this
    exact this
  obtain ⟨M, hLM, hMrank⟩ := Face.exists_le_rank_eq_finrank (polytopeSet_depBody hp hpos) L hLne
  obtain ⟨i, hi⟩ := exists_mem_zeroSet_of_facet e hF h0 M hMrank
  have hzi := hact i ⟨M, hMrank, hi⟩
  have h1 := hi zs (hLM hzsL)
  rw [hzsi] at h1
  nlinarith [hpos i]

end PolytopeSet

end KalaiD5

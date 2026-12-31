/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.CoareaTangent
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The exact area formula for injective nonlinear C¹ immersions into
Euclidean space of any dimension, obtained by summing local tangent-area
comparisons. The Jacobian is the norm determinant of the derivative. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

private theorem compare_local_measures {k : ℕ} (μ ν : Measure (Space k)) (C : ℝ≥0∞)
    (hl : ∀ x : Space k, ∃ U ∈ 𝓝 x, ∀ T ⊆ U, MeasurableSet T → μ T ≤ C * ν T)
    (S : Set (Space k)) (hS : MeasurableSet S) : μ S ≤ C * ν S := by
  classical
  choose U hU hl' using hl
  obtain ⟨u, hu⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x => interior (U x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  let W (i : ℕ) := interior (U (u i))
  let T (i : ℕ) := S ∩ disjointed W i
  have hmeas (i) : MeasurableSet (T i) :=
    hS.inter (MeasurableSet.disjointed (fun _ => isOpen_interior.measurableSet) i)
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    fun i j hij => (disjoint_disjointed W hij).mono inter_subset_right inter_subset_right
  have heq : (⋃ i, T i) = S := by
    change (⋃ i, S ∩ disjointed W i) = S
    rw [← inter_iUnion, iUnion_disjointed, univ_subset_iff.mp hu, inter_univ]
  calc
    μ S = μ (⋃ i, T i) := congrArg μ heq.symm
    _ = ∑' i, μ (T i) := measure_iUnion hdis hmeas
    _ ≤ ∑' i, C * ν (T i) := tsum_le_tsum (fun i =>
      hl' (u i) (T i) ((inter_subset_right.trans (disjointed_subset W i)).trans interior_subset)
        (hmeas i))
    _ = C * ν S := by rw [ENNReal.tsum_mul_left, ← measure_iUnion hdis hmeas, heq]

/-- Continuity of the rectangular Jacobian, also at rank-deficient maps. -/
theorem continuous_normDet_euclidean {k n : ℕ} :
    Continuous (fun A : Space k →L[ℝ] Space n => A.toLinearMap.normDet) := by
  let adj : (Space k →L[ℝ] Space n) → (Space n →L[ℝ] Space k) :=
    ContinuousLinearMap.adjoint
  have hadj : Continuous adj := ContinuousLinearMap.adjoint.continuous
  have hg : Continuous (fun A : Space k →L[ℝ] Space n => (adj A ∘L A).det) :=
    ContinuousLinearMap.continuous_det.comp (hadj.clm_comp continuous_id)
  have he (A : Space k →L[ℝ] Space n) : (adj A ∘L A).det = A.toLinearMap.normDet ^ 2 :=
    A.normDet_sq.symm
  have hrep : (fun A : Space k →L[ℝ] Space n => Real.sqrt ((adj A ∘L A).det)) =
      fun A => A.toLinearMap.normDet := by
    funext A
    rw [he, Real.sqrt_sq A.toLinearMap.normDet_nonneg]
  rw [← hrep]
  exact hg.sqrt

private theorem cancel_local_factor (k : ℕ) {a b : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0, 0 < ε → a ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞) ^ k * b) : a ≤ b := by
  have hc : Continuous (fun ε : ℝ≥0 => ((1 + ε : ℝ≥0) : ℝ≥0∞) ^ k) :=
    (ENNReal.continuous_pow k).comp
      (ENNReal.continuous_coe.comp (continuous_const.add continuous_id))
  have ht : Tendsto (fun ε : ℝ≥0 => ((1 + ε : ℝ≥0) : ℝ≥0∞) ^ k) (𝓝[>] 0) (𝓝 1) := by
    have hlim := (hc.continuousAt (x := (0 : ℝ≥0))).continuousWithinAt (s := Ioi (0 : ℝ≥0))
    have hzero : (((1 + (0 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ k) = 1 := by simp
    change Tendsto _ (𝓝[>] (0 : ℝ≥0)) (𝓝 (((1 + (0 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ k)) at hlim
    rwa [hzero] at hlim
  have hm := ENNReal.Tendsto.mul_const ht (b := b) (Or.inl one_ne_zero)
  rw [one_mul] at hm
  apply ge_of_tendsto hm
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h ε hε

/-- Exact higher-codimension area of every patch of a globally injective
C¹ immersion. Parameter patches need not be Borel. -/
theorem area_injective_C1_immersion {k n : ℕ} (f : Space k → Space n)
    (hf : ContDiff ℝ 1 f) (hi : Function.Injective f)
    (hrank : ∀ x, Function.Injective (fderiv ℝ f x)) (S : Set (Space k)) :
    hmeasure k (f '' S) =
      ∫⁻ x in S, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet := by
  let A := fderiv ℝ f
  let J (x : Space k) : ℝ≥0 := ⟨(A x).toLinearMap.normDet, (A x).toLinearMap.normDet_nonneg⟩
  let w (x : Space k) : ℝ≥0∞ := J x
  let μ := (hmeasure k (d := n)).comap f
  let ν := (volume : Measure (Space k)).withDensity w
  have hj : Continuous J :=
    NNReal.isEmbedding_coe.continuous_iff.mpr
      (continuous_normDet_euclidean.comp (hf.continuous_fderiv one_ne_zero))
  have hjpos (x) : 0 < J x := by
    change 0 < (A x).toLinearMap.normDet
    exact lt_of_le_of_ne (A x).toLinearMap.normDet_nonneg
      (Ne.symm (((A x).toLinearMap.normDet_ne_zero_tfae.out 5 1).mp (hrank x)))
  have hw (x) : ENNReal.ofReal (A x).toLinearMap.normDet = w x :=
    ENNReal.ofReal_coe_nnreal (p := J x)
  have hem := hf.continuous.measurableEmbedding hi
  have hμ (T : Set (Space k)) : μ T = hmeasure k (f '' T) :=
    hem.comap_apply _ _
  have hν (T : Set (Space k)) : ν T = ∫⁻ y in T, w y := withDensity_apply' _ _
  have localBounds (ε : ℝ≥0) (hε : 0 < ε) (x : Space k) :
      ∃ U ∈ 𝓝 x, ∀ T ⊆ U, MeasurableSet T →
        μ T ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞) ^ (k + 1) * ν T ∧
        ν T ≤ ((1 + ε : ℝ≥0) : ℝ≥0∞) ^ (k + 1) * μ T := by
    let C : ℝ≥0 := 1 + ε
    have hC : 1 < C := lt_add_of_pos_right 1 hε
    have hlt : J x < C * J x := lt_mul_of_one_lt_left (hjpos x) hC
    have hnear : ∀ᶠ y in 𝓝 x, J y < C * J x ∧ J x < C * J y :=
      (Filter.Tendsto.eventually_lt hj.continuousAt tendsto_const_nhds hlt).and
        (Filter.Tendsto.eventually_lt tendsto_const_nhds ((continuous_const.mul hj).continuousAt)
          hlt)
    obtain ⟨U, hU, hup⟩ := local_area_of_strict_immersion f (A x)
      (hf.hasStrictFDerivAt one_ne_zero) (hrank x) hε
    refine ⟨U ∩ {y | J y < C * J x ∧ J x < C * J y}, inter_mem hU hnear, ?_⟩
    intro T ht hT
    obtain ⟨up, dn⟩ := hup T (ht.trans inter_subset_left)
    rw [hw] at up dn
    have comparison (y) (hy : y ∈ T) : w y ≤ (C : ℝ≥0∞) * w x ∧ w x ≤ (C : ℝ≥0∞) * w y := by
      obtain ⟨h1, h2⟩ := (ht hy).2
      constructor
      · change (J y : ℝ≥0∞) ≤ (C : ℝ≥0∞) * (J x : ℝ≥0∞)
        exact_mod_cast h1.le
      · change (J x : ℝ≥0∞) ≤ (C : ℝ≥0∞) * (J y : ℝ≥0∞)
        exact_mod_cast h2.le
    have one : ν T ≤ (C : ℝ≥0∞) * (w x * volume T) := by
      rw [hν, ← mul_assoc, ← setLIntegral_const]
      exact setLIntegral_mono' hT (fun y hy => (comparison y hy).1)
    have two : w x * volume T ≤ (C : ℝ≥0∞) * ν T := by
      rw [hν, ← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact setLIntegral_mono' hT (fun y hy => (comparison y hy).2)
    rw [hμ]
    constructor
    · exact up.trans ((mul_le_mul_of_nonneg_left two bot_le).trans_eq
        (by rw [← mul_assoc, ← pow_succ]))
    · exact one.trans ((mul_le_mul_of_nonneg_left dn bot_le).trans_eq
        (by rw [← mul_assoc, ← pow_succ']))
  have heq : μ = ν := by
    ext T hT
    apply le_antisymm
    · apply cancel_local_factor (k + 1)
      intro ε hε
      apply compare_local_measures μ ν _ _ T hT
      intro x
      obtain ⟨U, hU, hu⟩ := localBounds ε hε x
      exact ⟨U, hU, fun W hW hm => (hu W hW hm).1⟩
    · apply cancel_local_factor (k + 1)
      intro ε hε
      apply compare_local_measures ν μ _ _ T hT
      intro x
      obtain ⟨U, hU, hu⟩ := localBounds ε hε x
      exact ⟨U, hU, fun W hW hm => (hu W hW hm).2⟩
  simp only [← hμ, heq, hν, ← hw, A]

end OpaqueSets

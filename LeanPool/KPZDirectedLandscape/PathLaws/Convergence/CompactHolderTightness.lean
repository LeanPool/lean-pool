/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.IntervalCompactContainment
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight

/-! # Compact containment from Hölder bounds

The compact containment step in DOV, section 11. -/

@[expose] public section

namespace PathLaws

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

/-- DOV, section 11, Arzelà–Ascoli step: a point bound and a uniformly
vanishing increment bound give a compact set. -/
theorem isCompact_modulus_set {K : Type*} [MetricSpace K] [CompactSpace K]
    (x₀ : K) (M L : ℝ) (φ : ℝ → ℝ) (hL : 0 ≤ L)
    (hbounded : ∃ B : ℝ, ∀ x y : K, φ (dist x y) ≤ B)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : K, dist x y < δ → φ (dist x y) < ε) :
    IsCompact {f : C(K, ℝ) | |f x₀| ≤ M ∧
      ∀ x y, dist (f x) (f y) ≤ L * φ (dist x y)} := by
  let A : Set C(K, ℝ) := {f | |f x₀| ≤ M ∧
    ∀ x y, dist (f x) (f y) ≤ L * φ (dist x y)}
  -- Fixed evaluation inequalities are closed.
  have hclosed : IsClosed A := by
    have heq : A = {f : C(K, ℝ) | |f x₀| ≤ M} ∩
        ⋂ (x : K) (y : K), {f : C(K, ℝ) | dist (f x) (f y) ≤ L * φ (dist x y)} := by
      ext f
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [heq]
    exact (isClosed_le (Continuous.abs (continuous_eval_const _)) continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const)
  -- A uniform upper bound on the increments controls all point values.
  obtain ⟨C, hC⟩ := hbounded
  let B := M + L * C
  have hbound (f : C(K, ℝ)) (hf : f ∈ A) (x : K) : |f x| ≤ B := by
    have ht := dist_triangle (f x) (f x₀) 0
    have hf' := hf.2 x x₀
    rw [Real.dist_eq] at hf'
    have hm := mul_le_mul_of_nonneg_left (hC x x₀) hL
    dsimp only [B]
    simp only [Real.dist_eq, sub_zero] at ht
    linarith only [ht, hf.1, hf', hm]
  -- The uniformly vanishing modulus yields equicontinuity.
  have hequi : UniformEquicontinuous (fun f : A => (f.val : K → ℝ)) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    by_cases hzero : L = 0
    · refine ⟨1, zero_lt_one, fun x y _ f => ?_⟩
      have h := f.property.2 x y
      rw [hzero, zero_mul] at h
      exact lt_of_le_of_lt h hε
    · have hpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hzero)
      obtain ⟨δ, hδ, hδprop⟩ := hsmall (ε / L) (div_pos hε hpos)
      refine ⟨δ, hδ, fun x y hxy f => ?_⟩
      have hm := mul_lt_mul_of_pos_left (hδprop x y hxy) hpos
      rw [mul_div_cancel₀ _ hzero] at hm
      exact (f.property.2 x y).trans_lt hm
  -- Apply Arzelà–Ascoli to bounded continuous maps and transfer back.
  let T : Set (K →ᵇ ℝ) := BoundedContinuousFunction.toContinuousMap ⁻¹' A
  have hto : Continuous (BoundedContinuousFunction.toContinuousMap : (K →ᵇ ℝ) → C(K, ℝ)) :=
    (ContinuousMap.isometryEquivBoundedOfCompact K ℝ).symm.continuous
  have hT : IsCompact T :=
    BoundedContinuousFunction.arzela_ascoli₂ (Icc (-B) B) isCompact_Icc T
      (hclosed.preimage hto)
      (fun f x hf => abs_le.mp (hbound f.toContinuousMap hf x))
      (hequi.equicontinuous.comp (fun f : T => (⟨f.val.toContinuousMap, f.property⟩ : A)))
  have himage : BoundedContinuousFunction.toContinuousMap '' T = A := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro f hf
    exact ⟨BoundedContinuousFunction.mkOfCompact f, hf, rfl⟩
  change IsCompact A
  rw [← himage]
  exact hT.image hto

/-- DOV, section 11: a bound at one point and a uniform Hölder bound give a
compact set of continuous functions on a compact metric space. -/
theorem isCompact_holder_set {K : Type*} [MetricSpace K] [CompactSpace K]
    (x₀ : K) (M L α : ℝ) (hL : 0 ≤ L) (hα : 0 < α) :
    IsCompact {f : C(K, ℝ) | |f x₀| ≤ M ∧
      ∀ x y, dist (f x) (f y) ≤ L * dist x y ^ α} := by
  -- The diameter bounds the power modulus on the compact domain.
  apply isCompact_modulus_set x₀ M L (fun r => r ^ α) hL
  · refine ⟨(Metric.diam (univ : Set K)) ^ α, fun x y => ?_⟩
    exact Real.rpow_le_rpow dist_nonneg
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)) hα.le
  · -- The power modulus tends to zero at zero.
    intro ε hε
    have hc := (Real.continuous_rpow_const hα.le).continuousAt (x := (0 : ℝ))
    obtain ⟨δ, hδ, hδprop⟩ := Metric.continuousAt_iff.mp hc ε hε
    refine ⟨δ, hδ, fun x y hxy => ?_⟩
    have h := hδprop (x := dist x y) (by simpa using hxy)
    rw [Real.zero_rpow hα.ne', Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)] at h
    exact h

/-- DOV, section 11, tightness step: uniform point and increment tails imply
tightness for a bounded, uniformly vanishing modulus. -/
theorem isTightMeasureSet_of_modulus_tails {K : Type*} [MetricSpace K] [CompactSpace K]
    (x₀ : K) (φ : ℝ → ℝ)
    (hbounded : ∃ B : ℝ, ∀ x y : K, φ (dist x y) ≤ B)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : K, dist x y < δ → φ (dist x y) < ε) (S : Set (ProbabilityMeasure C(K, ℝ)))
    (hpoint : ∀ ρ : ℝ≥0∞, 0 < ρ → ∃ M : ℝ, 0 ≤ M ∧ ∀ P ∈ S,
      (P : Measure C(K, ℝ)) {f | M < |f x₀|} ≤ ρ)
    (hmodulus : ∀ ρ : ℝ≥0∞, 0 < ρ → ∃ L : ℝ, 0 ≤ L ∧ ∀ P ∈ S,
      (P : Measure C(K, ℝ)) {f | ∃ x y, L * φ (dist x y) < dist (f x) (f y)} ≤ ρ) :
    IsTightMeasureSet ((fun P : ProbabilityMeasure C(K, ℝ) => (P : Measure C(K, ℝ))) '' S) := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ρ hρ
  -- Reserve half the budget for each tail.
  obtain ⟨M, _, hM⟩ := hpoint (ρ / 2) (ENNReal.half_pos hρ.ne')
  obtain ⟨L, hL, hLtail⟩ := hmodulus (ρ / 2) (ENNReal.half_pos hρ.ne')
  let A : Set C(K, ℝ) := {f | |f x₀| ≤ M ∧
    ∀ x y, dist (f x) (f y) ≤ L * φ (dist x y)}
  refine ⟨A, isCompact_modulus_set x₀ M L φ hL hbounded hsmall, ?_⟩
  rintro μ ⟨P, hP, rfl⟩
  -- A function outside the compact set fails one of the two bounds.
  have hcover : Aᶜ ⊆ {f | M < |f x₀|} ∪
      {f | ∃ x y, L * φ (dist x y) < dist (f x) (f y)} := by
    intro f hf
    simpa only [A, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le,
      not_forall, mem_union] using hf
  calc
    (P : Measure C(K, ℝ)) Aᶜ ≤ _ := measure_mono hcover
    _ ≤ _ := measure_union_le _ _
    _ ≤ ρ / 2 + ρ / 2 := add_le_add (hM P hP) (hLtail P hP)
    _ = ρ := ENNReal.add_halves ρ

/-- DOV, section 11: uniformly tight point values and Hölder bounds imply
uniform tightness of the continuous-path laws. -/
theorem isTightMeasureSet_of_holder_tails {K : Type*} [MetricSpace K] [CompactSpace K]
     (x₀ : K) (α : ℝ) (hα : 0 < α) (S : Set (ProbabilityMeasure C(K, ℝ)))
     (hpoint : ∀ ρ : ℝ≥0∞, 0 < ρ → ∃ M : ℝ, 0 ≤ M ∧ ∀ P ∈ S,
       (P : Measure C(K, ℝ)) {f | M < |f x₀|} ≤ ρ)
     (hholder : ∀ ρ : ℝ≥0∞, 0 < ρ → ∃ L : ℝ, 0 ≤ L ∧ ∀ P ∈ S,
       (P : Measure C(K, ℝ)) {f | ∃ x y, L * dist x y ^ α < dist (f x) (f y)} ≤ ρ) :
     IsTightMeasureSet ((fun P : ProbabilityMeasure C(K, ℝ) => (P : Measure C(K, ℝ))) '' S) := by
  -- The power modulus is bounded by the diameter and vanishes at zero.
  apply isTightMeasureSet_of_modulus_tails x₀ (fun r => r ^ α) _ _ S hpoint hholder
  · refine ⟨(Metric.diam (univ : Set K)) ^ α, fun x y => ?_⟩
    exact Real.rpow_le_rpow dist_nonneg
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)) hα.le
  · intro ε hε
    have hc := (Real.continuous_rpow_const hα.le).continuousAt (x := (0 : ℝ))
    obtain ⟨δ, hδ, hδprop⟩ := Metric.continuousAt_iff.mp hc ε hε
    refine ⟨δ, hδ, fun x y hxy => ?_⟩
    have h := hδprop (x := dist x y) (by simpa using hxy)
    rw [Real.zero_rpow hα.ne', Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)] at h
    exact h

end PathLaws

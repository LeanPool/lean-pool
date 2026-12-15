/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.SiteMeasurable
import LeanPool.FPPFluctuations.Curvature.Identity.Labels.SiteBound
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Sites
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Deterministic layer bounds and integrability of the individual marks (pl:3474 and pl:4352). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem late_siteLambda_le_of_unique (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    (bL : ℝ) (hbL : 0 ≤ bL) (ω : RSample)
    (huniq : ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω W) (o : Site) :
    siteLambda μ t L d n pr bL ω o ≤ 1 + 4 * bL ^ 2 / d := by
  classical
  simpa only [Finset.sum_singleton, Prod.eta] using
    sum_siteLambda_le μ t L d n pr bL hbL ω huniq o.1 {o.2}

/-- Site masses are integrable even when the pointwise upper bound is only almost sure. -/
theorem late_integrable_siteLambda (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (bL : ℝ) (hbL : 0 ≤ bL)
    (huniq : ∀ᵐ ω ∂sampleLaw F, ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω W) (o : Site) :
    Integrable (fun ω => siteLambda μ t L d n pr bL ω o) (sampleLaw F) := by
  have : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  have hm : Measurable (fun ω => siteLambda μ t L d n pr bL ω o) :=
    (measurable_siteX μ t L d n pr bL o).2.add (measurable_siteY μ t L d pr o)
  refine Integrable.of_bound hm.aestronglyMeasurable (1 + 4 * bL ^ 2 / d) ?_
  filter_upwards [huniq] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (late_siteLambda_nonneg μ t L d n pr bL hbL ω o)]
  exact late_siteLambda_le_of_unique μ t L d n pr bL hbL ω hω o

/-- Summing over any finite set of sites costs at most the number of its layers times the
deterministic layer bound. -/
theorem late_sum_siteLambda_le_layers (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    (bL : ℝ) (hbL : 0 ≤ bL) (ω : RSample)
    (huniq : ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω W)
    (S : Finset Site) (I : Finset ℕ) (hS : ∀ o ∈ S, o.1 ∈ I) :
    ∑ o ∈ S, siteLambda μ t L d n pr bL ω o ≤ (I.card : ℝ) * (1 + 4 * bL ^ 2 / d) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hS (siteLambda μ t L d n pr bL ω)]
  calc
    _ ≤ ∑ _i ∈ I, (1 + 4 * bL ^ 2 / d) := by
      apply Finset.sum_le_sum
      intro i _
      let Sᵢ := S.filter fun o => o.1 = i
      let J := Sᵢ.image Prod.snd
      have hsum : ∑ o ∈ Sᵢ, siteLambda μ t L d n pr bL ω o =
          ∑ j ∈ J, siteLambda μ t L d n pr bL ω (i, j) := by
        dsimp only [J]
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro o ho
          have hh := (Finset.mem_filter.mp ho).2
          rw [← hh]
        · intro a ha b hb hab
          exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
      rw [show (S.filter fun o => o.1 = i) = Sᵢ from rfl, hsum]
      exact sum_siteLambda_le μ t L d n pr bL hbL ω huniq i J
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- Two contributions on disjoint time ranges can be integrated using separate majorants on the
late exceptional event. The pointwise bound on all sites covers the other exceptional events. -/
theorem late_integral_discard_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (f : Ω → ℝ) (cnt : Ω → ℝ) (B G : Set Ω)
    (hB : MeasurableSet B) (hG : MeasurableSet G) (hf : Integrable f ν)
    (hcnt : Integrable cnt ν) (hcnt₀ : ∀ ω, 0 ≤ cnt ω)
    (A E M : ℝ) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hAll : ∀ᵐ ω ∂ν, f ω ≤ A)
    (hGood : ∀ ω ∈ G, ω ∉ B → f ω = 0)
    (hBad : ∀ ω ∈ G, ω ∈ B → f ω ≤ E + M * cnt ω) :
    ∫ ω, f ω ∂ν ≤ A * ν.real Gᶜ + E * ν.real B + M * ∫ ω in B, cnt ω ∂ν := by
  classical
  let a := Gᶜ.indicator (fun _ : Ω => A)
  let b := B.indicator (fun _ : Ω => E)
  let c := B.indicator (fun ω : Ω => M * cnt ω)
  have ha : Integrable a ν := (integrable_const A).indicator hG.compl
  have hb : Integrable b ν := (integrable_const E).indicator hB
  have hc : Integrable c ν := (hcnt.const_mul M).indicator hB
  have h : ∀ᵐ ω ∂ν, f ω ≤ (a ω + b ω) + c ω := by
    filter_upwards [hAll] with ω hall
    by_cases hω : ω ∈ G
    · by_cases hω' : ω ∈ B
      · simpa only [a, b, c, Set.indicator_of_mem hω',
          Set.indicator_of_notMem (show ω ∉ Gᶜ from not_not_intro hω), zero_add] using hBad ω hω hω'
      · simp only [hGood ω hω hω', a, b, c, Set.indicator_of_notMem hω',
          Set.indicator_of_notMem (show ω ∉ Gᶜ from not_not_intro hω), add_zero, le_refl]
    · have hbn : 0 ≤ b ω := Set.indicator_nonneg (fun _ _ => hE) _
      have hcn : 0 ≤ c ω := Set.indicator_nonneg (fun _ _ => mul_nonneg hM (hcnt₀ _)) _
      have han : a ω = A := Set.indicator_of_mem hω _
      rw [han]
      linarith only [hall, hbn, hcn]
  refine (integral_mono_ae hf ((ha.add hb).add hc) h).trans_eq ?_
  change ∫ x, (a x + b x) + c x ∂ν = _
  have hab : Integrable (fun x => a x + b x) ν := ha.add hb
  rw [integral_add hab hc, integral_add ha hb]
  dsimp only [a, b, c]
  rw [integral_indicator hB, integral_indicator hG.compl, integral_indicator hB,
    setIntegral_const, setIntegral_const, integral_const_mul, smul_eq_mul, smul_eq_mul, mul_comm A,
    mul_comm E]

end FPPCurvature

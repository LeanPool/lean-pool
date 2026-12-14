/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Integral
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.LayerLaw
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Fubini and telescoping on a finite lag window (pl:3424–3438). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem tel_integrable_prod_on_window {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SFinite P] {f : Ω × ℝ → ℝ} (hf : Measurable f) {B : ℝ} {M : ℝ}
    (h : ∀ b ∈ Ioc (-B) B, Integrable (fun ω => f (ω, b)) P ∧ ∫ ω, |f (ω, b)| ∂P ≤ M) :
    Integrable f (P.prod (volume.restrict (Ioc (-B) B))) := by
  let ν := (volume : Measure ℝ).restrict (Ioc (-B) B)
  have he : ∀ᵐ b ∂ν, b ∈ Ioc (-B) B := ae_restrict_mem measurableSet_Ioc
  refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr ⟨he.mono fun b hb => (h b hb).1, ?_⟩
  have hm := hf.norm.stronglyMeasurable.integral_prod_left' (μ := P)
  refine (integrable_const M).mono' hm.aestronglyMeasurable ?_
  filter_upwards [he] with b hb
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Real.norm_eq_abs] using (h b hb).2

private theorem tel_integrable_section_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f G : Ω → ℝ} (hf : Measurable f) (hG : Integrable G P)
    (h : ∀ᵐ ω ∂P, |f ω| ≤ G ω) :
    Integrable f P ∧ (∫ ω, |f ω| ∂P) ≤ ∫ ω, G ω ∂P := by
  have hi := hG.mono' hf.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using h)
  exact ⟨hi, integral_mono_ae hi.abs hG h⟩

theorem tel_sum_integral_on_window (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    {B : ℝ} (hB : 0 ≤ B) (φ : ℝ → ℝ) (hφ : Measurable φ) (hφb : ∀ b, |φ b| ≤ 1)
    (hcont : ∀ i < pr.m, ∀ᵐ ω ∂P, ∀ y, continuation μ t L pr ω i y ≠ ⊥)
    (hdom : ∀ i ≤ pr.m, ∃ G : Config 1 → ℝ, Integrable G P ∧
      ∀ᵐ ω ∂P, ∀ b, |b| ≤ B → |(dispMin μ t L d pr ω i b).toReal| ≤ G ω) :
    (∀ i ∈ Finset.range pr.m, Integrable (fun ω => ∫ b in (-B)..B,
      φ b * dStar μ t L d n pr ω i b) (sampleLaw F)) ∧
    ∑ i ∈ Finset.range pr.m, (∫ ω, (∫ b in (-B)..B, φ b * dStar μ t L d n pr ω i b) ∂sampleLaw F) =
      ∫ b in (-B)..B, φ b * ((∫ ω, (dispMin μ t L d pr ω pr.m b).toReal ∂P) -
        ∫ ω, (dispMin μ t L d pr ω 0 b).toReal ∂P) := by
  have hB' : -B ≤ B := by linarith only [hB]
  let ν := (volume : Measure ℝ).restrict (Ioc (-B) B)
  let V (i : ℕ) (q : Config 1 × ℝ) := (dispMin μ t L d pr q.1 i q.2).toReal
  let Ap (i : ℕ) (q : RSample × ℝ) := (vPlus μ t L d pr q.1 i q.2).toReal
  let Am (i : ℕ) (q : RSample × ℝ) := (vMinus μ t L d n pr q.1 i q.2).toReal
  let Ex (i : ℕ) (b : ℝ) := ∫ ω, V i (ω, b) ∂P
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  have hp := FPPCurvature.measurePreserving_primaryField F hP
  have hmV (i : ℕ) : Measurable (V i) := (tel_measurable_dispMin μ t L d pr i).ereal_toReal
  have hmAp (i : ℕ) : Measurable (Ap i) := (tel_measurable_vPlus μ t L d pr i).ereal_toReal
  have hmAm (i : ℕ) : Measurable (Am i) := (tel_measurable_vMinus μ t L d n pr i).ereal_toReal
  have hbound {b : ℝ} (hb : b ∈ Ioc (-B) B) := abs_le.mpr ⟨hb.1.le, hb.2⟩
  have hV {i : ℕ} (hi : i ≤ pr.m) :
      ∃ M : ℝ, ∀ b ∈ Ioc (-B) B, Integrable (fun ω => V i (ω, b)) P ∧
        ∫ ω, |V i (ω, b)| ∂P ≤ M := by
    obtain ⟨G, hG, hGi⟩ := hdom i hi
    refine ⟨∫ ω, G ω ∂P, fun b hb => ?_⟩
    exact tel_integrable_section_of_bound (tel_measurable_dispMin_at_lag μ t L d pr i b) hG
      (hGi.mono fun ω hω => hω b (hbound hb))
  have hAp {i : ℕ} (hi : i < pr.m) :
      ∃ M : ℝ, ∀ b ∈ Ioc (-B) B, Integrable (fun ω => Ap i (ω, b)) (sampleLaw F) ∧
        ∫ ω, |Ap i (ω, b)| ∂sampleLaw F ≤ M := by
    obtain ⟨M, hM⟩ := hV (Nat.succ_le_of_lt hi)
    refine ⟨M, fun b hb => ⟨hp.integrable_comp_of_integrable (hM b hb).1, ?_⟩⟩
    have hm : Measurable (fun ω : Config 1 => |V (i + 1) (ω, b)|) :=
      continuous_abs.measurable.comp (tel_measurable_dispMin_at_lag μ t L d pr (i + 1) b)
    change (∫ ω, |V (i + 1) (primaryField ω, b)| ∂sampleLaw F) ≤ M
    rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable, hp.map_eq]
    exact (hM b hb).2
  have hAm {i : ℕ} (hi : i < pr.m) :
      ∃ M : ℝ, ∀ b ∈ Ioc (-B) B, Integrable (fun ω => Am i (ω, b)) (sampleLaw F) ∧
        ∫ ω, |Am i (ω, b)| ∂sampleLaw F ≤ M := by
    obtain ⟨M, hM⟩ := hV hi.le
    refine ⟨M, fun b hb => ?_⟩
    have hmp := tel_measurePreserving_lagModField F hP μ t L d n pr i b
    have hEq : (fun ω => Am i (ω, b)) =ᵐ[sampleLaw F]
        (fun ω => V i (lagModField μ t L d n pr ω i b, b)) :=
      (tel_ae_vMinus_eq_dispMin_mod F P hP μ t L d n pr hi b (hcont i hi)).mono
        fun _ h => congrArg EReal.toReal h
    refine ⟨(hmp.integrable_comp_of_integrable (hM b hb).1).congr hEq.symm, ?_⟩
    rw [integral_congr_ae (hEq.mono fun _ h => congrArg abs h)]
    have hm : Measurable (fun ω : Config 1 => |V i (ω, b)|) :=
      continuous_abs.measurable.comp (tel_measurable_dispMin_at_lag μ t L d pr i b)
    rw [← integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable, hmp.map_eq]
    exact (hM b hb).2
  have hφprod {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {f : Ω × ℝ → ℝ}
      (hf : Integrable f (Q.prod ν)) :
      Integrable (fun q => φ q.2 * f q) (Q.prod ν) :=
    hf.norm.mono' ((hφ.comp measurable_snd).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hφb _))
  have hPprod (i : ℕ) (hi : i ≤ pr.m) : Integrable (V i) (P.prod ν) := by
    obtain ⟨M, hM⟩ := hV hi
    exact tel_integrable_prod_on_window (hmV i) hM
  have hsample (i : ℕ) (hi : i < pr.m) :
      Integrable (fun q : RSample × ℝ => φ q.2 * dStar μ t L d n pr q.1 i q.2)
        ((sampleLaw F).prod ν) := by
    obtain ⟨Mp, hp⟩ := hAp hi
    obtain ⟨Mm, hm⟩ := hAm hi
    exact hφprod ((tel_integrable_prod_on_window (hmAp i) hp).sub
      (tel_integrable_prod_on_window (hmAm i) hm))
  have hφEx (i : ℕ) (hi : i ≤ pr.m) : Integrable (fun b => φ b * Ex i b) ν := by
    simpa only [Ex, integral_const_mul] using (hφprod (hPprod i hi)).integral_prod_right
  have hstep (i : ℕ) (hi : i < pr.m) (b : ℝ) (hb : b ∈ Ioc (-B) B) :
      ∫ ω, φ b * dStar μ t L d n pr ω i b ∂sampleLaw F =
        φ b * (Ex (i + 1) b - Ex i b) := by
    obtain ⟨_, hVi⟩ := hV hi.le
    obtain ⟨_, hpi⟩ := hAp hi
    obtain ⟨_, hmi⟩ := hAm hi
    have hpEq : (∫ ω, Ap i (ω, b) ∂sampleLaw F) = Ex (i + 1) b := by
      have hm := tel_measurable_dispMin_at_lag μ t L d pr (i + 1) b
      change ∫ ω, V (i + 1) (primaryField ω, b) ∂sampleLaw F = _
      rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable, hp.map_eq]
    have hmEq : (∫ ω, Am i (ω, b) ∂sampleLaw F) = Ex i b := by
      have hm := tel_measurable_dispMin_at_lag μ t L d pr i b
      rw [(tel_integral_vMinus_eq_integral_dispMin F P hP μ t L d n pr hi b (hcont i hi)
        (hVi b hb).1).2.2]
      change ∫ ω, V i (primaryField ω, b) ∂sampleLaw F = _
      rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable, hp.map_eq]
    rw [integral_const_mul]
    change φ b * (∫ ω, Ap i (ω, b) - Am i (ω, b) ∂sampleLaw F) = _
    rw [integral_sub (hpi b hb).1 (hmi b hb).1, hpEq, hmEq]
  simp only [intervalIntegral.integral_of_le hB']
  refine ⟨fun i hi => (hsample i (Finset.mem_range.mp hi)).integral_prod_left, ?_⟩
  change (∑ i ∈ Finset.range pr.m, ∫ ω, (∫ b, φ b * dStar μ t L d n pr ω i b ∂ν) ∂sampleLaw F) =
    ∫ b, φ b * (Ex pr.m b - Ex 0 b) ∂ν
  have hstepInt (i : ℕ) (hi : i ∈ Finset.range pr.m) :
      (∫ ω, (∫ b, φ b * dStar μ t L d n pr ω i b ∂ν) ∂sampleLaw F) =
        ∫ b, φ b * (Ex (i + 1) b - Ex i b) ∂ν := by
    have hi' := Finset.mem_range.mp hi
    rw [integral_integral_swap (hsample i hi')]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun b hb => hstep i hi' b hb)
  rw [Finset.sum_congr rfl hstepInt, ← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with b
    simp only [mul_sub]
    exact Finset.sum_range_sub (fun i => φ b * Ex i b) pr.m
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    simp_rw [mul_sub]
    exact (hφEx (i + 1) (Nat.succ_le_of_lt hi')).sub (hφEx i hi'.le)

end FPPCurvature

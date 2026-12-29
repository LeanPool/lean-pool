/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.ZSd
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PositiveTime
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.InputPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PositiveRestriction
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TransformWord
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.ElementaryTransform
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TransformSteps
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.IsOcyTransform
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.OCYTransform
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.BrownianInputLawProbability
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.ReversedRows
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaState
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TriangleCoordinates
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TriangleEntry
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.WhittakerEnergy
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.WhittakerValue
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.EnsemblePoint
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PastPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PastRestriction
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaGeneratorValue
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.IsConservativeTransitionSemigroup
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.HasTransitionKernels
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.HasTodaGenerator

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Ensemble aux -/

@[expose] public section

/-!
# Definitions and entrance analysis for the O'Connell--Yor transform

Source: O'Connell 0910.0069, the geometric transform preceding `gmy`,
`sym`, and `dp`. The approved definitions are retained literally.
The analytic construction factors each elementary integral into a positive
power of time and a positive continuous normalization, with its integrability
certificate. The continuous remainder extends to time zero; the ensemble
itself is defined only at positive time.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

/-- A normalized power-weighted integral used at the entrance in O'Connell
`gmy`. The value, integrability and strict positivity are retained together. -/
noncomputable def normalizedIntegral (p : ℕ) (f : C(ℝ≥0, ℝ)) :
    {g : C(ℝ≥0, ℝ) // ∀ t : ℝ≥0,
      IntervalIntegrable (fun u : ℝ => (u.toNNReal : ℝ) ^ p *
        Real.exp (f (t * u.toNNReal))) volume 0 1 ∧
      0 < g t ∧ g t = ∫ u in (0 : ℝ)..1,
        (u.toNNReal : ℝ) ^ p * Real.exp (f (t * u.toNNReal))} := by
  let J : ℝ≥0 → ℝ := fun t => ∫ u in (0 : ℝ)..1,
    (u.toNNReal : ℝ) ^ p * Real.exp (f (t * u.toNNReal))
  have hc : Continuous (fun q : ℝ≥0 × ℝ =>
      (q.2.toNNReal : ℝ) ^ p * Real.exp (f (q.1 * q.2.toNNReal))) := by
    fun_prop
  have hJ : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
  refine ⟨⟨J, hJ⟩, fun t => ?_⟩
  have hi : IntervalIntegrable (fun u : ℝ => (u.toNNReal : ℝ) ^ p *
      Real.exp (f (t * u.toNNReal))) volume 0 1 :=
    (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  refine ⟨hi, ?_, rfl⟩
  apply intervalIntegral.intervalIntegral_pos_of_pos_on hi _ zero_lt_one
  intro u hu
  exact mul_pos (pow_pos (by simpa only [Real.coe_toNNReal u hu.1.le] using hu.1) p)
    (Real.exp_pos _)

/-- The entrance-normalizing integral in O'Connell `gmy` varies continuously
with the continuous remainder path. -/
theorem continuous_normalizedIntegral (p : ℕ) :
    Continuous (fun f : C(ℝ≥0, ℝ) => (normalizedIntegral p f).val) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Continuous (fun q : (C(ℝ≥0, ℝ) × ℝ≥0) × ℝ =>
      (q.2.toNNReal : ℝ) ^ p * Real.exp (q.1.1 (q.1.2 * q.2.toNNReal))) := by
    fun_prop
  change Continuous (fun q : C(ℝ≥0, ℝ) × ℝ≥0 => ∫ u in (0 : ℝ)..1,
    (u.toNNReal : ℝ) ^ p * Real.exp (q.1 (q.2 * u.toNNReal)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1

/-- Integrating a continuous real-line function on positive times in O'Connell
`gmy` agrees with its ordinary interval integral. -/
theorem positiveTime_integral (F : C(ℝ, ℝ)) (t : PositiveTime) :
    IntegrableOn (fun s : PositiveTime => F s.val) (Iic t)
      (volume.comap (Subtype.val : PositiveTime → ℝ)) ∧
    (∫ s in Iic t, F s.val ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) =
      ∫ s in (0 : ℝ)..t.val, F s := by
  have hpre : (Subtype.val : PositiveTime → ℝ) ⁻¹' Ioc 0 t.val = Iic t := by
    ext x
    simp only [mem_preimage, mem_Ioc, mem_Iic]
    exact and_iff_right x.property
  have hsub : Ioc 0 t.val ⊆ Set.range (Subtype.val : PositiveTime → ℝ) := by
    intro x hx
    exact ⟨⟨x, hx.1⟩, rfl⟩
  have hi := (MeasurableEmbedding.subtypeVal measurableSet_Ioi).integrableOn_iff_comap
    (f := fun x : ℝ => F x) (μ := volume) hsub
  refine ⟨?_, ?_⟩
  · rw [← hpre]
    exact hi.mp (F.continuous.intervalIntegrable 0 t.val).1
  · rw [← integral_indicator measurableSet_Iic]
    let H : ℝ → ℝ := (Iic t.val).indicator F
    have heq : (Iic t).indicator (fun s : PositiveTime => F s.val) =
        fun s : PositiveTime => H s.val := by
      funext x
      change (if x.val ≤ t.val then F x.val else 0) = (if x.val ≤ t.val then F x.val else 0)
      rfl
    rw [heq, integral_subtype_comap measurableSet_Ioi H]
    rw [setIntegral_indicator measurableSet_Iic]
    have hs : Ioi (0 : ℝ) ∩ Iic t.val = Ioc 0 t.val := by ext x; rfl
    rw [hs, intervalIntegral.integral_of_le t.property.le]

/-- The power-weighted entrance integral in O'Connell `gmy` factors into a
positive power of time and a strictly positive continuous normalization. -/
theorem power_integral_normalization (p : ℕ) (f : C(ℝ≥0, ℝ)) (t : PositiveTime) :
    IntegrableOn (fun s : PositiveTime => s.val ^ p * Real.exp (f s.val.toNNReal))
      (Iic t) (volume.comap (Subtype.val : PositiveTime → ℝ)) ∧
    0 < (∫ s in Iic t, s.val ^ p * Real.exp (f s.val.toNNReal)
      ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) ∧
    (∫ s in Iic t, s.val ^ p * Real.exp (f s.val.toNNReal)
      ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) =
        t.val ^ (p + 1) * (normalizedIntegral p f).val t.val.toNNReal := by
  let F : C(ℝ, ℝ) := ⟨fun s => (s.toNNReal : ℝ) ^ p * Real.exp (f s.toNNReal),
    by fun_prop⟩
  have heq : (fun s : PositiveTime => F s.val) =
      fun s : PositiveTime => s.val ^ p * Real.exp (f s.val.toNNReal) := by
    funext s
    simp only [F, ContinuousMap.coe_mk, Real.coe_toNNReal _ s.property.le]
  obtain ⟨hi, hI⟩ := positiveTime_integral F t
  rw [heq] at hi hI
  have hscale : (∫ s in (0 : ℝ)..t.val, F s) =
      t.val ^ (p + 1) * (normalizedIntegral p f).val t.val.toNNReal := by
    have hchange := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun s : ℝ => F s) t.val
    simp only [smul_eq_mul, mul_zero, mul_one] at hchange
    rw [← hchange]
    have he : (fun u : ℝ => F (t.val * u)) = fun u : ℝ =>
        t.val ^ p * ((u.toNNReal : ℝ) ^ p *
          Real.exp (f (t.val.toNNReal * u.toNNReal))) := by
      funext u
      simp only [F, ContinuousMap.coe_mk, Real.toNNReal_mul t.property.le,
        NNReal.coe_mul, Real.coe_toNNReal _ t.property.le, mul_pow]
      ring
    rw [he, intervalIntegral.integral_const_mul,
      ← ((normalizedIntegral p f).property t.val.toNNReal).2.2]
    rw [pow_succ]
    ring
  refine ⟨hi, ?_, hI.trans hscale⟩
  rw [hI, hscale]
  exact mul_pos (pow_pos t.property _) ((normalizedIntegral p f).property _).2.1

/-- Continuous remainders plus their logarithmic entrance exponents describe
the intermediate curves in O'Connell `gmy`. -/
noncomputable def logLift (N : ℕ) (c : Fin (N + 1) → ℤ) (f : InputPaths N) :
    EnsemblePaths N := fun j =>
  ⟨fun t => (c j : ℝ) * Real.log t.val + f j t.val.toNNReal, by
    apply Continuous.add
    · exact continuous_const.mul (continuous_subtypeVal.log (fun t => t.property.ne'))
    · fun_prop⟩

/-- The continuous remainder update for one elementary transform in O'Connell
`gmy`, normalized by the power of time at that step. -/
noncomputable def regularizedStep (N : ℕ) (i : Fin N) (f : InputPaths N) :
    InputPaths N :=
  let J := normalizedIntegral i.val (f i.succ - f i.castSucc)
  fun j => ⟨fun t => f j t + Real.log (J.val t) *
    ((Pi.single i.castSucc 1 : Fin (N + 1) → ℝ) j -
      (Pi.single i.succ 1 : Fin (N + 1) → ℝ) j), by
      exact (f j).continuous.add ((J.val.continuous.log (fun t => (J.property t).2.1.ne')).mul
        continuous_const)⟩

/-- The normalized elementary update in O'Connell `gmy` is continuous on its
continuous remainder paths, including at entrance time zero. -/
theorem continuous_regularizedStep (N : ℕ) (i : Fin N) :
    Continuous (regularizedStep N i) := by
  apply continuous_pi
  intro j
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hdiff : Continuous (fun f : InputPaths N => f i.succ - f i.castSucc) :=
    (continuous_apply i.succ).sub (continuous_apply i.castSucc)
  have hJ := (continuous_normalizedIntegral i.val).comp hdiff
  have he : Continuous (fun q : InputPaths N × ℝ≥0 =>
      (normalizedIntegral i.val (q.1 i.succ - q.1 i.castSucc)).val q.2) :=
    continuous_eval.comp ((hJ.comp continuous_fst).prodMk continuous_snd)
  exact (continuous_eval.comp
    (((continuous_apply j).comp continuous_fst).prodMk continuous_snd)).add
      ((he.log (fun q => ((normalizedIntegral i.val
        (q.1 i.succ - q.1 i.castSucc)).property q.2).2.1.ne')).mul continuous_const)

/-- A nonnegative entrance exponent permits the elementary integral in
O'Connell `gmy`, and its normalized remainder is the continuous update. -/
theorem regularizedStep_spec (N : ℕ) (i : Fin N) (c : Fin (N + 1) → ℤ)
    (f : InputPaths N) (hgap : c i.succ - c i.castSucc = (i.val : ℤ)) :
    elementaryTransform N i (logLift N c f)
      (logLift N (fun j => c j + (i.val + 1 : ℤ) *
        ((Pi.single i.castSucc 1 : Fin (N + 1) → ℤ) j -
          (Pi.single i.succ 1 : Fin (N + 1) → ℤ) j)) (regularizedStep N i f)) := by
  have heq : (fun s : PositiveTime =>
      Real.exp (logLift N c f i.succ s - logLift N c f i.castSucc s)) =
      fun s : PositiveTime => s.val ^ i.val *
        Real.exp ((f i.succ - f i.castSucc) s.val.toNNReal) := by
    funext s
    have hg : (c i.succ : ℝ) - (c i.castSucc : ℝ) = (i.val : ℝ) := by
      exact_mod_cast hgap
    change Real.exp ((c i.succ : ℝ) * Real.log s.val + f i.succ s.val.toNNReal -
      ((c i.castSucc : ℝ) * Real.log s.val + f i.castSucc s.val.toNNReal)) = _
    rw [show (c i.succ : ℝ) * Real.log s.val + f i.succ s.val.toNNReal -
        ((c i.castSucc : ℝ) * Real.log s.val + f i.castSucc s.val.toNNReal) =
        (i.val : ℝ) * Real.log s.val +
          (f i.succ s.val.toNNReal - f i.castSucc s.val.toNNReal) by
      rw [← hg]; ring]
    rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log s.property]
    rfl
  intro t
  have ht : (0 : ℝ) < t.val := t.property
  obtain ⟨hi, hp, hv⟩ := power_integral_normalization i.val (f i.succ - f i.castSucc) t
  rw [heq]
  refine ⟨hi, hp, fun j => ?_⟩
  have hl : Real.log (∫ s in Iic t, s.val ^ i.val *
      Real.exp ((f i.succ - f i.castSucc) s.val.toNNReal)
      ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) =
      (i.val + 1 : ℝ) * Real.log t.val +
        Real.log ((normalizedIntegral i.val (f i.succ - f i.castSucc)).val t.val.toNNReal) := by
    rw [hv]
    have hpow : t.val ^ (i.val + 1) ≠ 0 := (pow_pos ht _).ne'
    have hJ : (normalizedIntegral i.val (f i.succ - f i.castSucc)).val
        t.val.toNNReal ≠ 0 :=
      ((normalizedIntegral i.val (f i.succ - f i.castSucc)).property _).2.1.ne'
    rw [Real.log_mul hpow hJ, Real.log_pow]
    push_cast
    rfl
  rw [hl]
  simp only [logLift, regularizedStep, ContinuousMap.coe_mk, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_one, Int.cast_sub, Pi.single_apply]
  split_ifs <;> norm_num <;> ring

/-- Lifting fixed entrance exponents in O'Connell `gmy` is continuous in the
continuous remainder paths. -/
theorem continuous_logLift (N : ℕ) (c : Fin (N + 1) → ℤ) :
    Continuous (logLift N c) := by
  apply continuous_pi
  intro j
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : InputPaths N × PositiveTime =>
    (c j : ℝ) * Real.log q.2.val + q.1 j q.2.val.toNNReal)
  apply Continuous.add
  · exact continuous_const.mul
      ((continuous_subtypeVal.comp continuous_snd).log (fun q => q.2.property.ne'))
  · exact continuous_eval.comp
      (((continuous_apply j).comp continuous_fst).prodMk (by fun_prop))

/-- The continuous remainder representation in O'Connell `gmy` gives a uniform
quantitative logarithmic entrance bound on all curves up to time one. -/
theorem logLift_entrance_bound (N : ℕ) (c : Fin (N + 1) → ℤ) (f : InputPaths N) :
    ∃ C : ℝ, ∀ (j : Fin (N + 1)) (t : PositiveTime), t.val ≤ 1 →
      |logLift N c f j t - (c j : ℝ) * Real.log t.val| ≤ C := by
  have hc : Continuous (fun q : Fin (N + 1) × ℝ≥0 => f q.1 q.2) :=
    continuous_eval.comp
      (((continuous_of_discreteTopology : Continuous f).comp continuous_fst).prodMk continuous_snd)
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1))).bddAbove_image
    hc.abs.continuousOn
  refine ⟨C, fun j t ht => ?_⟩
  change |(c j : ℝ) * Real.log t.val + f j t.val.toNNReal -
    (c j : ℝ) * Real.log t.val| ≤ C
  rw [add_sub_cancel_left]
  apply hC
  refine ⟨(j, t.val.toNNReal), ⟨mem_univ _, ⟨bot_le, ?_⟩⟩, rfl⟩
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ t.property.le]
  exact ht

end PathLaws.Polymer.OCY

end

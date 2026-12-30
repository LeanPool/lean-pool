/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Pin
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.PowPinMonge
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Transfer from strip to free passage time in expectation using a prescribed strip path. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

/-- At slopes in the unit chart, a prescribed strip path bounds the mean loss on
the exception to the pointwise strip comparison. -/
theorem meanExcess_expected_strip_error
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {b : ℝ} (hb : 0 < b) (hexp : Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    {n : ℕ} (hn : 2 ≤ n) (y : ℤ)
    (hy : |(y : ℝ)| ≤ n) {e Q : ℝ} (he : 0 ≤ e) (hQ : 0 ≤ Q)
    (hcomp : P {ω | (passageTime ω (vtx 0 0) (vtx n y) : ℝ≥0∞) +
          ENNReal.ofReal e < stripTime 0 n ω (vtx 0 0) (vtx n y)} ≤ ENNReal.ofReal Q) :
    let M := ∫ x : ℝ≥0, Real.exp (b * x) ∂F
    (∫ ω, powEndpointTime n ω 0 y ∂P) ≤
      (∫ ω, (passageTime ω (vtx 0 0) (vtx n y) : ℝ) ∂P) +
      e + ((Real.log M / b) * (3 * n) * Q + b⁻¹) := by
  let M := ∫ x : ℝ≥0, Real.exp (b * x) ∂F
  let Free (ω : Config 1) := (passageTime ω (vtx 0 0) (vtx n y) : ℝ)
  let S (ω : Config 1) := powEndpointTime n ω 0 y
  let E := {ω | (passageTime ω (vtx 0 0) (vtx n y) : ℝ≥0∞) +
          ENNReal.ofReal e < stripTime 0 n ω (vtx 0 0) (vtx n y)}
  have hE : MeasurableSet E := measurableSet_lt ((measurable_passageTime _
  _).coe_nnreal_ennreal.add_const _)
    (measurable_stripTime _ _ _ _)
  have hM : 1 ≤ M := by
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono (integrable_const (1 : ℝ)) hexp (fun x => Real.one_le_exp (by positivity))
  obtain ⟨γ, hγ, hpath, hlen⟩ := exists_isStripWalk_isPath_length_le
    (by exact_mod_cast hn : (0 : ℤ) + 2 ≤ (n : ℤ))
    (show InStrip 0 n (vtx 0 0) from ⟨le_rfl, Int.natCast_nonneg n⟩)
    (show InStrip 0 n (vtx n y) from ⟨Int.natCast_nonneg n, le_rfl⟩)
  have hlen' : (γ.length : ℝ) ≤ 3 * n := by
    have hh : ((l1Norm (vtx n y - vtx 0 0) : ℕ) : ℝ) = n + |(y : ℝ)| := by
      have he : ((l1Norm (vtx n y - vtx 0 0) : ℕ) : ℤ) = n + |y| := by
        simp only [l1Norm, Nat.cast_add, Int.natCast_natAbs, Fin.sum_univ_one]
        change |(n : ℤ) - 0| + |y - 0| = _
        rw [sub_zero, sub_zero, abs_of_nonneg (Int.natCast_nonneg n)]
      exact_mod_cast he
    have hh' : (γ.length : ℝ) ≤ (l1Norm (vtx n y - vtx 0 0) : ℝ) + 2 := by exact_mod_cast hlen
    rw [hh] at hh'
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hh', hy, hnr]
  let R : ℝ := Real.log M / b * γ.length
  have hR : 0 ≤ R := mul_nonneg (div_nonneg (Real.log_nonneg hM) hb.le) (Nat.cast_nonneg _)
  let W (ω : Config 1) := Real.exp (-b * R) * Real.exp (b * (walkCost ω γ : ℝ))
  have hW : Integrable W P := (IsIIDWeights.integrable_exp_mul_walkCost hP γ
  hpath.isTrail.edges_nodup hexp).const_mul _
  have hWint : (∫ ω, W ω ∂P) = 1 := by
    change (∫ ω, Real.exp (-b * R) * Real.exp (b * (walkCost ω γ : ℝ)) ∂P) = 1
    rw [integral_const_mul]
    change Real.exp (-b * R) * mgf (fun ω => (walkCost ω γ : ℝ)) P b = 1
    rw [IsIIDWeights.mgf_walkCost hP γ hpath.isTrail.edges_nodup]
    change Real.exp (-b * R) * M ^ γ.length = 1
    have harg : -b * R = -(Real.log M * γ.length) := by dsimp [R]; field_simp
    rw [harg, Real.exp_neg, mul_comm (Real.log M), Real.exp_natCast_mul,
      Real.exp_log (zero_lt_one.trans_le hM), inv_mul_cancel₀ (pow_ne_zero _ (zero_lt_one.trans_le
      hM).ne')]
  have hF := integrable_coe_of_exp hb hexp
  have hT : Integrable Free P := IsIIDWeights.integrable_passageTime hP hF _ _
  have hS : Integrable S P := pow_integrable_stripTime_toReal F hF P hP hn 0 y
  have hI : Integrable (E.indicator (fun _ => R)) P := (integrable_const _).indicator hE
  have hdom (ω : Config 1) : S ω ≤ (Free ω + e) + E.indicator (fun _ => R) ω + b⁻¹ * W ω := by
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw]
      have hwalk : S ω ≤ (walkCost ω γ : ℝ) := by
        simpa only [S, powEndpointTime, ENNReal.coe_toReal] using
          ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost 0 n ω γ hγ)
      have hxp : b * ((walkCost ω γ : ℝ) - R) ≤ W ω := by
        dsimp only [W]
        rw [← Real.exp_add, show -b * R + b * (walkCost ω γ : ℝ) =
          b * ((walkCost ω γ : ℝ) - R) by ring]
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have hh : (walkCost ω γ : ℝ) - R ≤ b⁻¹ * W ω := by
        rw [inv_mul_eq_div, le_div_iff₀ hb, mul_comm]
        exact hxp
      linarith only [hwalk, hh, NNReal.coe_nonneg (passageTime ω (vtx 0 0) (vtx n y)), he]
    · rw [indicator_of_notMem hw, add_zero]
      have hle : stripTime 0 n ω (vtx 0 0) (vtx n y) ≤
          (passageTime ω (vtx 0 0) (vtx n y) : ℝ≥0∞) + ENNReal.ofReal e := le_of_not_gt hw
      have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
        ENNReal.ofReal_ne_top⟩) hle
      rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal he] at hh
      exact hh.trans (le_add_of_nonneg_right (by dsimp [W]; positivity))
  have hmean := integral_mono hS (((hT.add (integrable_const e)).add hI).add (hW.const_mul b⁻¹))
    hdom
  rw [integral_add' (((hT.add (integrable_const e)).add hI)) (hW.const_mul _),
    integral_add' (hT.add (integrable_const e)) hI, integral_add' hT (integrable_const e),
    integral_const_mul, hWint, integral_indicator_const R hE] at hmean
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at hmean
  have hprob : P.real E ≤ Q :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P E) hQ).mp hcomp
  have hR' : R ≤ (Real.log M / b) * (3 * n) :=
    mul_le_mul_of_nonneg_left hlen' (div_nonneg (Real.log_nonneg hM) hb.le)
  linarith only [hmean, mul_le_mul hR' hprob (by positivity : 0 ≤ P.real E)
    (hR.trans hR')]

end FPPCurvature

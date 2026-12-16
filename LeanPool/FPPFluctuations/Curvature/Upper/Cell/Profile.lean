/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
import LeanPool.FPPFluctuations.Curvature.Natural.Small.Variance
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Tactic.Linarith

/-! The length-one profile controls the effect of bounded lattice rounding (pl:939–940). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology

private theorem upperCell_exists_positive_error (P : Measure (Config 1)) [IsProbabilityMeasure P]
  (m : ℝ)
    (hvar : 0 < evariance (fun ω => (passageTime ω 0 (vtx 1 0) : ℝ)) P) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < P {ω | ε < |(passageTime ω 0 (vtx 1 0) : ℝ) - m|} := by
  let X := fun ω => (passageTime ω 0 (vtx 1 0) : ℝ)
  by_contra! h
  have ha (j : ℕ) : ∀ᵐ ω ∂P, |X ω - m| ≤ 1 / ((j : ℝ) + 1) := by
    rw [ae_iff]
    simp only [not_le]
    exact le_antisymm (h _ (by positivity)) bot_le
  have he : X =ᵐ[P] fun _ => m := by
    filter_upwards [ae_all_iff.mpr ha] with ω hω
    by_contra hne
    have hp : 0 < |X ω - m| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨j, hj⟩ := exists_nat_ge (1 / |X ω - m|)
    have hlt : 1 / |X ω - m| < (j : ℝ) + 1 := hj.trans_lt (by linarith)
    have hbad : 1 < ((j : ℝ) + 1) * |X ω - m| := (div_lt_iff₀ hp).mp hlt
    have hgood := (le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mp (hω j)
    linarith only [hbad, hgood]
  have hv : evariance (fun _ : Config 1 => m) P = 0 :=
    (evariance_eq_zero_iff aemeasurable_const).mpr (by simp)
  exact hvar.ne' ((evariance_congr he).trans hv)

/-- A nonconstant passage time at length one bounds the ratio of the profile parameter to
the square of its frame amplitude. -/
theorem exists_upperCell_profile_x_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {ρ D : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (hD : 0 < D) :
    ∃ H : ℝ, 0 < H ∧ ∀ (n : ℕ) (Z x : ℝ), 1 ≤ n → 1 ≤ Z → 1 ≤ x →
      UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
      x ≤ H * Z ^ 2 := by
  have hz : vtx 1 0 ≠ 0 := by
    intro h
    have hh := congrArg Prod.fst h
    change (1 : ℤ) = 0 at hh
    exact one_ne_zero hh
  obtain ⟨ε, hε, hm⟩ := upperCell_exists_positive_error P (slopeCost μ 0)
    (evariance_passageTime_pos F hF P hP _ hz)
  let m := P {ω | ε < |(passageTime ω 0 (vtx 1 0) : ℝ) - slopeCost μ 0|}
  have hmR : 0 < m.toReal := ENNReal.toReal_pos hm.ne' (measure_ne_top P _)
  obtain ⟨V, hV⟩ := eventually_atTop.1
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hmR))
  let v := max 1 V
  have hv : 1 ≤ v := le_max_left _ _
  have hsmall : ENNReal.ofReal (Real.exp (-v)) < m := by
    have h := ENNReal.ofReal_lt_ofReal_iff hmR |>.2 (hV v (le_max_right _ _))
    have hmfin : m ≠ ∞ := measure_ne_top P _
    rwa [ENNReal.ofReal_toReal hmfin] at h
  obtain ⟨_, E, _, hE, hbounds⟩ := envelopeB_bounds_of_abs_le μ hρ hρ' 1
  let H := v + D * v * (2 * E) / ε
  have hH : 0 < H := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hv) (by positivity)
  refine ⟨H, hH, ?_⟩
  intro n Z x hn hZ hx hprofile
  have hvH : v ≤ H := le_add_of_nonneg_right (by positivity)
  have hZ₂ : 1 ≤ Z ^ 2 := one_le_pow₀ hZ
  by_contra! hbad
  have hvx : v ≤ x := (hvH.trans (le_mul_of_one_le_right hH.le hZ₂)).trans hbad.le
  have hq : 0 ≤ v / x := by positivity
  have hq' := (div_le_one (zero_lt_one.trans_le hx)).mpr hvx
  have hmax : max (v / x) ((v / x) ^ 2) = v / x :=
    max_eq_left (by nlinarith only [mul_nonneg hq (sub_nonneg.mpr hq')])
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : max 1 (((1 : ℝ) / n) ^ ((1 - ρ) / 4)) = 1 :=
    max_eq_left (Real.rpow_le_one (by positivity)
      ((div_le_one (zero_lt_one.trans_le hnR)).mpr hnR) (by linarith only [hρ']))
  have he := (hbounds 0 (by norm_num) Z 1 hZ le_rfl).2.1
  rw [Real.one_rpow, Real.sqrt_one, mul_one, mul_one] at he
  have henv : envelopeB μ ρ Z 1 0 ≤ (2 * E) * Z ^ 2 := he.trans (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hZ) (show 0 ≤ Z * E by positivity)])
  have hcoef : D * v * (2 * E) * Z ^ 2 ≤ ε * x := by
    have ha : D * v * (2 * E) / ε ≤ H := le_add_of_nonneg_left (zero_le_one.trans hv)
    have hb := (div_le_iff₀ hε).mp ha
    nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg Z),
      mul_le_mul_of_nonneg_left hbad.le hε.le]
  have hth : D * (v / x) * envelopeB μ ρ Z 1 0 ≤ ε := calc
    _ ≤ D * (v / x) * ((2 * E) * Z ^ 2) :=
      mul_le_mul_of_nonneg_left henv (by positivity)
    _ = (D * v * (2 * E) * Z ^ 2) / x := by ring
    _ ≤ ε := (div_le_iff₀ (zero_lt_one.trans_le hx)).mpr (by linarith only [hcoef])
  have ht := hprofile 1 le_rfl 0 (by norm_num) v hv
  simp only [Nat.cast_one, Int.cast_zero, zero_div, hA, mul_one, one_mul, hmax] at ht
  exact hsmall.not_ge ((measure_mono fun _ hω => hth.trans_lt hω).trans ht)

end FPPCurvature

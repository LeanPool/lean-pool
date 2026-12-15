/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.StripCompare
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative trials in a strip

A rounded trial endpoint pays the tangent remainder, a bounded rounding
cost, and the free-to-strip transfer error. A negative trial of fixed
probability converts a nonnegative mean into a lower bound on the positive part.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance Asymptotics
open scoped NNReal ENNReal Topology Asymptotics

namespace FPPLattice

theorem regDouble_eventually_trial_errors {c k B D E : ℝ} (hc : 0 < c) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      D * Real.log n ^ D + B ≤ (c / 2) * (k * (n : ℝ) ^ (1 / 4 : ℝ)) ∧
        E * (n : ℝ) ^ (-(1 : ℝ)) ≤ c / 2 := by
  have hlog := (isLittleO_log_rpow_rpow_atTop D
    (by norm_num : (0 : ℝ) < 1 / 4)).const_mul_left D
  have hconst : (fun _ : ℝ => B) =o[atTop] fun r : ℝ => r ^ (1 / 4 : ℝ) := by
    exact Asymptotics.isLittleO_const_left.mpr (Or.inr
      (tendsto_atTop_mono (fun x => le_abs_self (x ^ (1 / 4 : ℝ)))
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))))
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have herr := hcast.eventually ((hlog.add hconst).bound (show 0 < c / 2 * k by positivity))
  have hprob := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul E).comp
    hcast
  have hprob' : ∀ᶠ n : ℕ in atTop, E * (n : ℝ) ^ (-(1 : ℝ)) ≤ c / 2 :=
    (show Tendsto _ _ (𝓝 (0 : ℝ)) by simpa only [Function.comp_def, mul_zero] using
      hprob).eventually
      (eventually_le_nhds (half_pos hc))
  apply eventually_atTop.mp
  filter_upwards [herr, hprob'] with n h hn
  refine ⟨?_, hn⟩
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), mul_assoc] at h
  exact (le_abs_self _).trans (by simpa only [mul_assoc] using h)

theorem regDouble_trial_measure (P : Measure (Config 1))
    (μ : PtNorm 1) {n : ℕ} {t v H c D : ℝ}
    (hc : 0 < c) {b : ℝ} {z : ℤ}
    (hneg : ENNReal.ofReal c ≤ P {ω |
      (passageTime ω 0 (vtx n z) : ℝ) < n * slopeCost μ (t + v) - c * scaleR μ n (t + v)})
    (hstrip : P {ω | (passageTime ω 0 (vtx n z) : ℝ≥0∞) + ENNReal.ofReal D <
      stripTime 0 n ω 0 (vtx n z)} ≤ ENNReal.ofReal (c / 2))
    (hD : 0 ≤ D)
    (hbudget : n * slopeCost μ (t + v) - c * scaleR μ n (t + v) + D -
        regLinear μ t b (vtx 0 0) (vtx n z) ≤ -H)
    (hfinite : ∀ᵐ ω ∂P, ⊥ < regFlat μ t b 0 n 0 ω ∧ regFlat μ t b 0 n 0 ω < ⊤) :
    ENNReal.ofReal (c / 2) ≤ P {ω | (regFlat μ t b 0 n 0 ω).toReal ≤ -H} := by
  let A : Set (Config 1) := {ω |
    (passageTime ω 0 (vtx n z) : ℝ) < n * slopeCost μ (t + v) - c * scaleR μ n (t + v)}
  let B : Set (Config 1) := {ω |
    (passageTime ω 0 (vtx n z) : ℝ≥0∞) + ENNReal.ofReal D < stripTime 0 n ω 0 (vtx n z)}
  let G : Set (Config 1) := {ω | (regFlat μ t b 0 n 0 ω).toReal ≤ -H}
  have hsub : A \ B ≤ᵐ[P] G := by
    filter_upwards [hfinite] with ω hω hmem
    have hstrip' : stripTime 0 n ω 0 (vtx n z) ≤
        (passageTime ω 0 (vtx n z) : ℝ≥0∞) + ENNReal.ofReal D := le_of_not_gt hmem.2
    have ha : (0 : ℤ) ≤ n := Int.natCast_nonneg _
    have hs : regFlat μ t b 0 n 0 ω ≤
        (((passageTime ω 0 (vtx n z) : ℝ) + D -
          regLinear μ t b (vtx 0 0) (vtx n z) : ℝ) : EReal) := by
      unfold regFlat
      refine (iInf_le _ z).trans ?_
      unfold regStripCost
      rw [min_eq_left ha, max_eq_right ha, ite_eq_left ha]
      have hzero : vtx 0 0 = 0 := rfl
      have hco : ((stripTime 0 n ω 0 (vtx n z) : ℝ≥0∞) : EReal) ≤
          (((passageTime ω 0 (vtx n z) : ℝ) + D : ℝ) : EReal) := by
        have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hstrip'
        rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hD] at h
        exact h
      rw [hzero]
      rw [EReal.coe_sub]
      exact add_le_add hco le_rfl
    have htoreal := EReal.toReal_le_toReal hs hω.1.ne'
      (EReal.coe_ne_top _)
    change (regFlat μ t b 0 n 0 ω).toReal ≤ -H
    rw [EReal.toReal_coe] at htoreal
    exact htoreal.trans ((sub_le_sub_right (add_le_add_left (show (passageTime ω 0 (vtx n z) : ℝ) <
      _ from hmem.1).le D) _).trans
      hbudget)
  have hcover : P A ≤ P (A \ B) + P B :=
    tsub_le_iff_right.mp (le_measure_sdiff (μ := P))
  have hmass := (hneg.trans hcover).trans (add_le_add (measure_mono_ae hsub) hstrip)
  have hsplit : ENNReal.ofReal c = ENNReal.ofReal (c / 2) + ENNReal.ofReal (c / 2) := by
    rw [← ENNReal.ofReal_add (half_pos hc).le (half_pos hc).le]
    congr 1
    ring
  rw [hsplit] at hmass
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hmass

theorem regDouble_positivePart_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    (hme : 0 ≤ ∫ ω, X ω ∂P) {H p : ℝ} (hH : 0 < H)
    (htail : ENNReal.ofReal p ≤ P {ω | X ω ≤ -H}) :
    H * p ≤ ∫ ω, max 0 (X ω) ∂P := by
  have hneg : Integrable (fun ω => max 0 (-X ω)) P := (integrable_const (0 : ℝ)).sup hX.neg
  have hpos : Integrable (fun ω => max 0 (X ω)) P := (integrable_const (0 : ℝ)).sup hX
  have htail' : p ≤ P.real {ω | H ≤ max 0 (-X ω)} := by
    rw [measureReal_def]
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mp
    apply htail.trans (measure_mono ?_)
    intro ω hω
    change H ≤ max 0 (-X ω)
    exact (by simpa only [neg_neg] using neg_le_neg (show X ω ≤ -H from hω) :
      H ≤ -X ω).trans (le_max_right _ _)
  have hlower := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => le_max_left 0 (-X ω)) hneg H
  have heq : X = fun ω => max 0 (X ω) - max 0 (-X ω) := by
    funext ω
    rcases le_total 0 (X ω) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hme' : 0 ≤ (∫ ω, max 0 (X ω) ∂P) - ∫ ω, max 0 (-X ω) ∂P := by
    rw [← integral_sub hpos hneg]
    exact (congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂P) heq) ▸ hme
  exact (mul_le_mul_of_nonneg_left htail' hH.le).trans (hlower.trans (sub_nonneg.mp hme'))

end FPPLattice

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Geometry
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail

/-! Coercivity in the exit height and the lower tail of the layered profile. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Under a strict vertical tilt gap, all exit costs satisfy a simultaneous linear lower bound. -/
theorem measure_exists_layered_exit_lt_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      ∀ (L m : ℕ), 1 ≤ L → 1 ≤ m → ∀ q : ℝ, |q| ≤ μ.val (pt2 0 1) - 2 * ε →
      ∀ y : ℤ, ∀ v : ℝ, 0 ≤ v →
        P {ω | ∃ w : ℤ,
          (layeredTime L 0 m ω y w : EReal) + ((-(q * ((w : ℝ) - y)) : ℝ) : EReal) <
            ((ε * |(w : ℝ) - y| - (A * ((m : ℝ) * (L : ℝ)) + v) : ℝ) : EReal)} ≤
          ENNReal.ofReal (A * Real.exp (-(c * ((m : ℝ) * (L : ℝ) + v)))) := by
  obtain ⟨B, K, δ, hB, hK, hδ, htail⟩ :=
    pow_measure_exists_lower_failure F hU.assumptionW P hP μ hμ ε hε
  let H := μ.val (pt2 1 0)
  have hH : 0 ≤ H := apply_nonneg _ _
  let A := max K (H + ε + 2 * B)
  let c := δ * min 1 B⁻¹
  have hc : 0 < c := mul_pos hδ (lt_min zero_lt_one (inv_pos.mpr hB))
  refine ⟨c, A, hc, hK.trans_le (le_max_left _ _), ?_⟩
  intro L m hL hm q hq y v hv
  let N := (m : ℝ) * (L : ℝ)
  let u := N + v / B
  have hN : 1 ≤ N := by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (by exact_mod_cast hL)
  have hu : 0 ≤ u := add_nonneg (zero_le_one.trans hN) (div_nonneg hv hB.le)
  refine (measure_mono ?_).trans ((htail y u hu).trans ?_)
  · rintro ω ⟨w, hw⟩
    let d := (w : ℝ) - y
    have hg : q * d ≤ (μ.val (pt2 0 1) - 2 * ε) * |d| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq (abs_nonneg _))
    have ht := EReal.coe_lt_coe_iff.mp
      ((layeredProfile_ge_tilted_passageTime q ω y w).trans_lt hw)
    have hμlo := pow_timeConstant_pt2_lower μ N d
    have hA := le_max_right K (H + ε + 2 * B)
    have hAB : B * (1 + u) ≤ 2 * B * N + v := by
      have hvB : B * (v / B) = v := by field_simp
      dsimp only [u]
      nlinarith only [hvB, mul_le_mul_of_nonneg_left hN hB.le]
    refine ⟨((m : ℤ) * L, w - y), ?_⟩
    change (passageTime ω (vtx 0 y) (vtx ((m : ℤ) * L) (y + (w - y))) : ℝ) <
      μ.val (pt2 (↑((m : ℤ) * L) : ℝ) (↑(w - y) : ℝ)) -
        ε * (|(↑((m : ℤ) * L) : ℝ)| + |(↑(w - y) : ℝ)|) - B * (1 + u)
    rw [show y + (w - y) = w by ring, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_sub, ← show N = (m : ℝ) * (L : ℝ) from rfl, abs_of_nonneg (zero_le_one.trans hN)]
    rw [show vtx 0 y = cutSite L 0 y by simp only [cutSite, zero_mul]]
    change (passageTime ω (cutSite L 0 y) (cutSite L m w) : ℝ) <
      μ.val (pt2 N d) - ε * (N + |d|) - B * (1 + u)
    change (passageTime ω (cutSite L 0 y) (cutSite L m w) : ℝ) - q * d <
      ε * |d| - (A * N + v) at ht
    rw [abs_of_nonneg (zero_le_one.trans hN)] at hμlo
    nlinarith only [ht, hg, hμlo, hAB, mul_le_mul_of_nonneg_right hA (zero_le_one.trans hN)]
  · apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (neg_le_neg ?_))
      (Real.exp_nonneg _) (hK.le.trans (le_max_left _ _))
    dsimp only [c, u]
    rw [mul_assoc, div_eq_mul_inv v, mul_add, mul_add, mul_add]
    refine add_le_add ?_ ?_
    · apply mul_le_mul_of_nonneg_left _ hδ.le
      change min 1 B⁻¹ * N ≤ N
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) B⁻¹) (zero_le_one.trans hN)
    · exact mul_le_mul_of_nonneg_left
        (by rw [mul_comm v]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hv) hδ.le

/-- Linear growth of the exit costs outside a finite height interval yields a finite minimizer. -/
theorem exists_layeredProfile_eq_of_exit_lower {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    (q : ℝ) (ω : Config 1) (y : ℤ) {ε D : ℝ} (hε : 0 < ε)
    (hlower : ∀ w : ℤ, ((ε * |(w : ℝ) - y| - D : ℝ) : EReal) ≤
      (layeredTime L 0 m ω y w : EReal) + ((-(q * ((w : ℝ) - y)) : ℝ) : EReal)) :
    ∃ w : ℤ, layeredProfile L m q ω y =
      (layeredTime L 0 m ω y w : EReal) + ((-(q * ((w : ℝ) - y)) : ℝ) : EReal) ∧
      layeredTime L 0 m ω y w ≠ ⊤ := by
  let cost := fun w : ℤ =>
    (layeredTime L 0 m ω y w : EReal) + ((-(q * ((w : ℝ) - y)) : ℝ) : EReal)
  obtain ⟨z₀, hz₀⟩ : ∃ z, cost z < ⊤ :=
    iInf_lt_iff.mp (layeredProfile_lt_top hL hm q ω y)
  let b := (cost z₀).toReal
  have hb : (b : EReal) = cost z₀ :=
    EReal.coe_toReal hz₀.ne (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hlower z₀))
  obtain ⟨R, hR⟩ := exists_nat_gt ((b + D) / ε)
  let I := insert z₀ (Finset.Icc (y - (R : ℤ)) (y + (R : ℤ)))
  have hy : z₀ ∈ I := Finset.mem_insert_self _ _
  obtain ⟨w, _, hmin⟩ := I.exists_min_image cost ⟨z₀, hy⟩
  have hfar (z : ℤ) (hz : z ∉ I) : (b : EReal) ≤ cost z := by
    have hz' : (R : ℝ) ≤ |(z : ℝ) - y| := by
      have hI : ¬ (y - (R : ℤ) ≤ z ∧ z ≤ y + (R : ℤ)) :=
        fun h => hz (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr h))
      have hd : (R : ℤ) ≤ |z - y| := by
        rcases lt_or_ge z y with hzy | hzy
        · rw [abs_of_nonpos (sub_nonpos.mpr hzy.le)]
          omega
        · rw [abs_of_nonneg (sub_nonneg.mpr hzy)]
          omega
      exact_mod_cast hd
    refine (EReal.coe_le_coe_iff.mpr ?_).trans (hlower z)
    have hR' := (div_lt_iff₀ hε).mp hR
    linarith only [hR', mul_le_mul_of_nonneg_left hz' hε.le]
  have hw : layeredProfile L m q ω y = cost w := by
    apply le_antisymm (iInf_le cost w)
    apply le_iInf
    intro z
    by_cases hz : z ∈ I
    · exact hmin z hz
    · exact (hmin z₀ hy).trans (hb.symm.le.trans (hfar z hz))
  refine ⟨w, hw, ?_⟩
  have hc : cost w ≠ ⊤ := hw ▸ (layeredProfile_lt_top hL hm q ω y).ne
  exact EReal.coe_ennreal_eq_top_iff.not.mp (EReal.add_coe_eq_top_iff.not.mp hc)

end FPPCurvature

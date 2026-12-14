/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Many.Cells
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lower tails for reduced costs of plane walks between two specified columns. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem profileMany_absorb_cells {c C v : ℝ} (hc : 0 < c) (hC : 0 < C) (hv : 0 ≤ v) :
    (v + 1) * C * Real.exp (-(c * v)) ≤
      (2 * C * (1 + 2 / c)) * Real.exp (-((c / 2) * v)) := by
  let x := (c / 2) * v
  have hx : 0 ≤ x := mul_nonneg (by positivity) hv
  have hvx : v = (2 / c) * x := by dsimp [x]; field_simp
  have hfactor : v + 1 ≤ (1 + 2 / c) * Real.exp x := by
    calc
      _ ≤ (1 + 2 / c) * (x + 1) := by
        linarith only [hvx, hx, show 0 ≤ 2 / c by positivity,
          show (1 + 2 / c) * (x + 1) = x + (2 / c) * x + 1 + 2 / c by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (by positivity)
  have heq : -(c * v) = -x - x := by dsimp [x]; ring
  calc
    _ ≤ ((1 + 2 / c) * Real.exp x) * C * Real.exp (-(c * v)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hC.le) (Real.exp_pos _).le
    _ = (C * (1 + 2 / c)) * Real.exp (-x) := by
      rw [heq, sub_eq_add_neg, Real.exp_add]
      calc
        _ = (C * (1 + 2 / c)) * (Real.exp x * Real.exp (-x)) * Real.exp (-x) := by ring
        _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [show 0 ≤ C * (1 + 2 / c) by positivity])
      (Real.exp_pos _).le

/-- d:many / d:fast (pl:2385–2391), conditional on the all-walk estimate and scale growth. -/
theorem many_reducedCost_lower_of_useful_of_inputs
    (h_allwalk_reducedCost_lower_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
      ∀ v : ℝ, 1 ≤ v →
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 1 ≤ s → ∀ a : ℤ, ∀ h : ℝ,
      (∀ k : ℝ, 1 ≤ k → k ≤ s →
        P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
            x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + scaleW μ s t ∧ y.1 = a + s ∧
            reducedCost μ t (deriv (slopeCost μ) t) ω π <
              c * |lineOffset t 0 (y - x)| / scaleR μ (s / k) t - C * k * scaleR μ (s / k) t} ≤
          ENNReal.ofReal (C * Real.exp (-(c * k)))) ∧
      (∀ v : ℝ, 1 ≤ v →
        P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
            x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + scaleW μ s t ∧ y.1 = a + s ∧
            reducedCost μ t (deriv (slopeCost μ) t) ω π <
              c * |lineOffset t 0 (y - x)| / scaleR μ s t - C * v * scaleR μ s t} ≤
          ENNReal.ofReal (C * Real.exp (-(c * v)))) := by
  obtain ⟨c, C, hc, hC, hall⟩ := h_allwalk_reducedCost_lower_of_useful F hU P hP μ hμ
  obtain ⟨_, _, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let A := 2 * C * (1 + 2 / c)
  have hA : 2 * C ≤ A := by
    dsimp [A]
    have h := mul_nonneg (show 0 ≤ 2 * C by positivity) (show 0 ≤ 2 / c by positivity)
    linarith only [h]
  refine ⟨c / 2, A, by positivity, (by positivity : 0 < 2 * C).trans_le hA, ?_⟩
  intro t ht s hs a h
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have htail (m v B : ℝ) (hm : 1 ≤ m) (hv : 1 ≤ v) (hB : 0 ≤ B) (hBv : B ≤ v)
      (hw : scaleW μ s t ≤ B * scaleW μ m t) (hd : (s : ℝ) ≤ v * m) :
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          x.1 = a ∧ h ≤ x.2 0 ∧ (x.2 0 : ℝ) ≤ h + scaleW μ s t ∧ y.1 = a + s ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            (c / 2) * |lineOffset t 0 (y - x)| / scaleR μ m t - A * v * scaleR μ m t} ≤
        ENNReal.ofReal (A * Real.exp (-((c / 2) * v))) := by
    have hm₀ := zero_lt_one.trans_le hm
    have hv₀ := zero_le_one.trans hv
    have hq := (FPPLattice.Provider.scaleR_spec μ hm₀ t).1
    obtain ⟨E, hE, hgood⟩ := profileMany_start_grid P μ
      (a := a) (b := h - t * a) (L := 0) (B := B) hm₀ le_rfl hB hc hC
      (fun a' b' => (hall t ht m hm a' b' v hv).1)
    refine (measure_mono ?_).trans (hE.trans ?_)
    · rintro ω ⟨x, y, π, hx, hl, hu, hy, hbad⟩
      by_contra hω
      have hcols : (y.1 : ℝ) - x.1 = s := by rw [hx, hy, Int.cast_add, Int.cast_natCast]; ring
      have hoff : lineOffset t 0 x = (x.2 0 : ℝ) - t * a := by rw [lineOffset, hx, sub_zero]
      have hgood' := hgood ω hω π (by simp only [hx, le_refl]) (by simp only [hx, zero_mul,
        add_zero, le_refl])
        (by rw [hoff]; linarith only [hl]) (by rw [hoff]; linarith only [hu, hw]) v hv₀
        (by rwa [hcols])
      have htrans := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show c / 2 ≤ c by linarith) (abs_nonneg (lineOffset t 0 (y -
          x))))
        hq.le
      have hpen := mul_le_mul_of_nonneg_right hA (mul_nonneg hv₀ hq.le)
      exact (not_lt_of_ge (le_trans (by linarith only [htrans, hpen]) hgood')) hbad
    · simp only [zero_add, one_mul]
      apply ENNReal.ofReal_le_ofReal
      refine le_trans ?_ (profileMany_absorb_cells hc hC hv₀)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add_left hBv 1) hC.le) (Real.exp_pos _).le
  constructor
  · intro k hk hks
    have hk₀ := zero_lt_one.trans_le hk
    have hm : 1 ≤ (s : ℝ) / k := (le_div_iff₀ hk₀).2 (by simpa only [one_mul] using hks)
    have hms : (s : ℝ) / k ≤ s := div_le_self (zero_le_one.trans hs₁) hk
    have heq : k * ((s : ℝ) / k) = s := by field_simp
    have hratio : (s : ℝ) / ((s : ℝ) / k) = k := by
      apply (div_eq_iff (zero_lt_one.trans_le hm).ne').2
      exact heq.symm
    have hQ := (hgrowth t ht ((s : ℝ) / k) s hm hms).2.1
    rw [hratio] at hQ
    have hw : scaleW μ s t ≤ k * scaleW μ ((s : ℝ) / k) t := by
      have hq := (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hs₁) t).1
      have hsq := pow_le_pow_left₀ hq.le hQ 2
      simpa only [scaleW, mul_pow, Real.sq_sqrt hk₀.le] using hsq
    exact htail ((s : ℝ) / k) k k hm hk hk₀.le le_rfl hw heq.ge
  · intro v hv
    exact htail s v 1 hs₁ hv zero_le_one hv (by rw [one_mul])
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv (zero_le_one.trans hs₁))

end FPPCurvature

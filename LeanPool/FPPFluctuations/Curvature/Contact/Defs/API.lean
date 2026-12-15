/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Contact.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Chart-zero compatibility and monotonicity of the planar contact and rate bounds. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem stripCost_zero_chart (N : ℤ) (ω : Config 1) (i j : ℤ) :
    stripCost 0 N ω i j = stripTime 0 N ω (vtx 0 i) (vtx N j) := by
  rw [stripCost, corTime_zero_chart]
  simp only [corVtx, zero_mul, sub_zero]

private theorem contactDefs_one_le_log {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t :=
  (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_three.le.trans ht)

theorem ContactBound.anti {P : Measure (Config 1)} {μ : PtNorm 1} {a a' : ℝ} (ha : 0 ≤ a)
    (haa' : a ≤ a') (h : ContactBound P μ a') : ContactBound P μ a := by
  intro κ hκ
  obtain ⟨C, hC, hbound⟩ := h κ hκ
  refine ⟨C, hC, fun k N hk hN S T G H f hST hf t ht => ?_⟩
  have hlog : 1 ≤ Real.log (2 + t) := contactDefs_one_le_log (by linarith)
  have hpow : 1 ≤ Real.log (2 + t) ^ a := Real.one_le_rpow hlog ha
  have hdenom := Real.rpow_le_rpow_of_exponent_le hlog haa'
  refine (hbound k N hk hN S T G H f hST hf t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by positivity) (by linarith) hdenom)) hC.le

theorem RateFlat.anti {P : Measure (Config 1)} {μ : PtNorm 1} {K K' : ℝ} (_hK : 0 ≤ K)
    (hKK' : K ≤ K') (h : RateFlat P μ K') : RateFlat P μ K := by
  obtain ⟨s₀, hflat⟩ := h
  refine ⟨max s₀ 3, fun s hs k hk z x y hx hxy hy => ?_⟩
  obtain ⟨hfin, hsec⟩ := hflat s ((le_max_left s₀ 3).trans hs) k hk z x y hx hxy hy
  have hs₃ : 3 ≤ s := (le_max_right s₀ 3).trans hs
  have hlog : 1 ≤ Real.log s := contactDefs_one_le_log (by exact_mod_cast hs₃)
  have hpow : Real.log s ^ (-K') ≤ Real.log s ^ (-K) :=
    Real.rpow_le_rpow_of_exponent_le hlog (neg_le_neg hKK')
  exact ⟨hfin, hsec.trans (add_le_add_right
    (EReal.coe_le_coe (mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hxy))) _)⟩

private theorem contactDefs_exponent_le {a C ε t : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hε : 0 < ε) (ht : 1 ≤ t) :
    C * t / Real.log (2 + t) ^ a ≤ C * Real.exp ((C / ε) ^ a⁻¹) + ε * t := by
  have ht₀ : 0 < t := by linarith
  have hlog : 1 ≤ Real.log (2 + t) := contactDefs_one_le_log (by linarith)
  have hpow : 1 ≤ Real.log (2 + t) ^ a := Real.one_le_rpow hlog ha.le
  let B := Real.exp ((C / ε) ^ a⁻¹)
  change C * t / Real.log (2 + t) ^ a ≤ C * B + ε * t
  by_cases hBt : B ≤ t
  · have hthreshold : (C / ε) ^ a⁻¹ ≤ Real.log (2 + t) :=
      (Real.le_log_iff_exp_le (by linarith)).2 (hBt.trans (by linarith))
    have hdenom : C / ε ≤ Real.log (2 + t) ^ a := by
      simpa only [Real.rpow_inv_rpow (div_nonneg hC.le hε.le) ha.ne'] using
        Real.rpow_le_rpow (by positivity) hthreshold ha.le
    have hCdenom : C ≤ Real.log (2 + t) ^ a * ε := (div_le_iff₀ hε).1 hdenom
    calc
      C * t / Real.log (2 + t) ^ a ≤ ε * t := by
        apply (div_le_iff₀ (by linarith)).2
        calc
          C * t ≤ (Real.log (2 + t) ^ a * ε) * t :=
            mul_le_mul_of_nonneg_right hCdenom ht₀.le
          _ = ε * t * Real.log (2 + t) ^ a := by ring
      _ ≤ C * B + ε * t := le_add_of_nonneg_left (by dsimp [B]; positivity)
  · calc
      C * t / Real.log (2 + t) ^ a ≤ C * t :=
        div_le_self (mul_nonneg hC.le ht₀.le) hpow
      _ ≤ C * B := mul_le_mul_of_nonneg_left (le_of_not_ge hBt) hC.le
      _ ≤ C * B + ε * t := le_add_of_nonneg_right (mul_nonneg hε.le ht₀.le)

theorem ContactBound.le_exp {P : Measure (Config 1)} {μ : PtNorm 1} {a : ℝ} (ha : 0 < a)
    (h : ContactBound P μ a) (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
        corOrderedOffers S T G H (corVertical μ k - κ) →
        (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
        ∀ h : ℝ, 1 ≤ h →
          corContactMass P k N S T G H f h ≤ ENNReal.ofReal (C * Real.exp (ε * h)) := by
  obtain ⟨C, hC, hbound⟩ := h κ hκ
  let D := C * Real.exp ((C / ε) ^ a⁻¹)
  refine ⟨C * Real.exp D, mul_pos hC (Real.exp_pos _), ?_⟩
  intro k N hk hN S T G H f hST hf t ht
  refine (hbound k N hk hN S T G H f hST hf t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (contactDefs_exponent_le ha hC hε ht)) hC.le

/-- Contact mass grows with the slack, by monotonicity of the landed corridor contact mass. -/
theorem corContactMass_mono (P : Measure (Config 1)) (k N : ℤ) (S T : Finset ℤ)
    (G H f : ℤ → ℝ) : Monotone (corContactMass P k N S T G H f) :=
  FPPLattice.corContactMass_mono P k N S T G H f

end FPPCurvature

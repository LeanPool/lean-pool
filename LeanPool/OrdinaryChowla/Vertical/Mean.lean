/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Problem
public import LeanPool.OrdinaryChowla.LocalSieve.Allowed
public import LeanPool.OrdinaryChowla.Progressions.Estimates.PeriodicIsometricAction
import Mathlib.Tactic.Linarith

/-! # Averaging an admissible family along a central circle -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open MeasureTheory

/-- Circle parameter for the central action. -/
abbrev Angle := CircleFourier.Circle

variable {X : Type*} [PseudoMetricSpace X]
  (A : IsometricCircleAction X) {N Q : ℕ} {F : ℕ → X → ℂ}

/-- Haar mean of the observable along the circle orbit of `x`. -/
def avg (f : X → ℂ) (x : X) := ∫ t : Angle, f (A.act t x) ∂circleHaar

/-- Apply the circle average to each time slice of the observable. -/
def family (F : ℕ → X → ℂ) (n : ℕ) : X → ℂ := avg A (F n)

theorem avg_invariant (f : X → ℂ) (a : Angle) (x : X) :
    avg A f (A.act a x) = avg A f x := by
  simp only [avg, ← A.add_act]
  exact integral_add_right_eq_self (fun t => f (A.act t x)) a

theorem avg_const (c : ℂ) (x : X) : avg A (fun _ => c) x = c := by
  simp [avg]

theorem avg_norm {f : X → ℂ} {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) (x : X) :
    ‖avg A f x‖ ≤ B := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Angle => norm_nonneg (f (A.act t x))))
    (integrable_const B) (ae_of_all circleHaar (fun t => hf (A.act t x)))

theorem along_continuous {f : X → ℂ} (hf : Continuous f) (x : X) :
    Continuous (fun t => f (A.act t x)) :=
  hf.comp (A.continuous_act.comp (continuous_id.prodMk continuous_const))

theorem avg_sub_le {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    {x y : X} {B : ℝ} (h : ∀ t, ‖f (A.act t x) - g (A.act t y)‖ ≤ B) :
    ‖avg A f x - avg A g y‖ ≤ B := by
  rw [avg, avg, ← integral_sub (circle_integrable_of_continuous (along_continuous A hf x))
    (circle_integrable_of_continuous (along_continuous A hg y))]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Angle => norm_nonneg (f (A.act t x) - g (A.act t y))))
    (integrable_const B) (ae_of_all circleHaar h)

theorem allowed_lip (hf : LocalSieve.Allowed N Q dist F) {n : ℕ} (hn : n < N) :
    LipschitzWith (Q : ℝ≥0) (F n) := by
  obtain ⟨_, q, _, _, c, _, h⟩ := hf
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa only [dist_eq_norm_sub, sub_self, abs_zero, zero_add, NNReal.coe_natCast] using
    h n hn n hn rfl rfl x y

theorem allowed (hf : LocalSieve.Allowed N Q dist F) :
    LocalSieve.Allowed N Q dist (family A F) := by
  have hlip := fun n hn => (allowed_lip hf (n := n) hn).continuous
  obtain ⟨hb, q, hq, hQ, c, hc, h⟩ := hf
  refine ⟨fun n hn => avg_norm A (hb n hn), q, hq, hQ, c, hc, ?_⟩
  intro n hn m hm h₁ h₂ x y
  refine avg_sub_le A (hlip n hn) (hlip m hm) fun t => ?_
  simpa only [(A.isometry_act t).dist_eq] using h n hn m hm h₁ h₂ (A.act t x) (A.act t y)

theorem expect_family {ι : Type*} (s : Finset ι) (f : ι → X → ℂ) (g : ι → X)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (𝔼 i ∈ s, (avg A (f i) (g i)).re) =
      ∫ t : Angle, (𝔼 i ∈ s, (f i (A.act t (g i))).re) ∂circleHaar := by
  simp only [expect_eq_sum_div_card, div_eq_inv_mul]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    exact sum_congr rfl fun i hi =>
      (integral_re (circle_integrable_of_continuous (along_continuous A (hf i hi) (g i)))).symm
  · intro i hi
    exact circle_integrable_of_continuous (Complex.continuous_re.comp (along_continuous A
      (hf i hi) (g i)))

theorem avg_re_nonneg {f : X → ℂ} (hf : Continuous f) (hn : ∀ x, 0 ≤ (f x).re) (x : X) :
    0 ≤ (avg A f x).re := by
  refine le_trans ?_ (integral_re
    (circle_integrable_of_continuous (along_continuous A hf x))).le
  exact integral_nonneg (fun _ => hn _)

/-- The same translate works across the entire trajectory. -/
theorem overall_translate (hf : LocalSieve.Allowed N Q dist F) (g : ℕ → X) :
    ∃ t : Angle, LocalLift.overall N (family A F) g ≤
      LocalLift.overall N F (fun n => A.act t (g n)) := by
  let m (t : Angle) := LocalLift.overall N F (fun n => A.act t (g n))
  have hc : Continuous m := by
    simp only [m, LocalLift.overall, expect_eq_sum_div_card, div_eq_inv_mul]
    exact continuous_const.mul (continuous_finsetSum _ (fun n hn =>
      Complex.continuous_re.comp (along_continuous A (allowed_lip hf (mem_range.mp hn)).continuous
        (g n))))
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨t, ?_⟩
  unfold LocalLift.overall family
  rw [expect_family A _ _ _ (fun n hn => (allowed_lip hf (mem_range.mp hn)).continuous)]
  have hm : ∀ u : Angle, m u ≤ m t := fun u => ht (Set.mem_univ u)
  have h := integral_mono (circle_integrable_of_continuous hc)
    (integrable_const (m t)) hm
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

end Chowla.Vertical

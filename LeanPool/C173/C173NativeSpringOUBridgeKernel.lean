/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian bridge kernel for the native spring profile -/

public section
noncomputable section
open Set

namespace C173.SpringBridge

/-- The exact stationary OU covariance of the original bright sum.
The sixteen-site model has variance rate 32T and stationary variance
(T/α)·16, as in native_harmonic_observation_finite_law. -/
@[expose] def brightOUCovariance (α T s t : ℝ) : ℝ :=
  (T/α)*16*Real.exp (-α*|t-s|)

/-- Forward exponential of the original bright trap at two physical dates. -/
@[expose] def brightOUDecay (α a b : ℝ) : ℝ := Real.exp (-α*(b-a))

/-- Cross-covariance of the true two-date OU innovation
Y_b − exp(−α(b−a))Y_a with the observation Y_t. -/
@[expose] def brightInnovationCovariance (α T a b t : ℝ) : ℝ :=
  brightOUCovariance α T b t-brightOUDecay α a b*brightOUCovariance α T a t

theorem bright_decay_mul (α a b c : ℝ) :
    brightOUDecay α a b*brightOUDecay α b c = brightOUDecay α a c := by
  unfold brightOUDecay
  rw [← Real.exp_add]
  congr 1
  ring

theorem bright_innovation_covariance_before (α T : ℝ) {a b t : ℝ}
    (hab : a ≤ b) (ht : t ≤ a) : brightInnovationCovariance α T a b t = 0 := by
  unfold brightInnovationCovariance brightOUCovariance brightOUDecay
  rw [abs_of_nonpos (sub_nonpos.mpr (ht.trans hab)),abs_of_nonpos (sub_nonpos.mpr ht)]
  have h : Real.exp (-α * -(t-b)) =
      Real.exp (-α*(b-a))*Real.exp (-α * -(t-a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h]
  ring

theorem bright_innovation_covariance_after (α T : ℝ) {a b t : ℝ}
    (hab : a ≤ b) (ht : b ≤ t) :
    brightInnovationCovariance α T a b t =
      (T/α)*16*(1-brightOUDecay α a b^2)*brightOUDecay α b t := by
  unfold brightInnovationCovariance brightOUCovariance brightOUDecay
  rw [abs_of_nonneg (sub_nonneg.mpr ht),abs_of_nonneg (sub_nonneg.mpr (hab.trans ht))]
  have h : Real.exp (-α*(t-a)) =
      Real.exp (-α*(b-a))*Real.exp (-α*(t-b)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h]
  ring

/-- Cross-covariance of a genuine, linearly rescaled three-date Gaussian
bridge probe with Y_t. Combining the two forward innovations cancels
the entire late covariance; both already vanish before the triplet. -/
@[expose] def brightBridgeCovariance (α T a b c t : ℝ) : ℝ :=
  (1-brightOUDecay α b c^2)*brightInnovationCovariance α T a b t-
    (brightOUDecay α b c*(1-brightOUDecay α a b^2))*brightInnovationCovariance α T b c t

theorem bright_bridge_covariance_before (α T : ℝ) {a b c t : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (ht : t ≤ a) :
    brightBridgeCovariance α T a b c t = 0 := by
  rw [brightBridgeCovariance,bright_innovation_covariance_before α T hab ht,
    bright_innovation_covariance_before α T hbc (ht.trans hab),mul_zero,mul_zero,sub_zero]

theorem bright_bridge_covariance_after (α T : ℝ) {a b c t : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (ht : c ≤ t) :
    brightBridgeCovariance α T a b c t = 0 := by
  rw [brightBridgeCovariance,bright_innovation_covariance_after α T hab (hbc.trans ht),
    bright_innovation_covariance_after α T hbc ht,← bright_decay_mul α b c t]
  ring

/-- Genuine interior signal at the middle of the physical triplet, with
normalization and both positive interval defects retained exactly. -/
theorem bright_bridge_covariance_middle (α T : ℝ) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    brightBridgeCovariance α T a b c b =
      (T/α)*16*(1-brightOUDecay α a b^2)*(1-brightOUDecay α b c^2) := by
  have hz : brightOUDecay α b b = 1 := by simp [brightOUDecay]
  rw [brightBridgeCovariance,bright_innovation_covariance_after α T hab le_rfl,
    bright_innovation_covariance_before α T hbc le_rfl,hz]
  simp only [mul_zero,mul_one,sub_zero]
  ring

theorem bright_bridge_covariance_middle_pos {α T a b c : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hab : a < b) (hbc : b < c) :
    0 < brightBridgeCovariance α T a b c b := by
  have defect {x y : ℝ} (hxy : x < y) : 0 < 1-brightOUDecay α x y^2 := by
    unfold brightOUDecay
    have q : Real.exp (-α*(y-x)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hα) (sub_pos.mpr hxy))
    exact sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr
      (by rw [abs_of_pos (Real.exp_pos _)]; exact q))
  rw [bright_bridge_covariance_middle α T hab.le hbc.le]
  exact mul_pos (mul_pos (mul_pos (div_pos hT hα) (by norm_num)) (defect hab)) (defect hbc)

/-- The physical bridge covariance is continuous and is an exact
nonzero compactly supported bump on its own triplet interval. -/
theorem bright_bridge_covariance_continuous (α T a b c : ℝ) :
    Continuous (brightBridgeCovariance α T a b c) := by
  unfold brightBridgeCovariance brightInnovationCovariance brightOUCovariance
  fun_prop

/-- Two genuinely separated bridge probes have no overlap at any
physical observation time, not just at finitely many mesh points. -/
theorem bright_bridge_covariance_disjoint (α T : ℝ)
    {a b c p q r : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hsep : c ≤ p)
    (hpq : p ≤ q) (hqr : q ≤ r) (t : ℝ) :
    brightBridgeCovariance α T a b c t*brightBridgeCovariance α T p q r t = 0 := by
  rcases le_total t p with ht | ht
  · rw [bright_bridge_covariance_before α T hpq hqr ht,mul_zero]
  · rw [bright_bridge_covariance_after α T hab hbc (hsep.trans ht),zero_mul]

end C173.SpringBridge

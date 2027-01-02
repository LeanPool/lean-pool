/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.Basic

/-!
# Memoryless linear systems and feedback

A memoryless linear system may vary with time. Translation symmetry forces its gain
to be constant. The feedback results distinguish a unique closed-loop response from
an inconsistent equation and from a relation with many solutions.
-/

@[expose] public section

namespace SignalProcessingLib

variable {T K : Type*}

/-- Pointwise multiplication by a constant. -/
def gain [Mul K] (a : K) : System T K := fun x t => a * x t

theorem memoryless_gain [Mul K] (a : K) : Memoryless (gain a : System T K) :=
  fun _ _ _ h => congrArg (a * ·) h

theorem timeInvariant_gain [Sub T] [Mul K] (a : K) : TimeInvariant (gain a : System T K) :=
  fun _ _ => rfl

theorem linear_gain [CommSemiring K] (a : K) : Linear (gain a : System T K) := by
  intro b c x y
  funext t
  simp only [gain, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem biboStable_gain [NormedField K] (a : K) : BIBOStable (gain a : System T K) := by
  rintro x ⟨B, hB, hx⟩
  refine ⟨‖a‖ * B, mul_nonneg (norm_nonneg _) hB, fun t => ?_⟩
  rw [gain, norm_mul]
  exact mul_le_mul_of_nonneg_left (hx t) (norm_nonneg _)

theorem recoverable_gain_iff [Nonempty T] [Field K] (a : K) :
    Recoverable (gain a : System T K) ↔ a ≠ 0 := by
  constructor
  · intro h ha
    have he : (0 : Signal T K) = 1 :=
      h.eq_of_output_eq (by funext t; simp [gain, ha])
    obtain ⟨t⟩ := ‹Nonempty T›
    exact zero_ne_one (congrFun he t)
  · intro ha
    refine ⟨gain a⁻¹, fun x => ?_⟩
    funext t
    exact inv_mul_cancel_left₀ ha (x t)

/-- The gain at time `t` is the response to the constant unit signal at `t`. -/
theorem Memoryless.apply_of_linear [CommSemiring K] {S : System T K}
    (hm : Memoryless S) (hl : Linear S) (x : Signal T K) (t : T) :
    S x t = x t * S 1 t := by
  have he : S (x t • (1 : Signal T K)) = x t • S 1 := by
    simpa using hl (x t) 0 1 1
  rw [hm x (x t • 1) t (by simp), he]
  rfl

/-- A scalar memoryless LTI system is exactly a constant gain. -/
theorem memoryless_lti_iff_gain [AddGroup T] [CommSemiring K] (S : System T K) :
    Memoryless S ∧ Linear S ∧ TimeInvariant S ↔ ∃ a : K, S = gain a := by
  constructor
  · rintro ⟨hm, hl, ht⟩
    refine ⟨S 1 0, ?_⟩
    funext x t
    have hunit : shift t (1 : Signal T K) = 1 := rfl
    have h := congrFun (ht t 1) t
    rw [hunit] at h
    change S 1 t = S 1 (t - t) at h
    rw [sub_self] at h
    rw [hm.apply_of_linear hl, h, mul_comm]
    rfl
  · rintro ⟨a, rfl⟩
    exact ⟨memoryless_gain a, linear_gain a, timeInvariant_gain a⟩

section Feedback
variable [Field K] {a b : K} {x y : Signal T K}

/-- Reduce the implicit feedback equation to a family of scalar equations. -/
theorem feedback_gain_iff :
    Feedback (gain a) (gain b) x y ↔ ∀ t, (1 + a * b) * y t = a * x t := by
  simp only [Feedback, funext_iff, gain, Pi.sub_apply, mul_sub, add_mul, one_mul, mul_assoc,
    eq_sub_iff_add_eq]

/-- The closed-loop gain is valid only when the denominator is nonzero. -/
theorem feedback_gain_solution (h : 1 + a * b ≠ 0) :
    Feedback (gain a) (gain b) x y ↔ y = gain (a / (1 + a * b)) x := by
  rw [feedback_gain_iff, funext_iff]
  apply forall_congr'
  intro t
  rw [gain, div_mul_eq_mul_div, eq_div_iff h, mul_comm (y t)]

theorem feedback_gain_unique (h : 1 + a * b ≠ 0) (u : Signal T K) :
    ∃! v, Feedback (gain a) (gain b) u v := by
  exact ⟨_, (feedback_gain_solution h).2 rfl, fun _ hv => (feedback_gain_solution h).1 hv⟩

/-- In this singular loop every output works for the zero input and none for any other input. -/
theorem feedback_singular_iff :
    Feedback (gain 1) (gain (-1)) x y ↔ x = 0 := by
  simp [feedback_gain_iff, funext_iff, eq_comm]

end Feedback

end SignalProcessingLib

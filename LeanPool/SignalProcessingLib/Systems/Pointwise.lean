/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.Superposition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Memoryless systems

Testing a memoryless system on constant inputs identifies its response function.
When that function is independent of time, every translation commutes with the system.
-/

@[expose] public section

namespace SignalProcessingLib

variable {T V : Type*}

/-- Apply one function to each sample. -/
def pointwise (f : V → V) : System T V := fun x t => f (x t)

theorem memoryless_pointwise (f : V → V) : Memoryless (pointwise f : System T V) :=
  fun _ _ _ h => congrArg f h

theorem timeInvariant_pointwise [Sub T] (f : V → V) :
    TimeInvariant (pointwise f : System T V) := fun _ _ => rfl

/-- The same static nonlinearity at every time is the general memoryless
time-invariant system. No algebraic assumption on the amplitudes is needed. -/
theorem memoryless_timeInvariant_iff [AddGroup T] (S : System T V) :
    Memoryless S ∧ TimeInvariant S ↔ ∃ f : V → V, S = pointwise f := by
  constructor
  · rintro ⟨hm, ht⟩
    refine ⟨fun v => S (fun _ => v) 0, ?_⟩
    funext x t
    rw [hm x (fun _ => x t) t rfl]
    have he := congrFun (ht t (fun _ => x t)) t
    change S (fun _ => x t) t = S (fun _ => x t) (t - t) at he
    rw [sub_self] at he
    exact he
  · rintro ⟨f, rfl⟩
    exact ⟨memoryless_pointwise f, timeInvariant_pointwise f⟩

theorem recoverable_pointwise_iff [Nonempty T] [Nonempty V] (f : V → V) :
    Recoverable (pointwise f : System T V) ↔ Function.Injective f := by
  rw [recoverable_iff_injective]
  constructor
  · intro h a b hab
    obtain ⟨t⟩ := ‹Nonempty T›
    have he : (fun _ : T => a) = fun _ => b := h (funext fun _ => hab)
    exact congrFun he t
  · intro h x y he
    exact funext fun t => h (congrFun he t)

theorem biboStable_pointwise_of_bound [Norm V] (f : V → V)
    (h : ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, 0 ≤ A ∧ ∀ v, ‖v‖ ≤ B → ‖f v‖ ≤ A) :
    BIBOStable (pointwise f : System T V) := by
  rintro x ⟨B, hB, hx⟩
  obtain ⟨A, hA, ha⟩ := h B hB
  exact ⟨A, hA, fun t => ha (x t) (hx t)⟩

theorem biboStable_pointwise_exp : BIBOStable (pointwise Real.exp : System T ℝ) := by
  apply biboStable_pointwise_of_bound
  intro B _
  refine ⟨Real.exp B, (Real.exp_pos _).le, fun v hv => ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact (le_abs_self v).trans hv

theorem biboStable_pointwise_sin : BIBOStable (pointwise Real.sin : System T ℝ) :=
  fun x _ => ⟨1, zero_le_one, fun t => Real.abs_sin_le_one (x t)⟩

theorem biboStable_pointwise_square :
    BIBOStable (pointwise (fun v : ℝ => v ^ 2) : System T ℝ) := by
  apply biboStable_pointwise_of_bound
  intro B _
  refine ⟨B ^ 2, sq_nonneg _, fun v hv => ?_⟩
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg v) hv 2

theorem not_linear_pointwise_square [Nonempty T] :
    ¬ Linear (pointwise (fun v : ℝ => v ^ 2) : System T ℝ) := by
  intro h
  obtain ⟨t⟩ := ‹Nonempty T›
  have he := congrFun (h.map_smul 2 1) t
  norm_num [pointwise] at he

theorem not_recoverable_pointwise_square [Nonempty T] :
    ¬ Recoverable (pointwise (fun v : ℝ => v ^ 2) : System T ℝ) := by
  rw [recoverable_pointwise_iff]
  intro h
  have he := h (a₁ := 1) (a₂ := -1) (by norm_num)
  norm_num at he

end SignalProcessingLib

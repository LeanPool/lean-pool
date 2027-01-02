/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.Basic
public import Mathlib.Tactic.Linarith

/-!
# Systems that change the time coordinate

These tests quantify over every admissible input. Distinct time instants can be
distinguished by a signal as soon as the value type contains two different elements.
-/

@[expose] public section

namespace SignalProcessingLib

variable {T V : Type*}

/-- The output at time `t` reads the input at `f t`. -/
def timeMap (f : T → T) : System T V := fun x t => x (f t)

theorem linear_timeMap [Semiring V] (f : T → T) : Linear (timeMap f : System T V) :=
  fun _ _ _ _ => rfl

theorem biboStable_timeMap [Norm V] (f : T → T) : BIBOStable (timeMap f : System T V) := by
  rintro x ⟨B, hB, hx⟩
  exact ⟨B, hB, fun t => hx (f t)⟩

variable [Nontrivial V]

theorem causal_timeMap_iff [LE T] (f : T → T) :
    Causal (timeMap f : System T V) ↔ ∀ t, f t ≤ t := by
  classical
  constructor
  · intro h t
    by_contra hn
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have he := h (fun s => if s ≤ t then a else b) (fun _ => a) t (fun _ hs => by simp [hs])
    exact hab.symm (by simpa [timeMap, hn] using he)
  · intro h x y t he
    exact he (f t) (h t)

theorem memoryless_timeMap_iff (f : T → T) :
    Memoryless (timeMap f : System T V) ↔ f = id := by
  classical
  constructor
  · intro h
    funext t
    by_contra hn
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have he := h (fun s => if s = t then a else b) (fun _ => a) t (by simp)
    change f t ≠ t at hn
    exact hab.symm (by simpa [timeMap, hn] using he)
  · rintro rfl x y t he
    exact he

/-- Reading from a subset of the input axis preserves all information exactly
when every input index is visited. -/
theorem recoverable_timeMap_iff (f : T → T) :
    Recoverable (timeMap f : System T V) ↔ Function.Surjective f := by
  classical
  rw [recoverable_iff_injective]
  constructor
  · intro h t
    by_contra hn
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have he : (fun s => if s = t then a else b) = (fun _ : T => b) := by
      apply h
      funext s
      have hs : f s ≠ t := fun e => hn ⟨s, e⟩
      simp [timeMap, hs]
    exact hab (by simpa using congrFun he t)
  · intro h x y he
    funext t
    obtain ⟨s, rfl⟩ := h t
    exact congrFun he s

/-- A time-invariant change of coordinates must be a fixed translation. -/
theorem timeInvariant_timeMap_iff [AddCommGroup T] (f : T → T) :
    TimeInvariant (timeMap f : System T V) ↔ ∀ t, f t = t + f 0 := by
  classical
  constructor
  · intro h t
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have he := congrFun (h t (fun s => if s = f 0 then a else b)) t
    have ht : f t - t = f 0 := by
      by_contra hn
      exact hab.symm (by simpa [timeMap, shift, hn] using he)
    rw [add_comm, ← sub_eq_iff_eq_add]
    exact ht
  · intro h d x
    funext t
    change x (f t - d) = x (f (t - d))
    rw [h t, h (t - d), add_sub_right_comm]

theorem not_causal_reflect : ¬ Causal (reflect : System ℤ V) := by
  intro h
  have he := (causal_timeMap_iff (fun t : ℤ => -t)).mp h (-1)
  norm_num at he

theorem timeInvariant_dilation_iff (a : ℝ) :
    TimeInvariant (timeMap (fun t : ℝ => a * t) : System ℝ V) ↔ a = 1 := by
  rw [timeInvariant_timeMap_iff]
  constructor
  · intro h
    simpa using h 1
  · rintro rfl t
    simp

/-- Both positive and negative times matter for testing causality. -/
theorem causal_dilation_iff (a : ℝ) :
    Causal (timeMap (fun t : ℝ => a * t) : System ℝ V) ↔ a = 1 := by
  rw [causal_timeMap_iff]
  constructor
  · intro h
    linarith [h 1, h (-1)]
  · rintro rfl t
    simp

end SignalProcessingLib

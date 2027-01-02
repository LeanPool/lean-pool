/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.Basic
public import LeanPool.SignalProcessingLib.Signals.DiscreteImpulse

/-!
# Delays and first differences

The delay tests cover both continuous and discrete time. The first difference
has memory and loses the constant component on the space of all sequences.
-/

@[expose] public section

namespace SignalProcessingLib

section Shift

variable {T V : Type*} [AddCommGroup T] (d : T)

theorem recoverable_shift : Recoverable (shift d : System T V) :=
  ⟨shift (-d), fun x => shift_cancel x d⟩

theorem timeInvariant_shift : TimeInvariant (shift d : System T V) := by
  intro e x
  rw [shift_shift, shift_shift, add_comm]

theorem linear_shift [Semiring V] : Linear (shift d : System T V) :=
  fun _ _ _ _ => rfl

theorem biboStable_shift [Norm V] : BIBOStable (shift d : System T V) := by
  rintro x ⟨B, hB, hx⟩
  exact ⟨B, hB, fun t => hx (t - d)⟩

theorem memoryless_shift_iff [Nontrivial V] :
    Memoryless (shift d : System T V) ↔ d = 0 := by
  classical
  constructor
  · intro hm
    by_contra hd
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have h := hm (fun t => if t = 0 then a else b) (fun _ => a) 0 (by simp)
    exact hab.symm (by simpa [shift, hd] using h)
  · intro hd x y t h
    simpa [hd] using h

/-- An advance violates causality, witnessed by two inputs equal everywhere up to zero. -/
theorem causal_shift_iff [LinearOrder T] [IsOrderedAddMonoid T] [Nontrivial V] :
    Causal (shift d : System T V) ↔ 0 ≤ d := by
  constructor
  · intro hc
    by_contra! hd
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have h := hc (fun t => if t ≤ 0 then a else b) (fun _ => a) 0
      (fun s hs => by simp [hs])
    exact hab.symm (by simpa [shift, not_le.mpr hd] using h)
  · intro hd x y t he
    exact he (t - d) (sub_le_self t hd)

end Shift

section Difference

variable {K : Type*}

/-- Backward first difference of a two-sided sequence. -/
def firstDifference [Sub K] : System ℤ K := fun x n => x n - x (n - 1)

theorem firstDifference_step [Ring K] :
    firstDifference (dtStep : DTSignal K) = dtImpulse :=
  funext dtStep_difference

theorem causal_firstDifference [Sub K] : Causal (firstDifference : System ℤ K) := by
  intro x y n h
  exact congrArg₂ (· - ·) (h n le_rfl) (h (n - 1) (by omega))

theorem timeInvariant_firstDifference [Sub K] :
    TimeInvariant (firstDifference : System ℤ K) := by
  intro d x
  funext n
  simp only [firstDifference, shift, sub_right_comm n 1 d]

theorem linear_firstDifference [Ring K] : Linear (firstDifference : System ℤ K) := by
  intro a b x y
  funext n
  simp only [firstDifference, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
  abel

theorem biboStable_firstDifference [SeminormedAddCommGroup K] :
    BIBOStable (firstDifference : System ℤ K) := by
  rintro x ⟨B, hB, hx⟩
  exact ⟨B + B, add_nonneg hB hB, fun n =>
    (norm_sub_le (x n) (x (n - 1))).trans (add_le_add (hx n) (hx (n - 1)))⟩

theorem not_memoryless_firstDifference [Ring K] [Nontrivial K] :
    ¬ Memoryless (firstDifference : System ℤ K) := by
  intro hm
  have h := hm dtImpulse 0 1 (by simp [dtImpulse])
  simp [firstDifference, dtImpulse] at h

theorem not_recoverable_firstDifference [Ring K] [Nontrivial K] :
    ¬ Recoverable (firstDifference : System ℤ K) := by
  intro hr
  have h : (0 : DTSignal K) = 1 :=
    hr.eq_of_output_eq (by funext n; simp [firstDifference])
  exact zero_ne_one (congrFun h 0)

end Difference

end SignalProcessingLib

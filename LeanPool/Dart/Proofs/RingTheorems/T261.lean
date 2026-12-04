/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.RingProperties.P21.Def
public import LeanPool.Dart.Proofs.RingTheorems.T27
public import LeanPool.Dart.Proofs.RingTheorems.T28

/-! # Database of Ring Theory logic entry 000261 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- In a semiprime ring (in `P11`'s elementwise form) every ideal `I` with `I * I = ⊥` is `⊥`.

For `a ∈ I` and any `r : R` we have `r * a ∈ I` (left ideal), hence
`a * r * a = a * (r * a) ∈ I * I = ⊥`; semiprimeness then forces `a = 0`. Note this needs only
that `I` is a *left* ideal, so no `IsTwoSided` hypothesis is required. -/
private theorem T261_eq_bot_of_mul_self_eq_bot
    (hsp : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) (I : Ideal R) (h : I * I = ⊥) : I = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  simp only [Ideal.mem_bot]
  refine hsp a fun r ↦ ?_
  have hmem : a * (r * a) ∈ I * I := Submodule.mul_mem_mul ha (I.mul_mem_left r ha)
  rw [h, Ideal.mem_bot] at hmem
  rw [mul_assoc]
  exact hmem

/-- DART `LOG_000261`: "ring is nilpotent radical AND ring is semiprime ↔ ring is semiprimitive".

`P21 R` unfolds to `IsNilpotent (Ring.jacobson R)`, `P11 R` to the elementwise semiprimeness
`∀ a, (∀ r, a * r * a = 0) → a = 0`, and `P6 R` to `Ring.jacobson R = ⊥`.

* (←) is exactly `T28` (`LOG_000028`) paired with `T27` (`LOG_000027`).
* (⟹) is the descending-power argument: if `J ^ (m + 2) = ⊥` then
  `J ^ (m+1) * J ^ (m+1) = J ^ ((m+2) + m) = ⊥ * J ^ m = ⊥`, so semiprimeness collapses
  `J ^ (m+1)` to `⊥` (`T261_eq_bot_of_mul_self_eq_bot`); iterating down to the exponent `1` gives
  `J = ⊥`. The degenerate `J ^ 0 = ⊥` case says `⊤ = ⊥`, which forces `J = ⊥` as well.
-/
@[dart_ring_theorem]
theorem T261 : P21 R ∧ P11 R ↔ P6 R := by
  refine ⟨fun ⟨h21, h11⟩ ↦ ?_, fun h ↦ ⟨T28 h, T27 h⟩⟩
  dsimp [P6, P11, P21] at *
  obtain ⟨n, hn⟩ := h21
  rw [Submodule.zero_eq_bot] at hn
  have key : ∀ m : ℕ, Ring.jacobson R ^ (m + 1) = ⊥ → Ring.jacobson R = ⊥ := by
    intro m
    induction m with
    | zero => intro h; rwa [Submodule.pow_one] at h
    | succ m ih =>
      intro h
      refine ih (T261_eq_bot_of_mul_self_eq_bot h11 _ ?_)
      have hexp : (m + 1) + (m + 1) = (m + 1 + 1) + m := by omega
      calc Ring.jacobson R ^ (m + 1) * Ring.jacobson R ^ (m + 1)
          = Ring.jacobson R ^ ((m + 1) + (m + 1)) := (Ideal.IsTwoSided.pow_add _ _).symm
        _ = Ring.jacobson R ^ ((m + 1 + 1) + m) := by rw [hexp]
        _ = Ring.jacobson R ^ (m + 1 + 1) * Ring.jacobson R ^ m := Ideal.IsTwoSided.pow_add _ _
        _ = ⊥ * Ring.jacobson R ^ m := by rw [h]
        _ = ⊥ := by simp
  match n, hn with
  | 0, hn =>
    rw [Submodule.pow_zero, Ideal.one_eq_top] at hn
    rw [eq_bot_iff, ← hn]
    exact le_top
  | (m + 1), hn => exact key m hn

end DartLean

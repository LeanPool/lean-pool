/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.OutputTimes
public import Mathlib.Order.Monotone.Basic

/-!
# Finite Output
-/

@[expose] public section

namespace Agafonov

/-- A bounded monotone natural-valued sequence is eventually constant. -/
theorem monotone_nat_eventually_constant (f : ℕ → ℕ) (hmono : Monotone f)
    (B : ℕ) (hbound : ∀ n, f n ≤ B) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = f N := by
  classical
  induction B with
  | zero =>
    refine ⟨0, fun n _ => ?_⟩
    have hn := hbound n
    have h0 := hbound 0
    omega
  | succ B ih =>
    by_cases hex : ∃ N, f N = B + 1
    · obtain ⟨N, hN⟩ := hex
      refine ⟨N, fun n hn => ?_⟩
      have h₁ := hmono hn
      have h₂ := hbound n
      omega
    · apply ih
      intro n
      have h₁ := hbound n
      have h₂ : f n ≠ B + 1 := fun h => hex ⟨n, h⟩
      omega

namespace Selector
variable {α : Type u} {Q : Type v}

/-- The exact one-step selected-length increment is the current keep decision. -/
theorem select_prefix_length_jump (M : Selector α Q) (q : Q) (x : ℕ → α) (n : ℕ) :
    (M.select q (prefixList x (n + 1))).length =
      (M.select q (prefixList x n)).length +
        (if M.keep (M.run q (prefixList x n)) then 1 else 0) := by
  rw [prefix_add, select_append, List.length_append]
  have ht : prefixList (fun i => x (n + i)) 1 = [x n] := by simp [prefixList]
  rw [ht]
  cases h : M.keep (M.run q (prefixList x n)) <;> simp [select, h]

/-- If output is not infinite, all sufficiently late keep decisions are false. -/
theorem eventually_not_keep_of_not_infiniteOutput (M : Selector α Q) (x : ℕ → α)
    (h : ¬ M.InfiniteOutput x) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M.keep (M.run M.start (prefixList x n)) = false := by
  classical
  change ¬ ∀ k : ℕ, ∃ n : ℕ, k ≤ (M.select M.start (prefixList x n)).length at h
  obtain ⟨B, hB⟩ := not_forall.mp h
  have hbound (n : ℕ) : (M.select M.start (prefixList x n)).length ≤ B := by
    exact le_of_lt (Nat.lt_of_not_ge (fun hn => hB ⟨n, hn⟩))
  obtain ⟨N, hN⟩ := monotone_nat_eventually_constant
    (fun n => (M.select M.start (prefixList x n)).length)
    (fun _ _ hn => M.select_prefix_length_mono M.start x hn) B hbound
  refine ⟨N, fun n hn => ?_⟩
  have hn₀ := hN n hn
  have hn₁ := hN (n + 1) (by omega)
  have hj := M.select_prefix_length_jump M.start x n
  cases hk : M.keep (M.run M.start (prefixList x n))
  · rfl
  · rw [hk] at hj
    simp only [↓reduceIte] at hj
    omega

end Selector
end Agafonov

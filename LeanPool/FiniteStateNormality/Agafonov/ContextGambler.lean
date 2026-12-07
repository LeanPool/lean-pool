/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.PositiveGambler
public import LeanPool.FiniteStateNormality.Agafonov.StreamBlockCounts

/-!
# Context Gambler
-/

@[expose] public section

namespace Agafonov
open scoped BigOperators
noncomputable section

/-- The sum of a distinguished-symbol multiplier and a common multiplier elsewhere. -/
theorem sum_two_symbol_factors {b : ℕ} (a : Fin b) (A B : ℝ) :
    (∑ z : Fin b, if z = a then A else B) = A + ((b : ℝ) - 1) * B := by
  have he (z : Fin b) : (if z = a then A else B) = B + (if z = a then A - B else 0) := by
    by_cases h : z = a <;> simp [h]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp
  ring

/-- A shift register of exactly m symbols. -/
def contextStep {α : Type u} {m : ℕ} (v : Fin m → α) (a : α) : Fin m → α :=
  fun j => if h : j.val + 1 < m then v ⟨j.val + 1, h⟩ else a

/-- Read the first `m` coordinates as a finite tuple. -/
def memoryWindow {α : Type u} (x : ℕ → α) (m : ℕ) : Fin m → α := fun j => x j.val

theorem contextStep_memoryWindow {α : Type u} (x : ℕ → α) (m : ℕ) :
    contextStep (memoryWindow x m) (x m) = memoryWindow (fun i => x (i + 1)) m := by
  funext j
  unfold contextStep memoryWindow
  split
  · rfl
  · have hj := j.isLt
    congr 1
    omega

theorem prefix_append_symbol_iff {α : Type u} (x : ℕ → α) (m : ℕ)
    (u : Fin m → α) (a : α) :
    prefixList x (m + 1) = List.ofFn u ++ [a] ↔ memoryWindow x m = u ∧ x m = a := by
  rw [prefix_add]
  have ht : prefixList (fun i => x (m + i)) 1 = [x m] := by simp [prefixList]
  rw [ht]
  constructor
  · intro h
    obtain ⟨hu, ha⟩ := List.append_inj h (by simp)
    exact ⟨List.ofFn_injective hu, List.singleton_inj.mp ha⟩
  · rintro ⟨hu, ha⟩
    have he : prefixList x m = List.ofFn u := congrArg List.ofFn hu
    rw [he, ha]

/-- Bet with two fixed positive multipliers exactly after a prescribed context. -/
def contextGambler {b m : ℕ} (u v₀ : Fin m → Fin b) (a : Fin b) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hfair : A + ((b : ℝ) - 1) * B = b) :
    PositiveGambler (Fin b) (Fin m → Fin b) := by
  classical
  exact {
    step := contextStep
    start := v₀
    factor := fun v z => if v = u then (if z = a then A else B) else 1
    factor_pos := fun v z => by split <;> [split <;> assumption; exact zero_lt_one]
    fair := fun v => by
      by_cases h : v = u
      · simpa only [h, ↓reduceIte, Fintype.card_fin] using
        (sum_two_symbol_factors a A B).trans hfair
      · simp [h]
  }

/-- Exact log capital after the initial context: count the context and its chosen extension. -/
theorem contextGambler_log_capital {b m : ℕ} (u v₀ : Fin m → Fin b) (a : Fin b)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hfair : A + ((b : ℝ) - 1) * B = b) (x : ℕ → Fin b) (n : ℕ) :
    Real.log ((contextGambler u v₀ a A B hA hB hfair).capital (memoryWindow x m)
      (prefixList (fun i => x (m + i)) n)) =
      (blockCount x (List.ofFn u ++ [a]) n : ℝ) * Real.log A +
        ((blockCount x (List.ofFn u) n : ℝ) -
          (blockCount x (List.ofFn u ++ [a]) n : ℝ)) * Real.log B := by
  let G := contextGambler u v₀ a A B hA hB hfair
  change Real.log (G.capital (memoryWindow x m) (prefixList (fun i => x (m + i)) n)) = _
  induction n generalizing x with
  | zero => simp [PositiveGambler.capital, blockCount]
  | succ n ih =>
    rw [prefixList_succ, PositiveGambler.capital,
      Real.log_mul (ne_of_gt (G.factor_pos _ _)) (ne_of_gt (G.capital_pos _ _))]
    change Real.log (G.factor (memoryWindow x m) (x m)) +
      Real.log (G.capital (contextStep (memoryWindow x m) (x m))
        (prefixList (fun i => x (m + (i + 1))) n)) = _
    rw [contextStep_memoryWindow]
    have ht : prefixList (fun i => x (m + (i + 1))) n =
        prefixList (fun i => (fun j => x (j + 1)) (m + i)) n := by rfl
    rw [ht, ih (fun i => x (i + 1))]
    have hf : G.factor (memoryWindow x m) (x m) =
        (if memoryWindow x m = u then (if x m = a then A else B) else 1) := rfl
    rw [hf]
    simp only [blockCount_succ_head, List.length_append, List.length_ofFn,
      List.length_singleton, Nat.cast_add]
    have hc : prefixList x m = List.ofFn u ↔ memoryWindow x m = u := List.ofFn_inj
    have hw := prefix_append_symbol_iff x m u a
    by_cases hctx : memoryWindow x m = u <;> by_cases ha : x m = a <;>
      simp [-prefixList_succ, hc, hw, hctx, ha] <;> ring

/-- The two-outcome probability tilt is fair on a b-symbol alphabet. -/
theorem two_symbol_tilt_fair {b : ℕ} (hb : 2 ≤ b) (q : ℝ) :
    q / ((b : ℝ)⁻¹) + ((b : ℝ) - 1) * ((1 - q) / (1 - (b : ℝ)⁻¹)) = b := by
  have hb1 : 1 < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (b : ℝ) ≠ 0 := by linarith
  have hbne : (b : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hb0, hbne]
  ring

end
end Agafonov

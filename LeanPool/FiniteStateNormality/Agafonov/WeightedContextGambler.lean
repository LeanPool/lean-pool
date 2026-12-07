/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedGambler
public import LeanPool.FiniteStateNormality.Agafonov.ContextGambler
public import LeanPool.FiniteStateNormality.Agafonov.Stream

/-!
# Weighted Context Gambler
-/

@[expose] public section

namespace Agafonov.WeightedGambler
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}
noncomputable section

/-- A finite countdown skips an initial input segment using neutral bets. -/
def delay (n : ℕ) (G : WeightedGambler α Q) :
    WeightedGambler α (Fin (n + 1) × Q) where
  step rq a := if h : rq.1.val = 0 then (rq.1, G.step rq.2 a)
    else (⟨rq.1.val - 1, by omega⟩, rq.2)
  start := (Fin.last n, G.start)
  factor rq a := if rq.1.val = 0 then G.factor rq.2 a else 1
  factor_nonneg rq a := by split <;> [exact G.factor_nonneg _ _; exact zero_le_one]
  fair rq := by split <;> simp [G.fair, α.sum_eq_one]

theorem delay_capital_zero (n : ℕ) (G : WeightedGambler α Q) (q : Q) (u : List (Fin b)) :
    (delay n G).capital (⟨0, by omega⟩, q) u = G.capital q u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    change G.factor q a * (delay n G).capital (⟨0, by omega⟩, G.step q a) u =
      G.factor q a * G.capital (G.step q a) u
    exact congrArg (G.factor q a * ·) (ih (G.step q a))

theorem delay_capital_consume (n : ℕ) (G : WeightedGambler α Q) (q : Q)
    (r : Fin (n + 1)) (v w : List (Fin b)) (hv : v.length = r.val) :
    (delay n G).capital (r, q) (v ++ w) = G.capital q w := by
  induction v generalizing r with
  | nil =>
    have hr : r = ⟨0, by omega⟩ := Fin.ext (by simpa using hv.symm)
    rw [hr]
    simpa using delay_capital_zero n G q w
  | cons a v ih =>
    have hr : r.val ≠ 0 := by simp only [List.length_cons] at hv; omega
    simp only [List.cons_append, capital, delay, hr, ↓reduceDIte, ↓reduceIte, one_mul]
    have hv' : v.length = r.val - 1 := by simp only [List.length_cons] at hv; omega
    exact ih ⟨r.val - 1, by omega⟩ hv'

/-- After the skipped prefix, the delayed strategy agrees exactly with the original one. -/
theorem delay_capital_prefix (n : ℕ) (G : WeightedGambler α Q) (x : ℕ → Fin b) (m : ℕ) :
    (delay n G).capital (delay n G).start (prefixList x (n + m)) =
      G.capital G.start (prefixList (fun i => x (n + i)) m) := by
  rw [prefix_add]
  exact delay_capital_consume n G G.start (Fin.last n) (prefixList x n)
    (prefixList (fun i => x (n + i)) m) (by simp)

theorem delay_positive (n : ℕ) (G : WeightedGambler α Q) (hG : G.Positive) :
    (G.delay n).Positive := by
  intro rq a
  change 0 < if rq.1.val = 0 then G.factor rq.2 a else 1
  split <;> [exact hG _ _; exact zero_lt_one]

end
end Agafonov.WeightedGambler

namespace Agafonov
open scoped BigOperators
noncomputable section

/-- Weighted version of the two-outcome, context-triggered fair strategy. -/
def weightedContextGambler {b m : ℕ} (α : LetterDistribution b)
    (u v₀ : Fin m → Fin b) (a : Fin b) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B)
    (hfair : α.prob a * A + (1 - α.prob a) * B = 1) :
    WeightedGambler α (Fin m → Fin b) where
  step := contextStep
  start := v₀
  factor v z := if v = u then (if z = a then A else B) else 1
  factor_nonneg v z := by split <;> [split <;> positivity; exact zero_le_one]
  fair v := by
    by_cases hv : v = u
    · simp only [hv, ↓reduceIte]
      have he (z : Fin b) : α.prob z * (if z = a then A else B) =
          α.prob z * B + (if z = a then α.prob a * (A - B) else 0) := by
        by_cases hz : z = a
        · simp [hz]
          ring
        · simp [hz]
      simp_rw [he]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, α.sum_eq_one]
      simp only [one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [hfair]
    · simp [hv, α.sum_eq_one]

theorem weightedContextGambler_positive {b m : ℕ} (α : LetterDistribution b)
    (u v₀ : Fin m → Fin b) (a : Fin b) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hfair : α.prob a * A + (1 - α.prob a) * B = 1) :
    (weightedContextGambler α u v₀ a A B hA hB hfair).Positive := by
  intro v z
  change 0 < if v = u then (if z = a then A else B) else 1
  split <;> [split <;> assumption; exact zero_lt_one]

/-- Exact log capital after the initial context: count the context and its chosen extension.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Equation (22) (part). -/
theorem weightedContextGambler_log_capital {b m : ℕ} (α : LetterDistribution b) (u v₀ : Fin m →
  Fin b) (a : Fin b)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hfair : α.prob a * A + (1 - α.prob a) * B = 1) (x : ℕ → Fin b) (n : ℕ) :
    Real.log ((weightedContextGambler α u v₀ a A B hA hB hfair).capital (memoryWindow x m)
      (prefixList (fun i => x (m + i)) n)) =
      (blockCount x (List.ofFn u ++ [a]) n : ℝ) * Real.log A +
        ((blockCount x (List.ofFn u) n : ℝ) -
          (blockCount x (List.ofFn u ++ [a]) n : ℝ)) * Real.log B := by
  let G := weightedContextGambler α u v₀ a A B hA hB hfair
  have hG : G.Positive := weightedContextGambler_positive α u v₀ a A B hA hB hfair
  change Real.log (G.capital (memoryWindow x m) (prefixList (fun i => x (m + i)) n)) = _
  induction n generalizing x with
  | zero => simp [WeightedGambler.capital, blockCount]
  | succ n ih =>
    rw [prefixList_succ, WeightedGambler.capital,
      Real.log_mul (ne_of_gt (hG _ _)) (ne_of_gt (G.capital_pos hG _ _))]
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

end
end Agafonov

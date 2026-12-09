/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.PositiveGambler
public import LeanPool.FiniteStateNormality.Agafonov.Stream

/-!
# Delayed Gambler
-/

@[expose] public section

namespace Agafonov.PositiveGambler
variable {α : Type u} {Q : Type v} [Fintype α]
noncomputable section

/-- A finite countdown skips an initial input segment using neutral bets. -/
def delay (n : ℕ) (G : PositiveGambler α Q) :
    PositiveGambler α (Fin (n + 1) × Q) where
  step rq a := if h : rq.1.val = 0 then (rq.1, G.step rq.2 a)
    else (⟨rq.1.val - 1, by omega⟩, rq.2)
  start := (Fin.last n, G.start)
  factor rq a := if rq.1.val = 0 then G.factor rq.2 a else 1
  factor_pos rq a := by split <;> [exact G.factor_pos _ _; exact zero_lt_one]
  fair rq := by split <;> simp [G.fair]

theorem delay_capital_zero (n : ℕ) (G : PositiveGambler α Q) (q : Q) (u : List α) :
    (delay n G).capital (⟨0, by omega⟩, q) u = G.capital q u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    change G.factor q a * (delay n G).capital (⟨0, by omega⟩, G.step q a) u =
      G.factor q a * G.capital (G.step q a) u
    exact congrArg (G.factor q a * ·) (ih (G.step q a))

theorem delay_capital_consume (n : ℕ) (G : PositiveGambler α Q) (q : Q)
    (r : Fin (n + 1)) (v w : List α) (hv : v.length = r.val) :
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
theorem delay_capital_prefix (n : ℕ) (G : PositiveGambler α Q) (x : ℕ → α) (m : ℕ) :
    (delay n G).capital (delay n G).start (prefixList x (n + m)) =
      G.capital G.start (prefixList (fun i => x (n + i)) m) := by
  rw [prefix_add]
  exact delay_capital_consume n G G.start (Fin.last n) (prefixList x n)
    (prefixList (fun i => x (n + i)) m) (by simp)

end
end Agafonov.PositiveGambler

/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Checker

/-!
# Composition of checker runs

Running the checker for `m + n` steps is running it for `m` steps, then for `n` steps.
The kernel certificates are split into short pieces and glued back with these lemmas.
-/

@[expose] public section

namespace Fig8C

theorem run_add (d : HD) (chk : St → Bool) :
    ∀ m n x, run d chk (m + n) x = (run d chk m x).bind (run d chk n) := by
  intro m
  induction m with
  | zero => intro n x; simp [run]
  | succ m ih =>
    intro n x
    rw [Nat.succ_add]
    simp only [run]
    cases step d chk x with
    | none => rfl
    | some p => exact ih n p.2

/-- Two consecutive runs compose. -/
theorem run_trans {d : HD} {chk : St → Bool} {m n : Nat} {x y z : St}
    (h₁ : run d chk m x = some y) (h₂ : run d chk n y = some z) :
    run d chk (m + n) x = some z := by
  rw [run_add, h₁]
  exact h₂

theorem runS_add (d : HD) (h2I : IV) (chk : St → Bool) :
    ∀ m n x N, runS d h2I chk (m + n) x N =
      (runS d h2I chk m x N).bind fun r => runS d h2I chk n r.1 r.2 := by
  intro m
  induction m with
  | zero => intro n x N; simp [runS]
  | succ m ih =>
    intro n x N
    rw [Nat.succ_add]
    simp only [runS]
    cases stepS d h2I chk x N with
    | none => rfl
    | some p => exact ih n p.2.1 p.2.2

/-- Two consecutive secant runs compose. -/
theorem runS_trans {d : HD} {h2I : IV} {chk : St → Bool} {m n : Nat} {x y : St} {N M : SM}
    {z : St × SM} (h₁ : runS d h2I chk m x N = some (y, M))
    (h₂ : runS d h2I chk n y M = some z) : runS d h2I chk (m + n) x N = some z := by
  rw [runS_add, h₁]
  exact h₂

end Fig8C

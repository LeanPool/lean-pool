/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.DemoChecker
public import LeanPool.FigureEight.Certificate.Composition

/-!
# Composition of demo-comparison runs and of cursor rotations
-/

@[expose] public section

namespace Fig8C

theorem runD_add (d : HD) :
    ∀ m n x A B C, runD d (m + n) x A B C =
      (runD d m x A B C).bind fun r => runD d n r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  intro m
  induction m with
  | zero => intro n x A B C; simp [runD]
  | succ m ih =>
    intro n x A B C
    rw [Nat.succ_add]
    simp only [runD]
    cases step d (fun _ => true) x with
    | none => rfl
    | some p =>
      simp only
      by_cases hc : chkD p.1 A B C = true
      · simp only [hc, ↓reduceIte]
        exact ih n _ _ _ _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_none]

/-- Two consecutive demo-comparison runs compose. -/
theorem runD_trans {d : HD} {m n : Nat} {x y : St} {A B C A' B' C' : CS}
    {z : St × CS × CS × CS} (h₁ : runD d m x A B C = some (y, A', B', C'))
    (h₂ : runD d n y A' B' C' = some z) : runD d (m + n) x A B C = some z := by
  rw [runD_add, h₁]
  exact h₂

/-- Rotating `m + n` times is rotating `m` times, then `n` times. -/
theorem rotN_add (b : CS) : ∀ m n x, rotN b (m + n) x = rotN b n (rotN b m x) := by
  intro m
  induction m with
  | zero => intro n x; simp [rotN]
  | succ m ih =>
    intro n x
    rw [Nat.succ_add]
    simp only [rotN]
    exact ih n (x.rot b)

/-- Two consecutive rotation runs compose. -/
theorem rotN_trans {b x y z : CS} {m n : Nat} (h₁ : rotN b m x = y) (h₂ : rotN b n y = z) :
    rotN b (m + n) x = z := by
  rw [rotN_add, h₁, h₂]

end Fig8C

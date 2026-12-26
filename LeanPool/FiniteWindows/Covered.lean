/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Spacing

/-!
# A periodic word through the selected occurrences

At high density a single periodic word controls the entire covered interval.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u} {X Y : Int → α} {n D k : Nat}

namespace Run

variable (r : Run X Y n D k)

theorem gap_le (two : 2 ≤ k) (long : D - k < n) (i : Nat) (lt : i < k) :
    r.p ≤ n ∧ r.a (i + 1) ≤ r.a i + n := by
  have := r.positive
  have := r.inc i lt
  have := r.fit two i lt
  omega

theorem periodic (two : 2 ≤ k) (long : D - k < n) :
    ∃ g : Int → α, repeats g r.p ∧
      (∀ t : Int, 0 ≤ t → t < n → g t = X t) ∧
      ∀ t : Int, r.a 0 ≤ t → t < (r.a k : Int) + n → Y t = g (t - r.a 0) := by
  obtain ⟨i, lt, eq⟩ := r.tight
  have b := (r.gap_le two long i lt).1
  obtain ⟨W, hw, m⟩ := bridge (r.hit i (by omega)) (r.hit (i + 1) lt)
    (by have := r.inc i lt; omega) (by omega)
  let g := fun t : Int => W ((r.a i : Int) + t)
  have per : repeats g r.p := by
    intro t
    unfold g
    rw [← Int.add_assoc, show (r.p : Int) = (r.a (i + 1) : Int) - r.a i by omega, hw]
  have good (t : Int) (l : 0 ≤ t) (h : t < n) : g t = X t :=
    (m _ (by omega) (by omega)).trans (r.hit i (by omega) t l h).symm
  have step (j : Nat) (small : j < k) :
      ∀ t : Int, g t = g (t + ((r.a (j + 1) : Int) - r.a j)) := by
    have ub := r.fit two j small
    have up := r.inc j small
    have pos := r.positive
    apply one_missing (by omega) per 0
    intro t l u
    rw [good t l (by omega), good _ (by omega) (by omega), r.hit (j + 1) small t l (by omega),
      r.hit j (by omega) _ (by omega) (by omega)]
    congr 1
    omega
  have shift (j : Nat) (h : j ≤ k) (t : Int) :
      g (t - r.a j) = g (t - r.a 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [step j h,
        show t - (r.a (j + 1) : Int) + ((r.a (j + 1) : Int) - r.a j) = t - r.a j by omega]
      exact ih (by omega)
  have covers (j : Nat) (h : j ≤ k) (t : Int) (l : r.a 0 ≤ t)
      (u : t < (r.a j : Int) + n) : Y t = g (t - r.a 0) := by
    suffices hj : ∃ j, j ≤ k ∧ r.a j ≤ t ∧ t < (r.a j : Int) + n by
      obtain ⟨a, ha, lo, hi⟩ := hj
      rw [← shift a ha, good _ (by omega) (by omega), r.hit a ha _ (by omega) (by omega),
         show (r.a a : Int) + (t - r.a a) = t by omega]
    induction j with
    | zero => exact ⟨0, h, l, u⟩
    | succ j ih =>
      by_cases w : (r.a (j + 1) : Int) ≤ t
      · exact ⟨_, h, w, u⟩
      have := (r.gap_le two long j h).2
      exact ih (by omega) (by omega)
  exact ⟨g, per, good, covers k (by omega)⟩

end Run
end DiscreteTheory.Rows

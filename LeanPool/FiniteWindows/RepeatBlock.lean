/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Init

/-!
# Extending a local period and gluing periodic words

A word with a local period extends to the integer line. Agreement over p + q positions
identifies two extensions of respective periods p and q. All intervals are half open.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u}

/-- Translation by p preserves every letter. -/
def repeats (f : Int → α) (p : Int) : Prop := ∀ t, f (t + p) = f t

/-- The period p holds for starting positions in [a − p, a + s). -/
def segment (f : Int → α) (a s p : Int) : Prop :=
  ∀ t, a - p ≤ t → t < a + s → f (t + p) = f t

theorem extend {f : Int → α} {a s p : Int} (hp : 0 < p) (hs : 0 ≤ s)
    (h : segment f a s p) :
    ∃ g : Int → α, repeats g p ∧ ∀ t, a - p ≤ t → t < a + s + p → g t = f t := by
  let g := fun t : Int => f (a + (t - a) % p)
  have per : repeats g p := by
    intro t
    unfold g
    rw [show t + p - a = t - a + p by omega, Int.add_emod_right]
  have inside (t : Int) (l : a ≤ t) (r : t < a + p) : g t = f t := by
    unfold g
    rw [Int.emod_eq_of_lt (by omega) (by omega), show a + (t - a) = t by omega]
  have go (k : Nat) (t : Int) (l : a ≤ t) (r : t < a + s + p)
      (b : t - a ≤ (k : Int)) : g t = f t := by
    induction k generalizing t with
    | zero => exact inside _ l (by omega)
    | succ k ih =>
      by_cases e : t < a + p
      · exact inside t l e
      have left := per (t - p)
      have right := h (t - p) (by omega) (by omega)
      rw [show t - p + p = t by omega] at left right
      rw [left, right]
      exact ih _ (by omega) (by omega) (by omega)
  refine ⟨g, per, ?_⟩
  intro t l r
  by_cases e : a ≤ t
  · exact go (t - a).toNat t e r (by omega)
  exact (per t).symm.trans ((inside (t + p) (by omega) (by omega)).trans (h t l (by omega)))

theorem propagate {f g : Int → α} {p : Int} (hp : 0 < p)
    (hf : repeats f p) (hg : repeats g p) (a : Int)
    (h : ∀ t, a ≤ t → t < a + p → f t = g t) : f = g := by
  have go (k : Nat) (t : Int) (l : a - t ≤ (k : Int)) (r : t - a ≤ (k : Int)) :
      f t = g t := by
    induction k generalizing t with
    | zero => exact h t (by omega) (by omega)
    | succ k ih =>
      by_cases lt : t < a
      · rw [← hf t, ← hg t]
        by_cases e : a ≤ t + p
        · exact h _ e (by omega)
        exact ih _ (by omega) (by omega)
      by_cases e : t < a + p
      · exact h _ (by omega) e
      have t1 := hf (t - p)
      have t2 := hg (t - p)
      rw [show t - p + p = t by omega] at t1 t2
      rw [t1, t2]
      exact ih _ (by omega) (by omega)
  funext t
  exact go ((a - t).toNat + (t - a).toNat) t (by omega) (by omega)

theorem glue {f g : Int → α} {p q : Int} (hp : 0 < p) (hq : 0 < q)
    (hf : repeats f p) (hg : repeats g q) (a : Int)
    (eq : ∀ t, a ≤ t → t < a + p + q → f t = g t) : f = g := by
  have aux : repeats (fun t => f (t + q)) p := by
    intro t
    change f (t + p + q) = f (t + q)
    rw [show t + p + q = t + q + p by omega, hf]
  have same : (fun t => f (t + q)) = f :=
    propagate hp aux hf a (fun t l r => (eq (t + q) (by omega) (by omega)).trans
      ((hg t).trans (eq t l (by omega)).symm))
  exact propagate hq (fun t => congrFun same t) hg a (fun t l r => eq t l (by omega))

end DiscreteTheory.Rows

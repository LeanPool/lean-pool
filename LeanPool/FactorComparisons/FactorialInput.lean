/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Model
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.ZMod.Basic

/-!
# Realizing the lower-bound generators

Enumerate injective maps on the digit positions. A state evaluated on a natural number agrees
with the padded input computation when zero fixes the start.
-/

@[expose] public section

namespace FactorBound

variable {k m : ℕ}

namespace Witness

/-- Enumerate a factorial-sized family of injective maps without requiring
a cardinality theorem about permutations. -/
lemma arrangements (t : ℕ) :
    ∃ P : Fin t.factorial → Fin t → Fin t, Function.Injective P ∧
      ∀ c, Function.Injective (P c) := by
  induction t with
  | zero =>
    exact ⟨fun _ i => i, fun a b _ => Fin.ext (by
      have ha : a.val < 1 := a.isLt
      have hb : b.val < 1 := b.isLt
      omega), fun _ => Function.injective_id⟩
  | succ n ih =>
    obtain ⟨P, hi, he⟩ := ih
    let e : (Fin (n + 1) × Fin n.factorial) ≃ Fin (n + 1).factorial :=
      Fintype.equivFinOfCardEq (by simp [Nat.factorial_succ])
    let grow (x : Fin (n + 1) × Fin n.factorial) : Fin (n + 1) → Fin (n + 1) :=
      Fin.cases x.1 (fun i => x.1.succAbove (P x.2 i))
    have inj : Function.Injective grow := by
      rintro ⟨a, c⟩ ⟨b, d⟩ h
      have eq : a = b := by simpa [grow] using congrFun h 0
      subst b
      have eq' : c = d := by
        apply hi
        funext i
        apply Fin.succAbove_right_injective (p := a)
        simpa only [grow, Fin.cases_succ] using congrFun h i.succ
      rw [eq']
    refine ⟨grow ∘ e.symm, inj.comp e.symm.injective, ?_⟩
    intro c
    change Function.Injective (grow (e.symm c))
    generalize e.symm c = x
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun _ => rfl
    · intro h
      exact False.elim (Fin.succAbove_ne _ _ h.symm)
    · intro h
      exact False.elim (Fin.succAbove_ne _ _ h)
    · intro h
      exact congrArg Fin.succ (he x.2 (Fin.succAbove_right_injective (p := x.1) h))

variable {S : Type} (hk : 2 ≤ k) (start : S) (step : S → Fin k → S)

/-- State on a number, using the shortest representation. -/
def locate (x : ℕ) : S :=
  if h : x = 0 then start
  else step (locate (x / k)) ⟨x % k, Nat.mod_lt _ (by omega)⟩
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) hk

lemma locate_zero : locate hk start step 0 = start := by rw [locate, dite_eq_left rfl]

lemma locate_next (zero : step start ⟨0, by omega⟩ = start) (x : ℕ) (d : Fin k) :
    locate hk start step (x * k + d.val) = step (locate hk start step x) d := by
  rw [locate]
  split
  · rename_i eq
    have hx : x = 0 := by
      by_contra h
      have hpos := Nat.mul_pos (Nat.pos_of_ne_zero h) (show 0 < k by omega)
      omega
    have hd : d = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    rw [hx, hd, locate_zero, zero]
  · rw [Nat.mul_comm x k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt d.isLt, Nat.add_zero]
    congr 1
    exact Fin.ext (by simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt])

lemma realize (zero : step start ⟨0, by omega⟩ = start)
    (out : S → Bool) (card : S ≃ Fin m) :
    ∃ (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
      Generates (fun x => out (locate hk start step x)) q δ τ := by
  refine ⟨card start, fun s d => card (step (card.symm s) d), out ∘ card.symm, ?_⟩
  have go (w : List (Fin k)) (x : ℕ) :
      w.foldl (fun s d => card (step (card.symm s) d)) (card (locate hk start step x)) =
      card (locate hk start step (w.foldl appendDigit x)) := by
    induction w generalizing x with
    | nil => rfl
    | cons d w ih =>
      simp only [List.foldl_cons, Equiv.symm_apply_apply]
      rw [← locate_next hk start step zero]
      exact ih _
  intro w
  simpa only [locate_zero, Function.comp_apply, Equiv.symm_apply_apply] using
    congrArg (out ∘ card.symm) (go w 0)

end Witness
end FactorBound

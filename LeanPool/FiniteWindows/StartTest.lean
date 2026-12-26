/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Interior

/-!
# Boundary defects and the comparisons sufficient for a fixed start

Sufficient fixed-start masks and the one-letter obstructions.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u} {n D k f : Nat} {S : Int → Prop}

theorem local_suffices (two : 2 ≤ k) (ok : f ≤ D) (rule : localRule n D k f S) :
    reliableAt α n D (k + 1) f S := by
  intro X Y enough seen
  by_cases short : n ≤ D - k
  · exact fun i l h => seen i l h (rule.1 i l h (Or.inl short))
  have long : D - k < n := by omega
  obtain ⟨r⟩ := pick_run (by omega) enough
  rcases r.test_run two long f ok rule with ⟨i, h, atf⟩ | ⟨a, inside⟩
  · rw [← atf]
    exact r.hit _ h
  obtain ⟨g, per, gx, gy⟩ := r.periodic two long
  have same : ∀ t, g t = g (t + ((f : Int) - r.a 0)) := by
    apply one_missing (by have := r.positive; omega) per a
    intro j jl ju
    obtain ⟨l, u, fl, fu, read⟩ := inside j jl ju
    rw [gx j l u, seen _ l u read, gy _ fl fu]
    congr 1
    omega
  intro i l h
  by_cases edge : mustRead n D k f i
  · exact seen i l h (rule.1 i l h edge)
  have := r.left_slack two
  have := r.right_slack two
  have := r.positive
  unfold mustRead at edge
  rw [← gx i l h, same, gy _ (by omega) (by omega)]
  congr 1
  omega

theorem avoid_cell (space : k ≤ D) (j : Int)
    (l : 0 ≤ j) (req : mustRead n D k f j) :
    ∃ H : Finset Nat, k + 1 ≤ H.card ∧ ∀ i ∈ H,
      i ≤ D ∧ ((i : Int) + n ≤ f + j ∨ f + j < (i : Int)) := by
  suffices u : ∃ b : Nat → Nat, Function.Injective b ∧ ∀ i, i ≤ k →
      b i ≤ D ∧ ((b i : Int) + n ≤ f + j ∨ f + j < (b i : Int)) by
    obtain ⟨b, inj, valid⟩ := u
    refine ⟨(Finset.range (k + 1)).image b, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ inj, Finset.card_range]
    intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    exact valid a (by have := Finset.mem_range.mp ha; omega)
  rcases req with short | left | right
  · refine ⟨fun i => if (i : Int) + n ≤ f + j then i else i + n, ?_, ?_⟩
    · intro a b eq
      dsimp only at eq
      split at eq <;> split at eq <;> omega
    intro a ha
    dsimp only
    split <;> omega
  · exact ⟨fun i => f + j.toNat + 1 + i, by intro i j eq; dsimp only at eq; omega,
      by intro i hi; dsimp only; omega⟩
  · exact ⟨fun i => i, fun _ _ e => e, fun i hi => by dsimp only; omega⟩

theorem local_mandatory (x y : α) (ne : x ≠ y) (space : k ≤ D)
    (correct : reliableAt α n D (k + 1) f S) (j : Int) (jl : 0 ≤ j)
    (ju : j < n) (req : mustRead n D k f j) : S j := by
  obtain ⟨H, num, gap⟩ := avoid_cell space j jl req
  apply Classical.byContradiction
  intro blind
  let X := fun _ : Int => x
  let Y := fun t : Int => if t = (f : Int) + j then y else x
  have occurrences : manyCopies X Y n D (k + 1) := by
    refine ⟨H, num, fun i h => ⟨(gap i h).1, ?_⟩⟩
    intro t l r
    have := (gap i h).2
    exact (ite_eq_right (show (i : Int) + t ≠ (f : Int) + j by omega)).symm
  have test : reads X Y n f S := by
    intro t _ _ yes
    have : t ≠ j := fun e => blind (e ▸ yes)
    exact (ite_eq_right (show (f : Int) + t ≠ (f : Int) + j by omega)).symm
  have z := correct X Y occurrences test j jl ju
  exact ne ((show x = Y ((f : Int) + j) from z).trans (ite_eq_left rfl))

end DiscreteTheory.Rows

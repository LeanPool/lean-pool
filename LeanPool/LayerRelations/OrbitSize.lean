/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.LayerCount
public import Mathlib.Data.Nat.Find

/-!
# The least onset and least positive period

Choose the earliest onset and the smallest positive period. The initial segment ending just
before the first repetition enumerates the entire range without duplicates.
-/

@[expose] public section

namespace LayerCount
variable {Q C : Type} {k : ℕ} {φ : Q → Fin k → Q} {h : Q → C}

/-- One application of the substitution to a whole word. -/
def morphism (φ : Q → Fin k → Q) (w : List Q) : List Q :=
  w.flatMap fun x => List.ofFn (φ x)

theorem block_direct (φ : Q → Fin k → Q) (r : ℕ) (x : Q) :
    block φ r x = (morphism φ)^[r] [x] := by
  have step (j : ℕ) (a : Q) : morphism φ (block φ j a) = block φ (j + 1) a := by
    induction j generalizing a with
    | zero => simp [morphism, block]
    | succ i ih =>
      unfold morphism at *
      rw [block, List.flatMap_assoc]
      simp only [ih]
      rfl
  induction r with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ← ih, step]

theorem from_multiple {i e : ℕ} (a : From φ h i e)
    {j : ℕ} (le : i ≤ j) (m : ℕ) : Layer φ h j = Layer φ h (j + e * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans (a _ (by omega))

theorem restore {i e t p : ℕ} (he : 0 < e) (a : From φ h i e) (b : From φ h t p) :
    From φ h i p := by
  intro j le
  have big := Nat.le_mul_of_pos_left t he
  refine (from_multiple a le t).trans ?_
  rw [b (j + e * t) (by omega), Nat.add_right_comm j (e * t) p]
  exact (from_multiple a (by omega : i ≤ j + p) t).symm

/-- Simultaneous least onset and positive period with the exact number
    of distinct equivalence relations on coded blocks. -/
theorem least_pair [Fintype Q] (φ : Q → Fin k → Q) (h : Q → C) :
    ∃ s d : ℕ, s ≤ threshold Q ∧ 0 < d ∧ From φ h s d ∧
      (∀ i e, 0 < e → From φ h i e → s ≤ i ∧ d ≤ e) ∧
      ∃ T : Finset (Q → Q → Prop), T.card = s + d ∧
        ∀ u, u ∈ T ↔ ∃ j, Layer φ h j = u := by
  classical
  have hd : ∃ d, 0 < d ∧ From φ h (threshold Q) d :=
    ⟨_, Nat.factorial_pos _, uniform_period φ h⟩
  let d := Nat.find hd
  have dspec : 0 < d ∧ From φ h (threshold Q) d := Nat.find_spec hd
  have hs : ∃ s, From φ h s d := ⟨_, dspec.2⟩
  let s := Nat.find hs
  have p : From φ h s d := Nat.find_spec hs
  have least : ∀ i e, 0 < e → From φ h i e → s ≤ i ∧ d ≤ e :=
    fun _ _ pos a => ⟨Nat.find_min' hs (restore pos a p),
      Nat.find_min' hd ⟨pos, shift_bound φ h _ _ a⟩⟩
  exact ⟨s, d, Nat.find_min' hs dspec.2, dspec.1, p, least, orbit_exact φ h s d dspec.1 p least⟩

end LayerCount

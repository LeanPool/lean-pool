/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Lean Pool port: adapted the orientation proofs from RainbowBasics.lean.
module

public import LeanPool.RainbowTournaments.Basic
import Mathlib.Tactic.SplitIfs

/-! # The tournament orientations in the counterexample -/

@[expose] public section

namespace RainbowTournaments

/-- Flipping any symmetric relation `flip` (`flip u v = flip v u`) on the standard descending
tournament `v.val < u.val` always yields a valid tournament on `Fin n`. -/
def flipDescTournament {n : ℕ} (flip : ℕ → ℕ → Bool) (u v : Fin n) : Prop :=
  if flip u.val v.val then u.val < v.val else v.val < u.val

lemma isTournament_flipDesc {n : ℕ} (flip : ℕ → ℕ → Bool)
    (hsym : ∀ x y : ℕ, flip x y = flip y x) :
    IsTournament (flipDescTournament (n := n) flip) := by
  refine ⟨fun v ↦ by dsimp [flipDescTournament]; split_ifs <;> omega, ?_⟩
  intro u v huv
  have hval_ne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  dsimp [flipDescTournament]
  rw [hsym v.val u.val]
  cases flip u.val v.val <;> dsimp <;> omega

/-- Test whether `(x, y)` is the designated unordered pair `{a, b}`. -/
def pairFlip (a b x y : ℕ) : Bool :=
  decide ((x = a ∧ y = b) ∨ (x = b ∧ y = a))

lemma pairFlip_self (a b : ℕ) : pairFlip a b a b = true := by
  unfold pairFlip
  exact decide_eq_true_eq.mpr (Or.inl ⟨rfl, rfl⟩)

lemma pairFlip_self_rev (a b : ℕ) : pairFlip a b b a = true := by
  unfold pairFlip
  exact decide_eq_true_eq.mpr (Or.inr ⟨rfl, rfl⟩)

lemma pairFlip_comm (a b x y : ℕ) : pairFlip a b x y = pairFlip a b y x := by
  unfold pairFlip
  by_cases h : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · have h' : (y = a ∧ x = b) ∨ (y = b ∧ x = a) := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    simp [h, h']
  · have h' : ¬ ((y = a ∧ x = b) ∨ (y = b ∧ x = a)) := by
      intro hc
      apply h
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    simp [h, h']

/-- The edges whose descending orientation is reversed in tournament `i`. -/
def ladderFlip (n i x y : ℕ) : Bool :=
  if i < 2 then false
  else if i < 4 then pairFlip 0 1 x y || pairFlip 2 3 x y || pairFlip (n - 2) (n - 1) x y
  else if i = 4 then pairFlip 1 2 x y || pairFlip (n - 3) (n - 1) x y
  else if i = 5 then pairFlip 0 3 x y || pairFlip 3 4 x y
  else if i = 6 then pairFlip 2 4 x y || pairFlip 4 5 x y
  else pairFlip (i - 3) (i - 2) x y || pairFlip (i - 2) (i - 1) x y

/-- The directed adjacency relation of tournament `i` in the explicit family. -/
def ladderRel {n : ℕ} (i u v : Fin n) : Prop :=
  flipDescTournament (ladderFlip n i.val) u v

lemma ladderFlip_symm (n i x y : ℕ) : ladderFlip n i x y = ladderFlip n i y x := by
  unfold ladderFlip
  split_ifs
  · rfl
  · rw [pairFlip_comm 0 1 x y, pairFlip_comm 2 3 x y, pairFlip_comm (n - 2) (n - 1) x y]
  · rw [pairFlip_comm 1 2 x y, pairFlip_comm (n - 3) (n - 1) x y]
  · rw [pairFlip_comm 0 3 x y, pairFlip_comm 3 4 x y]
  · rw [pairFlip_comm 2 4 x y, pairFlip_comm 4 5 x y]
  · rw [pairFlip_comm (i - 3) (i - 2) x y, pairFlip_comm (i - 2) (i - 1) x y]

theorem ladderRel_isTournament {n : ℕ} (i : Fin n) : IsTournament (ladderRel (n := n) i) :=
  isTournament_flipDesc (ladderFlip n i.val) (ladderFlip_symm n i.val)

lemma ladderRel_of_lt {n : ℕ} {i u v : Fin n}
    (hlt : u.val < v.val) (hf : ladderFlip n i.val u.val v.val = true) :
    ladderRel i u v := by
  unfold ladderRel flipDescTournament
  rw [hf]
  exact hlt

lemma ladderRel_of_gt {n : ℕ} {i u v : Fin n}
    (hgt : v.val < u.val) (hf : ladderFlip n i.val u.val v.val = false) :
    ladderRel i u v := by
  unfold ladderRel flipDescTournament
  rw [hf]
  exact hgt

lemma ladderFlip_of_lt {n : ℕ} {i u v : Fin n}
    (hrel : ladderRel i u v) (hlt : u.val < v.val) :
    ladderFlip n i.val u.val v.val = true := by
  unfold ladderRel flipDescTournament at hrel
  cases hf : ladderFlip n i.val u.val v.val
  · rw [hf] at hrel
    dsimp at hrel
    omega
  · rfl

end RainbowTournaments

end

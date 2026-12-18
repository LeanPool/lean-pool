/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Blocks
public import LeanPool.OrdinaryChowla.Entropy.ComplexAverage

/-! # Wave inputs for a single raising step

The wave set can be given on all integer arguments. Restricting to the
naturals supplies the class used by `Levels.Waves`. The two quantitative
inputs are a finite net for individual waves and approximation of averages
of prime progressions by words of the same cost.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Raise

open Levels Entropy.Row

/-- An integer-indexed family, allowing interval restrictions and positive
affine reparametrization, including translations of either sign. -/
structure IntegerWaves where
  /-- Basic test words indexed by all integers. -/
  atoms : Set (ℤ → ℂ)
  zero : (0 : ℤ → ℂ) ∈ atoms
  neg {a : ℤ → ℂ} : a ∈ atoms → -a ∈ atoms
  restrict {a : ℤ → ℂ} (l u : ℤ) : a ∈ atoms →
    (fun n => if l < n ∧ n ≤ u then a n else 0) ∈ atoms
  affine {a : ℤ → ℂ} (u : ℤ) (p : ℕ) : 0 < p → a ∈ atoms →
    (fun n => a (u + p * n)) ∈ atoms
  bound {a : ℤ → ℂ} : a ∈ atoms → ∀ n, ‖a n‖ ≤ 1

/-- Restrict the integer-indexed family to the coordinate set of the walk. -/
def IntegerWaves.toWaves (W : IntegerWaves) : Waves where
  atoms := {a | ∃ b ∈ W.atoms, a = fun n : ℕ => b n}
  zero := ⟨0, W.zero, rfl⟩
  neg := by
    rintro a ⟨b, hb, rfl⟩
    exact ⟨-b, W.neg hb, rfl⟩
  restrict := by
    rintro a l u ⟨b, hb, rfl⟩
    refine ⟨_, W.restrict l u hb, ?_⟩
    funext n
    simp [cut]
  dilate_mem := by
    rintro a p hp ⟨b, hb, rfl⟩
    refine ⟨_, W.affine 0 p hp hb, ?_⟩
    funext n
    simp [dilate]
  bound := by
    rintro a ⟨b, hb, rfl⟩ n
    exact W.bound hb _

/-- Read a word starting from a specified absolute coordinate. -/
def read (u : ℕ) (a : Word) : Word := fun n => a (u + n)

/-- Place the zero-indexed local word on the aligned interval `(u,u+h]`. -/
def plant (u h : ℕ) (a : Word) : Word :=
  fun n => if u < n ∧ n ≤ u + h then a (n - u - 1) else 0

/-- The two coordinate changes used when moving to and from local blocks. -/
structure Relative (W : Waves) : Prop where
  read_mem {a : Word} (u : ℕ) : a ∈ W.atoms → read u a ∈ W.atoms
  plant_mem {a : Word} (u h : ℕ) : a ∈ W.atoms → plant u h a ∈ W.atoms

lemma IntegerWaves.relative (W : IntegerWaves) : Relative W.toWaves where
  read_mem := by
    rintro a u ⟨b, hb, rfl⟩
    refine ⟨_, W.affine u 1 (by decide) hb, ?_⟩
    funext n
    simp [read]
  plant_mem := by
    rintro a u h ⟨b, hb, rfl⟩
    refine ⟨_, W.restrict u (u + h) (W.affine (-(u : ℤ) - 1) 1 (by decide) hb), ?_⟩
    funext n
    simp only [plant, Nat.cast_one, one_mul]
    split
    · rename_i hi
      rw [ite_eq_left (by omega : (u : ℤ) < n ∧ (n : ℤ) ≤ (u : ℤ) + h)]
      congr 1
      omega
    · rw [ite_eq_right (by omega : ¬ ((u : ℤ) < n ∧ (n : ℤ) ≤ (u : ℤ) + h))]

/-- A common dictionary for individual waves on a zero-based `h`-block. -/
def AtomNet (W : Waves) (h : ℕ) (η L : ℝ) : Prop :=
  ∃ D : Finset Word, D.Nonempty ∧ Real.log D.card ≤ L ∧
    (∀ d ∈ D, d ∈ W.atoms) ∧
    ∀ a ∈ W.atoms, ∃ d ∈ D, ∀ t < h, ‖d t - a t‖ ≤ η

/-- Common dictionary for the whole hull at a given cost. This will be
deduced from the net of individual waves. -/
def HullNet (W : Waves) (h : ℕ) (K η L : ℝ) : Prop :=
  ∃ D : Finset Word, D.Nonempty ∧ Real.log D.card ≤ L ∧
    (∀ d ∈ D, W.Scaled K d) ∧
    ∀ a : Word, W.Scaled K a → ∃ d ∈ D, ∀ t < h, ‖d t - a t‖ ≤ η

/-- The restriction to each residue progression has cost at most `K`,
independently of all other progressions. -/
def LocalRows (W : Waves) (P : Finset ℕ) (N : ℕ) (K : ℝ)
    (v : ∀ _p : P, Fin N → ℂ) : Prop :=
  ∀ (p : P) (b : Fin p.val), ∃ a : Word, W.Scaled K a ∧
    ∀ n : Fin N, n.val % p.val = b.val → v p n = a (n.val / p.val)

/-- The weighted prime-row approximation input of Part D, with normalized
L² error at most `K * η` after scaling. -/
def Approximation (W : Waves) (P : Finset ℕ) (N : ℕ) (η : ℝ) : Prop :=
  ∀ {K : ℝ}, 0 < K → ∀ (v : ∀ _p : P, Fin N → ℂ), LocalRows W P N K v →
    ∃ c : Word, W.Scaled K c ∧
      energy (fun n : Fin N => c n.val - cav (fun p : P => Band.weight P p.val)
        (fun p => v p n)) ≤ (K * η) ^ 2

end Chowla.Raise

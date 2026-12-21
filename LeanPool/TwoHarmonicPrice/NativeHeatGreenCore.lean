/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Lean.Elab.Tactic.Grind
public import Init.Grind.Ring

/-! # Algebra of finite-coordinate sums and symmetric energy -/

@[expose] public section

namespace C201.AppendixB.Path

/-- A coordinate sum in the fixed native dimension. -/
def coordinateTotal {R : Type} [Lean.Grind.CommRing R] (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | k + 1 => coordinateTotal k f + f k

/-- A finite coordinate total distributes over addition. -/
theorem coordinateTotal_add {R : Type} [Lean.Grind.CommRing R] (n : Nat) (f g : Nat → R) :
    coordinateTotal n (fun i => f i + g i) = coordinateTotal n f + coordinateTotal n g := by
  induction n with
  | zero =>
    simp only [coordinateTotal]
    grind
  | succ n h =>
    simp only [coordinateTotal, h]
    grind

/-- A constant test value can be taken through the whole coordinate sum. -/
theorem coordinateTotal_mul {R : Type} [Lean.Grind.CommRing R] (n : Nat) (a : R)
    (f : Nat → R) : coordinateTotal n (fun i => a * f i) = a * coordinateTotal n f := by
  induction n with
  | zero =>
    simp only [coordinateTotal]
    grind
  | succ n h =>
    simp only [coordinateTotal, h]
    grind

/-- Genuine finite tensor sums may be transposed without assumptions on
the entries or their mixed signs. -/
theorem coordinateTotal_swap {R : Type} [Lean.Grind.CommRing R] (m n : Nat)
    (F : Nat → Nat → R) :
    coordinateTotal m (fun i => coordinateTotal n (F i)) =
      coordinateTotal n (fun j => coordinateTotal m (fun i => F i j)) := by
  induction m with
  |
    zero =>
    have h : coordinateTotal n (fun _ => (0 : R)) = 0 := by
      induction n with
      | zero => rfl
      | succ k ih =>
        simp only [coordinateTotal, ih]
        grind
    simp only [coordinateTotal]
    exact h.symm
  | succ m
    ih =>
    change
      coordinateTotal m (fun i => coordinateTotal n (F i)) + coordinateTotal n (F m) =
        coordinateTotal n (fun j => coordinateTotal m (fun i => F i j) + F m j)
    rw [coordinateTotal_add, ih]

/-- The symmetric diffusion energy of the physical finite tensor. -/
def nativeGreenEnergy {R : Type} [Lean.Grind.CommRing R] (d : Nat) (M : Nat → Nat → R)
    (f g : Nat → R) : R :=
  coordinateTotal d (fun i => coordinateTotal d (fun j => f i * M i j * g j))

/-- The native diffusion form is symmetric, including fully nondiagonal
mobility; the result does not presume simultaneous diagonalization. -/
theorem nativeGreen_energy_symm {R : Type} [Lean.Grind.CommRing R] (d : Nat)
    (M : Nat → Nat → R) (f g : Nat → R) (sym : ∀ i j, M i j = M j i) :
    nativeGreenEnergy d M f g = nativeGreenEnergy d M g f := by
  unfold nativeGreenEnergy
  rw [coordinateTotal_swap]
  congr 1
  funext i
  congr 1
  funext j
  rw [sym j i]
  grind

end C201.AppendixB.Path

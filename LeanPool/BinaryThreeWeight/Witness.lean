/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.BinaryThreeWeight.Solution
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A full-support example one dimension below the search. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Example8

/-- The eight binary message coordinates of the example. -/
abbrev Message := Fin 8 → ZMod 2

/-- The eight explicit generator rows of the example. -/
def rows : Fin 8 → Word :=
  ![![0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,1,1,1,1,1,1,0,0,0,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,
      0,0,0],
    ![0,0,0,1,1,1,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,1,1,1,
        0,0,0],
    ![1,0,1,1,0,1,1,0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,0,0,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,1,0,1,
        1,0,1],
    ![0,1,1,0,1,1,0,1,1,0,0,0,0,0,0,0,1,1,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,1,1,
        0,1,1],
    ![0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,1,1,1,0,1,0,1,1,0,1,0,0,0,1,0,1,0,0,0,1,0,1,1,0,1,0,1,1,
        0,1,1],
    ![0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,1,0,1,0,1,0,1,1,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,1,1,1,1,0,
        1,1,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,1,1,0,1,1,1,1,0,1,1,0,1,0,1,1,0,1,
        1,0,1],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,1,1,1,1,0,1,1,0,1,0,1,1,0,1,0,1,1,0,1,1,
        0,1,1]]

/-- The linear combination of the eight rows with message bits as coefficients. -/
def encode (x : Message) : Word :=
  x 0 • rows 0 + x 1 • rows 1 + x 2 • rows 2 + x 3 • rows 3 +
  x 4 • rows 4 + x 5 • rows 5 + x 6 • rows 6 + x 7 • rows 7

/-- The encoding map as a binary linear map. -/
def generator : Message →ₗ[ZMod 2] Word where
  toFun := encode
  map_add' x y := by
    simp only [encode, Pi.add_apply, add_smul]
    ac_rfl
  map_smul' a x := by simp only [encode, Pi.smul_apply, smul_add, smul_assoc, RingHom.id_apply]

/-- Advance one position cyclically within each consecutive triple. -/
def step (i : Position) : Position :=
  ⟨3 * (i.val / 3) + (i.val + 1) % 3, by omega⟩

/-- The coordinate permutation rotating each consecutive triple. -/
def rotation : Equiv.Perm Position where
  toFun := step
  invFun := fun i => step (step i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The message transformation corresponding to one coordinate rotation. -/
def next (x : Message) : Message :=
  ![x 0, x 1, x 3, x 2 + x 3, x 5, x 4 + x 5, x 7, x 6 + x 7]

/-- The required weight condition for one message. -/
private abbrev WeightOK (x : Message) : Prop :=
  x ≠ 0 → weight (encode x) = 20 ∨ weight (encode x) = 24 ∨ weight (encode x) = 28

/-- Fix the first four coordinates and check all sixteen remaining choices. -/
private abbrev Block (a b c d : ZMod 2) : Prop :=
  ∀ e f g h : ZMod 2, WeightOK ![a, b, c, d, e, f, g, h]

-- Separate kernel checks keep the reduction of each weight table local.
private theorem block0000 : Block 0 0 0 0 := by decide +kernel
private theorem block0001 : Block 0 0 0 1 := by decide +kernel
private theorem block0010 : Block 0 0 1 0 := by decide +kernel
private theorem block0011 : Block 0 0 1 1 := by decide +kernel
private theorem block0100 : Block 0 1 0 0 := by decide +kernel
private theorem block0101 : Block 0 1 0 1 := by decide +kernel
private theorem block0110 : Block 0 1 1 0 := by decide +kernel
private theorem block0111 : Block 0 1 1 1 := by decide +kernel
private theorem block1000 : Block 1 0 0 0 := by decide +kernel
private theorem block1001 : Block 1 0 0 1 := by decide +kernel
private theorem block1010 : Block 1 0 1 0 := by decide +kernel
private theorem block1011 : Block 1 0 1 1 := by decide +kernel
private theorem block1100 : Block 1 1 0 0 := by decide +kernel
private theorem block1101 : Block 1 1 0 1 := by decide +kernel
private theorem block1110 : Block 1 1 1 0 := by decide +kernel
private theorem block1111 : Block 1 1 1 1 := by decide +kernel

private theorem bothBits (P : ZMod 2 → Prop) (h₀ : P 0) (h₁ : P 1) : ∀ a, P a := by
  intro a
  have casesBit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide +kernel
  rcases casesBit a with rfl | rfl
  · exact h₀
  · exact h₁

private theorem checked : ∀ a b c d : ZMod 2, Block a b c d := by
  refine bothBits _ ?_ ?_ <;> refine bothBits _ ?_ ?_ <;> refine bothBits _ ?_ ?_
  · exact bothBits (Block 0 0 0) block0000 block0001
  · exact bothBits (Block 0 0 1) block0010 block0011
  · exact bothBits (Block 0 1 0) block0100 block0101
  · exact bothBits (Block 0 1 1) block0110 block0111
  · exact bothBits (Block 1 0 0) block1000 block1001
  · exact bothBits (Block 1 0 1) block1010 block1011
  · exact bothBits (Block 1 1 0) block1100 block1101
  · exact bothBits (Block 1 1 1) block1110 block1111

private theorem weights : ∀ x : Message, x ≠ 0 →
    weight (encode x) = 20 ∨ weight (encode x) = 24 ∨ weight (encode x) = 28 := by
  intro x
  have e : ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] = x := by
    funext i
    fin_cases i <;> rfl
  have h := checked (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  rw [e] at h
  exact h

-- Each rotating row pair transforms by the same two-by-two binary matrix.
private theorem rowRotation : ∀ i : Position,
    rows 0 (step i) = rows 0 i ∧ rows 1 (step i) = rows 1 i ∧
    rows 2 (step i) = rows 3 i ∧ rows 3 (step i) = rows 2 i + rows 3 i ∧
    rows 4 (step i) = rows 5 i ∧ rows 5 (step i) = rows 4 i + rows 5 i ∧
    rows 6 (step i) = rows 7 i ∧ rows 7 (step i) = rows 6 i + rows 7 i := by
  decide +kernel

private theorem rotates : ∀ x : Message, (fun i => encode x (step i)) = encode (next x) := by
  intro x
  funext i
  obtain ⟨r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := rowRotation i
  change x 0 • rows 0 (step i) + x 1 • rows 1 (step i) +
    x 2 • rows 2 (step i) + x 3 • rows 3 (step i) +
    x 4 • rows 4 (step i) + x 5 • rows 5 (step i) +
    x 6 • rows 6 (step i) + x 7 • rows 7 (step i) =
    x 0 • rows 0 i + x 1 • rows 1 i +
    x 3 • rows 2 i + (x 2 + x 3) • rows 3 i +
    x 5 • rows 4 i + (x 4 + x 5) • rows 5 i +
    x 7 • rows 6 i + (x 6 + x 7) • rows 7 i
  rw [r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇]
  simp only [smul_eq_mul]
  ring

private theorem inj : Function.Injective generator := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have w := weights x h
  change encode x = 0 at hx
  simp [hx, weight, hammingNorm] at w

theorem example_spec :
    Module.finrank (ZMod 2) generator.range = 8 ∧ FullSupport generator.range ∧
    AllowedWeights generator.range ∧ Preserves generator.range rotation ∧
    (∀ i, rotation (rotation (rotation i)) = i) ∧ (∀ i, rotation i ≠ i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun]
  · have h : ∀ i : Position, ∃ t : Fin 8, rows t i ≠ 0 := by decide +kernel
    have unit : ∀ t : Fin 8, encode (fun j => if t = j then 1 else 0) = rows t := by
      decide +kernel
    intro i
    obtain ⟨t, ht⟩ := h i
    exact ⟨⟨rows t, (fun j => if t = j then 1 else 0), unit t⟩, ht⟩
  · rintro ⟨_, x, rfl⟩ h
    exact weights x (by intro he; subst x; exact h (Subtype.ext (map_zero _)))
  · rintro ⟨_, x, rfl⟩
    exact ⟨next x, (rotates x).symm⟩
  · exact show ∀ i, step (step (step i)) = i by decide +kernel
  · exact show ∀ i, step i ≠ i by decide +kernel

theorem example_exists : ∃ (C : Code) (p : Equiv.Perm Position),
    Module.finrank (ZMod 2) C = 8 ∧ FullSupport C ∧ AllowedWeights C ∧
    Preserves C p ∧ (∀ i, p (p (p i)) = i) ∧ (∀ i, p i ≠ i) := by
  exact ⟨_, _, example_spec⟩

end LeanPool.BinaryThreeWeight.Example8

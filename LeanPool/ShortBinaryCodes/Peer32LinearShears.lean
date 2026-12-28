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

public import LeanPool.ShortBinaryCodes.Peer32Generators
public import LeanPool.ShortBinaryCodes.Hyper32Iso

/-! Elementary shears from the two cyclic actions on the coordinates. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32 Group32 Sharp32 Hyper32
noncomputable section

namespace Linear

open scoped Classical in
/-- Add bit i to bit j, with the diagonal interpreted as the identity. -/
def toggle (i j : Fin 5) (x : I) : I :=
  if i ≠ j ∧ x.val.testBit i.val then x ^^^ (2 ^ j.val : I) else x

/-- Coordinate permutation induced by the elementary bit operation `toggle`. -/
def shear (i j : Fin 5) : P :=
  let inv : ∀ a b : Fin 5, ∀ x : I, toggle a b (toggle a b x) = x := by decide +kernel
  ⟨toggle i j, toggle i j, inv i j, inv i j⟩

/-- The second 31-cycle in the chart of the first parent. -/
def mate : P := matchPerm⁻¹ * R * matchPerm

open scoped Classical in
/-- Words in the two 31-cycles. Every identity is checked on all points. -/
theorem initial (G : Subgroup P) (r : R ∈ G) (s : mate ∈ G) :
    ∀ i : Fin 5, shear i (i+1) ∈ G := by
  have h0 : shear 0 1 ∈ G := by
    have word : shear 0 1 =
        R ^ (22 : ℕ) * mate ^ (26 : ℕ) * R ^ (16 : ℕ) * mate ^ (28 : ℕ) := by
      apply Equiv.Perm.ext
      decide +kernel
    rw [word]
    exact (G.mul_mem (G.mul_mem (G.mul_mem
        (G.pow_mem r 22)
        (G.pow_mem s 26)) (G.pow_mem r 16))
        (G.pow_mem s 28))
  have h1 : shear 1 2 ∈ G := by
    have word : shear 1 2 =
        R ^ (1 : ℕ) * mate ^ (3 : ℕ) * R ^ (15 : ℕ) * mate ^ (5 : ℕ) * R ^ (8 : ℕ) := by
      apply Equiv.Perm.ext
      decide +kernel
    rw [word]
    exact (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem
        (G.pow_mem r 1)
        (G.pow_mem s 3)) (G.pow_mem r 15))
        (G.pow_mem s 5)) (G.pow_mem r 8))
  have h2 : shear 2 3 ∈ G := by
    have word : shear 2 3 =
        R ^ (8 : ℕ) * mate ^ (5 : ℕ) * R ^ (4 : ℕ) * mate ^ (2 : ℕ) * R ^ (17 : ℕ) := by
      apply Equiv.Perm.ext
      decide +kernel
    rw [word]
    exact (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem
        (G.pow_mem r 8)
        (G.pow_mem s 5)) (G.pow_mem r 4))
        (G.pow_mem s 2)) (G.pow_mem r 17))
  have h3 : shear 3 4 ∈ G := by
    have word : shear 3 4 =
        R ^ (9 : ℕ) * mate ^ (5 : ℕ) * R ^ (4 : ℕ) * mate ^ (2 : ℕ) * R ^ (16 : ℕ) := by
      apply Equiv.Perm.ext
      decide +kernel
    rw [word]
    exact (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem
        (G.pow_mem r 9)
        (G.pow_mem s 5)) (G.pow_mem r 4))
        (G.pow_mem s 2)) (G.pow_mem r 16))
  have h4 : shear 4 0 ∈ G := by
    have word : shear 4 0 =
        R ^ (11 : ℕ) * mate ^ (23 : ℕ) * R ^ (19 : ℕ) * mate ^ (23 : ℕ) * R ^ (8 : ℕ) := by
      apply Equiv.Perm.ext
      decide +kernel
    rw [word]
    exact (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem
        (G.pow_mem r 11)
        (G.pow_mem s 23)) (G.pow_mem r 19))
        (G.pow_mem s 23)) (G.pow_mem r 8))
  intro i
  rcases (by decide +kernel : ∀ a : Fin 5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4)
    i with rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

open scoped Classical in
private theorem longer (G : Subgroup P) (k : Fin 5) (hk : k ≠ 0) (hl : k ≠ 4)
    (forward : ∀ i : Fin 5, shear i (i + 1) ∈ G)
    (prev : ∀ i : Fin 5, shear i (i + k) ∈ G) :
    ∀ i : Fin 5, shear i (i+(k+1)) ∈ G := by
  have commutator : ∀ a b : Fin 5, b ≠ 0 → b ≠ 4 → ∀ x : I,
      shear a (a+(b+1)) x =
      ((shear a (a+b) * shear (a+b) (a+b+1)) * (shear a (a+b) * shear (a+b) (a+b+1))) x := by
    decide +kernel
  intro i
  have h := G.mul_mem (prev i) (forward (i+k))
  rw [Equiv.Perm.ext (commutator i k hk hl)]
  exact G.mul_mem h h

open scoped Classical in
theorem elementary (G : Subgroup P) (r : R ∈ G) (s : mate ∈ G) (i j : Fin 5) :
    shear i j ∈ G := by
  have h1 := initial G r s
  have h2 := longer G 1 (by decide) (by decide) h1 h1
  have h3 := longer G 2 (by decide) (by decide) h1 h2
  have h4 := longer G 3 (by decide) (by decide) h1 h3
  rcases (by decide +kernel : ∀ a b : Fin 5, b = a ∨ b = a+1 ∨ b = a+2 ∨ b = a+3 ∨ b = a+4)
    i j with hij|rfl|rfl|rfl|rfl
  · subst j
    have e : shear i i = 1 := by
      apply Equiv.Perm.ext
      intro x
      change toggle i i x = x
      simp [toggle]
    rw [e]; exact G.one_mem
  · exact h1 i
  · exact h2 i
  · exact h3 i
  · exact h4 i

end Linear

end
end LeanPool.ShortBinaryCodes.General.Peer32

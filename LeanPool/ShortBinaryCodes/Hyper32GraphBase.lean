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

public import LeanPool.ShortBinaryCodes.Aut32Invariant

/-! A coordinate permutation must preserve repeated pair sums. We use the indices
of the columns, so two equal columns still give two different positions. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32.Graph
open Finset Sep32
open Group32 (I link total total_eq common)

/-- An ordered family of ten binary rows, without an independence assumption. -/
abbrev Basis := Fin 10 → W
/-- A ten-entry binary column packed into a bit vector. -/
abbrev Col := BitVec 10
/-- One packed column at each labelled coordinate. -/
abbrev Matrix := I → Col
/-- A graph on the coordinates, represented by one adjacency mask per vertex. -/
abbrev Edges := I → ℕ

/-- The binary span of the ten rows. -/
def rowSpace (A : Basis) : Space 32 := Submodule.span (ZMod 2) (Set.range A)

/-- The four indicated coordinates sum to zero on every codeword. -/
def Equation (C : Space 32) (i j k l : I) : Prop :=
  ∀ w ∈ C, w i + w j + w k = w l

/-- The first condition says that the columns differ. The other pair may
share one index with the first pair if a column occurs more than once. -/
def Adjacent (C : Space 32) (i j : I) : Prop :=
  (¬ Equation C i j j j) ∧ ∃ k : I, k ≠ i ∧ k ≠ j ∧ ∃ l : I, Equation C i j k l

/-- The adjacency masks realize the repeated pair-sum relation of the code. -/
def Models (C : Space 32) (G : Edges) : Prop :=
  ∀ i j, link G i j = true ↔ Adjacent C i j

variable {C : Space 32} {p : P} {i j k l : I}

theorem Equation.map (h : p ∈ isometries C) (g : Equation C i j k l) :
    Equation C (p i) (p j) (p k) (p l) :=
  fun w hw => g _ ((h w).mp hw)

theorem Equation.map_iff (h : p ∈ isometries C) :
    Equation C (p i) (p j) (p k) (p l) ↔ Equation C i j k l := by
  refine ⟨fun g => ?_, Equation.map h⟩
  simpa using Equation.map ((isometries C).inv_mem h) g

theorem Adjacent.map (h : p ∈ isometries C) (g : Adjacent C i j) :
    Adjacent C (p i) (p j) := by
  obtain ⟨ne,k,hi,hj,l,hkl⟩ := g
  exact ⟨mt (Equation.map_iff h).mp ne,p k,p.injective.ne hi,p.injective.ne hj,p l,
    Equation.map h hkl⟩

theorem link_eq {G : Edges} (e : Models C G) (h : p ∈ isometries C) (i j : I) :
    link G (p i) (p j) = link G i j := by
  apply Bool.eq_iff_iff.mpr
  rw [e,e]
  refine ⟨fun g => ?_,Adjacent.map h⟩
  simpa using Adjacent.map ((isometries C).inv_mem h) g

/-- Each bit of a packed column agrees with its generator entry. -/
abbrev Packed (A : Basis) (c : Matrix) :=
  ∀ r i, A r i = if (c i).getLsbD r.val then 1 else 0

/-- Interpret a Boolean as a binary field element. -/
private def asBit (x : Bool) : ZMod 2 := if x then 1 else 0

private theorem bit_add (x y : Bool) : asBit (x ^^ y) = asBit x + asBit y := by
  revert x y
  decide

theorem equation_iff {A : Basis} {c : Matrix} (ok : Packed A c) (i j k l : I) :
    Equation (rowSpace A) i j k l ↔ c i ^^^ c j ^^^ c k = c l := by
  have row (r : Fin 10) :
      A r i + A r j + A r k = A r l ↔
      (c i ^^^ c j ^^^ c k).getLsbD r.val = (c l).getLsbD r.val := by
    have inj (x y : Bool) : asBit x = asBit y ↔ x = y :=
      (by decide : ∀ u v : Bool, asBit u = asBit v ↔ u = v) x y
    rw [← inj]
    have rep (x : I) : A r x = asBit ((c x).getLsbD r.val) := ok r x
    simp only [BitVec.getLsbD_xor,bit_add,rep]
  constructor
  · intro h
    exact BitVec.eq_of_getLsbD_eq fun r hr =>
      (row ⟨r,hr⟩).mp (h _ (Submodule.subset_span ⟨_,rfl⟩))
  intro eq w hw
  induction hw using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨r,rfl⟩ := hm
    exact (row r).mpr (by rw [eq])
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply]
    calc
      _ = (x i + x j + x k) + (y i + y j + y k) := by ac_rfl
      _ = _ := by rw [hx, hy]
  | smul z x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hx]

/-- Every true bit has a preimage, including when the columns repeat. -/
abbrev ImageTest (c : Matrix) (m : ℕ) :=
  (∀ i : I, m.testBit (c i).toNat = true) ∧
  ∀ t : Fin 1024, m.testBit t.val = true → ∃ i : I, (c i).toNat = t.val

theorem image_iff {c : Matrix} {m : ℕ} (ok : ImageTest c m) (v : Col) :
    m.testBit v.toNat = true ↔ ∃ i : I, v = c i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := ok.2 ⟨v.toNat,v.isLt⟩ h
    exact ⟨i,BitVec.eq_of_toNat_eq hi.symm⟩
  · rintro ⟨i,rfl⟩
    exact ok.1 i

/-- Test adjacency on the packed columns using the column membership mask. -/
abbrev GraphTest (G : Edges) (c : Matrix) (m : ℕ) :=
  ∀ i j, link G i j = true ↔ c i ≠ c j ∧ ∃ k : I,
    k ≠ i ∧ k ≠ j ∧ m.testBit (c i ^^^ c j ^^^ c k).toNat = true

theorem models {A : Basis} {G : Edges} {c : Matrix} {m : ℕ}
    (ok : Packed A c) (im : ImageTest c m) (test : GraphTest G c m) :
    Models (rowSpace A) G := by
  intro i j
  rw [test i j,Adjacent,equation_iff ok,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  simp only [image_iff im,equation_iff ok,ne_eq]

/-- A single additional column relation separates the two candidates
for the image of coordinate 5 after 0 and 2 have been fixed. -/
abbrev AsymmetryTest (c : Matrix) :=
  c 0 ^^^ c 2 ^^^ c 26 = c 24 ∧ ∀ j : I, c 0 ^^^ c 2 ^^^ c 5 ≠ c j

/-- An automorphism fixing positions 0 and 2 cannot send position 5 to 26. -/
def Asymmetry (C : Space 32) : Prop :=
  ∀ p ∈ isometries C, p 0 = 0 → p 2 = 2 → p 5 ≠ 26

theorem asymmetric {A : Basis} {c : Matrix} (ok : Packed A c) (g : AsymmetryTest c) :
    Asymmetry (rowSpace A) := by
  intro p hp h0 h2 h5
  apply g.2 (p.symm 24)
  apply (equation_iff ok _ _ _ _).mp
  apply (Equation.map_iff hp).mp
  rw [h0,h2,h5,p.apply_symm_apply]
  exact (equation_iff ok _ _ _ _).mpr g.1

end LeanPool.ShortBinaryCodes.General.Hyper32.Graph

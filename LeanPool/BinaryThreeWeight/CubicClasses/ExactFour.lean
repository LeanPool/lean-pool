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

public import LeanPool.BinaryThreeWeight.CubicClasses.Good0
public import LeanPool.BinaryThreeWeight.CubicClasses.Good1
public import LeanPool.BinaryThreeWeight.CubicClasses.Good4
public import LeanPool.BinaryThreeWeight.CubicClasses.Good5

/-! Exactly four affine classes at signed sum -184 on nine binary coordinates. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Finset

/-- Indices of the four representatives among the eight recorded polynomials. -/
def catalog : Finset (Fin 8) := {0,1,4,5}

theorem catalog_mem (i : Fin 8) : i ∈ catalog ↔ topFour i := by
  simp [catalog,topFour]

/-- Walsh score assigned to each catalogue index, with default value 323. -/
def label (i : Fin 8) : ℕ :=
  if i=0 then 303 else if i=1 then 343 else if i=4 then 301 else 323

theorem label_inj : ∀ i j : Fin 8, i ∈ catalog → j ∈ catalog →
    label i=label j → i=j := by decide +kernel

/-- Each listed sign is admissible and realizes its assigned Walsh score. -/
theorem entries {i : Fin 8} (h : i ∈ catalog) :
    admissible (representative i) ∧ score (representative i)=label i := by
  rcases (catalog_mem i).mp h with rfl|rfl|rfl|rfl
  · exact ⟨good0,score0⟩
  · exact ⟨good1,score1⟩
  · exact ⟨good4,score4⟩
  · exact ⟨good5,score5⟩

/-- There is an invertible affine change of input taking the sign to entry i. -/
def represents (g : V → ℤ) (i : Fin 8) : Prop :=
  ∃ (e : Unrestricted.Change) (a : V), ∀ x, g (e (x+a))=representative i x

theorem carries_label {g : V → ℤ} {i : Fin 8}
    (hi : i ∈ catalog) (h : represents g i) : score g=label i := by
  obtain ⟨e,a,h⟩ := h
  exact (score_eq e a h).trans (entries hi).2

/-- Affine equivalence between two catalogue entries forces equal indices. -/
theorem separated {i j : Fin 8} (hi : i ∈ catalog) (hj : j ∈ catalog)
    (eq : represents (representative i) j) : i=j :=
  label_inj i j hi hj ((entries hi).2.symm.trans (carries_label hj eq))

/-- Exactly four admissible affine classes occur. Each admissible sign has a unique catalogue
index. The affine witness need not be unique. -/
theorem exact_classification :
    catalog.card=4 ∧
    (∀ i ∈ catalog, admissible (representative i)) ∧
    ∀ g : V → ℤ, admissible g → ∃! i, i ∈ catalog ∧ represents g i := by
  refine ⟨by decide +kernel,fun _ h => (entries h).1,?_⟩
  rintro g ⟨s,q,t⟩
  obtain ⟨i,e,a,hi,eq⟩ := four_covered g s q t
  have m := (catalog_mem i).mpr hi
  have r : represents g i := ⟨e,a,eq⟩
  refine ⟨i,⟨m,r⟩,?_⟩
  rintro j ⟨mj,rj⟩
  exact label_inj j i mj m ((carries_label mj rj).symm.trans (carries_label m r))

end LeanPool.BinaryThreeWeight.Unrestricted.Four

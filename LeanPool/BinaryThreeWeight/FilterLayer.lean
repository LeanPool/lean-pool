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

public import LeanPool.BinaryThreeWeight.QuadProject
public import LeanPool.BinaryThreeWeight.PointCode
import Mathlib.Tactic.FinCases

/-! Every ordered layer of a candidate survives the concrete list tests.
The tests do not have to accept only real layers. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
open Finset Anchor Grid

open scoped Classical in
/-- The list enumerates the encoded points of `S` without duplicates. -/
def Presents (S : Finset Point) (L : List ℕ) :=
  L.Nodup ∧ S.image value = L.toFinset

open scoped Classical in
theorem Presents.encode {S : Finset Point} {L : List ℕ} (h : Presents S L) : Encodes S L := by
  intro z
  rw [fourier,sum_image_list h.1 h.2]
  apply sum_congr rfl
  intro v _
  exact chi_eq v z

open scoped Classical in
theorem by_perm {S : Finset Point} {vs : List Point} (h : vs.Perm S.toList) :
    Presents S (vs.map value) := by
  refine ⟨(h.nodup_iff.mpr S.nodup_toList).map injective_value,?_⟩
  ext x
  simp [h.mem_iff]

open scoped Classical in
theorem separated {s : ℤ} {P : Prefix} (c : Candidate s P) {b : Tag} (hb : small b)
    {L : List ℕ} (h : Presents (P b) L) (x y : ℕ) (hx : x ∈ L) (hy : y ∈ L) :
    far x y = true := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (h.2.symm ▸ List.mem_toFinset.mpr hx : x ∈ (P b).image value)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (h.2.symm ▸ List.mem_toFinset.mpr hy : y ∈ (P b).image value)
  rw [far,← value_add]
  have check : ∀ n : Anchor.Word, (4295033110 : ℕ).testBit n.val →
      ∃ j : Fin 6, n.val = value (LinearMap.proj j) := by decide +kernel
  by_contra bad
  have f : (4295033110 : ℕ).testBit (value (u+v)) = true := by simpa using bad
  obtain ⟨j,hj⟩ := check ⟨_,value_lt (u+v)⟩ f
  exact c.units b hb _ hu _ hv j (injective_value hj)

/-- Check that both sign sums vanish and the list has distinct, pairwise separated entries. -/
def eligible (xs : List ℕ) :=
  decide ((xs.map (light 1)).sum = 0) && decide ((xs.map (light 2)).sum = 0) &&
  decide xs.Nodup && xs.all fun x => xs.all (far x)

theorem keep {s : ℤ} {P : Prefix} (c : Candidate s P) {b : Tag} (hb : small b)
    {L : List ℕ} (h : Presents (P b) L) : eligible L = true := by
  have bal (a : J) (ha : a = 1 ∨ a = 2) : (L.map (light a)).sum = 0 := by
    rw [sum_image_list h.1 h.2]
    simp_rw [← light_value _ ha]
    exact balance c b hb _ ha
  simp only [eligible,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨⟨bal 1 (.inl rfl),bal 2 (.inr rfl)⟩,h.1⟩,fun x hx y hy => separated c hb h x y hx hy⟩

open scoped Classical in
/-- The eligible anchored lists for block `i` and chart data `L`. -/
def pool (i : Block) (L : List ℕ) := (anchored4 i L).filter eligible

theorem small_lab (i : Block) : small (label i) := by
  fin_cases i
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check

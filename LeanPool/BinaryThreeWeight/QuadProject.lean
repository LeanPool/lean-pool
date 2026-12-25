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

public import LeanPool.BinaryThreeWeight.QuadAnchor
public import LeanPool.BinaryThreeWeight.Centre
import all LeanPool.BinaryThreeWeight.Moments

/-! Project any explicitly listed origin layer.  The only constraint on
the supplied list is equality with the image of the actual zero layer,
together with absence of repetitions, checked at the call site. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
open Finset Anchor

/-- Read two-bit block `j` from the encoded point `n`. -/
def blockAt (j : Block) (n : ℕ) : J := ⟨(n >>> (2*j.val)) % 4, by omega⟩

theorem block_eq (v : Point) (j : Block) : blockAt j (value v) = atBlock j v := by
  obtain ⟨n,rfl⟩ := onto_pt v
  rw [value_pt]
  revert j n
  decide +kernel

open scoped Classical in
/-- Table of cell multiplicities after omitting block `i`. -/
def projectList (L : List ℕ) (i : Block) : Table :=
  fun x y => (L.map fun n => if x = blockAt (left i) n then
    (if y = blockAt (right i) n then (1:ℤ) else 0) else 0).sum

/-- Half the character sum of the two retained blocks at equal frequencies. -/
def harmonic (L : List ℕ) (i : Block) (a : J) : ℤ :=
  (L.map fun n => χ a (blockAt (left i) n) * χ a (blockAt (right i) n)).sum / 2

open scoped Classical in
theorem sum_image_list {S : Finset Point} {L : List ℕ} (nd : L.Nodup)
    (im : S.image value = L.toFinset) (f : ℕ → ℤ) :
    (L.map f).sum = ∑ v ∈ S, f (value v) := by
  rw [← sum_image injective_value.injOn, im, List.sum_toFinset _ nd]

open scoped Classical in
theorem projection_eq {S : Finset Point} {L : List ℕ} (nd : L.Nodup)
    (im : S.image value = L.toFinset) (i : Block) : projectList L i = table i S := by
  funext x y
  simp only [projectList,table,sum_image_list nd im,block_eq]

open scoped Classical in
theorem harmonic_eq {P : Prefix} {L : List ℕ} (nd : L.Nodup)
    (im : (P 0).image value = L.toFinset) (i : Block) (a : J) :
    harmonic L i a = param P i a := by
  rw [harmonic,sum_image_list nd im,param,coeff]
  congr 1
  apply sum_congr rfl
  intro v _
  rw [block_eq,block_eq,← character,← character,freq,map_add]
  exact (sign_add _ _).symm

/-- Residual tables compatible with the projected list and its two harmonic parameters. -/
def restrictList (L : List ℕ) (i : Block) :=
  residuals (harmonic L i 1) (harmonic L i 2) (projectList L i)

/-- The recorded four-point origin lists paired with their charts. -/
def quadCharts : List (List ℕ × Chart) :=
  [([0,3,9,17],[1,5,8,10],[4,7,11,15],[4,8,11,12]),
   ([0,15,18,24],[1,2,12,14],[1,2,12,14],[5,7,10,13]),
   ([0,15,29,33],[2,12,13,15],[1,1,2,13],[2,5,10,14]),
   ([0,23,28,35],[2,10,13,15],[1,3,5,15],[2,4,6,8]),
   ([0,28,35,48],[2,3,13,15],[1,3,14,15],[1,2,4,8])]

open scoped Classical in
/-- The recorded charts associated with the exact origin list `L`. -/
def findCharts (L : List ℕ) :=
  quadCharts.filterMap fun w => if w.1 = L then some w.2 else none

/-- Check distinctness of the origin list and chart coverage of its residual triples. -/
def listTrial (L : List ℕ) : Bool :=
  decide L.Nodup && testCharts
    (triples (restrictList L 0) (restrictList L 1) (restrictList L 2)) (findCharts L)

open scoped Classical in
theorem find_member {l : Chart} {L : List ℕ} (h : l ∈ findCharts L) :
    (L,l) ∈ quadCharts := by
  obtain ⟨⟨xs,ys⟩,mem,e⟩ := List.mem_filterMap.mp h
  change (if xs = L then some ys else none) = some l at e
  by_cases hh : xs = L
  · rw [ite_eq_left hh,Option.some.injEq] at e
    rw [← hh,← e]
    exact mem
  rw [ite_eq_right hh] at e
  contradiction

open scoped Classical in
theorem listTrial_sound {P : Prefix} {L : List ℕ} (c : Candidate 1 P)
    (im : (P 0).image value = L.toFinset) (ok : listTrial L = true) :
    ∃ l, (L,l) ∈ quadCharts ∧ Represents P l := by
  obtain ⟨d,t⟩ := Bool.and_eq_true_iff.mp ok
  have nd : L.Nodup := of_decide_eq_true d
  simp only [restrictList,harmonic_eq nd im,projection_eq nd im] at t
  obtain ⟨l,h,r⟩ := chart_correct t (triples_mem c (.inl rfl))
  exact ⟨l,find_member h,r⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid

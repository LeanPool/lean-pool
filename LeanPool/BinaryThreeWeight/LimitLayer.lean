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

public import LeanPool.BinaryThreeWeight.Dispatch
import Mathlib.Tactic.FinCases

/-! A one-layer bound before forming the product of the six-point sets.
We check it for every admissible support and all its sign choices. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
open Finset Anchor Grid

open scoped Classical in
/-- Accept an exceptional mask or require the two absolute values to sum to at most four. -/
def bound4 (m : ℕ) (i : Block) (a b : ℤ) : Bool :=
  m == 255 || (if i = 0 then m == 85 || m == 170
    else if i = 1 then m == 51 || m == 204 else m == 15 || m == 240) ||
    decide (a.natAbs + b.natAbs ≤ 4)

open scoped Classical in
/-- The entry of the row head indexed by the projection for block `i`. -/
def one (v : Q) (i : Block) := if i = 0 then v.b else if i = 1 then v.c else v.d

theorem bound_all : (types.all fun m => (choices m 8).all fun v =>
    (List.finRange 3).all fun i => bound4 m i (build v).1.a (one (build v).1 i)) = true := by
  decide +kernel

open scoped Classical in
theorem bound_need {s : ℤ} {P : Prefix} (c : Candidate s P) (i : Block)
    (z : Ix) (ne : z ≠ 0) :
    bound4 (mask z) i (coeff P (vec z) 0) (coeff P (vec z) (label i)) = true := by
  obtain ⟨r,adm,e⟩ := c.pass (vec z)
  obtain ⟨v,mem,ev⟩ := from_row ne adm
  have t := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp bound_all _ (mask_types z)) _ mem) i (List.mem_finRange _)
  have u : one (head r) i = r (label i) := by fin_cases i <;> rfl
  rw [ev] at t
  change bound4 (mask z) i (r 0) (one (head r) i) = true at t
  rw [u,e _ (.inl rfl),e _ (small_lab i)] at t
  exact t

open scoped Classical in
/-- Only a subset of frequencies is needed. Any such subset is sound. -/
def probes (i : Block) : List Ix :=
  if i = 0 then [49,9,33,14,15,6,1,7,50,13,18,17,11,5,35]
  else if i = 1 then [56,9,24,8,6,7,14,15,11,40,5,13]
  else [35,40,18,32,50,49,17]

/-- Check the bound for the zero layer and one candidate layer at every nonzero probe. -/
def keepOne (a : List ℕ) (i : Block) (xs : List ℕ) :=
  (probes i).all fun z => z == 0 || bound4 (mask z) i (fourier a z) (fourier xs z)

open scoped Classical in
/-- The candidates in the layer pool that pass the probe checks. -/
def limitedPool (a : List ℕ) (i : Block) (L : List ℕ) :=
  (pool i L).filter (keepOne a i)

open scoped Classical in
theorem kept_one {s : ℤ} {P : Prefix} (c : Candidate s P) {a : List ℕ}
    (ha : Presents (P 0) a) (i : Block) {L xs : List ℕ} (mem : xs ∈ pool i L)
    (h : Presents (P (label i)) xs) : xs ∈ limitedPool a i L := by
  refine List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr ?_⟩
  intro z _
  apply Bool.or_eq_true_iff.mpr
  by_cases ne : z = 0
  · exact .inl (beq_iff_eq.mpr ne)
  right
  rw [ha.encode z,h.encode z]
  exact bound_need c i z ne

theorem limit_chart {s : ℤ} {a : List ℕ} {l : Chart} (nd : a.Nodup)
    (ok : Prepared l = true)
    (safe : Safe s a (limitedPool a 0 l.1) (limitedPool a 1 l.2.1) (limitedPool a 2 l.2.2)) :
    chartScope s a l := by
  intro P D c mem im r
  obtain ⟨Q,U,k,m,ha,⟨b,hb,pb⟩,⟨d,hd,pd⟩,e,he,pe⟩ := pack_chart nd ok c mem im r
  exact safe ⟨a,b,d,e⟩ (List.mem_flatMap.mpr ⟨_,kept_one k ha 0 hb pb,List.mem_flatMap.mpr
    ⟨_,kept_one k ha 1 hd pd,List.mem_map.mpr ⟨_,kept_one k ha 2 he pe,rfl⟩⟩⟩)
      Q U m ⟨ha.encode,pb.encode,pd.encode,pe.encode⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check

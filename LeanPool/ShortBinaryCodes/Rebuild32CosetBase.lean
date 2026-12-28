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

public import LeanPool.ShortBinaryCodes.Rebuild32Fibre
public import LeanPool.ShortBinaryCodes.Mark32Radius

/-! The span of the minimum words is the entire even part. If it has
codimension one, its translates of minimum weight at least thirteen
are precisely the new halves of the codes with these minimum words. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32 Mass32 Deep32
noncomputable section

variable {C E : Space 32} {y : W}

theorem coset_le (h : low C = low E) : EvenPart C ≤ E := by
  rw [EvenPart,h]
  exact Submodule.span_le.mpr fun _ hw => hw.1

open scoped Classical in
theorem coset_out (hy : y ∉ EvenPart C) (x : EvenPart C) :
    x.val + y ∉ EvenPart C := by
  intro k
  have v := (EvenPart C).add_mem x.property k
  rw [← add_assoc,Class32.cancelFun,zero_add] at v
  exact hy v

open scoped Classical in
theorem coset_insert_mem (C : Space 32) (y : W) :
    y ∈ insertWord (EvenPart C) y :=
  (show Submodule.span B {y} ≤ insertWord (EvenPart C) y from le_sup_right)
    (Submodule.mem_span_singleton_self _)

open scoped Classical in
theorem coset_insert_eq (c : Family C) (n : ¬ ZeroCol C)
    (e : Family E) (h : low C = low E) (m : y ∈ E) (o : y ∉ EvenPart C) :
    insertWord (EvenPart C) y = E := by
  apply Submodule.eq_of_le_of_finrank_eq
  · refine sup_le (coset_le h) (Submodule.span_le.mpr ?_)
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact m
  · rw [insert_rank _ _ o,EvenPart,finrank_span_low_nozero _ c n,e.2.1]

open scoped Classical in
theorem coset_ge (e : Family E) (h : low C = low E)
    (m : y ∈ E) (o : y ∉ EvenPart C) : 13 ≤ distance (EvenPart C) y := by
  apply (dist_ge _ _ _).mpr
  intro x
  have b := (dist_ge _ _ _).mp (far_of_parent (coset_le h) e.1 y m o) x
  by_contra! k
  have w : x.val + y ∈ low E := ⟨E.add_mem (coset_le h x.property) m,by omega⟩
  rw [← h] at w
  exact coset_out o x (Submodule.subset_span w)

open scoped Classical in
theorem coset_iff (c : Family C) (n : ¬ ZeroCol C) (y : W) :
    13 ≤ distance (EvenPart C) y ↔
      Family (insertWord (EvenPart C) y) ∧
      low C = low (insertWord (EvenPart C) y) ∧ y ∉ EvenPart C := by
  refine ⟨fun d => ?_,fun ⟨e,h,o⟩ => coset_ge e h (coset_insert_mem _ _) o⟩
  have b : 12 ≤ distance (EvenPart C) y := Nat.le_trans (by decide : 12 ≤ 13) d
  have f : far (EvenPart C) := by
    intro x nx
    apply c.1 ⟨x.val,(coset_le (C := C) rfl) x.property⟩
    exact fun h => nx (Subtype.ext (congrArg (fun z : C => z.val) h))
  have same : low C = low (insertWord (EvenPart C) y) := by
    ext w
    refine ⟨fun a => ⟨(show EvenPart C ≤ insertWord (EvenPart C) y from le_sup_left)
      (Submodule.subset_span a),a.2⟩,?_⟩
    rintro ⟨a,t⟩
    rcases insert_dichotomy (U := EvenPart C) a with g|⟨x,rfl⟩
    · exact ⟨(coset_le (C := C) rfl) g,t⟩
    have k := (dist_ge _ _ _).mp d x
    omega
  obtain ⟨i,hi⟩ := c.2.2
  exact ⟨⟨insert_far _ f _ b,by rw [insert_rank _ _ (outside b),EvenPart,
    finrank_span_low_nozero _ c n],i,gap_low hi same⟩,same,outside b⟩

end
end LeanPool.ShortBinaryCodes.General.Rebuild32

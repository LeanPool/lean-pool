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

public import LeanPool.BinaryThreeWeight.DoubleAmp
public import LeanPool.BinaryThreeWeight.DoubleGain
import Mathlib.Tactic.NormNum

/-! Exclude a repeated column by summing over sixteen points. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Repeat
open Finset Bias Flats Slice
variable {g : V → ℤ} {A : Generator}

open scoped Classical in
theorem either_mark (s : Data g) {v w : V} (nv : v ≠ 0) (nw : w ≠ 0)
    (e : ac g v + ac g w = 384) : Marked g v 128 ∨ Marked g w 128 := by
  by_contra! h
  have cap (x : V) (ne : x ≠ 0) (no : ¬Marked g x 128) : ac g x ≤ 128 := by
    by_contra! k
    obtain ⟨a,_⟩ := (s.large_values x ne (by omega)).resolve_right (fun b => no ⟨ne,b⟩)
    omega
  have := cap v nv h.1
  have := cap w nw h.2
  omega

open scoped Classical in
theorem pair_gain (s : Data g) (q : Square g A) (z : TwoZeros A)
    {u x : V} {a b l : Frequency} (m : Marked g u 128)
    (t : Plane g u a b) (nx : ¬(a x = 0 ∧ b x = 0)) (lu : l u = 1)
    (v : subgroup a b l) (nv : v ≠ 0) (big : ac (sub a b l x g) v = 32) :
    both A u v.val = -8 := by
  have e := gain s m t nx lu v big
  have mem := (mem_group _ _ _ _).mp v.property
  have ne : v.val ≠ 0 := fun h => nv (Subtype.ext h)
  have nu : v.val+u ≠ 0 := neq_sum (fun h => by
    have f := mem.2
    rw [h,lu] at f
    contradiction)
  have p := (t.2.2.2.1 v.val).mpr mem.1
  rw [diff] at p
  have vanish (y : V) (ny : y ≠ 0) (hy : g y = 1) : amplitude A y = 0 := by
    have k := q.eq y
    rw [hy,ite_eq_right ny] at k
    exact sq_eq_zero_iff.mp (by omega)
  unfold both
  rcases either_mark s ne nu e with h|h
  · rw [s.rank_two_negative h] at p
    rw [marked_amp s q z h,vanish _ nu (by omega),add_zero]
  rw [s.rank_two_negative h] at p
  rw [marked_amp s q z h,vanish _ ne (by omega),zero_add]

open scoped Classical in
theorem no_two_zeros (s : Data g) (q : Square g A) : ¬TwoZeros A := by
  intro z
  obtain ⟨u,m⟩ := s.mark
  obtain ⟨a,b,t⟩ := s.rank_two_plane m
  obtain ⟨x,hx,_⟩ := t.1 1 0
  have nx : ¬(a x = 0 ∧ b x = 0) := fun h => one_ne_zero (hx.symm.trans h.1)
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! k
    exact m.1 (funext k)
  let l : Frequency := LinearMap.proj i
  have lu : l u = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hi
  have f := t.small s nx lu
  obtain ⟨L,W,n,_,_,split⟩ := f.split_dirs (SmallCubic.sep_subgroup _)
  let e := (subgroup a b l).subtype.comp L.subtype
  have row (v : L) : both A u (e v) = -8 + if v = 0 then 48 else 0 := by
    by_cases hv : v = 0
    · rw [hv,map_zero,both,amp_zero,zero_add,marked_amp s q z m,ite_eq_left rfl]
      decide
    rw [ite_eq_right hv,add_zero]
    have ne : v.val ≠ 0 := fun r => hv (Subtype.ext r)
    exact pair_gain s q z m t nx lu v.val ne ((split _).mpr ⟨ne,.inl v.property⟩)
  have k := both_positive A u e
  simp_rw [row] at k
  rw [sum_add_distrib,sum_const,card_univ,n,nsmul_eq_mul] at k
  norm_num at k

end LeanPool.BinaryThreeWeight.Unrestricted.Repeat

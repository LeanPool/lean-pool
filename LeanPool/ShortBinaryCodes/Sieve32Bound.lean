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

public import LeanPool.ShortBinaryCodes.Sieve32Data3
public import LeanPool.ShortBinaryCodes.Sieve32Data5
public import LeanPool.ShortBinaryCodes.Sieve32Probes

/-! A threshold theorem for complements with a zero coordinate. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

open Deep32 Mass32

theorem every (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (i : I) (hz : ∀ x : D, x.val i = 0) : Probes D i := by
  rcases classify_zero D hw hk i hz with a|a
  · exact descend a (probes_of_checked false E3.table_valid E3.swept)
  · exact descend a (probes_of_checked true E5.table_valid E5.swept)

open scoped Classical in
theorem parity_of_shift {D : Space 32} (hw : Allowed D) (x : D) (z : W) :
    wt (x.val + z) % 2 = wt z % 2 := by
  have t : wt x.val % 2 = 0 := by
    by_cases hx : x = 0
    · simp [hx,wt]
    rcases hw x hx with h|h|h <;> omega
  have := relation x.val z
  omega

open scoped Classical in
/-- Set the cleared bit of the received word to one. A distance of eleven or
more then means that its complement is at distance at most one. -/
theorem threshold (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (i : I) (hz : ∀ x : D, x.val i = 0)
    (z : W) (hi : z i = 1) (far : ∀ x : D, 11 ≤ wt (x.val + z)) :
    ∃ x : D, wt (x.val + z + ones) ≤ 1 := by
  by_cases he : wt z % 2 = 0
  · have hd := (dist_ge D z 12).mpr (fun x => by
      have := parity_of_shift hw x z
      have := far x
      omega)
    have m := (flip_end D hw hk z).mp hd
    refine ⟨⟨_,m⟩,?_⟩
    change wt (z + ones + z + ones) ≤ 1
    rw [add_assoc (z + ones),Class32.cancelFun]
    simp [wt]
  obtain ⟨a,b⟩ := extension_spec D hw hk
  obtain ⟨v,hv⟩ := Odd32.all_odd _ (extended_far _ a) b z (by omega)
  obtain ⟨x,c,e⟩ := (mem_extension_iff D _).mp v.property
  rw [← e] at hv
  rcases Class32.bit c with rfl|rfl
  · rw [zero_smul,add_zero] at hv
    have := far x
    omega
  rw [one_smul,add_right_comm] at hv
  refine ⟨x,?_⟩
  let y := x.val + z + ones
  have yi : y i = 0 := by
    change x.val i + z i + 1 = 0
    rw [hz x,hi,zero_add,Class32.cancel]
  have yodd : wt y % 2 = 1 := by
    have t := parity_of_shift hw x z
    have b := wt_flip (x.val+z)
    unfold y
    omega
  change wt y ≤ 7 at hv
  change wt y ≤ 1
  by_contra! ne
  obtain ⟨u,hu,_,m⟩ := every D hw hk i hz y yi (by omega)
  unfold y at m
  rw [← add_assoc u,← add_assoc u] at m
  have f := far ⟨_,D.add_mem hu x.property⟩
  change 11 ≤ wt (u + x.val + z) at f
  have b := wt_flip (u + x.val + z)
  omega

open scoped Classical in
theorem bound (D : Space 32) (hw : Allowed D) (hk : Module.finrank B D = 10)
    (i : I) (hz : ∀ x : D, x.val i = 0) (z : W) (hi : z i = 1) :
    11 ≤ distance D z ↔ distance D (z + ones) ≤ 1 := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := threshold D hw hk i hz z hi ((dist_ge _ _ _).mp h)
    rw [add_assoc] at hx
    exact (distance_le _ _ x).trans hx
  · intro h
    obtain ⟨x,hx⟩ := nearest D (z+ones)
    rw [← hx] at h
    apply (dist_ge _ _ _).mpr
    intro u
    let v := u + x
    have t : wt v.val ≤ 20 := by
      by_cases hv : v = 0
      · simp [hv,wt]
      rcases hw v hv with b|b|b <;> omega
    have a : x.val + (z+ones) + v.val = u.val + z + ones := by
      change x.val + (z+ones) + (u.val+x.val) = _
      rw [add_comm u.val,← add_assoc,add_right_comm x.val,Class32.cancelFun,zero_add,
        add_comm (z+ones),← add_assoc]
    have t1 := wt_flip (u.val+z)
    have t2 := relation (u.val+z+ones) v.val
    have aa : u.val+z+ones+v.val = x.val+(z+ones) := by
      rw [← a,add_assoc,Class32.cancelFun,add_zero]
    rw [aa] at t2
    omega

end
end LeanPool.ShortBinaryCodes.General.Sieve32

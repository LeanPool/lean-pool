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

public import LeanPool.ShortBinaryCodes.Tail32Witness

/-! Characterization of all centres attaining the covering radius. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Bisect32
open Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32 Mass32 Deep32
noncomputable section

variable {C : Space 32}

open scoped Classical in
theorem high_at_mark (h : Family C) {i : Fin 32} (hi : uncovered C i) (u : C) :
    wt (u.val + unit i) ≤ 21 := by
  let v : C.map (clear i) := ⟨_,u.val,u.property,rfl⟩
  have a : wt v.val ≤ 20 := by
    by_cases he : v = 0
    · rw [he]
      simp [wt]
    have := allowed_clear C h.1 h.2.1 i hi v he
    omega
  change wt (clear i u.val) ≤ 20 at a
  rw [wt_puncture i,puncture_add_unit,← wt_clear]
  split <;> omega

open scoped Classical in
private theorem at_least_eleven {y z : W} (m : y + ones + z ∈ C)
    (b : ∀ u : C, wt (u.val + z) ≤ 21) : 11 ≤ distance C y := by
  apply (dist_ge _ _ _).mpr
  intro x
  have a := b ⟨_,C.add_mem x.property m⟩
  change wt (x.val + (y + ones + z) + z) ≤ 21 at a
  rw [add_assoc x.val,add_assoc (y + ones),Class32.cancelFun,add_zero,← add_assoc] at a
  have t := wt_flip (x.val + y)
  omega

open scoped Classical in
/-- The all-one translate always attains the maximum. In the absence of a
zero column its one-bit neighbours at every uncovered label attain it too. -/
theorem eleven_lower (h : Family C) (y : W)
    (m : y + ones ∈ C ∨ ∃ i, uncovered C i ∧ y + ones + unit i ∈ C) :
    11 ≤ distance C y := by
  rcases m with m|⟨i,hi,m⟩
  · apply at_least_eleven (z:=0) (by rwa [add_zero])
    intro u
    rw [add_zero]
    have a := all_weights C h _ u.property
    omega
  · exact at_least_eleven m (high_at_mark h hi)

open scoped Classical in
theorem distance_eq_eleven_iff (C : Space 32) (h : Family C) (t : Tail C)
    (nz : ¬ ZeroCol C) (y : W) :
    distance C y = 11 ↔ y + ones ∈ C ∨
      ∃ i : Fin 32, uncovered C i ∧ y + ones + unit i ∈ C := by
  constructor
  · intro far
    have a := (dist_ge C y 11).mp far.ge
    obtain ⟨i,hi⟩ := h.2.2
    obtain ⟨x,hx⟩ := t i hi y a
    have cap (u : C) : wt (u.val + (x.val + y + ones)) ≤ 21 := by
      have v := a (u + x)
      change 11 ≤ wt (u.val + x.val + y) at v
      have b := wt_flip (u.val + x.val + y)
      rw [← add_assoc,← add_assoc]
      omega
    have mem (z : W) (e : x.val + y + ones = z) : y + ones + z ∈ C := by
      rw [← e,add_assoc x.val y ones,add_left_comm,Class32.cancelFun,add_zero]
      exact x.property
    rcases discrepancy h nz hi hx cap with zero|⟨j,hj,eq⟩
    · left
      simpa only [add_zero] using mem 0 zero
    · exact .inr ⟨j,hj,mem _ eq⟩
  · intro m
    have upper := (radius C h).1 y
    rw [(radius C h).2,ite_eq_right nz] at upper
    exact le_antisymm upper (eleven_lower h y m)

open scoped Classical in
theorem distance_eq_twelve_iff (C : Space 32) (h : Family C) (hz : ZeroCol C) (y : W) :
    distance C y = 12 ↔ y + ones ∈ C := by
  have hw := ((family_max C h).resolve_right (fun p => p.1 hz)).2.1
  have upper := (radius C h).1 y
  rw [(radius C h).2,ite_eq_left hz] at upper
  rw [← flip_end C hw h.2.1]
  exact ⟨fun e => e.ge,le_antisymm upper⟩

end
end LeanPool.ShortBinaryCodes.General.Bisect32

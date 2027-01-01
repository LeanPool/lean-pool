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

public import LeanPool.ShortBinaryCodes.Four32

/-! Class sizes inside a given parent. The equivalence here is the full
coordinate permutation relation, even though the count fixes the ambient
parent. Transport of the all-ones word forces it to be preserved. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32
noncomputable section

open scoped Classical in
theorem class_size (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) (C : Space 32) (hc : IsComplement D C) :
    Nat.card {E : Space 32 // IsComplement D E ∧ Equivalent E C} =
      if zeros C = 0 then 992 else 32 := by
  obtain ⟨hw,hn⟩ := complement_spec D hd hk C hc
  have f : (fun E : Space 32 => IsComplement D E ∧ Equivalent E C) =
      (fun E : Space 32 => IsComplement D E ∧ zeros E = zeros C) := by
    funext E
    apply propext
    constructor
    · rintro ⟨h,e⟩
      exact ⟨h,e.zeros⟩
    rintro ⟨h,z⟩
    obtain ⟨he,ke⟩ := complement_spec D hd hk E h
    refine ⟨h,(equivalence_criterion _ _ he ke hw hn).mpr ⟨?_,z⟩⟩
    rw [h.2,hc.2]
    exact ⟨Equiv.refl _,fun _ => Iff.rfl⟩
  rw [f]
  have top := zeros_le_one C hw hn
  by_cases h : zeros C = 0
  · rw [h,ite_eq_left rfl]
    exact (selfComplementary D hd hk).2.2.2
  rw [ite_eq_right h,show zeros C = 1 by omega]
  exact (selfComplementary D hd hk).2.2.1

end
end LeanPool.ShortBinaryCodes.General.Sharp32

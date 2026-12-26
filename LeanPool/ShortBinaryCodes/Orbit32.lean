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

public import LeanPool.ShortBinaryCodes.Orbit32Action3
public import LeanPool.ShortBinaryCodes.Orbit32Action5

/-! Complement orbits for the two specified mother codes.  Separation of
the two families is a separate implication from the inequivalence of
the two mother codes.  No classification of arbitrary mother codes is used. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32
open LeanPool.ShortBinaryCodes.General.Sep32
noncomputable section

theorem parent_spec (D : Space 32) (hD : D = D3 ∨ D = D5) :
    ExtendedAllowed D ∧ Module.finrank (ZMod 2) D = 11 := by
  rcases hD with rfl|rfl
  · exact Orbit32.good3.2
  · exact Orbit32.good5.2

theorem orbit (D : Space 32) (hD : D = D3 ∨ D = D5) (E E' : Space 32)
    (he : IsComplement D E) (he' : IsComplement D E') :
    Equivalent E E' ↔ zeros E = zeros E' := by
  rcases hD with rfl|rfl
  · exact Orbit32.same_orbit rows3 Orbit32.complete3 E E' he he'
  · exact Orbit32.same_orbit rows5 Orbit32.complete5 E E' he he'

/-- A single coordinate permutation carries both the mother and its subcode. -/
theorem automorphism_orbit (D : Space 32) (hD : D = D3 ∨ D = D5) (E E' : Space 32)
    (he : IsComplement D E) (he' : IsComplement D E') :
    (∃ p : Equiv.Perm (Fin 32),
      (∀ w : Fin 32 → ZMod 2, w ∈ D ↔ (fun i => w (p i)) ∈ D) ∧
      ∀ w : Fin 32 → ZMod 2, w ∈ E ↔ (fun i => w (p i)) ∈ E') ↔ zeros E = zeros E' := by
  rw [← orbit D hD E E' he he']
  constructor
  · rintro ⟨p,_,hp⟩
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    have h := pull_extension_iff p (C := E) (D := E') hp
    rw [he.2,he'.2] at h
    exact ⟨p,h,hp⟩

/-- Supply the independent theorem Sep32.inequivalent for the premise. -/
theorem different_parents (hne : ¬ Equivalent D3 D5) (E E' : Space 32)
    (he : IsComplement D3 E) (he' : IsComplement D5 E') : ¬ Equivalent E E' :=
  fun h => hne (h.parents he he')

namespace Orbit32

theorem representative_specs (r : Rows) (hc : Complete r) :
    (IsComplement (parent r) (shifted r 0) ∧ Allowed (shifted r 0) ∧
      Module.finrank B (shifted r 0) = 10 ∧ Realizes (shifted r 0) 1 310 527 186) ∧
    (IsComplement (parent r) (shifted r highOne) ∧ Allowed (shifted r highOne) ∧
      Module.finrank B (shifted r highOne) = 10 ∧
      Realizes (shifted r highOne) 0 246 527 250) := by
  obtain ⟨⟨h₀,z₀⟩,h₁,z₁⟩ := representatives r hc
  obtain ⟨a₀,k₀⟩ := shifted_spec r hc.1 0
  obtain ⟨a₁,k₁⟩ := shifted_spec r hc.1 highOne
  exact ⟨⟨h₀,a₀,k₀,(spectrum _ a₀ k₀).resolve_left
      (fun h => Nat.zero_ne_one (h.1.symm.trans z₀))⟩,
    h₁,a₁,k₁,(spectrum _ a₁ k₁).resolve_right
      (fun h => Nat.zero_ne_one (z₁.symm.trans h.1))⟩

end Orbit32

open Orbit32

theorem representatives3 :
    (IsComplement D3 (shifted rows3 0) ∧ Allowed (shifted rows3 0) ∧
      Module.finrank (ZMod 2) (shifted rows3 0) = 10 ∧
      Realizes (shifted rows3 0) 1 310 527 186) ∧
    (IsComplement D3 (shifted rows3 highOne) ∧ Allowed (shifted rows3 highOne) ∧
      Module.finrank (ZMod 2) (shifted rows3 highOne) = 10 ∧
      Realizes (shifted rows3 highOne) 0 246 527 250) :=
  representative_specs rows3 complete3

theorem representatives5 :
    (IsComplement D5 (shifted rows5 0) ∧ Allowed (shifted rows5 0) ∧
      Module.finrank (ZMod 2) (shifted rows5 0) = 10 ∧
      Realizes (shifted rows5 0) 1 310 527 186) ∧
    (IsComplement D5 (shifted rows5 highOne) ∧ Allowed (shifted rows5 highOne) ∧
      Module.finrank (ZMod 2) (shifted rows5 highOne) = 10 ∧
      Realizes (shifted rows5 highOne) 0 246 527 250) :=
  representative_specs rows5 complete5

end
end LeanPool.ShortBinaryCodes.General.Sharp32

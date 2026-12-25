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

public import LeanPool.ShortBinaryCodes.Aut32Group
public import LeanPool.ShortBinaryCodes.Aut32GroupCommon
public import LeanPool.ShortBinaryCodes.Aut32Table3
public import LeanPool.ShortBinaryCodes.Aut32Table5
public import LeanPool.ShortBinaryCodes.Aut32Mass

/-! Symmetry and mass of the two families, counted on all fixed positions. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Group32
open Sharp32 Sep32
noncomputable section

theorem card3 : Nat.card (isometries D3) = 4960 :=
  exact_size _ (Or.inl rfl) Table3.ten Table3.rigid

theorem card5 : Nat.card (isometries D5) = 4960 :=
  exact_size _ (Or.inr rfl) Table5.ten Table5.rigid

theorem parent_automorphisms (D : Space 32)
    (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val) (hk : Module.finrank (ZMod 2) D = 11) :
    order D = 4960 :=
  parent_order card3 card5 D (Parent32.forced D hd hk) hk

theorem complement_automorphisms (C : Space 32) (hc : Allowed C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    order C = if zeros C = 0 then 5 else 155 :=
  complement_order card3 card5 C hc hk

theorem parent_count :
    Nat.card {D : Space 32 // (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) ∧
      Module.finrank (ZMod 2) D = 11} * 4960 = 2 * Nat.factorial 32 :=
  labelled_parents parent_automorphisms

theorem complement_count (z : Fin 2) :
    Nat.card {C : Space 32 // Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧ zeros C = z.val} *
      (if z.val = 0 then 5 else 155) = 2 * Nat.factorial 32 :=
  labelled_complements complement_automorphisms z

/-- The two inequivalent parents may even be labelled to have identical
coordinate permutation groups as subgroups of the same symmetric group. -/
theorem same_group :
    ∃ D E : Space 32,
      (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) ∧ Module.finrank (ZMod 2) D = 11 ∧
      (∀ x : E, x ≠ 0 → 12 ≤ wt x.val) ∧ Module.finrank (ZMod 2) E = 11 ∧
      ¬ Equivalent D E ∧
      ∀ p : Equiv.Perm (Fin 32),
        (∀ w : Fin 32 → ZMod 2, w ∈ D ↔ (fun i => w (p i)) ∈ D) ↔
        (∀ w : Fin 32 → ZMod 2, w ∈ E ↔ (fun i => w (p i)) ∈ E) := by
  obtain ⟨h3,k3⟩ := parent_spec D3 (Or.inl rfl)
  obtain ⟨h5,k5⟩ := parent_spec D5 (Or.inr rfl)
  refine ⟨D3,D5,Parent32.distance _ h3,k3,Parent32.distance _ h5,k5,inequivalent,?_⟩
  intro p
  change p ∈ isometries D3 ↔ p ∈ isometries D5
  rw [common_group card3 card5]

end
end LeanPool.ShortBinaryCodes.General.Group32

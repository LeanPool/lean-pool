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

public import LeanPool.ShortBinaryCodes.Cells32
public import LeanPool.ShortBinaryCodes.Complement32
public import LeanPool.ShortBinaryCodes.Orbit32
public import LeanPool.ShortBinaryCodes.Sep32
import Mathlib.Tactic.FinCases

/-! Permutation classification of the extremal length-32 spaces.
All coordinates, including any identically zero coordinate, are retained. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32
open Sep32 Orbit32
noncomputable section

theorem extension_exhaustion (C : Space 32) (hw : Allowed C)
    (hk : Module.finrank (ZMod 2) C = 10) :
    Equivalent (extension C) D3 ∨ Equivalent (extension C) D5 := by
  obtain ⟨hd,a,ha,h⟩ := Class32.parents C hw hk
  obtain ⟨s,f,hs,hb,hp,hq⟩ := Class32.reduce hd ⟨a,ha⟩ h
  rcases Class32.cells hs with h3|h5
  · exact .inl (Class32.finish_align hd hb hp hq h3 (parent_spec D3 (.inl rfl)).2)
  · exact .inr (Class32.finish_align hd hb hp hq h5 (parent_spec D5 (.inr rfl)).2)

theorem parent_exhaustion (D : Space 32) (hd : ExtendedAllowed D)
    (hk : Module.finrank (ZMod 2) D = 11) : Equivalent D D3 ∨ Equivalent D D5 := by
  have he := coordinate_complement D hd.1 0
  obtain ⟨hw,h⟩ := complement_spec D hd hk _ he
  rw [← he.2]
  exact extension_exhaustion _ hw h

/-- Two classes among the extensions, with precisely the stated hypotheses. -/
theorem two_parents :
    ∃ D D' : Space 32, ExtendedAllowed D ∧ Module.finrank (ZMod 2) D = 11 ∧
    ExtendedAllowed D' ∧ Module.finrank (ZMod 2) D' = 11 ∧ ¬ Equivalent D D' ∧
    ∀ E : Space 32, ExtendedAllowed E → Module.finrank (ZMod 2) E = 11 →
      Equivalent E D ∨ Equivalent E D' := by
  obtain ⟨a,b⟩ := parent_spec D3 (.inl rfl)
  obtain ⟨c,d⟩ := parent_spec D5 (.inr rfl)
  exact ⟨D3,D5,a,b,c,d,inequivalent,parent_exhaustion⟩

theorem own_complement (C : Space 32) (hw : Allowed C) : IsComplement (extension C) C :=
  ⟨(disjoint_line_iff _).mpr (allowed_avoids_ones _ hw),rfl⟩

theorem transport_class {D C E : Space 32} (hD : D = D3 ∨ D = D5)
    (hc : Allowed C) (he : Allowed E) (hf : Equivalent (extension C) D)
    (hg : Equivalent (extension E) D) (hz : zeros C = zeros E) : Equivalent C E := by
  obtain ⟨Y,hy,fy⟩ := hf.transport (own_complement _ hc)
  obtain ⟨Z,hz',gz⟩ := hg.transport (own_complement _ he)
  exact fy.trans (((orbit D hD Y Z hy hz').mpr
    (fy.zeros.symm.trans (hz.trans gz.zeros))).trans gz.symm)

/-- The parent and the number of missing positions are complete invariants. -/
theorem equivalence_criterion (C E : Space 32)
    (hc : Allowed C) (_kc : Module.finrank (ZMod 2) C = 10)
    (he : Allowed E) (ke : Module.finrank (ZMod 2) E = 10) :
    Equivalent C E ↔ Equivalent (extension C) (extension E) ∧ zeros C = zeros E := by
  constructor
  · exact fun h => ⟨h.extension,h.zeros⟩
  rintro ⟨h,hz⟩
  rcases extension_exhaustion E he ke with h3|h5
  · exact transport_class (.inl rfl) hc he (h.trans h3) h3 hz
  · exact transport_class (.inr rfl) hc he (h.trans h5) h5 hz

/-- The four representatives obtained from the two parent matrices and two complement choices. -/
def rep : Fin 4 → Space 32 :=
  ![shifted rows3 highOne, shifted rows3 0, shifted rows5 highOne, shifted rows5 0]

/-- The parent assigned to a representative in the list of four codes. -/
def base (i : Fin 4) := if i.val < 2 then D3 else D5

theorem rep_spec (i : Fin 4) :
    IsComplement (base i) (rep i) ∧ Allowed (rep i) ∧
    Module.finrank (ZMod 2) (rep i) = 10 ∧ zeros (rep i) = i.val % 2 := by
  have aux {D E : Space 32} {z a b c : ℕ}
      (h : IsComplement D E ∧ Allowed E ∧ Module.finrank (ZMod 2) E = 10 ∧ Realizes E z a b c) :
      IsComplement D E ∧ Allowed E ∧ Module.finrank (ZMod 2) E = 10 ∧ zeros E = z :=
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  fin_cases i
  · exact aux representatives3.2
  · exact aux representatives3.1
  · exact aux representatives5.2
  · exact aux representatives5.1

theorem rep_unique (i j : Fin 4) (h : Equivalent (rep i) (rep j)) : i = j := by
  have z := h.zeros
  rw [(rep_spec i).2.2.2,(rep_spec j).2.2.2] at z
  have eq := h.parents (rep_spec i).1 (rep_spec j).1
  unfold base at eq
  split at eq <;> split at eq
  · omega
  · exact (inequivalent eq).elim
  · exact (inequivalent eq.symm).elim
  · omega

theorem rep_covers (C : Space 32) (hc : Allowed C) (hk : Module.finrank (ZMod 2) C = 10) :
    ∃ i, Equivalent C (rep i) := by
  have z : zeros C = 0 ∨ zeros C = 1 := by
    have := zeros_le_one C hc hk
    omega
  have match_rep (i : Fin 4) (h : Equivalent (extension C) (base i)) (hz : zeros C = i.val % 2) :
      Equivalent C (rep i) := by
    obtain ⟨he,hw,kn,hz'⟩ := rep_spec i
    apply (equivalence_criterion _ _ hc hk hw kn).mpr
    rw [he.2]
    exact ⟨h,hz.trans hz'.symm⟩
  rcases extension_exhaustion C hc hk with h|h <;> rcases z with hz|hz
  · exact ⟨0,match_rep 0 h hz⟩
  · exact ⟨1,match_rep 1 h hz⟩
  · exact ⟨2,match_rep 2 h hz⟩
  · exact ⟨3,match_rep 3 h hz⟩

/-- Fixed length, all columns permitted. Each extremal code occurs exactly
once up to coordinate permutations. Representatives 0 and 2 have full support. -/
theorem four_classes :
    ∃ R : Fin 4 → Space 32,
      (∀ i, Allowed (R i) ∧ Module.finrank (ZMod 2) (R i) = 10 ∧ zeros (R i) = i.val % 2) ∧
      (∀ i j, Equivalent (R i) (R j) → i = j) ∧
      ∀ C : Space 32, Allowed C → Module.finrank (ZMod 2) C = 10 →
        ∃! i, Equivalent C (R i) := by
  refine ⟨rep,fun i => (rep_spec i).2,rep_unique,?_⟩
  intro C hc hk
  obtain ⟨i,h⟩ := rep_covers C hc hk
  exact ⟨i,h,fun j hj => rep_unique j i (hj.symm.trans h)⟩

end
end LeanPool.ShortBinaryCodes.General.Sharp32

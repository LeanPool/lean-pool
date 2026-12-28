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

public import LeanPool.ShortBinaryCodes.Min32RankProfile
import all LeanPool.ShortBinaryCodes.Min32RankProfile
import all LeanPool.ShortBinaryCodes.Min32RankRows
import all LeanPool.ShortBinaryCodes.Min32RankRealize
import all LeanPool.ShortBinaryCodes.Min31Witness
import all LeanPool.ShortBinaryCodes.Min31WitnessData
import Mathlib.Tactic.FinCases

/-! The complete minimum-rank profile in dimensions zero through ten. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

open Test (L)

open scoped Classical in
private theorem common (j : Fin 4) (i : Fin 32) :
    digits (load L i) ∈ rep j := by
  fin_cases j
  · exact Test.L_mem false i
  · exact Min31.Witness.L_mem false i
  · exact Test.L_mem true i
  · exact Min31.Witness.L_mem true i

open scoped Classical in
/-- All four classes contain a five-dimensional subcode whose nonzero
words have weight sixteen. -/
theorem middle_five (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10) :
    ∃ D : Space 32, D ≤ C ∧ Module.finrank B D = 5 ∧
      ∀ x : D, x ≠ 0 → wt x.val = 16 := by
  obtain ⟨j,h⟩ := rep_covers C hw hk
  obtain ⟨p,hp⟩ := h.symm
  let g (i : Fin 32) := pull p (digits (load L i))
  have t : addTable L := by decide +kernel
  have add (a b : Fin 32) : g (Odd32.join a b) = g a + g b := by
    unfold g
    rw [digits_add t, map_add]
  have w (i : Fin 32) : wt (g i) = if i = 0 then 0 else 16 := by
    have test : ∀ j : Fin 32, pop (load L j) = if j = 0 then 0 else 16 := by
      decide +kernel
    unfold g
    rw [pull_weight, ← pop_eq, test]
  have inj : Function.Injective g := by
    intro a b e
    have z := w (Odd32.join a b)
    rw [add,e,Class32.cancelFun] at z
    have eq : Odd32.join a b = 0 := by
      by_contra h
      simp [wt,h] at z
    exact (by decide +kernel : ∀ i j : Fin 32, Odd32.join i j = 0 → i=j) _ _ eq
  have closed (a b : Fin 32) : ∃ c, g c = g a + g b :=
    ⟨Odd32.join a b,add a b⟩
  let D := Min31.Witness.rangeCode g 0 closed
  have dim : Module.finrank B D = 5 :=
    Test.dim_range g 0 closed inj _ (by rw [Nat.card_eq_fintype_card]; decide)
  refine ⟨D, ?_, dim, ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact (hp _).mp (common j a)
  · rintro ⟨_,⟨i,rfl⟩⟩ ne
    have nz : i ≠ 0 := by
      intro e
      subst i
      have z := add 0 0
      rw [Class32.cancelFun] at z
      exact ne (Subtype.ext z)
    exact (w i).trans (ite_eq_right nz)

open scoped Classical in
theorem exact_small (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10)
    (k : ℕ) (small : k ≤ 5) : sharpRank C k 0 := by
  obtain ⟨D,h,r,m⟩ := middle_five C hw hk
  obtain ⟨E,e,s⟩ := of_dimension D k (by omega)
  refine ⟨fun _ _ _ => Nat.zero_le _, E, e.trans h, s, ?_⟩
  have empty : {w | w ∈ E ∧ wt w = 12} = (∅ : Set Output) := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨hx,wx⟩
    have ne : x ≠ 0 := by
      intro z
      subst x
      simp [wt] at wx
    have y : wt x = 16 := m ⟨x,e hx⟩ (fun t => ne (congrArg Subtype.val t))
    omega
  simp [lowRank,empty]

open scoped Classical in
/-- Exact minimum rank in every subcode dimension for each individual
ten-dimensional length-32 parent with allowed nonzero weights 12,16,20.
The branch parameter z is the number of identically zero positions. -/
theorem complete_profile (C : Space 32) (hw : Allowed C) (hk : Module.finrank B C = 10)
    (k : ℕ) (le : k ≤ 10) :
    sharpRank C k (if k ≤ 5 then 0 else if k = 6 then (if zeros C = 0 then 4 else 5)
      else if k = 7 then (if zeros C = 0 then 6 else 7) else k) := by
  split
  · exact exact_small C hw hk k (by omega)
  obtain ⟨s₆,s₇,high⟩ := rank_profile C hw hk
  split
  · subst k; exact s₆
  split
  · subst k; exact s₇
  exact high k (by omega) le

end
end LeanPool.ShortBinaryCodes.General.Min32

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

public import LeanPool.ShortBinaryCodes.Complement32Basic
public import LeanPool.ShortBinaryCodes.Proj32Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Obtain coordinate checks and a decomposition from the hypotheses on a parent code. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Class32
open Finset Sharp32 Proj32
noncomputable section

/-- The field with two elements. -/
abbrev Bit := ZMod 2
/-- A binary word of length 32. -/
abbrev Word := Fin 32 → Bit
/-- A binary row of length six. -/
abbrev Half := Fin 6 → Bit
/-- A binary row of length twenty. -/
abbrev Tail := Fin 20 → Bit
/-- Index set for two blocks of six positions and one block of twenty. -/
abbrev Shape := Fin 6 ⊕ Fin 6 ⊕ Fin 20
/-- A bijection from the three blocks to the 32 coordinate positions. -/
abbrev Frame := Shape ≃ Fin 32
/-- Position of an entry in the first block. -/
def left (e : Frame) (i : Fin 6) := e (.inl i)
/-- Position of an entry in the second block. -/
def right (e : Frame) (i : Fin 6) := e (.inr (.inl i))
/-- Position of an entry in the final block. -/
def back (e : Frame) (i : Fin 20) := e (.inr (.inr i))
theorem bit (a : Bit) : a = 0 ∨ a = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a
theorem cancel (a : Bit) : a + a = 0 := (by decide : ∀ b : ZMod 2, b + b = 0) a
theorem sumzero (a b : Bit) : a + b = 0 ↔ a = b := (by decide :
  ∀ c d : ZMod 2, c + d = 0 ↔ c = d) a b
theorem cancelFun {α : Type} (u : α → Bit) : u + u = 0 := funext fun i => cancel (u i)
/-- The extended weight condition, dimension eleven and distinct coordinate pair sums. -/
def Good (D : Space 32) := ExtendedAllowed D ∧ Module.finrank Bit D = 11 ∧ PairSumsDistinct D

open scoped Classical in
theorem parents (C : Space 32) (hw : Allowed C) (hk : Module.finrank Bit C = 10) :
    Good (extension C) ∧ ∃ a ∈ extension C, wt a = 12 := by
  obtain ⟨he,hd⟩ := extension_spec C hw hk
  have hp : PairSumsDistinct (extension C) := by
    intro i j k l hij hkl h
    exact (length32_pair_criterion C hw).mp hk i j k l hij hkl
      (fun x => h ⟨x.val,le_extension C x.property⟩)
  refine ⟨⟨he,hd,hp⟩,?_⟩
  let : Fintype C := Fintype.ofFinite C
  have h : 0 < countAt C 12 := by
    rcases spectrum C hw hk with h | h <;> rw [h.2.1] <;> decide
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact ⟨x.val,le_extension C x.property,(mem_filter.mp hx).2⟩

open scoped Classical in
theorem Good.dvd {D : Space 32} (hd : Good D) (x : D) : 4 ∣ wt x.val := by
  by_cases h0 : x = 0
  · subst x
    simp [wt]
  by_cases h1 : x.val = ones
  · rw [h1,wt_ones]; decide
  rcases hd.1.2 x h0 h1 with h|h|h <;> rw [h] <;> decide

open scoped Classical in
/-- Set of nonzero positions of a word. -/
def supp (a : Word) := univ.filter fun i => a i ≠ 0
open scoped Classical in
/-- The indicated positions have zero binary sum on every codeword. -/
def Check (D : Space 32) (s : Finset (Fin 32)) : Prop :=
  ∀ x : D, ∑ i ∈ s, x.val i = 0

open scoped Classical in
theorem support_check {D : Space 32} (hd : Good D) (a : D) : Check D (supp a.val) := by
  intro x
  have id : wt a.val + wt x.val = wt (a+x).val +
      2 * ((supp a.val).filter fun i => x.val i ≠ 0).card := by
    simp only [wt, supp, card_filter, sum_filter, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    exact (by decide : ∀ u v : ZMod 2, (if u ≠ 0 then 1 else 0) + (if v ≠ 0 then 1 else 0) =
      (if u + v ≠ 0 then 1 else 0) + 2 * (if u ≠ 0 then (if v ≠ 0 then 1 else 0) else 0))
      (a.val i) (x.val i)
  have ha := hd.dvd a
  have hx := hd.dvd x
  have hay := hd.dvd (a+x)
  have eq : ∑ i ∈ supp a.val, x.val i =
      (((supp a.val).filter fun i => x.val i ≠ 0).card : Bit) := by
    rw [← sum_boole (s := supp a.val) (p := fun i => x.val i ≠ 0)]
    apply sum_congr rfl
    intro i _
    exact (by decide : ∀ b : ZMod 2, b = if b ≠ 0 then 1 else 0) _
  rw [eq,ZMod.natCast_eq_zero_iff]
  omega

open scoped Classical in
theorem pairs {D : Space 32} (hp : PairSumsDistinct D) (i j k l : Fin 32) (ij : i ≠ j)
    (kl : k ≠ l) (eq : ∀ x : D, x.val i + x.val j = x.val k + x.val l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rcases lt_or_gt_of_ne ij with a|a <;> rcases lt_or_gt_of_ne kl with b|b
  · exact .inl (hp _ _ _ _ a b eq)
  · exact .inr (hp _ _ _ _ a b (fun x => (eq x).trans (add_comm _ _)))
  · exact .inr (hp _ _ _ _ a b (fun x => (add_comm _ _).trans (eq x))).symm
  · exact .inl (hp _ _ _ _ a b (fun x => (add_comm _ _).trans ((eq x).trans (add_comm _ _)))).symm

open scoped Classical in
theorem single {D : Space 32} (hp : PairSumsDistinct D) (i j : Fin 32)
    (eq : ∀ x : D, x.val i = x.val j) : i = j := by
  obtain ⟨k,ki,kj⟩ : ∃ k : Fin 32, k ≠ i ∧ k ≠ j := by
    by_cases h : i = 0 ∨ j = 0
    · by_cases g : i = 1 ∨ j = 1
      · exact ⟨2,by omega,by omega⟩
      · exact ⟨1,by omega,by omega⟩
    · exact ⟨0,by omega,by omega⟩
  rcases pairs hp k i k j ki kj (fun x => by rw [eq x]) with h|h
  · exact h.2
  · exact (kj h.1).elim

open scoped Classical in
theorem check_min {D : Space 32} (hd : Good D) (s : Finset (Fin 32))
    (h : Check D s) (hne : s.Nonempty) : 6 ≤ s.card := by
  have hc := h ⟨ones,hd.1.1⟩
  change ∑ _i ∈ s, (1 : Bit) = 0 at hc
  simp only [sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at hc
  have hs := card_pos.mpr hne
  by_contra hlt
  rcases show s.card = 2 ∨ s.card = 4 by omega with h2|h4
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h2
    apply hij
    apply single hd.2.2
    intro x
    exact (sumzero _ _).mp (by simpa [hij] using h x)
  · obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩ := card_eq_four.mp h4
    have w := pairs hd.2.2 i j k l hij hkl (fun x => (sumzero _ _).mp
      (by simpa [hij,hik,hil,hjk,hjl,hkl,add_assoc] using h x))
    exact w.elim (fun q => hik q.1) (fun q => hil q.1)

open scoped Classical in
/-- Eleven evaluations, all killing the nonzero complement of a, cannot
generate the whole 11-dimensional dual. Pigeonhole on their subset sums. -/
theorem check_exists {D : Space 32} (hd : Good D) (a : D) (ha : wt a.val = 12) :
    ∃ s : Finset (Fin 32), s ⊆ supp a.val ∧ s.card = 6 ∧ Check D s := by
  let A := supp a.val
  have hA : A.card = 12 := ha
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  let W := A.erase i
  have hw : W.card = 11 := by rw [show W = _ from rfl, card_erase_of_mem hi,hA]
  have hwA : W ⊆ A := erase_subset _ _
  let f : W.powerset → (D →ₗ[Bit] Bit) := fun s => ∑ j ∈ s.val, coordinate D j
  let : Fintype (D →ₗ[Bit] Bit) := @Fintype.ofFinite _
    (Finite.of_injective (fun f : D →ₗ[Bit] Bit => (fun x => f x))
      (fun _ _ h => LinearMap.ext fun x => congrFun h x))
  have hn : ¬ Function.Injective f := by
    intro hin
    have heq : Fintype.card W.powerset = Fintype.card (D →ₗ[Bit] Bit) := by
      rw [Fintype.card_coe,card_powerset,hw,Module.card_eq_pow_finrank (K := Bit),
        Module.finrank_linearMap_self,hd.2.1,ZMod.card]
    have hb : ∃ k, k ∉ A := by
      by_contra! h
      have h' : A = univ := eq_univ_of_forall h
      simp [h'] at hA
    obtain ⟨k,hk⟩ := hb
    obtain ⟨s,hs⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hin,heq⟩).2 (coordinate D k)
    let b : D := a + ⟨ones,hd.1.1⟩
    have hz : f s b = 0 := by
      unfold f
      rw [LinearMap.sum_apply]
      apply sum_eq_zero
      intro j hj
      have h := (mem_filter.mp (hwA (mem_powerset.mp s.property hj))).2
      change a.val j + 1 = 0
      rcases bit (a.val j) with h'|h'
      · exact (h h').elim
      · rw [h',cancel]
    rw [hs] at hz
    change a.val k + 1 = 0 at hz
    apply hk
    exact mem_filter.mpr ⟨mem_univ _,((sumzero _ _).mp hz).symm ▸ one_ne_zero⟩
  obtain ⟨s,t,he,hne⟩ := Function.not_injective_iff.mp hn
  let P := (s.val \ t.val) ∪ (t.val \ s.val)
  have hPW : P ⊆ W :=
    union_subset (Subset.trans sdiff_subset (mem_powerset.mp s.property))
      (Subset.trans sdiff_subset (mem_powerset.mp t.property))
  have hPA : P ⊆ A := Subset.trans hPW hwA
  have hp : P.Nonempty := by
    by_contra h
    have hh := not_nonempty_iff_eq_empty.mp h
    apply hne
    apply Subtype.ext
    apply Subset.antisymm
    · exact sdiff_eq_empty_iff_subset.mp (union_eq_empty.mp hh).1
    · exact sdiff_eq_empty_iff_subset.mp (union_eq_empty.mp hh).2
  have hc : Check D P := by
    intro x
    have he' := DFunLike.congr_fun he x
    simp only [f,LinearMap.sum_apply,coordinate,LinearMap.coe_mk,AddHom.coe_mk] at he'
    have hdj : Disjoint (s.val \ t.val) (t.val \ s.val) := by
      exact disjoint_left.mpr (fun j hj hj' => (mem_sdiff.mp hj).2 (mem_sdiff.mp hj').1)
    unfold P
    rw [sum_union hdj,sumzero]
    apply add_right_cancel (b := ∑ j ∈ s.val ∩ t.val, x.val j)
    have hs := sum_sdiff (f := x.val) (inter_subset_left (s₁ := s.val) (s₂ := t.val))
    have ht := sum_sdiff (f := x.val) (inter_subset_right (s₁ := s.val) (s₂ := t.val))
    rw [show s.val \ (s.val ∩ t.val) = s.val \ t.val by ext; simp] at hs
    rw [show t.val \ (s.val ∩ t.val) = t.val \ s.val by ext; simp] at ht
    exact hs.trans (he'.trans ht.symm)
  have hc' : Check D (A \ P) := by
    intro x
    have eq := sum_sdiff (f := x.val) hPA
    rw [hc x,add_zero] at eq
    exact eq.trans (support_check hd a x)
  have h1 := check_min hd P hc hp
  have hw' := card_le_card hPW
  have eq := card_sdiff_add_card_eq_card hPA
  have h2 := check_min hd (A \ P) hc' (card_pos.mp (by omega))
  exact ⟨P,hPA,by omega,hc⟩

end
end LeanPool.ShortBinaryCodes.General.Class32

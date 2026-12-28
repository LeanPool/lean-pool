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

public import LeanPool.ShortBinaryCodes.DualDesign
import all LeanPool.ShortBinaryCodes.DualDesign
import all LeanPool.ShortBinaryCodes.DualIncidence
import all LeanPool.ShortBinaryCodes.DualProfiles
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Exact Hamming covering radii and nearest-neighbour counts at all
deep holes of the two dual codes. Quantification is over the entire
ambient binary space. No parity constraint is placed on a centre. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.BinaryDual
open Finset
open scoped symmDiff
noncomputable section
variable {n : ℕ}

open scoped Classical in
/-- Binary weight of a sum is ordinary Hamming distance. -/
theorem hamming (x y : Fin n → ZMod 2) :
    wt (x + y) = (univ.filter fun i => x i ≠ y i).card := by
  have bit : ∀ a b : ZMod 2, a+b ≠ 0 ↔ a ≠ b := by decide
  simp only [wt,Pi.add_apply,bit]

open scoped Classical in
theorem neighbours_pos (D : Space n) (y : Fin n → ZMod 2) (k : ℕ) :
    0 < neighbours D y k ↔ ∃ x : D, wt (x.val + y) = k := by
  simp only [neighbours,card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and]

open scoped Classical in
theorem neighbours_translate (C : Space n) (T : Finset (Fin n)) (k : ℕ) :
    neighbours (dual C) (binaryWord T) k = (translateAt C T k).card := by
  let : Fintype (dual C) := Fintype.ofFinite _
  let supp := fun v : Fin n → ZMod 2 => univ.filter fun i => v i ≠ 0
  have cancel (a b : Fin n → ZMod 2) : a + (b + a) = b := by
    funext i
    exact (by decide : ∀ x y : ZMod 2, x + (y+x) = y) (a i) (b i)
  have xor (U : Finset (Fin n)) : binaryWord (T ∆ U) = binaryWord T + binaryWord U := by
    funext i
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases a : i ∈ T <;> by_cases b : i ∈ U <;>
      simp [binaryWord, mem_symmDiff, a, b, two]
  have back (v : Fin n → ZMod 2) : binaryWord (T ∆ supp (v + binaryWord T)) = v := by
    rw [xor,show binaryWord (supp (v + binaryWord T)) = _ from support_word _,cancel]
  unfold neighbours
  refine card_bij' (fun x _ => supp (x.val + binaryWord T))
    (fun U h => ⟨binaryWord (T ∆ U),(word_mem_iff _ _).mpr
      ((mem_translateAt C T U k).mp h).2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    refine (mem_translateAt C T _ k).mpr ⟨(mem_filter.mp hx).2,?_⟩
    rw [← word_mem_iff,back]
    exact x.property
  · intro U hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change wt (binaryWord (T ∆ U) + binaryWord T) = k
    rw [add_comm,xor,add_comm (binaryWord T) (binaryWord U),cancel,wt,word_support]
    exact ((mem_translateAt C T U k).mp hu).1
  · exact fun x _ => Subtype.ext (back x.val)
  · intro U _
    change supp (binaryWord (T ∆ U) + binaryWord T) = U
    rw [add_comm,xor,add_comm (binaryWord T) (binaryWord U),cancel]
    exact word_support U

open scoped Classical in
private theorem available (C : Space n) (d t : ℕ)
    (h : weightCount (dual C) d * d.choose t < n.choose t) :
    ∃ T : Finset (Fin n), T.card = t ∧ (blocksThrough C d T).card = 0 := by
  let B := (univ.powersetCard d).filter (checks C)
  let S := B.biUnion (fun U => U.powersetCard t)
  have small : S.card < ((univ : Finset (Fin n)).powersetCard t).card := by
    apply lt_of_le_of_lt (card_biUnion_le_card_mul B (fun U => U.powersetCard t) (d.choose t) ?_)
    · rw [card_powersetCard,card_univ,Fintype.card_fin]
      rw [count_supports] at h
      exact h
    · intro U hu
      rw [card_powersetCard,mem_powersetCard_univ.mp (mem_filter.mp hu).1]
  obtain ⟨T,ht,hs⟩ := exists_mem_notMem_of_card_lt_card small
  have nt := mem_powersetCard_univ.mp ht
  refine ⟨T,nt,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
  intro U hu
  obtain ⟨nu,sub,check⟩ := (mem_blocksThrough C d T U).mp hu
  exact hs (mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨mem_powersetCard_univ.mpr nu,check⟩,
    mem_powersetCard.mpr ⟨sub,nt⟩⟩)

open scoped Classical in
/-- The weighted distance distribution of every centre gives the same total. -/
theorem packing31 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) (y : Fin 31 → ZMod 2) :
    let N := neighbours (dual C) y
    N 3 + N 2 + 5 * N 1 + 5 * N 0 = 5 := by
  let : Fintype C := Fintype.ofFinite _
  let T := univ.filter fun i => y i ≠ 0
  have eq : binaryWord T = y := support_word y
  obtain ⟨z,a,b,c⟩ := test31
  have row (x : C) : character T x.val * test 31 (wt x.val) 1 =
      if x = 0 then 5120 else 0 := by
    by_cases hx : x = 0
    · subst x
      simp [character,Class32.wt_zero,z]
    rcases Base31.forced C hd hk x hx with e|e|e <;> rw [e,ite_eq_right hx]
    · rw [a,mul_zero]
    · rw [b,mul_zero]
    · rw [c,mul_zero]
  have e := sum_congr (s₁ := univ) rfl (fun x _ => row x)
  have expand (s : ℤ) (w : ℕ) : s * test 31 w 1 =
      s * kraw 31 w 3 + s * kraw 31 w 2 + 5 * (s * kraw 31 w 1) + 5 * (s * kraw 31 w 0) := by
    unfold test
    ring
  simp only [expand,sum_add_distrib,← mul_sum,local_macWilliams,← neighbours_translate,
    eq,hk,sum_ite_eq',mem_univ,ite_true] at e
  dsimp only
  omega

/-- The length-32 Krawtchouk combination used in the radius-four packing identity. -/
private def quartic (w : ℕ) : ℤ :=
  kraw 32 w 4 + 8 * kraw 32 w 3 + 10 * kraw 32 w 2 + 40 * kraw 32 w 1 + 40 * kraw 32 w 0

private theorem quartic_eval :
    quartic 0 = 81920 ∧ quartic 32 = 0 ∧
    quartic 12 = 0 ∧ quartic 16 = 0 ∧ quartic 20 = 0 := by
  simp only [quartic,eval_row]
  decide +kernel

open scoped Classical in
theorem packing32 (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 11) (y : Fin 32 → ZMod 2) :
    let N := neighbours (dual C) y
    N 4 + 8 * N 3 + 10 * N 2 + 40 * N 1 + 40 * N 0 = 40 := by
  let : Fintype C := Fintype.ofFinite _
  let T := univ.filter fun i => y i ≠ 0
  have eq : binaryWord T = y := support_word y
  obtain ⟨z,top,a,b,c⟩ := quartic_eval
  have row (x : C) : character T x.val * quartic (wt x.val) =
      if x = 0 then 81920 else 0 := by
    by_cases hx : x = 0
    · subst x
      simp [character,Class32.wt_zero,z]
    rw [ite_eq_right hx]
    by_cases h1 : x.val = Sharp32.ones
    · rw [h1,Sharp32.wt_ones,top,mul_zero]
    rcases (Parent32.forced C hd hk).2 x hx h1 with e|e|e <;> rw [e]
    · rw [a,mul_zero]
    · rw [b,mul_zero]
    · rw [c,mul_zero]
  have e := sum_congr (s₁ := univ) rfl (fun x _ => row x)
  have expand (s : ℤ) (w : ℕ) : s * quartic w =
      s * kraw 32 w 4 + 8 * (s * kraw 32 w 3) + 10 * (s * kraw 32 w 2) +
      40 * (s * kraw 32 w 1) + 40 * (s * kraw 32 w 0) := by
    unfold quartic
    ring
  simp only [expand,sum_add_distrib,← mul_sum,local_macWilliams,← neighbours_translate,
    eq,hk,sum_ite_eq',mem_univ,ite_true] at e
  dsimp only
  omega

open scoped Classical in
private theorem below (D : Space n) (y : Fin n → ZMod 2) (r : ℕ) :
    (∀ x : D, r ≤ wt (x.val + y)) ↔ ∀ k < r, neighbours D y k = 0 := by
  constructor
  · intro h k hk
    by_contra! hn
    obtain ⟨x,hx⟩ := (neighbours_pos D y k).mp (Nat.pos_of_ne_zero hn)
    exact (not_le.mpr hk) (hx ▸ h x)
  · intro h x
    by_contra! hr
    have p := (neighbours_pos D y _).mpr ⟨x,rfl⟩
    rw [h _ hr] at p
    exact Nat.lt_irrefl _ p

open scoped Classical in
/-- The dual has Hamming covering radius three.
Each centre at distance three has exactly five nearest dual words. -/
theorem radius31 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) :
    (∀ y : Fin 31 → ZMod 2, ∃ x : dual C, wt (x.val + y) ≤ 3) ∧
    (∃ y : Fin 31 → ZMod 2, ∀ x : dual C, 3 ≤ wt (x.val + y)) ∧
    (∀ y : Fin 31 → ZMod 2, (∀ x : dual C, 3 ≤ wt (x.val + y)) →
      neighbours (dual C) y 3 = 5) := by
  have count (y : Fin 31 → ZMod 2) (h : ∀ x : dual C, 3 ≤ wt (x.val + y)) :
      neighbours (dual C) y 3 = 5 := by
    have z := (below _ _ _).mp h
    have e := packing31 C hd hk y
    dsimp only at e
    rw [z 2 (by decide),z 1 (by decide),z 0 (by decide)] at e
    omega
  refine ⟨?_,?_,count⟩
  · intro y
    by_contra! bad
    have z := (below (dual C) y 4).mp (fun x => bad x)
    have e := count y (fun x => Nat.le_of_lt (bad x))
    rw [z 3 (by decide)] at e
    contradiction
  · obtain ⟨d,_,c⟩ := dual31 C hd hk
    obtain ⟨T,nt,empty⟩ := available C 5 3 (by rw [c]; decide +kernel)
    refine ⟨binaryWord T,(below _ _ _).mpr ?_⟩
    intro k hk'
    rw [neighbours_translate,translate_boundary C 5 d (by decide) T k (by omega),nt,empty]
    simp [show 3 ≠ k by omega]

open scoped Classical in
/-- The dual has Hamming covering radius four.
Each centre at distance four has exactly forty nearest dual words. -/
theorem radius32 (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 11) :
    (∀ y : Fin 32 → ZMod 2, ∃ x : dual C, wt (x.val + y) ≤ 4) ∧
    (∃ y : Fin 32 → ZMod 2, ∀ x : dual C, 4 ≤ wt (x.val + y)) ∧
    (∀ y : Fin 32 → ZMod 2, (∀ x : dual C, 4 ≤ wt (x.val + y)) →
      neighbours (dual C) y 4 = 40) := by
  have count (y : Fin 32 → ZMod 2) (h : ∀ x : dual C, 4 ≤ wt (x.val + y)) :
      neighbours (dual C) y 4 = 40 := by
    have z := (below _ _ _).mp h
    have e := packing32 C hd hk y
    dsimp only at e
    rw [z 3 (by decide),z 2 (by decide),z 1 (by decide),z 0 (by decide)] at e
    omega
  refine ⟨?_,?_,count⟩
  · intro y
    by_contra! bad
    have z := (below (dual C) y 5).mp (fun x => bad x)
    have e := count y (fun x => Nat.le_of_lt (bad x))
    rw [z 4 (by decide)] at e
    contradiction
  · obtain ⟨d,_,c⟩ := dual32 C hd hk
    obtain ⟨T,nt,empty⟩ := available C 6 4 (by rw [c]; decide +kernel)
    refine ⟨binaryWord T,(below _ _ _).mpr ?_⟩
    intro k hk'
    rw [neighbours_translate]
    by_cases odd : k = 3
    · subst k
      apply card_eq_zero.mpr
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro U hu
      obtain ⟨nu,check⟩ := (mem_translateAt C T U 3).mp hu
      have e := check ⟨Sharp32.ones,(Parent32.forced C hd hk).1⟩
      change (∑ i ∈ T ∆ U, Sharp32.ones i) = 0 at e
      rw [sum_xor] at e
      unfold Sharp32.ones at e
      rw [sum_const,sum_const,nt,nu] at e
      exact (by decide : ¬ ((4 : ℕ) • (1 : ZMod 2) + (3 : ℕ) • 1 = 0)) e
    · rw [translate_boundary C 6 d (by decide) T k (by omega),nt,empty]
      simp [show 4 ≠ k by omega]

end
end LeanPool.ShortBinaryCodes.General.BinaryDual

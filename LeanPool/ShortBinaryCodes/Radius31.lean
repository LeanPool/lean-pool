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

public import LeanPool.ShortBinaryCodes.Distance31

/-! Uniqueness of the deepest coset comes from uniqueness of the
extension at a marked position. No covering-radius table is used. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Distance31
open Finset Sharp32 Pad31
noncomputable section
/-- Append a one to a word of length 31. -/
private def mark (y : Word) : Fin 32 → ZMod 2 :=
  Fin.snoc (α := fun _ => ZMod 2) y 1

private theorem mark_last (y : Word) : mark y (Fin.last 31) = 1 := by
  simp only [mark, Fin.snoc_last]

private theorem mark_cast (y : Word) (i : Fin 31) : mark y i.castSucc = y i := by
  simp [mark]

private theorem mark_plus (x y : Word) :
    wt (padWord x + mark y) = wt (x + y) + 1 := by
  simp only [wt,card_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [Pi.add_apply,pad_last,pad_cast,mark_cast,mark_last,zero_add]
  simp

/-- Extend the padded code by the span of the marked word. -/
private def joinWord (C : Space 31) (y : Word) : Space 32 :=
  pad C ⊔ Submodule.span (ZMod 2) {mark y}

open scoped Classical in
private theorem join_rank (C : Space 31) (y : Word) :
    Module.finrank (ZMod 2) (joinWord C y) = Module.finrank (ZMod 2) C + 1 := by
  have ne : mark y ≠ 0 := by
    intro e
    have h := congrFun e (Fin.last 31)
    rw [mark_last] at h
    exact one_ne_zero h
  have out : mark y ∉ pad C := by
    intro e
    have h := ((mem_pad C _).mp e).2
    rw [mark_last] at h
    exact one_ne_zero h
  have dis := (Submodule.disjoint_span_singleton' ne).mpr out
  have e := Submodule.finrank_sup_add_finrank_inf_eq (pad C)
    (Submodule.span (ZMod 2) {mark y})
  rw [dis.eq_bot,finrank_bot,add_zero,finrank_span_singleton ne,finrank_pad] at e
  exact e

variable {C : Space 31} (hd : far C) (hk : Module.finrank (ZMod 2) C = 10)

include hd in
private theorem join_distance (y : Word) (h : ∀ x : C, 11 ≤ wt (x.val + y)) :
    far (joinWord C y) := by
  rintro ⟨z,hz⟩ nz
  obtain ⟨w,hw,t,ht,e⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ht
  obtain ⟨x,rfl⟩ := (show ∃ x : C, padWord x.val = w from hw)
  change 12 ≤ wt z
  have bits : a = 0 ∨ a = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a
  rcases bits with rfl | rfl
  · rw [zero_smul,add_zero] at e
    rw [← e, weight_pad]
    apply hd x
    intro eq
    apply nz
    apply Subtype.ext
    change z = 0
    rw [← e, eq]
    exact map_zero padWord
  · rw [one_smul] at e
    rw [← e, mark_plus]
    exact Nat.succ_le_succ (h x)

/-- Bitwise complement of a binary word. -/
def anti (y : Word) : Word := fun i => y i + 1

open scoped Classical in
theorem add_anti (x y : Word) :
    wt (x + anti y) + wt (x + y) = 31 := by
  have b : ∀ a : ZMod 2, a + 1 ≠ 0 ↔ ¬ a ≠ 0 := by decide
  rw [add_comm]
  simp only [wt, Pi.add_apply, anti, ← add_assoc, b, card_filter_add_card_filter_not,
    card_univ,Fintype.card_fin]

open scoped Classical in
include hd hk in
theorem deepest_iff (y : Word) :
    (∀ x : C, 11 ≤ wt (x.val + y)) ↔ anti y ∈ C := by
  constructor
  · intro h
    have j := join_distance hd y h
    have r : Module.finrank (ZMod 2) (joinWord C y) = 11 := (join_rank C y).trans (by omega)
    have i : pad C ≤ joinWord C y := le_sup_left
    have e := (unique_extension C hd hk).unique
      (show far (joinWord C y) ∧ _ ∧ _ from ⟨j,r,i⟩)
      (show far (extension (pad C)) ∧ _ ∧ _ from
        ⟨(extend_optimal C hd hk).1,(extend_optimal C hd hk).2,le_extension _⟩)
    have k : mark y ∈ extension (pad C) := by
      rw [← e]
      exact (show Submodule.span (ZMod 2) {mark y} ≤ joinWord C y from le_sup_right)
        (Submodule.mem_span_singleton_self _)
    obtain ⟨z,a,ea⟩ := (mem_extension_iff _ _).mp k
    have a1 : a = 1 := by
      have u := congrFun ea (Fin.last 31)
      simpa only [Pi.add_apply,zero_last,Pi.smul_apply,ones,smul_eq_mul,
        mul_one,zero_add,mark_last] using u
    have eq : anti y = fun i : Fin 31 => z.val i.castSucc := by
      funext i
      have u := congrFun ea i.castSucc
      simp only [a1,one_smul,Pi.add_apply,ones,mark_cast] at u
      change y i + 1 = _
      rw [← u]
      exact (by decide : ∀ b : ZMod 2, b + 1 + 1 = b) _
    rw [eq]
    exact ((mem_pad C _).mp z.property).1
  · intro h x
    let z : C := x + ⟨_,h⟩
    have m : wt (x.val + anti y) ≤ 20 := by
      change wt z.val ≤ 20
      by_cases hz : z = 0
      · rw [hz]
        simp [wt]
      rcases Base31.forced C hd hk z hz with eq | eq | eq <;> omega
    have := add_anti x.val y
    omega

open scoped Classical in
theorem neighbours_anti (y : Word) (hy : anti y ∈ C) (t : ℕ) (ht : t ≤ 31) :
    neighbours C y t = countAt31 C (31-t) := by
  let : Fintype C := Fintype.ofFinite C
  let z : C := ⟨_,hy⟩
  let e := Equiv.addRight z
  have h (x : C) : wt (e x).val = 31-t ↔ wt (x.val + y) = t := by
    change wt (x.val + anti y) = 31-t ↔ _
    have := add_anti x.val y
    omega
  have p := Equiv.sum_comp e (fun x : C => if wt x.val = 31-t then (1:ℕ) else 0)
  simp only [h, ← card_filter] at p
  exact p

open scoped Classical in
include hd hk in
theorem outer_layer (y : Word) :
    (∀ x : C, 11 ≤ wt (x.val + y)) ↔
      anti y ∈ C ∧ neighbours C y 11 = 186 ∧
      neighbours C y 15 = 527 ∧ neighbours C y 19 = 310 := by
  rw [deepest_iff hd hk]
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  obtain ⟨a,b,c⟩ := spectrum C (Base31.forced C hd hk) hk
  exact ⟨(neighbours_anti y h 11 (by decide)).trans c,
    (neighbours_anti y h 15 (by decide)).trans b,
    (neighbours_anti y h 19 (by decide)).trans a⟩

open scoped Classical in
include hd hk in
theorem radius :
    (∀ y : Word, ∃ x : C, wt (x.val + y) ≤ 11) ∧
    (∃ y : Word, ∀ x : C, 11 ≤ wt (x.val + y)) := by
  constructor
  · intro y
    by_contra! t
    have h := (outer_layer hd hk y).mp (fun x => Nat.le_of_lt (t x))
    have p : 0 < neighbours C y 11 := by rw [h.2.1]; decide
    unfold neighbours at p
    obtain ⟨x,hx⟩ := card_pos.mp p
    exact (Nat.ne_of_gt (t x)) (mem_filter.mp hx).2
  · refine ⟨fun _ => 1, (deepest_iff hd hk _).mpr ?_⟩
    have e : anti (fun _ => 1) = 0 := by funext i; exact (by decide : (1:ZMod 2)+1 = 0)
    rw [e]
    exact C.zero_mem

theorem anti_involutive : Function.Involutive anti := by
  intro y
  funext i
  exact (by decide : ∀ b : ZMod 2, b + 1 + 1 = b) _

include hd hk in
theorem farthest_count :
    Nat.card {y : Word // ∀ x : C, 11 ≤ wt (x.val + y)} = 1024 := by
  let f : Word ≃ Word := ⟨anti,anti,anti_involutive,anti_involutive⟩
  let e : {y : Word // ∀ x : C, 11 ≤ wt (x.val + y)} ≃ C :=
    f.subtypeEquiv (deepest_iff hd hk)
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2),hk,
    Nat.card_eq_fintype_card,ZMod.card]
  decide

end
end LeanPool.ShortBinaryCodes.General.Distance31

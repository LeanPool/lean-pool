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

public import LeanPool.ShortBinaryCodes.Split32
import Mathlib.Tactic.FinCases

/-! Split the coordinates into two blocks of six and a residual block of twenty. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Class32
open Finset Sharp32 Proj32
noncomputable section

open scoped Classical in
/-- The two six-sets are supports of checks and their union is a word.
The word on the twenty remaining positions is therefore available too. -/
def Blocks (D : Space 32) (e : Frame) : Prop :=
  (∀ x : D, ∑ i, x.val (left e i) = 0) ∧ (∀ x : D, ∑ i, x.val (right e i) = 0) ∧
  ∃ b : D, (∀ i, b.val (left e i) = 0) ∧ (∀ i, b.val (right e i) = 0) ∧
    ∀ j, b.val (back e j) = 1

open scoped Classical in
theorem frame {D : Space 32} (hd : Good D) (a : D) (ha : wt a.val = 12) :
    ∃ e : Frame, Blocks D e := by
  let A := supp a.val
  have na : A.card = 12 := ha
  obtain ⟨P,hp,nP,cP⟩ := check_exists hd a ha
  let Q := A \ P
  have nQ : Q.card = 6 := by
    have t := card_sdiff_add_card_eq_card (show P ⊆ A from hp)
    change (A \ P).card = 6
    omega
  let B := Aᶜ
  have nB : B.card = 20 := by simp [B,card_compl,na]
  have cQ : Check D Q := by
    intro x
    have eq := sum_sdiff (f := x.val) (show P ⊆ A from hp)
    rw [cP x,add_zero] at eq
    exact eq.trans (support_check hd a x)
  let p := (equivFinOfCardEq nP).symm
  let q := (equivFinOfCardEq nQ).symm
  let r := (equivFinOfCardEq nB).symm
  let f : Shape → Fin 32 := Sum.elim (fun i => (p i).val)
    (Sum.elim (fun i => (q i).val) (fun j => (r j).val))
  have sur : Function.Surjective f := by
    intro x
    by_cases h : x ∈ A
    · by_cases i : x ∈ P
      · exact ⟨.inl (p.symm ⟨x,i⟩), by simp [f]⟩
      · have j : x ∈ Q := mem_sdiff.mpr ⟨h,i⟩
        exact ⟨.inr (.inl (q.symm ⟨x,j⟩)), by simp [f]⟩
    · have j : x ∈ B := mem_compl.mpr h
      exact ⟨.inr (.inr (r.symm ⟨x,j⟩)), by simp [f]⟩
  let e : Frame := Equiv.ofBijective f
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,by simp [Shape]⟩)
  refine ⟨e,?_,?_,a + ⟨ones,hd.1.1⟩,?_,?_,?_⟩
  · intro x
    exact (Fintype.sum_equiv p _ (fun i : P => x.val i.val) (fun _ => rfl)).trans
      ((sum_subtype P (fun _ => Iff.rfl) x.val).symm.trans (cP x))
  · intro x
    exact (Fintype.sum_equiv q _ (fun i : Q => x.val i.val) (fun _ => rfl)).trans
      ((sum_subtype Q (fun _ => Iff.rfl) x.val).symm.trans (cQ x))
  · intro i
    have h := (mem_filter.mp (hp (p i).property)).2
    change a.val (p i).val + 1 = 0
    exact (sumzero _ _).mpr ((bit _).resolve_left h)
  · intro i
    have h := (mem_filter.mp (mem_sdiff.mp (q i).property).1).2
    change a.val (q i).val + 1 = 0
    exact (sumzero _ _).mpr ((bit _).resolve_left h)
  · intro j
    have h := mem_compl.mp (r j).property
    have h0 : a.val (r j).val = 0 := by_contra fun ne =>
      h (mem_filter.mpr ⟨mem_univ _,ne⟩)
    change a.val (r j).val + 1 = 1
    rw [h0,zero_add]

/-- A codeword realizes the two head blocks and the tail in the specified frame. -/
def Row (D : Space 32) (e : Frame) (x y : Half) (w : Tail) : Prop :=
  ∃ a : D, (∀ i, a.val (left e i) = x i) ∧ (∀ i, a.val (right e i) = y i) ∧
    ∀ j, a.val (back e j) = w j

theorem join_eq {α : Type} {e : Frame} {x y : Fin 32 → α}
    (h₁ : ∀ i, x (left e i) = y (left e i))
    (h₂ : ∀ i, x (right e i) = y (right e i))
    (h₃ : ∀ j, x (back e j) = y (back e j)) : x = y := by
  funext k
  obtain ⟨i|i|j,rfl⟩ := e.surjective k
  · exact h₁ i
  · exact h₂ i
  · exact h₃ j

open scoped Classical in
theorem split_wt (e : Frame) (w : Word) :
    wt w = wt (w ∘ left e) + wt (w ∘ right e) + wt (w ∘ back e) := by
  simp only [wt,card_filter]
  have eq := Fintype.sum_equiv e (fun i => if w (e i) ≠ 0 then 1 else 0)
    (fun k => if w k ≠ 0 then 1 else (0:ℕ)) (fun _ => rfl)
  rw [← eq,Fintype.sum_sum_type,Fintype.sum_sum_type,add_assoc]
  rfl

variable {D : Space 32} {e : Frame} {x x' y y' : Half} {w w' : Tail}

theorem Row.add (h : Row D e x y w) (k : Row D e x' y' w') :
    Row D e (x+x') (y+y') (w+w') := by
  obtain ⟨a,h₁,h₂,h₃⟩ := h
  obtain ⟨b,k₁,k₂,k₃⟩ := k
  exact ⟨a+b,fun i => congrArg₂ (·+·) (h₁ i) (k₁ i),
    fun i => congrArg₂ (·+·) (h₂ i) (k₂ i),fun i => congrArg₂ (·+·) (h₃ i) (k₃ i)⟩

open scoped Classical in
theorem Row.totals (hd : Good D) (h : Row D e x y w) :
    let z := wt x + wt y + wt w
    z = 0 ∨ z = 12 ∨ z = 16 ∨ z = 20 ∨ z = 32 := by
  obtain ⟨a,hx,hy,hw⟩ := h
  have hs := split_wt e a.val
  rw [show a.val ∘ left e = x from funext hx, show a.val ∘ right e = y from funext hy,
      show a.val ∘ back e = w from funext hw] at hs
  dsimp only
  rw [← hs]
  by_cases h0 : a = 0
  · exact .inl (by simp [h0,wt])
  by_cases h1 : a.val = ones
  · rw [h1,wt_ones]
    exact .inr (.inr (.inr (.inr rfl)))
  rcases hd.1.2 a h0 h1 with h|h|h <;> omega

/-- The twenty-bit tail with every entry equal to one. -/
def full : Tail := fun _ => 1

open scoped Classical in
theorem wt_full (w : Tail) : wt w + wt (w + full) = 20 := by
  have bit' : ∀ a : ZMod 2, a + 1 ≠ 0 ↔ ¬ a ≠ 0 := by decide
  simp only [wt, Pi.add_apply, full, bit', card_filter_add_card_filter_not,
    card_univ, Fintype.card_fin]

theorem wt_zero {n : ℕ} : wt (0 : Fin n → Bit) = 0 := by simp [wt]

open scoped Classical in
theorem wt_zero_iff {n : ℕ} (z : Fin n → Bit) : wt z = 0 ↔ z = 0 := by
  refine ⟨?_,fun h => h.symm ▸ wt_zero⟩
  intro h
  have := card_eq_zero.mp h
  funext i
  by_contra hn
  exact notMem_empty i (this ▸ (show i ∈ univ.filter fun j => z j ≠ 0 from
    mem_filter.mpr ⟨mem_univ _,hn⟩))

theorem residual (hd : Good D) (hb : Row D e 0 0 full) (h : Row D e 0 0 w) :
    w = 0 ∨ w = full := by
  have h₁ := h.totals hd
  have h₂ := (h.add hb).totals hd
  have eq := wt_full w
  simp only [add_zero,wt_zero,zero_add] at h₁ h₂
  rcases show wt w = 0 ∨ wt (w+full) = 0 by omega with h|h
  · exact .inl ((wt_zero_iff _).mp h)
  · have t := (wt_zero_iff _).mp h
    exact .inr (funext fun i => (sumzero _ _).mp (congrFun t i))

end
end LeanPool.ShortBinaryCodes.General.Class32

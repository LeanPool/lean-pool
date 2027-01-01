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

public import LeanPool.ShortBinaryCodes.Peer32CoreDefs

/-! The six values on an affine frame determine each affine function. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32 Group32 Sharp32
noncomputable section

namespace CodeFrame
/-- Binary scalar field for the affine chart. -/
abbrev B := ZMod 2
/-- Six values specifying an affine function. -/
abbrev Six := B × B × B × B × B × B

/-- Sample a word at zero and at the five basis vectors. -/
def values (w : W) : Six := (w 0,w 1,w 2,w 4,w 8,w 16)

/-- Assemble the affine word from its six sampled values. -/
def form (v : Six) : W :=
  let (a,b,c,d,e,f) := v
  a • rows3 0 + (b+a) • rows3 1 + (c+a) • rows3 2 +
    (d+a) • rows3 3 + (e+a) • rows3 4 + (f+a) • rows3 5

theorem values_form (v : Six) : values (form v) = v :=
  by
    obtain ⟨a,b,c,d,e,f⟩ := v
    change (a*1 + (b+a)*0 + (c+a)*0 + (d+a)*0 + (e+a)*0 + (f+a)*0,
      a*1 + (b+a)*1 + (c+a)*0 + (d+a)*0 + (e+a)*0 + (f+a)*0,
      a*1 + (b+a)*0 + (c+a)*1 + (d+a)*0 + (e+a)*0 + (f+a)*0,
      a*1 + (b+a)*0 + (c+a)*0 + (d+a)*1 + (e+a)*0 + (f+a)*0,
      a*1 + (b+a)*0 + (c+a)*0 + (d+a)*0 + (e+a)*1 + (f+a)*0,
      a*1 + (b+a)*0 + (c+a)*0 + (d+a)*0 + (e+a)*0 + (f+a)*1) = (a,b,c,d,e,f)
    have rem : ∀ u t : B, u + (t+u) = t := by decide +kernel
    simp only [mul_one,mul_zero,add_zero,rem]

open scoped Classical in
theorem values_inj {x y : W} (hx : x ∈ flat) (hy : y ∈ flat)
    (e : values x = values y) : x = y := by
  simp only [values,Prod.mk.injEq] at e
  obtain ⟨h0,h1,h2,h4,h8,h16⟩ := e
  have step : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 8 ∨ i = 16 ∨
      ∃ j : I, j < i ∧ i ^^^ j < i := by
    let first : I → I := ![0,1,2,1,4,1,2,1,8,1,2,1,4,1,2,1,16,1,2,1,4,1,2,1,8,1,2,1,4,1,2,1]
    have table : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 8 ∨ i = 16 ∨
        first i < i ∧ i ^^^ first i < i := by unfold first; decide +kernel
    intro i
    exact (table i).imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (fun h => ⟨_,h⟩))))))
  have all (n : ℕ) : ∀ i : I, i.val = n → x i = y i := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      rcases step i with rfl|rfl|rfl|rfl|rfl|rfl|⟨j,hj,hk⟩
      · exact h0
      · exact h1
      · exact h2
      · exact h4
      · exact h8
      · exact h16
      · have u := ih j.val (hi ▸ hj) j rfl
        have v := ih (i ^^^ j).val (hi ▸ hk) _ rfl
        have cancel : (i ^^^ j) ^^^ j = i := by
          apply Fin.ext
          rw [Fin.xor_val_of_two_pow (w := 5),Fin.xor_val_of_two_pow (w := 5),
            Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
        have r := hx (i ^^^ j) j
        rw [cancel,v,u,h0] at r
        exact r.trans ((congrArg y cancel).symm.trans (hy (i ^^^ j) j)).symm
  exact funext (fun i => all i.val i rfl)

open scoped Classical in
private theorem test : ∀ k : Fin 11, 0 < k.val → k.val < 6 →
    ∀ i : I, rows3 k i = if i.val.testBit (k.val - 1) then 1 else 0 := by decide +kernel

open scoped Classical in
private theorem aff_row (j : Fin 11) (hj : j.val < 6) : rows3 j ∈ flat :=
  by
    intro x y
    by_cases hz : j = 0
    · subst j
      have one : ∀ i : I, rows3 0 i = 1 := by decide +kernel
      rw [one,one,one,one]
      decide +kernel
    have pos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hz (Fin.ext h))
    have k := test j pos hj
    rw [k,k,k,k,Fin.xor_val_of_two_pow (w := 5),Nat.testBit_xor]
    change _ = _ + (if Nat.testBit 0 _ then _ else _)
    rw [Nat.zero_testBit]
    cases x.val.testBit (j.val - 1) <;> cases y.val.testBit (j.val - 1) <;> decide +kernel

open scoped Classical in
theorem form_flat (v : Six) : form v ∈ flat := by
  have term (a : B) (i : Fin 11) (hi : i.val < 6) : a • rows3 i ∈ flat := by
    rcases Class32.bit a with rfl|rfl
    · rw [zero_smul]
      intro x y
      simp
    · rw [one_smul]
      exact aff_row i hi
  have add {u v : W} (hu : u ∈ flat) (hv : v ∈ flat) : u+v ∈ flat := by
    intro x y
    simp only [Pi.add_apply,hu x y,hv x y]
    ac_rfl
  obtain ⟨a,b,c,d,e,f⟩ := v
  unfold form
  apply add (add (add (add (add (term a 0 (by decide)) (term (b+a) 1 (by decide)))
    (term (c+a) 2 (by decide))) (term (d+a) 3 (by decide))) (term (e+a) 4 (by decide)))
    (term (f+a) 5 (by decide))

open scoped Classical in
theorem included {D : Space 32} (h : D = D3 ∨ D = D5) (v : Six) : form v ∈ D := by
  have term (a : B) (i : Fin 11) (hi : i.val < 6) : a • rows3 i ∈ D := by
    apply D.smul_mem
    rcases h with rfl|rfl
    · exact Submodule.subset_span (s := Set.range rows3) ⟨i,rfl⟩
    · refine Submodule.subset_span (s := Set.range rows5) ⟨i,?_⟩
      exact funext ((by decide +kernel : ∀ j : Fin 11, j.val < 6 → ∀ t, rows5 j t = rows3 j t)
        i hi)
  obtain ⟨a,b,c,d,e,f⟩ := v
  exact D.add_mem (D.add_mem (D.add_mem (D.add_mem (D.add_mem (term a 0 (by decide))
    (term (b+a) 1 (by decide))) (term (c+a) 2 (by decide))) (term (d+a) 3 (by decide)))
    (term (e+a) 4 (by decide))) (term (f+a) 5 (by decide))

open scoped Classical in
theorem contained {D : Space 32} (h : D = D3 ∨ D = D5) (w : W) (hw : w ∈ flat) : w ∈ D := by
  have recovers : form (values w) = w :=
    values_inj (form_flat (values w)) hw (values_form (values w))
  exact recovers ▸ included h (values w)

open scoped Classical in
theorem separates {a b : I} (h : ∀ w ∈ flat, w a = w b) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 5
  · let k : Fin 11 := ⟨i+1, by omega⟩
    have pos : 0 < k.val := Nat.succ_pos i
    have hn : k.val < 6 := Nat.succ_lt_succ hi
    have eq := h _ (aff_row k hn)
    rw [test k pos hn,test k pos hn,show k.val-1 = i from rfl] at eq
    cases h1 : a.val.testBit i <;> cases h2 : b.val.testBit i <;>
      simp [h1,h2] at eq <;> rfl
  · have n : 32 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i)
    rw [Nat.testBit_lt_two_pow (a.isLt.trans_le n),Nat.testBit_lt_two_pow (b.isLt.trans_le n)]

end CodeFrame

open scoped Classical in
theorem flat_size : Nat.card flat = 64 := by
  let f : flat → CodeFrame.Six := fun w => CodeFrame.values w.val
  have inj : Function.Injective f := by
    intro u v h
    exact Subtype.ext (CodeFrame.values_inj u.property v.property h)
  have sur : Function.Surjective f := by
    intro y
    refine ⟨⟨CodeFrame.form y,CodeFrame.form_flat y⟩,?_⟩
    exact CodeFrame.values_form y
  have two : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  refine (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).trans ?_
  change Nat.card (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) = 64
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_prod,two]

end
end LeanPool.ShortBinaryCodes.General.Peer32

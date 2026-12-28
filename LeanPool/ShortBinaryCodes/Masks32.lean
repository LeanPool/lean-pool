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

public import LeanPool.ShortBinaryCodes.Tail32
public import LeanPool.ShortBinaryCodes.Reframe32
import Mathlib.Tactic.FinCases

/-! Translate row weights and pair sums into tests on packed binary masks. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Class32
open Finset Sharp32 Proj32
noncomputable section

open Clique32
/-- The five prescribed masks in the row encoding. -/
def arms : Fin 5 → ℕ := ![181689,805547,430894,582604,984048]
/-- The five-bit vector of ones. -/
def high : Vec := fun _ => 1

theorem armBit : ∀ i : Fin 5, ∀ j : Fin 20, tail (arms i) j = model j i := by decide +kernel
theorem oneBit : ∀ j : Fin 20, tail 1047552 j = dot high (model j) := by decide +kernel
theorem armWt : ∀ i : Fin 5, wt (evenRow (unit i)) = 2 := by decide +kernel
open scoped Classical in
theorem armPair : ∀ i j : Fin 5, i ≠ j → wt (evenRow (unit i) + evenRow (unit j)) = 2 := by
  decide +kernel
open scoped Classical in
theorem mask_cases : ∀ s ∈ masks, (∃ i, s = arms i) ∨
    ∃ i j, i ≠ j ∧ s = arms i ^^^ arms j := by decide +kernel
theorem armLt : ∀ i : Fin 5, arms i < 2^20 := by decide +kernel
theorem even_high : evenRow high = fun _ => 1 :=
  funext (by decide +kernel : ∀ i, evenRow high i = 1)
theorem highWt : wt (evenRow high) = 6 := by decide +kernel

variable {D : Space 32} {e : Frame} {q : Fin 20 → Vec}

theorem arm_row (hp : First D e model) (i : Fin 5) :
    Row D e (evenRow (unit i)) 0 (tail (arms i)) := by
  rw [funext (armBit i)]
  exact hp i

open scoped Classical in
theorem mask_row (hp : First D e model) (s : ℕ) (hs : s ∈ masks) :
    s < 2^20 ∧ ∃ x : Half, wt x = 2 ∧ Row D e x 0 (tail s) := by
  rcases mask_cases s hs with ⟨i,rfl⟩ | ⟨i,j,ne,rfl⟩
  · exact ⟨armLt i,_,armWt i,arm_row hp i⟩
  · refine ⟨Nat.xor_lt_two_pow (armLt i) (armLt j),_,armPair i j ne,?_⟩
    rw [tail_xor]
    simpa only [add_zero] using (arm_row hp i).add (arm_row hp j)

theorem high_row (hp : First D e model) : Row D e (evenRow high) 0 (tail 1047552) := by
  rw [funext oneBit]
  exact hp.row high

theorem valid (hd : Good D) (hb : Blocks D e) (hp : First D e model)
    {y : Half} {v : Tail} (hy : wt y = 2) (hr : Row D e 0 y v) (hz : v 19 = 0) :
    Valid (pack v) := by
  have eq (x : Half) (s : ℕ) (hlt : s < 2^20) (hw : wt x = 2 ∨ wt x = 6)
      (h : Row D e x 0 (tail s)) :
      pop (pack v ^^^ s) = 8 ∨ pop (pack v ^^^ s) = 12 := by
    rw [pop_ok _ (Nat.xor_lt_two_pow (pack_bound _) hlt),tail_xor,unpack]
    have u := hr.add h
    rw [zero_add,add_zero] at u
    exact (row_bounds hd hb.2.2 u).2 (by omega)
  refine ⟨pack_small hz,?_,eq _ _ (by decide) (.inr highWt) (high_row hp),?_⟩
  · rw [pop_ok _ (pack_bound _),unpack]
    exact (row_bounds hd hb.2.2 hr).1 (by rw [wt_zero,hy])
  · intro s hs
    obtain ⟨hlt,x,hw,h⟩ := mask_row hp _ hs
    exact eq x s hlt (.inl hw) h

/-- Pack each specified coordinate of the twenty vectors into a row label. -/
def labels (q : Fin 20 → Vec) (i : Fin 5) := pack (fun j => q j i)

theorem valid_one (hd : Good D) (hb : Blocks D e) (hp : First D e model) (hq : Second D e q)
    (hz : q 19 = 0) (i : Fin 5) : Valid (labels q i) :=
  valid hd hb hp (armWt i) (hq i) (congrFun hz i)

open scoped Classical in
theorem valid_pair (hd : Good D) (hb : Blocks D e) (hp : First D e model) (hq : Second D e q)
    (hz : q 19 = 0) (i j : Fin 5) (hij : i ≠ j) : Valid (labels q i ^^^ labels q j) := by
  unfold labels
  rw [← pack_add]
  have h := (hq i).add (hq j)
  rw [add_zero] at h
  apply valid hd hb hp (armPair i j hij) h
  simp [hz]

open scoped Classical in
theorem distinct (hd : Good D) (hb : Blocks D e) (hp : First D e model) (hq : Second D e q)
    (hz : q 19 = 0) : Function.Injective (labels q) := by
  intro i j eq
  by_contra ne
  have h := (valid_pair hd hb hp hq hz i j ne).2.1
  rw [eq,Nat.xor_self] at h
  exact (by decide : pop 0 ≠ 10) h

theorem sum_labels (q : Fin 20 → Vec) :
    pack (fun j => dot high (q j)) =
    labels q 0 ^^^ labels q 1 ^^^ labels q 2 ^^^ labels q 3 ^^^ labels q 4 := by
  unfold labels
  rw [← pack_add,← pack_add,← pack_add,← pack_add]
  congr 1
  funext j
  simp [dot,high,Fin.sum_univ_succ,add_assoc]

open scoped Classical in
theorem total (hd : Good D) (hb : Blocks D e) (hp : First D e model) (hq : Second D e q)
    (hz : q 19 = 0) :
    labels q 0 ^^^ labels q 1 ^^^ labels q 2 ^^^ labels q 3 ^^^ labels q 4 = 1023 := by
  rw [← sum_labels]
  let v := fun j => dot high (q j)
  have hv : v 19 = 0 := by simp [v,hz,dot]
  have on : Row D e (evenRow high) (evenRow high) full := by
    rw [even_high]
    exact ⟨⟨ones,hd.1.1⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have a := (high_row hp).add (hq.row high)
  rw [zero_add,add_zero] at a
  have b := a.add on
  rw [cancelFun] at b
  have he : tail 1047552 + full = tail 1023 :=
    funext (by decide +kernel : ∀ j : Fin 20, tail 1047552 j + full j = tail 1023 j)
  have h : Row D e 0 0 (tail 1023 + v) := by
    rw [← he,add_right_comm]
    exact b
  rcases residual hd hb.2.2 h with h0|h1
  · have heq : v = tail 1023 := funext fun i => ((sumzero _ _).mp (congrFun h0 i)).symm
    change pack v = 1023
    rw [heq]
    exact pack_tail (by decide)
  · have h' := congrFun h1 19
    rw [Pi.add_apply,hv,add_zero] at h'
    exact (by decide : tail 1023 19 ≠ full 19) h' |>.elim

end
end LeanPool.ShortBinaryCodes.General.Class32

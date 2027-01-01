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

public import LeanPool.ShortBinaryCodes.Hit32Mask
public import LeanPool.ShortBinaryCodes.Hyper32Defs

/-! Certified linear encodings for weight profiles and a non-extendible example. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Hyper32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

open Sharp32.Orbit32 Deep32

open Odd32 (I idx join digits addTable digits_add pop pop_eq load xor_add)
open Hit32 (bits)

/-- Each nonzero pair of table indices encodes a word of weight at least twelve. -/
abbrev sparse (l q : ℕ) :=
  ∀ a b : I, a = 0 ∧ b = 0 ∨ 12 ≤ pop (bits l q a b)

/-- An initial sum evaluated by cycling through indices modulo 32. -/
def series (f : I → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => series f n + f (idx n)

open scoped Classical in
theorem series_sum (f : I → ℕ) : series f 32 = ∑ a : I, f a := by
  have h (n : ℕ) : series f n = ∑ i ∈ range n, f (idx i) := by
    induction n with
    | zero => simp [series]
    | succ n ih => rw [series,ih,sum_range_succ]
  rw [h,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [idx,Nat.mod_eq_of_lt i.isLt]

open scoped Classical in
/-- Count of pairs of table indices encoding a word of weight k. -/
def histogram (l q k : ℕ) :=
  series (fun a => series (fun b => if pop (bits l q a b) = k then 1 else 0) 32) 32

open scoped Classical in
theorem encoder {l q : ℕ} {C : Space 32} (hl : addTable l) (hq : addTable q)
    (small : sparse l q) (span : ∀ x : W, x ∈ C ↔ ∃ a b : I, x = digits (bits l q a b)) :
    far C ∧ Module.finrank B C = 10 ∧ ∀ k : ℕ, countAt C k = histogram l q k := by
  let f (p : I × I) : C := ⟨digits (bits l q p.1 p.2), (span _).mpr ⟨p.1,p.2,rfl⟩⟩
  have surj : Function.Surjective f := by
    rintro ⟨w,hw⟩
    obtain ⟨i,j,rfl⟩ := (span _).mp hw
    exact ⟨(i,j),rfl⟩
  have add (a b c d : I) : digits (bits l q (join a c) (join b d)) =
      digits (bits l q a b) + digits (bits l q c d) := by
    simp only [bits,xor_add,digits_add hl,digits_add hq]
    ac_rfl
  have j0 : ∀ i j : I, join i j = 0 → i = j := by decide +kernel
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have e : digits (bits l q a b) = digits (bits l q c d) := congrArg Subtype.val he
    rcases small (join a c) (join b d) with h|h
    · exact Prod.ext (j0 a c h.1) (j0 b d h.2)
    · rw [pop_eq,add,e,cancelFun] at h
      simp [wt] at h
  have z : digits (bits l q 0 0) = 0 := by
    have e := add 0 0 0 0
    rwa [cancelFun,show join 0 0 = 0 by decide] at e
  let : Fintype C := Fintype.ofFinite _
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨w,hw⟩ ne
    obtain ⟨a,b,rfl⟩ := (span _).mp hw
    rcases small a b with ⟨rfl,rfl⟩|h
    · exact (ne (Subtype.ext z)).elim
    · exact (h.trans_eq (pop_eq _))
  · have n := Fintype.card_congr e
    rw [Fintype.card_prod,Fintype.card_fin,
      Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at n
    exact (Nat.pow_right_inj (by decide : 1 < 2)).mp (n.symm.trans (by decide : 32*32 = 2^10))
  · intro k
    have sum := Equiv.sum_comp e (fun x : C => if wt x.val = k then (1 : ℕ) else 0)
    rw [Fintype.sum_prod_type] at sum
    rw [countAt,card_filter,← sum,histogram]
    simp only [series_sum,pop_eq]
    rfl

end
end LeanPool.ShortBinaryCodes.General.Hyper32

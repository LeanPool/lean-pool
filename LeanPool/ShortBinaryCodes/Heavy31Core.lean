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

public import LeanPool.ShortBinaryCodes.Words31
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A heavy word of weight 28 or 30 makes it impossible that every
word of weight 14 meets all the missing positions of that heavy word.
The obstruction at weight 28 uses the *translated* second moment. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Base31
open Finset
noncomputable section
variable {C : Space 31}

open scoped Classical in
/-- The second word is nonzero wherever the first word vanishes. -/
def covers (x y : C) := ∀ i, x.val i = 0 → y.val i ≠ 0

open scoped Classical in
theorem coverage (x y : C) (h : covers x y) :
    wt x.val + wt y.val + wt (y+x).val = 62 := by
  have e : (missed x.val).filter (fun i => y.val i ≠ 0) = missed x.val :=
    filter_true_of_mem fun i hi => h i (mem_filter.mp hi).2
  have a := paired x y
  have b := size_missed x.val
  rw [e] at a
  omega

open scoped Classical in
private theorem split_sq (a b w : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b)
    (h : a + b = w) (hea : 2 ∣ a) (heb : 2 ∣ b)
    (hna : a ≠ 14) (hnb : b ≠ 14) (hw : w = 28 ∨ w = 30) :
    ((b : ℤ) - a)^2 = if w = 28 then 16 else 36 := by
  rcases hw with rfl|rfl
  · have : (b : ℤ) - a = 4 ∨ (b : ℤ) - a = -4 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  · have : (b : ℤ) - a = 6 ∨ (b : ℤ) - a = -6 := by omega
    rcases this with h | h <;> rw [h] <;> decide

open scoped Classical in
private theorem two_special {α : Type*} [Fintype α] (f : α → ℤ) (a b : α) (m k : ℤ)
    (hab : a ≠ b) (ha : f a = m) (hb : f b = m)
    (hc : ∀ x, x ≠ a → x ≠ b → f x = k) :
    ∑ x, f x = (Fintype.card α : ℤ) * k + 2 * (m-k) := by
  have eq (x : α) : f x = k + (if x = a then m-k else 0) +
      (if x = b then m-k else 0) := by
    by_cases hx : x = a
    · subst x; simp [ha,hab]
    by_cases hy : x = b
    · subst x; simp [hb,hab.symm]
    simp [hx,hy,hc _ hx hy]
  simp_rw [eq]
  simp [sum_add_distrib]
  ring

variable (hd : ∀ y : C, y ≠ 0 → 12 ≤ wt y.val)
  (he : ∀ y : C, 2 ∣ wt y.val) (x : C)
  (hw : wt x.val = 28 ∨ wt x.val = 30)
  (hc : ∀ y : C, wt y.val = 14 → covers x y)

open scoped Classical in
include hd he hw hc in
private theorem split_at (y : C) (hny : y ≠ 0) (hnz : y ≠ x)
    (h : wt y.val + wt (y + x).val = wt x.val) :
    amp (inside x.val) y.val ^ 2 =
      if wt x.val = 28 then (16:ℤ) else 36 := by
  have no (z : C) (h' : wt z.val + wt (z+x).val = wt x.val) : wt z.val ≠ 14 := by
    intro hz
    have := coverage x z (hc z hz)
    omega
  have h' : wt (y+x).val + wt (y+x+x).val = wt x.val := by
    rw [twice,add_comm]; exact h
  rw [amp_eq]
  exact split_sq _ _ _ (hd _ hny) (hd _ (sum_ne hnz)) h (he y) (he (y+x)) (no y h) (no (y+x) h') hw

open scoped Classical in
include hd he hw hc in
theorem central_count [Fintype (short x)] :
    (Fintype.card (short x) : ℤ) * coincidences (short x) (inside x.val) =
      Fintype.card (short x) * (if wt x.val = 28 then 16 else 36) +
        2 * ((wt x.val : ℤ)^2 - (if wt x.val = 28 then 16 else 36)) := by
  let t : short x := ⟨x,self_short x⟩
  have hn : (0 : short x) ≠ t := by
    intro h
    have e : x = 0 := congrArg Subtype.val h.symm
    rw [e] at hw
    simp [wt] at hw
  have h0 : wt (0 : Bits 31) = 0 := by simp [wt]
  rw [← moment_zero]
  apply two_special _ (0 : short x) t _ _ hn
  · change amp (inside x.val) (0 : Bits 31) ^ 2 = _
    rw [amp_eq,zero_add,h0,Nat.cast_zero,sub_zero]
  · change amp (inside x.val) x.val ^ 2 = _
    rw [amp_eq,show x.val + x.val = 0 from congrArg Subtype.val (plus_self x),
        h0,Nat.cast_zero,zero_sub,neg_sq]
  · intro y hy ht
    exact split_at hd he x hw hc y.val (fun e => hy (Subtype.ext e))
      (fun e => ht (Subtype.ext e)) (paired_short x y.val y.property)

open scoped Classical in
include hd he hc in
private theorem no28 (hw : wt x.val = 28)
    (hk : Module.finrank (ZMod 2) C = 10) : False := by
  let _ : Fintype (short x) := Fintype.ofFinite _
  let N := (Fintype.card (short x) : ℤ)
  let M := coincidences (short x) (inside x.val)
  have avg := central_count hd he x (.inl hw) hc
  rw [hw] at avg
  have eq : N * M = N * 16 + 1536 := by simp only [N,M]; norm_num at avg; linarith
  have low : 28 ≤ M := by
    have t := enough_coincidences (short x) (inside x.val)
    rw [size_inside,hw] at t
    exact t
  have r := short_rank x
  have hn : 128 ≤ N := by
    unfold N
    rw [size_rank]
    exact_mod_cast (show 2^7 ≤ 2^Module.finrank (ZMod 2) (short x) from
      Nat.pow_le_pow_right (by decide) (by omega))
  have hn' : N = 128 := by
    have := mul_le_mul_of_nonneg_left low (show 0 ≤ N from by omega)
    linarith
  have hr : Module.finrank (ZMod 2) (short x) = 7 := by
    by_contra h
    have t : 256 ≤ N := by
      unfold N
      rw [size_rank]
      exact_mod_cast (show 2^8 ≤ 2^Module.finrank (ZMod 2) (short x) from
        Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hb := size_missed x.val
  obtain ⟨v,hv⟩ := unit_lift x (by omega) (by omega)
  have val (y : short x) : amp (inside x.val) (y.val.val + v.val) ^ 2 = 36 := by
    let z : C := y.val + v
    have bound : wt z.val + wt (z+x).val = 30 := by
      have e : (missed x.val).filter (fun i => z.val i ≠ 0) =
          (missed x.val).filter (fun i => v.val i ≠ 0) := by
        refine filter_congr fun i hi => ?_
        have t := in_short.mp y.property i (mem_filter.mp hi).2
        change y.val.val i + v.val i ≠ 0 ↔ _
        rw [t,zero_add]
      rw [paired,e,hv,hw]
    have point (u : C) (hu : wt u.val + wt (u+x).val = 30) :
        12 ≤ wt u.val ∧ wt u.val ≠ 14 := by
      constructor
      · apply hd
        intro e
        rw [e,zero_add,show wt (0 : C).val = 0 by simp [wt]] at hu
        omega
      intro e
      have := coverage x u (hc _ e)
      omega
    obtain ⟨l,r⟩ := point z bound
    obtain ⟨l',r'⟩ := point (z+x) (by rw [twice,add_comm]; exact bound)
    rw [amp_eq]
    exact split_sq _ _ _ l l' bound (he _) (he _) r r' (.inr rfl)
  have t := coset_le (short x) (inside x.val) v.val
  rw [moment_zero] at t
  simp_rw [val] at t
  rw [sum_const,card_univ,nsmul_eq_mul] at t
  change N * 36 ≤ N * M at t
  linarith

open scoped Classical in
include hd he hw hc in
theorem no28or30 (hk : Module.finrank (ZMod 2) C = 10) : False := by
  rcases hw with hw|hw
  · exact no28 hd he x hc hw hk
  let _ : Fintype (short x) := Fintype.ofFinite _
  have eq := central_count hd he x (.inr hw) hc
  rw [hw] at eq
  norm_num at eq
  have h := short_rank x
  obtain ⟨f,hf⟩ : (512:ℤ) ∣ (Fintype.card (short x) : ℤ) := by
    rw [size_rank]
    exact_mod_cast (show 2^9 ∣ 2^Module.finrank (ZMod 2) (short x) from
      pow_dvd_pow 2 (by omega))
  rw [hf] at eq
  have bound : (512:ℤ) ∣ 1728 := by
    refine ⟨f * (coincidences (short x) (inside x.val) - 36),?_⟩
    linarith
  omega

end
end LeanPool.ShortBinaryCodes.General.Base31

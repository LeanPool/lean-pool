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

public import LeanPool.ShortBinaryCodes.DualProfiles
public import LeanPool.ShortBinaryCodes.Force31
public import LeanPool.ShortBinaryCodes.Pad31Basic
public import LeanPool.ShortBinaryCodes.All32
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum

/-!
The dual spectra of all binary linear [31,10,≥12] and [32,11,≥12] codes.
The hypotheses do not impose weight divisibility, nonzero columns,
distinct columns or any permutation symmetry.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.BinaryDual
open Finset
noncomputable section

variable {n : ℕ}

open scoped Classical in
theorem weightCount_pos (C : Space n) (k : ℕ) :
    0 < weightCount C k ↔ ∃ x : C, wt x.val = k := by
  simp only [weightCount,card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and]

open scoped Classical in
theorem weightCount_zero (C : Space n) : weightCount C 0 = 1 := by
  let : Fintype C := Fintype.ofFinite _
  apply card_eq_one.mpr
  refine ⟨0,?_⟩
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_singleton,Class32.wt_zero_iff]
  exact ⟨fun h => Subtype.ext h,fun h => by rw [h]; rfl⟩

open scoped Classical in
theorem weightCount_gt (C : Space n) (k : ℕ) (h : n < k) : weightCount C k = 0 := by
  by_contra! hn
  obtain ⟨x,hx⟩ := (weightCount_pos C k).mp (Nat.pos_of_ne_zero hn)
  have he : wt x.val ≤ n := by
    simpa only [wt,card_univ,Fintype.card_fin] using
      card_filter_le (univ : Finset (Fin n)) (fun i => x.val i ≠ 0)
  omega

open scoped Classical in
/-- Collect the character sum by the weights that actually occur. -/
theorem grouped (C : Space n) (S : Finset ℕ) (hS : ∀ x : C, wt x.val ∈ S) (k : ℕ) :
    (2 : ℤ)^Module.finrank (ZMod 2) C * weightCount (dual C) k =
      ∑ t ∈ S, (weightCount C t : ℤ) * kraw n t k := by
  let : Fintype C := Fintype.ofFinite _
  rw [← macWilliams,← sum_fiberwise_of_maps_to (g := fun x : C => wt x.val)
    (fun x _ => hS x)]
  refine sum_congr rfl ?_
  intro t _
  have row (x : C) (hx : x ∈ univ.filter fun x : C => wt x.val = t) :
      kraw n (wt x.val) k = kraw n t k := by rw [(mem_filter.mp hx).2]
  rw [sum_eq_card_nsmul row,nsmul_eq_mul]
  rfl

open scoped Classical in
theorem spectrum31 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) (k : ℕ) :
    weightCount (dual C) k = profile31.getD k 0 := by
  by_cases h : k ≤ 31
  · have hw := Base31.forced C hd hk
    obtain ⟨a,b,c⟩ := Pad31.spectrum C hw hk
    change weightCount C 12 = 310 at a
    change weightCount C 16 = 527 at b
    change weightCount C 20 = 186 at c
    have mem (x : C) : wt x.val ∈ ({0,12,16,20} : Finset ℕ) := by
      by_cases hz : x = 0
      · subst x; simp [wt]
      rcases hw x hz with t|t|t <;> simp [t]
    have e := grouped C _ mem k
    rw [hk, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
        sum_singleton, weightCount_zero, a,b,c] at e
    norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul,← add_assoc] at e
    have t := e.trans (transform31 k h)
    omega
  · rw [weightCount_gt _ _ (by omega), List.getD_eq_default]
    change 32 ≤ k
    omega

open scoped Classical in
theorem spectrum32 (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 11) (k : ℕ) :
    weightCount (dual C) k = profile32.getD k 0 := by
  by_cases h : k ≤ 32
  · have hw := Parent32.forced C hd hk
    obtain ⟨z,a,b,c,d⟩ := Sharp32.extended_spectrum C hw hk
    change weightCount C 0 = 1 at z
    change weightCount C 12 = 496 at a
    change weightCount C 16 = 1054 at b
    change weightCount C 20 = 496 at c
    change weightCount C 32 = 1 at d
    have mem (x : C) : wt x.val ∈ ({0,12,16,20,32} : Finset ℕ) := by
      by_cases hz : x = 0
      · subst x; simp [wt]
      by_cases h1 : x.val = Sharp32.ones
      · simp [h1,Sharp32.wt_ones]
      rcases hw.2 x hz h1 with t|t|t <;> simp [t]
    have e := grouped C _ mem k
    rw [hk, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
        sum_insert (by decide), sum_singleton, z,a,b,c,d] at e
    norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul,← add_assoc] at e
    have t := e.trans (transform32 k h)
    omega
  · rw [weightCount_gt _ _ (by omega), List.getD_eq_default]
    change 33 ≤ k
    omega

open scoped Classical in
private theorem minimum_of_spectrum (D : Space n) (p : List ℕ)
    (h : ∀ k : ℕ, weightCount D k = p.getD k 0) (d m : ℕ) (hm : 0 < m)
    (hd : p.getD d 0 = m) (hz : ∀ j : Fin d, j.val ≠ 0 → p.getD j.val 0 = 0) :
    (∀ x : D, x ≠ 0 → d ≤ wt x.val) ∧ (∃ x : D, wt x.val = d) ∧
      weightCount D d = m := by
  have count := (h d).trans hd
  refine ⟨?_,(weightCount_pos D d).mp (count.symm ▸ hm),count⟩
  intro x hx
  by_contra! small
  have ne : wt x.val ≠ 0 := fun e => hx (Subtype.ext ((Class32.wt_zero_iff _).mp e))
  have pos := (weightCount_pos D (wt x.val)).mpr ⟨x,rfl⟩
  rw [h,hz ⟨_,small⟩ ne] at pos
  exact Nat.lt_irrefl _ pos

open scoped Classical in
theorem dual31 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) :
    (∀ x : dual C, x ≠ 0 → 5 ≤ wt x.val) ∧
    (∃ x : dual C, wt x.val = 5) ∧ weightCount (dual C) 5 = 186 :=
  minimum_of_spectrum _ _ (spectrum31 C hd hk) 5 186 (by decide) (by decide) (by decide)

open scoped Classical in
theorem dual32 (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 11) :
    (∀ x : dual C, x ≠ 0 → 6 ≤ wt x.val) ∧
    (∃ x : dual C, wt x.val = 6) ∧ weightCount (dual C) 6 = 992 :=
  minimum_of_spectrum _ _ (spectrum32 C hd hk) 6 992 (by decide) (by decide) (by decide)

end
end LeanPool.ShortBinaryCodes.General.BinaryDual

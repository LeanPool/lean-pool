/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.CubeDouble
public import LeanPool.SparseCirculantTwists.CubeUnit
public import LeanPool.SparseCirculantTwists.CubeStrict
public import LeanPool.SparseCirculantTwists.CubeSpectral
public import LeanPool.SparseCirculantTwists.Exact1019

/-! The cyclic equality case of the strict packing bound carries a stable
twist for each coordinate when the dimension is at least five. -/

@[expose] public section

noncomputable section
namespace Twist.Slice
open Finset Lower
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem endpoint_size {d : ℕ} (hd : 5 ≤ d) (hc : 3 * n = 2 * 4 ^ d + 1) :
    ∃ h, n + 1 = 4 * h ∧ (h = 171 ∨ 683 ≤ h) := by
  have ht : 4 ^ d = 4 ^ (d - 1) * 4 := by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  refine ⟨(n + 1) / 4, by omega, ?_⟩
  rcases eq_or_lt_of_le hd with rfl|hi
  · left; norm_num at hc; omega
  · right
    have hp : 4 ^ 6 ≤ (4 : ℕ) ^ d := Nat.pow_le_pow_right (by decide) hi
    omega

theorem saturated_stable {T : Finset (ZMod n)} (hd : 5 ≤ (reps T).card)
    (hs : Fits (reps T) univ) (hc : 3 * n = 2 * 4 ^ (reps T).card + 1)
    {a : ZMod n} (ha : a ∈ reps T) :
    ∃ p : ZMod n, p ≠ 0 ∧ 4 * (p * a) = 1 ∧ Stable T p := by
  obtain ⟨h, hn, hh⟩ := endpoint_size hd hc
  have hu := saturated_unit hn _ hs hc
  obtain ⟨u, he⟩ := (hu a ha).exists_left_inv
  let p := (h: ZMod n) * u
  have hp : p * a = (h: ZMod n) := by unfold p; rw [mul_assoc, he, mul_one]
  have hp' : p ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hp
    have := congrArg ZMod.val hp
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at this
    omega
  refine ⟨p, hp', by rw [hp, four_h hn], ?_⟩
  apply saturated_stable_of_bounds hn (by omega) (by omega) hu _ ha hp
  · exact fun b hb hne => safe_distance hn hh hs hc ha he hb hne
  · intro x hx
    simpa only [sub_zero] using hs x (mem_univ _) 0 (mem_univ _) hx

theorem saturated_lower {d : ℕ} (hd : 5 ≤ d) (hc : 3 * n = 2 * 4 ^ d + 1) :
    2 * d + 2 ≤ minNoStableDegree n := by
  obtain ⟨h, hn, _⟩ := endpoint_size hd hc
  obtain ⟨T, hconn, hdeg, hns⟩ := (minNoStableDegree_spec n).1
  have hs := fits_of_not_four (by omega : ¬4 ∣ n) hconn hns
  have hpack := strict_packing hs
  rw [card_univ, ZMod.card] at hpack
  rw [← hdeg, reps_degree_odd (by omega : n % 2 = 1)]
  by_contra! hf
  have he : (reps T).card = d := by
    by_contra hne
    have ht : (4 : ℕ) ^ (reps T).card < 4 ^ d :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  rw [← he] at hc hd
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (reps T).card by omega)
  obtain ⟨p, hp, _, hst⟩ := saturated_stable hd hs hc ha
  exact hns p hp hst

theorem lower683 : 12 ≤ minNoStableDegree 683 :=
  saturated_lower (d:=5) (by decide) (by decide)

theorem robust_strict_loss {b r : ℕ} {B : ℝ} {J : Finset ℕ}
    (g : Gadget.Robust b r B J) (hd : 5 ≤ J.card) : 3 * b < 2 * 4 ^ J.card + 1 := by
  let : NeZero b := ⟨by have := g.base; omega⟩
  refine lt_of_le_of_ne (robust_strict_packing g) ?_
  intro he
  have ht := saturated_lower hd he
  have := Gadget.minimum_le g
  omega

end Twist.Slice

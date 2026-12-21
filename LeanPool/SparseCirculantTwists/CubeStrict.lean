/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.CubeSlice
public import LeanPool.SparseCirculantTwists.GadgetGraph

/-! Strict quarter separation from absence of stable twists off the
quarter grid, or from a negative mode at every nonzero twist. -/

@[expose] public section

namespace Twist.Slice
open Lower Finset Real

variable {n : ℕ} [NeZero n]

theorem fits_of_not_four (h4 : ¬ 4 ∣ n) {T : Finset (ZMod n)}
    (hc : (circulant T).Connected) (hns : ∀ p, p ≠ 0 → ¬ Stable T p) :
    Fits (reps T) univ := by
  intro p _ q _ hpq
  obtain ⟨a, ha, h⟩ := reps_separated hc hns (p - q) (sub_ne_zero.mpr hpq)
  refine ⟨a, ha, h.lt_of_ne ?_⟩
  intro he
  let x := (p - q) * a
  apply h4
  refine ⟨min x.val (n - x.val), ?_⟩
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [rho, eq_div_iff hn] at he
  exact_mod_cast (show (n : ℝ) = 4 * (min x.val (n - x.val) : ℕ) by
    dsimp [x]
    linarith only [he])

theorem fits_of_negative {T : Finset (ZMod n)}
    (h : ∀ p, p ≠ 0 → ∃ k, k ≠ 0 ∧ modeSum T p k < 0) :
    Fits (reps T) univ := by
  intro p _ q _ hpq
  obtain ⟨k, _, hk⟩ := h (p - q) (sub_ne_zero.mpr hpq)
  by_contra! hsmall
  rw [half_mode] at hk
  apply (not_lt_of_ge _ hk)
  apply mul_nonneg (by norm_num)
  refine sum_nonneg fun a ha => mul_nonneg (modeWeight_bounds k a).1 ?_
  rw [← cos_rho]
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · linarith [pi_pos, mul_nonneg pi_pos.le (rho_nn ((p - q) * a))]
  · nlinarith [hsmall a ha, pi_pos]

variable {b r : ℕ} {B : ℝ} {J : Finset ℕ}

theorem fits_of_robust [NeZero b] (h : Gadget.Robust b r B J) :
    Fits (Gadget.jumps b J) univ := by
  intro p hp q hq hpq
  obtain ⟨a, ha, hρ⟩ := fits_of_negative (fun _ hne => Gadget.negative h hne) p hp q hq hpq
  refine ⟨a, ?_, hρ⟩
  obtain ⟨ha, hle⟩ := mem_filter.mp ha
  obtain ⟨hn, ha|ha⟩ := mem_jumps.mp ha
  · obtain ⟨u, hu, he⟩ := mem_image.mp ha
    have ht := (h.small u hu).2
    have heq := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega)] at heq
    have hneg := ZMod.neg_val a
    rw [ite_eq_right hn] at hneg
    omega
  · exact ha

theorem robust_strict_packing (h : Gadget.Robust b r B J) :
    3 * b ≤ 2 * 4 ^ J.card + 1 := by
  let : NeZero b := ⟨by have := h.base; omega⟩
  have hpack := strict_packing (fits_of_robust h)
  rw [card_univ, ZMod.card] at hpack
  refine hpack.trans ?_
  have hcard : (Gadget.jumps b J).card ≤ J.card := card_image_le
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcard)) _

end Twist.Slice

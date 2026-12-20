/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.GadgetExamples
public import LeanPool.SparseCirculantTwists.Global

/-! # Gadget Limit -/

@[expose] public section

noncomputable section
namespace Twist.Gadget

/-- Only nonempty degree sets will be used when taking ratios. -/
def costs (b : ℕ) : Set ℕ := {d | ∃ r B J, Robust b r B J ∧ d = 2 * J.card}

/-- Infimum of the degree costs of robust digit certificates at base `b`. -/
def g (b : ℕ) : ℕ := sInf (costs b)

/-- Ratios of least robust certificate cost to logarithmic base size at feasible bases. -/
def ratios : Set ℝ := {x | ∃ b, (costs b).Nonempty ∧ x = (g b : ℝ) / Real.logb 2 b}

/-- Infimum of the normalized robust certificate costs. -/
def gamma : ℝ := sInf ratios

theorem attained {b : ℕ} (h : (costs b).Nonempty) : g b ∈ costs b := Nat.sInf_mem h

theorem subadditive {b c r u : ℕ} {B : ℝ} {J K : Finset ℕ}
    (h : Robust b r B J) (h' : Robust c u B K)
    (hu : Nat.Coprime u b) (hr : Nat.Coprime r c) :
    2 * J.card + 2 * K.card ∈ costs (b * c) :=
  ⟨r * u, B, join b u J K, compose h h' hu hr, by rw [card_join h h' hu, Nat.mul_add]⟩

theorem power_le {b : ℕ} (h : (costs b).Nonempty) {m : ℕ} (hm : 0 < m) :
    (costs (b ^ m)).Nonempty ∧ g (b ^ m) ≤ m * g b := by
  obtain ⟨r, B, J, hJ, he⟩ := attained h
  obtain ⟨K, hK, hc⟩ := repeat_block hJ m hm
  have hs : m * g b ∈ costs (b ^ m) := ⟨_, _, _, hK, by rw [hc, he];ring⟩
  exact ⟨⟨_, hs⟩, Nat.sInf_le hs⟩

theorem lower_one : 1 ≤ Filter.liminf degreeLogRatio Filter.atTop := by
  have lo : ∀ᶠ n in Filter.atTop, 1 ≤ degreeLogRatio n := by
    apply Filter.eventually_atTop.2
    refine ⟨2, fun n hn => ?_⟩
    let : NeZero n := ⟨by omega⟩
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hp := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hn'
    rw [degreeLogRatio, dite_eq_right (NeZero.ne _), le_div_iff₀ hp, one_mul]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (all_order_min_bounds hn).1)
  have up : ∀ᶠ n in Filter.atTop, degreeLogRatio n ≤ 4 := by
    apply Filter.eventually_atTop.2
    refine ⟨2, fun n hn => ?_⟩
    let : NeZero n := ⟨by omega⟩
    have hp : 1 ≤ Real.logb 2 (n : ℝ) := by
      have he := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ n by exact_mod_cast hn)
      rw [Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)] at he
      exact he
    rw [degreeLogRatio, dite_eq_right (NeZero.ne _), div_le_iff₀ (by linarith : 0 < Real.logb 2
      (n : ℝ))]
    have hu : (minNoStableDegree n: ℝ) ≤ 2*↑⌈Real.logb 2 n⌉₊ := by
      exact_mod_cast (all_order_min_bounds hn).2
    linarith only [hp, hu, Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 n by linarith)]
  exact Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_eventually_le _ up) lo

theorem cost101 : 8 ∈ costs 101 :=
  ⟨_, _, _, certificate101, by decide⟩

theorem g101 : g 101 = 8 := by
  have hup : g 101 ≤ 8 := Nat.sInf_le cost101
  obtain ⟨r, B, J, hj, he⟩ := attained (show (costs 101).Nonempty from ⟨8, cost101⟩)
  have hlo : 6 < Real.logb 2 (101 : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 101)]
    norm_num [show (6 : ℝ) = Nat.cast 6 by norm_num, Real.rpow_natCast]
  have h : 6 < 2 * J.card := by
    have hl : Real.logb 2 (101 : ℝ) ≤ (2 * J.card : ℕ) := by
      have hh := (minNoStableDegree_spec 101).2.trans (minimum_le hj)
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by simpa using hh))
    exact_mod_cast hlo.trans_le hl
  omega

theorem reduction :
    1 ≤ Filter.liminf degreeLogRatio Filter.atTop ∧
    Filter.liminf degreeLogRatio Filter.atTop ≤ gamma ∧ gamma ≤ 8 / Real.logb 2 101 := by
  have h : ∀ x ∈ ratios, Filter.liminf degreeLogRatio Filter.atTop ≤ x := by
    rintro x ⟨b, hb, rfl⟩
    obtain ⟨r, B, J, hj, he⟩ := attained hb
    rw [he, Nat.cast_mul, Nat.cast_ofNat]
    exact liminf_le hj
  have ex : 8 / Real.logb 2 101 ∈ ratios := by
    refine ⟨101, ⟨8, cost101⟩, ?_⟩
    rw [g101]
    norm_num
  exact ⟨lower_one, le_csInf ⟨_, ex⟩ h, csInf_le ⟨_, fun _ hx => h _ hx⟩ ex⟩

end Twist.Gadget

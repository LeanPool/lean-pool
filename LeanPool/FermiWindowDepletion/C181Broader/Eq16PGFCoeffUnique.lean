/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith

/-! # Eq16 PGF Coeff Unique -/

public section
noncomputable section

namespace C181Broader

/-- Two count-mass PGFs with coefficients in [0,1] agreeing on 0<z<1
have the same individual coefficients. This is the exact final
readback of the finite-prefix limit to observed count atoms. -/
theorem eq16_pgf_coeff_unique (a b : ℕ → ℝ)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1)
    (same : ∀ z : ℝ, 0 < z → z < 1 →
      (∑' k : ℕ, a k * z^k) = ∑' k : ℕ, b k * z^k) :
    a = b := by
  let u (k : ℕ) := a k - b k
  have hU (k : ℕ) : ‖u k‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by dsimp [u]; linarith only [(ha k).1, (hb k).2],
      by dsimp [u]; linarith only [(ha k).2, (hb k).1]⟩
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_contra hne
    let delta := ‖u n‖
    have hd : 0 < delta := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hd₁ : delta ≤ 1 := hU n
    let z := delta / 4
    have hz : 0 < z := div_pos hd (by norm_num)
    have hzQ : z ≤ (1 : ℝ) / 4 := div_le_div_of_nonneg_right hd₁ (by norm_num)
    have hz₁ : z < 1 := hzQ.trans_lt (by norm_num)
    have hGeo := summable_geometric_of_lt_one hz.le hz₁
    have hAn : Summable fun k : ℕ => a k * z^k :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (ha k).1 (pow_nonneg hz.le _))
        (fun k => mul_le_of_le_one_left (pow_nonneg hz.le _) (ha k).2) hGeo
    have hBn : Summable fun k : ℕ => b k * z^k :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (hb k).1 (pow_nonneg hz.le _))
        (fun k => mul_le_of_le_one_left (pow_nonneg hz.le _) (hb k).2) hGeo
    have hBound (i k : ℕ) : ‖u i * z^k‖ ≤ z^k := by
      change |u i * z^k| ≤ z^k
      rw [abs_mul, abs_of_nonneg (pow_nonneg hz.le _)]
      exact mul_le_of_le_one_left (pow_nonneg hz.le _) (hU i)
    have hSum : Summable fun k : ℕ => u k * z^k :=
      hGeo.of_norm_bounded (fun k => hBound k k)
    have hZero : (∑' k : ℕ, u k * z^k) = 0 := by
      calc
        _ = ∑' k : ℕ, (a k * z^k - b k * z^k) := tsum_congr fun k => sub_mul _ _ _
        _ = _ := (hAn.tsum_sub hBn).trans (sub_eq_zero.mpr (same z hz hz₁))
    have hFront : (∑ k ∈ Finset.range n, u k * z^k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [show u k = 0 from sub_eq_zero.mpr (ih k (Finset.mem_range.mp hk)), zero_mul]
    have hTailZero : (∑' k : ℕ, u (k + n) * z^(k + n)) = 0 := by
      have h := hSum.sum_add_tsum_nat_add n
      simpa only [hFront, zero_add, hZero] using h
    have hFact : (∑' k : ℕ, u (k + n) * z^(k + n)) =
        (∑' k : ℕ, u (k + n) * z^k) * z^n := by
      simp_rw [pow_add, ← mul_assoc, tsum_mul_right]
    have hStripZero : (∑' k : ℕ, u (k + n) * z^k) = 0 :=
      (mul_eq_zero.mp (hFact.symm.trans hTailZero)).resolve_right (pow_ne_zero _ hz.ne')
    have hStripS : Summable (fun k : ℕ => u (k + n) * z^k) :=
      hGeo.of_norm_bounded (fun k => hBound (k + n) k)
    have hCancel : u n = -(∑' k : ℕ, u (k + 1 + n) * z^(k + 1)) := by
      have h := hStripS.tsum_eq_zero_add
      rw [hStripZero, zero_add, pow_zero, mul_one] at h
      linarith only [h]
    have hGeo' : Summable (fun k : ℕ => z^(k + 1)) := (summable_nat_add_iff 1).mpr hGeo
    have hAbs : Summable (fun k : ℕ => ‖u (k + 1 + n) * z^(k + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hBound (k + 1 + n) (k + 1)) hGeo'
    have hSmall : delta ≤ z / (1-z) := by
      calc
        delta = ‖∑' k : ℕ, u (k + 1 + n) * z^(k + 1)‖ := by
          change ‖u n‖ = _
          rw [hCancel, norm_neg]
        _ ≤ ∑' k : ℕ, ‖u (k + 1 + n) * z^(k + 1)‖ := norm_tsum_le_tsum_norm hAbs
        _ ≤ ∑' k : ℕ, z^(k + 1) := hAbs.tsum_le_tsum (fun k => hBound (k + 1 + n) (k + 1)) hGeo'
        _ = z / (1-z) := by
          simp_rw [pow_succ, tsum_mul_right]
          rw [tsum_geometric_of_lt_one hz.le hz₁]
          simp only [div_eq_mul_inv, mul_comm]
    have hGap : z / (1-z) < delta := by
      apply (div_lt_iff₀ (sub_pos.mpr hz₁)).2
      have hP := mul_nonneg hd.le (sub_nonneg.mpr hzQ)
      have hzDef : z = delta / 4 := rfl
      nlinarith only [hP, hd, hzDef]
    exact (not_lt_of_ge hSmall) hGap

end C181Broader

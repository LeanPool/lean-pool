/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Mean
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Telescoping the mean exit costs over the remaining lengths (pl:3206–3211). -/

public section

open MeasureTheory CurvatureVariance FPPLattice
open scoped NNReal ENNReal

namespace FPPCurvature

private theorem match_sum_Ico_shift_sub (f : ℕ → ℝ) (M k : ℕ) :
    ∑ m ∈ Finset.Ico M (2 * M), (f (k + m) - f m) =
      ∑ j ∈ Finset.range k, (f (2 * M + j) - f (M + j)) := by
  let G (j : ℕ) := f (M + j)
  have he (m : ℕ) : f (k + (M + m)) - f (M + m) = G (k + m) - G m := by
    dsimp only [G]
    rw [add_left_comm]
  rw [Finset.sum_Ico_eq_sum_range, show 2 * M - M = M by omega]
  simp_rw [he, Finset.sum_sub_distrib]
  have hMk := Finset.sum_range_add G M k
  have hkM := Finset.sum_range_add G k M
  rw [add_comm k M, hMk] at hkM
  have hlast : (∑ j ∈ Finset.range k, f (2 * M + j)) = ∑ j ∈ Finset.range k, G (M + j) := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [G]
    rw [two_mul, add_assoc]
  rw [hlast]
  linarith only [hkM]

/-- The ceiling in the joining length guarantees that every remaining length is at least (n). -/
theorem match_respLayers_lower {ζ : ℝ} (hζ : 0 < ζ) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) ^ 20) ^ (1 + ζ) ≤ (respLayers ζ k : ℝ) * (k : ℝ) ^ 19 ∧
      k ≤ respLayers ζ k := by
  let n := (k : ℝ)^20
  let L := (k : ℝ)^19
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hn : 1 ≤ n := one_le_pow₀ hkR
  have hL : 0 < L := pow_pos (zero_lt_one.trans_le hkR) _
  have hceil : n ^ (1 + ζ) ≤ (respLayers ζ k : ℝ) * L :=
    (div_le_iff₀ hL).mp (Nat.le_ceil _)
  have hnζ : n ≤ n ^ (1 + ζ) := by
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hζ])
  have he : n = (k : ℝ) * L := by simp only [n, L, pow_succ, mul_comm]
  have hh : (k : ℝ) ≤ respLayers ζ k := by
    apply le_of_mul_le_mul_right _ hL
    rw [← he]
    exact hnζ.trans hceil
  exact ⟨hceil, by exact_mod_cast hh⟩

private theorem match_sqrt_ratio {n R ζ : ℝ} (hn : 0 < n)
    (hR : n ^ (1 + ζ) ≤ R) :
    n / R * Real.sqrt (3 * R / n) ≤ 2 * n ^ (-(ζ / 2)) := by
  have hR₀ := (Real.rpow_pos_of_pos hn (1 + ζ)).trans_le hR
  have hratio : n / R ≤ n ^ (-ζ) := by
    calc
      _ ≤ n / n ^ (1 + ζ) := div_le_div_of_nonneg_left hn.le (Real.rpow_pos_of_pos hn _) hR
      _ = _ := by
        conv_lhs => enter [1]; rw [← Real.rpow_one n]
        rw [← Real.rpow_sub hn, show 1 - (1 + ζ) = -ζ by ring]
  have hh : n / R * Real.sqrt (3 * R / n) = Real.sqrt 3 * Real.sqrt (n / R) := by
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have he : (n / R) * Real.sqrt (R / n) = Real.sqrt (n / R) := by
      have hh := Real.sqrt_mul (div_nonneg hn.le hR₀.le) (R / n)
      rw [div_mul_div_comm, mul_comm R n, div_self (mul_ne_zero hn.ne' hR₀.ne'), Real.sqrt_one]
        at hh
      have he := congrArg (fun y : ℝ => y * Real.sqrt (n / R)) hh
      calc
        _ = Real.sqrt (n / R) * Real.sqrt (n / R) * Real.sqrt (R / n) := by
          rw [← sq, Real.sq_sqrt (div_nonneg hn.le hR₀.le)]
        _ = _ := by linarith only [show Real.sqrt (n / R) * Real.sqrt (R / n) *
            Real.sqrt (n / R) = 1 * Real.sqrt (n / R) from he.symm]
    rw [mul_left_comm, he]
  rw [hh]
  have hS := Real.sqrt_le_sqrt hratio
  have hroot : Real.sqrt (n ^ (-ζ)) = n ^ (-(ζ / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, show -ζ * (1 / 2) = -(ζ / 2) by ring]
  rw [hroot] at hS
  have h3 : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  exact mul_le_mul h3 hS (Real.sqrt_nonneg _) (by norm_num)

/-- The averaged increment of the exit mean is the dual shape increment with the
error from the two ends of the averaging interval (pl:3206–3211). -/
theorem match_exit_mean_telescope_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
      let n := k ^ 20
      let L := k ^ 19
      let M := respLayers ζ k
      let q := respTilt μ k t x
      let e := fun s : ℕ => ∫ ω, (corLinearExit 0 s q 0 ω).toReal ∂P
      |(M : ℝ)⁻¹ * (∑ m ∈ Finset.Ico M (2 * M), (e (n + m * L) - e (m * L))) -
        (n : ℝ) * dualSlopeCost μ q| ≤ C * ((n : ℝ) ^ (-(ζ / 2))) * scaleR μ n t := by
  obtain ⟨C₁, hC₁, hm⟩ := linearExit_mean_of_useful F hU P hP μ hμ
  obtain ⟨_, C₂, _, hC₂, k₁, htilt⟩ := respTilt_slope_scales_of_useful F hU P hP μ hμ
  refine ⟨4 * (C₁ * C₂), by positivity, max 2 k₁, fun k hk t ht x hx => ?_⟩
  obtain ⟨tq, hq, _, _, htq, _, hscale⟩ := htilt k ((le_max_right _ _).trans hk) t ht x hx
  let n := k ^ 20
  let L := k ^ 19
  let M := respLayers ζ k
  let q := respTilt μ k t x
  let Q := scaleR μ n t
  let e (s : ℕ) := ∫ ω, (corLinearExit 0 s q 0 ω).toReal ∂P
  let g (j : ℕ) := e (j * L) - ((j * L : ℕ) : ℝ) * dualSlopeCost μ q
  have hk₂ := (le_max_left 2 k₁).trans hk
  have hn : 2 ≤ n := hk₂.trans (le_self_pow (show 1 ≤ k by omega) (by norm_num : (20 : ℕ) ≠ 0))
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnL : n = k * L := by rw [mul_comm]; rfl
  have hML := match_respLayers_lower hζ (show 1 ≤ k by omega)
  have hM : k ≤ M := hML.2
  have hM₀ : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hL : 0 < (L : ℝ) := by
    change 0 < ((k ^ 19 : ℕ) : ℝ)
    exact_mod_cast (pow_pos (show 0 < k by omega) 19)
  have hQ : 0 ≤ Q := (FPPLattice.Provider.scaleR_spec μ hnp t).1.le
  let R := ((M * L : ℕ) : ℝ)
  have hR : 0 < R := by dsimp only [R]; rw [Nat.cast_mul]; positivity
  have hRζ : (n : ℝ) ^ (1 + ζ) ≤ R := by
    simpa only [n, R, M, L, Nat.cast_mul, Nat.cast_pow] using hML.1
  let D := (C₁ * C₂) * Real.sqrt (3 * R / (n : ℝ)) * Q
  have hD (j : ℕ) (hj : M ≤ j) (hj' : j ≤ 3 * M) : |g j| ≤ D := by
    have hlen : n ≤ j * L := by rw [hnL]; exact Nat.mul_le_mul_right _ (hM.trans hj)
    have hlen' : ((j * L : ℕ) : ℝ) ≤ 3 * R := by
      dsimp only [R]
      have h := Nat.mul_le_mul_right L hj'
      rw [Nat.mul_assoc] at h
      exact_mod_cast h
    have hsc := hscale (j * L : ℕ) (by exact_mod_cast hlen)
    have he := (hm tq htq (j * L) (hn.trans hlen)).2
    rw [hq] at he
    change |g j| ≤ _ at he
    calc
      _ ≤ C₁ * scaleR μ (j * L : ℕ) tq := he
      _ ≤ C₁ * (C₂ * Real.sqrt (((j * L : ℕ) : ℝ) / n) * Q) :=
        mul_le_mul_of_nonneg_left (by simpa only [n, Q, Nat.cast_pow] using hsc) hC₁.le
      _ ≤ D := by
        unfold D
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlen' hnp.le))
            (mul_pos hC₁ hC₂).le) hQ
  change |(M : ℝ)⁻¹ * (∑ m ∈ Finset.Ico M (2 * M), (e (n + m * L) - e (m * L))) -
      (n : ℝ) * dualSlopeCost μ q| ≤ _
  have he : (M : ℝ)⁻¹ * (∑ m ∈ Finset.Ico M (2 * M), (e (n + m * L) - e (m * L))) -
      (n : ℝ) * dualSlopeCost μ q =
      (M : ℝ)⁻¹ * (∑ j ∈ Finset.range k, (g (2 * M + j) - g (M + j))) := by
    have hh (m : ℕ) : e (n + m * L) - e (m * L) =
        (g (k + m) - g m) + (n : ℝ) * dualSlopeCost μ q := by
      have he : (k + m) * L = n + m * L := by rw [add_mul, ← hnL]
      dsimp only [g]
      rw [he, Nat.cast_add]
      ring
    simp_rw [hh]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico,
      show 2 * M - M = M by omega, mul_add, ← mul_assoc, inv_mul_cancel₀ hM₀.ne', one_mul,
      add_sub_cancel_right, match_sum_Ico_shift_sub]
  rw [he, abs_mul, abs_inv, abs_of_pos hM₀]
  have hsum : |∑ j ∈ Finset.range k, (g (2 * M + j) - g (M + j))| ≤ (k : ℝ) * (2 * D) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range k, 2 * D := Finset.sum_le_sum fun j hj => by
        have hj' := Finset.mem_range.mp hj
        have hh₁ := hD (2 * M + j) (by omega) (by omega)
        have hh₂ := hD (M + j) (by omega) (by omega)
        calc
          _ ≤ |g (2 * M + j)| + |g (M + j)| := by
            simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (g (2 * M + j)) 0 (g (M + j))
          _ ≤ _ := by linarith only [hh₁, hh₂]
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hRat : (M : ℝ)⁻¹ * k = n / R := by
    dsimp only [R]
    rw [hnL, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hL.ne', inv_mul_eq_div]
  have hh := match_sqrt_ratio hnp hRζ
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hM₀.le)).trans ?_
  rw [← mul_assoc, hRat]
  calc
    _ = (2 * (C₁ * C₂) * Q) * (n / R * Real.sqrt (3 * R / n)) := by dsimp only [D]; ring
    _ ≤ (2 * (C₁ * C₂) * Q) * (2 * (n : ℝ) ^ (-(ζ / 2))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by dsimp only [Q]; ring

end FPPCurvature

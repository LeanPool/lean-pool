/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Scale comparisons and the choice of the number of cuts in the crowd estimate. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice
open scoped BigOperators

private theorem crowd_log_large {b : ℝ} (hb : 0 < b) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, Real.log ((k : ℝ) + 1) ≤ b * k / 16 := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max 1 ((64 / b) ^ 2))
  refine ⟨k₀, fun k hk => ?_⟩
  have hk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (1 : ℝ) ≤ k := (le_max_left _ _).trans (hk₀.le.trans hk')
  have hkpow : (64 / b) ^ 2 ≤ (k : ℝ) := (le_max_right _ _).trans (hk₀.le.trans hk')
  have hs : 64 / b ≤ Real.sqrt k := (Real.le_sqrt (by positivity) (by positivity)).mpr hkpow
  have hsq : (Real.sqrt k) ^ 2 = k := Real.sq_sqrt (by positivity)
  have hs' := (div_le_iff₀ hb).mp hs
  have hroot : Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt k := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [hkpos, hsq]
  have hlog : Real.log ((k : ℝ) + 1) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
    have hr : 0 < Real.sqrt ((k : ℝ) + 1) := by positivity
    have he := Real.log_le_sub_one_of_pos hr
    have heq : Real.log ((k : ℝ) + 1) = 2 * Real.log (Real.sqrt ((k : ℝ) + 1)) := by
      have h := Real.log_pow (Real.sqrt ((k : ℝ) + 1)) 2
      rw [Real.sq_sqrt (by positivity)] at h
      simpa using h
    linarith only [he, heq]
  calc
    _ ≤ 4 * Real.sqrt k := by linarith only [hlog, hroot]
    _ ≤ b * k / 16 := by
      have hh := mul_le_mul_of_nonneg_right hs' (Real.sqrt_nonneg k)
      nlinarith only [hh, congrArg (b * ·) hsq]

theorem crowd_choose_cut_count {b C θ : ℝ} (hb : 0 < b) (hC : 0 < C) (hθ : 0 < θ) :
    ∃ M k₀ : ℕ, 2 ≤ M ∧ ∀ k ≥ k₀,
      let m := k / M
      0 < m ∧ 2 * m ≤ k ∧ (k : ℝ) ≤ 2 * M * m ∧
        ((m : ℝ) + 1) * Real.log ((k : ℝ) + 1) ≤ b / 8 * (k * m) ∧
        ((m : ℝ) + 1) * (C / (θ / ((m : ℝ) + 1))) ≤ b / 8 * (k * m) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 2 (32 * C / (b * θ)))
  have hM2 : 2 ≤ M := by exact_mod_cast (le_max_left _ _).trans hM.le
  have hMpos : 0 < M := by omega
  have hMr : (32 * C / (b * θ)) ≤ M := (le_max_right _ _).trans hM.le
  obtain ⟨k₀, hk₀⟩ := crowd_log_large hb
  refine ⟨M, max k₀ M, hM2, ?_⟩
  intro k hk m
  have hkM : M ≤ k := (le_max_right _ _).trans hk
  have hm : 0 < m := Nat.div_pos hkM hMpos
  have hmk : m * M ≤ k := Nat.div_mul_le_self k M
  have hmk' : m * 2 ≤ k := (Nat.mul_le_mul_left m hM2).trans hmk
  have hklt : k < (m + 1) * M := by
    have h := Nat.mod_lt k hMpos
    have he := Nat.div_add_mod k M
    rw [Nat.add_mul, one_mul, mul_comm m M]
    change M * (k / M) + k % M = k at he
    change M * (k / M) + M > k
    omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmkR : (m : ℝ) * M ≤ k := by exact_mod_cast hmk
  have hkltR : (k : ℝ) ≤ (m + 1) * M := by exact_mod_cast hklt.le
  have hMposR : 0 < (M : ℝ) := by exact_mod_cast hMpos
  have hkpos : 0 ≤ (k : ℝ) := by positivity
  have hMconst : 32 * C ≤ M * (b * θ) := (div_le_iff₀ (mul_pos hb hθ)).mp hMr
  refine ⟨hm, by simpa [mul_comm] using hmk', ?_, ?_, ?_⟩
  · calc
      _ ≤ ((m : ℝ) + 1) * M := hkltR
      _ ≤ (2 * (m : ℝ)) * M := mul_le_mul_of_nonneg_right (by linarith only [hm']) hMposR.le
      _ = _ := by ring
  · have hlog := hk₀ k ((le_max_left _ _).trans hk)
    calc
      _ ≤ ((m : ℝ) + 1) * (b * k / 16) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ (2 * (m : ℝ)) * (b * k / 16) :=
        mul_le_mul_of_nonneg_right (by linarith only [hm']) (by positivity)
      _ = _ := by ring
  · have hsmall : C / θ * 4 ≤ b / 8 * M := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hθ).2
      nlinarith only [hMconst]
    calc
      _ = C / θ * ((m : ℝ) + 1)^2 := by rw [div_div_eq_mul_div]; ring
      _ ≤ C / θ * (2 * (m : ℝ))^2 := by gcongr; linarith only [hm']
      _ = (C / θ * 4) * m * m := by ring
      _ ≤ (b / 8 * M) * m * m := by gcongr
      _ = b / 8 * ((m : ℝ) * M) * m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmkR (by positivity)) hmr.le |>.trans_eq (by ring)

theorem crowd_spacing_bounds {s k m : ℕ} (hm : 0 < m) (hmk : 2 * m ≤ k)
    (hks : k ≤ s) :
    let l := s / m
    0 < l ∧ ((s : ℝ) / k) ≤ l ∧ l ≤ s ∧ (s : ℝ) ≤ 2 * m * l := by
  intro l
  have hms : m ≤ s := (by omega : m ≤ k).trans hks
  have hl : 0 < l := Nat.div_pos hms hm
  have hsl : s < m * (l + 1) := by
    rw [Nat.mul_add, mul_one]
    have h := Nat.mod_lt s hm
    have he := Nat.div_add_mod s m
    change m * l + s % m = s at he
    omega
  have hs2 : s ≤ 2 * m * l := by
    calc
      s ≤ m * (l + 1) := hsl.le
      _ ≤ m * (2 * l) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine ⟨hl, (div_le_iff₀ hk).2 ?_, Nat.div_le_self _ _, by exact_mod_cast hs2⟩
  exact_mod_cast hs2.trans (by simpa only [mul_comm k l] using Nat.mul_le_mul_right l hmk)

theorem crowd_scale_comparison (μ : PtNorm 1) (t g r l s m : ℝ)
    (hg : 0 < g) (hr : 1 ≤ r) (hrl : r ≤ l) (hls : l ≤ s) (hsl : s ≤ 2 * m * l)
    (hgrowth : ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      g * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      g * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t) :
    g * scaleR μ r t ≤ scaleR μ l t ∧ scaleW μ s t ≤ 2 * m * scaleW μ l t := by
  have hrp : 0 < r := by linarith only [hr]
  have hlp : 0 < l := hrp.trans_le hrl
  have hsp : 0 < s := hlp.trans_le hls
  have hRr := (FPPLattice.Provider.scaleR_spec μ hrp t).1
  have hRl := (FPPLattice.Provider.scaleR_spec μ hlp t).1
  have hRs := (FPPLattice.Provider.scaleR_spec μ hsp t).1
  have hrl' : 1 ≤ l / r := (one_le_div hrp).2 hrl
  have hsl' : s / l ≤ 2 * m := (div_le_iff₀ hlp).2 hsl
  constructor
  · have hp := Real.one_le_rpow hrl' (by norm_num : (0 : ℝ) ≤ 1 / 10)
    exact (show g * scaleR μ r t ≤ g * (l / r) ^ (1 / 10 : ℝ) * scaleR μ r t by
      nth_rw 1 [← mul_one g]
      gcongr).trans (hgrowth r l hr hrl).1
  · unfold scaleW
    calc
      _ ≤ (Real.sqrt (s / l) * scaleR μ l t) ^ 2 :=
        pow_le_pow_left₀ hRs.le (hgrowth l s (hr.trans hrl) hls).2.1 _
      _ = (s / l) * scaleR μ l t ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsl' (sq_nonneg _)

end FPPCurvature

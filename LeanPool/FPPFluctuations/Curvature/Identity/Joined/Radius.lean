/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Shells
import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Partition
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Comparison of the radius with a shell length, and the minimum joined error base. -/

public section

open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem joined_one_le_chiRatio {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : 1 ≤ chiRatio s r := by
  rcases le_total r s with h | h
  · exact ((one_le_div hr).mpr h).trans (le_max_left ..)
  · exact ((one_le_div hs).mpr h).trans (le_max_right ..)

private theorem joined_shell_near_radius {L : ℕ} {N r : ℝ} (hL : (0 : ℝ) < L)
    (hLr : (L : ℝ) ≤ r) (hrN : r ≤ N) :
    ∃ I ∈ shellIntervals (shellCount L N),
      ((I.2 : ℝ) - I.1) * L ≤ r ∧ r ≤ 2 * (((I.2 : ℝ) - I.1) * L) := by
  let c := ⌈r / L⌉₊
  let i : ℤ := (c : ℤ) - 1
  have hdiv : 1 ≤ r / L := (one_le_div hL).mpr hLr
  have hc : 1 ≤ c := by exact_mod_cast (hdiv.trans (Nat.le_ceil (r / L)))
  have hi : 0 ≤ i := by dsimp [i]; omega
  have hextent : c ≤ 2 ^ shellCount L N :=
    (Nat.ceil_mono (div_le_div_of_nonneg_right hrN hL.le)).trans
      (Nat.le_pow_clog Nat.one_lt_two ⌈N / L⌉₊)
  have hextent' : (c : ℤ) ≤ 2 ^ shellCount L N := by exact_mod_cast hextent
  obtain ⟨I, hI, hleft, hright⟩ := joined_shell_cover (K := shellCount L N) (i := i)
    ((neg_nonpos.mpr (by positivity)).trans hi) (by dsimp [i]; omega)
  have hleft' : (I.1 : ℝ) ≤ r / L := by
    have hh : (I.1 : ℝ) ≤ (c : ℝ) - 1 := by
      have hh' : (I.1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hleft
      simpa only [i, Int.cast_sub, Int.cast_natCast, Int.cast_one] using hh'
    have hceil : (c : ℝ) < r / L + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith only [hh, hceil]
  have hright' : r / L ≤ (I.2 : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show (c : ℤ) ≤ I.2 by dsimp [i] at hright; omega))
  refine ⟨I, hI, ?_⟩
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  rcases hI with ((rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
  · norm_num at hright' ⊢
    have hh := (div_le_iff₀ hL).mp hright'
    exact ⟨hLr, by linarith⟩
  · simp only [Int.cast_zero] at hright'
    linarith
  · push_cast at hleft' hright' ⊢
    rw [pow_succ] at hright' ⊢
    have hh : (2 : ℝ) ^ j * 2 - 2 ^ j = 2 ^ j := by ring
    rw [hh]
    exact ⟨(le_div_iff₀ hL).mp hleft', by nlinarith only [(div_le_iff₀ hL).mp hright']⟩
  · push_cast at hright'
    have hh : (0 : ℝ) ≤ 2 ^ j := by positivity
    linarith only [hdiv, hright', hh]

/-- At every admissible radius some shell has length between half the radius and the radius.
Its local level is at least one, so the common error base exceeds one. -/
theorem joined_one_le_error_base (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (N : ℝ)
    (c₁ uStar ε Cε lam : ℝ) (i₀ : ℤ) {r Z s : ℝ} (ω : Config 1)
    (hL : (0 : ℝ) < L) (hLr : (L : ℝ) ≤ r) (hrN : r ≤ N)
    (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hZ : 0 ≤ Z)
    (hz : shellZ μ t h L N c₁ uStar ε Cε lam i₀ r ω ≤ ENNReal.ofReal Z)
    (x y : Vertex 1) : 1 ≤ Z + Real.log (profileH μ t h s x y) := by
  have hr := hL.trans_le hLr
  obtain ⟨I, hI, hlo, hhi⟩ := joined_shell_near_radius hL hLr hrN
  let w := ((I.2 : ℝ) - I.1) * L
  have hw : 0 < w := by change r ≤ 2 * w at hhi; linarith
  have ha : chiRatio w r ≤ 2 := by
    apply max_le
    · exact ((div_le_one hr).mpr hlo).trans (by norm_num)
    · exact (div_le_iff₀ hw).mpr hhi
  have hpos : 0 < chiRatio w r := (div_pos hw hr).trans_le (le_max_left ..)
  have hpow : (1 / 2 : ℝ) ≤ chiRatio w r ^ (-lam) := by
    calc
      _ = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (-lam) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hpos ha (neg_nonpos.mpr hlam)
  have hlevel : (1 : ℝ≥0∞) ≤
      intervalZ μ t h L (i₀ + I.1) (i₀ + I.2) c₁ uStar ε Cε ω := by
    unfold intervalZ
    refine le_iInf fun z => le_iInf fun hz => ?_
    exact_mod_cast hz.1
  have hhalf : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal Z := by
    calc
      _ ≤ (1 : ℝ≥0∞) * ENNReal.ofReal (chiRatio w r ^ (-lam)) := by
        rw [one_mul]
        exact ENNReal.ofReal_le_ofReal hpow
      _ ≤ _ * _ := mul_le_mul_of_nonneg_right hlevel bot_le
      _ ≤ shellZ μ t h L N c₁ uStar ε Cε lam i₀ r ω :=
        Finset.le_sup (f := fun J : ℤ × ℤ =>
          intervalZ μ t h L (i₀ + J.1) (i₀ + J.2) c₁ uStar ε Cε ω *
            ENNReal.ofReal (chiRatio ((J.2 - J.1) * L) r ^ (-lam))) hI
      _ ≤ _ := hz
  have hhalf' := (ENNReal.ofReal_le_ofReal_iff hZ).mp hhalf
  have hH : (2 : ℝ) ≤ profileH μ t h s x y := by
    unfold profileH scaleW
    exact le_add_of_nonneg_right (by positivity)
  have hlog := (Real.log_two_gt_d9).le.trans (Real.log_le_log (by norm_num) hH)
  linarith only [hhalf', hlog]

end FPPCurvature

/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.ClippedHullCheckComputation
public import LeanPool.BlaschkeLebesgue.Certificates.ConsecutiveCover
public import LeanPool.BlaschkeLebesgue.Certificates.FixedRational

/-! # Real containment for the rational clipped-hull grid -/

public section

namespace BlaschkeLebesgue.Certificates.ClippedHull

open FixedPoint

theorem rationalInterval_contains {p : ℕ} {a b : ℚ} {x : ℝ}
    (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) : (rationalInterval p a b).Contains p x :=
  Interval.contains_span (rational_contains p a) (rational_contains p b) ha hb

theorem radiusInterval_contains {p i nr : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (hlo : (radiusSquaredCut i nr : ℝ) ≤ R ^ 2)
    (hhi : R ^ 2 ≤ (radiusSquaredCut (i + 1) nr : ℝ))
    (hcheck : (rationalInterval p (radiusSquaredCut i nr)
      (radiusSquaredCut (i + 1) nr)).sqrtCheck = true) :
    (radiusInterval p i nr).Contains p R := by
  have h := Interval.contains_sqrt (rationalInterval_contains hlo hhi) hcheck
  simpa only [radiusInterval, Real.sqrt_sq hR] using h

theorem edgeSquaredInterval_contains {p j ne : ℕ} {x : ℝ}
    (hlo : ((1 - (2 / 25 : ℚ) * (j + 1) / ne : ℚ) : ℝ) ≤ x)
    (hhi : x ≤ ((1 - (2 / 25 : ℚ) * j / ne : ℚ) : ℝ)) :
    (edgeSquaredInterval p j ne).Contains p x := rationalInterval_contains hlo hhi

theorem radius_grid_sqrtChecks : ∀ i : Fin 32,
    (rationalInterval 128 (radiusSquaredCut i 32) (radiusSquaredCut (i + 1) 32)).sqrtCheck = true
      := by
  decide +kernel

theorem radius_grid_cover {R : ℝ} (hR : 60849 / 100000 ≤ R) (hRhi : R ^ 2 ≤ 3 / 8) :
    ∃ i : Fin 32, (radiusInterval 128 i 32).Contains 128 R := by
  have hR0 : 0 ≤ R := by linarith
  have hlo : (radiusSquaredCut 0 32 : ℝ) ≤ R ^ 2 := by
    norm_num [radiusSquaredCut, radiusSquaredLow]
    nlinarith
  have hhi : R ^ 2 ≤ (radiusSquaredCut 32 32 : ℝ) := by
    norm_num [radiusSquaredCut, radiusSquaredLow]
    exact hRhi
  obtain ⟨i, hi, hl, hu⟩ := exists_consecutive_interval (f := fun i ↦ (radiusSquaredCut i 32 : ℝ))
    (by norm_num : 0 < 32) hlo hhi
  exact ⟨⟨i, hi⟩, radiusInterval_contains hR0 hl hu (radius_grid_sqrtChecks ⟨i, hi⟩)⟩

end BlaschkeLebesgue.Certificates.ClippedHull

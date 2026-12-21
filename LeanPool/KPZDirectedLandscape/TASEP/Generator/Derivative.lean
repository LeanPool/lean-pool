/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Generator.MassSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs2

/-!
# Differentiating the real extension

Work on a bounded open interval around the time in question. The derivative
of the factorial series shifts the coefficient sequence by one. The
exponential factor then contributes the negative of the original series.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Nat

namespace KPZDirectedLandscape.TASEP

open Classical in
private noncomputable def attemptTermDerivative (c : ℕ → ℝ) (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => attemptSeriesWeight s k * c (k + 1)

open Classical in
private theorem hasDerivAt_attemptTerm (c : ℕ → ℝ) (s : ℝ) (k : ℕ) :
    HasDerivAt (fun t => attemptSeriesWeight t k * c k) (attemptTermDerivative c s k) s := by
  cases k with
  | zero =>
    simpa [attemptSeriesWeight, attemptTermDerivative] using (hasDerivAt_const s (c 0))
  | succ k =>
    have h := (((hasDerivAt_id' s).fun_pow (k + 1)).div_const ((k + 1)! : ℝ)).mul_const
      (c (k + 1))
    convert h using 1
    · rfl
    · change s ^ k / (k ! : ℝ) * c (k + 1) =
        ((k + 1 : ℕ) : ℝ) * s ^ (k + 1 - 1) * 1 / ((k + 1)! : ℝ) * c (k + 1)
      rw [Nat.add_one_sub_one, mul_one, Nat.factorial_succ, Nat.cast_mul]
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp

open Classical in
private theorem hasDerivAt_attemptFactorialSeries (c : ℕ → ℝ) (hc : ∀ k, ‖c k‖ ≤ 1) (s : ℝ) :
    HasDerivAt (fun t => ∑' k, attemptSeriesWeight t k * c k)
      (∑' k, attemptSeriesWeight s k * c (k + 1)) s := by
  let R := ‖s‖ + 1
  let majorant : ℕ → ℝ
    | 0 => 0
    | k + 1 => attemptSeriesWeight R k
  have hR : ‖s‖ < R := lt_add_one _
  have hs : s ∈ Ioo (-R) R := by
    exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hR)
  have hmajorant : Summable majorant :=
    (summable_nat_add_iff 1).mp (summable_attemptSeriesWeight R)
  have hbound (k : ℕ) (t : ℝ) (ht : t ∈ Ioo (-R) R) :
      ‖attemptTermDerivative c t k‖ ≤ majorant k := by
    cases k with
    | zero => simp [attemptTermDerivative, majorant]
    | succ k =>
      apply norm_attemptSeriesWeight_mul_le (hc (k + 1))
      rw [Real.norm_eq_abs]
      exact (abs_lt.mpr ht).le
  have h := hasDerivAt_tsum_of_isPreconnected hmajorant isOpen_Ioo
    (convex_Ioo (-R) R).isPreconnected
    (fun k t _ => hasDerivAt_attemptTerm c t k) hbound hs
    (summable_attemptSeriesWeight_mul c hc s) hs
  have hsum : Summable (attemptTermDerivative c s) :=
    hmajorant.of_norm_bounded (fun k => hbound k s hs)
  rw [hsum.tsum_eq_zero_add] at h
  simpa only [attemptTermDerivative, zero_add] using h

open Classical in
/-- The locally dominated series is differentiable at every real argument. -/
theorem hasDerivAt_attemptMassSeries (c : ℕ → ℝ) (hc : ∀ k, ‖c k‖ ≤ 1) (s : ℝ) :
    HasDerivAt (attemptMassSeries c)
      (attemptMassSeries (fun k => c (k + 1)) s - attemptMassSeries c s) s := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
    simpa only [mul_neg, mul_one] using ((hasDerivAt_neg' s).exp)
  convert hexp.mul (hasDerivAt_attemptFactorialSeries c hc s) using 1
  · rfl
  · unfold attemptMassSeries
    ring

open Classical in
theorem continuous_law_real_apply {N : ℕ} (y : Config N) (A : Set (Config N)) :
    Continuous (fun t : ℝ≥0 => (law t y).real A) := by
  by_cases hN : 0 < N
  · let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    simp_rw [law_real_eq_attemptMassSeries hN]
    have hc : Continuous (attemptMassSeries (attemptCountMass y A)) :=
      continuous_iff_continuousAt.mpr fun s =>
        (hasDerivAt_attemptMassSeries _ (norm_attemptCountMass_le_one y A) s).continuousAt
    exact hc.comp (continuous_const.mul NNReal.continuous_coe)
  · simp_rw [law_of_not_pos hN]
    exact continuous_const

open Classical in
/-- At positive time the nonnegative-time law agrees locally with its real
extension. This yields the derivative in terms of consecutive attempt counts. -/
theorem hasDerivAt_law_attemptMassSeries {N : ℕ} [Nonempty (Fin N)] (hN : 0 < N)
    (y : Config N) (A : Set (Config N)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (law s.toNNReal y).real A)
      ((attemptMassSeries (fun k => attemptCountMass y A (k + 1)) ((N : ℝ) * t) -
        attemptMassSeries (attemptCountMass y A) ((N : ℝ) * t)) * (N : ℝ)) t := by
  have hscale : HasDerivAt (fun s : ℝ => (N : ℝ) * s) (N : ℝ) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (N : ℝ)
  have h := (hasDerivAt_attemptMassSeries _ (norm_attemptCountMass_le_one y A) _).comp t hscale
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [law_real_eq_attemptMassSeries hN, Real.coe_toNNReal s (le_of_lt hs)]
  rfl

end KPZDirectedLandscape.TASEP

/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.PairReduction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic

/-!
# KC-19b: the pair-reduction moment bound with the power trade-off

Interface of helper item KC-19b. With `a = #M^{1/k}` in `EMetric.pair_reduction`.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped ENNReal

/-- Pair reduction trades the size of a finite set against its distance scale
in the increment moment bound (Krätschmer–Urusov, Theorem 1.1). -/
theorem lintegral_iSup_pairs_rpow_le_ofReal {Θ S Ω : Type*} [MetricSpace Θ] [MetricSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : Θ → Ω → S) (hX : ∀ u, Measurable (X u)) {A ν q : ℝ} (hA : 0 ≤ A)
    (hν : 0 < ν) (hq : 0 < q)
    (hmom : ∀ u v : Θ, ∫⁻ ω, ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν) ∂μ ≤
      ENNReal.ofReal (A * dist u v ^ q))
    (M : Finset Θ) {b c : ℝ} (hb : (M.card : ℝ) ≤ b) (hc : 0 ≤ c) (k : ℕ) (hk : 0 < k) :
    ∫⁻ ω, (⨆ (s : ↥M) (t : {t : ↥M // edist s t ≤ ENNReal.ofReal c}),
        edist (X s ω) (X t ω)) ^ ν ∂μ ≤
      ENNReal.ofReal (2 ^ ν * b ^ (1 + 1 / (k : ℝ)) * A * ((k : ℝ) * c) ^ q) := by
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp : 0 ≤ 1 + 1 / (k : ℝ) := by positivity
  have hbnonneg : 0 ≤ b := (Nat.cast_nonneg M.card).trans hb
  have hM : (M.card : ℝ≥0∞) ≤ ((M.card : ℝ≥0∞) ^ (1 / (k : ℝ))) ^ k := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      one_div_mul_cancel (ne_of_gt hkpos), ENNReal.rpow_one]
  have hmom' : ∀ u v : Θ, ∫⁻ ω, edist (X u ω) (X v ω) ^ ν ∂μ ≤
      ENNReal.ofReal A * edist u v ^ q := by
    intro u v
    have h := hmom u v
    simp_rw [ofReal_dist_rpow _ _ hν.le] at h
    rw [ENNReal.ofReal_mul hA, ofReal_dist_rpow _ _ hq.le] at h
    exact h
  have hbound := lintegral_iSup_pairs_rpow_le X
    (fun u v => (hX u).edist (hX v)) hν hq hmom' M hM (ENNReal.ofReal c)
  have hcard : (M.card : ℝ≥0∞) ^ (1 / (k : ℝ)) * M.card =
      (M.card : ℝ≥0∞) ^ (1 + 1 / (k : ℝ)) := by
    rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by positivity), ENNReal.rpow_one,
      mul_comm]
  have hconvert : ENNReal.ofReal
      (2 ^ ν * b ^ (1 + 1 / (k : ℝ)) * A * ((k : ℝ) * c) ^ q) =
      (2 : ℝ≥0∞) ^ ν * ENNReal.ofReal b ^ (1 + 1 / (k : ℝ)) *
        ENNReal.ofReal A * ((k : ℝ≥0∞) * ENNReal.ofReal c) ^ q := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hν.le,
      ← ENNReal.ofReal_rpow_of_nonneg hbnonneg hexp,
      ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hkpos.le hc) hq.le,
      ENNReal.ofReal_mul hkpos.le, ENNReal.ofReal_natCast]
    norm_num
  rw [hconvert]
  refine hbound.trans ?_
  rw [mul_assoc ((2 : ℝ≥0∞) ^ ν), hcard]
  gcongr
  exact (by simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hb)

end PathLaws

end

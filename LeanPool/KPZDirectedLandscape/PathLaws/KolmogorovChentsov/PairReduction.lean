/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.RpowBasic
public import Mathlib.Topology.EMetricSpace.PairReduction

/-!
# KC-04: the moment form of `EMetric.pair_reduction`

Interface of helper item KC-04.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped ENNReal

/-- Pair reduction bounds the moment of nearby increments over a finite set
(Krätschmer–Urusov, Theorem 1.1, pair-reduction step). -/
theorem lintegral_iSup_pairs_rpow_le {T E Ω : Type*} [PseudoEMetricSpace T]
    [PseudoEMetricSpace E] [MeasurableSpace Ω] {μ : Measure Ω} (X : T → Ω → E)
    (hXm : ∀ s t, Measurable fun ω => edist (X s ω) (X t ω)) {ν q : ℝ} (hν : 0 < ν)
    (hq : 0 < q) {A' : ℝ≥0∞}
    (hX : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ ν ∂μ ≤ A' * edist s t ^ q)
    (M : Finset T) {a : ℝ≥0∞} {k : ℕ} (hM : (M.card : ℝ≥0∞) ≤ a ^ k) (c : ℝ≥0∞) :
    ∫⁻ ω, (⨆ (s : M) (t : {t : M // edist s t ≤ c}), edist (X s ω) (X t ω)) ^ ν ∂μ ≤
      2 ^ ν * a * M.card * A' * ((k : ℝ≥0∞) * c) ^ q := by
  classical
  obtain ⟨K, -, hK, hdist, hsup⟩ := EMetric.pair_reduction hM c E
  have hpoint (ω : Ω) :
      (⨆ (s : M) (t : {t : M // edist s t ≤ c}), edist (X s ω) (X t ω)) ^ ν ≤
        2 ^ ν * ∑ p ∈ K, edist (X p.1 ω) (X p.2 ω) ^ ν := by
    calc
      _ ≤ (2 * ⨆ p : K, edist (X p.val.1 ω) (X p.val.2 ω)) ^ ν :=
        ENNReal.rpow_le_rpow (hsup (fun t => X t ω)) hν.le
      _ = 2 ^ ν * (⨆ p : K, edist (X p.val.1 ω) (X p.val.2 ω)) ^ ν :=
        ENNReal.mul_rpow_of_nonneg _ _ hν.le
      _ ≤ _ := by
        apply mul_le_mul_right
        rw [iSup_subtype]
        exact iSup_finset_rpow_le_sum K (fun p => edist (X p.1 ω) (X p.2 ω)) hν
  calc
    _ ≤ ∫⁻ ω, 2 ^ ν * ∑ p ∈ K, edist (X p.1 ω) (X p.2 ω) ^ ν ∂μ :=
      lintegral_mono hpoint
    _ = 2 ^ ν * ∑ p ∈ K, ∫⁻ ω, edist (X p.1 ω) (X p.2 ω) ^ ν ∂μ := by
      rw [lintegral_const_mul _ (K.measurable_fun_sum fun p _ => (hXm p.1 p.2).pow_const ν),
        lintegral_finsetSum K (fun p _ => (hXm p.1 p.2).pow_const ν)]
    _ ≤ 2 ^ ν * ∑ p ∈ K, A' * ((k : ℝ≥0∞) * c) ^ q := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro p hp
      exact (hX p.1 p.2).trans (mul_le_mul_right
        (ENNReal.rpow_le_rpow (hdist p.1 p.2 hp) hq.le) _)
    _ = 2 ^ ν * (K.card : ℝ≥0∞) * A' * ((k : ℝ≥0∞) * c) ^ q := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ac_rfl
    _ ≤ _ := by
      calc
        _ ≤ 2 ^ ν * (a * M.card) * A' * ((k : ℝ≥0∞) * c) ^ q := by gcongr
        _ = _ := by ac_rfl

end PathLaws

end

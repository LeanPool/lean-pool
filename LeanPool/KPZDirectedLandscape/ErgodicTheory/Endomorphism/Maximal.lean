/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.ErgodicTheory.MaximalWeak

/-! # Maximal -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace ErgodicTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The integrated finite greedy bound for Birkhoff's pointwise ergodic theorem;
used for Dynkin (1978) Lemma 6.1. -/
theorem finite_maximal_measure_bound_of_measurePreserving
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (h : Ω → ℝ) (hm : Measurable h) (hi : Integrable h μ)
    (h0 : ∀ ω, 0 ≤ h ω) (L K : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (K : ℝ) * (μ.real {ω | ∃ n < L, a < orbitAverage T h n ω} * a) ≤
      ((K + L : ℕ) : ℝ) * ∫ ω, h ω ∂μ := by
  classical
  let E : Set Ω := {ω | ∃ n < L, a < orbitAverage T h n ω}
  have hE : MeasurableSet E := by
    simp only [E, ofPred_exists]
    apply MeasurableSet.iUnion
    intro n
    by_cases hn : n < L
    · simpa only [hn, true_and] using
        measurableSet_lt measurable_const (measurable_orbitAverage T hT.measurable h hm n)
    · simpa only [hn, false_and, ofPred_false] using
        (MeasurableSet.empty : MeasurableSet (∅ : Set Ω))
  let f : Ω → ℝ := E.indicator (fun _ => a)
  have hf : Integrable f μ := (integrable_const a).indicator hE
  have hstationary (g : Ω → ℝ) (hg : Integrable g μ) (j : ℕ) :
      (∫ ω, g (T^[j] ω) ∂μ) = ∫ ω, g ω ∂μ := by
    have hm : AEStronglyMeasurable g (Measure.map (T^[j]) μ) := by
      rw [(hT.iterate j).map_eq]
      exact hg.aestronglyMeasurable
    simpa only [(hT.iterate j).map_eq] using
      (integral_map (hT.iterate j).aemeasurable hm).symm
  have hfint (j : ℕ) : Integrable (fun ω => f (T^[j] ω)) μ :=
    (hT.iterate j).integrable_comp_of_integrable hf
  have hhint (j : ℕ) : Integrable (fun ω => h (T^[j] ω)) μ :=
    (hT.iterate j).integrable_comp_of_integrable hi
  have hbound := integral_mono
    (integrable_finsetSum (Finset.range K) (fun j _ => hfint j))
    (integrable_finsetSum (Finset.range (K + L)) (fun j _ => hhint j))
    (fun ω => by simpa only [f, E, Set.indicator_apply, mem_ofPred_eq] using
      finite_orbit_estimate T h h0 L K ha ω)
  change (∫ ω, ∑ j ∈ Finset.range K, f (T^[j] ω) ∂μ) ≤ _ at hbound
  rw [integral_finsetSum _ (fun j _ => hfint j),
    integral_finsetSum _ (fun j _ => hhint j)] at hbound
  simp_rw [hstationary f hf, hstationary h hi] at hbound
  have hfi : (∫ ω, f ω ∂μ) = μ.real E * a := by
    rw [show f = E.indicator (fun _ => a) from rfl, integral_indicator hE,
      setIntegral_const, smul_eq_mul]
  simpa only [hfi, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hbound


/-- The weak forward maximal inequality for Birkhoff's pointwise ergodic theorem;
used for Dynkin (1978) Lemma 6.1,
by greedy disjoint intervals, integration, and increasing horizons. -/
theorem weak_maximal_of_measurePreserving
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (h : Ω → ℝ) (hm : Measurable h) (hi : Integrable h μ)
    (h0 : ∀ ω, 0 ≤ h ω) {a : ℝ} (ha : 0 < a) :
    μ {ω | ∃ n : ℕ, a < orbitAverage T h n ω} ≤
      ENNReal.ofReal (a⁻¹ * ∫ ω, h ω ∂μ) := by
  -- Keep the maximum horizon finite while sending the orbit length to infinity.
  have hcap (L : ℕ) :
      μ {ω | ∃ n < L, a < orbitAverage T h n ω} ≤
        ENNReal.ofReal (a⁻¹ * ∫ ω, h ω ∂μ) := by
    let I : ℝ := ∫ ω, h ω ∂μ
    let E : Set Ω := {ω | ∃ n < L, a < orbitAverage T h n ω}
    have hnormalized (K : ℕ) : μ.real E * a ≤
        I + (L : ℝ) * I / ((K : ℝ) + 1) := by
      have hbound := finite_maximal_measure_bound_of_measurePreserving μ T hT h hm hi h0 L (K + 1)
        ha.le
      have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      apply (mul_le_mul_iff_left₀ hK).mp
      have heq : ((K : ℝ) + 1) * (I + (L : ℝ) * I / ((K : ℝ) + 1)) =
          ((K : ℝ) + 1 + (L : ℝ)) * I := by
        field_simp
      conv_lhs => rw [mul_comm]
      conv_rhs => rw [mul_comm, heq]
      simpa only [Nat.cast_add, Nat.cast_one] using hbound
    have hlimit : Tendsto
        (fun K : ℕ => I + (L : ℝ) * I / ((K : ℝ) + 1)) atTop (𝓝 I) := by
      simpa only [div_eq_mul_inv, one_mul, mul_zero, add_zero] using
        tendsto_const_nhds.add
          (tendsto_const_nhds.mul
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    have hreal : μ.real E * a ≤ I :=
      ge_of_tendsto hlimit (Filter.Eventually.of_forall hnormalized)
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    have := (le_div_iff₀ ha).2 hreal
    simpa only [div_eq_mul_inv, mul_comm] using this
  -- Increasing capped events recover the maximum over all positive lengths.
  have hmono : Monotone (fun L : ℕ =>
      {ω | ∃ n < L, a < orbitAverage T h n ω}) := by
    intro L M hLM ω hω
    obtain ⟨n, hn, havg⟩ := hω
    exact ⟨n, lt_of_lt_of_le hn hLM, havg⟩
  have hevent : {ω | ∃ n : ℕ, a < orbitAverage T h n ω} =
      ⋃ L : ℕ, {ω | ∃ n < L, a < orbitAverage T h n ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, n, Nat.lt_succ_self n, hn⟩
    · rintro ⟨L, n, _, hn⟩
      exact ⟨n, hn⟩
  rw [hevent, hmono.measure_iUnion]
  exact iSup_le hcap

end ErgodicTheory

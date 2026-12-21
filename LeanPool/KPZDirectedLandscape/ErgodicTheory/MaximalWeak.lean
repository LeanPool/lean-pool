/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving

/-! Greedy interval selection and the weak maximal inequality for the independent lattice input to
`lm:Bus54`. -/

@[expose] public section

open scoped BigOperators

namespace ErgodicTheory

/-- The finite greedy interval estimate used in the independent lattice input to `lm:Bus54`.
Each marked position starts a profitable interval of length at most `L`.
Selecting the first such interval and restarting after it bounds the total
marked cost by the nonnegative mass in the enlarged interval. -/
theorem greedy_interval_estimate
    (L K : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (bad : ℕ → Prop) [DecidablePred bad]
    (hw : ∀ j < K, bad j → ∃ n, 0 < n ∧ n ≤ L ∧
      (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, x (j + i)) :
    (∑ j ∈ Finset.range K, if bad j then a else 0) ≤
      ∑ j ∈ Finset.range (K + L), x j := by
  induction K using Nat.strong_induction_on generalizing x bad with
  | ind K ih =>
    by_cases hK : K = 0
    · subst K
      simpa only [Finset.range_zero, Finset.sum_empty, zero_add] using
        Finset.sum_nonneg (fun j _ => hx j)
    have hKpos : 0 < K := Nat.pos_of_ne_zero hK
    by_cases hb : bad 0
    · obtain ⟨n, hn, hnL, hnprofit⟩ := hw 0 hKpos hb
      simp only [zero_add] at hnprofit
      by_cases hnK : n ≤ K
      · -- Select the first witnessing interval, then restart after it.
        have htail := ih (K - n) (by omega)
          (fun j => x (n + j)) (fun j => hx (n + j))
          (fun j => bad (n + j)) (by
            intro j hj hjbad
            obtain ⟨m, hm, hmL, hmp⟩ := hw (n + j) (by omega) hjbad
            exact ⟨m, hm, hmL, by simpa only [Nat.add_assoc] using hmp⟩)
        have hhead : (∑ j ∈ Finset.range n, if bad j then a else 0) ≤
            ∑ j ∈ Finset.range n, x j := by
          calc
            _ ≤ ∑ _j ∈ Finset.range n, a := Finset.sum_le_sum (by
              intro j _
              split_ifs <;> simp only [le_refl, ha])
            _ = (n : ℝ) * a := by simp only [Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
            _ ≤ _ := hnprofit
        have hsplit : K = n + (K - n) := by omega
        have hsplitL : K + L = n + (K - n + L) := by omega
        conv_lhs => rw [hsplit, Finset.sum_range_add]
        conv_rhs => rw [hsplitL, Finset.sum_range_add]
        exact add_le_add hhead htail
      · -- The final selected interval can extend beyond the marked range.
        calc
          _ ≤ ∑ _j ∈ Finset.range K, a := Finset.sum_le_sum (by
            intro j _
            split_ifs <;> simp only [le_refl, ha])
          _ = (K : ℝ) * a := by simp only [Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          _ ≤ (n : ℝ) * a := mul_le_mul_of_nonneg_right (by exact_mod_cast
            (show K ≤ n by omega)) ha
          _ ≤ ∑ j ∈ Finset.range n, x j := hnprofit
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) (fun j _ _ => hx j)
    · -- An unmarked first position is skipped, at nonnegative mass cost.
      have htail := ih (K - 1) (by omega)
        (fun j => x (1 + j)) (fun j => hx (1 + j))
        (fun j => bad (1 + j)) (by
          intro j hj hjbad
          obtain ⟨m, hm, hmL, hmp⟩ := hw (1 + j) (by omega) hjbad
          exact ⟨m, hm, hmL, by simpa only [Nat.add_assoc] using hmp⟩)
      have hsplit : K = 1 + (K - 1) := by omega
      have hsplitL : K + L = 1 + (K - 1 + L) := by omega
      conv_lhs => rw [hsplit, Finset.sum_range_add]
      conv_rhs => rw [hsplitL, Finset.sum_range_add]
      simpa only [Finset.sum_range_one, hb, ite_false, zero_add] using
        add_le_add (hx 0) htail

end ErgodicTheory

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

namespace ErgodicTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A forward orbit average of positive length, as used in the independent lattice input to
`lm:Bus54`. -/
def orbitAverage (T : Ω → Ω) (h : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (((n + 1 : ℕ) : ℝ)⁻¹) *
    ∑ j ∈ Finset.range (n + 1), h (T^[j] ω)

/-- Forward orbit averages are measurable; independent lattice input to `lm:Bus54`. -/
theorem measurable_orbitAverage (T : Ω → Ω) (hT : Measurable T)
    (h : Ω → ℝ) (hm : Measurable h) (n : ℕ) :
    Measurable (orbitAverage T h n) := by
  exact (Finset.measurable_sum _ (fun j _ => hm.comp (hT.iterate j))).const_mul _

omit [MeasurableSpace Ω] in
/-- The pathwise finite greedy estimate for capped forward averages in the independent lattice input
to `lm:Bus54`. The extra `L` sites allow the final interval to overhang. -/
theorem finite_orbit_estimate (T : Ω → Ω) (h : Ω → ℝ)
    (h0 : ∀ ω, 0 ≤ h ω) (L K : ℕ) {a : ℝ} (ha : 0 ≤ a) (ω : Ω) :
    (∑ j ∈ Finset.range K,
      if ∃ n < L, a < orbitAverage T h n (T^[j] ω) then a else 0) ≤
      ∑ j ∈ Finset.range (K + L), h (T^[j] ω) := by
  classical
  apply greedy_interval_estimate L K a ha _ (fun j => h0 _) _
  intro j _ hj
  obtain ⟨n, hn, hnAvg⟩ := hj
  refine ⟨n + 1, Nat.succ_pos n, by omega, ?_⟩
  have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsum := (lt_inv_mul_iff₀ hnpos).mp hnAvg
  apply le_of_lt
  simpa only [Nat.add_comm j, Function.iterate_add_apply] using hsum


/-- The integrated finite greedy bound in the independent lattice input to `lm:Bus54`. -/
theorem finite_maximal_measure_bound
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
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
        measurableSet_lt measurable_const (measurable_orbitAverage T T.measurable h hm n)
    · simpa only [hn, false_and, ofPred_false] using
        (MeasurableSet.empty : MeasurableSet (∅ : Set Ω))
  let f : Ω → ℝ := E.indicator (fun _ => a)
  have hf : Integrable f μ := (integrable_const a).indicator hE
  have hstationary (g : Ω → ℝ) (j : ℕ) :
      (∫ ω, g (T^[j] ω) ∂μ) = ∫ ω, g ω ∂μ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simpa only [Function.iterate_succ_apply] using
        (hT.integral_comp' (fun ω => g (T^[j] ω))).trans ih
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
  simp_rw [hstationary] at hbound
  have hfi : (∫ ω, f ω ∂μ) = μ.real E * a := by
    rw [show f = E.indicator (fun _ => a) from rfl, integral_indicator hE,
      setIntegral_const, smul_eq_mul]
  simpa only [hfi, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hbound


/-- The weak forward maximal inequality for the independent lattice input to `lm:Bus54`,
by greedy disjoint intervals, integration, and increasing horizons. -/
theorem weak_maximal
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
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
      have hbound := finite_maximal_measure_bound μ T hT h hm hi h0 L (K + 1) ha.le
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
end

/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLogTimeCellTail

/-! A dyadic cell oscillation estimate with a deterministic increment error. -/

@[expose] public section

open MeasureTheory

namespace PathLaws

/-- The strict continuous cell oscillation inherits a stretched-exponential tail from
increment bounds with deterministic error. This uses `dyadicCellEvent_tail`,
`DL.dyadic_cell_continuous_pair_bound`, and `DL.continuous_cell_event_eq_dyadic`. -/
theorem dyadic_cell_oscillation_tail_with_error (K c L : ℝ)
    (hK : 0 < K) (hc : 0 < c) (hL : 0 ≤ L) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℝ → Ω → ℝ),
      (∀ s, Measurable (F s)) → (∀ ω, Continuous (fun s => F s ω)) →
      (∀ (k : ℕ) (j : Fin (2 ^ k)) (a : ℝ), 0 ≤ a →
        μ.real {ω | (a + L) * (2 : ℝ) ^ (-(k : ℝ) / 2) <
          |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|} ≤
          K * Real.exp (-c * a ^ ((3 : ℝ) / 2))) →
      ∀ u : ℝ, 0 < u →
        MeasurableSet {ω | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
          u < |F s ω - F t ω|} ∧
        μ.real {ω | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
          u < |F s ω - F t ω|} ≤ A * Real.exp (-b * u ^ ((3 : ℝ) / 2)) := by
  classical
  let p : ℝ := (3 : ℝ) / 2
  let c' : ℝ := c / (2 : ℝ) ^ p
  let K' : ℝ := K + Real.exp (c' * (2 * L) ^ p)
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hK' : 0 < K' := by dsimp [K']; positivity
  obtain ⟨A, b, hA, hb, hcell⟩ := dyadicCellEvent_tail K' c' hK' hc'
  let q : ℝ := 2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 4))
  have hq : 0 < q := by
    dsimp [q]
    have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (by norm_num : -(1 : ℝ) / 4 < 0)
    positivity
  refine ⟨A, b / q ^ p, hA, by positivity, ?_⟩
  intro Ω _ μ _ F hmeas hcont hinc u hu
  -- Remove the deterministic error using the two threshold ranges.
  have hundrift (k : ℕ) (j : Fin (2 ^ k)) (r : ℝ) (hr : 0 ≤ r) :
      μ.real {ω | r * (2 : ℝ) ^ (-(k : ℝ) / 2) <
        |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|} ≤
        K' * Real.exp (-c' * r ^ p) := by
    by_cases hlarge : 2 * L ≤ r
    · have hsub : {ω | r * (2 : ℝ) ^ (-(k : ℝ) / 2) <
          |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|} ⊆
          {ω | (r / 2 + L) * (2 : ℝ) ^ (-(k : ℝ) / 2) <
          |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|} := by
        intro ω hω
        have hs : 0 ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) := by positivity
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hs) hω
      have hrhalf : 0 ≤ r / 2 := div_nonneg (le_trans (mul_nonneg (by norm_num) hL) hlarge) (by
        norm_num)
      have hp : (r / 2) ^ p = r ^ p / (2 : ℝ) ^ p :=
        Real.div_rpow hr (by norm_num : (0 : ℝ) ≤ 2) p
      have he : -c * (r / 2) ^ p = -c' * r ^ p := by rw [hp]; dsimp [c']; ring
      calc
        _ ≤ μ.real {ω | (r / 2 + L) * (2 : ℝ) ^ (-(k : ℝ) / 2) <
          |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|} := measureReal_mono
            hsub
        _ ≤ K * Real.exp (-c * (r / 2) ^ p) := hinc k j (r / 2) hrhalf
        _ ≤ K' * Real.exp (-c' * r ^ p) := by
          rw [he]
          have hKK : K ≤ K' := le_add_of_nonneg_right (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hKK (Real.exp_pos _).le
    · have hp0 : 0 ≤ p := by norm_num [p]
      have hp : r ^ p ≤ (2 * L) ^ p := Real.rpow_le_rpow hr (le_of_not_ge hlarge) hp0
      have he : Real.exp (-c' * (2 * L) ^ p) ≤ Real.exp (-c' * r ^ p) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hone : 1 ≤ K' * Real.exp (-c' * (2 * L) ^ p) := by
        have hid : Real.exp (c' * (2 * L) ^ p) * Real.exp (-c' * (2 * L) ^ p) = 1 := by
          rw [← Real.exp_add]; simp
        dsimp [K']
        nlinarith [Real.exp_pos (-c' * (2 * L) ^ p)]
      exact measureReal_le_one.trans (hone.trans (mul_le_mul_of_nonneg_left he hK'.le))
  -- Apply the dyadic tail at the geometric scale u / q.
  have hm : 0 ≤ u / q := (div_pos hu hq).le
  have ht := hcell μ F (u / q) hm
    (fun _ _ _ _ => measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hmeas _).sub (hmeas _)))) hundrift
  constructor
  · -- Continuity reduces measurability to countably many fixed evaluations.
    rw [DL.continuous_cell_event_eq_dyadic F _ hcont]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hmeas _).sub (hmeas _)))
  · -- Outside the dyadic exceptional event the continuous pair bound is at most u.
    have hsub : {ω | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        u < |F s ω - F t ω|} ⊆ ⋃ (k : ℕ) (j : Fin (2 ^ k)),
          {ω | (u / q) * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
            |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|} := by
      intro ω ⟨s, hs, t, ht, hst⟩
      by_contra hω
      have hbound := DL.dyadic_cell_continuous_pair_bound F (u / q) hm ω (hcont ω) hω s t hs ht
      have heq : q * (u / q) = u := by field_simp
      change |F s ω - F t ω| ≤ q * (u / q) at hbound
      rw [heq] at hbound
      exact (not_lt_of_ge hbound) hst
    have hp : (u / q) ^ p = u ^ p / q ^ p := Real.div_rpow hu.le hq.le p
    calc
      _ ≤ _ := measureReal_mono hsub
      _ ≤ A * Real.exp (-b * (u / q) ^ p) := ht.2
      _ = A * Real.exp (-(b / q ^ p) * u ^ p) := by rw [hp]; congr 1; congr 1; ring

end PathLaws
end

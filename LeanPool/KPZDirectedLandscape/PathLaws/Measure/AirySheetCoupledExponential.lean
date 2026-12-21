/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.ExponentialTailExpectationConvergence

/-! # Airy sheet coupled exponential -/

@[expose] public section
open Filter MeasureTheory
open scoped ENNReal Topology
namespace PathLaws.DL

/-- DOV L:Sn-tight: the normed-space coupling step, using
`PathLaws.tendsto_integral_exp_of_exponential_tail`. The compact-sheet tail
and coupling are separate inputs to this helper. -/
theorem tendsto_exp_compactNorm_sub_of_stretched_tail
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℕ → Ω → E) (V : Ω → E)
    (hU : ∀ n, Measurable (U n)) (hV : Measurable V)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => U n ω) atTop (𝓝 (V ω)))
    (K b : ℝ) (hK : 0 < K) (hb : 0 < b)
    (htail : ∀ n t, 0 < t →
      μ {ω | t < ‖U n ω‖} ≤ ENNReal.ofReal (K * Real.exp (-b*t^((3 : ℝ)/2)))) :
    ∃ a : ℝ, 1 < a ∧
      (∀ n, Integrable (fun ω => a ^ (‖U n ω - V ω‖ ^ ((3 : ℝ)/2))) μ) ∧
      Tendsto (fun n => ∫ ω, a ^ (‖U n ω - V ω‖ ^ ((3 : ℝ)/2)) ∂μ) atTop (𝓝 1) := by
  classical
  let p : ℝ := (3 : ℝ) / 2
  let q : ℝ := (2 : ℝ) / 3
  have hp : 0 < p := by norm_num [p]
  have hq : 0 < q := by norm_num [q]
  have hqp : q * p = 1 := by norm_num [p, q]
  have hpq : p * q = 1 := by norm_num [p, q]

  -- Transfer each strict tail bound to the limit by Fatou on indicators.
  have htailV : ∀ t : ℝ, 0 < t →
      μ {ω | t < ‖V ω‖} ≤ ENNReal.ofReal (K * Real.exp (-b * t ^ p)) := by
    intro t ht
    let A : ℕ → Set Ω := fun n => {ω | t < ‖U n ω‖}
    let B : Set Ω := {ω | t < ‖V ω‖}
    have hA : ∀ n, MeasurableSet (A n) := by
      intro n
      exact measurableSet_lt measurable_const (hU n).norm
    have hB : MeasurableSet B :=
      measurableSet_lt measurable_const hV.norm

    -- Strict inequality persists eventually along each convergent sample path.
    have hind : ∀ᵐ ω ∂μ,
        B.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
          liminf (fun n => (A n).indicator (fun _ => (1 : ℝ≥0∞)) ω) atTop := by
      filter_upwards [hlim] with ω hω
      by_cases hωB : ω ∈ B
      · have hωB' : t < ‖V ω‖ := hωB
        have hev : ∀ᶠ n in atTop, t < ‖U n ω‖ :=
          (tendsto_order.1 hω.norm).1 t hωB'
        have hval : ∀ᶠ n in atTop,
            (A n).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := by
          filter_upwards [hev] with n hn
          exact Set.indicator_of_mem (show ω ∈ A n from hn) _
        simp only [Set.indicator_of_mem hωB]
        rw [Filter.liminf_congr hval]
        simp
      · simp only [Set.indicator_of_notMem hωB, zero_le]

    have h_int :
        (∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ) ≤
          liminf
            (fun n => ∫⁻ ω, (A n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ)
            atTop := by
      calc
        _ ≤ ∫⁻ ω,
              liminf (fun n => (A n).indicator (fun _ => (1 : ℝ≥0∞)) ω) atTop ∂μ :=
          lintegral_mono_ae hind
        _ ≤ _ :=
          lintegral_liminf_le (fun n => measurable_const.indicator (hA n))

    have hIntA (n : ℕ) :
        (∫⁻ ω, (A n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ) = μ (A n) := by
      rw [lintegral_indicator (hA n)]
      simp
    have hIntB :
        (∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ) = μ B := by
      rw [lintegral_indicator hB]
      simp

    have h_le : μ B ≤ liminf (fun n => μ (A n)) atTop := by
      simpa only [hIntA, hIntB] using h_int
    change μ B ≤ ENNReal.ofReal (K * Real.exp (-b * t ^ p))
    calc
      μ B ≤ liminf (fun n => μ (A n)) atTop := h_le
      _ ≤ liminf
          (fun _ : ℕ => ENNReal.ofReal (K * Real.exp (-b * t ^ p))) atTop :=
        Filter.liminf_le_liminf
          (Filter.Eventually.of_forall (fun n => htail n t ht))
      _ = _ := by simp

  -- The powered error is measurable and converges almost surely to zero.
  let X : ℕ → Ω → ℝ := fun n ω => ‖U n ω - V ω‖ ^ p
  have hX : ∀ n, Measurable (X n) := by
    intro n
    exact (Real.continuous_rpow_const hp.le).measurable.comp ((hU n).sub hV).norm

  have hpow : Tendsto (fun x : ℝ => x ^ p) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ p) 0 :=
      continuousAt_id.rpow continuousAt_const (Or.inr hp)
    simpa only [Real.zero_rpow hp.ne'] using hc.tendsto

  have hXlim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
    filter_upwards [hlim] with ω hω
    have hsub : Tendsto (fun n => U n ω - V ω) atTop (𝓝 0) := by
      have h := hω.sub (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => V ω) atTop (𝓝 (V ω)))
      simpa using h
    have hnorm : Tendsto (fun n => ‖U n ω - V ω‖) atTop (𝓝 0) := by
      simpa using hsub.norm
    exact hpow.comp hnorm

  -- Split the error tail at half of the inverse power and use the union bound.
  have hXtail : ∀ n u, 0 < u →
      μ {ω | u < X n ω} ≤
        ENNReal.ofReal
          ((2 * K) * Real.exp (-(b / (2 : ℝ) ^ p) * u)) := by
    intro n u hu
    let s : ℝ := u ^ q / 2
    have hs : 0 < s :=
      div_pos (Real.rpow_pos_of_pos hu q) (by norm_num)
    have hsp : s ^ p = u / (2 : ℝ) ^ p := by
      dsimp [s]
      rw [Real.div_rpow (Real.rpow_nonneg hu.le q) (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Real.rpow_mul hu.le, hqp, Real.rpow_one]

    have hsub : {ω | u < X n ω} ⊆
        {ω | s < ‖U n ω‖} ∪ {ω | s < ‖V ω‖} := by
      intro ω hω
      change u < ‖U n ω - V ω‖ ^ p at hω
      have hpowlt : u ^ q < ‖U n ω - V ω‖ := by
        have ht' := Real.rpow_lt_rpow hu.le hω hq
        have hid : (‖U n ω - V ω‖ ^ p) ^ q = ‖U n ω - V ω‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), hpq, Real.rpow_one]
        rwa [hid] at ht'
      by_cases hUn : s < ‖U n ω‖
      · exact Or.inl hUn
      · by_cases hVn : s < ‖V ω‖
        · exact Or.inr hVn
        · exfalso
          have hUnle : ‖U n ω‖ ≤ s := le_of_not_gt hUn
          have hVle : ‖V ω‖ ≤ s := le_of_not_gt hVn
          have hle : ‖U n ω - V ω‖ ≤ u ^ q := by
            calc
              ‖U n ω - V ω‖ ≤ ‖U n ω‖ + ‖V ω‖ := norm_sub_le _ _
              _ ≤ s + s := add_le_add hUnle hVle
              _ = u ^ q := by dsimp [s]; ring
          exact (not_lt_of_ge hle) hpowlt

    calc
      μ {ω | u < X n ω} ≤ μ ({ω | s < ‖U n ω‖} ∪ {ω | s < ‖V ω‖}) :=
        measure_mono hsub
      _ ≤ μ {ω | s < ‖U n ω‖} + μ {ω | s < ‖V ω‖} :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal (K * Real.exp (-b * s ^ p)) +
          ENNReal.ofReal (K * Real.exp (-b * s ^ p)) :=
        add_le_add (htail n s hs) (htailV s hs)
      _ = ENNReal.ofReal
          ((2 * K) * Real.exp (-(b / (2 : ℝ) ^ p) * u)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hsp]
        have he : -b * (u / (2 : ℝ) ^ p) = -(b / (2 : ℝ) ^ p) * u := by
          ring
        rw [he]
        ring

  -- Choose a rate strictly below the decay rate and apply the accepted result.
  have hd : 0 < b / (2 : ℝ) ^ p :=
    div_pos hb (Real.rpow_pos_of_pos (by norm_num) _)
  let r := (b / (2 : ℝ) ^ p) / 2
  have hr : 0 < r := half_pos hd
  have hrd : r < b / (2 : ℝ) ^ p := half_lt_self hd
  obtain ⟨hInt, hT⟩ :=
    tendsto_integral_exp_of_exponential_tail μ X hX
      (fun n ω => Real.rpow_nonneg (norm_nonneg _) _) hXlim
      (2 * K) (b / (2 : ℝ) ^ p) r
      (mul_nonneg (by norm_num) hK.le) hr hrd hXtail

  have hexp (x : ℝ) : (Real.exp r) ^ x = Real.exp (r * x) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos r), Real.log_exp]

  refine ⟨Real.exp r, Real.one_lt_exp_iff.mpr hr, ?_, ?_⟩
  · intro n
    simpa only [X, p, hexp] using hInt n
  · simpa only [X, p, hexp] using hT

end PathLaws.DL

/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.WeakLimitMapEquality
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Airy sheet law reconstruction -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace PathLaws.DL

/-- The centered row and the difference readout are integrable on every finite
interval, as used in DOV `P:uniq-sheet`. -/
theorem airySheet_row_integrable (f : C(ℝ × ℝ, ℝ)) (x y a b : ℝ) :
    IntervalIntegrable (fun z : ℝ => f (x, z + x) + z ^ 2) volume a b ∧
    IntervalIntegrable (fun z : ℝ => f (x, y) - (f (x, z + x) + z ^ 2))
      volume a b := by
  -- Both integrands are continuous on the compact interval.
  have h : Continuous (fun z : ℝ => f (x, z + x) + z ^ 2) := by fun_prop
  exact ⟨h.intervalIntegrable _ _, (continuous_const.sub h).intervalIntegrable _ _⟩

/-- Finite-radius centered row averages are measurable in the sheet, as used
in DOV `P:uniq-sheet`. -/
theorem measurable_airySheet_row_integral (x a b : ℝ) :
    (∀ f : C(ℝ × ℝ, ℝ), IntervalIntegrable (fun z : ℝ => f (x, z + x) + z ^ 2) volume a b) ∧
    Measurable (fun f : C(ℝ × ℝ, ℝ) =>
      ∫ z in a..b, (f (x, z + x) + z ^ 2)) := by
  -- Continuity supplies integrability at each stated radius.
  refine ⟨fun f => (airySheet_row_integrable f x 0 a b).1, ?_⟩
  -- Joint evaluation is continuous, so both restricted integrals are measurable.
  have h : Continuous (fun p : C(ℝ × ℝ, ℝ) × ℝ =>
      p.1 (x, p.2 + x) + p.2 ^ 2) := by fun_prop
  have h₁ := (h.measurable.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc a b))).measurable
  have h₂ := (h.measurable.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc b a))).measurable
  exact h₁.sub h₂

/-- The finite-radius readout in DOV `P:uniq-sheet` is measurable in the sheet. -/
theorem measurable_airySheet_readout (x y a b : ℝ) :
    (∀ f : C(ℝ × ℝ, ℝ), IntervalIntegrable
      (fun z : ℝ => f (x, y) - (f (x, z + x) + z ^ 2)) volume a b) ∧
    Measurable (fun f : C(ℝ × ℝ, ℝ) =>
      ∫ z in a..b, (f (x, y) - (f (x, z + x) + z ^ 2))) := by
  -- Continuity supplies integrability at each stated radius.
  refine ⟨fun f => (airySheet_row_integrable f x y a b).2, ?_⟩
  -- Joint continuity permits integration against each restricted measure.
  have h : Continuous (fun p : C(ℝ × ℝ, ℝ) × ℝ =>
      p.1 (x, y) - (p.1 (x, p.2 + x) + p.2 ^ 2)) := by fun_prop
  have h₁ := (h.measurable.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc a b))).measurable
  have h₂ := (h.measurable.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc b a))).measurable
  exact h₁.sub h₂

/-- The normalized readout equals the sheet value minus its centered row
average, the algebraic reconstruction step in DOV `P:uniq-sheet`. -/
theorem airySheet_readout_eq (f : C(ℝ × ℝ, ℝ)) (x y r : ℝ) (hr : 0 < r) :
    IntervalIntegrable (fun z : ℝ => f (x, z + x) + z ^ 2) volume (-r) r ∧
    IntervalIntegrable (fun z : ℝ => f (x, y) - (f (x, z + x) + z ^ 2)) volume (-r) r ∧
    (2 * r)⁻¹ * (∫ z in (-r)..r,
      (f (x, y) - (f (x, z + x) + z ^ 2))) =
    f (x, y) - (2 * r)⁻¹ * (∫ z in (-r)..r, (f (x, z + x) + z ^ 2)) := by
  -- Split the integral and normalize the constant term.
  have hint := airySheet_row_integrable f x y (-r) r
  constructor
  · exact hint.1
  constructor
  · exact hint.2
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (airySheet_row_integrable f x y (-r) r).1, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  have h : (2 * r : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The ergodic average gives the simultaneous row-value formula of DOV
`P:uniq-sheet`, at each fixed site. -/
theorem airySheet_readout_tendsto (f : C(ℝ × ℝ, ℝ)) (x y m : ℝ)
    (hmean : (∀ n : ℕ, IntervalIntegrable (fun z : ℝ => f (x, z + x) + z ^ 2)
      volume (-((n : ℝ) + 1)) ((n : ℝ) + 1)) ∧ Tendsto (fun n : ℕ =>
      (2 * ((n : ℝ) + 1))⁻¹ *
        (∫ z in (-((n : ℝ) + 1))..((n : ℝ) + 1),
          (f (x, z + x) + z ^ 2))) atTop (𝓝 m)) :
    (∀ n : ℕ, IntervalIntegrable
      (fun z : ℝ => f (x, y) - (f (x, z + x) + z ^ 2))
      volume (-((n : ℝ) + 1)) ((n : ℝ) + 1)) ∧
    Tendsto (fun n : ℕ =>
      (2 * ((n : ℝ) + 1))⁻¹ *
        (∫ z in (-((n : ℝ) + 1))..((n : ℝ) + 1),
          (f (x, y) - (f (x, z + x) + z ^ 2))) + m)
      atTop (𝓝 (f (x, y))) := by
  -- Continuity supplies integrability at each stated radius.
  refine ⟨fun n => (airySheet_row_integrable f x y _ _).2, ?_⟩
  -- Rewrite each readout using the finite-radius identity, then take limits.
  have heq : (fun n : ℕ =>
      (2 * ((n : ℝ) + 1))⁻¹ *
        (∫ z in (-((n : ℝ) + 1))..((n : ℝ) + 1),
          (f (x, y) - (f (x, z + x) + z ^ 2))) + m) =
      (fun n : ℕ => f (x, y) - (2 * ((n : ℝ) + 1))⁻¹ *
        (∫ z in (-((n : ℝ) + 1))..((n : ℝ) + 1),
          (f (x, z + x) + z ^ 2)) + m) := by
    funext n
    rw [(airySheet_readout_eq f x y _ (by positivity)).2.2]
  rw [heq]
  simpa only [sub_add_cancel] using
    (((tendsto_const_nhds (x := f (x, y))).sub hmean.2).add
      (tendsto_const_nhds (x := m)))

/-- The readouts in DOV `P:uniq-sheet` reconstruct any jointly indexed family
of row values when the corresponding centered row averages converge. -/
theorem airySheet_joint_readout_tendsto {ι : Type*} (f : C(ℝ × ℝ, ℝ))
    (x y : ι → ℝ) (m : ℝ)
    (hmean : ∀ i, (∀ n : ℕ, IntervalIntegrable
      (fun z : ℝ => f (x i, z + x i) + z ^ 2)
      volume (-((n : ℝ) + 1)) ((n : ℝ) + 1)) ∧ Tendsto (fun n : ℕ =>
      (2 * ((n : ℝ) + 1))⁻¹ *
        (∫ z in (-((n : ℝ) + 1))..((n : ℝ) + 1),
          (f (x i, z + x i) + z ^ 2))) atTop (𝓝 m)) :
    (∀ i (n : ℕ), IntervalIntegrable
      (fun z : ℝ => f (x i, y i) - (f (x i, z + x i) + z ^ 2))
      volume (-((n : ℝ) + 1)) ((n : ℝ) + 1)) ∧
    Tendsto (fun n : ℕ => fun i =>
      (2 * ((n : ℝ) + 1))⁻¹ *
        (∫ z in (-((n : ℝ) + 1))..((n : ℝ) + 1),
          (f (x i, y i) - (f (x i, z + x i) + z ^ 2))) + m)
      atTop (𝓝 (fun i => f (x i, y i))) := by
  -- Continuity supplies integrability at each stated radius.
  refine ⟨fun i n => (airySheet_row_integrable f (x i) (y i) _ _).2, ?_⟩
  -- Product convergence reduces the joint reconstruction to each row.
  exact tendsto_pi_nhds.mpr fun i => (airySheet_readout_tendsto f (x i) (y i) m (hmean i)).2

/-- Each jointly indexed finite-radius readout in DOV `P:uniq-sheet` is
measurable as a function of the continuous sheet. -/
theorem measurable_airySheet_joint_readout {ι : Type*} (x y : ι → ℝ)
    (m : ℝ) (n : ℕ) :
    (∀ f : C(ℝ × ℝ, ℝ), ∀ i, IntervalIntegrable
      (fun z : ℝ => f (x i, y i) - (f (x i, z + x i) + z ^ 2))
      volume (-((n : ℝ) + 1)) ((n : ℝ) + 1)) ∧
    Measurable (fun f : C(ℝ × ℝ, ℝ) => fun i =>
      (2 * ((n : ℝ) + 1))⁻¹ *
        (∫ z in (-((n : ℝ) + 1))..((n : ℝ) + 1),
          (f (x i, y i) - (f (x i, z + x i) + z ^ 2))) + m) := by
  -- Continuity supplies integrability at each stated radius.
  refine ⟨fun f i => (airySheet_row_integrable f (x i) (y i) _ _).2, ?_⟩
  -- Coordinate measurability follows from the measurable integral readout.
  apply Measurable.of_eval
  intro i
  exact (measurable_const.mul (measurable_airySheet_readout (x i) (y i) _ _).2).add
    measurable_const

/-- In DOV `P:uniq-sheet`, the joint law of a continuous finite-vector
curve is determined by its evaluations at rational arguments. -/
theorem airySheet_vector_curve_law_eq_of_rational_evaluations (n : ℕ)
    (μ ν : Measure C(ℝ, Fin n → ℝ))
    (h : μ.map (fun f : C(ℝ, Fin n → ℝ) => fun q : ℚ => f (q : ℝ)) =
      ν.map (fun f : C(ℝ, Fin n → ℝ) => fun q : ℚ => f (q : ℝ))) :
    μ = ν := by
  let e : C(ℝ, Fin n → ℝ) → (ℚ → Fin n → ℝ) := fun f q => f (q : ℝ)
  change μ.map e = ν.map e at h
  -- The rational evaluations are measurable for the curve Borel structure.
  have he_comap : @Measurable C(ℝ, Fin n → ℝ) (ℚ → Fin n → ℝ)
      (MeasurableSpace.comap e inferInstance) inferInstance e := by
    intro s hs
    exact ⟨s, hs, rfl⟩
  have he : Measurable e := by
    apply Measurable.of_eval
    intro q
    exact ContinuousMap.measurable_eval (q : ℝ)
  -- Density and continuity make every real evaluation measurable in that structure.
  have hid : @Measurable C(ℝ, Fin n → ℝ) C(ℝ, Fin n → ℝ)
      (MeasurableSpace.comap e inferInstance) inferInstance id := by
    refine (@ContinuousMap.measurable_iff_eval ℝ (Fin n → ℝ) _ _ _ _ _ _ _ _
      C(ℝ, Fin n → ℝ) (MeasurableSpace.comap e inferInstance) id).2 ?_
    intro x
    obtain ⟨q, _, _, hq⟩ := Real.exists_seq_rat_strictMono_tendsto x
    refine @measurable_of_tendsto_metrizable C(ℝ, Fin n → ℝ) (Fin n → ℝ)
      (MeasurableSpace.comap e inferInstance) _ _ _ _
      (fun k f => f (q k : ℝ)) (fun f => f x) ?_ ?_
    · intro k
      exact (measurable_pi_apply (q k)).comp he_comap
    · exact tendsto_pi_nhds.mpr fun f => (f.continuous.tendsto x).comp hq
  have hcomap : MeasurableSpace.comap e inferInstance =
      (inferInstance : MeasurableSpace C(ℝ, Fin n → ℝ)) := by
    apply le_antisymm
    · intro s hs
      rcases hs with ⟨t, ht, rfl⟩
      exact he ht
    · exact hid
  -- Pull each measurable curve event back from a rational-evaluation event.
  ext s hs
  have hscomap : @MeasurableSet C(ℝ, Fin n → ℝ)
      (MeasurableSpace.comap e inferInstance) s := by
    rw [hcomap]
    exact hs
  rcases hscomap with ⟨t, ht, hst⟩
  calc
    μ s = μ.map e t := by rw [Measure.map_apply he ht, hst]
    _ = ν.map e t := by rw [h]
    _ = ν s := by rw [Measure.map_apply he ht, hst]

/-- The joint row-difference curve used in DOV `P:uniq-sheet`. -/
def airySheet_rowDifferenceCurve {n : ℕ} (x y : Fin n → ℝ)
    (f : C(ℝ × ℝ, ℝ)) : C(ℝ, Fin n → ℝ) :=
  ⟨fun z i => f (x i, y i) - f (x i, z + x i), by
    apply continuous_pi
    intro i
    fun_prop⟩

/-- The finite family of row-difference curves in DOV `P:uniq-sheet` is
measurable jointly in the sheet. -/
theorem measurable_airySheet_rowDifferenceCurve {n : ℕ} (x y : Fin n → ℝ) :
    Measurable (airySheet_rowDifferenceCurve x y) := by
  -- Test the curve at each real argument and each vector coordinate.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  apply Measurable.of_eval
  intro i
  exact (((continuous_eval_const (x i, y i)).sub
    (continuous_eval_const (x i, z + x i))).measurable)

/-- In DOV `P:uniq-sheet`, a common joint law of rational evaluations of
all these row differences determines their joint continuous-curve law. -/
theorem airySheet_rowDifferenceCurve_law_eq {n : ℕ} (x y : Fin n → ℝ)
    (μ ν : Measure C(ℝ × ℝ, ℝ))
    (h : μ.map (fun f : C(ℝ × ℝ, ℝ) => fun q : ℚ => fun i : Fin n =>
        f (x i, y i) - f (x i, (q : ℝ) + x i)) =
      ν.map (fun f : C(ℝ × ℝ, ℝ) => fun q : ℚ => fun i : Fin n =>
        f (x i, y i) - f (x i, (q : ℝ) + x i))) :
    μ.map (airySheet_rowDifferenceCurve x y) =
      ν.map (airySheet_rowDifferenceCurve x y) := by
  -- Rational evaluation of the vector curve is the stated difference array.
  apply airySheet_vector_curve_law_eq_of_rational_evaluations
  have he : Measurable (fun f : C(ℝ, Fin n → ℝ) => fun q : ℚ => f (q : ℝ)) := by
    apply Measurable.of_eval
    intro q
    exact ContinuousMap.measurable_eval (q : ℝ)
  rw [Measure.map_map he (measurable_airySheet_rowDifferenceCurve x y),
    Measure.map_map he (measurable_airySheet_rowDifferenceCurve x y)]
  exact h

/-- The joint finite-radius readouts in DOV `P:uniq-sheet` are determined by
the joint law of the continuous row-difference curves. -/
theorem airySheet_joint_readout_law_eq {n : ℕ} (x y : Fin n → ℝ)
    (μ ν : Measure C(ℝ × ℝ, ℝ)) (m : ℝ) (k : ℕ)
    (h : μ.map (airySheet_rowDifferenceCurve x y) =
      ν.map (airySheet_rowDifferenceCurve x y)) :
    (∀ f : C(ℝ × ℝ, ℝ), ∀ i : Fin n,
      IntervalIntegrable (fun z : ℝ => f (x i, y i) - (f (x i, z + x i) + z ^ 2))
        volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧
    μ.map (fun f : C(ℝ × ℝ, ℝ) => fun i : Fin n =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (x i, y i) - (f (x i, z + x i) + z ^ 2))) + m) =
    ν.map (fun f : C(ℝ × ℝ, ℝ) => fun i : Fin n =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (x i, y i) - (f (x i, z + x i) + z ^ 2))) + m) := by
  -- Continuity supplies integrability at each stated radius.
  refine ⟨fun f i => (airySheet_row_integrable f (x i) (y i) _ _).2, ?_⟩
  let F : C(ℝ, Fin n → ℝ) → (Fin n → ℝ) := fun g i =>
    (2 * ((k : ℝ) + 1))⁻¹ *
      (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1), (g z i - z ^ 2)) + m
  -- Integration of the jointly continuous integrand is measurable.
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    have hc : Continuous (fun p : C(ℝ, Fin n → ℝ) × ℝ => p.1 p.2 i - p.2 ^ 2) := by
      fun_prop
    have h₁ := (hc.measurable.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc (-((k : ℝ) + 1)) ((k : ℝ) + 1)))).measurable
    have h₂ := (hc.measurable.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc ((k : ℝ) + 1) (-((k : ℝ) + 1))))).measurable
    exact (measurable_const.mul (h₁.sub h₂)).add measurable_const
  -- Apply the same deterministic integral map to the two curve laws.
  have hm := congrArg (Measure.map F) h
  rw [Measure.map_map hF (measurable_airySheet_rowDifferenceCurve x y),
    Measure.map_map hF (measurable_airySheet_rowDifferenceCurve x y)] at hm
  convert hm using 1 <;> congr 1 <;> funext f i <;>
    simp only [Function.comp_apply, F, airySheet_rowDifferenceCurve, ContinuousMap.coe_mk]
  all_goals congr 2; apply intervalIntegral.integral_congr; intro z _; ring

/-- Diagonal translation of a continuous sheet, as in DOV `P:uniq-sheet`. -/
def airySheet_diagonalShift (x : ℝ) (f : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => f (p.1 + x, p.2 + x), by fun_prop⟩

/-- Diagonal translation is measurable on continuous sheet space, as used in
DOV `P:uniq-sheet`. -/
theorem measurable_airySheet_diagonalShift (x : ℝ) :
    Measurable (airySheet_diagonalShift x) := by
  -- Every shifted evaluation is a measurable evaluation of the original sheet.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  exact (continuous_eval_const (p.1 + x, p.2 + x)).measurable

/-- Diagonal stationarity transfers the centered zero-row mean to any fixed
row in DOV `P:uniq-sheet`. -/
theorem airySheet_row_mean_of_stationarity
    (μ : Measure C(ℝ × ℝ, ℝ)) (x m : ℝ)
    (hstationary : μ.map (airySheet_diagonalShift x) = μ)
    (hmean : ∀ᵐ f ∂μ, (∀ k : ℕ, IntervalIntegrable (fun z : ℝ => f (0, z) + z ^ 2)
      volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧ Tendsto (fun n : ℕ =>
      (2 * ((n : ℝ) + 1))⁻¹ *
        (∫ z in (-((n : ℝ) + 1))..((n : ℝ) + 1),
          (f (0, z) + z ^ 2))) atTop (𝓝 m)) :
    ∀ᵐ f ∂μ, (∀ n : ℕ, IntervalIntegrable
      (fun z : ℝ => f (x, z + x) + z ^ 2)
      volume (-((n : ℝ) + 1)) ((n : ℝ) + 1)) ∧ Tendsto (fun n : ℕ =>
      (2 * ((n : ℝ) + 1))⁻¹ *
        (∫ z in (-((n : ℝ) + 1))..((n : ℝ) + 1),
          (f (x, z + x) + z ^ 2))) atTop (𝓝 m) := by
  -- Pull the zero-row event back through the measure-preserving shift.
  have hshift : ∀ᵐ f ∂μ, Tendsto (fun n : ℕ =>
      (2 * ((n : ℝ) + 1))⁻¹ *
        (∫ z in (-((n : ℝ) + 1))..((n : ℝ) + 1),
          (airySheet_diagonalShift x f (0, z) + z ^ 2))) atTop (𝓝 m) := by
    have hm : ∀ᵐ f ∂μ.map (airySheet_diagonalShift x), Tendsto (fun n : ℕ =>
        (2 * ((n : ℝ) + 1))⁻¹ *
          (∫ z in (-((n : ℝ) + 1))..((n : ℝ) + 1),
            (f (0, z) + z ^ 2))) atTop (𝓝 m) := by
      rw [hstationary]
      exact hmean.mono fun _ hf => hf.2
    exact ae_of_ae_map (measurable_airySheet_diagonalShift x).aemeasurable hm
  -- The shifted zero row is exactly the centered row at x.
  filter_upwards [hshift] with f hf
  -- Continuity supplies integrability at each stated radius.
  refine ⟨fun n => (airySheet_row_integrable f x 0 _ _).1, ?_⟩
  simpa only [airySheet_diagonalShift, ContinuousMap.coe_mk, zero_add] using hf

/-- A finite family of centered row means converges simultaneously under
stationarity, as used in DOV `P:uniq-sheet`. -/
theorem airySheet_joint_row_mean_of_stationarity {n : ℕ}
    (μ : Measure C(ℝ × ℝ, ℝ)) (x : Fin n → ℝ) (m : ℝ)
    (hstationary : ∀ i, μ.map (airySheet_diagonalShift (x i)) = μ)
    (hmean : ∀ᵐ f ∂μ, (∀ k : ℕ, IntervalIntegrable (fun z : ℝ => f (0, z) + z ^ 2)
      volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧ Tendsto (fun k : ℕ =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (0, z) + z ^ 2))) atTop (𝓝 m)) :
    ∀ᵐ f ∂μ, ∀ i, (∀ k : ℕ, IntervalIntegrable
      (fun z : ℝ => f (x i, z + x i) + z ^ 2)
      volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧ Tendsto (fun k : ℕ =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (x i, z + x i) + z ^ 2))) atTop (𝓝 m) := by
  -- Intersect the finitely many full-measure row events.
  exact ae_all_iff.mpr fun i =>
    airySheet_row_mean_of_stationarity μ (x i) m (hstationary i) hmean

/-- The finite-vector readout converges almost surely to the corresponding
sheet values under the stationarity and mean inputs of DOV `P:uniq-sheet`. -/
theorem airySheet_joint_readout_ae_tendsto {n : ℕ}
    (μ : Measure C(ℝ × ℝ, ℝ)) (x y : Fin n → ℝ) (m : ℝ)
    (hstationary : ∀ i, μ.map (airySheet_diagonalShift (x i)) = μ)
    (hmean : ∀ᵐ f ∂μ, (∀ k : ℕ, IntervalIntegrable (fun z : ℝ => f (0, z) + z ^ 2)
      volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧ Tendsto (fun k : ℕ =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (0, z) + z ^ 2))) atTop (𝓝 m)) :
    ∀ᵐ f ∂μ, (∀ i (k : ℕ), IntervalIntegrable
      (fun z : ℝ => f (x i, y i) - (f (x i, z + x i) + z ^ 2))
      volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧ Tendsto (fun k : ℕ => fun i =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (x i, y i) - (f (x i, z + x i) + z ^ 2))) + m)
      atTop (𝓝 (fun i => f (x i, y i))) := by
  -- The simultaneous row means yield convergence of all readout coordinates.
  filter_upwards [airySheet_joint_row_mean_of_stationarity μ x m hstationary hmean] with f hf
  exact airySheet_joint_readout_tendsto f x y m hf

/-- The joint row-difference curve law and the common ergodic mean determine
joint sheet values, as in DOV `P:uniq-sheet`. -/
theorem airySheet_joint_values_law_eq {n : ℕ} (x y : Fin n → ℝ)
    (μ ν : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (m : ℝ)
    (hstationaryμ : ∀ i, (μ : Measure C(ℝ × ℝ, ℝ)).map (airySheet_diagonalShift (x i)) = μ)
    (hstationaryν : ∀ i, (ν : Measure C(ℝ × ℝ, ℝ)).map (airySheet_diagonalShift (x i)) = ν)
    (hmeanμ : ∀ᵐ f ∂(μ : Measure C(ℝ × ℝ, ℝ)), (∀ k : ℕ, IntervalIntegrable (fun z : ℝ => f (0,
      z) + z ^ 2)
      volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧ Tendsto (fun k : ℕ =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (0, z) + z ^ 2))) atTop (𝓝 m))
    (hmeanν : ∀ᵐ f ∂(ν : Measure C(ℝ × ℝ, ℝ)), (∀ k : ℕ, IntervalIntegrable (fun z : ℝ => f (0,
      z) + z ^ 2)
      volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧ Tendsto (fun k : ℕ =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (0, z) + z ^ 2))) atTop (𝓝 m))
    (hcurve : (μ : Measure C(ℝ × ℝ, ℝ)).map (airySheet_rowDifferenceCurve x y) =
      (ν : Measure C(ℝ × ℝ, ℝ)).map (airySheet_rowDifferenceCurve x y)) :
    μ.map (fun f => fun i => f (x i, y i)) =
      ν.map (fun f => fun i => f (x i, y i)) := by
  let R : ℕ → C(ℝ × ℝ, ℝ) → (Fin n → ℝ) := fun k f i =>
    (2 * ((k : ℝ) + 1))⁻¹ *
      (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
        (f (x i, y i) - (f (x i, z + x i) + z ^ 2))) + m
  let V : C(ℝ × ℝ, ℝ) → (Fin n → ℝ) := fun f i => f (x i, y i)
  -- The finite vector of evaluations is measurable.
  have hV : Measurable V := by
    apply Measurable.of_eval
    intro i
    exact (continuous_eval_const (x i, y i)).measurable
  -- The common curve law gives the same law at each radius.
  have hR : ∀ k, μ.map (R k) = ν.map (R k) := by
    intro k
    apply Subtype.ext
    exact (airySheet_joint_readout_law_eq x y μ ν m k hcurve).2
  -- Stationarity transfers the mean to all rows, and weak limits identify the laws.
  exact map_eq_of_ae_tendsto_of_map_eq μ ν R R V V
    (fun k => (measurable_airySheet_joint_readout x y m k).2)
    (fun k => (measurable_airySheet_joint_readout x y m k).2)
    hV hV hR
    ((airySheet_joint_readout_ae_tendsto μ x y m hstationaryμ hmeanμ).mono (fun _ hf => hf.2))
    ((airySheet_joint_readout_ae_tendsto ν x y m hstationaryν hmeanν).mono (fun _ hf => hf.2))

/-- Joint rational evaluations of row differences determine joint sheet values
under the common mean and stationarity inputs in DOV `P:uniq-sheet`. -/
theorem airySheet_joint_values_law_eq_of_rational_differences {n : ℕ}
    (x y : Fin n → ℝ) (μ ν : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (m : ℝ)
    (hstationaryμ : ∀ i, (μ : Measure C(ℝ × ℝ, ℝ)).map (airySheet_diagonalShift (x i)) = μ)
    (hstationaryν : ∀ i, (ν : Measure C(ℝ × ℝ, ℝ)).map (airySheet_diagonalShift (x i)) = ν)
    (hmeanμ : ∀ᵐ f ∂(μ : Measure C(ℝ × ℝ, ℝ)), (∀ k : ℕ, IntervalIntegrable (fun z : ℝ => f (0,
      z) + z ^ 2)
      volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧ Tendsto (fun k : ℕ =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (0, z) + z ^ 2))) atTop (𝓝 m))
    (hmeanν : ∀ᵐ f ∂(ν : Measure C(ℝ × ℝ, ℝ)), (∀ k : ℕ, IntervalIntegrable (fun z : ℝ => f (0,
      z) + z ^ 2)
      volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧ Tendsto (fun k : ℕ =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (0, z) + z ^ 2))) atTop (𝓝 m))
    (h : (μ : Measure C(ℝ × ℝ, ℝ)).map
        (fun f => fun q : ℚ => fun i : Fin n => f (x i, y i) - f (x i, (q : ℝ) + x i)) =
      (ν : Measure C(ℝ × ℝ, ℝ)).map
        (fun f => fun q : ℚ => fun i : Fin n => f (x i, y i) - f (x i, (q : ℝ) + x i))) :
    μ.map (fun f => fun i => f (x i, y i)) =
      ν.map (fun f => fun i => f (x i, y i)) := by
  -- Continuity upgrades the joint rational difference law to the curve law.
  have hc := airySheet_rowDifferenceCurve_law_eq x y μ ν h
  -- The finite-radius readouts converge jointly to the sheet values.
  exact airySheet_joint_values_law_eq x y μ ν m hstationaryμ hstationaryν hmeanμ hmeanν hc

/-- In DOV `P:uniq-sheet`, diagonal stationarity, the common joint law of
positive rational-row differences, and the common almost-sure centered zero-row
mean determine the sheet law. -/
theorem airySheet_law_eq_of_rational_differences
    (μ ν : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (m : ℝ)
    (hstationaryμ : ∀ s : ℝ, (μ : Measure C(ℝ × ℝ, ℝ)).map (airySheet_diagonalShift s) = μ)
    (hstationaryν : ∀ s : ℝ, (ν : Measure C(ℝ × ℝ, ℝ)).map (airySheet_diagonalShift s) = ν)
    (hmeanμ : ∀ᵐ f ∂(μ : Measure C(ℝ × ℝ, ℝ)),
      (∀ k : ℕ, IntervalIntegrable (fun z : ℝ => f (0, z) + z ^ 2)
        volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧ Tendsto (fun k : ℕ =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (0, z) + z ^ 2))) atTop (𝓝 m))
    (hmeanν : ∀ᵐ f ∂(ν : Measure C(ℝ × ℝ, ℝ)),
      (∀ k : ℕ, IntervalIntegrable (fun z : ℝ => f (0, z) + z ^ 2)
        volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧ Tendsto (fun k : ℕ =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (0, z) + z ^ 2))) atTop (𝓝 m))
    (hdifferences : (μ : Measure C(ℝ × ℝ, ℝ)).map
        (fun f (p : {x : ℚ // 0 < x} × ℚ × ℚ) =>
          f (p.1, p.2.1) - f (p.1, p.2.2)) =
      (ν : Measure C(ℝ × ℝ, ℝ)).map
        (fun f (p : {x : ℚ // 0 < x} × ℚ × ℚ) =>
          f (p.1, p.2.1) - f (p.1, p.2.2))) :
    μ = ν := by
  let D := {x : ℚ // 0 < x} × ℚ × ℚ
  let A : C(ℝ × ℝ, ℝ) → (D → ℝ) := fun f p =>
    f (p.1, p.2.1) - f (p.1, p.2.2)
  let E {n : ℕ} (p : Fin n → ℝ × ℝ) : C(ℝ × ℝ, ℝ) → (Fin n → ℝ) :=
    fun f i => f (p i)
  have hA : Measurable A := Measurable.of_eval fun p =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hE {n : ℕ} (p : Fin n → ℝ × ℝ) : Measurable (E p) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (p i)
  -- Project the common array law onto all rational arguments of the chosen rows at once.
  have hpositive {n : ℕ} (x y : Fin n → ℚ) (hx : ∀ i, 0 < x i) :
      μ.map (E fun i => (x i, y i)) = ν.map (E fun i => (x i, y i)) := by
    let project : (D → ℝ) → ℚ → Fin n → ℝ := fun a q i =>
      a (⟨x i, hx i⟩, y i, q + x i)
    have hproject : Measurable project :=
      Measurable.of_eval fun q => Measurable.of_eval fun i => measurable_pi_apply _
    have harray := congrArg (Measure.map project) hdifferences
    change Measure.map project (Measure.map A μ) = Measure.map project (Measure.map A ν)
      at harray
    rw [Measure.map_map hproject hA, Measure.map_map hproject hA] at harray
    have hcompose : project ∘ A = fun f (q : ℚ) (i : Fin n) =>
        f (x i, y i) - f (x i, (q : ℝ) + x i) := by
      funext f q i
      simp only [Function.comp_apply, project, A, Rat.cast_add]
    rw [hcompose] at harray
    -- The measurable integral readouts converge jointly to the selected evaluations.
    exact airySheet_joint_values_law_eq_of_rational_differences
      (fun i => x i) (fun i => y i) μ ν m
      (fun i => hstationaryμ (x i)) (fun i => hstationaryν (x i))
      hmeanμ hmeanν harray
  -- Translate the whole rational family by one rational shift into positive rows.
  have hrational {n : ℕ} (x y : Fin n → ℚ) :
      μ.map (E fun i => (x i, y i)) = ν.map (E fun i => (x i, y i)) := by
    obtain ⟨b, hb⟩ := (Set.finite_range (fun i => -(x i : ℝ))).bddAbove
    obtain ⟨s, hs⟩ := exists_rat_gt b
    have hxs (i : Fin n) : 0 < x i + s := by
      have hi := hb (Set.mem_range_self i)
      exact_mod_cast (show (0 : ℝ) < (x i : ℝ) + (s : ℝ) by linarith)
    have hshift := congrArg (fun p : ProbabilityMeasure (Fin n → ℝ) =>
      (p : Measure (Fin n → ℝ))) (hpositive (fun i => x i + s) (fun i => y i + s) hxs)
    let p : Fin n → ℝ × ℝ := fun i => (x i, y i)
    have hcompose : E (fun i => ((↑(x i + s) : ℝ), (↑(y i + s) : ℝ))) =
        E p ∘ airySheet_diagonalShift s := by
      funext f i
      simp only [E, p, Function.comp_apply, airySheet_diagonalShift, ContinuousMap.coe_mk,
        Rat.cast_add]
    -- Stationarity identifies the two shifted marginals with their original marginals.
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (E p) μ = Measure.map (E p) ν
    change Measure.map (E fun i => ((↑(x i + s) : ℝ), (↑(y i + s) : ℝ))) μ =
      Measure.map (E fun i => ((↑(x i + s) : ℝ), (↑(y i + s) : ℝ))) ν at hshift
    rw [hcompose, ← Measure.map_map (hE p) (measurable_airySheet_diagonalShift s),
      ← Measure.map_map (hE p) (measurable_airySheet_diagonalShift s),
      hstationaryμ, hstationaryν] at hshift
    exact hshift
  -- Approximate every real site in a finite family by rational pairs simultaneously.
  have hreal (n : ℕ) (p : Fin n → ℝ × ℝ) : μ.map (E p) = ν.map (E p) := by
    choose x _ _ hx using fun i => Real.exists_seq_rat_strictMono_tendsto (p i).1
    choose y _ _ hy using fun i => Real.exists_seq_rat_strictMono_tendsto (p i).2
    let P : ℕ → Fin n → ℝ × ℝ := fun k i => (x i k, y i k)
    have hlim (f : C(ℝ × ℝ, ℝ)) :
        Tendsto (fun k => E (P k) f) atTop (𝓝 (E p f)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      exact (f.continuous.tendsto (p i)).comp ((hx i).prodMk_nhds (hy i))
    -- Continuity gives pointwise convergence, and the joint rational laws pass to the limit.
    exact map_eq_of_ae_tendsto_of_map_eq μ ν (fun k => E (P k)) (fun k => E (P k))
      (E p) (E p) (fun k => hE (P k)) (fun k => hE (P k)) (hE p) (hE p)
      (fun k => hrational (fun i => x i k) (fun i => y i k))
      (Filter.Eventually.of_forall hlim) (Filter.Eventually.of_forall hlim)
  -- Continuous sheet laws are determined by all finite evaluation families.
  apply ProbabilityMeasure.toMeasure_injective
  have hid : ProbabilityTheory.IdentDistrib (id : C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ)) id
      (μ : Measure C(ℝ × ℝ, ℝ)) (ν : Measure C(ℝ × ℝ, ℝ)) := by
    apply identDistrib_continuous_of_fin_eval measurable_id.aemeasurable measurable_id.aemeasurable
    intro n p
    exact ⟨(hE p).aemeasurable, (hE p).aemeasurable,
      congrArg (fun a : ProbabilityMeasure (Fin n → ℝ) => (a : Measure (Fin n → ℝ))) (hreal n p)⟩
  simpa only [Measure.map_id] using hid.map_eq

end PathLaws.DL

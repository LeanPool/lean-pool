/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Laws on products determined by bounded Lipschitz test functions

Two finite measures on `X × E` (`E` a pseudo-metric Borel space) agree if
`∫ 1_A(x) φ(m)` agree for all measurable `A ⊆ X` and all `φ : E → ℝ` bounded by `1` with a
Lipschitz bound `|φ m - φ m'| ≤ L dist m m'`. Used to identify the laws in Dauvergne–Zhang's
Proposition 3.8, whose proof controls exactly such test functions through a Wasserstein-type
telescoping estimate.
-/

public section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace KPZIdentification.DZ

/-- A test function: bounded by `1`, with a Lipschitz bound. -/
@[expose] def IsLipTest {E : Type*} [PseudoMetricSpace E] (φ : E → ℝ) : Prop :=
  (∀ m, |φ m| ≤ 1) ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ m m', |φ m - φ m'| ≤ L * dist m m'

/-- The Lipschitz approximants `max 0 (1 - n · dist(m, F))` of the indicator of `F`. -/
@[expose] noncomputable def closedApprox {E : Type*} [PseudoMetricSpace E] (F : Set E) (n : ℕ)
    (m : E) : ℝ :=
  max 0 (1 - n * infDist m F)

theorem closedApprox_isLipTest {E : Type*} [PseudoMetricSpace E] (F : Set E) (n : ℕ) :
    IsLipTest (closedApprox F n) := by
  refine ⟨fun m => ?_, n, n.cast_nonneg, fun m m' => ?_⟩
  · have h0 : 0 ≤ infDist m F := infDist_nonneg
    have hn : (0 : ℝ) ≤ n * infDist m F := mul_nonneg n.cast_nonneg h0
    rw [abs_le]
    constructor
    · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_left _ _)
    · exact max_le (by norm_num) (by linarith)
  · have h1 : |infDist m F - infDist m' F| ≤ dist m m' := by
      rw [abs_le]
      constructor
      · linarith [infDist_le_infDist_add_dist (x := m') (y := m) (s := F), dist_comm m m']
      · linarith [infDist_le_infDist_add_dist (x := m) (y := m') (s := F)]
    calc |closedApprox F n m - closedApprox F n m'|
        ≤ |(1 - n * infDist m F) - (1 - n * infDist m' F)| := by
          simp only [closedApprox]
          rw [max_comm 0, max_comm 0]
          exact abs_max_sub_max_le_abs _ _ _
      _ = n * |infDist m F - infDist m' F| := by
          rw [show (1 - n * infDist m F) - (1 - n * infDist m' F) =
            n * (infDist m' F - infDist m F) by ring, abs_mul, abs_of_nonneg n.cast_nonneg,
            abs_sub_comm]
      _ ≤ n * dist m m' := mul_le_mul_of_nonneg_left h1 n.cast_nonneg

theorem continuous_of_isLipTest {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ}
    (hφ : IsLipTest φ) : Continuous φ := by
  obtain ⟨-, L, hL, h⟩ := hφ
  refine Metric.continuous_iff.mpr fun m ε hε => ⟨ε / (L + 1), by positivity, fun m' hm' => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  calc |φ m - φ m'| ≤ L * dist m m' := h m m'
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact hm'.le) hL
    _ < ε := by
      rw [mul_div_assoc']
      rw [div_lt_iff₀ (by linarith)]
      nlinarith

theorem tendsto_closedApprox {E : Type*} [PseudoMetricSpace E] {F : Set E} (hF : IsClosed F)
    (hne : F.Nonempty) (m : E) :
    Tendsto (fun n => closedApprox F n m) atTop (𝓝 (F.indicator 1 m)) := by
  by_cases hm : m ∈ F
  · have : ∀ n, closedApprox F n m = 1 := fun n => by
      simp [closedApprox, infDist_zero_of_mem hm]
    simp only [this, indicator_of_mem hm, Pi.one_apply]
    exact tendsto_const_nhds
  · have hpos : 0 < infDist m F := (hF.notMem_iff_infDist_pos hne).mp hm
    rw [indicator_of_notMem hm]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / infDist m F)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
    have : 1 < n * infDist m F := by
      rw [div_lt_iff₀ hpos] at hN
      calc (1 : ℝ) < N * infDist m F := hN
        _ ≤ n * infDist m F := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hpos.le
    simp only [closedApprox]
    rw [max_eq_left (by linarith)]

/-- **Product laws from Lipschitz test functions.** -/
theorem measure_prod_eq_of_isLipTest {X E : Type*} [MeasurableSpace X] [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (ν ν' : Measure (X × E)) [IsFiniteMeasure ν]
    [IsFiniteMeasure ν']
    (h : ∀ A : Set X, MeasurableSet A → ∀ φ : E → ℝ, IsLipTest φ →
      ∫ p, A.indicator 1 p.1 * φ p.2 ∂ν = ∫ p, A.indicator 1 p.1 * φ p.2 ∂ν') :
    ν = ν' := by
  have hgen : (inferInstance : MeasurableSpace (X × E)) =
      MeasurableSpace.generateFrom
        (image2 (· ×ˢ ·) {A : Set X | MeasurableSet A} {F : Set E | IsClosed F}) := by
    have hE : (inferInstance : MeasurableSpace E) =
        MeasurableSpace.generateFrom {F : Set E | IsClosed F} := by
      rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]
    have hX : (inferInstance : MeasurableSpace X) =
        MeasurableSpace.generateFrom {A : Set X | MeasurableSet A} :=
      MeasurableSpace.generateFrom_measurableSet.symm
    conv_lhs => rw [show (inferInstance : MeasurableSpace (X × E)) =
      @Prod.instMeasurableSpace X E (MeasurableSpace.generateFrom {A : Set X | MeasurableSet A})
        (MeasurableSpace.generateFrom {F : Set E | IsClosed F}) by rw [← hE, ← hX]]
    exact generateFrom_prod_eq ⟨fun _ => univ, fun _ => MeasurableSet.univ, iUnion_const _⟩
      ⟨fun _ => univ, fun _ => isClosed_univ, iUnion_const _⟩
  have hrect : ∀ A : Set X, MeasurableSet A → ∀ F : Set E, IsClosed F → ν (A ×ˢ F) = ν' (A ×ˢ F)
    := by
    intro A hA F hF
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp
    have hlim (ρ : Measure (X × E)) [IsFiniteMeasure ρ] :
        Tendsto (fun n : ℕ => ∫ p, A.indicator 1 p.1 * closedApprox F n p.2 ∂ρ) atTop
          (𝓝 (ρ.real (A ×ˢ F))) := by
      have hlimit : ∀ p : X × E, Tendsto (fun n : ℕ => A.indicator 1 p.1 * closedApprox F n p.2)
          atTop (𝓝 ((A ×ˢ F).indicator 1 p)) := by
        intro p
        have := (tendsto_closedApprox hF hne p.2).const_mul (A.indicator 1 p.1)
        convert this using 2
        by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ F <;> simp [h1, h2, indicator, mem_prod]
      have hint := tendsto_integral_of_dominated_convergence (μ := ρ)
        (F := fun (n : ℕ) (p : X × E) => A.indicator 1 p.1 * closedApprox F n p.2) (fun _ => (1 :
          ℝ))
        (fun n => (((measurable_one.indicator hA).comp measurable_fst :
            Measurable fun p : X × E => A.indicator (1 : X → ℝ) p.1).mul
          ((continuous_of_isLipTest (closedApprox_isLipTest F n)).measurable.comp measurable_snd :
            Measurable fun p : X × E => closedApprox F n p.2)).aestronglyMeasurable)
        (integrable_const 1)
        (fun n => Eventually.of_forall fun p => by
          have h1 : |A.indicator (1 : X → ℝ) p.1| ≤ 1 := by
            by_cases hp : p.1 ∈ A <;> simp [hp]
          change |A.indicator (1 : X → ℝ) p.1 * closedApprox F n p.2| ≤ 1
          rw [abs_mul]
          have h2 := (closedApprox_isLipTest F n).1 p.2
          nlinarith [abs_nonneg (A.indicator (1 : X → ℝ) p.1), abs_nonneg (closedApprox F n p.2)])
        (Eventually.of_forall hlimit)
      rwa [integral_indicator_one ((hA.prod hF.measurableSet))] at hint
    have hreal : ν.real (A ×ˢ F) = ν'.real (A ×ˢ F) :=
      tendsto_nhds_unique (hlim ν) (by
        simpa only [h A hA _ (closedApprox_isLipTest F _)] using hlim ν')
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  refine ext_of_generate_finite _ hgen
    (IsPiSystem.prod MeasurableSpace.isPiSystem_measurableSet isPiSystem_isClosed) ?_ ?_
  · rintro _ ⟨A, hA, F, hF, rfl⟩
    exact hrect A hA F hF
  · rw [← univ_prod_univ]
    exact hrect univ MeasurableSet.univ univ isClosed_univ

end KPZIdentification.DZ

end

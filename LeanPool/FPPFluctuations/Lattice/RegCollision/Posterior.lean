/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegPaths
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite-window mass and summability of squared posteriors

The disjointness of the first-hit events is used through the finite-window
integral identity from REG-PATHS.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem regCollision_middle_bounds {n : ℕ} (hn : 6 ≤ n) {i : ℤ} (hi : i ∈ regMiddle n) :
    0 ≤ i ∧ i ≤ (n : ℤ) := by
  rw [regMiddle, Finset.mem_Icc] at hi
  omega

theorem regCollision_middle_card_pos {n : ℕ} (hn : 6 ≤ n) :
    0 < (regMiddle n).card := by
  apply Finset.card_pos.mpr
  use ((n : ℤ) + 2) / 3
  rw [regMiddle, Finset.mem_Icc]
  omega

theorem regCollision_posterior_measurable (P : Measure (Config 1)) {u v : Vertex 1}
    (γ : Config 1 → (latticeGraph 1).Walk u v) (i y : ℤ) :
    Measurable (regPosterior P γ i y) :=
  (stronglyMeasurable_condExp.mono (regPast_le i)).measurable

private theorem regCollision_sum_integral_posterior (P : Measure (Config 1))
    [IsProbabilityMeasure P] {u v : Vertex 1} (γ : Config 1 → (latticeGraph 1).Walk u v)
    (hγ : ∀ w, MeasurableSet {ω | γ ω = w}) (i : ℤ) (Y : Finset ℤ) :
    (∑ y ∈ Y, ∫ ω, regPosterior P γ i y ω ∂P) =
      (P {ω | ∃ y ∈ Y, regFirstHit i (γ ω) = some (vtx i y)}).toReal := by
  rw [← integral_finsetSum Y (f := regPosterior P γ i) (fun _ _ => integrable_condExp)]
  exact reg_integral_sum_posterior P γ hγ i Y

/-- Each middle column contributes at least half the total probability when
the event of any first hit outside the window has probability at most one half. -/
theorem regCollision_window_mass (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) {η t : ℝ} {n : ℕ} (hn : 6 ≤ n)
    (γ : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t))
    (hγ : ∀ w, MeasurableSet {ω | γ ω = w})
    (hbad : P {ω | ∃ i ∈ regMiddle n, ∃ y : ℤ, regFirstHit i (γ ω) = some (vtx i y) ∧
      y ∉ regHeights μ η n t i} ≤ ENNReal.ofReal (1 / 2)) :
    1 / 2 ≤ (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
      ∫ ω, regPosterior P γ i y ω ∂P) / (regMiddle n).card := by
  have hcard : 0 < ((regMiddle n).card : ℝ) := by
    exact_mod_cast regCollision_middle_card_pos hn
  apply (le_div_iff₀ hcard).2
  calc
    (1 / 2 : ℝ) * (regMiddle n).card = ∑ _i ∈ regMiddle n, (1 / 2 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
      rw [regCollision_sum_integral_posterior P γ hγ]
      let A : Set (Config 1) :=
        {ω | ∃ y ∈ regHeights μ η n t i, regFirstHit i (γ ω) = some (vtx i y)}
      have hA : MeasurableSet A := by
        have hEq : A = ⋃ y ∈ regHeights μ η n t i,
            {ω | regFirstHit i (γ ω) = some (vtx i y)} := by
          ext ω
          simp [A]
        rw [hEq]
        exact (regHeights μ η n t i).measurableSet_biUnion
          (fun y _ => measurableSet_regFirstHit_eq γ hγ i (some (vtx i y)))
      have hsub : Aᶜ ⊆ {ω | ∃ j ∈ regMiddle n, ∃ y : ℤ,
          regFirstHit j (γ ω) = some (vtx j y) ∧ y ∉ regHeights μ η n t j} := by
        intro ω hω
        obtain ⟨hl, hr⟩ := regCollision_middle_bounds hn hi
        have hr' : i ≤ (regTarget n t).1 := hr
        obtain ⟨y, hy⟩ := regFirstHit_exists (γ ω) (show (0 : Vertex 1).1 ≤ i from hl) hr'
        exact ⟨i, hi, y, hy, fun hmem => hω ⟨y, hmem, hy⟩⟩
      have hcompl := (measure_mono hsub).trans hbad
      have htotal := measure_add_measure_compl (μ := P) hA
      have hreal := congrArg ENNReal.toReal htotal
      rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
        measure_univ, ENNReal.toReal_one] at hreal
      have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hc
      change 1 / 2 ≤ (P A).toReal
      linarith only [hreal, hc]

/-- Every finite partial collision sum is bounded by the mass of its disjoint first hits. -/
theorem regCollision_summable_integral_posterior_sq (P : Measure (Config 1))
    [IsProbabilityMeasure P] {u v : Vertex 1} (γ : Config 1 → (latticeGraph 1).Walk u v)
    (hγ : ∀ w, MeasurableSet {ω | γ ω = w}) (i : ℤ) :
    Summable fun y : ℤ => ∫ ω, regPosterior P γ i y ω ^ 2 ∂P := by
  apply summable_of_sum_le (c := 1) (fun _ => integral_nonneg fun _ => sq_nonneg _)
  intro Y
  calc
    (∑ y ∈ Y, ∫ ω, regPosterior P γ i y ω ^ 2 ∂P) ≤
        ∑ y ∈ Y, ∫ ω, regPosterior P γ i y ω ∂P := Finset.sum_le_sum fun y _ => by
      obtain ⟨hp, hb, hprod⟩ := regPosterior_properties P γ hγ i y
      have hp₂ := (hprod _ hp integrable_condExp).1
      have hp₂' : Integrable (fun ω => regPosterior P γ i y ω ^ 2) P := by
        simpa only [pow_two] using hp₂
      refine integral_mono_ae hp₂' integrable_condExp ?_
      filter_upwards [hb] with ω hω
      rw [pow_two]
      exact mul_le_of_le_one_right hω.1 hω.2
    _ ≤ 1 := by
      rw [regCollision_sum_integral_posterior P γ hγ]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using prob_le_one)

end FPPLattice

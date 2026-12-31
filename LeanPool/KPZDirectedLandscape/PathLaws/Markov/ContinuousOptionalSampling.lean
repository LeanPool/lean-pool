/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Optional sampling for bounded continuous martingales

This supplies the bounded stopping argument used in `prop:KMG`. Upper dyadic
rounding reduces the assertion to countable-range optional sampling.
-/

@[expose] public section

namespace PathLaws

open Filter MeasureTheory Set
open scoped Topology

private theorem exists_upper_dyadic_stops_Icc {A : Type*} [MeasurableSpace A]
    {a b : ℝ} (h : a ≤ b)
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace A))
    (τ : A → Icc a b)
    (hτ : IsStoppingTime ℱ (fun X => (τ X : WithTop (Icc a b)))) :
    ∃ σ : ℕ → A → Icc a b,
      (∀ n, IsStoppingTime ℱ (fun X => (σ n X : WithTop (Icc a b)))) ∧
      (∀ n, (range (σ n)).Countable) ∧
      ∀ X, Tendsto (fun n => σ n X) atTop (𝓝 (τ X)) := by
  let d : ℕ → ℝ := fun n => 2 ^ n
  have hd (n : ℕ) : 0 < d n := pow_pos (by norm_num) n
  let grid : ℕ → ℕ → Icc a b := fun n k =>
    ⟨min b (a + (k : ℝ) / d n),
      le_min h (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg k) (hd n).le)),
      min_le_left _ _⟩
  let σ : ℕ → A → Icc a b := fun n X => grid n ⌈((τ X : ℝ) - a) * d n⌉₊
  -- Below the cap, rounding a threshold down identifies the sublevel event.
  have hstop (n : ℕ) : IsStoppingTime ℱ
      (fun X => (σ n X : WithTop (Icc a b))) := by
    intro t
    by_cases hbt : b ≤ (t : ℝ)
    · have hall : {X | (σ n X : WithTop (Icc a b)) ≤ t} = univ := by
        ext X
        simp only [mem_ofPred_eq, mem_univ, iff_true, WithTop.coe_le_coe]
        exact (σ n X).property.2.trans hbt
      rw [hall]
      exact MeasurableSet.univ
    · have hfloor : (⌊((t : ℝ) - a) * d n⌋₊ : ℝ) / d n ≤ (t : ℝ) - a :=
        (div_le_iff₀ (hd n)).2 (Nat.floor_le (mul_nonneg (sub_nonneg.mpr t.property.1) (hd n).le))
      let r : Icc a b :=
        ⟨a + (⌊((t : ℝ) - a) * d n⌋₊ : ℝ) / d n,
          le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (hd n).le), by
            linarith only [hfloor, t.property.2]⟩
      have hrt : r ≤ t := by
        change a + (⌊((t : ℝ) - a) * d n⌋₊ : ℝ) / d n ≤ (t : ℝ)
        linarith only [hfloor]
      have hevent : {X | (σ n X : WithTop (Icc a b)) ≤ t} =
          {X | (τ X : WithTop (Icc a b)) ≤ r} := by
        ext X
        simp only [mem_ofPred_eq, WithTop.coe_le_coe]
        change min b (a + (⌈((τ X : ℝ) - a) * d n⌉₊ : ℝ) / d n) ≤ (t : ℝ) ↔
          (τ X : ℝ) ≤ a + (⌊((t : ℝ) - a) * d n⌋₊ : ℝ) / d n
        rw [min_le_iff, or_iff_right hbt, ← le_sub_iff_add_le', div_le_iff₀ (hd n),
          ← Nat.le_floor_iff (mul_nonneg (sub_nonneg.mpr t.property.1) (hd n).le),
          Nat.ceil_le, ← le_div_iff₀ (hd n), sub_le_iff_le_add']
      rw [hevent]
      exact ℱ.mono hrt _ (hτ r)
  -- Each rounded stop takes its values in one countable capped grid.
  have hcount (n : ℕ) : (range (σ n)).Countable := by
    refine (countable_range (grid n)).mono ?_
    rintro _ ⟨X, rfl⟩
    exact ⟨⌈((τ X : ℝ) - a) * d n⌉₊, rfl⟩
  -- Ceiling approximation converges as the dyadic scale grows; clipping preserves its limit.
  refine ⟨σ, hstop, hcount, fun X => tendsto_subtype_rng.mpr ?_⟩
  have hround : Tendsto (fun n => (⌈((τ X : ℝ) - a) * d n⌉₊ : ℝ) / d n)
      atTop (𝓝 ((τ X : ℝ) - a)) :=
    (tendsto_nat_ceil_mul_div_atTop (sub_nonneg.mpr (τ X).property.1)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hshift : a + ((τ X : ℝ) - a) = (τ X : ℝ) := by ring
  simpa only [σ, grid, hshift, min_eq_right (τ X).property.2] using
    (tendsto_const_nhds (x := b)).min ((tendsto_const_nhds (x := a)).add hround)

/-- A bounded martingale with continuous trajectories has the same expectation at
the initial time and at any stopping time in its closed time interval. This is
the optional stopping step used in `prop:KMG`. -/
theorem integral_at_bounded_stop {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] {a b : ℝ} (h : a ≤ b)
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace A))
    (M : Icc a b → A → ℝ) (hM : Martingale M ℱ ν)
    (hc : ∀ X, Continuous (fun u => M u X))
    (hb : ∃ C : ℝ, ∀ u X, |M u X| ≤ C)
    (τ : A → Icc a b) (hτ : IsStoppingTime ℱ (fun X => (τ X : WithTop (Icc a b)))) :
    Integrable (M (⟨a, le_rfl, h⟩ : Icc a b)) ν ∧
      Integrable (fun X => M (τ X) X) ν ∧
      (∫ X, M (⟨a, le_rfl, h⟩ : Icc a b) X ∂ν) = ∫ X, M (τ X) X ∂ν := by
  let lo : Icc a b := ⟨a, le_rfl, h⟩
  let hi : Icc a b := ⟨b, h, le_rfl⟩
  let : Nonempty (Icc a b) := ⟨lo⟩
  obtain ⟨σ, hstop, hcount, hlim⟩ := exists_upper_dyadic_stops_Icc h ℱ τ hτ
  -- Countable-range optional sampling identifies every rounded stopped value.
  have hce (n : ℕ) : (fun X => M (σ n X) X) =ᵐ[ν]
      ν[M hi | (hstop n).measurableSpace] := by
    have hcount_top : (range (fun X => (σ n X : WithTop (Icc a b)))).Countable := by
      change (range ((fun u : Icc a b => (u : WithTop (Icc a b))) ∘ σ n)).Countable
      rw [range_comp]
      exact (hcount n).image _
    have hs := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hstop n) (n := hi) (fun X => WithTop.coe_le_coe.mpr (σ n X).property.2) hcount_top
    exact hs
  have hint (n : ℕ) : Integrable (fun X => M (σ n X) X) ν :=
    integrable_condExp.congr (hce n).symm
  have hintegral (n : ℕ) : (∫ X, M (σ n X) X ∂ν) = ∫ X, M lo X ∂ν := by
    calc
      (∫ X, M (σ n X) X ∂ν) = ∫ X, (ν[M hi | (hstop n).measurableSpace]) X ∂ν :=
        integral_congr_ae (hce n)
      _ = ∫ X, M hi X ∂ν := integral_condExp (hstop n).measurableSpace_le
      _ = ∫ X, M lo X ∂ν := by
        simpa only [setIntegral_univ] using
          (hM.setIntegral_eq (i := lo) (j := hi) h MeasurableSet.univ).symm
  -- Continuity gives convergence at each path; the uniform bound gives integrability.
  have hvalue : ∀ᵐ X ∂ν, Tendsto (fun n => M (σ n X) X) atTop (𝓝 (M (τ X) X)) :=
    Eventually.of_forall fun X => (hc X).continuousAt.tendsto.comp (hlim X)
  have hmeas : AEStronglyMeasurable (fun X => M (τ X) X) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hint n).aestronglyMeasurable) hvalue
  obtain ⟨C, hC⟩ := hb
  have hintτ : Integrable (fun X => M (τ X) X) ν :=
    (integrable_const C).mono' hmeas (Eventually.of_forall fun X => by
      simpa only [Real.norm_eq_abs] using hC (τ X) X)
  -- Bounded convergence passes the common rounded expectation to the limit.
  have hconv := tendsto_integral_of_dominated_convergence (fun _ : A => C)
    (fun n => (hint n).aestronglyMeasurable) (integrable_const C)
    (fun n => Eventually.of_forall fun X => by
      simpa only [Real.norm_eq_abs] using hC (σ n X) X) hvalue
  have hconstant : Tendsto (fun n => ∫ X, M (σ n X) X ∂ν) atTop
      (𝓝 (∫ X, M lo X ∂ν)) := by
    simpa only [hintegral] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ X, M lo X ∂ν) atTop _)
  exact ⟨hM.integrable lo, hintτ, tendsto_nhds_unique hconstant hconv⟩

end PathLaws

end

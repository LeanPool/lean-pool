/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11SpatialImproperIntegral
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Exhaust the positive time axis by finite windows. Spatial integrability
and the Hilbert-state limit identify the same continuous derivative. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace C187.PassB

/-- The increasing upper endpoint of the time truncation. -/
def windowUpper (n : ℕ) : ℝ := (n : ℝ)+1

/-- The reciprocal lower endpoint of the time truncation. -/
noncomputable def windowLower (n : ℕ) : ℝ := (windowUpper n)⁻¹

theorem windowUpper_atTop : Tendsto windowUpper atTop atTop :=
  atTop.tendsto_atTop_add_const_right 1 tendsto_natCast_atTop_atTop

theorem windowLower_zero : Tendsto windowLower atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp windowUpper_atTop

theorem windowLower_pos (n : ℕ) : 0 < windowLower n := by
  unfold windowLower windowUpper
  positivity

theorem windowLower_le_upper (n : ℕ) : windowLower n ≤ windowUpper n := by
  have hn : 1 ≤ windowUpper n := by
    unfold windowUpper
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (inv_le_one_of_one_le₀ hn).trans hn

private theorem time_windows_exhaust : (⋃ n : ℕ, Ioc (windowLower n) (windowUpper n)) = Ioi 0 := by
  ext t
  simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨n, hn, _⟩
    exact (windowLower_pos n).trans hn
  · intro ht
    obtain ⟨n, hn, hN⟩ := ((windowLower_zero.eventually (Iio_mem_nhds ht)).and
      (windowUpper_atTop.eventually (eventually_ge_atTop t))).exists
    exact ⟨n, hn, hN⟩

theorem tendsto_time_windows {p : ℝ → ℝ} (hInt : IntegrableOn p (Ioi (0 : ℝ))) :
    Tendsto (fun n => ∫ t in Ioc (windowLower n) (windowUpper n), p t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), p t)) := by
  have hMon : Monotone windowUpper := by intro i j hij; dsimp [windowUpper]; gcongr
  have hAnti : Antitone windowLower := by
    intro i j hij
    exact inv_anti₀ (by unfold windowUpper; positivity) (hMon hij)
  rw [← time_windows_exhaust] at hInt ⊢
  exact tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc)
    (fun _ _ hij => Ioc_subset_Ioc (hAnti hij) (hMon hij)) hInt

theorem time_integral_eq_continuous_lp_limit {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]
    (p : ℝ → X → ℝ) (q : X → ℝ) (U : ℕ → Lp ℝ 2 μ) (u : Lp ℝ 2 μ)
    (hInt : ∀ x, IntegrableOn (fun t => p t x) (Ioi (0 : ℝ)))
    (hc : Continuous (fun x => ∫ t in Ioi (0 : ℝ), p t x))
    (hq : Continuous q) (hqAE : q =ᵐ[μ] (u : X → ℝ))
    (hRep : ∀ n, (fun x => ∫ t in Ioc (windowLower n) (windowUpper n), p t x) =ᵐ[μ]
      (U n : X → ℝ))
    (hL2 : Tendsto U atTop (𝓝 u)) :
    (fun x => ∫ t in Ioi (0 : ℝ), p t x) = q := by
  apply Measure.eq_of_ae_eq (μ := μ) _ hc hq
  obtain ⟨s, hs, hsu⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.2 hRep, hsu, hqAE] with x he hx hqx
  have h := ((tendsto_time_windows (hInt x)).comp hs.tendsto_atTop)
  exact (tendsto_nhds_unique h (hx.congr' (Eventually.of_forall fun n => (he
      (s n)).symm))).trans hqx.symm

end C187.PassB

/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianNaturalFiltration
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Upper dyadic stopping times

The countably valued approximation used in the strong Markov foundation for
`lem:BBest` works in the raw natural filtration.
-/

@[expose] public section

namespace PathLaws

open Filter MeasureTheory Set
open scoped Topology NNReal

private theorem dyadic_ceil_div_le_iff (x t d : ℝ≥0) (hd : 0 < d) :
    (⌈x * d⌉₊ : ℝ≥0) / d ≤ t ↔ x ≤ (⌊t * d⌋₊ : ℝ≥0) / d := by
  rw [div_le_iff₀ hd, ← Nat.le_floor_iff (show 0 ≤ t * d from zero_le), Nat.ceil_le,
    le_div_iff₀ hd]

/-- Every finite stopping time has countably valued stopping times above it that
converge pointwise to it, as used in the strong Markov foundation for `lem:BBest`. -/
theorem exists_upper_dyadic_stops (τ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hτ : IsStoppingTime brownianNaturalFiltration
      (fun w : C(ℝ≥0, ℝ) => (τ w : WithTop ℝ≥0))) :
    ∃ σ : ℕ → C(ℝ≥0, ℝ) → ℝ≥0,
      (∀ n, IsStoppingTime brownianNaturalFiltration
        (fun w : C(ℝ≥0, ℝ) => (σ n w : WithTop ℝ≥0))) ∧
      (∀ n, (range (σ n)).Countable) ∧
      (∀ n w, τ w ≤ σ n w) ∧
      ∀ w, Tendsto (fun n => σ n w) atTop (𝓝 (τ w)) := by
  let σ : ℕ → C(ℝ≥0, ℝ) → ℝ≥0 :=
    fun n w => (⌈τ w * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hd (n : ℕ) : 0 < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) n
  -- Rounding the deterministic threshold down identifies each sublevel event.
  have hstop (n : ℕ) : IsStoppingTime brownianNaturalFiltration
      (fun w : C(ℝ≥0, ℝ) => (σ n w : WithTop ℝ≥0)) := by
    intro t
    let r : ℝ≥0 := (⌊t * (2 : ℝ≥0) ^ n⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n
    have hr : r ≤ t := (div_le_iff₀ (hd n)).2 (Nat.floor_le zero_le)
    have hsublevel :
        {w : C(ℝ≥0, ℝ) | (σ n w : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
          {w : C(ℝ≥0, ℝ) | (τ w : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} := by
      ext w
      simp only [mem_ofPred_eq, WithTop.coe_le_coe]
      exact dyadic_ceil_div_le_iff (τ w) t ((2 : ℝ≥0) ^ n) (hd n)
    rw [hsublevel]
    exact brownianNaturalFiltration.mono hr _ (hτ r)
  -- At each scale all values belong to one countable dyadic grid.
  have hcountable (n : ℕ) : (range (σ n)).Countable := by
    refine (countable_range (fun k : ℕ => (k : ℝ≥0) / (2 : ℝ≥0) ^ n)).mono ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨⌈τ w * (2 : ℝ≥0) ^ n⌉₊, rfl⟩
  -- The ceiling is above the original time and less than one mesh width away.
  have hlower (n : ℕ) (w : C(ℝ≥0, ℝ)) : τ w ≤ σ n w := by
    exact (le_div_iff₀ (hd n)).2 (Nat.le_ceil _)
  have hupper (n : ℕ) (w : C(ℝ≥0, ℝ)) :
      σ n w ≤ τ w + ((2 : ℝ≥0)⁻¹) ^ n := by
    calc
      σ n w ≤ (τ w * (2 : ℝ≥0) ^ n + 1) / (2 : ℝ≥0) ^ n :=
        (div_le_div_iff_of_pos_right (hd n)).2 (Nat.ceil_lt_add_one zero_le).le
      _ = τ w + ((2 : ℝ≥0)⁻¹) ^ n := by
        rw [add_div, mul_div_cancel_right₀ _ (hd n).ne', one_div, inv_pow]
  -- The dyadic mesh tends to zero, so the two bounds squeeze to the stop.
  refine ⟨σ, hstop, hcountable, hlower, fun w => ?_⟩
  have hmesh : Tendsto (fun n : ℕ => ((2 : ℝ≥0)⁻¹) ^ n) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add hmesh)
    (fun n => hlower n w) (fun n => hupper n w)

end PathLaws

end

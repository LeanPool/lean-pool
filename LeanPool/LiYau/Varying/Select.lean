/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Rapid

/-! # Passing from frequency-dependent choices to a uniform decay rate -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
open Subelliptic.Localizer (Near Uniform)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {n : ℕ} {r : ℝ} {z : E × E}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (e : H ≃L[ℝ] E)
local notation "λ₀" => Measure.map e (volume : Measure H)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
open FourierTransform
open Subelliptic.Localizer (pull repeatD directions uniform_fourier repeat_frequency
  Weak near_origin enough_gains choose_scale convolve_norm trade)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℝ H] [InnerProductSpace ℝ H] in
theorem select_bound {S : Type*} (G : S → H → ℂ) {M I : ℝ} (p : 0 < M)
    (b : ∀ s ξ, ‖G s ξ‖ ≤ I)
    (g : ∀ u : ℝ → S, Regularity.Rapid (fun ξ => G (u (M*(1+‖ξ‖))) ξ)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ξ, (1+‖ξ‖)^n * ‖G s ξ‖ ≤ C := by
  classical
  rcases isEmpty_or_nonempty S with a|a
  · exact ⟨0,le_rfl,fun s => isEmptyElim s⟩
  let R (r : ℝ) := {y : ℝ | ∃ s ξ, r = M * (1+‖ξ‖) ∧ y = (1+‖ξ‖)^n * ‖G s ξ‖}
  have d (r : ℝ) : BddAbove (R r) := by
    refine ⟨(r/M)^n * I,?_⟩
    rintro _ ⟨s,ξ,rfl,rfl⟩
    rw [mul_div_cancel_left₀ _ p.ne']
    exact mul_le_mul_of_nonneg_left (b s ξ) (by positivity)
  have f (r : ℝ) : ∃ s, (R r).Nonempty → ∃ ξ, r = M * (1+‖ξ‖) ∧
      sSup (R r) - 1 < (1+‖ξ‖)^n * ‖G s ξ‖ := by
    by_cases h : (R r).Nonempty
    · obtain ⟨y,⟨s,ξ,j,rfl⟩,q⟩ := exists_lt_of_lt_csSup h (sub_one_lt (sSup (R r)))
      exact ⟨s,fun _ => ⟨ξ,j,q⟩⟩
    exact ⟨a.some,fun i => (h i).elim⟩
  choose u v using f
  obtain ⟨C,c,k⟩ := g u n
  refine ⟨C+1,by positivity,fun s ξ => ?_⟩
  let r := M * (1+‖ξ‖)
  have m : (1+‖ξ‖)^n * ‖G s ξ‖ ∈ R r := ⟨s,ξ,rfl,rfl⟩
  obtain ⟨η,j,q⟩ := v r ⟨_,m⟩
  have t := k η
  dsimp only at t
  rw [← j] at t
  linarith [le_csSup (d r) m]

end
end LiYau.Varying

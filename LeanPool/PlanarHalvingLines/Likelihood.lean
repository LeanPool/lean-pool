/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Likelihood.Prob
public import LeanPool.PlanarHalvingLines.Likelihood.Num
public import LeanPool.PlanarHalvingLines.Likelihood.Ratio
public import LeanPool.PlanarHalvingLines.Likelihood.Separation
public import LeanPool.PlanarHalvingLines.Likelihood.Count

/-! # Per-segment estimates for likelihood exceptions -/

@[expose] public section

namespace Halving.Likelihood

open Finset

variable {Ω : Type*} [Fintype Ω]

open Classical in
theorem sep_exceptions_per_segment {ι γ δ : Type*} (I : Finset ι) {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (g : ι → ℕ → Ω → γ) (hnest : ∀ i j, Meas (g i (j + 1)) (g i j))
    (gF : ι → Ω → δ) (N : ι → ℕ) (hF : ∀ i, ∀ j ≤ N i, Meas (gF i) (g i j)) (r₀ : ℕ)
    (cand : ι → Fin (2 ^ r₀) → Ω → Prop) {α ω₀ K : ℝ} (hα : 0 < α) (hω₀ : 0 ≤ ω₀)
    (Pos : ι → Ω → Prop) (hPos : ∀ i, Meas (g i 0) (Pos i))
    (hK : ∀ ω, ((I.filter (fun i => Pos i ω)).card : ℝ) ≤ K) :
    ∑ i ∈ I, mass μ (fun ω => Pos i ω ∧ SepExc μ (g i) (gF i) (N i) (2 ^ r₀) (cand i) α ω₀ ω)
      ≤ (2:ℝ) ^ r₀ * K * (ω₀ / α) * mass μ (fun _ => True) := by
  have hb : (0:ℝ) ≤ (2:ℝ) ^ r₀ * (ω₀ / α) := by positivity
  have := sum_mass_le_count I hμ Pos
    (fun i ω => SepExc μ (g i) (gF i) (N i) (2 ^ r₀) (cand i) α ω₀ ω) hb
    (fun i _ => by
      have h := mass_sepExc_restrict_le hμ (g i) (hnest i) (gF i) (N i) (hF i) (2 ^ r₀)
        (cand i) hα hω₀ (hPos i)
      push_cast at h
      exact h) hK
  calc _ ≤ (2:ℝ) ^ r₀ * (ω₀ / α) * K * mass μ (fun _ => True) := this
    _ = (2:ℝ) ^ r₀ * K * (ω₀ / α) * mass μ (fun _ => True) := by ring

open Classical in
theorem ratio_exceptions_per_segment {ι γ δ κ : Type*} (I : Finset ι) {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (s : ι → Ω → κ) (g : ι → ℕ → Ω → γ)
    (hnest : ∀ p j, Meas (g p (j + 1)) (g p j)) (gF : ι → Ω → δ) (N : ι → ℕ)
    (hF : ∀ p, ∀ j ≤ N p, Meas (gF p) (g p j)) (B : ℕ) (hB : 1 ≤ B)
    (hvals : ∀ p ω, ∃ T : Finset κ, T.card ≤ 2 ^ B ∧
      ∀ x, g p 0 x = g p 0 ω → μ x ≠ 0 → s p x ∈ T)
    (Pos : ι → Ω → Prop) (hPos : ∀ p, Meas (g p 0) (Pos p)) {Cl K : ℝ} (hCl : 0 ≤ Cl)
    (hK0 : 0 ≤ K) (hK : ∀ ω, ((I.filter (fun p => Pos p ω)).card : ℝ) ≤ Cl * K * B) :
    ∑ p ∈ I, mass μ (fun ω => Pos p ω ∧
        RatioExc μ (s p) (g p) (gF p) (N p) (10 * Real.logb 2 B) ω)
      ≤ 27 * Cl * K / (B:ℝ) ^ 7 * mass μ (fun _ => True) := by
  have := sum_mass_le_count I hμ Pos
    (fun p ω => RatioExc μ (s p) (g p) (gF p) (N p) (10 * Real.logb 2 B) ω)
    (ratioBound_nonneg B _)
    (fun p _ => mass_ratioExc_restrict_le hμ (s p) (g p) (hnest p) (gF p) (N p) (hF p) B
      (hvals p) _ (hPos p)) hK
  refine le_trans this ?_
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg hμ _)
  have := ratio_segment_count Cl K hCl hK0 B hB
  linarith

end Halving.Likelihood

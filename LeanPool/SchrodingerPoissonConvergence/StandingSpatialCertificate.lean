/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.SlowLimitReadout
public import LeanPool.SchrodingerPoissonConvergence.StandingTimeBudget

/-! # From weighted stationary profile data to the two native defect budgets -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex LeanDirac C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

/-- Sampling information for both stationary equations and both native
    force remainders. The weighted estimates concern one spatial profile. -/
structure StandingSpatialSamples (delta C freq : ℝ) (A : Profile CubicSite) (V : CubicSite → ℝ)
  where
  /-- Scaled native stencil on the sampled matter profile. -/
  scaledMatter : Profile CubicSite
  /-- Scaled native stencil on the sampled regulator–matter product. -/
  scaledProduct : Profile CubicSite
  /-- Scaled native stencil on the sampled regulator profile. -/
  scaledRegulator : Profile CubicSite
  /-- Sampled continuum Laplacian of the matter comparison profile. -/
  continuumMatter : Profile CubicSite
  /-- Sampled continuum Laplacian of the regulator comparison profile. -/
  continuumRegulator : Profile CubicSite
  matterStencil : ∀ i, stencil infiniteC19 A i = (delta : ℂ) ^ 4 * scaledMatter i
  productStencil : ∀ i, stencil infiniteC19 (fun j => V j * A j) i = (delta : ℂ) ^ 4 *
    scaledProduct i
  regulatorStencil : ∀ i, stencil infiniteC19 (fun j => (V j : ℂ)) i = (delta : ℂ) ^ 4 *
    scaledRegulator i
  schrodinger : ∀ i, 12 * continuumMatter i - 38 * (V i : ℂ) * A i + 38 * (freq : ℂ) * A i = 0
  poisson : ∀ i, 12 * continuumRegulator i - 19 * (normSq (A i) : ℂ) = 0
  matterTaylor : ∀ i, ‖scaledMatter i - 12 * continuumMatter i‖ ≤
    C * delta ^ 4 * Real.sqrt (slowSquaredEnvelope (delta ^ 2) i)
  regulatorTaylor : ∀ i, ‖scaledRegulator i - 12 * continuumRegulator i‖ ≤
    C * delta ^ 4 * Real.sqrt (slowSquaredEnvelope (delta ^ 2) i)
  matterTail : ∀ i, ‖psiTail (delta ^ 4) (V i) (A i) (scaledMatter i) (scaledProduct i)‖ ≤
    C * Real.sqrt (slowSquaredEnvelope (delta ^ 2) i)
  regulatorTail : ∀ i, ‖chiTail (delta ^ 4) (V i) (A i) (scaledMatter i) (scaledProduct i)‖ ≤
    C * Real.sqrt (slowSquaredEnvelope (delta ^ 2) i)

private theorem squared_spatial_defect (delta C W : ℝ) (hd : 0 < delta) (hW : 0 ≤ W)
    (S K : ℂ) (hS : ‖S‖ ≤ C * delta ^ 4 * Real.sqrt W) (hK : ‖K‖ ≤ C * Real.sqrt W) :
    ‖ - (delta : ℂ) ^ 8 * S - (delta : ℂ) ^ 12 * K‖ ^ 2 ≤ (2 * C) ^ 2 * delta ^ 24 * W := by
  have h := norm_sub_le (-(delta : ℂ) ^ 8 * S) ((delta : ℂ) ^ 12 * K)
  simp only [norm_mul, norm_neg, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hd] at h
  have hBound : ‖ - (delta : ℂ) ^ 8 * S - (delta : ℂ) ^ 12 * K‖ ≤ 2 * C * delta ^ 12 * Real.sqrt W
    := by
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hS (by positivity))
      (mul_le_mul_of_nonneg_left hK (by positivity))).trans_eq ?_)
    ring
  calc
    _ ≤ (2 * C * delta ^ 12 * Real.sqrt W) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBound 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hW]; ring

/-- The comparison uses the natural nonvanishing matter scaling. Every
    normalized reference defect has an `O(delta^9)` square-sum bound from
    the weighted stationary data, and `eps = delta²`. -/
theorem standing_defect_certificate (h delta C freq : ℝ) (hh : h ≠ 0) (hd : 0 < delta) (hC : 0 ≤ C)
    (A : Profile CubicSite) (V : CubicSite → ℝ) (s : StandingSpatialSamples delta C freq A V)
    (hroot : 0 ≤ centeredPhaseRateSq h (361 + 38 * delta ^ 4 * freq)) :
    let k := 361 + 38 * delta ^ 4 * freq
    let ref := standingReference (standingRoot h k) (matter (delta ^ 4) A) (regulator (delta ^ 4) V)
    ∀ n, SpatialBound 2 (fun i => matterStepDefect h ref n i / (h : ℂ) ^ 2) (6 * C * delta ^ 9) ∧
      SpatialBound 2 (fun i => regulatorStepDefect h ref n i / (h : ℂ) ^ 2) (6 * C * delta ^ 9) :=
        by
  intro k ref n
  obtain ⟨hw, ht⟩ := standing_root_laws h k hroot
  have hp (i : CubicSite) := (standing_spatial_defect_split (delta ^ 4) freq A V i
    (s.scaledMatter i) (s.scaledProduct i) (s.scaledRegulator i) (s.continuumMatter i)
      (s.continuumRegulator i)
    (by simpa only [ofReal_pow] using s.matterStencil i)
    (by simpa only [ofReal_pow] using s.productStencil i)
    (by simpa only [ofReal_pow] using s.regulatorStencil i) (s.schrodinger i) (s.poisson i))
  have hm (i : CubicSite) : ‖standingMatterResidual k (matter (delta ^ 4) A) (regulator (delta ^
    4) V) i‖ ^ 2 ≤
      (2 * C) ^ 2 * delta ^ 24 * slowSquaredEnvelope (delta ^ 2) i := by
    rw [(hp i).1]
    simp only [ofReal_pow, ← pow_mul]
    exact squared_spatial_defect delta C _ hd (slow_squared_envelope_nonneg _ (sq_nonneg delta) i)
      _ _ (s.matterTaylor i) (s.matterTail i)
  have hc (i : CubicSite) : ‖standingRegulatorResidual (matter (delta ^ 4) A) (regulator (delta ^
    4) V) i‖ ^ 2 ≤
      (2 * C) ^ 2 * delta ^ 24 * slowSquaredEnvelope (delta ^ 2) i := by
    rw [(hp i).2]
    simp only [ofReal_pow, ← pow_mul]
    exact squared_spatial_defect delta C _ hd (slow_squared_envelope_nonneg _ (sq_nonneg delta) i)
      _ _ (s.regulatorTaylor i) (s.regulatorTail i)
  have h := standing_slow_defects h k delta (2 * C) hh hd (by positivity) (standingRoot h k) hw ht
    _ _ hm hc n
  rw [show 3 * (2 * C) * delta ^ 9 = 6 * C * delta ^ 9 by ring] at h
  exact h

end
end C19SchrodingerPoisson

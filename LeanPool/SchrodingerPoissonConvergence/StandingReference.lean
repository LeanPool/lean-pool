/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.Consistency
public import LeanPool.SchrodingerPoissonConvergence.IncomingEnergy

/-! # Stationary Schrödinger–Poisson comparison on the native lattice -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex LeanDirac Stage1Native.SharedAction
noncomputable section

/-- Reference samples with a single temporal root and a time-independent
    regulator. Both fields in the native history are evolved independently
    from the two comparison layers. -/
def standingReference (w : ℂ) (p c : Profile CubicSite) : History :=
  fun n => (phaseScale (w ^ n) p, c)

/-- Exact native history seeded by two standing-reference layers. -/
def standingLive (h : ℝ) (w : ℂ) (p c : Profile CubicSite) : History :=
  polarizedHistory h p c (phaseScale w p) c

/-- The standing preparation sets two layers, then both fields follow the full native update. -/
theorem standing_live_native_history (h : ℝ) (w : ℂ) (p c : Profile CubicSite) (n : ℕ) :
    LeanEinstein.Stage1.InfiniteDynamics.evolve h (infiniteState p c)
        (infiniteState (phaseScale w p) c) n =
      infiniteState (standingLive h w p c n).1 (standingLive h w p c n).2 :=
  infinite_history_eq h p c (phaseScale w p) c n

theorem standing_live_initial_layers (h : ℝ) (w : ℂ) (p c : Profile CubicSite) :
    standingLive h w p c 0 = standingReference w p c 0 ∧
    standingLive h w p c 1 = standingReference w p c 1 := by
  constructor
  · simp only [standingLive, standingReference, polarizedHistory, pow_zero]
    congr 1
    funext i
    simp [phaseScale]
  · simp [standingLive, standingReference, polarizedHistory]

/-- The signed spatial residual after removing the stationary temporal root. -/
def standingMatterResidual (k : ℝ) (p c : Profile CubicSite) (i : CubicSite) : ℂ :=
  -(k : ℂ) * p i - psiForce infiniteC19 p c i

/-- Negative live regulator force on the stationary comparison profiles. -/
def standingRegulatorResidual (p c : Profile CubicSite) (i : CubicSite) : ℂ :=
  -chiForce infiniteC19 p c i

theorem standing_normalized_defects (h k : ℝ) (hh : h ≠ 0) (w : ℂ) (hw : ‖w‖ = 1)
    (htrace : w + star w = 2 - (h : ℂ) ^ 2 * (k : ℂ)) (p c : Profile CubicSite) (n : ℕ) (i :
      CubicSite) :
    matterStepDefect h (standingReference w p c) n i / (h : ℂ) ^ 2 =
        w ^ (n + 1) * standingMatterResidual k p c i ∧
    regulatorStepDefect h (standingReference w p c) n i / (h : ℂ) ^ 2 = standingRegulatorResidual
      p c i := by
  have hwStar : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, ofReal_one]
  have hwStep : w ^ 2 - 2 * w + 1 = -(h : ℂ) ^ 2 * (k : ℂ) * w := by
    linear_combination w * htrace - hwStar
  have hpw : normSq (w ^ (n + 1)) = 1 := by
    rw [normSq_eq_norm_sq, norm_pow, hw, one_pow, one_pow]
  have hhC := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh)
  constructor
  · simp only [matterStepDefect, standingReference, centerDifference]
    rw [psi_phase_covariant _ _ _ _ hpw]
    have hp : phaseScale (w ^ (n + 2)) p i - 2 * phaseScale (w ^ (n + 1)) p i + phaseScale (w ^ n)
      p i =
        w ^ (n + 1) * (-(h : ℂ) ^ 2 * (k : ℂ)) * p i := by
      simp only [phaseScale]
      calc
        _ = w ^ n * (w ^ 2 - 2 * w + 1) * p i := by rw [pow_add w n 2, pow_succ w n]; ring
        _ = _ := by rw [hwStep, pow_succ w n]; ring
    rw [hp, standingMatterResidual]
    apply (div_eq_iff hhC).mpr
    ring
  · simp only [regulatorStepDefect, standingReference, centerDifference]
    rw [chi_phase_invariant _ _ _ _ hpw, standingRegulatorResidual]
    apply (div_eq_iff hhC).mpr
    ring

/-- Both defect budgets hold at every layer once the two spatial residuals
    are square summable. This step places no growth factor on the launch. -/
theorem standing_defect_budget (h k : ℝ) (hh : h ≠ 0) (w : ℂ) (hw : ‖w‖ = 1)
    (htrace : w + star w = 2 - (h : ℂ) ^ 2 * (k : ℂ)) (p c : Profile CubicSite) {Dp Dc : ℝ}
    (hp : SpatialBound 2 (standingMatterResidual k p c) Dp)
    (hc : SpatialBound 2 (standingRegulatorResidual p c) Dc) (n : ℕ) :
    SpatialBound 2 (fun i => matterStepDefect h (standingReference w p c) n i / (h : ℂ) ^ 2) Dp ∧
    SpatialBound 2 (fun i => regulatorStepDefect h (standingReference w p c) n i / (h : ℂ) ^ 2) Dc
      := by
  constructor
  · refine hp.of_site_norm_le (fun i => ?_)
    rw [(standing_normalized_defects h k hh w hw htrace p c n i).1, norm_mul, norm_pow, hw,
      one_pow, one_mul]
  · exact hc.of_site_norm_le (fun i => by rw [(standing_normalized_defects h k hh w hw htrace p c
    n i).2])

/-- The remaining spatial defects after cancellation by the stationary
    Schrödinger and Poisson equations. `K` and `U` are the scaled native
    stencils, while `LA` and `LV` are the comparison Laplacians. -/
theorem standing_spatial_defect_split (e freq : ℝ) (A : Profile CubicSite) (V : CubicSite → ℝ)
    (i : CubicSite) (K P U LA LV : ℂ)
    (hK : stencil infiniteC19 A i = (e : ℂ) * K)
    (hP : stencil infiniteC19 (fun j => V j * A j) i = (e : ℂ) * P)
    (hU : stencil infiniteC19 (fun j => (V j : ℂ)) i = (e : ℂ) * U)
    (hSch : 12 * LA - 38 * (V i : ℂ) * A i + 38 * (freq : ℂ) * A i = 0)
    (hPoi : 12 * LV - 19 * (normSq (A i) : ℂ) = 0) :
    standingMatterResidual (361 + 38 * e * freq) (matter e A) (regulator e V) i =
      -(e : ℂ) ^ 2 * (K - 12 * LA) - (e : ℂ) ^ 3 * psiTail e (V i) (A i) K P ∧
    standingRegulatorResidual (matter e A) (regulator e V) i =
      -(e : ℂ) ^ 2 * (U - 12 * LV) - (e : ℂ) ^ 3 * chiTail e (V i) (A i) K P := by
  constructor
  · rw [standingMatterResidual, psi_force_expansion _ e A V i K P hK hP, matter]
    push_cast
    linear_combination -(e : ℂ) ^ 2 * hSch
  · rw [standingRegulatorResidual, chi_force_expansion _ e A V i K P U hK hP hU]
    linear_combination -(e : ℂ) ^ 2 * hPoi

/-- A fixed, nonzero sampled envelope stays nonzero after demodulation and
    scaling, regardless of timestep or number of reference layers. -/
theorem standing_scaled_matter_norm (eps : ℝ) (he : eps ≠ 0) (w : ℂ) (hw : ‖w‖ = 1)
    (A c : Profile CubicSite) (n : ℕ) (i : CubicSite) :
    ‖(standingReference w (matter (eps ^ 2) A) c n).1 i / (eps : ℂ) ^ 2‖ = ‖A i‖ := by
  simp only [standingReference, phaseScale, matter, norm_div, norm_mul, norm_pow, norm_real,
    Real.norm_eq_abs,
    hw, one_pow, one_mul]
  have hn : 0 < |eps| ^ 2 := sq_pos_of_pos (abs_pos.mpr he)
  apply (div_eq_iff hn.ne').mpr
  ring

/-- Match the continuum Choquard normalization to the two stationary C19
    comparison equations. The input Laplacians are at the unscaled chart
    point. The factors of `d²` in the output Laplacians are the spatial
    chain rule for the dilation `x ↦ d x`. -/
theorem choquard_standing_coefficients (d Q V lapQ lapV : ℝ)
    (hQ : -lapQ + Q = V * Q) (hV : -lapV = Q ^ 2) :
    let s := (6 * Real.sqrt 2 / 19) * d ^ 2
    let freq := -(6 / 19 : ℝ) * d ^ 2
    let A := s * Q
    let Phi := freq * V
    let lapA := s * d ^ 2 * lapQ
    let lapPhi := freq * d ^ 2 * lapV
    12 * lapA - 38 * Phi * A + 38 * freq * A = 0 ∧ 12 * lapPhi - 19 * A ^ 2 = 0 := by
  intro s freq A Phi lapA lapPhi
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  constructor
  · dsimp only [A, Phi, lapA, freq]
    linear_combination (-(12 : ℝ) * s * d ^ 2) * hQ
  · dsimp only [A, lapPhi, freq, s]
    linear_combination ((72 / 19 : ℝ) * d ^ 4) * hV - ((36 / 19 : ℝ) * d ^ 4 * Q ^ 2) * hs

end
end C19SchrodingerPoisson

/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StepSpatial

/-! # Time centering on the exact live link -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex LeanDirac Stage1Native.SharedAction
noncomputable section

/-- The native update bounds both aligned midpoint offsets in ℓ². The
    χ stencil is controlled by χ bond energy, including a long-range
    tail. The error inputs retain all live nonlinear terms and defects. -/
theorem live_midpoint_l2_from_bonds (h : ℝ) (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (p0 c0 p1 c1 : Profile CubicSite) (ref : History) (n : ℕ) {J Kp Kc Fp Fc : ℝ} :
    let live := polarizedHistory h p0 c0 p1 c1
    let P := fun j i => (live j).1 i - (ref j).1 i
    let C := fun j i => (live j).2 i - (ref j).2 i
    SpatialBound 2 (fun i => P (n + 1) i - z * P n i) J →
    BondBound 2 (P (n + 1)) Kp → BondBound 2 (C (n + 1)) Kc →
    SpatialBound 2 (matterErrorInput h live ref n) Fp →
    SpatialBound 2 (regulatorErrorInput h live ref n) Fc →
    SpatialBound 2 (fun i => centeredAlignedMean z P n i - P (n + 1) i)
      ((‖star z - z‖ * J + h ^ 2 * (48 * Kp) + Fp) / 2) ∧
    SpatialBound 2 (fun i => centeredAlignedMean 1 C n i - C (n + 1) i)
      ((h ^ 2 * (48 * Kc) + Fc) / 2) := by
  intro live P C hJ hKp hKc hp hc
  let Dp i := (h : ℂ) ^ 2 * stencil infiniteC19 (P (n + 1)) i
  let Dc i := (h : ℂ) ^ 2 * stencil infiniteC19 (C (n + 1)) i
  let B i := (star z - z) * (P (n + 1) i - z * P n i)
  have hd₁ : SpatialBound 2 Dp (h ^ 2 * (48 * Kp)) := by
    simpa only [ofReal_pow] using (stencil_bound_of_bonds hKp).scale_real (sq_nonneg h)
  have hd₂ : SpatialBound 2 Dc (h ^ 2 * (48 * Kc)) := by
    simpa only [ofReal_pow] using (stencil_bound_of_bonds hKc).scale_real (sq_nonneg h)
  have hb : SpatialBound 2 B (‖star z - z‖ * J) := hJ.mul_const _
  have h1 := ((hb.add_sq hd₁).add_sq hp).div_real (show 0 < (2 : ℝ) by norm_num)
  have h2 := (hd₂.add_sq hc).div_real (show 0 < (2 : ℝ) by norm_num)
  have hup : (fun i => centeredAlignedMean z P n i - P (n + 1) i) =
      (fun i => star z * (((B + Dp) + matterErrorInput h live ref n) i / (2 : ℂ))) := by
    funext i
    have h := (live_midpoint_error h z mu carrier p0 c0 p1 c1 ref n i).1
    -- Match the two forms of the phase-aligned mean before using the step.
    change (star z * P (n + 2) i + z * P n i) / 2 - P (n + 1) i = _
    rw [h]
    simp only [B, Dp, Pi.add_apply]
    ring
  have huc : (fun i => centeredAlignedMean 1 C n i - C (n + 1) i) =
      (fun i => (Dc + regulatorErrorInput h live ref n) i / (2 : ℂ)) := by
    funext i
    have h' := (live_midpoint_error h z mu carrier p0 c0 p1 c1 ref n i).2
    simpa only [centeredAlignedMean, star_one, one_mul, Dc, Pi.add_apply] using h'
  rw [hup, huc]
  exact ⟨by simpa only [norm_star, carrier.unit, one_mul, ofReal_ofNat] using h1.mul_const (star z),
    by simpa only [ofReal_ofNat] using h2⟩

/-- Passing from the phase-aligned time variation to the work direction
    costs one more power of h on the same two increments. -/
theorem work_alignment_l2 (h : ℝ) (hh : 0 ≤ h) (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (P : ℕ → Profile CubicSite) (n : ℕ) {J : ℝ}
    (hb : SpatialBound 2 (fun i => P (n + 1) i - z * P n i) J)
    (hf : SpatialBound 2 (fun i => P (n + 2) i - z * P (n + 1) i) J) :
    SpatialBound 2
      (fun i => rotatingTest z (P n) (P (n + 1)) (P (n + 2)) i - 2 * centeredAlignedIncrement z P
        n i)
      (38 * h * J) := by
  let f i := P (n + 2) i - z * P (n + 1) i
  let b i := P (n + 1) i - z * P n i
  have hz : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, carrier.unit,
      one_pow,
      Complex.ofReal_one]
  have he (i : CubicSite) :
      star z * P (n + 2) i - P (n + 1) i = star z * f i := by
    dsimp only [f]
    linear_combination P (n + 1) i * hz
  have hl (i : CubicSite) : z * P n i - P (n + 1) i = -b i := by dsimp only [b]; ring
  have hn (w : ℂ) : ‖((19 * h : ℝ) : ℂ) * w‖ = 19 * h * ‖w‖ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 19 * h)]
  have hc : 19 * h * J + 19 * h * J = 38 * h * J := by ring
  rw [← hc]
  refine SpatialBound.sq_of_norm_add (hf.scale_real (by positivity : 0 ≤ 19 * h))
    (hb.scale_real (by positivity : 0 ≤ 19 * h)) (fun i => ?_)
  have h₁ := rotating_test_centered_alignment h hh z mu carrier (P n i) (P (n + 1) i) (P (n + 2) i)
  dsimp only at h₁
  have hnorm₁ : ‖star z * P (n + 2) i - P (n + 1) i‖ = ‖f i‖ := by
    rw [he, norm_mul, norm_star, carrier.unit, one_mul]
  have hnorm₂ : ‖z * P n i - P (n + 1) i‖ = ‖b i‖ := by rw [hl, norm_neg]
  rw [hnorm₁, hnorm₂] at h₁
  have hform : 2 * centeredAlignedIncrement z P n i =
      (star z * P (n + 2) i - P (n + 1) i) - (z * P n i - P (n + 1) i) := by
    unfold centeredAlignedIncrement
    ring
  rw [hform, hn, hn, ← mul_add]
  exact h₁

/-- The next two adjusted velocity norms can be bounded from the
    incoming link and the exact source at the middle layer. -/
theorem live_forward_increment_l2 (h : ℝ) (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (p0 c0 p1 c1 : Profile CubicSite) (ref : History) (n : ℕ)
    {Jp Jc Kp Kc Fp Fc : ℝ} :
    let live := polarizedHistory h p0 c0 p1 c1
    let P := fun j i => (live j).1 i - (ref j).1 i
    let C := fun j i => (live j).2 i - (ref j).2 i
    SpatialBound 2 (fun i => P (n + 1) i - z * P n i) Jp →
    SpatialBound 2 (fun i => C (n + 1) i - C n i) Jc →
    BondBound 2 (P (n + 1)) Kp → BondBound 2 (C (n + 1)) Kc →
    SpatialBound 2 (matterErrorInput h live ref n) Fp →
    SpatialBound 2 (regulatorErrorInput h live ref n) Fc →
    SpatialBound 2 (fun i => P (n + 2) i - z * P (n + 1) i) (Jp + h ^ 2 * (48 * Kp) + Fp) ∧
    SpatialBound 2 (fun i => C (n + 2) i - C (n + 1) i) (Jc + h ^ 2 * (48 * Kc) + Fc) := by
  intro live P C hJp hJc hKp hKc hp hc
  let Dp i := (h : ℂ) ^ 2 * stencil infiniteC19 (P (n + 1)) i
  let Dc i := (h : ℂ) ^ 2 * stencil infiniteC19 (C (n + 1)) i
  let Bp i := star z * (P (n + 1) i - z * P n i)
  let Bc i := C (n + 1) i - C n i
  have hz : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, carrier.unit,
      one_pow,
      Complex.ofReal_one]
  have hd₁ : SpatialBound 2 Dp (h ^ 2 * (48 * Kp)) := by
    simpa only [ofReal_pow] using (stencil_bound_of_bonds hKp).scale_real (sq_nonneg h)
  have hd₂ : SpatialBound 2 Dc (h ^ 2 * (48 * Kc)) := by
    simpa only [ofReal_pow] using (stencil_bound_of_bonds hKc).scale_real (sq_nonneg h)
  have hb : SpatialBound 2 Bp Jp := by
    simpa only [Bp, norm_star, carrier.unit, one_mul] using hJp.mul_const (star z)
  refine ⟨((hb.add_sq hd₁).add_sq hp).of_site_norm_le (fun i => ?_),
    ((hJc.add_sq hd₂).add_sq hc).of_site_norm_le (fun i => ?_)⟩
  · have hn := (live_error_updates h p0 c0 p1 c1 ref n i).1
    change P (n + 2) i = 2 * P (n + 1) i - P n i + (h : ℂ) ^ 2 * matterFree (P (n + 1)) i +
      matterErrorInput h live ref n i at hn
    have hrow : P (n + 2) i - z * P (n + 1) i = Bp i + Dp i + matterErrorInput h live ref n i := by
      dsimp only [Bp, Dp, matterFree] at hn ⊢
      linear_combination hn - P (n + 1) i * carrier.trace + P n i * hz
    rw [hrow]
    exact le_rfl
  · have hn := (live_error_updates h p0 c0 p1 c1 ref n i).2
    change C (n + 2) i = 2 * C (n + 1) i - C n i + (h : ℂ) ^ 2 * stencil infiniteC19 (C (n + 1)) i +
      regulatorErrorInput h live ref n i at hn
    have hrow : C (n + 2) i - C (n + 1) i = Bc i + Dc i + regulatorErrorInput h live ref n i := by
      dsimp only [Bc, Dc]
      linear_combination hn
    rw [hrow]
    exact le_rfl

end
end C19SchrodingerPoisson

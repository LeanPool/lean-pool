/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ConfluentSeamProfile
public import LeanPool.C187.C187GaussianRectangleDifference
public import LeanPool.C187.C187PlanarGaussianDifference
public import LeanPool.C187.C187PairDisplacementFubini
public import LeanPool.C187.C187MehlerRectangleFubini

/-! # Confluent response rectangle -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace C187.PassB

open Mehler ResponseTimeWeight

noncomputable section

/-- The oscillator amplitude at the confluent longitudinal seam. -/
def confluentSeamAmplitude (n : ℕ) (ω ξ : ℝ) : ℝ :=
  oscillatorSlaterConstant ω (n+1) * Real.exp (-ω*ξ^2/2)

theorem confluentSeamAmplitude_pos (n : ℕ) {ω : ℝ} (hω : 0 < ω) (ξ : ℝ) :
    0 < confluentSeamAmplitude n ω ξ := by
  unfold confluentSeamAmplitude oscillatorSlaterConstant
  positivity

private theorem drift_weight_identity (ωx ωy t : ℝ) (n m : ℕ) :
    (scale ωx t / drift ωx t)^n * (scale ωx t / drift ωx t)^m * (drift ωy t)^2 =
      weight ωx (2*ωy - (n+m : ℕ)*ωx) (n+m) t := by
  unfold weight drift
  rw [← pow_add, div_pow, ← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul, div_eq_mul_inv, ← Real.exp_neg]
  calc
    _ = (Real.exp (-((n+m : ℕ) * (-ωx*t))) * Real.exp ((2:ℕ) * (-ωy*t))) *
      scale ωx t ^ (n+m) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      push_cast
      ring

/-- The fixed-time physical confluent contraction is the exact rough response
rectangle at that time, up to its nonzero printed amplitude and orientation sign. -/
theorem confluentSeam_fixedTime_rectangle {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (ht : 0 < t) (n m : ℕ) {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (ξ ζ a b d : ℝ) (hd : 0 ≤ d) :
    let F := confluentSeamProfile n ωx ωy t ξ (a-d/2) (a+d/2)
    let G := confluentSeamProfile m ωx ωy t ζ (b-d/2) (b+d/2)
    let δ := 2*ωy - (n+m : ℕ)*ωx
    let Q := (-1 : ℝ)^(n+1) * confluentSeamAmplitude n ωx ξ * confluentSeamAmplitude m ωx ζ
    Integrable (fun r : KatoPlane × KatoPlane => w (r.1-r.2) * (F r.1 * G r.2)) →
    (∫ r : KatoPlane × KatoPlane, w (r.1-r.2) * (F r.1 * G r.2)) =
      Q * ∫ u in centeredInterval d, ∫ v in centeredInterval d,
        roughMehlerTimeIntegrand ωx ωy δ (n+m) w t (ξ-ζ, a-b+u-v) := by
  intro F G δ Q hInt
  rw [integral_pair_displacement w F G hInt]
  let sx := scale ωx t
  let sy := scale ωy t
  let rx := drift ωx t
  let ry := drift ωy t
  let P₁ := confluentSeamAmplitude n ωx ξ * (sx/rx)^n
  let P₂ := confluentSeamAmplitude m ωx ζ * (sx/rx)^m
  let J (p : KatoPlane) := ∫ u in centeredInterval d, ∫ v in centeredInterval d,
    signedMehlerJetPositive ωx ωy (n+m) t (ξ-ζ,a-b+u-v) p
  have hsx := Mehler.scale_pos hx ht
  have hsy := Mehler.scale_pos hy ht
  have hconst : P₁ * P₂ * ((-1 : ℝ)^n * (-ry^2)) = Q * weight ωx δ (n+m) t := by
    dsimp only [P₁, P₂, Q, sx, rx, ry]
    rw [← drift_weight_identity ωx ωy t n m, pow_succ]
    ring
  have hinner (p : KatoPlane) :
      (∫ y : KatoPlane, F (p+y) * G y) = Q * (weight ωx δ (n+m) t * J p) := by
    let D₁ (x : ℝ) := iteratedDeriv n (Mehler.density (sx/2)) x
    let D₂ (x : ℝ) := iteratedDeriv m (Mehler.density (sx/2)) x
    let g := Mehler.density (sy/2)
    let f (y : KatoPlane) :=
      (D₁ (p.1+y.1-rx*ξ) * (g (p.2+y.2-ry*(a+d/2)) - g (p.2+y.2-ry*(a-d/2)))) *
      (D₂ (y.1-rx*ζ) * (g (y.2-ry*(b+d/2)) - g (y.2-ry*(b-d/2))))
    have hpoint (y : KatoPlane) : F (p+y) * G y = (P₁ * P₂) * f y := by
      simp only [F, G, confluentSeamProfile, singleMehlerDensity_eq_density hsx,
        singleMehlerDensity_eq_density hsy, Prod.fst_add, Prod.snd_add]
      unfold P₁ P₂ f D₁ D₂ g confluentSeamAmplitude
      ring
    simp_rw [hpoint, integral_const_mul]
    have hconv := integral_planarGaussianDifference n m hsx hsy (rx*ξ) (rx*ζ)
      (ry*(a-d/2)) (ry*(a+d/2)) (ry*(b-d/2)) (ry*(b+d/2)) p
    change (∫ y, f y) = _ at hconv
    rw [hconv]
    let sh := ry*(a-b)-p.2
    let X := iteratedDeriv (n+m) (Mehler.density sx) (rx*(ξ-ζ)-p.1)
    have hRect := gaussian_transverse_rectangle_difference sy ry sh
      (-d/2) (d/2) (-d/2) (d/2) (by linarith) (by linarith)
    have harg₁ (u v : ℝ) : ry*(a+u)-ry*(b+v)-p.2 = sh+ry*(u-v) := by unfold sh; ring
    simp only [show a-d/2 = a+(-d/2) by ring, show b-d/2 = b+(-d/2) by ring,
      harg₁, show rx*ξ-rx*ζ-p.1 = rx*(ξ-ζ)-p.1 by ring]
    rw [hRect]
    change (P₁*P₂) * (((-1 : ℝ)^n * X) *
      (-ry^2 * ∫ u in centeredInterval d, ∫ v in centeredInterval d,
        iteratedDeriv 2 (Mehler.density sy) (sh+ry*(u-v)))) = _
    rw [show (P₁*P₂) * (((-1 : ℝ)^n * X) *
        (-ry^2 * ∫ u in centeredInterval d, ∫ v in centeredInterval d,
          iteratedDeriv 2 (Mehler.density sy) (sh+ry*(u-v)))) =
      (P₁ * P₂ * ((-1 : ℝ)^n * (-ry^2))) *
        (X * ∫ u in centeredInterval d, ∫ v in centeredInterval d,
          iteratedDeriv 2 (Mehler.density sy) (sh+ry*(u-v))) by ring, hconst]
    rw [mul_assoc]
    congr 2
    unfold J
    simp_rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun u => integral_congr_ae (ae_of_all _ fun v => by
      simp only [signedMehlerJetPositive, ite_eq_left ht, signedMehlerJet,
        mehlerMixedGaussianDerivative, mehlerCenter, Prod.fst_sub, Prod.snd_sub]
      unfold X sh
      rw [show ry*(a-b)-p.2+ry*(u-v) = ry*(a-b+u-v)-p.2 by ring])
  simp_rw [hinner]
  have hfactor : (∫ p, w p * (Q * (weight ωx δ (n+m) t * J p))) =
      Q * (weight ωx δ (n+m) t * ∫ p, w p * J p) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; ring)
  rw [hfactor]
  unfold J
  rw [integral_spatial_rectangle_jet hx hy ht (n+m) hw hKato (ξ-ζ) (a-b) d]
  unfold roughMehlerTimeIntegrand
  simp_rw [integral_const_mul]

end

end C187.PassB

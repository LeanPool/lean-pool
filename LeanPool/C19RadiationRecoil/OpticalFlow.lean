/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanRadiationPressureDerivation. -/
module

public import LeanPool.C19RadiationRecoil.OpticalError

/-! # Optical storage and bond flow with the native coupling retained -/

@[expose] public section
namespace RadiationPressure.Wide

open LeanDirac C19Core.CoarseGraining Complex
open scoped BigOperators
noncomputable section

variable {S : Type}

/-- Real pairing of complex quadratures in the optical energy law. -/
def quadraturePair (u v : ℂ) : ℝ := (star u * v).re

private theorem pair_left_add (a b c : ℂ) :
    quadraturePair (a + b) c = quadraturePair a c + quadraturePair b c := by
  simp [quadraturePair, add_mul, Complex.add_re]

private theorem pair_right_sub (a b c : ℂ) :
    quadraturePair a (b - c) = quadraturePair a b - quadraturePair a c := by
  simp [quadraturePair, mul_sub, Complex.sub_re]

private theorem pair_right_add (a b c : ℂ) :
    quadraturePair a (b + c) = quadraturePair a b + quadraturePair a c := by
  simp [quadraturePair, mul_add, Complex.add_re]

private theorem pair_left_scale (r : ℝ) (a b : ℂ) :
    quadraturePair ((r : ℂ) * a) b = r * quadraturePair a b := by
  simp [quadraturePair, mul_assoc, Complex.mul_re]

/-- Kinetic change from two adjacent centered differences. -/
theorem kinetic_pair (p q r : ℂ) :
    Complex.normSq (r - q) - Complex.normSq (q - p) =
      quadraturePair (r - 2 * q + p) (r - p) := by
  simp [quadraturePair, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  ring

/-- Optical component storage, using adjacent layers for the spring term. -/
def opticalStorage (a tau : ℝ) (p q : S → ℂ) (left i right : S) : ℝ :=
  Complex.normSq (q i - p i) / (2 * tau) +
    a / 4 * (quadraturePair (p right - p i) (q right - q i) +
             quadraturePair (p left - p i) (q left - q i))

/-- Signed outward transfer per update through one longitudinal spring bond. -/
def opticalFlow (a : ℝ) (p q r : S → ℂ) (i j : S) : ℝ :=
  -(a / 4) * quadraturePair (q j - q i) ((r i - p i) + (r j - p j))

theorem optical_flow_flip (a : ℝ) (p q r : S → ℂ) (i j : S) :
    opticalFlow a p q r i j = -opticalFlow a p q r j i := by
  simp [opticalFlow, quadraturePair, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  ring

private theorem abs_pair (a b : ℂ) : |quadraturePair a b| ≤ ‖a‖ * ‖b‖ := by
  simpa [quadraturePair, norm_mul] using Complex.abs_re_le_norm (star a * b)

/-- The measured incoming part of one bond is quadratic in a uniform bound
on its two endpoints over three consecutive layers. -/
theorem optical_flow_envelope (p q r : S → ℂ) (i j : S) (ε : ℝ) (ε0 : 0 ≤ ε)
    (pi : ‖p i‖ ≤ ε) (pj : ‖p j‖ ≤ ε) (qi : ‖q i‖ ≤ ε) (qj : ‖q j‖ ≤ ε)
    (ri : ‖r i‖ ≤ ε) (rj : ‖r j‖ ≤ ε) :
    max 0 (-opticalFlow 12 p q r i j) ≤ 24 * ε ^ 2 := by
  have first : ‖q j - q i‖ ≤ 2 * ε :=
    (norm_sub_le _ _).trans (by linarith)
  have center : ‖r i - p i‖ ≤ 2 * ε :=
    (norm_sub_le _ _).trans (by linarith)
  have far : ‖r j - p j‖ ≤ 2 * ε :=
    (norm_sub_le _ _).trans (by linarith)
  have tail : ‖(r i - p i) + (r j - p j)‖ ≤ 4 * ε :=
    (norm_add_le _ _).trans (by linarith)
  have product := mul_le_mul first tail (norm_nonneg _) (by positivity : 0 ≤ 2 * ε)
  have e := (abs_pair (q j - q i) ((r i - p i) + (r j - p j))).trans product
  apply max_le (by positivity)
  unfold opticalFlow
  have signed := le_abs_self (quadraturePair (q j - q i) ((r i - p i) + (r j - p j)))
  linarith

private theorem spring_pair (p q r : S → ℂ) (i j : S) :
    quadraturePair (q j - q i) (r j - r i) -
      quadraturePair (p j - p i) (q j - q i) =
      quadraturePair (q j - q i) ((r j - p j) - (r i - p i)) := by
  simp [quadraturePair, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  ring

theorem optical_balance (a tau : ℝ) (tau_ne : tau ≠ 0) (p q r : S → ℂ)
    (left i right : S) (source : ℂ)
    (update : r i - 2 * q i + p i =
      (tau : ℂ) * ((a : ℂ) * ((q right - q i) + (q left - q i)) + source)) :
    opticalStorage a tau q r left i right - opticalStorage a tau p q left i right +
      opticalFlow a p q r i left + opticalFlow a p q r i right =
      quadraturePair source (r i - p i) / 2 := by
  have kinetic := kinetic_pair (p i) (q i) (r i)
  rw [update, pair_left_scale, pair_left_add, pair_left_scale, pair_left_add] at kinetic
  have leftChange := spring_pair p q r i left
  have rightChange := spring_pair p q r i right
  unfold opticalStorage opticalFlow
  simp only [pair_right_add, pair_right_sub] at kinetic leftChange rightChange ⊢
  field_simp
  linear_combination 4 * kinetic + 2 * a * tau * leftChange + 2 * a * tau * rightChange

variable {N : ℕ} [NeZero N]

/-- Onsite and reciprocal area contribution to a regulator quadrature.
Only the direct native spring is moved to the optical-flow side. -/
def opticalSource (q : State (ZMod N)) (z : ZMod N) (j : Fin 3) : ℂ :=
  let s := atSite q z
  let d := (12 : ℝ) • (channels (atSite q (z + 1)) - channels s) +
    (12 : ℝ) • (channels (atSite q (z - 1)) - channels s)
  (localForce s).2 j - c3ScaleReal (1 / (19 : ℝ)^2) (wedgeAdjoint s.1 d.1) j

theorem native_optical_recurrence (p q : State (ZMod N)) (z : ZMod N) (j : Fin 3) :
    (step dt p q).chi z j - 2 * q.chi z j + p.chi z j =
      (tau : ℂ) * (12 * ((q.chi (z + 1) j - q.chi z j) +
        (q.chi (z - 1) j - q.chi z j)) + opticalSource q z j) := by
  have v := congrArg (fun t : SiteVector => t.2 j) (step_apply dt p q z)
  change (step dt p q).chi z j = _ at v
  rw [v]
  simp [siteStep, siteForce, opticalSource, transportResponse, channels, atSite, dt_sq,
    Complex.real_smul, Pi.smul_apply]
  ring

/-- Native optical storage changes by boundary optical flow and measured
onsite and reciprocal work. This applies to each transverse component. -/
theorem native_optical_balance (p q : State (ZMod N)) (z : ZMod N) (j : Fin 3) :
    let a := fun i => p.chi i j
    let b := fun i => q.chi i j
    let c := fun i => (step dt p q).chi i j
    opticalStorage 12 tau b c (z - 1) z (z + 1) -
        opticalStorage 12 tau a b (z - 1) z (z + 1) +
      opticalFlow 12 a b c z (z - 1) + opticalFlow 12 a b c z (z + 1) =
      quadraturePair (opticalSource q z j) (c z - a z) / 2 :=
  optical_balance 12 tau (by norm_num) _ _ _ _ _ _ _ (native_optical_recurrence p q z j)

end
end RadiationPressure.Wide

/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PassBMehlerPairing
public import LeanPool.C187.C187PassBMehlerForward
public import LeanPool.C187.C187PassBMehlerDomination

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The exact anisotropic displacement generator on compact tests. -/

@[expose] public section

namespace C187.PassB.Mehler

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

/-- Partial derivative along the first physical displacement coordinate. -/
def testDx (φ : KatoPlane → ℝ) (p : KatoPlane) : ℝ :=
  deriv (fun x => φ (x, p.2)) p.1

/-- Partial derivative along the second physical displacement coordinate. -/
def testDy (φ : KatoPlane → ℝ) (p : KatoPlane) : ℝ :=
  deriv (fun y => φ (p.1, y)) p.2

private def generatorX (freq : ℝ) (φ : KatoPlane → ℝ) (p : KatoPlane) : ℝ :=
  testDx (testDx φ) p - freq * p.1 * testDx φ p

private def generatorY (freq : ℝ) (φ : KatoPlane → ℝ) (p : KatoPlane) : ℝ :=
  testDy (testDy φ) p - freq * p.2 * testDy φ p

/-- Eq. (22) acting on compact two-dimensional tests in product notation. -/
def compactTestGenerator (ωx ωy : ℝ) (φ : KatoPlane → ℝ) (p : KatoPlane) : ℝ :=
  (testDx (testDx φ) p - ωx * p.1 * testDx φ p) +
    (testDy (testDy φ) p - ωy * p.2 * testDy φ p)

theorem compactTestGenerator_eq_generator (ωx ωy : ℝ) (φ : KatoPlane → ℝ) (p : KatoPlane) :
    compactTestGenerator ωx ωy φ p = generator ωx ωy (fun x y => φ (x, y)) p.1 p.2 := by
  unfold compactTestGenerator generator testDx testDy
  ring

private theorem testDx_eq_fderiv {φ : KatoPlane → ℝ} (hφ : Differentiable ℝ φ) :
    testDx φ = fun p => fderiv ℝ φ p (1, 0) := by
  funext p
  have hp : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (((hφ p).hasFDerivAt).comp_hasDerivAt p.1 hp).deriv

private theorem testDy_eq_fderiv {φ : KatoPlane → ℝ} (hφ : Differentiable ℝ φ) :
    testDy φ = fun p => fderiv ℝ φ p (0, 1) := by
  funext p
  have hp : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact (((hφ p).hasFDerivAt).comp_hasDerivAt p.2 hp).deriv

private theorem contDiff_testDx {φ : KatoPlane → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (testDx φ) := by
  rw [testDx_eq_fderiv (hφ.differentiable (by simp))]
  exact (hφ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem contDiff_testDy {φ : KatoPlane → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (testDy φ) := by
  rw [testDy_eq_fderiv (hφ.differentiable (by simp))]
  exact (hφ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem compact_testDx {φ : KatoPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : HasCompactSupport (testDx φ) := by
  rw [testDx_eq_fderiv (hφ.differentiable (by simp))]
  exact hc.fderiv_apply ℝ (1, 0)

private theorem compact_testDy {φ : KatoPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : HasCompactSupport (testDy φ) := by
  rw [testDy_eq_fderiv (hφ.differentiable (by simp))]
  exact hc.fderiv_apply ℝ (0, 1)

private theorem contDiff_generatorX {φ : KatoPlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (freq : ℝ) :
    ContDiff ℝ ∞ (generatorX freq φ) := by
  exact (contDiff_testDx (contDiff_testDx hφ)).sub
    ((contDiff_const.mul contDiff_fst).mul (contDiff_testDx hφ))

private theorem contDiff_generatorY {φ : KatoPlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (freq : ℝ) :
    ContDiff ℝ ∞ (generatorY freq φ) := by
  exact (contDiff_testDy (contDiff_testDy hφ)).sub
    ((contDiff_const.mul contDiff_snd).mul (contDiff_testDy hφ))

private theorem compact_generatorX {φ : KatoPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (freq : ℝ) : HasCompactSupport (generatorX freq φ) :=
  (compact_testDx (contDiff_testDx hφ) (compact_testDx hφ hc)).sub (compact_testDx hφ hc).mul_left

private theorem compact_generatorY {φ : KatoPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (freq : ℝ) : HasCompactSupport (generatorY freq φ) :=
  (compact_testDy (contDiff_testDy hφ) (compact_testDy hφ hc)).sub (compact_testDy hφ hc).mul_left

theorem contDiff_compactTestGenerator (ωx ωy : ℝ) {φ : KatoPlane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (compactTestGenerator ωx ωy φ) :=
  (contDiff_generatorX hφ ωx).add (contDiff_generatorY hφ ωy)

theorem compact_compactTestGenerator (ωx ωy : ℝ) {φ : KatoPlane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    HasCompactSupport (compactTestGenerator ωx ωy φ) := by
  have he : compactTestGenerator ωx ωy φ = generatorX ωx φ + generatorY ωy φ := by
    funext p
    simp only [Pi.add_apply, compactTestGenerator, generatorX, generatorY]
  rw [he]
  exact (compact_generatorX hφ hc ωx).add (compact_generatorY hφ hc ωy)

private theorem continuous_axis {freq t a : ℝ} : Continuous (axis freq t a) := by
  unfold axis density
  fun_prop

private def axisTime (freq t a : ℝ) (b : ℝ) : ℝ :=
  deriv (fun τ => axis freq τ a b) t

private theorem continuous_axisTime {freq t : ℝ} (hω : 0 < freq) (ht : 0 < t) (a : ℝ) :
    Continuous (axisTime freq t a) := by
  have he : axisTime freq t a = fun b =>
      curvature (scale freq t) (drift freq t * a - b) * drift freq t ^ 2 * axis freq t a b
        - freq * a * (slope (scale freq t) (drift freq t * a - b) * drift freq t * axis freq t
            a b) := by
    funext b
    unfold axisTime
    rw [(axis_backward hω ht a b).deriv, (axis_space_second_hasDerivAt hω ht a b).deriv,
      (axis_space_hasDerivAt hω ht a b).deriv]
  rw [he]
  unfold curvature slope axis density
  fun_prop

private theorem compact_slice_x {φ : KatoPlane → ℝ} (hc : HasCompactSupport φ) (y : ℝ) :
    HasCompactSupport (fun x => φ (x, y)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
  intro x hx
  exact ⟨(x, y), subset_tsupport _ hx, rfl⟩

private theorem integral_axis_x_compact_test {freq t : ℝ} (hω : 0 < freq) (ht : 0 < t)
    (a : ℝ) {k : ℝ → ℝ} (hk : Continuous k) {φ : KatoPlane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ p : KatoPlane, (axisTime freq t a p.1 * k p.2) * φ p) =
      ∫ p : KatoPlane, (axis freq t a p.1 * k p.2) * generatorX freq φ p := by
  let F : KatoPlane → ℝ := fun p => (axisTime freq t a p.1 * k p.2) * φ p
  let G : KatoPlane → ℝ := fun p => (axis freq t a p.1 * k p.2) * generatorX freq φ p
  have hF : Integrable F := by
    exact ((((continuous_axisTime hω ht a).comp continuous_fst).mul (hk.comp continuous_snd)).mul
      hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hG : Integrable G := by
    exact (((continuous_axis.comp continuous_fst).mul (hk.comp continuous_snd)).mul
      (contDiff_generatorX hφ freq).continuous).integrable_of_hasCompactSupport
        (compact_generatorX hφ hc freq).mul_left
  change (∫ p, F p) = ∫ p, G p
  rw [Measure.volume_eq_prod] at hF hG ⊢
  rw [integral_prod_symm F hF, integral_prod_symm G hG]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have hreorder (l q : ℝ → ℝ) :
      (∫ x, (l x * k y) * q x) = k y * ∫ x, l x * q x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  change (∫ x, (axisTime freq t a x * k y) * φ (x, y)) =
    ∫ x, (axis freq t a x * k y) * generatorX freq φ (x, y)
  rw [hreorder, hreorder]
  congr 1
  have hsmooth : ContDiff ℝ 2 (fun x => φ (x, y)) :=
    (hφ.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  exact integral_axis_time_deriv_eq_test_generator hω ht a hsmooth (compact_slice_x hc y)

private theorem integral_swap_plane (F : KatoPlane → ℝ) :
    (∫ p : KatoPlane, F p.swap) = ∫ p, F p := by
  simpa only [Measure.volume_eq_prod] using
    (integral_prod_swap (μ := (volume : Measure ℝ)) (ν := volume) F)

private theorem integral_axis_y_compact_test {freq t : ℝ} (hω : 0 < freq) (ht : 0 < t)
    (a : ℝ) {k : ℝ → ℝ} (hk : Continuous k) {φ : KatoPlane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ p : KatoPlane, (k p.1 * axisTime freq t a p.2) * φ p) =
      ∫ p : KatoPlane, (k p.1 * axis freq t a p.2) * generatorY freq φ p := by
  let F : KatoPlane → ℝ := fun p => (k p.1 * axisTime freq t a p.2) * φ p
  let G : KatoPlane → ℝ := fun p => (k p.1 * axis freq t a p.2) * generatorY freq φ p
  let ψ : KatoPlane → ℝ := φ ∘ Prod.swap
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_snd.prodMk contDiff_fst)
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
  change (∫ p, F p) = ∫ p, G p
  rw [← integral_swap_plane F, ← integral_swap_plane G]
  have h := integral_axis_x_compact_test hω ht a hk hψ hψc
  simpa only [F, G, ψ, generatorX, generatorY, testDx, testDy, Function.comp_apply,
    Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk, mul_comm] using h

private theorem applyKernel_timeIntegral {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (ht : 0 < t) (a : KatoPlane) {φ : KatoPlane → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hM : ∀ p, ‖φ p‖ ≤ M) :
    HasDerivAt (fun τ => applyKernel ωx ωy φ τ a.1 a.2)
      (∫ p : KatoPlane, (axisTime ωx t a.1 p.1 * axis ωy t a.2 p.2
        + axis ωx t a.1 p.1 * axisTime ωy t a.2 p.2) * φ p) t := by
  let F : ℝ → KatoPlane → ℝ := fun τ p => kernel ωx ωy τ a.1 a.2 p.1 p.2 * φ p
  obtain ⟨control⟩ := kernel_time_localControl hx hy ht hφ ((norm_nonneg (φ 0)).trans (hM 0))
    hM a.1 a.2
  let U := control.neighborhood ∩ Ioi (0 : ℝ)
  have hU : U ∈ 𝓝 t := inter_mem control.isNeighborhood (Ioi_mem_nhds ht)
  have hd : ∀ᵐ p, ∀ τ ∈ U, HasDerivAt (F · p) (deriv (F · p) τ) τ := by
    apply ae_of_all
    intro p τ hτ
    exact (((kernel_backward hx hy hτ.2 a.1 a.2 p.1 p.2).mul_const
        (φ p)).differentiableAt).hasDerivAt
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU control.measurableNear
    control.integrableAt (F' := fun τ p => deriv (F · p) τ) control.derivativeMeasurable
    (control.derivativeBound.mono fun _ hp τ hτ => hp τ hτ.1) control.majorantIntegrable hd).2
  change HasDerivAt (fun τ => ∫ p, F τ p) _ t
  convert H using 1
  apply integral_congr_ae
  apply ae_of_all
  intro p
  have hx' := (axis_backward hx ht a.1 p.1).differentiableAt.hasDerivAt
  have hy' := (axis_backward hy ht a.2 p.2).differentiableAt.hasDerivAt
  have he := ((hx'.fun_mul hy').mul_const (φ p)).deriv
  change _ = deriv (fun τ => axis ωx τ a.1 p.1 * axis ωy τ a.2 p.2 * φ p) t
  exact he.symm

/-- For compact smooth tests the exact kernel's time derivative is the exact
Ornstein–Uhlenbeck generator applied to the test under the kernel. -/
theorem applyKernel_hasDerivAt_compact_test {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (ht : 0 < t) (a : KatoPlane) {φ : KatoPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    HasDerivAt (fun τ => applyKernel ωx ωy φ τ a.1 a.2)
      (applyKernel ωx ωy (compactTestGenerator ωx ωy φ) t a.1 a.2) t := by
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have H := applyKernel_timeIntegral hx hy ht a hφ.continuous.measurable hM
  let kx := axis ωx t a.1
  let ky := axis ωy t a.2
  let dx := axisTime ωx t a.1
  let dy := axisTime ωy t a.2
  let Ix : KatoPlane → ℝ := fun p => (dx p.1 * ky p.2) * φ p
  let Iy : KatoPlane → ℝ := fun p => (kx p.1 * dy p.2) * φ p
  let Jx : KatoPlane → ℝ := fun p => (kx p.1 * ky p.2) * generatorX ωx φ p
  let Jy : KatoPlane → ℝ := fun p => (kx p.1 * ky p.2) * generatorY ωy φ p
  have hx' : Continuous kx := continuous_axis
  have hy' : Continuous ky := continuous_axis
  have hx'' : Continuous dx := continuous_axisTime hx ht a.1
  have hy'' : Continuous dy := continuous_axisTime hy ht a.2
  have hIx : Integrable Ix := (((hx''.comp continuous_fst).mul (hy'.comp continuous_snd)).mul
    hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hIy : Integrable Iy := (((hx'.comp continuous_fst).mul (hy''.comp continuous_snd)).mul
    hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hk := (hx'.comp continuous_fst).mul (hy'.comp continuous_snd)
  have hJx : Integrable Jx :=
    (hk.mul (contDiff_generatorX hφ ωx).continuous).integrable_of_hasCompactSupport
      (compact_generatorX hφ hc ωx).mul_left
  have hJy : Integrable Jy :=
    (hk.mul (contDiff_generatorY hφ ωy).continuous).integrable_of_hasCompactSupport
      (compact_generatorY hφ hc ωy).mul_left
  have heq : (∫ p, (dx p.1 * ky p.2 + kx p.1 * dy p.2) * φ p) =
      ∫ p, (kx p.1 * ky p.2) * (generatorX ωx φ p + generatorY ωy φ p) := by
    simp only [add_mul, mul_add]
    change (∫ p, Ix p + Iy p) = ∫ p, Jx p + Jy p
    rw [integral_add hIx hIy, integral_add hJx hJy]
    exact congrArg₂ (· + ·) (integral_axis_x_compact_test hx ht a.1 hy' hφ hc)
      (integral_axis_y_compact_test hy ht a.2 hx' hφ hc)
  change HasDerivAt _ (∫ p, (kx p.1 * ky p.2) * (generatorX ωx φ p + generatorY ωy φ p)) t
  rw [← heq]
  exact H

end
end C187.PassB.Mehler

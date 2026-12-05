/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PassBMehlerWeakGenerator

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! Weak time evolution of the literal kernel with rough global-Kato data. -/

@[expose] public section

namespace C187.PassB.Mehler

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

private theorem measurable_testKernel (ωx ωy t : ℝ)
    {φ : KatoPlane → ℝ} (hφ : Measurable φ) :
    Measurable (fun a : KatoPlane => applyKernel ωx ωy φ t a.1 a.2) := by
  have hm : Measurable (fun p : KatoPlane × KatoPlane =>
      kernel ωx ωy t p.1.1 p.1.2 p.2.1 p.2.2 * φ p.2) := by
    unfold kernel axis density
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem hasDerivAt_integral_applyKernel_mul {ωx ωy t : ℝ} (hx : 0 < ωx)
    (hy : 0 < ωy) (ht : 0 < t) {φ c : KatoPlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hc : Measurable c) (hi : Integrable c) :
    HasDerivAt (fun τ => ∫ a : KatoPlane, applyKernel ωx ωy φ τ a.1 a.2 * c a)
      (∫ a : KatoPlane, applyKernel ωx ωy (compactTestGenerator ωx ωy φ) t a.1 a.2 * c a) t := by
  let ψ := compactTestGenerator ωx ωy φ
  have hψ : Continuous ψ := (contDiff_compactTestGenerator ωx ωy hφ).continuous
  have hψc : HasCompactSupport ψ := compact_compactTestGenerator ωx ωy hφ hφc
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨M', hM'⟩ := hψ.bounded_above_of_compact_support hψc
  let F (τ : ℝ) (a : KatoPlane) := applyKernel ωx ωy φ τ a.1 a.2 * c a
  let F' (τ : ℝ) (a : KatoPlane) := applyKernel ωx ωy ψ τ a.1 a.2 * c a
  have hm (τ : ℝ) : Measurable (F τ) :=
    (measurable_testKernel ωx ωy τ hφ.continuous.measurable).mul hc
  have hm' (τ : ℝ) : Measurable (F' τ) :=
    (measurable_testKernel ωx ωy τ hψ.measurable).mul hc
  have hiF : Integrable (F t) := by
    refine (hi.norm.const_mul M).mono' (hm t).aestronglyMeasurable (ae_of_all _ ?_)
    intro a
    change ‖applyKernel ωx ωy φ t a.1 a.2 * c a‖ ≤ M * ‖c a‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_applyKernel_le hx hy ht hφ.continuous.measurable hM a)
      (norm_nonneg _)
  have hb : ∀ᵐ a, ∀ τ ∈ Ioi (0 : ℝ), ‖F' τ a‖ ≤ M' * ‖c a‖ := by
    apply ae_of_all
    intro a τ hτ
    change ‖applyKernel ωx ωy ψ τ a.1 a.2 * c a‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_applyKernel_le hx hy hτ hψ.measurable hM' a)
      (norm_nonneg _)
  have hd : ∀ᵐ a, ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt (F · a) (F' τ a) τ := by
    apply ae_of_all
    intro a τ hτ
    exact (applyKernel_hasDerivAt_compact_test hx hy hτ a hφ hφc).mul_const (c a)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds ht)
    (Eventually.of_forall fun τ => (hm τ).aestronglyMeasurable) hiF (hm' t).aestronglyMeasurable
    hb (hi.norm.const_mul M') hd).2

/-- Exact weak forward evolution of the literal kernel in the invariant weighted
pairing. The rough interaction requires only the printed measurable global Kato
condition. The test is smooth and compactly supported. -/
theorem hasDerivAt_weightedPairing_of_kato {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (ht : 0 < t) {w φ : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    HasDerivAt (fun τ => ∫ a : KatoPlane,
      applyKernel ωx ωy w τ a.1 a.2 * (invariantWeight ωx ωy a * φ a))
      (∫ a : KatoPlane, applyKernel ωx ωy w t a.1 a.2 *
        (invariantWeight ωx ωy a * compactTestGenerator ωx ωy φ a)) t := by
  let c : KatoPlane → ℝ := fun a => invariantWeight ωx ωy a * w a
  let ψ := compactTestGenerator ωx ωy φ
  have hc : Measurable c := by unfold c invariantWeight; fun_prop
  have hi : Integrable c := integrable_invariantWeight_mul_of_kato hx hy hw hKato
  have hψ : Continuous ψ := (contDiff_compactTestGenerator ωx ωy hφ).continuous
  have hψc : HasCompactSupport ψ := compact_compactTestGenerator ωx ωy hφ hφc
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨M', hM'⟩ := hψ.bounded_above_of_compact_support hψc
  have hDer := hasDerivAt_integral_applyKernel_mul hx hy ht hφ hφc hc hi
  have hEqDer := applyKernel_pairing_swap hx hy ht hw hψ.measurable hM' hi
  rw [← hEqDer] at hDer
  apply hDer.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with τ hτ
  exact applyKernel_pairing_swap hx hy hτ hw hφ.continuous.measurable hM hi

/-- Lebesgue formal adjoint of the printed Eq. (22) generator on compact tests. -/
def compactTestAdjoint (ωx ωy : ℝ) (φ : KatoPlane → ℝ) (p : KatoPlane) : ℝ :=
  testDx (testDx φ) p + testDy (testDy φ) p + ωx * p.1 * testDx φ p
    + ωy * p.2 * testDy φ p + (ωx + ωy) * φ p

private def scalarWeight (freq x : ℝ) : ℝ := Real.exp ((-freq / 2) * x ^ 2)

private theorem invariantWeight_eq_product (ωx ωy : ℝ) (p : KatoPlane) :
    invariantWeight ωx ωy p = scalarWeight ωx p.1 * scalarWeight ωy p.2 := by
  unfold scalarWeight invariantWeight
  rw [← Real.exp_add]
  congr 1
  ring

private theorem scalarWeight_hasDerivAt (freq x : ℝ) :
    HasDerivAt (scalarWeight freq) (-freq * x * scalarWeight freq x) x := by
  unfold scalarWeight
  convert (((hasDerivAt_id' x).pow 2).const_mul (-freq / 2)).exp using 1
  simp only [Pi.pow_apply]
  ring

private theorem scalarWeight_conjugates (freq c : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    let g := fun y => c * scalarWeight freq y * f y
    deriv (deriv g) x + freq * x * deriv g x + freq * g x =
      c * scalarWeight freq x * (deriv (deriv f) x - freq * x * deriv f x) := by
  let ρ : ℝ → ℝ := fun y => c * scalarWeight freq y
  let g : ℝ → ℝ := fun y => ρ y * f y
  have hρ (y : ℝ) : HasDerivAt ρ (-freq * y * ρ y) y := by
    convert (scalarWeight_hasDerivAt freq y).const_mul c using 1
    ring
  have hρ' (y : ℝ) : HasDerivAt (fun z => -freq * z * ρ z)
      (-freq * ρ y + (-freq * y) * (-freq * y * ρ y)) y := by
    convert ((hasDerivAt_id' y).const_mul (-freq)).fun_mul (hρ y) using 1
    ring
  have hf₁ : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf₂ : Differentiable ℝ (deriv f) :=
    (show ContDiff ℝ 1 (deriv f) from hf.deriv').differentiable (by norm_num)
  have hfg : deriv g = fun y => (-freq * y * ρ y) * f y + ρ y * deriv f y :=
    funext fun y => ((hρ y).fun_mul ((hf₁ y).hasDerivAt)).deriv
  have hfg₂ := ((hρ' x).fun_mul ((hf₁ x).hasDerivAt)).fun_add
    ((hρ x).fun_mul ((hf₂ x).hasDerivAt))
  change deriv (deriv g) x + freq * x * deriv g x + freq * g x =
    ρ x * (deriv (deriv f) x - freq * x * deriv f x)
  rw [hfg]
  have hr : deriv (fun y => (-freq * y * ρ y) * f y + ρ y * deriv f y) x =
      (-freq * ρ x + (-freq * x) * (-freq * x * ρ x)) * f x
        + (-freq * x * ρ x) * deriv f x
        + ((-freq * x * ρ x) * deriv f x + ρ x * deriv (deriv f) x) := by
    exact hfg₂.deriv
  rw [hr]
  unfold g
  ring

private theorem testAdjoint_mul_invariantWeight (ωx ωy : ℝ) {φ : KatoPlane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (p : KatoPlane) :
    compactTestAdjoint ωx ωy (fun a => invariantWeight ωx ωy a * φ a) p =
      invariantWeight ωx ωy p * compactTestGenerator ωx ωy φ p := by
  let g : KatoPlane → ℝ := fun a => invariantWeight ωx ωy a * φ a
  let Lx (f : KatoPlane → ℝ) := testDx (testDx f) p + ωx * p.1 * testDx f p + ωx * f p
  let Ly (f : KatoPlane → ℝ) := testDy (testDy f) p + ωy * p.2 * testDy f p + ωy * f p
  have hx : Lx g = invariantWeight ωx ωy p *
      (testDx (testDx φ) p - ωx * p.1 * testDx φ p) := by
    have hs : ContDiff ℝ 2 (fun x => φ (x, p.2)) :=
      (hφ.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
    have H := scalarWeight_conjugates ωx (scalarWeight ωy p.2) hs p.1
    have hfun : (fun x => g (x, p.2)) =
        fun x => scalarWeight ωy p.2 * scalarWeight ωx x * φ (x, p.2) := by
      funext x
      unfold g
      rw [invariantWeight_eq_product]
      ring
    have hw : invariantWeight ωx ωy p = scalarWeight ωy p.2 * scalarWeight ωx p.1 := by
      rw [invariantWeight_eq_product, mul_comm]
    change deriv (deriv (fun x => g (x, p.2))) p.1 + ωx * p.1 *
      deriv (fun x => g (x, p.2)) p.1 + ωx * (fun x => g (x, p.2)) p.1 = _
    rw [hfun, hw]
    exact H
  have hy : Ly g = invariantWeight ωx ωy p *
      (testDy (testDy φ) p - ωy * p.2 * testDy φ p) := by
    have hs : ContDiff ℝ 2 (fun y => φ (p.1, y)) :=
      (hφ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have H := scalarWeight_conjugates ωy (scalarWeight ωx p.1) hs p.2
    have hfun : (fun y => g (p.1, y)) =
        fun y => scalarWeight ωx p.1 * scalarWeight ωy y * φ (p.1, y) := by
      funext y
      unfold g
      rw [invariantWeight_eq_product]
    change deriv (deriv (fun y => g (p.1, y))) p.2 + ωy * p.2 *
      deriv (fun y => g (p.1, y)) p.2 + ωy * (fun y => g (p.1, y)) p.2 = _
    rw [hfun, invariantWeight_eq_product]
    exact H
  calc
    _ = Lx g + Ly g := by unfold compactTestAdjoint Lx Ly g; ring
    _ = _ := by
      rw [hx, hy, compactTestGenerator_eq_generator]
      unfold generator testDx testDy
      ring

/-- Weak Lebesgue generator identity for the exact printed Mehler kernel and
measurable global-Kato endpoint data. -/
theorem hasDerivAt_compactTest_of_kato {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (ht : 0 < t) {w φ : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    HasDerivAt (fun τ => ∫ a : KatoPlane, applyKernel ωx ωy w τ a.1 a.2 * φ a)
      (∫ a : KatoPlane, applyKernel ωx ωy w t a.1 a.2 * compactTestAdjoint ωx ωy φ a) t := by
  let ψ : KatoPlane → ℝ := fun a => φ a / invariantWeight ωx ωy a
  have hr (a : KatoPlane) : 0 < invariantWeight ωx ωy a := Real.exp_pos _
  have hψ : ContDiff ℝ ∞ ψ :=
    hφ.div (by unfold invariantWeight; fun_prop) (fun a => (hr a).ne')
  have hψc : HasCompactSupport ψ := by
    have he : ψ = φ * fun a => (invariantWeight ωx ωy a)⁻¹ := by
      funext a
      exact div_eq_mul_inv _ _
    rw [he]
    exact hφc.mul_right
  have hprod (a : KatoPlane) : invariantWeight ωx ωy a * ψ a = φ a := by
    dsimp [ψ]
    rw [mul_comm, div_mul_cancel₀ _ (hr a).ne']
  have hAdj (a : KatoPlane) : invariantWeight ωx ωy a * compactTestGenerator ωx ωy ψ a =
      compactTestAdjoint ωx ωy φ a := by
    rw [← testAdjoint_mul_invariantWeight ωx ωy hψ]
    exact congrArg (fun f => compactTestAdjoint ωx ωy f a) (funext hprod)
  simpa only [hprod, hAdj] using hasDerivAt_weightedPairing_of_kato hx hy ht hw hKato hψ hψc

end
end C187.PassB.Mehler

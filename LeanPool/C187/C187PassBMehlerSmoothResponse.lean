/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PassBMehlerPairing
public import LeanPool.C187.C187PassBMehlerDomination
public import LeanPool.C187.C187KatoMehlerDerivative

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! Moving the exact mixed Gaussian derivative onto bounded smooth data. -/

@[expose] public section

namespace C187.PassB.Mehler

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

/-- The endpoint partial in the first physical coordinate. -/
def endpointDx (f : KatoPlane → ℝ) (p : KatoPlane) :=
  deriv (fun x => f (x, p.2)) p.1

/-- The endpoint partial in the second physical coordinate. -/
def endpointDy (f : KatoPlane → ℝ) (p : KatoPlane) :=
  deriv (fun y => f (p.1, y)) p.2

/-- Mixed endpoint derivatives, with the second-axis derivatives applied first. -/
def endpointJet (j k : ℕ) (f : KatoPlane → ℝ) : KatoPlane → ℝ :=
  (endpointDx^[j]) ((endpointDy^[k]) f)

private theorem iteratedEndpointDx_apply (j : ℕ) (f : KatoPlane → ℝ) (p : KatoPlane) :
    (endpointDx^[j]) f p = iteratedDeriv j (fun x => f (x, p.2)) p.1 := by
  induction j generalizing p with
  | zero => simp only [Function.iterate_zero, id_eq, iteratedDeriv_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    change deriv (fun x => (endpointDx^[j]) f (x, p.2)) p.1 = _
    congr 1
    funext x
    exact ih (x, p.2)

private theorem iteratedEndpointDy_apply (k : ℕ) (f : KatoPlane → ℝ) (p : KatoPlane) :
    (endpointDy^[k]) f p = iteratedDeriv k (fun y => f (p.1, y)) p.2 := by
  induction k generalizing p with
  | zero => simp only [Function.iterate_zero, id_eq, iteratedDeriv_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    change deriv (fun y => (endpointDy^[k]) f (p.1, y)) p.2 = _
    congr 1
    funext y
    exact ih (p.1, y)

/-- The endpoint jet is the literal iterated mixed derivative. -/
theorem endpointJet_apply (j k : ℕ) (f : KatoPlane → ℝ) (p : KatoPlane) :
    endpointJet j k f p =
      iteratedDeriv j (fun x => iteratedDeriv k (fun y => f (x, y)) p.2) p.1 := by
  unfold endpointJet
  rw [iteratedEndpointDx_apply]
  congr 1
  funext x
  exact iteratedEndpointDy_apply k f (x, p.2)

private theorem endpointDx_as_fderiv {f : KatoPlane → ℝ} (hf : Differentiable ℝ f) :
    endpointDx f = fun p => fderiv ℝ f p (1, 0) := by
  funext p
  have hp : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (((hf p).hasFDerivAt).comp_hasDerivAt p.1 hp).deriv

private theorem endpointDy_as_fderiv {f : KatoPlane → ℝ} (hf : Differentiable ℝ f) :
    endpointDy f = fun p => fderiv ℝ f p (0, 1) := by
  funext p
  have hp : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact (((hf p).hasFDerivAt).comp_hasDerivAt p.2 hp).deriv

private theorem smooth_endpointDx {f : KatoPlane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (endpointDx f) := by
  rw [endpointDx_as_fderiv (hf.differentiable (by simp))]
  exact (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem smooth_endpointDy {f : KatoPlane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (endpointDy f) := by
  rw [endpointDy_as_fderiv (hf.differentiable (by simp))]
  exact (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

/-- Mixed endpoint derivatives of a smooth datum are smooth. -/
theorem smooth_endpointJet {f : KatoPlane → ℝ} (hf : ContDiff ℝ ∞ f) (j k : ℕ) :
    ContDiff ℝ ∞ (endpointJet j k f) := by
  have hy : ContDiff ℝ ∞ ((endpointDy^[k]) f) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact smooth_endpointDy ih
  unfold endpointJet
  induction j with
  | zero => exact hy
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact smooth_endpointDx ih

/-- Differentiation of a fixed finite-measure expectation with bounded integrand
and prescribed bounded derivative. -/
private theorem expectation_hasDerivAt_bounded {μ : Measure KatoPlane} [IsFiniteMeasure μ]
    {F F' : ℝ → KatoPlane → ℝ} {x M N : ℝ}
    (hm : ∀ r, Measurable (F r)) (hm' : Measurable (F' x))
    (hb : ∀ r p, ‖F r p‖ ≤ M) (hb' : ∀ r p, ‖F' r p‖ ≤ N)
    (hd : ∀ r p, HasDerivAt (F · p) (F' r p) r) :
    HasDerivAt (fun r => ∫ p, F r p ∂μ) (∫ p, F' x p ∂μ) x :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (Eventually.of_forall fun r => (hm r).aestronglyMeasurable)
    ((integrable_const M).mono' (hm x).aestronglyMeasurable (ae_of_all _ (hb x)))
    (F' := F') hm'.aestronglyMeasurable
    (ae_of_all _ fun p r _ => hb' r p) (integrable_const N)
    (ae_of_all _ fun p r _ => hd r p)).2

private theorem applyKernel_hasDerivAt_endpointDx {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (h z : ℝ) {f : KatoPlane → ℝ}
    (hf : ContDiff ℝ ∞ f) {M N : ℝ} (hb : ∀ p, ‖f p‖ ≤ M)
    (hbd : ∀ p, ‖endpointDx f p‖ ≤ N) :
    HasDerivAt (fun x => applyKernel ωx ωy f t x z)
      (drift ωx t * applyKernel ωx ωy (endpointDx f) t h z) h := by
  let A (x : ℝ) (p : KatoPlane) := displace ωx ωy t (x, z) p
  let r := drift ωx t
  have hm (x : ℝ) : Measurable (A x) := by unfold A displace; fun_prop
  have ha (x : ℝ) (p : KatoPlane) : HasDerivAt (A · p) (r, 0) x := by
    unfold A displace r
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (drift ωx t)).add_const
      (Real.sqrt (2 * scale ωx t) * p.1)).prodMk
        (hasDerivAt_const x (drift ωy t * z + Real.sqrt (2 * scale ωy t) * p.2))
  have hDx := smooth_endpointDx hf
  have hd (x : ℝ) (p : KatoPlane) :
      HasDerivAt (fun x => f (A x p)) (r * endpointDx f (A x p)) x := by
    have h := ((hf.differentiable (by simp) (A x p)).hasFDerivAt).comp_hasDerivAt x (ha x p)
    have hv : (r, (0 : ℝ)) = r • ((1, 0) : KatoPlane) := by simp
    rw [hv, map_smul, smul_eq_mul] at h
    rw [endpointDx_as_fderiv (hf.differentiable (by simp))]
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hder := expectation_hasDerivAt_bounded (μ := normalPair) (x := h) (M := M)
    (N := ‖r‖ * N) (F := fun x p => f (A x p))
    (F' := fun x p => r * endpointDx f (A x p))
    (fun x => hf.continuous.measurable.comp (hm x))
    (measurable_const.mul (hDx.continuous.measurable.comp (hm h)))
    (fun x p => hb _) (fun x p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbd _) (norm_nonneg _)) hd
  have he : (fun x => applyKernel ωx ωy f t x z) =
      fun x => ∫ p, f (A x p) ∂normalPair :=
    funext (fun x => applyKernel_eq_expectation hx hy ht hf.continuous.measurable (x, z))
  rw [he, applyKernel_eq_expectation hx hy ht hDx.continuous.measurable (h, z)]
  exact integral_const_mul r (fun p => endpointDx f (A h p)) ▸ hder

private theorem applyKernel_hasDerivAt_endpointDy {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (h z : ℝ) {f : KatoPlane → ℝ}
    (hf : ContDiff ℝ ∞ f) {M N : ℝ} (hb : ∀ p, ‖f p‖ ≤ M)
    (hbd : ∀ p, ‖endpointDy f p‖ ≤ N) :
    HasDerivAt (applyKernel ωx ωy f t h)
      (drift ωy t * applyKernel ωx ωy (endpointDy f) t h z) z := by
  let A (y : ℝ) (p : KatoPlane) := displace ωx ωy t (h, y) p
  let r := drift ωy t
  have hm (y : ℝ) : Measurable (A y) := by unfold A displace; fun_prop
  have ha (y : ℝ) (p : KatoPlane) : HasDerivAt (A · p) (0, r) y := by
    unfold A displace r
    simpa only [mul_one] using (hasDerivAt_const y (drift ωx t * h +
      Real.sqrt (2 * scale ωx t) * p.1)).prodMk
      (((hasDerivAt_id' y).const_mul (drift ωy t)).add_const (Real.sqrt (2 * scale ωy t) * p.2))
  have hDy := smooth_endpointDy hf
  have hd (y : ℝ) (p : KatoPlane) :
      HasDerivAt (fun y => f (A y p)) (r * endpointDy f (A y p)) y := by
    have h := ((hf.differentiable (by simp) (A y p)).hasFDerivAt).comp_hasDerivAt y (ha y p)
    have hv : ((0 : ℝ), r) = r • ((0, 1) : KatoPlane) := by simp
    rw [hv, map_smul, smul_eq_mul] at h
    rw [endpointDy_as_fderiv (hf.differentiable (by simp))]
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hder := expectation_hasDerivAt_bounded (μ := normalPair) (x := z) (M := M)
    (N := ‖r‖ * N) (F := fun y p => f (A y p))
    (F' := fun y p => r * endpointDy f (A y p))
    (fun y => hf.continuous.measurable.comp (hm y))
    (measurable_const.mul (hDy.continuous.measurable.comp (hm z)))
    (fun y p => hb _) (fun y p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbd _) (norm_nonneg _)) hd
  have he : applyKernel ωx ωy f t h = fun y => ∫ p, f (A y p) ∂normalPair :=
    funext (fun y => applyKernel_eq_expectation hx hy ht hf.continuous.measurable (h, y))
  rw [he, applyKernel_eq_expectation hx hy ht hDy.continuous.measurable (h, z)]
  exact integral_const_mul r (fun p => endpointDy f (A z p)) ▸ hder

private theorem integral_control_hasDerivAt {F : ℝ → KatoPlane → ℝ} {x : ℝ}
    (hc : LocalIntegralControl F x) {G : ℝ → KatoPlane → ℝ}
    (hd : ∀ r p, HasDerivAt (F · p) (G r p) r) :
    HasDerivAt (fun r => ∫ p, F r p) (∫ p, G x p) x := by
  have he (r : ℝ) (p : KatoPlane) : deriv (F · p) r = G r p := (hd r p).deriv
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le hc.isNeighborhood
    hc.measurableNear hc.integrableAt (F' := G) ?_ ?_ hc.majorantIntegrable ?_).2
  · simpa only [he] using hc.derivativeMeasurable
  · exact hc.derivativeBound.mono fun p hp r hr => he r p ▸ hp r hr
  · exact ae_of_all _ fun p r _ => hd r p

private theorem axis_iteratedDeriv_step (freq t u h : ℝ) (j : ℕ) :
    HasDerivAt (iteratedDeriv j (fun x => axis freq t x u))
      (iteratedDeriv (j + 1) (fun x => axis freq t x u) h) h := by
  have hs : ContDiff ℝ (j + 1 : ℕ) (fun x => axis freq t x u) := by
    unfold axis density
    fun_prop
  rw [iteratedDeriv_succ]
  exact ((hs.differentiable_iteratedDeriv' j) h).hasDerivAt

/-- The integral of the exact kernel jet against bounded endpoint data. -/
def applyKernelJet (ωx ωy t : ℝ) (f : KatoPlane → ℝ) (j k : ℕ) (h z : ℝ) : ℝ :=
  ∫ p, kernelJet ωx ωy t h z j k p * f p

private theorem applyKernelJet_hasDerivAt_x {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) {f : KatoPlane → ℝ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ p, ‖f p‖ ≤ M) (j k : ℕ) (h z : ℝ) :
    HasDerivAt (fun x => applyKernelJet ωx ωy t f j k x z)
      (applyKernelJet ωx ωy t f (j + 1) k h z) h := by
  obtain ⟨hc⟩ := (kernelJet_localControl hx hy ht hf ((norm_nonneg (f 0)).trans (hb 0))
    hb h z j k).1
  apply integral_control_hasDerivAt hc
  intro x p
  exact (((axis_iteratedDeriv_step ωx t p.1 x j).mul_const
    (iteratedDeriv k (fun y => axis ωy t y p.2) z)).mul_const (f p))

private theorem applyKernelJet_hasDerivAt_y {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) {f : KatoPlane → ℝ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ p, ‖f p‖ ≤ M) (j k : ℕ) (h z : ℝ) :
    HasDerivAt (applyKernelJet ωx ωy t f j k h)
      (applyKernelJet ωx ωy t f j (k + 1) h z) z := by
  obtain ⟨hc⟩ := (kernelJet_localControl hx hy ht hf ((norm_nonneg (f 0)).trans (hb 0))
    hb h z j k).2
  apply integral_control_hasDerivAt hc
  intro y p
  exact (((axis_iteratedDeriv_step ωy t p.2 y k).const_mul
    (iteratedDeriv j (fun x => axis ωx t x p.1) h)).mul_const (f p))

/-- The same spatial derivative computed on both sides of the affine Gaussian
representation. The positive drift powers are the exact chain-rule factors. -/
theorem applyKernelJet_eq_endpointJet {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) {f : KatoPlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ j k, ∃ M : ℝ, ∀ p, ‖endpointJet j k f p‖ ≤ M) (j k : ℕ) (h z : ℝ) :
    applyKernelJet ωx ωy t f j k h z =
      (drift ωx t ^ j * drift ωy t ^ k) * applyKernel ωx ωy (endpointJet j k f) t h z := by
  obtain ⟨M, hM⟩ := hb 0 0
  have hfM : ∀ p, ‖f p‖ ≤ M := hM
  have hbase (k : ℕ) : ∀ h z, applyKernelJet ωx ωy t f 0 k h z =
      drift ωy t ^ k * applyKernel ωx ωy (endpointJet 0 k f) t h z := by
    induction k with
    | zero =>
      intro h z
      simp [applyKernelJet, kernelJet, applyKernel, kernel, endpointJet]
    | succ k ih =>
      intro h z
      obtain ⟨A, hA⟩ := hb 0 k
      obtain ⟨B, hB⟩ := hb 0 (k + 1)
      have hnext : endpointJet 0 (k + 1) f = endpointDy (endpointJet 0 k f) := by
        simp only [endpointJet, Function.iterate_zero, id_eq, Function.iterate_succ_apply']
      rw [hnext] at hB ⊢
      have hd := (applyKernelJet_hasDerivAt_y hx hy ht hf.continuous.measurable hfM 0 k h z).deriv
      have he := ((applyKernel_hasDerivAt_endpointDy hx hy ht h z
        (smooth_endpointJet hf 0 k) hA hB).const_mul (drift ωy t ^ k)).deriv
      have hg : applyKernelJet ωx ωy t f 0 k h =
          fun y => drift ωy t ^ k * applyKernel ωx ωy (endpointJet 0 k f) t h y :=
        funext (ih h)
      rw [hg, he] at hd
      rw [← hd, pow_succ]
      ring
  induction j generalizing h z with
  | zero => simpa only [pow_zero, one_mul] using hbase k h z
  | succ j ih =>
    obtain ⟨A, hA⟩ := hb j k
    obtain ⟨B, hB⟩ := hb (j + 1) k
    have hnext : endpointJet (j + 1) k f = endpointDx (endpointJet j k f) := by
      simp only [endpointJet, Function.iterate_succ_apply']
    rw [hnext] at hB ⊢
    have hd := (applyKernelJet_hasDerivAt_x hx hy ht hf.continuous.measurable hfM j k h z).deriv
    have he := ((applyKernel_hasDerivAt_endpointDx hx hy ht h z
      (smooth_endpointJet hf j k) hA hB).const_mul (drift ωx t ^ j * drift ωy t ^ k)).deriv
    have hg : (fun x => applyKernelJet ωx ωy t f j k x z) =
        fun x => (drift ωx t ^ j * drift ωy t ^ k) *
          applyKernel ωx ωy (endpointJet j k f) t x z :=
      funext (fun x => ih x z)
    rw [hg, he] at hd
    rw [← hd, pow_succ]
    ring

private theorem axis_deriv_scaled (freq t h u : ℝ) (j : ℕ) :
    iteratedDeriv j (fun x => axis freq t x u) h =
      drift freq t ^ j * iteratedDeriv j (density (scale freq t)) (drift freq t * h - u) := by
  change iteratedDeriv j (fun x => density (scale freq t) (drift freq t * x - u)) h = _
  rw [iteratedDeriv_comp_const_mul (f := fun x => density (scale freq t) (x - u))]
  · rw [iteratedDeriv_comp_sub_const]
  · exact (show ContDiff ℝ j (density (scale freq t)) by unfold density; fun_prop).comp
      (contDiff_id.sub contDiff_const)

/-- The exact differentiated Gaussian in Eq. (19) applied to bounded smooth
data is the normalized Mehler kernel applied to the mixed endpoint derivative. -/
theorem integral_mixedGaussian_eq_applyKernel_endpointJet {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) {f : KatoPlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ j k, ∃ M : ℝ, ∀ p, ‖endpointJet j k f p‖ ≤ M) (k : ℕ) (a : KatoPlane) :
    (∫ p, mehlerMixedGaussianDerivative k (scale ωx t) (scale ωy t)
      (mehlerCenter ωx ωy t a - p) * f p) =
      applyKernel ωx ωy (endpointJet k 2 f) t a.1 a.2 := by
  let D := drift ωx t ^ k * drift ωy t ^ 2
  have hD : D ≠ 0 := by unfold D drift; positivity
  apply mul_left_cancel₀ hD
  dsimp only [D]
  rw [← applyKernelJet_eq_endpointJet hx hy ht hf hb k 2 a.1 a.2, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  change (drift ωx t ^ k * drift ωy t ^ 2) * _ = kernelJet ωx ωy t a.1 a.2 k 2 p * f p
  rw [kernelJet, axis_deriv_scaled, axis_deriv_scaled]
  unfold mehlerMixedGaussianDerivative mehlerCenter
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

end
end C187.PassB.Mehler

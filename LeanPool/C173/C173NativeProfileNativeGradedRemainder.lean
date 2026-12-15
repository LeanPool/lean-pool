/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileNativeGradedFeasibility
public import LeanPool.C173.C173NativeProfileSecondRemainderLine
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Uniform fourth-order nonlinear remainder on the original graded chart -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.Call47

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A constant physical section kills the repeated-direction Hessian at its
basepoint, requiring no mixed-partial symmetry or negative coupling law. -/
theorem nativeProfile_hessian_axis_zero (f : E → F) (b v : E)
    (hf : ContDiffAt ℝ 5 f b)
    (hAxis : (fun t : ℝ ↦ f (b + t • v)) =ᶠ[𝓝 0] fun _ ↦ f b) :
    fderiv ℝ (fderiv ℝ f) b v v = 0 := by
  let l (t : ℝ) := b + t • v
  let D := fderiv ℝ f
  have hl (t : ℝ) : HasDerivAt l v t := by
    simpa only [l, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add b
  have h0 : l 0 = b := by simp [l]
  have hlt : Tendsto l (𝓝 0) (𝓝 b) := h0 ▸ (hl 0).continuousAt
  have hSmooth : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (l t) :=
    (hlt.eventually (hf.eventually (by decide))).mono (fun _ h ↦ h.differentiableAt (by decide))
  have hZero : (fun t : ℝ ↦ D (l t) v) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hSmooth, hAxis.eventuallyEq_nhds] with t ht hconst
    have ha : HasDerivAt (fun s ↦ f (l s)) (D (l t) v) t :=
      ht.hasFDerivAt.comp_hasDerivAt t (hl t)
    have hb : HasDerivAt (fun s ↦ f (l s)) 0 t :=
      (hasDerivAt_const t (f b)).congr_of_eventuallyEq hconst
    exact ha.deriv.symm.trans hb.deriv
  have hD : ContDiffAt ℝ 4 D b := hf.fderiv_right (by decide)
  have hd : HasFDerivAt D (fderiv ℝ D b) (l 0) := h0.symm ▸
    (hD.differentiableAt (by decide)).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ ↦ D (l t) v) (fderiv ℝ D b v v) 0 :=
    (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt 0
      (hd.comp_hasDerivAt 0 (hl 0))
  exact hc.deriv.symm.trans ((hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq hZero).deriv

/-- The actual normalized fourth-order nonlinear shift is uniformly small on
each bounded coefficient set. Pure spring motion is grade two, but its
quadratic term vanishes on the original constant harmonic axis. -/
theorem nativeProfile_uniform_graded_remainder (f : NativeGraphParams → F) {α κ T : ℝ}
    (hf : ContDiffAt ℝ 5 f (α, κ, 0))
    (hAxis : (fun t : ℝ ↦ f (α, κ + t, 0)) =ᶠ[𝓝 0] fun _ ↦ f (α, κ, 0)) :
    ∀ M ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, ∀ z : ℝ × ℝ × ℝ, ‖z‖ ≤ M →
      ‖(g ^ 4)⁻¹ • (f (nativeProfileGradedPath α κ T g z)-f (α, κ, g)-
        fderiv ℝ f (α, κ, g) (nativeProfileGradedPath α κ T g z-(α, κ, g)))‖ ≤ ε := by
  intro M ε hε
  let b : NativeGraphParams := (α, κ, 0)
  let D := fderiv ℝ f
  let H := fderiv ℝ D
  let c := 3 * nativeProfileDarkSpringSlope α κ T
  let vk := nativeGraphBasis 1
  let q (g : ℝ) : NativeGraphParams := (α, κ, g)
  let v (g : ℝ) (z : ℝ × ℝ × ℝ) : NativeGraphParams :=
    (z.1 * g ^ 2-c * z.2.2 * g, z.2.2, z.2.1 * g ^ 2)
  let s (g : ℝ) (p : (ℝ × ℝ × ℝ) × ℝ) := q g + p.2 • (g ^ 2 • v g p.1)
  have hzero : H b vk vk = 0 := by
    apply nativeProfile_hessian_axis_zero f b vk hf
    simpa [b, vk, nativeGraphBasis] using hAxis
  have hScale (g : ℝ) (z : ℝ × ℝ × ℝ) :
      nativeProfileGradedPath α κ T g z-q g = g ^ 2 • v g z := by
    apply Prod.ext
    · change α-c * g * (z.2.2 * g ^ 2) + z.1 * g ^ 4-α = g ^ 2 * (z.1 * g ^ 2-c * z.2.2 * g)
      ring
    · apply Prod.ext
      · change κ + z.2.2 * g ^ 2-κ = g ^ 2 * z.2.2
        ring
      · change g + z.2.1 * g ^ 4-g = g ^ 2 * (z.2.1 * g ^ 2)
        ring
  have hS (p : (ℝ × ℝ × ℝ) × ℝ) : s 0 p = b := by simp [s, q, b]
  have hV (z : ℝ × ℝ × ℝ) : v 0 z = z.2.2 • vk := by
    change (z.1 * 0 ^ 2-c * z.2.2 * 0, z.2.2, z.2.1 * 0 ^ 2) = (z.2.2 * 0, z.2.2 * 1, z.2.2 * 0)
    simp
  have hH : ContinuousAt H b := by
    have hd : ContDiffAt ℝ 4 D b := hf.fderiv_right (by decide)
    exact (hd.fderiv_right (m := 3) (by decide)).continuousAt
  have hK : IsCompact (Metric.closedBall (0 : ℝ × ℝ × ℝ) M ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hU : ∀ᶠ g in 𝓝 0, ∀ p ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) M ×ˢ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 5 f (s g p) ∧ ‖H (s g p) (v g p.1) (v g p.1)‖ ≤ ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro p _
    have hSc : ContinuousAt (fun x : ℝ × ((ℝ × ℝ × ℝ) × ℝ) ↦ s x.1 x.2) (0, p) := by
      unfold s q v
      fun_prop
    have hVc : ContinuousAt (fun x : ℝ × ((ℝ × ℝ × ℝ) × ℝ) ↦ v x.1 x.2.1) (0, p) := by
      unfold v
      fun_prop
    have hSt : Tendsto (fun x : ℝ × ((ℝ × ℝ × ℝ) × ℝ) ↦ s x.1 x.2) (𝓝 (0, p)) (𝓝 b) :=
      hS p ▸ hSc.tendsto
    have hA := hSt.eventually (hf.eventually (by decide))
    have hHC : ContinuousAt (fun x : ℝ × ((ℝ × ℝ × ℝ) × ℝ) ↦ H (s x.1 x.2)) (0, p) := by
      change Tendsto (fun x : ℝ × ((ℝ × ℝ × ℝ) × ℝ) ↦ H (s x.1 x.2)) (𝓝 (0, p)) (𝓝 (H (s 0 p)))
      rw [hS]
      exact hH.tendsto.comp hSt
    have hC := (hHC.clm_apply hVc).clm_apply hVc
    have hT := hC.tendsto
    change Tendsto (fun x : ℝ × ((ℝ × ℝ × ℝ) × ℝ) ↦ H (s x.1 x.2) (v x.1 x.2.1) (v x.1 x.2.1))
      (𝓝 (0, p)) (𝓝 (H (s 0 p) (v 0 p.1) (v 0 p.1))) at hT
    rw [hS, hV] at hT
    simp only [map_smul, smul_apply, hzero, smul_zero] at hT
    filter_upwards [hA, (Metric.tendsto_nhds.mp hT) ε hε] with y hy hnorm
    exact ⟨hy, (by simpa only [dist_zero_right] using hnorm.le)⟩
  filter_upwards [hU.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with g hgU hg z hz
  change 0 < g at hg
  let d := nativeProfileGradedPath α κ T g z-q g
  have hDg : d = g ^ 2 • v g z := hScale g z
  have hSg (t : ℝ) : q g + t • d = s g (z, t) := by rw [hDg]
  have hz' : z ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) M := by simpa [Metric.mem_closedBall,
    dist_zero_right] using hz
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 5 f (q g + t • d) :=
    hSg t ▸ (hgU (z, t) ⟨hz', ht⟩).1
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖H (q g + t • d) d d‖ ≤ ε * g ^ 4 := by
    rw [hSg, hDg]
    simp only [map_smul, smul_apply, smul_smul]
    rw [
      show g ^ 2 * g ^ 2 = g ^ 4 by ring, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
        positivity : 0 ≤ g ^ 4),
      mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hgU (z, t) ⟨hz', ht⟩).2 (by positivity)
  have hR := nativeProfile_linear_remainder_of_directional_hessian f D H (q g) d
    (show 0 ≤ ε * g ^ 4 by positivity)
    (fun t ht ↦ ((hF t ht).differentiableAt (by decide)).hasFDerivAt)
    (fun t ht ↦ (((hF t ht).fderiv_right (m := 4) (by decide)).differentiableAt (by
      decide)).hasFDerivAt) hB
  have hTerm : q g + d = nativeProfileGradedPath α κ T g z := by unfold d; abel
  rw [hTerm] at hR
  change ‖(g ^ 4)⁻¹ • (f (nativeProfileGradedPath α κ T g z)-f (q g)-D (q g) d)‖ ≤ ε
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (g ^ 4)⁻¹), ← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity : 0 < g ^ 4)).2 hR

end C173.Call47

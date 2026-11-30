/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import LeanPool.Hilbert16.Target

/-!
# Smoothness of continuous transverse hitting data

Source: §2.4, line 280 of the source paper; `coord/PROOF_ROUTE.md`, Section 2 item 5.
Node: `G13_SmoothTransverseHit`. This is the local implicit-function step in G13.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- Continuous hitting times and section coordinates of a smooth flight family are smooth
when the time velocity and section tangent are transverse at every hit.

Source: the transverse hitting construction underlying §2.4, line 280, and G09E.
At each input a, apply the smooth implicit function theorem to
f(x,(t,s)) = eta(t,x) - i(s). Its derivative in (t,s) has columns the time velocity
and minus the section tangent. The nonzero determinant makes this two-dimensional
linear map injective, hence bijective and continuously invertible. The implicit solution
is smooth. Continuity of the supplied time and coordinate keeps their graph in the
uniqueness neighborhood; the endpoint identity therefore identifies them with that
implicit solution. Project its two coordinates and repeat at every input. No first-hit
or fixed-point assumption is needed, and no statement about other distant hits is made.
-/
theorem smoothTransverseHit
    (U I : Set ℝ) (hU : IsOpen U) (hI : IsOpen I)
    (ι : ℝ → Hilbert16Target.Plane) (hι : ContDiffOn ℝ ∞ ι I)
    (P τ : ℝ → ℝ) (hP : ContinuousOn P U) (hτ : ContinuousOn τ U)
    (hPI : ∀ x ∈ U, P x ∈ I)
    (η : ℝ → ℝ → Hilbert16Target.Plane)
    (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω)
    (hη : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ η z.1 z.2) Ω)
    (hhit : ∀ x ∈ U, (τ x, x) ∈ Ω)
    (hend : ∀ x ∈ U, η (τ x) x = ι (P x))
    (v : ℝ → Hilbert16Target.Plane)
    (hv : ∀ x ∈ U, HasDerivAt (fun t ↦ η t x) (v x) (τ x))
    (htransverse : ∀ x ∈ U,
      v x 0 * deriv ι (P x) 1 - v x 1 * deriv ι (P x) 0 ≠ 0) :
    ContDiffOn ℝ ∞ P U ∧ ContDiffOn ℝ ∞ τ U := by
  have hlocal : ∀ a ∈ U, ContDiffAt ℝ ∞ P a ∧ ContDiffAt ℝ ∞ τ a := by
    intro a ha
    let b : Hilbert16Target.Plane := ![τ a, P a]
    let f : ℝ × Hilbert16Target.Plane → Hilbert16Target.Plane :=
      fun z ↦ η (z.2 0) z.1 - ι (z.2 1)
    have hi := hι.contDiffAt (hI.mem_nhds (hPI a ha))
    have hf : ContDiffAt ℝ ∞ f (a, b) := by
      have he := hη.contDiffAt (hΩ.mem_nhds (hhit a ha))
      change ContDiffAt ℝ ∞ (fun z : ℝ × Hilbert16Target.Plane ↦
        η (z.2 0) z.1 - ι (z.2 1)) (a, b)
      apply ContDiffAt.sub
      · exact he.comp (a, b)
          (show ContDiffAt ℝ ∞ (fun z : ℝ × Hilbert16Target.Plane ↦ (z.2 0, z.1))
            (a, b) by fun_prop)
      · exact hi.comp (a, b)
          (show ContDiffAt ℝ ∞ (fun z : ℝ × Hilbert16Target.Plane ↦ z.2 1)
            (a, b) by fun_prop)
    let L : Hilbert16Target.Plane →L[ℝ] Hilbert16Target.Plane :=
      (ContinuousLinearMap.proj 0).smulRight (v a) -
        (ContinuousLinearMap.proj 1).smulRight (deriv ι (P a))
    have hL : HasFDerivAt (fun y ↦ f (a, y)) L b := by
      have hid : HasDerivAt ι (deriv ι (b 1)) (b 1) :=
        (hi.differentiableAt (by simp)).hasDerivAt
      convert ((hv a ha).hasFDerivAt.comp b (hasFDerivAt_apply (𝕜 := ℝ) 0 b)).sub
        (hid.hasFDerivAt.comp b (hasFDerivAt_apply (𝕜 := ℝ) 1 b)) using 1
      · rfl
      · ext y j
        simp [L, b, ContinuousLinearMap.smulRight_apply]
    have hLinj : Function.Injective L := by
      apply (LinearMap.ker_eq_bot).mp
      apply LinearMap.ker_eq_bot'.mpr
      intro y hy
      have h0 := congrFun hy 0
      have h1 := congrFun hy 1
      change y 0 * v a 0 - y 1 * deriv ι (P a) 0 = 0 at h0
      change y 0 * v a 1 - y 1 * deriv ι (P a) 1 = 0 at h1
      have hdet := htransverse a ha
      have hy0 : y 0 = 0 := by
        apply (mul_eq_zero.mp (show y 0 *
          (v a 0 * deriv ι (P a) 1 - v a 1 * deriv ι (P a) 0) = 0 by
            linear_combination deriv ι (P a) 1 * h0 - deriv ι (P a) 0 * h1)).resolve_right hdet
      have hy1 : y 1 = 0 := by
        apply (mul_eq_zero.mp (show y 1 *
          (v a 0 * deriv ι (P a) 1 - v a 1 * deriv ι (P a) 0) = 0 by
            linear_combination v a 1 * h0 - v a 0 * h1)).resolve_right hdet
      ext j
      fin_cases j <;> assumption
    have hpartial : (fderiv ℝ f (a, b)).comp
        (ContinuousLinearMap.inr ℝ ℝ Hilbert16Target.Plane) = L := by
      exact ((hf.differentiableAt (by simp)).hasFDerivAt.comp b
        ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))).unique hL
    have hinv : ((fderiv ℝ f (a, b)).comp
        (ContinuousLinearMap.inr ℝ ℝ Hilbert16Target.Plane)).IsInvertible := by
      rw [hpartial]
      exact ⟨(LinearEquiv.ofBijective L.toLinearMap
        ⟨hLinj, LinearMap.injective_iff_surjective.mp hLinj⟩).toContinuousLinearEquiv, rfl⟩
    let ψ := hf.implicitFunction (by simp) hinv
    have hψ : ContDiffAt ℝ ∞ ψ a := hf.contDiffAt_implicitFunction (by simp) hinv
    have hgraph : ContinuousAt (fun x ↦ (x, (![τ x, P x] : Hilbert16Target.Plane))) a := by
      apply continuousAt_id.prodMk
      apply continuousAt_pi.mpr
      intro j
      fin_cases j
      · exact hτ.continuousAt (hU.mem_nhds ha)
      · exact hP.continuousAt (hU.mem_nhds ha)
    have heq : (fun x ↦ (![τ x, P x] : Hilbert16Target.Plane)) =ᶠ[𝓝 a] ψ := by
      have hevent := hgraph (hf.eventually_apply_eq_iff_implicitFunction (by simp) hinv)
      filter_upwards [hevent, hU.mem_nhds ha] with x hx hxU
      apply (hx.mp ?_).symm
      simp [f, b, hend x hxU, hend a ha]
    have hpair := hψ.congr_of_eventuallyEq heq
    exact ⟨by simpa using (contDiffAt_pi.mp hpair) 1, by simpa using (contDiffAt_pi.mp hpair) 0⟩
  exact ⟨fun a ha ↦ (hlocal a ha).1.contDiffWithinAt,
    fun a ha ↦ (hlocal a ha).2.contDiffWithinAt⟩

end Hilbert16

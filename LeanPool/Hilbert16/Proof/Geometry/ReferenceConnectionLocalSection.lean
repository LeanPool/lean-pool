/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.HeteroclinicNoReturn
public import LeanPool.Hilbert16.Proof.Geometry.TransverseCurvesLocalIntersection
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Reference Connection Local Section -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- A regular heteroclinic reference orbit does not revisit its center and crosses a
transverse section only once in a local time/section rectangle.

Source: §2.3 lines 232–250 and PROOF_ROUTE Section 2 items 3–4; agent expansion of the
local geometry implicit in the source. DAG node: G05_ReferenceConnectionLocalSection.

Proof: smoothness on the open field domain makes the vector field locally Lipschitz.
ODE uniqueness therefore identifies two time translates of the reference trajectory
whenever they meet. To justify this globally without global Lipschitz assumptions, on
each compact time interval use a compact neighborhood of the two trajectory images
inside D; local C1 bounds give a Lipschitz bound there. Propagate equality along such
intervals, or use that the equality set is both closed and open. A repeated central
point at nonzero time would consequently make gamma periodic with a positive period.
Along integer multiples of that period its value is gamma(0), while the forward and
backward limits are b and a. Uniqueness of limits implies a=b, a contradiction. Thus
only time zero maps to the central point.

The ODE and smoothness of V imply gamma is C1 near zero: its derivative V(gamma(t)) is
continuous. The section is C1 on its open interval. For F(t,s)=gamma(t)-S(s), the derivative
at (0,0) has columns V(gamma(0)) and -S'(0). The transverse determinant assumption makes
this linear map invertible between two-dimensional real spaces. The C1 inverse function
theorem makes F injective on a neighborhood of (0,0). Choose positive delta and rho whose
product interval lies in that neighborhood and whose section interval lies in the given
section domain. Since F(0,0)=0, any equality gamma(t)=S(s) in this rectangle forces t=s=0.
Neither endpoint hyperbolicity nor a global flow is used. Global crossings away from this
time rectangle are deliberately left to isolatedReferenceSection. -/
theorem referenceConnectionLocalSection
    (D : Set Plane) (hD : IsOpen D) (V : Plane → Plane)
    (hV : ContDiffOn ℝ ∞ V D)
    (a b : Plane) (hab : a ≠ b)
    (γ : ℝ → Plane) (hγ : IsIntegralCurve γ (fun _ ↦ V))
    (hγdomain : ∀ t, γ t ∈ D)
    (hbackward : Tendsto γ atBot (𝓝 a)) (hforward : Tendsto γ atTop (𝓝 b))
    (S : SignedSection) (hcenter : S.parametrization 0 = γ 0)
    (htransverse : (deriv S.parametrization 0) 0 * V (γ 0) 1 -
      (deriv S.parametrization 0) 1 * V (γ 0) 0 ≠ 0) :
    (∀ t : ℝ, γ t = γ 0 → t = 0) ∧
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧
      ∀ t ∈ Ioo (-δ) δ, ∀ s ∈ Ioo (-ρ) ρ,
        γ t = S.parametrization s → t = 0 := by
  constructor
  · exact heteroclinic_no_return hD (hV.of_le (by simp)) hab hγ hγdomain
      hbackward hforward
  · have hγsmooth : ContDiff ℝ 1 γ := by
      apply contDiff_one_iff_deriv.mpr
      refine ⟨fun t ↦ (hγ t).differentiableAt, ?_⟩
      have heq : deriv γ = fun t ↦ V (γ t) := funext (fun t ↦ (hγ t).deriv)
      rw [heq]
      exact hV.continuousOn.comp_continuous hγ.continuous hγdomain
    have hSsmooth : ContDiffAt ℝ 1 S.parametrization 0 :=
      (S.parametrization_smooth.of_le (by simp)).contDiffAt
        (Ioo_mem_nhds (neg_neg_of_pos S.radius_pos) S.radius_pos)
    apply transverseCurves_localIntersection γ S.parametrization
      hγsmooth.contDiffAt hSsmooth hcenter
    simpa only [(hγ 0).deriv] using htransverse

end Hilbert16.SeparatrixGap

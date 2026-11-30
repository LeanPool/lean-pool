/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ConnectionEndpointRays
public import LeanPool.Hilbert16.Proof.Geometry.DividedConnectionField
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness

/-!
# Identifying the ray of a tail through a reference point

Source: §2.3, lines 232–249, and §2.4, lines 265–267 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- A zero-parameter signed divided tail through a reference point has the oriented
reference endpoint ray. Source: §2.3, lines 232–249, expanding the same-ray comparison.

Proof: shift the reference solution by R and reverse time in the outgoing case.
Both curves solve the same smooth autonomous field on the forward half-line and
agree at zero. Continuous endpoint uniqueness identifies them on that half-line.
The endpoint-ray theorem for the embedded reference arc, composed with the signed
time translation, gives the normalized limit. Uniqueness of limits identifies v.
No confinement radius, uniform tail estimate, or choice of nearby tails is needed. -/
theorem separatrixReferenceTailRay {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T) (stable : Bool)
    (R : ℝ) (γ : ℝ → Plane)
    (href : (if stable then D.gamma R else D.gamma (-R)) = γ 0)
    (hγ : ∀ t, 0 ≤ t → γ t ∈ D.domain ∧ HasDerivAt γ
      ((if stable then (1 : ℝ) else -1) • D.dividedField T 0 (γ t)) t)
    (v : Plane)
    (hray : Tendsto (fun t ↦ ‖γ t - (if stable then D.pointPlus else D.pointMinus)‖⁻¹ •
      (γ t - (if stable then D.pointPlus else D.pointMinus))) atTop (𝓝 v)) :
    v = if stable then -(‖deriv D.curve 1‖⁻¹ • deriv D.curve 1)
      else ‖deriv D.curve 0‖⁻¹ • deriv D.curve 0 := by
  let X : Plane → Plane := fun x ↦
    (if stable then (1 : ℝ) else -1) • D.dividedField T 0 x
  let c : ℝ → Plane := fun t ↦ if stable then D.gamma (t + R) else D.gamma (-(t + R))
  have hX : ContDiffOn ℝ 1 X D.domain := by
    have h := (D.dividedField_joint_smooth T hT univ).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x (hx : x ∈ D.domain) ↦ ⟨mem_univ 0, hx⟩)
    exact (h.const_smul (if stable then (1 : ℝ) else -1)).of_le (by simp)
  have hcD (t : ℝ) : c t ∈ D.domain := by
    cases stable <;> exact D.gamma_mem_domain _
  have hc (t : ℝ) : HasDerivAt c (X (c t)) t := by
    have hshift : HasDerivAt (fun t : ℝ ↦ t + R) 1 t := by
      simpa using (hasDerivAt_id t).add_const R
    cases stable
    · simpa [c, X, Function.comp_def] using
        (D.gamma_divided_integralCurve T hT (-(t + R))).scomp t hshift.neg
    · simpa [c, X, Function.comp_def] using
        (D.gamma_divided_integralCurve T hT (t + R)).scomp t hshift
  have heq : EqOn γ c (Ici 0) :=
    continuousEndpointUniqueness D.domain X D.domain_open hX (Ici 0) ordConnected_Ici
      0 (by simp) γ c
      (fun t ht ↦ (hγ t ht).2.continuousAt.continuousWithinAt)
      (fun t _ ↦ (hc t).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hγ t ht).1) (fun t _ ↦ hcD t)
      (fun t ht ↦ (hγ t (interior_subset ht)).2) (fun t _ ↦ hc t)
      (by simpa [c] using href.symm)
  have hevent : γ =ᶠ[atTop] c := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact heq ht
  have hshift : Tendsto (fun t : ℝ ↦ t + R) atTop atTop :=
    tendsto_atTop_add_const_right _ R tendsto_id
  have hcRay : Tendsto
      (fun t ↦ ‖c t - (if stable then D.pointPlus else D.pointMinus)‖⁻¹ •
        (c t - (if stable then D.pointPlus else D.pointMinus))) atTop
      (𝓝 (if stable then -(‖deriv D.curve 1‖⁻¹ • deriv D.curve 1)
        else ‖deriv D.curve 0‖⁻¹ • deriv D.curve 0)) := by
    cases stable
    · simpa [c, pointMinus, Function.comp_def] using
        (D.gamma_endpoint_ray (Or.inl rfl) D.gamma_atBot).comp
          (tendsto_neg_atTop_atBot.comp hshift)
    · simpa [c, pointPlus, Function.comp_def] using
        (D.gamma_endpoint_ray (Or.inr rfl) D.gamma_atTop).comp hshift
  apply tendsto_nhds_unique hray
  apply hcRay.congr'
  filter_upwards [hevent] with t ht
  rw [ht]

end Hilbert16.Melnikov

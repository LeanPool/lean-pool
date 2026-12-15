/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.LinearVariationZero
public import LeanPool.Hilbert16.Proof.Analysis.SmoothFlowVariation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Transverse Flow Differential -/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Transversality propagates along a smooth family of actual autonomous trajectories.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. This is an agent expansion of the
variational-equation argument for regular passages, with physical time unchanged.

Proof: put c(t)=Ψ(0,t,0), T(t)=X(0,c(t)), and R(t)=∂r Ψ(0,t,0).
The smoothness and ODE hypotheses imply T'=A T and R'=A R, where
A(t)=D_z X(0,c(t)). For R this follows by commuting the time and section
derivatives on the open solution domain; for T it is the chain rule. The
initial identity on the open slice of V gives R(0)=σ'(0) and c(0)=σ(0).
Consequently Δ(t)=T₁(t)R₂(t)-T₂(t)R₁(t) satisfies Δ'=tr(A)Δ and
Δ(0) is the stated nonzero transverse determinant. On the connected time
interval, the integrating factor gives
Δ(t)=Δ(0) exp(∫ u in 0..t, tr(A(u))). The integral exists on each compact
segment because A is continuous there. For a direct application of the global
FTC, extend tr(A) from a slightly larger closed segment inside J by clamping
the argument to that segment. The derivative of Δ times the exponential of
the negative primitive is zero; the mean value theorem makes it constant
between zero and t, in either order. Thus Δ(t) never vanishes, including
at negative times. The two columns T(t),R(t) give an invertible continuous
linear map B_t on the plane. Differentiating H(p,t,r)=(p,Ψ(p,t,r)) gives
(v,w) ↦ (v,C_t(v)+B_t(w)); its inverse is
(v,z) ↦ (v,B_t⁻¹(z-C_t(v))). These maps are continuous and linear, and their
two compositions are the identity. This proves the claimed derivative.
Only the openness of V around (0,0) is used, not a product decomposition,
and no injectivity of the reference trajectory or section is required.
-/
theorem transverseFlowDifferential
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (Ω : Set (Q × (ℝ × ℝ))) (X : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ X z.1 z.2) Ω)
    (V : Set (Q × ℝ)) (J : Set ℝ) (hV : IsOpen V) (hJ : IsOpen J)
    (h0V : (0, 0) ∈ V) (h0J : 0 ∈ J) (hconn : OrdConnected J)
    (Ψ : Q → ℝ → ℝ → ℝ × ℝ) (σ : ℝ → ℝ × ℝ)
    (hΨ : ContDiffOn ℝ ∞
      (fun z : Q × (ℝ × ℝ) ↦ (z.1, Ψ z.1 z.2.1 z.2.2))
      {z | (z.1, z.2.2) ∈ V ∧ z.2.1 ∈ J})
    (hbase : ∀ r, (0, r) ∈ V → Ψ 0 0 r = σ r)
    (hode : ∀ p t r, (p, r) ∈ V → t ∈ J →
      HasDerivAt (fun u ↦ Ψ p u r) (X p (Ψ p t r)) t ∧ (p, Ψ p t r) ∈ Ω)
    (htransverse : (X 0 (σ 0)).1 * (deriv σ 0).2 -
      (X 0 (σ 0)).2 * (deriv σ 0).1 ≠ 0) :
    ∀ t ∈ J, ∃ L : (Q × (ℝ × ℝ)) ≃L[ℝ] (Q × (ℝ × ℝ)),
      HasFDerivAt (fun z : Q × (ℝ × ℝ) ↦ (z.1, Ψ z.1 z.2.1 z.2.2))
        (L : (Q × (ℝ × ℝ)) →L[ℝ] (Q × (ℝ × ℝ))) (0, t, 0) := by
  -- Transport the kernel of the differential by the homogeneous variational ODE.
  -- Forward/backward uniqueness replaces the equivalent integrating-factor argument.
  let S : Set (ℝ × ℝ) := {z | (0, z.2) ∈ V ∧ z.1 ∈ J}
  let O : Set (ℝ × ℝ) := {z | (0, z) ∈ Ω}
  let F : (ℝ × ℝ) → (ℝ × ℝ) := fun z ↦ Ψ 0 z.1 z.2
  let H : Q × (ℝ × ℝ) → Q × (ℝ × ℝ) := fun z ↦ (z.1, Ψ z.1 z.2.1 z.2.2)
  let D₀ : Set (Q × (ℝ × ℝ)) := {z | (z.1, z.2.2) ∈ V ∧ z.2.1 ∈ J}
  have hS : IsOpen S :=
    (hV.preimage (continuous_const.prodMk continuous_snd)).inter
      (hJ.preimage continuous_fst)
  have hO : IsOpen O := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hD₀ : IsOpen D₀ :=
    (hV.preimage (continuous_fst.prodMk continuous_snd.snd)).inter
      (hJ.preimage continuous_snd.fst)
  have hF : ContDiffOn ℝ ∞ F S :=
    hΨ.snd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz ↦ hz)
  have hX₀ : ContDiffOn ℝ ∞ (X 0) O :=
    hX.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz ↦ hz)
  have hmaps : MapsTo F S O := fun z hz ↦ (hode 0 z.1 z.2 hz.1 hz.2).2
  have hode₀ : ∀ z ∈ S, HasDerivAt (fun u ↦ F (u, z.2)) (X 0 (F z)) z.1 :=
    fun z hz ↦ (hode 0 z.1 z.2 hz.1 hz.2).1
  have haxis : ∀ t ∈ J, (t, 0) ∈ S := fun _ ht ↦ ⟨h0V, ht⟩
  let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t ↦ fderiv ℝ (X 0) (F (t, 0))
  have hA : ContinuousOn A J := by
    intro t ht
    have hFt := hF.contDiffAt (hS.mem_nhds (haxis t ht))
    have hXt := hX₀.contDiffAt (hO.mem_nhds (hmaps (haxis t ht)))
    have hc : ContinuousAt (fun u : ℝ ↦ F (u, 0)) t :=
      hFt.continuousAt.comp (f := fun u : ℝ ↦ (u, 0))
        (continuousAt_id.prodMk continuousAt_const)
    exact ((hXt.fderiv_right (m := 0) (by simp)).continuousAt.comp
      (f := fun u : ℝ ↦ F (u, 0)) hc).continuousWithinAt
  have hvar : ∀ w t, t ∈ J →
      HasDerivAt (fun u ↦ fderiv ℝ F (u, 0) w)
        (A t (fderiv ℝ F (t, 0) w)) t := by
    intro w t ht
    exact smoothFlowVariation S O hS hO F (X 0) hF hX₀ hmaps hode₀
      (t, 0) (haxis t ht) w
  have hFzero := (hF.contDiffAt (hS.mem_nhds (haxis 0 h0J))).differentiableAt
    (by simp)
  have hcol₁ : fderiv ℝ F (0, 0) (1, 0) = X 0 (σ 0) := by
    have hc : HasDerivAt (fun u ↦ F (u, 0)) (fderiv ℝ F (0, 0) (1, 0)) 0 :=
      hFzero.hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ ↦ (u, 0)) 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ)))
    have he := hc.unique (hode₀ (0, 0) (haxis 0 h0J))
    simpa only [F, hbase 0 h0V] using he
  have hcol₂ : fderiv ℝ F (0, 0) (0, 1) = deriv σ 0 := by
    have heq : (fun r ↦ F (0, r)) =ᶠ[nhds 0] σ := by
      have hnear : ∀ᶠ r in nhds (0 : ℝ), (0, r) ∈ V :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hV.mem_nhds h0V)
      filter_upwards [hnear] with r hr using hbase r hr
    have hc := hFzero.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
    exact (hc.congr_of_eventuallyEq heq.symm).deriv.symm
  have hinit : ∀ w, fderiv ℝ F (0, 0) w = 0 → w = 0 := by
    intro w hw
    have hsplit : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    have hexp : fderiv ℝ F (0, 0) w = w.1 • X 0 (σ 0) + w.2 • deriv σ 0 := by
      calc
        _ = fderiv ℝ F (0, 0) (w.1 • (1, 0) + w.2 • (0, 1)) :=
          congrArg (fderiv ℝ F (0, 0)) hsplit
        _ = _ := by rw [map_add, map_smul, map_smul, hcol₁, hcol₂]
    rw [hexp] at hw
    have hx := congrArg Prod.fst hw
    have hy := congrArg Prod.snd hw
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hx hy
    have hx₀ : ((X 0 (σ 0)).1 * (deriv σ 0).2 -
        (X 0 (σ 0)).2 * (deriv σ 0).1) * w.1 = 0 := by
      linear_combination (deriv σ 0).2 * hx - (deriv σ 0).1 * hy
    have hy₀ : ((X 0 (σ 0)).1 * (deriv σ 0).2 -
        (X 0 (σ 0)).2 * (deriv σ 0).1) * w.2 = 0 := by
      linear_combination (X 0 (σ 0)).1 * hy - (X 0 (σ 0)).2 * hx
    exact Prod.ext ((mul_eq_zero.mp hx₀).resolve_left htransverse)
      ((mul_eq_zero.mp hy₀).resolve_left htransverse)
  intro t ht
  have hpoint : (0, t, 0) ∈ D₀ := ⟨h0V, ht⟩
  have hHt : DifferentiableAt ℝ H (0, t, 0) :=
    (hΨ.contDiffAt (hD₀.mem_nhds hpoint)).differentiableAt (by simp)
  let D := fderiv ℝ H (0, t, 0)
  have hfirst : ∀ v, (D v).1 = v.1 := by
    intro v
    have he := hHt.hasFDerivAt.fst.unique hasFDerivAt_fst
    exact congrArg (fun L : (Q × (ℝ × ℝ)) →L[ℝ] Q ↦ L v) he
  have hsecond : ∀ w, (D (0, w)).2 = fderiv ℝ F (t, 0) w := by
    intro w
    have hc := hHt.hasFDerivAt.snd.comp (t, 0)
      (ContinuousLinearMap.inr ℝ Q (ℝ × ℝ)).hasFDerivAt
    have he := hc.unique ((hF.contDiffAt (hS.mem_nhds (haxis t ht))).differentiableAt
      (by simp)).hasFDerivAt
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L w) he
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨p, w⟩ hv
    have hp : p = 0 := by
      simpa only [hv, Prod.fst_zero] using (hfirst (p, w)).symm
    subst p
    have hw : fderiv ℝ F (t, 0) w = 0 := by rw [← hsecond, hv]; rfl
    have hw₀ := linearVariationZero J hconn A hA
      (fun u ↦ fderiv ℝ F (u, 0) w) (hvar w) ht h0J hw
    simp only [hinit w hw₀, Prod.mk_zero_zero]
  let e : (Q × (ℝ × ℝ)) ≃L[ℝ] (Q × (ℝ × ℝ)) :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
  exact ⟨e, hHt.hasFDerivAt⟩

end Hilbert16

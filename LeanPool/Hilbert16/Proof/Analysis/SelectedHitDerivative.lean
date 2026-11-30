/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.TransverseFlowDifferential

/-!
# Nonzero derivative of a selected passage coordinate

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274.
This uses the variational differential of the actual flow, without a reverse passage.
-/

@[expose] public section

open Set
open scoped ContDiff Topology

namespace Hilbert16

/-- A smooth selected hit between transverse sections has nonzero scalar derivative at
the reference input.

Source: source §2.4, lines 269–274; local-passage construction steps 5–7, implemented
through the equivalent variational argument. Translate parameters so the base parameter
is zero. The transverse-flow differential theorem makes the augmented map
(p,t,x) ↦ (p,c(p,x,t)) have invertible derivative at the reference endpoint. Differentiate
the selected-hit identity along x, including the time derivative τₓ. If uₓ were zero,
the image of (0,τₓ,1) under this invertible derivative would be zero. Its third input
coordinate is one, a contradiction. This proof permits self-overlapping trajectories.
-/
theorem selectedHitDerivative
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (p₀ : Q) (Ω : Set (Q × (ℝ × ℝ))) (X : Q → (ℝ × ℝ) → (ℝ × ℝ))
    (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ X z.1 z.2) Ω)
    (A : Set (Q × ℝ)) (J : Set ℝ) (hA : IsOpen A) (hJ : IsOpen J)
    (hpA : (p₀, 0) ∈ A) (h0J : 0 ∈ J) (hconn : OrdConnected J)
    (c : Q → ℝ → ℝ → ℝ × ℝ) (i o : Q → ℝ → ℝ × ℝ)
    (hc : ContDiffOn ℝ ∞ (fun z : (Q × ℝ) × ℝ ↦ c z.1.1 z.1.2 z.2) (A ×ˢ J))
    (hinit : ∀ x, (p₀, x) ∈ A → c p₀ x 0 = i p₀ x)
    (hode : ∀ z ∈ A, ∀ t ∈ J,
      HasDerivAt (c z.1 z.2) (X z.1 (c z.1 z.2 t)) t ∧ (z.1, c z.1 z.2 t) ∈ Ω)
    (htrans : (deriv (i p₀) 0).1 * (X p₀ (i p₀ 0)).2 -
      (deriv (i p₀) 0).2 * (X p₀ (i p₀ 0)).1 ≠ 0)
    (B : Set (Q × ℝ)) (hB : IsOpen B) (hpB : (p₀, 0) ∈ B)
    (τ u : Q → ℝ → ℝ) (T : ℝ) (hTJ : T ∈ J)
    (hτ : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ τ z.1 z.2) B)
    (hu : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ u z.1 z.2) B)
    (hτ₀ : τ p₀ 0 = T) (hu₀ : u p₀ 0 = 0)
    (ho : DifferentiableAt ℝ (o p₀) 0)
    (hhit : ∀ z ∈ B, c z.1 z.2 (τ z.1 z.2) = o z.1 (u z.1 z.2)) :
    deriv (u p₀) 0 ≠ 0 := by
  let Ω' : Set (Q × (ℝ × ℝ)) := {z | (p₀ + z.1, z.2) ∈ Ω}
  let X' : Q → (ℝ × ℝ) → (ℝ × ℝ) := fun p z ↦ X (p₀ + p) z
  let A' : Set (Q × ℝ) := {z | (p₀ + z.1, z.2) ∈ A}
  let Ψ : Q → ℝ → ℝ → ℝ × ℝ := fun p t x ↦ c (p₀ + p) x t
  have hΩ' : IsOpen Ω' := hΩ.preimage
    ((continuous_const.add continuous_fst).prodMk continuous_snd)
  have hX' : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ X' z.1 z.2) Ω' :=
    hX.comp ((contDiffOn_const.add contDiffOn_fst).prodMk contDiffOn_snd)
      (fun _ hz ↦ hz)
  have hA' : IsOpen A' := hA.preimage
    ((continuous_const.add continuous_fst).prodMk continuous_snd)
  have hpA' : (0, 0) ∈ A' := by simpa [A'] using hpA
  have hΨ : ContDiffOn ℝ ∞
      (fun z : Q × (ℝ × ℝ) ↦ (z.1, Ψ z.1 z.2.1 z.2.2))
      {z | (z.1, z.2.2) ∈ A' ∧ z.2.1 ∈ J} :=
    contDiffOn_fst.prodMk (hc.comp
      (((contDiffOn_const.add contDiffOn_fst).prodMk contDiffOn_snd.snd).prodMk
        contDiffOn_snd.fst) (fun _ hz ↦ hz))
  obtain ⟨L, hL⟩ := transverseFlowDifferential Ω' X' hΩ' hX' A' J hA' hJ hpA'
    h0J hconn Ψ (i p₀) hΨ
    (fun x hx ↦ by simpa [Ψ] using hinit x (by simpa [A'] using hx))
    (fun p t x hx ht ↦ hode (p₀ + p, x) hx t ht)
    (by
      dsimp [X']
      rw [add_zero]
      intro h
      apply htrans
      nlinarith) T hTJ
  have hτslice : HasDerivAt (τ p₀) (deriv (τ p₀) 0) 0 :=
    (((hτ.contDiffAt (hB.mem_nhds hpB)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
  have huslice : HasDerivAt (u p₀) (deriv (u p₀) 0) 0 :=
    (((hu.contDiffAt (hB.mem_nhds hpB)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
  intro hzero
  have hcurve : HasDerivAt (fun x ↦ ((0 : Q), τ p₀ x, x))
      (0, deriv (τ p₀) 0, 1) 0 :=
    (hasDerivAt_const 0 (0 : Q)).prodMk (hτslice.prodMk (hasDerivAt_id 0))
  have hL' : HasFDerivAt (fun z : Q × (ℝ × ℝ) ↦ (z.1, Ψ z.1 z.2.1 z.2.2))
      (L : _ →L[ℝ] _) (0, τ p₀ 0, 0) := by simpa only [hτ₀] using hL
  have hleft := hL'.comp_hasDerivAt (0 : ℝ) hcurve
  have hright : HasDerivAt (fun x ↦ ((0 : Q), o p₀ (u p₀ x))) 0 0 := by
    have ho' : HasFDerivAt (o p₀) (fderiv ℝ (o p₀) 0) (u p₀ 0) := by
      simpa only [hu₀] using ho.hasFDerivAt
    convert (hasDerivAt_const (0 : ℝ) (0 : Q)).prodMk
      (ho'.comp_hasDerivAt 0 huslice) using 1 <;> simp [hzero, Prod.zero_eq_mk]
  have heq : (fun x ↦ ((0 : Q), Ψ 0 (τ p₀ x) x)) =ᶠ[𝓝 0]
      (fun x ↦ ((0 : Q), o p₀ (u p₀ x))) := by
    have hmem : ∀ᶠ x in 𝓝 (0 : ℝ), (p₀, x) ∈ B :=
      (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (hB.mem_nhds hpB)
    filter_upwards [hmem] with x hx
    simpa only [Ψ, add_zero] using congrArg (Prod.mk (0 : Q)) (hhit (p₀, x) hx)
  have hkernel : L (0, deriv (τ p₀) 0, 1) = 0 :=
    hleft.unique (hright.congr_of_eventuallyEq heq)
  have hbad := congrArg (fun z : Q × (ℝ × ℝ) ↦ z.2.2)
    (L.injective (hkernel.trans L.map_zero.symm))
  exact one_ne_zero hbad

end Hilbert16

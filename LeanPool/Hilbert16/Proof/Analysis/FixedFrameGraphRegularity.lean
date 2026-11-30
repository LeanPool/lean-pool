/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameStableGraph
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness

/-!
# Nonvanishing radial velocity on a punctured stable graph

Source: §2.3, lines 232–249, and §2.4, lines 265–267; the finite continuation
along a fixed-frame stable graph in PROOF_ROUTE Section 2 items 3–4.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- Every nonzero point of a fixed-frame stable graph has nonzero radial velocity.
Source: the stable-manifold continuation step of §2.3–§2.4.

If the radial velocity vanished, differentiating the locally invariant graph identity
would make the full velocity vanish. The graph's orbit would then agree with the constant
orbit by uniqueness on the whole forward half-line. Its convergence to zero would force
its initial radial coordinate to be zero. Work in the two-dimensional pulled-back domain,
so no finite-dimensional hypothesis on the ambient state space is needed. -/
theorem FixedFrameStableGraphData.radial_velocity_ne_zero
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {X : Q → E → E} {p : E} {L : (ℝ × ℝ) ≃L[ℝ] E}
    {W : Set Q} {a r : ℝ} {g : Q → ℝ → ℝ}
    (G : FixedFrameStableGraphData Ω X p L W a r g)
    (A : Set E) (hA : IsOpen A) (hΩA : Ω ⊆ A)
    (q : Q) (hq : q ∈ W) (hX : ContDiffOn ℝ 1 (X q) A)
    (b : ℝ) (hb : b ∈ Ioo (-a) a) (hbn : b ≠ 0) :
    (L.symm (X q (p + L (b, g q b)))).1 ≠ 0 := by
  let Y : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ L.symm (X q (p + L z))
  let O : Set (ℝ × ℝ) := {z | p + L z ∈ A}
  have hO : IsOpen O := hA.preimage (continuous_const.add L.continuous)
  have hY : ContDiffOn ℝ 1 Y O :=
    L.symm.contDiff.comp_contDiffOn (hX.comp
      (contDiff_const.add L.contDiff).contDiffOn (fun _ hz ↦ hz))
  obtain ⟨δ, γ, hδ, hγ0, hγ, hlim⟩ := G.orbit q hq b hb
  have ht0 : (0 : ℝ) ∈ Ioi (-δ) := by simpa using hδ
  have hd0 : HasDerivAt γ (Y (b, g q b)) 0 := by
    simpa only [hγ0] using (hγ 0 ht0).2
  have hcurve : IsIntegralCurveAt γ (fun _ z ↦ Y z) 0 := by
    filter_upwards [Ioi_mem_nhds ht0] with t ht
    exact (hγ t ht).2
  have hinv := G.invariant q hq b hb γ hγ0 hcurve
  intro hrad
  have hfirst : HasDerivAt (fun t ↦ (γ t).1) 0 0 := by
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd0
    change HasDerivAt (fun t ↦ (γ t).1) (Y (b, g q b)).1 0 at hd
    simpa only [Y, hrad] using hd
  have hg : DifferentiableAt ℝ (g q) b :=
    ((G.smooth.contDiffAt ((G.parameter_open.prod isOpen_Ioo).mem_nhds ⟨hq, hb⟩)).comp b
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hgb : DifferentiableAt ℝ (g q) (γ 0).1 := by simpa only [hγ0] using hg
  have hpair : HasDerivAt (fun t ↦ ((γ t).1, g q (γ t).1)) 0 0 := by
    simpa only [mul_zero, ← Prod.zero_eq_mk, Function.comp_def] using
      hfirst.prodMk (hgb.hasDerivAt.comp 0 hfirst)
  have heq : γ =ᶠ[𝓝 0] (fun t ↦ ((γ t).1, g q (γ t).1)) := by
    filter_upwards [hinv] with t ht
    exact Prod.ext rfl ht.2.2
  have hzero : Y (b, g q b) = 0 := hd0.unique (hpair.congr_of_eventuallyEq heq)
  have hder (t : ℝ) (ht : 0 ≤ t) : HasDerivAt γ (Y (γ t)) t :=
    (hγ t (by change -δ < t; linarith)).2
  have hγO (t : ℝ) (ht : 0 ≤ t) : γ t ∈ O :=
    hΩA (G.domain q hq _ (hγ t (by change -δ < t; linarith)).1)
  have hbO : (b, g q b) ∈ O := hΩA (G.domain q hq _ (G.graph_ball q hq b hb))
  have hconst : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (b, g q b))
      (Y (b, g q b)) t := by
    intro t
    rw [hzero]
    exact hasDerivAt_const t _
  have hsame : EqOn γ (fun _ ↦ (b, g q b)) (Ici 0) :=
    continuousEndpointUniqueness O Y hO hY (Ici 0) ordConnected_Ici 0 self_mem_Ici
      γ (fun _ ↦ (b, g q b))
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
      continuousOn_const hγO (fun _ _ ↦ hbO)
      (fun t ht ↦ hder t (interior_subset ht))
      (fun t _ ↦ hconst t) hγ0
  have htail : γ =ᶠ[atTop] (fun _ ↦ (b, g q b)) :=
    (eventually_ge_atTop 0).mono (fun t ht ↦ hsame ht)
  have hbzero : (b, g q b) = (0 : ℝ × ℝ) :=
    tendsto_nhds_unique tendsto_const_nhds (hlim.congr' htail)
  exact hbn (congrArg Prod.fst hbzero)

end Hilbert16

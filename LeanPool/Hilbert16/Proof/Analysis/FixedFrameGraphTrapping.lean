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
# Forward trapping after entry into a fixed-frame stable graph

Source: §2.3, lines 232–249; PROOF_ROUTE Section 2 items 3–4.
The graph may be constructed in a smaller domain than the ambient ODE domain.
Uniqueness transfers its forward confinement to any actual orbit through it.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- An actual orbit through a stable graph point stays in the graph's state domain
at all later times. Source: the endpoint stable-manifold step of §2.3, lines 232–249.
Take the graph's forward orbit, translate time and push it through the affine frame.
Both curves solve the same smooth ambient ODE. Interval uniqueness identifies them
on the whole forward half-line, so the constructed curve's confinement transfers.
The other curve is assumed only to stay in the larger ambient domain. -/
theorem FixedFrameStableGraphData.forward_mem_of_mem_graph
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {X : Q → E → E} {p : E} {L : (ℝ × ℝ) ≃L[ℝ] E}
    {W : Set Q} {a r : ℝ} {g : Q → ℝ → ℝ}
    (G : FixedFrameStableGraphData Ω X p L W a r g)
    (A : Set E) (hA : IsOpen A) (hΩA : Ω ⊆ A)
    (q : Q) (hq : q ∈ W) (hX : ContDiffOn ℝ 1 (X q) A)
    (γ : ℝ → E) (R : ℝ)
    (hγ : ∀ t, R ≤ t → HasDerivAt γ (X q (γ t)) t)
    (hγA : ∀ t, R ≤ t → γ t ∈ A)
    (b : ℝ) (hb : b ∈ Ioo (-a) a) (hinit : γ R = p + L (b, g q b)) :
    ∀ t, R ≤ t → γ t ∈ Ω := by
  obtain ⟨δ, ζ, hδ, hζ0, hζ, _⟩ := G.orbit q hq b hb
  let f : ℝ → E := fun t ↦ p + L (ζ (t - R))
  have hshift (t : ℝ) (ht : R ≤ t) : t - R ∈ Ioi (-δ) := by
    change -δ < t - R
    linarith
  have hfΩ (t : ℝ) (ht : R ≤ t) : f t ∈ Ω :=
    G.domain q hq _ (hζ (t - R) (hshift t ht)).1
  have hf (t : ℝ) (ht : R ≤ t) : HasDerivAt f (X q (f t)) t := by
    have hd := (hζ (t - R) (hshift t ht)).2.scomp t
      ((hasDerivAt_id t).sub_const R)
    have he := (L.hasFDerivAt.comp_hasDerivAt t hd).const_add p
    simpa only [f, Function.comp_def, id_eq, one_smul,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using he
  have heq : EqOn γ f (Ici R) := continuousEndpointUniqueness A (X q) hA hX
    (Ici R) ordConnected_Ici R self_mem_Ici γ f
    (fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    hγA (fun t ht ↦ hΩA (hfΩ t ht))
    (fun t ht ↦ hγ t (interior_subset ht))
    (fun t ht ↦ hf t (interior_subset ht))
    (by simpa [f, hζ0] using hinit)
  intro t ht
  rw [heq ht]
  exact hfΩ t ht

end Hilbert16

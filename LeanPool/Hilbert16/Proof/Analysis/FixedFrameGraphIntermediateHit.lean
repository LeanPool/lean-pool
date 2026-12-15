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
# Intermediate radial hits on a fixed-frame stable graph

Source: §2.3, lines 232–249; §2.4, lines 265–267, of
`Hilbert16_PowerLowerBound_Proof.tex`; the finite graph continuation step.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- An actual forward orbit through a graph point reaches every strictly intermediate
radial value between its initial value and zero, at the corresponding graph point.
Source: the finite graph continuation in §2.3–§2.4.

Take the confined convergent orbit supplied by the graph record. Its continuous first
coordinate tends to zero, so the intermediate value theorem gives a positive hitting
time. Shift the confined tail to that time; the confinement characterization identifies
its second coordinate. Uniqueness in the ambient smooth ODE identifies this constructed
orbit with the supplied actual orbit. No sign of the scalar velocity, diagonal jet,
uniform convergence in parameters, or monotonicity of the radial coordinate is assumed.
-/
theorem FixedFrameStableGraphData.forward_intermediate_hit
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
    (b : ℝ) (hb : b ∈ Ioo (-a) a) (hinit : γ R = p + L (b, g q b))
    (c : ℝ) (hc : (0 < c ∧ c < b) ∨ (b < c ∧ c < 0)) :
    ∃ t : ℝ, R < t ∧ γ t = p + L (c, g q c) := by
  obtain ⟨δ, ζ, hδ, hζ0, hζ, hlim⟩ := G.orbit q hq b hb
  have htime (t : ℝ) (ht : 0 ≤ t) : t ∈ Ioi (-δ) := by
    change -δ < t
    linarith
  have hcont : ContinuousOn (fun t ↦ (ζ t).1) (Ici 0) := by
    intro t ht
    exact ((hζ t (htime t ht)).2.continuousAt.fst).continuousWithinAt
  have hlimfst : Tendsto (fun t ↦ (ζ t).1) atTop (𝓝 (0 : ℝ)) :=
    (continuous_fst.tendsto 0).comp hlim
  have htail : atTop ≤ 𝓟 (Ici (0 : ℝ)) :=
    le_principal_iff.mpr (eventually_ge_atTop 0)
  have hhit : ∃ u ∈ Ici (0 : ℝ), (ζ u).1 = c := by
    rcases hc with hc | hc
    · apply isPreconnected_Ici.intermediate_value_Ioc self_mem_Ici htail hcont hlimfst
      simpa only [hζ0] using (show c ∈ Ioc 0 b from ⟨hc.1, hc.2.le⟩)
    · apply isPreconnected_Ici.intermediate_value_Ico self_mem_Ici htail hcont hlimfst
      simpa only [hζ0] using (show c ∈ Ico b 0 from ⟨hc.1.le, hc.2⟩)
  obtain ⟨u, hu, huc⟩ := hhit
  have hcb : c ≠ b := by
    rcases hc with hc | hc
    · exact ne_of_lt hc.2
    · exact ne_of_gt hc.1
  have hu0 : 0 < u := lt_of_le_of_ne hu (by
    intro heq
    subst u
    exact hcb (by simpa only [hζ0] using huc.symm))
  have hca : c ∈ Ioo (-a) a := by
    rcases hc with hc | hc <;> constructor <;> linarith [G.radius_pos, hb.1, hb.2]
  have hcurve : IsIntegralCurveOn (fun s ↦ ζ (s + u))
      (fun _ z ↦ L.symm (X q (p + L z))) (Ici 0) := by
    intro s hs
    change 0 ≤ s at hs
    have hd := (hζ (s + u) (htime _ (by linarith))).2.scomp s
      ((hasDerivAt_id s).add_const u)
    simpa only [Function.comp_def, id_eq, one_smul] using hd.hasDerivWithinAt (s := Ici 0)
  have hgraph : (ζ u).2 = g q c := by
    have hh := G.confined q hq (fun s ↦ ζ (s + u)) hcurve
      (fun s hs ↦ (hζ (s + u) (htime _ (add_nonneg hs hu))).1)
      (by simpa only [zero_add, huc] using hca)
    simpa only [zero_add, huc] using hh
  let f : ℝ → E := fun t ↦ p + L (ζ (t - R))
  have hf (t : ℝ) (ht : R ≤ t) : HasDerivAt f (X q (f t)) t := by
    have hd := (hζ (t - R) (htime _ (sub_nonneg.mpr ht))).2.scomp t
      ((hasDerivAt_id t).sub_const R)
    have he := (L.hasFDerivAt.comp_hasDerivAt t hd).const_add p
    simpa only [f, Function.comp_def, id_eq, one_smul,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using he
  have hfA (t : ℝ) (ht : R ≤ t) : f t ∈ A :=
    hΩA (G.domain q hq _ (hζ (t - R) (htime _ (sub_nonneg.mpr ht))).1)
  have heq : EqOn γ f (Ici R) := continuousEndpointUniqueness A (X q) hA hX
    (Ici R) ordConnected_Ici R self_mem_Ici γ f
    (fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    hγA hfA
    (fun t ht ↦ hγ t (interior_subset ht))
    (fun t ht ↦ hf t (interior_subset ht))
    (by simpa [f, hζ0] using hinit)
  refine ⟨R + u, by linarith, ?_⟩
  rw [heq (by change R ≤ R + u; linarith)]
  dsimp [f]
  rw [add_sub_cancel_left, show ζ u = (c, g q c) from Prod.ext huc hgraph]

end Hilbert16

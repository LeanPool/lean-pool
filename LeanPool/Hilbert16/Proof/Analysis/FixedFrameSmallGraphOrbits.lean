/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameStableGraph

/-!
# Small confined orbits on a prescribed stable graph

Source: §2.3, lines 232–249, and §2.4, lines 265–267. This supplies the small
auxiliary graph and its identification with the prescribed graph in the endpoint
continuation argument. The chosen state neighborhood may avoid a whole section.+-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- In any open neighborhood of the saddle, all sufficiently small points of a
prescribed stable graph have forward orbits staying in that neighborhood, uniformly
over a parameter neighborhood. Source: the stable-manifold step of §2.3–§2.4.

Intersect the requested neighborhood with the affine ball of the prescribed graph.
Construct a second fixed-frame graph in this open domain. Restrict to the intersection
of the two parameter neighborhoods and radial intervals. Its forward orbits lie in
the original affine ball, so the original confinement characterization identifies
their initial points with the original graph. The new domain condition gives the
requested smallness for every forward time, without any uniform-limit inference.
-/
theorem FixedFrameStableGraphData.small_forward_orbits
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {X : Q → E → E} {p : E} {L : (ℝ × ℝ) ≃L[ℝ] E}
    {W : Set Q} {a r : ℝ} {g : Q → ℝ → ℝ}
    (G : FixedFrameStableGraphData Ω X p L W a r g)
    (A : Set E)
    (hX : ContDiffOn ℝ ∞ (fun z : Q × E ↦ X z.1 z.2) (univ ×ˢ A))
    (hzero : ∀ q, X q p = 0)
    (mu lam : ℝ) (hmu : 0 < mu) (hlam : 0 < lam)
    (hdiag : ∀ (q : Q) (z : ℝ × ℝ),
      fderiv ℝ (X q) p (L z) = L (-mu * z.1, lam * z.2))
    (O : Set E) (hO : IsOpen O) (hpO : p ∈ O) (hOA : O ⊆ A) :
    ∃ (V : Set Q) (d : ℝ), IsOpen V ∧ (0 : Q) ∈ V ∧ V ⊆ W ∧
      0 < d ∧ d ≤ a ∧ ∀ q ∈ V, ∀ b ∈ Ioo (-d) d,
        ∃ (δ : ℝ) (γ : ℝ → ℝ × ℝ), 0 < δ ∧ γ 0 = (b, g q b) ∧
          (∀ t ∈ Ioi (-δ), p + L (γ t) ∈ O ∧
            γ t ∈ Metric.ball 0 r ∧
            HasDerivAt γ (L.symm (X q (p + L (γ t)))) t) ∧
          Tendsto γ atTop (𝓝 0) := by
  let O' : Set E := O ∩ {x | L.symm (x - p) ∈ Metric.ball 0 r}
  have hO' : IsOpen O' := hO.inter (Metric.isOpen_ball.preimage
    (L.symm.continuous.comp (continuous_id.sub continuous_const)))
  have hpO' : p ∈ O' := ⟨hpO, by simpa using Metric.mem_ball_self (x := (0 : ℝ × ℝ)) G.ball_pos⟩
  have hO'A : O' ⊆ A := fun _ hx ↦ hOA hx.1
  obtain ⟨W', a', r', g', G'⟩ := fixedFrameStableGraph O' hO' X
    (hX.mono (prod_mono_right hO'A)) p hpO' hzero mu lam hmu hlam L hdiag
  let V := W ∩ W'
  let d := min a a'
  refine ⟨V, d, G.parameter_open.inter G'.parameter_open,
    ⟨G.parameter_zero, G'.parameter_zero⟩, inter_subset_left,
    lt_min G.radius_pos G'.radius_pos, min_le_left _ _, ?_⟩
  intro q hq b hb
  have hba : b ∈ Ioo (-a) a :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hb.1,
      hb.2.trans_le (min_le_left _ _)⟩
  have hba' : b ∈ Ioo (-a') a' :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hb.1,
      hb.2.trans_le (min_le_right _ _)⟩
  obtain ⟨δ, γ, hδ, hinit, hode, hlim⟩ := G'.orbit q hq.2 b hba'
  have hsmall (t : ℝ) (ht : t ∈ Ioi (-δ)) :
      p + L (γ t) ∈ O ∧ γ t ∈ Metric.ball 0 r := by
    have hm := G'.domain q hq.2 (γ t) (hode t ht).1
    exact ⟨hm.1, by simpa only [mem_ofPred_eq, add_sub_cancel_left, L.symm_apply_apply] using hm.2⟩
  have hcurve : IsIntegralCurveOn γ (fun _ z ↦ L.symm (X q (p + L z))) (Ici 0) := by
    intro t ht
    exact (hode t (show -δ < t by linarith [mem_Ici.mp ht])).2.hasDerivWithinAt
  have heq := G.confined q hq.1 γ hcurve
    (fun t ht ↦ (hsmall t (by change -δ < t; linarith)).2)
    (by simpa only [hinit] using hba)
  have hagree : g' q b = g q b := by simpa only [hinit] using heq
  refine ⟨δ, γ, hδ, hinit.trans (by rw [hagree]), ?_, hlim⟩
  exact fun t ht ↦ ⟨(hsmall t ht).1, (hsmall t ht).2, (hode t ht).2⟩

end Hilbert16

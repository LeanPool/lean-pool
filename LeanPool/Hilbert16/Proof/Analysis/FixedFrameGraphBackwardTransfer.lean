/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameGraphTrapping
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameConfinedTail
public import Mathlib.Topology.Compactness.Compact

/-!
# Transferring graph membership backwards along a finite reference passage

Source: §2.3, lines 232–249; §2.4, lines 265–267, of
`Hilbert16_PowerLowerBound_Proof.tex`; PROOF_ROUTE Section 2 items 3–4.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- A later continuous graph-hit time transfers graph membership to an earlier
continuous observation time, when the reference orbit already starts on the graph.
Source: the finite graph continuation step in §2.3–§2.4.

The graph orbit and ODE uniqueness confine the reference forward orbit to the affine
graph ball. Parametrize the finite passage between the two moving times by `[0,1]`.
Compactness and joint continuity keep this whole passage inside the ball for nearby
parameters. The later graph hit confines the remaining infinite tail by uniqueness.
The confinement characterization now identifies the graph at the earlier time.
Only compact finite-time continuity is used, never uniform convergence at infinity. -/
theorem FixedFrameStableGraphData.graph_at_earlier_time
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {X : Q → E → E} {p : E} {L : (ℝ × ℝ) ≃L[ℝ] E}
    {W : Set Q} {a r : ℝ} {g : Q → ℝ → ℝ}
    (G : FixedFrameStableGraphData Ω X p L W a r g)
    (A : Set E) (hA : IsOpen A) (hΩA : Ω ⊆ A)
    (hX : ∀ q ∈ W, ContDiffOn ℝ 1 (X q) A)
    (γ : Q → ℝ → E)
    (hγ : ∀ᶠ q in 𝓝 (0 : Q), ∀ t, 0 < t →
      HasDerivAt (γ q) (X q (γ q t)) t ∧ γ q t ∈ A)
    (hcont : ∀ t, 0 < t → ContinuousAt (fun z : Q × ℝ ↦ γ z.1 z.2) (0, t))
    (σ τ : Q → ℝ) (hσ : ContinuousAt σ 0) (hτ : ContinuousAt τ 0)
    (hσpos : 0 < σ 0) (horder : σ 0 < τ 0)
    (b : ℝ) (hb : b ∈ Ioo (-a) a) (href : γ 0 (σ 0) = p + L (b, g 0 b))
    (hhit : ∀ᶠ q in 𝓝 (0 : Q), ∃ c ∈ Ioo (-a) a,
      γ q (τ q) = p + L (c, g q c)) :
    ∀ᶠ q in 𝓝 (0 : Q),
      γ q (σ q) = p + L ((L.symm (γ q (σ q) - p)).1,
        g q (L.symm (γ q (σ q) - p)).1) := by
  let O : Set E := {x | L.symm (x - p) ∈ Metric.ball 0 r}
  have GO : FixedFrameStableGraphData O X p L W a r g := by
    refine { G with domain := ?_ }
    intro q hq z hz
    simpa [O] using hz
  have hOA : O ⊆ A := by
    intro x hx
    have hm := G.domain 0 G.parameter_zero (L.symm (x - p)) hx
    exact hΩA (by simpa using hm)
  have hrefball : ∀ t, σ 0 ≤ t → γ 0 t ∈ O :=
    GO.forward_mem_of_mem_graph A hA hOA 0 G.parameter_zero
      (hX 0 G.parameter_zero) (γ 0) (σ 0)
      (fun t ht ↦ (hγ.self_of_nhds t (hσpos.trans_le ht)).1)
      (fun t ht ↦ (hγ.self_of_nhds t (hσpos.trans_le ht)).2) b hb href
  let s : Q → ℝ → ℝ := fun q u ↦ (1 - u) * σ q + u * τ q
  have hs (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : σ 0 ≤ s 0 u := by
    dsimp [s]
    nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr horder.le)]
  have htube : ∀ᶠ q in 𝓝 (0 : Q), ∀ u ∈ Icc (0 : ℝ) 1, γ q (s q u) ∈ O := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have htime : ContinuousAt (fun z : Q × ℝ ↦ s z.1 z.2) (0, u) :=
      ((continuousAt_const.sub continuousAt_snd).mul (hσ.comp (f := fun z : Q × ℝ ↦ z.1) (x
        := (0, u)) continuousAt_fst)).add
        (continuousAt_snd.mul (hτ.comp (f := fun z : Q × ℝ ↦ z.1) (x := (0, u)) continuousAt_fst))
    have hc := (hcont (s 0 u) (hσpos.trans_le (hs u hu))).comp
      (f := fun z : Q × ℝ ↦ (z.1, s z.1 z.2)) (x := (0, u))
      (continuousAt_fst.prodMk htime)
    exact hc.eventually
      ((Metric.isOpen_ball.preimage (L.symm.continuous.comp
        (continuous_id.sub continuous_const))).mem_nhds (hrefball _ (hs u hu)))
  have hrad : ∀ᶠ q in 𝓝 (0 : Q),
      (L.symm (γ q (σ q) - p)).1 ∈ Ioo (-a) a := by
    have hc := (hcont (σ 0) hσpos).comp (f := fun q ↦ (q, σ q)) (x := 0)
      (continuousAt_id.prodMk hσ)
    apply (continuous_fst.continuousAt.comp
      (L.symm.continuousAt.comp (hc.sub continuousAt_const))).eventually
    apply isOpen_Ioo.mem_nhds
    simpa [href] using hb
  have hpos : ∀ᶠ q in 𝓝 (0 : Q), 0 < σ q := hσ.eventually (Ioi_mem_nhds hσpos)
  have hlt : ∀ᶠ q in 𝓝 (0 : Q), σ q < τ q := hσ.eventually_lt hτ horder
  filter_upwards [G.parameter_open.mem_nhds G.parameter_zero, hhit, htube, hrad,
    hpos, hlt, hγ] with q hq hh htube hrad hp hlt hode
  obtain ⟨c, hc, heq⟩ := hh
  have htail := GO.forward_mem_of_mem_graph A hA hOA q hq (hX q hq) (γ q) (τ q)
    (fun t ht ↦ (hode t ((hp.trans hlt).trans_le ht)).1)
    (fun t ht ↦ (hode t ((hp.trans hlt).trans_le ht)).2) c hc heq
  apply G.mem_graph_of_confined_tail q hq (γ q) (σ q)
    (fun t ht ↦ (hode t (hp.trans_le ht)).1) _ hrad
  intro t ht
  by_cases htτ : τ q ≤ t
  · exact htail t htτ
  · have hden : 0 < τ q - σ q := sub_pos.mpr hlt
    let u : ℝ := (t - σ q) / (τ q - σ q)
    have hu : u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht) hden.le,
        (div_le_one hden).mpr (by linarith)⟩
    have hst : s q u = t := by
      dsimp [s, u]
      field_simp
      ring
    change γ q t ∈ O
    simpa only [hst] using htube u hu

end Hilbert16

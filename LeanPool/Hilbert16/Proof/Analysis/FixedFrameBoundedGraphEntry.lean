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

/-!
# A common graph-entry time from bounded graph-hit times

Source: §2.3, lines 232–249, of `Hilbert16_PowerLowerBound_Proof.tex`.
This is the finite-time uniformization step after identifying the continued branch.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- Bounded positive graph-hit times give one common positive graph-entry time.
Source: §2.3, lines 232–249; the final finite-time step of the endpoint continuation
argument. DAG: G06A_FixedFrameBoundedGraphEntry.

Proof: choose a time beyond the common hit bound at which the reference radial
coordinate lies strictly inside the graph interval. Reference convergence gives
such a time, and finite-time parameter continuity preserves the strict interval.
At each nearby parameter, uniqueness identifies the actual curve after its own hit
with the graph orbit. Apply forward trapping with the affine graph ball as the
smaller domain. Thus the actual tail after the common time stays in that ball.
The confined-tail characterization then identifies its second coordinate with g.
This argument uses no parameter-uniform infinite-time convergence. -/
theorem FixedFrameStableGraphData.entry_of_bounded_graph_hits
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
    (hcont : ∀ t, 0 < t → ContinuousAt (fun q ↦ γ q t) 0)
    (hlim : Tendsto (γ 0) atTop (𝓝 p))
    (hentry : ∃ K : ℝ, ∀ᶠ q in 𝓝 (0 : Q), q ∈ W ∧
      ∃ s : ℝ, 0 < s ∧ s ≤ K ∧ ∃ b ∈ Ioo (-a) a,
        γ q s = p + L (b, g q b)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ q in 𝓝 (0 : Q),
      q ∈ W ∧ ∃ b ∈ Ioo (-a) a, γ q R = p + L (b, g q b) := by
  obtain ⟨K, hK⟩ := hentry
  have hzlim : Tendsto (fun t ↦ L.symm (γ 0 t - p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using L.symm.continuousAt.tendsto.comp
      (hlim.sub (tendsto_const_nhds (x := p)))
  have hradlim : Tendsto (fun t ↦ (L.symm (γ 0 t - p)).1) atTop (𝓝 0) :=
    (continuous_fst.tendsto (0 : ℝ × ℝ)).comp hzlim
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (hradlim.eventually (Ioo_mem_nhds
      (show -a < 0 by linarith [G.radius_pos]) G.radius_pos))
  let R : ℝ := max 1 (max K R₀)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKR : K ≤ R := (le_max_left K R₀).trans (le_max_right _ _)
  have hR₀R : R₀ ≤ R := (le_max_right K R₀).trans (le_max_right _ _)
  have hrad : ∀ᶠ q in 𝓝 (0 : Q), (L.symm (γ q R - p)).1 ∈ Ioo (-a) a :=
    (continuous_fst.continuousAt.comp
      (L.symm.continuousAt.comp ((hcont R hR).sub continuousAt_const))).eventually
        (isOpen_Ioo.mem_nhds (hR₀ R hR₀R))
  let O : Set E := {x | L.symm (x - p) ∈ Metric.ball 0 r}
  have GO : FixedFrameStableGraphData O X p L W a r g := by
    refine { G with domain := ?_ }
    intro q hq z hz
    simpa [O] using hz
  have hOA : O ⊆ A := by
    intro x hx
    have hm := G.domain 0 G.parameter_zero (L.symm (x - p)) hx
    exact hΩA (by simpa using hm)
  refine ⟨R, hR, ?_⟩
  filter_upwards [hK, hγ, hrad] with q hq hode hqr
  obtain ⟨hqW, s, hs, hsK, b, hb, hhit⟩ := hq
  have hsR : s ≤ R := hsK.trans hKR
  have hball := GO.forward_mem_of_mem_graph A hA hOA q hqW (hX q hqW)
    (γ q) s (fun t ht ↦ (hode t (hs.trans_le ht)).1)
    (fun t ht ↦ (hode t (hs.trans_le ht)).2) b hb hhit
  refine ⟨hqW, (L.symm (γ q R - p)).1, hqr, ?_⟩
  exact G.mem_graph_of_confined_tail q hqW (γ q) R
    (fun t ht ↦ (hode t (hR.trans_le ht)).1)
    (fun t ht ↦ hball t (hsR.trans ht)) hqr

end Hilbert16

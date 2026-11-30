/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameBoundedGraphEntry

/-!
# Arbitrarily late fixed graph-entry times

Source: §2.3, lines 232–249, and §2.4, lines 265–267, of
`Hilbert16_PowerLowerBound_Proof.tex`. This separates finite-time propagation from
the geometric construction of uniformly bounded hits of the selected separatrix.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- Bounded positive graph-hit times give graph membership at every sufficiently
late fixed time, on a parameter neighborhood that may depend on that time.
Source: §2.3, lines 232–249; the finite-time part of endpoint continuation.
DAG: G06A_FixedFrameLateGraphEntry.

Proof: first obtain one common positive graph-entry time. ODE uniqueness propagates
confinement in the affine graph ball from this time to the entire forward half-line.
Reference convergence puts the radial projection inside the graph interval at every
sufficiently late time. At each such fixed time, parameter continuity preserves that
strict inequality. The confined-tail characterization then gives graph membership.
The order of the two eventual quantifiers is essential: this does not assert a common
parameter neighborhood for all late times or uniform convergence of the family. -/
theorem FixedFrameStableGraphData.eventually_graph_of_bounded_graph_hits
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
    ∀ᶠ t in atTop, ∀ᶠ q in 𝓝 (0 : Q),
      q ∈ W ∧ ∃ b ∈ Ioo (-a) a, γ q t = p + L (b, g q b) := by
  obtain ⟨R, hR, hhit⟩ := G.entry_of_bounded_graph_hits A hA hΩA hX γ hγ hcont hlim hentry
  let O : Set E := {x | L.symm (x - p) ∈ Metric.ball 0 r}
  have GO : FixedFrameStableGraphData O X p L W a r g := by
    refine { G with domain := ?_ }
    intro q hq z hz
    simpa [O] using hz
  have hOA : O ⊆ A := by
    intro x hx
    have hm := G.domain 0 G.parameter_zero (L.symm (x - p)) hx
    exact hΩA (by simpa using hm)
  have hball : ∀ᶠ q in 𝓝 (0 : Q),
      ∀ s, R ≤ s → L.symm (γ q s - p) ∈ Metric.ball 0 r := by
    filter_upwards [hhit, hγ] with q hq hode
    obtain ⟨hqW, b, hb, hinit⟩ := hq
    exact GO.forward_mem_of_mem_graph A hA hOA q hqW (hX q hqW) (γ q) R
      (fun s hs ↦ (hode s (hR.trans_le hs)).1)
      (fun s hs ↦ (hode s (hR.trans_le hs)).2) b hb hinit
  have hzlim : Tendsto (fun t ↦ L.symm (γ 0 t - p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using
      L.symm.continuousAt.tendsto.comp (hlim.sub (tendsto_const_nhds (x := p)))
  have hradlim : Tendsto (fun t ↦ (L.symm (γ 0 t - p)).1) atTop (𝓝 0) :=
    (continuous_fst.tendsto (0 : ℝ × ℝ)).comp hzlim
  have hrad := hradlim.eventually (Ioo_mem_nhds
    (show -a < 0 by linarith [G.radius_pos]) G.radius_pos)
  filter_upwards [eventually_ge_atTop R, hrad] with t ht htr
  have htpos : 0 < t := hR.trans_le ht
  have hnear : ∀ᶠ q in 𝓝 (0 : Q), (L.symm (γ q t - p)).1 ∈ Ioo (-a) a :=
    (continuous_fst.continuousAt.comp
      (L.symm.continuousAt.comp ((hcont t htpos).sub continuousAt_const))).eventually
        (isOpen_Ioo.mem_nhds htr)
  filter_upwards [hhit, hγ, hball, hnear] with q hq hode hqb hqr
  refine ⟨hq.1, (L.symm (γ q t - p)).1, hqr, ?_⟩
  exact G.mem_graph_of_confined_tail q hq.1 (γ q) t
    (fun s hs ↦ (hode s (htpos.trans_le hs)).1)
    (fun s hs ↦ hqb s (ht.trans hs)) hqr

end Hilbert16

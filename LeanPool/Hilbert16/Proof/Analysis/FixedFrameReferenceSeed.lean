/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameConfinedTail

/-!
# Transverse radial seeds on a reference stable graph

Source: §2.3, lines 232–249, of `Hilbert16_PowerLowerBound_Proof.tex`.
This is the reference-parameter part of the endpoint seed construction.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- A regular orbit converging to the graph origin has arbitrarily late nonzero
graph points at which the fixed radial projection is transverse to the flow.
Source: §2.3, lines 232–249; expansion of the reference-tail argument.

Proof: convergence confines every sufficiently late translated tail to the graph
ball and puts its radial coordinate in the graph interval. The confinement
characterization identifies the tail with the graph. A zero radial coordinate
would be the equilibrium. If the radial derivative vanished, differentiating
the graph identity would make the whole velocity zero, contrary to regularity.
Choose any time beyond both the tail threshold and the requested lower bound. -/
theorem FixedFrameStableGraphData.reference_seed
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {X : Q → E → E} {p : E} {L : (ℝ × ℝ) ≃L[ℝ] E}
    {W : Set Q} {a r : ℝ} {g : Q → ℝ → ℝ}
    (G : FixedFrameStableGraphData Ω X p L W a r g)
    (γ : ℝ → E) (hγ : IsIntegralCurve γ (fun _ ↦ X 0))
    (hlim : Tendsto γ atTop (𝓝 p)) (hne : ∀ t, γ t ≠ p)
    (hreg : ∀ t, X 0 (γ t) ≠ 0) (lower : ℝ) :
    ∃ R b : ℝ, lower < R ∧ b ∈ Ioo (-a) a ∧ b ≠ 0 ∧
      γ R = p + L (b, g 0 b) ∧
      deriv (fun t ↦ (L.symm (γ t - p)).1) R ≠ 0 := by
  let z : ℝ → ℝ × ℝ := fun t ↦ L.symm (γ t - p)
  have hzlim : Tendsto z atTop (𝓝 0) := by
    simpa [z, Function.comp_def] using L.symm.continuous.continuousAt.tendsto.comp
      (hlim.sub (tendsto_const_nhds (x := p)))
  have hzder (t : ℝ) : HasDerivAt z (L.symm (X 0 (γ t))) t :=
    L.symm.hasFDerivAt.comp_hasDerivAt t ((hγ t).sub_const p)
  have hsmall : ∀ᶠ t in atTop,
      z t ∈ Metric.ball 0 r ∧ (z t).1 ∈ Ioo (-a) a := by
    apply hzlim.eventually (p := fun w ↦ w ∈ Metric.ball 0 r ∧ w.1 ∈ Ioo (-a) a)
    have hfst : ContinuousAt (fun w : ℝ × ℝ ↦ w.1) 0 := continuous_fst.continuousAt
    have hinterval : Ioo (-a) a ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (neg_lt_zero.mpr G.radius_pos) G.radius_pos
    exact inter_mem (Metric.ball_mem_nhds _ G.ball_pos)
      (hfst.preimage_mem_nhds hinterval)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hsmall
  have hgraph (t : ℝ) (ht : t₀ ≤ t) : γ t = p + L ((z t).1, g 0 (z t).1) :=
    G.mem_graph_of_confined_tail 0 G.parameter_zero γ t
      (fun s _ ↦ hγ s) (fun s hs ↦ (ht₀ s (ht.trans hs)).1) (ht₀ t ht).2
  let R : ℝ := max t₀ lower + 1
  have htR : t₀ < R := by dsimp [R]; linarith [le_max_left t₀ lower]
  have hlR : lower < R := by dsimp [R]; linarith [le_max_right t₀ lower]
  have hb := (ht₀ R htR.le).2
  have hgnz : (z R).1 ≠ 0 := by
    intro hzero
    have hh := hgraph R htR.le
    rw [hzero, G.zero 0 G.parameter_zero] at hh
    exact hne R (by simpa only [← Prod.zero_eq_mk, map_zero, add_zero] using hh)
  refine ⟨R, (z R).1, hlR, hb, hgnz, hgraph R htR.le, ?_⟩
  change deriv (fun t ↦ (z t).1) R ≠ 0
  intro hd0
  have hrad : HasDerivAt (fun t ↦ (z t).1) 0 R := by
    have hh := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt R (hzder R)
    change HasDerivAt (fun t ↦ (z t).1) (L.symm (X 0 (γ R))).1 R at hh
    simpa only [hd0] using hh.differentiableAt.hasDerivAt
  have hg : DifferentiableAt ℝ (g 0) (z R).1 :=
    ((G.smooth.contDiffAt ((G.parameter_open.prod isOpen_Ioo).mem_nhds
      ⟨G.parameter_zero, hb⟩)).comp (z R).1
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hsecond := hg.hasDerivAt.comp R hrad
  have hpair : HasDerivAt (fun t ↦ ((z t).1, g 0 (z t).1)) 0 R := by
    simpa only [mul_zero, ← Prod.zero_eq_mk, Function.comp_def] using hrad.prodMk hsecond
  have hfull : HasDerivAt (fun t ↦ p + L ((z t).1, g 0 (z t).1)) 0 R := by
    simpa using (L.hasFDerivAt.comp_hasDerivAt R hpair).const_add p
  have heq : γ =ᶠ[𝓝 R] (fun t ↦ p + L ((z t).1, g 0 (z t).1)) := by
    filter_upwards [Ioi_mem_nhds htR] with t ht
    exact hgraph t ht.le
  exact hreg R ((hγ R).unique (hfull.congr_of_eventuallyEq heq))

end Hilbert16

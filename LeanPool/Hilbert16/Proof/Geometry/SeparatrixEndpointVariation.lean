/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchFamilies
public import LeanPool.Hilbert16.Proof.Analysis.ParametricInvariantGraphs
public import LeanPool.Hilbert16.Proof.Analysis.FixedJetBranchBound
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointGraphs
public import LeanPool.Hilbert16.Proof.Analysis.FixedJetBranchAsymptotics

/-!
# Quadratic endpoint decay of actual separatrix normal variations

Source: §2.3, lines 232 and 243–249, of `Hilbert16_PowerLowerBound_Proof.tex`.
This is the remaining bridge from fixed-jet graph estimates to the anchored orbits.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- Actual normal parameter variations decay quadratically at both endpoints.
Source: §2.3, lines 232 and 243–249; G06A proof steps 7–8.

Proof: For either endpoint, division by h_T preserves the common first jet:
Y_b(p)=0 and DY_b(p)=0 imply D(Y_b/h_T)(p)=0. Choose a constant eigenvector
frame for DX0(p), exchanging its coordinates for the stable endpoint if necessary.
`parametricInvariantGraphs` gives smooth graphs kappa(q,r)=p+L(r,g(q,r)) with
g(q,0)=0 and radial derivative zero for every q. The local saddle characterization
identifies each confined tail of the actual orbit with the appropriate graph ray.
The reference scalar velocity is nonzero away from zero. Its limit at the saddle
therefore makes it traverse an entire small punctured ray, on which
F(kappa(0,r))=0 follows from the reference-orbit identity.

Apply `fixedJetBranchBound` on that ray. It bounds the fixed-radial-coordinate
parameter derivative of F(kappa(q,r)) by a constant times norm(v)*r^2 and cancels
the tangential term for every differentiable moving radial coordinate. For each
sufficiently remote but finite t, projection of eta(q,t)-p through L inverse is
such a coordinate. Joint smoothness gives differentiability at q=0, and the local
branch characterization identifies the graph and orbit germs there. It suffices
that this parameter neighborhood depends on t: the graph estimate itself has a
single constant for all small reference r. Thus the actual normal variation has
the same quadratic bound.

Finally |r| is bounded by norm(L inverse)*norm(gamma(t)-p), by projection onto
the first coordinate of L inverse (gamma(t)-p). The reference orbit tends to p,
so all sufficiently remote times lie in the chosen graph neighborhood. Squaring
this bound and absorbing norm(v) into the constant gives precisely IsBigO atBot
and atTop. No lower bound on a saddle ratio is used. For v=0 the variation is
identically zero, so the same conclusion includes zero-dimensional parameters. -/
theorem separatrixEndpointVariation {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) (v : I → ℝ) :
    Asymptotics.IsBigO atBot (fun t ↦ fderiv ℝ (fun q ↦ D.F (etaU q t)) 0 v)
      (fun t ↦ ‖D.gamma t - D.pointMinus‖ ^ 2) ∧
    Asymptotics.IsBigO atTop (fun t ↦ fderiv ℝ (fun q ↦ D.F (etaS q t)) 0 v)
      (fun t ↦ ‖D.gamma t - D.pointPlus‖ ^ 2) := by
  constructor
  · obtain ⟨W, a, g, L, σ, hW, h0, ha, hσ, hg, hg0, hgr0, hF, hzero, hgraph⟩ :=
      separatrixEndpointGraphs D T C etaU etaS B false
    apply fixedJetBranchAsymptotics W a g D.pointMinus L D.F σ
      hW h0 ha hσ hg hg0 hgr0 hF hzero atBot etaU D.gamma D.gamma_atBot
      ((eventually_le_atBot (0 : ℝ)).mono (fun t ht ↦ B.unstable_reference t ht))
      _ hgraph v
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact ((B.unstable_joint 0 C.zero_mem t ht).comp 0
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  · obtain ⟨W, a, g, L, σ, hW, h0, ha, hσ, hg, hg0, hgr0, hF, hzero, hgraph⟩ :=
      separatrixEndpointGraphs D T C etaU etaS B true
    apply fixedJetBranchAsymptotics W a g D.pointPlus L D.F σ
      hW h0 ha hσ hg hg0 hgr0 hF hzero atTop etaS D.gamma D.gamma_atTop
      ((eventually_ge_atTop (0 : ℝ)).mono (fun t ht ↦ B.stable_reference t ht))
      _ hgraph v
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ((B.stable_joint 0 C.zero_mem t ht).comp 0
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

end Hilbert16.Melnikov

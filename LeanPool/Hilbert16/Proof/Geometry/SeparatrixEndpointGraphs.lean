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
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionEndpointLinearization
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointGraphIdentification

/-!
# Fixed-frame graph germs of the actual separatrix endpoints

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 232–249.
This is the geometric part of the endpoint variation argument. It states no estimate
on a parameter derivative and no Melnikov formula.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- Each actual endpoint tail is locally represented by a smooth fixed-jet graph.
Source: §2.3, lines 232 and 243–249, expanding the invariant-manifold step in G06A.

Proof:
1. `C.time_nonneg` and `D.Z_nonneg` give `h_T ≥ 1` on the field domain. Hence
   the divided field is jointly smooth and equals `X0 + sum q_b * Y_b / h_T`.
   The zero values and derivatives of `Y_b` at the endpoint show that its equilibrium
   and derivative are independent of q. Choose eigenvectors for the two distinct real
   eigenvalues of `DX0(p)`. They form a basis of the plane, hence give a constant
   continuous linear equivalence with `ℝ × ℝ`.
2. In this frame subtract the diagonal linear part. The remainder is smooth with zero
   value and state derivative at the origin for all parameters. Apply
   `parametricInvariantGraphs`. For the stable endpoint use its stable graph; for the
   unstable endpoint exchange coordinates so the radial coordinate comes first.
   Shrink the parameter neighborhood and graph interval so every graph point belongs
   to `D.domain`. The graph has zero value and zero radial derivative for every q;
   `D.F_smooth` gives the asserted smoothness of F at its points.
3. At q=0 the reference half-orbit is eventually confined to the graph ball. Shift
   each sufficiently remote time to zero and use the confinement characterization to
   put that tail on the appropriate graph. Its radial coordinate tends to zero and is
   nonzero. The scalar branch velocity has the sign of the corresponding nonzero
   eigenvalue times the radial coordinate on a smaller interval. Therefore the tail
   stays on one signed ray and traverses an entire punctured interval on that ray.
   Since `gamma_range` and `F_zero` give F(gamma(t))=0, F vanishes on that graph ray.
4. To identify the parameter germs, first choose a nonzero reference graph point on
   this tail and a small transverse section through it. The invariant graphs give a
   smooth family of local branch points on this section. Smooth finite-time ODE
   dependence transports these points to a smooth local crossing of the central
   section. Conversely the smooth actual central selector supplied by B pulls back
   to a crossing of the same local section. The certified hit has the specified
   endpoint ray: positivity of h_T transfers its physical trajectory to the divided
   field, and ODE uniqueness identifies it with the anchored trajectory in B.
   Compare the two trajectories on their labeled saddle ray, using
   `saddleHalfOrbitComparison` after a positive time change. The actual first hit must
   precede or equal the continued local crossing. It cannot lie on the earlier local
   tail, whose small ball avoids the central section. On the remaining compact
   reference segment, remove a small time interval around the terminal transverse
   crossing. That compact remainder is separated from a sufficiently small closed
   central section patch. Finite-time continuity preserves this separation, while
   smoothness of the actual selector puts its hit inside the patch. Local uniqueness
   of the final transverse crossing therefore identifies the actual and continued
   hits and their anchored trajectories. This uses labeled branch and finite passage
   uniqueness, not convergence uniform in q.
5. Fix any sufficiently remote but finite reference time t. The graph trajectory and
   the actual anchored trajectory now agree near q=0, by finite-time uniqueness.
   Continuity lets this neighborhood depend on t and keeps its endpoint in the graph
   interval; local invariance gives the graph identity there. Applying L inverse and
   first projection identifies its radial coordinate exactly with the expression in
   the statement. The reference tail from step 3 gives the signed-ray inequality.

The constant frame, graph interval, and parameter domain are fixed before t. Only
the neighborhood on which the germ equality holds may shrink with t. This theorem
does not infer uniform infinite-time confinement from the pointwise limits in B.
Stable and unstable cases have the same fixed first-jet argument. Empty parameter
types and T=0 are allowed; no inequality on the saddle ratio is required. -/
theorem separatrixEndpointGraphs {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) (stable : Bool) :
    let l : Filter ℝ := if stable then atTop else atBot
    let p := if stable then D.pointPlus else D.pointMinus
    let eta := if stable then etaS else etaU
    ∃ (W : Set (I → ℝ)) (a : ℝ) (g : (I → ℝ) → ℝ → ℝ)
      (L : (ℝ × ℝ) ≃L[ℝ] Plane) (σ : ℝ),
      IsOpen W ∧ (0 : I → ℝ) ∈ W ∧ 0 < a ∧ (σ = 1 ∨ σ = -1) ∧
      ContDiffOn ℝ ∞ (fun z : (I → ℝ) × ℝ ↦ g z.1 z.2) (W ×ˢ Ioo (-a) a) ∧
      (∀ q ∈ W, g q 0 = 0) ∧ (∀ q ∈ W, deriv (g q) 0 = 0) ∧
      (∀ q ∈ W, ∀ r ∈ Ioo (-a) a, ContDiffAt ℝ ∞ D.F (p + L (r, g q r))) ∧
      (∃ b : ℝ, 0 < b ∧ ∀ r : ℝ,
        0 < σ * r → |r| < b → D.F (p + L (r, g 0 r)) = 0) ∧
      ∀ᶠ t in l,
        (∀ᶠ q in 𝓝 (0 : I → ℝ),
          eta q t = p + L ((L.symm (eta q t - p)).1,
            g q (L.symm (eta q t - p)).1)) ∧
        0 ≤ σ * (L.symm (eta 0 t - p)).1 := by
  obtain ⟨mu, lam, L, hmu, hlam, hp, hX, hzero, hdiag⟩ :=
    D.endpoint_constant_frame T C.time_nonneg stable
  obtain ⟨W, a, r, g, G⟩ := fixedFrameStableGraph D.domain D.domain_open
    (fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x)
    hX (if stable then D.pointPlus else D.pointMinus) hp hzero mu lam hmu hlam L hdiag
  obtain ⟨σ, hσ, hvanish, hgerm⟩ := separatrixEndpointGraphIdentification
    D T C etaU etaS B stable mu lam hmu hlam L W a r g hdiag G
  refine ⟨W, a, g, L, σ, G.parameter_open, G.parameter_zero, G.radius_pos,
    hσ, G.smooth, G.zero, G.deriv_zero, ?_, hvanish, hgerm⟩
  intro q hq x hx
  exact D.F_smooth.contDiffAt (D.domain_open.mem_nhds
    (G.domain q hq _ (G.graph_ball q hq x hx)))

end Hilbert16.Melnikov

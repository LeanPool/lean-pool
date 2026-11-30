/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchFamilies
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameStableGraph
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointGraphGerm

/-!
# Identification of actual endpoint tails with prescribed invariant graphs

Source: §2.3, lines 232–249. This isolates the geometric identification after
the fixed endpoint frame and the parameter invariant graphs have been constructed.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- The actual selected endpoint tails have the germ of the constructed local graph.
Source: §2.3, lines 232–249; PROOF_ROUTE Section 2 item 3. This expands the
source's omitted identification of the local stable manifold with the separatrix
selected on the central section. It assumes no parameter variation estimate.

Proof: Work in forward time at the incoming endpoint and reversed time at the
outgoing endpoint. The constant-frame diagonal identity and the zero graph jet
make its scalar speed equal to -mu times the radial coordinate plus o(r). Shrink
the graph interval until that speed is nonzero on each punctured ray.

The reference endpoint limit confines every sufficiently remote shifted reference
tail in the graph ball. The confinement clause of G puts it on the graph. Its
radial coordinate is nonzero, because gamma is regular and the endpoint is an
equilibrium. Continuity and the intermediate value theorem give a single sign
sigma and show that its radial image contains a whole punctured interval on that
ray. The reference curve identity gamma_range and F_zero then give F=0 on that
baseline graph ray. This also proves the eventual signed radial inequality.

Fix one nonzero graph point on this reference tail and a small transverse section
through it. The local graph and its actual half-orbits give a smooth family of
crossings of this section. Transport them along the finite reference segment to
a local crossing of the central section, using smoothODEDependence and
regular_section_transport. This continuation is defined on one parameter
neighborhood, and it agrees with the reference crossing at parameter zero.

The actual central selector in B is smooth and is certified by its physical hit
predicate. The positive time factor 1+TZ is bounded above and below away from zero
on the local compact tail and the finite passage. positiveTimeChange transfers
this certified hit to divided time, retaining its labeled ray and first-hit order.
Finite-time ODE uniqueness identifies it with the anchored eta orbit. The tangent
of the constructed graph and continuity of its chosen sign give the same labeled
ray. saddleHalfOrbitComparison puts both orbits on the same saddle half-branch.
The actual first hit must precede or equal the continued central crossing.

A sufficiently small saddle ball avoids the central section. The remaining
compact reference segment, with a short interval around the final transverse
crossing removed, avoids a sufficiently small closed patch of the central section:
the reference first-hit condition excludes the section at every earlier time, and
the compact segment is disjoint from the closed patch. Finite-time continuity
preserves this separation. Smoothness of the actual selector puts its hit in that
patch. Hence it must be in the final crossing interval, where transverse crossing
uniqueness identifies the actual and continued hits. This excludes a remote return;
pointwise endpoint convergence alone would not justify the identification.

Finally fix any sufficiently remote but finite reference time t. Continue backward
from the now identified central hit for that finite time. Uniqueness identifies the
actual and constructed trajectories. Continuity and local graph invariance give
graph membership in a parameter neighborhood that may depend on t. Apply L.symm
and first projection to obtain precisely the displayed radial coordinate. The
frame, graph interval and parameter set W stay fixed. The reference-ray argument
gives its eventual sign, completing both conclusions. -/
theorem separatrixEndpointGraphIdentification {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) (stable : Bool)
    (mu lam : ℝ) (hmu : 0 < mu) (hlam : 0 < lam)
    (L : (ℝ × ℝ) ≃L[ℝ] Plane)
    (W : Set (I → ℝ)) (a r : ℝ) (g : (I → ℝ) → ℝ → ℝ)
    (hdiag : ∀ (q : I → ℝ) (z : ℝ × ℝ),
      fderiv ℝ (fun x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x)
        (if stable then D.pointPlus else D.pointMinus) (L z) =
          L (-mu * z.1, lam * z.2))
    (G : FixedFrameStableGraphData D.domain
      (fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x)
      (if stable then D.pointPlus else D.pointMinus) L W a r g) :
    let l : Filter ℝ := if stable then atTop else atBot
    let p := if stable then D.pointPlus else D.pointMinus
    let eta := if stable then etaS else etaU
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∃ b : ℝ, 0 < b ∧ ∀ x : ℝ,
        0 < σ * x → |x| < b → D.F (p + L (x, g 0 x)) = 0) ∧
      ∀ᶠ t in l,
        (∀ᶠ q in 𝓝 (0 : I → ℝ),
          eta q t = p + L ((L.symm (eta q t - p)).1,
            g q (L.symm (eta q t - p)).1)) ∧
        0 ≤ σ * (L.symm (eta 0 t - p)).1 := by
  obtain ⟨σ, hσ, hvanish, href⟩ :=
    separatrixEndpointReferenceRay D T C.time_nonneg stable L W a r g G
  have hgerm := separatrixEndpointGraphGerm D T C etaU etaS B stable
    mu lam hmu hlam L W a r g hdiag G
  refine ⟨σ, hσ, hvanish, ?_⟩
  cases stable
  · filter_upwards [href, hgerm, eventually_le_atBot (0 : ℝ)] with t ht hgt ht0
    exact ⟨hgt, by simpa [B.unstable_reference t ht0] using ht.2⟩
  · filter_upwards [href, hgerm, eventually_ge_atTop (0 : ℝ)] with t ht hgt ht0
    exact ⟨hgt, by simpa [B.stable_reference t ht0] using ht.2⟩

end Hilbert16.Melnikov

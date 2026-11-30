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
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointRadialSeed
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointRadialHitIdentification

/-!
# Continuing a fixed graph seed to the actual selected branch

Source: §2.3, lines 232–249; §2.4, lines 265–267, of
`Hilbert16_PowerLowerBound_Proof.tex`; PROOF_ROUTE Section 2 items 3–4.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- One nonzero fixed radial seed on the prescribed graph is reached by the selected
branch at a positive time depending continuously on the parameter at zero.
Source: §2.3, lines 232–249; §2.4, lines 265–267; the local-seed and first-hit
continuation part of the stable-manifold argument.
DAG: G06A_SeparatrixEndpointGraphSeed.

Proof: use forward time for the incoming endpoint and reverse time for the outgoing
endpoint. Write p for that endpoint and X for the signed divided field. Its fixed
saddle jet is the supplied diagonal map. Apply parametricInvariantGraphs in a ball
inside D.domain and the supplied graph ball. Shrink the auxiliary radial interval
until its common exponential bound confines every constructed orbit to this ball,
and choose the ball to miss a closed patch of the central section around coordinate
zero. The confinement clause of G identifies the auxiliary graph with g on a common
small interval. In particular its fixed radial seed is smooth in the parameter.

The reference limit and G.confined put the late reference tail on the graph.
Regularity excludes the origin. The continuous nonzero radial coordinate has a
constant sign; its limit is zero, so the intermediate value theorem shows that the
reference tail fills a punctured radial interval. Choose a nonzero b in that interval
small enough for the preceding exponential bound. It occurs at a positive reference
time. The zero graph jet and scalar speed -mu*b+o(b) show that the constructed
forward orbit remains on this ray and has its prescribed normalized endpoint ray.

Continue p+L(b,g(q,b)) backwards along the finite reference passage. Smooth ODE
dependence and transverse section transport give a smooth section crossing and a
continuous positive flight time tau near the reference time. Glue this passage to
the local tail by uniqueness. It remains to identify the continued crossing with
C's actual crossing, rather than simply declaring them equal by continuity.

The equivalences B.stable_unique and B.unstable_unique provide physical first-hit
witnesses at the actual coordinates. The positive factor 1+T*Z is bounded above and
away from zero on each compact tail-plus-passage closure. Positive time change puts
the physical witness and the constructed divided orbit in one convention, preserving
the endpoint ray and time order. Saddle half-orbit comparison orders their endpoints.
The actual no-other-hit condition excludes a constructed section hit strictly inside
the actual saddleward half-orbit.

For the other order, the small constructed tail misses the chosen closed section
patch. Remove a short terminal crossing interval from the compact reference passage;
the remainder misses this patch by the reference first-hit certificate. Compact
first-hit stability preserves that separation for nearby parameters. The actual
selector is continuous and equals zero at parameter zero, so its hit stays inside
the patch. Hence that hit must lie in the terminal crossing interval. Transverse
crossing uniqueness identifies it with the continued crossing. ODE uniqueness then
identifies the anchored actual curve with the constructed curve up to its seed time.
This proves the displayed equality with a fixed b and the continuous flight time tau.
Intersect all parameter neighborhoods with W and C.parameters. Only a finite flight
time is controlled here; no uniform tail limit is inferred from the pointwise limits
of B. T is fixed, including T=0, and the finite parameter type may be empty. -/
theorem separatrixEndpointGraphSeed {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) (stable : Bool)
    (mu lam : ℝ) (hmu : 0 < mu) (hlam : 0 < lam)
    (L : (ℝ × ℝ) ≃L[ℝ] Plane)
    (W : Set (I → ℝ)) (a r : ℝ) (g : (I → ℝ) → ℝ → ℝ)
    (Ω : Set Plane) (hΩ : Ω ⊆ D.domain)
    (hdiag : ∀ (q : I → ℝ) (z : ℝ × ℝ),
      fderiv ℝ (fun x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x)
        (if stable then D.pointPlus else D.pointMinus) (L z) =
          L (-mu * z.1, lam * z.2))
    (G : FixedFrameStableGraphData Ω
      (fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x)
      (if stable then D.pointPlus else D.pointMinus) L W a r g) :
    ∃ (b : ℝ) (τ : (I → ℝ) → ℝ), b ∈ Ioo (-a) a ∧ b ≠ 0 ∧
      ContinuousAt τ 0 ∧ 0 < τ 0 ∧ ∀ᶠ q in 𝓝 (0 : I → ℝ),
        q ∈ W ∧ 0 < τ q ∧
        (if stable then etaS q (τ q) else etaU q (-τ q)) =
          (if stable then D.pointPlus else D.pointMinus) + L (b, g q b) := by
  obtain ⟨b, R, τ, hb, hbn, hR, href, htrans, hτ0, hτ, hrad⟩ :=
    separatrixEndpointRadialSeed D T C etaU etaS B stable L W a r g Ω G
  have hhit := separatrixEndpointRadialHitIdentification D T C etaU etaS B stable
    mu lam hmu hlam L W a r g Ω hΩ hdiag G b R τ hb hbn hR href htrans
    hτ0 hτ.continuousAt (hrad.mono (fun _ h ↦ h.2.2))
  refine ⟨b, τ, hb, hbn, hτ.continuousAt, by simpa only [hτ0] using hR, ?_⟩
  filter_upwards [hrad, hhit] with q hq hh
  exact ⟨hq.1, hq.2.1, hh⟩

end Hilbert16.Melnikov

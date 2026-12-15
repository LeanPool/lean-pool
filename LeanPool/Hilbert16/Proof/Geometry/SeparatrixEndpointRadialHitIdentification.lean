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
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointGraphFlight
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousRadialHitUniqueness

/-!
# Identifying the graph point at an actual radial crossing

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

/-- A continuous transverse radial crossing of the selected branch agrees with
its prescribed stable graph point. Source: §2.3, lines 232–249; §2.4, lines
265–267. DAG: G06A_SeparatrixEndpointRadialHitIdentification.

Proof: use the signed divided field, reversing time at the outgoing saddle.
Its endpoint jet is fixed and hyperbolic. Construct an auxiliary invariant graph
in an arbitrarily small ball inside the supplied graph ball and D.domain. Choose
this ball to miss a closed patch of the central section. The exponential bound
on its orbits and G.confined identify its small graph with g. The reference tail
lies on that graph by convergence and confinement. Its nonzero continuous radial
coordinate fills one punctured interval by the intermediate value theorem.
The zero graph jet and inward scalar speed identify its normalized endpoint ray.

Choose a still later reference seed in that interval. Continue the auxiliary
seed backwards to the central section using smooth ODE dependence and transverse
section transport, and glue the finite passage to the local tail by uniqueness.
The stable_unique or unstable_unique clause of B supplies physical first-hit
witnesses at the actual selected coordinates. On the compact passage and tail
closures the positive time factor is bounded above and away from zero, so positive
time change puts these witnesses in the divided time convention and preserves
rays and hit order. Same-ray saddle half-orbit comparison orders the actual and
constructed hits. The actual no-other-hit clause excludes a constructed hit
strictly inside the actual saddleward half-orbit.

For the opposite order, remove a short terminal crossing interval from the compact
reference passage. Its remainder avoids the closed section patch by the reference
first-hit certificate. Compact first-hit stability preserves this avoidance for
nearby parameters. The small auxiliary tail also misses the patch. Continuity of
the actual selected coordinate puts its hit in the patch, so comparison forces
that hit into the terminal interval. Transverse uniqueness identifies the hits.
ODE uniqueness then identifies the constructed and actual anchored trajectories.

Continue this equality over the finite segment back to the prescribed reference
point at time R. Local graph invariance identifies the transported graph with g
along this segment. To see that the relevant graph arc stays on the same component,
its scalar velocity has no zero away from the origin: invariance would otherwise
make the full field zero, while G.orbit and uniqueness would force a constant
nonzero orbit converging to the origin. Its sign is therefore the inward sign
fixed by the endpoint jet on each punctured graph interval. Thus the late small
seed and the supplied nonzero b lie on the same graph arc. Smooth finite passage
and the nonzero radial derivative at R give a unique radial hit near R. The given
continuous time tau lies in this neighborhood and satisfies exactly that radial
equation, hence equals the constructed hit time. Its second coordinate is g(q,b).
All neighborhoods are intersected with W and C.parameters. No uniform infinite-time
convergence is inferred from the pointwise limits in B. This argument is for the
fixed T carried by C, including T=0 and an empty finite parameter type. -/
theorem separatrixEndpointRadialHitIdentification {I : Type*} [Fintype I]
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
      (if stable then D.pointPlus else D.pointMinus) L W a r g)
    (b R : ℝ) (τ : (I → ℝ) → ℝ)
    (hb : b ∈ Ioo (-a) a) (hbn : b ≠ 0) (hR : 0 < R)
    (href : (if stable then etaS 0 R else etaU 0 (-R)) =
      (if stable then D.pointPlus else D.pointMinus) + L (b, g 0 b))
    (htrans : deriv (fun t ↦ (L.symm
      ((if stable then etaS 0 t else etaU 0 (-t)) -
        (if stable then D.pointPlus else D.pointMinus))).1) R ≠ 0)
    (hτ0 : τ 0 = R) (hτ : ContinuousAt τ 0)
    (hrad : ∀ᶠ q in 𝓝 (0 : I → ℝ),
      (L.symm ((if stable then etaS q (τ q) else etaU q (-τ q)) -
        (if stable then D.pointPlus else D.pointMinus))).1 = b) :
    ∀ᶠ q in 𝓝 (0 : I → ℝ),
      (if stable then etaS q (τ q) else etaU q (-τ q)) =
        (if stable then D.pointPlus else D.pointMinus) + L (b, g q b) := by
  obtain ⟨σ, hσ0, hσ, hhit⟩ := separatrixEndpointGraphFlight D T C etaU etaS B stable
    mu lam hmu hlam L W a r g Ω hΩ hdiag G b R hb hbn hR href htrans
  let p := if stable then D.pointPlus else D.pointMinus
  let eta : (I → ℝ) → ℝ → Plane :=
    fun q t ↦ if stable then etaS q t else etaU q (-t)
  let f : (I → ℝ) × ℝ → ℝ := fun z ↦ (L.symm (eta z.1 z.2 - p)).1
  have heta : ContDiffAt ℝ ∞ (fun z : (I → ℝ) × ℝ ↦ eta z.1 z.2) (0, R) := by
    cases stable
    · exact (B.unstable_joint 0 C.zero_mem (-R) (by linarith)).comp (0, R)
        (contDiffAt_fst.prodMk contDiffAt_snd.neg)
    · exact B.stable_joint 0 C.zero_mem R hR.le
  have hf : ContDiffAt ℝ ∞ f (0, R) :=
    (L.symm.contDiff.contDiffAt.comp (0, R) (heta.sub contDiffAt_const)).fst
  have hbase : f (0, R) = b := by
    change (L.symm (eta 0 R - p)).1 = b
    change eta 0 R = p + L (b, g 0 b) at href
    rw [href]
    simp
  have hτlevel : ∀ᶠ q in 𝓝 (0 : I → ℝ), f (q, τ q) = f (0, R) := by
    rw [hbase]
    exact hrad
  have hσlevel : ∀ᶠ q in 𝓝 (0 : I → ℝ), f (q, σ q) = f (0, R) := by
    filter_upwards [hhit] with q hq
    change eta q (σ q) = p + L (b, g q b) at hq
    change (L.symm (eta q (σ q) - p)).1 = f (0, R)
    rw [hq, hbase]
    simp
  have htimes := continuousRadialHit_unique f 0 R hf htrans τ σ
    hτ0 hσ0 hτ hσ hτlevel hσlevel
  filter_upwards [htimes, hhit] with q htime hq
  simpa only [htime] using hq

end Hilbert16.Melnikov

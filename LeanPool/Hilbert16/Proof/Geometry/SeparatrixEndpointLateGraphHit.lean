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
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameLateGraphEntry
public import LeanPool.Hilbert16.Proof.Geometry.DividedConnectionField
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointBoundedGraphHits

/-!
# A late graph hit of the actual selected separatrix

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

/-- The selected separatrix has a graph hit at a continuous time whose reference
value exceeds any prescribed lower bound. No radial coordinate is prescribed.
Source: §2.3, lines 232–249; §2.4, lines 265–267. This isolates the actual
first-hit identification from finite continuation along the prescribed graph.
DAG: G06A_SeparatrixEndpointLateGraphHit.

Proof: write X for the divided field, reversing time at the outgoing endpoint.
Its endpoint is fixed and its derivative in L is diag(-mu,lam). Apply the parameter
invariant-graph theorem in an arbitrarily small ball inside D.domain and G's ball,
disjoint from a closed central-section patch around the reference crossing. Shrink
its radial interval using the uniform exponential orbit bound. Every auxiliary
forward graph orbit is then confined to G's ball, so G.confined identifies its
initial point with g. This retains a smooth family of small graph seeds.

The reference orbit converges to the endpoint and is nonstationary. Its sufficiently
late tail is confined to both balls, hence lies on both graphs. Its continuous
radial coordinate is nonzero, has constant sign, and tends to zero. The intermediate
value theorem therefore fills a punctured interval on that ray. Choose a nonzero
seed on this tail after max(0,lower). The zero graph jet and the diagonal field jet
make the scalar velocity inward on a small interval. Thus the constructed forward
seed orbit keeps the reference sign and approaches the same normalized eigenray.

Continue the smooth seed backwards along the finite reference passage by smooth
ODE dependence. Transverse section transport gives a smooth central crossing and
a continuous positive flight time with the chosen reference value. Uniqueness
glues this finite passage to the constructed confined tail.

Use B.stable_unique or B.unstable_unique to obtain the actual physical first-hit
witness. On the compact closures of each tail and passage, the factor 1+T*Z is
bounded above and below by positive constants, since C.time_nonneg gives T≥0.
Positive time change aligns the physical and divided conventions and preserves
endpoint rays and order. Same-ray saddle half-orbit comparison places one section
endpoint on the other orbit. The actual no-other-hit clause excludes a constructed
crossing strictly inside the actual saddleward half-orbit.

For the other order, remove a short crossing interval from the finite reference
passage. The compact remainder avoids a sufficiently small closed section patch
by the reference first-hit certificate. Compact first-hit stability keeps nearby
passages away from that patch; the small auxiliary tail also misses it. The actual
selected coordinate is continuous and zero at parameter zero, so its hit lies in
the patch. Comparison places it in the short crossing interval, where transverse
uniqueness identifies it with the constructed crossing. Uniqueness for the divided
ODE then identifies the anchored actual trajectory through the seed. Intersect
all parameter neighborhoods with W and C.parameters. The continued flight time is
the required tau; its reference value exceeds lower by the choice of the seed.
No parameter-uniform infinite-time limit is used. T=0 and empty I are allowed. -/
theorem separatrixEndpointLateGraphHit {I : Type*} [Fintype I]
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
    (lower : ℝ) :
    ∃ τ : (I → ℝ) → ℝ, lower < τ 0 ∧ ContinuousAt τ 0 ∧
      ∀ᶠ q in 𝓝 (0 : I → ℝ), ∃ c ∈ Ioo (-a) a,
        (if stable then etaS q (τ q) else etaU q (-τ q)) =
          (if stable then D.pointPlus else D.pointMinus) + L (c, g q c) := by
  let p := if stable then D.pointPlus else D.pointMinus
  let eta : (I → ℝ) → ℝ → Plane :=
    fun q t ↦ if stable then etaS q t else etaU q (-t)
  let X : (I → ℝ) → Plane → Plane :=
    fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x
  have hsmooth (q : I → ℝ) : ContDiffOn ℝ 1 (X q) D.domain := by
    have h := (D.dividedField_joint_smooth T C.time_nonneg univ).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x (hx : x ∈ D.domain) ↦ ⟨mem_univ q, hx⟩)
    exact (h.const_smul (if stable then (1 : ℝ) else -1)).of_le (by simp)
  have hode : ∀ᶠ q in 𝓝 (0 : I → ℝ), ∀ t, 0 < t →
      HasDerivAt (eta q) (X q (eta q t)) t ∧ eta q t ∈ D.domain := by
    filter_upwards [C.parameters_open.mem_nhds C.zero_mem] with q hq
    intro t ht
    cases stable
    · have hnt : -t < 0 := by linarith
      have hd := ((B.unstable_orbit q hq).1 (-t) hnt.le).hasDerivAt
        (Iic_mem_nhds hnt)
      refine ⟨?_, (B.unstable_orbit q hq).2.2.1 (-t) hnt.le⟩
      simpa only [eta, X, Bool.false_eq_true, ↓reduceIte, Function.comp_def] using
        hd.scomp t (hasDerivAt_neg t)
    · refine ⟨?_, (B.stable_orbit q hq).2.2.1 t ht.le⟩
      simpa only [eta, X, ↓reduceIte, one_smul] using
        ((B.stable_orbit q hq).1 t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hcont (t : ℝ) (ht : 0 < t) : ContinuousAt (fun q ↦ eta q t) 0 := by
    have hjoint : ContDiffAt ℝ ∞ (fun z : (I → ℝ) × ℝ ↦ eta z.1 z.2) (0, t) := by
      cases stable
      · exact (B.unstable_joint 0 C.zero_mem (-t) (by linarith)).comp (0, t)
          (contDiffAt_fst.prodMk contDiffAt_snd.neg)
      · exact B.stable_joint 0 C.zero_mem t ht.le
    exact hjoint.continuousAt.comp (f := fun q : I → ℝ ↦ (q, t)) (x := 0)
      (continuousAt_id.prodMk continuousAt_const)
  have hlim : Tendsto (eta 0) atTop (𝓝 p) := by
    cases stable
    · exact (B.unstable_orbit 0 C.zero_mem).2.2.2.comp tendsto_neg_atTop_atBot
    · exact (B.stable_orbit 0 C.zero_mem).2.2.2
  have hentry := separatrixEndpointBoundedGraphHits D T C etaU etaS B stable
    mu lam hmu hlam L W a r g Ω hΩ hdiag G
  have hlate := G.eventually_graph_of_bounded_graph_hits D.domain D.domain_open hΩ
    (fun q _ ↦ hsmooth q) eta hode hcont hlim hentry
  obtain ⟨R, hR, hgraph⟩ := ((eventually_gt_atTop lower).and hlate).exists
  refine ⟨fun _ ↦ R, hR, continuousAt_const, ?_⟩
  filter_upwards [hgraph] with q hq
  exact hq.2

end Hilbert16.Melnikov

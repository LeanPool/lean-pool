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
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameSmallGraphOrbits
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameGraphRay
public import LeanPool.Hilbert16.Proof.Geometry.DividedConnectionField
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixConfinedSeedFirstHit

/-!
# Uniformly bounded graph hits of the selected separatrix

Source: §2.3, lines 232–249, and §2.4, lines 265–267, of
`Hilbert16_PowerLowerBound_Proof.tex`; PROOF_ROUTE Section 2 items 3–4.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- The actual selected branches meet the prescribed stable graph within a common
positive time bound near parameter zero. No continuity of the chosen hit times is
asserted. Source: §2.3, lines 232–249; §2.4, lines 265–267.
DAG: G06A_SeparatrixEndpointBoundedGraphHits.

Proof: put X equal to the divided field, with time reversed at the outgoing endpoint.
Its fixed endpoint jet in L is diag(-mu,lam). Construct an auxiliary parameter stable
graph in a sufficiently small ball contained in D.domain and G's affine ball, and
disjoint from a closed central-section patch about its reference crossing. The
parameter invariant-graph theorem's exponential bound confines all sufficiently
small seeds to G's ball. Applying G.confined identifies this auxiliary graph with g.

The reference orbit eventually lies on this graph, by endpoint convergence and the
confinement characterization. Its nonzero continuous radial coordinate tends to zero
on one signed ray, so the intermediate value theorem fills a punctured ray interval.
Choose a sufficiently late positive reference time and its nonzero graph seed. The
zero graph jet and inward diagonal scalar velocity show that the auxiliary seed tails
have the reference normalized endpoint ray. Smooth finite-time ODE dependence and
transverse section transport continue these seeds backwards to a smooth central
crossing with a continuous positive flight time. ODE uniqueness glues the passage to
its confined tail.

B.stable_unique or B.unstable_unique supplies a physical first-hit witness for the
actual selected coordinate. On the compact closures of the constructed tail and
passage, the factor 1+T*Z is bounded above and below by positive constants. Positive
time change aligns the physical and divided conventions, preserving endpoint rays
and order. Same-ray saddle half-orbit comparison orders the constructed and actual
crossings. The actual no-other-hit clause excludes a constructed section crossing
strictly inside the actual saddleward half-orbit.

For the other order, remove a short crossing interval from the compact reference
passage. The remainder avoids a small closed section patch by the reference first-hit
certificate. Compact avoidance persists for nearby passages; the small auxiliary
tail also misses this patch. Continuity of the actual coordinate puts its hit in the
patch, so comparison forces that hit into the short crossing interval. Transverse
uniqueness identifies it with the constructed crossing. Divided ODE uniqueness now
identifies the anchored actual trajectory through the chosen seed. Continuity of the
constructed positive flight time supplies one finite upper bound K after shrinking
parameters into W and C.parameters. This proves the stated bounded-hit conclusion.
No parameter-uniform infinite-time convergence is inferred from pointwise convergence;
T=0 and an empty parameter type are allowed. -/
theorem separatrixEndpointBoundedGraphHits {I : Type*} [Fintype I]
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
    : ∃ K : ℝ, ∀ᶠ q in 𝓝 (0 : I → ℝ), q ∈ W ∧
      ∃ s : ℝ, 0 < s ∧ s ≤ K ∧ ∃ b ∈ Ioo (-a) a,
        (if stable then etaS q s else etaU q (-s)) =
          (if stable then D.pointPlus else D.pointMinus) + L (b, g q b) := by
  let p := if stable then D.pointPlus else D.pointMinus
  let X : (I → ℝ) → Plane → Plane :=
    fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x
  let γ : ℝ → Plane := fun t ↦ if stable then D.gamma t else D.gamma (-t)
  have hp : p ∈ D.domain := by
    cases stable
    · exact D.curve_mem_domain 0 (D.interval_subset_arcDomain (by norm_num))
    · exact D.curve_mem_domain 1 (D.interval_subset_arcDomain (by norm_num))
  have hX : ContDiffOn ℝ ∞ (fun z : (I → ℝ) × Plane ↦ X z.1 z.2)
      (univ ×ˢ D.domain) :=
    (D.dividedField_joint_smooth T C.time_nonneg univ).const_smul _
  have hzero : ∀ q, X q p = 0 := by
    intro q
    cases stable
    · simp only [X, p, Bool.false_eq_true, ↓reduceIte,
        (D.dividedField_endpoint_jets T C.time_nonneg q).1.1, smul_zero]
    · simp only [X, p, ↓reduceIte,
        (D.dividedField_endpoint_jets T C.time_nonneg q).2.1, smul_zero]
  let ρ := if stable then C.incoming.radius else C.outgoing.radius
  have hρ : 0 < ρ := by
    cases stable
    · exact C.outgoing.radius_pos
    · exact C.incoming.radius_pos
  have havoid : Disjoint (Metric.ball p ρ) C.crossSection.image := by
    cases stable
    · simpa only [p, ρ, Bool.false_eq_true, ↓reduceIte, C.outgoing_equilibrium 0 C.zero_mem] using
        C.outgoing.ball_avoids_section 0 C.zero_mem
    · simpa only [p, ρ, ↓reduceIte, C.incoming_equilibrium 0 C.zero_mem] using
        C.incoming.ball_avoids_section 0 C.zero_mem
  let O := D.domain ∩ Metric.ball p ρ
  obtain ⟨V, d, hV, h0V, hVW, hd, hda, hsmall⟩ :=
    G.small_forward_orbits D.domain hX hzero mu lam hmu hlam
      hdiag O (D.domain_open.inter Metric.isOpen_ball)
      ⟨hp, Metric.mem_ball_self hρ⟩ inter_subset_left
  have hcurve : IsIntegralCurve γ (fun _ ↦ X 0) := by
    cases stable
    · intro t
      simpa only [γ, X, Bool.false_eq_true, ↓reduceIte, Function.comp_def] using
        ((D.gamma_divided_integralCurve T C.time_nonneg) (-t)).scomp t
          (hasDerivAt_neg t)
    · simpa only [γ, X, ↓reduceIte, one_smul] using
        D.gamma_divided_integralCurve T C.time_nonneg
  have hlim : Tendsto γ atTop (𝓝 p) := by
    cases stable
    · exact D.gamma_atBot.comp tendsto_neg_atTop_atBot
    · exact D.gamma_atTop
  have hne : ∀ t, γ t ≠ p := by
    intro t ht
    cases stable
    · change D.gamma (-t) = D.pointMinus at ht
      exact D.gamma_regular (-t) (ht ▸ D.X0_minus)
    · change D.gamma t = D.pointPlus at ht
      exact D.gamma_regular t (ht ▸ D.X0_plus)
  obtain ⟨σ, _, _, hgraph⟩ := G.reference_ray γ hcurve hlim hne
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ rfl)
  have hradlim : Tendsto (fun t ↦ (L.symm (γ t - p)).1) atTop (𝓝 0) := by
    have hz : Tendsto (fun t ↦ L.symm (γ t - p)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, map_zero] using
        L.symm.continuousAt.tendsto.comp (hlim.sub (tendsto_const_nhds (x := p)))
    exact (continuous_fst.tendsto (0 : ℝ × ℝ)).comp hz
  obtain ⟨R, hR, hRd, hRg⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hradlim.eventually (Ioo_mem_nhds (show -d < 0 by linarith) hd)).and hgraph)).exists
  let b := (L.symm (γ R - p)).1
  have hb : b ∈ Ioo (-a) a := ⟨by linarith [hRd.1], hRd.2.trans_le hda⟩
  have hbn : b ≠ 0 := by
    intro heq
    have hh := hRg.1
    change γ R = p + L (b, g 0 b) at hh
    rw [heq, G.zero 0 G.parameter_zero] at hh
    exact hne R (by simpa only [← Prod.zero_eq_mk, map_zero, add_zero] using hh)
  have href : (if stable then etaS 0 R else etaU 0 (-R)) = p + L (b, g 0 b) := by
    have heq : (if stable then etaS 0 R else etaU 0 (-R)) = γ R := by
      cases stable
      · exact B.unstable_reference (-R) (by linarith)
      · exact B.stable_reference R hR.le
    exact heq.trans hRg.1
  have hseed : ∀ q ∈ V, ∃ (δ : ℝ) (ζ : ℝ → ℝ × ℝ),
      0 < δ ∧ ζ 0 = (b, g q b) ∧
      (∀ t ∈ Ioi (-δ), p + L (ζ t) ∈ Metric.ball p ρ ∧
        ζ t ∈ Metric.ball 0 r ∧ HasDerivAt ζ (L.symm (X q (p + L (ζ t)))) t) ∧
      Tendsto ζ atTop (𝓝 0) := by
    intro q hq
    obtain ⟨δ, ζ, hδ, hζ, hode, hζlim⟩ := hsmall q hq b hRd
    exact ⟨δ, ζ, hδ, hζ, fun t ht ↦ ⟨(hode t ht).1.2, (hode t ht).2⟩, hζlim⟩
  obtain ⟨τ, hτ, hτ0, hhit⟩ := separatrixConfinedSeedFirstHit D T C etaU etaS B stable
    mu lam hmu hlam L W a r g Ω hΩ hdiag G V hV h0V hVW b R ρ hb hbn hR hρ
      havoid href hseed
  have hτpos : ∀ᶠ q in 𝓝 (0 : I → ℝ), 0 < τ q :=
    hτ.eventually (Ioi_mem_nhds (by simpa only [hτ0] using hR))
  have hτbound : ∀ᶠ q in 𝓝 (0 : I → ℝ), τ q < R + 1 :=
    hτ.eventually (Iio_mem_nhds (by rw [hτ0]; linarith))
  refine ⟨R + 1, ?_⟩
  filter_upwards [hhit, hτpos, hτbound] with q hq hpos hbound
  exact ⟨hq.1, τ q, hpos, hbound.le, b, hb, hq.2⟩

end Hilbert16.Melnikov

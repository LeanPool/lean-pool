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
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionEndpointLinearization
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointGraphSeed
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameBoundedGraphEntry

/-!
# Finite-time entry of the selected separatrices into a prescribed graph

Source: §2.3, lines 232–249; PROOF_ROUTE Section 2 items 3–4.
This is the geometric first-hit continuation step. Its conclusion concerns one
fixed finite time and does not assert uniform confinement at all subsequent times.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- The actual selected orbit lies on a prescribed endpoint stable graph at one
common positive finite time, after reversing time at the outgoing endpoint.

Source: §2.3, lines 232–249 and §2.4, lines 265–267; the finite-time continuation
part of the source's implicit stable-manifold argument.
DAG: G06A_SeparatrixEndpointGraphEntry.

Proof: Write p for the endpoint and X for the signed divided field. The positivity
of 1+T*Z follows from C.time_nonneg. Its vanishing perturbation jets make p a fixed
saddle with the displayed constant diagonal frame. Apply parametricInvariantGraphs
to the pulled-back field minus its diagonal part. Choose a small nonzero reference
radial coordinate b, of the sign selected by the reference orbit. Its uniform
exponential estimate confines its entire forward trajectory in a ball contained
in the original field domain and the ball of G. Choose this ball also disjoint
from a closed central section patch. Confinement for G identifies the initial
point with (b,g(q,b)); graph uniqueness identifies the small auxiliary graph with
G wherever used. Reference regularity prevents the reference radial coordinate
from vanishing, and its continuous limit zero fills a punctured ray by the
intermediate value theorem. Thus b can be chosen at an actual finite reference
time. The zero graph jet and inward scalar velocity -mu*b+o(b) give the same
normalized eigenray for all nearby parameters; the trajectories cannot cross zero.

Transport this smoothly varying graph point backwards along the finite reference
segment to the central section. Smooth ODE dependence and transverse section
transport supply a nearby crossing and a continuous flight time. Glue the finite
passage to the local tail by ODE uniqueness. The actual coordinate in B has a
physical hit witness by stable_unique or unstable_unique. Positive time change
on the compact passages and tails puts this witness and the constructed orbit
in the same time convention and preserves their labeled rays and order of hits.
The factor is bounded above and away from zero there. Uniqueness identifies the
converted actual witness with the anchored eta orbit.

Saddle half-orbit comparison orders the actual and constructed section endpoints.
The no-other-hit condition of the actual witness excludes a constructed hit lying
strictly in its saddleward tail. For the other order, remove a short terminal
crossing interval from the compact reference passage. This remaining compact set
misses the closed central section patch by the reference first-hit certificate.
Compact first-hit stability preserves this avoidance at nearby parameters. The
constructed local tail misses the patch by its small-ball confinement. Continuity
of the actual selector keeps its endpoint in the patch, so it must lie in the
terminal crossing interval. Transverse uniqueness identifies the endpoints.
The actual and constructed anchored curves therefore agree by ODE uniqueness.

At the reference parameter, choose one fixed positive time R beyond the local
seed time with radial coordinate strictly inside (-a,a). Continuous dependence
of the flight time and finite-time flow permits the same R for nearby parameters.
Local graph invariance on this finite portion identifies the point at time R
with p+L(b(q),g(q,b(q))). Its radial coordinate remains inside (-a,a) by continuity.
Intersect with W and C.parameters. This proves precisely the finite-time entry
claim, without inferring uniform tail convergence from the pointwise limits in B.
No estimate uniform in T is used, and empty parameter types are allowed. -/
theorem separatrixEndpointGraphEntry {I : Type*} [Fintype I]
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
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ q in 𝓝 (0 : I → ℝ),
      q ∈ W ∧ ∃ b ∈ Ioo (-a) a,
        (if stable then etaS q R else etaU q (-R)) =
          (if stable then D.pointPlus else D.pointMinus) + L (b, g q b) := by
  let p := if stable then D.pointPlus else D.pointMinus
  let X : (I → ℝ) → Plane → Plane :=
    fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x
  let eta : (I → ℝ) → ℝ → Plane :=
    fun q t ↦ if stable then etaS q t else etaU q (-t)
  obtain ⟨b, τ, hb, _, hτ, _, hhit⟩ :=
    separatrixEndpointGraphSeed D T C etaU etaS B stable mu lam hmu hlam
      L W a r g Ω hΩ hdiag G
  have hbounded : ∀ᶠ q in 𝓝 (0 : I → ℝ), τ q < τ 0 + 1 :=
    hτ.eventually (Iio_mem_nhds (by linarith))
  have hentry : ∃ K : ℝ, ∀ᶠ q in 𝓝 (0 : I → ℝ), q ∈ W ∧
      ∃ s : ℝ, 0 < s ∧ s ≤ K ∧ ∃ b ∈ Ioo (-a) a,
        eta q s = p + L (b, g q b) := by
    refine ⟨τ 0 + 1, ?_⟩
    filter_upwards [hhit, hbounded] with q hq hbound
    exact ⟨hq.1, τ q, hq.2.1, hbound.le, b, hb, hq.2.2⟩
  have hX : ∀ q ∈ W, ContDiffOn ℝ 1 (X q) D.domain := by
    intro q _
    have hj := (D.dividedField_endpoint_jet T C.time_nonneg stable).1
    exact ((hj.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx ↦ ⟨mem_univ q, hx⟩)).const_smul
        (if stable then (1 : ℝ) else -1)).of_le (by simp)
  have hparams := C.parameters_open.mem_nhds C.zero_mem
  have hode : ∀ᶠ q in 𝓝 (0 : I → ℝ), ∀ t, 0 < t →
      HasDerivAt (eta q) (X q (eta q t)) t ∧ eta q t ∈ D.domain := by
    filter_upwards [hparams] with q hq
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
  have hcont : ∀ t, 0 < t → ContinuousAt (fun q ↦ eta q t) 0 := by
    intro t ht
    cases stable
    · exact (B.unstable_joint 0 C.zero_mem (-t) (by linarith)).continuousAt.comp
        (f := fun q : I → ℝ ↦ (q, -t)) (x := 0)
        (continuousAt_id.prodMk continuousAt_const)
    · exact (B.stable_joint 0 C.zero_mem t ht.le).continuousAt.comp
        (f := fun q : I → ℝ ↦ (q, t)) (x := 0)
        (continuousAt_id.prodMk continuousAt_const)
  have hlim : Tendsto (eta 0) atTop (𝓝 p) := by
    cases stable
    · exact (B.unstable_orbit 0 C.zero_mem).2.2.2.comp tendsto_neg_atTop_atBot
    · exact (B.stable_orbit 0 C.zero_mem).2.2.2
  exact G.entry_of_bounded_graph_hits D.domain D.domain_open hΩ hX eta
    hode hcont hlim hentry

end Hilbert16.Melnikov

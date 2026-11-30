/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchFamilies
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameGraphRegularity
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameGraphIntermediateHit
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameGraphBackwardTransfer
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousRadialHit
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixEndpointLateGraphHit

/-!
# Continuing a prescribed graph point onto the selected separatrix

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

/-- A prescribed nonzero reference graph point continues to a graph hit of the actual
selected separatrix, with a flight time continuous at the base parameter.

Source: §2.3, lines 232–249; §2.4, lines 265–267; PROOF_ROUTE Section 2 items 3–4.
DAG: G06A_SeparatrixEndpointGraphFlight. This is the geometric construction obligation;
no supplied radial time selector is assumed or identified here.

Proof: write X for the divided field, reversing time at the outgoing endpoint p.
The positive time factor is supplied by C.time_nonneg. Its endpoint value is zero and
its fixed derivative is diagonal in L, with eigenvalues -mu and lam. Apply the parameter
invariant-graph theorem in an arbitrarily small ball whose closure is inside D.domain,
inside G's ball and disjoint from a closed patch of the central section. The uniform
exponential estimate confines the auxiliary graph orbits to G's ball; G.confined then
identifies their graph with g on a common small radial interval.

Convergence of the reference branch puts its late tail in that ball and hence on g.
The tail is nonstationary. Its continuous nonzero radial coordinate has constant sign
and tends to zero, so the intermediate value theorem fills a punctured interval of
that sign. Choose a later small nonzero reference seed in this interval. The zero jet
of g and the inward scalar speed identify the normalized endpoint ray with the one
specified in C. Smooth dependence and transverse section transport continue this seed
backwards to the central section, giving a continuous finite flight time and a smooth
section point. Glue this passage to the auxiliary tail by ODE uniqueness.

Use B.stable_unique or B.unstable_unique to obtain a physical first-hit witness for
C's actual coordinate. The positive factor 1+T*Z is bounded above and away from zero
on each compact tail-plus-passage closure; positive time change puts the witness and
constructed orbit in the same time convention and preserves rays and hit order.
Same-ray saddle half-orbit comparison places one section endpoint on the other orbit.
The actual no-other-hit clause excludes a constructed crossing strictly inside the
actual saddleward half-orbit.

For the reverse order, remove a small terminal crossing interval from the compact
reference passage. The rest avoids the chosen closed section patch by the reference
first-hit certificate. Compact first-hit stability preserves this avoidance nearby;
the small auxiliary tail misses the patch as well. The actual selected coordinate is
continuous and zero at parameter zero, so its hit lies in the patch. Comparison thus
places that hit in the terminal interval, where transverse uniqueness identifies it
with the constructed hit. ODE uniqueness identifies the anchored actual trajectory
with the constructed graph trajectory up to the chosen late seed.

It remains to continue along the same graph arc back to the prescribed b. On the
punctured graph interval the scalar speed cannot vanish: local invariance would then
make the whole vector field zero, and ODE uniqueness would contradict the convergent
nonzero orbit furnished by G.orbit. Its sign is therefore constant on each component,
and is inward by the diagonal endpoint jet. Local invariance, convergence and scalar
monotonicity keep the reference segment between b and the later seed in the same graph
component. Smooth finite-time dependence preserves this passage for nearby parameters.
The nonzero radial derivative at R gives, by the implicit function theorem, a continuous
time sigma(q), with sigma(0)=R, at which the transported graph arc has first coordinate b.
Its second coordinate is g(q,b) by local invariance. Intersect the parameter neighborhood
with W and C.parameters. This proves the asserted actual graph hit. No uniform tail
convergence is inferred from pointwise endpoint convergence; T=0 and empty I are allowed. -/
theorem separatrixEndpointGraphFlight {I : Type*} [Fintype I]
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
    (b R : ℝ)
    (hb : b ∈ Ioo (-a) a) (_hbn : b ≠ 0) (hR : 0 < R)
    (href : (if stable then etaS 0 R else etaU 0 (-R)) =
      (if stable then D.pointPlus else D.pointMinus) + L (b, g 0 b))
    (htrans : deriv (fun t ↦ (L.symm
      ((if stable then etaS 0 t else etaU 0 (-t)) -
        (if stable then D.pointPlus else D.pointMinus))).1) R ≠ 0) :
    ∃ σ : (I → ℝ) → ℝ, σ 0 = R ∧ ContinuousAt σ 0 ∧
      ∀ᶠ q in 𝓝 (0 : I → ℝ),
        (if stable then etaS q (σ q) else etaU q (-σ q)) =
          (if stable then D.pointPlus else D.pointMinus) + L (b, g q b) := by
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
  have hjoint (t : ℝ) (ht : 0 < t) :
      ContDiffAt ℝ ∞ (fun z : (I → ℝ) × ℝ ↦ eta z.1 z.2) (0, t) := by
    cases stable
    · exact (B.unstable_joint 0 C.zero_mem (-t) (by linarith)).comp (0, t)
        (contDiffAt_fst.prodMk contDiffAt_snd.neg)
    · exact B.stable_joint 0 C.zero_mem t ht.le
  let f : (I → ℝ) × ℝ → ℝ := fun z ↦ (L.symm (eta z.1 z.2 - p)).1
  have hf : ContDiffAt ℝ ∞ f (0, R) :=
    (L.symm.contDiff.contDiffAt.comp (0, R) ((hjoint R hR).sub contDiffAt_const)).fst
  obtain ⟨σ, hσ0, hσ, hlevel⟩ := continuousRadialHit f 0 R hf htrans
  have hbase : f (0, R) = b := by
    change (L.symm (eta 0 R - p)).1 = b
    change eta 0 R = p + L (b, g 0 b) at href
    rw [href]
    simp
  obtain ⟨τ, hτ0, hτ, hlate⟩ := separatrixEndpointLateGraphHit D T C etaU etaS B
    stable mu lam hmu hlam L W a r g Ω hΩ hdiag G R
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
  have hgraph := G.graph_at_earlier_time D.domain D.domain_open hΩ (fun q _ ↦ hsmooth q)
    eta hode (fun t ht ↦ (hjoint t ht).continuousAt) σ τ hσ.continuousAt hτ
    (by simpa only [hσ0] using hR) (by simpa only [hσ0] using hτ0)
    b hb (by simpa only [hσ0] using href) hlate
  refine ⟨σ, hσ0, hσ.continuousAt, ?_⟩
  filter_upwards [hgraph, hlevel] with q hq hl
  have hr : (L.symm (eta q (σ q) - p)).1 = b := hl.trans hbase
  change eta q (σ q) = p + L ((L.symm (eta q (σ q) - p)).1,
    g q (L.symm (eta q (σ q) - p)).1) at hq
  rw [hr] at hq
  exact hq

end Hilbert16.Melnikov

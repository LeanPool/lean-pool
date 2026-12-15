/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchFamilies
public import LeanPool.Hilbert16.Proof.Analysis.CompactHitSelection
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixReferenceTailRay
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixConfinedRayBoundedHit

/-!
# First-hit identification for smooth seeds with a common confined endpoint ray

Source: §2.3, lines 232–249; §2.4, lines 265–267. This isolates the remaining
finite passage and first-hit comparison from stable-graph and ray constructions.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- A smooth seed with section-avoiding tails on one fixed endpoint ray continues
back to the selected central hit with a continuous divided flight time.

Source: §2.3, lines 232–249; §2.4, lines 265–267; PROOF_ROUTE Section 2 items 3–4.
DAG: G06A_SeparatrixConfinedRayFirstHit. This is the remaining geometric obligation;
no stable graph, radial coordinate, diagonalization or time selector is assumed.

Proof: use the signed divided field, reversing the outgoing time. It is smooth on
D.domain since C.time_nonneg makes the divisor at least one. Smooth ODE dependence
continues the smooth seed backwards along the finite reference passage of length R.
The central section is transverse to the reference field, and hence to the signed
divided field. Regular section transport supplies a smooth nearby crossing and a
positive continuous flight time equal to R at zero. Uniqueness glues this finite
passage to each supplied tail. At parameter zero the glued orbit is the reference
orbit, by uniqueness through the seed. Its normalized limit identifies the fixed
ray v with the incoming or outgoing ray prescribed by C, using the regular embedded
reference arc's endpoint tangent. Thus v is a unit vector and the nearby constructed
half-orbits have precisely the prescribed ray.

Obtain a physical first-hit witness at the selected coordinate from B.stable_unique
or B.unstable_unique. The convergent constructed tail together with its limit has
compact closure inside D.domain, and the finite passage is compact there. The same
holds for the selected witness, using its limit, its local ball and its corridor.
On each such compact set the positive time factor has a finite upper bound and a
positive lower bound. Positive time change therefore preserves infinite half-times,
limits, normalized rays and the ordering of spatial hits. Same-ray saddle half-orbit
comparison orders the two physical section crossings. The selected witness's
no-other-hit clause excludes a constructed crossing strictly inside its saddleward
half-orbit.

For the reverse order, choose a small closed section patch about the reference hit.
Remove a short interval adjacent to the crossing from the compact reference passage.
Its remaining part misses this closed patch: the reference selected first-hit witness,
positive time change and uniqueness exclude any other reference section crossing.
Compact first-hit stability preserves this avoidance for nearby passages. The entire
supplied tail avoids the section by havoid. Continuity and the zero reference value
of the selected coordinate place the selected hit in the chosen patch. Consequently
comparison places it within the short crossing interval. Transverse uniqueness in
that interval identifies the selected and constructed hits. Uniqueness for the divided
ODE identifies the anchored actual orbit with the constructed one through the seed.
Intersect all parameter neighborhoods with V and C.parameters. Extend the continuous
local flight-time function arbitrarily outside its neighborhood; its reference value
and continuity at zero are unchanged. No uniform infinite-time convergence is used. -/
theorem separatrixConfinedRayFirstHit {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) (stable : Bool)
    (V : Set (I → ℝ)) (hV : IsOpen V) (h0V : (0 : I → ℝ) ∈ V)
    (u : (I → ℝ) → Plane) (hu : ContDiffOn ℝ ∞ u V)
    (R ρ : ℝ) (hR : 0 < R) (hρ : 0 < ρ)
    (havoid : Disjoint (Metric.ball (if stable then D.pointPlus else D.pointMinus) ρ)
      C.crossSection.image)
    (href : (if stable then etaS 0 R else etaU 0 (-R)) = u 0)
    (v : Plane)
    (htail : ∀ q ∈ V, ∃ (δ : ℝ) (γ : ℝ → Plane),
      0 < δ ∧ γ 0 = u q ∧
      (∀ t ∈ Ioi (-δ),
        γ t ∈ Metric.ball (if stable then D.pointPlus else D.pointMinus) ρ ∧
        γ t ∈ D.domain ∧ HasDerivAt γ
          ((if stable then (1 : ℝ) else -1) • D.dividedField T q (γ t)) t) ∧
      Tendsto γ atTop (𝓝 (if stable then D.pointPlus else D.pointMinus)) ∧
      Tendsto (fun t ↦ ‖γ t - (if stable then D.pointPlus else D.pointMinus)‖⁻¹ •
        (γ t - (if stable then D.pointPlus else D.pointMinus))) atTop (𝓝 v)) :
    ∃ τ : (I → ℝ) → ℝ, ContinuousAt τ 0 ∧ τ 0 = R ∧
      ∀ᶠ q in 𝓝 (0 : I → ℝ), (if stable then etaS q (τ q) else etaU q (-τ q)) = u q := by
  obtain ⟨δ, γ, hδ, hγzero, hγ, _, hγray⟩ := htail 0 h0V
  have hbase : (if stable then D.gamma R else D.gamma (-R)) = γ 0 := by
    rw [hγzero, ← href]
    cases stable
    · exact (B.unstable_reference (-R) (by linarith)).symm
    · exact (B.stable_reference R hR.le).symm
  have hray := separatrixReferenceTailRay D T C.time_nonneg stable R γ hbase
    (fun t ht ↦ (hγ t (show -δ < t by linarith)).2) v hγray
  have hbounded := separatrixConfinedRayBoundedHit D T C etaU etaS B stable V hV h0V
    u hu R ρ hR hρ havoid href (by simpa only [← hray] using htail)
  let c : (I → ℝ) → ℝ → Plane :=
    fun q t ↦ if stable then etaS q t else etaU q (-t)
  have hc : ∀ t ∈ Icc (R / 2) (2 * R),
      ContinuousAt (fun z : (I → ℝ) × ℝ ↦ c z.1 z.2) (0, t) := by
    intro t ht
    have ht0 : 0 ≤ t := (half_pos hR).le.trans ht.1
    cases stable
    · exact ((B.unstable_joint 0 C.zero_mem (-t) (neg_nonpos.mpr ht0)).comp (0, t)
        (contDiffAt_fst.prodMk contDiffAt_snd.neg)).continuousAt
    · exact (B.stable_joint 0 C.zero_mem t ht0).continuousAt
  have huniq : ∀ t ∈ Icc (R / 2) (2 * R), c 0 t = u 0 → t = R := by
    intro t ht heq
    have ht0 : 0 ≤ t := (half_pos hR).le.trans ht.1
    rw [← href] at heq
    cases stable
    · change etaU 0 (-t) = etaU 0 (-R) at heq
      rw [B.unstable_reference (-t) (neg_nonpos.mpr ht0),
        B.unstable_reference (-R) (neg_nonpos.mpr hR.le)] at heq
      exact neg_injective (D.gamma_injective heq)
    · change etaS 0 t = etaS 0 R at heq
      rw [B.stable_reference t ht0, B.stable_reference R hR.le] at heq
      exact D.gamma_injective heq
  obtain ⟨τ, hτ, hτ0, hhit⟩ := compactHitSelection (0 : I → ℝ) R
    (Icc (R / 2) (2 * R)) isCompact_Icc c u hc
    (hu.continuousOn.continuousAt (hV.mem_nhds h0V)) huniq hbounded
  exact ⟨τ, hτ, hτ0, hhit.mono (fun _ hq ↦ hq.2)⟩

end Hilbert16.Melnikov

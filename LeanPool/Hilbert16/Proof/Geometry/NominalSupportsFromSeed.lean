/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.NominalSeedPreparationWitness
public import LeanPool.Hilbert16.Proof.Geometry.NominalPreparationCoreWitness
public import LeanPool.Hilbert16.Proof.Geometry.NominalCoreEnlargementWitness
public import LeanPool.Hilbert16.Proof.Geometry.SupportedCornerTransition

/-! # Witness-preserving cyclic support conversion
Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5. -/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Assemble supported corner transitions on the same faces and supports.
Intersect the parameter neighborhoods and take a common positive radius. The result
retains the original centered-output condition of each transition.

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.4, lines 253–280.
DAG: G11B_NominalSupportsFromSeed. -/
theorem nominalSupportsFromSeed {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (S : NominalSupportSeed D₀)
    (hhits : ∀ k : Edge s,
      ContDiffOn ℝ ∞ (D₀.localData k).stableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData k).unstableCoordinate D₀.parameters)
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ k : Edge s, ∀ x ∈ Ioo 0 a,
      (finTwoArrowEquiv ℝ) ((D₀.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    ∃ (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
      (ε buffer : ℝ) (R : TransitionMaps D N) (K : CompactSupports D)
      (H : Edge s → Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
      (u v speed : Edge s → ℝ)
      (A B : Edge s → Parameters s → (ℝ × ℝ) → ℝ)
      (tube : Edge s → OpenPartialHomeomorph
        (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
      (lo hi width : Edge s → ℝ),
      let box := fun k ↦ Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)
      let closedBox := fun k ↦ Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)
      let quadrant := fun k ↦ Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k)
      let initialPatch := (D.localData (last s)).crossSection.parametrization ''
        Icc (-buffer) buffer
      (D.parameters ⊆ S.D.parameters ∧
      H = S.H ∧ u = S.u ∧ v = S.v ∧
      (∀ k, (D.localData k).incoming.radius = (S.D.localData k).incoming.radius) ∧
      (∀ k, (D.localData k).outgoing.radius = (S.D.localData k).outgoing.radius) ∧
      (∀ p ∈ D.parameters, HostSectionGaps.gap D p = HostSectionGaps.gap S.D p)) ∧
      D.parameters ⊆ D₀.parameters ∧ IsOpen D.parameters ∧ (0 : Parameters s) ∈ D.parameters ∧
      D.sectionPosition = D₀.sectionPosition ∧
      (∀ k, (D.localData k).crossSection.radius ≤ (D₀.localData k).crossSection.radius ∧
        (D.localData k).crossSection.parametrization =
          (D₀.localData k).crossSection.parametrization ∧
        (D.localData k).crossSection.coordinate = (D₀.localData k).crossSection.coordinate ∧
        ∀ p ∈ D.parameters,
          (D.localData k).stableCoordinate p = (D₀.localData k).stableCoordinate p ∧
          (D.localData k).unstableCoordinate p = (D₀.localData k).unstableCoordinate p) ∧
      0 < ε ∧ 0 < buffer ∧
      (D.localData (last s)).crossSection.radius < buffer ∧
      buffer < width (last s) ∧
      (∀ k, (D.localData k).crossSection.radius < width k ∧
        width k < (D₀.localData k).crossSection.radius) ∧
      (∀ k, R.domain k = D.parameters ×ˢ Ioo (0 : ℝ) ε) ∧
      (∀ k, K.incoming k ⊆ N.incoming k ∧ K.corner k ⊆ N.corner k ∧
        K.outgoing k ⊆ N.outgoing k) ∧
      (∀ k l, k ≠ l → Disjoint (K.corner k) (K.corner l)) ∧
      (∀ k l, k ≠ l → Disjoint (K.incoming k) (K.incoming l)) ∧
      (∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.outgoing l)) ∧
      (∀ k l, k ≠ l → Disjoint (K.incoming k) (K.corner l)) ∧
      (∀ k l, k ≠ l → Disjoint (K.outgoing k) (K.corner l)) ∧
      (∀ k l, k ≠ ChebyshevGeometry.next l →
        Disjoint (K.incoming k) (K.outgoing l)) ∧
      (∀ k, Disjoint (K.corner k) initialPatch) ∧
      (∀ k, k ≠ ChebyshevGeometry.next (last s) →
        Disjoint (K.incoming k) initialPatch) ∧
      (∀ k, k ≠ last s → Disjoint (K.outgoing k) initialPatch) ∧
      (∀ k, 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters, box k ⊆ (H k p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k ∧
          H k p '' closedBox k ⊆ K.corner k ∧
          N.sector p k = H k p '' quadrant k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H k z.1).symm z.2)
          {z | z.1 ∈ D.parameters ∧ z.2 ∈ H k z.1 '' box k} ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B k z.1 z.2)
          (D.parameters ×ˢ box k) ∧
        (∀ p ∈ D.parameters,
          A k p 0 / B k p 0 = perturbedRatio d p.2 k ∧
          ∀ z ∈ box k, speed k ≤ A k p z ∧ speed k ≤ B k p z ∧
            fderiv ℝ (H k p) z (-z.1 * A k p z, z.2 * B k p z) =
              parameterField d T p (H k p z)) ∧
        H k 0 (u k, 0) =
          HostSectionGaps.edgePoint d (previous k) (D.incomingCut (previous k)) ∧
        H k 0 (0, v k) = HostSectionGaps.edgePoint d k (D.outgoingCut k) ∧
        (finTwoArrowEquiv ℝ) '' (H k 0 '' quadrant k) ⊆ ChebyshevData.domain s) ∧
      (∀ k, ∀ p ∈ D.parameters, ∀ x ∈ Ioo (0 : ℝ) ε,
        ∃ entry exit a b : ℝ,
          0 < entry ∧ entry < exit ∧ exit < R.flight k p x ∧
          a ∈ Ioo (0 : ℝ) (v k) ∧ b ∈ Ioo (0 : ℝ) (u k) ∧
          R.path k p x entry = H k p (u k, a) ∧
          R.path k p x exit = H k p (b, v k) ∧
          (∀ t ∈ Icc 0 entry, R.path k p x t ∈ K.incoming k) ∧
          (∀ t ∈ Icc entry exit,
            R.path k p x t ∈ H k p '' (Ioc (0 : ℝ) (u k) ×ˢ Ioc (0 : ℝ) (v k))) ∧
          (∀ t ∈ Icc exit (R.flight k p x), R.path k p x t ∈ K.outgoing k)) ∧
      (∀ e, lo e < 0 ∧ 0 < hi e ∧ 0 < width e ∧
        (tube e).source =
          D.parameters ×ˢ (Ioo (lo e) (hi e) ×ˢ Ioo (-width e) (width e)) ∧
        ContDiffOn ℝ ∞ (tube e) (tube e).source ∧
        ContDiffOn ℝ ∞ (tube e).symm (tube e).target ∧
        (∀ z ∈ (tube e).source, (tube e z).1 = z.1) ∧
        (∀ z ∈ (tube e).target, ((tube e).symm z).1 = z.1) ∧
        (∀ z ∈ K.outgoing e ∪ K.incoming (ChebyshevGeometry.next e),
          ((0 : Parameters s), z) ∈ (tube e).target) ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width e) (width e),
          (tube e (p, (0, r))).2 = (D.localData e).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo e) (hi e),
          ∀ r ∈ Ioo (-width e) (width e),
            HasDerivAt (fun a ↦ (tube e (p, (a, r))).2)
              (parameterField d T p (tube e (p, (t, r))).2) t)) := by
  classical
  obtain ⟨P, pP, hHP, huP, hvP, hriP, hroP, hgapP⟩ := S.toPreparationWitness
  obtain ⟨C, pC, hHC, huC, hvC, hriC, hroC, hgapC⟩ :=
    P.toCoreWitness (fun k ↦ ⟨(hhits k).1.continuousOn, (hhits k).2.continuousOn⟩)
  obtain ⟨G, pG, hHG, huG, hvG, hriG, hroG, hgapG⟩ := C.enlargeWitness
  choose W radius hW hzero hsub hradius hlocal using
    fun k ↦ supportedCornerTransition hT G hhits hinward k
  let V : Set (Parameters s) := ⋂ k, W k
  have hV : IsOpen V := isOpen_iInter_of_finite hW
  have hVzero : (0 : Parameters s) ∈ V := mem_iInter.mpr hzero
  have hVW (k : Edge s) : V ⊆ W k := fun _ hp ↦ mem_iInter.mp hp k
  have hVD : V ⊆ G.D.parameters := (hVW (last s)).trans (hsub (last s))
  let radii := Finset.univ.image radius
  have hne : radii.Nonempty := ⟨radius (last s), Finset.mem_image.mpr
    ⟨last s, Finset.mem_univ _, rfl⟩⟩
  let ε : ℝ := radii.min' hne
  have hε : 0 < ε := (Finset.lt_min'_iff _ _).mpr (by
    intro r hr
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    exact hradius k)
  have hεle (k : Edge s) : ε ≤ radius k :=
    Finset.min'_le radii _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  let G' := G.restrictParameters V hV hVzero hVD
  have hlocal' (k : Edge s) (z : V ×ˢ Ioo (0 : ℝ) ε) :=
    hlocal k z.val.1 (hVW k z.property.1) z.val.2
      ⟨z.property.2.1, z.property.2.2.trans_le (hεle k)⟩
  choose passage flight path hreal hpaths using hlocal'
  let R : TransitionMaps G'.D G'.N := {
    domain := fun _ ↦ V ×ˢ Ioo (0 : ℝ) ε
    domain_open := fun _ ↦ hV.prod isOpen_Ioo
    passage := fun k p x ↦ if h : (p, x) ∈ V ×ˢ Ioo (0 : ℝ) ε then
      passage k ⟨(p, x), h⟩ else 0
    flight := fun k p x ↦ if h : (p, x) ∈ V ×ˢ Ioo (0 : ℝ) ε then
      flight k ⟨(p, x), h⟩ else 0
    path := fun k p x ↦ if h : (p, x) ∈ V ×ˢ Ioo (0 : ℝ) ε then
      path k ⟨(p, x), h⟩ else fun _ ↦ 0
    realizes := by
      rintro k ⟨p, x⟩ hz
      simp only [dite_eq_left hz]
      exact ⟨hz.1, (hreal k ⟨(p, x), hz⟩).2⟩ }
  refine ⟨G'.D, G'.N, ε, G'.buffer, R, G'.K, G'.H, G'.u, G'.v, G'.speed,
    G'.A, G'.B, G'.tube, G'.lo, G'.hi, G'.width,
    ⟨hVD.trans (pG.trans (pC.trans pP)), hHG.trans (hHC.trans hHP),
      huG.trans (huC.trans huP), hvG.trans (hvC.trans hvP),
      (fun k ↦ (hriG k).trans ((hriC k).trans (hriP k))),
      (fun k ↦ (hroG k).trans ((hroC k).trans (hroP k))),
      (fun p hp ↦ (hgapG p (hVD hp)).trans
        ((hgapC p (pG (hVD hp))).trans (hgapP p (pC (pG (hVD hp))))))⟩,
    G'.parameters_sub, G'.parameters_open, G'.zero_mem, G'.position, G'.sections,
    hε, G'.buffer_pos, G'.radius_buffer, G'.buffer_width, G'.widths,
    (fun _ ↦ rfl), G'.support_sub, G'.corner_corner, G'.incoming_incoming,
    G'.outgoing_outgoing, G'.incoming_corner, G'.outgoing_corner, G'.incoming_outgoing,
    G'.corner_patch, G'.incoming_patch, G'.outgoing_patch, G'.charts, ?_, G'.tubes⟩
  intro k p hp x hx
  have hz : (p, x) ∈ V ×ˢ Ioo (0 : ℝ) ε := ⟨hp, hx⟩
  simpa only [R, dite_eq_left hz, G', NominalSupportGeometry.restrictParameters] using hpaths
    k ⟨(p, x), hz⟩

end Hilbert16.HostCyclicPassage

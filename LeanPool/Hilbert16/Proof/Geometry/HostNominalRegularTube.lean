/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.HostEdgeSpeed
public import LeanPool.Hilbert16.Proof.Geometry.RegularArcOrbit
public import LeanPool.Hilbert16.Proof.Analysis.EmbeddedRegularTube

/-! # A single nominal regular tube across both halves of a source edge

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- The original signed section extends to a smooth parameter-dependent flow tube
containing the entire closed source arc between the two nominal cuts.

Source: §2.4, lines 253–280, the regular-edge part of the cyclic neighborhood construction.
DAG: G11B_HostNominalRegularTube.
Proof: apply the positive edge-speed theorem and the reciprocal-clock parametrization
of a regular arc. Its strictly increasing clock reaches the outgoing cut, section,
and incoming cut in that order. Translate time so that the section occurs at zero.
Buffer the two finite cut times by one unit, retaining regularity and injectivity on
the whole larger interval. The section's smooth left inverse proves it is an embedding;
its transversality is exactly the determinant hypothesis of embeddedRegularTube, up to
sign and the fixed plane/pair coordinate equivalence. Apply that theorem to the globally
smooth polynomial field. Transport the target of its augmented chart back to Plane.
The same increasing clock identifies every point of the closed cut-to-cut arc with a
zero-transverse-coordinate tube point. The transported chart retains both smoothness
statements, the parameter coordinate, the original section, and the actual ODE. -/
theorem hostNominalRegularTube {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) (D : HostSectionGaps.Data d T) (e : Edge s) :
    ∃ (W : Set (Parameters s)) (lo hi width : ℝ)
      (tube : OpenPartialHomeomorph (Parameters s × (ℝ × ℝ)) (Parameters s × Plane)),
      IsOpen W ∧ (0 : Parameters s) ∈ W ∧ lo < 0 ∧ 0 < hi ∧
      0 < width ∧ width < (D.localData e).crossSection.radius ∧
      tube.source = W ×ˢ (Ioo lo hi ×ˢ Ioo (-width) width) ∧
      ContDiffOn ℝ ∞ tube tube.source ∧ ContDiffOn ℝ ∞ tube.symm tube.target ∧
      (∀ z ∈ tube.source, (tube z).1 = z.1) ∧
      (∀ z ∈ tube.target, (tube.symm z).1 = z.1) ∧
      (∀ r ∈ Icc (D.outgoingCut e) (D.incomingCut e),
        ((0 : Parameters s), edgePoint d e r) ∈ tube.target) ∧
      (∀ p ∈ W, ∀ r ∈ Ioo (-width) width,
        (tube (p, (0, r))).2 = (D.localData e).crossSection.parametrization r) ∧
      (∀ p ∈ W, ∀ t ∈ Ioo lo hi, ∀ r ∈ Ioo (-width) width,
        HasDerivAt (fun a ↦ (tube (p, (a, r))).2)
          (parameterField d T p (tube (p, (t, r))).2) t) := by
  let C := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let X : Parameters s → (ℝ × ℝ) → ℝ × ℝ :=
    fun p z ↦ C.symm (parameterField d T p (C z))
  let S := (D.localData e).crossSection
  let σ : ℝ → ℝ × ℝ := fun r ↦ C.symm (S.parametrization r)
  have hX : ContDiff ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ X z.1 z.2) := by
    dsimp only [X]
    have hh := C.symm.contDiff.comp ((parameterField_contDiff d T).comp
      ((contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Parameters s × (ℝ × ℝ) → Parameters s)).prodMk
        (C.contDiff.comp contDiff_snd)))
    simpa only [Function.comp_def] using hh
  obtain ⟨speed, Uc, Ua, hUc, hUa, hcU, haU, hc, ha, ha0, ha1, hpos, hspeed⟩ :=
    hostEdgeSpeed d T hT 0 (by simpa [ratioRadius] using half_pos (d.ratio_pos (last s))) e
  obtain ⟨_, _, _, θ, _, hmono, hrange, _, hinj, _, _, hode, _⟩ :=
    regularArcOrbit (d.labeling.geometry.edge e) speed (X 0) Uc Ua hUc hUa hcU haU hc ha
      (d.labeling.geometry.edge_injective e) (d.labeling.geometry.edge_regular e)
      ha0 ha1 hpos hspeed
  have hθ (t : ℝ) : θ t ∈ Ioo (0 : ℝ) 1 := hrange ▸ mem_range_self t
  obtain ⟨t₀, ht₀⟩ := (hrange.symm ▸ D.sectionPosition_mem e :
    D.sectionPosition e ∈ range θ)
  obtain ⟨tminus, htminus⟩ := (hrange.symm ▸ (show D.outgoingCut e ∈ Ioo (0 : ℝ) 1 from
    ⟨(D.outgoingCut_mem e).1, (D.outgoingCut_mem e).2.trans (D.sectionPosition_mem e).2⟩) :
    D.outgoingCut e ∈ range θ)
  obtain ⟨tplus, htplus⟩ := (hrange.symm ▸ (show D.incomingCut e ∈ Ioo (0 : ℝ) 1 from
    ⟨(D.sectionPosition_mem e).1.trans (D.incomingCut_mem e).1, (D.incomingCut_mem e).2⟩) :
    D.incomingCut e ∈ range θ)
  have hminus : tminus < t₀ := hmono.lt_iff_lt.mp (by rw [htminus, ht₀]; exact
    (D.outgoingCut_mem e).2)
  have hplus : t₀ < tplus := hmono.lt_iff_lt.mp (by rw [ht₀, htplus]; exact (D.incomingCut_mem e).1)
  let γ : ℝ → ℝ × ℝ := fun t ↦ d.labeling.geometry.edge e (θ (t + t₀))
  have hγode (t : ℝ) : HasDerivAt γ (X 0 (γ t)) t := by
    simpa only [γ, Function.comp_def, id_eq, one_smul] using
      (hode (t + t₀)).scomp t ((hasDerivAt_id t).add_const t₀)
  have hγregular (t : ℝ) : X 0 (γ t) ≠ 0 := by
    rw [show X 0 (γ t) = speed (θ (t + t₀)) •
      deriv (d.labeling.geometry.edge e) (θ (t + t₀)) from
        hspeed _ (Ioo_subset_Icc_self (hθ _))]
    exact smul_ne_zero (hpos _ (hθ _)).ne'
      (d.labeling.geometry.edge_regular e _ (Ioo_subset_Icc_self (hθ _)))
  have hγinj : Function.Injective γ := by
    intro t u h
    exact add_right_cancel (hinj h)
  have hσ : ContDiffOn ℝ ∞ σ (Ioo (-S.radius) S.radius) :=
    C.symm.contDiff.comp_contDiffOn S.parametrization_smooth
  let f : Ioo (-S.radius) S.radius → S.coordinateDomain :=
    fun r ↦ ⟨S.parametrization r, S.image_in_domain r r.property⟩
  have hf : Continuous f := S.parametrization_smooth.continuousOn.domRestrict.subtype_mk _
  have hcomp : (fun z : S.coordinateDomain ↦ S.coordinate z) ∘ f =
      (fun r : Ioo (-S.radius) S.radius ↦ (r : ℝ)) := by
    funext r
    exact S.left_inverse r r.property
  have hemb : Topology.IsEmbedding f := Topology.IsEmbedding.of_comp hf
    S.coordinate_smooth.continuousOn.domRestrict
    (by
      change Topology.IsEmbedding ((fun z : S.coordinateDomain ↦ S.coordinate z) ∘ f)
      rw [hcomp]
      exact Topology.IsEmbedding.subtypeVal)
  have hσemb : Topology.IsEmbedding (fun r : Ioo (-S.radius) S.radius ↦ σ r) :=
    C.symm.toHomeomorph.isEmbedding.comp (Topology.IsEmbedding.subtypeVal.comp hemb)
  have hσbase : σ 0 = γ 0 := by
    simp only [σ, γ, zero_add, ht₀]
    change C.symm ((D.localData e).crossSection.parametrization 0) = _
    rw [D.section_origin]
    rfl
  have hzero : (0 : ℝ) ∈ Ioo (-S.radius) S.radius :=
    ⟨neg_lt_zero.mpr S.radius_pos, S.radius_pos⟩
  have hσderiv : deriv σ 0 = C.symm (deriv S.parametrization 0) := by
    exact (C.symm.hasFDerivAt.comp_hasDerivAt 0
      ((S.parametrization_smooth.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds hzero)).hasDerivAt).deriv
  have htrans : (X 0 (σ 0)).1 * (deriv σ 0).2 -
      (X 0 (σ 0)).2 * (deriv σ 0).1 ≠ 0 := by
    rw [hσderiv]
    have h := (D.localData e).transverse 0 (D.localData e).zero_mem 0 hzero
    dsimp only [X, σ]
    rw [C.apply_symm_apply]
    change parameterField d T 0 (S.parametrization 0) 0 * deriv S.parametrization 0 1 -
      parameterField d T 0 (S.parametrization 0) 1 * deriv S.parametrization 0 0 ≠ 0
    intro hz
    apply h
    change deriv S.parametrization 0 0 * parameterField d T 0 (S.parametrization 0) 1 -
      deriv S.parametrization 0 1 * parameterField d T 0 (S.parametrization 0) 0 = 0
    nlinarith
  obtain ⟨W, width, lo, hi, Ψ, E, hW, hW0, hw, hwr, _, hlo, hhi, _,
    hsrc, hforward, hback, hE, hEi, _, hstart, href, hflow, _⟩ :=
    embeddedRegularTube univ univ X isOpen_univ hX.contDiffOn (by simp)
      (tminus - t₀) (tplus - t₀) 1 (by linarith) (by linarith) zero_lt_one
      univ isOpen_univ (subset_univ _) γ (fun t _ ↦ hγode t) (mapsTo_univ _ _)
      (fun t _ ↦ hγregular t) hγinj.injOn S.radius S.radius_pos σ hσ hσemb
      (mapsTo_univ _ _) hσbase htrans univ isOpen_univ (mapsTo_univ _ _)
  let L : (Parameters s × (ℝ × ℝ)) ≃L[ℝ] (Parameters s × Plane) :=
    (ContinuousLinearEquiv.refl ℝ (Parameters s)).prodCongr C
  let tube := E.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hsource : tube.source = E.source := by
    ext z
    change (z ∈ E.source ∧ E z ∈ (Set.univ : Set (Parameters s × (ℝ × ℝ)))) ↔ _
    simp
  have htube (z) : tube z = L (E z) := rfl
  have hinverse (z) : tube.symm z = E.symm (L.symm z) := rfl
  have htarget (z) (hz : z ∈ tube.target) : L.symm z ∈ E.target := hz.2
  have hmem (p) (hp : p ∈ W) (t) (ht : t ∈ Ioo lo hi) (r)
      (hr : r ∈ Ioo (-width) width) : (p, (t, r)) ∈ E.source := by
    rw [hsrc]; exact ⟨hp, ht, hr⟩
  have heq (p) (hp : p ∈ W) (t) (ht : t ∈ Ioo lo hi) (r)
      (hr : r ∈ Ioo (-width) width) : (tube (p, (t, r))).2 = C (Ψ p t r) := by
    rw [htube, hforward _ (hmem p hp t ht r hr)]
    rfl
  have htzero : (0 : ℝ) ∈ Ioo lo hi := ⟨by linarith, by linarith⟩
  refine ⟨W, lo, hi, width, tube, hW, hW0, htzero.1, htzero.2, hw, hwr,
    hsource.trans hsrc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (L.contDiff.comp_contDiffOn hE).mono (by rw [hsource])
  · exact hEi.comp L.symm.contDiff.contDiffOn (fun z hz ↦ htarget z hz)
  · intro z hz
    rw [htube, hforward z (hsource ▸ hz)]
    rfl
  · intro z hz
    exact hback _ (htarget z hz)
  · intro r hr
    obtain ⟨t, ht⟩ := (hrange.symm ▸ (show r ∈ Ioo (0 : ℝ) 1 from
      ⟨(D.outgoingCut_mem e).1.trans_le hr.1, hr.2.trans_lt (D.incomingCut_mem e).2⟩) :
        r ∈ range θ)
    have hleft : tminus ≤ t := hmono.le_iff_le.mp (by rw [htminus, ht]; exact hr.1)
    have hright : t ≤ tplus := hmono.le_iff_le.mp (by rw [ht, htplus]; exact hr.2)
    have htime : t - t₀ ∈ Ioo lo hi := ⟨by linarith, by linarith⟩
    have hpoint := E.map_source (hmem 0 hW0 (t - t₀) htime 0 ⟨by linarith, hw⟩)
    rw [hforward _ (hmem 0 hW0 (t - t₀) htime 0 ⟨by linarith, hw⟩),
      href _ htime] at hpoint
    change (L.symm ((0 : Parameters s), edgePoint d e r) ∈ Set.univ) ∧
      L.symm ((0 : Parameters s), edgePoint d e r) ∈ E.target
    refine ⟨mem_univ _, ?_⟩
    change ((0 : Parameters s), d.labeling.geometry.edge e r) ∈ E.target
    simpa only [γ, sub_add_cancel, ht] using hpoint
  · intro p hp r hr
    rw [heq p hp 0 htzero r hr, hstart p hp r hr]
    exact C.apply_symm_apply _
  · intro p hp t ht r hr
    have hevent : (fun a ↦ (tube (p, (a, r))).2) =ᶠ[𝓝 t]
        (fun a ↦ C (Ψ p a r)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with a ha
      exact heq p hp a ha r hr
    rw [heq p hp t ht r hr]
    have hder := C.hasFDerivAt.comp_hasDerivAt t (hflow p hp t ht r hr).1
    simpa only [X, ContinuousLinearEquiv.coe_coe, C.apply_symm_apply, Function.comp_def] using
      hder.congr_of_eventuallyEq hevent

end Hilbert16.HostCyclicPassage

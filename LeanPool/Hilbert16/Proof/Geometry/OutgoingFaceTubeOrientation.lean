/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostCyclicPassage
public import LeanPool.Hilbert16.Proof.Geometry.OutgoingTubeTransport
public import LeanPool.Hilbert16.Proof.Geometry.NominalDomainInvariance
public import LeanPool.Hilbert16.Proof.Geometry.SourceNominalSectionLocalSide
public import LeanPool.Hilbert16.Analysis.ODE.TubeTransverseRegularity

/-! # Orientation of the supplied outgoing face
Source: manuscript §2.4, lines 253–280; corrected forward draft Lemma 2.3 (published as Lemma 7.1).
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- The nominal transverse tube coordinate increases along the supplied outgoing
face. This conclusion concerns the given chart and the given section orientation.

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_OutgoingFaceTubeOrientation.

Proof to be formalized: outgoingTubeTransport gives a smooth finite supported
passage whose scalar map is exactly the transverse inverse tube coordinate and
whose nominal value is zero. Differentiate the chart and tube inverse identities
on their open domains. Their state derivatives are invertible. The face tangent
and vector field are independent, since in the supplied chart the latter has
second component v*B>0. The tube inverse sends the field to the unit time vector.
It follows that the derivative of the scalar exit coordinate on the face is
nonzero, so the one-dimensional inverse function theorem gives its local inverse.
For small positive physical section coordinates, hinward puts the section point
in the strict source domain. Reverse the finite nominal passage: the polynomial
cofactor equations preserve the strict signs of all three defining factors in
either time direction, using the same scalar uniqueness argument as
nominalDomainInvariance. Near the outgoing cut the incident boundary factor
vanishes on the unstable axis and has a nonzero derivative in the other chart
coordinate; transversality of the source edge and invertibility of the chart
prove nonvanishing. The positive-quadrant domain inclusion fixes this factor's
negative side to be the positive face-coordinate side. Thus the inverse passage
sends sufficiently small positive section coordinates to positive face
coordinates. Its difference quotients at zero are nonnegative, and the derivative
is nonzero, hence positive. The forward derivative is its positive reciprocal.
Only nominal data are needed; no moving branch identity is assumed. -/
theorem outgoingFaceTubeOrientation {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (hT : 0 < T) (D : HostSectionGaps.Data d T) (N : Neighborhoods D)
    (H : Edge s → Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (u v speed : Edge s → ℝ) (A B : Edge s → Parameters s → (ℝ × ℝ) → ℝ)
    (tube : Edge s → OpenPartialHomeomorph
      (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
    (lo hi width : Edge s → ℝ) (k : Edge s)
    (hchart : 0 < u k ∧ 0 < v k ∧ 0 < speed k ∧
        (∀ p ∈ D.parameters,
          (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)) ⊆ (H k p).source ∧
          H k p 0 = HostSectionGaps.vertexPoint d k ∧
          H k p '' (Icc (0 : ℝ) (2 * u k) ×ˢ Icc (0 : ℝ) (2 * v k)) ⊆ N.corner k ∧
          N.sector p k = H k p '' (Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k))) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H k z.1 z.2)
          (D.parameters ×ˢ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k))) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H k z.1).symm z.2)
          {z | z.1 ∈ D.parameters ∧
            z.2 ∈ H k z.1 '' (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k))} ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A k z.1 z.2)
          (D.parameters ×ˢ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k))) ∧
        ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B k z.1 z.2)
          (D.parameters ×ˢ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k))) ∧
        (∀ p ∈ D.parameters,
          A k p 0 / B k p 0 = perturbedRatio d p.2 k ∧
          ∀ z ∈ (Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)),
            speed k ≤ A k p z ∧ speed k ≤ B k p z ∧
            fderiv ℝ (H k p) z (-z.1 * A k p z, z.2 * B k p z) =
              parameterField d T p (H k p z)) ∧
        H k 0 (u k, 0) =
          HostSectionGaps.edgePoint d (previous k) (D.incomingCut (previous k)) ∧
        H k 0 (0, v k) = HostSectionGaps.edgePoint d k (D.outgoingCut k) ∧
        (finTwoArrowEquiv ℝ) ''
          (H k 0 '' (Ioo (0 : ℝ) (2 * u k) ×ˢ Ioo (0 : ℝ) (2 * v k))) ⊆
            ChebyshevData.domain s)
    (htube : lo k < 0 ∧ 0 < hi k ∧ 0 < width k ∧
        (tube k).source =
          D.parameters ×ˢ (Ioo (lo k) (hi k) ×ˢ Ioo (-width k) (width k)) ∧
        ContDiffOn ℝ ∞ (tube k) (tube k).source ∧
        ContDiffOn ℝ ∞ (tube k).symm (tube k).target ∧
        (∀ z ∈ (tube k).source, (tube k z).1 = z.1) ∧
        (∀ z ∈ (tube k).target, ((tube k).symm z).1 = z.1) ∧
        D.parameters ×ˢ (N.outgoing k ∪ N.incoming (ChebyshevGeometry.next k)) ⊆
          (tube k).target ∧
        (∀ p ∈ D.parameters, ∀ r ∈ Ioo (-width k) (width k),
          (tube k (p, (0, r))).2 = (D.localData k).crossSection.parametrization r) ∧
        (∀ p ∈ D.parameters, ∀ t ∈ Ioo (lo k) (hi k),
          ∀ r ∈ Ioo (-width k) (width k),
            HasDerivAt (fun a ↦ (tube k (p, (a, r))).2)
              (parameterField d T p (tube k (p, (t, r))).2) t))
    (hinward : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Ioo 0 a,
      finTwoArrowEquiv ℝ ((D.localData k).crossSection.parametrization x) ∈
        ChebyshevData.domain s) :
    0 < deriv (fun y : ℝ ↦ ((tube k).symm (0, H k 0 (y, v k))).2.2) 0 := by
  -- The positive-quadrant hypothesis permits direct forward domain preservation.
  obtain ⟨hu, hv, hc, hbox, hH, hHi, _, _, hfield, _, hcut, hquadrant⟩ := hchart
  have h0D := (D.localData k).zero_mem
  let box := Ioo (-3 * u k) (3 * u k) ×ˢ Ioo (-3 * v k) (3 * v k)
  have hboxopen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hz : (0, v k) ∈ box := by
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hHs : ContDiffOn ℝ ∞ (H k 0) box :=
    hH.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨h0D, hz⟩)
  have hHis : ContDiffOn ℝ ∞ (H k 0).symm (H k 0 '' box) :=
    hHi.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨h0D, hz⟩)
  have hd := ((hHs.contDiffAt (hboxopen.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt
  have hdi := ((hHis.contDiffAt (((H k 0).isOpen_image_of_subset_source hboxopen
    (hbox 0 h0D).1).mem_nhds ⟨(0, v k), hz, rfl⟩)).differentiableAt
      (by simp)).hasFDerivAt
  have hleft : Function.Injective (fderiv ℝ (H k 0) (0, v k)) := by
    have heq : (fun w ↦ (H k 0).symm (H k 0 w)) =ᶠ[nhds (0, v k)] id := by
      filter_upwards [hboxopen.mem_nhds hz] with w hw
      exact (H k 0).left_inv ((hbox 0 h0D).1 hw)
    have hid := (hasFDerivAt_id (𝕜 := ℝ) (0, v k)).congr_of_eventuallyEq heq
    have hh := (hdi.comp (0, v k) hd).unique hid
    apply Function.LeftInverse.injective (g := fderiv ℝ (H k 0).symm (H k 0 (0, v k)))
    intro w
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L w) hh
  let face : ℝ → Plane := fun y ↦ H k 0 (y, v k)
  have hface : HasDerivAt face (fderiv ℝ (H k 0) (0, v k) (1, 0)) 0 :=
    hd.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (v k)))
  have htrans : ∀ c : ℝ, deriv face 0 ≠ c • parameterField d T 0 (face 0) := by
    intro c heq
    have hf := (hfield 0 h0D).2 (0, v k) hz
    have heq' : fderiv ℝ (H k 0) (0, v k) (1, 0) =
        c • fderiv ℝ (H k 0) (0, v k) (0, v k * B k 0 (0, v k)) := by
      simpa only [face, hface.deriv, ← hf.2.2, neg_zero, zero_mul] using heq
    have hh := hleft (heq'.trans (map_smul _ _ _).symm)
    have := congrArg Prod.fst hh
    simp at this
  have hfaceSmooth : ContDiffOn ℝ ∞
      (fun z : Parameters s × ℝ ↦ H k z.1 (z.2, v k))
      (D.parameters ×ˢ Ioo (-u k) (u k)) := by
    apply hH.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
    intro z hz
    exact ⟨hz.1, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩,
      by linarith, by linarith⟩
  obtain ⟨U, r, hU, h0U, _, hr, hgs, hg0, hpaths⟩ :=
    outgoingTubeTransport hT D N k (tube k) (lo k) (hi k) (width k) htube
      (fun z : Parameters s × ℝ ↦ H k z.1 (z.2, v k)) (u k) hu hfaceSmooth hcut
  let g : ℝ → ℝ := fun y ↦ ((tube k).symm (0, H k 0 (y, v k))).2.2
  have hgdiff : DifferentiableAt ℝ g 0 :=
    ((hgs.contDiffAt ((hU.prod isOpen_Ioo).mem_nhds
      ⟨h0U, neg_neg_of_pos hr, hr⟩)).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hgzero : g 0 = 0 := hg0
  obtain ⟨_, _, _, hsource, hsmooth, hinvsmooth, hparam, hback, htarget, _, hode⟩ := htube
  have hbase : ((0 : Parameters s), face 0) ∈ (tube k).target := by
    apply htarget
    refine ⟨h0D, Or.inl ?_⟩
    change H k 0 (0, v k) ∈ _
    rw [hcut]
    exact N.outgoing_reference k _ ⟨le_rfl, (D.outgoingCut_mem k).2.le⟩
  have hgnz : deriv g 0 ≠ 0 :=
    (tube k).tubeTransverse_deriv_ne_zero D.parameters (Ioo (lo k) (hi k))
      (Ioo (-width k) (width k)) isOpen_Ioo hsource hparam hback
      (hsmooth.differentiableOn (by simp)) (hinvsmooth.differentiableOn (by simp))
      (parameterField d T) hode 0 face 0 hface.differentiableAt htrans hbase
  have hside : ∀ᶠ y in nhds (0 : ℝ),
      finTwoArrowEquiv ℝ ((D.localData k).crossSection.parametrization (g y)) ∈
        ChebyshevData.domain s → 0 < g y := by
    have hs : ∀ᶠ x in nhds (g 0),
        finTwoArrowEquiv ℝ ((D.localData k).crossSection.parametrization x) ∈
          ChebyshevData.domain s → 0 < x := by
      simpa only [hgzero] using sourceNominalSectionLocalSide d T D k hinward
    exact hgdiff.continuousAt.eventually hs
  have hpos : ∀ᶠ y in nhdsWithin (0 : ℝ) (Ioi 0), 0 < g y := by
    filter_upwards [hside.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT hr, Ioo_mem_nhdsGT (show 0 < 2 * u k by positivity)] with y hside hyr hyu
    obtain ⟨_, time, path, htime, hpath, hstart, hend, _⟩ :=
      hpaths 0 h0U y ⟨by linarith [hyr.1], hyr.2⟩
    have hinit : finTwoArrowEquiv ℝ (path 0) ∈ ChebyshevData.domain s := by
      rw [hstart]
      apply hquadrant
      exact ⟨H k 0 (y, v k), ⟨(y, v k), ⟨hyu, hv, by linarith⟩, rfl⟩, rfl⟩
    have hfinish := nominalDomainInvariance d T hpath hinit time ⟨htime.le, le_rfl⟩
    rw [hend] at hfinish
    exact hside hfinish
  have hnonneg : 0 ≤ deriv g 0 := by
    apply ge_of_tendsto hgdiff.hasDerivAt.tendsto_slope_zero_right
    filter_upwards [hpos, self_mem_nhdsWithin] with y hy hypos
    simp only [zero_add, hgzero, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hypos)) hy.le
  exact lt_of_le_of_ne hnonneg hgnz.symm

end Hilbert16.HostCyclicPassage

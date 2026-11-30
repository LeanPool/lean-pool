/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartData
public import LeanPool.Hilbert16.Proof.Geometry.HostCornerOrientation
public import LeanPool.Hilbert16.Proof.Geometry.SourceNominalSectionSide
public import LeanPool.Hilbert16.Proof.Analysis.RegularAxisSide

/-! # The interior sides of supplied nominal corner faces and sections

Source: manuscript §2.1, lines 185–193, and §2.4, lines 253–274.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16
open HostSourceFamily HostSectionGaps HostCyclicPassage

/-- Identify the three local sides needed for the two regular passage orientations.

Source: manuscript §2.1, lines 185–193, and §2.4, lines 253–274;
PROOF_ROUTE Section 2 items 4–5. DAG: G11_SourceCornerNominalSides.
Proof to be formalized: Let i and j be the active outgoing and incoming factors.
Their differentials are independent at the vertex by hostCornerOrientation. The
smooth chart inverse makes DH invertible. The positive incoming axis lies on j=0
and has i<0; the positive outgoing axis lies on i=0 and has j<0, by hin, hout and
the open-edge factor conditions. Differentiate these identities at the origin.
The pulled-back covectors therefore have nonzero complementary components, and
the negative values on the opposite positive axes give negative signs. Smooth
axis division now shows that the positive chart quadrant sufficiently near the
origin is the source interior; the remaining factor is negative by continuity.

At every point of the positive incoming axis the active incoming factor has
nonzero differential, since the corresponding open edge is regular. Its
pullback annihilates the axis tangent and hence has nonzero transverse derivative.
This derivative is continuous and nonzero on the connected positive axis interval.
Its sign near the origin is negative by the preceding computation, so it is negative
also at u. The other two factors are strictly negative at that point. The scalar
first-order expansion thus says that source-interior points on the incoming face
near zero have positive transverse coordinate. The outgoing argument interchanges
the axes: its transverse derivative is negative at v and the other factors remain
negative, so every sufficiently small positive outgoing-face coordinate is interior.

At the physical section origin on edge k, its active factor has nonzero gradient
and the other factors are negative. The nominal field is a nonzero tangent to that
edge. Section transversality therefore makes the derivative of the active factor
along the section nonzero. The supplied inward positive side makes this derivative
negative, using right difference quotients. Its two-sided first-order expansion
shows that nearby section points in the source interior have positive coordinate.
These are local nominal assertions only; neither a moving center nor an orientation
of any other quadrant is asserted. -/
theorem sourceCornerNominalSides {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (_hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (hinward : ∀ j, ∀ t ∈ Ioo (0 : ℝ) (D₀.localData j).crossSection.radius,
      finTwoArrowEquiv ℝ ((D₀.localData j).crossSection.parametrization t) ∈
        ChebyshevData.domain s) (k : Edge s)
    (C : HostNominalSaddleChartData D₀ k)
    (hin : ∀ a ∈ Ioo 0 C.radius, C.H 0 (a, 0) ∈
      edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1)
    (hout : ∀ b ∈ Ioo 0 C.radius, C.H 0 (0, b) ∈
      edgePoint d k '' Ioo 0 (D₀.outgoingCut k))
    (u v : ℝ) (hu : u ∈ Ioo 0 C.radius) (hv : v ∈ Ioo 0 C.radius) :
    (∀ᶠ y in 𝓝 (0 : ℝ),
      finTwoArrowEquiv ℝ (C.H 0 (u, y)) ∈ ChebyshevData.domain s → 0 < y) ∧
    (∀ᶠ x in 𝓝[>] (0 : ℝ),
      finTwoArrowEquiv ℝ (C.H 0 (x, v)) ∈ ChebyshevData.domain s) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ),
      finTwoArrowEquiv ℝ ((D₀.localData k).crossSection.parametrization t) ∈
        ChebyshevData.domain s → 0 < t) := by
  let g := d.labeling.geometry
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let H := C.H 0
  let box := Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius
  let F := fun i ↦ ChebyshevGeometry.factor s i
  let Φ := fun i (z : ℝ × ℝ) ↦ F i (E (H z))
  let i := g.active k
  let j := g.active (previous k)
  obtain ⟨_, hW0, _, hR, _, hbox, hH, hHi, _⟩ := C.valid
  have hsrc : box ⊆ H.source := (hbox 0 hW0).1
  have hcenter : H 0 = vertexPoint d k := (hbox 0 hW0).2
  have hboxopen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hHsmooth : ContDiffOn ℝ ∞ H box :=
    hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨hW0, hz⟩)
  have hHismooth : ContDiffOn ℝ ∞ H.symm (H '' box) :=
    hHi.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨hW0, hz⟩)
  have hFsmooth (l : Fin 3) : ContDiff ℝ ∞ (F l) := by
    obtain ⟨hA, hB, hC, _⟩ := ChebyshevData.factor_derivatives s
    fin_cases l
    · exact hA
    · exact hB
    · exact hC
  have hΦsmooth (l : Fin 3) : ContDiffOn ℝ ∞ (Φ l) box :=
    (hFsmooth l).comp_contDiffOn (E.contDiff.comp_contDiffOn hHsmooth)
  have hΦdiff (l : Fin 3) (z : ℝ × ℝ) (hz : z ∈ box) :
      DifferentiableAt ℝ (Φ l) z :=
    ((hΦsmooth l).contDiffAt (hboxopen.mem_nhds hz)).differentiableAt (by simp)
  have hmemIn (a : ℝ) (ha : a ∈ Ico 0 C.radius) : (a, 0) ∈ box :=
    ⟨⟨by linarith [ha.1], ha.2⟩, neg_neg_of_pos hR, hR⟩
  have hmemOut (a : ℝ) (ha : a ∈ Ico 0 C.radius) : (0, a) ∈ box :=
    ⟨⟨neg_neg_of_pos hR, hR⟩, by linarith [ha.1], ha.2⟩
  -- A regular edge factor stays regular after pullback by the smooth chart.
  have hΦnz (e : Edge s) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1)
      (z : ℝ × ℝ) (hz : z ∈ box) (he : E (H z) = g.edge e r) :
      fderiv ℝ (Φ (g.active e)) z ≠ 0 := by
    let f := F (g.active e)
    let p := g.edge e r
    have hFnz : fderiv ℝ f p ≠ 0 := by
      intro hzero
      obtain ⟨a, _, ha⟩ := g.edge_oriented e r hr
      have hgrad : ChebyshevGeometry.gradient s (g.active e) p = 0 := by
        change (fderiv ℝ f p (1, 0), fderiv ℝ f p (0, 1)) = 0
        rw [hzero]
        rfl
      apply g.edge_regular e r hr
      rw [hgrad] at ha
      change deriv (g.edge e) r = (0, 0)
      simpa [ChebyshevData.J] using ha
    have hd := (hHsmooth.contDiffAt (hboxopen.mem_nhds hz)).differentiableAt (by simp)
    have hdi := (hHismooth.contDiffAt
      ((H.isOpen_image_of_subset_source hboxopen hsrc).mem_nhds
        ⟨z, hz, rfl⟩)).differentiableAt (by simp)
    have hright : (fderiv ℝ H z).comp (fderiv ℝ H.symm (H z)) =
        ContinuousLinearMap.id ℝ Hilbert16Target.Plane := by
      have hh : HasFDerivAt H (fderiv ℝ H z) (H.symm (H z)) := by
        simpa only [H.left_inv (hsrc hz)] using hd.hasFDerivAt
      have hinverse : (fun w ↦ H (H.symm w)) =ᶠ[𝓝 (H z)] id :=
        H.eventually_right_inverse (H.map_source (hsrc hz))
      exact ((hh.comp (H z) hdi.hasFDerivAt).congr_of_eventuallyEq hinverse.symm).unique
        (hasFDerivAt_id (H z))
    have hf := ((hFsmooth (g.active e)).differentiable (by simp) (E (H z))).hasFDerivAt
    have hcomp := (hf.comp (H z) E.hasFDerivAt).comp z hd.hasFDerivAt
    change HasFDerivAt (Φ (g.active e)) _ z at hcomp
    intro hzero
    apply hFnz
    apply ContinuousLinearMap.ext
    intro w
    have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦
      L (fderiv ℝ H.symm (H z) (E.symm w))) hzero
    rw [hcomp.fderiv] at hh
    have hid := congrArg (fun L : Hilbert16Target.Plane →L[ℝ] Hilbert16Target.Plane ↦
      L (E.symm w)) hright
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
    change fderiv ℝ f (E (H z)) (E (fderiv ℝ H z
      (fderiv ℝ H.symm (H z) (E.symm w)))) = 0 at hh
    simpa only [hid, E.apply_symm_apply, he, zero_apply] using hh
  have hIn (a : ℝ) (ha : a ∈ Ioo 0 C.radius) :
      ∃ r ∈ Ioo (0 : ℝ) 1, E (H (a, 0)) = g.edge (previous k) r := by
    obtain ⟨r, hr, he⟩ := hin a ha
    refine ⟨r, ⟨?_, hr.2⟩, ?_⟩
    · exact ((D₀.sectionPosition_mem (previous k)).1.trans
        (D₀.incomingCut_mem (previous k)).1).trans hr.1
    · rw [← he]
      exact (finTwoArrowEquiv ℝ).apply_symm_apply _
  have hOut (a : ℝ) (ha : a ∈ Ioo 0 C.radius) :
      ∃ r ∈ Ioo (0 : ℝ) 1, E (H (0, a)) = g.edge k r := by
    obtain ⟨r, hr, he⟩ := hout a ha
    refine ⟨r, ⟨hr.1, ?_⟩, ?_⟩
    · exact hr.2.trans ((D₀.outgoingCut_mem k).2.trans (D₀.sectionPosition_mem k).2)
    · rw [← he]
      exact (finTwoArrowEquiv ℝ).apply_symm_apply _
  have hInClosed (a : ℝ) (ha : a ∈ Ico 0 C.radius) :
      ∃ r ∈ Icc (0 : ℝ) 1, E (H (a, 0)) = g.edge (previous k) r := by
    rcases ha.1.eq_or_lt with he | hp
    · subst a
      refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
      change E (H 0) = _
      rw [hcenter, g.edge_finish, next_previous]
      exact (finTwoArrowEquiv ℝ).apply_symm_apply _
    · obtain ⟨r, hr, he⟩ := hIn a ⟨hp, ha.2⟩
      exact ⟨r, ⟨hr.1.le, hr.2.le⟩, he⟩
  have hOutClosed (a : ℝ) (ha : a ∈ Ico 0 C.radius) :
      ∃ r ∈ Icc (0 : ℝ) 1, E (H (0, a)) = g.edge k r := by
    rcases ha.1.eq_or_lt with he | hp
    · subst a
      refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
      change E (H 0) = _
      rw [hcenter, g.edge_start]
      exact (finTwoArrowEquiv ℝ).apply_symm_apply _
    · obtain ⟨r, hr, he⟩ := hOut a ⟨hp, ha.2⟩
      exact ⟨r, ⟨hr.1.le, hr.2.le⟩, he⟩
  have hInZero (a : ℝ) (ha : a ∈ Ico 0 C.radius) : Φ j (a, 0) = 0 := by
    obtain ⟨r, hr, he⟩ := hInClosed a ha
    change F j (E (H (a, 0))) = 0
    rw [he]
    exact g.edge_factor_zero (previous k) r hr
  have hOutZero (a : ℝ) (ha : a ∈ Ico 0 C.radius) : Φ i (0, a) = 0 := by
    obtain ⟨r, hr, he⟩ := hOutClosed a ha
    change F i (E (H (0, a))) = 0
    rw [he]
    exact g.edge_factor_zero k r hr
  have hij : i ≠ j := (hostCornerOrientation d k).2.2.1
  have hInSign : ∀ a ∈ Ico 0 C.radius, fderiv ℝ (Φ j) (a, 0) (0, 1) < 0 := by
    apply regularAxisSide hR (hΦsmooth j) hInZero
    · intro a ha
      obtain ⟨r, hr, he⟩ := hInClosed a ha
      exact hΦnz (previous k) r hr (a, 0) (hmemIn a ha) he
    · filter_upwards [Ioo_mem_nhdsGT hR] with b hb
      obtain ⟨r, hr, he⟩ := hOut b hb
      change F j (E (H (0, b))) < 0
      rw [he]
      exact g.edge_other_negative k r hr j (Ne.symm hij)
  have hOutSign : ∀ a ∈ Ico 0 C.radius, fderiv ℝ (Φ i) (0, a) (1, 0) < 0 := by
    apply regularAxisSide_vertical hR (hΦsmooth i) hOutZero
    · intro a ha
      obtain ⟨r, hr, he⟩ := hOutClosed a ha
      exact hΦnz k r hr (0, a) (hmemOut a ha) he
    · filter_upwards [Ioo_mem_nhdsGT hR] with b hb
      obtain ⟨r, hr, he⟩ := hIn b hb
      change F i (E (H (b, 0))) < 0
      rw [he]
      exact g.edge_other_negative (previous k) r hr i hij
  have hu' : u ∈ Ico 0 C.radius := ⟨hu.1.le, hu.2⟩
  have hv' : v ∈ Ico 0 C.radius := ⟨hv.1.le, hv.2⟩
  have hdomainF (z : ℝ × ℝ) (hz : z ∈ ChebyshevData.domain s) (l : Fin 3) : F l z < 0 := by
    fin_cases l
    · exact hz.1
    · exact hz.2.1
    · exact hz.2.2
  refine ⟨?_, ?_, sourceNominalSectionSide d T D₀ k (hinward k)⟩
  · have hd := (hΦdiff j (u, 0) (hmemIn u hu')).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id (0 : ℝ)))
    filter_upwards [regularLevelSide_of_neg hd (hInZero u hu') (hInSign u hu')] with y hy hdom
    exact hy.mp (hdomainF _ hdom j)
  · have hall (l : Fin 3) : ∀ᶠ x in 𝓝[>] (0 : ℝ), Φ l (x, v) < 0 := by
      by_cases hl : l = i
      · subst l
        have hd := (hΦdiff i (0, v) (hmemOut v hv')).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) v))
        filter_upwards [(regularLevelSide_of_neg hd (hOutZero v hv') (hOutSign v hv')).filter_mono
          nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hpos
        exact hx.mpr hpos
      · obtain ⟨r, hr, he⟩ := hOut v hv
        have hneg : Φ l (0, v) < 0 := by
          change F l (E (H (0, v))) < 0
          rw [he]
          exact g.edge_other_negative k r hr l hl
        have hc : ContinuousAt (fun x ↦ Φ l (x, v)) 0 :=
          (hΦdiff l (0, v) (hmemOut v hv')).continuousAt.comp
            (f := fun x : ℝ ↦ (x, v)) (continuousAt_id.prodMk continuousAt_const)
        exact (hc.eventually (Iio_mem_nhds hneg)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hall 0, hall 1, hall 2] with x hA hB hC
    exact ⟨hA, hB, hC⟩

end Hilbert16

/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.NominalSupportGeometry
public import LeanPool.Hilbert16.Proof.Geometry.NominalFactorCofactors
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevFactorDerivatives
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The interior side of the nominal incoming saddle face

Source: §2.1, lines 187–193, and §2.4, lines 253–280.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily Hilbert16Target

/-- Near the nominal incoming cut, points of the source domain have positive
transverse saddle coordinate. Source: §2.1, lines 187–193, and §2.4, lines 253–280.

Proof: Let F be the unique active defining factor on the preceding open edge.
At the cut F=0 and DF is nonzero, by edge regularity and the positive rotated-gradient
parametrization. The chart and its smooth inverse make DH invertible. The actual
field is tangent to the edge, so DF annihilates the field at the cut. The chart
field identity and its strictly positive stable speed imply DF(DH(1,0))=0.
Consequently DF(DH(0,1)) cannot vanish: otherwise the composite covector, hence DF,
would be zero. On the positive transverse side F is negative by the supplied
positive-quadrant inclusion. Its derivative there is therefore negative, using
the right difference quotient and nonvanishing. The two-sided difference quotient
then stays negative in a punctured neighborhood of zero. If F is negative there,
the transverse coordinate must be positive. Zero itself is excluded by F=0.
This argument is local at the cut and does not assume a moving stable center. -/
theorem nominalIncomingFaceSide {s : ℕ} {d : Data s} {T : ℝ}
    {D₀ : HostSectionGaps.Data d T} (G : NominalSupportGeometry D₀) (k : Edge s) :
    ∀ᶠ y in 𝓝 (0 : ℝ),
      (finTwoArrowEquiv ℝ) (G.H k 0 (G.u k, y)) ∈ ChebyshevData.domain s → 0 < y := by
  let e := previous k
  let r := G.D.incomingCut e
  let c := d.labeling.geometry.edge e
  let F := ChebyshevGeometry.factor s (d.labeling.geometry.active e)
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let z : ℝ × ℝ := (G.u k, 0)
  let H := G.H k 0
  let box := Ioo (-3 * G.u k) (3 * G.u k) ×ˢ Ioo (-3 * G.v k) (3 * G.v k)
  obtain ⟨hu, hv, hs, hbox, hH, hHi, _, _, hfield, hcut, _, hquad⟩ := G.charts k
  have hr : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨(G.D.sectionPosition_mem e).1.trans (G.D.incomingCut_mem e).1,
      (G.D.incomingCut_mem e).2⟩
  have hz : z ∈ box := by dsimp [z, box]; constructor <;> constructor <;> linarith
  have hboxopen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hsrc : box ⊆ H.source := (hbox 0 G.zero_mem).1
  have hcut' : E (H z) = c r := by
    change E (G.H k 0 (G.u k, 0)) = _
    rw [hcut]
    rfl
  have hFsmooth : ContDiff ℝ ∞ F := by
    obtain ⟨hA, hB, hC, _⟩ := ChebyshevData.factor_derivatives s
    have hall (i : Fin 3) : ContDiff ℝ ∞ (ChebyshevGeometry.factor s i) := by
      fin_cases i
      · exact hA
      · exact hB
      · exact hC
    exact hall _
  have hF := (hFsmooth.differentiable (by simp) (c r)).hasFDerivAt
  have hF' := hF
  rw [← hcut'] at hF'
  have hphys := hF'.comp (H z) E.hasFDerivAt
  have hHsmooth : ContDiffOn ℝ ∞ H box :=
    hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hw ↦ ⟨G.zero_mem, hw⟩)
  have hHdiff := (hHsmooth.contDiffAt (hboxopen.mem_nhds hz)).differentiableAt (by simp)
  have hHidiff : DifferentiableAt ℝ H.symm (H z) := by
    have hi : ContDiffOn ℝ ∞ H.symm (H '' box) :=
      hHi.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ hw ↦ ⟨G.zero_mem, hw⟩)
    exact (hi.contDiffAt ((H.isOpen_image_of_subset_source hboxopen hsrc).mem_nhds
      ⟨z, hz, rfl⟩)).differentiableAt (by simp)
  let L := ((fderiv ℝ F (c r)).comp (E : Plane →L[ℝ] (ℝ × ℝ))).comp
    (fderiv ℝ H z)
  have hcomp : HasFDerivAt (fun w ↦ F (E (H w))) L z := by
    simpa only [L, hcut', Function.comp_def] using hphys.comp z hHdiff.hasFDerivAt
  have hright : (fderiv ℝ H z).comp (fderiv ℝ H.symm (H z)) =
      ContinuousLinearMap.id ℝ Plane := by
    have hh := hHdiff.hasFDerivAt
    have hi := hHidiff.hasFDerivAt
    have heq := H.left_inv (hsrc hz)
    have hh' : HasFDerivAt H (fderiv ℝ H z) (H.symm (H z)) := by
      simpa only [heq] using hh
    have hinverse : (fun w ↦ H (H.symm w)) =ᶠ[𝓝 (H z)] id :=
      H.eventually_right_inverse (H.map_source (hsrc hz))
    have hc := (hh'.comp (H z) hi).congr_of_eventuallyEq hinverse.symm
    exact hc.unique (hasFDerivAt_id (H z))
  have hFnz : fderiv ℝ F (c r) ≠ 0 := by
    intro hzero
    obtain ⟨a, _, ha⟩ := d.labeling.geometry.edge_oriented e r ⟨hr.1.le, hr.2.le⟩
    have hgrad : ChebyshevGeometry.gradient s (d.labeling.geometry.active e) (c r) = 0 := by
      change (fderiv ℝ F (c r) (1, 0), fderiv ℝ F (c r) (0, 1)) = 0
      rw [hzero]
      rfl
    apply d.labeling.geometry.edge_regular e r ⟨hr.1.le, hr.2.le⟩
    change deriv c r = _ at ha ⊢
    rw [hgrad] at ha
    change deriv c r = (0, 0)
    simpa [ChebyshevData.J] using ha
  have hLnz : L ≠ 0 := by
    intro hzero
    apply hFnz
    apply ContinuousLinearMap.ext
    intro w
    have h := congrArg (fun Q : (ℝ × ℝ) →L[ℝ] ℝ ↦
      Q ((fderiv ℝ H.symm (H z)) (E.symm w))) hzero
    dsimp [L] at h
    have hid := congrArg (fun Q : Plane →L[ℝ] Plane ↦ Q (E.symm w)) hright
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
    simpa only [hid, E.apply_symm_apply, zero_apply] using h
  have hFzero : F (E (H z)) = 0 := by
    rw [hcut']
    exact d.labeling.geometry.edge_factor_zero e r ⟨hr.1.le, hr.2.le⟩
  have htangent : fderiv ℝ F (c r) (E (parameterField d T 0 (H z))) = 0 := by
    obtain ⟨K, _, hK⟩ := nominalFactorCofactors d T
    have hi := hK (d.labeling.geometry.active e) (H z)
    change fderiv ℝ (F ∘ E) (H z) (parameterField d T 0 (H z)) = _ at hi
    rw [hphys.fderiv] at hi
    change fderiv ℝ F (E (H z)) (E (parameterField d T 0 (H z))) =
      K (d.labeling.geometry.active e) (H z) * F (E (H z)) at hi
    rw [hFzero, mul_zero, hcut'] at hi
    exact hi
  have hLfield : L (-G.u k * G.A k 0 z, 0) = 0 := by
    have hf := ((hfield 0 G.zero_mem).2 z hz).2.2
    dsimp [z] at hf
    simp only [zero_mul] at hf
    change (fderiv ℝ F (c r)) (E ((fderiv ℝ H z) _)) = _
    rw [hf]
    exact htangent
  have hApos : 0 < G.A k 0 z := hs.trans_le ((hfield 0 G.zero_mem).2 z hz).1
  have hLfirst : L (1, 0) = 0 := by
    have hvec : (-G.u k * G.A k 0 z, (0 : ℝ)) =
        (-G.u k * G.A k 0 z) • ((1, 0) : ℝ × ℝ) := by simp
    rw [hvec, map_smul, smul_eq_mul] at hLfield
    exact (mul_eq_zero.mp hLfield).resolve_left (mul_ne_zero (neg_ne_zero.mpr hu.ne') hApos.ne')
  have hLsecond : L (0, 1) ≠ 0 := by
    intro hsecond
    apply hLnz
    apply ContinuousLinearMap.ext
    intro w
    have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
    rw [hw, map_add, map_smul, map_smul, hLfirst, hsecond]
    simp
  let f : ℝ → ℝ := fun y ↦ F (E (H (G.u k, y)))
  have hf : HasDerivAt f (L (0, 1)) 0 :=
    hcomp.comp_hasDerivAt 0 ((hasDerivAt_const 0 (G.u k)).prodMk (hasDerivAt_id 0))
  have hf0 : f 0 = 0 := by
    change F (E (H z)) = 0
    rw [hcut']
    exact d.labeling.geometry.edge_factor_zero e r ⟨hr.1.le, hr.2.le⟩
  have hdomainF (w : Plane) (hw : E w ∈ ChebyshevData.domain s) : F (E w) < 0 := by
    have hh (i : Fin 3) : ChebyshevGeometry.factor s i (E w) < 0 := by
      fin_cases i
      · exact hw.1
      · exact hw.2.1
      · exact hw.2.2
    exact hh _
  have hnegative : ∀ᶠ y in 𝓝[>] (0 : ℝ), f y < 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 2 * G.v k by linarith)).filter_mono
        nhdsWithin_le_nhds] with y hy hyv
    apply hdomainF
    exact hquad ⟨H (G.u k, y), ⟨(G.u k, y), ⟨⟨hu, by linarith⟩, hy, hyv⟩, rfl⟩, rfl⟩
  have hnonpos : L (0, 1) ≤ 0 := by
    apply le_of_tendsto hf.tendsto_slope_zero_right
    filter_upwards [hnegative, self_mem_nhdsWithin] with y hy hypos
    simp only [zero_add, hf0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hypos)) hy.le
  have hlt : L (0, 1) < 0 := lt_of_le_of_ne hnonpos hLsecond
  have hsl := hf.tendsto_slope_zero.eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff] at hsl
  filter_upwards [hsl] with y hy hdomain
  have hfy : f y < 0 := hdomainF _ hdomain
  rcases lt_trichotomy y 0 with hyneg | hyeq | hypos
  · have hslope := hy (show y ∈ ({0} : Set ℝ)ᶜ from hyneg.ne)
    simp only [zero_add, hf0, sub_zero, smul_eq_mul] at hslope
    have hprod := mul_pos_of_neg_of_neg (inv_lt_zero.mpr hyneg) hfy
    linarith
  · subst y
    rw [hf0] at hfy
    exact (lt_irrefl _ hfy).elim
  · exact hypos

end Hilbert16.HostCyclicPassage

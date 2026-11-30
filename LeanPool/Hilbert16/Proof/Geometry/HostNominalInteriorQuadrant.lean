/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartData
public import LeanPool.Hilbert16.Proof.Geometry.HostCornerOrientation
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevFactorDerivatives
public import LeanPool.Hilbert16.Proof.Analysis.PositiveQuadrant

/-! # Interior quadrant of an oriented nominal saddle chart

Source: manuscript §2.1, lines 185–193, and §2.4, lines 253–280.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps

/-- Positive axes on the two incident source edges enclose the source interior near zero.

Source: §2.1, lines 185–193, and §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
DAG: G11B_HostNominalInteriorQuadrant.

Proof to be formalized: compose the nominal chart with the fixed Plane/pair equivalence
and the factor-coordinate chart at the source vertex. Shrink around zero into both
chart sources. The two active source factors are distinct and their differentials are
independent. The physical chart has invertible derivative, since its smooth inverse
is a local inverse. Hence the two pulled-back factor differentials are independent.
The incoming factor vanishes on the positive horizontal axis and is strictly negative
on the positive vertical axis; the outgoing factor satisfies the opposite identities.
These identities follow from the supplied edge containments and the source open-edge
factor signs. Right difference quotients at zero show that the two derivatives along
the vanishing axes are zero, and the other two are nonpositive. Independence forces
both nonpositive entries to be nonzero, so they are strictly negative. Continuity of
the pulled-back differentials preserves these strict signs on a sufficiently small
square. For any point (x,y) in its positive quadrant, integrate the incoming factor's
vertical derivative from (x,0), where that factor vanishes; the result is negative.
Integrate the outgoing factor's horizontal derivative from (0,y) in the same way.
The third factor is strictly negative throughout a sufficiently small neighborhood
by the source corner-chart property. Thus all three factors are negative. Choose a
positive square radius below these neighborhood radii, the given axis bounds and the
original chart radius. Its image lies in ChebyshevData.domain by the domain definition.
Only positive-axis identities are required for the integration; no extension of those
identities across the vertex or invariant-manifold uniqueness is needed. -/
theorem hostNominalInteriorQuadrant {s : ℕ} (d : HostSourceFamily.Data s)
    {T : ℝ} {D₀ : HostSectionGaps.Data d T} {k : Edge s}
    (C : HostNominalSaddleChartData D₀ k)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hin : ∀ x ∈ Ioc 0 a, C.H 0 (x, 0) ∈
      edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1)
    (hout : ∀ y ∈ Ioc 0 b, C.H 0 (0, y) ∈
      edgePoint d k '' Ioo 0 (D₀.outgoingCut k)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
      (finTwoArrowEquiv ℝ) '' (C.H 0 '' (Ioo (0 : ℝ) r ×ˢ Ioo (0 : ℝ) r)) ⊆
        ChebyshevData.domain s := open Filter in by
  let box := Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius
  obtain ⟨hW, hW0, _, hr, _, hsrc, hH, hInv, _⟩ := C.valid
  have hbox : IsOpen box := isOpen_Ioo.prod isOpen_Ioo
  have hz : (0 : ℝ × ℝ) ∈ box := ⟨⟨by simpa using hr, hr⟩, ⟨by simpa using hr, hr⟩⟩
  have hHs : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (C.H 0) box :=
    hH.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨hW0, hz⟩)
  have hIs : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (C.H 0).symm (C.H 0 '' box) :=
    hInv.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨hW0, hz⟩)
  have hHo := (hHs.contDiffAt (hbox.mem_nhds hz)).differentiableAt (by simp)
  have hIo := (hIs.contDiffAt
    (((C.H 0).isOpen_image_of_subset_source hbox (hsrc 0 hW0).1).mem_nhds
      (mem_image_of_mem _ hz))).differentiableAt (by simp)
  have hid : (fderiv ℝ (C.H 0).symm (C.H 0 0)).comp (fderiv ℝ (C.H 0) 0) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    apply HasFDerivAt.unique _ (hasFDerivAt_id (0 : ℝ × ℝ))
    apply (hIo.hasFDerivAt.comp 0 hHo.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [hbox.mem_nhds hz] with z hz
    exact ((C.H 0).left_inv ((hsrc 0 hW0).1 hz)).symm
  have hHinj : Function.Injective (fderiv ℝ (C.H 0) 0) := by
    intro v w hvw
    have he (z : ℝ × ℝ) := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L z) hid
    change ∀ z, fderiv ℝ (C.H 0).symm (C.H 0 0) (fderiv ℝ (C.H 0) 0 z) = z at he
    rw [← he v, ← he w, hvw]
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let P : ℝ × ℝ → ℝ × ℝ := fun z ↦ E (C.H 0 z)
  let p := d.labeling.geometry.vertex k
  let i := d.labeling.geometry.active k
  let j := d.labeling.geometry.active (previous k)
  have hP0 : P 0 = p := by
    change E (C.H 0 0) = p
    rw [(hsrc 0 hW0).2]
    exact (finTwoArrowEquiv ℝ).apply_symm_apply p
  have hPs : ContDiffOn ℝ (↑(⊤ : ℕ∞)) P box := E.contDiff.comp_contDiffOn hHs
  have hPd : HasFDerivAt P (E.toContinuousLinearMap.comp (fderiv ℝ (C.H 0) 0)) 0 :=
    E.hasFDerivAt.comp 0 hHo.hasFDerivAt
  have hPinj : Function.Injective (fderiv ℝ P 0) := by
    rw [hPd.fderiv]
    exact E.injective.comp hHinj
  let F : Fin 3 → (ℝ × ℝ) → ℝ := fun l z ↦ ChebyshevGeometry.factor s l (P z)
  have hfac (l : Fin 3) : ContDiff ℝ (↑(⊤ : ℕ∞)) (ChebyshevGeometry.factor s l) := by
    obtain ⟨hA, hB, hC, _⟩ := ChebyshevData.factor_derivatives s
    fin_cases l
    · exact hA
    · exact hB
    · exact hC
  have hFs (l : Fin 3) : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (F l) box :=
    (hfac l).comp_contDiffOn hPs
  obtain ⟨hi0, hj0, hij, hdet, hother⟩ := hostCornerOrientation d k
  change ChebyshevGeometry.factor s i p = 0 at hi0
  change ChebyshevGeometry.factor s j p = 0 at hj0
  change i ≠ j at hij
  change (ChebyshevGeometry.gradient s i p).1 * (ChebyshevGeometry.gradient s j p).2 -
    (ChebyshevGeometry.gradient s i p).2 * (ChebyshevGeometry.gradient s j p).1 < 0 at hdet
  have hF0 (l : Fin 3) : F l 0 = ChebyshevGeometry.factor s l p := by simp only [F, hP0]
  have hFd (l : Fin 3) : fderiv ℝ (F l) 0 =
      (fderiv ℝ (ChebyshevGeometry.factor s l) p).comp (fderiv ℝ P 0) := by
    have hd := ((hfac l).differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := P 0)
    simpa only [F, Function.comp_def, hP0] using (hd.comp 0 hPd.differentiableAt.hasFDerivAt).fderiv
  have hcoord (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) :
      L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    rfl
  have hker (v : ℝ × ℝ)
      (hi : fderiv ℝ (ChebyshevGeometry.factor s i) p v = 0)
      (hj : fderiv ℝ (ChebyshevGeometry.factor s j) p v = 0) : v = 0 := by
    rw [hcoord] at hi hj
    change v.1 * (ChebyshevGeometry.gradient s i p).1 +
      v.2 * (ChebyshevGeometry.gradient s i p).2 = 0 at hi
    change v.1 * (ChebyshevGeometry.gradient s j p).1 +
      v.2 * (ChebyshevGeometry.gradient s j p).2 = 0 at hj
    have hx : ((ChebyshevGeometry.gradient s i p).1 *
        (ChebyshevGeometry.gradient s j p).2 - (ChebyshevGeometry.gradient s i p).2 *
        (ChebyshevGeometry.gradient s j p).1) * v.1 = 0 := by
      linear_combination (ChebyshevGeometry.gradient s j p).2 * hi -
        (ChebyshevGeometry.gradient s i p).2 * hj
    have hy : ((ChebyshevGeometry.gradient s i p).1 *
        (ChebyshevGeometry.gradient s j p).2 - (ChebyshevGeometry.gradient s i p).2 *
        (ChebyshevGeometry.gradient s j p).1) * v.2 = 0 := by
      linear_combination (ChebyshevGeometry.gradient s i p).1 * hj -
        (ChebyshevGeometry.gradient s j p).1 * hi
    exact Prod.ext ((mul_eq_zero.mp hx).resolve_left hdet.ne)
      ((mul_eq_zero.mp hy).resolve_left hdet.ne)
  have hinj : Function.Injective (fun v ↦ (fderiv ℝ (F j) 0 v, fderiv ℝ (F i) 0 v)) := by
    intro v w he
    apply hPinj
    apply sub_eq_zero.mp
    apply hker
    · have he' := congrArg Prod.snd he
      change fderiv ℝ (F i) 0 v = fderiv ℝ (F i) 0 w at he'
      rw [hFd] at he'
      simpa only [map_sub, sub_eq_zero, ContinuousLinearMap.comp_apply] using he'
    · have he' := congrArg Prod.fst he
      change fderiv ℝ (F j) 0 v = fderiv ℝ (F j) 0 w at he'
      rw [hFd] at he'
      simpa only [map_sub, sub_eq_zero, ContinuousLinearMap.comp_apply] using he'
  have hneg : ∀ᶠ z in nhds (0 : ℝ × ℝ), ∀ l, l ≠ i → l ≠ j → F l z < 0 := by
    apply Filter.eventually_all.mpr
    intro l
    by_cases hli : l = i
    · exact Filter.Eventually.of_forall (by simp [hli])
    by_cases hlj : l = j
    · exact Filter.Eventually.of_forall (by simp [hlj])
    have hn : F l 0 < 0 := by rw [hF0]; exact hother l hli hlj
    filter_upwards [((hFs l).contDiffAt (hbox.mem_nhds hz)).continuousAt.eventually
      (gt_mem_nhds hn)] with z hz
    exact fun _ _ ↦ hz
  obtain ⟨O, hOsub, hO, hO0⟩ := mem_nhds_iff.mp hneg
  have hx (x : ℝ) (hx : x ∈ Ioc 0 a) : F j (x, 0) = 0 ∧ F i (x, 0) < 0 := by
    obtain ⟨t, ht, he⟩ := hin x hx
    have hPt : P (x, 0) = d.labeling.geometry.edge (previous k) t := by
      change E (C.H 0 (x, 0)) = _
      rw [← he]
      exact (finTwoArrowEquiv ℝ).apply_symm_apply _
    have ht0 : 0 < t := ((D₀.sectionPosition_mem _).1.trans
      (D₀.incomingCut_mem _).1).trans ht.1
    exact ⟨by simpa only [F, hPt] using
        d.labeling.geometry.edge_factor_zero (previous k) t ⟨ht0.le, ht.2.le⟩,
      by simpa only [F, hPt] using
        d.labeling.geometry.edge_other_negative (previous k) t ⟨ht0, ht.2⟩ i hij⟩
  have hy (y : ℝ) (hy : y ∈ Ioc 0 b) : F i (0, y) = 0 ∧ F j (0, y) < 0 := by
    obtain ⟨t, ht, he⟩ := hout y hy
    have hPt : P (0, y) = d.labeling.geometry.edge k t := by
      change E (C.H 0 (0, y)) = _
      rw [← he]
      exact (finTwoArrowEquiv ℝ).apply_symm_apply _
    have ht1 : t < 1 := ht.2.trans ((D₀.outgoingCut_mem _).2.trans
      (D₀.sectionPosition_mem _).2)
    exact ⟨by simpa only [F, hPt] using
        d.labeling.geometry.edge_factor_zero k t ⟨ht.1.le, ht1.le⟩,
      by simpa only [F, hPt] using
        d.labeling.geometry.edge_other_negative k t ⟨ht.1, ht1⟩ j hij.symm⟩
  obtain ⟨r, hr0, hrC, hrneg⟩ := negative_on_small_positive_quadrant
    (F j) (F i) (box ∩ O) (hbox.inter hO) ⟨hz, hO0⟩
    ((hFs j).mono inter_subset_left) ((hFs i).mono inter_subset_left)
    ((hF0 j).trans hj0) ((hF0 i).trans hi0) hinj a b C.radius ha hb hr hx hy
  refine ⟨r, hr0, hrC, ?_⟩
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨hzU, hj, hi⟩ := hrneg z hz
  have hall (l : Fin 3) : F l z < 0 := by
    by_cases hli : l = i
    · simpa only [hli] using hi
    by_cases hlj : l = j
    · simpa only [hlj] using hj
    exact hOsub hzU.2 l hli hlj
  exact ⟨hall 0, hall 1, hall 2⟩

end Hilbert16.HostCyclicPassage

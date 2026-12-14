/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.FiniteFaceCoarea
public import LeanPool.OpaqueSets.RectangleSections
public import LeanPool.OpaqueSets.SectionFrontier
public import LeanPool.OpaqueSets.JohnEnclosure

/-! The Haar reduction for inner polytope targets and finite rectangular competitors. -/

@[expose] public section

namespace OpaqueSets

open Set MeasureTheory
open scoped ENNReal BigOperators

/-- On a face of finite area, the sliced masses have finite real integrals. -/
theorem SurfaceSliceMass.real_integrals {m : ℕ} {c : Space (m + 2)}
    {U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2)} {S : Set (Space (m + 2))}
    (D : SurfaceSliceMass c U S) (hf : hmeasure (m + 1) S ≠ ∞) :
    (∀ᵐ Q ∂orthogonalHaar (m + 2), (∀ᵐ y ∂(volume : Measure (Space m)),
      hmeasure 1 (haarPlaneChart c U Q y ⁻¹' S) ≠ ∞) ∧
      Integrable (fun y => (hmeasure 1).real (haarPlaneChart c U Q y ⁻¹' S))) ∧
    Integrable (fun Q => ∫ y, (hmeasure 1).real (haarPlaneChart c U Q y ⁻¹' S)) (orthogonalHaar
      (m + 2)) ∧
    (∫ Q, (∫ y, (hmeasure 1).real (haarPlaneChart c U Q y ⁻¹' S)) ∂orthogonalHaar (m + 2)) =
      meanNormalLength m * (hmeasure (m + 1)).real S := by
  let L Q y := hmeasure 1 (haarPlaneChart c U Q y ⁻¹' S)
  let M Q := ∫⁻ y, L Q y
  have hM : (∫⁻ Q, M Q ∂orthogonalHaar (m + 2)) ≠ ∞ := by
    change (∫⁻ Q, (∫⁻ y, hmeasure 1 (haarPlaneChart c U Q y ⁻¹' S)) ∂orthogonalHaar (m + 2)) ≠ ∞
    rw [D.average]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have hQ := ae_lt_top D.orientations hM
  have he : (fun Q => ∫ y, (hmeasure 1).real (haarPlaneChart c U Q y ⁻¹' S)) =ᵐ[orthogonalHaar
    (m + 2)]
      fun Q => (M Q).toReal := by
    filter_upwards [hQ] with Q h
    exact integral_toReal (D.offsets Q) (ae_lt_top' (D.offsets Q) h.ne)
  refine ⟨?_, (integrable_toReal_of_lintegral_ne_top D.orientations.aemeasurable hM).congr
    he.symm,?_⟩
  · filter_upwards [hQ] with Q h
    exact ⟨(ae_lt_top' (D.offsets Q) h.ne).mono (fun _ hy => hy.ne),
      integrable_toReal_of_lintegral_ne_top (D.offsets Q) h.ne⟩
  · rw [integral_congr_ae he, integral_toReal D.orientations.aemeasurable hQ]
    change (∫⁻ Q, (∫⁻ y, hmeasure 1 (haarPlaneChart c U Q y ⁻¹' S)) ∂orthogonalHaar
      (m + 2)).toReal = _
    rw [D.average, ENNReal.toReal_mul, ENNReal.toReal_ofReal (meanNormalLength_bounds m).1.le];
      rfl

/-- Averaged coarea data for a polytope and a finite rectangular barrier. -/
noncomputable def finite_polytope_coarea {m : ℕ} (V : Finset (Space (m + 2)))
    (hP : FullBody (convexHull ℝ (V : Set (Space (m + 2))))) {ι : Type} [Fintype ι]
    (F : ι → Set (Space (m + 2))) (hF : ∀ i, ∃ (f : Space (m + 1) → Space (m + 2))
      (w : Fin (m + 1) → ℝ), Isometry f ∧ F i = f '' coordinateRectangle w)
    (c : Space (m + 2)) (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2))
    (hf : hmeasure (m + 1) (⋃ i, F i) ≠ ∞) :
    FixedBodyCoarea (orthogonalHaar (m + 2)) (haarPlaneChart c U) (convexHull ℝ (V : Set (Space
      (m + 2)))) (⋃ i, F i) := by
  let P := convexHull ℝ (V : Set (Space (m + 2)))
  let B := ⋃ i, F i
  let e := haarPlaneChart c U
  let l Q y := (hmeasure 1).real (e Q y ⁻¹' B)
  let p Q y := (hmeasure 1).real (e Q y ⁻¹' frontier P)
  obtain ⟨hrB, hiB, haB⟩ := (rectangle_union_slice_mass F hF c U).real_integrals hf
  obtain ⟨hrP, hiP, haP⟩ := (polytope_surface_slice_mass V hP c U).real_integrals
    (fullBody_surface_finite hP)
  have hex Q : (fun y => sectionExcess P B (e Q y)) =ᵐ[volume] fun y => l Q y - p Q y / 2 := by
    filter_upwards [haarPlane_section_frontier_ae hP c U Q] with y h
    have hfr : frontier (e Q y ⁻¹' P) = e Q y ⁻¹' frontier P := h.1
    simp only [sectionExcess, l, p, hfr]
  have hint : (fun Q => ∫ y, sectionExcess P B (e Q y)) =ᵐ[orthogonalHaar (m + 2)]
      fun Q => (∫ y, l Q y) - (∫ y, p Q y) / 2 := by
    filter_upwards [hrB, hrP] with Q hb hp
    rw [integral_congr_ae (hex Q), integral_sub hb.2 (hp.2.div_const 2), integral_div]
  refine
    { factor := meanNormalLength m
      pos := (meanNormalLength_bounds m).1
      le_one := (meanNormalLength_bounds m).2
      regular := ?_
      inner_integrable := ?_
      outer_integrable := (hiB.sub (hiP.div_const 2)).congr hint.symm
      coarea := ?_ }
  · filter_upwards [hrB] with Q h
    filter_upwards [haarPlane_section_frontier_ae hP c U Q, h.1] with y hy hf
    rcases hy.2 with h0 | ⟨hb, hd⟩
    · exact Or.inl ⟨h0, hf⟩
    · exact Or.inr ⟨hb, rectifiable_rectangle_plane_section F hF (e Q y) hf, hf, hd⟩
  · filter_upwards [hrB, hrP] with Q hb hp
    exact (hb.2.sub (hp.2.div_const 2)).congr (hex Q).symm
  · rw [integral_congr_ae hint, integral_sub hiB (hiP.div_const 2), integral_div]
    change (∫ Q, (∫ y, (hmeasure 1).real (e Q y ⁻¹' B)) ∂orthogonalHaar (m + 2)) -
      (∫ Q, (∫ y, (hmeasure 1).real (e Q y ⁻¹' frontier P)) ∂orthogonalHaar (m + 2)) / 2 = _
    rw [haB, haP]
    ring

/-- A quantitative planar estimate implies the exact projected-axis lower
bound on every finite rectangular competitor of a full-dimensional polytope. -/
theorem finite_polytope_haar_bound {m : ℕ} (hplane : PlanarWidthEstimate (1 / 10 ^ 700))
    (V : Finset (Space (m + 2))) (hP : FullBody (convexHull ℝ (V : Set (Space (m + 2)))))
    (a : Fin (m + 2) → ℝ) (ha : ∀ i, 0 < a i) (c : Space (m + 2))
    (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2)) (G : HaarSectionGeometry (convexHull ℝ (V : Set (Space
      (m + 2)))) a)
    (hchart : G.chart = haarPlaneChart c U) {ι : Type} [Fintype ι] (F : ι → Set (Space (m + 2)))
    (hF : ∀ i, ∃ (f : Space (m + 1) → Space (m + 2)) (w : Fin (m + 1) → ℝ),
      Isometry f ∧ F i = f '' coordinateRectangle w)
    (hop : BlocksLines (convexHull ℝ (V : Set (Space (m + 2)))) (⋃ i, F i)) :
    coefficient m (1 / 10 ^ 700) * shape a ≤ (∑ i, (hmeasure (m + 1)).real (F i)) -
      (hmeasure (m + 1)).real (frontier (convexHull ℝ (V : Set (Space (m + 2))))) / 2 := by
  have hface i : hmeasure (m + 1) (F i) ≠ ∞ := by
    obtain ⟨f, w, hi, he⟩ := hF i
    rw [he]
    exact rectangle_measure_ne_top f hi w
  have hsum : (∑ i, hmeasure (m + 1) (F i)) ≠ ∞ := ENNReal.sum_ne_top.mpr (fun i _ => hface i)
  have hle := measure_iUnion_fintype_le (hmeasure (m + 1)) F
  have hf := (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hsum)).ne
  have D : FixedBodyCoarea (orthogonalHaar (m + 2)) G.chart (convexHull ℝ (V : Set (Space (m + 2))))
    (⋃ i, F i) := by
    rw [hchart]
    exact finite_polytope_coarea V hP F hF c U hf
  have h := competitorGap_of_slices (by positivity) ha hop hplane (haarSliceData hP (ha _) hf G D)
  apply h.trans
  apply sub_le_sub_right
  simpa only [Measure.real, ENNReal.toReal_sum (fun i _ => hface i)] using ENNReal.toReal_mono hsum
    hle

end OpaqueSets

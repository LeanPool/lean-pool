/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Geometry
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Coarea on a transverse affine sheet, in every dimension. The formula
holds for every Lebesgue-null-measurable patch of the parameter plane, with
ordinary (unweighted, normalized) Hausdorff measures on both images.
The offset map can be any affine projection with the indicated coordinates.
All affine distortions are retained through their Euclidean Jacobians. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Parameter space of a sheet, with Euclidean product norm. -/
abbrev SheetParameter (m : ℕ) := WithLp 2 (Space m × ℝ)

/-- Parametrization of the line at offset y in the sheet coordinates. -/
noncomputable def sheetFiber {m : ℕ} (y : Space m) : ℝ →ᵃ[ℝ] SheetParameter m :=
  ((WithLp.linearEquiv 2 ℝ (Space m × ℝ)).symm.toLinearMap.toAffineMap).comp
    ((AffineMap.const ℝ ℝ y).prod (AffineMap.id ℝ ℝ))

/-- The subset of ambient space obtained from a parameter patch. -/
def sheetPatch {m n : ℕ} (A : SheetParameter m →ᵃ[ℝ] Space n)
    (D : Set (Space m × ℝ)) : Set (Space n) :=
  A '' ((WithLp.ofLp : SheetParameter m → Space m × ℝ) ⁻¹' D)

private theorem sheetParameter_finrank (m : ℕ) :
    Module.finrank ℝ (SheetParameter m) = m + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (Space m × ℝ)).finrank_eq, Module.finrank_prod,
    Module.finrank_self]
  simp [Space]

private theorem hausdorffMeasure_affine_image {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
    (A : U →ᵃ[ℝ] V) (s : Set U) :
    Measure.euclideanHausdorffMeasure (Module.finrank ℝ U) (A '' s) =
      ENNReal.ofReal A.linear.normDet * volume s := by
  have hA (x : U) : A x = A.linear x + A 0 := by
    simpa only [vadd_eq_add, add_zero] using A.map_vadd 0 x
  have hTranslation : Isometry (fun x : V => x + A 0) :=
    Isometry.of_dist_eq fun x y => dist_add_right x y (A 0)
  have hImage : A '' s = (fun x : V => x + A 0) '' (A.linear '' s) := by
    rw [Set.image_image]
    exact Set.image_congr (fun x _ => hA x)
  rw [hImage, hTranslation.euclideanHausdorffMeasure_image]
  exact A.linear.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s

/-- Hausdorff measure of the whole affine sheet patch. -/
theorem sheetPatch_measure {m n : ℕ} (A : SheetParameter m →ᵃ[ℝ] Space n)
    (D : Set (Space m × ℝ)) (hD : NullMeasurableSet D (volume.prod volume)) :
    hmeasure (m + 1) (sheetPatch A D) = ENNReal.ofReal A.linear.normDet *
      (volume.prod volume) D := by
  unfold sheetPatch
  rw [← sheetParameter_finrank m, hausdorffMeasure_affine_image]
  exact congrArg (ENNReal.ofReal A.linear.normDet * ·)
    ((WithLp.volume_preserving_ofLp (Space m) ℝ).measure_preimage hD)

/-- The ambient offset fiber of the patch is the affine image of the
corresponding parameter line, even if the patch has irregular boundary. -/
theorem sheetPatch_inter_offset {m n : ℕ} (A : SheetParameter m →ᵃ[ℝ] Space n)
    (π : Space n →ᵃ[ℝ] Space m)
    (hπ : ∀ (y : Space m) (t : ℝ), π (A (WithLp.toLp 2 (y, t))) = y)
    (D : Set (Space m × ℝ)) (y : Space m) :
    sheetPatch A D ∩ (π ⁻¹' {y}) = (A.comp (sheetFiber y)) '' (Prod.mk y ⁻¹' D) := by
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hy⟩
    have he := hπ (WithLp.ofLp z).1 (WithLp.ofLp z).2
    have hcoord : (WithLp.ofLp z).1 = y :=
      he.symm.trans (show π (A z) = y from hy)
    refine ⟨(WithLp.ofLp z).2, ?_, ?_⟩
    · change (y, (WithLp.ofLp z).2) ∈ D
      rw [← hcoord]
      exact hz
    · change A (WithLp.toLp 2 (y, (WithLp.ofLp z).2)) = A z
      rw [← hcoord]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨WithLp.toLp 2 (y, t), ht, rfl⟩, hπ y t⟩

/-- The Jacobian for the ruling line does not depend on the offset.
Multiplying its parameter length gives the normalized Hausdorff length of
the actual ambient fiber. -/
theorem sheetPatch_fiber_measure {m n : ℕ} (A : SheetParameter m →ᵃ[ℝ] Space n)
    (π : Space n →ᵃ[ℝ] Space m)
    (hπ : ∀ (y : Space m) (t : ℝ), π (A (WithLp.toLp 2 (y, t))) = y)
    (D : Set (Space m × ℝ)) (y : Space m) :
    hmeasure 1 (sheetPatch A D ∩ (π ⁻¹' {y})) =
      ENNReal.ofReal (A.comp (sheetFiber (0 : Space m))).linear.normDet *
        (volume : Measure ℝ) (Prod.mk y ⁻¹' D) := by
  rw [sheetPatch_inter_offset A π hπ D y]
  have hr : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [← hr, hausdorffMeasure_affine_image]; rfl

/-- Rectifiable coarea identity for one affine sheet. The multiplicative
form also handles zero Jacobians and infinite patch area. -/
theorem affineSheet_coarea {m n : ℕ} (A : SheetParameter m →ᵃ[ℝ] Space n)
    (π : Space n →ᵃ[ℝ] Space m)
    (hπ : ∀ (y : Space m) (t : ℝ), π (A (WithLp.toLp 2 (y, t))) = y)
    (D : Set (Space m × ℝ)) (hD : NullMeasurableSet D (volume.prod volume)) :
    ENNReal.ofReal A.linear.normDet *
        (∫⁻ y : Space m, hmeasure 1 (sheetPatch A D ∩ (π ⁻¹' {y}))) =
      ENNReal.ofReal (A.comp (sheetFiber (0 : Space m))).linear.normDet *
        hmeasure (m + 1) (sheetPatch A D) := by
  simp only [sheetPatch_fiber_measure A π hπ D]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Measure.prod_apply₀ hD,
    sheetPatch_measure A D hD]
  ac_rfl

/-- Countably many pairwise disjoint flat patches can be integrated together.
The coefficient of each patch is its one-dimensional ruling Jacobian divided
by its full sheet Jacobian. The patches may have different slopes. -/
theorem countableAffineSheets_coarea {m n : ℕ}
    (A : ℕ → SheetParameter m →ᵃ[ℝ] Space n) (π : Space n →ᵃ[ℝ] Space m)
    (hinj : ∀ i, Function.Injective (A i))
    (hπ : ∀ i (y : Space m) (t : ℝ), π (A i (WithLp.toLp 2 (y, t))) = y)
    (D : ℕ → Set (Space m × ℝ)) (hD : ∀ i, MeasurableSet (D i))
    (hdis : Pairwise (fun i j => Disjoint (sheetPatch (A i) (D i)) (sheetPatch (A j) (D j)))) :
    (∫⁻ y : Space m, hmeasure 1 ((⋃ i, sheetPatch (A i) (D i)) ∩ (π ⁻¹' {y}))) =
      ∑' i, (ENNReal.ofReal ((A i).comp (sheetFiber (0 : Space m))).linear.normDet /
        ENNReal.ofReal (A i).linear.normDet) * hmeasure (m + 1) (sheetPatch (A i) (D i)) := by
  let B := fun i => sheetPatch (A i) (D i)
  let F := fun (i : ℕ) (y : Space m) => hmeasure 1 (B i ∩ (π ⁻¹' {y}))
  have hB (i : ℕ) : MeasurableSet (B i) :=
    ((A i).continuous_of_finiteDimensional.measurableEmbedding (hinj i)).measurableSet_image.mpr
      ((hD i).preimage (WithLp.volume_preserving_ofLp (Space m) ℝ).measurable)
  have hF (i : ℕ) : Measurable (F i) := by
    simp only [F, B, sheetPatch_fiber_measure (A i) π (hπ i) (D i)]
    exact measurable_const.mul (measurable_measure_prodMk_left (ν := volume) (hD i))
  have hp (y : Space m) : hmeasure 1 ((⋃ i, B i) ∩ (π ⁻¹' {y})) = ∑' i, F i y := by
    rw [Set.iUnion_inter]
    apply measure_iUnion
    · intro i j h
      exact (hdis h).mono Set.inter_subset_left Set.inter_subset_left
    · intro i
      exact (hB i).inter (π.continuous_of_finiteDimensional.measurable
        (measurableSet_singleton y))
  change (∫⁻ y : Space m, hmeasure 1 ((⋃ i, B i) ∩ (π ⁻¹' {y}))) = _
  simp only [hp, lintegral_tsum (fun i => (hF i).aemeasurable)]
  apply tsum_congr
  intro i
  have hj : 0 < (A i).linear.normDet :=
    lt_of_le_of_ne (A i).linear.normDet_nonneg
      (Ne.symm (((A i).linear.normDet_ne_zero_tfae.out 5 1).mp
        ((A i).linear_injective_iff.mpr (hinj i))))
  have hJ := (ENNReal.ofReal_pos.mpr hj).ne'
  simp only [F, B, sheetPatch_fiber_measure (A i) π (hπ i) (D i)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← Measure.prod_apply₀ (hD i).nullMeasurableSet,
    sheetPatch_measure (A i) (D i) (hD i).nullMeasurableSet,
    ← mul_assoc, ENNReal.div_mul_cancel hJ ENNReal.ofReal_ne_top]

end OpaqueSets

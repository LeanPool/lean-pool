/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Array.Defs
public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Instances.PoissonCanonicalLaw

/-!
# The Poisson square array

The half-open squares in `paper/growth.tex`, lines 132–138, are represented
by independent clouds with marks in the origin cube. An alignment of Euclidean coordinates
places the resulting configuration in the physical half-open squares.
-/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper IsotropicVariance.Infra
open IsotropicVariance.Infra.Poisson IsotropicVariance.Infra.Instances
open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPFluctuations.Array

/-- Dimension index used by the canonical planar Poisson carrier. -/
abbrev PoissonPlaneDim := Module.finrank ℝ (Pt 1)

/-- The canonical planar Poisson carrier has two Euclidean coordinates. -/
theorem poissonPlaneDim_eq : PoissonPlaneDim = 2 := by
  rw [show PoissonPlaneDim = Module.finrank ℝ (Pt 1) from rfl,
    (WithLp.linearEquiv 2 ℝ (ℝ × E 1)).finrank_eq, Module.finrank_prod,
    Module.finrank_self, finrank_euclideanSpace_fin]

/-- Put the canonical dimension index in longitudinal-then-transverse order. -/
def poissonPlaneFin : Fin PoissonPlaneDim ≃ Fin 2 := finCongr poissonPlaneDim_eq

/-- Identify a canonical cube index with the pair of its integer coordinates. -/
def poissonSquareIndex : (Fin PoissonPlaneDim → ℤ) ≃ ℤ × ℤ :=
  (Equiv.piCongrLeft' (fun _ => ℤ) poissonPlaneFin).trans (finTwoArrowEquiv ℤ)

/-- Split the two Euclidean coordinates into the longitudinal and transverse factors. -/
def poissonPlaneLinear : E 2 ≃ₗ[ℝ] Pt 1 :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans <|
    (LinearEquiv.finTwoArrow ℝ ℝ).trans <|
      (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
        ((LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
          (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm)).trans <|
        (WithLp.linearEquiv 2 ℝ (ℝ × E 1)).symm

private theorem poissonPlaneLinear_lon (x : E 2) : Pt.lon (poissonPlaneLinear x) = x 0 := rfl
private theorem poissonPlaneLinear_tr (x : E 2) : Pt.tr (poissonPlaneLinear x) 0 = x 1 := rfl

/-- Convert canonical Euclidean coordinates into the physical longitudinal and transverse axes. -/
def poissonSquareAxes : E PoissonPlaneDim ≃ₗᵢ[ℝ] Pt 1 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ poissonPlaneFin).trans {
    toLinearEquiv := poissonPlaneLinear
    norm_map' := by
      intro x
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ), Fin.sum_univ_two]
      change ‖Pt.lon (poissonPlaneLinear x)‖ ^ 2 +
        ‖Pt.tr (poissonPlaneLinear x)‖ ^ 2 = _
      rw [poissonPlaneLinear_lon, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 => ℝ),
        Fin.sum_univ_one, poissonPlaneLinear_tr] }

private theorem poissonSquareAxes_lon (x : E PoissonPlaneDim) :
    Pt.lon (poissonSquareAxes x) = x (poissonPlaneFin.symm 0) := rfl

private theorem poissonSquareAxes_tr (x : E PoissonPlaneDim) :
    Pt.tr (poissonSquareAxes x) 0 = x (poissonPlaneFin.symm 1) := rfl

private theorem poissonSquareAxes_mem_cell (z : Fin PoissonPlaneDim → ℤ)
    {x : E PoissonPlaneDim} (hx : x ∈ cube z) : poissonSquareAxes x ∈ cell (poissonSquareIndex z)
      := by
  rw [cube_eq_preimage_pi] at hx
  exact ⟨(mem_pi.mp hx) _ (mem_univ _), (mem_pi.mp hx) _ (mem_univ _)⟩

/-- The alignment from the canonical Poisson realization to physical square coordinates. -/
def poissonSquareAlignment : Pt 1 ≃ᵃⁱ[ℝ] Pt 1 :=
  ((poissonCoordinates 1).trans poissonSquareAxes).toAffineIsometryEquiv

/-- A cube's integer corner as a vector in canonical Euclidean coordinates. -/
def poissonCubeCorner (z : Fin PoissonPlaneDim → ℤ) : E PoissonPlaneDim :=
  WithLp.toLp 2 fun j => (z j : ℝ)

/-- Translation from the origin to the indexed cube in canonical Euclidean coordinates. -/
def poissonCubeShift (z : Fin PoissonPlaneDim → ℤ) :
    E PoissonPlaneDim ≃ᵃⁱ[ℝ] E PoissonPlaneDim :=
  AffineIsometryEquiv.constVAdd ℝ _ (poissonCubeCorner z)

/-- Translating the origin cube places it exactly in the indexed half-open cube. -/
theorem poissonCubeShift_mem_cube_iff (z : Fin PoissonPlaneDim → ℤ)
    (x : E PoissonPlaneDim) : poissonCubeShift z x ∈ cube z ↔ x ∈ cube 0 := by
  simp only [cube, mem_ofPred_eq, funext_iff, cubeIndex, Int.floor_eq_iff]
  apply forall_congr'
  intro j
  change ((z j : ℝ) ≤ (z j : ℝ) + x j ∧ (z j : ℝ) + x j < (z j : ℝ) + 1) ↔
    ((0 : ℤ) : ℝ) ≤ x j ∧ x j < ((0 : ℤ) : ℝ) + 1
  rw [Int.cast_zero, zero_add]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Translate an origin-cube mark to its indexed cube. -/
def poissonCubeMark (z : Fin PoissonPlaneDim → ℤ) (x : cube (0 : Fin PoissonPlaneDim → ℤ)) :
    cube z :=
  ⟨poissonCubeShift z x, (poissonCubeShift_mem_cube_iff z x).2 x.property⟩

private theorem measurable_poissonCubeMark (z : Fin PoissonPlaneDim → ℤ) :
    Measurable (poissonCubeMark z) :=
  ((poissonCubeShift z).continuous.measurable.comp measurable_subtype_coe).subtype_mk

private theorem map_poissonCubeMark (z : Fin PoissonPlaneDim → ℤ) :
    (cubeUniform 0).map (poissonCubeMark z) = cubeUniform z := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_cube z)).map_injective
  rw [Measure.map_map measurable_subtype_coe (measurable_poissonCubeMark z), map_cubeUniform]
  change (cubeUniform 0).map (poissonCubeShift z ∘ Subtype.val) = _
  rw [← Measure.map_map (poissonCubeShift z).continuous.measurable measurable_subtype_coe,
    map_cubeUniform]
  have hpre : poissonCubeShift z ⁻¹' cube z = cube 0 :=
    Set.ext (poissonCubeShift_mem_cube_iff z)
  have hvolume : volume.map (poissonCubeShift z) = volume :=
    (measurePreserving_add_left volume (poissonCubeCorner z)).map_eq
  rw [← hpre, ← Measure.restrict_map (poissonCubeShift z).continuous.measurable (measurableSet_cube
    z),
    hvolume]

/-- A Poisson square's count and marks, with the marks based in the origin cube. -/
abbrev PoissonSquareSample := CloudSample (cube (0 : Fin PoissonPlaneDim → ℤ))

/-- Translate the marks of a cloud, keeping its count. -/
def poissonCubeSample (z : Fin PoissonPlaneDim → ℤ) (w : PoissonSquareSample) :
    CloudSample (cube z) :=
  (w.1, fun n => poissonCubeMark z (w.2 n))

private theorem measurable_poissonCubeSample (z : Fin PoissonPlaneDim → ℤ) :
    Measurable (poissonCubeSample z) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun n =>
    (measurable_poissonCubeMark z).comp ((measurable_pi_apply n).comp measurable_snd))

private theorem map_poissonCubeSample (lam : ℝ≥0) (z : Fin PoissonPlaneDim → ℤ) :
    (cloudLaw lam (cubeUniform 0)).map (poissonCubeSample z) = cloudLaw lam (cubeUniform z) := by
  let f (xs : ℕ → cube (0 : Fin PoissonPlaneDim → ℤ)) n := poissonCubeMark z (xs n)
  have hf : Measurable f := measurable_pi_iff.mpr fun n =>
    (measurable_poissonCubeMark z).comp (measurable_pi_apply n)
  unfold cloudLaw
  change ((ProbabilityTheory.poissonMeasure lam).prod _).map (Prod.map id f) = _
  rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
  have hmap : (Measure.infinitePi (fun _ : ℕ => cubeUniform 0)).map f =
      Measure.infinitePi (fun _ : ℕ => cubeUniform z) := by
    change (Measure.infinitePi _).map (fun xs n => poissonCubeMark z (xs n)) = _
    rw [Measure.infinitePi_map_pi (fun _ : ℕ => cubeUniform 0)
      (fun _ => measurable_poissonCubeMark z)]
    simp only [map_poissonCubeMark]
  rw [hmap]

/-- Reindex the uniform product and translate its clouds into the canonical dependent product. -/
def poissonSquareProcess (ξ : ℤ × ℤ → PoissonSquareSample) : ProcessSample PoissonPlaneDim :=
  fun z => poissonCubeSample z (ξ (poissonSquareIndex z))

private theorem measurable_poissonSquareProcess : Measurable poissonSquareProcess :=
  measurable_pi_iff.mpr fun z =>
    (measurable_poissonCubeSample z).comp (measurable_pi_apply (poissonSquareIndex z))

private theorem map_poissonSquareProcess (lam : ℝ≥0) :
    (Measure.infinitePi fun _ : ℤ × ℤ => cloudLaw lam (cubeUniform 0)).map poissonSquareProcess =
      processLaw PoissonPlaneDim lam := by
  let e := MeasurableEquiv.piCongrLeft (fun _ => PoissonSquareSample) poissonSquareIndex.symm
  have he : (Measure.infinitePi fun _ : ℤ × ℤ => cloudLaw lam (cubeUniform 0)).map e =
      Measure.infinitePi (fun _ : Fin PoissonPlaneDim → ℤ => cloudLaw lam (cubeUniform 0)) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : Fin PoissonPlaneDim → ℤ =>
      cloudLaw lam (cubeUniform 0)) poissonSquareIndex.symm
  have hcomp (ξ : ℤ × ℤ → PoissonSquareSample) (z : Fin PoissonPlaneDim → ℤ) :
      e ξ z = ξ (poissonSquareIndex z) := by
    simpa only [e, Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => PoissonSquareSample)
        poissonSquareIndex.symm ξ (poissonSquareIndex z))
  have hprocess : poissonSquareProcess =
      (fun xs z => poissonCubeSample z (xs z)) ∘ e := by
    funext ξ z
    change poissonCubeSample z (ξ (poissonSquareIndex z)) = poissonCubeSample z (e ξ z)
    rw [hcomp]
  have hm : Measurable (fun (xs : (Fin PoissonPlaneDim → ℤ) → PoissonSquareSample) z =>
      poissonCubeSample z (xs z)) :=
    measurable_pi_iff.mpr fun z =>
      (measurable_poissonCubeSample z).comp (measurable_pi_apply z)
  rw [hprocess, ← Measure.map_map hm e.measurable, he,
    Measure.infinitePi_map_pi (fun _ : Fin PoissonPlaneDim → ℤ => cloudLaw lam (cubeUniform 0))
      measurable_poissonCubeSample]
  simp only [map_poissonCubeSample, processLaw]

/-- Glue the translated Poisson clouds and align the result with the physical lattice. -/
def poissonSquareGlue (ξ : ℤ × ℤ → PoissonSquareSample) : PoissonCarrier 1 :=
  poissonCarrierAction poissonSquareAlignment (poissonProcessEncode 1 (poissonSquareProcess ξ))

/-- Poisson gluing is measurable on the uniform product. -/
theorem measurable_poissonSquareGlue : Measurable poissonSquareGlue :=
  (measurable_poissonAction measurableEmbedding_poissonCarrierDecode poissonCarrierAction
    poissonCarrierDecode_action poissonSquareAlignment).comp
      ((measurable_poissonProcessEncode 1).comp measurable_poissonSquareProcess)

/-- The glued array has the canonical Poisson law. -/
theorem map_poissonSquareGlue (lam : ℝ≥0) :
    (Measure.infinitePi fun _ : ℤ × ℤ => cloudLaw lam (cubeUniform 0)).map poissonSquareGlue =
      poissonCanonicalLaw 1 lam := by
  let f := poissonCarrierAction poissonSquareAlignment
  have hf : MeasurePreserving f (poissonCanonicalLaw 1 lam) (poissonCanonicalLaw 1 lam) :=
    measurePreserving_poissonAction measurableEmbedding_poissonCarrierDecode
      (isPoissonProcess_poissonCarrierDecode 1 lam) poissonCarrierAction
      poissonCarrierDecode_action poissonSquareAlignment
  change (Measure.infinitePi _).map
    (f ∘ poissonProcessEncode 1 ∘ poissonSquareProcess) = _
  rw [← Measure.map_map hf.measurable
      ((measurable_poissonProcessEncode 1).comp measurable_poissonSquareProcess),
    ← Measure.map_map (measurable_poissonProcessEncode 1) measurable_poissonSquareProcess,
    map_poissonSquareProcess]
  exact hf.map_eq

/-- The measure contributed by the cloud in one physical square. -/
def poissonSquareCloud (i : ℤ × ℤ) (w : PoissonSquareSample) : Measure (Pt 1) :=
  (cloud w).map (fun x : cube (0 : Fin PoissonPlaneDim → ℤ) => latticeShift i (poissonSquareAxes x))

private theorem measurable_poissonSquareCloudMark (i : ℤ × ℤ) :
    Measurable (fun x : cube (0 : Fin PoissonPlaneDim → ℤ) =>
      latticeShift i (poissonSquareAxes x)) :=
  (latticeShift i).continuous.measurable.comp
    (poissonSquareAxes.continuous.measurable.comp measurable_subtype_coe)

private theorem poissonSquareAxes_shift (z : Fin PoissonPlaneDim → ℤ) (x : E PoissonPlaneDim) :
    poissonSquareAxes (poissonCubeShift z x) =
      latticeShift (poissonSquareIndex z) (poissonSquareAxes x) := by
  change poissonSquareAxes (poissonCubeCorner z + x) = _
  rw [map_add]
  congr 1
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact poissonSquareAxes_lon _
  · apply PiLp.ext
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change Pt.tr (poissonSquareAxes (poissonCubeCorner z)) 0 =
      (EuclideanSpace.single 0 ((poissonSquareIndex z).2 : ℝ)) 0
    rw [poissonSquareAxes_tr]
    simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
    rfl

private theorem cubeCloud_map_poissonSquareAxes (z : Fin PoissonPlaneDim → ℤ)
    (w : PoissonSquareSample) :
    (cubeCloud z (poissonCubeSample z w)).map poissonSquareAxes =
      poissonSquareCloud (poissonSquareIndex z) w := by
  rw [cubeCloud, Measure.map_map poissonSquareAxes.continuous.measurable measurable_subtype_coe]
  unfold poissonSquareCloud
  have hm := poissonSquareAxes.continuous.measurable.comp
    (measurable_subtype_coe : Measurable (Subtype.val : cube z → E PoissonPlaneDim))
  simp only [cloud, Measure.map_finset_sum' hm.aemeasurable,
    Measure.map_finset_sum' (measurable_poissonSquareCloudMark _).aemeasurable,
    Measure.map_dirac' hm, Measure.map_dirac' (measurable_poissonSquareCloudMark _)]
  apply Finset.sum_congr rfl
  intro n _
  exact congrArg Measure.dirac (poissonSquareAxes_shift z (w.2 n))

private theorem poissonSquareDecode_glue (ξ : ℤ × ℤ → PoissonSquareSample) :
    poissonCarrierDecode (poissonSquareGlue ξ) = Measure.sum (fun i => poissonSquareCloud i (ξ i))
      := by
  rw [poissonSquareGlue, poissonCarrierDecode_action, poissonCarrierDecode_processEncode,
    Measure.map_map poissonSquareAlignment.continuous.measurable
      (poissonCoordinates 1).symm.continuous.measurable]
  have haxes : poissonSquareAlignment ∘ (poissonCoordinates 1).symm =
      (poissonSquareAxes : E PoissonPlaneDim → Pt 1) := by
    funext x
    change poissonSquareAxes (poissonCoordinates 1 ((poissonCoordinates 1).symm x)) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [haxes, process, Measure.map_sum poissonSquareAxes.continuous.measurable.aemeasurable]
  simp only [poissonSquareProcess, cubeCloud_map_poissonSquareAxes]
  ext B hB
  simp only [Measure.sum_apply _ hB]
  exact poissonSquareIndex.tsum_eq (fun i => poissonSquareCloud i (ξ i) B)

private theorem poissonSquareCloud_apply_eq_zero (i : ℤ × ℤ) (w : PoissonSquareSample)
    {B : Set (Pt 1)} (hB : MeasurableSet B) (hdisj : Disjoint (cell i) B) :
    poissonSquareCloud i w B = 0 := by
  have hmark (x : cube (0 : Fin PoissonPlaneDim → ℤ)) :
      latticeShift i (poissonSquareAxes x) ∈ cell i := by
    let z := poissonSquareIndex.symm i
    have hi : poissonSquareIndex z = i := poissonSquareIndex.apply_symm_apply i
    have hz := poissonSquareAxes_mem_cell z (poissonCubeMark z x).property
    change poissonSquareAxes (poissonCubeShift z x) ∈ cell (poissonSquareIndex z) at hz
    rwa [poissonSquareAxes_shift, hi] at hz
  have hpre : (fun x : cube (0 : Fin PoissonPlaneDim → ℤ) =>
      latticeShift i (poissonSquareAxes x)) ⁻¹' B = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => Set.disjoint_left.mp hdisj (hmark x) hx
  rw [poissonSquareCloud, Measure.map_apply (measurable_poissonSquareCloudMark i) hB,
    hpre, measure_empty]

/-- Agreement on the squares meeting the prescribed neighborhood determines regional information. -/
theorem poissonSquare_insep (lam : ℝ≥0) (ξ ξ' : ℤ × ℤ → PoissonSquareSample)
    (U : Set (Pt 1)) (hU : IsOpen U)
    (hξ : ∀ i, (Metric.cthickening (1 / 4) (cell i) ∩ U).Nonempty → ξ i = ξ' i)
    (A : Set (PoissonCarrier 1)) (hA : MeasurableSet[(poissonNoiseModel 1 lam).info U] A) :
    poissonSquareGlue ξ ∈ A ↔ poissonSquareGlue ξ' ∈ A := by
  have hrestrict :
      (poissonCarrierDecode (poissonSquareGlue ξ)).restrict U =
        (poissonCarrierDecode (poissonSquareGlue ξ')).restrict U := by
    ext B hB
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB, poissonSquareDecode_glue,
      poissonSquareDecode_glue, Measure.sum_apply _ (hB.inter hU.measurableSet),
      Measure.sum_apply _ (hB.inter hU.measurableSet)]
    apply tsum_congr
    intro i
    by_cases h : (Metric.cthickening (1 / 4) (cell i) ∩ U).Nonempty
    · rw [hξ i h]
    · have hdisj : Disjoint (cell i) (B ∩ U) := by
        apply Set.disjoint_left.mpr
        intro x hx hxBU
        exact h ⟨x, Metric.self_subset_cthickening _ hx, hxBU.2⟩
      rw [poissonSquareCloud_apply_eq_zero i _ (hB.inter hU.measurableSet) hdisj,
        poissonSquareCloud_apply_eq_zero i _ (hB.inter hU.measurableSet) hdisj]
  change MeasurableSet[((Paper.Noise.info (Paper.Noise.poisson lam) U).comap
    poissonCarrierDecode)] A at hA
  rw [poisson_info_eq_comap_restrict hU.measurableSet, MeasurableSpace.comap_comp] at hA
  obtain ⟨T, _, rfl⟩ := hA
  change (poissonCarrierDecode (poissonSquareGlue ξ)).restrict U ∈ T ↔
    (poissonCarrierDecode (poissonSquareGlue ξ')).restrict U ∈ T
  rw [hrestrict]

private theorem poissonSquare_latticeShift_add (i v : ℤ × ℤ) (x : Pt 1) :
    latticeShift v (latticeShift i x) = latticeShift (i + v) x := by
  change Pt.mk (v.1 : ℝ) (EuclideanSpace.single 0 (v.2 : ℝ)) +
      (Pt.mk (i.1 : ℝ) (EuclideanSpace.single 0 (i.2 : ℝ)) + x) =
    Pt.mk ((i + v).1 : ℝ) (EuclideanSpace.single 0 ((i + v).2 : ℝ)) + x
  rw [← add_assoc, add_comm (Pt.mk (v.1 : ℝ) _)]
  congr 1
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact Int.cast_add _ _ |>.symm
  · apply PiLp.ext
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (EuclideanSpace.single 0 (i.2 : ℝ)) 0 + (EuclideanSpace.single 0 (v.2 : ℝ)) 0 =
      (EuclideanSpace.single 0 ((i.2 + v.2 : ℤ) : ℝ)) 0
    simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, Int.cast_add]

private theorem poissonSquareCloud_map_shift (i v : ℤ × ℤ) (w : PoissonSquareSample) :
    (poissonSquareCloud i w).map (latticeShift v) = poissonSquareCloud (i + v) w := by
  rw [poissonSquareCloud, Measure.map_map (latticeShift v).continuous.measurable
    (measurable_poissonSquareCloudMark i), poissonSquareCloud]
  congr 1
  funext x
  exact poissonSquare_latticeShift_add i v _

/-- Lattice reindexing translates the glued configuration. -/
theorem poissonSquareGlue_shift (v : ℤ × ℤ) (ξ : ℤ × ℤ → PoissonSquareSample) :
    poissonSquareGlue (fun i => ξ (i - v)) =
      poissonCarrierAction (latticeShift v) (poissonSquareGlue ξ) := by
  apply measurableEmbedding_poissonCarrierDecode.injective
  rw [poissonCarrierDecode_action, poissonSquareDecode_glue, poissonSquareDecode_glue,
    Measure.map_sum (latticeShift v).continuous.measurable.aemeasurable]
  simp only [poissonSquareCloud_map_shift]
  ext B hB
  simp only [Measure.sum_apply _ hB]
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.addRight v
  symm
  calc
    (∑' i, poissonSquareCloud (i + v) (ξ i) B) =
        ∑' i, poissonSquareCloud (e i) (ξ (e i - v)) B := by
      apply tsum_congr
      intro i
      change _ = poissonSquareCloud (i + v) (ξ (i + v - v)) B
      rw [add_sub_cancel_right]
    _ = _ := e.tsum_eq (fun i => poissonSquareCloud i (ξ (i - v)) B)

/-- The canonical planar Poisson model as a product of independent unit-square clouds. -/
noncomputable def poissonSquareArray (lam : ℝ≥0) (hlam : 0 < lam) :
    FPPFluctuations.Array.SquareArray (Infra.Instances.poissonNoiseModel 1 lam) := by
  have _ := hlam
  exact {
    Ξ := PoissonSquareSample
    ν := cloudLaw lam (cubeUniform 0)
    glue := poissonSquareGlue
    measurable_glue := measurable_poissonSquareGlue
    map_glue := map_poissonSquareGlue lam
    goodCell := univ
    measurableSet_goodCell := MeasurableSet.univ
    ae_goodCell := by rw [compl_univ, measure_empty]
    insep := fun ξ ξ' _ _ U hU hξ A hA => poissonSquare_insep lam ξ ξ' U hU hξ A hA
    glue_shift := fun v ξ _ => poissonSquareGlue_shift v ξ }

end FPPFluctuations.Array

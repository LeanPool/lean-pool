/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagNormalized.Spectrum
public import LeanPool.C182DirectionalRank.C182FiniteTagSection.VoidLimit
public import LeanPool.C182DirectionalRank.C182Ratio.BlockDet
import LeanPool.C182DirectionalRank.C182FiniteTagSubset.Measure
import LeanPool.C182DirectionalRank.C182Ratio.DetBound
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The finite sections in the actual probability limit and normalized
operator algebra are the same operators on the same measured tagged space.
No asymptotic, full determinant, or infinite trace assertion. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder Matrix
namespace C182FiniteTag
open C182TriadOp C182Ratio
variable {d m k : ℕ} {I : Type*} {A : Set (Site d)}

/-- The common finite span of the fixed basis on the actual aperture, with
identical cutoff and spin-site measure for every pocket mask. -/
def actualSectionSpace (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A)))
    (F : Finset I) : Submodule ℂ (H2 (spinMeasure (k:=k) A)) := by
  classical
  exact Submodule.span ℂ (F.image (fun i => b i) : Set (H2 (spinMeasure (k:=k) A)))

instance actualSectionSpace_finiteDimensional (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A)))
    (F : Finset I) : FiniteDimensional ℂ (actualSectionSpace b F) := by
  classical
  unfold actualSectionSpace
  infer_instance

private def actualSectionBasis (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A)))
    (F : Finset I) : OrthonormalBasis F ℂ (actualSectionSpace b F) := by
  classical
  exact OrthonormalBasis.span b.orthonormal F

private theorem actualSectionBasis_coe (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A)))
    (F : Finset I) (j : F) : ((actualSectionBasis b F j : actualSectionSpace b F) :
      H2 (spinMeasure (k:=k) A)) = b j.val := by
  classical
  exact OrthonormalBasis.span_apply b.orthonormal F j

/-- The exact adjoint of aperture synthesis restricted to this output span. -/
def actualSectionAdjoint (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤) (R : ℝ)
    (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A))) (F : Finset I) :
    actualSectionSpace b F →L[ℂ] H2 (probeMeasure S Ω) :=
  (apertureX u unit S Ω A bound hA R).adjoint.comp (actualSectionSpace b F).subtypeL

private theorem native_adjoint_ae (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤) (R : ℝ)
    (v : H2 (spinMeasure (k := k) A)) :
    ⇑((apertureX u unit S Ω A bound hA R).adjoint v) =ᵐ[probeMeasure S Ω]
      (taggedKernel u unit S R).flip.form v := by
  let : IsFiniteMeasure (probeMeasure S Ω) := finite_probeMeasure_of_bounded S Ω bound
  let : IsFiniteMeasure (spinMeasure (k:=k) A) := finite_spinMeasure hA
  let K := taggedKernel (d:=d) u unit S R
  change ⇑((K.operator (probeMeasure S Ω) (spinMeasure A)).adjoint v) =ᵐ[_] K.flip.form v
  rw [K.operator_adjoint]
  exact K.flip.operator_rep v

private theorem native_marked_adjoint_inner (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤) (R : ℝ)
    (i : S) (v w : H2 (spinMeasure (k := k) A)) :
    let T := (apertureX u unit S Ω A bound hA R).adjoint
    let T₁ := (apertureX u unit {i.val} Ω A bound hA R).adjoint
    ⟪markProj i (T v),markProj i (T w)⟫_ℂ = ⟪T₁ v,T₁ w⟫_ℂ := by
  classical
  dsimp only
  let J : Finset (Fin m) := {i.val}
  let hJ : J ⊆ S := Finset.singleton_subset_iff.mpr i.property
  let μ := probeMeasure S Ω
  let μ₁ := probeMeasure J Ω
  let D := subsetProbeMask (d:=d) J S
  let e := subsetProbeIncl (d:=d) hJ
  let T := (apertureX u unit S Ω A bound hA R).adjoint
  let T₁ := (apertureX u unit J Ω A bound hA R).adjoint
  let f (p : ProbePoint d S) := ⟪(taggedKernel u unit S R).flip.form v p,
    (taggedKernel u unit S R).flip.form w p⟫_ℂ
  have rep (z : H2 (spinMeasure (k:=k) A)) := native_adjoint_ae u unit S Ω bound hA R z
  have rep₁ (z : H2 (spinMeasure (k:=k) A)) := native_adjoint_ae u unit J Ω bound hA R z
  have hf : Integrable f μ := (L2.integrable_inner (T v) (T w)).congr (by
    filter_upwards [rep v,rep w] with p hp hq
    change ⟪(T v) p,(T w) p⟫_ℂ = f p
    rw [hp,hq])
  have mp : MeasurePreserving e μ₁ (μ.restrict D) :=
    subsetProbe_measurePreserving hJ Ω meas
  have hm : AEStronglyMeasurable f (μ₁.map e) := by
    rw [mp.map_eq]
    exact (hf.mono_measure Measure.restrict_le_self).aestronglyMeasurable
  have hmap := integral_map mp.measurable.aemeasurable hm
  rw [mp.map_eq] at hmap
  change ⟪markProj i (T v),markProj i (T w)⟫_ℂ = ⟪T₁ v,T₁ w⟫_ℂ
  calc
    _ = ∫ p in D, f p ∂μ := by
      rw [L2.inner_def,← integral_indicator (subsetProbeMask_measurable J S)]
      apply integral_congr_ae
      filter_upwards [markProj_rep (m:=μ) i (T v),markProj_rep (m:=μ) i (T w),rep v,rep w]
        with p hp hq hv hw
      have hd : p ∈ D ↔ p.1 = i := by
        change p.1.val ∈ ({i.val} : Finset (Fin m)) ↔ p.1 = i
        rw [Finset.mem_singleton]
        exact ⟨Subtype.ext,congrArg Subtype.val⟩
      rw [hp,hq]
      by_cases he : p.1 = i
      · rw [ite_eq_left he,ite_eq_left he,Set.indicator_of_mem (hd.mpr he),hv,hw]
      · rw [ite_eq_right he,ite_eq_right he,Set.indicator_of_notMem (fun h => he (hd.mp h)),
          inner_zero_left]
    _ = ∫ p, f (e p) ∂μ₁ := hmap
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [rep₁ v,rep₁ w] with p hp hq
      change f (e p) = ⟪(T₁ v) p,(T₁ w) p⟫_ℂ
      rw [hp,hq]
      rfl

private theorem support_joint_det_matches_gram {H F ι J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
    [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H) (q : OrthonormalBasis J ℂ F) :
    (supportMatrix p T (1 - T.comp T.adjoint)).det =
      (1 - Matrix.gram ℂ (fun j : J => T (q j))).det := by
  have h := det_input_eq_output T (tagSupport p T) (supportBasis p T) q (image_mem_tagSupport p T)
  have hb : (fun i => ((supportBasis p T) i : H)) = tagFrame p T :=
    funext (supportBasis_val p T)
  rw [hb] at h
  rw [supportMatrix_sub, supportMatrix_one]
  exact h

private theorem real_deficiency_det {J : Type*} [Fintype J] [DecidableEq J]
    (G : Matrix J J ℂ) (hG : G.IsHermitian) :
    (1 - G).det = ((1 - G).det.re : ℂ) := by
  rw [det_one_sub_eq_product G hG, Complex.ofReal_re]

private theorem re_prod_of_real {J : Type*} [Fintype J] (D : J → ℂ)
    (real : ∀ i, D i = ((D i).re : ℂ)) :
    (∏ i, D i).re = ∏ i, (D i).re := by
  have eq : (∏ i, D i) = ∏ i, ((D i).re : ℂ) :=
    Finset.prod_congr rfl (fun i _ => real i)
  rw [eq, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Exact finite tag block join: X†Q_F X on the original input, with its
joint determinant and product of singleton block determinants identified
at the same cutoff with the actual measured aperture sections. -/
theorem actual_section_covariance_joint_and_blocks [DecidableEq I]
    (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1) (S : Finset (Fin m))
    (Ω : Fin m → Set (Site d)) (A : Set (Site d)) (meas : ∀ i, MeasurableSet (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤) (R : ℝ)
    (b : HilbertBasis I ℂ (H2 (spinMeasure (k := k) A))) (F : Finset I) :
    let X := apertureX u unit S Ω A bound hA R
    let p := actualTagBlocks S Ω
    let T := actualSectionAdjoint u unit S Ω A bound hA R b F
    let K := T.comp T.adjoint
    K = X.adjoint.comp ((actualSectionSpace b F).starProjection.comp X) ∧
    (supportMatrix p T (jointDeficiency K)).det.re =
      (1-actualApertureSection u unit S Ω A bound hA R b F).det.re ∧
    (supportMatrix p T (p.blockDeficiency K)).det.re =
      ∏ i ∈ S, (1-actualApertureSection u unit {i} Ω A bound hA R b F).det.re := by
  classical
  dsimp only
  let X := apertureX u unit S Ω A bound hA R
  let p := actualTagBlocks S Ω
  let V := actualSectionSpace b F
  let q := actualSectionBasis b F
  let T := actualSectionAdjoint u unit S Ω A bound hA R b F
  let K := T.comp T.adjoint
  have tr (j : F) : T (q j) = X.adjoint (b j.val) := by
    change X.adjoint ((q j : V) : H2 (spinMeasure (k:=k) A)) = _
    rw [actualSectionBasis_coe b F j]
  have out : Matrix.gram ℂ (fun j : F => T (q j)) =
      actualApertureSection u unit S Ω A bound hA R b F := by
    change Matrix.gram ℂ (fun j : F => T (q j)) =
      Matrix.gram ℂ (fun j : F => X.adjoint (b j.val))
    exact congrArg (Matrix.gram ℂ) (funext tr)
  have mark (i : S) : Matrix.gram ℂ (fun j : F => (p.P i).comp T (q j)) =
      actualApertureSection u unit {i.val} Ω A bound hA R b F := by
    ext j l : 1
    simp only [Matrix.gram_apply]
    change ⟪markProj i (T (q j)),markProj i (T (q l))⟫_ℂ =
      ⟪(apertureX u unit {i.val} Ω A bound hA R).adjoint (b j.val),
        (apertureX u unit {i.val} Ω A bound hA R).adjoint (b l.val)⟫_ℂ
    rw [tr j,tr l]
    exact native_marked_adjoint_inner u unit S Ω meas bound hA R i (b j.val) (b l.val)
  refine ⟨?_,?_,?_⟩
  · change (X.adjoint.comp V.subtypeL).comp (X.adjoint.comp V.subtypeL).adjoint =
      X.adjoint.comp (V.starProjection.comp X)
    simp only [adjoint_comp,Submodule.adjoint_subtypeL,adjoint_adjoint,
      Submodule.starProjection,ContinuousLinearMap.comp_assoc]
  · change (supportMatrix p T (1 - K)).det.re = _
    have core := support_joint_det_matches_gram p T q
    have hout := congrArg (fun M : Matrix F F ℂ => (1 - M).det) out
    exact congrArg Complex.re (core.trans hout)
  · let D (i : S) := (1-actualApertureSection u unit {i.val} Ω A bound hA R b F).det
    have eqn : (supportMatrix p T (p.blockDeficiency K)).det = ∏ i, D i :=
      (support_block_det_eq_marked_output p T q).trans (Finset.prod_congr rfl (by
        intro i _
        rw [mark i]))
    have reOnly (i : S) : D i = (D i).re := by
      let S₁ := (apertureX u unit {i.val} Ω A bound hA R).adjoint
      let G := Matrix.gram ℂ (fun j : F => S₁ (b j.val))
      change (1 - G).det = (↑((1 - G).det.re) : ℂ)
      exact real_deficiency_det G (Matrix.posSemidef_gram ℂ _).isHermitian
    change (supportMatrix p T (p.blockDeficiency K)).det.re = _
    rw [congrArg Complex.re eqn, re_prod_of_real D reOnly]
    exact Finset.prod_coe_sort S (fun i : Fin m =>
      (1-actualApertureSection u unit {i} Ω A bound hA R b F).det.re)

end C182FiniteTag

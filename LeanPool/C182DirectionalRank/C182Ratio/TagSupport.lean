/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Ratio.DetBound
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Tag Support -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function Module ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate Matrix
namespace C182Ratio

open U22V C182TriadOp C182Aperture

section General

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact finite input tag block: range of P_i T, where T is the
actual aperture-basis restricted adjoint. -/
def tagImage (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H) (i : ι) :
    Submodule ℂ H :=
  ((p.P i).comp T).toLinearMap.range

instance [FiniteDimensional ℂ F] (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) (i : ι) : FiniteDimensional ℂ (tagImage p T i) := by
  unfold tagImage
  infer_instance

/-- Subspace spanned by the images of `T` under all tag projections. -/
def tagSupport (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H) : Submodule ℂ H :=
  ⨆ i, tagImage p T i

instance [FiniteDimensional ℂ F] (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) : FiniteDimensional ℂ (tagSupport p T) := by
  unfold tagSupport
  infer_instance

theorem mark_fix_tagImage (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H)
    (i j : ι) {x : H} (hx : x ∈ tagImage p T j) :
    p.P i x = if i=j then x else 0 := by
  rcases hx with ⟨v,rfl⟩
  change p.P i (p.P j (T v)) = if i=j then p.P j (T v) else 0
  have h := congrArg (fun B : H →L[ℂ] H => B (T v)) (p.mul_eq i j)
  change p.P i (p.P j (T v)) = (if i=j then p.P i else 0) (T v) at h
  by_cases hij : i=j <;> simpa only [hij,ite_true,ite_false,zero_apply] using h

theorem tagImage_orthogonal (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H) :
    OrthogonalFamily ℂ (fun i => tagImage p T i) (fun i => (tagImage p T i).subtypeₗᵢ) := by
  intro i j hij x y
  change ⟪(x:H),(y:H)⟫_ℂ = 0
  have hxi : p.P i (x:H) = (x:H) := by
    simpa using mark_fix_tagImage p T i i x.property
  have hyj : p.P i (y:H) = 0 := by
    simpa only [ite_eq_right hij] using mark_fix_tagImage p T i j y.property
  have hs : (p.P i).adjoint = p.P i := p.selfAdjoint i
  rw [← hxi,← hs,adjoint_inner_left,hyj,inner_zero_right]

theorem image_mem_tagSupport (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H) (v : F) :
    T v ∈ tagSupport p T := by
  have hsum : ∑ i, (p.P i) (T v) = T v := by
    rw [← sum_apply,p.sum_eq_one,one_apply_eq_self]
  rw [← hsum]
  apply Submodule.sum_mem
  intro i _
  exact (le_iSup (tagImage p T) i) ⟨v,rfl⟩

/-- E_m also captures the whole synthesis adjoint, and hence K_m = TT†
vanishes on its orthogonal complement. -/
theorem adjoint_vanish_off_tagSupport [CompleteSpace F] (p : MarkedBlocks (H := H) (ι := ι)) (T :
    F →L[ℂ] H)
    (x : H) (hx : x ∈ (tagSupport p T)ᗮ) : T.adjoint x = 0 := by
  apply ext_inner_right ℂ
  intro y
  rw [inner_zero_left,adjoint_inner_left]
  exact (Submodule.mem_orthogonal' _ _).mp hx _ (image_mem_tagSupport p T y)

/-- Index pairing a tag with a basis position in its projected image. -/
abbrev TagIndex (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H) :=
  Σ i : ι, Fin (finrank ℂ (tagImage p T i))

/-- Orthonormal basis vector of the indexed tag image, viewed in the ambient space. -/
def tagFrame [FiniteDimensional ℂ F] (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) (j : TagIndex p T) : H :=
  ↑(stdOrthonormalBasis ℂ (tagImage p T j.1) j.2)

theorem tagFrame_orthonormal [FiniteDimensional ℂ F] (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) : Orthonormal ℂ (tagFrame p T) :=
  (tagImage_orthogonal p T).orthonormal_sigma_orthonormal
    (fun i => (stdOrthonormalBasis ℂ (tagImage p T i)).orthonormal)

theorem tagFrame_mark [FiniteDimensional ℂ F] (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) (j : TagIndex p T) :
    p.P j.1 (tagFrame p T j) = tagFrame p T j := by
  have h := mark_fix_tagImage p T j.1 j.1 (stdOrthonormalBasis ℂ (tagImage p T j.1) j.2).property
  simpa only [tagFrame,ite_true] using h

theorem tagFrame_span [FiniteDimensional ℂ F] (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) : Submodule.span ℂ (Set.range (tagFrame p T)) = tagSupport p T := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (le_iSup (tagImage p T) j.1) (stdOrthonormalBasis ℂ (tagImage p T j.1) j.2).property
  · apply iSup_le
    intro i x hx
    let b := stdOrthonormalBasis ℂ (tagImage p T i)
    let z : tagImage p T i := ⟨x,hx⟩
    have h := congrArg (fun w : tagImage p T i => (w:H)) (b.sum_repr z)
    change (∑ k, b.repr z k • b k : tagImage p T i).val = x at h
    simp only [Submodule.coe_sum,Submodule.coe_smul] at h
    rw [← h]
    exact Submodule.sum_mem _ (fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,j⟩,rfl⟩))

theorem mark_preserves_tagSupport (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H)
    (i : ι) {x : H} (hx : x ∈ tagSupport p T) :
    p.P i x ∈ tagSupport p T := by
  have h : (⨆ j, tagImage p T j) ≤
      (tagSupport p T).comap (p.P i).toLinearMap := by
    apply iSup_le
    intro j y hy
    change p.P i y ∈ tagSupport p T
    rw [mark_fix_tagImage p T i j hy]
    split
    · exact (le_iSup (tagImage p T) j) hy
    · exact Submodule.zero_mem _
  exact h hx

theorem mark_commutes_supportProjection [FiniteDimensional ℂ F]
    (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H) (i : ι) :
    Commute (tagSupport p T).starProjection (p.P i) := by
  ext x : 1
  let E := tagSupport p T
  change E.starProjection (p.P i x) = p.P i (E.starProjection x)
  apply E.eq_starProjection_of_mem_orthogonal
  · exact mark_preserves_tagSupport p T i (E.starProjection_apply_mem x)
  · rw [← map_sub,Submodule.mem_orthogonal]
    intro y hy
    have hp : (p.P i).adjoint = p.P i := p.selfAdjoint i
    rw [← hp,adjoint_inner_right]
    exact (Submodule.mem_orthogonal E _).mp (E.sub_starProjection_mem_orthogonal x) _
      (mark_preserves_tagSupport p T i hy)

theorem gram_commutes_supportProjection [FiniteDimensional ℂ F] [CompleteSpace F]
    (p : MarkedBlocks (H := H) (ι := ι)) (T : F →L[ℂ] H) :
    Commute (tagSupport p T).starProjection (T.comp T.adjoint) := by
  ext x : 1
  let E := tagSupport p T
  change E.starProjection (T (T.adjoint x)) = T (T.adjoint (E.starProjection x))
  rw [E.starProjection_eq_self_iff.mpr (image_mem_tagSupport p T _)]
  have hz : T.adjoint (x - E.starProjection x) = 0 :=
    adjoint_vanish_off_tagSupport p T _ (E.sub_starProjection_mem_orthogonal x)
  rw [map_sub,sub_eq_zero] at hz
  rw [hz]

/-- Tagged frame vector viewed as an element of the tag support subspace. -/
def frameOnSupport [FiniteDimensional ℂ F] (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) (j : TagIndex p T) : tagSupport p T :=
  ⟨tagFrame p T j,(le_iSup (tagImage p T) j.1)
    (stdOrthonormalBasis ℂ (tagImage p T j.1) j.2).property⟩

/-- Orthonormal basis of the tag support assembled from the individual tagged bases. -/
def supportBasis [FiniteDimensional ℂ F] (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) : OrthonormalBasis (TagIndex p T) ℂ (tagSupport p T) := by
  classical
  let E := tagSupport p T
  have hON : Orthonormal ℂ (frameOnSupport p T) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    exact (orthonormal_iff_ite.mp (tagFrame_orthonormal p T)) i j
  apply OrthonormalBasis.mk hON
  apply (Submodule.map_le_map_iff_of_injective E.injective_subtype _ _).mp
  rw [Submodule.map_subtype_top,Submodule.map_span]
  have h : E.subtype '' Set.range (frameOnSupport p T) = Set.range (tagFrame p T) := by
    rw [← Set.range_comp]
    rfl
  rw [h,tagFrame_span]

theorem supportBasis_val [FiniteDimensional ℂ F] (p : MarkedBlocks (H := H) (ι := ι))
    (T : F →L[ℂ] H) (j : TagIndex p T) :
    (supportBasis p T j : H) = tagFrame p T j := by
  simp only [supportBasis,OrthonormalBasis.coe_mk,frameOnSupport]

end General

section Original

variable {d : ℕ} (a : TriadExteriorData d) (θ : ℝ) (m : ℕ)

/-- Common finite-dimensional aperture subspace for the original model. -/
abbrev ApertureSpace := commonSpace a.A a.finiteAperture a.R θ m

/-- Literal restriction of the original Fourier adjoint to the common aperture
finite-dimensional subspace. It is not a replaced model or synthetic matrix. -/
def actualFiniteAdjoint : ApertureSpace a θ m →L[ℂ] a.Mode :=
  (a.aperture θ).adjoint.comp (ApertureSpace a θ m).subtypeL

/-- Tag support of the original Fourier adjoint restricted to the common aperture subspace. -/
abbrev actualTagSupport := tagSupport a.marks (actualFiniteAdjoint a θ m)

theorem actualSupport_spanningFrame :
    Submodule.span ℂ (Set.range (tagFrame a.marks (actualFiniteAdjoint a θ m))) =
      actualTagSupport a θ m :=
  tagFrame_span a.marks _

theorem actualSupport_contains_adjoint :
    ∀ v, actualFiniteAdjoint a θ m v ∈ actualTagSupport a θ m :=
  image_mem_tagSupport a.marks _

end Original

end C182Ratio

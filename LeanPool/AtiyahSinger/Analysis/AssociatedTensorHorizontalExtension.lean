/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedChartExtensionSupport
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalJointCutoff
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorLocalHorizontalProperties
public import LeanPool.AtiyahSinger.Geometry.AtlasPresentationChartCutoff

/-!
# Returning the original horizontal Fourier output to the associated bundle

Public module ID: M0164.

The specified output plateaus return the exact full joint Fourier output to
the same associated tensor bundle. The result is the original local horizontal
lift multiplied by the supplied sphere cutoff. The proof keeps the original
output support and normalized principal coordinates, including every case
outside the principal, manifold, sphere or bundle-frame chart.

This is the output identity needed before summing a finite sphere partition.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  continuousSMul_orthogonalSphere

/-- Pointwise weights summing to one reconstruct the original smooth section. -/
theorem SmoothComplexBundleAtlas.sum_sections_of_weights
    {m : ℕ} {M Index : Type*} [TopologicalSpace M] [Fintype Index]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] (A : SmoothComplexBundleAtlas (n := m) E)
    (original : A.smoothSections) (pieces : Index → A.smoothSections)
    (weight : Index → M → ℝ) (hsum : ∀ x, ∑ j, weight j x = 1)
    (hpieces : ∀ j x, (pieces j).val x = (weight j x : ℂ) • original.val x) :
    ∑ j, pieces j = original := by
  apply Subtype.ext
  funext x
  simp only [Submodule.coe_sum, Finset.sum_apply]
  calc
    ∑ j, (pieces j).val x = ∑ j, (weight j x : ℂ) • original.val x :=
      Finset.sum_congr rfl (fun j _ ↦ hpieces j x)
    _ = (∑ j, (weight j x : ℂ)) • original.val x := (Finset.sum_smul ..).symm
    _ = original.val x := by rw [← Complex.ofReal_sum, hsum x, Complex.ofReal_one, one_smul]

variable {n r a : ℕ} {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
  [MulAction (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin r) ℝ)ᵐᵒᵖ P]
  {projection : P → B} (S : SmoothOrthogonalPrincipalAtlas r (𝓡 n) projection)
  (E : B → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin a)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E]
  [IsSmoothComplexBundle (n := n) (r := a) E]
  {F : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (A : SmoothComplexBundleAtlas (n := r) F)
  (σ : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F)

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z

variable [T2Space B]

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ


variable {a' : ℕ}
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']

local notation "Y" => EuclideanSpace ℝ (Fin r)
local notation "XY" => EuclideanSpace ℝ (Fin (n + r))
local notation "V₀" => EuclideanSpace ℂ (Fin a)
local notation "V₁" => EuclideanSpace ℂ (Fin a')

local notation "T'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z


open Classical in
private theorem associatedSphereTensorHorizontalCutoff_return_of_columns
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (c : OpenPartialHomeomorph (OrthogonalSphere r) Y)
    (C : AtlasChartCutoff A c)
    (Co : BundleChartCutoff (r := a') E' L.chart) (hCoFrame : Co.frame = L.output.frame)
    (hCo : L.chart.symm '' tsupport Co.cutoff ⊆ (S.trivialization b).baseSet)
    (hCoOne : ∀ x ∈ tsupport L.output.cutoff, Co.cutoff x = 1)
    (κ : Y → ℝ) (hκ : ContDiff ℝ ∞ κ) (hκK : HasCompactSupport κ)
    (hκsupport : tsupport κ ⊆ c.target ∩ c.symm ⁻¹' (A.chart C.frameIndex).baseSet)
    (hκone : ∀ y ∈ tsupport C.cutoff, κ y = 1) :
    letI := modelTopology V₀ E
    letI := modelTopology V₁ E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let Kout : AtlasChartCutoff A c := ⟨C.frameIndex, κ, hκ, hκK, hκsupport⟩
    let Dout := associatedSphereTensorChartCutoff S E' A σ hσ b L.chart Co hCo c Kout
    ∀ (w : AT.smoothSections) (v : 𝓢(XY, EuclideanSpace ℂ (Fin (a' * A.rank C.frameIndex)))),
      tsupport v ⊆ EuclideanSpace.finAddEquivProd.symm ''
        (tsupport L.output.cutoff ×ˢ tsupport C.cutoff) →
      (∀ (y : Y) (hy : y ∈ tsupport C.cutoff) (x : B)
          (_hx : x ∈ L.chart.source) (_hf : x ∈ L.output.frame.baseSet)
          (j : Fin (A.rank C.frameIndex)) (i : Fin a'),
          let l := (C.cutoff y : ℂ) • (LinearMap.proj j).comp
            (A.frameLinearEquiv C.frameIndex (c.symm y) (C.support_subset hy).2).toLinearMap
          v (EuclideanSpace.finAddEquivProd.symm (L.chart x, y))
              (finProdFinEquiv (i, j)) =
            (L.output.frame ⟨x, TensorProduct.lid ℂ (E' x)
              (TensorProduct.map l LinearMap.id
                ((associatedSphereTensorHorizontalFamily (a := a) S E A σ E' L hσ b χ
                  hχ hχsupport (c.symm y) w).val x))⟩).2 i) →
      ∀ z : Z, Dout.extendedFunction v z =
        ((if (associatedSphereTrivialization S b z).2 ∈ c.source then
          C.cutoff (c (associatedSphereTrivialization S b z).2) else 0 : ℝ) : ℂ) •
          (associatedSphereTensorLocalHorizontalLift (a := a) S E A σ E' L hσ b χ
            hχ hχsupport houtput w).val z := by
  classical
  let := L.output.frame_mem_atlas
  let := modelTopology V₀ E
  let := modelTopology V₁ E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace e.symm Z
  let AT' : SmoothComplexBundleAtlas (n := n + r) T' :=
    associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
  let t := associatedSphereTrivialization S b
  let CP := associatedSphereProductChart S b L.chart c
  intro _ _ Dout w v hvsupport hcolumns
  let familyValue (y : OrthogonalSphere r) (x : B) :=
    (associatedSphereTensorHorizontalFamily (a := a) S E A σ E' L hσ b χ
      hχ hχsupport y w).val x
  let H := associatedSphereTensorBaseExtension S E' σ b familyValue
  have hparts (z : Z) (hz : z ∈ CP.source) :
      z ∈ t.source ∧ (t z).1 ∈ L.chart.source ∧ (t z).2 ∈ c.source :=
    ⟨hz.1.1, hz.1.2.1, hz.1.2.2⟩
  have hcoordinate (z : Z) (hz : z ∈ CP.source) :
      CP z = e.symm (L.chart (πS z), c (t z).2) := by
    change e.symm (L.chart (t z).1, c (t z).2) = _
    have hprojection : (t z).1 = πS z := t.proj_toFun z (hparts z hz).1
    exact congrArg (fun x : B ↦ e.symm (L.chart x, c (t z).2)) hprojection
  have hnonzero (z : Z) (hz : z ∈ CP.source) (hn : v (CP z) ≠ 0) :
      πS z ∈ L.chart.symm '' tsupport L.output.cutoff ∧
        c (t z).2 ∈ tsupport C.cutoff := by
    obtain ⟨p, hp, hpoint⟩ := hvsupport (subset_tsupport v hn)
    have hp' : p = (L.chart (πS z), c (t z).2) := e.symm.injective (hpoint.trans (hcoordinate z hz))
    rw [hp'] at hp
    have hx : πS z ∈ L.chart.source := by
      have hprojection : (t z).1 = πS z := t.proj_toFun z (hparts z hz).1
      exact hprojection ▸ (hparts z hz).2.1
    exact ⟨⟨L.chart (πS z), hp.1, L.chart.left_inv hx⟩, hp.2⟩
  have hzeroExtension (z : Z) (hzero : v (CP z) = 0) : Dout.extendedFunction v z = 0 :=
    AtlasChartCutoff.extendedFunction_eq_zero_of_value_eq_zero Dout v z hzero
  intro z
  change Dout.extendedFunction v z =
    ((if (t z).2 ∈ c.source then C.cutoff (c (t z).2) else 0 : ℝ) : ℂ) • H z
  -- Outside the original base output support, both the original lift and its return vanish.
  by_cases hzbase : πS z ∈ L.chart.symm '' tsupport L.output.cutoff
  · obtain ⟨x, hxout, hxbase⟩ := hzbase
    have hxt : x ∈ L.chart.target := (L.output.support_subset hxout).1
    have hx : πS z ∈ L.chart.source := hxbase ▸ L.chart.map_target hxt
    have hxcoord : L.chart (πS z) = x := by rw [← hxbase, L.chart.right_inv hxt]
    have hxframe : πS z ∈ L.output.frame.baseSet :=
      hxbase ▸ (L.output.support_subset hxout).2
    have htbase : t.baseSet = (S.trivialization b).baseSet :=
      (exists_associatedBundleTrivialization S.toIsPrincipalBundle
        (S.trivialization b) (S.equivariant b)).choose_spec.1
    have hzt : z ∈ t.source := t.mem_source.mpr
      (htbase.symm ▸ houtput ⟨x, hxout, hxbase⟩)
    by_cases hy : (t z).2 ∈ c.source
    · by_cases hycut : c (t z).2 ∈ tsupport C.cutoff
      · -- Both plateau cutoffs equal one on the supplied base and sphere output supports.
        have hzCP : z ∈ CP.source := by
          refine ⟨⟨hzt, ?_⟩, Set.mem_univ _⟩
          exact ⟨(t.proj_toFun z hzt).symm ▸ hx, hy⟩
        have hcut : Dout.cutoff (CP z) = 1 := by
          change Co.cutoff (e (CP z)).1 * κ (e (CP z)).2 = 1
          rw [hcoordinate z hzCP, e.apply_symm_apply, hxcoord,
            hCoOne x hxout, hκone _ hycut, mul_one]
        have hzcut : CP z ∈ tsupport Dout.cutoff := by
          apply subset_tsupport
          change Dout.cutoff (CP z) ≠ 0
          rw [hcut]
          exact one_ne_zero
        have hzframe : z ∈ (AT'.chart Dout.frameIndex).baseSet := by
          have hf := (Dout.support_subset hzcut).2
          change CP.symm (CP z) ∈ (AT'.chart Dout.frameIndex).baseSet at hf
          rwa [CP.left_inv hzCP] at hf
        rw [ite_eq_left hy]
        refine (AtlasChartCutoff.extendedFunction_eq_of_cutoff_eq_one Dout v z
          ⟨hzCP, hzframe⟩ hcut).trans ?_
        let frame : T' z ≃ₗ[ℂ] (Fin (a' * A.rank C.frameIndex) → ℂ) :=
          AT'.frameLinearEquiv Dout.frameIndex z hzframe
        refine inverse_frame_eq_smul_of_coordinates frame (v (CP z)) (H z) _ ?_
        intro i j
        change v (CP z) (finProdFinEquiv (i, j)) =
          (C.cutoff (c (t z).2) : ℂ) *
            (AT'.chart Dout.frameIndex ⟨z, H z⟩).2 (finProdFinEquiv (i, j))
        have hyframe : (t z).2 ∈ (A.chart C.frameIndex).baseSet := by
          have hf := (C.support_subset hycut).2
          change c.symm (c (t z).2) ∈ (A.chart C.frameIndex).baseSet at hf
          rwa [c.left_inv hy] at hf
        let value (y : OrthogonalSphere r) (hy : y ∈ (A.chart C.frameIndex).baseSet) : ℂ :=
          (L.output.frame ⟨πS z, TensorProduct.lid ℂ (E' (πS z))
            (TensorProduct.map ((LinearMap.proj j).comp
              (A.frameLinearEquiv C.frameIndex y hy).toLinearMap) LinearMap.id
                (familyValue y (πS z)))⟩).2 i
        have hreturn := associatedSphereTensorBaseExtension_coordinate (a := a')
          S E' A σ hσ b L.output.frame L.output.frame_mem_atlas C.frameIndex
          z hzt hxframe hyframe i j familyValue
        have hreturn' : (AT'.chart Dout.frameIndex ⟨z, H z⟩).2
            (finProdFinEquiv (i, j)) = value (t z).2 hyframe := by
          have hindex : (⟨Co.frame, Co.frame_mem_atlas⟩ :
              (nativeSmoothComplexBundleAtlas (n := n) (r := a') E').Index) =
              ⟨L.output.frame, L.output.frame_mem_atlas⟩ := Subtype.ext hCoFrame
          let evaluate (q : (nativeSmoothComplexBundleAtlas (n := n) (r := a') E').Index) :=
            (AT'.chart (q, (b, C.frameIndex)) ⟨z, H z⟩).2 (finProdFinEquiv (i, j))
          exact (congrArg evaluate hindex).trans hreturn
        have hcol := hcolumns (c (t z).2) hycut (πS z) hx hxframe j i
        dsimp only at hcol
        let evaluate (q : XY) := v q (finProdFinEquiv (i, j))
        let weight : ℂ := C.cutoff (c (t z).2)
        have hyframe' : c.symm (c (t z).2) ∈ (A.chart C.frameIndex).baseSet :=
          (C.support_subset hycut).2
        have hvalue : value (c.symm (c (t z).2)) hyframe' = value (t z).2 hyframe := by
          congr 1
          exact c.left_inv hy
        refine (congrArg evaluate (hcoordinate z hzCP)).trans (hcol.trans (Eq.trans ?_
          ((congrArg (weight * ·) hvalue).trans (congrArg (weight * ·) hreturn'.symm))))
        rw [TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul]
        change ((L.output.frame.linearEquivAt ℂ (πS z) hxframe) (_ • _)) i = _
        rw [map_smul, Trivialization.linearEquivAt_apply]
        rfl
      · have hzero : Dout.extendedFunction v z = 0 := by
          by_cases hzCP : z ∈ CP.source
          · apply hzeroExtension
            by_contra hn
            exact hycut (hnonzero z hzCP hn).2
          · exact AtlasChartCutoff.extendedFunction_eq_zero_of_not_mem Dout v z
              (fun hz ↦ hzCP hz.1)
        rw [hzero, ite_eq_left hy, image_eq_zero_of_notMem_tsupport hycut]
        simp
    · have hzCP : z ∉ CP.source := fun hz ↦ hy (hparts z hz).2.2
      rw [ite_eq_right hy, Complex.ofReal_zero, zero_smul]
      exact AtlasChartCutoff.extendedFunction_eq_zero_of_not_mem Dout v z (fun hz ↦ hzCP hz.1)
  · have hHzero : H z = 0 := associatedSphereTensorLocalHorizontalLift_apply_eq_zero
      (a := a) S E A σ E' L hσ b χ hχ hχsupport houtput z hzbase w
    rw [hHzero, smul_zero]
    by_cases hzCP : z ∈ CP.source
    · apply hzeroExtension
      by_contra hn
      exact hzbase (hnonzero z hzCP hn).1
    · exact AtlasChartCutoff.extendedFunction_eq_zero_of_not_mem Dout v z (fun hz ↦ hzCP hz.1)

open Classical in
/-- Returning the full Fourier output gives the sphere-localized original horizontal lift. -/
theorem exists_associatedSphereTensorHorizontalCutoff_extension
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ L.chart.symm '' tsupport L.input.cutoff, χ x = 1)
    (c : OpenPartialHomeomorph (OrthogonalSphere r) Y)
    (hc : c ∈ atlas Y (OrthogonalSphere r)) (C : AtlasChartCutoff A c)
    (Co : BundleChartCutoff (r := a') E' L.chart) (hCoFrame : Co.frame = L.output.frame)
    (hCo : L.chart.symm '' tsupport Co.cutoff ⊆ (S.trivialization b).baseSet)
    (hCoOne : ∀ x ∈ tsupport L.output.cutoff, Co.cutoff x = 1)
    (κ : Y → ℝ) (hκ : ContDiff ℝ ∞ κ) (hκK : HasCompactSupport κ)
    (hκsupport : tsupport κ ⊆ c.target ∩ c.symm ⁻¹' (A.chart C.frameIndex).baseSet)
    (hκone : ∀ y ∈ tsupport C.cutoff, κ y = 1)
    (ρ : Y → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρK : HasCompactSupport ρ)
    (hρone : ∀ y ∈ tsupport C.cutoff, ρ y = 1) :
    letI := modelTopology V₀ E
    letI := modelTopology V₁ E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT := associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let Kout : AtlasChartCutoff A c := ⟨C.frameIndex, κ, hκ, hκK, hκsupport⟩
    let Din := associatedSphereTensorChartCutoff S E A σ hσ b L.chart L.input hinput c C
    let Dout := associatedSphereTensorChartCutoff S E' A σ hσ b L.chart Co hCo c Kout
    let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
    ∀ I : AT.smoothSections →ₗ[ℂ] 𝓢(XY, EuclideanSpace ℂ (Fin (a * A.rank C.frameIndex))),
      (∀ w z, I w z = Din.localizedFunction w z) →
      ∀ w : AT.smoothSections,
        ∃ v : 𝓢(XY, EuclideanSpace ℂ (Fin (a' * A.rank C.frameIndex))),
          (∀ z, quantize (liftedProductSymbol
            (fun x ξ ↦ tensorIdentitySymbolMap a a' (A.rank C.frameIndex) (α x ξ)) ρ)
              (I w) z = v z) ∧
          ∀ z : Z, Dout.extendedFunction v z =
            ((if (associatedSphereTrivialization S b z).2 ∈ c.source then
              C.cutoff (c (associatedSphereTrivialization S b z).2) else 0 : ℝ) : ℂ) •
              (associatedSphereTensorLocalHorizontalLift (a := a) S E A σ E' L hσ b χ
                hχ hχsupport houtput w).val z := by
  classical
  let := L.output.frame_mem_atlas
  let := modelTopology V₀ E
  let := modelTopology V₁ E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)
  let := linearModelChartedSpace e.symm Z
  intro _ _ _ _ _ I hI w
  obtain ⟨v, hv, hvsupport, hcolumns⟩ := exists_associatedSphereTensorHorizontalJointCutoff
    (a := a) S E A σ E' L hσ b hinput χ hχ hχsupport hχone c hc C ρ hρ hρK hρone I hI w
  exact ⟨v, hv, associatedSphereTensorHorizontalCutoff_return_of_columns S E A σ E' L hσ b houtput
    χ hχ hχsupport c C Co hCoFrame hCo hCoOne κ hκ hκK hκsupport hκone w v hvsupport hcolumns⟩


/-- The full localized Fourier outputs reassemble the original lift with the same partition. -/
theorem exists_associatedSphereTensorHorizontalCutoff_reconstruction
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' 1)
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ L.chart.symm '' tsupport L.input.cutoff, χ x = 1)
    (J : AtlasBundlePresentation A)
    (Co : BundleChartCutoff (r := a') E' L.chart) (hCoFrame : Co.frame = L.output.frame)
    (hCo : L.chart.symm '' tsupport Co.cutoff ⊆ (S.trivialization b).baseSet)
    (hCoOne : ∀ x ∈ tsupport L.output.cutoff, Co.cutoff x = 1)
    (κ : Fin J.size → Y → ℝ) (hκ : ∀ j, ContDiff ℝ ∞ (κ j))
    (hκK : ∀ j, HasCompactSupport (κ j))
    (hκsupport : ∀ j, tsupport (κ j) ⊆ (J.chart j).target ∩
      (J.chart j).symm ⁻¹' (A.chart (J.frameIndex j)).baseSet)
    (hκone : ∀ j y, y ∈ tsupport (J.chartCutoff j).cutoff → κ j y = 1) :
    letI := modelTopology V₀ E
    letI := modelTopology V₁ E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AT : SmoothComplexBundleAtlas (n := n + r) T :=
      associatedSphereTensorBundleAtlas (a := a) S E A σ hσ
    let AT' : SmoothComplexBundleAtlas (n := n + r) T' :=
      associatedSphereTensorBundleAtlas (a := a') S E' A σ hσ
    let Kout (j : Fin J.size) : AtlasChartCutoff A (J.chart j) :=
      ⟨J.frameIndex j, κ j, hκ j, hκK j, hκsupport j⟩
    let Din (j : Fin J.size) := associatedSphereTensorChartCutoff S E A σ hσ b
      L.chart L.input hinput (J.chart j) (J.chartCutoff j)
    let Dout (j : Fin J.size) := associatedSphereTensorChartCutoff S E' A σ hσ b
      L.chart Co hCo (J.chart j) (Kout j)
    let α := zeroExtendedSymbol Set.univ L.output.cutoff L.symbol
    ∀ (I : ∀ j : Fin J.size, AT.smoothSections →ₗ[ℂ]
        𝓢(XY, EuclideanSpace ℂ (Fin (a * A.rank (J.frameIndex j)))))
      (O : ∀ j : Fin J.size,
        𝓢(XY, EuclideanSpace ℂ (Fin (a' * A.rank (J.frameIndex j)))) →ₗ[ℂ] AT'.smoothSections),
      (∀ j w z, I j w z = (Din j).localizedFunction w z) →
      (∀ j v z, (O j v).val z = (Dout j).extendedFunction v z) →
      ∀ w : AT.smoothSections,
        ∃ v : ∀ j : Fin J.size,
            𝓢(XY, EuclideanSpace ℂ (Fin (a' * A.rank (J.frameIndex j)))),
          (∀ j z, quantize (liftedProductSymbol
            (fun x ξ ↦ tensorIdentitySymbolMap a a' (A.rank (J.frameIndex j)) (α x ξ)) (κ j))
              (I j w) z = v j z) ∧
          ∑ j, O j (v j) = associatedSphereTensorLocalHorizontalLift (a := a)
            S E A σ E' L hσ b χ hχ hχsupport houtput w := by
  classical
  let := modelTopology V₀ E
  let := modelTopology V₁ E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro AT AT' Kout Din Dout α I O hI hO w
  have houtputLocal (j : Fin J.size) :=
    exists_associatedSphereTensorHorizontalCutoff_extension
    (a := a) S E A σ E' L hσ b hinput houtput χ hχ hχsupport hχone
    (J.chart j) (J.chart_mem_atlas j) (J.chartCutoff j) Co hCoFrame hCo hCoOne
    (κ j) (hκ j) (hκK j) (hκsupport j) (hκone j)
    (κ j) (hκ j) (hκK j) (hκone j) (I j) (hI j) w
  choose v hv hreturn using houtputLocal
  let H : AT'.smoothSections := associatedSphereTensorLocalHorizontalLift (a := a)
    S E A σ E' L hσ b χ hχ hχsupport houtput w
  let weight (j : Fin J.size) (z : Z) := J.cutoff j (associatedSphereTrivialization S b z).2
  have hweights (z : Z) : ∑ j, weight j z = 1 := J.sum_cutoff _
  have hpieces (j : Fin J.size) (z : Z) : (O j (v j)).val z = (weight j z : ℂ) • H.val z := by
    have hext := hreturn j z
    rw [J.chartCutoff_pullback] at hext
    exact (hO j (v j) z).trans hext
  exact ⟨v, hv, AT'.sum_sections_of_weights H (fun j ↦ O j (v j)) weight hweights hpieces⟩

end AtiyahSinger

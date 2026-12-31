/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorBaseExtensionValue
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalLift
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorLocalizedFiber
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorLocalHorizontalProperties
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalOperator
public import LeanPool.AtiyahSinger.Analysis.AtlasPseudodifferentialPairing

/-!
# Commutation of the horizontal and vertical section maps

Public module ID: M0175.

The principal-localized horizontal section map commutes with the specified
whole equivariant sphere PDO. Distributional Fubini applies to the compact
base localization of the full sphere family. Both compositions use the same
principal atlas, tensor fibers, base plateau, and complete operators.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap Topology

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule
  associatedVectorTotalTopology tensorTopology continuousSMul_orthogonalSphere
  lieGroup_orthogonalGroup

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
  (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A)
  {F' : OrthogonalSphere r → Type*} [∀ y, AddCommGroup (F' y)]
  [∀ y, Module ℂ (F' y)] [TopologicalSpace (TotalSpace Unit F')] [IsFiniteRank F']
  (A' : SmoothComplexBundleAtlas (n := r) F')
  (σ' : EquivariantStructure (Matrix.orthogonalGroup (Fin r) ℝ) F')
  (hσ' : σ'.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A')

local notation "G" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "Z" => AssociatedBundle G P (OrthogonalSphere r)
local notation "D" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ
local notation "πS" => associatedBundleProjection (F := OrthogonalSphere r) S.toIsPrincipalBundle
local notation "T" => fun z : Z ↦ E (πS z) ⊗[ℂ] D z


local notation "D'" => AssociatedEquivariantFiber S.toIsPrincipalBundle σ'
local notation "T'" => fun z : Z ↦ E (πS z) ⊗[ℂ] D' z

variable {a' : ℕ} [T2Space B]
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']

local notation "U" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z
local notation "U'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D' z
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Xp" => Fin n → ℝ


/-- Contraction by every functional on a finite-dimensional left factor determines a tensor. -/
theorem tensor_eq_of_all_left_contractions {L R ι : Type*} [Finite ι]
    [AddCommGroup L] [Module ℂ L] [AddCommGroup R] [Module ℂ R]
    (ec : L ≃ₗ[ℂ] (ι → ℂ)) (v w : L ⊗[ℂ] R)
    (h : ∀ φ : L →ₗ[ℂ] ℂ,
      TensorProduct.lid ℂ R (TensorProduct.map φ LinearMap.id v) =
      TensorProduct.lid ℂ R (TensorProduct.map φ LinearMap.id w)) : v = w := by
  classical
  let := Fintype.ofFinite ι
  let et := (TensorProduct.congr ec (LinearEquiv.refl ℂ R)).trans
    ((TensorProduct.comm ℂ (ι → ℂ) R).trans
      (TensorProduct.piScalarRight ℂ ℂ R ι))
  have hcoord (v : L ⊗[ℂ] R) (i : ι) : et v i =
      TensorProduct.lid ℂ R
        (TensorProduct.map ((LinearMap.proj i).comp ec.toLinearMap) LinearMap.id v) := by
    induction v using TensorProduct.inductionOn with
    | tmul u v => simp [et]
    | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]
  apply et.injective
  funext i
  rw [hcoord, hcoord]
  exact h ((LinearMap.proj i).comp ec.toLinearMap)

private theorem tensor_dualPair_comm {Left Right : Type*}
    [AddCommGroup Left] [Module ℂ Left] [AddCommGroup Right] [Module ℂ Right]
    (φ : Left →ₗ[ℂ] ℂ) (l : Right →ₗ[ℂ] ℂ) (w : Right ⊗[ℂ] Left) :
    l (TensorProduct.lid ℂ Right
      (TensorProduct.map φ LinearMap.id (TensorProduct.comm ℂ Right Left w))) =
      φ (TensorProduct.lid ℂ Left (TensorProduct.map l LinearMap.id w)) := by
  refine TensorProduct.inductionOn w ?_ ?_
  · intro v u
    simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.lid_tmul, map_smul]
    exact mul_comm _ _
  · intro v u hv hu
    simpa only [map_add] using congrArg₂ (· + ·) hv hu

omit [IsSmoothComplexBundle (n := n) (r := a) E] in
private theorem exists_pseudodifferentialPiece_schwartz_output_functional {m : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' m)
    (x : B) (φ : E' x →ₗ[ℂ] ℂ) :
    let ex := EuclideanSpace.equiv (Fin n) ℝ
    ∃ functional : 𝓢(Xp, EuclideanSpace ℂ (Fin a)) →L[ℂ] ℂ,
      ∀ s : smoothSections (n := n) (r := a) E,
        φ ((L.toLinearMap s).val x) = functional
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ex.symm
            (L.input.localize L.chart_mem_atlas s)) := by
  classical
  intro ex
  let := L.output.frame_mem_atlas
  let : FiniteDimensional ℂ (E' x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a')) E' x
  let φc : E' x →L[ℂ] ℂ := { φ with cont := φ.continuous_of_finiteDimensional }
  let ev : 𝓢(X, EuclideanSpace ℂ (Fin a')) →L[ℂ] EuclideanSpace ℂ (Fin a') :=
    (BoundedContinuousFunction.evalCLM ℂ (L.chart x)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ X (EuclideanSpace ℂ (Fin a')))
  let T₀ : 𝓢(X, EuclideanSpace ℂ (Fin a)) →L[ℂ] ℂ :=
    if x ∈ L.chart.source then
      (L.output.cutoff (L.chart x) : ℂ) •
        (φc.comp ((L.output.frame.symmL ℂ x).comp (ev.comp L.operator)))
    else 0
  let T₁ : 𝓢(Xp, EuclideanSpace ℂ (Fin a)) →L[ℂ] ℂ :=
    T₀.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ex)
  refine ⟨T₁, ?_⟩
  intro s
  have heq : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ex
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ex.symm
        (L.input.localize L.chart_mem_atlas s)) =
          L.input.localize L.chart_mem_atlas s := by
    apply SchwartzMap.ext
    intro z
    change L.input.localize L.chart_mem_atlas s (ex.symm (ex z)) = _
    rw [ex.symm_apply_apply]
  change φ (L.output.extendedFunction (L.operator
    (L.input.localize L.chart_mem_atlas s)) x) = _
  simp only [T₁, ContinuousLinearMap.comp_apply, heq]
  by_cases hx : x ∈ L.chart.source
  · simp only [BundleChartCutoff.extendedFunction, ite_eq_left hx, T₀,
      smul_apply, map_smul]
    rfl
  · simp only [BundleChartCutoff.extendedFunction, ite_eq_right hx, T₀,
      zero_apply, map_zero]

private theorem associatedSphereTensorLocalHorizontalLift_restrict_value {m : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' m)
    (b : B) (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (p : P) (hp : projection p ∈ (S.trivialization b).baseSet)
    (hg : (S.trivialization b p).2 = 1) :
    let := modelTopology (EuclideanSpace ℂ (Fin a)) E
    let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    let : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    let : TopologicalSpace (TotalSpace Unit U) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    let := associatedSphereChartedSpace S
    let := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    ∀ (w : (associatedSphereTensorBundleAtlas (a := a) S E A σ hσ).smoothSections)
      (y : OrthogonalSphere r),
      let H := associatedSphereTensorLocalHorizontalLift (a := a) S E A σ E' L hσ
        b χ hχ hχsupport houtput
      let K := associatedSphereTensorFiberRestriction (a := a') S E' A σ hσ
      (K p (H w)).val y = TensorProduct.comm ℂ (F y) (E' (projection p))
        ((associatedSphereTensorHorizontalFamily (a := a) S E A σ E' L hσ
          b χ hχ hχsupport y w).val (projection p)) := by
  intro _ _ _ _ _ _ w y H K
  let e := associatedSphereTensorFiberEquiv S E' σ p y
  let z := associatedBundleMk G P (OrthogonalSphere r) p y
  let values (y : OrthogonalSphere r) (x : B) :=
    (associatedSphereTensorHorizontalFamily (a := a) S E A σ E' L hσ
      b χ hχ hχsupport y w).val x
  have hK : e ((K p (H w)).val y) = (H w).val z :=
    associatedSphereTensorFiberRestriction_apply S E' A σ hσ p (H w) y
  have hH : (H w).val z = associatedSphereTensorBaseExtension S E' σ b values z :=
    associatedSphereTensorLocalHorizontalLift_apply S E A σ E' L hσ b χ
      hχ hχsupport houtput w z
  exact e.injective (hK.trans (hH.trans
    (associatedSphereTensorBaseExtension_apply_mk S E' σ b p y hp hg values)))

private theorem associatedSphereTensorLocalHorizontalLift_dual_output {m : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' m)
    (b : B) (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (p : P) (hp : projection p ∈ (S.trivialization b).baseSet)
    (hg : (S.trivialization b p).2 = 1) :
    let := modelTopology (EuclideanSpace ℂ (Fin a)) E
    let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    let : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    let : TopologicalSpace (TotalSpace Unit U) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    let := associatedSphereChartedSpace S
    let := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    ∀ (w : (associatedSphereTensorBundleAtlas (a := a) S E A σ hσ).smoothSections)
      (y : OrthogonalSphere r),
      let H := associatedSphereTensorLocalHorizontalLift (a := a) S E A σ E' L hσ
        b χ hχ hχsupport houtput
      let K := associatedSphereTensorFiberRestriction (a := a') S E' A σ hσ
      ∀ (φ : E' (projection p) →ₗ[ℂ] ℂ) (l : F y →ₗ[ℂ] ℂ)
        (functional : 𝓢(Xp, EuclideanSpace ℂ (Fin a)) →L[ℂ] ℂ),
        (∀ s : smoothSections (n := n) (r := a) E,
          φ ((L.toLinearMap s).val (projection p)) = functional
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (EuclideanSpace.equiv (Fin n) ℝ).symm
              (L.input.localize L.chart_mem_atlas s))) →
        let RB := associatedSphereTensorCutoffBaseRestriction (a := a)
          S E A σ hσ b χ hχ hχsupport y w
        let sb : smoothSections (n := n) (r := a) E :=
          ⟨fun x ↦ TensorProduct.lid ℂ (E x)
            (TensorProduct.map l LinearMap.id (RB.val x)), RB.property l⟩
        l (TensorProduct.lid ℂ (F y)
          (TensorProduct.map φ LinearMap.id ((K p (H w)).val y))) =
          functional (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
            (EuclideanSpace.equiv (Fin n) ℝ).symm (L.input.localize L.chart_mem_atlas sb)) := by
  intro _ _ _ _ _ _ w y H K φ l functional hT RB sb
  have hK := associatedSphereTensorLocalHorizontalLift_restrict_value
    S E A σ hσ E' L b χ hχ hχsupport houtput p hp hg w y
  let x := projection p
  refine (congrArg (fun v ↦ l (TensorProduct.lid ℂ (F y)
    (TensorProduct.map φ LinearMap.id v))) hK).trans ?_
  refine (tensor_dualPair_comm φ l _).trans ?_
  let frame := A.frameLinearEquiv (A.covers y).choose y (A.covers y).choose_spec
  let : FiniteDimensional ℂ (F y) := .of_injective frame.toLinearMap frame.injective
  have hc := congrFun (tensorSectionOperator_contract (F y)
    (smoothSections E) (smoothSections E') L.toLinearMap RB l) x
  exact (congrArg φ hc).trans (hT sb)

private theorem associatedSphereTensorVertical_horizontalLift_eq_zero {m d : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' m)
    (Q : AtlasPseudodifferentialOperator A A' d)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (b : B) (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet) :
    let := modelTopology (EuclideanSpace ℂ (Fin a)) E
    let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    let : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    let : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
    let : TopologicalSpace (TotalSpace Unit U) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    let : TopologicalSpace (TotalSpace Unit U') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
    let := associatedSphereChartedSpace S
    let := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let H := associatedSphereTensorLocalHorizontalLift (a := a) S E A σ E' L hσ b χ
      hχ hχsupport houtput
    let V := associatedSphereTensorVerticalOperator (a := a') S E' A σ hσ A' σ' hσ' Q hQ
    ∀ (w : (associatedSphereTensorBundleAtlas (a := a) S E A σ hσ).smoothSections)
      (z : Z), πS z ∉ L.chart.symm '' tsupport L.output.cutoff → (V (H w)).val z = 0 := by
  intro _ _ _ _ _ _ _ _ H V w z hout
  let (x : B) : FiniteDimensional ℂ (E' x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a')) E' x
  let K := associatedSphereTensorFiberRestriction (a := a') S E' A σ hσ
  obtain ⟨⟨p, y⟩, rfl⟩ := Quotient.exists_rep z
  have hzero : K p (H w) = 0 := by
    apply Subtype.ext
    funext y'
    let e := associatedSphereTensorFiberEquiv S E' σ p y'
    have hrestriction := associatedSphereTensorFiberRestriction_apply (a := a')
      S E' A σ hσ p (H w) y'
    have hvalue := associatedSphereTensorLocalHorizontalLift_apply_eq_zero (a := a)
      S E A σ E' L hσ b χ hχ hχsupport houtput
        (associatedBundleMk G P (OrthogonalSphere r) p y') hout w
    exact e.injective (hrestriction.trans (hvalue.trans (map_zero e).symm))
  let M := tensorSectionOperator (E' (projection p)) A.smoothSections A'.smoothSections
    Q.toLinearMap
  let e := associatedSphereTensorFiberEquiv S E' σ' p y
  have hvalue := associatedSphereTensorVerticalOperator_apply (a := a')
    S E' A σ hσ A' σ' hσ' Q hQ (H w) p y
  have hmap : M (K p (H w)) = 0 := (congrArg M hzero).trans (map_zero M)
  have hfiber : e ((M (K p (H w))).val y) = 0 :=
    (congrArg (fun u : _ ↦ e (u.val y)) hmap).trans (map_zero e)
  exact hvalue.trans hfiber

omit [IsManifold (𝓡 n) ∞ B] [T2Space B] in
private theorem exists_normalized_principalRepresentative (b : B) (z : Z)
    (hx : πS z ∈ (S.trivialization b).baseSet) :
    ∃ p : P, ∃ y : OrthogonalSphere r,
      projection p ∈ (S.trivialization b).baseSet ∧ (S.trivialization b p).2 = 1 ∧
        associatedBundleMk G P (OrthogonalSphere r) p y = z := by
  let t := associatedSphereTrivialization S b
  have hbase : t.baseSet = (S.trivialization b).baseSet :=
    (exists_associatedBundleTrivialization S.toIsPrincipalBundle
      (S.trivialization b) (S.equivariant b)).choose_spec.1
  have hz : z ∈ t.source := t.mem_source.mpr (hbase.symm ▸ hx)
  have hfst : (t z).1 = πS z := t.proj_toFun z hz
  let p := (S.trivialization b).toOpenPartialHomeomorph.symm (πS z, 1)
  have hp : projection p = πS z := (S.trivialization b).proj_symm_apply' hx
  have hg : (S.trivialization b p).2 = 1 :=
    congrArg Prod.snd ((S.trivialization b).apply_symm_apply' hx)
  have hrep : associatedBundleMk G P (OrthogonalSphere r) p (t z).2 = z := by
    have h := (exists_associatedBundleTrivialization S.toIsPrincipalBundle
      (S.trivialization b) (S.equivariant b)).choose_spec.2.2 (πS z) (t z).2 hx
    have hpair : (πS z, (t z).2) = t z := Prod.ext hfst.symm rfl
    rw [hpair] at h
    exact h.symm.trans (t.left_inv hz)
  exact ⟨p, (t z).2, hp.symm ▸ hx, hg, hrep⟩

/-- A fixed original local horizontal piece commutes with the whole vertical sphere PDO. -/
theorem associatedSphereTensorLocalHorizontalLift_vertical_commute {m d : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' m)
    (Q : AtlasPseudodifferentialOperator A A' d)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ')
    (b : B) (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ L.chart.symm '' tsupport L.input.cutoff, χ x = 1)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet) :
    let := modelTopology (EuclideanSpace ℂ (Fin a)) E
    let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    let : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    let : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
    let : TopologicalSpace (TotalSpace Unit U) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    let : TopologicalSpace (TotalSpace Unit U') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
    let := associatedSphereChartedSpace S
    let := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    (associatedSphereTensorVerticalOperator (a := a') S E' A σ hσ A' σ' hσ' Q hQ).comp
      (associatedSphereTensorLocalHorizontalLift (a := a) S E A σ E' L hσ b χ
        hχ hχsupport houtput) =
    (associatedSphereTensorLocalHorizontalLift (a := a) S E A' σ' E' L hσ' b χ
      hχ hχsupport houtput).comp
        (associatedSphereTensorVerticalOperator (a := a) S E A σ hσ A' σ' hσ' Q hQ) := by
  classical
  let := L.output.frame_mem_atlas
  intro _ _ _ _ _ _ _ _
  let (x : B) : FiniteDimensional ℂ (E x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a)) E x
  let (x : B) : FiniteDimensional ℂ (E' x) :=
    VectorBundle.finiteDimensional ℂ (EuclideanSpace ℂ (Fin a')) E' x
  let (y : OrthogonalSphere r) : FiniteDimensional ℂ (F y) :=
    .of_injective (A.frameLinearEquiv (A.covers y).choose y (A.covers y).choose_spec).toLinearMap
      (A.frameLinearEquiv (A.covers y).choose y (A.covers y).choose_spec).injective
  let (y : OrthogonalSphere r) : FiniteDimensional ℂ (F' y) :=
    .of_injective (A'.frameLinearEquiv (A'.covers y).choose y (A'.covers y).choose_spec).toLinearMap
      (A'.frameLinearEquiv (A'.covers y).choose y (A'.covers y).choose_spec).injective
  let H := associatedSphereTensorLocalHorizontalLift (a := a) S E A σ E' L hσ b χ
    hχ hχsupport houtput
  let H' := associatedSphereTensorLocalHorizontalLift (a := a) S E A' σ' E' L hσ' b χ
    hχ hχsupport houtput
  let V := associatedSphereTensorVerticalOperator (a := a) S E A σ hσ A' σ' hσ' Q hQ
  let V' := associatedSphereTensorVerticalOperator (a := a') S E' A σ hσ A' σ' hσ' Q hQ
  let R := associatedSphereTensorFiberRestriction (a := a) S E A σ hσ
  let R' := associatedSphereTensorFiberRestriction (a := a) S E A' σ' hσ'
  let K := associatedSphereTensorFiberRestriction (a := a') S E' A σ hσ
  let K' := associatedSphereTensorFiberRestriction (a := a') S E' A' σ' hσ'
  apply LinearMap.ext
  intro w
  change V' (H w) = H' (V w)
  -- The full vertical action restricts to the same tensorized sphere operator.
  have hR (p : P) : R' p (V w) =
      tensorSectionOperator (E (projection p)) A.smoothSections A'.smoothSections
        Q.toLinearMap (R p w) :=
    associatedSphereTensorVerticalOperator_restrict (a := a) S E A σ hσ A' σ' hσ' Q hQ w p
  have sourceFamily := exists_associatedSphereTensorLocalizedFiberFamily (a := a)
    S E A σ hσ b L.input L.chart_mem_atlas hinput χ hχ hχsupport hχone w
  let u := sourceFamily.choose
  have huvalue := sourceFamily.choose_spec.1
  have husmooth := sourceFamily.choose_spec.2.1
  have husupport := sourceFamily.choose_spec.2.2.1
  have hulocal := sourceFamily.choose_spec.2.2.2
  have targetFamily := exists_associatedSphereTensorLocalizedFiberFamily (a := a)
    S E A' σ' hσ' b L.input L.chart_mem_atlas hinput χ hχ hχsupport hχone (V w)
  let u' := targetFamily.choose
  have huvalue' := targetFamily.choose_spec.1
  have hulocal' := targetFamily.choose_spec.2.2.2
  have huQ (z : Xp) (i : Fin a) : u' z i = Q.toLinearMap (u z i) := by
    let x := L.chart.symm ((EuclideanSpace.equiv (Fin n) ℝ).symm z)
    let sourceCoordinate := associatedSphereTensorLocalFiberCoordinates S E A b L.input.frame
      L.input.frame_mem_atlas i (fun p ↦ R p w) x
    let targetCoordinate := associatedSphereTensorLocalFiberCoordinates S E A' b L.input.frame
      L.input.frame_mem_atlas i (fun p ↦ R' p (V w)) x
    suffices hcoordinates : targetCoordinate = Q.toLinearMap sourceCoordinate by
      let c : ℂ := L.input.cutoff ((EuclideanSpace.equiv (Fin n) ℝ).symm z)
      exact (huvalue' z i).trans ((congrArg (fun s : A'.smoothSections ↦ c • s) hcoordinates).trans
        ((Q.toLinearMap.map_smul c sourceCoordinate).symm.trans
          (congrArg Q.toLinearMap (huvalue z i).symm)))
    change associatedSphereTensorLocalFiberCoordinates S E A' b L.input.frame
      L.input.frame_mem_atlas i (fun p ↦ R' p (V w)) x =
        Q.toLinearMap (associatedSphereTensorLocalFiberCoordinates S E A b L.input.frame
          L.input.frame_mem_atlas i (fun p ↦ R p w) x)
    by_cases hx : x ∈ (S.trivialization b).baseSet ∩ L.input.frame.baseSet
    · let := L.input.frame_mem_atlas
      let p := (S.trivialization b).toOpenPartialHomeomorph.symm (x, 1)
      let φ : E (projection p) →ₗ[ℂ] ℂ := (LinearMap.proj i).comp
        ((EuclideanSpace.equiv (Fin a) ℂ).toLinearMap.comp
          ((L.input.frame.linearEquivAt ℂ x hx.2).toLinearMap.comp
            (LinearEquiv.cast (R := ℂ) (M := E)
              ((S.trivialization b).proj_symm_apply' hx.1)).toLinearMap))
      apply Subtype.ext
      have hc := tensorSectionOperator_contract (E (projection p)) A.smoothSections
        A'.smoothSections Q.toLinearMap (R p w) φ
      simp only [associatedSphereTensorLocalFiberCoordinates, dite_eq_left hx]
      change (fun y ↦ TensorProduct.lid ℂ (F' y)
        (TensorProduct.map φ LinearMap.id ((R' p (V w)).val y))) = _
      rw [hR]
      exact hc
    · simp only [associatedSphereTensorLocalFiberCoordinates, dite_eq_right hx, map_zero]
  have hnormalized (p : P) (hp : projection p ∈ (S.trivialization b).baseSet)
      (hg : (S.trivialization b p).2 = 1) :
      K' p (V' (H w)) = K' p (H' (V w)) := by
    let x := projection p
    -- A dual of the output coefficient turns the horizontal PDO into one Schwartz functional.
    have hdual (φ : E' x →ₗ[ℂ] ℂ) :
        (fun y ↦ TensorProduct.lid ℂ (F' y)
          (TensorProduct.map φ LinearMap.id ((K' p (V' (H w))).val y))) =
        fun y ↦ TensorProduct.lid ℂ (F' y)
          (TensorProduct.map φ LinearMap.id ((K' p (H' (V w))).val y)) := by
      let ex := EuclideanSpace.equiv (Fin n) ℝ
      let functional := exists_pseudodifferentialPiece_schwartz_output_functional E E' L x φ
      let T₁ := functional.choose
      have hT := functional.choose_spec
      let s : A.smoothSections :=
        ⟨fun y ↦ TensorProduct.lid ℂ (F y)
          (TensorProduct.map φ LinearMap.id ((K p (H w)).val y)), (K p (H w)).property φ⟩
      let t : A'.smoothSections :=
        ⟨fun y ↦ TensorProduct.lid ℂ (F' y)
          (TensorProduct.map φ LinearMap.id ((K' p (H' (V w))).val y)),
            (K' p (H' (V w))).property φ⟩
      have hs : ∀ (y : OrthogonalSphere r) (l : F y →ₗ[ℂ] ℂ),
          ∃ f : 𝓢(Xp, EuclideanSpace ℂ (Fin a)),
            (∀ z i, f z i = l ((u z i).val y)) ∧ l (s.val y) = T₁ f := by
        intro y l
        let RB := associatedSphereTensorCutoffBaseRestriction (a := a)
          S E A σ hσ b χ hχ hχsupport y w
        let sb : smoothSections (n := n) (r := a) E :=
          ⟨fun x ↦ TensorProduct.lid ℂ (E x)
            (TensorProduct.map l LinearMap.id (RB.val x)), RB.property l⟩
        let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ex.symm
          (L.input.localize L.chart_mem_atlas sb)
        refine ⟨f, ?_, ?_⟩
        · intro z i
          have hv := hulocal y l z i
          exact hv
        · exact associatedSphereTensorLocalHorizontalLift_dual_output
            S E A σ hσ E' L b χ hχ hχsupport houtput p hp hg w y φ l T₁ hT
      have ht : ∀ (y : OrthogonalSphere r) (l : F' y →ₗ[ℂ] ℂ),
          ∃ f : 𝓢(Xp, EuclideanSpace ℂ (Fin a)),
            (∀ z i, f z i = l ((Q.toLinearMap (u z i)).val y)) ∧ l (t.val y) = T₁ f := by
        intro y l
        let RB := associatedSphereTensorCutoffBaseRestriction (a := a)
          S E A' σ' hσ' b χ hχ hχsupport y (V w)
        let sb : smoothSections (n := n) (r := a) E :=
          ⟨fun x ↦ TensorProduct.lid ℂ (E x)
            (TensorProduct.map l LinearMap.id (RB.val x)), RB.property l⟩
        let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ex.symm
          (L.input.localize L.chart_mem_atlas sb)
        refine ⟨f, ?_, ?_⟩
        · intro z i
          exact (hulocal' y l z i).trans
            (congrArg (fun v : A'.smoothSections ↦ l (v.val y)) (huQ z i))
        · exact associatedSphereTensorLocalHorizontalLift_dual_output
            S E A' σ' hσ' E' L b χ hχ hχsupport houtput p hp hg (V w) y φ l T₁ hT
      -- Distributional Fubini retains the whole sphere operator and its full remainder.
      have hQt := Q.apply_schwartz_parameter_pairing A A' T₁ u husmooth
        ((EuclideanSpace.equiv (Fin n) ℝ) '' tsupport L.input.cutoff)
        (L.input.compact_support.image (EuclideanSpace.equiv (Fin n) ℝ).continuous)
        husupport s t hs ht
      have hKV : K' p (V' (H w)) =
          tensorSectionOperator (E' x) A.smoothSections A'.smoothSections
            Q.toLinearMap (K p (H w)) :=
        associatedSphereTensorVerticalOperator_restrict (a := a')
          S E' A σ hσ A' σ' hσ' Q hQ (H w) p
      let contract (v : dualTensorSections (E' x) A'.smoothSections) (y : OrthogonalSphere r) :=
        TensorProduct.lid ℂ (F' y) (TensorProduct.map φ LinearMap.id (v.val y))
      exact (congrArg contract hKV).trans
        ((tensorSectionOperator_contract (E' x) A.smoothSections A'.smoothSections
          Q.toLinearMap (K p (H w)) φ).trans (congrArg Subtype.val hQt))
    -- The original finite base frame separates the two actual tensor-valued sections.
    let e := (trivializationAt (EuclideanSpace ℂ (Fin a')) E' x).linearEquivAt ℂ x
      (mem_baseSet_trivializationAt (EuclideanSpace ℂ (Fin a')) E' x)
    let ec : E' x ≃ₗ[ℂ] (Fin a' → ℂ) :=
      e.trans (EuclideanSpace.equiv (Fin a') ℂ).toLinearEquiv
    apply Subtype.ext
    funext y
    exact tensor_eq_of_all_left_contractions ec _ _ fun φ ↦ congrFun (hdual φ) y
  -- Every point over the principal chart has a normalized representative in that same chart.
  apply Subtype.ext
  funext z
  by_cases hx : πS z ∈ (S.trivialization b).baseSet
  · obtain ⟨p, y, hp, hg, hrep⟩ := exists_normalized_principalRepresentative S b z hx
    have heq := congrArg (fun R ↦ R.val y)
      (hnormalized p hp hg)
    have hval := congrArg (associatedSphereTensorFiberEquiv S E' σ' p y) heq
    have hleft := associatedSphereTensorFiberRestriction_apply (a := a')
      S E' A' σ' hσ' p (V' (H w)) y
    have hright := associatedSphereTensorFiberRestriction_apply (a := a')
      S E' A' σ' hσ' p (H' (V w)) y
    exact hrep ▸ (hleft.symm.trans (hval.trans hright))
  · -- Outside the base output support the entire restricted family vanishes before Q acts.
    have hout : πS z ∉ L.chart.symm '' tsupport L.output.cutoff :=
      fun h ↦ hx (houtput h)
    have hright : (H' (V w)).val z = 0 :=
      associatedSphereTensorLocalHorizontalLift_apply_eq_zero (a := a)
        S E A' σ' E' L hσ' b χ hχ hχsupport houtput z hout (V w)
    exact (associatedSphereTensorVertical_horizontalLift_eq_zero
      S E A σ hσ A' σ' hσ' E' L Q hQ b χ hχ hχsupport houtput w z hout).trans hright.symm

variable [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {μ : Measure B} [IsSmoothPositiveMeasure (n := n) μ]

/-- The global horizontal map from one fixed principal localization commutes with the same Q. -/
theorem PrincipalPseudodifferentialLocalization.horizontalLift_vertical_commute {m d : ℝ}
    (C : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (Q : AtlasPseudodifferentialOperator A A' d)
    (hQ : Q.IsEquivariant 𝓘(ℝ, OrthogonalGroupModel r) σ σ' hσ hσ') :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
    letI : TopologicalSpace (TotalSpace Unit U) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI : TopologicalSpace (TotalSpace Unit U') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    (associatedSphereTensorVerticalOperator (a := a') S E' A σ hσ A' σ' hσ' Q hQ).comp
      (C.horizontalLift S E A σ E' hσ) =
    (C.horizontalLift S E A' σ' E' hσ').comp
      (associatedSphereTensorVerticalOperator (a := a) S E A σ hσ A' σ' hσ' Q hQ) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D')
  let : TopologicalSpace (TotalSpace Unit U) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let : TopologicalSpace (TotalSpace Unit U') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D')
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  -- The same finite family and the same base-only plateaus occur in both compositions.
  apply LinearMap.ext
  intro w
  simp only [LinearMap.comp_apply, PrincipalPseudodifferentialLocalization.horizontalLift,
    LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hinput : (C.piece j).chart.symm '' tsupport (C.piece j).input.cutoff ⊆
      (S.trivialization (C.center j)).baseSet := by
    rintro x ⟨y, hy, rfl⟩
    exact C.piece_support j ⟨y, Or.inr hy, rfl⟩
  have houtput : (C.piece j).chart.symm '' tsupport (C.piece j).output.cutoff ⊆
      (S.trivialization (C.center j)).baseSet := by
    rintro x ⟨y, hy, rfl⟩
    exact C.piece_support j ⟨y, Or.inl hy, rfl⟩
  exact DFunLike.congr_fun
    (associatedSphereTensorLocalHorizontalLift_vertical_commute (a := a)
      S E A σ hσ A' σ' hσ' E' (C.piece j) Q hQ (C.center j)
      (C.inputCutoff j) (C.smooth_inputCutoff j) (C.inputCutoff_support j)
      (C.inputCutoff_eq_one j) hinput houtput) w

end AtiyahSinger

/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedCoefficientPseudodifferential
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorHorizontalVerticalCommutation
public import LeanPool.AtiyahSinger.Analysis.AssociatedTensorVerticalKernelRealization
public import LeanPool.AtiyahSinger.Analysis.AtlasTensorCoefficientPiece
public import LeanPool.AtiyahSinger.Analysis.NativeAtlasPseudodifferential

/-!
# Horizontal intertwining with finite associated coefficients

Public module ID: M0168.

A supplied finite representation family and fiber evaluation map intertwine the
horizontal lift with the associated coefficient PDO. The proof compares
normalized principal coordinates, contracts finite coefficient frames, and
sums the same localized pieces. It retains the spatial cutoffs and complete
operator action.

Source: the kernel-coefficient application in SG III.13.6. The intertwining
theorem applies to any supplied family satisfying its evaluation equation.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff Matrix.Norms.L2Operator TensorProduct SchwartzMap

attribute [local instance] associatedEquivariantFiberAddCommGroup
  associatedEquivariantFiberModule associatedEquivariantTotalTopology
  associatedVectorFiberAddCommGroup associatedVectorFiberModule
  associatedVectorTotalTopology tensorTopology continuousSMul_orthogonalSphere

private theorem atlasFrame_extendedFunction {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] {A : SmoothComplexBundleAtlas (n := n) E}
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (L : AtlasChartCutoff A c)
    (v : 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (A.rank L.frameIndex))))
    (x : M) (hx : x ∈ c.source ∩ (A.chart L.frameIndex).baseSet) :
    A.frameLinearEquiv L.frameIndex x hx.2 (L.extendedFunction v x) =
      (L.cutoff (c x) : ℂ) •
        (EuclideanSpace.equiv (Fin (A.rank L.frameIndex)) ℂ) (v (c x)) := by
  rw [AtlasChartCutoff.extendedFunction, dite_eq_left hx, map_smul, LinearEquiv.apply_symm_apply]

private theorem bundleLocalizedFunction_in_target {n r : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {E : M → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (L : BundleChartCutoff (r := r) E c)
    (u : smoothSections (n := n) (r := r) E) (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ c.target) :
    L.localizedFunction u z = (L.cutoff z : ℂ) • sectionInChart E c L.frame u.val z := by
  classical
  exact ite_eq_left hz

private theorem tensor_eq_of_contracted_frame_coordinates {L R : Type*} {a b : ℕ}
    [AddCommGroup L] [Module ℂ L] [AddCommGroup R] [Module ℂ R]
    (e : R → EuclideanSpace ℂ (Fin a)) (he : Function.Injective e)
    (f : L ≃ₗ[ℂ] (Fin b → ℂ)) (u v : L ⊗[ℂ] R)
    (h : ∀ (l : L →ₗ[ℂ] ℂ) i,
      e (TensorProduct.lid ℂ R (TensorProduct.map l LinearMap.id u)) i =
        e (TensorProduct.lid ℂ R (TensorProduct.map l LinearMap.id v)) i) : u = v := by
  apply tensor_eq_of_all_left_contractions f
  intro l
  apply he
  exact PiLp.ext (h l)

private def schwartzCoordinate {n k : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin k)) →ₗ[ℂ] ℂ where
  toFun w := w x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem schwartz_operator_contract {n a b coefficientRank : ℕ}
    (operator : 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin a)) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin b)))
    (amplified : 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (a * coefficientRank))) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (b * coefficientRank))))
    (Δ : Fin coefficientRank →
      𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (a * coefficientRank))) →L[ℂ]
        𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin a)))
    (hΔ : ∀ k w x i, Δ k w x i = w x (finProdFinEquiv (i, k)))
    (hRΔ : ∀ k w x i, amplified w x (finProdFinEquiv (i, k)) = operator (Δ k w) x i)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin (a * coefficientRank))))
    (ℓ : (Fin coefficientRank → ℂ) →ₗ[ℂ] ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin a)))
    (hf : ∀ x i, f x i = ℓ (fun k ↦ g x (finProdFinEquiv (i, k))))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin b) :
    operator f x i = ℓ (fun k ↦ amplified g x (finProdFinEquiv (i, k))) := by
  have hform (ℓ : (Fin coefficientRank → ℂ) →ₗ[ℂ] ℂ)
      (v : Fin coefficientRank → ℂ) :
      ℓ v = ∑ k, ℓ (Pi.single k 1) * v k := by
    have hv : v = ∑ k, v k • Pi.single k 1 := by
      funext j
      simp [Pi.single_apply]
    calc
      ℓ v = ℓ (∑ k, v k • Pi.single k 1) := congrArg ℓ hv
      _ = ∑ k, ℓ (Pi.single k 1) * v k := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have hsum : f = ∑ k, ℓ (Pi.single k 1) • Δ k g := by
    apply SchwartzMap.ext
    intro z
    apply PiLp.ext
    intro j
    let evaluate := schwartzCoordinate z j
    let u (k : Fin coefficientRank) := ℓ (Pi.single k 1) • Δ k g
    change evaluate f = evaluate (∑ k, u k)
    refine (hf z j).trans ((hform ℓ _).trans ?_)
    refine (Finset.sum_congr rfl (fun k _ ↦ ?_)).trans (map_sum evaluate u Finset.univ).symm
    exact (congrArg (ℓ (Pi.single k 1) * ·) (hΔ k g z j).symm).trans
      (evaluate.map_smul (ℓ (Pi.single k 1)) (Δ k g)).symm
  calc
    operator f x i = ∑ k, ℓ (Pi.single k 1) * operator (Δ k g) x i := by
      let evaluate := (schwartzCoordinate x i).comp operator.toLinearMap
      let u (k : Fin coefficientRank) := ℓ (Pi.single k 1) • Δ k g
      change evaluate f = _
      refine (congrArg evaluate hsum).trans ((map_sum evaluate u Finset.univ).trans ?_)
      exact Finset.sum_congr rfl (fun k _ ↦ evaluate.map_smul (ℓ (Pi.single k 1)) (Δ k g))
    _ = ∑ k, ℓ (Pi.single k 1) * amplified g x (finProdFinEquiv (i, k)) :=
      Finset.sum_congr rfl (fun k _ ↦ congrArg (ℓ (Pi.single k 1) * ·) (hRΔ k g x i).symm)
    _ = ℓ (fun k ↦ amplified g x (finProdFinEquiv (i, k))) := (hform ℓ _).symm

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


variable (ρ : FiniteContinuousRepresentation (Matrix.orthogonalGroup (Fin r) ℝ))

local notation "V" => Fin ρ.dimension → ℂ
local notation "C" => AssociatedVectorFiber S.toIsPrincipalBundle ρ.representation

omit [IsManifold (𝓡 n) ∞ B] in
private theorem tensorEvaluation_principal_coordinates
    (s : V →ₗ[ℂ] A.smoothSections) (ev : Hom ((πS : Z → B) *ᵖ C) D)
    (hev : ∀ (p : P) (y : OrthogonalSphere r) (v : V),
      ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)
          (associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl v) =
        associatedEquivariantFiberMk S.toIsPrincipalBundle σ p y rfl ((s v).val y))
    (b : B) (p : P) (hp : projection p ∈ (S.trivialization b).baseSet)
    (hg : (S.trivialization b p).2 = 1)
    (e : Trivialization (EuclideanSpace ℂ (Fin a))
      (π (EuclideanSpace ℂ (Fin a)) E)) (he : MemTrivializationAtlas e)
    (hpe : projection p ∈ e.baseSet) (y : OrthogonalSphere r)
    (l : F y →ₗ[ℂ] ℂ) (i : Fin a) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
      (associatedOrthogonalRepresentationAtlas S ρ)
    ∀ v : E (projection p) ⊗[ℂ] C (projection p),
      (e ⟨projection p, TensorProduct.lid ℂ (E (projection p))
        (TensorProduct.map l LinearMap.id
          (TensorProduct.comm ℂ (E (projection p)) (F y)
            ((associatedSphereTensorFiberEquiv S E σ p y).symm
              (TensorProduct.map LinearMap.id
                (ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)) v))))⟩).2 i =
        l ((s (fun k ↦ (AC.chart (⟨e, he⟩, b) ⟨projection p, v⟩).2
          (finProdFinEquiv (i, k)))).val y) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let AE := nativeSmoothComplexBundleAtlas (n := n) (r := a) E
  let AK := associatedOrthogonalRepresentationAtlas S ρ
  let AC := tensorSmoothAtlas AE AK
  have hpc : projection p ∈ (AK.chart b).baseSet :=
    (associatedOrthogonalRepresentationChart_properties S ρ b).1.symm ▸ hp
  have hTC := (exists_tensor_trivialization (AE.chart ⟨e, he⟩) (AK.chart b)
    (AE.linear ⟨e, he⟩) (AK.linear b)).choose_spec
  have hpTC : projection p ∈ (AC.chart (⟨e, he⟩, b)).baseSet :=
    hTC.1.symm ▸ ⟨hpe, hpc⟩
  let z := associatedBundleMk G P (OrthogonalSphere r) p y
  let fiber := associatedSphereTensorFiberEquiv S E σ p y
  let value : (E (projection p) ⊗[ℂ] C (projection p)) →ₗ[ℂ] _ :=
    fiber.symm.toLinearMap.comp (TensorProduct.map LinearMap.id (ev.linearMap z))
  let contract := (TensorProduct.lid ℂ (E (projection p))).toLinearMap.comp
    ((TensorProduct.map l LinearMap.id).comp (TensorProduct.comm ℂ (E (projection p))
      (F y)).toLinearMap)
  let coordinate := (EuclideanSpace.equiv (Fin a) ℂ).toLinearMap.comp
    (e.linearEquivAt ℂ (projection p) hpe).toLinearMap
  let left := (LinearMap.proj i).comp (coordinate.comp (contract.comp value))
  let frame := (AC.frameLinearEquiv (⟨e, he⟩, b) (projection p) hpTC).toLinearMap
  let row : (E (projection p) ⊗[ℂ] C (projection p)) →ₗ[ℂ] V :=
    LinearMap.pi fun k ↦ (LinearMap.proj (finProdFinEquiv (i, k))).comp frame
  let evaluate := l.comp ((LinearMap.proj y).comp (A.smoothSections.subtype.comp s))
  have hcompare : left = evaluate.comp row := by
    apply TensorProduct.ext'
    intro v w
    obtain ⟨w₀, rfl⟩ := (associatedVectorFiberMk_bijective S.toIsPrincipalBundle
      ρ.representation p rfl).2 w
    let mk := associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl w₀
    change left (v ⊗ₜ[ℂ] mk) = evaluate (row (v ⊗ₜ[ℂ] mk))
    have hrow : row (v ⊗ₜ[ℂ] mk) = (e ⟨projection p, v⟩).2 i • w₀ := by
      funext k
      have hc := (associatedOrthogonalRepresentationChart_properties S ρ b).2
        p (projection p) rfl w₀ hp
      rw [hg] at hc
      simp only [map_one] at hc
      exact (hTC.2.2 (projection p) ⟨hpe, hpc⟩ v mk i k).trans
        (congrArg ((e ⟨projection p, v⟩).2 i * ·) (congrFun hc k))
    have hmap : TensorProduct.map (LinearMap.id : Module.End ℂ (E (projection p)))
        (ev.linearMap z) (v ⊗ₜ[ℂ] mk) = fiber (v ⊗ₜ[ℂ] (s w₀).val y) :=
      (TensorProduct.map_tmul _ _ v mk).trans (congrArg (v ⊗ₜ[ℂ] ·) (hev p y w₀))
    have hvalue : value (v ⊗ₜ[ℂ] mk) = v ⊗ₜ[ℂ] (s w₀).val y :=
      (congrArg fiber.symm hmap).trans (fiber.symm_apply_apply _)
    have hcontract : contract (v ⊗ₜ[ℂ] (s w₀).val y) = l ((s w₀).val y) • v := by
      change TensorProduct.lid ℂ (E (projection p)) (TensorProduct.map l LinearMap.id
        (TensorProduct.comm ℂ (E (projection p)) (F y) (v ⊗ₜ[ℂ] (s w₀).val y))) = _
      rw [TensorProduct.comm_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, TensorProduct.lid_tmul]
    calc
      left (v ⊗ₜ[ℂ] mk) = coordinate (l ((s w₀).val y) • v) i :=
        congrArg (fun u ↦ coordinate u i) ((congrArg contract hvalue).trans hcontract)
      _ = evaluate (row (v ⊗ₜ[ℂ] mk)) := by
        rw [hrow, map_smul, map_smul]
        exact mul_comm _ _
  intro _ v
  exact LinearMap.congr_fun hcompare v


private theorem cutoffBaseFamily_tensorEvaluation
    (s : V →ₗ[ℂ] A.smoothSections) (ev : Hom ((πS : Z → B) *ᵖ C) D)
    (hev : ∀ (p : P) (y : OrthogonalSphere r) (v : V),
      ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)
          (associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl v) =
        associatedEquivariantFiberMk S.toIsPrincipalBundle σ p y rfl ((s v).val y))
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B) (χ : B → ℝ)
    (e : Trivialization (EuclideanSpace ℂ (Fin a))
      (π (EuclideanSpace ℂ (Fin a)) E)) (he : MemTrivializationAtlas e)
    (x : B) (hx : x ∈ (S.trivialization b).baseSet) (hxe : x ∈ e.baseSet)
    (y : OrthogonalSphere r) (l : F y →ₗ[ℂ] ℂ) (i : Fin a)
    (u : ∀ x, E x ⊗[ℂ] C x) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
      (associatedOrthogonalRepresentationAtlas S ρ)
    ∀ (w : (associatedSphereTensorBundleAtlas (a := a) S E A σ hσ).smoothSections),
      (∀ z, w.val z = TensorProduct.map LinearMap.id (ev.linearMap z) (u (πS z))) →
      (e ⟨x, TensorProduct.lid ℂ (E x)
        (TensorProduct.map l LinearMap.id
          (associatedSphereTensorCutoffBaseFamily (a := a) S E A σ hσ b χ y w x))⟩).2 i =
        (χ x : ℂ) * l ((s (fun k ↦ (AC.chart (⟨e, he⟩, b) ⟨x, u x⟩).2
          (finProdFinEquiv (i, k)))).val y) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let AC := tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
    (associatedOrthogonalRepresentationAtlas S ρ)
  dsimp only
  intro w hw
  let transport : ∀ {x z : B}, x = z → E x ≃ₗ[ℂ] E z := fun {x z} h ↦ by
    subst z
    exact LinearEquiv.refl ℂ (E x)
  have hcoords (p₀ : P) (x₀ : B) (hpx : projection p₀ = x₀)
      (hp : projection p₀ ∈ (S.trivialization b).baseSet)
      (hg : (S.trivialization b p₀).2 = 1) (he₀ : x₀ ∈ e.baseSet) :
      (e ⟨x₀, TensorProduct.lid ℂ (E x₀)
        (TensorProduct.map l LinearMap.id (TensorProduct.comm ℂ (E x₀) (F y)
          (TensorProduct.map (transport hpx).toLinearMap LinearMap.id
            ((associatedSphereTensorFiberEquiv S E σ p₀ y).symm
              (w.val (associatedBundleMk G P (OrthogonalSphere r) p₀ y))))))⟩).2 i =
        l ((s (fun k ↦ (AC.chart (⟨e, he⟩, b) ⟨x₀, u x₀⟩).2
          (finProdFinEquiv (i, k)))).val y) := by
    subst x₀
    simp only [transport, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply]
    change (e ⟨projection p₀, TensorProduct.lid ℂ (E (projection p₀))
      (TensorProduct.map l LinearMap.id (TensorProduct.comm ℂ (E (projection p₀)) (F y)
        ((associatedSphereTensorFiberEquiv S E σ p₀ y).symm
          (w.val (associatedBundleMk G P (OrthogonalSphere r) p₀ y)))))⟩).2 i = _
    erw [hw]
    exact tensorEvaluation_principal_coordinates S E A σ ρ s ev hev
      b p₀ hp hg e he he₀ y l i (u (projection p₀))
  -- Normalize only inside the original principal domain, then apply its exact base transport.
  let p := (S.trivialization b).toOpenPartialHomeomorph.symm (x, 1)
  have hp : projection p = x := (S.trivialization b).proj_symm_apply' hx
  have hg : (S.trivialization b p).2 = 1 :=
    congrArg Prod.snd ((S.trivialization b).apply_symm_apply' hx)
  let v := (associatedSphereTensorFiberEquiv S E σ p y).symm
    (w.val (associatedBundleMk G P (OrthogonalSphere r) p y))
  have hvalue : associatedSphereTensorCutoffBaseFamily (a := a) S E A σ hσ b χ y w x =
      (χ x : ℂ) • TensorProduct.comm ℂ (E x) (F y)
        (TensorProduct.map (transport hp).toLinearMap LinearMap.id v) := by
    simp only [associatedSphereTensorCutoffBaseFamily, LinearMap.pi_apply, dite_eq_left hx,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply,
      Submodule.subtype_apply]
    rfl
  rw [hvalue, map_smul, map_smul]
  have h := congrArg (fun z : EuclideanSpace ℂ (Fin a) ↦ z i)
    ((e.linearEquivAt ℂ x hxe).map_smul (χ x : ℂ)
      (TensorProduct.lid ℂ (E x) (TensorProduct.map l LinearMap.id
        (TensorProduct.comm ℂ (E x) (F y)
          (TensorProduct.map (transport hp).toLinearMap LinearMap.id v)))))
  apply h.trans
  exact congrArg ((χ x : ℂ) * ·) (hcoords p x hp (hp.symm ▸ hx) hg hxe)

variable {a' : ℕ} [T2Space B]
  (E' : B → Type*) [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace ℂ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin a')) E')]
  [FiberBundle (EuclideanSpace ℂ (Fin a')) E']
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E']

local notation "T'" => fun z : Z ↦ E' (πS z) ⊗[ℂ] D z


omit [IsManifold (𝓡 n) ∞ B] [∀ x, NormedSpace ℂ (E x)]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin a)) E] [IsSmoothComplexBundle (n := n) (r := a) E]
  [T2Space B] [VectorBundle ℂ (EuclideanSpace ℂ (Fin a')) E']
  [IsSmoothComplexBundle (n := n) (r := a') E'] in
private theorem tensorLift_eq_of_principal_coordinates {m : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' m)
    (b : B) (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (left right : ∀ z : Z, T' z)
    (hnormalized : ∀ p : P, projection p ∈ (S.trivialization b).baseSet →
      (S.trivialization b p).2 = 1 → projection p ∈ L.chart.source →
      projection p ∈ L.output.frame.baseSet → ∀ y : OrthogonalSphere r,
        left (associatedBundleMk G P (OrthogonalSphere r) p y) =
          right (associatedBundleMk G P (OrthogonalSphere r) p y))
    (hzero : ∀ z : Z, πS z ∉ L.chart.symm '' tsupport L.output.cutoff →
      left z = right z) : ∀ z, left z = right z := by
  intro z
  by_cases hzout : πS z ∈ L.chart.symm '' tsupport L.output.cutoff
  · have hx := houtput hzout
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
    have hxc : πS z ∈ L.chart.source := by
      obtain ⟨z', hz', heq⟩ := hzout
      exact heq ▸ L.chart.map_target (L.output.support_subset hz').1
    have hxf : πS z ∈ L.output.frame.baseSet := by
      obtain ⟨z', hz', heq⟩ := hzout
      exact heq ▸ (L.output.support_subset hz').2
    have h := hnormalized p (hp.symm ▸ hx) hg (hp.symm ▸ hxc) (hp.symm ▸ hxf) (t z).2
    exact hrep ▸ h
  · exact hzero z hzout


omit [T2Space B] in
private theorem tensorCoefficient_horizontalInputContract {m : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' m)
    (s : V →ₗ[ℂ] A.smoothSections) (ev : Hom ((πS : Z → B) *ᵖ C) D)
    (hev : ∀ (p : P) (y : OrthogonalSphere r) (v : V),
      ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)
          (associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl v) =
        associatedEquivariantFiberMk S.toIsPrincipalBundle σ p y rfl ((s v).val y))
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ L.chart.symm '' tsupport L.input.cutoff, χ x = 1) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AK := associatedOrthogonalRepresentationAtlas S ρ
    let R := L.toAtlasPseudodifferentialPiece.tensorCoefficient AK b
      (fun z hz ↦ (associatedOrthogonalRepresentationChart_properties S ρ b).1.symm ▸
        hinput ⟨z, hz, rfl⟩)
      (fun z hz ↦ (associatedOrthogonalRepresentationChart_properties S ρ b).1.symm ▸
        houtput ⟨z, hz, rfl⟩)
    ∀ (w : (associatedSphereTensorBundleAtlas (a := a) S E A σ hσ).smoothSections)
      (u : (tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
        AK).smoothSections),
      (∀ z, w.val z = TensorProduct.map LinearMap.id (ev.linearMap z) (u.val (πS z))) →
      let g := R.input.localize R.chart_mem_atlas u
      ∀ (y : OrthogonalSphere r) (l : F y →ₗ[ℂ] ℂ),
        let B₀ := associatedSphereTensorCutoffBaseRestriction (a := a)
          S E A σ hσ b χ hχ hχsupport y w
        let f : smoothSections (n := n) (r := a) E :=
          ⟨fun x ↦ TensorProduct.lid ℂ (E x)
            (TensorProduct.map l LinearMap.id (B₀.val x)), B₀.property l⟩
        ∀ z i, L.input.localize L.chart_mem_atlas f z i =
          l ((s (fun k ↦ g z (finProdFinEquiv (i, k)))).val y) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro AK R w u hw g y l B₀ f z i
  let AE := nativeSmoothComplexBundleAtlas (n := n) (r := a) E
  let AC := tensorSmoothAtlas AE AK
  by_cases hz : z ∈ tsupport L.input.cutoff
  · have hzt := (L.input.support_subset hz).1
    have hzf := (L.input.support_subset hz).2
    have hzb := hinput ⟨z, hz, rfl⟩
    have hv := cutoffBaseFamily_tensorEvaluation S E A σ ρ s ev hev hσ b χ
      L.input.frame L.input.frame_mem_atlas (L.chart.symm z) hzb hzf y l i u.val w hw
    have hone := hχone (L.chart.symm z) ⟨z, hz, rfl⟩
    rw [hone, Complex.ofReal_one, one_mul] at hv
    let weight : ℂ := L.input.cutoff z
    let coordinate (v : EuclideanSpace ℂ (Fin a)) := v i
    have hlocalize : (L.input.localizedFunction f z) i =
        weight * (sectionInChart E L.chart L.input.frame f.val z) i :=
      congrArg coordinate (bundleLocalizedFunction_in_target L.input f z hzt)
    let coeff : V := fun k ↦ (AC.chart (⟨L.input.frame, L.input.frame_mem_atlas⟩, b)
      ⟨L.chart.symm z, u.val (L.chart.symm z)⟩).2 (finProdFinEquiv (i, k))
    let evaluate := l.comp ((LinearMap.proj y).comp (A.smoothSections.subtype.comp s))
    have hrow : (fun k ↦ g z (finProdFinEquiv (i, k))) = weight • coeff := by
      funext k
      let coordinate (v : EuclideanSpace ℂ (Fin (a * ρ.dimension))) :=
        v (finProdFinEquiv (i, k))
      have hlocal : R.input.localizedFunction u z =
          (R.input.cutoff z : ℂ) •
            atlasSectionInChart AC R.chart R.input.frameIndex u.val z :=
        ite_eq_left hzt
      exact congrArg coordinate hlocal
    exact hlocalize.trans ((congrArg (weight * ·) hv).trans
      ((evaluate.map_smul weight coeff).symm.trans (congrArg evaluate hrow).symm))
  · have hz0 := image_eq_zero_of_notMem_tsupport hz
    have hg0 : g z = 0 := R.input.localizedFunction_eq_zero_of_cutoff_eq_zero u z hz0
    have hf0 : L.input.localizedFunction f z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hz (L.input.tsupport_localizedFunction_subset f h))
    let evaluate := l.comp ((LinearMap.proj y).comp (A.smoothSections.subtype.comp s))
    let row (value : EuclideanSpace ℂ (Fin (a * ρ.dimension))) : V :=
      fun k ↦ value (finProdFinEquiv (i, k))
    have hrow : row (g z) = 0 := congrArg row hg0
    have hzero : (L.input.localizedFunction f z) i = 0 :=
      congrArg (fun value : EuclideanSpace ℂ (Fin a) ↦ value i) hf0
    exact hzero.trans ((evaluate.map_zero).symm.trans (congrArg evaluate hrow).symm)


private theorem localHorizontalLift_tensorCoefficient {m : ℝ}
    (L : PseudodifferentialPiece (n := n) (r := a) (q := a') E E' m)
    (s : V →ₗ[ℂ] A.smoothSections) (ev : Hom ((πS : Z → B) *ᵖ C) D)
    (hev : ∀ (p : P) (y : OrthogonalSphere r) (v : V),
      ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)
          (associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl v) =
        associatedEquivariantFiberMk S.toIsPrincipalBundle σ p y rfl ((s v).val y))
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) (b : B)
    (hinput : L.chart.symm '' tsupport L.input.cutoff ⊆ (S.trivialization b).baseSet)
    (houtput : L.chart.symm '' tsupport L.output.cutoff ⊆ (S.trivialization b).baseSet)
    (χ : B → ℝ) (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
    (hχsupport : tsupport χ ⊆ (S.trivialization b).baseSet)
    (hχone : ∀ x ∈ L.chart.symm '' tsupport L.input.cutoff, χ x = 1) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    let AK := associatedOrthogonalRepresentationAtlas S ρ
    let R := L.toAtlasPseudodifferentialPiece.tensorCoefficient AK b
      (fun z hz ↦ (associatedOrthogonalRepresentationChart_properties S ρ b).1.symm ▸
        hinput ⟨z, hz, rfl⟩)
      (fun z hz ↦ (associatedOrthogonalRepresentationChart_properties S ρ b).1.symm ▸
        houtput ⟨z, hz, rfl⟩)
    ∀ (w : (associatedSphereTensorBundleAtlas (a := a) S E A σ hσ).smoothSections)
      (u : (tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
        AK).smoothSections),
      (∀ z, w.val z = TensorProduct.map LinearMap.id (ev.linearMap z) (u.val (πS z))) →
      ∀ z, (associatedSphereTensorLocalHorizontalLift (a := a) S E A σ E'
        L hσ b χ hχ hχsupport houtput w).val z =
          TensorProduct.map LinearMap.id (ev.linearMap z) ((R.toLinearMap u).val (πS z)) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  let AE := nativeSmoothComplexBundleAtlas (n := n) (r := a) E
  let AE' := nativeSmoothComplexBundleAtlas (n := n) (r := a') E'
  let AK := associatedOrthogonalRepresentationAtlas S ρ
  let AC := tensorSmoothAtlas AE AK
  let AC' := tensorSmoothAtlas AE' AK
  let hin : tsupport L.input.cutoff ⊆ L.chart.symm ⁻¹' (AK.chart b).baseSet :=
    fun z hz ↦ (associatedOrthogonalRepresentationChart_properties S ρ b).1.symm ▸
      hinput ⟨z, hz, rfl⟩
  let hout : tsupport L.output.cutoff ⊆ L.chart.symm ⁻¹' (AK.chart b).baseSet :=
    fun z hz ↦ (associatedOrthogonalRepresentationChart_properties S ρ b).1.symm ▸
      houtput ⟨z, hz, rfl⟩
  let R := L.toAtlasPseudodifferentialPiece.tensorCoefficient AK b hin hout
  dsimp only
  intro w u hw
  let H := associatedSphereTensorLocalHorizontalLift (a := a) S E A σ E'
    L hσ b χ hχ hχsupport houtput
  let g := R.input.localize R.chart_mem_atlas u
  -- The actual amplified operator acts on every fixed coefficient contraction.
  have hcolumn (j : Fin ρ.dimension) :=
    L.toAtlasPseudodifferentialPiece.tensorCoefficient_operator_column AK b hin hout j
  choose Δ hΔ hRΔ using hcolumn
  have hoperator := schwartz_operator_contract L.operator R.operator Δ hΔ hRΔ g
  have hinputContract := tensorCoefficient_horizontalInputContract S E A σ ρ E'
    L s ev hev hσ b hinput houtput χ hχ hχsupport hχone w u hw
  -- The original output cutoff and inverse frame recover the exact finite coefficient action.
  have hscalar (x : B) (hxc : x ∈ L.chart.source)
      (hxf : x ∈ L.output.frame.baseSet) (hxb : x ∈ (S.trivialization b).baseSet)
      (y : OrthogonalSphere r) (l : F y →ₗ[ℂ] ℂ) (i : Fin a') :
      (L.output.frame ⟨x, TensorProduct.lid ℂ (E' x)
        (TensorProduct.map l LinearMap.id ((associatedSphereTensorHorizontalFamily (a := a)
          S E A σ E' L hσ b χ hχ hχsupport y w).val x))⟩).2 i =
        l ((s (fun k ↦ (AC'.chart (⟨L.output.frame, L.output.frame_mem_atlas⟩, b)
          ⟨x, (R.toLinearMap u).val x⟩).2 (finProdFinEquiv (i, k)))).val y) := by
    let ℓ : V →ₗ[ℂ] ℂ := l.comp ((LinearMap.proj y).comp (A.smoothSections.subtype.comp s))
    let B₀ := associatedSphereTensorCutoffBaseRestriction (a := a)
      S E A σ hσ b χ hχ hχsupport y w
    let f : smoothSections (n := n) (r := a) E :=
      ⟨fun x ↦ TensorProduct.lid ℂ (E x)
        (TensorProduct.map l LinearMap.id (B₀.val x)), B₀.property l⟩
    let ef := A.frameLinearEquiv (A.covers y).choose y (A.covers y).choose_spec
    let : FiniteDimensional ℂ (F y) := .of_injective ef.toLinearMap ef.injective
    have hcontract : TensorProduct.lid ℂ (E' x) (TensorProduct.map l LinearMap.id
        ((associatedSphereTensorHorizontalFamily (a := a)
          S E A σ E' L hσ b χ hχ hχsupport y w).val x)) = (L.toLinearMap f).val x :=
      congrFun (tensorSectionOperator_contract (F y)
        (smoothSections E) (smoothSections E') L.toLinearMap B₀ l) x
    have hleft := congrArg (fun v : EuclideanSpace ℂ (Fin a') ↦ v i)
      (L.toLinearMap_in_frame f x hxc hxf)
    change (L.output.frame ⟨x, (L.toLinearMap f).val x⟩).2 i =
      (L.output.cutoff (L.chart x) : ℂ) * quantize L.symbol
        (L.input.localize L.chart_mem_atlas f) (L.chart x) i at hleft
    rw [← L.operator_apply] at hleft
    have hf : ∀ z i, L.input.localize L.chart_mem_atlas f z i =
        ℓ (fun k ↦ g z (finProdFinEquiv (i, k))) := hinputContract y l
    have hop := hoperator ℓ (L.input.localize L.chart_mem_atlas f) hf (L.chart x) i
    have hpc : x ∈ (AK.chart b).baseSet :=
      (associatedOrthogonalRepresentationChart_properties S ρ b).1.symm ▸ hxb
    have hTC := (exists_tensor_trivialization
      (AE'.chart ⟨L.output.frame, L.output.frame_mem_atlas⟩) (AK.chart b)
      (AE'.linear ⟨L.output.frame, L.output.frame_mem_atlas⟩) (AK.linear b)).choose_spec
    have hpTC : x ∈ (AC'.chart (⟨L.output.frame, L.output.frame_mem_atlas⟩, b)).baseSet :=
      hTC.1.symm ▸ ⟨hxf, hpc⟩
    have hframe (v : 𝓢(EuclideanSpace ℝ (Fin n),
        EuclideanSpace ℂ (Fin (a' * ρ.dimension)))) (i : Fin a') (k : Fin ρ.dimension) :
        (AC'.chart (⟨L.output.frame, L.output.frame_mem_atlas⟩, b)
          ⟨x, R.output.extendedFunction v x⟩).2 (finProdFinEquiv (i, k)) =
        (L.output.cutoff (L.chart x) : ℂ) * v (L.chart x) (finProdFinEquiv (i, k)) := by
      have hx : x ∈ R.chart.source ∩ (AC'.chart R.output.frameIndex).baseSet := ⟨hxc, hpTC⟩
      let eval (w : Fin (a' * ρ.dimension) → ℂ) := w (finProdFinEquiv (i, k))
      exact congrArg eval (atlasFrame_extendedFunction R.output v x hx)
    have hrow : (fun k ↦ (AC'.chart (⟨L.output.frame, L.output.frame_mem_atlas⟩, b)
        ⟨x, (R.toLinearMap u).val x⟩).2 (finProdFinEquiv (i, k))) =
        (L.output.cutoff (L.chart x) : ℂ) •
          (fun k ↦ R.operator g (L.chart x) (finProdFinEquiv (i, k))) := by
      funext k
      exact hframe (R.operator g) i k
    have hright := (congrArg ℓ hrow).trans (ℓ.map_smul _ _)
    let coordinate (v : E' x) := (L.output.frame ⟨x, v⟩).2 i
    exact (congrArg coordinate hcontract).trans
      ((hleft.trans (congrArg ((L.output.cutoff (L.chart x) : ℂ) * ·) hop)).trans hright.symm)
  have hnormalized (p : P) (hp : projection p ∈ (S.trivialization b).baseSet)
      (hg : (S.trivialization b p).2 = 1) (hpc : projection p ∈ L.chart.source)
      (hpf : projection p ∈ L.output.frame.baseSet) (y : OrthogonalSphere r) :
      (H w).val (associatedBundleMk G P (OrthogonalSphere r) p y) =
        TensorProduct.map LinearMap.id
          (ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y))
          ((R.toLinearMap u).val (projection p)) := by
    let x := projection p
    let := L.output.frame_mem_atlas
    let coordinate (v : E' x) := (L.output.frame ⟨x, v⟩).2
    have hcoordinateInjective : Function.Injective coordinate :=
      (L.output.frame.linearEquivAt ℂ x hpf).injective
    let ef := A.frameLinearEquiv (A.covers y).choose y (A.covers y).choose_spec
    let z := associatedBundleMk G P (OrthogonalSphere r) p y
    let chart := associatedSphereTensorFiberEquiv S E' σ p y
    let output := (H w).val z
    let expected := TensorProduct.map LinearMap.id (ev.linearMap z) ((R.toLinearMap u).val x)
    let familyValue := ((associatedSphereTensorHorizontalFamily (a := a)
      S E A σ E' L hσ b χ hχ hχsupport y w).val x)
    have hH : chart.symm output = TensorProduct.comm ℂ (F y) (E' x) familyValue := by
      apply chart.injective
      change chart (chart.symm output) = chart _
      rw [LinearEquiv.apply_symm_apply]
      change (H w).val z = _
      rw [associatedSphereTensorLocalHorizontalLift_apply,
        associatedSphereTensorBaseExtension_apply_mk S E' σ b p y hp hg]
    let flip := TensorProduct.comm ℂ (E' x) (F y)
    let inverse := chart.symm.trans flip
    have houtputValue : inverse output = familyValue :=
      (congrArg flip hH).trans (flip.apply_symm_apply familyValue)
    change output = expected
    apply inverse.injective
    refine houtputValue.trans (tensor_eq_of_contracted_frame_coordinates coordinate
      hcoordinateInjective ef familyValue (inverse expected) ?_)
    intro l i
    let v := (R.toLinearMap u).val x
    have hcoordinate := tensorEvaluation_principal_coordinates S E' A σ ρ s ev hev
      b p hp hg L.output.frame L.output.frame_mem_atlas hpf y l i v
    have hfamily := hscalar x hpc hpf hp y l i
    exact hfamily.trans hcoordinate.symm
  refine tensorLift_eq_of_principal_coordinates S E σ E' L b houtput (H w).val
    (fun z ↦ TensorProduct.map LinearMap.id (ev.linearMap z) ((R.toLinearMap u).val (πS z)))
    hnormalized ?_
  intro z hzout
  have hH := associatedSphereTensorLocalHorizontalLift_apply_eq_zero (a := a)
    S E A σ E' L hσ b χ hχ hχsupport houtput z hzout w
  have hR := R.toLinearMap_support_properties.1 u (πS z) hzout
  let coefficient : E' (πS z) ⊗[ℂ] ((πS : Z → B) *ᵖ C) z →ₗ[ℂ] T' z :=
    TensorProduct.map LinearMap.id (ev.linearMap z)
  have hinputZero : (R.toLinearMap u).val (πS z) =
      (0 : E' (πS z) ⊗[ℂ] ((πS : Z → B) *ᵖ C) z) := hR
  exact hH.trans ((congrArg coefficient hinputZero).trans coefficient.map_zero).symm


variable [SecondCountableTopology B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {μ : MeasureTheory.Measure B} [IsSmoothPositiveMeasure (n := n) μ]


/-- The actual horizontal map intertwines full-fiber evaluation with the same coefficient PDO. -/
theorem PrincipalPseudodifferentialLocalization.horizontalLift_coefficientOperator {m : ℝ}
    (C₀ : PrincipalPseudodifferentialLocalization (a := a) (a' := a') S E E' μ m)
    (s : V →ₗ[ℂ] A.smoothSections) (ev : Hom ((πS : Z → B) *ᵖ C) D)
    (hev : ∀ (p : P) (y : OrthogonalSphere r) (v : V),
      ev.linearMap (associatedBundleMk G P (OrthogonalSphere r) p y)
          (associatedVectorFiberMk S.toIsPrincipalBundle ρ.representation p rfl v) =
        associatedEquivariantFiberMk S.toIsPrincipalBundle σ p y rfl ((s v).val y))
    (hσ : σ.IsSmoothAtlas 𝓘(ℝ, OrthogonalGroupModel r) A) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a)) E
    letI := modelTopology (EuclideanSpace ℂ (Fin a')) E'
    letI : TopologicalSpace (TotalSpace Unit T) :=
      tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
    letI : TopologicalSpace (TotalSpace Unit T') :=
      tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
    letI := associatedSphereChartedSpace S
    letI := linearModelChartedSpace
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
    ∀ (w : (associatedSphereTensorBundleAtlas (a := a) S E A σ hσ).smoothSections)
      (u : (tensorSmoothAtlas (nativeSmoothComplexBundleAtlas (n := n) (r := a) E)
        (associatedOrthogonalRepresentationAtlas S ρ)).smoothSections),
      (∀ z, w.val z = TensorProduct.map LinearMap.id (ev.linearMap z) (u.val (πS z))) →
      ∀ z, (C₀.horizontalLift S E A σ E' hσ w).val z =
        TensorProduct.map LinearMap.id (ev.linearMap z)
          (((C₀.coefficientOperator S E E' ρ).toLinearMap u).val (πS z)) := by
  classical
  let := modelTopology (EuclideanSpace ℂ (Fin a)) E
  let := modelTopology (EuclideanSpace ℂ (Fin a')) E'
  let : TopologicalSpace (TotalSpace Unit T) :=
    tensorTopology (E := (πS : Z → B) *ᵖ E) (F := D)
  let : TopologicalSpace (TotalSpace Unit T') :=
    tensorTopology (E := (πS : Z → B) *ᵖ E') (F := D)
  let := associatedSphereChartedSpace S
  let := linearModelChartedSpace
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := r)).symm Z
  intro w u hw z
  -- The base-only plateaus are the stored ones; every local comparison uses the same evaluation.
  simp only [PrincipalPseudodifferentialLocalization.horizontalLift,
    PrincipalPseudodifferentialLocalization.coefficientOperator,
    LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  let value : (E' (πS z) ⊗[ℂ] C (πS z)) →ₗ[ℂ] T' z :=
    TensorProduct.map LinearMap.id (ev.linearMap z)
  let coefficient (j : Fin C₀.size) := ((coefficientPiece S E E' ρ C₀ j).toLinearMap u).val (πS z)
  change (∑ j, _) = value (∑ j, coefficient j)
  refine (Finset.sum_congr rfl (fun j _ ↦ ?_)).trans (map_sum value coefficient Finset.univ).symm
  exact localHorizontalLift_tensorCoefficient S E A σ ρ E' (C₀.piece j) s ev hev hσ
    (C₀.center j) (fun _ hx ↦ C₀.piece_support j (by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, Or.inr hy, rfl⟩))
    (fun _ hx ↦ C₀.piece_support j (by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, Or.inl hy, rfl⟩))
    (C₀.inputCutoff j) (C₀.smooth_inputCutoff j) (C₀.inputCutoff_support j)
    (C₀.inputCutoff_eq_one j) w u hw z

end AtiyahSinger

/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.CommonFlagChern
public import LeanPool.AtiyahSinger.Topology.ComplexLineTensorChern
public import LeanPool.AtiyahSinger.Topology.HermitianMetricComap
public import LeanPool.AtiyahSinger.Topology.HermitianMetricPullback

/-!
# Tensor Chern roots on one actual common flag space

Public module ID: M1633.

Two successive original flag bundles split the supplied factors. Their
actual tensor line coordinates detect the pulled-back tensor bundle; the
normalized line tensor formula identifies its roots with the pairwise sums
of the same two root families. All comparison maps use the specified tensor
Iso and the original total topologies, norms, and Hermitian metrics.

Source: SG III.11, Proposition 11.16, and the splitting principle in Hatcher,
Vector Bundles and K-Theory, Section 3.1.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle CategoryTheory
open scoped TensorProduct

universe u

variable (r : ℕ) {X : Type u} [TopologicalSpace X]
  (E : X → Type u) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  (h : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    ContinuousHermitianMetric E)

variable (s : ℕ)
  (F : X → Type u) [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin s)) F)]
  [FiberBundle (EuclideanSpace ℂ (Fin s)) F]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin s)) F]
  (hF : letI := modelTopology (EuclideanSpace ℂ (Fin s)) F
    ContinuousHermitianMetric F)
  (G : X → Type u) [∀ x, NormedAddCommGroup (G x)] [∀ x, NormedSpace ℂ (G x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin (r * s))) G)]
  [FiberBundle (EuclideanSpace ℂ (Fin (r * s))) G]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin (r * s))) G]
  (hG : letI := modelTopology (EuclideanSpace ℂ (Fin (r * s))) G
    ContinuousHermitianMetric G)

attribute [local instance] hermitianFlagTopology hermitianFlagLineTopology
  isFiniteRank_hermitianFlagLine hermitianProjectiveTopology tensorTopology isFiniteRank_tensor
  isFiniteRank_pullback

-- The common native flags retain dependent original fiber norms through the tensor coordinates.
private theorem eq_zero_of_tensorCoordinates {A B : Type u}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {r s : ℕ} (E : Fin r → Type u) (F : Fin s → Type u)
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)]
    (incE : ∀ i, E i →ₗ[ℂ] A) (incF : ∀ j, F j →ₗ[ℂ] B)
    (projE : ∀ i, A →ₗ[ℂ] E i) (projF : ∀ j, B →ₗ[ℂ] F j)
    (hrecE : ∀ v, ∑ i, incE i (projE i v) = v)
    (hrecF : ∀ w, ∑ j, incF j (projF j w) = w)
    (z : A ⊗[ℂ] B)
    (hz : ∀ i j, TensorProduct.map (projE i) (projF j) z = 0) : z = 0 := by
  have hrec (z : A ⊗[ℂ] B) :
      (∑ i, ∑ j, TensorProduct.map (incE i) (incF j)
        (TensorProduct.map (projE i) (projF j) z)) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
        simp only [TensorProduct.map_tmul]
        simp_rw [← TensorProduct.tmul_sum]
        rw [← TensorProduct.sum_tmul, hrecE, hrecF]
    | add v w hv hw => simp only [map_add, Finset.sum_add_distrib, hv, hw]
  simpa only [hz, map_zero, Finset.sum_const_zero] using (hrec z).symm

private theorem injective_cohomology_pullback_comp (R : Type) [CommRing R]
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : C(Y, X)) (q : C(Z, Y)) (n : ℕ)
    (hp : Function.Injective (singularCohomologyPullback R p n))
    (hq : Function.Injective (singularCohomologyPullback R q n)) :
    Function.Injective (singularCohomologyPullback R (p.comp q) n) := by
  change Function.Injective
    ((singularCohomologyFunctor R n).map ((TopCat.ofHom p).op ≫ (TopCat.ofHom q).op))
  rw [Functor.map_comp]
  exact hq.comp hp

private theorem pullbackCompIso_inverse_apply {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {E : Z → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] (p : C(Y, Z)) (q : C(X, Y))
    (z : X) (v : E (p (q z))) :
    (pullbackCompIso (E := E) p q).symm.linearEquiv z v = v :=
  let iso := (pullbackCompIso (E := E) p q).linearEquiv z
  (pullbackCompIso_apply (E := E) p q z (iso.symm v)).symm.trans (iso.apply_symm_apply v)

/-- The actual tensor Iso gives pairwise sums of the same Chern roots on one common flag space. -/
theorem exists_commonFlag_chernClass_tensor
    (e : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      letI := modelTopology (EuclideanSpace ℂ (Fin s)) F
      letI := modelTopology (EuclideanSpace ℂ (Fin (r * s))) G
      letI := tensorTopology (E := E) (F := F)
      Iso G (fun z ↦ E z ⊗[ℂ] F z)) :
    ∃ (Y : TopCat.{u}) (f : C(Y, X))
      (x : Fin r → singularCohomology ℤ Y 2) (y : Fin s → singularCohomology ℤ Y 2),
      (∀ n, Function.Injective (singularCohomologyPullback ℤ f n)) ∧
      (∀ n, Function.Injective (singularCohomologyPullback ℚ f n)) ∧
      (∀ k, singularCohomologyPullback ℤ f (2 * k) (chernClass r E h k) =
        singularCohomologyElementarySymmetric ℤ Y (List.ofFn x) k) ∧
      (∀ k, singularCohomologyPullback ℤ f (2 * k) (chernClass s F hF k) =
        singularCohomologyElementarySymmetric ℤ Y (List.ofFn y) k) ∧
      (∀ k, singularCohomologyPullback ℤ f (2 * k) (chernClass (r * s) G hG k) =
        singularCohomologyElementarySymmetric ℤ Y (List.ofFn (fun i : Fin (r * s) ↦
          x (finProdFinEquiv.symm i).1 + y (finProdFinEquiv.symm i).2)) k) := by
  classical
  let vE := EuclideanSpace ℂ (Fin r)
  let vF := EuclideanSpace ℂ (Fin s)
  let := modelTopology vE E
  let := modelTopology vF F
  let := modelTopology (EuclideanSpace ℂ (Fin (r * s))) G
  let := isFiniteRank_model vE E
  let := isFiniteRank_model vF F
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin (r * s))) G
  let := tensorTopology (E := E) (F := F)
  let P := HermitianFlagBundle r E h
  let p := hermitianFlagProjection r E h
  let FP := (p : P → X) *ᵖ F
  let hnormF : ∀ x, NormedAddCommGroup (F x) := inferInstance
  let hspaceF : ∀ x, NormedSpace ℂ (F x) := inferInstance
  let : ∀ z, NormedAddCommGroup (FP z) := fun z ↦ hnormF (p z)
  let : ∀ z, NormedSpace ℂ (FP z) := fun z ↦ hspaceF (p z)
  let (z : P) : AddCommGroup (FP z) := (hnormF (p z)).toAddCommGroup
  let (z : P) : Module ℂ (FP z) := (hspaceF (p z)).toModule
  let (z : P) : IsScalarTower ℂ ℂ (FP z) :=
    inferInstanceAs (IsScalarTower ℂ ℂ (F (p z)))
  let flagFiberBundle : FiberBundle vF FP := FiberBundle.pullback (F := vF) (E := F) p
  let flagVectorBundle : VectorBundle ℂ vF FP := VectorBundle.pullback ℂ (F := vF) (E := F) p
  let hFP := hermitianProjectivePullbackMetric s F hF p
  let Q := HermitianFlagBundle s FP hFP
  let : TopologicalSpace Q := @hermitianFlagTopology s P _ FP _ _ _ hFP
    flagFiberBundle flagVectorBundle
  let q : C(Q, P) := @hermitianFlagProjection s P _ FP _ _ _ hFP flagFiberBundle flagVectorBundle
  let f : C(Q, X) := p.comp q
  -- The first flag's lines are pulled back to the flag of the actual pulled-back second bundle.
  let hnormLE : ∀ i z, NormedAddCommGroup (HermitianFlagLine r E h i z) := inferInstance
  let hspaceLE : ∀ i z, NormedSpace ℂ (HermitianFlagLine r E h i z) := inferInstance
  let LE (i : Fin r) := (q : Q → P) *ᵖ (HermitianFlagLine r E h i)
  let LF := HermitianFlagLine s FP hFP
  let : ∀ i z, NormedAddCommGroup (LF i z) := fun i z ↦
    Submodule.normedAddCommGroup (LinearMap.range (z.2.val i).toLinearMap)
  let : ∀ i z, NormedSpace ℂ (LF i z) := fun i z ↦
    SubmoduleClass.toNormedSpace (LinearMap.range (z.2.val i).toLinearMap)
  let : ∀ i, TopologicalSpace (TotalSpace Unit (LF i)) := fun i ↦
    @hermitianFlagLineTopology s P _ FP _ _ _ hFP flagFiberBundle flagVectorBundle i
  let finiteLF : ∀ i, IsFiniteRank (LF i) := fun i ↦
    @isFiniteRank_hermitianFlagLine s P _ FP _ _ _ hFP flagFiberBundle flagVectorBundle i
  let : ∀ i z, NormedAddCommGroup (LE i z) := fun i z ↦ hnormLE i (q z)
  let : ∀ i z, NormedSpace ℂ (LE i z) := fun i z ↦ hspaceLE i (q z)
  let finiteLE : ∀ i, IsFiniteRank (LE i) := fun i ↦ isFiniteRank_pullback (E :=
    HermitianFlagLine r E h i) q
  let inclE (i : Fin r) : Hom (HermitianFlagLine r E h i) ((p : P → X) *ᵖ E) :=
    { linearMap z := (LinearMap.range (z.2.val i).toLinearMap).subtype
      continuous_total := continuous_induced_dom }
  let metricLE (i : Fin r) :=
    ((h.pullback p).comap (inclE i) (fun _ ↦ Subtype.val_injective)).pullback q
  let aE (i : Fin r) : Hom ((f : Q → X) *ᵖ E) (LE i) :=
    ((hermitianFlagCoordinateHom r E h i).pullback q).comp
      (pullbackCompIso (E := E) p q).symm.toHom
  let oldFTopology : TopologicalSpace (TotalSpace Unit FP) := inferInstance
  let := modelTopology vF FP
  let pulledAdd (z : Q) : AddCommGroup (((q : Q → P) *ᵖ FP) z) :=
    (hnormF (p (q z))).toAddCommGroup
  let pulledModule (z : Q) : Module ℂ (((q : Q → P) *ᵖ FP) z) :=
    (hspaceF (p (q z))).toModule
  let aFChart (i : Fin s) : @Hom Q ((q : Q → P) *ᵖ FP) (LF i)
      pulledAdd pulledModule _ _ _ _ :=
    @hermitianFlagCoordinateHom s P _ FP _ _ _ flagFiberBundle flagVectorBundle hFP i
  let aFLinear (i : Fin s) := @Hom.linearMap Q ((q : Q → P) *ᵖ FP) (LF i)
    pulledAdd pulledModule _ _ _ _ (aFChart i)
  have aFContinuous (i : Fin s) := @Hom.continuous_total Q ((q : Q → P) *ᵖ FP) (LF i)
    pulledAdd pulledModule _ _ _ _ (aFChart i)
  have hFInject (z : Q) : Function.Injective (fun v : FP (q z) ↦ fun i ↦ (aFLinear i z).toFun v) :=
    @hermitianFlagCoordinates_injective s P _ FP _ _ _ flagFiberBundle flagVectorBundle hFP z
  let inclF (i : Fin s) : @Hom Q (LF i) ((q : Q → P) *ᵖ FP)
      _ _ pulledAdd pulledModule _ _ :=
    @Hom.mk Q (LF i) ((q : Q → P) *ᵖ FP) _ _ pulledAdd pulledModule _ _
      (fun z ↦ (LinearMap.range (z.2.val i).toLinearMap).subtype) continuous_induced_dom
  let metricLF (i : Fin s) :=
    (hFP.pullback q).comap (inclF i) (fun _ ↦ Subtype.val_injective)
  let := oldFTopology
  let aF₀ (i : Fin s) : @Hom Q ((q : Q → P) *ᵖ FP) (LF i)
      pulledAdd pulledModule _ _ _ _ := by
    refine @Hom.mk Q ((q : Q → P) *ᵖ FP) (LF i) pulledAdd pulledModule _ _ _ _ (aFLinear i) ?_
    have hc := aFContinuous i
    have htop : oldFTopology = modelTopology vF FP :=
      (modelTopology_pullback vF F (p : P → X)).symm
    convert hc using 1
    exact congrArg (fun τ ↦ @Pullback.TotalSpace.topologicalSpace P Unit FP Q
      (q : Q → P) inferInstance τ) htop
  let aF (i : Fin s) : Hom ((f : Q → X) *ᵖ F) (LF i) :=
    @Hom.comp Q ((f : Q → X) *ᵖ F) _ _ _ ((q : Q → P) *ᵖ FP) pulledAdd pulledModule _
      (LF i) _ _ _ (aF₀ i) (pullbackCompIso (E := F) p q).symm.toHom
  have hcompE := pullbackCompIso_inverse_apply (E := E) p q
  have hcompF := pullbackCompIso_inverse_apply (E := F) p q
  have hdetectE (z : Q) (v : E (f z)) (hz : ∀ i, (aE i).linearMap z v = 0) : v = 0 := by
    apply hermitianFlagCoordinates_injective r E h (q z)
    funext i
    have hi := hz i
    change (hermitianFlagCoordinateHom r E h i).linearMap (q z)
      ((pullbackCompIso (E := E) p q).symm.linearEquiv z v) = 0 at hi
    rw [hcompE] at hi
    exact hi.trans (map_zero ((hermitianFlagCoordinateHom r E h i).linearMap (q z))).symm
  have hdetectF (z : Q) (v : F (f z)) (hz : ∀ i, (aF i).linearMap z v = 0) : v = 0 := by
    apply hFInject z
    funext i
    have hi := hz i
    change (aFLinear i z).toFun
      ((pullbackCompIso (E := F) p q).symm.linearEquiv z v) = 0 at hi
    rw [hcompF] at hi
    exact hi.trans (@LinearMap.map_zero ℂ ℂ (((q : Q → P) *ᵖ FP) z) (LF i z) _ _
      (pulledAdd z).toAddCommMonoid _ (pulledModule z) _ _ (aFLinear i z)).symm
  have hLE (i : Fin r) (z : Q) : Module.finrank ℂ (LE i z) = 1 :=
    (q z).2.property.2.1 i
  have hLF (i : Fin s) (z : Q) : Module.finrank ℂ (LF i z) = 1 := z.2.property.2.1 i
  -- Tensor coordinates are genuine tensor maps between the original line factors.
  let : ∀ i z, FiniteDimensional ℂ (LE i z) := fun i z ↦ finite_fiber (E := LE i) z
  let : ∀ i z, FiniteDimensional ℂ (LF i z) := fun i z ↦ finite_fiber (E := LF i) z
  let T (ij : Fin r × Fin s) := fun z : Q ↦ LE ij.1 z ⊗[ℂ] LF ij.2 z
  have hT (ij : Fin r × Fin s) (z : Q) : Module.finrank ℂ (T ij z) = 1 := by
    rw [Module.finrank_tensorProduct, hLE, hLF, one_mul]
  let d (ij : Fin r × Fin s) (z : Q) : T ij z ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofFinrankEq (T ij z) ℂ ((hT ij z).trans (Module.finrank_self ℂ).symm)
  let : ∀ ij z, NormedAddCommGroup (T ij z) := fun ij z ↦
    NormedAddCommGroup.induced (T ij z) ℂ (d ij z).toAddMonoidHom (d ij z).injective
  let : ∀ ij z, NormedSpace ℂ (T ij z) := fun ij z ↦
    NormedSpace.induced ℂ (T ij z) ℂ (d ij z).toLinearMap
  let normT : ∀ ij z, NormedAddCommGroup (T ij z) := inferInstance
  let spaceT : ∀ ij z, NormedSpace ℂ (T ij z) := inferInstance
  let topologyT : ∀ ij, TopologicalSpace (TotalSpace Unit (T ij)) := inferInstance
  let finiteT : ∀ ij, IsFiniteRank (T ij) := inferInstance
  let L (i : Fin (r * s)) := T (finProdFinEquiv.symm i)
  let : ∀ i z, NormedAddCommGroup (L i z) := fun i ↦ normT (finProdFinEquiv.symm i)
  let : ∀ i z, NormedSpace ℂ (L i z) := fun i ↦ spaceT (finProdFinEquiv.symm i)
  let : ∀ i, TopologicalSpace (TotalSpace Unit (L i)) :=
    fun i ↦ topologyT (finProdFinEquiv.symm i)
  let : ∀ i, IsFiniteRank (L i) := fun i ↦ finiteT (finProdFinEquiv.symm i)
  let hL : ∀ i z, Module.finrank ℂ (L i z) = 1 := fun i ↦ hT (finProdFinEquiv.symm i)
  let a₀ (ij : Fin r × Fin s) : Hom ((f : Q → X) *ᵖ G) (T ij) :=
    ((aE ij.1).tensor (aF ij.2)).comp
      ((pullbackTensorIso (E := E) (F := F) f).toHom.comp (e.pullback f).toHom)
  let a (i : Fin (r * s)) : Hom ((f : Q → X) *ᵖ G) (L i) :=
    a₀ (finProdFinEquiv.symm i)
  have hdetect (z : Q) (v : G (f z)) (hz : ∀ i, (a i).linearMap z v = 0) : v = 0 := by
    let incE (i : Fin r) : LE i z →ₗ[ℂ] E (f z) :=
      (LinearMap.range ((q z).2.val i).toLinearMap).subtype
    let incF (i : Fin s) : LF i z →ₗ[ℂ] F (f z) :=
      (LinearMap.range (z.2.val i).toLinearMap).subtype
    have hrecE (w : E (f z)) : ∑ i : Fin r, incE i ((aE i).linearMap z w) = w := by
      change (∑ i : Fin r, (q z).2.val i
        ((pullbackCompIso (E := E) p q).symm.linearEquiv z w)) = w
      rw [hcompE]
      exact (hermitianFlagSplitting_properties r E h).2.1 (q z) w
    have hrecF (w : F (f z)) : ∑ i : Fin s, incF i ((aF i).linearMap z w) = w := by
      change (∑ i : Fin s, z.2.val i
        ((pullbackCompIso (E := F) p q).symm.linearEquiv z w)) = w
      rw [hcompF]
      exact (@hermitianFlagSplitting_properties s P _ FP _ _ _
      hFP flagFiberBundle flagVectorBundle).2.1 z w
    have hcoords (i : Fin r) (j : Fin s) :
        TensorProduct.map ((aE i).linearMap z) ((aF j).linearMap z)
          (e.linearEquiv (f z) v) = 0 := by
      have hc := hz (finProdFinEquiv (i, j))
      change (a₀ (finProdFinEquiv.symm (finProdFinEquiv (i, j)))).linearMap z v = 0 at hc
      rw [Equiv.symm_apply_apply] at hc
      exact hc
    apply (e.linearEquiv (f z)).injective
    exact (eq_zero_of_tensorCoordinates (fun i ↦ LE i z) (fun i ↦ LF i z) incE incF
      (fun i ↦ (aE i).linearMap z) (fun i ↦ (aF i).linearMap z) hrecE hrecF
      (e.linearEquiv (f z) v) hcoords).trans (map_zero _).symm
  let x (i : Fin r) := @firstChernClass Q _ (LE i) _ _ _ (finiteLE i) (hLE i)
  let y (i : Fin s) := @firstChernClass Q _ (LF i) _ _ _ (finiteLF i) (hLF i)
  have hroots (ij : Fin r × Fin s) : firstChernClass (T ij) (hT ij) = x ij.1 + y ij.2 :=
    @firstChernClass_eq_add_of_tensor Q _ (LE ij.1) (LF ij.2)
      _ _ _ (finiteLE ij.1) _ _ _ (finiteLF ij.2)
      (metricLE ij.1) (metricLF ij.2) (hLE ij.1) (hLF ij.2)
      (T ij) _ _ (topologyT ij) (finiteT ij) (hT ij) (Iso.refl (T ij))
  refine ⟨TopCat.of Q, f, x, y, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact injective_cohomology_pullback_comp ℤ p q n
      (hermitianFlagProjection_cohomology_injective ℤ r E h n)
      (@hermitianFlagProjection_cohomology_injective ℤ _ P _ s FP _ _ _
        flagFiberBundle flagVectorBundle hFP n)
  · intro n
    exact injective_cohomology_pullback_comp ℚ p q n
      (hermitianFlagProjection_cohomology_injective ℚ r E h n)
      (@hermitianFlagProjection_cohomology_injective ℚ _ P _ s FP _ _ _
        flagFiberBundle flagVectorBundle hFP n)
  · exact @chernClass_pullback_eq_elementarySymmetric_of_lineCoordinates r X _ E _ _ _ _ _ h
      Q _ f LE _ _ _ finiteLE aE hLE hdetectE
  · exact @chernClass_pullback_eq_elementarySymmetric_of_lineCoordinates s X _ F _ _ _ _ _ hF
      Q _ f LF _ _ _ finiteLF aF hLF hdetectF
  · intro k
    have hc := chernClass_pullback_eq_elementarySymmetric_of_lineCoordinates
      (r * s) G hG f L a hL hdetect k
    have heq : (fun i ↦ firstChernClass (L i) (hL i)) =
        (fun i : Fin (r * s) ↦ x (finProdFinEquiv.symm i).1 +
          y (finProdFinEquiv.symm i).2) := by
      funext i
      exact hroots (finProdFinEquiv.symm i)
    rw [heq] at hc
    exact hc

end AtiyahSinger.ComplexBundle

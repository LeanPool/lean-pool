/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Algebra.SpinorDoublingParity
public import LeanPool.AtiyahSinger.Topology.SpinorTensorExterior

/-!
# Parity restrictions of the original spinor tensor bundle isomorphism

Public module ID: M2179.

The actual half-spin associated bundles include into the full spinor bundle
through its specified parity splitting. Composing their tensor inclusions
with the original full doubling isomorphism gives continuous maps into the
native exterior bundle. The algebraic parity restrictions prove that these
very maps have the shifted parity ranges and are bijective on each fiber.
The induced parity topology and finite local rank provide inverse continuity.
Every displayed formula uses one common principal representative and its
original complexification frame.

Source: SG I.5 and II.3, the graded self-tensor and associated-bundle models.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped TensorProduct

attribute [local instance] spinGroupTopology spinGroup_isTopologicalGroup
  orientedOrthogonalFrameTopology exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  ComplexBundle.sumTopology ComplexBundle.tensorTopology ComplexBundle.exteriorTopology
  ComplexBundle.exteriorParityTopology

variable {m : ℕ} {B P : Type*} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace B] [TopologicalSpace P]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (2 * m))) E)]
  {o : ∀ x, Orientation ℝ (E x) (Fin (2 * m))}
  [MulAction (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  [ContinuousSMul (spinGroup (realSpinorQuadraticForm m))ᵐᵒᵖ P]
  {projection : P → B}
  [FiberBundle (EuclideanSpace ℝ (Fin (2 * m))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (2 * m))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (2 * m))) E]
  {hm : 0 < m}
  {hP : IsPrincipalBundle (spinGroup (realSpinorQuadraticForm m)) projection}


private def exterior_parity_linear_equiv {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V ≃ₗ[ℂ] W) (i : ZMod 2) :
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i ≃ₗ[ℂ]
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i := by
  -- Both frame directions preserve parity by mapping each exterior generator to a generator.
  have hforward : (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i).map
      (ExteriorAlgebra.map f.toLinearMap).toLinearMap ≤
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i := by
    simp only [CliffordAlgebra.evenOdd, Submodule.map_iSup, Submodule.map_pow]
    apply iSup_mono
    intro k
    gcongr
    rintro z ⟨w, ⟨u, rfl⟩, rfl⟩
    exact ⟨f u, (ExteriorAlgebra.map_apply_ι f.toLinearMap u).symm⟩
  have hbackward : (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i).map
      (ExteriorAlgebra.map f.symm.toLinearMap).toLinearMap ≤
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i := by
    simp only [CliffordAlgebra.evenOdd, Submodule.map_iSup, Submodule.map_pow]
    apply iSup_mono
    intro k
    gcongr
    rintro z ⟨w, ⟨u, rfl⟩, rfl⟩
    exact ⟨f.symm u, (ExteriorAlgebra.map_apply_ι f.symm.toLinearMap u).symm⟩
  let L := ((ExteriorAlgebra.map f.toLinearMap).toLinearMap.comp
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i).subtype).codRestrict
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i)
      (fun x ↦ hforward ⟨x.val, x.property, rfl⟩)
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    refine ExteriorAlgebra.map_injective (f := f.toLinearMap) ⟨f.symm.toLinearMap, ?_⟩ ?_
    · apply LinearMap.ext
      intro v
      exact f.symm_apply_apply v
    · exact congrArg Subtype.val hxy
  · intro y
    refine ⟨⟨ExteriorAlgebra.map f.symm.toLinearMap y.val,
      hbackward ⟨y.val, y.property, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change ExteriorAlgebra.map f.toLinearMap
      (ExteriorAlgebra.map f.symm.toLinearMap y.val) = y.val
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    have hf : f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact f.apply_symm_apply v
    rw [hf, ExteriorAlgebra.map_id, AlgHom.id_apply]

private def sum_source_bundleHom {B : Type*} [TopologicalSpace B]
    {E F G : B → Type*}
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
    [∀ b, AddCommGroup (G b)] [∀ b, Module ℂ (G b)]
    [TopologicalSpace (TotalSpace Unit E)] [ComplexBundle.IsFiniteRank E]
    [TopologicalSpace (TotalSpace Unit F)] [ComplexBundle.IsFiniteRank F]
    [TopologicalSpace (TotalSpace Unit G)] [ComplexBundle.IsFiniteRank G]
    (a : ComplexBundle.Hom E G) (b : ComplexBundle.Hom F G) :
    ComplexBundle.Hom (E ×ᵇ F) G := by
  let D := E ×ᵇ F
  let := ComplexBundle.isFiniteRank_sum (E := E) (F := F)
  refine ⟨fun x ↦ (a.linearMap x).coprod (b.linearMap x), ?_⟩
  let f : C(TotalSpace Unit D, B) := ⟨π Unit D, ComplexBundle.continuous_proj⟩
  let := ComplexBundle.isFiniteRank_pullback (E := G) f
  let c : ∀ z : TotalSpace Unit D, (f *ᵖ G) z := fun z ↦ a.linearMap z.proj z.snd.1
  let d : ∀ z : TotalSpace Unit D, (f *ᵖ G) z := fun z ↦ b.linearMap z.proj z.snd.2
  have hc : Continuous (fun z ↦ (⟨z, c z⟩ : TotalSpace Unit (f *ᵖ G))) := by
    rw [(inducing_pullbackTotalSpaceEmbedding Unit G f).continuous_iff]
    exact continuous_id.prodMk (a.continuous_total.comp ComplexBundle.continuous_sum_fst)
  have hd : Continuous (fun z ↦ (⟨z, d z⟩ : TotalSpace Unit (f *ᵖ G))) := by
    rw [(inducing_pullbackTotalSpaceEmbedding Unit G f).continuous_iff]
    exact continuous_id.prodMk (b.continuous_total.comp ComplexBundle.continuous_sum_snd)
  exact (Pullback.continuous_lift Unit G f).comp
    (ComplexBundle.continuous_add_section (f *ᵖ G) c d hc hd)

private def comp_tensorPair_bundleHom {B : Type*} [TopologicalSpace B]
    {A₀ A₁ A₂ A₃ D Q : B → Type*}
    [∀ x, AddCommGroup (A₀ x)] [∀ x, Module ℂ (A₀ x)]
    [∀ x, AddCommGroup (A₁ x)] [∀ x, Module ℂ (A₁ x)]
    [∀ x, AddCommGroup (A₂ x)] [∀ x, Module ℂ (A₂ x)]
    [∀ x, AddCommGroup (A₃ x)] [∀ x, Module ℂ (A₃ x)]
    [∀ x, AddCommGroup (D x)] [∀ x, Module ℂ (D x)]
    [∀ x, AddCommGroup (Q x)] [∀ x, Module ℂ (Q x)]
    [TopologicalSpace (TotalSpace Unit A₀)] [ComplexBundle.IsFiniteRank A₀]
    [TopologicalSpace (TotalSpace Unit A₁)] [ComplexBundle.IsFiniteRank A₁]
    [TopologicalSpace (TotalSpace Unit A₂)] [ComplexBundle.IsFiniteRank A₂]
    [TopologicalSpace (TotalSpace Unit A₃)] [ComplexBundle.IsFiniteRank A₃]
    [TopologicalSpace (TotalSpace Unit D)] [ComplexBundle.IsFiniteRank D]
    [TopologicalSpace (TotalSpace Unit Q)]
    (compare : ComplexBundle.Hom (fun x ↦ D x ⊗[ℂ] D x) Q)
    (a : ComplexBundle.Hom A₀ D) (b : ComplexBundle.Hom A₁ D)
    (c : ComplexBundle.Hom A₂ D) (d : ComplexBundle.Hom A₃ D) :
    ComplexBundle.Hom ((fun x ↦ A₀ x ⊗[ℂ] A₁ x) ×ᵇ (fun x ↦ A₂ x ⊗[ℂ] A₃ x)) Q := by
  let := ComplexBundle.isFiniteRank_tensor (E := A₀) (F := A₁)
  let := ComplexBundle.isFiniteRank_tensor (E := A₂) (F := A₃)
  let := ComplexBundle.isFiniteRank_tensor (E := D) (F := D)
  exact compare.comp (sum_source_bundleHom (a.tensor b) (c.tensor d))

private def bundleHom_of_exteriorParity_values {B : Type*} [TopologicalSpace B]
    {E D : B → Type*}
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, AddCommGroup (D b)] [∀ b, Module ℂ (D b)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit D)]
    (i : ZMod 2) (K : ComplexBundle.Hom D (fun b ↦ ExteriorAlgebra ℂ (E b)))
    (l : ∀ b, D b ≃ₗ[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E b)) i)
    (hl : ∀ (b : B) (v : D b), (l b v).val = K.linearMap b v) :
    ComplexBundle.Hom D (fun b ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E b)) i) :=
  { linearMap b := (l b).toLinearMap
    continuous_total := by
      apply continuous_induced_rng.mpr
      apply K.continuous_total.congr
      intro z
      apply TotalSpace.ext
      · rfl
      exact heq_of_eq (hl z.proj z.snd).symm }

private theorem spinorBundleParityIso_symm_associated_mk
    (hP : IsPrincipalBundle (spinGroup (realSpinorQuadraticForm m)) projection)
    (b : B) (p : P) (hp : projection p = b) :
    let W := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin m)))
    let σ := complexSpinParityContRepresentation m
    let ρ := complexSpinContRepresentation m
    let split := spinorBundleParityIso m hP
    (∀ s : W 0, (split.linearEquiv b).symm (associatedVectorFiberMk hP (σ 0) p hp s, 0) =
      associatedVectorFiberMk hP ρ p hp s.val) ∧
    (∀ s : W 1, (split.linearEquiv b).symm (0, associatedVectorFiberMk hP (σ 1) p hp s) =
      associatedVectorFiberMk hP ρ p hp s.val) := by
  let V := EuclideanSpace ℂ (Fin m)
  intro W σ ρ split
  constructor
  · intro s
    have hs : exteriorParityEquiv V s.val = (s, 0) := by
      apply (exteriorParityEquiv V).symm.injective
      rw [LinearEquiv.symm_apply_apply]
      change s.val = s.val + 0
      simp
    have hsplit := spinorBundleParityIso_apply m hP p b hp s.val
    rw [hs] at hsplit
    have hz : associatedVectorFiberMk hP (σ 1) p hp 0 = 0 :=
      (associatedVectorFiberMkLinearEquiv hP (σ 1) p hp).map_zero
    rw [hz] at hsplit
    exact (split.linearEquiv b).symm_apply_eq.mpr hsplit.symm
  · intro s
    have hs : exteriorParityEquiv V s.val = (0, s) := by
      apply (exteriorParityEquiv V).symm.injective
      rw [LinearEquiv.symm_apply_apply]
      change s.val = 0 + s.val
      simp
    have hsplit := spinorBundleParityIso_apply m hP p b hp s.val
    rw [hs] at hsplit
    have hz : associatedVectorFiberMk hP (σ 0) p hp 0 = 0 :=
      (associatedVectorFiberMkLinearEquiv hP (σ 0) p hp).map_zero
    rw [hz] at hsplit
    exact (split.linearEquiv b).symm_apply_eq.mpr hsplit.symm

private theorem tensor_map_comp_eq_of_tmul
    {U V A B C D E F W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup W] [Module ℂ W]
    (a : U ≃ₗ[ℂ] A) (b : V ≃ₗ[ℂ] B) (g : A →ₗ[ℂ] C) (h : B →ₗ[ℂ] D)
    (i : U →ₗ[ℂ] E) (j : V →ₗ[ℂ] F)
    (d : (C ⊗[ℂ] D) →ₗ[ℂ] W) (e : (E ⊗[ℂ] F) →ₗ[ℂ] W)
    (hc : ∀ x y, d (g (a x) ⊗ₜ[ℂ] h (b y)) = e (i x ⊗ₜ[ℂ] j y)) :
    ∀ z, d (TensorProduct.map g h (TensorProduct.congr a b z)) =
      e (TensorProduct.map i j z) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y => simpa only [TensorProduct.congr_tmul, TensorProduct.map_tmul] using hc x y
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem map_add_eq_of_map_eq {U V W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : U →ₗ[ℂ] W) (g : V →ₗ[ℂ] W) {x y : U} {a b : V}
    (h₀ : f x = g a) (h₁ : f y = g b) : f (x + y) = g (a + b) :=
  (f.map_add x y).trans ((congrArg₂ (· + ·) h₀ h₁).trans (g.map_add a b).symm)

private theorem spinorTensor_frame_apply
    (S : TopologicalSpinStructure m E o hm hP)
    (e : ComplexSpinor m ≃ₗ[ℂ] Module.Dual ℂ (ComplexSpinor m))
    (d : let := ComplexBundle.complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
      ComplexBundle.Iso (fun b ↦ SpinorBundle m hP b ⊗[ℂ] SpinorBundle m hP b)
        (fun b ↦ ExteriorAlgebra ℂ (ℂ ⊗[ℝ] E b)))
    (hd : let := ComplexBundle.complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
      ∀ (b : B) (p : P) (hp : projection p = b) (s t : ComplexSpinor m),
        d.linearEquiv b
          (associatedVectorFiberMk hP (complexSpinContRepresentation m) p hp s ⊗ₜ[ℂ]
            associatedVectorFiberMk hP (complexSpinContRepresentation m) p hp t) =
          ExteriorAlgebra.map (S.complexificationFrame p b hp).toLinearMap
            (complexSpinorDoublingExteriorEquiv m e (s ⊗ₜ[ℂ] t))) :
    let := ComplexBundle.complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
    let W := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin m)))
    let H := HalfSpinorBundle m hP
    let A := SpinorBundle m hP
    let ρ := complexSpinContRepresentation m
    let σ := complexSpinParityContRepresentation m
    let Φ := complexSpinorDoublingExteriorEquiv m e
    let mk (i : ZMod 2) (b : B) (p : P) (hp : projection p = b) :=
      associatedVectorFiberMkLinearEquiv hP (σ i) p hp
    ∀ (i j : ZMod 2) (u : ComplexBundle.Hom (H i) A) (v : ComplexBundle.Hom (H j) A)
      (_ : ∀ b p hp s, u.linearMap b (associatedVectorFiberMk hP (σ i) p hp s) =
        associatedVectorFiberMk hP ρ p hp s.val)
      (_ : ∀ b p hp s, v.linearMap b (associatedVectorFiberMk hP (σ j) p hp s) =
        associatedVectorFiberMk hP ρ p hp s.val)
      (b : B) (p : P) (hp : projection p = b) (z : W i ⊗[ℂ] W j),
    d.linearEquiv b (TensorProduct.map (u.linearMap b) (v.linearMap b)
      (TensorProduct.congr (mk i b p hp) (mk j b p hp) z)) =
      ExteriorAlgebra.map (S.complexificationFrame p b hp).toLinearMap
        (Φ (TensorProduct.map (W i).subtype (W j).subtype z)) := by
  dsimp only
  intro i j u v hu hv b p hp z
  let := ComplexBundle.complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
  let W := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin m)))
  let σ := complexSpinParityContRepresentation m
  let Φ := complexSpinorDoublingExteriorEquiv m e
  let mk (i : ZMod 2) (b : B) (p : P) (hp : projection p = b) :=
    associatedVectorFiberMkLinearEquiv hP (σ i) p hp
  let left := (d.linearEquiv b).toLinearMap
  let right := (ExteriorAlgebra.map (S.complexificationFrame p b hp).toLinearMap).toLinearMap.comp
    Φ.toLinearMap
  refine tensor_map_comp_eq_of_tmul (mk i b p hp) (mk j b p hp) (u.linearMap b)
    (v.linearMap b) (W i).subtype (W j).subtype left right ?_ z
  intro s t
  change d.linearEquiv b
    (u.linearMap b (associatedVectorFiberMk hP (σ i) p hp s) ⊗ₜ[ℂ]
      v.linearMap b (associatedVectorFiberMk hP (σ j) p hp t)) = _
  exact (congrArg left (congrArg₂ (fun x y ↦ x ⊗ₜ[ℂ] y) (hu b p hp s) (hv b p hp t))).trans
    (hd b p hp s.val t.val)

private theorem exists_assembled_exteriorParity_iso
    {B A V : Type*} [TopologicalSpace B]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup V] [Module ℂ V]
    {D W : B → Type*}
    [∀ b, AddCommGroup (D b)] [∀ b, Module ℂ (D b)]
    [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)]
    [TopologicalSpace (TotalSpace Unit D)] [ComplexBundle.IsFiniteRank D]
    [TopologicalSpace (TotalSpace Unit W)] [ComplexBundle.IsFiniteRank W]
    (i : ZMod 2) (K : ComplexBundle.Hom D (fun b ↦ ExteriorAlgebra ℂ (W b)))
    (e : ∀ b, A ≃ₗ[ℂ] D b)
    (L : A ≃ₗ[ℂ] CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i)
    (R : ∀ b, ExteriorAlgebra ℂ V →ₗ[ℂ] ExteriorAlgebra ℂ (W b))
    (q : ∀ b, CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i ≃ₗ[ℂ]
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W b)) i)
    (hq : ∀ b u, (q b u).val = R b u.val)
    (eval : A → ExteriorAlgebra ℂ V) (hL : ∀ u, (L u).val = eval u)
    (hK : ∀ b u, K.linearMap b (e b u) = R b (eval u)) :
    letI := ComplexBundle.exteriorParityTopology (E := W) i
    ∃ d : ComplexBundle.Iso D (fun b ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (W b)) i),
      ∀ b v, (d.linearEquiv b v).val = K.linearMap b v := by
  let := ComplexBundle.exteriorParityTopology (E := W) i
  let := ComplexBundle.isFiniteRank_exteriorParity (E := W) i
  let l (b : B) := (e b).symm.trans (L.trans (q b))
  have hl (b : B) (v : D b) : (l b v).val = K.linearMap b v := by
    let u := (e b).symm v
    exact (hq b (L u)).trans ((congrArg (R b) (hL u)).trans
      ((hK b u).symm.trans (congrArg (K.linearMap b) ((e b).apply_symm_apply v))))
  let d := bundleHom_of_exteriorParity_values i K l hl
  exact ⟨d.toIso (fun b ↦ (l b).bijective), hl⟩

private theorem isFiniteRank_halfSpinor (i : ZMod 2) :
    ComplexBundle.IsFiniteRank (HalfSpinorBundle m hP i) :=
  isFiniteRank_associatedVector hP (complexSpinParityContRepresentation m i)
    (continuous_complexSpinParityRepresentation m i)

private theorem tensorPair_subtype_eval {V Z : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (A B C D : Submodule ℂ V) (f : V ⊗[ℂ] V →ₗ[ℂ] Z)
    (a : A) (b : B) (c : C) (d : D) :
    f (TensorProduct.map A.subtype B.subtype (a ⊗ₜ[ℂ] b) +
      TensorProduct.map C.subtype D.subtype (c ⊗ₜ[ℂ] d)) =
      f (a.val ⊗ₜ[ℂ] b.val + c.val ⊗ₜ[ℂ] d.val) := by
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
  rfl

private def SpinorTensorExteriorParityFrameSpec
    (S : TopologicalSpinStructure m E o hm hP)
    (e : ComplexSpinor m ≃ₗ[ℂ] Module.Dual ℂ (ComplexSpinor m))
    (i j k l n : ZMod 2) : Prop :=
    let := ComplexBundle.complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
    let := ComplexBundle.exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) n
    let V := EuclideanSpace ℂ (Fin m)
    let W := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
    let H := HalfSpinorBundle m hP
    let A := SpinorBundle m hP
    let T₀ := fun x ↦ H i x ⊗[ℂ] H j x
    let T₁ := fun x ↦ H k x ⊗[ℂ] H l x
    let : TopologicalSpace (TotalSpace Unit T₀) :=
      ComplexBundle.tensorTopology (E := H i) (F := H j)
    let : TopologicalSpace (TotalSpace Unit T₁) :=
      ComplexBundle.tensorTopology (E := H k) (F := H l)
    let : TopologicalSpace (TotalSpace Unit (T₀ ×ᵇ T₁)) := ComplexBundle.sumTopology
    let ρ := complexSpinContRepresentation m
    let σ := complexSpinParityContRepresentation m
    let Φ := complexSpinorDoublingExteriorEquiv m e
    ∀ (a : ComplexBundle.Hom (H i) A) (b : ComplexBundle.Hom (H j) A)
      (c : ComplexBundle.Hom (H k) A) (d : ComplexBundle.Hom (H l) A)
      (_ha : ∀ x p hp s, a.linearMap x (associatedVectorFiberMk hP (σ i) p hp s) =
        associatedVectorFiberMk hP ρ p hp s.val)
      (_hb : ∀ x p hp s, b.linearMap x (associatedVectorFiberMk hP (σ j) p hp s) =
        associatedVectorFiberMk hP ρ p hp s.val)
      (_hc : ∀ x p hp s, c.linearMap x (associatedVectorFiberMk hP (σ k) p hp s) =
        associatedVectorFiberMk hP ρ p hp s.val)
      (_hd : ∀ x p hp s, d.linearMap x (associatedVectorFiberMk hP (σ l) p hp s) =
        associatedVectorFiberMk hP ρ p hp s.val)
      (L : ((W i ⊗[ℂ] W j) × (W k ⊗[ℂ] W l)) ≃ₗ[ℂ]
        CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (V × V)) n),
      (∀ z, (L z).val = Φ (TensorProduct.map (W i).subtype (W j).subtype z.1 +
        TensorProduct.map (W k).subtype (W l).subtype z.2)) →
      ∃ q : ComplexBundle.Iso (T₀ ×ᵇ T₁)
          (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (ℂ ⊗[ℝ] E x)) n),
        ∀ (x : B) (p : P) (hp : projection p = x) (s : W i) (t : W j) (u : W k) (v : W l),
          (q.linearEquiv x
            (associatedVectorFiberMk hP (σ i) p hp s ⊗ₜ[ℂ]
                associatedVectorFiberMk hP (σ j) p hp t,
              associatedVectorFiberMk hP (σ k) p hp u ⊗ₜ[ℂ]
                associatedVectorFiberMk hP (σ l) p hp v)).val =
            ExteriorAlgebra.map (S.complexificationFrame p x hp).toLinearMap
              (Φ (s.val ⊗ₜ[ℂ] t.val + u.val ⊗ₜ[ℂ] v.val))

private theorem exists_spinorTensor_exteriorParity_frame_iso
    (S : TopologicalSpinStructure m E o hm hP)
    (e : ComplexSpinor m ≃ₗ[ℂ] Module.Dual ℂ (ComplexSpinor m))
    (comparison : let := ComplexBundle.complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
      ComplexBundle.Iso (fun b ↦ SpinorBundle m hP b ⊗[ℂ] SpinorBundle m hP b)
        (fun b ↦ ExteriorAlgebra ℂ (ℂ ⊗[ℝ] E b)))
    (hcomparison : let := ComplexBundle.complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
      ∀ (b : B) (p : P) (hp : projection p = b) (s t : ComplexSpinor m),
        comparison.linearEquiv b
          (associatedVectorFiberMk hP (complexSpinContRepresentation m) p hp s ⊗ₜ[ℂ]
            associatedVectorFiberMk hP (complexSpinContRepresentation m) p hp t) =
          ExteriorAlgebra.map (S.complexificationFrame p b hp).toLinearMap
            (complexSpinorDoublingExteriorEquiv m e (s ⊗ₜ[ℂ] t)))
    (i j k l n : ZMod 2) :
    SpinorTensorExteriorParityFrameSpec S e i j k l n := by
  classical
  unfold SpinorTensorExteriorParityFrameSpec
  intro _ _ V W H A T₀ T₁ _ _ _ ρ σ Φ a b c d ha hb hc hd L hL
  let C (x : B) := ℂ ⊗[ℝ] E x
  let := ComplexBundle.isFiniteRank_complexification (EuclideanSpace ℝ (Fin (2 * m))) E
  let := ComplexBundle.isFiniteRank_exterior (E := C)
  let := ComplexBundle.isFiniteRank_exteriorParity (E := C) n
  let fullRank := isFiniteRank_associatedVector hP ρ (continuous_complexSpinRepresentation m)
  let := fullRank
  let rank : ∀ i, ComplexBundle.IsFiniteRank (H i) := isFiniteRank_halfSpinor (hP := hP)
  let := rank i
  let := rank j
  let := rank k
  let := rank l
  let additive (r : ZMod 2) := associatedVectorFiberAddCommGroup hP (σ r)
  let scalar (r : ZMod 2) := associatedVectorFiberModule hP (σ r)
  let topology (r : ZMod 2) := associatedVectorTotalTopology hP (σ r)
  let K := @comp_tensorPair_bundleHom B _ (H i) (H j) (H k) (H l) A
    (fun x ↦ ExteriorAlgebra ℂ (C x))
    (additive i) (scalar i) (additive j) (scalar j) (additive k) (scalar k) (additive l) (scalar l)
    (associatedVectorFiberAddCommGroup hP ρ) (associatedVectorFiberModule hP ρ) _ _
    (topology i) (rank i) (topology j) (rank j) (topology k) (rank k) (topology l) (rank l)
    (associatedVectorTotalTopology hP ρ) fullRank _ comparison.toHom a b c d
  let mk (r : ZMod 2) (b : B) (p : P) (hp : projection p = b) :=
    associatedVectorFiberMkLinearEquiv hP (σ r) p hp
  let coord (x : B) (p : P) (hp : projection p = x) :=
    (TensorProduct.congr (mk i x p hp) (mk j x p hp)).prodCongr
      (TensorProduct.congr (mk k x p hp) (mk l x p hp))
  let eval (z : (W i ⊗[ℂ] W j) × (W k ⊗[ℂ] W l)) :=
    Φ (TensorProduct.map (W i).subtype (W j).subtype z.1 +
      TensorProduct.map (W k).subtype (W l).subtype z.2)
  let R (x : B) (p : P) (hp : projection p = x) :=
    (ExteriorAlgebra.map (S.complexificationFrame p x hp).toLinearMap).toLinearMap
  have hKapply (x : B) (w : T₀ x × T₁ x) :
      K.linearMap x w = comparison.linearEquiv x
        (TensorProduct.map (a.linearMap x) (b.linearMap x) w.1 +
          TensorProduct.map (c.linearMap x) (d.linearMap x) w.2) := rfl
  clear_value K
  have hK (x : B) (p : P) (hp : projection p = x)
      (z : (W i ⊗[ℂ] W j) × (W k ⊗[ℂ] W l)) :
      K.linearMap x (coord x p hp z) = R x p hp (eval z) := by
    have ht := spinorTensor_frame_apply S e comparison hcomparison
    exact (hKapply x (coord x p hp z)).trans
      (map_add_eq_of_map_eq (comparison.linearEquiv x).toLinearMap ((R x p hp).comp Φ.toLinearMap)
        (ht i j a b ha hb x p hp z.1) (ht k l c d hc hd x p hp z.2))
  let p (x : B) : P := (hP.projection_properties.2.2 x).choose
  have hp (x : B) : projection (p x) = x := (hP.projection_properties.2.2 x).choose_spec
  let frame (x : B) := exterior_parity_linear_equiv (S.complexificationFrame (p x) x (hp x)) n
  let := ComplexBundle.isFiniteRank_tensor (E := H i) (F := H j)
  let := ComplexBundle.isFiniteRank_tensor (E := H k) (F := H l)
  let := ComplexBundle.isFiniteRank_sum (E := T₀) (F := T₁)
  have assembled := exists_assembled_exteriorParity_iso (W := C) n K
    (fun x ↦ coord x (p x) (hp x)) L (fun x ↦ R x (p x) (hp x)) frame
    (fun _ _ ↦ rfl) eval hL (fun x ↦ hK x (p x) (hp x))
  let q := assembled.choose
  have hq := assembled.choose_spec
  refine ⟨q, ?_⟩
  intro x p hp s t u v
  let w := (s ⊗ₜ[ℂ] t, u ⊗ₜ[ℂ] v)
  let w' : T₀ x × T₁ x := (mk i x p hp s ⊗ₜ[ℂ] mk j x p hp t,
    mk k x p hp u ⊗ₜ[ℂ] mk l x p hp v)
  have hcoord : coord x p hp w = w' :=
    Prod.ext (TensorProduct.congr_tmul (mk i x p hp) (mk j x p hp) s t)
      (TensorProduct.congr_tmul (mk k x p hp) (mk l x p hp) u v)
  have heval := tensorPair_subtype_eval (W i) (W j) (W k) (W l) Φ.toLinearMap s t u v
  let qvalue (y : T₀ x × T₁ x) : ExteriorAlgebra ℂ (C x) := (q.linearEquiv x y).val
  exact (congrArg qvalue hcoord).symm.trans
    ((hq x (coord x p hp w)).trans
      ((hK x p hp w).trans (congrArg (R x p hp) heval)))

/-- The original self-tensor isomorphism restricts to the actual half-spin tensor bundles. -/
theorem TopologicalSpinStructure.exists_spinorTensor_exteriorParity_iso
    (S : TopologicalSpinStructure m E o hm hP)
    (e : ComplexSpinor m ≃ₗ[ℂ] Module.Dual ℂ (ComplexSpinor m))
    (he : ∀ (a : CliffordAlgebra (complexSpinorQuadraticForm m)) (s t : ComplexSpinor m),
      e (complexSpinorRepresentation m a s) t = e s (complexSpinorRepresentation m (star a) t)) :
    letI := ComplexBundle.complexificationTopology (EuclideanSpace ℝ (Fin (2 * m))) E
    letI := ComplexBundle.exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) (m : ZMod 2)
    letI := ComplexBundle.exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) ((m : ZMod 2) + 1)
    let H := HalfSpinorBundle m hP
    let Q (i : ZMod 2) := fun b ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (ℂ ⊗[ℝ] E b)) i
    ∃ d₀ : ComplexBundle.Iso
        ((fun b ↦ H 0 b ⊗[ℂ] H 0 b) ×ᵇ (fun b ↦ H 1 b ⊗[ℂ] H 1 b)) (fun b ↦ Q (m : ZMod 2) b),
      ∃ d₁ : ComplexBundle.Iso
          ((fun b ↦ H 1 b ⊗[ℂ] H 0 b) ×ᵇ (fun b ↦ H 0 b ⊗[ℂ] H 1 b))
          (fun b ↦ Q ((m : ZMod 2) + 1) b),
        (∀ (b : B) (p : P) (hp : projection p = b)
          (s₀ t₀ : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin m))) 0)
          (s₁ t₁ : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin m))) 1),
          (d₀.linearEquiv b
            (associatedVectorFiberMk hP (complexSpinParityContRepresentation m 0) p hp s₀ ⊗ₜ[ℂ]
                associatedVectorFiberMk hP (complexSpinParityContRepresentation m 0) p hp t₀,
              associatedVectorFiberMk hP (complexSpinParityContRepresentation m 1) p hp s₁ ⊗ₜ[ℂ]
                associatedVectorFiberMk hP (complexSpinParityContRepresentation m 1) p hp t₁)).val =
            ExteriorAlgebra.map (S.complexificationFrame p b hp).toLinearMap
              (complexSpinorDoublingExteriorEquiv m e
                (s₀.val ⊗ₜ[ℂ] t₀.val + s₁.val ⊗ₜ[ℂ] t₁.val))) ∧
        ∀ (b : B) (p : P) (hp : projection p = b)
          (s₁ t₁ : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin m))) 1)
          (s₀ t₀ : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (EuclideanSpace ℂ (Fin m))) 0),
          (d₁.linearEquiv b
            (associatedVectorFiberMk hP (complexSpinParityContRepresentation m 1) p hp s₁ ⊗ₜ[ℂ]
                associatedVectorFiberMk hP (complexSpinParityContRepresentation m 0) p hp t₀,
              associatedVectorFiberMk hP (complexSpinParityContRepresentation m 0) p hp s₀ ⊗ₜ[ℂ]
                associatedVectorFiberMk hP (complexSpinParityContRepresentation m 1) p hp t₁)).val =
            ExteriorAlgebra.map (S.complexificationFrame p b hp).toLinearMap
              (complexSpinorDoublingExteriorEquiv m e
                (s₁.val ⊗ₜ[ℂ] t₀.val + s₀.val ⊗ₜ[ℂ] t₁.val)) := by
  classical
  intro H Q
  let coordinates := exists_complexSpinorDoublingParity_equiv m e he
  let L₀ := coordinates.choose
  let L₁ := coordinates.choose_spec.choose
  have hL₀ := coordinates.choose_spec.choose_spec.1
  have hL₁ := coordinates.choose_spec.choose_spec.2
  let V := EuclideanSpace ℂ (Fin m)
  let W := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V)
  let A := SpinorBundle m hP
  let ρ := complexSpinContRepresentation m
  let σ := complexSpinParityContRepresentation m
  let rank : ∀ i, ComplexBundle.IsFiniteRank (H i) := isFiniteRank_halfSpinor (hP := hP)
  let := rank 0
  let := rank 1
  let split := spinorBundleParityIso m hP
  let i₀ : ComplexBundle.Hom (H 0) A := split.symm.toHom.comp
    (ComplexBundle.sumInl (E := H 0) (F := H 1))
  let i₁ : ComplexBundle.Hom (H 1) A := split.symm.toHom.comp
    (ComplexBundle.sumInr (E := H 0) (F := H 1))
  have hi₀ (b : B) (p : P) (hp : projection p = b) (s : W 0) :
      i₀.linearMap b (associatedVectorFiberMk hP (σ 0) p hp s) =
        associatedVectorFiberMk hP ρ p hp s.val :=
    (spinorBundleParityIso_symm_associated_mk hP b p hp).1 s
  have hi₁ (b : B) (p : P) (hp : projection p = b) (s : W 1) :
      i₁.linearMap b (associatedVectorFiberMk hP (σ 1) p hp s) =
        associatedVectorFiberMk hP ρ p hp s.val :=
    (spinorBundleParityIso_symm_associated_mk hP b p hp).2 s
  let exterior := S.exists_spinorTensor_exterior_iso e he
  let comparison := exterior.choose
  have hcomparison := exterior.choose_spec
  let even := exists_spinorTensor_exteriorParity_frame_iso S e comparison hcomparison
    0 0 1 1 (m : ZMod 2) i₀ i₀ i₁ i₁ hi₀ hi₀ hi₁ hi₁ L₀ hL₀
  let odd := exists_spinorTensor_exteriorParity_frame_iso S e comparison hcomparison
    1 0 0 1 ((m : ZMod 2) + 1) i₁ i₀ i₀ i₁ hi₁ hi₀ hi₀ hi₁ L₁ hL₁
  exact ⟨even.choose, odd.choose, even.choose_spec,
    fun b p hp s₁ t₁ s₀ t₀ ↦ odd.choose_spec b p hp s₁ t₀ s₀ t₁⟩

end AtiyahSinger

/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.SpinorDoublingParitySymbol
public import LeanPool.AtiyahSinger.Geometry.SpinorParitySquare
public import LeanPool.AtiyahSinger.Topology.ComplexificationHermitianMetric
public import LeanPool.AtiyahSinger.Topology.ComplexificationProductMap
public import LeanPool.AtiyahSinger.Topology.ComplexificationTensorPullback
public import LeanPool.AtiyahSinger.Topology.ExteriorParityThomClass
public import LeanPool.AtiyahSinger.Topology.HermitianSupportedThom
public import LeanPool.AtiyahSinger.Topology.SkewExternalProduct
public import LeanPool.AtiyahSinger.Topology.SpinorTensorExteriorParity
public import LeanPool.AtiyahSinger.Topology.ThomTensorReassociation

/-!
# The supported self-tensor identity of the original spin symbol

Public module ID: M2177.

The actual real/imaginary proper map restricts the external square to one base.
The corrected doubling isomorphism identifies its actual symbol with exterior
Clifford multiplication, with the prescribed parity shift. All tensor factors,
zero controls and metrics are retained through these comparisons.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped TensorProduct


private theorem congr_pullback_boundary
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : X → Type*} [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [TopologicalSpace (TotalSpace Unit A)] [∀ x, AddCommGroup (B x)]
    [∀ x, Module ℂ (B x)] [TopologicalSpace (TotalSpace Unit B)]
    {G H : Y → Type*} [∀ y, AddCommGroup (G y)] [∀ y, Module ℂ (G y)]
    [TopologicalSpace (TotalSpace Unit G)] [∀ y, AddCommGroup (H y)]
    [∀ y, Module ℂ (H y)] [TopologicalSpace (TotalSpace Unit H)]
    (a : CompactSupportTriple A B) (f : C(Y, X)) (hf : IsProperMap f)
    (i : Iso ((f : Y → X) *ᵖ A) G) (j : Iso ((f : Y → X) *ᵖ B) H)
    (y : ((f ⁻¹' a.control)ᶜ : Set Y)) (v : G y) :
    ((a.pullback f hf).congr i j).boundary.linearEquiv y v =
      j.linearEquiv y (a.boundary.linearEquiv ⟨f y, y.property⟩
        ((i.linearEquiv y).symm v)) := by
  refine (CompactSupportTriple.congr_apply (a.pullback f hf) i j y v).trans ?_
  exact congrArg (j.linearEquiv y) (RelativeTriple.pullback_apply a.boundary f y _)


private theorem congr_pullback_class
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y]
    {A B : X → Type*} [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [TopologicalSpace (TotalSpace Unit A)] [∀ x, AddCommGroup (B x)]
    [∀ x, Module ℂ (B x)] [TopologicalSpace (TotalSpace Unit B)]
    {G H : Y → Type*} [∀ y, AddCommGroup (G y)] [∀ y, Module ℂ (G y)]
    [TopologicalSpace (TotalSpace Unit G)] [∀ y, AddCommGroup (H y)]
    [∀ y, Module ℂ (H y)] [TopologicalSpace (TotalSpace Unit H)]
    [IsFiniteRank A] [IsFiniteRank B] [IsFiniteRank G] [IsFiniteRank H]
    (a : CompactSupportTriple A B) (f : C(Y, X)) (hf : IsProperMap f)
    (i : Iso ((f : Y → X) *ᵖ A) G) (j : Iso ((f : Y → X) *ᵖ B) H) :
    letI := isFiniteRank_pullback (E := A) f
    letI := isFiniteRank_pullback (E := B) f
    ((a.pullback f hf).congr i j).compactSupportClass =
      compactSupportKZeroPullback f hf a.compactSupportClass := by
  let := isFiniteRank_pullback (E := A) f
  let := isFiniteRank_pullback (E := B) f
  exact (CompactSupportTriple.compactSupportClass_congr (a.pullback f hf) i j).trans
    (CompactSupportTriple.compactSupportClass_pullback a f hf)

attribute [local instance] spinGroupTopology spinGroup_isTopologicalGroup
  orientedOrthogonalFrameTopology exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal
  tensorTopology isFiniteRank_tensor sumTopology isFiniteRank_sum isFiniteRank_pullback
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity
  t2Space_totalSpace locallyCompactSpace_totalSpace


-- Normalize the pulled-back exterior metrics and support maps in this comparison.
private theorem exteriorParity_class_eq_supportedThom
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : X → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    (h₀ hV : ContinuousHermitianMetric E) (m : ℕ) :
    letI : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h₀.toCore x).toNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
      InnerProductSpace.ofCore (h₀.toCore x).toCore
    let p : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
    let P (i : ZMod 2) : X → Type _ := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
    ∀ (a : CompactSupportTriple (p *ᵖ (P (m : ZMod 2))) (p *ᵖ (P ((m : ZMod 2) + 1))))
      (_hcontrol : a.control = {z | z.snd = 0})
      (_hsymbol : ∀ (z : (a.controlᶜ : Set (TotalSpace Unit E))) v,
        a.boundary.linearEquiv z v = cliffordSymbolParity z.val.snd (m : ZMod 2) v),
      a.compactSupportClass = (-1 : ℤ) ^ m • hV.supportedThomHom
        ((compactSupportKZeroCompactEquiv X).symm
          (AtiyahSinger.kZeroClass C(X, ℂ) (IdempotentMatrix.identity C(X, ℂ) 1))) := by
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h₀.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
    InnerProductSpace.ofCore (h₀.toCore x).toCore
  dsimp only
  intro a hcontrol hsymbol
  let p : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
  let oneK := AtiyahSinger.kZeroClass C(X, ℂ) (IdempotentMatrix.identity C(X, ℂ) 1)
  have hsign : (if (m : ZMod 2) = 0 then (1 : ℤ) else -1) = (-1 : ℤ) ^ m := by
    simp only [ZMod.natCast_eq_zero_iff_even, neg_one_pow_eq_ite]
  have hparity := compactSupportClass_exteriorParity E h₀.continuous_pairing
    (m : ZMod 2) a hcontrol hsymbol
  have hunit : h₀.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm oneK) =
      exteriorThomClass E h₀.continuous_pairing := by
    change ComplexBundle.supportedThomHom E h₀.continuous_pairing _ = _
    rw [supportedThomHom_compact, AddMonoidHom.comp_apply]
    rw [show (compactSupportKZeroCompactEquiv X).toAddMonoidHom
      ((compactSupportKZeroCompactEquiv X).symm oneK) = oneK from
        (compactSupportKZeroCompactEquiv X).apply_symm_apply oneK]
    exact complexKZeroCompactSupportAction_one p _
  have hmetric : h₀.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm oneK) =
      hV.supportedThomHom ((compactSupportKZeroCompactEquiv X).symm oneK) :=
    congrArg (fun f : CompactSupportKZero X →+ CompactSupportKZero (TotalSpace Unit E) ↦
      f ((compactSupportKZeroCompactEquiv X).symm oneK))
        (ContinuousHermitianMetric.supportedThomHom_eq h₀ hV)
  exact hparity.trans
    ((congrArg (fun z : ℤ ↦ z • exteriorThomClass E h₀.continuous_pairing) hsign).trans
      (congrArg (fun z : CompactSupportKZero (TotalSpace Unit E) ↦ (-1 : ℤ) ^ m • z)
        (hunit.symm.trans hmetric)))

private theorem pullback_compactSupportClass_eq_supportedThom
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {G H : Y → Type*} [∀ y, AddCommGroup (G y)] [∀ y, Module ℂ (G y)]
    [TopologicalSpace (TotalSpace Unit G)] [IsFiniteRank G]
    [∀ y, AddCommGroup (H y)] [∀ y, Module ℂ (H y)]
    [TopologicalSpace (TotalSpace Unit H)] [IsFiniteRank H]
    (E : X → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    (h₀ hV : ContinuousHermitianMetric E) (m : ℕ)
    (k : CompactSupportTriple G H) (f : C(TotalSpace Unit E, Y)) (hf : IsProperMap f)
    (originalClass : CompactSupportKZero Y) (hclass : k.compactSupportClass = originalClass) :
    letI : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h₀.toCore x).toNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦
      InnerProductSpace.ofCore (h₀.toCore x).toCore
    let p : C(TotalSpace Unit E, X) := ⟨π Unit E, continuous_proj⟩
    let P (i : ZMod 2) : X → Type _ := fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) i
    ∀ (i : Iso (f *ᵖ G) (p *ᵖ (P (m : ZMod 2))))
      (j : Iso (f *ᵖ H) (p *ᵖ (P ((m : ZMod 2) + 1)))),
      ∀ (control : Set Y), k.control = control → f ⁻¹' control = {z | z.snd = 0} →
      (∀ (z : ((f ⁻¹' k.control)ᶜ : Set (TotalSpace Unit E))) (u : G (f z)),
        j.linearEquiv z (k.boundary.linearEquiv ⟨f z, z.property⟩ u) =
          cliffordSymbolParity z.val.snd (m : ZMod 2) (i.linearEquiv z u)) →
      compactSupportKZeroPullback f hf originalClass = (-1 : ℤ) ^ m • hV.supportedThomHom
        ((compactSupportKZeroCompactEquiv X).symm
          (AtiyahSinger.kZeroClass C(X, ℂ) (IdempotentMatrix.identity C(X, ℂ) 1))) := by
  let : ∀ x, NormedAddCommGroup (E x) := fun x ↦ (h₀.toCore x).toNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := fun x ↦ InnerProductSpace.ofCore (h₀.toCore x).toCore
  intro p P i j control hcontrol hzero hsymbol
  let a := (k.pullback f hf).congr i j
  have hboundary (z : (a.controlᶜ : Set (TotalSpace Unit E))) v :
      a.boundary.linearEquiv z v = cliffordSymbolParity z.val.snd (m : ZMod 2) v := by
    refine (congr_pullback_boundary k f hf i j z v).trans ?_
    exact (hsymbol z ((i.linearEquiv z).symm v)).trans
      (congrArg (cliffordSymbolParity z.val.snd (m : ZMod 2))
        ((i.linearEquiv z).apply_symm_apply v))
  exact (congrArg (compactSupportKZeroPullback f hf) hclass).symm.trans
    ((congr_pullback_class k f hf i j).symm.trans
      (exteriorParity_class_eq_supportedThom E h₀ hV m a
        ((congrArg (fun t : Set Y ↦ f ⁻¹' t) hcontrol).trans hzero) hboundary))

private def HasSignedTensorProductBoundaryComparison
    {X : Type*} [TopologicalSpace X]
    (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (E : X → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace R E)] [FiberBundle R E] [VectorBundle ℝ R E]
    [IsContinuousRiemannianBundle R E]
    (H : ZMod 2 → X → Type*) [∀ i x, AddCommGroup (H i x)] [∀ i x, Module ℂ (H i x)]
    [∀ i, TopologicalSpace (TotalSpace Unit (H i))]
    (m : ℕ)
    (c : ∀ b, E b → H 0 b →ₗ[ℂ] H 1 b) (c' : ∀ b, E b → H 1 b →ₗ[ℂ] H 0 b) : Prop :=
    letI := complexificationTopology R E
    letI := isFiniteRank_complexification R E
    let C (b : X) := ℂ ⊗[ℝ] E b
    let P (i : ZMod 2) : X → Type _ := fun b ↦
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (C b)) i
    letI (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (P i)) :=
      exteriorParityTopology (E := C) i
    let TE := TotalSpace R E
    let TC := TotalSpace Unit C
    let p : C(TE, X) := ⟨π R E, FiberBundle.continuous_proj R E⟩
    let A := p *ᵖ (H 0)
    let F := p *ᵖ (H 1)
    let p₁ : C(TE × TE, TE) := ContinuousMap.fst
    let p₂ : C(TE × TE, TE) := ContinuousMap.snd
    let Source := fun z ↦ ((p₁ *ᵖ A) z ⊗[ℂ] (p₂ *ᵖ A) z) × ((p₁ *ᵖ F) z ⊗[ℂ] (p₂ *ᵖ F) z)
    let Target := fun z ↦ ((p₁ *ᵖ F) z ⊗[ℂ] (p₂ *ᵖ A) z) × ((p₁ *ᵖ A) z ⊗[ℂ] (p₂ *ᵖ F) z)
    let Q : C(TC, TE × TE) := complexificationProductMap R E
    ∀ (k : CompactSupportTriple Source Target)
      (_hboundary : ∀ z : (k.controlᶜ : Set (TE × TE)),
        (k.boundary.linearEquiv z).toLinearMap =
          reciprocalTensorSymbol (c z.val.1.proj z.val.1.snd) (-c' z.val.1.proj z.val.1.snd)
            (c z.val.2.proj z.val.2.snd) (-c' z.val.2.proj z.val.2.snd))
      (d₀ : Iso (fun b ↦ (H 0 b ⊗[ℂ] H 0 b) × (H 1 b ⊗[ℂ] H 1 b))
        (P (m : ZMod 2)))
      (d₁ : Iso (fun b ↦ (H 1 b ⊗[ℂ] H 0 b) × (H 0 b ⊗[ℂ] H 1 b))
        (P ((m : ZMod 2) + 1))),
      (∀ (b : X) (v w : E b) (z : (H 0 b ⊗[ℂ] H 0 b) × (H 1 b ⊗[ℂ] H 1 b)),
        letI := (complexificationHermitianCore (E b)).toNormedAddCommGroup
        letI := InnerProductSpace.ofCore (complexificationHermitianCore (E b)).toCore
        d₁.linearEquiv b (reciprocalTensorSymbol (c b v) (-c' b v) (c b w) (-c' b w) z) =
          cliffordSymbolParity ((1 : ℂ) ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] w) (m : ZMod 2)
            (d₀.linearEquiv b (z.1, -z.2))) →
      let h₀ := complexificationHermitianMetric (R := R) (E := E)
      letI : ∀ b, NormedAddCommGroup (C b) := fun b ↦ (h₀.toCore b).toNormedAddCommGroup
      letI : ∀ b, InnerProductSpace ℂ (C b) := fun b ↦ InnerProductSpace.ofCore (h₀.toCore b).toCore
      let pC : C(TC, X) := ⟨π Unit C, continuous_proj⟩
      ∃ (i : Iso (Q *ᵖ Source)
          (pC *ᵖ (P (m : ZMod 2))))
        (j : Iso (Q *ᵖ Target)
          (pC *ᵖ (P ((m : ZMod 2) + 1)))),
        ∀ (z : ((Q ⁻¹' k.control)ᶜ : Set TC)) (u : Source (Q z)),
          j.linearEquiv z (k.boundary.linearEquiv ⟨Q z, z.property⟩ u) =
            cliffordSymbolParity z.val.snd (m : ZMod 2) (i.linearEquiv z u)

private theorem exists_signedTensorProduct_boundaryComparison
    {X : Type*} [TopologicalSpace X]
    (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (E : X → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace R E)] [FiberBundle R E] [VectorBundle ℝ R E]
    [IsContinuousRiemannianBundle R E]
    (H : ZMod 2 → X → Type*) [∀ i x, AddCommGroup (H i x)] [∀ i x, Module ℂ (H i x)]
    [∀ i, TopologicalSpace (TotalSpace Unit (H i))] [∀ i, IsFiniteRank (H i)]
    (m : ℕ)
    (c : ∀ b, E b → H 0 b →ₗ[ℂ] H 1 b) (c' : ∀ b, E b → H 1 b →ₗ[ℂ] H 0 b) :
    HasSignedTensorProductBoundaryComparison R E H m c c' := by
  delta HasSignedTensorProductBoundaryComparison
  classical
  let := complexificationTopology R E
  let := isFiniteRank_complexification R E
  let := exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) (m : ZMod 2)
  let := exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) ((m : ZMod 2) + 1)
  intro C P TE TC p A F p₁ p₂ Source Target Q k hboundary d₀ d₁ hd h₀
  let comparison := Classical.choice (exists_signedComplexificationTensorComparison R E H d₀ d₁)
  let I₀ := comparison.val.1
  let I₁ := comparison.val.2
  have hI₀ := comparison.property.1
  have hI₁ := comparison.property.2
  let : ∀ b, NormedAddCommGroup (C b) := fun b ↦ (h₀.toCore b).toNormedAddCommGroup
  let : ∀ b, InnerProductSpace ℂ (C b) := fun b ↦ InnerProductSpace.ofCore (h₀.toCore b).toCore
  intro pC
  refine ⟨I₀, I₁, ?_⟩
  intro z u
  refine (hI₁ z.val _).trans ?_
  let zQ : (k.controlᶜ : Set (TE × TE)) := ⟨Q z.val, z.property⟩
  have hkvalue := LinearMap.congr_fun (hboundary zQ) u
  change k.boundary.linearEquiv zQ u = _ at hkvalue
  refine (congrArg (d₁.linearEquiv z.val.proj) hkvalue).trans ?_
  let vR := (complexificationReIm (E z.val.proj) z.val.snd).1
  let vI := (complexificationReIm (E z.val.proj) z.val.snd).2
  refine (hd z.val.proj vR vI u).trans ?_
  have hvector : (1 : ℂ) ⊗ₜ[ℝ] vR + Complex.I ⊗ₜ[ℝ] vI = z.val.snd := by
    rw [← (complexificationReIm_properties (E z.val.proj)).2.1]
    exact (complexificationReIm (E z.val.proj)).symm_apply_apply z.val.snd
  exact (congrArg (fun ξ : C z.val.proj ↦ cliffordSymbolParity ξ (m : ZMod 2)
    (d₀.linearEquiv z.val.proj (u.1, -u.2))) hvector).trans
      (congrArg (cliffordSymbolParity z.val.snd (m : ZMod 2)) (hI₀ z.val u).symm)

private def HasSignedTensorProductClass
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (E : X → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace R E)] [FiberBundle R E] [VectorBundle ℝ R E]
    (H : ZMod 2 → X → Type*) [∀ i x, AddCommGroup (H i x)] [∀ i x, Module ℂ (H i x)]
    [∀ i, TopologicalSpace (TotalSpace Unit (H i))] [∀ i, IsFiniteRank (H i)]
    (m : ℕ)
    (c : ∀ b, E b → H 0 b →ₗ[ℂ] H 1 b) (c' : ∀ b, E b → H 1 b →ₗ[ℂ] H 0 b) : Prop :=
    letI := complexificationTopology R E
    letI := isFiniteRank_complexification R E
    let C (b : X) := ℂ ⊗[ℝ] E b
    let P (i : ZMod 2) : X → Type _ := fun b ↦
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (C b)) i
    letI (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (P i)) :=
      exteriorParityTopology (E := C) i
    let TE := TotalSpace R E
    let TC := TotalSpace Unit C
    let p : C(TE, X) := ⟨π R E, FiberBundle.continuous_proj R E⟩
    let A := p *ᵖ (H 0)
    let F := p *ᵖ (H 1)
    let p₁ : C(TE × TE, TE) := ContinuousMap.fst
    let p₂ : C(TE × TE, TE) := ContinuousMap.snd
    let Source := fun z ↦ ((p₁ *ᵖ A) z ⊗[ℂ] (p₂ *ᵖ A) z) × ((p₁ *ᵖ F) z ⊗[ℂ] (p₂ *ᵖ F) z)
    let Target := fun z ↦ ((p₁ *ᵖ F) z ⊗[ℂ] (p₂ *ᵖ A) z) × ((p₁ *ᵖ A) z ⊗[ℂ] (p₂ *ᵖ F) z)
    let Q : C(TC, TE × TE) := complexificationProductMap R E
    ∀ (k : CompactSupportTriple Source Target)
      (_hboundary : ∀ z : (k.controlᶜ : Set (TE × TE)),
        (k.boundary.linearEquiv z).toLinearMap =
          reciprocalTensorSymbol (c z.val.1.proj z.val.1.snd) (-c' z.val.1.proj z.val.1.snd)
            (c z.val.2.proj z.val.2.snd) (-c' z.val.2.proj z.val.2.snd))
      (originalClass : CompactSupportKZero (TE × TE))
      (_hclass : k.compactSupportClass = originalClass)
      (control : Set (TE × TE)) (_hk : k.control = control)
      (_hzero : Q ⁻¹' control = {z | z.snd = 0})
      (hV : ContinuousHermitianMetric C)
      (d₀ : Iso (fun b ↦ (H 0 b ⊗[ℂ] H 0 b) × (H 1 b ⊗[ℂ] H 1 b))
        (P (m : ZMod 2)))
      (d₁ : Iso (fun b ↦ (H 1 b ⊗[ℂ] H 0 b) × (H 0 b ⊗[ℂ] H 1 b))
        (P ((m : ZMod 2) + 1))),
      (∀ (b : X) (v w : E b) (z : (H 0 b ⊗[ℂ] H 0 b) × (H 1 b ⊗[ℂ] H 1 b)),
        letI := (complexificationHermitianCore (E b)).toNormedAddCommGroup
        letI := InnerProductSpace.ofCore (complexificationHermitianCore (E b)).toCore
        d₁.linearEquiv b (reciprocalTensorSymbol (c b v) (-c' b v) (c b w) (-c' b w) z) =
          cliffordSymbolParity ((1 : ℂ) ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] w) (m : ZMod 2)
            (d₀.linearEquiv b (z.1, -z.2))) →
      compactSupportKZeroPullback Q (isProperMap_complexificationProductMap R E) originalClass =
        (-1 : ℤ) ^ m • hV.supportedThomHom
          ((compactSupportKZeroCompactEquiv X).symm
            (AtiyahSinger.kZeroClass C(X, ℂ) (IdempotentMatrix.identity C(X, ℂ) 1)))

private theorem signedTensorProduct_class_eq_supportedThom
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (E : X → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace R E)] [FiberBundle R E] [VectorBundle ℝ R E]
    [IsContinuousRiemannianBundle R E]
    (H : ZMod 2 → X → Type*) [∀ i x, AddCommGroup (H i x)] [∀ i x, Module ℂ (H i x)]
    [∀ i, TopologicalSpace (TotalSpace Unit (H i))] [∀ i, IsFiniteRank (H i)]
    (m : ℕ)
    (c : ∀ b, E b → H 0 b →ₗ[ℂ] H 1 b) (c' : ∀ b, E b → H 1 b →ₗ[ℂ] H 0 b) :
    HasSignedTensorProductClass R E H m c c' := by
  delta HasSignedTensorProductClass
  classical
  let := complexificationTopology R E
  let := isFiniteRank_complexification R E
  let := exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) (m : ZMod 2)
  let := exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) ((m : ZMod 2) + 1)
  intro C P TE TC p A F p₁ p₂ Source Target Q k hboundary originalClass hclass
    control hk hzero hV d₀ d₁ hd
  let h₀ := complexificationHermitianMetric (R := R) (E := E)
  have comparison := exists_signedTensorProduct_boundaryComparison R E H m c c'
    k hboundary d₀ d₁ hd
  let I₀ := comparison.choose
  let I₁ := comparison.choose_spec.choose
  have hboundaryComparison := comparison.choose_spec.choose_spec
  let : ∀ b, NormedAddCommGroup (C b) := fun b ↦ (h₀.toCore b).toNormedAddCommGroup
  let : ∀ b, InnerProductSpace ℂ (C b) := fun b ↦ InnerProductSpace.ofCore (h₀.toCore b).toCore
  exact pullback_compactSupportClass_eq_supportedThom C h₀ hV m k Q
    (isProperMap_complexificationProductMap R E) originalClass hclass I₀ I₁ control hk hzero
    hboundaryComparison

private theorem reciprocalTensorSymbol_of_eq_maps
    {A₀ A₁ B₀ B₁ : Type*}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup B₁] [Module ℂ B₁]
    {a₀ a₁ : A₀ →ₗ[ℂ] A₁} {a₀' a₁' : A₁ →ₗ[ℂ] A₀}
    {b₀ b₁ : B₀ →ₗ[ℂ] B₁} {b₀' b₁' : B₁ →ₗ[ℂ] B₀}
    (ha : a₀ = a₁) (ha' : a₀' = a₁') (hb : b₀ = b₁) (hb' : b₀' = b₁') :
    reciprocalTensorSymbol a₀ (-a₀') b₀ (-b₀') = reciprocalTensorSymbol a₁ (-a₁') b₁ (-b₁') := by
  rw [ha, ha', hb, hb']

private theorem skewExternalProduct_boundary_of_maps
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {A F : Y → Type*} [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
    [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    {a : CompactSupportTriple A F} {cHom : Hom A F} {dHom : Hom F A}
    (product : SkewExternalProduct a a cHom dHom cHom dHom)
    (c : ∀ z, A z →ₗ[ℂ] F z) (d : ∀ z, F z →ₗ[ℂ] A z)
    (hc : ∀ z, cHom.linearMap z = c z) (hd : ∀ z, dHom.linearMap z = d z)
    (z : (product.triple.controlᶜ : Set (Y × Y))) :
    (product.triple.boundary.linearEquiv z).toLinearMap =
      reciprocalTensorSymbol (c z.val.1) (-d z.val.1) (c z.val.2) (-d z.val.2) := by
  exact (product.boundary z).trans (reciprocalTensorSymbol_of_eq_maps
    (hc z.val.1) (hd z.val.1) (hc z.val.2) (hd z.val.2))

private theorem signedTensorProduct_class_eq_supportedThom_of_square
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (E : X → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace R E)] [FiberBundle R E] [VectorBundle ℝ R E]
    [IsContinuousRiemannianBundle R E]
    (H : ZMod 2 → X → Type*) [∀ i x, AddCommGroup (H i x)] [∀ i x, Module ℂ (H i x)]
    [∀ i, TopologicalSpace (TotalSpace Unit (H i))] [∀ i, IsFiniteRank (H i)]
    (m : ℕ)
    (c : ∀ b, E b → H 0 b →ₗ[ℂ] H 1 b) (c' : ∀ b, E b → H 1 b →ₗ[ℂ] H 0 b) :
    letI := complexificationTopology R E
    letI := isFiniteRank_complexification R E
    let C (b : X) := ℂ ⊗[ℝ] E b
    let P (i : ZMod 2) : X → Type _ := fun b ↦
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (C b)) i
    letI (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (P i)) :=
      exteriorParityTopology (E := C) i
    let TE := TotalSpace R E
    let p : C(TE, X) := ⟨π R E, FiberBundle.continuous_proj R E⟩
    let A := p *ᵖ (H 0)
    let F := p *ᵖ (H 1)
    ∀ (a : CompactSupportTriple A F) (cHom : Hom A F) (dHom : Hom F A)
      (_product : SkewExternalProduct a a cHom dHom cHom dHom),
      (∀ z : TE, cHom.linearMap z = c z.proj z.snd) →
      (∀ z : TE, dHom.linearMap z = c' z.proj z.snd) →
      (complexificationProductMap R E) ⁻¹' (a.control ×ˢ a.control) = {z | z.snd = 0} →
      ∀ (hV : ContinuousHermitianMetric C)
        (d₀ : Iso (fun b ↦ (H 0 b ⊗[ℂ] H 0 b) × (H 1 b ⊗[ℂ] H 1 b)) (P (m : ZMod 2)))
        (d₁ : Iso (fun b ↦ (H 1 b ⊗[ℂ] H 0 b) × (H 0 b ⊗[ℂ] H 1 b)) (P ((m : ZMod 2) + 1))),
        (∀ (b : X) (v w : E b) (z : (H 0 b ⊗[ℂ] H 0 b) × (H 1 b ⊗[ℂ] H 1 b)),
          letI := (complexificationHermitianCore (E b)).toNormedAddCommGroup
          letI := InnerProductSpace.ofCore (complexificationHermitianCore (E b)).toCore
          d₁.linearEquiv b (reciprocalTensorSymbol (c b v) (-c' b v) (c b w) (-c' b w) z) =
            cliffordSymbolParity ((1 : ℂ) ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] w) (m : ZMod 2)
              (d₀.linearEquiv b (z.1, -z.2))) →
        compactSupportKZeroPullback (complexificationProductMap R E)
          (isProperMap_complexificationProductMap R E)
          (compactSupportKZeroExternalProduct a.compactSupportClass a.compactSupportClass) =
          (-1 : ℤ) ^ m • hV.supportedThomHom
            ((compactSupportKZeroCompactEquiv X).symm
              (AtiyahSinger.kZeroClass C(X, ℂ) (IdempotentMatrix.identity C(X, ℂ) 1))) := by
  let := complexificationTopology R E
  let := isFiniteRank_complexification R E
  let := exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) (m : ZMod 2)
  let := exteriorParityTopology (E := fun b ↦ ℂ ⊗[ℝ] E b) ((m : ZMod 2) + 1)
  intro C P TE p A F a cHom dHom product hc hd hzero hV d₀ d₁ hformula
  have comparison := signedTensorProduct_class_eq_supportedThom R E H m c c'
  have hboundary := skewExternalProduct_boundary_of_maps product
    (fun z : TE ↦ c z.proj z.snd) (fun z : TE ↦ c' z.proj z.snd) hc hd
  exact comparison product.triple hboundary _ product.class_eq _ product.control hzero
    hV d₀ d₁ hformula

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

local notation "RealModel" => EuclideanSpace ℝ (Fin (2 * m))
local notation "SpinPlus" => HalfSpinorBundle m hP (0 : ZMod 2)
local notation "SpinMinus" => HalfSpinorBundle m hP (1 : ZMod 2)
local notation "VectorProjection" => (π RealModel E)
local notation "ZeroSet" => Set.range (zeroSection RealModel E)

variable [CompactSpace B] [T2Space B]

-- Normalize both spinor tensor bundles and the same complexification Thom map.

private theorem skew_square_of_fiber_values {A F : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup F] [Module ℂ F]
    (c : A →ₗ[ℂ] F) (d : F →ₗ[ℂ] A) (r : ℝ)
    (hc : ∀ v, d (c v) = -(r : ℂ) • v) (hd : ∀ v, c (d v) = -(r : ℂ) • v) :
    d.comp c = -(r : ℂ) • LinearMap.id ∧ c.comp d = -(r : ℂ) • LinearMap.id :=
  ⟨LinearMap.ext hc, LinearMap.ext hd⟩

private theorem exists_skewExternalSquare
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {A F : X → Type*} [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (a : CompactSupportTriple A F) (c : Hom A F) (d : Hom F A) (r : X → ℝ)
    (hc : ∀ z : (a.controlᶜ : Set X),
      (a.boundary.linearEquiv z).toLinearMap = c.linearMap z.val)
    (hsq : ∀ z, (d.linearMap z).comp (c.linearMap z) = -(r z : ℂ) • LinearMap.id ∧
      (c.linearMap z).comp (d.linearMap z) = -(r z : ℂ) • LinearMap.id)
    (hnonneg : ∀ z, 0 ≤ r z) (hpos : ∀ z, z ∉ a.control → 0 < r z) :
    Nonempty (SkewExternalProduct a a c d c d) :=
  a.exists_skewExternalProduct a c d c d r r hc hc hsq hsq hnonneg hnonneg hpos hpos

omit [CompactSpace B] [T2Space B] in
private theorem TopologicalSpinStructure.cliffordParity_skewSquare
    (S : TopologicalSpinStructure m E o hm hP) (b : B) (w : E b) :
    let c := S.cliffordParity b w 0
    let d := S.cliffordParity b w 1
    d.comp c = -((‖w‖ ^ 2 : ℝ) : ℂ) • LinearMap.id ∧
      c.comp d = -((‖w‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  refine skew_square_of_fiber_values (S.cliffordParity b w 0) (S.cliffordParity b w 1)
    (‖w‖ ^ 2) ?_ ?_
  · intro v
    exact (S.cliffordParity_one_zero b w v).trans
      (congrArg (fun s : ℂ ↦ -s • v) (Complex.ofReal_pow ‖w‖ 2).symm)
  · intro v
    exact (S.cliffordParity_zero_one b w v).trans
      (congrArg (fun s : ℂ ↦ -s • v) (Complex.ofReal_pow ‖w‖ 2).symm)

private theorem TopologicalSpinStructure.exists_spinorSymbol_skewExternalSquare
    (S : TopologicalSpinStructure m E o hm hP) :
    letI (i : ZMod 2) : IsFiniteRank (HalfSpinorBundle m hP i) :=
      isFiniteRank_associatedVector hP (complexSpinParityContRepresentation m i)
        (continuous_complexSpinParityRepresentation m i)
    let πE : C(TotalSpace RealModel E, B) :=
      ⟨VectorProjection, FiberBundle.continuous_proj RealModel E⟩
    letI := isFiniteRank_pullback (E := SpinPlus) πE
    letI := isFiniteRank_pullback (E := SpinMinus) πE
    let a := S.spinorSymbolTriple
    let c := S.cliffordParityHom 0
    let c' := S.cliffordParityHom 1
    Nonempty (SkewExternalProduct (E₀ := πE *ᵖ SpinPlus) (E₁ := πE *ᵖ SpinMinus)
      (F₀ := πE *ᵖ SpinPlus) (F₁ := πE *ᵖ SpinMinus) a a c c' c c') := by
  let H := HalfSpinorBundle m hP
  let TE := TotalSpace RealModel E
  let (i : ZMod 2) := isFiniteRank_associatedVector hP (complexSpinParityContRepresentation m i)
    (continuous_complexSpinParityRepresentation m i)
  let πE : C(TE, B) := ⟨VectorProjection, FiberBundle.continuous_proj RealModel E⟩
  let A := πE *ᵖ (H 0)
  let F := πE *ᵖ (H 1)
  let := isFiniteRank_pullback (E := H 0) πE
  let := isFiniteRank_pullback (E := H 1) πE
  let a := S.spinorSymbolTriple
  let c := S.cliffordParityHom 0
  let c' := S.cliffordParityHom 1
  let r (z : TE) : ℝ := ‖z.snd‖ ^ 2
  have hpos (z : TE) (hz : z ∉ a.control) : 0 < r z := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro hzero
    apply hz
    refine ⟨z.proj, ?_⟩
    change TotalSpace.mk z.proj 0 = z
    rw [← hzero]
  exact exists_skewExternalSquare (A := A) (F := F) a c c' r (fun _ ↦ rfl)
    (fun z ↦ S.cliffordParity_skewSquare z.proj z.snd) (fun z ↦ sq_nonneg ‖z.snd‖) hpos

omit [T2Space B] in
private theorem spinorProduct_control_preimage
    (S : TopologicalSpinStructure m E o hm hP) :
    letI := complexificationTopology RealModel E
    (complexificationProductMap RealModel E) ⁻¹'
      (S.spinorSymbolTriple.control ×ˢ S.spinorSymbolTriple.control) =
        {z : TotalSpace Unit (fun b ↦ ℂ ⊗[ℝ] E b) | z.snd = 0} := by
  let TE := TotalSpace RealModel E
  let Q := complexificationProductMap RealModel E
  have hzero (z : TE) : z ∈ S.spinorSymbolTriple.control ↔ z.snd = 0 := by
    constructor
    · rintro ⟨b, rfl⟩
      rfl
    · intro hz
      refine ⟨z.proj, ?_⟩
      change TotalSpace.mk z.proj 0 = z
      rw [← hz]
  ext z
  change (Q z).1 ∈ S.spinorSymbolTriple.control ∧
    (Q z).2 ∈ S.spinorSymbolTriple.control ↔ z.snd = 0
  rw [hzero, hzero]
  change (complexificationReIm (E z.proj) z.snd).1 = 0 ∧
    (complexificationReIm (E z.proj) z.snd).2 = 0 ↔ z.snd = 0
  constructor
  · intro hz
    apply (complexificationReIm (E z.proj)).injective
    rw [map_zero]
    exact Prod.ext hz.1 hz.2
  · intro hz
    rw [hz, map_zero]
    exact ⟨rfl, rfl⟩

private structure SpinorComparisonPair (Even Odd : Type*) (compatible : Even → Odd → Prop) where
  even : Even
  odd : Odd
  formula : compatible even odd

private def spinorComparisonPairOfExists {Even Odd : Type*} {compatible : Even → Odd → Prop}
    (data : ∃ even odd, compatible even odd) : SpinorComparisonPair Even Odd compatible := by
  let even := data.choose
  have oddData := data.choose_spec
  exact ⟨even, oddData.choose, oddData.choose_spec⟩

private def TopologicalSpinStructure.spinorDoublingExteriorParityModel
    (S : TopologicalSpinStructure m E o hm hP) :=
  let duality := exists_complexSpinor_invariantDuality m
  spinorComparisonPairOfExists
    (S.exists_spinorTensor_exteriorParity_symbol_iso duality.choose duality.choose_spec)

-- Human-verified.
-- - The Chern character of the Spin Thom class with the same orientation. The review covers the
--   theorem statement and its documented mathematical correspondence.
/-- The actual supported self-tensor spin symbol is the signed exterior Thom class. -/
theorem TopologicalSpinStructure.spinorThomClass_self_product
    (S : TopologicalSpinStructure m E o hm hP)
    (hV : letI := complexificationTopology RealModel E
      ContinuousHermitianMetric (fun b ↦ ℂ ⊗[ℝ] E b)) :
    letI := complexificationTopology RealModel E
    letI := isFiniteRank_complexification RealModel E
    compactSupportKZeroPullback (complexificationProductMap RealModel E)
        (isProperMap_complexificationProductMap RealModel E)
        (compactSupportKZeroExternalProduct S.spinorThomClass S.spinorThomClass) =
      (-1 : ℤ) ^ m • hV.supportedThomHom
        ((compactSupportKZeroCompactEquiv B).symm
          (AtiyahSinger.kZeroClass C(B, ℂ) (IdempotentMatrix.identity C(B, ℂ) 1))) := by
  classical
  let H := HalfSpinorBundle m hP
  let := complexificationTopology RealModel E
  let := isFiniteRank_complexification RealModel E
  let (i : ZMod 2) := isFiniteRank_associatedVector hP (complexSpinParityContRepresentation m i)
    (continuous_complexSpinParityRepresentation m i)
  have comparison := signedTensorProduct_class_eq_supportedThom_of_square RealModel E H m
    (fun b v ↦ S.cliffordParity b v 0) (fun b v ↦ S.cliffordParity b v 1)
  let product := Classical.choice S.exists_spinorSymbol_skewExternalSquare
  let exterior := S.spinorDoublingExteriorParityModel
  exact comparison S.spinorSymbolTriple (S.cliffordParityHom 0) (S.cliffordParityHom 1)
    product (fun _ ↦ rfl) (fun _ ↦ rfl) (spinorProduct_control_preimage S)
    hV exterior.even exterior.odd exterior.formula

end AtiyahSinger

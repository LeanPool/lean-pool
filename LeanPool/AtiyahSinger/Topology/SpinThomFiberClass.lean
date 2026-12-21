/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.SpinCliffordSymbol
public import LeanPool.AtiyahSinger.Topology.ExteriorBott
public import LeanPool.AtiyahSinger.Topology.SpinorThomClass

/-!
# The original spin Thom class in a specified fiber frame

Public module ID: M2173.

Restriction to a single original fiber, followed by the specified principal
spin frame, is exactly the original exterior Bott class. The same principal
point supplies both parity coordinates and the Clifford symbol comparison.
This explicit equality fixes the supported generator for the degree-zero
spin characteristic normalization.

Source: SG Appendix C.3 and III.12, using the fixed interleaved coordinate
convention of the original spinor representation.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle

attribute [local instance] spinGroupTopology spinGroup_isTopologicalGroup
  orientedOrthogonalFrameTopology exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace
  associatedVectorFiberAddCommGroup associatedVectorFiberModule associatedVectorTotalTopology
  t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal

private theorem exists_constant_associated_pullback_iso
    {G B P Y Z W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction Gᵐᵒᵖ P] [ContinuousSMul Gᵐᵒᵖ P]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {projection : P → B} (hP : IsPrincipalBundle G projection)
    (ρ : ContRepresentation ℂ G W) (hρ : Continuous (fun z : G × W ↦ ρ z.1 z.2))
    (p : P) (b : B) (hp : projection p = b) (f : C(Z, B)) (g : C(Y, Z))
    (hfg : ∀ y, f (g y) = b) :
    let T := Bundle.Trivial Y W
    let Q := AssociatedVectorFiber hP ρ
    letI := modelTopology W T
    ∃ e : Iso T (g *ᵖ (f *ᵖ Q)),
      ∀ y v, e.linearEquiv y v =
        associatedVectorFiberMk hP ρ p (hp.trans (hfg y).symm) v := by
  let T := Bundle.Trivial Y W
  let Q := AssociatedVectorFiber hP ρ
  let A := f *ᵖ Q
  let := isFiniteRank_associatedVector hP ρ hρ
  let := isFiniteRank_pullback (E := Q) f
  let := isFiniteRank_pullback (E := A) g
  let := modelTopology W T
  let := isFiniteRank_model W T
  let L (y : Y) := associatedVectorFiberMkLinearEquiv hP ρ p (hp.trans (hfg y).symm)
  let coordinates : Hom T (g *ᵖ A) :=
    { linearMap := fun y ↦ (L y).toLinearMap
      continuous_total := by
        let t := (unitTotalHomeomorph W T).trans (Bundle.Trivial.homeomorphProd Y W)
        have hz : Continuous (fun z : TotalSpace Unit T ↦ z.proj) := t.continuous.fst
        have hv : Continuous (fun z : TotalSpace Unit T ↦ z.snd) := t.continuous.snd
        have hmk : Continuous (fun z : TotalSpace Unit T ↦
            (⟨f (g z.proj), L z.proj z.snd⟩ : TotalSpace Unit Q)) := by
          apply (associatedVectorTotalHomeomorph hP ρ).isInducing.continuous_iff.mpr
          exact continuous_quot_mk.comp (continuous_const.prodMk hv)
        apply (inducing_pullbackTotalSpaceEmbedding Unit A g).continuous_iff.mpr
        apply hz.prodMk
        apply (inducing_pullbackTotalSpaceEmbedding Unit Q f).continuous_iff.mpr
        exact (g.continuous.comp hz).prodMk hmk }
  exact ⟨coordinates.toIso (fun y ↦ (L y).bijective), fun _ _ ↦ rfl⟩

namespace ComplexBundle

/-- A boundary comparison with the native proper pullback identifies compact support classes. -/
theorem CompactSupportTriple.compactSupportClass_eq_pullback_of_boundary
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    {E F : X → Type*} {A B : Y → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ y, AddCommGroup (A y)] [∀ y, Module ℂ (A y)]
    [∀ y, AddCommGroup (B y)] [∀ y, Module ℂ (B y)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
    [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]
    (a : CompactSupportTriple E F) (b : CompactSupportTriple A B)
    (f : C(X, Y)) (hf : IsProperMap f)
    (u : Iso E (f *ᵖ A)) (v : Iso F (f *ᵖ B)) (hK : f ⁻¹' b.control ⊆ a.control)
    (h : ∀ (z : (a.controlᶜ : Set X)) (w : E z.val),
      v.linearEquiv z.val (a.boundary.linearEquiv z w) =
        b.boundary.linearEquiv ⟨f z.val, fun hz ↦ z.property (hK hz)⟩ (u.linearEquiv z.val w)) :
    a.compactSupportClass = compactSupportKZeroPullback f hf b.compactSupportClass := by
  let := isFiniteRank_pullback (E := A) f
  let := isFiniteRank_pullback (E := B) f
  rw [← b.compactSupportClass_pullback f hf]
  apply a.compactSupportClass_eq_of_boundary_restrictions (b.pullback f hf) u v
    a.control a.isCompact_control Set.Subset.rfl hK
  intro z w
  exact (h z w).trans (b.pullback_apply f hf
    ⟨z.val, fun hz ↦ z.property (hK hz)⟩ (u.linearEquiv z.val w)).symm

end ComplexBundle

variable {m : ℕ} {B P : Type*} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace B] [CompactSpace B] [T2Space B] [TopologicalSpace P]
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


private theorem preimage_zeroSection_range
    {X V W : Type*} {D : X → Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [∀ x, NormedAddCommGroup (D x)] [∀ x, NormedSpace ℝ (D x)]
    (b : X) (e : V ≃ₗᵢ[ℝ] D b) :
    (fun v ↦ (⟨b, e v⟩ : TotalSpace W D)) ⁻¹' Set.range (zeroSection W D) = ({0} : Set V) := by
  ext v
  change (⟨b, e v⟩ : TotalSpace W D) ∈ Set.range (zeroSection W D) ↔ v ∈ ({0} : Set V)
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hn := congrArg (fun z : TotalSpace W D ↦ ‖z.snd‖) hx
    apply norm_eq_zero.mp
    exact ((e.norm_map v).symm.trans hn.symm).trans norm_zero
  · intro hv
    refine ⟨b, ?_⟩
    simp only [hv, map_zero]
    rfl

-- Human-verified.
-- - The specified Bott class and the Spin Thom isomorphism. The review covers the theorem statement
--   and its documented mathematical correspondence.
/-- The supported spin class in the specified spin frame is exactly the exterior Bott class. -/
theorem TopologicalSpinStructure.spinorThomClass_pullback_frame
    (S : TopologicalSpinStructure m E o hm hP) (p : P) (b : B) (hp : projection p = b) :
    let R := EuclideanSpace ℝ (Fin (2 * m))
    let V := EuclideanSpace ℂ (Fin m)
    let e := (realSpinorCoordinateIsometry m).symm.trans (S.frame p b hp)
    let μ : C(V, TotalSpace R E) :=
      ⟨fun v ↦ ⟨b, e v⟩, (FiberBundle.continuous_totalSpaceMk R E b).comp e.continuous⟩
    compactSupportKZeroPullback μ
        ((FiberBundle.totalSpaceMk_isClosedEmbedding R E b).isProperMap.comp
          e.toHomeomorph.isProperMap) S.spinorThomClass = exteriorBottClass V := by
  classical
  let R := EuclideanSpace ℝ (Fin (2 * m))
  let V := EuclideanSpace ℂ (Fin m)
  let Z := TotalSpace R E
  let e := (realSpinorCoordinateIsometry m).symm.trans (S.frame p b hp)
  let μ : C(V, Z) := ⟨fun v ↦ ⟨b, e v⟩,
    (FiberBundle.continuous_totalSpaceMk R E b).comp e.continuous⟩
  have hμ : IsProperMap μ :=
    (FiberBundle.totalSpaceMk_isClosedEmbedding R E b).isProperMap.comp
      e.toHomeomorph.isProperMap
  let πE : C(Z, B) := ⟨π R E, FiberBundle.continuous_proj R E⟩
  let Parity (i : ZMod 2) : Type := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) i
  let Q (i : ZMod 2) := HalfSpinorBundle m hP i
  let T (i : ZMod 2) := Bundle.Trivial V (Parity i)
  let A (i : ZMod 2) := πE *ᵖ (Q i)
  let AP (i : ZMod 2) := μ *ᵖ (A i)
  let ρ (i : ZMod 2) := complexSpinParityContRepresentation m i
  let (i : ZMod 2) : IsFiniteRank (Q i) :=
    isFiniteRank_associatedVector hP (ρ i) (continuous_complexSpinParityRepresentation m i)
  let (i : ZMod 2) := modelTopology (Parity i) (T i)
  let (i : ZMod 2) := isFiniteRank_model (Parity i) (T i)
  let (i : ZMod 2) := isFiniteRank_pullback (E := Q i) πE
  let (i : ZMod 2) := isFiniteRank_pullback (E := A i) μ
  -- Both parity coordinates use the same original principal point.
  have hcoordinates (i : ZMod 2) : ∃ u : Iso (T i) (AP i),
      ∀ (y : V) (v : Parity i),
        u.linearEquiv y v = associatedVectorFiberMk hP (ρ i) p hp v :=
    exists_constant_associated_pullback_iso hP (ρ i)
      (continuous_complexSpinParityRepresentation m i) p b hp πE μ (fun _ ↦ rfl)
  choose u hu using hcoordinates
  let aB : CompactSupportTriple (T 0) (T 1) := exteriorBottTriple V
  have hcontrol : μ ⁻¹' S.spinorSymbolTriple.control = aB.control :=
    preimage_zeroSection_range b e
  change compactSupportKZeroPullback μ hμ S.spinorSymbolTriple.compactSupportClass =
    aB.compactSupportClass
  symm
  apply aB.compactSupportClass_eq_pullback_of_boundary S.spinorSymbolTriple μ hμ
    (u 0) (u 1) hcontrol.subset
  intro z v
  have h := S.cliffordParity_apply_frame_mk p b hp z.val 0 v
  have hsource := hu 1 z.val (aB.boundary.linearEquiv z v)
  have hrepresentative := congrArg (S.cliffordParity b (e z.val) 0) (hu 0 z.val v)
  exact hsource.trans (hrepresentative.trans h).symm

end AtiyahSinger

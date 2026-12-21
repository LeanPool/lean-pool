/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.AssociatedSupportKZero
public import LeanPool.AtiyahSinger.Topology.BundleThom
public import LeanPool.AtiyahSinger.Topology.OrthogonalFrameExteriorDescent
public import LeanPool.AtiyahSinger.Topology.SupportTripleTransport

/-!
# The exterior Bott class in orthogonal frame coordinates

Public module ID: M1979.

The original orthogonal equivariant exterior Bott class descends to exactly
the exterior Thom class of the actual scalar complexification. The returned
homeomorphism retains its original real and imaginary frame coordinates.
The original canonical Hermitian pairing intertwines wedge minus contraction;
no replacement class, orientation reversal or sign convention is introduced.

The comparison uses the same descended parity bundle isomorphisms on one
common compact exterior and retains the original zero controls. This is the
standard associated frame description of the Thom construction (SG Appendix C
and III.13; HU IV.5). It supplies the compact-base class comparison needed by
the normal sphere argument; coefficients over a noncompact pullback base and
sphere open extension are subsequent comparisons.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff TensorProduct Matrix.Norms.Elementwise

variable {n r : ℕ} {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ B]
  (V : B → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin r)) V]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin r)) V
    𝓘(ℝ, EuclideanSpace ℝ (Fin n))]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
    (EuclideanSpace ℝ (Fin r)) V]

local notation "RModel" => EuclideanSpace ℝ (Fin r)
local notation "W" => EuclideanSpace ℂ (Fin r)
local notation "GO" => Matrix.orthogonalGroup (Fin r) ℝ
local notation "P" => OrthogonalFrameBundle r V
local notation "I" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))



attribute [local instance] orthogonalFrameTopology exteriorAlgebraNormedAddCommGroup
  exteriorAlgebraNormedSpace exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity
  associatedEquivariantFiberAddCommGroup associatedEquivariantFiberModule
  associatedEquivariantTotalTopology isFiniteRank_associatedEquivariant isFiniteRank_pullback
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable [CompactSpace B] [T2Space B]

private def homeomorphWithBundleProjection {X B F : Type*} {E : B → Type*}
    [TopologicalSpace X] [TopologicalSpace (TotalSpace F E)]
    (e : X ≃ₜ TotalSpace F E) (base : X → B) (h : ∀ x, (e x).proj = base x) :
    X ≃ₜ TotalSpace F E := by
  let f (x : X) : TotalSpace F E := ⟨base x, cast (congrArg E (h x)) (e x).snd⟩
  have hf (x : X) : f x = e x := TotalSpace.mk_cast (F := F) (E := E) (h x) (e x).snd
  exact
    { toFun := f
      invFun := e.symm
      left_inv := fun x ↦ (congrArg e.symm (hf x)).trans (e.symm_apply_apply x)
      right_inv := fun y ↦ (hf (e.symm y)).trans (e.apply_symm_apply y)
      continuous_toFun := e.continuous.congr (fun x ↦ (hf x).symm)
      continuous_invFun := e.symm.continuous }

private theorem cliffordSymbol_map_of_inner
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (e : X ≃ₗ[ℂ] Y) (hinner : ∀ v w, inner ℂ (e v) (e w) = inner ℂ v w)
    (v : X) (a : ExteriorAlgebra ℂ X) :
    ExteriorAlgebra.map e.toLinearMap (cliffordSymbol v a) =
      cliffordSymbol (e v) (ExteriorAlgebra.map e.toLinearMap a) := by
  have hcontract (a : ExteriorAlgebra ℂ X) :
      CliffordAlgebra.contractLeft (innerₛₗ ℂ (e v))
          (ExteriorAlgebra.map e.toLinearMap a) =
        ExteriorAlgebra.map e.toLinearMap
          (CliffordAlgebra.contractLeft (innerₛₗ ℂ v) a) := by
    induction a using CliffordAlgebra.left_induction with
    | algebraMap r =>
      simp only [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | ι_mul a w ha =>
      rw [map_mul, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul,
        CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul,
        ExteriorAlgebra.map_apply_ι, ha]
      change inner ℂ (e v) (e w) • _ - _ = inner ℂ v w • _ - _
      rw [show inner ℂ (e v) (e w) = inner ℂ v w from hinner v w]
  change ExteriorAlgebra.map e.toLinearMap
    (ExteriorAlgebra.ι ℂ v * a - CliffordAlgebra.contractLeft (innerₛₗ ℂ v) a) =
    ExteriorAlgebra.ι ℂ (e v) * ExteriorAlgebra.map e.toLinearMap a -
      CliffordAlgebra.contractLeft (innerₛₗ ℂ (e v)) (ExteriorAlgebra.map e.toLinearMap a)
  rw [map_sub, map_mul, ExteriorAlgebra.map_apply_ι, hcontract]
  rfl

private def pullbackCompIso_trans_of {X Y Z Point : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)]
    {F : Z → Type*} [∀ z, AddCommGroup (F z)] [∀ z, Module ℂ (F z)]
    [TopologicalSpace (TotalSpace Unit F)]
    (p : C(Y, X)) (q : C(Z, Y)) (base : C(Z, X)) (hbase : base = p.comp q)
    (x : Point → Z) (v : ∀ i, F (x i))
    (agrees : ∀ i, E (base (x i)) → Prop)
    (e : Iso F (base *ᵖ E)) (he : ∀ i, agrees i (e.linearEquiv (x i) (v i))) :
    { u : Iso F (q *ᵖ (p *ᵖ E)) // ∀ i, agrees i
      (cast (congrArg (fun f : C(Z, X) ↦ E (f (x i))) hbase.symm)
        (u.linearEquiv (x i) (v i))) } := by
  subst base
  refine ⟨e.trans (pullbackCompIso (E := E) p q).symm, ?_⟩
  intro i
  exact (congrArg (agrees i) (pullbackCompIso_symm_apply p q (x i)
    (e.linearEquiv (x i) (v i)))).mpr (he i)


include n r V in
omit [IsManifold (𝓡 n) ∞ B] [CompactSpace B] [T2Space B] in
private theorem exists_orthogonalFrameThomCoordinates :
    let := continuousSMul_orthogonalFrame r V I
    let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
    let C := fun b : B ↦ ℂ ⊗[ℝ] V b
    let := complexificationTopology RModel V
    let Z := AssociatedBundle GO P W
    let base : C(Z, B) := associatedBundleProjection hP
    ∀ (L : ∀ p : P, W ≃ₗ[ℂ] C p.1),
      (∀ (p : P) (z : W), complexificationReIm (V p.1) (L p z) =
        (p.2 (WithLp.toLp 2 (fun j ↦ (z j).re)),
          p.2 (WithLp.toLp 2 (fun j ↦ (z j).im)))) →
      ∃ (η : Z ≃ₜ TotalSpace Unit C) (hb : ∀ z, (η z).proj = base z),
        let e := homeomorphWithBundleProjection η base hb
        (∀ (p : P) (z : W), e (associatedBundleMk GO P W p z) = ⟨p.1, L p z⟩) ∧
        ∀ (p : P) (z : W), e (associatedBundleMk GO P W p z) =
          ⟨p.1, (complexificationReIm (V p.1)).symm
            (p.2 (WithLp.toLp 2 (fun i ↦ (z i).re)),
              p.2 (WithLp.toLp 2 (fun i ↦ (z i).im)))⟩ := by
  classical
  intro _ _ C _ Z base L hL
  let T := TotalSpace Unit C
  obtain ⟨η, hη⟩ := exists_orthogonalFrame_complexification_homeomorph (n := n) (r := r) V
  have hηL (p : P) (z : W) : η (associatedBundleMk GO P W p z) = ⟨p.1, L p z⟩ := by
    rw [hη]
    apply congrArg (fun w : C p.1 ↦ (⟨p.1, w⟩ : T))
    exact (complexificationReIm (V p.1)).symm_apply_eq.mpr (hL p z).symm
  have hb (z : Z) : (η z).proj = base z := by
    induction z using Quotient.inductionOn with
    | h w => exact congrArg (fun z : T ↦ z.proj) (hηL w.1 w.2)
  have hf (z : Z) : homeomorphWithBundleProjection η base hb z = η z :=
    TotalSpace.mk_cast (F := Unit) (E := C) (hb z) (η z).snd
  exact ⟨η, hb, fun p z ↦ (hf _).trans (hηL p z), fun p z ↦ (hf _).trans (hη p z)⟩

private theorem compactSupportPullback_boundary_formula
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {E F : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    (D : CompactSupportTriple E F) (f : C(Y, X)) (hf : IsProperMap f)
    (symbol : ∀ x, E x → F x)
    (h : ∀ (z : (D.controlᶜ : Set X)) (w : E z.val), D.boundary.linearEquiv z w = symbol z w)
    (z : ((D.pullback f hf).controlᶜ : Set Y)) (w : E (f z)) :
    (D.pullback f hf).boundary.linearEquiv z w = symbol (f z) w :=
  (D.pullback_apply f hf z w).trans (h ⟨f z.val, z.property⟩ w)

private theorem boundary_square_of_fiber_generators
    {X R : Type*} (point : R → X) (hPoint : Function.Surjective point)
    {E F : X → Type*} {V : R → Type*}
    (generator : ∀ r, V r → E (point r))
    (hGenerator : ∀ r, Function.Surjective (generator r)) (K : Set X)
    (f g : ∀ z : (Kᶜ : Set X), E z → F z)
    (heq : ∀ r (hr : point r ∈ Kᶜ) v, f ⟨point r, hr⟩ (generator r v) =
      g ⟨point r, hr⟩ (generator r v)) :
    ∀ z v, f z v = g z v := by
  rintro ⟨z, hz⟩ v
  obtain ⟨r, rfl⟩ := hPoint z
  obtain ⟨u, rfl⟩ := hGenerator r v
  exact heq r hz u

private theorem compactSupportClass_eq_of_boundary_generators
    {X R : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {E F E' F' : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)]
    [∀ x, AddCommGroup (F' x)] [∀ x, Module ℂ (F' x)]
    [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
    [TopologicalSpace (TotalSpace Unit E')] [TopologicalSpace (TotalSpace Unit F')]
    [IsFiniteRank E] [IsFiniteRank F] [IsFiniteRank E'] [IsFiniteRank F']
    (A : CompactSupportTriple E F) (Q : CompactSupportTriple E' F')
    (e₀ : Iso E E') (e₁ : Iso F F')
    (point : R → X) (hPoint : Function.Surjective point)
    {V : R → Type*} (generator : ∀ r, V r → E (point r))
    (hGenerator : ∀ r, Function.Surjective (generator r))
    (square : ∀ r (hz : point r ∉ A.control ∪ Q.control) v,
      e₁.linearEquiv (point r)
          (A.boundary.linearEquiv ⟨point r, fun h ↦ hz (Or.inl h)⟩ (generator r v)) =
        Q.boundary.linearEquiv ⟨point r, fun h ↦ hz (Or.inr h)⟩
          (e₀.linearEquiv (point r) (generator r v))) :
    A.compactSupportClass = Q.compactSupportClass := by
  let K := A.control ∪ Q.control
  have hK := A.isCompact_control.union Q.isCompact_control
  exact A.compactSupportClass_eq_of_boundary_restrictions Q e₀ e₁ K hK
    Set.subset_union_left Set.subset_union_right
    (boundary_square_of_fiber_generators point hPoint generator hGenerator K _ _ square)

private def OrthogonalFrameThomParityComparison : Prop :=
    let := continuousSMul_orthogonalFrame r V I
    let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
    let C := fun b : B ↦ ℂ ⊗[ℝ] V b
    let := complexificationTopology RModel V
    let := ComplexBundle.isFiniteRank_complexification RModel V
    let Z := AssociatedBundle GO P W
    let := associatedBundle_t2Space (Y := W) hP
    let := associatedBundle_locallyCompactSpace (Y := W) hP
    let base : C(Z, B) := associatedBundleProjection hP
    ∀ (h : ContinuousHermitianMetric C),
      let (b : B) : NormedAddCommGroup (C b) := (h.toCore b).toNormedAddCommGroup
      let (b : B) : InnerProductSpace ℂ (C b) := InnerProductSpace.ofCore (h.toCore b).toCore
      let T := TotalSpace Unit C
      let πC : C(T, B) := ⟨π Unit C, continuous_proj⟩
      let Parity (i : ZMod 2) : Type := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i
      let H (i : ZMod 2) : B → Type _ :=
        fun b ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (C b)) i
      let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (Trivial W (Parity i))) :=
        modelTopology (Parity i) (Trivial W (Parity i))
      let (i : ZMod 2) : IsFiniteRank (Trivial W (Parity i)) :=
        isFiniteRank_model (Parity i) (Trivial W (Parity i))
      let σ (i : ZMod 2) := exteriorParityEquivariantStructure (G := GO) (V := W) i
      ∀ (η : Z ≃ₜ T) (hb : ∀ z, (η z).proj = base z) (L : ∀ p : P, W ≃ₗ[ℂ] C p.1),
        let e := homeomorphWithBundleProjection η base hb
        (∀ (p : P) (z w : W), inner ℂ (L p z) (L p w) = inner ℂ z w) →
        (∀ (p : P) (z : W), (e (associatedBundleMk GO P W p z)).snd = L p z) →
        let eMap : C(Z, T) := ⟨e, e.continuous⟩
        let Source (i : ZMod 2) := (eMap : Z → T) *ᵖ ((πC : T → B) *ᵖ (H i))
        ∀ (U : ∀ i, Iso (AssociatedEquivariantFiber hP (σ i)) (Source i)),
          (∀ (i : ZMod 2) (p : P) (z : W) (w : Parity i),
            ((U i).linearEquiv (associatedBundleMk GO P W p z)
              (associatedEquivariantFiberMk hP (σ i) p z rfl w)).val =
                ExteriorAlgebra.map (L p).toLinearMap w.val) →
          associatedSupportKZero hP
              (equivariantExteriorBottClass (orthogonalComplexification_unitary r)) =
            compactSupportKZeroPullback eMap e.isProperMap
              (exteriorThomClass C h.continuous_pairing)

omit [IsManifold (𝓡 n) ∞ B] in
private theorem orthogonalFrame_thomClass_of_parityComparison :
    OrthogonalFrameThomParityComparison (n := n) (r := r) V := by
  unfold OrthogonalFrameThomParityComparison
  classical
  intro _ hP C _ _ Z _ _ base h normC innerC T πC Parity H topologyP rankP σ η hb L e
    hpair hefib eMap Source U hU
  let := normC
  let := innerC
  let := topologyP
  let := rankP
  let (i : ZMod 2) : IsFiniteRank ((πC : T → B) *ᵖ (H i)) :=
    isFiniteRank_pullback (E := H i) πC
  let (i : ZMod 2) : IsFiniteRank (Source i) :=
    isFiniteRank_pullback (E := (πC : T → B) *ᵖ (H i)) eMap
  let bott := exteriorBottTriple W
  have hBottEq := exteriorBottTriple_isEquivariant (orthogonalComplexification_unitary r)
  let A := associatedSupportTriple hP bott (σ 0) (σ 1) hBottEq
  let D := exteriorThomTriple C h.continuous_pairing
  let Q := D.pullback eMap e.isProperMap
  have hzero (p : P) (y : W) : associatedBundleMk GO P W p y ∈ A.control ↔ y = 0 :=
    associatedControl_mk_mem_iff bott.control hBottEq.invariant_control p y
  have hAboundary (p : P) (y : W) (hy : y ≠ 0) (v : Parity 0) :
      A.boundary.linearEquiv
          ⟨associatedBundleMk GO P W p y, fun hz ↦ hy ((hzero p y).mp hz)⟩
          (associatedEquivariantFiberMk hP (σ 0) p y rfl v) =
        associatedEquivariantFiberMk hP (σ 1) p y rfl (cliffordSymbolParity y 0 v) :=
    associatedSupportBoundary_apply hP bott (σ 0) (σ 1) hBottEq p ⟨y, hy⟩ v
  have hDboundary (z : (D.controlᶜ : Set T)) (w : ((πC : T → B) *ᵖ (H 0)) z) :
      D.boundary.linearEquiv z w = cliffordSymbolParity z.val.snd 0 w := rfl
  have hQboundary := compactSupportPullback_boundary_formula D eMap e.isProperMap
    (fun z w ↦ cliffordSymbolParity z.snd 0 w) hDboundary
  let point (t : P × W) := associatedBundleMk GO P W t.1 t.2
  have hpoint : Function.Surjective point := Quotient.exists_rep
  let generator (t : P × W) (v : Parity 0) :=
    associatedEquivariantFiberMk hP (σ 0) t.1 t.2 rfl v
  have hclass := compactSupportClass_eq_of_boundary_generators A Q (U 0) (U 1) point hpoint
    generator (fun t ↦ (associatedEquivariantFiberMk_bijective hP (σ 0) t.1 t.2 rfl).surjective)
    (fun t hz v ↦ by
      have hy : t.2 ≠ 0 := by
        intro hy
        exact hz (Or.inl ((hzero t.1 t.2).mpr hy))
      let z := point t
      let a := generator t v
      have hleft := hAboundary t.1 t.2 hy v
      have hright := hQboundary ⟨z, fun hx ↦ hz (Or.inr hx)⟩
        ((U 0).linearEquiv z a)
      refine (congrArg ((U 1).linearEquiv z) hleft).trans (Eq.trans ?_ hright.symm)
      let output := ((U 0).linearEquiv z a).val
      exact Subtype.ext ((hU 1 t.1 t.2 (cliffordSymbolParity t.2 0 v)).trans
        ((cliffordSymbol_map_of_inner (L t.1) (hpair t.1) t.2 v.val).trans
          ((congrArg (cliffordSymbol (L t.1 t.2)) (hU 0 t.1 t.2 v).symm).trans
            (congrArg (fun ξ ↦ cliffordSymbol ξ output) (hefib t.1 t.2).symm)))))
  exact (associatedSupportKZero_class hP
    (equivariantExteriorBottTriple (orthogonalComplexification_unitary r))).trans
      (hclass.trans (D.compactSupportClass_pullback eMap e.isProperMap))

include n r V in
omit [IsManifold (𝓡 n) ∞ B] in
-- Resolve the original associated exterior, scalar-extension and pullback instances.
-- Keep the original quotient, scalar-extension topology and support representatives fixed.
/-- The actual associated exterior Bott class is the original complexification Thom class. -/
theorem exists_orthogonalFrame_thomClass_homeomorph :
    letI := continuousSMul_orthogonalFrame r V I
    let hP := (smoothOrthogonalFrameAtlas r V I).toIsPrincipalBundle
    let C := fun b : B ↦ ℂ ⊗[ℝ] V b
    letI := complexificationTopology RModel V
    letI := ComplexBundle.isFiniteRank_complexification RModel V
    letI : IsContinuousRiemannianBundle RModel V := by
      obtain ⟨g, hg, hinner⟩ :=
        IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := RModel) (E := V)
      exact ⟨g, hg.continuous, hinner⟩
    let h := complexificationHermitianMetric (R := RModel) (E := V)
    letI (b : B) : NormedAddCommGroup (C b) := (h.toCore b).toNormedAddCommGroup
    letI (b : B) : InnerProductSpace ℂ (C b) := InnerProductSpace.ofCore (h.toCore b).toCore
    let Z := AssociatedBundle GO P W
    letI := associatedBundle_t2Space (Y := W) hP
    letI := associatedBundle_locallyCompactSpace (Y := W) hP
    ∃ e : Z ≃ₜ TotalSpace Unit C,
      (∀ (p : P) (z : W),
        e (associatedBundleMk GO P W p z) =
          ⟨p.1, (complexificationReIm (V p.1)).symm
            (p.2 (WithLp.toLp 2 (fun i ↦ (z i).re)),
              p.2 (WithLp.toLp 2 (fun i ↦ (z i).im)))⟩) ∧
      associatedSupportKZero hP
          (equivariantExteriorBottClass (orthogonalComplexification_unitary r)) =
        compactSupportKZeroPullback ⟨e, e.continuous⟩ e.isProperMap
          (exteriorThomClass C h.continuous_pairing) := by
  classical
  intro hP C h Z
  let := continuousSMul_orthogonalFrame r V I
  let := complexificationTopology RModel V
  let := ComplexBundle.isFiniteRank_complexification RModel V
  let (b : B) : NormedAddCommGroup (C b) := (h.toCore b).toNormedAddCommGroup
  let (b : B) : InnerProductSpace ℂ (C b) := InnerProductSpace.ofCore (h.toCore b).toCore
  let := associatedBundle_t2Space (Y := W) hP
  let := associatedBundle_locallyCompactSpace (Y := W) hP
  let T := TotalSpace Unit C
  let base : C(Z, B) := associatedBundleProjection hP
  let πC : C(T, B) := ⟨π Unit C, continuous_proj⟩
  let Parity (i : ZMod 2) : Type := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ W) i
  let H (i : ZMod 2) : B → Type _ :=
    fun b ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (C b)) i
  let F (i : ZMod 2) := (base : Z → B) *ᵖ (H i)
  let (i : ZMod 2) : TopologicalSpace (TotalSpace Unit (Trivial W (Parity i))) :=
    modelTopology (Parity i) (Trivial W (Parity i))
  let (i : ZMod 2) : IsFiniteRank (Trivial W (Parity i)) :=
    isFiniteRank_model (Parity i) (Trivial W (Parity i))
  let σ (i : ZMod 2) := exteriorParityEquivariantStructure (G := GO) (V := W) i
  have descent := exists_orthogonalFrame_exterior_descent (n := n) (r := r) V
  let L := descent.choose
  have hL := descent.choose_spec.1
  have hpair := descent.choose_spec.2.1
  have hdesc := descent.choose_spec.2.2
  have coordinates := exists_orthogonalFrameThomCoordinates (n := n) (r := r) V L hL
  let η := coordinates.choose
  let hb := coordinates.choose_spec.choose
  have he := coordinates.choose_spec.choose_spec.1
  have heCoordinates := coordinates.choose_spec.choose_spec.2
  let e := homeomorphWithBundleProjection η base hb
  have hefib (p : P) (z : W) : (e (associatedBundleMk GO P W p z)).snd = L p z :=
    eq_of_heq (congr_arg_heq (fun z : T ↦ z.snd) (he p z))
  let eMap : C(Z, T) := ⟨e, e.continuous⟩
  let (i : ZMod 2) : IsFiniteRank ((πC : T → B) *ᵖ (H i)) :=
    isFiniteRank_pullback (E := H i) πC
  let Source (i : ZMod 2) := (eMap : Z → T) *ᵖ ((πC : T → B) *ᵖ (H i))
  let (i : ZMod 2) : IsFiniteRank (Source i) :=
    isFiniteRank_pullback (E := (πC : T → B) *ᵖ (H i)) eMap
  let comparison (i : ZMod 2) :=
    let descended := hdesc i
    pullbackCompIso_trans_of (E := H i) (F := AssociatedEquivariantFiber hP (σ i))
      πC eMap base rfl
      (fun t : P × W × Parity i ↦ associatedBundleMk GO P W t.1 t.2.1)
      (fun t ↦ associatedEquivariantFiberMk hP (σ i) t.1 t.2.1 rfl t.2.2)
      (fun t w ↦ w.val = ExteriorAlgebra.map (L t.1).toLinearMap t.2.2.val)
      descended.choose (fun t ↦ descended.choose_spec t.1 t.2.1 t.2.2)
  let U (i : ZMod 2) := (comparison i).val
  have hThom := orthogonalFrame_thomClass_of_parityComparison (n := n) (r := r) V
    h η hb L hpair hefib U (fun i p z w ↦ (comparison i).property (p, z, w))
  exact ⟨e, heCoordinates, hThom⟩

end AtiyahSinger

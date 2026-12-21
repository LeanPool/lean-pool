/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolKClass
public import LeanPool.AtiyahSinger.Geometry.OrthogonalSmoothAction
public import LeanPool.AtiyahSinger.Geometry.SphereMusical
public import LeanPool.AtiyahSinger.Geometry.TangentDualMetric
import LeanPool.AtiyahSinger.Geometry.EquivariantCotangentActionContinuity
public import LeanPool.AtiyahSinger.Topology.EquivariantPullbackTransport
public import LeanPool.AtiyahSinger.Topology.EquivariantSupportFunctoriality
public import LeanPool.AtiyahSinger.Topology.SphereDeRhamClass

/-!
# The native Hodge symbol and the original sphere support class

Public module ID: M1010.

A specified equivariant bundle comparison and its exact off-zero symbol square
identify the original sphere exterior support class after the round musical
pullback with the native homogeneous symbol class. The proof uses the actual
zero section and the original two actions. It retains both bundles also in
dimension zero, where the exterior boundary is empty.

Source: SG II.5 and III.13. The explicit native-bundle comparison is a project
supplement; the geometric bundle maps and the Hodge symbol square are inputs
here and are constructed separately on the same fibers.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereTangent continuousSMul_orthogonalSphereCotangent
  lieGroup_orthogonalGroup sphereComplexifiedTangentTopology
  isFiniteRank_sphereComplexifiedTangent exteriorTopology exteriorParityTopology
  isFiniteRank_exteriorParity isFiniteRank_pullback


private theorem equivariantSupportPullback_eq_of_map_eq
    {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (f g : C(X, Y)) (hf : ∀ (a : G) (x : X), f (a • x) = a • f x)
    (hg : ∀ (a : G) (x : X), g (a • x) = a • g x)
    (hf' : IsProperMap f) (hg' : IsProperMap g) (h : f = g) :
    equivariantSupportTripleKZeroPullback f hf hf' =
      equivariantSupportTripleKZeroPullback g hg hg' := by
  subst g
  rfl

private def sphereRoundSharpMap (n : ℕ) :
    C(CotangentTotalSpace (n := n) (M := OrthogonalSphere n),
      TangentBundle (𝓡 n) (OrthogonalSphere n)) :=
  let g := orthogonalSphereRoundMetric n
  ⟨fun z ↦ ⟨z.proj, g.sharp z.proj z.snd⟩, g.contMDiff_sharp.continuous⟩

private theorem sphereRoundSharpMap_eq_flat_symm (n : ℕ) :
    sphereRoundSharpMap n = ⟨(orthogonalSphereRoundMetric n).flatHomeomorph.symm,
      (orthogonalSphereRoundMetric n).flatHomeomorph.symm.continuous⟩ := by
  apply ContinuousMap.ext
  intro z
  exact ((orthogonalSphereRoundMetric n).flatHomeomorph_symm_apply z.proj z.snd).symm

private theorem sphereRoundSharpMap_equivariant (n : ℕ)
    (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (z : CotangentTotalSpace (n := n) (M := OrthogonalSphere n)) :
    sphereRoundSharpMap n (A • z) = A • sphereRoundSharpMap n z := by
  rw [sphereRoundSharpMap_eq_flat_symm]
  exact orthogonalSphereRoundMetric_flat_symm_equivariant n A z

private theorem sphereRoundSharpMap_isProperMap (n : ℕ) :
    IsProperMap (sphereRoundSharpMap n) := by
  rw [sphereRoundSharpMap_eq_flat_symm]
  exact (orthogonalSphereRoundMetric n).flatHomeomorph.symm.isProperMap

private def sphereRoundSharpDeRhamTriple (n : ℕ) :
    EquivariantSupportBundleTriple (Matrix.orthogonalGroup (Fin n) ℝ)
      (CotangentTotalSpace (n := n) (M := OrthogonalSphere n)) :=
  (equivariantSphereDeRhamTriple n 0).pullback (sphereRoundSharpMap n)
    (sphereRoundSharpMap_equivariant n) (sphereRoundSharpMap_isProperMap n)

private theorem sphereRoundSharp_eq_zero_imp (n : ℕ)
    (z : CotangentTotalSpace (n := n) (M := OrthogonalSphere n))
    (h : (orthogonalSphereRoundMetric n).sharp z.proj z.snd = 0) : z.snd = 0 := by
  let g := orthogonalSphereRoundMetric n
  exact ((g.sharp_flat_inverse z.proj 0 z.snd).2.symm.trans
    (congrArg (g.inner z.proj) h)).trans (map_zero _)

private theorem sphereRoundSharpDeRhamTriple_control_subset (n : ℕ) :
    (sphereRoundSharpDeRhamTriple n).1.datum.control ⊆ cotangentZeroSet := by
  intro z hz
  exact sphereRoundSharp_eq_zero_imp n z
    (((sphereDeRhamVector_properties n).1 0 (sphereRoundSharpMap n z)).mp hz |>.1)

private def sphereRoundSharpMap_parity_comparison
    (n : ℕ) (i : ZMod 2) (E : SmoothFiniteComplexBundle (n := n) (OrthogonalSphere n)) :
    let S := OrthogonalSphere n
    let P (x : S) : Type :=
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent n x)) i
    let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    let p := orthogonalSphereTangentProjection n
    let q := cotangentProjection (n := n) (M := S)
    let θ := sphereRoundSharpMap n
    let ρ := sphereExteriorParityEquivariantStructure n i
    ∀ (σ : EquivariantStructure (Matrix.orthogonalGroup (Fin n) ℝ) E.Fiber)
      (e : Iso P E.Fiber), e.IsEquivariant ρ σ →
      { d : Iso (θ *ᵖ (p *ᵖ P)) (q *ᵖ E.Fiber) //
        d.IsEquivariant ((ρ.pullback p (fun _ _ ↦ rfl)).pullback θ
          (sphereRoundSharpMap_equivariant n)) (σ.pullback q (fun _ _ ↦ rfl)) ∧
        ∀ (z : CotangentTotalSpace (n := n) (M := S)) v,
          d.linearEquiv z v = e.linearEquiv z.proj v } := by
  intro S P _ p q θ ρ σ e he
  exact Classical.indefiniteDescription _
    (exists_pullbackCompEquivariantIso e he p (fun _ _ ↦ rfl) θ
      (sphereRoundSharpMap_equivariant n))

private theorem supportClass_eq_of_boundary_values
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (A B : EquivariantSupportBundleTriple G X) (K : Set X) (hK : IsCompact K)
    (hInv : ∀ (g : G) (x : X), g • x ∈ K ↔ x ∈ K)
    (hA : A.1.datum.control ⊆ K) (hB : B.1.datum.control ⊆ K)
    (d₀ : Iso A.1.source.Fiber B.1.source.Fiber)
    (d₁ : Iso A.1.target.Fiber B.1.target.Fiber)
    (hd₀ : d₀.IsEquivariant A.2.sourceAction B.2.sourceAction)
    (hd₁ : d₁.IsEquivariant A.2.targetAction B.2.targetAction)
    (a : ∀ z : (Kᶜ : Set X), A.1.source.Fiber z → A.1.target.Fiber z)
    (b : ∀ z : (Kᶜ : Set X), B.1.source.Fiber z → B.1.target.Fiber z)
    (ha : ∀ (z : (Kᶜ : Set X)) u, (A.1.datum.enlarge K hK hA).boundary.linearEquiv z u = a z u)
    (hb : ∀ (z : (Kᶜ : Set X)) v, (B.1.datum.enlarge K hK hB).boundary.linearEquiv z v = b z v)
    (commutes : ∀ (z : (Kᶜ : Set X)) u, d₁.linearEquiv z (a z u) = b z (d₀.linearEquiv z u)) :
    A.kZeroClass = B.kZeroClass := by
  apply equivariantSupportTripleKZero_generator_relations.1 A B
  refine ⟨K, hK, hInv, hA, hB, d₀, d₁, hd₀, hd₁, ?_⟩
  intro z u
  exact (congrArg (d₁.linearEquiv z) (ha z u)).trans
    ((commutes z u).trans (hb z (d₀.linearEquiv z u)).symm)

private theorem sphereRoundSharpDeRhamTriple_enlarge_boundary (n : ℕ) :
    let C := CotangentTotalSpace (n := n) (M := OrthogonalSphere n)
    let A := sphereRoundSharpDeRhamTriple n
    let hcontrol := sphereRoundSharpDeRhamTriple_control_subset n
    ∀ (z : (cotangentZeroSetᶜ : Set C))
      (u : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ
        (SphereComplexifiedTangent n z.val.proj)) 0),
      (A.1.datum.enlarge cotangentZeroSet isCompact_cotangentZeroSet
        hcontrol).boundary.linearEquiv z u =
      sphereDeRhamSymbol n 0
        ⟨z.val.proj, (orthogonalSphereRoundMetric n).sharp z.val.proj z.val.snd⟩ u := by
  intro C A hcontrol z u
  let θ := sphereRoundSharpMap n
  let zA : (θ ⁻¹' (sphereDeRhamTriple n 0).controlᶜ : Set C) :=
    ⟨z.val, fun h ↦ z.property (hcontrol h)⟩
  exact (A.1.datum.enlarge_apply cotangentZeroSet isCompact_cotangentZeroSet hcontrol z u).trans
    (RelativeTriple.pullback_apply (sphereDeRhamTriple n 0).boundary θ zA u)

private theorem sphereRoundSharp_symbol_square (n : ℕ)
    {U V : OrthogonalSphere n → Type*}
    (e : ∀ x, CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent n x)) 0 → U x)
    (f : ∀ x, CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent n x)) 1 → V x)
    (a : ∀ x, CotangentFiber (n := n) x → U x → V x)
    (h : ∀ (x : OrthogonalSphere n) (v : TangentSpace (𝓡 n) x), v ≠ 0 →
      ∀ u : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent n x)) 0,
        f x (sphereDeRhamSymbol n 0 ⟨x, v⟩ u) =
          a x ((orthogonalSphereRoundMetric n).inner x v) (e x u))
    (z : (cotangentZeroSetᶜ : Set (CotangentTotalSpace (n := n) (M := OrthogonalSphere n)))) :
    let P (i : ZMod 2) :=
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent n z.val.proj)) i
    ∀ (d₀ : P 0 → U z.val.proj) (d₁ : P 1 → V z.val.proj),
      (∀ u, d₀ u = e z.val.proj u) → (∀ v, d₁ v = f z.val.proj v) →
      ∀ u, d₁ (sphereDeRhamSymbol n 0
        ⟨z.val.proj, (orthogonalSphereRoundMetric n).sharp z.val.proj z.val.snd⟩ u) =
          a z.val.proj z.val.snd (d₀ u) := by
  intro P d₀ d₁ h₀ h₁ u
  let g := orthogonalSphereRoundMetric n
  have hv : g.sharp z.val.proj z.val.snd ≠ 0 := by
    intro hv
    exact z.property (sphereRoundSharp_eq_zero_imp n z.val hv)
  have hflat := (g.sharp_flat_inverse z.val.proj 0 z.val.snd).2
  let b : P 1 := sphereDeRhamSymbol n 0 ⟨z.val.proj, g.sharp z.val.proj z.val.snd⟩ u
  have hsym := h z.val.proj _ hv u
  let value (ξ : CotangentFiber (n := n) z.val.proj) := a z.val.proj ξ (e z.val.proj u)
  have hvalue : value (g.inner z.val.proj (g.sharp z.val.proj z.val.snd)) = value z.val.snd :=
    congrArg value hflat
  exact (h₁ b).trans (hsym.trans (hvalue.trans (congrArg (a z.val.proj z.val.snd) (h₀ u).symm)))

private theorem sphereNativeHomogeneous_enlarge_boundary
    (n : ℕ) (E F : SmoothFiniteComplexBundle (n := n) (OrthogonalSphere n))
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin n) ℝ) E.Fiber)
    (τ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin n) ℝ) F.Fiber)
    {m : ℝ} (a : homogeneousGlobalSymbolSpace (n := n) (r := E.rank) (q := F.rank)
      E.Fiber F.Fiber m)
    (hi : IsEllipticGlobalSymbol E.Fiber F.Fiber a.val)
    (ha : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) (x : OrthogonalSphere n)
      (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, OrthogonalGroupModel n) σ τ g a.val x ξ = a.val x ξ) :
    let C := CotangentTotalSpace (n := n) (M := OrthogonalSphere n)
    let B := equivariantHomogeneousSymbolTriple (n := n) (M := OrthogonalSphere n)
      𝓘(ℝ, OrthogonalGroupModel n) σ τ m a hi ha
    ∀ (z : (cotangentZeroSetᶜ : Set C)) (v : E.Fiber z.val.proj),
      (B.1.datum.enlarge cotangentZeroSet isCompact_cotangentZeroSet
        subset_rfl).boundary.linearEquiv z v = a.val z.val.proj z.val.snd v := by
  intro C B z v
  let first := B.1.datum.enlarge_apply cotangentZeroSet isCompact_cotangentZeroSet subset_rfl z v
  let second := ellipticSymbolTriple_boundary_apply a.val a.property.1.continuous hi z v
  exact first.trans second

private theorem sphereCotangentZeroSet_invariant (n : ℕ) :
    let S := OrthogonalSphere n
    let C := CotangentTotalSpace (n := n) (M := S)
    let G := Matrix.orthogonalGroup (Fin n) ℝ
    let := smoothCotangentMulAction (n := n) (G := G) (M := S) 𝓘(ℝ, OrthogonalGroupModel n)
    ∀ (g : G) (z : C), g • z ∈ cotangentZeroSet ↔ z ∈ cotangentZeroSet := by
  intro S C G action g z
  let : MulAction G C := action
  have preservesZero (g : G) (z : C) (hz : z ∈ cotangentZeroSet) :
      g • z ∈ cotangentZeroSet := by
    change (g • z).snd = 0
    ext v
    change z.snd _ = 0
    rw [show z.snd = 0 from hz]
    rfl
  refine ⟨fun hz ↦ ?_, preservesZero g z⟩
  have h := preservesZero g⁻¹ (g • z) hz
  exact (congrArg (fun w : C ↦ w ∈ cotangentZeroSet)
    (@inv_smul_smul G C _ action g z)).mp h

private theorem sphereRoundSharp_class_eq_of_boundary_comparison
    (n : ℕ) (E F : SmoothFiniteComplexBundle (n := n) (OrthogonalSphere n))
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin n) ℝ) E.Fiber)
    (τ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin n) ℝ) F.Fiber)
    {m : ℝ} (a : homogeneousGlobalSymbolSpace (n := n) (r := E.rank) (q := F.rank)
      E.Fiber F.Fiber m)
    (hi : IsEllipticGlobalSymbol E.Fiber F.Fiber a.val)
    (ha : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : OrthogonalSphere n)
      (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, OrthogonalGroupModel n) σ τ A a.val x ξ = a.val x ξ) :
    let S := OrthogonalSphere n
    let C := CotangentTotalSpace (n := n) (M := S)
    let G := Matrix.orthogonalGroup (Fin n) ℝ
    let I := 𝓘(ℝ, OrthogonalGroupModel n)
    letI := smoothCotangentMulAction (n := n) (G := G) (M := S) I
    letI := continuousSMul_smoothCotangent (n := n) (G := G) (M := S) I
    let A := sphereRoundSharpDeRhamTriple n
    let B := equivariantHomogeneousSymbolTriple (n := n) (M := S) I σ τ m a hi ha
    let K : Set C := cotangentZeroSet
    ∀ (u : Iso A.1.source.Fiber B.1.source.Fiber) (v : Iso A.1.target.Fiber B.1.target.Fiber),
      u.IsEquivariant A.2.sourceAction B.2.sourceAction →
      v.IsEquivariant A.2.targetAction B.2.targetAction →
      (∀ (z : (Kᶜ : Set C)) (w : A.1.source.Fiber z),
        v.linearEquiv z (sphereDeRhamSymbol n 0
          ⟨z.val.proj, (orthogonalSphereRoundMetric n).sharp z.val.proj z.val.snd⟩ w) =
          a.val z.val.proj z.val.snd (u.linearEquiv z w)) →
      A.kZeroClass = B.kZeroClass := by
  intro S C G I A B K u v hu hv commutes
  let := smoothCotangentMulAction (n := n) (G := G) (M := S) I
  let := continuousSMul_smoothCotangent (n := n) (G := G) (M := S) I
  have hcontrol : A.1.datum.control ⊆ K := sphereRoundSharpDeRhamTriple_control_subset n
  have hB : B.1.datum.control ⊆ K := subset_rfl
  exact supportClass_eq_of_boundary_values (G := G) (X := C) A B K
    (isCompact_cotangentZeroSet (n := n) (M := S)) (sphereCotangentZeroSet_invariant n)
    hcontrol hB u v hu hv
    (fun z w ↦ sphereDeRhamSymbol n 0
      ⟨z.val.proj, (orthogonalSphereRoundMetric n).sharp z.val.proj z.val.snd⟩ w)
    (fun z w ↦ a.val z.val.proj z.val.snd w)
    (sphereRoundSharpDeRhamTriple_enlarge_boundary n)
    (sphereNativeHomogeneous_enlarge_boundary n E F σ τ a hi ha) commutes

private theorem sphereRoundSharpDeRhamClass_eq_nativeHomogeneous
    (n : ℕ) (E F : SmoothFiniteComplexBundle (n := n) (OrthogonalSphere n))
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin n) ℝ) E.Fiber)
    (τ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin n) ℝ) F.Fiber)
    (e : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      Iso (fun x : OrthogonalSphere n ↦ CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ (SphereComplexifiedTangent n x)) 0) E.Fiber)
    (f : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      Iso (fun x : OrthogonalSphere n ↦ CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ (SphereComplexifiedTangent n x)) 1) F.Fiber)
    (he : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      e.IsEquivariant (sphereExteriorParityEquivariantStructure n 0) σ)
    (hf : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      f.IsEquivariant (sphereExteriorParityEquivariantStructure n 1) τ)
    {m : ℝ} (a : homogeneousGlobalSymbolSpace (n := n) (r := E.rank) (q := F.rank)
      E.Fiber F.Fiber m)
    (hi : IsEllipticGlobalSymbol E.Fiber F.Fiber a.val)
    (ha : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : OrthogonalSphere n)
      (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, OrthogonalGroupModel n) σ τ A a.val x ξ = a.val x ξ)
    (hsquare : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (x : OrthogonalSphere n) (v : TangentSpace (𝓡 n) x), v ≠ 0 →
        ∀ u : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent n x)) 0,
          f.linearEquiv x (sphereDeRhamSymbol n 0 ⟨x, v⟩ u) =
            a.val x ((orthogonalSphereRoundMetric n).inner x v) (e.linearEquiv x u)) :
    (sphereRoundSharpDeRhamTriple n).kZeroClass =
      equivariantHomogeneousSymbolKClass (n := n) (M := OrthogonalSphere n)
        𝓘(ℝ, OrthogonalGroupModel n) σ τ m a hi ha := by
  classical
  let C := CotangentTotalSpace (n := n) (M := OrthogonalSphere n)
  let P (x : OrthogonalSphere n) : Type :=
    CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent n x)) 0
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let even := sphereRoundSharpMap_parity_comparison n 0 E σ e he
  let odd := sphereRoundSharpMap_parity_comparison n 1 F τ f hf
  let d₀ := even.val
  let d₁ := odd.val
  have hd₀Equivariant := even.property.1
  have hd₁Equivariant := odd.property.1
  have hd₀ := even.property.2
  have hd₁ := odd.property.2
  let Z : Set C := cotangentZeroSet (n := n) (M := OrthogonalSphere n)
  have commutes (z : (Zᶜ : Set C)) (v : P z.val.proj) :=
    sphereRoundSharp_symbol_square n (U := E.Fiber) (V := F.Fiber)
      (fun x ↦ (e.linearEquiv x).toFun)
      (fun x ↦ (f.linearEquiv x).toFun)
      (fun x ξ w ↦ a.val x ξ w) hsquare z
      (d₀.linearEquiv z.val).toFun (d₁.linearEquiv z.val).toFun (hd₀ z.val) (hd₁ z.val) v
  exact sphereRoundSharp_class_eq_of_boundary_comparison n E F σ τ a hi ha
    d₀ d₁ hd₀Equivariant hd₁Equivariant commutes

-- Retain both iterated native pullback types and the exact original boundary maps.
/-- The specified native sphere symbol square identifies the two original equivariant K classes. -/
theorem equivariantHomogeneousSymbolKClass_eq_sphereDeRham
    (n : ℕ) (E F : SmoothFiniteComplexBundle (n := n) (OrthogonalSphere n))
    (σ : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin n) ℝ) E.Fiber)
    (τ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      EquivariantStructure (Matrix.orthogonalGroup (Fin n) ℝ) F.Fiber)
    (e : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      Iso (fun x : OrthogonalSphere n ↦ CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ (SphereComplexifiedTangent n x)) 0) E.Fiber)
    (f : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      Iso (fun x : OrthogonalSphere n ↦ CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ (SphereComplexifiedTangent n x)) 1) F.Fiber)
    (he : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      e.IsEquivariant (sphereExteriorParityEquivariantStructure n 0) σ)
    (hf : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      f.IsEquivariant (sphereExteriorParityEquivariantStructure n 1) τ)
    {m : ℝ} (a : homogeneousGlobalSymbolSpace (n := n) (r := E.rank) (q := F.rank)
      E.Fiber F.Fiber m)
    (hi : IsEllipticGlobalSymbol E.Fiber F.Fiber a.val)
    (ha : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : OrthogonalSphere n)
      (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap 𝓘(ℝ, OrthogonalGroupModel n) σ τ A a.val x ξ = a.val x ξ)
    (hsquare : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (x : OrthogonalSphere n) (v : TangentSpace (𝓡 n) x), v ≠ 0 →
        ∀ u : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent n x)) 0,
          f.linearEquiv x (sphereDeRhamSymbol n 0 ⟨x, v⟩ u) =
            a.val x ((orthogonalSphereRoundMetric n).inner x v) (e.linearEquiv x u)) :
    equivariantSupportTripleKZeroPullback
        ⟨(orthogonalSphereRoundMetric n).flatHomeomorph.symm,
          (orthogonalSphereRoundMetric n).flatHomeomorph.symm.continuous⟩
        (orthogonalSphereRoundMetric_flat_symm_equivariant n)
        (orthogonalSphereRoundMetric n).flatHomeomorph.symm.isProperMap
        (orthogonalSphereDeRhamClass n) =
      equivariantHomogeneousSymbolKClass 𝓘(ℝ, OrthogonalGroupModel n) σ τ m a hi ha := by
  let g := orthogonalSphereRoundMetric n
  let θ := sphereRoundSharpMap n
  have hθ := sphereRoundSharpMap_eq_flat_symm n
  have hθg := sphereRoundSharpMap_equivariant n
  have hproper := sphereRoundSharpMap_isProperMap n
  have hAclass := equivariantSupportTripleKZeroPullback_apply θ hθg hproper
    (equivariantSphereDeRhamTriple n 0)
  have hmaps := equivariantSupportPullback_eq_of_map_eq θ _ hθg
    (orthogonalSphereRoundMetric_flat_symm_equivariant n) hproper
    g.flatHomeomorph.symm.isProperMap hθ
  have hclass := sphereRoundSharpDeRhamClass_eq_nativeHomogeneous n E F σ τ e f he hf
    a hi ha hsquare
  exact (DFunLike.congr_fun hmaps (equivariantSphereDeRhamTriple n 0).kZeroClass).symm.trans
    (hAclass.trans hclass)

end AtiyahSinger

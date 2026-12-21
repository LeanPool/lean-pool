/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AssociatedSphereIndexInputs
public import LeanPool.AtiyahSinger.Analysis.EquivariantAnalyticIndexDiffeomorph
public import LeanPool.AtiyahSinger.Analysis.EquivariantAnalyticIndexModule
public import LeanPool.AtiyahSinger.Analysis.EquivariantSmoothIndexOrder
public import LeanPool.AtiyahSinger.Analysis.PositiveHodgeNativeRealization
public import LeanPool.AtiyahSinger.Analysis.SphereHodgeIndex
public import LeanPool.AtiyahSinger.Analysis.SphereHodgeNativeAction
public import LeanPool.AtiyahSinger.Analysis.SphereHodgeSymbolClass
public import LeanPool.AtiyahSinger.Geometry.ComplexifiedTangentFormBundle
public import LeanPool.AtiyahSinger.Geometry.SphereExteriorFormNaturality
public import LeanPool.AtiyahSinger.Geometry.SphereHodgeParitySymbol
public import LeanPool.AtiyahSinger.Geometry.SphereMusical
public import LeanPool.AtiyahSinger.Geometry.SphereReflectionMusical
public import LeanPool.AtiyahSinger.Topology.LowSphereTangentClasses
public import LeanPool.AtiyahSinger.Topology.SphereDeRhamClass
public import LeanPool.AtiyahSinger.Topology.TangentCotangentKZero

/-!
# The original sphere index on its native tangent K group

Public module ID: M1012.

AL03 transports the existing cotangent analytic index by proper pullback
along the inverse of the specified round musical homeomorphism. Both group
actions are the original derivative and inverse-differential actions. The
result is linear over the full representation ring and is invariant under
the actual tangent lift of vertical reflection.

The value on `orthogonalSphereDeRhamClass` is compared with the actual smooth
Hodge operator's kernel-minus-cokernel representation. The source Koszul map
is wedge plus contraction. With the project's D_j = -i partial_j convention,
the Hodge principal map is i times wedge minus contraction. Multiplication by
i^p in exterior degree p gives the exact parity-preserving conjugacy; these
maps must not be called literally equal. The real round metric is extended
complex-linearly to identify tangent exterior powers with covariant forms.

Sources: SG II.5, pp.123--126; III.9, pp.211--212; III.13, pp.247 and 253;
ASI I section 8, pp.523--524. The explicit bundle-model, phase, and equivariant
order-reduction comparison is a project supplement, using the actual
equivariant invertible radial PDO. Dimension zero is retained.
No equality of analytic and topological indices is assumed.
Reflection naturality and representation linearity hold on the original full K group.
The comparison retains the original smooth kernel and the actual range quotient.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle
open scoped Manifold ContDiff


attribute [local instance] continuousSMul_orthogonalSphere
  continuousSMul_orthogonalSphereTangent continuousSMul_orthogonalSphereCotangent
  t2Space_cotangent locallyCompactSpace_cotangent tangentBundleFullChartedSpace

/-- Proper pullback by the inverse round musical map sends actual tangent classes to cotangent. -/
def orthogonalSphereMusicalKMap (r : ℕ) :
    EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
        (TangentBundle (𝓡 r) (OrthogonalSphere r)) →+
      EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
        (CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) :=
  equivariantSupportTripleKZeroPullback
    ⟨(orthogonalSphereRoundMetric r).flatHomeomorph.symm,
      (orthogonalSphereRoundMetric r).flatHomeomorph.symm.continuous⟩
    (orthogonalSphereRoundMetric_flat_symm_equivariant r)
    (orthogonalSphereRoundMetric r).flatHomeomorph.symm.isProperMap

/-- Forgetting the equivariant musical class gives its ordinary tangent-to-cotangent transport. -/
theorem orthogonalSphereMusicalKMap_forget (r : ℕ)
    (u : EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
      (TangentBundle (𝓡 r) (OrthogonalSphere r))) :
    letI : T2Space (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
      (tangentBundle_topology (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)).1
    letI : LocallyCompactSpace (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) _
    supportTripleKZeroToCompactSupport
      (equivariantSupportTripleKZeroForget (orthogonalSphereMusicalKMap r u)) =
        tangentCotangentKZeroEquiv (orthogonalSphereRoundMetric r)
          (supportTripleKZeroToCompactSupport (equivariantSupportTripleKZeroForget u)) := by
  let : T2Space (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
    (tangentBundle_topology (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)).1
  let : LocallyCompactSpace (TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) _
  let g := orthogonalSphereRoundMetric r
  let f : C(CotangentTotalSpace (n := r) (M := OrthogonalSphere r),
      TangentBundle (𝓡 r) (OrthogonalSphere r)) :=
    ⟨g.flatHomeomorph.symm, g.flatHomeomorph.symm.continuous⟩
  have h₁ := DFunLike.congr_fun (equivariantSupportTripleKZeroForget_pullback f
    (orthogonalSphereRoundMetric_flat_symm_equivariant r) g.flatHomeomorph.symm.isProperMap) u
  have h₂ := DFunLike.congr_fun (supportTripleKZeroToCompactSupport_pullback f
    g.flatHomeomorph.symm.isProperMap) (equivariantSupportTripleKZeroForget u)
  exact (congrArg supportTripleKZeroToCompactSupport h₁).trans h₂

/-- The existing full sphere analytic index applied after that same round musical transport. -/
def orthogonalSphereTangentAnalyticIndex (r : ℕ) :
    EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
        (TangentBundle (𝓡 r) (OrthogonalSphere r)) →+
      RepresentationGrothendieckGroup (Matrix.orthogonalGroup (Fin r) ℝ) :=
  (orthogonalSphereAnalyticIndex r).comp (orthogonalSphereMusicalKMap r)

open scoped Matrix.Norms.L2Operator in
/-- The transported original analytic index is linear over the same full representation ring. -/
theorem orthogonalSphereTangentAnalyticIndex_smul (r : ℕ)
    (a : RepresentationGrothendieckGroup (Matrix.orthogonalGroup (Fin r) ℝ))
    (z : EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
      (TangentBundle (𝓡 r) (OrthogonalSphere r))) :
    orthogonalSphereTangentAnalyticIndex r (a • z) =
      a • orthogonalSphereTangentAnalyticIndex r z := by
  -- Use the original compact orthogonal Lie group, sphere action and native cotangent lift.
  let := orthogonalGroupChartedSpace r
  let := lieGroup_orthogonalGroup r
  let := compactSpace_orthogonalGroup r
  let : MeasurableSpace (Matrix.orthogonalGroup (Fin r) ℝ) :=
    borel (Matrix.orthogonalGroup (Fin r) ℝ)
  let : BorelSpace (Matrix.orthogonalGroup (Fin r) ℝ) := ⟨rfl⟩
  let : MeasurableSpace (OrthogonalSphere r) := borel (OrthogonalSphere r)
  let : BorelSpace (OrthogonalSphere r) := ⟨rfl⟩
  -- The same proper inverse round-musical pullback respects every virtual representation.
  change orthogonalSphereAnalyticIndex r (orthogonalSphereMusicalKMap r (a • z)) = _
  rw [show orthogonalSphereMusicalKMap r (a • z) =
    a • orthogonalSphereMusicalKMap r z from
      equivariantSupportTripleKZeroPullback_smul _ _ _ a z]
  -- Compose with full representation-linearity of the original analytic index.
  exact equivariantAnalyticIndexMap_smul
    (VG := OrthogonalGroupModel r) (G := Matrix.orthogonalGroup (Fin r) ℝ)
    (n := r) (M := OrthogonalSphere r) a (orthogonalSphereMusicalKMap r z)

attribute [local instance] sphereComplexifiedTangentTopology exteriorTopology
  exteriorParityTopology isFiniteRank_sphereComplexifiedTangent isFiniteRank_exteriorParity

private theorem bundleIso_equivariant_of_coordinates {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] {U V Middle : X → Type*}
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℂ (U x)]
    [TopologicalSpace (TotalSpace Unit U)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace Unit V)]
    (σ : EquivariantStructure G U) (τ : EquivariantStructure G V) (iso : Iso U V)
    (encode : ∀ x, U x → Middle x) (decode : ∀ x, Middle x → V x)
    (act : ∀ (g : G) x, Middle x → Middle (g • x))
    (hiso : ∀ x u, iso.linearEquiv x u = decode x (encode x u))
    (hencode : ∀ g x u, encode (g • x) (σ.linearMap g x u) = act g x (encode x u))
    (hdecode : ∀ g x a, τ.linearMap g x (decode x a) = decode (g • x) (act g x a)) :
    iso.IsEquivariant σ τ := by
  intro g x u
  exact (hiso (g • x) (σ.linearMap g x u)).trans
    ((congrArg (decode (g • x)) (hencode g x u)).trans
    ((hdecode g x (encode x u)).symm.trans
      (congrArg (τ.linearMap g x) (hiso x u).symm)))

private theorem sphereHodgePhaseCoordinates (r : ℕ) (x : OrthogonalSphere r)
    (v : TangentSpace (𝓡 r) x)
    (u : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) 0) :
    let g := orthogonalSphereRoundMetric r
    let U₀ := exteriorHodgePhaseBundleIso (SphereComplexifiedTangent r)
      (sphereComplexifiedRoundMetric r) 0
    let U₁ := exteriorHodgePhaseBundleIso (SphereComplexifiedTangent r)
      (sphereComplexifiedRoundMetric r) 1
    complexifiedTangentOddFormEquiv g x (U₁.linearEquiv x (sphereDeRhamSymbol r 0 ⟨x, v⟩ u)) =
      fun q ↦ ∑ p, differentialFormHodgeSymbolComponent g p.val.val q.val.val x v
        (complexifiedTangentEvenFormEquiv g x (U₀.linearEquiv x u) p) := by
  intro g U₀ U₁
  let core := (sphereComplexifiedRoundMetric r).toCore x
  let : NormedAddCommGroup (SphereComplexifiedTangent r x) := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ (SphereComplexifiedTangent r x) := InnerProductSpace.ofCore core.toCore
  have h₀ := LinearEquiv.congr_fun (exteriorHodgePhaseBundleIso_eq
    (SphereComplexifiedTangent r) (sphereComplexifiedRoundMetric r) 0 x) u
  have h₁ := LinearEquiv.congr_fun (exteriorHodgePhaseBundleIso_eq
    (SphereComplexifiedTangent r) (sphereComplexifiedRoundMetric r) 1 x)
    (sphereDeRhamSymbol r 0 ⟨x, v⟩ u)
  have hs := sphereDeRhamSymbol_hodge_components r ⟨x, v⟩ u
  exact (congrArg (complexifiedTangentOddFormEquiv g x) h₁).trans
    (hs.trans (congrArg (fun a (q : {q : Fin (r + 1) // Odd q.val}) ↦
      ∑ p : {p : Fin (r + 1) // Even p.val}, differentialFormHodgeSymbolComponent
        g p.val.val q.val.val x v (complexifiedTangentEvenFormEquiv g x a p)) h₀.symm))

private theorem sphereHodgeNativeSymbolSquare (r : ℕ)
    (E F : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (e : ∀ x, ((p : {p : Fin (r + 1) // Even p.val}) →
      DifferentialFormFiber (n := r) p.val.val x) ≃ₗ[ℂ] E.Fiber x)
    (f : ∀ x, ((p : {p : Fin (r + 1) // Odd p.val}) →
      DifferentialFormFiber (n := r) p.val.val x) ≃ₗ[ℂ] F.Fiber x)
    (e₀ : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      Iso (fun x ↦ CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) 0) E.Fiber)
    (f₀ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      Iso (fun x ↦ CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) 1) F.Fiber)
    (he₀ : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      ∀ x u, e₀.linearEquiv x u =
        e x (complexifiedTangentEvenFormEquiv (orthogonalSphereRoundMetric r) x u))
    (hf₀ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ x u, f₀.linearEquiv x u =
        f x (complexifiedTangentOddFormEquiv (orthogonalSphereRoundMetric r) x u))
    (b : homogeneousGlobalSymbolSpace (n := r) (r := E.rank) (q := F.rank) E.Fiber F.Fiber 1)
    (hb : ∀ (x : OrthogonalSphere r) (v : EuclideanSpace ℝ (Fin r)) u,
      b.val x ((orthogonalSphereRoundMetric r).inner x v) (e x u) = f x (fun q ↦ ∑ p,
        differentialFormHodgeSymbolComponent (orthogonalSphereRoundMetric r)
          p.val.val q.val.val x v (u p))) :
    letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    let U₀ := exteriorHodgePhaseBundleIso (SphereComplexifiedTangent r)
      (sphereComplexifiedRoundMetric r) 0
    let U₁ := exteriorHodgePhaseBundleIso (SphereComplexifiedTangent r)
      (sphereComplexifiedRoundMetric r) 1
    ∀ (x : OrthogonalSphere r) (v : TangentSpace (𝓡 r) x)
      (u : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) 0),
      (U₁.trans f₀).linearEquiv x (sphereDeRhamSymbol r 0 ⟨x, v⟩ u) =
        b.val x ((orthogonalSphereRoundMetric r).inner x v) ((U₀.trans e₀).linearEquiv x u) := by
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  intro U₀ U₁ x v u
  let g := orthogonalSphereRoundMetric r
  let a := U₀.linearEquiv x u
  let c := U₁.linearEquiv x (sphereDeRhamSymbol r 0 ⟨x, v⟩ u)
  have hcoordinates := sphereHodgePhaseCoordinates r x v u
  exact (hf₀ x c).trans ((congrArg (f x) hcoordinates).trans
    ((hb x v (complexifiedTangentEvenFormEquiv g x a)).symm.trans
      (congrArg (b.val x (g.inner x v)) (he₀ x a).symm)))

private theorem sphereHodgeNativeSymbol_elliptic (r : ℕ)
    (E F : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (d₀ : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      Iso (fun x ↦ CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) 0) E.Fiber)
    (d₁ : letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      Iso (fun x ↦ CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) 1) F.Fiber)
    (b : homogeneousGlobalSymbolSpace (n := r) (r := E.rank) (q := F.rank) E.Fiber F.Fiber 1)
    (hsquare : letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
      letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∀ (x : OrthogonalSphere r) (v : TangentSpace (𝓡 r) x)
        (u : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) 0),
        d₁.linearEquiv x (sphereDeRhamSymbol r 0 ⟨x, v⟩ u) =
          b.val x ((orthogonalSphereRoundMetric r).inner x v) (d₀.linearEquiv x u)) :
    IsEllipticGlobalSymbol E.Fiber F.Fiber b.val := by
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let g := orthogonalSphereRoundMetric r
  intro x ξ hξ
  let v := g.sharp x ξ
  have hv : v ≠ 0 := by
    intro hv
    apply hξ
    rw [← (g.sharp_flat_inverse x 0 ξ).2, show g.sharp x ξ = 0 from hv, map_zero]
  have hvector : sphereDeRhamVector r 0 ⟨x, v⟩ ≠ 0 := by
    intro h
    exact hv (((sphereDeRhamVector_properties r).1 0 ⟨x, v⟩).mp h |>.1)
  let L := ((d₀.linearEquiv x).symm.trans
    (sphereDeRhamSymbolEquiv r 0 ⟨x, v⟩ hvector)).trans (d₁.linearEquiv x)
  have hL : (b.val x ξ : E.Fiber x → F.Fiber x) = L := by
    funext w
    have hs := hsquare x v ((d₀.linearEquiv x).symm w)
    have ha := congrArg (b.val x (g.inner x v))
      ((d₀.linearEquiv x).apply_symm_apply w)
    have hb := congrArg (fun α ↦ b.val x α w) (g.sharp_flat_inverse x 0 ξ).2
    exact (hs.trans (ha.trans hb)).symm
  rw [hL]
  exact L.bijective

-- Retain one native realization through both actions, the symbol square and the full index.
open scoped Matrix.Norms.L2Operator in
/-- The actual tangent exterior class has the original round Hodge operator's full index. -/
theorem orthogonalSphereTangentAnalyticIndex_deRhamClass (r : ℕ) :
    orthogonalSphereTangentAnalyticIndex r (orthogonalSphereDeRhamClass r) =
      orthogonalSphereDeRhamIndex r := by
  classical
  let g := orthogonalSphereRoundMetric r
  let IG := 𝓘(ℝ, OrthogonalGroupModel r)
  let := lieGroup_orthogonalGroup r
  let := compactSpace_orthogonalGroup r
  let : MeasurableSpace (Matrix.orthogonalGroup (Fin r) ℝ) :=
    borel (Matrix.orthogonalGroup (Fin r) ℝ)
  let : BorelSpace (Matrix.orthogonalGroup (Fin r) ℝ) := ⟨rfl⟩
  let := g.isSmoothPositiveMeasure_riemannianVolume
  -- One realization fixes the original operator, both native bundles and all section coordinates.
  obtain ⟨E, F, e, f, Φ, hΦ, Ψ, hΨ, _, _, _, _, P, hP, b, hb, hprincipal⟩ :=
    exists_positiveHodgeDirac_nativeRealization g
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  obtain ⟨σ, hσ, τ, hτ, hσfiber, hτfiber, hΦaction, hΨaction, hPequiv⟩ :=
    exists_sphereHodgeNativeAction r E F e f Φ hΦ Ψ hΨ
  have hPg := hPequiv P hP
  obtain ⟨e₀, f₀, he₀, hf₀⟩ :=
    exists_sphereComplexifiedTangentFormIso r E F e f Φ hΦ Ψ hΨ
  -- The metric exterior maps intertwine the same derivative and inverse-pullback actions.
  have hequiv := bundleIso_equivariant_of_coordinates
    (sphereExteriorParityEquivariantStructure r 0) σ e₀
    (fun x u ↦ complexifiedTangentEvenFormEquiv g x u) (fun x a ↦ e x a)
    (fun A x a p ↦ (a p).compContinuousLinearMap
      (mfderiv (𝓡 r) (𝓡 r) (fun z : OrthogonalSphere r ↦ A⁻¹ • z) (A • x)))
    he₀ (complexifiedTangentEvenFormEquiv_sphere_naturality r) hσfiber
  have hfequiv := bundleIso_equivariant_of_coordinates
    (sphereExteriorParityEquivariantStructure r 1) τ f₀
    (fun x u ↦ complexifiedTangentOddFormEquiv g x u) (fun x a ↦ f x a)
    (fun A x a p ↦ (a p).compContinuousLinearMap
      (mfderiv (𝓡 r) (𝓡 r) (fun z : OrthogonalSphere r ↦ A⁻¹ • z) (A • x)))
    hf₀ (complexifiedTangentOddFormEquiv_sphere_naturality r) hτfiber
  let U₀ := exteriorHodgePhaseBundleIso (SphereComplexifiedTangent r)
    (sphereComplexifiedRoundMetric r) 0
  let U₁ := exteriorHodgePhaseBundleIso (SphereComplexifiedTangent r)
    (sphereComplexifiedRoundMetric r) 1
  let d₀ := U₀.trans e₀
  let d₁ := U₁.trans f₀
  have hd₀ := (exteriorHodgePhaseBundleIso_sphere_isEquivariant r 0).trans hequiv
  have hd₁ := (exteriorHodgePhaseBundleIso_sphere_isEquivariant r 1).trans hfequiv
  -- The actual degree phase gives the exact symbol square, including at the zero section.
  have hsquare := sphereHodgeNativeSymbolSquare r E F e f e₀ f₀ he₀ hf₀ b hb
  -- Off zero, this same square identifies the symbol with the actual Koszul equivalence.
  have hi := sphereHodgeNativeSymbol_elliptic r E F d₀ d₁ b hsquare
  obtain ⟨R⟩ := nonempty_quantizationPresentation (n := r)
    (r := E.rank) (q := F.rank) (E := E.Fiber) (F := F.Fiber)
  have hp := hprincipal R
  have hbg : ∀ (A : Matrix.orthogonalGroup (Fin r) ℝ) (x : OrthogonalSphere r)
      (ξ : CotangentFiber (n := r) x), ξ ≠ 0 →
        equivariantGlobalSymbolLinearMap IG σ τ A b.val x ξ = b.val x ξ := by
    intro A
    let action := equivariantPrincipalSymbolRepresentation IG σ τ hσ hτ 1 A
    have hPsymbol := P.equivariant_principalSymbol IG σ τ hσ hτ hPg A
    exact (QuantizationPresentation.equivariant_regularizedSymbol_class_eq_iff
      IG σ τ hσ hτ R R 1 b b A).mp
      ((congrArg action hp).symm.trans (hPsymbol.trans hp))
  -- The original inverse-musical class is this exact native homogeneous symbol class.
  have hclass := equivariantHomogeneousSymbolKClass_eq_sphereDeRham
    r E F σ τ d₀ d₁ hd₀ hd₁ b hi hbg (fun x v _ u ↦ hsquare x v u)
  change orthogonalSphereAnalyticIndex r (orthogonalSphereMusicalKMap r
    (orthogonalSphereDeRhamClass r)) = orthogonalSphereDeRhamIndex r
  -- Real-order evaluation uses an actual equivariant invertible radial PDO and preserves
  -- the original smooth kernel and range quotient; no specified spectral power is needed here.
  have hindex := (equivariantAnalyticIndexMap_eq_smooth_of_homogeneous σ τ hσ hτ
    g.riemannianVolume P hPg R b hp hi hbg).trans
      (P.smoothEquivariantAnalyticIndex_eq_orthogonalSphereDeRhamIndex
        r E F σ τ hσ hτ Φ Ψ hΦaction hΨaction hPg
        ((P.isElliptic_iff_homogeneous R b hp).mpr hi) hP)
  -- The original index uses the Borel presentation of this same measurable structure.
  have hmap : orthogonalSphereAnalyticIndex r = equivariantAnalyticIndexMap
      (VG := OrthogonalGroupModel r) (G := Matrix.orthogonalGroup (Fin r) ℝ)
      (n := r) (M := OrthogonalSphere r) := by
    simp only [orthogonalSphereAnalyticIndex, id_eq]
    congr 1
    · exact (BorelSpace.measurable_eq (α := OrthogonalSphere r)).symm
    · exact proof_irrel_heq _ _
  exact (congrArg (orthogonalSphereAnalyticIndex r) hclass).trans
    ((DFunLike.congr_fun hmap _).trans hindex)

open scoped Matrix.Norms.L2Operator in
/-- The same analytic index is invariant under the genuine base-reflection tangent pullback. -/
theorem orthogonalSphereTangentAnalyticIndex_reflectionPullback (r : ℕ)
    (z : EquivariantSupportTripleKZero (Matrix.orthogonalGroup (Fin r) ℝ)
      (TangentBundle (𝓡 r) (OrthogonalSphere r))) :
    orthogonalSphereTangentAnalyticIndex r (orthogonalSphereReflectionPullback r z) =
      orthogonalSphereTangentAnalyticIndex r z := by
  /- Stage 1: the original ambient vertical reflection is an isometry for
  the specified round metric. The chain rule and the ambient metric formula
  show that its derivative lift is carried by flat to the inverse-dual
  cotangent lift of this same sphere diffeomorphism. Consequently the two
  proper pullbacks commute with the inverse-flat transport defining the
  displayed tangent index, in the original equivariant support groups.
  Stage 2: represent a cotangent class by actual equivariant elliptic
  symbols on its finite invariant clopen rank partition. Pulling a symbol
  along that cotangent lift is realized by conjugating its actual operator
  with pullback of smooth sections by the same base diffeomorphism. Native
  coordinate covariance preserves the original principal-symbol class.
  Vertical reflection commutes with O(r), so these section comparisons
  intertwine the same group actions on the actual kernels and smooth range
  quotients. Their full representation-valued indices therefore agree.
  Stage 3: apply the existing K-index evaluation and its finite-piece
  assembly. Reflection may permute pieces; the sum is unchanged. In dimension
  zero it simply permutes the two actual points. This invariance concerns
  the derivative of a base diffeomorphism; fiber reversal theta has a
  different action and is not asserted to preserve the index. -/
  let := orthogonalGroupChartedSpace r
  let := lieGroup_orthogonalGroup r
  let := compactSpace_orthogonalGroup r
  let : MeasurableSpace (Matrix.orthogonalGroup (Fin r) ℝ) :=
    borel (Matrix.orthogonalGroup (Fin r) ℝ)
  let : BorelSpace (Matrix.orthogonalGroup (Fin r) ℝ) := ⟨rfl⟩
  let : MeasurableSpace (OrthogonalSphere r) := borel (OrthogonalSphere r)
  let : BorelSpace (OrthogonalSphere r) := ⟨rfl⟩
  let D := orthogonalSphereVerticalDiffeomorph r
  let C : C(CotangentTotalSpace (n := r) (M := OrthogonalSphere r),
      CotangentTotalSpace (n := r) (M := OrthogonalSphere r)) :=
    ⟨cotangentDiffeomorph D, (cotangentDiffeomorph D).continuous⟩
  let pull := equivariantSupportTripleKZeroPullback C
    (orthogonalSphereVerticalCotangent_equivariant r) (cotangentDiffeomorph D).isProperMap
  -- The chosen round musical map commutes with these same two reflection lifts.
  have hmusical : orthogonalSphereMusicalKMap r (orthogonalSphereReflectionPullback r z) =
      pull (orthogonalSphereMusicalKMap r z) := by
    unfold orthogonalSphereMusicalKMap orthogonalSphereReflectionPullback
    change (equivariantSupportTripleKZeroPullback _ _ _)
      ((equivariantSupportTripleKZeroPullback _ _ _) z) =
        (equivariantSupportTripleKZeroPullback _ _ _)
          ((equivariantSupportTripleKZeroPullback _ _ _) z)
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
      ← equivariantSupportTripleKZeroPullback_comp,
      ← equivariantSupportTripleKZeroPullback_comp]
    congr 1
    congr 1
    apply ContinuousMap.ext
    intro w
    exact (orthogonalSphereRoundMetric_flat_symm_reflection r w).symm
  have hbase (A : Matrix.orthogonalGroup (Fin r) ℝ) (x : OrthogonalSphere r) :
      D.symm (A • x) = A • D.symm x := by
    apply Subtype.ext
    rfl
  -- Whole-family naturality permits varying ranks and compares the full defect representations.
  change orthogonalSphereAnalyticIndex r
    (orthogonalSphereMusicalKMap r (orthogonalSphereReflectionPullback r z)) = _
  rw [hmusical]
  exact equivariantAnalyticIndexMap_diffeomorphPullback
    (VG := OrthogonalGroupModel r) (G := Matrix.orthogonalGroup (Fin r) ℝ)
    D.symm hbase (orthogonalSphereVerticalCotangent_equivariant r)
    (orthogonalSphereMusicalKMap r z)

end AtiyahSinger

/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.EquivariantSymbolIndexTensor
public import LeanPool.AtiyahSinger.Geometry.EquivariantNativeTensor
public import LeanPool.AtiyahSinger.Topology.EquivariantRepresentationNaturality

/-!
# Actual representation tensors of homogeneous elliptic symbols

Public module ID: M0505.

One tensor representative simultaneously realizes the representation-ring
action on the original equivariant support K class and multiplication of
the full analytic index. The native models, finite coordinate symbol, and
the original tensor triple use the same bundle comparisons throughout.
This is the geometric finite-coefficient step in SG III.9 and III.13;
virtual coefficients and arbitrary clopen families are handled by descent.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle MeasureTheory
open scoped Manifold ContDiff TensorProduct BigOperators


variable {VG G : Type*} [NormedAddCommGroup VG] [NormedSpace ℝ VG]
  [FiniteDimensional ℝ VG]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace VG G]
  [LieGroup 𝓘(ℝ, VG) ∞ G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [CompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [MulAction G M] [ContinuousSMul G M]
  [ContMDiffSMul 𝓘(ℝ, VG) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]

attribute [local instance] trivialTopology isFiniteRank_trivial tensorTopology isFiniteRank_tensor
  isFiniteRank_pullback t2Space_cotangent locallyCompactSpace_cotangent

private theorem tensor_symbol_eq_of_coordinates
    {k : ℕ} {U V E F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (e : ((Fin k → ℂ) ⊗[ℂ] U) ≃ₗ[ℂ] E) (f : ((Fin k → ℂ) ⊗[ℂ] V) ≃ₗ[ℂ] F)
    (a : U →ₗ[ℂ] V) (s : E →ₗ[ℂ] F)
    (h : ∀ w i, finiteTensorCoordinates k V (f.symm (s w)) i =
      a (finiteTensorCoordinates k U (e.symm w) i)) (v : (Fin k → ℂ) ⊗[ℂ] U) :
    f (TensorProduct.map LinearMap.id a v) = s (e v) := by
  have hmap : f.toLinearMap.comp (TensorProduct.map LinearMap.id a) = s.comp e.toLinearMap := by
    apply TensorProduct.ext'
    intro c w
    apply ((f.symm.trans (finiteTensorCoordinates k V))).injective
    funext i
    change finiteTensorCoordinates k V (f.symm (f (TensorProduct.map LinearMap.id a
      (c ⊗ₜ[ℂ] w)))) i = finiteTensorCoordinates k V (f.symm (s (e (c ⊗ₜ[ℂ] w)))) i
    rw [f.symm_apply_apply, TensorProduct.map_tmul, LinearMap.id_apply, h, e.symm_apply_apply]
    simp only [finiteTensorCoordinates, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, map_smul]
  exact DFunLike.congr_fun hmap v

private theorem relative_tensorLeft_linearMap_apply
    {X : Type*} [TopologicalSpace X] {U V : X → Type*}
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℂ (U x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace Unit U)] [TopologicalSpace (TotalSpace Unit V)]
    [IsFiniteRank U] [IsFiniteRank V] {K : Set X} (T : FiniteBundle X)
    (a : RelativeTriple U V K) (x : K) (b : U x →ₗ[ℂ] V x)
    (hb : ∀ w, a.linearEquiv x w = b w) (v : T.Fiber x ⊗[ℂ] U x) :
    (a.tensorLeft T.Fiber).linearEquiv x v = TensorProduct.map LinearMap.id b v := by
  let boundary : (T.Fiber x ⊗[ℂ] U x) ≃ₗ[ℂ] (T.Fiber x ⊗[ℂ] V x) :=
    (a.tensorLeft T.Fiber).linearEquiv x
  have h : boundary.toLinearMap = TensorProduct.map LinearMap.id b := by
    apply TensorProduct.ext'
    intro t w
    exact (RelativeTriple.tensorLeft_tmul T.Fiber a x t w).trans
      ((congrArg (fun u ↦ t ⊗ₜ[ℂ] u) (hb w)).trans
        (TensorProduct.map_tmul LinearMap.id b t w).symm)
  exact DFunLike.congr_fun h v

omit [FiniteDimensional ℝ VG] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
private theorem tensor_elliptic_kClass_of_coordinates
    (a b : EquivariantEllipticSymbolData (n := n) (M := M) (VG := VG) (G := G))
    (ρ : FiniteContinuousRepresentation G) :
    letI := modelTopology (EuclideanSpace ℂ (Fin a.source.rank)) a.source.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin a.target.rank)) a.target.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin b.source.rank)) b.source.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin b.target.rank)) b.target.Fiber
    ∀ (e : Iso (fun x ↦ (Fin ρ.dimension → ℂ) ⊗[ℂ] a.source.Fiber x) b.source.Fiber)
      (f : Iso (fun x ↦ (Fin ρ.dimension → ℂ) ⊗[ℂ] a.target.Fiber x) b.target.Fiber),
      (∀ (g : G) (x : M) v,
        e.linearEquiv (g • x)
          (TensorProduct.map (ρ.representation g).toLinearMap (a.sourceAction.linearMap g x) v) =
          b.sourceAction.linearMap g x (e.linearEquiv x v)) →
      (∀ (g : G) (x : M) v,
        f.linearEquiv (g • x)
          (TensorProduct.map (ρ.representation g).toLinearMap (a.targetAction.linearMap g x) v) =
          b.targetAction.linearMap g x (f.linearEquiv x v)) →
      (∀ (x : M) (ξ : CotangentFiber (n := n) x) (v : b.source.Fiber x) i,
        finiteTensorCoordinates ρ.dimension (a.target.Fiber x)
          ((f.linearEquiv x).symm (b.symbol.val x ξ v)) i =
          a.symbol.val x ξ (finiteTensorCoordinates ρ.dimension (a.source.Fiber x)
            ((e.linearEquiv x).symm v) i)) →
      b.kClass = finiteRepresentationClass ρ • a.kClass := by
  classical
  let IG := 𝓘(ℝ, VG)
  let E₀ := a.source
  let F₀ := a.target
  let E := b.source
  let F := b.target
  let := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
  intro e f heg hfg hvalue
  let σE := b.sourceAction
  let σF := b.targetAction
  let S := b.symbol
  have hi := b.elliptic
  have hs := b.equivariant
  let := smoothCotangentMulAction (n := n) (G := G) (M := M) IG
  let := contMDiffSMul_smoothCotangent (n := n) (G := G) (M := M) IG
  let : ContinuousSMul G (CotangentTotalSpace (n := n) (M := M)) :=
    ContMDiffSMul.continuousSMul (I := IG)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, CotangentModel n)) ∞
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let πM := cotangentProjection (n := n) (M := M)
  let A := EquivariantSupportBundleTriple.ofBoundary
    (FiniteBundle.ofFamily ((πM : _ → M) *ᵖ E₀.Fiber))
    (FiniteBundle.ofFamily ((πM : _ → M) *ᵖ F₀.Fiber))
    (ellipticSymbolTriple a.symbol.val a.symbol.property.1.continuous a.elliptic)
    (a.sourceAction.pullback πM (fun _ _ ↦ rfl))
    (a.targetAction.pullback πM (fun _ _ ↦ rfl))
    (ellipticSymbolTriple_isEquivariant IG a.sourceAction a.targetAction a.symbol.val
      a.symbol.property.1.continuous a.elliptic a.equivariant)
  let B := EquivariantSupportBundleTriple.ofBoundary
    (FiniteBundle.ofFamily ((πM : _ → M) *ᵖ E.Fiber))
    (FiniteBundle.ofFamily ((πM : _ → M) *ᵖ F.Fiber))
    (ellipticSymbolTriple S.val S.property.1.continuous hi)
    (σE.pullback πM (fun _ _ ↦ rfl)) (σF.pullback πM (fun _ _ ↦ rfl))
    (ellipticSymbolTriple_isEquivariant IG σE σF S.val S.property.1.continuous hi hs)
  let u (J : FiniteBundle M) :=
    (pullbackTensorIso (E := (FiniteBundle.trivial M ρ.dimension).Fiber)
      (F := J.Fiber) πM).trans
      ((pullbackTrivialIso πM ρ.dimension).tensor (Iso.refl (J.pullback πM).Fiber))
  have hu (J : FiniteBundle M) (z : CotangentTotalSpace (n := n) (M := M))
      (v : (Fin ρ.dimension → ℂ) ⊗[ℂ] J.Fiber z.proj) :
      (u J).linearEquiv z v = v := by
    have hl : ((u J).linearEquiv z).toLinearMap = LinearMap.id := by
      apply TensorProduct.ext'
      intro t w
      change (pullbackTrivialIso πM ρ.dimension).linearEquiv z t ⊗ₜ[ℂ] w = t ⊗ₜ[ℂ] w
      rw [pullbackTrivialIso_apply]
    exact DFunLike.congr_fun hl v
  let jE := (u (FiniteBundle.ofFamily E₀.Fiber)).symm.trans (e.pullback πM)
  let jF := (u (FiniteBundle.ofFamily F₀.Fiber)).symm.trans (f.pullback πM)
  have hjEval (J T : FiniteBundle M) (e : Iso
      (fun x ↦ (Fin ρ.dimension → ℂ) ⊗[ℂ] J.Fiber x) T.Fiber)
      (z : CotangentTotalSpace (n := n) (M := M))
      (v : (Fin ρ.dimension → ℂ) ⊗[ℂ] J.Fiber z.proj) :
      ((u J).symm.trans (e.pullback πM)).linearEquiv z v = e.linearEquiv z.proj v := by
    change e.linearEquiv z.proj (((u J).linearEquiv z).symm v) = _
    have hv : ((u J).linearEquiv z).symm v = v := by
      apply ((u J).linearEquiv z).injective
      exact ((u J).linearEquiv z).apply_symm_apply v |>.trans (hu J z v).symm
    exact congrArg (e.linearEquiv z.proj) hv
  have hjE (z : CotangentTotalSpace (n := n) (M := M)) (v) :
      jE.linearEquiv z v = e.linearEquiv z.proj v :=
    hjEval (FiniteBundle.ofFamily E₀.Fiber) (FiniteBundle.ofFamily E.Fiber) e z v
  have hjF (z : CotangentTotalSpace (n := n) (M := M)) (v) :
      jF.linearEquiv z v = f.linearEquiv z.proj v :=
    hjEval (FiniteBundle.ofFamily F₀.Fiber) (FiniteBundle.ofFamily F.Fiber) f z v
  -- The original tensor triple and this symbol share the same zero-section control.
  have hIso : (A.tensorRepresentation ρ).IsIsomorphic B := by
    refine ⟨cotangentZeroSet, isCompact_cotangentZeroSet,
      B.2.isEquivariant.invariant_control, Set.Subset.rfl, Set.Subset.rfl,
      jE, jF, ?_, ?_, ?_⟩
    · intro g z v
      change jE.linearEquiv (g • z)
        (TensorProduct.map (ρ.representation g).toLinearMap
          (a.sourceAction.linearMap g z.proj) v) =
        σE.linearMap g z.proj (jE.linearEquiv z v)
      let u := TensorProduct.map (ρ.representation g).toLinearMap
        (a.sourceAction.linearMap g z.proj) v
      exact (hjE (g • z) u).trans ((heg g z.proj v).trans
        (congrArg (σE.linearMap g z.proj) (hjE z v)).symm)
    · intro g z v
      change jF.linearEquiv (g • z)
        (TensorProduct.map (ρ.representation g).toLinearMap
          (a.targetAction.linearMap g z.proj) v) =
        σF.linearMap g z.proj (jF.linearEquiv z v)
      let u := TensorProduct.map (ρ.representation g).toLinearMap
        (a.targetAction.linearMap g z.proj) v
      exact (hjF (g • z) u).trans ((hfg g z.proj v).trans
        (congrArg (σF.linearMap g z.proj) (hjF z v)).symm)
    · intro z v
      simp only [CompactSupportTriple.enlarge, Iso.restrictTo_apply]
      change jF.linearEquiv z.val
        (((ellipticSymbolTriple a.symbol.val
          a.symbol.property.1.continuous a.elliptic).boundary.tensorLeft
            (FiniteBundle.trivial _ ρ.dimension).Fiber).linearEquiv z v) =
        (ellipticSymbolTriple S.val S.property.1.continuous hi).boundary.linearEquiv z
          (jE.linearEquiv z.val v)
      let aOriginal := ellipticSymbolTriple a.symbol.val a.symbol.property.1.continuous a.elliptic
      let leftBundle := FiniteBundle.trivial (CotangentTotalSpace (n := n) (M := M)) ρ.dimension
      let aBoundary := (aOriginal.boundary.tensorLeft leftBundle.Fiber).linearEquiv z
      let bBoundary :=
        (ellipticSymbolTriple S.val S.property.1.continuous hi).boundary.linearEquiv z
      let Alinear := (a.symbol.val z.val.proj z.val.snd).toLinearMap
      let Slinear := (S.val z.val.proj z.val.snd).toLinearMap
      have hleft := relative_tensorLeft_linearMap_apply leftBundle aOriginal.boundary z Alinear
        (ellipticSymbolTriple_boundary_apply a.symbol.val
          a.symbol.property.1.continuous a.elliptic z) v
      have hright := ellipticSymbolTriple_boundary_apply S.val S.property.1.continuous hi z
        (e.linearEquiv z.val.proj v)
      have hcomparison := (congrArg (f.linearEquiv z.val.proj) hleft).trans
        ((tensor_symbol_eq_of_coordinates (e.linearEquiv z.val.proj) (f.linearEquiv z.val.proj)
          Alinear Slinear (fun w i ↦ hvalue z.val.proj z.val.snd w i) v).trans hright.symm)
      exact (hjF z.val (aBoundary v)).trans
        (hcomparison.trans (congrArg bBoundary (hjE z.val v)).symm)
  change B.kZeroClass = equivariantSupportRepresentationAction
    (finiteRepresentationClass ρ) A.kZeroClass
  rw [equivariantSupportRepresentationAction_finiteClass]
  exact (equivariantSupportTripleKZero_generator_relations.1 _ _ hIso).symm

-- One construction carries four native bundles and the original tensor boundary comparison.
/-- An actual representation tensor multiplies both the original K class and full index. -/
theorem EquivariantEllipticSymbolData.exists_tensor
    (a : EquivariantEllipticSymbolData (n := n) (M := M) (VG := VG) (G := G))
    (ρ : FiniteContinuousRepresentation G) :
    ∃ b : EquivariantEllipticSymbolData (n := n) (M := M) (VG := VG) (G := G),
      b.kClass = finiteRepresentationClass ρ • a.kClass ∧
        b.index = finiteRepresentationClass ρ * a.index := by
  classical
  let IG := 𝓘(ℝ, VG)
  let E₀ := a.source
  let F₀ := a.target
  let := modelTopology (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin E₀.rank)) E₀.Fiber
  let := isFiniteRank_model (EuclideanSpace ℂ (Fin F₀.rank)) F₀.Fiber
  -- Retain the original representation tensor and the same two native comparisons.
  obtain ⟨E, _, σE, hσE, e, heg, hjE, hpE, hcE⟩ :=
    exists_equivariant_native_smooth_tensor ρ a.sourceAction a.source_smooth
  obtain ⟨F, _, σF, hσF, f, hfg, hjF, hpF, hcF⟩ :=
    exists_equivariant_native_smooth_tensor ρ a.targetAction a.target_smooth
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let c (x : M) := (e.linearEquiv x).symm.trans (finiteTensorCoordinates ρ.dimension (E₀.Fiber x))
  let d (x : M) := (f.linearEquiv x).symm.trans (finiteTensorCoordinates ρ.dimension (F₀.Fiber x))
  have hcg (g : G) (x : M) (v : E.Fiber x) (i : Fin ρ.dimension) :
      c (g • x) (σE.linearMap g x v) i = ∑ j,
        ρ.representation g (Pi.single j 1) i • a.sourceAction.linearMap g x (c x v j) :=
    hcE g x v i
  have hdg (g : G) (x : M) (v : F.Fiber x) (i : Fin ρ.dimension) :
      d (g • x) (σF.linearMap g x v) i = ∑ j,
        ρ.representation g (Pi.single j 1) i • a.targetAction.linearMap g x (d x v j) :=
    hcF g x v i
  -- Standard insertions are the inverses of precisely these finite tensor coordinates.
  have hinverse (A T : SmoothFiniteComplexBundle (n := n) M)
      (e : ∀ x, ((Fin ρ.dimension → ℂ) ⊗[ℂ] A.Fiber x) ≃ₗ[ℂ] T.Fiber x)
      (x : M) (i : Fin ρ.dimension) (v : A.Fiber x) :
      ((e x).symm.trans (finiteTensorCoordinates ρ.dimension (A.Fiber x))).symm
          (Pi.single i v) = e x (Pi.single i 1 ⊗ₜ[ℂ] v) := by
    apply ((e x).symm.trans (finiteTensorCoordinates ρ.dimension (A.Fiber x))).injective
    rw [LinearEquiv.apply_symm_apply]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      finiteTensorCoordinates, TensorProduct.comm_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul]
    ext j
    by_cases h : j = i <;> simp [h]
  have hjc (i : Fin ρ.dimension) : IsSmoothBundleMap (n := n) (r := E₀.rank) (q := E.rank)
      (fun x ↦ (c x).symm.toLinearMap.comp (LinearMap.single ℂ _ i)) := by
    convert hjE i using 1
    funext x
    apply LinearMap.ext
    intro v
    exact hinverse E₀ E e.linearEquiv x i v
  have hjd (i : Fin ρ.dimension) : IsSmoothBundleMap (n := n) (r := F₀.rank) (q := F.rank)
      (fun x ↦ (d x).symm.toLinearMap.comp (LinearMap.single ℂ _ i)) := by
    convert hjF i using 1
    funext x
    apply LinearMap.ext
    intro v
    exact hinverse F₀ F f.linearEquiv x i v
  obtain ⟨μ, hμ⟩ := exists_smoothPositiveMeasure (n := n) (M := M)
  let := hμ
  choose α hα _ using fun i : Fin ρ.dimension ↦
    exists_homogeneousSymbol_smoothBundleMap (μ := μ)
      (fun x ↦ (LinearMap.proj i).comp (c x).toLinearMap) (hpE i)
  choose β hβ _ using fun i : Fin ρ.dimension ↦
    exists_homogeneousSymbol_smoothBundleMap (μ := μ)
      (fun x ↦ (d x).symm.toLinearMap.comp (LinearMap.single ℂ _ i)) (hjd i)
  let t (i : Fin ρ.dimension) : homogeneousGlobalSymbolSpace (n := n)
      (r := E.rank) (q := F₀.rank) E.Fiber F₀.Fiber 0 :=
    ⟨globalSymbolComp a.symbol.val (α i).val,
      a.symbol.property.1.globalSymbolComp (α i).property.1,
      by simpa only [zero_add] using a.symbol.property.2.globalSymbolComp (α i).property.2⟩
  let s (i : Fin ρ.dimension) : homogeneousGlobalSymbolSpace (n := n)
      (r := E.rank) (q := F.rank) E.Fiber F.Fiber 0 :=
    ⟨globalSymbolComp (β i).val (t i).val,
      (β i).property.1.globalSymbolComp (t i).property.1,
      by simpa only [zero_add] using (β i).property.2.globalSymbolComp (t i).property.2⟩
  let S := ∑ i, s i
  have hvalue (x : M) (ξ : CotangentFiber (n := n) x) (v : E.Fiber x)
      (i : Fin ρ.dimension) : d x (S.val x ξ v) i = a.symbol.val x ξ (c x v i) := by
    change d x ((∑ j, s j).val x ξ v) i = _
    simp only [Submodule.coe_sum, Finset.sum_apply, sum_apply, map_sum]
    have hs (j : Fin ρ.dimension) :
        (s j).val x ξ v = (d x).symm (Pi.single j (a.symbol.val x ξ (c x v j))) := by
      change (β j).val x ξ (a.symbol.val x ξ ((α j).val x ξ v)) = _
      rw [hα, hβ]
      rfl
    simp_rw [hs, LinearEquiv.apply_symm_apply]
    simp
  have hi : IsEllipticGlobalSymbol E.Fiber F.Fiber S.val := by
    intro x ξ hξ
    let L := (c x).trans ((LinearEquiv.piCongrRight fun _ : Fin ρ.dimension ↦
      LinearEquiv.ofBijective (a.symbol.val x ξ).toLinearMap (a.elliptic x ξ hξ)).trans
        (d x).symm)
    have heq : ⇑(S.val x ξ) = L := by
      funext v
      apply (d x).injective
      funext i
      change d x (S.val x ξ v) i =
        d x ((d x).symm (fun j ↦ a.symbol.val x ξ (c x v j))) i
      rw [LinearEquiv.apply_symm_apply]
      exact hvalue x ξ v i
    rw [heq]
    exact L.bijective
  -- The finite-coordinate square intertwines the full original moving-fiber actions.
  have hcov := (equivariantGlobalSymbolLinearMap_eq_iff
    IG a.sourceAction a.targetAction a.symbol.val).mp a.equivariant
  have hs : ∀ (g : G) (x : M) (ξ : CotangentFiber (n := n) x), ξ ≠ 0 →
      equivariantGlobalSymbolLinearMap IG σE σF g S.val x ξ = S.val x ξ := by
    apply (equivariantGlobalSymbolLinearMap_eq_iff IG σE σF S.val).mpr
    intro g x ξ hξ v
    apply (d (g • x)).injective
    funext i
    let moved := (cotangentDiffeomorphMap
      (Diffeomorph.smul (M := M) IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g) ⟨x, ξ⟩).snd
    let out := a.symbol.val (g • x) moved
    have hleft := hvalue (g • x) moved (σE.linearMap g x v) i
    have hright := hdg g x (S.val x ξ v) i
    refine hleft.trans (Eq.trans ?_ hright.symm)
    change out (c (g • x) (σE.linearMap g x v) i) = _
    rw [hcg g x v i]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun w ↦ ρ.representation g (Pi.single j 1) i • w)
      ((hcov g x ξ hξ (c x v j)).trans
        (congrArg (a.targetAction.linearMap g x) (hvalue x ξ v j).symm))
  let b : EquivariantEllipticSymbolData (n := n) (M := M) (VG := VG) (G := G) := {
    source := E
    target := F
    sourceAction := σE
    targetAction := σF
    source_smooth := hσE
    target_smooth := hσF
    symbol := S
    elliptic := hi
    equivariant := hs }
  refine ⟨b, ?_, ?_⟩
  · exact tensor_elliptic_kClass_of_coordinates a b ρ e f heg hfg hvalue
  · exact EquivariantEllipticSymbolData.index_eq_mul_of_fiberEquiv ρ a b c d
      hpE hjc hpF hjd hcE hcF (fun x ξ _ v i ↦ hvalue x ξ v i)

end AtiyahSinger

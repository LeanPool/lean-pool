/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.ComplexifiedTangentParityForms
public import LeanPool.AtiyahSinger.Geometry.GradedDifferentialFormBundle
public import LeanPool.AtiyahSinger.Geometry.SmoothBundleIsoFromSections
public import LeanPool.AtiyahSinger.Geometry.SphereComplexifiedTangent

/-!
# The original exterior and native differential form bundle comparison

Public module ID: M1138.

The metric exterior map is continuous for the original finite wedge-sum topology
and the actual native differential form charts. In these charts its coefficients
are determinants of the original musical pairing with the inverse-chart tangent
frame. Restriction to the original parity fibers therefore gives the specified
continuous bundle isomorphisms, retaining the supplied native section coordinates.

Source: SG II.5 and Appendix C, the metric exterior realization of differential forms.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle ComplexBundle Filter Module Set Topology
open scoped BigOperators DirectSum Manifold ContDiff TensorProduct Topology

attribute [local instance] sphereComplexifiedTangentTopology exteriorTopology exteriorParityTopology
  isFiniteRank_model isFiniteRank_exteriorParity


private theorem exists_inducing_alternatingCoordinateEval (r p : ℕ) :
    let V := EuclideanSpace ℝ (Fin r)
    ∃ L : (V [⋀^Fin p]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin p → Fin r) → ℂ),
      IsInducing L ∧ ∀ a j, L a j = a (fun k ↦ EuclideanSpace.single (j k) 1) := by
  intro V
  let b := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  let L : (V [⋀^Fin p]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin p → Fin r) → ℂ) := {
    toFun a j := a (fun k ↦ b (j k))
    map_add' a b := rfl
    map_smul' z a := rfl }
  have hL : Function.Injective L := by
    intro a d h
    have h' : a.toAlternatingMap = d.toAlternatingMap := by
      apply b.ext_alternating
      intro j hj
      exact congrFun h j
    ext v
    exact congrArg (fun f : V [⋀^Fin p]→ₗ[ℝ] ℂ ↦ f v) h'
  let : FiniteDimensional ℂ (V [⋀^Fin p]→L[ℝ] ℂ) := FiniteDimensional.of_injective L hL
  refine ⟨L, (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr hL)).isEmbedding.isInducing, ?_⟩
  intro a j
  change a (fun k ↦ EuclideanSpace.basisFun (Fin r) ℝ (j k)) = _
  simp only [EuclideanSpace.basisFun_apply]

private theorem exteriorDecompose_ιMulti {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : ℕ) (u : Fin p → V) :
    DirectSum.decompose (fun k : ℕ ↦ ⋀[ℂ]^k V) (ExteriorAlgebra.ιMulti ℂ p u) p =
      exteriorPower.ιMulti ℂ p u := by
  change DirectSum.decompose (fun k : ℕ ↦ ⋀[ℂ]^k V)
    ((exteriorPower.ιMulti ℂ p u : ⋀[ℂ]^p V) : ExteriorAlgebra ℂ V) p = _
  rw [DirectSum.decompose_coe, DirectSum.of_eq_same]

private theorem exteriorDecompose_ιMulti_of_ne {V : Type*} [AddCommGroup V] [Module ℂ V]
    {p q : ℕ} (h : p ≠ q) (u : Fin p → V) :
    DirectSum.decompose (fun k : ℕ ↦ ⋀[ℂ]^k V) (ExteriorAlgebra.ιMulti ℂ p u) q = 0 := by
  change DirectSum.decompose (fun k : ℕ ↦ ⋀[ℂ]^k V)
    (exteriorPower.ιMulti ℂ p u : ExteriorAlgebra ℂ V) q = 0
  rw [DirectSum.decompose_coe, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]


private theorem complexifiedTangentCovectorMap_apply_reIm {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (g : SmoothTangentMetric (n := n) (M := M)) (x : M)
    (u : ℂ ⊗[ℝ] TangentSpace (𝓡 n) x) (w : TangentSpace (𝓡 n) x) :
    let v := complexificationReIm (TangentSpace (𝓡 n) x) u
    complexifiedTangentCovectorMap g x u w =
      (g.inner x v.1 w : ℂ) + Complex.I * (g.inner x v.2 w : ℂ) := by
  intro v
  have hu : u = (1 : ℂ) ⊗ₜ[ℝ] v.1 + Complex.I ⊗ₜ[ℝ] v.2 :=
    ((complexificationReIm (TangentSpace (𝓡 n) x)).symm_apply_apply u).symm.trans
      ((complexificationReIm_properties (TangentSpace (𝓡 n) x)).2.1 v.1 v.2)
  have sum : complexifiedTangentCovectorMap g x ((1 : ℂ) ⊗ₜ[ℝ] v.1 + Complex.I ⊗ₜ[ℝ] v.2) w =
      (g.inner x v.1 w : ℂ) + Complex.I * (g.inner x v.2 w : ℂ) := by
    rw [map_add, LinearMap.add_apply]
    simp only [complexifiedTangentCovectorMap_tmul, one_mul]
  exact (congrArg (fun z ↦ complexifiedTangentCovectorMap g x z w) hu).trans sum

private theorem continuousAt_det_of_entries {D ι : Type*} [TopologicalSpace D]
    [Fintype ι] [DecidableEq ι] {z₀ : D} (entry : D → ι → ι → ℂ)
    (hentry : ∀ i j, ContinuousAt (fun z ↦ entry z i j) z₀) :
    ContinuousAt (fun z ↦ (Matrix.of (entry z)).det) z₀ := by
  exact continuous_id.matrix_det.continuousAt.comp
    (continuousAt_pi.mpr (fun i ↦ continuousAt_pi.mpr (hentry i)))

private theorem continuousAt_inverseChart_tangentVector {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (a : atlas (EuclideanSpace ℝ (Fin n)) M)
    (x : M) (ha : x ∈ a.val.source) (v : EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (fun y : M ↦
      (⟨y, mfderiv (𝓡 n) (𝓡 n) a.val.symm (a.val y) v⟩ : TangentBundle (𝓡 n) M)) x := by
  let V := EuclideanSpace ℝ (Fin n)
  let I := 𝓡 n
  have hcsm : ContMDiffAt I I ∞ a.val.symm (a.val x) :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas a.property) (a.val.map_source ha)
  have hconst : ContMDiffAt I I.tangent ∞
      (fun z : V ↦ (⟨z, v⟩ : TangentBundle I V)) (a.val x) := by
    apply contMDiffAt_totalSpace_iff.mpr
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun _ : V ↦ v) (a.val x))
  have ht₀ : ContMDiffAt I I.tangent ∞ (fun y : V ↦
      (⟨a.val.symm y, mfderiv I I a.val.symm y v⟩ : TangentBundle I M))
        (a.val x) :=
    (hcsm.contMDiffAt_tangentMap (X := ⟨a.val x, v⟩)
      (m := ∞) (by simp)).comp (a.val x) hconst
  have ht := ht₀.continuousAt.comp (a.val.continuousAt ha)
  apply ht.congr_of_eventuallyEq
  filter_upwards [a.val.open_source.mem_nhds ha] with y hy
  change (⟨y, mfderiv I I a.val.symm (a.val y) v⟩ : TangentBundle I M) =
    ⟨a.val.symm (a.val y), mfderiv I I a.val.symm (a.val y) v⟩
  rw [a.val.left_inv hy]

private theorem continuousAt_sphereComplexifiedCovectorMap
    (r : ℕ) {Y : Type*} [TopologicalSpace Y] (f : Y → OrthogonalSphere r)
    (u : ∀ y, SphereComplexifiedTangent r (f y))
    (w : ∀ y, TangentSpace (𝓡 r) (f y)) {y : Y}
    (hu : ContinuousAt (fun z ↦ (⟨f z, u z⟩ :
      TotalSpace Unit (SphereComplexifiedTangent r))) y)
    (hw : ContinuousAt (fun z ↦ (⟨f z, w z⟩ : TangentBundle (𝓡 r) (OrthogonalSphere r))) y) :
    ContinuousAt (fun z ↦
      complexifiedTangentCovectorMap (orthogonalSphereRoundMetric r) (f z) (u z) (w z)) y := by
  let V := EuclideanSpace ℝ (Fin r)
  let E := fun x : OrthogonalSphere r ↦ TangentSpace (𝓡 r) x
  let g := orthogonalSphereRoundMetric r
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle V E :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let e := complexificationDoubleTotalHomeomorph V E
  let d := FiberBundle.Prod.isInducing_diag V E V E
  have hcoords := (d.continuous.comp e.continuous).continuousAt.comp hu
  have hre := hcoords.fst.inner_bundle hw
  have him := hcoords.snd.inner_bundle hw
  apply ((Complex.continuous_ofReal.continuousAt.comp hre).add
    ((continuousAt_const (y := Complex.I)).mul
      (Complex.continuous_ofReal.continuousAt.comp him))).congr
  filter_upwards [] with z
  exact (complexifiedTangentCovectorMap_apply_reIm g (f z) (u z) (w z)).symm

private theorem alternating_comp_map_sum_smul
    {U W K I J : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup K] [Module ℂ K]
    (L : K →ₗ[ℂ] U [⋀^I]→L[ℝ] ℂ) (f : W →L[ℝ] U)
    (s : Finset J) (c : J → ℂ) (g : J → K) :
    (L (∑ j ∈ s, c j • g j)).compContinuousLinearMap f =
      ∑ j ∈ s, c j • (L (g j)).compContinuousLinearMap f := by
  rw [map_sum]
  simp only [map_smul]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]

private theorem continuousAt_linearEquiv_pi_sum_smul {D W I J : Type*}
    [TopologicalSpace D] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [Fintype I] {V : J → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℂ (V j)]
    {z₀ : D} (c : ((j : J) → V j) ≃L[ℂ] W) (a : D → I → ℂ)
    (v : (j : J) → I → D → V j) (ha : ∀ i, ContinuousAt (fun z ↦ a z i) z₀)
    (hv : ∀ j i, ContinuousAt (v j i) z₀) :
    ContinuousAt (fun z ↦ c (fun j ↦ ∑ i, a z i • v j i z)) z₀ := by
  apply c.continuous.continuousAt.comp
  apply continuousAt_pi.mpr
  intro j
  apply tendsto_finsetSum
  intro i _
  exact (ha i).smul (hv j i)

private def sphereExteriorProjection (r : ℕ) (x : OrthogonalSphere r) (p : ℕ) :
    ExteriorAlgebra ℂ (SphereComplexifiedTangent r x) →ₗ[ℂ]
      DifferentialFormFiber (n := r) p x :=
  (complexifiedTangentExteriorEquiv (orthogonalSphereRoundMetric r) p x).toLinearMap.comp
    ((DirectSum.component ℂ ℕ (fun k ↦ ⋀[ℂ]^k (SphereComplexifiedTangent r x)) p).comp
      (DirectSum.decomposeLinearEquiv (fun k ↦ ⋀[ℂ]^k (SphereComplexifiedTangent r x))).toLinearMap)

private theorem continuousAt_sphereExteriorProjection_wedge
    (r p q : ℕ) {D : Type*} [TopologicalSpace D] {z₀ : D}
    (x : D → OrthogonalSphere r) (u : ∀ z, Fin p → SphereComplexifiedTangent r (x z))
    (d : ∀ z, EuclideanSpace ℝ (Fin r) →L[ℝ] TangentSpace (𝓡 r) (x z))
    (hu : ∀ i, ContinuousAt (fun z ↦
      (⟨x z, u z i⟩ : TotalSpace Unit (SphereComplexifiedTangent r))) z₀)
    (hd : ∀ v, ContinuousAt (fun z ↦
      (⟨x z, d z v⟩ : TangentBundle (𝓡 r) (OrthogonalSphere r))) z₀) :
    ContinuousAt (fun z ↦
      ContinuousAlternatingMap.compContinuousLinearMap
        (sphereExteriorProjection r (x z) q (ExteriorAlgebra.ιMulti ℂ p (u z))) (d z)) z₀ := by
  classical
  let g := orthogonalSphereRoundMetric r
  by_cases hk : p = q
  · subst q
    obtain ⟨ev, hev, heq⟩ := exists_inducing_alternatingCoordinateEval r p
    apply hev.continuousAt_iff.mpr
    apply continuousAt_pi.mpr
    intro t
    let v (j : Fin p) : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single (t j) 1
    let entry (z : D) (i j : Fin p) : ℂ :=
      complexifiedTangentCovectorMap g (x z) (u z i) (d z (v j))
    have hdet := continuousAt_det_of_entries (z₀ := z₀) entry (fun i j ↦
      continuousAt_sphereComplexifiedCovectorMap r x (fun z ↦ u z i)
        (fun z ↦ d z (v j)) (hu i) (hd (v j)))
    apply hdet.congr
    filter_upwards [] with z
    dsimp only [Function.comp_apply, id_eq]
    erw [heq]
    change Matrix.det (Matrix.of (entry z)) =
      complexifiedTangentExteriorEquiv g p (x z)
        (DirectSum.decompose (fun k : ℕ ↦ ⋀[ℂ]^k (SphereComplexifiedTangent r (x z)))
          (ExteriorAlgebra.ιMulti ℂ p (u z)) p) (fun j ↦ d z (v j))
    rw [exteriorDecompose_ιMulti, complexifiedTangentExteriorEquiv_ιMulti]
  · apply (continuousAt_const (y := (0 : EuclideanSpace ℝ (Fin r) [⋀^Fin q]→L[ℝ] ℂ))).congr
    filter_upwards [] with z
    have hzero : sphereExteriorProjection r (x z) q (ExteriorAlgebra.ιMulti ℂ p (u z)) = 0 := by
      change complexifiedTangentExteriorEquiv g q (x z)
        (DirectSum.decompose (fun k : ℕ ↦ ⋀[ℂ]^k (SphereComplexifiedTangent r (x z)))
          (ExteriorAlgebra.ιMulti ℂ p (u z)) q) = 0
      exact (congrArg (complexifiedTangentExteriorEquiv g q (x z))
        (exteriorDecompose_ιMulti_of_ne hk (u z))).trans
        ((complexifiedTangentExteriorEquiv g q (x z)).map_zero)
    rw [hzero]
    ext v
    rfl

-- Keep all original generator topologies, degree projections and native chart coordinates together.
/-- The actual metric exterior projections are continuous in every specified finite form model. -/
theorem continuous_sphereExteriorFormCoordinates (r R : ℕ) {ι : Type} [Finite ι]
    (degree : ι → ℕ)
    (Z : VectorBundleCore ℂ (OrthogonalSphere r) (EuclideanSpace ℂ (Fin R))
      (atlas (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)))
    (c : ((j : ι) → EuclideanSpace ℝ (Fin r) [⋀^Fin (degree j)]→L[ℝ] ℂ) ≃L[ℂ]
      EuclideanSpace ℂ (Fin R))
    (hbase : ∀ i, Z.baseSet i = i.val.source)
    (hchart : ∀ (a : OpenPartialHomeomorph (OrthogonalSphere r) (EuclideanSpace ℝ (Fin r)))
      (ha : a ∈ atlas (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)) (x)
      (_ : x ∈ a.source) (v : (j : ι) → DifferentialFormFiber (n := r) (degree j) x),
      (Z.localTriv ⟨a, ha⟩ ⟨x, c v⟩).2 = c (fun j ↦ (v j).compContinuousLinearMap
        (mfderiv (𝓡 r) (𝓡 r) a.symm (a x)))) :
    letI : ∀ x, NormedAddCommGroup (Z.Fiber x) := fun _ ↦
      inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin R)))
    letI : ∀ x, NormedSpace ℂ (Z.Fiber x) := fun _ ↦
      inferInstanceAs (NormedSpace ℂ (EuclideanSpace ℂ (Fin R)))
    letI := modelTopology (EuclideanSpace ℂ (Fin R)) Z.Fiber
    Continuous (fun z : TotalSpace Unit
        (fun x ↦ ExteriorAlgebra ℂ (SphereComplexifiedTangent r x)) ↦
      (⟨z.proj, c (fun j ↦ complexifiedTangentExteriorEquiv
        (orthogonalSphereRoundMetric r) (degree j) z.proj
          (DirectSum.decompose (fun k : ℕ ↦ ⋀[ℂ]^k (SphereComplexifiedTangent r z.proj))
            z.snd (degree j)))⟩ : TotalSpace Unit Z.Fiber)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let S := OrthogonalSphere r
  let V := EuclideanSpace ℝ (Fin r)
  let VZ := EuclideanSpace ℂ (Fin R)
  let I := 𝓡 r
  let C := SphereComplexifiedTangent r
  let A := fun x : S ↦ ExteriorAlgebra ℂ (C x)
  let : ∀ x, NormedAddCommGroup (Z.Fiber x) := fun _ ↦
    inferInstanceAs (NormedAddCommGroup VZ)
  let : ∀ x, NormedSpace ℂ (Z.Fiber x) := fun _ ↦ inferInstanceAs (NormedSpace ℂ VZ)
  let := modelTopology VZ Z.Fiber
  let L := sphereExteriorProjection r
  -- Test continuity on the very wedge-sum generators defining the original exterior topology.
  change @Continuous (TotalSpace Unit A) _ exteriorTopology _ _
  simp only [continuous_iSup_dom, continuous_coinduced_dom]
  intro m k
  let D := TotalSpace Unit (fun x : S ↦ (Fin m → ℂ) × (∀ i : Fin m, Fin (k i) → C x))
  let : TopologicalSpace D := TopologicalSpace.induced
    (fun z : D ↦ (z.proj, z.snd.1,
      fun (i : Fin m) (j : Fin (k i)) ↦ (⟨z.proj, z.snd.2 i j⟩ : TotalSpace Unit C)))
    inferInstance
  have hdata : Continuous (fun z : D ↦ (z.proj, z.snd.1,
      fun (i : Fin m) (j : Fin (k i)) ↦ (⟨z.proj, z.snd.2 i j⟩ : TotalSpace Unit C))) :=
    continuous_induced_dom
  apply continuous_induced_rng.mpr
  apply continuous_iff_continuousAt.mpr
  intro z₀
  let a : atlas V S := Z.indexAt z₀.proj
  have ha : z₀.proj ∈ a.val.source := by
    rw [← hbase a]
    exact Z.mem_baseSet_at _
  have hnear : ∀ᶠ z : D in 𝓝 z₀, z.proj ∈ a.val.source :=
    hdata.fst.continuousAt.preimage_mem_nhds (a.val.open_source.mem_nhds ha)
  have hterm (i : Fin m) (j : ι) : ContinuousAt (fun z : D ↦
      (L z.proj (degree j) (ExteriorAlgebra.ιMulti ℂ (k i) (z.snd.2 i))).compContinuousLinearMap
        (mfderiv I I a.val.symm (a.val z.proj))) z₀ :=
    continuousAt_sphereExteriorProjection_wedge r (k i) (degree j)
      (fun z : D ↦ z.proj) (fun z ↦ z.snd.2 i)
      (fun z ↦ mfderiv I I a.val.symm (a.val z.proj))
      (fun l ↦ (((continuous_apply l).comp ((continuous_apply i).comp hdata.snd.snd)).continuousAt))
      (fun v ↦ (continuousAt_inverseChart_tangentVector a z₀.proj ha v).comp hdata.fst.continuousAt)
  let term (j : ι) (i : Fin m) (z : D) :=
    (L z.proj (degree j) (ExteriorAlgebra.ιMulti ℂ (k i) (z.snd.2 i))).compContinuousLinearMap
      (mfderiv I I a.val.symm (a.val z.proj))
  have hsum := continuousAt_linearEquiv_pi_sum_smul (z₀ := z₀) c
    (fun z : D ↦ z.snd.1) term
    (fun i ↦ ((continuous_apply i).comp hdata.snd.fst).continuousAt) (fun j i ↦ hterm i j)
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hdata.fst.continuousAt, ?_⟩
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hnear] with z hz
  erw [hchart a.val a.property z.proj hz]
  apply congrArg c
  funext j
  let d : V →L[ℝ] V := mfderiv I I a.val.symm (a.val z.proj)
  let L₀ : A z.proj →ₗ[ℂ] V [⋀^Fin (degree j)]→L[ℝ] ℂ := L z.proj (degree j)
  exact alternating_comp_map_sum_smul L₀ d Finset.univ z.snd.1
    (fun i ↦ ExteriorAlgebra.ιMulti ℂ (k i) (z.snd.2 i))


private theorem exists_sphereParityFormCoordinateIso (r R : ℕ) {ι : Type} [Finite ι]
    (degree : ι → ℕ) (i : ZMod 2)
    (Z : VectorBundleCore ℂ (OrthogonalSphere r) (EuclideanSpace ℂ (Fin R))
      (atlas (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)))
    (c : ((j : ι) → EuclideanSpace ℝ (Fin r) [⋀^Fin (degree j)]→L[ℝ] ℂ) ≃L[ℂ]
      EuclideanSpace ℂ (Fin R))
    (hbase : ∀ j, Z.baseSet j = j.val.source)
    (hchart : ∀ (a : OpenPartialHomeomorph (OrthogonalSphere r) (EuclideanSpace ℝ (Fin r)))
      (ha : a ∈ atlas (EuclideanSpace ℝ (Fin r)) (OrthogonalSphere r)) (x)
      (_ : x ∈ a.source) (v : (j : ι) → DifferentialFormFiber (n := r) (degree j) x),
      (Z.localTriv ⟨a, ha⟩ ⟨x, c v⟩).2 = c (fun j ↦ (v j).compContinuousLinearMap
        (mfderiv (𝓡 r) (𝓡 r) a.symm (a x))))
    (η : ∀ x, CliffordAlgebra.evenOdd
      (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) i ≃ₗ[ℂ]
        ((j : ι) → DifferentialFormFiber (n := r) (degree j) x))
    (hη : ∀ x v j, η x v j =
      complexifiedTangentExteriorEquiv (orthogonalSphereRoundMetric r) (degree j) x
        (DirectSum.decompose (fun k : ℕ ↦ ⋀[ℂ]^k (SphereComplexifiedTangent r x))
          v.val (degree j))) :
    let P (x : OrthogonalSphere r) : Type := CliffordAlgebra.evenOdd
      (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) i
    letI : ∀ x, NormedAddCommGroup (Z.Fiber x) := fun _ ↦
      inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin R)))
    letI : ∀ x, NormedSpace ℂ (Z.Fiber x) := fun _ ↦
      inferInstanceAs (NormedSpace ℂ (EuclideanSpace ℂ (Fin R)))
    letI := modelTopology (EuclideanSpace ℂ (Fin R)) Z.Fiber
    ∃ d : Iso P Z.Fiber, ∀ (x : OrthogonalSphere r) (v : P x), d.linearEquiv x v = c (η x v) := by
  classical
  intro P
  let : IsFiniteRank (SphereComplexifiedTangent r) := isFiniteRank_sphereComplexifiedTangent r
  let : IsFiniteRank P := isFiniteRank_exteriorParity i
  let : ∀ x, NormedAddCommGroup (Z.Fiber x) := fun _ ↦
    inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin R)))
  let : ∀ x, NormedSpace ℂ (Z.Fiber x) := fun _ ↦
    inferInstanceAs (NormedSpace ℂ (EuclideanSpace ℂ (Fin R)))
  let := modelTopology (EuclideanSpace ℂ (Fin R)) Z.Fiber
  have hinc : Continuous (fun z : TotalSpace Unit P ↦
      (⟨z.proj, z.snd.val⟩ : TotalSpace Unit
        (fun x ↦ ExteriorAlgebra ℂ (SphereComplexifiedTangent r x)))) :=
    continuous_induced_dom
  have hcont := (continuous_sphereExteriorFormCoordinates r R degree Z c hbase hchart).comp hinc
  let d : Hom P Z.Fiber := {
    linearMap x := c.toLinearEquiv.toLinearMap.comp (η x).toLinearMap
    continuous_total := by
      apply hcont.congr
      intro z
      apply congrArg (TotalSpace.mk z.proj)
      apply congrArg c
      funext j
      exact (hη z.proj z.snd j).symm }
  exact ⟨d.toIso (fun x ↦ c.bijective.comp (η x).bijective), fun _ _ ↦ rfl⟩

-- Retain the original parity, finite model and supplied native section witnesses in one transport.
private theorem exists_sphereParityFormTransport (r : ℕ) {ι : Type} [Finite ι]
    (degree : ι → ℕ) (i : ZMod 2)
      (A : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
      (a : ∀ x, ((j : ι) → DifferentialFormFiber (n := r) (degree j) x) ≃ₗ[ℂ] A.Fiber x)
      (ΦA : ((j : ι) → SmoothDifferentialForm (n := r) (OrthogonalSphere r) (degree j)) ≃ₗ[ℂ]
        smoothSections (n := r) (r := A.rank) A.Fiber)
      (hΦA : ∀ u x, (ΦA u).val x = a x (fun j ↦ (u j).val x))
      (η : ∀ x, CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) i ≃ₗ[ℂ]
          ((j : ι) → DifferentialFormFiber (n := r) (degree j) x))
      (hη : ∀ x v j, η x v j =
        complexifiedTangentExteriorEquiv (orthogonalSphereRoundMetric r) (degree j) x
        (DirectSum.decompose (fun k : ℕ ↦ ⋀[ℂ]^k (SphereComplexifiedTangent r x))
          v.val (degree j))) :
      letI := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
      ∃ b : Iso (fun x ↦ CliffordAlgebra.evenOdd
        (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) i) A.Fiber,
        ∀ x v, b.linearEquiv x v = a x (η x v) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let S := OrthogonalSphere r
  let g := orthogonalSphereRoundMetric r
  let : IsFiniteRank (SphereComplexifiedTangent r) := isFiniteRank_sphereComplexifiedTangent r
  let := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
  obtain ⟨R, Z, c, hZ⟩ := exists_finiteDifferentialForm_bundleModel g degree
  let : ∀ x, NormedAddCommGroup (Z.Fiber x) := fun _ ↦
    inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin R)))
  let : ∀ x, NormedSpace ℂ (Z.Fiber x) := fun _ ↦
    inferInstanceAs (NormedSpace ℂ (EuclideanSpace ℂ (Fin R)))
  obtain ⟨hSmooth, hbase, hchart, Φ₀, hΦ₀, _, _⟩ := hZ
  let : IsSmoothComplexBundle (n := r) (r := R) Z.Fiber := hSmooth
  let := modelTopology (EuclideanSpace ℂ (Fin R)) Z.Fiber
  have hcoord := exists_sphereParityFormCoordinateIso r R degree i Z c hbase hchart η hη
  let d₀ := hcoord.choose
  have hd₀ (x : S) (v : CliffordAlgebra.evenOdd
      (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) i) :
      d₀.linearEquiv x v = c (η x v) := hcoord.choose_spec x v
  clear_value d₀
  -- The prescribed section equality gives exactly the same native Z-to-A coordinate map.
  let b (x : S) : Z.Fiber x ≃ₗ[ℂ] A.Fiber x := c.symm.toLinearEquiv.trans (a x)
  let Γ := Φ₀.symm.trans ΦA
  have hΓ (u : smoothSections (n := r) (r := R) Z.Fiber) (x : S) :
      (Γ u).val x = b x (u.val x) :=
    sectionCoordinateChange_apply Φ₀ ΦA c.toLinearEquiv (a x)
      (fun u i ↦ (u i).val x) (fun u ↦ u.val x) (fun u ↦ u.val x)
      (fun u ↦ hΦ₀ u x) (fun u ↦ hΦA u x) u
  have hbundle := exists_smoothBundleIso_of_sectionEquiv
    (n := r) (r := R) (q := A.rank) (M := S) (E := Z.Fiber) (F := A.Fiber) b Γ hΓ
  let b₀ := hbundle.2.choose
  have hb₀ (x : S) (v : Z.Fiber x) : b₀.linearEquiv x v = b x v :=
    hbundle.2.choose_spec x v
  clear_value b₀
  refine ⟨d₀.trans b₀, fun x v ↦ ?_⟩
  change b₀.linearEquiv x (d₀.linearEquiv x v) = a x (η x v)
  exact (congrArg (b₀.linearEquiv x) (hd₀ x v)).trans
    ((hb₀ x (c (η x v))).trans (congrArg (a x) (c.symm_apply_apply (η x v))))

private theorem exists_sphereParityFormTransport_of_reindex (r : ℕ) {ι U : Type} [Finite ι]
    [AddCommGroup U] [Module ℂ U] (degree : ι → ℕ) (i : ZMod 2)
    (A : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (a : ∀ x, ((j : ι) → DifferentialFormFiber (n := r) (degree j) x) ≃ₗ[ℂ] A.Fiber x)
    (e : U ≃ₗ[ℂ] ((j : ι) → SmoothDifferentialForm (n := r) (OrthogonalSphere r) (degree j)))
    (Φ : U ≃ₗ[ℂ] smoothSections (n := r) (r := A.rank) A.Fiber)
    (eval : ∀ x, U → (j : ι) → DifferentialFormFiber (n := r) (degree j) x)
    (he : ∀ u j x, (e u j).val x = eval x u j)
    (hΦ : ∀ u x, (Φ u).val x = a x (eval x u))
    (η : ∀ x, CliffordAlgebra.evenOdd
      (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) i ≃ₗ[ℂ]
        ((j : ι) → DifferentialFormFiber (n := r) (degree j) x))
    (hη : ∀ x v j, η x v j =
      complexifiedTangentExteriorEquiv (orthogonalSphereRoundMetric r) (degree j) x
        (DirectSum.decompose (fun k : ℕ ↦ ⋀[ℂ]^k (SphereComplexifiedTangent r x))
          v.val (degree j))) :
    letI := modelTopology (EuclideanSpace ℂ (Fin A.rank)) A.Fiber
    ∃ b : Iso (fun x ↦ CliffordAlgebra.evenOdd
      (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) i) A.Fiber,
      ∀ x v, b.linearEquiv x v = a x (η x v) := by
  let Φfin := e.symm.trans Φ
  have hΦfin u x : (Φfin u).val x = a x (fun j ↦ (u j).val x) :=
    sectionReindexCoordinates_apply e Φ (a x) (fun _ v ↦ v.val x)
      (eval x) (fun v ↦ v.val x) (fun v j ↦ he v j x) (fun v ↦ hΦ v x) u
  exact exists_sphereParityFormTransport r degree i A a Φfin hΦfin η hη

/-- The prescribed metric parity maps give bundle isomorphisms to the same native form bundles. -/
theorem exists_sphereComplexifiedTangentFormIso (r : ℕ)
    (E F : SmoothFiniteComplexBundle (n := r) (OrthogonalSphere r))
    (e : ∀ x, ((p : {p : Fin (r + 1) // Even p.val}) →
      DifferentialFormFiber (n := r) p.val.val x) ≃ₗ[ℂ] E.Fiber x)
    (f : ∀ x, ((p : {p : Fin (r + 1) // Odd p.val}) →
      DifferentialFormFiber (n := r) p.val.val x) ≃ₗ[ℂ] F.Fiber x)
    (Φ : evenSmoothDifferentialForms (n := r) (M := OrthogonalSphere r) ≃ₗ[ℂ]
      smoothSections (n := r) (r := E.rank) E.Fiber)
    (hΦ : ∀ u x, (Φ u).val x = e x (fun p ↦ (u.val p.val.val).val x))
    (Ψ : oddSmoothDifferentialForms (n := r) (M := OrthogonalSphere r) ≃ₗ[ℂ]
      smoothSections (n := r) (r := F.rank) F.Fiber)
    (hΨ : ∀ u x, (Ψ u).val x = f x (fun p ↦ (u.val p.val.val).val x)) :
    letI := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
    letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
    ∃ bE : Iso (fun x ↦ CliffordAlgebra.evenOdd
      (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) 0) E.Fiber,
    ∃ bF : Iso (fun x ↦ CliffordAlgebra.evenOdd
      (0 : QuadraticForm ℂ (SphereComplexifiedTangent r x)) 1) F.Fiber,
      (∀ x v, bE.linearEquiv x v =
        e x (complexifiedTangentEvenFormEquiv (orthogonalSphereRoundMetric r) x v)) ∧
      (∀ x v, bF.linearEquiv x v =
        f x (complexifiedTangentOddFormEquiv (orthogonalSphereRoundMetric r) x v)) := by
  classical
  let S := OrthogonalSphere r
  let g := orthogonalSphereRoundMetric r
  let := modelTopology (EuclideanSpace ℂ (Fin E.rank)) E.Fiber
  let := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
  let : IsFiniteRank (SphereComplexifiedTangent r) := isFiniteRank_sphereComplexifiedTangent r
  -- Restriction to all degrees up to the dimension is the original total-form equivalence.
  let EvenSpace := evenSmoothDifferentialForms (n := r) (M := S)
  let OddSpace := oddSmoothDifferentialForms (n := r) (M := S)
  let : AddCommGroup EvenSpace := inferInstance
  let : Module ℂ EvenSpace := inferInstance
  let : AddCommGroup OddSpace := inferInstance
  let : Module ℂ OddSpace := inferInstance
  let EvenDegrees := {p : Fin (r + 1) // Even p.val}
  let OddDegrees := {p : Fin (r + 1) // Odd p.val}
  let EvenForms := (p : EvenDegrees) → SmoothDifferentialForm (n := r) S p.val.val
  let OddForms := (p : OddDegrees) → SmoothDifferentialForm (n := r) S p.val.val
  have hparity := exists_finiteParityDifferentialForm_equiv (n := r) (M := S)
  let e₀ : EvenSpace ≃ₗ[ℂ] EvenForms := hparity.1.choose
  let f₀ : OddSpace ≃ₗ[ℂ] OddForms := hparity.2.choose
  have evenData := exists_sphereParityFormTransport_of_reindex (U := EvenSpace) r
    (fun p : EvenDegrees ↦ p.val.val) 0 E e e₀ Φ (fun x u p ↦ (u.val p.val.val).val x)
    (fun u p x ↦ congrFun (congrArg Subtype.val (hparity.1.choose_spec u p)) x) hΦ
    (complexifiedTangentEvenFormEquiv g) (complexifiedTangentEvenFormEquiv_apply g)
  have oddData := exists_sphereParityFormTransport_of_reindex (U := OddSpace) r
    (fun p : OddDegrees ↦ p.val.val) 1 F f f₀ Ψ (fun x u p ↦ (u.val p.val.val).val x)
    (fun u p x ↦ congrFun (congrArg Subtype.val (hparity.2.choose_spec u p)) x) hΨ
    (complexifiedTangentOddFormEquiv g) (complexifiedTangentOddFormEquiv_apply g)
  obtain ⟨bE, hbE⟩ := evenData
  obtain ⟨bF, hbF⟩ := oddData
  exact ⟨bE, bF, hbE, hbF⟩

end AtiyahSinger

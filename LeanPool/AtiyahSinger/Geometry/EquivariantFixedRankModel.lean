/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.AtlasBundleMaps
public import LeanPool.AtiyahSinger.Geometry.AtlasFrame
public import LeanPool.AtiyahSinger.Geometry.NativeSmoothAtlas
public import LeanPool.AtiyahSinger.Geometry.SmoothComplexBundleAtlas
public import LeanPool.AtiyahSinger.Geometry.SmoothEquivariantBundle
public import LeanPool.AtiyahSinger.Geometry.SmoothFiniteComplexBundle
public import LeanPool.AtiyahSinger.Topology.ModelBundleTopology

import LeanPool.AtiyahSinger.Geometry.AtlasFrameTransition
import LeanPool.AtiyahSinger.Topology.HermitianFixedRankModel

/-!
# Fixed-rank native models retaining a specified smooth equivariant atlas

Public module ID: M1191.

The original atlas and its jointly smooth moving action columns determine a
native fixed-rank smooth bundle. A continuous Hermitian metric supplies the
fiber norms. The action on every vector is unchanged, and the identity on
vectors is an equivariant isomorphism for the original continuous topology.
Only the phantom model and the selected native trivialization atlas change.

This is the fixed-rank model step in the standard equivariant smoothing
construction, expanding SG Appendix A, Remark A.1 and the actions of SG III.9.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.SmoothComplexBundleAtlas

open Bundle ComplexBundle
open scoped BigOperators Manifold ContDiff

variable {VG HG : Type*} [NormedAddCommGroup VG] [NormedSpace ℝ VG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ VG HG)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace HG G]
  {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [hC : CompactSpace M] [hT : T2Space M]
  [MulAction G M] [ContinuousSMul G M]
  [hAction : ContMDiffSMul IG 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ G M]
  {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)]

omit hC hT in
private theorem contMDiffOn_euclidean_atlasCoordChange
    (A : SmoothComplexBundleAtlas (n := n) E) (i j : A.Index) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℂ (Fin (A.rank i)) →L[ℂ]
        EuclideanSpace ℂ (Fin (A.rank j))) ∞ (A.coordChangeL i j)
      ((A.chart i).baseSet ∩ (A.chart j).baseSet) := by
  unfold SmoothComplexBundleAtlas.coordChangeL
  apply contMDiffOn_finsetSum
  intro a _
  let e := EuclideanSpace.equiv (Fin (A.rank j)) ℂ
  have hcol := (e.symm.toContinuousLinearMap.restrictScalars ℝ).contMDiff
    |>.comp_contMDiffOn (A.contMDiffOn_coordChange i j a)
  exact ((ContinuousLinearMap.smulRightL ℂ ℂ ℂ
    (EuclideanSpace ℂ (Fin (A.rank i))) (EuclideanSpace ℂ (Fin (A.rank j)))
    ((ContinuousLinearMap.proj a).comp
      (EuclideanSpace.equiv (Fin (A.rank i)) ℂ).toContinuousLinearMap)).restrictScalars ℝ)
    |>.contMDiff.comp_contMDiffOn hcol

omit hC hT in
private theorem contMDiffOn_model_atlasCoordChange
    (A : SmoothComplexBundleAtlas (n := n) E) (i j : A.Index)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Dᵢ : EuclideanSpace ℂ (Fin (A.rank i)) ≃L[ℂ] V)
    (Dⱼ : EuclideanSpace ℂ (Fin (A.rank j)) ≃L[ℂ] V) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, V →L[ℂ] V) ∞
      (fun x ↦ Dⱼ.toContinuousLinearMap.comp
        ((A.coordChangeL i j x).comp Dᵢ.symm.toContinuousLinearMap))
      ((A.chart i).baseSet ∩ (A.chart j).baseSet) := by
  let pre := ((ContinuousLinearMap.compL ℂ V
    (EuclideanSpace ℂ (Fin (A.rank i)))
    (EuclideanSpace ℂ (Fin (A.rank j)))).flip
    Dᵢ.symm.toContinuousLinearMap).restrictScalars ℝ
  let post := ((ContinuousLinearMap.compL ℂ V
    (EuclideanSpace ℂ (Fin (A.rank j))) V)
    Dⱼ.toContinuousLinearMap).restrictScalars ℝ
  exact post.contMDiff.comp_contMDiffOn
    (pre.contMDiff.comp_contMDiffOn (contMDiffOn_euclidean_atlasCoordChange A i j))

omit hC hT [TopologicalSpace (TotalSpace Unit E)] in
private theorem continuousOn_model_coordChange
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace (TotalSpace V E)]
    (a b : Trivialization V (π V E)) [a.IsLinear ℂ] [b.IsLinear ℂ] :
    ContinuousOn (fun x ↦ (a.coordChangeL ℂ b x : V →L[ℂ] V))
      (a.baseSet ∩ b.baseSet) := by
  apply continuousOn_clm_apply.mpr
  intro v
  have hin : ContinuousOn (fun x : M ↦ (x, v))
      (a.baseSet ∩ b.baseSet) :=
    continuousOn_id.prodMk continuousOn_const
  have hback := a.continuousOn_symm.comp hin
    (fun x hx ↦ ⟨hx.1, Set.mem_univ v⟩)
  have hout := b.continuousOn.comp hback
    (fun x hx ↦ b.mem_source.mpr hx.2)
  exact hout.snd.congr (fun x hx ↦ a.coordChangeL_apply b hx v)

omit hC hT in
private theorem isLinear_retyped_atlas_chart
    (A : SmoothComplexBundleAtlas (n := n) E) (i : A.Index)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : (Fin (A.rank i) → ℂ) ≃L[ℂ] V) :
    letI := nativeModelTopology E V
    (((A.chart i).transFiberHomeomorph c.toHomeomorph).compHomeomorph
      (nativeModelTotalHomeomorph E V)).IsLinear ℂ := by
  let := nativeModelTopology E V
  constructor
  intro x hx
  constructor
  · intro v w
    change c (A.chart i ⟨x, v + w⟩).2 =
      c (A.chart i ⟨x, v⟩).2 + c (A.chart i ⟨x, w⟩).2
    rw [(A.linear i x hx).map_add, map_add]
  · intro a v
    change c (A.chart i ⟨x, a • v⟩).2 = a • c (A.chart i ⟨x, v⟩).2
    rw [(A.linear i x hx).map_smul, map_smul]

omit hC hT in
private theorem atlas_rank_eq_fiber_finrank
    (A : SmoothComplexBundleAtlas (n := n) E) (i : A.Index)
    (x : M) (hx : x ∈ (A.chart i).baseSet) : A.rank i = Module.finrank ℂ (E x) := by
  have hc := (A.frameLinearEquiv i x hx).finrank_eq
  simpa only [Module.finrank_pi, Module.finrank_self, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hc.symm

omit hC hT in
private theorem retypedAtlasChart_symm
    (A : SmoothComplexBundleAtlas (n := n) E) (i : A.Index)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : (Fin (A.rank i) → ℂ) ≃L[ℂ] V) (x : M) (hx : x ∈ (A.chart i).baseSet) (v : V) :
    letI := nativeModelTopology E V
    let t : Trivialization V (π V E) :=
      ((A.chart i).transFiberHomeomorph c.toHomeomorph).compHomeomorph
        (nativeModelTotalHomeomorph E V)
    t.symm x v = (A.frameLinearEquiv i x hx).symm (c.symm v) := by
  let := nativeModelTopology E V
  let t : Trivialization V (π V E) :=
    ((A.chart i).transFiberHomeomorph c.toHomeomorph).compHomeomorph
      (nativeModelTotalHomeomorph E V)
  change t.symm x v = _
  apply (A.frameLinearEquiv i x hx).injective
  rw [LinearEquiv.apply_symm_apply]
  apply c.injective
  change (t ⟨x, t.symm x v⟩).2 = c (c.symm v)
  rw [t.apply_mk_symm hx, ContinuousLinearEquiv.apply_symm_apply]

omit hC hT in
private theorem atlas_chart_apply_frame_symm
    (A : SmoothComplexBundleAtlas (n := n) E) (i j : A.Index) (x : M)
    (hx : x ∈ (A.chart i).baseSet) (v : Fin (A.rank i) → ℂ) :
    (A.chart j ⟨x, (A.frameLinearEquiv i x hx).symm v⟩).2 =
      (A.chart j ((A.chart i).toPartialEquiv.symm (x, v))).2 := by
  exact congrArg (fun z : TotalSpace Unit E ↦ (A.chart j z).2)
    (TotalSpace.mk_cast (F := Unit) (E := E) ((A.chart i).proj_symm_apply' (x := v) hx)
      ((A.chart i).toOpenPartialHomeomorph.symm (x, v)).snd)

include hC hT in
omit hAction in
open Classical in
/-- A fixed-rank native model retains smooth forward and inverse maps for the specified atlas. -/
theorem exists_equivariant_smooth_model_of_rank_with_atlasMaps
    (A : SmoothComplexBundleAtlas (n := n) E) (σ : EquivariantStructure G E) (r : ℕ)
    (hr : ∀ x : M, Module.finrank ℂ (E x) = r)
    (hσ : ∀ (i j : A.Index) (k : Fin (A.rank i)),
      ContMDiffOn (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        𝓘(ℝ, Fin (A.rank j) → ℂ) ∞
        (fun p : G × M ↦ if hx : p.2 ∈ (A.chart i).baseSet then
          (A.chart j ⟨p.1 • p.2,
            σ.linearMap p.1 p.2 ((A.frameLinearEquiv i p.2 hx).symm (Pi.single k 1))⟩).2
          else 0)
        {p : G × M | p.2 ∈ (A.chart i).baseSet ∧ p.1 • p.2 ∈ (A.chart j).baseSet}) :
    ∃ F : SmoothFiniteComplexBundle (n := n) M, F.rank = r ∧
      letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∃ τ : EquivariantStructure G F.Fiber,
        τ.IsSmooth (n := n) (r := F.rank) IG ∧
          ∃ e : Iso E F.Fiber, e.IsEquivariant σ τ ∧
            IsSmoothAtlasBundleMap A
              (nativeSmoothComplexBundleAtlas (n := n) (r := F.rank) F.Fiber) e.toHom.linearMap ∧
            IsSmoothAtlasBundleMap
              (nativeSmoothComplexBundleAtlas (n := n) (r := F.rank) F.Fiber) A
              e.symm.toHom.linearMap := by
  classical
  let : IsFiniteRank E := A.isFiniteRank
  obtain ⟨h⟩ := nonempty_continuousHermitianMetric (E := E)
  let t₀ := (inferInstance : TopologicalSpace (TotalSpace Unit E))
  let : ∀ x, NormedAddCommGroup (E x) := h.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := h.fiberInnerProductSpace
  let : ∀ x, FiniteDimensional ℂ (E x) := fun x ↦ finite_fiber (E := E) x
  let V := EuclideanSpace ℂ (Fin r)
  let := nativeModelTopology E V
  choose idx hidx using A.covers
  have hdim (x : M) : A.rank (idx x) = r :=
    (atlas_rank_eq_fiber_finrank A (idx x) x (hidx x)).trans (hr x)
  let D (x : M) : EuclideanSpace ℂ (Fin (A.rank (idx x))) ≃L[ℂ] V :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [V, hdim x])).toContinuousLinearEquiv
  let c (x : M) : (Fin (A.rank (idx x)) → ℂ) ≃L[ℂ] V :=
    (EuclideanSpace.equiv (Fin (A.rank (idx x))) ℂ).symm.trans (D x)
  -- These are selected original smooth charts, retyped without changing any fiber vector.
  let chart (x : M) : Trivialization V (π V E) :=
    ((A.chart (idx x)).transFiberHomeomorph (c x).toHomeomorph).compHomeomorph
      (nativeModelTotalHomeomorph E V)
  have hlinear (i : M) : (chart i).IsLinear ℂ := isLinear_retyped_atlas_chart A (idx i) (c i)
  let b : FiberBundle V E :=
    { totalSpaceMk_isInducing' := (h.nativeFiberBundle r hr).totalSpaceMk_isInducing'
      trivializationAtlas' := Set.range chart
      trivializationAt' := chart
      mem_baseSet_trivializationAt' := hidx
      trivialization_mem_atlas' := fun x ↦ ⟨x, rfl⟩ }
  let := b
  let vb : VectorBundle ℂ V E :=
    { trivialization_linear' := by
        rintro _ ⟨i, rfl⟩
        exact hlinear i
      continuousOn_coordChange' := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        let := hlinear i
        let := hlinear j
        exact continuousOn_model_coordChange (chart i) (chart j) }
  let := vb
  -- Assemble the original smooth transition columns before changing the fixed coordinates.
  let B (i j : M) (x : M) : V →L[ℂ] V :=
    (D j).toContinuousLinearMap.comp
      ((A.coordChangeL (idx i) (idx j) x).comp (D i).symm.toContinuousLinearMap)
  have hBsmooth (i j : M) :
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, V →L[ℂ] V) ∞ (B i j)
        ((chart i).baseSet ∩ (chart j).baseSet) :=
    contMDiffOn_model_atlasCoordChange A (idx i) (idx j) (D i) (D j)
  have hB (i j : M) (x : M) (hx : x ∈ (chart i).baseSet ∩ (chart j).baseSet)
      (v : V) : (chart i).coordChangeL ℂ (chart j) x v = B i j x v := by
    let := hlinear i
    let := hlinear j
    rw [(chart i).coordChangeL_apply (chart j) hx v]
    let w : E x := (chart i).symm x v
    have hi : D i ((EuclideanSpace.equiv (Fin (A.rank (idx i))) ℂ).symm
        (A.chart (idx i) ⟨x, w⟩).2) = v :=
      congrArg Prod.snd ((chart i).apply_mk_symm hx.1 v)
    change c j (A.chart (idx j) ⟨x, w⟩).2 = _
    refine (congrArg (D j) (A.coordChangeL_apply (idx i) (idx j) x hx w)).trans ?_
    change _ = D j (A.coordChangeL (idx i) (idx j) x ((D i).symm v))
    rw [← hi, ContinuousLinearEquiv.symm_apply_apply]
  let : IsSmoothComplexBundle (n := n) (r := r) E := by
    constructor
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact (hBsmooth i j).congr (fun x hx ↦ ContinuousLinearMap.ext (hB i j x hx))
  have ht : modelTopology V E = t₀ :=
    ContinuousHermitianMetric.modelTopology_nativeModelTopology (E := E) r
  -- Rebuild only the continuity certificate; the moving-fiber linear maps are identical.
  let act := σ.linearMap
  have hone := σ.one_map
  have hmul := σ.mul_map
  have hcont := σ.continuous_action
  let τ : letI := modelTopology V E; EquivariantStructure G E := by
    let := modelTopology V E
    refine { linearMap := act
             one_map := hone
             mul_map := hmul
             continuous_action := ?_ }
    rw [ht]
    exact hcont
  let F : SmoothFiniteComplexBundle (n := n) M := { rank := r, Fiber := E }
  refine ⟨F, rfl, τ, ?_, ?_⟩
  · -- A fixed native column is a constant linear combination of the supplied atlas columns.
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ a
    let v := (c i).symm (EuclideanSpace.single a 1)
    let col (k : Fin (A.rank (idx i))) (p : G × M) : Fin (A.rank (idx j)) → ℂ :=
      if hx : p.2 ∈ (A.chart (idx i)).baseSet then
        (A.chart (idx j) ⟨p.1 • p.2,
          σ.linearMap p.1 p.2
            ((A.frameLinearEquiv (idx i) p.2 hx).symm (Pi.single k 1))⟩).2
      else 0
    have hs : ContMDiffOn (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, V) ∞
        (fun p : G × M ↦ c j (∑ k, v k • col k p))
        {p : G × M | p.2 ∈ (chart i).baseSet ∧ p.1 • p.2 ∈ (chart j).baseSet} := by
      apply (c j).toContinuousLinearMap.restrictScalars ℝ |>.contMDiff.comp_contMDiffOn
      apply contMDiffOn_finsetSum
      intro k _
      exact ((v k • ContinuousLinearMap.id ℂ (Fin (A.rank (idx j)) → ℂ)).restrictScalars
        ℝ).contMDiff.comp_contMDiffOn (hσ (idx i) (idx j) k)
    apply hs.congr
    intro p hp
    have hinner := retypedAtlasChart_symm A (idx i) (c i) p.2 hp.1
      (EuclideanSpace.single a 1)
    change c j ((A.chart (idx j) ⟨p.1 • p.2,
      σ.linearMap p.1 p.2 ((chart i).symmL ℂ p.2 (EuclideanSpace.single a 1))⟩).2) = _
    rw [(chart i).symmL_apply hp.1, hinner]
    apply congrArg (c j)
    let L := (A.frameLinearEquiv (idx j) (p.1 • p.2) hp.2).toLinearMap.comp
      ((σ.linearMap p.1 p.2).comp (A.frameLinearEquiv (idx i) p.2 hp.1).symm.toLinearMap)
    have he := congrArg L ((Pi.basisFun ℂ (Fin (A.rank (idx i)))).sum_repr v)
    have hpi : p.2 ∈ (A.chart (idx i)).baseSet := hp.1
    simp only [col, dite_eq_left hpi]
    change L v = ∑ k, v k • L (Pi.single k 1)
    simpa only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply] using he.symm
  · -- The identity on every vector intertwines the two literally identical moving maps.
    let e : @Iso M E E _ _ _ _ t₀ (modelTopology V E) :=
      @Iso.mk M E E _ _ _ _ t₀ (modelTopology V E)
        (fun x ↦ LinearEquiv.refl ℂ (E x))
        (by rw [ht]; exact continuous_id)
        (by rw [ht]; exact continuous_id)
    refine ⟨e, (fun _ _ _ ↦ rfl), ?_, ?_⟩
    · -- Forward coordinates are original transition matrices followed by one fixed model map.
      refine ⟨contMDiff_id, ?_⟩
      rintro i ⟨_, ⟨j, rfl⟩⟩ k
      let output := (EuclideanSpace.equiv (Fin r) ℂ).toContinuousLinearMap.comp
        (c j).toContinuousLinearMap
      have hs := (output.restrictScalars ℝ).contMDiff.comp_contMDiffOn
        (A.contMDiffOn_coordChange i (idx j) k)
      apply hs.congr
      intro x hx
      simp only [dite_eq_left hx.1]
      change output ((A.chart (idx j)
        ⟨x, (A.frameLinearEquiv i x hx.1).symm (Pi.single k 1)⟩).2) = _
      apply congrArg output
      exact atlas_chart_apply_frame_symm A i (idx j) x hx.1 (Pi.single k 1)
    · -- Inverse coordinates expand the same constant model vector in the original chart basis.
      refine ⟨contMDiff_id, ?_⟩
      rintro ⟨_, ⟨i, rfl⟩⟩ j k
      let v := (c i).symm ((EuclideanSpace.equiv (Fin r) ℂ).symm (Pi.single k 1))
      have hs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, Fin (A.rank j) → ℂ) ∞
          (fun x : M ↦ ∑ a, v a •
            (A.chart j ((A.chart (idx i)).toPartialEquiv.symm (x, Pi.single a 1))).2)
          ((A.chart (idx i)).baseSet ∩ (A.chart j).baseSet) := by
        apply contMDiffOn_finsetSum
        intro a _
        exact ((v a • ContinuousLinearMap.id ℂ (Fin (A.rank j) → ℂ)).restrictScalars ℝ)
          |>.contMDiff.comp_contMDiffOn (A.contMDiffOn_coordChange (idx i) j a)
      apply hs.congr
      intro x hx
      let N := nativeSmoothComplexBundleAtlas (n := n) (r := r) E
      have hnx : letI := modelTopology V E
          x ∈ (N.chart ⟨chart i, ⟨i, rfl⟩⟩).baseSet := hx.1
      rw [dite_eq_left hnx]
      let frame : E x ≃ₗ[ℂ] (Fin r → ℂ) :=
        @frameLinearEquiv n M _ _ E _ _ (modelTopology V E) N ⟨chart i, ⟨i, rfl⟩⟩ x hnx
      have hinverse : frame.symm
          (Pi.single k 1) = (A.frameLinearEquiv (idx i) x hx.1).symm v := by
        apply frame.injective
        rw [LinearEquiv.apply_symm_apply]
        change Pi.single k 1 = (EuclideanSpace.equiv (Fin r) ℂ)
          (c i ((A.frameLinearEquiv (idx i) x hx.1)
            ((A.frameLinearEquiv (idx i) x hx.1).symm v)))
        rw [LinearEquiv.apply_symm_apply]
        exact ((EuclideanSpace.equiv (Fin r) ℂ).apply_symm_apply _).symm.trans
          (congrArg (EuclideanSpace.equiv (Fin r) ℂ) ((c i).apply_symm_apply _).symm)
      change (A.chart j ⟨x, frame.symm
        (Pi.single k 1)⟩).2 = _
      rw [hinverse]
      let L := (A.frameLinearEquiv j x hx.2).toLinearMap.comp
        (A.frameLinearEquiv (idx i) x hx.1).symm.toLinearMap
      have he := congrArg L ((Pi.basisFun ℂ (Fin (A.rank (idx i)))).sum_repr v)
      have hcolumn (a : Fin (A.rank (idx i))) :
          L (Pi.single a 1) =
            (A.chart j ((A.chart (idx i)).toPartialEquiv.symm (x, Pi.single a 1))).2 := by
        exact atlas_chart_apply_frame_symm A (idx i) j x hx.1 (Pi.single a 1)
      change L v = _
      simpa only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, hcolumn] using he.symm


include hC hT in
omit hAction in
open Classical in
/-- A specified jointly smooth equivariant atlas of fixed rank has the same native smooth model. -/
theorem exists_equivariant_smooth_model_of_rank
    (A : SmoothComplexBundleAtlas (n := n) E) (σ : EquivariantStructure G E) (r : ℕ)
    (hr : ∀ x : M, Module.finrank ℂ (E x) = r)
    (hσ : ∀ (i j : A.Index) (k : Fin (A.rank i)),
      ContMDiffOn (IG.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        𝓘(ℝ, Fin (A.rank j) → ℂ) ∞
        (fun p : G × M ↦ if hx : p.2 ∈ (A.chart i).baseSet then
          (A.chart j ⟨p.1 • p.2,
            σ.linearMap p.1 p.2 ((A.frameLinearEquiv i p.2 hx).symm (Pi.single k 1))⟩).2
          else 0)
        {p : G × M | p.2 ∈ (A.chart i).baseSet ∧ p.1 • p.2 ∈ (A.chart j).baseSet}) :
    ∃ F : SmoothFiniteComplexBundle (n := n) M, F.rank = r ∧
      letI := modelTopology (EuclideanSpace ℂ (Fin F.rank)) F.Fiber
      ∃ τ : EquivariantStructure G F.Fiber,
        τ.IsSmooth (n := n) (r := F.rank) IG ∧
          ∃ e : Iso E F.Fiber, e.IsEquivariant σ τ := by
  -- Forget only the two additional smooth-atlas compatibility certificates.
  obtain ⟨F, hrF, τ, hτ, e, he, _, _⟩ :=
    exists_equivariant_smooth_model_of_rank_with_atlasMaps IG A σ r hr hσ
  exact ⟨F, hrF, τ, hτ, e, he⟩

end AtiyahSinger.SmoothComplexBundleAtlas

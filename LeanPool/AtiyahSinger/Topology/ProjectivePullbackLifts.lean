/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.ProjectiveLineSections
public import LeanPool.AtiyahSinger.Topology.ProjectiveTautologicalComparison

/-!
# Lifting actual families of lines to projective pullbacks

Public module ID: M2019.

A continuous family of original orthogonal projections over a composite base
map gives a map to the native pulled-back projective bundle. The construction
keeps the actual projector and is used for the two summand axes in a product
of projective line bundles.

Source: the universal property of pullback bundles, Hatcher, Vector Bundles
and K-Theory, Section 1.1. Continuity uses the same original local frame in
both native Hom bundles.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle

universe u

variable (r : ℕ) {X Y Z : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (E : X → Type u) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  (h : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    ContinuousHermitianMetric E) (f : C(Y, X)) (g : C(Z, Y))

/-- The normed additive structure inherited by a fiber of the projective pullback. -/
local instance projectivePullbackLiftNormedAddCommGroup :
    ∀ y : Y, NormedAddCommGroup (((f : Y → X) *ᵖ E) y) :=
  fun y ↦ inferInstanceAs (NormedAddCommGroup (E (f y)))

/-- The complex normed structure inherited by a fiber of the projective pullback. -/
local instance projectivePullbackLiftNormedSpace : ∀ y : Y, NormedSpace ℂ (((f : Y → X) *ᵖ E) y) :=
  fun y ↦ inferInstanceAs (NormedSpace ℂ (E (f y)))

/-- The pullback atlas used by the total-space comparison. -/
local instance projectivePullbackLiftFiberBundle :
    FiberBundle (EuclideanSpace ℂ (Fin r)) ((f : Y → X) *ᵖ E) :=
  FiberBundle.pullback (F := EuclideanSpace ℂ (Fin r)) (E := E) f

local instance projectivePullbackLiftVectorBundle :
    VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) ((f : Y → X) *ᵖ E) :=
  VectorBundle.pullback ℂ (F := EuclideanSpace ℂ (Fin r)) (E := E) f

attribute [local instance] hermitianProjectiveTopology hermitianProjectivePullbackTopology

/-- An original continuous family of projections lifts along the specified composite base map. -/
def hermitianProjectivePullbackLift
    (a : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
      ∀ z : Z, HermitianProjectiveSpace (E (f (g z))) (h.toCore (f (g z))))
    (ha : Continuous (fun z ↦ (⟨f (g z), (a z).val⟩ :
      TotalSpace (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
        (fun x ↦ E x →L[ℂ] E x)))) :
    @ContinuousMap Z (HermitianProjectiveBundle r ((f : Y → X) *ᵖ E)
      (hermitianProjectivePullbackMetric r E h f)) _
      (hermitianProjectivePullbackTopology r E h f) := by
  refine @ContinuousMap.mk Z (HermitianProjectiveBundle r ((f : Y → X) *ᵖ E)
    (hermitianProjectivePullbackMetric r E h f)) _ (hermitianProjectivePullbackTopology r E h f)
    (fun z ↦ ⟨g z, a z⟩) ?_
  let V := EuclideanSpace ℂ (Fin r)
  let : ∀ y, IsTopologicalAddGroup (((f : Y → X) *ᵖ E) y) := fun y ↦
    inferInstanceAs (IsTopologicalAddGroup (E (f y)))
  let : ∀ y, ContinuousSMul ℂ (((f : Y → X) *ᵖ E) y) := fun y ↦
    inferInstanceAs (ContinuousSMul ℂ (E (f y)))
  let : TopologicalSpace (TotalSpace (V →L[ℂ] V)
      (fun y ↦ (((f : Y → X) *ᵖ E) y) →L[ℂ] (((f : Y → X) *ᵖ E) y))) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℂ)
      V ((f : Y → X) *ᵖ E) V ((f : Y → X) *ᵖ E)
  let F := (f : Y → X) *ᵖ E
  let : FiberBundle V F := projectivePullbackLiftFiberBundle r E f
  let : VectorBundle ℂ V F := projectivePullbackLiftVectorBundle r E f
  have hlift : Continuous (fun z ↦ (⟨g z, (a z).val⟩ :
      TotalSpace (V →L[ℂ] V) (fun y ↦ F y →L[ℂ] F y))) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply (continuousAt_hom_bundle (RingHom.id ℂ) _).mpr
    refine ⟨g.continuous.continuousAt, ?_⟩
    have hcoord := (continuousAt_hom_bundle (RingHom.id ℂ) _ (x₀ := z)).mp
      ha.continuousAt
    apply hcoord.2.congr_of_eventuallyEq
    let e := trivializationAt V E (f (g z))
    have hnear : ∀ᶠ w : Z in nhds z, f (g w) ∈ e.baseSet :=
      (f.continuous.comp g.continuous).continuousAt.eventually
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt V E (f (g z))))
    filter_upwards [hnear] with w hw
    apply ContinuousLinearMap.ext
    intro v
    change ((e.pullback f).continuousLinearMapAt ℂ (g w))
        ((a w).val ((e.pullback f).symmL ℂ (g w) v)) =
      (e.continuousLinearMapAt ℂ (f (g w)))
        ((a w).val (e.symmL ℂ (f (g w)) v))
    erw [e.continuousLinearMapAt_apply_of_mem ℂ hw,
      (e.pullback f).continuousLinearMapAt_apply_of_mem ℂ hw,
      e.symmL_apply hw, (e.pullback f).symmL_apply hw]
    rw [(e.pullback f).symm_apply hw]
    rfl
  let Q := HermitianProjectiveBundle r ((f : Y → X) *ᵖ E)
    (hermitianProjectivePullbackMetric r E h f)
  let cover (p : Q) :=
    (p.1, (⟨p.1, p.2.val⟩ : TotalSpace (V →L[ℂ] V) (fun y ↦ F y →L[ℂ] F y)))
  let lift (z : Z) : Q := ⟨g z, a z⟩
  let : TopologicalSpace Q := hermitianProjectivePullbackTopology r E h f
  have hc : Continuous (cover ∘ lift) := g.continuous.prodMk hlift
  have hinducing : Topology.IsInducing cover := ⟨rfl⟩
  exact (hinducing.continuous_iff (f := lift)).mpr hc

end AtiyahSinger.ComplexBundle

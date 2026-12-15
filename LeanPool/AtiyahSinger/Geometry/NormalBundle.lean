/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Geometry.SmoothBundleRightInverse

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Paracompact

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# The quotient normal bundle of a smooth immersion

Public module ID: M1308.

The fiber at x is the actual quotient of T_(f x)N by the range of df_x.
Its total topology is the quotient topology of the original pulled-back tangent
bundle. A smooth finite-dimensional immersion gives this family its standard
smooth vector-bundle atlas, with the original quotient map smooth. One shared
existence witness supplies all the native mathlib bundle instances.

The local construction needs no properness, ambient embedding, metric or global
countability assumption. Global smooth splitting is a separate result over a
Hausdorff paracompact base. Sources: SG III.12, the normal-bundle construction
preceding (12.7),
and HU III.8.2, III.9.6 and 18.2.6 for cokernels, splitting and normal bundles.
HU III.9.6 gives continuous splitting; the smooth right inverse below is the
standard smooth supplement using local splittings and a smooth partition of unity.
Both the smooth quotient atlas and its global smooth right inverse are constructed below.
The gluing uses arbitrary locally finite refinements, with no countable-cover assumption.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle Manifold Set Topology
open scoped Manifold ContDiff

/-- The standard finite coordinate model for the codimension; an implementation abbreviation. -/
abbrev NormalModel (E F : Type*) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] : Type :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ E))

section Quotient

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]

/-- The normal fiber is the actual cokernel of the manifold differential. -/
abbrev NormalBundle (f : M → N) (x : M) : Type _ :=
  TangentSpace J (f x) ⧸ LinearMap.range (mfderiv I J f x).toLinearMap

/-- The original pulled-back tangent vector maps to its quotient class over the same point. -/
def normalQuotientMap (G : Type*) (f : M → N) :
    TotalSpace F (f *ᵖ (TangentSpace J)) → TotalSpace G (NormalBundle I J f) :=
  fun z ↦ ⟨z.proj, (LinearMap.range (mfderiv I J f z.proj).toLinearMap).mkQ z.snd⟩

/-- The normal total topology is coinduced by the original fiberwise quotient map. -/
@[reducible]
def normalBundleTopology [IsManifold J 1 N] (G : Type*) (f : M → N) :
    TopologicalSpace (TotalSpace G (NormalBundle I J f)) :=
  TopologicalSpace.coinduced (normalQuotientMap I J G f) inferInstance

/-- The image is closed in the original tangent topology.
After a compatible fiber norm is chosen, this also supports the usual quotient norm. -/
instance normalBundleRangeIsClosed [FiniteDimensional ℝ F] (f : M → N) (x : M) :
    IsClosed (LinearMap.range (mfderiv I J f x).toLinearMap :
      Set (TangentSpace J (f x))) :=
  Submodule.isClosed_of_finiteDimensional _

end Quotient

attribute [local instance] normalBundleTopology

section SmoothAtlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]

open Manifold Set Topology in
omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
private theorem exists_normalChart
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hf : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x : M) :
    IsImmersionAtOfComplement (NormalModel E F) 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  classical
  let C := hf.complement
  let := hf.instNormedAddCommGroupComplement
  let := hf.instNormedSpaceComplement
  let h := hf.isImmersionOfComplement_complement x
  let : FiniteDimensional ℝ (E × C) := h.equiv.toLinearEquiv.symm.finiteDimensional
  let : FiniteDimensional ℝ C := FiniteDimensional.of_injective
    (LinearMap.inr ℝ E C) (fun _ _ h ↦ congrArg Prod.snd h)
  have heq := h.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at heq
  change Module.finrank ℝ E + Module.finrank ℝ C = Module.finrank ℝ F at heq
  have hdim : Module.finrank ℝ C = Module.finrank ℝ (NormalModel E F) := by
    simp only [NormalModel, finrank_euclideanSpace_fin]
    omega
  exact h.trans_F (LinearEquiv.ofFinrankEq C (NormalModel E F) hdim).toContinuousLinearEquiv

open Manifold Set Topology in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N] in
private theorem normalChart_derivative
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hmodel : ∀ x : M, IsImmersionAtOfComplement (NormalModel E F)
      𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x) (x y : M)
    (hy : y ∈ (hmodel x).domChart.source) :
    let h := hmodel x
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) h.codChart (f y)).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y) =
      (h.equiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E (NormalModel E F))).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h.domChart y) := by
  let h := hmodel x
  let L := h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E (NormalModel E F))
  have hbase (z : M) (hz : z ∈ h.domChart.source) :
      h.codChart (f z) = L (h.domChart z) := by
    have hcz : h.domChart z ∈ (h.domChart.extend 𝓘(ℝ, E)).target := by
      simpa only [mfld_simps] using h.domChart.map_source hz
    have hv := h.writtenInCharts hcz
    change h.codChart (f (h.domChart.symm (h.domChart z))) = h.equiv (h.domChart z, 0) at hv
    rwa [h.domChart.left_inv hz] at hv
  have hevent : (h.codChart ∘ f : M → F) =ᶠ[𝓝 y] L ∘ h.domChart :=
    Filter.eventuallyEq_of_mem (h.domChart.open_source.mem_nhds hy) hbase
  have hder := hevent.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F))
  rw [mfderiv_comp y
      ((contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
        (h.source_subset_preimage_source hy)).mdifferentiableAt (by simp))
      (f.contMDiff.mdifferentiable (by simp) y),
    mfderiv_comp y ((L.contMDiff (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hy).mdifferentiableAt
        (by simp))] at hder
  rw [mfderiv_eq_fderiv] at hder
  change _ = (fderiv ℝ L (h.domChart y)).comp
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h.domChart y) at hder
  rw [L.fderiv] at hder
  dsimp only
  exact hder

open Manifold Set Topology in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, F) ∞ N] in
private theorem exists_normalFiberCoordinates
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hmodel : ∀ x : M, IsImmersionAtOfComplement (NormalModel E F)
      𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x) (x y : M)
    (hy : y ∈ (hmodel x).domChart.source) :
    let h := hmodel x
    ∃ e : NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f y ≃L[ℝ] NormalModel E F,
      (∀ v, e ((LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y).toLinearMap).mkQ v) =
        (h.equiv.symm (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) h.codChart (f y) v)).2) ∧
      (∀ w, e.symm w =
        (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y).toLinearMap).mkQ
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) h.codChart.symm
            (h.codChart (f y)) (h.equiv (0, w)))) := by
  classical
  let h := hmodel x
  have hd : h.domChart.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨fun z hz ↦ (contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hz
        |>.mdifferentiableAt (by simp)).mdifferentiableWithinAt,
      fun z hz ↦ (contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hz
        |>.mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  have hc : h.codChart.MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) :=
    ⟨fun z hz ↦ (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hz
        |>.mdifferentiableAt (by simp)).mdifferentiableWithinAt,
      fun z hz ↦ (contMDiffAt_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hz
        |>.mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  let A := hd.mfderiv hy
  let B := (hc.mfderiv (h.source_subset_preimage_source hy)).trans h.equiv.symm
  let P := (ContinuousLinearMap.snd ℝ E (NormalModel E F)).comp B.toContinuousLinearMap
  let S := LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y).toLinearMap
  have hcoord (v : TangentSpace 𝓘(ℝ, E) y) :
      B (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y v) = (A v, 0) := by
    have hv := congrArg (fun L ↦ L v) (normalChart_derivative f hmodel x y hy)
    have heq := congrArg h.equiv.symm hv
    exact heq.trans (h.equiv.symm_apply_apply (A v, 0))
  have hker : S = P.toLinearMap.ker := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      change (B (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y w)).2 = 0
      rw [hcoord]
    · intro hv
      change (B v).2 = 0 at hv
      obtain ⟨w, hw⟩ := A.surjective (B v).1
      refine ⟨w, B.injective ?_⟩
      change B (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y w) = B v
      rw [hcoord, hw]
      exact Prod.ext rfl hv.symm
  let Q : NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f y →L[ℝ] NormalModel E F :=
    S.liftQL P hker.le
  have hinj : Function.Injective Q :=
    LinearMap.ker_eq_bot.mp (S.ker_liftQ_eq_bot' P.toLinearMap hker)
  have hright (w : NormalModel E F) : Q (S.mkQ (B.symm (0, w))) = w := by
    change (B (B.symm (0, w))).2 = w
    rw [B.apply_symm_apply]
  let e := (LinearEquiv.ofBijective Q.toLinearMap
    ⟨hinj, fun w ↦ ⟨S.mkQ (B.symm (0, w)), hright w⟩⟩).toContinuousLinearEquiv
  refine ⟨e, fun _ ↦ rfl, ?_⟩
  intro w
  apply e.injective
  exact (e.apply_symm_apply w).trans (hright w).symm

open Manifold Set Topology in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem contMDiff_pullbackTangentLift
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, F)).tangent ∞
      (fun z : TotalSpace F ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F))) ↦
        (⟨f z.proj, z.snd⟩ : TangentBundle 𝓘(ℝ, F) N)) := by
  intro z
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  constructor
  · exact f.contMDiff.contMDiffAt.comp z
      (Bundle.contMDiffAt_proj ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F))))
  · have h := (Bundle.contMDiffAt_totalSpace_iff.mp
      (show ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
        id z from contMDiffAt_id)).2
    exact h

open Manifold Set Topology in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem contMDiff_normalChart_forward
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hmodel : ∀ x : M, IsImmersionAtOfComplement (NormalModel E F)
      𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x) (x : M) :
    let h := hmodel x
    ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (𝓘(ℝ, E).prod 𝓘(ℝ, NormalModel E F)) ∞
      (fun z : TotalSpace F ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F))) ↦
        (z.proj, (h.equiv.symm
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) h.codChart (f z.proj) z.snd)).2))
      ((fun z ↦ z.proj) ⁻¹' h.domChart.source) := by
  let h := hmodel x
  dsimp only
  intro z hz
  have hcod := contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
    (h.source_subset_preimage_source hz)
  have ht := hcod.contMDiffAt_tangentMap (X := (⟨f z.proj, z.snd⟩ :
    TangentBundle 𝓘(ℝ, F) N)) (m := ∞) (by simp)
  have hv := ((contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).contMDiffAt.comp _ ht).comp z
    (contMDiff_pullbackTangentLift f).contMDiffAt
  let P := (ContinuousLinearMap.snd ℝ E (NormalModel E F)).comp
    h.equiv.symm.toContinuousLinearMap
  exact ((Bundle.contMDiffAt_proj ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F)))).prodMk
    (P.contMDiff.contMDiffAt.comp z hv)).contMDiffWithinAt

open Manifold Set Topology in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem contMDiff_normalChart_backward
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hmodel : ∀ x : M, IsImmersionAtOfComplement (NormalModel E F)
      𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x) (x : M) :
    let h := hmodel x
    ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, NormalModel E F))
      (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun p : M × NormalModel E F ↦
        (⟨p.1, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) h.codChart.symm
          (h.codChart (f p.1)) (h.equiv (0, p.2))⟩ :
          TotalSpace F ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F)))))
      (h.domChart.source ×ˢ univ) := by
  let h := hmodel x
  dsimp only
  intro p hp
  have hcod := contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
    (h.source_subset_preimage_source hp.1)
  have hci := contMDiffAt_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
    (h.codChart.map_source (h.source_subset_preimage_source hp.1))
  let k (q : M × NormalModel E F) : TangentBundle 𝓘(ℝ, F) F :=
    ⟨h.codChart (f q.1), h.equiv (0, q.2)⟩
  have hk : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, NormalModel E F))
      (𝓘(ℝ, F)).tangent ∞ k p :=
    by
      let L := h.equiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ E (NormalModel E F))
      have hfirst : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, NormalModel E F)) 𝓘(ℝ, F) ∞
          (fun q : M × NormalModel E F ↦ h.codChart (f q.1)) p :=
        (hcod.comp p.1 f.contMDiff.contMDiffAt).comp p contMDiffAt_fst
      have hsecond : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, NormalModel E F)) 𝓘(ℝ, F) ∞
          (fun q : M × NormalModel E F ↦ L q.2) p :=
        L.contMDiff.contMDiffAt.comp p contMDiffAt_snd
      apply Bundle.contMDiffAt_totalSpace_iff.mpr
      refine ⟨hfirst, ?_⟩
      simpa only [trivializationAt_model_space_apply, k, L, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe] using hsecond
  have ht := (hci.contMDiffAt_tangentMap (X := k p) (m := ∞) (by simp)).comp p hk
  have htarget : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, NormalModel E F)) (𝓘(ℝ, F)).tangent ∞
      (fun q : M × NormalModel E F ↦
        (⟨f q.1, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) h.codChart.symm
          (h.codChart (f q.1)) (h.equiv (0, q.2))⟩ : TangentBundle 𝓘(ℝ, F) N)) p := by
    apply ht.congr_of_eventuallyEq
    filter_upwards [(h.domChart.open_source.preimage continuous_fst).mem_nhds hp.1] with q hq
    exact TotalSpace.ext
      (h.codChart.left_inv (h.source_subset_preimage_source hq)).symm (by rfl)
  apply ContMDiffAt.contMDiffWithinAt
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  constructor
  · exact contMDiffAt_fst
  · exact (Bundle.contMDiffAt_totalSpace_iff.mp htarget).2

open Manifold Set Topology in
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
omit [FiniteDimensional ℝ E] in
private theorem exists_normalTrivialization
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hmodel : ∀ x : M, IsImmersionAtOfComplement (NormalModel E F)
      𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x) (x : M) :
    let h := hmodel x
    ∃ e : Trivialization (NormalModel E F)
        (Bundle.TotalSpace.proj : TotalSpace (NormalModel E F)
          (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f) → M),
      e.baseSet = h.domChart.source ∧ e.IsLinear ℝ ∧
      (∀ z : TotalSpace F ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F))),
        z.proj ∈ h.domChart.source →
        e (normalQuotientMap 𝓘(ℝ, E) 𝓘(ℝ, F) (NormalModel E F) f z) =
          (z.proj, (h.equiv.symm
            (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) h.codChart (f z.proj) z.snd)).2)) ∧
      (∀ p : M × NormalModel E F, p.1 ∈ h.domChart.source →
        e.toOpenPartialHomeomorph.symm p =
          normalQuotientMap 𝓘(ℝ, E) 𝓘(ℝ, F) (NormalModel E F) f
            ⟨p.1, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) h.codChart.symm
              (h.codChart (f p.1)) (h.equiv (0, p.2))⟩) := by
  classical
  let h := hmodel x
  let G := NormalModel E F
  let V := NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f
  let Q := normalQuotientMap 𝓘(ℝ, E) 𝓘(ℝ, F) G f
  have hQsurj : Function.Surjective Q := by
    rintro ⟨y, v⟩
    obtain ⟨w, rfl⟩ :=
      (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y).toLinearMap).mkQ_surjective v
    exact ⟨⟨y, w⟩, rfl⟩
  have hQ : IsQuotientMap Q := ⟨⟨rfl⟩, hQsurj⟩
  have hproj : Continuous (Bundle.TotalSpace.proj : TotalSpace G V → M) := by
    apply hQ.continuous_iff.mpr
    exact FiberBundle.continuous_proj F ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F)))
  let e (y : M) (hy : y ∈ h.domChart.source) : V y ≃L[ℝ] G :=
    (exists_normalFiberCoordinates f hmodel x y hy).choose
  have he (y : M) (hy : y ∈ h.domChart.source) :=
    (exists_normalFiberCoordinates f hmodel x y hy).choose_spec
  let forward (z : TotalSpace G V) : M × G :=
    (z.proj, if hz : z.proj ∈ h.domChart.source then e z.proj hz z.snd else 0)
  let backward (p : M × G) : TotalSpace G V :=
    ⟨p.1, if hp : p.1 ∈ h.domChart.source then (e p.1 hp).symm p.2 else 0⟩
  have hforwardQ (z : TotalSpace F ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F))))
      (hz : z.proj ∈ h.domChart.source) :
      forward (Q z) = (z.proj, (h.equiv.symm
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) h.codChart (f z.proj) z.snd)).2) := by
    apply Prod.ext
    · rfl
    change (if hz : z.proj ∈ h.domChart.source then
      e z.proj hz ((LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f z.proj).toLinearMap).mkQ z.snd)
        else 0) = _
    rw [dite_eq_left hz]
    exact (he z.proj hz).1 z.snd
  have hbackwardQ (p : M × G) (hp : p.1 ∈ h.domChart.source) : backward p =
      Q ⟨p.1, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) h.codChart.symm
        (h.codChart (f p.1)) (h.equiv (0, p.2))⟩ := by
    apply congrArg (TotalSpace.mk p.1)
    rw [dite_eq_left hp]
    exact (he p.1 hp).2 p.2
  have hforward : ContinuousOn forward ((fun z ↦ z.proj) ⁻¹' h.domChart.source) := by
    apply (hQ.continuousOn_isOpen_iff (h.domChart.open_source.preimage hproj)).mpr
    exact (contMDiff_normalChart_forward f hmodel x).continuousOn.congr (fun z hz ↦
      hforwardQ z hz)
  have hbackward : ContinuousOn backward (h.domChart.source ×ˢ univ) := by
    exact (hQ.continuous.comp_continuousOn
      (contMDiff_normalChart_backward f hmodel x).continuousOn).congr (fun p hp ↦
        hbackwardQ p hp.1)
  let t : Trivialization G (Bundle.TotalSpace.proj : TotalSpace G V → M) :=
    { toFun := forward
      invFun := backward
      source := (fun z ↦ z.proj) ⁻¹' h.domChart.source
      target := h.domChart.source ×ˢ univ
      map_source' := fun _ hz ↦ ⟨hz, mem_univ _⟩
      map_target' := fun _ hp ↦ hp.1
      left_inv' := by
        intro z hz
        change z.proj ∈ h.domChart.source at hz
        apply congrArg (TotalSpace.mk z.proj)
        change (if hh : z.proj ∈ h.domChart.source then (e z.proj hh).symm
          (if hh : z.proj ∈ h.domChart.source then e z.proj hh z.snd else 0) else 0) = z.snd
        rw [dite_eq_left hz, dite_eq_left hz, ContinuousLinearEquiv.symm_apply_apply]
      right_inv' := by
        intro p hp
        apply Prod.ext
        · rfl
        change (if hh : p.1 ∈ h.domChart.source then e p.1 hh
          (if hh : p.1 ∈ h.domChart.source then (e p.1 hh).symm p.2 else 0) else 0) = p.2
        rw [dite_eq_left hp.1, dite_eq_left hp.1, ContinuousLinearEquiv.apply_symm_apply]
      open_source := h.domChart.open_source.preimage hproj
      open_target := h.domChart.open_source.prod isOpen_univ
      continuousOn_toFun := hforward
      continuousOn_invFun := hbackward
      baseSet := h.domChart.source
      open_baseSet := h.domChart.open_source
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ ↦ rfl }
  refine ⟨t, rfl, ?_, hforwardQ, hbackwardQ⟩
  constructor
  intro y hy
  change y ∈ h.domChart.source at hy
  change IsLinearMap ℝ (fun v : V y ↦
    if hh : y ∈ h.domChart.source then e y hh v else 0)
  simp only [dite_eq_left hy]
  exact (e y hy).toLinearMap.isLinear

-- Retain the original manifold interface; local immersion charts already provide base smoothness.
omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A smooth immersion has its standard smooth quotient normal bundle and quotient map. -/
theorem exists_normalBundle_atlas
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hf : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) :
    ∃ hB : FiberBundle (NormalModel E F) (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f),
      letI := hB
      ∃ hV : VectorBundle ℝ (NormalModel E F) (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f),
        letI := hV
        ContMDiffVectorBundle ∞ (NormalModel E F)
            (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f) 𝓘(ℝ, E) ∧
          ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F))
            (𝓘(ℝ, E).prod 𝓘(ℝ, NormalModel E F)) ∞
            (normalQuotientMap 𝓘(ℝ, E) 𝓘(ℝ, F) (NormalModel E F) f) := by
  classical
  -- The local normal form has the prescribed codimension at every point.
  have hmodel := exists_normalChart f hf
  have hFiber := exists_normalFiberCoordinates f hmodel
  have hForward := contMDiff_normalChart_forward f hmodel
  have hBackward := contMDiff_normalChart_backward f hmodel
  have hTriv := exists_normalTrivialization f hmodel
  -- The chart coordinates induce the native topology on each quotient fiber.
  have hInducing (x : M) :
      IsInducing (TotalSpace.mk x : NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f x →
        TotalSpace (NormalModel E F) (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f)) := by
    let h := hmodel x
    let t := (hTriv x).choose
    have ht := (hTriv x).choose_spec
    have hx : x ∈ h.domChart.source := h.mem_domChart_source
    let e := (hFiber x x hx).choose
    have he := (hFiber x x hx).choose_spec
    have hmap : (t : TotalSpace (NormalModel E F) (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f) →
        M × NormalModel E F) ∘ TotalSpace.mk x = fun v ↦ (x, e v) := by
      funext v
      obtain ⟨w, rfl⟩ :=
        (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).toLinearMap).mkQ_surjective v
      exact (ht.2.2.1 ⟨x, w⟩ hx).trans (Prod.ext rfl (he.1 w).symm)
    have hsource (v : NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f x) :
        (⟨x, v⟩ : TotalSpace (NormalModel E F) _) ∈ t.source := by
      apply t.mem_source.mpr
      rwa [ht.1]
    apply isInducing_iff_nhds.mpr
    intro v
    rw [t.nhds_eq_comap_inf_principal (hsource v), Filter.comap_inf,
      Filter.comap_principal, Filter.comap_comap]
    have hpre : (TotalSpace.mk x) ⁻¹' t.source = univ := eq_univ_of_forall hsource
    rw [hpre, Filter.principal_univ, inf_top_eq]
    change 𝓝 v = Filter.comap (t ∘ TotalSpace.mk x) (𝓝 ((t ∘ TotalSpace.mk x) v))
    rw [hmap]
    exact ((isEmbedding_prodMkRight x).isInducing.comp e.toHomeomorph.isInducing).nhds_eq_comap v
  -- Evaluate transitions on vectors, then use finite dimension to obtain operator smoothness.
  have hTransitions (x y : M) :
      let e := (hTriv x).choose
      let e' := (hTriv y).choose
      let := (hTriv x).choose_spec.2.1
      let := (hTriv y).choose_spec.2.1
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, NormalModel E F →L[ℝ] NormalModel E F) ∞
        (fun b ↦ (e.coordChangeL ℝ e' b : NormalModel E F →L[ℝ] NormalModel E F))
        (e.baseSet ∩ e'.baseSet) := by
    let e := (hTriv x).choose
    let e' := (hTriv y).choose
    have he := (hTriv x).choose_spec
    have he' := (hTriv y).choose_spec
    let := he.2.1
    let := he'.2.1
    let h := hmodel x
    let h' := hmodel y
    dsimp only
    intro b hb
    have heval (v : NormalModel E F) :
        ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, NormalModel E F) ∞
          (fun q ↦ e.coordChangeL ℝ e' q v) (e.baseSet ∩ e'.baseSet) b := by
      have hb₁ : b ∈ h.domChart.source := he.1 ▸ hb.1
      have hb₂ : b ∈ h'.domChart.source := he'.1 ▸ hb.2
      let lift (q : M) : TotalSpace F ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F))) :=
        ⟨q, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) h.codChart.symm
          (h.codChart (f q)) (h.equiv (0, v))⟩
      have hlift : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ lift b :=
        ((hBackward x).contMDiffAt
          ((h.domChart.open_source.prod isOpen_univ).mem_nhds ⟨hb₁, mem_univ v⟩)).comp b
            (contMDiffAt_id.prodMk contMDiffAt_const)
      have hforward := ((hForward y).contMDiffAt
        ((h'.domChart.open_source.preimage (FiberBundle.continuous_proj F
          ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F))))).mem_nhds hb₂)).comp b hlift
      apply hforward.snd.contMDiffWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with q hq
        rw [e.coordChangeL_apply' e' hq v, he.2.2.2 (q, v) (he.1 ▸ hq.1)]
        exact congrArg Prod.snd (he'.2.2.1 (lift q) (he'.1 ▸ hq.2))
      · rw [e.coordChangeL_apply' e' hb v, he.2.2.2 (b, v) hb₁]
        exact congrArg Prod.snd (he'.2.2.1 (lift b) hb₂)
    rw [contMDiffWithinAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
    apply contDiffWithinAt_clm_apply.mpr
    intro v
    have hv := heval v
    rw [contMDiffWithinAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at hv
    exact hv
  -- Assemble one atlas and prove the original quotient smooth in that exact selected atlas.
  let V := NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f
  let G := NormalModel E F
  let e (x : M) := (hTriv x).choose
  have he (x : M) := (hTriv x).choose_spec
  let B : FiberBundle G V :=
    { totalSpaceMk_isInducing' := hInducing
      trivializationAtlas' := Set.range e
      trivializationAt' := e
      mem_baseSet_trivializationAt' := fun x ↦ (he x).1.symm ▸
        (hmodel x).mem_domChart_source
      trivialization_mem_atlas' := fun x ↦ ⟨x, rfl⟩ }
  let := B
  have hlin (t : Trivialization G (Bundle.TotalSpace.proj : TotalSpace G V → M))
      [ht : MemTrivializationAtlas t] : t.IsLinear ℝ := by
    obtain ⟨x, rfl⟩ := ht.out
    exact (he x).2.1
  let := hlin
  have htrans (t t' : Trivialization G (Bundle.TotalSpace.proj : TotalSpace G V → M))
      [ht : MemTrivializationAtlas t] [ht' : MemTrivializationAtlas t'] :
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, G →L[ℝ] G) ∞
        (fun b ↦ (t.coordChangeL ℝ t' b : G →L[ℝ] G)) (t.baseSet ∩ t'.baseSet) := by
    obtain ⟨x, rfl⟩ := ht.out
    obtain ⟨y, rfl⟩ := ht'.out
    exact hTransitions x y
  let W : VectorBundle ℝ G V :=
    { trivialization_linear' := hlin
      continuousOn_coordChange' := fun t t' _ _ ↦ (htrans t t').continuousOn }
  let := W
  refine ⟨B, W, ⟨htrans⟩, ?_⟩
  intro z
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  constructor
  · exact Bundle.contMDiffAt_proj ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F)))
  · let h := hmodel z.proj
    have hz : z.proj ∈ h.domChart.source := h.mem_domChart_source
    have hforward := ((hForward z.proj).contMDiffAt
      ((h.domChart.open_source.preimage (FiberBundle.continuous_proj F
        ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F))))).mem_nhds hz)).snd
    apply hforward.congr_of_eventuallyEq
    filter_upwards [(h.domChart.open_source.preimage (FiberBundle.continuous_proj F
      ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F))))).mem_nhds hz] with w hw
    exact congrArg Prod.snd ((he z.proj).2.2.1 w hw)

/-- The chosen native atlas comes from the normal-bundle existence theorem. -/
@[reducible]
def normalBundleFiberBundle
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hf : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) :
    FiberBundle (NormalModel E F) (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f) :=
  (exists_normalBundle_atlas f hf).choose

/-- Linear triviality uses the same selected normal atlas. -/
instance normalBundleVectorBundle
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hf : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) :
    letI := normalBundleFiberBundle f hf
    VectorBundle ℝ (NormalModel E F) (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f) :=
  (exists_normalBundle_atlas f hf).choose_spec.choose

/-- Smooth transition functions use that atlas and its selected linearity certificate. -/
instance normalBundleContMDiffVectorBundle
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hf : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) :
    letI := normalBundleFiberBundle f hf
    letI := normalBundleVectorBundle f hf
    ContMDiffVectorBundle ∞ (NormalModel E F)
      (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f) 𝓘(ℝ, E) :=
  (exists_normalBundle_atlas f hf).choose_spec.choose_spec.1

/-- The actual smooth quotient map, packaged using the same selected normal atlas. -/
def smoothNormalQuotientMap
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hf : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) :
    letI := normalBundleFiberBundle f hf
    ContMDiffMap (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (𝓘(ℝ, E).prod 𝓘(ℝ, NormalModel E F))
      (TotalSpace F ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F))))
      (TotalSpace (NormalModel E F) (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f)) ∞ :=
  ⟨normalQuotientMap 𝓘(ℝ, E) 𝓘(ℝ, F) (NormalModel E F) f,
    (exists_normalBundle_atlas f hf).choose_spec.choose_spec.2⟩

open Function in
/-- A quotient normal bundle has a smooth linear right inverse over a Hausdorff
paracompact base. -/
theorem exists_smooth_normal_rightInverse [T2Space M] [ParacompactSpace M]
    (f : ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞)
    (hf : Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) :
    letI := normalBundleFiberBundle f hf
    letI := normalBundleVectorBundle f hf
    letI := normalBundleContMDiffVectorBundle f hf
    ∃ s : ∀ x, NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f x →L[ℝ] TangentSpace 𝓘(ℝ, F) (f x),
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, NormalModel E F))
          (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
          (fun z : TotalSpace (NormalModel E F) (NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f) ↦
            (⟨z.proj, s z.proj z.snd⟩ :
              TotalSpace F ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F))))) ∧
        ∀ x, Function.RightInverse (s x)
          (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).toLinearMap).mkQ := by
  classical
  -- Keep the selected normal atlas and the native pulled-back tangent bundle throughout.
  let := normalBundleFiberBundle f hf
  let := normalBundleVectorBundle f hf
  let := normalBundleContMDiffVectorBundle f hf
  let V := NormalBundle 𝓘(ℝ, E) 𝓘(ℝ, F) f
  let W := ((f : M → N) *ᵖ (TangentSpace 𝓘(ℝ, F)))
  -- Expose the native fiber algebra for the Hom-bundle APIs without changing its topology.
  let pullbackGroup : (y : M) → AddCommGroup (W y) := fun y ↦ by
    change AddCommGroup (TangentSpace 𝓘(ℝ, F) (f y))
    infer_instance
  let := pullbackGroup
  let pullbackModule : (y : M) → Module ℝ (W y) := fun y ↦ by
    change Module ℝ (TangentSpace 𝓘(ℝ, F) (f y))
    infer_instance
  let := pullbackModule
  let pullbackAdd : (y : M) → IsTopologicalAddGroup (W y) := fun y ↦ by
    change IsTopologicalAddGroup (TangentSpace 𝓘(ℝ, F) (f y))
    infer_instance
  let pullbackSmul : (y : M) → ContinuousSMul ℝ (W y) := fun y ↦ by
    change ContinuousSMul ℝ (TangentSpace 𝓘(ℝ, F) (f y))
    infer_instance
  let pullbackVectorBundle : VectorBundle ℝ F W := VectorBundle.pullback ℝ f
  let := pullbackVectorBundle
  let pullbackSmooth : ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E) :=
    ContMDiffVectorBundle.pullback F (TangentSpace 𝓘(ℝ, F)) 𝓘(ℝ, E) f
  let G := NormalModel E F
  let Q (y : M) : W y →L[ℝ] V y :=
    (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y).toLinearMap).mkQL
  -- In fixed local frames, a surjective quotient is a smooth family of matrices.
  have hQ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ∞
      (fun z : TotalSpace F W ↦ (⟨z.proj, Q z.proj z.snd⟩ : TotalSpace G V)) :=
    (smoothNormalQuotientMap f hf).contMDiff
  have hqsurj (x : M) : Surjective (Q x) :=
    (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).toLinearMap).mkQ_surjective
  exact @exists_contMDiff_bundle_rightInverse E F G M
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance W V
    pullbackGroup pullbackModule inferInstance pullbackAdd pullbackSmul
    inferInstance inferInstance pullbackVectorBundle pullbackSmooth
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance Q hQ hqsurj


end SmoothAtlas

end AtiyahSinger

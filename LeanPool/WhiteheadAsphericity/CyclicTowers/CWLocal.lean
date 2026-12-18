/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Collar

/-!
# Local topology for cyclic towers

The quotient of the characteristic disks gives local path connectedness. Attaching
one layer preserves existence of open neighborhoods with nullhomotopic inclusion:
use the collar over the preceding layer, and ordinary open disks elsewhere.
Thus the realization theorem needs no extra local hypotheses on the CW stages.
-/

@[expose] public section

open Set Metric Topology OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
noncomputable section
namespace CyclicTowers.Topology
universe u

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every point has an open neighborhood whose inclusion into the ambient space is nullhomotopic. -/
def NullNeighborhoods (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (incl U).Nullhomotopic

theorem NullNeighborhoods.good [LocallyPathConnectedSpace X] (h : NullNeighborhoods X) :
    GoodNeighborhoods X := by
  intro x
  obtain ⟨U,hu,hx,hn⟩ := h x
  obtain ⟨V,⟨hv,hxv,hpc⟩,hvu⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp (hu.mem_nhds hx)
  refine ⟨V,hv,hxv,hpc,?_⟩
  intro y p q hp hq
  let γ := p.trans q.symm
  have hr : range γ ⊆ U := by
    change range (p.trans q.symm) ⊆ U
    rw [Path.trans_range,Path.symm_range]
    exact (union_subset hp hq).trans hvu
  let r : Path (⟨x,hx⟩ : U) ⟨x,hx⟩ :=
    ⟨⟨fun t => ⟨γ t, hr (mem_range_self t)⟩, γ.continuous.subtype_mk _⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩
  have he := fundamentalGroup_mapOfEq_eq_one hn rfl
    (FundamentalGroup.fromPath (.mk r))
  rw [FundamentalGroup.mapOfEq_apply] at he
  open Path.Homotopic.Quotient in
    have hh : (mk p).trans (mk q).symm = Path.Homotopic.Quotient.refl x :=
      congrArg FundamentalGroup.toPath he
    apply Path.Homotopic.Quotient.exact
    have hh' := congrArg (fun z => z.trans (mk q)) hh
    simpa only [trans_assoc,symm_trans,trans_refl,refl_trans] using hh'

private theorem openNull {f : C(Y, X)} (hf : IsOpenEmbedding f) (hn : f.Nullhomotopic) :
    IsOpen (range f) ∧ (incl (range f)).Nullhomotopic := by
  let e := hf.toIsEmbedding.toHomeomorph
  have h : f.comp (⟨e.symm,e.symm.continuous⟩ : C(range f,Y)) = incl (range f) := by
    ext z
    exact congrArg Subtype.val (e.apply_symm_apply z)
  exact ⟨hf.isOpen_range,h ▸ hn.comp_left (⟨e.symm,e.symm.continuous⟩ : C(range f,Y))⟩

theorem NullNeighborhoods.attachment {J : Type*} {n : ℕ} (a : Attachment X J n)
    (h : NullNeighborhoods a.lower) : NullNeighborhoods X := by
  intro x
  have hx : x ∈ a.outer ∪ a.inner := by rw [a.outer_union_inner]; trivial
  rcases hx with hx | hx
  · let z : a.outer := ⟨x,hx⟩
    obtain ⟨U,hu,hzu,hn⟩ := h (a.retractMap z)
    let V := a.retractMap ⁻¹' U
    have hv : IsOpen V := hu.preimage a.retractMap.continuous
    let r : C(V,U) :=
      ⟨fun v => ⟨a.retractMap v.val, v.property⟩,
        (a.retractMap.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hh : (incl V).Homotopic (a.sectionMap.comp ((incl U).comp r)) :=
      (show (ContinuousMap.id a.outer).Homotopic (a.sectionMap.comp a.retractMap)
        from ⟨a.collarHomotopy⟩).comp (.refl (incl V))
    obtain ⟨b,hb⟩ := (hn.comp_left r).comp_right a.sectionMap
    have hn' : (incl V).Nullhomotopic := ⟨b,hh.trans hb⟩
    let f := (incl a.outer).comp (incl V)
    have hf : IsOpenEmbedding f :=
      a.outer_open.isOpenEmbedding_subtypeVal.comp hv.isOpenEmbedding_subtypeVal
    obtain ⟨ho,hh'⟩ := openNull hf (hn'.comp_right (incl a.outer))
    exact ⟨range f,ho,⟨⟨z,hzu⟩,rfl⟩,hh'⟩
  · obtain ⟨⟨j,w⟩,hw⟩ := a.innerHomeomorph.surjective (⟨x,hx⟩ : a.inner)
    let g : OpenDisk n → X := Subtype.val ∘ a.innerHomeomorph ∘ @Sigma.mk J (fun _ => OpenDisk n) j
    have hg : IsOpenEmbedding g :=
      a.inner_open.isOpenEmbedding_subtypeVal.comp
        (a.innerHomeomorph.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk)
    let f : C(OpenDisk n,X) := ⟨g,hg.continuous⟩
    have hf : IsOpenEmbedding f := hg
    let : ContractibleSpace (ball (0 : Fin n → ℝ) 1) := contractibleSpace_ball (by norm_num)
    let := (openDiskBallHomeomorph n).contractibleSpace
    obtain ⟨ho,hh⟩ := openNull hf ((id_nullhomotopic (OpenDisk n)).comp_right f)
    exact ⟨range f,ho,⟨w,congrArg Subtype.val hw⟩,hh⟩

theorem Stage.localPathConnected (A : Stage) : LocallyPathConnectedSpace A.carrier := by
  let := A.internal
  let (n : ℕ) : LocallyPathConnectedSpace (Disk n) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).locallyPathConnectedSpace _
  exact (characteristicSum_quotient (X := A.carrier)).locallyPathConnectedSpace

theorem Stage.nullNeighborhoods_aux (m : ℕ) (A : Stage)
    (hd : ∀ k : ℕ, m < k → IsEmpty (RelCWComplex.cell A.carrier k)) :
    NullNeighborhoods A.carrier := by
  induction m generalizing A with
  | zero =>
    let := A.internal
    apply NullNeighborhoods.attachment (actualAttachment 0 hd)
    intro x
    have he : x.val ∈ (CWComplex.skeletonLT (univ : Set A.carrier) 0 : Set A.carrier) := x.property
    rw [CWComplex.skeletonLT_zero_eq_empty] at he
    exact False.elim he
  | succ m ih =>
    let := A.internal
    apply NullNeighborhoods.attachment (actualAttachment (m+1) hd)
    let S := CWComplex.skeletonLT (univ : Set A.carrier) (↑(m+1 : ℕ))
    let B := subspaceStage (E := A.carrier) A.dim S
    apply ih B
    intro k hk
    constructor
    intro i
    have hi : i.val ∈ (CWComplex.skeletonLT (univ : Set A.carrier) (↑(m+1 : ℕ))).I k := i.property
    have hi' := (Set.ext_iff.mp (RelCWComplex.skeletonLT_I (univ : Set A.carrier) (↑(m+1 : ℕ))
      k) i.val).mp hi
    have hlt : (k : ℕ∞) < ↑(m+1 : ℕ) := hi'
    exact (not_lt.mpr (show (↑(m+1 : ℕ) : ℕ∞) ≤ k by exact_mod_cast Nat.succ_le_of_lt hk)) hlt

theorem Stage.nullNeighborhoods (A : Stage) : NullNeighborhoods A.carrier :=
  Stage.nullNeighborhoods_aux 2 A A.dim

theorem Stage.goodNeighborhoods (A : Stage) : GoodNeighborhoods A.carrier := by
  let := A.localPathConnected
  exact A.nullNeighborhoods.good

theorem topologicalCovers (A : Stage) [ConnectedSpace A.carrier] : TopologicalCovers A := by
  let := A.localPathConnected
  exact topologicalCovers_of_good A A.goodNeighborhoods

theorem realizesCyclicCovers (A : Stage) [ConnectedSpace A.carrier] : RealizesCyclicCovers A :=
  realizesCyclicCovers_of_topological (topologicalCovers A)

end CyclicTowers.Topology

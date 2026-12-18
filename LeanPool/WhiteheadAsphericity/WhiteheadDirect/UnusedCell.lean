/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.EdgeMap
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Unused

/-!
# Removing an unused open one-cell

In dimension at most two, only the attaching maps of the two-cells
need to be checked. All retained closed cells then miss the deleted
open edge. The original characteristic path supplies the free arc,
even if its endpoints coincide.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology CyclicTowers.CWStage
open scoped unitInterval
noncomputable section

namespace WhiteheadDirect.EdgeMap

open RelCWComplex Rose

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- The cell indices other than the distinguished one-cell. -/
def remaining (e : edge X) (n : ℕ) : Set (cell (univ : Set X) n) :=
  {i | (⟨n,i⟩ : Σ n, cell (univ : Set X) n) ≠ ⟨1,e⟩}

variable (hd : DimLETwo (univ : Set X)) (e : edge X)
  (h : ∀ j : cell (univ : Set X) 2, Disjoint (cellFrontier 2 j) (openCell 1 e))

include hd h in
theorem remaining_closed (n : ℕ) (i : remaining e n) :
    closedCell n i.val ⊆ (openCell 1 e)ᶜ := by
  rintro _ ⟨z,hz,rfl⟩
  rcases (mem_closedBall.mp hz).lt_or_eq with hi|hb
  · exact (disjoint_openCell_of_ne i.property).notMem_of_mem_left ⟨z,hi,rfl⟩
  have hf : RelCWComplex.map n i.val z ∈ cellFrontier n i.val := ⟨z,hb,rfl⟩
  by_cases hn : n ≤ 1
  · exact (disjoint_skeletonLT_openCell (j := e) (by exact_mod_cast hn :
      (n : ℕ∞) ≤ ↑(1 : ℕ))).notMem_of_mem_left (cellFrontier_subset_skeletonLT n i.val hf)
  by_cases hn' : 2 < n
  · exact (hd n hn').elim i.val
  have eq : n = 2 := by omega
  subst n
  exact (h i.val).notMem_of_mem_left hf

omit [T2Space X] in
theorem remaining_union :
    (⋃ n, ⋃ i : remaining e n, openCell n i.val) = (openCell 1 e)ᶜ := by
  apply Subset.antisymm
  · exact iUnion_subset fun _ => iUnion_subset fun i => fun _ hx =>
      (disjoint_openCell_of_ne i.property).notMem_of_mem_left hx
  · intro x hx
    have hu : x ∈ ⋃ n, ⋃ i : cell (univ : Set X) n, openCell n i := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      exact mem_univ _
    obtain ⟨n,hx'⟩ := mem_iUnion.mp hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
    have keep : i ∈ remaining e n := by
      intro eq
      cases eq
      exact hx hi
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨i,keep⟩,hi⟩⟩

/-- All the cells except the unused edge, with the original attaching maps. -/
def deleteEdge : CWComplex.Subcomplex (univ : Set X) :=
  CWComplex.Subcomplex.mk' univ (openCell 1 e)ᶜ (remaining e)
    (remaining_closed hd e h) (remaining_union e)

@[simp] theorem deleteEdge_carrier :
    (deleteEdge hd e h : Set X) = (openCell 1 e)ᶜ := rfl

private def param (t : I) : Disk 1 := TwoSphere.pack (fun _ : Fin 1 => t)

private theorem time_param (t : I) : Charts.time (param t) = t :=
  congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => t)) 0

private theorem param_interior {t : I} (ht : ¬ (t = 0 ∨ t = 1)) :
    (param t).val ∈ ball 0 1 := by
  rw [mem_ball]
  apply lt_of_le_of_ne (mem_closedBall.mp (param t).property)
  intro eq
  have he := Charts.time_boundary (param t) eq
  rw [time_param] at he
  exact ht he

theorem path_notMem_openCell_iff (t : I) :
    (path e t).val ∉ openCell 1 e ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hn
    by_contra ht
    exact hn ⟨(param t).val,param_interior ht,rfl⟩
  · intro ht
    have hb : (param t).val ∈ sphere 0 1 := TwoSphere.pack_rim ⟨0,ht⟩
    exact (disjoint_skeletonLT_openCell (j := e) le_rfl).notMem_of_mem_left
      (cellFrontier_subset_skeletonLT 1 e ⟨(param t).val,hb,rfl⟩)

theorem path_range : Set.range ((incl (graph X)).comp (path e)) = closedCell 1 e := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨(param t).val,(param t).property,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    let z : Disk 1 := ⟨v,hv⟩
    refine ⟨Charts.time z,?_⟩
    have he : param (Charts.time z) = z := Charts.time_injective (time_param _)
    exact congrArg (fun u : Disk 1 => RelCWComplex.map 1 e u.val) he

theorem path_injective_or_endpoints (s t : I) (he : (path e s).val = (path e t).val) :
    s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  by_cases hs : s = 0 ∨ s = 1
  · refine .inr ⟨hs,(path_notMem_openCell_iff e t).mp ?_⟩
    rw [← he]
    exact (path_notMem_openCell_iff e s).mpr hs
  have ht : ¬ (t = 0 ∨ t = 1) := by
    rw [← path_notMem_openCell_iff e t,← he,path_notMem_openCell_iff e s]
    exact hs
  have eq : param s = param t := by
    refine Subtype.ext ((RelCWComplex.map 1 e).injOn ?_ ?_ he)
    · rw [source_eq]
      exact param_interior hs
    · rw [source_eq]
      exact param_interior ht
  exact .inl ((time_param s).symm.trans ((congrArg Charts.time eq).trans (time_param t)))

theorem freeArc_deleteEdge :
    FreeArc (deleteEdge hd e h) ((incl (graph X)).comp (path e)) where
  attach := path_notMem_openCell_iff e
  cover x := by
    rw [deleteEdge_carrier]
    by_cases hx : x ∈ openCell 1 e
    · right
      change x ∈ Set.range ((incl (graph X)).comp (path e))
      rw [path_range]
      exact openCell_subset_closedCell 1 e hx
    · exact .inl hx
  inj := path_injective_or_endpoints e

include hd h in
theorem freeArc_of_unused :
    ∃ C : CWComplex.Subcomplex (univ : Set X), (C : Set X) = (openCell 1 e)ᶜ ∧
      FreeArc C ((incl (graph X)).comp (path e)) :=
  ⟨deleteEdge hd e h,rfl,freeArc_deleteEdge hd e h⟩

end WhiteheadDirect.EdgeMap

/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WeakGraph
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphIndexSpace

/-!
# The one-skeleton is a graph in the weak topology

The closed-set test uses the CW axiom and compactness of the individual
closed intervals. The skeleton and ambient complex need not be compact.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.EdgeMap
universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

theorem graph_closed (A : Set (graph X)) (h : ∀ e, IsClosed (path e ⁻¹' A)) : IsClosed A := by
  let B : Set X := Subtype.val '' A
  have hc : IsClosed B := by
    refine CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (subset_univ B) ?_
    intro n hn e
    by_cases h1 : n = 1
    · subst n
      right
      rw [← path_range, ← image_preimage_eq_inter_range]
      have eq : ((CyclicTowers.Topology.incl (graph X)).comp (path e)) ⁻¹' B = path e ⁻¹' A := by
        ext t
        change (path e t).val ∈ B ↔ path e t ∈ A
        exact ⟨fun ⟨y, hy, he⟩ => Set.mem_of_eq_of_mem (show path e t = y from (Subtype.ext
          he).symm) hy,
          fun ht => ⟨_, ht, rfl⟩⟩
      rw [eq]
      exact ((h e).isCompact.image (ContinuousMap.continuous _)).isClosed
    · left
      have ht : (2 : ℕ∞) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      exact Disjoint.mono_left (image_subset_iff.mpr fun y _ => y.property)
        (RelCWComplex.disjoint_skeletonLT_openCell (j := e) ht)
  simpa only [B, preimage_image_eq _ Subtype.val_injective] using hc.preimage
    (continuous_subtype_val (p := fun x => x ∈ graph X))

theorem point_injective : Function.Injective (point (X := X)) := by
  intro v w he
  have mem (i : vertex X) : (point i).val ∈ RelCWComplex.openCell (C := (univ : Set X)) 0 i :=
    RelCWComplex.map_zero_mem_openCell (C := (univ : Set X)) 0 i
  have eq := RelCWComplex.eq_of_not_disjoint_openCell
    (C := (univ : Set X)) (Set.not_disjoint_iff.mpr
      ⟨(point v).val, mem v, Set.mem_of_eq_of_mem (congrArg Subtype.val he) (mem w)⟩)
  exact eq_of_heq (Sigma.mk.inj eq).2

/-- Give a CW one-skeleton its graph structure from the characteristic edge paths. -/
def weakGraph (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] :
    WeakGraph (left (X := X)) (right (X := X)) (graph X) where
  pt := point
  arc := path
  zero := path_zero
  one := path_one
  pinj := point_injective
  away := path_meets_point
  disj e f s t hs ht := path_meets_path e f s t (not_or.mpr ⟨hs, ht⟩)
  cover := cover
  closed := graph_closed

end WhiteheadDirect.EdgeMap

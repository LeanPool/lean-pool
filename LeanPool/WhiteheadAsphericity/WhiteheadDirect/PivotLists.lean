/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotExpand
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotAmbient
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Pivot

/-!
# The two projections of an expanded attaching list

Forgetting the connecting edges gives back the original positions.
Forgetting instead the edges labelled by the pivot gives exactly the
new blocks. Their list is nonempty because its signed word belongs to
the new ambient presentation and therefore cannot be the identity.
-/

@[expose] public section

noncomputable section
namespace WhiteheadDirect.Model
universe u

variable (m : Model.{u}) (i : Fin m.dirs) (H : Finset (Fin m.dirs))

/-- Keep the original positions when collapsing the connecting edges. -/
def oldKeep : m.expandPos H → Bool
  | .inl _ => true
  | .inr _ => false

/-- Keep the expanded positions that survive collapse of the original pivot edges. -/
def newKeep : m.expandPos H → Bool
  | .inl p => decide (m.X.letter (m.W.start p) ≠ m.X.letter i)
  | .inr _ => true

/-- Include a position of the pivoted word into the expanded word. -/
def includePos : m.pivotPos i H → m.expandPos H := Sum.map Subtype.val id

theorem includePos_injective : Function.Injective (m.includePos i H) :=
  Subtype.val_injective.sumMap Function.injective_id

theorem includePos_kept (p : m.pivotPos i H) :
    m.newKeep i H (m.includePos i H p) = true := by
  rcases p with p|p
  · exact decide_eq_true p.property
  · rfl

theorem filter_old (l : List (Fin m.positions)) :
    (l.flatMap (m.expandBlock H)).filter (m.oldKeep H) = l.map Sum.inl := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.map_cons, expandBlock]
    split <;> rfl

theorem filter_new (l : List (Fin m.positions)) :
    (l.flatMap (m.expandBlock H)).filter (m.newKeep i H) =
      (l.flatMap (m.pivotBlock i H)).map (m.includePos i H) := by
  rw [List.filter_flatMap, List.map_flatMap]
  apply congrArg (fun f => l.flatMap f)
  funext p
  unfold expandBlock pivotBlock
  split_ifs <;> simp_all [newKeep, includePos]

namespace Polygon
variable {m : Model.{u}} (P : Polygon m) (i : Fin m.dirs)
    (H : Finset (Fin m.dirs)) (ess : m.Essential)

theorem old_list (j : Fin m.faces) :
    ((P.expand H ess).w j).filter (m.oldKeep H) = (P.tgt.positions j).map Sum.inl :=
  m.filter_old H _

theorem new_list (j : Fin m.faces) :
    ((P.expand H ess).w j).filter (m.newKeep i H) =
      ((P.tgt.positions j).flatMap (m.pivotBlock i H)).map (m.includePos i H) :=
  m.filter_new i H _

theorem pivot_nodup (j : Fin m.faces) :
    ((P.tgt.positions j).flatMap (m.pivotBlock i H)).Nodup := by
  apply List.Nodup.of_map (m.includePos i H)
  rw [← m.filter_new]
  exact (m.expand_unique H _ (P.tgt.unique j)).filter _

theorem pivot_mem (j : Fin m.faces) (p : m.pivotPos i H) :
    p ∈ (P.tgt.positions j).flatMap (m.pivotBlock i H) ↔
      m.expandOwner H (m.includePos i H p) = j := by
  rw [← List.mem_map_of_injective (m.includePos_injective i H), ← m.filter_new,
    List.mem_filter, m.includePos_kept, and_iff_left rfl]
  exact P.expand_mem H j _

theorem pivot_nonempty (hi : i ∈ H) (ho : m.X.opp i ∉ H) (j : Fin m.faces) :
    (P.tgt.positions j).flatMap (m.pivotBlock i H) ≠ [] := by
  intro he
  apply (P.pivotAmbient i H hi ho).relator_ne_one j
  simp [he]

/-- The cyclic successor on the occurrence lists after removing the old pivot letters. -/
def pivotCycle (hi : i ∈ H) (ho : m.X.opp i ∉ H) :
    WordCycle (fun j => (P.tgt.positions j).flatMap (m.pivotBlock i H))
      (fun p => m.expandOwner H (m.includePos i H p)) :=
  WordCycle.build _ _ (P.pivot_mem i H) (P.pivot_nodup i H) (P.pivot_nonempty i H hi ho)

end Polygon
end WhiteheadDirect.Model

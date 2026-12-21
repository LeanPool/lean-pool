/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Moves
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotLeftSquare
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotRightSquare
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotNumber
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotAmbient
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Split

/-!
# The Whitehead move on a marked polygonal map

Both projections are constructed on a single expanded map. The old
source is recovered by contracting the joining edges. For the new
source we collapse each component over the pivot edge to one vertex.
The new numbering uses the surviving occurrences and one additional
position per crossing turn.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

variable {m : Model.{u}} (P : Polygon m)

include P in
theorem pivot (ess : m.Essential) (i : Fin m.dirs) (H : Finset (Fin m.dirs))
    (hi : i ∈ H) (ho : m.X.opp i ∉ H) :
    ∃ n : Model.{u}, Marked n ∧ Nonempty (PivotCounts m n i H) ∧
      (m.NoZ → n.NoZ ∧ n.Essential) := by
  obtain ⟨v⟩ := m.has_vertex
  have : Nonempty (Fin m.vertices) := ⟨v⟩
  have : Nonempty (m.pivotV i H) := ⟨m.pivotPoint i H (v, true)⟩
  obtain ⟨S⟩ := Plan.space.{u} (P.expand H ess)
  obtain ⟨T⟩ := Plan.space.{u} (P.expandTarget H ess)
  obtain ⟨N⟩ := Plan.space.{u} (P.finalPlan i H ess hi ho)
  obtain ⟨g⟩ := P.expandedMap H ess S T
  obtain ⟨p, r, hp, left⟩ := P.leftSquare H ess S T g
    (Scale.build (P.old_list H ess) P.nonempty_word)
  obtain ⟨q, s, hq, paths, hs, right⟩ := P.rightSquare i H ess hi ho S N T g
    (Scale.build (P.new_list i H ess) (P.pivot_nonempty i H hi ho))
  let : CWComplex.Finite (univ : Set S.A.stage.carrier) := finite_internal _ S.A.finite
  let : CWComplex.Finite (univ : Set T.A.stage.carrier) := finite_internal _ T.A.finite
  obtain ⟨a, rfl⟩ := hp.equiv
  obtain ⟨b, rfl⟩ := hs.equiv
  let hc : ConnectedSpace S.A.stage.carrier := connected_of_equiv a m.sc
  have sc := hq.connectedSpace q.continuous
  obtain ⟨C⟩ := (P.finalPlan i H ess hi ho).index
  refine ⟨C.model N sc (.inr v), C.marked N sc (.inr v) (P.pivotAmbient i H hi ho),
    ⟨P.pivotCounts i H ess hi ho C N sc (.inr v)⟩, ?_⟩
  rintro ⟨x, hx⟩
  have none := equiv_no_cyclic a.symm x hx
  have essential : ¬ g.map.Nullhomotopic := essential_of_projection a r (by rw [left]) ess
  exact ⟨⟨_, quotient_no_cyclic (A := S.A.stage) (B := N.A.stage) q S.A.finite hc hq paths _ none⟩,
    essential_of_square (g := N.f) q b (by rw [right]) essential⟩

end WhiteheadDirect.Model.Polygon

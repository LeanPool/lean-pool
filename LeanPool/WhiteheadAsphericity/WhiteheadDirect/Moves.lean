/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Model

/-!
# Passing to a simpler counterexample

A parallel edge projects by a homotopy equivalence. In a collapse we
instead collapse components above a contractible subcomplex.
-/
@[expose] public section

open Topology CyclicTowers.Topology
namespace WhiteheadDirect
universe u

namespace Model

/-- Projection after an elementary homotopy equivalence of the source.
The target can also be restricted, so no inverse is requested there. -/
def Projects (m n : Model.{u}) : Prop :=
  ∃ (e : ContinuousMap.HomotopyEquiv n.src.carrier m.src.carrier)
    (r : C(n.tgt.carrier,m.tgt.carrier)), (m.f.comp e.toFun).Homotopic (r.comp n.f)

theorem Projects.pass {m n : Model.{u}} (h : Projects m n)
    (z : m.NoZ) (ess : m.Essential) : n.NoZ ∧ n.Essential := by
  obtain ⟨e,r,comm⟩ := h
  obtain ⟨x,hx⟩ := z
  exact ⟨⟨_,equiv_no_cyclic e.symm x hx⟩,essential_of_projection e r comm ess⟩

end Model
end WhiteheadDirect

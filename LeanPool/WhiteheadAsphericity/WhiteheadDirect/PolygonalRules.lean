/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortNumber
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ProperSupport
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PivotMove

/-!
# Three consequences of minimality

Collapsing a balanced subcomplex, moving a vertex of the Whitehead graph
and splitting a letter all give competitors for the same profile.
In particular a loop is ruled out by the singleton partition.
-/
@[expose] public section

open Finset Topology CyclicTowers.Topology CyclicTowers.Counting
namespace WhiteheadDirect.Model
universe u

/-- Marked essential models without an integral character. -/
def counterexamples : Set Model.{u} :=
  {m | m.Marked ∧ m.NoZ ∧ m.Essential}

/-- Complexity profiles of counterexamples of no greater height. -/
def competition (m : Model.{u}) : Set Profile :=
  complexity '' {n ∈ counterexamples.{u} | n.height ≤ m.height}

namespace Polygon

variable {m : Model.{u}} (P : Polygon m)

variable (z : m.NoZ) (ess : m.Essential)
  (small : Minimal m.height m.competition m.complexity)

include P z ess small

/-- A nonempty family of faces cannot be supported on equally many letters. -/
theorem noBalanced (coef : Coefficients) : m.X.NoBalanced := by
  apply no_balanced m.X m.W m.pos m.bound small
  intro F L ne hs eq
  obtain ⟨r, compat, triv, bij⟩ := P.tgt.presented.balanced coef F L ne hs eq
  have hc := P.tgt.marking.selected_contractible F L (P.tgt.support F L hs) r compat triv bij
  have short := P.tgt.presented.shortened_nonempty coef F L ne hs eq
  have proper := P.properSupport F L hs ess z hc
  obtain ⟨S⟩ := P.shorten F L hs short
  obtain ⟨N, ⟨A⟩⟩ := S.number eq short proper
  obtain ⟨p, q, sur, paths, sq, comm⟩ := N.component.square
  let := Rose.Charts.cw P.tgt.marking
  let := P.tgt.marking.finiteCW
  let D := P.tgt.marking.subcomplex F L (P.tgt.support F L hs)
  have he : N.model.Essential := essential_of_collapse D p q sq comm hc ess
  exact ⟨N.model, ⟨⟨⟨A.polygon⟩, noZ_quotient p sur paths z, he⟩, N.reindex.height⟩,
    N.reindex.complexity⟩

/-- A vertex move cannot reduce the number of occurrences at the first
multiplicity level where it makes a change. -/
theorem noCut : m.X.NoReducingPartition m.height := by
  apply no_partition m.X small
  intro i H hi ho
  obtain ⟨n, mk, ⟨idx⟩, pass⟩ := P.pivot ess i H hi ho
  exact ⟨n, ⟨⟨mk, pass z⟩, idx.height_le⟩, idx.profile_eq⟩

/-- The extra bigons of a split are counted by the mixed darts. -/
theorem noSplit : m.X.NoImprovingSplit m.height := by
  apply no_split m.X small
  intro i H sub early late le
  obtain ⟨n, mk, ⟨idx⟩, sq⟩ := P.split i H sub early late
  have he := idx.height
  have prof := idx.complexity
  rw [mixed_card m.X m.disks.consistent i H, max_eq_left le] at he
  rw [mixed_card m.X m.disks.consistent i H] at prof
  exact ⟨n, ⟨⟨mk, sq.pass z ess⟩, he⟩, prof⟩

omit P z ess small in
theorem turns_of_noCut (cut : m.X.NoReducingPartition m.height) : m.X.Turns := by
  apply m.disks.turns m.back
  intro i p hp eq
  exact cut i {i} (mem_singleton_self _) (by simpa using opposite_ne m.X i)
    1 (mem_Icc.mpr ⟨le_rfl, (m.pos (m.X.owner p)).trans_le (m.bound _)⟩)
    (fun x hx ne => (ne (mem_singleton.mp hx)).elim)
    ⟨i, mem_singleton_self _, p, mem_filter.mpr ⟨hp, m.pos _⟩, eq⟩

end Polygon
end WhiteheadDirect.Model

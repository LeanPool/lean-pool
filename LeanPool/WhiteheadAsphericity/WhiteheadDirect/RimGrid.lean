/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RimGridPieces

/-!
# Subdivision with small closed stars on the rim

Choose one member of the cover around each subdivision vertex.
Uniform continuity of the closed path puts both adjacent closed arcs
inside that member, including at the join between the last and first.
-/

@[expose] public section

open Set Metric Topology
open scoped unitInterval
namespace WhiteheadDirect

theorem rimGrid {J : Type*} (U : J → Set Period.S) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) :
    ∃ (n : ℕ) (g : RimGrid n) (p : Fin n → J),
      ∀ i t, g.arc i t ∈ U (p i) ∩ U (p (g.next i)) := by
  have cover : univ ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr (cov x)
  obtain ⟨ε,hε,small⟩ := lebesgue_number_lemma_of_metric isCompact_univ op cover
  obtain ⟨δ,hδ,uniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous RimGrid.clock.continuous) ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2 : ℝ) (1 / δ))
  have large : 3 ≤ n := by exact_mod_cast ((le_max_left _ _).trans_lt hn)
  have size := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hn)
  let g := RimGrid.uniform large
  choose p hp using fun i => small (g.arc i 0) (mem_univ _)
  have close (i : Fin n) (s t : I) : dist (g.arc i s) (g.arc i t) < ε :=
    uniform (RimGrid.mark_close i s t size)
  refine ⟨n,g,p,fun i t => ⟨hp i (close i t 0),hp (g.next i) ?_⟩⟩
  rw [← g.joins i]
  exact close i t 1

end WhiteheadDirect

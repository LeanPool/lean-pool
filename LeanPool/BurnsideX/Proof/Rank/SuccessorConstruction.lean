/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorNormalization
public import LeanPool.BurnsideX.Proof.Rank.SuccessorGeometry
public import LeanPool.BurnsideX.Proof.Rank.SuccessorPowers
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerBoundaryImmediate

/-! # The successor-rank induction assembled over its immediate ingredients

The induction is assembled now. Its remaining mathematics is exposed in
the three named sibling ingredients, rather than concealed in this step.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Assemble a positive-rank extension from normalization, coherent geometry,
and eventual powers. Relator properties reuse their already proved bounded
rank APIs, and the internal rank-one provenance is retained automatically. -/
theorem exists_rankConstructionHypotheses_succ_extend (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles) :
    ∃ next, (∀ i, i ≤ r → next i = triangles i) ∧
      ∀ i, i ≤ r + 1 → RankConstructionHypotheses m n i next := by
  have hnormal := rank_normalization_succ m n hm hn hbound r hr triangles hprev
  obtain ⟨next, hprefix, hgeometry⟩ :=
    exists_rank_geometry_succ m n hm hn hbound r hr triangles hprev hnormal
  have hprevNext : ∀ i, i ≤ r → RankConstructionHypotheses m n i next := by
    intro i hi
    apply (hprev i hi).congr_upto
    intro j hj
    exact (hprefix j (hj.trans hi)).symm
  have hcorePrev : ∀ i, i ≤ r + 1 - 1 → RankCoreHypotheses m n i next := by
    intro i hi
    exact (hprevNext i (by omega)).toRankCoreHypotheses
  have hcore : RankCoreHypotheses m n (r + 1) next := by
    refine {
      image := hnormal.image
      nested := hnormal.nested
      rel_inv := relators_inv_of_core n (r + 1) (by omega) (by omega) hcorePrev
      rel_rotate := relators_rotate_of_core m n hm hn hbound (r + 1) (by omega) hcorePrev
      rel_disjoint := ?_
      rel_zero := ?_
      rel_power := ?_
      immediate := hnormal.immediate
      boundary_immediate := fun _ =>
        canonicalWords_succ_of_boundary_bounds m n hm hn hbound (r + 1)
          (Nat.succ_le_succ hr) next
          (fun i hi => hprevNext i (by simpa only [Nat.add_sub_cancel] using hi))
      smallCancellation := relators_smallCancellation_of_core m n hm hn hbound (r + 1) hcorePrev
      fixed := hnormal.fixed
      inv := hnormal.inv
      classify := hnormal.classify
      subword_ne_one := hnormal.subword_ne_one
      triangle := hgeometry.triangle
      triangle_zero := ?_
      extend := hgeometry.extend
      prefix_triangle := hgeometry.prefix_triangle }
    · intro i hi
      exact relators_disjoint_of_lt n (by omega) i (r + 1) hi
    · intro hzero
      omega
    · intro _ x hx
      exact relator_exists_primitive_root n (r + 1) (by omega) (by omega) x hx
    · intro hzero
      omega
  have hnext := rankHypotheses_succ_of_core m n hm hn hbound r hr next hprevNext hcore
  refine ⟨next, hprefix, ?_⟩
  intro i hi
  by_cases hold : i ≤ r
  · exact hprevNext i hold
  · have hiNext : i = r + 1 := by omega
    subst i
    exact {
      toRankHypotheses := hnext
      rankOne_sides := fun _ => (hprevNext r le_rfl).rankOne_sides hr }

end BurnsideX.Proof

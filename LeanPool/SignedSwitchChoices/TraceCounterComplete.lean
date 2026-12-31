/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedSwitchChoices.TraceCounterFamily
public import LeanPool.SignedSwitchChoices.TraceCounterExtract
public import LeanPool.SignedSwitchChoices.TraceCounterResidual

/-!
A longest edge-disjoint family of alternating trails covers every
edge of the difference. A partial family missing an edge can be
augmented, which is stronger than its ordinary count bound.
-/

@[expose] public section
namespace TraceCounter
variable {n : Nat} {G H U : Graph n} {P : List (Walk n)} {p : Nat}

private theorem subRed (G H : Graph n) : red G H ⊆ G :=
  fun _ h => (List.mem_filter.mp h).1

private theorem ndDiff (sg : Simple G) (sh : Simple H) : (diff G H).Nodup := by
  refine List.nodup_append.mpr ⟨(simpleRed sg H).1, (simpleRed sh G).1, ?_⟩
  rintro x hx y hy rfl
  simp [red, blue] at hx hy
  exact hx.2 hy.1

private theorem ndResidue (sg : Simple G) (sh : Simple H) (U : Graph n) :
    (red (red G H) U ++ red (blue G H) U).Nodup := by
  have z : (red (diff G H) U).Nodup := List.filter_sublist.nodup (ndDiff sg sh)
  simpa only [diff, red, List.filter_append] using z

theorem augmentFamily (sg : Simple G) (sh : Simple H)
    (f : Family G H P)
    (bal : ∀ v, degree (red (red G H) (P.flatMap Walk.edges)) v =
      degree (red (blue G H) (P.flatMap Walk.edges)) v)
    (miss : ¬ Partition G H P) : ∃ W, Family G H (W :: P) := by
  let U := P.flatMap Walk.edges
  have pos : 0 < (red (red G H) U ++ red (blue G H) U).length := by
    apply Classical.byContradiction
    intro k
    apply miss
    refine ⟨f.1, f.2.1, (List.perm_ext_iff_of_nodup f.2.1 (ndDiff sg sh)).mpr ?_⟩
    intro e
    refine ⟨fun he => f.2.2 he, fun he => ?_⟩
    apply Classical.byContradiction
    intro h
    have m : e ∈ red (red G H) U ++ red (blue G H) U := by
      have y : e ∈ red (diff G H) U := List.mem_filter.mpr ⟨he,decide_eq_true h⟩
      simpa only [diff, red, List.filter_append] using y
    exact k (List.length_pos_of_mem m)
  obtain ⟨W,nd,pa⟩ := extractTrail _ _ (simpleRed (simpleRed sg H) U)
    (simpleRed (simpleRed sh G) U) (ndResidue sg sh U) bal pos
  refine ⟨W, familyOf ?_ ?_⟩
  · intro T ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact ⟨nd, Or.inl (pairMono (subRed _ _) (subRed _ _) pa)⟩
    · exact f.1 T h
  · rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨nd,f.2.1,?_⟩
    rintro x hx y hy rfl
    have h := pairSubset pa hx
    rcases List.mem_append.mp h with k|k <;>
      exact (of_decide_eq_true (List.mem_filter.mp k).2) hy

private theorem completeOfLongest (sg : Simple G) (sh : Simple H)
    (hd : SameDegrees G H) (f : Family G H P)
    (upper : ∀ Q, Family G H Q → Q.length ≤ P.length) : Partition G H P := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨W,h⟩ := augmentFamily sg sh f (residualBalance sg sh hd f.1 f.2.1) miss
  have k := upper _ h
  simp at k
  omega

/-- Existence includes the empty discrepancy. -/
theorem maximumExists (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H) :
    ∃ p, Maximum G H p := by
  obtain ⟨P,f,upper⟩ := longestFamily G H
  exact ⟨P.length, ⟨P, completeOfLongest sg sh hd f upper, rfl⟩,
    fun _ t => upper _ (familyOf t.1 t.2.1)⟩

/-- An optimal partition dominates every disjoint family, strictly
when the family misses any edge. -/
theorem compareFamily (sg : Simple G) (sh : Simple H) (hd : SameDegrees G H)
    (m : Maximum G H p) (u : Family G H P) :
    P.length ≤ p ∧ (P.length = p → (P.flatMap Walk.edges).length = (diff G H).length) := by
  obtain ⟨Q,f,upper⟩ := longestFamily G H
  have lim := m.2 Q (completeOfLongest sg sh hd f upper)
  refine ⟨Nat.le_trans (upper P u) lim, ?_⟩
  intro eq
  have high : ∀ T, Family G H T → T.length ≤ P.length := by
    intro T h
    rw [eq]
    exact Nat.le_trans (upper T h) lim
  exact (completeOfLongest sg sh hd u high).2.2.length_eq

end TraceCounter

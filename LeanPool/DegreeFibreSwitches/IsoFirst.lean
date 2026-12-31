/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoFlipDef
public import LeanPool.DegreeFibreSwitches.BoxHoleCross
public import LeanPool.DegreeFibreSwitches.BoxNoSquare

/-!
# The first switch on one alternating matching of a long even cycle

The two deleted edges cross the parity classes. If the two replacements also
crossed, both would be cycle edges, giving a square within the simple cycle.
-/

@[expose] public section
namespace DegreeBox.Flip

open DegreeBox.HoleProof

variable {n : Nat} {S T : List (Fin n)} {x y d e a : Fin n}
  {X Z U : Graph n} {w : List (Fin n)} {c : Caps n}

/-- Turn the two-shore description of a cycle edge into a cut crossing. -/
private theorem across_of_opp {i : Edge n} (ap : Apart S T)
    (h : Opp S T i.1 i.2) : Cross S i := by
  rcases h with ⟨s, t⟩ | ⟨t, s⟩
  · exact Or.inl ⟨s, fun f => ap _ f t⟩
  · exact Or.inr ⟨fun f => ap _ f t, s⟩

/-- An unordered pair with both ends on the same shore does not cross. -/
private theorem inside (ap : Apart S T)
    (h : (x ∈ S ∧ y ∈ S) ∨ (x ∈ T ∧ y ∈ T)) : ¬ Cross S (edge x y) := by
  have eq : x ∈ S ↔ y ∈ S := by
    rcases h with ⟨u, v⟩ | ⟨u, v⟩
    · exact iff_of_true u v
    · exact iff_of_false (fun f => ap _ f u) (fun f => ap _ f v)
  unfold Cross edge
  split <;> simp only <;> grind

/-- Either both new pairs cross, or one lies on each shore. -/
private theorem internal_pairs (ap : Apart S T) (xy : Opp S T x y) (de : Opp S T d e)
    (no : ¬ (Opp S T y d ∧ Opp S T e x)) :
    ¬ Cross S (edge y d) ∧ ¬ Cross S (edge e x) := by
  unfold Opp at xy de no
  exact ⟨inside ap (by grind), inside ap (by grind)⟩

/-- Every affected label loses one incidence and gains one. -/
private theorem same_after (nd : [x, y, d, e].Nodup)
    (p : X.Perm (edge x y :: edge d e :: U))
    (q : Z.Perm (edge y d :: edge e x :: U)) : Same X Z := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at nd
  have xy : x ≠ y := by grind
  have de : d ≠ e := by grind
  have yd : y ≠ d := by grind
  have ex : e ≠ x := by grind
  intro v
  rw [deg_perm p, deg_perm q, deg_cons_edge _ _ _ _ xy, deg_cons_edge _ _ _ _ de,
      deg_cons_edge _ _ _ _ yd, deg_cons_edge _ _ _ _ ex]
  omega

/-- A legal switch from the first matching must insert two internal pairs.
    The resulting state still has no pair in common with the second matching. -/
theorem forced (hole : Hole c a w) (fit : Fits c Z)
    (step : Switch (evens (walk a w a)) Z) :
    Internal (evens (walk a w a)) Z (odds (walk a w a)) := by
  obtain ⟨simple, long, odd, allowed, support⟩ := hole
  obtain ⟨x, y, d, e, U, nd, p, q⟩ := step
  let W := walk a w a
  let S := evens (a :: w)
  let T := odds (a :: w)
  -- As in BoxHoleMatch.witnesses, split the cycle and its labels by parity.
  have perm := alt_perm W
  have left : evens W ⊆ W := fun _ he => perm.mem_iff.mp (List.mem_append_left _ he)
  have right : odds W ⊆ W := fun _ he => perm.mem_iff.mp (List.mem_append_right _ he)
  have old := separate (perm.nodup_iff.mpr (walk_cycle_nodup simple long))
  have ap : Apart S T := separate ((alt_perm (a :: w)).nodup_iff.mpr simple)
  have cross := cycle_crossing a w odd
  have blue : Across S (odds W) :=
    fun i hi => across_of_opp ap (cross i (right hi))
  have keep : U ⊆ evens W :=
    fun _ hi => p.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
  have rest : Across S U :=
    fun i hi => across_of_opp ap (cross i (left (keep hi)))
  have xy : edge x y ∈ W := left (p.mem_iff.mpr (List.mem_cons_self ..))
  have de : edge d e ∈ W :=
    left (p.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have no : ¬ (Opp S T y d ∧ Opp S T e x) := by
    rintro ⟨l, r⟩
    have pos : ∀ i ∈ Z, 0 < c i :=
      fun i hi => Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hi) (fit.2 i)
    have yd := pos (edge y d) (q.mem_iff.mpr (List.mem_cons_self ..))
    have ex := pos (edge e x) (q.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    -- BoxHoleCross.closes forces both cross pairs onto the cycle itself.
    exact walk_no_square simple long nd xy (closes support l yd) de (closes support r ex)
  obtain ⟨first, second⟩ := internal_pairs ap (edge_opp.mp (cross _ xy))
    (edge_opp.mp (cross _ de)) no
  have fresh : Apart Z (odds W) := by
    intro i hi bi
    rcases List.mem_cons.mp (q.mem_iff.mp hi) with rfl | tail
    · exact first (blue _ bi)
    rcases List.mem_cons.mp tail with rfl | rem
    · exact second (blue _ bi)
    · exact old i (keep rem) bi
  exact ⟨fun i hi => allowed.1 i (left hi), same_after nd p q, old, fresh,
    S, edge y d, edge e x, edge x y, edge d e, U, q, p, first, second, rest, blue⟩

end DegreeBox.Flip

/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoFirst
public import LeanPool.DegreeFibreSwitches.IsoRestore
public import LeanPool.DegreeFibreSwitches.IsoStrip
public import LeanPool.DegreeFibreSwitches.IsoSufficient
public import LeanPool.DegreeFibreSwitches.BoxNoSquare

/-!
# Failure of the shortest-path formula on a cycle without an odd chord

A first legal switch puts one new pair inside each shore. The two
new pairs must occur in the same alternating part. Replacing them
together restores a balanced partition of the same size before the move.
Thus the number of parts cannot increase and the discrepancy cannot fall.
-/

@[expose] public section
namespace DegreeBox.Flip
open Parts
variable {n : Nat} {X Y Z : Graph n} {p m : Nat} {c : Caps n} {a : Fin n}
  {w : List (Fin n)}

private theorem all_copies (ap : Apart X Y) : Residue X Y X Y :=
  residue_of_perm (U := []) (.refl _) (.refl _) ap

/-- An internal reconnection consumes a move without decreasing the cost bound. -/
theorem Internal.no_gain (h : Internal X Z Y) (hp : IsP X Y p)
    (z : Clean Z) (y : Clean Y) (same : Same X Y)
    (tail : Path (Fits c) Z Y m) : full X Y / 2 ≤ m + p := by
  have sy : Same Z Y := fun v => (h.same v).symm.trans (same v)
  obtain ⟨q, hq⟩ := exists_isP z y sy
  have left := all_copies h.old
  have right := all_copies h.next
  have trails := ((top_iff (Q := Trail) right).mp hq).1
  have blocks := restore h trails
  have le := (best_iff.mp ((top_iff (Q := Trail) left).mp hp)).2 q blocks
  have low := Lower.path_lower tail hq
  have old := hp.size left
  have next := hq.size right
  omega

/-- The two alternating states of the bare cycle cannot attain the formula. -/
theorem hole_slow (hole : Hole c a w)
    (hp : IsP (evens (walk a w a)) (odds (walk a w a)) p)
    (path : Path (Fits c) (evens (walk a w a)) (odds (walk a w a)) m) :
    full (evens (walk a w a)) (odds (walk a w a)) / 2 - p < m := by
  rcases path.first with eq | ⟨Z, k, hz, sw, tail, cost⟩
  · have nd := walk_cycle_nodup hole.1 hole.2.1
    have ap := HoleProof.separate ((alt_perm _).nodup_iff.mpr nd)
    have start : ∃ e, e ∈ evens (walk a w a) := by
      cases w with
      | nil => exact ⟨edge a a, by simp [walk]⟩
      | cons b t => exact ⟨edge a b, by simp [walk]⟩
    obtain ⟨e, he⟩ := start
    exact False.elim (HoleProof.different [] he ap eq)
  · have cl := hole.2.2.2.1.1
    have right := (clean_append.mp ((clean_perm (alt_perm _)).mpr cl)).2
    have same := closed_same cl hole.2.2.1
    have slow := (forced hole hz sw).no_gain hp hz.1 right same tail
    omega

end DegreeBox.Flip

/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoUpperDef
public import LeanPool.DegreeFibreSwitches.BoxClassify

/-!
# Length and capacity of a walk exceeding the switch budget

The short cases use the actual background. Truncation at two is used
only to state an obstruction after the walk has been made regular.
-/

@[expose] public section
namespace DegreeBox.Upper

variable {n : Nat} {c : Caps n} {a b d e : Fin n} {w : List (Fin n)} {U : Graph n}

-- Adapted from BoxCapacity.Critical.long. The direct switch costs exactly one.
private theorem four_budget (g : Gap c U [edge a b, edge d e] [edge b d, edge e a]) :
    False := by
  have red := (fits_right g.left).1
  have blue := (fits_right g.right).1
  have ab : a ≠ b := edge_lt_iff.mp (red (edge a b) (by simp))
  have de : d ≠ e := edge_lt_iff.mp (red (edge d e) (by simp))
  have bd : b ≠ d := edge_lt_iff.mp (blue (edge b d) (by simp))
  have ea : e ≠ a := edge_lt_iff.mp (blue (edge e a) (by simp))
  have ad : a ≠ d := by
    intro h
    subst d
    exact g.apart (edge a b) (by simp) (by simp [edge_comm b a])
  have be : b ≠ e := by
    intro h
    subst e
    exact g.apart (edge a b) (by simp) (by simp [edge_comm b a])
  have four : [a,b,d,e].Nodup := by simp [ab, ad, ea.symm, bd, be, de]
  apply g.bad
  exact ⟨1, .step g.left g.right
    ⟨a,b,d,e,U,four,List.perm_append_comm,List.perm_append_comm⟩, Nat.le_refl 4⟩

/-- Opposite colours rule out length two. A square is within budget. -/
theorem Hard.long (h : Hard c a w) : 6 ≤ w.length + 1 := by
  obtain ⟨odd,U,g⟩ := h
  match w with
  | [] => simp at odd
  | [b] =>
    change Gap c U [edge a b] [edge b a] at g
    exact False.elim (g.apart (edge a b) (by simp) (by simp [edge_comm b a]))
  | [_,_] => simp at odd
  | [b,d,e] => exact False.elim (four_budget (a := a) (b := b) (d := d) (e := e) g)
  | _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at odd ⊢
    omega

-- The two parity lists in BoxCapacity.Critical.cap bound the visits separately.
private theorem visits (r : Regular c a w) (x : Fin n) : (a :: w).count x ≤ 2 := by
  have once {l : List (Fin n)} (nd : l.Nodup) : l.count x ≤ 1 := by
    induction l with
    | nil => simp
    | cons y ys ih =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
      by_cases eq : y = x
      · subst y
        simp [List.count_eq_zero_of_not_mem hn]
      · simpa [List.count_cons, eq] using ih ht
  rw [← (alt_perm (a :: w)).count_eq x, List.count_append]
  exact Nat.add_le_add (once r.even) (once r.odd)

/-- A regular failing walk uses each pair at most twice and within its original capacity. -/
theorem Hard.cap (h : Hard c a w) (r : Regular c a w) :
    Fits (fun e => min (c e) 2) (walk a w a) := by
  obtain ⟨odd,U,g⟩ := h
  have red := fits_right g.left
  have blue := fits_right g.right
  have p := alt_perm (walk a w a)
  have clean := (clean_perm p).mp (clean_append.mpr ⟨red.1,blue.1⟩)
  refine ⟨clean, fun f => ?_⟩
  have limit := visits r f.1
  obtain ⟨dr,db⟩ := closed_even clean odd f.1
  rw [← p.count_eq f, List.count_append]
  by_cases hit : f ∈ evens (walk a w a)
  · rw [List.count_eq_zero_of_not_mem (g.apart f hit), Nat.add_zero]
    rw [← dr] at limit
    exact Nat.le_min.mpr ⟨red.2 f, Nat.le_trans (count_le_deg _ f) limit⟩
  · rw [List.count_eq_zero_of_not_mem hit, Nat.zero_add]
    rw [← db] at limit
    exact Nat.le_min.mpr ⟨blue.2 f, Nat.le_trans (count_le_deg _ f) limit⟩

end DegreeBox.Upper
end

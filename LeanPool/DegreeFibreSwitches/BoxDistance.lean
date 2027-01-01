/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxDistanceDef
public import LeanPool.DegreeFibreSwitches.BoxFacts

/-!
# Full coordinate discrepancy and cancellation of common copies

Sum over the entire square of labels, counting each entry of the list
in exactly one cell. This identity also applies to arbitrary lists of
ordered pairs, before imposing the clean-edge convention.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat}

private theorem add_at (x : Fin n) (f : Fin n → Nat) :
    ((List.finRange n).map (fun y => f y + (if x = y then 1 else 0))).sum =
      ((List.finRange n).map f).sum + 1 := by
  have aux (L : List (Fin n)) (nd : L.Nodup) :
      (L.map (fun y => f y + (if x = y then 1 else 0))).sum =
        (L.map f).sum + (if x ∈ L then 1 else 0) := by
    induction L with
    | nil => simp
    | cons y L ih =>
      obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
      rw [List.map_cons, List.sum_cons, ih rest, List.map_cons, List.sum_cons]
      by_cases eq : x = y
      · subst y
        simp [fresh] <;> omega
      · simp [eq] <;> omega
  simpa only [List.mem_finRange, ite_true] using aux _ (List.nodup_finRange n)

private theorem row_total (G : Graph n) (u v a : Fin n) :
    ((List.finRange n).map (fun b => ((u,v) :: G).count (a,b))).sum =
      ((List.finRange n).map (fun b => G.count (a,b))).sum + (if u = a then 1 else 0) := by
  by_cases eq : u = a
  · subst a
    simpa [List.count_cons] using add_at v (fun b => G.count (u,b))
  · simp [eq]

private theorem total_copies (G : Graph n) :
    ((List.finRange n).map (fun a =>
      ((List.finRange n).map (fun b => G.count (a,b))).sum)).sum = G.length := by
  induction G with
  | nil =>
    have zero (L : List (Fin n)) : (L.map (fun _ => (0 : Nat))).sum = 0 := by
      induction L with
      | nil => rfl
      | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]
    simp only [List.count_nil, zero, List.length_nil]
  | cons e G ih =>
    obtain ⟨u, v⟩ := e
    simp only [row_total, List.length_cons]
    rw [add_at u (fun a => ((List.finRange n).map (fun b => G.count (a,b))).sum), ih]

/-- After cancellation, the full discrepancy counts all copies in the two disjoint tails. -/
theorem full_of_apart {X Y U R B : Graph n}
    (p : X.Perm (U ++ R)) (q : Y.Perm (U ++ B)) (d : Apart R B) :
    full X Y = R.length + B.length := by
  have coordinate (a b : Fin n) :
      X.count (a,b) - Y.count (a,b) + (Y.count (a,b) - X.count (a,b)) =
        (R ++ B).count (a,b) := by
    simp only [p.count_eq, q.count_eq, List.count_append]
    by_cases mem : (a,b) ∈ R
    · rw [List.count_eq_zero.mpr (d _ mem)]
      omega
    · rw [List.count_eq_zero.mpr mem]
      omega
  unfold full
  simp only [coordinate]
  rw [total_copies, List.length_append]

/-- The cancellation witness and the explicit sum impose exactly the same budget. -/
theorem within_iff (X Y : Graph n) (k : Nat) : Within X Y k ↔ full X Y ≤ k := by
  constructor
  · rintro ⟨U,R,B,p,q,d,le⟩
    exact (full_of_apart p q d).symm ▸ le
  · intro le
    obtain ⟨U,R,B,p,q,d,_⟩ := within_append [] X Y
    exact ⟨U,R,B,p,q,d,(full_of_apart p q d) ▸ le⟩

end DegreeBox
end

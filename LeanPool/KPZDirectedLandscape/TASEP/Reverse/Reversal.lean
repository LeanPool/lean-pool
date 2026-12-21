/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Reverse.Defs2
public import Mathlib.Data.Finset.Union

/-! Finite enumerations of strictly monotone bridges, in both traversal orders. -/

@[expose] public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The finite strictly descending reverse paths of the prescribed length ending at `z`. -/
noncomputable def reverseDownPaths (z : ℤ) : ℕ → ℤ → Finset (List ℤ)
  | 0, x => if x = z then {[]} else ∅
  | k + 1, x =>
    (Finset.Ico z x).biUnion fun w => (reverseDownPaths z k w).image (List.cons x)

open Classical in
/-- The finite strictly ascending reverse paths of the prescribed length starting at `x`. -/
noncomputable def reverseUpPaths (x : ℤ) : ℕ → ℤ → Finset (List ℤ)
  | 0, z => if z = x then {[]} else ∅
  | k + 1, z =>
    (Finset.Ioc z x).biUnion fun w => (reverseUpPaths x k w).image (List.cons w)

open Classical in
private theorem reverse_headD_append_singleton (p : List ℤ) (z : ℤ) :
    (p ++ [z]).headD z = p.headD z := by cases p <;> rfl

open Classical in
private theorem reverse_le_headD {rs : List ℤ} {u z : ℤ}
    (hp : rs.Pairwise (· > ·)) (hu : u ∈ rs) : u ≤ rs.headD z := by
  cases rs with
  | nil => simp at hu
  | cons r rs =>
    rcases List.mem_cons.mp hu with rfl | hu
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hp).1 _ hu).le

open Classical in
theorem reverse_mem_downPaths (z : ℤ) (k : ℕ) (x : ℤ) (p : List ℤ) :
    p ∈ reverseDownPaths z k x ↔
      p.length = k ∧ (p ++ [z]).Pairwise (· > ·) ∧ p.headD z = x := by
  induction k generalizing x p with
  | zero =>
    by_cases h : x = z
    · subst x
      cases p <;> simp [reverseDownPaths]
    · cases p <;> simp [reverseDownPaths, h, Ne.symm h]
  | succ k ih =>
    cases p with
    | nil => simp [reverseDownPaths]
    | cons a ps =>
      simp only [reverseDownPaths, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff, List.cons_append,
        List.pairwise_cons, List.headD_cons]
      constructor
      · rintro ⟨w, hw, qs, hqs, rfl, rfl⟩
        obtain ⟨hlen, hp, rfl⟩ := (ih _ _).mp hqs
        refine ⟨hlen, ⟨?_, hp⟩, rfl⟩
        intro u hu
        have hle := reverse_le_headD (z := z) hp hu
        rw [reverse_headD_append_singleton] at hle
        exact hle.trans_lt hw.2
      · rintro ⟨hlen, ⟨ha, hp⟩, rfl⟩
        have hm : z ∈ ps ++ [z] := by simp
        have hh : (ps ++ [z]).headD z ∈ ps ++ [z] := by
          cases h : ps ++ [z] with
          | nil => simp [h] at hm
          | cons r rs => exact List.mem_cons_self ..
        have hle : z ≤ ps.headD z := by
          rw [← reverse_headD_append_singleton]
          exact reverse_le_headD hp hm
        refine ⟨ps.headD z, ⟨hle, ?_⟩, ps, (ih _ _).mpr ⟨hlen, hp, rfl⟩, rfl, rfl⟩
        rw [← reverse_headD_append_singleton]
        exact ha _ hh

open Classical in
theorem reverse_mem_upPaths (x : ℤ) (k : ℕ) (z : ℤ) (p : List ℤ) :
    p ∈ reverseUpPaths x k z ↔
      p.length = k ∧ (z :: p).Pairwise (· < ·) ∧ p.getLastD z = x := by
  induction k generalizing z p with
  | zero =>
    cases p <;> by_cases h : z = x <;> simp [reverseUpPaths, h]
  | succ k ih =>
    cases p with
    | nil => simp [reverseUpPaths]
    | cons a ps =>
      simp only [reverseUpPaths, Finset.mem_biUnion, Finset.mem_Ioc, Finset.mem_image,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff, List.getLastD_cons]
      constructor
      · rintro ⟨w, hw, qs, hqs, rfl, rfl⟩
        obtain ⟨hlen, hp, hlast⟩ := (ih _ _).mp hqs
        refine ⟨hlen, List.pairwise_cons.mpr ⟨?_, hp⟩, hlast⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hw.1
        · exact hw.1.trans ((List.pairwise_cons.mp hp).1 _ hu)
      · rintro ⟨hlen, hp, hlast⟩
        obtain ⟨hz, htail⟩ := List.pairwise_cons.mp hp
        have hax : a ≤ x := by
          rw [← hlast]
          rcases List.mem_cons.mp (List.getLastD_mem_cons (l := ps) (a := a)) with he | hm
          · rw [he]
          · exact ((List.pairwise_cons.mp htail).1 _ hm).le
        exact ⟨a, ⟨hz _ (List.mem_cons_self ..), hax⟩, ps,
          (ih _ _).mpr ⟨hlen, htail, hlast⟩, rfl, rfl⟩

open Classical in
private theorem reverse_headD_reverse (p : List ℤ) (z : ℤ) :
    p.reverse.headD z = p.getLastD z := by
  rw [List.headD_eq_head?_getD, List.getLastD_eq_getLast?, List.head?_reverse]

open Classical in
/-- Every ascending bridge reverses to a descending bridge, with the same tested sites. -/
theorem reverse_mem_upPaths_iff_reverse_down (x z : ℤ) (k : ℕ) (p : List ℤ) :
    p ∈ reverseUpPaths x k z ↔ p.reverse ∈ reverseDownPaths z k x := by
  rw [reverse_mem_upPaths, reverse_mem_downPaths, List.length_reverse, reverse_headD_reverse]
  have h : (z :: p).reverse = p.reverse ++ [z] := List.reverse_cons
  rw [← h, List.pairwise_reverse]

end KPZDirectedLandscape.TASEP

/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoFlipDef
public import LeanPool.DegreeFibreSwitches.BoxBasics

/-!
# Locating the two noncrossing copies

On an even closed walk the number of noncrossing edges is even. If every
blue edge crosses, the red class therefore contains an even number of the
exceptional copies. We keep multiplicities when locating these copies.
-/

@[expose] public section
namespace DegreeBox.Flip
open DegreeBox.Parts

variable {n : Nat} {S : List (Fin n)} {A D Q U : Graph n} {i j : Edge n}

/-- Select a copy with both ends on the same side of the cut. -/
private def keep (S : List (Fin n)) (e : Edge n) : Bool :=
  decide ((e.1 ∈ S ∧ e.2 ∈ S) ∨ (e.1 ∉ S ∧ e.2 ∉ S))

private theorem keep_iff (S : List (Fin n)) (e : Edge n) :
    keep S e = true ↔ ¬ Cross S e := by
  simp only [keep, decide_eq_true_eq, Cross]
  grind

private theorem no_kept (h : Across S A) : A.filter (keep S) = [] := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    have no : ¬ keep S e = true :=
      fun k => (keep_iff S e).mp k (h e (List.mem_cons_self ..))
    have tail : Across S A := fun f hf => h f (List.mem_cons_of_mem _ hf)
    rw [List.filter_cons, ite_eq_right no, ih tail]

/-- The contribution of one vertex to the parity of a cut. -/
private def shore (S : List (Fin n)) (x : Fin n) : Nat :=
  if x ∈ S then 1 else 0

private theorem edge_parity (S : List (Fin n)) (a b : Fin n) :
    ((if keep S (edge a b) then 1 else 0) + shore S a + shore S b) % 2 = 1 := by
  unfold edge
  split <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [keep, shore, ha, hb]

-- Each internal vertex contributes its shore indicator twice.
private theorem walk_parity (S : List (Fin n)) (a b : Fin n) (w : List (Fin n)) :
    (((walk a w b).filter (keep S)).length + shore S a + shore S b) % 2 =
      (w.length + 1) % 2 := by
  induction w generalizing a with
  | nil =>
    have first := edge_parity S a b
    rw [walk, List.filter_cons, List.length_nil]
    split <;> rename_i ht <;> simp [ht] at first ⊢ <;> omega
  | cons x xs ih =>
    have first := edge_parity S a x
    have rest := ih x
    rw [walk, List.filter_cons, List.length_cons]
    split <;> rename_i ht <;> simp [ht] at first ⊢ <;> omega

private theorem red_even (tr : Trail A D) (ys : Across S D) :
    (A.filter (keep S)).length % 2 = 0 := by
  obtain ⟨a,w,odd,_,_,rfl,rfl⟩ := tr
  have count := ((alt_perm (walk a w a)).filter (keep S)).length_eq
  rw [List.filter_append, no_kept ys, List.append_nil] at count
  have closed := walk_parity S a a w
  omega

private theorem put_first (S : List (Fin n)) (A : Graph n) :
    ∃ V, A.Perm (A.filter (keep S) ++ V) := by
  induction A with
  | nil => exact ⟨[], List.Perm.refl _⟩
  | cons e A ih =>
    obtain ⟨V,p⟩ := ih
    rw [List.filter_cons]
    split
    · exact ⟨V, p.cons e⟩
    · exact ⟨e :: V, (p.cons e).trans List.perm_middle.symm⟩

private theorem pull_pair (h : (A.filter (keep S)).Perm [i,j]) :
    ∃ V, A.Perm (i :: j :: V) := by
  obtain ⟨V,p⟩ := put_first S A
  exact ⟨V, p.trans (h.append_right V)⟩

/-- Both exceptional copies occur together in the current red part or together
in the remainder. The second permutation accounts for all untouched copies. -/
theorem split_two (tr : Trail A D) (ys : Across S D)
    (pr : (A ++ Q).Perm (i :: j :: U)) (hi : ¬ Cross S i) (hj : ¬ Cross S j)
    (us : Across S U) :
    (∃ V, A.Perm (i :: j :: V) ∧ U.Perm (V ++ Q)) ∨
    (∃ V, Q.Perm (i :: j :: V) ∧ U.Perm (A ++ V)) := by
  have p := pr.filter (keep S)
  simp only [List.filter_append, List.filter_cons, (keep_iff S i).mpr hi,
    (keep_iff S j).mpr hj, no_kept us, ite_true] at p
  have total := p.length_eq
  rw [List.length_append, List.length_cons, List.length_cons, List.length_nil] at total
  have even := red_even tr ys
  by_cases ha : A.filter (keep S) = []
  · rw [ha, List.nil_append] at p
    obtain ⟨V,hv⟩ := pull_pair p
    refine Or.inr ⟨V, hv, List.perm_iff_count.mpr ?_⟩
    intro e
    have all := pr.count_eq e
    have right := hv.count_eq e
    simp only [List.count_append, List.count_cons] at all right ⊢
    omega
  · have pos : (A.filter (keep S)).length ≠ 0 := by simpa using ha
    have hq : Q.filter (keep S) = [] := by
      simpa using (show (Q.filter (keep S)).length = 0 by omega)
    rw [hq, List.append_nil] at p
    obtain ⟨V,hv⟩ := pull_pair p
    refine Or.inl ⟨V, hv, List.perm_iff_count.mpr ?_⟩
    intro e
    have all := pr.count_eq e
    have left := hv.count_eq e
    simp only [List.count_append, List.count_cons] at all left ⊢
    omega

end DegreeBox.Flip

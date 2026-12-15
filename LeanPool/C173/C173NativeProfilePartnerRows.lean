/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileForceOccurrenceLift
import Mathlib.Data.List.Basic

/-! # Unique original Wick recursion row for a prescribed occurrence pairing -/
@[expose] public section
namespace C173.Call47

open Call35 C173.Call17

/-- Verifies an oriented row against the genuine singleton/partner map.
Only adjacency factors are allowed in the surviving complete graph. -/
def nativeProfilePartnerAtom {A : Type} [DecidableEq A]
    (s : A → A) : Atom A → Bool
  | .mean a => decide (s a = a)
  | .pair k a b => decide (k = .adjacency ∧ s a = b)

/-- Preserve exactly the rows of the frozen Wick generator that realize
a prescribed partner map. -/
def nativeProfilePartnerRows {A : Type} [DecidableEq A]
    (s : A → A) (n : ℕ) (l : List A) : List (Row A) :=
  (coloredRows n l).filter (fun r ↦ r.all (nativeProfilePartnerAtom s))

private theorem profile_good_pair {A : Type} [DecidableEq A] (s : A → A) (a b : A)
    (rs : List (Row A)) :
    ((rs.flatMap (pairChoices a b)).filter (fun r ↦ r.all (nativeProfilePartnerAtom s))) =
      if s a = b then
        (rs.filter (fun r ↦ r.all (nativeProfilePartnerAtom s))).map (Atom.pair .adjacency a b :: ·)
      else [] := by
  induction rs with
  | nil => by_cases h : s a = b <;> simp [h]
  | cons r rs ih =>
    by_cases hb : s a = b <;> by_cases hr : r.all (nativeProfilePartnerAtom s) <;>
      simp [List.flatMap_cons,pairChoices,nativeProfilePartnerAtom,hb,hr,ih]

private theorem profile_flatMap_filter {A B : Type} (l : List A) (p : A → Bool) (f : A → List B) :
    (l.filter p).flatMap f = l.flatMap (fun a ↦ if p a then f a else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [List.flatMap_cons,h,ih]

private theorem profile_filter_eq_one {A : Type} [DecidableEq A] (l : List A) (hl : l.Nodup)
    (b : A) (hb : b ∈ l) :
    l.filter (fun x ↦ decide (b = x)) = [b] := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    rcases List.mem_cons.mp hb with e | ht
    · subst a
      have he : l.filter (fun x ↦ decide (b = x)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx he
        exact (List.nodup_cons.mp hl).1 ((of_decide_eq_true he).symm ▸ hx)
      simp [he]
    · have hne : b ≠ a := fun e ↦ (List.nodup_cons.mp hl).1 (e ▸ ht)
      simp [hne,ih hl.tail ht]

private theorem profile_filter_pair_branch {A : Type} [DecidableEq A] (s : A → A)
    (N : ℕ) (a : A) (l : List A) (hl : l.Nodup) :
    (((chooseOne l).flatMap fun p ↦ (coloredRows N p.2).flatMap (pairChoices a p.1)).filter
      (fun r ↦ r.all (nativeProfilePartnerAtom s))) =
      (l.filter (fun b ↦ decide (s a = b))).flatMap (fun b ↦
        (nativeProfilePartnerRows s N (l.erase b)).map (Atom.pair .adjacency a b :: ·)) := by
  rw [nativeProfile_chooseOne_distinct_erase l hl, List.flatMap_map,
    List.filter_flatMap, profile_flatMap_filter]
  apply List.flatMap_congr
  intro b _
  simpa only [nativeProfilePartnerRows, decide_eq_true_eq] using
    profile_good_pair s a b (coloredRows N (l.erase b))

private theorem profile_filter_mean_branch {A : Type} [DecidableEq A] (s : A → A)
    (N : ℕ) (a : A) (l : List A) :
    (((coloredRows N l).map (Atom.mean a :: ·)).filter
      (fun r ↦ r.all (nativeProfilePartnerAtom s))) =
      if s a = a then (nativeProfilePartnerRows s N l).map (Atom.mean a :: ·) else [] := by
  by_cases h : s a = a
  · simp only [List.filter_map,List.all_cons,nativeProfilePartnerAtom,h,decide_true,Bool.true_and,
      nativeProfilePartnerRows,ite_true,Function.comp_def]
  · simp only [List.filter_map,List.all_cons,nativeProfilePartnerAtom,h,decide_false,Bool.false_and,
      List.filter_false,List.map_nil,ite_false,Function.comp_def]

/-- For a distinct actual occurrence list closed under a prescribed
involution, stock Wick recursion realizes that involution in exactly
one ordered row. There is no multiplicity from choosing the same
partner twice, exchanging the ends, or reordering the output row. -/
theorem nativeProfile_partner_rows_exactly_one {A : Type} [DecidableEq A] (s : A → A)
    (hs : Function.Involutive s) (N : ℕ) (l : List A) (hl : l.Nodup)
    (hN : l.length ≤ N) (hClosed : ∀ a ∈ l, s a ∈ l) :
    ∃ r, nativeProfilePartnerRows s N l = [r] := by
  induction N generalizing l with
  | zero =>
    cases l with
    | nil => exact ⟨[],rfl⟩
    | cons a l => simp at hN
  | succ N ih =>
    cases l with
    | nil => exact ⟨[],rfl⟩
    | cons a l =>
      have hLen : l.length ≤ N := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hN
      have ha : a ∉ l := (List.nodup_cons.mp hl).1
      have hsIn : s a ∈ a::l := hClosed a (List.mem_cons_self ..)
      unfold nativeProfilePartnerRows
      rw [coloredRows, List.filter_append, profile_filter_mean_branch,
        profile_filter_pair_branch s N a l hl.tail]
      by_cases he : s a = a
      · have hEmpty : l.filter (fun b ↦ decide (s a = b)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro b hb h
          exact ha ((he.symm.trans (of_decide_eq_true h)).symm ▸ hb)
        have hTail (x : A) (hx : x ∈ l) : s x ∈ l := by
          rcases List.mem_cons.mp (hClosed x (List.mem_cons_of_mem a hx)) with h | h
          · exfalso
            exact ha (((hs x).symm.trans ((congrArg s h).trans he)) ▸ hx)
          · exact h
        obtain ⟨r,hr⟩ := ih l hl.tail hLen hTail
        exact ⟨Atom.mean a::r,by rw [ite_eq_left he,hEmpty,hr]; rfl⟩
      · have hb : s a ∈ l := (List.mem_cons.mp hsIn).resolve_left he
        have hOne := profile_filter_eq_one l hl.tail (s a) hb
        have hEraseLen : (l.erase (s a)).length ≤ N := (List.length_erase_le ..).trans hLen
        have hSub (x : A) (hx : x ∈ l.erase (s a)) : s x ∈ l.erase (s a) := by
          have hx' := (hl.tail.mem_erase_iff).mp hx
          apply (hl.tail.mem_erase_iff).mpr
          refine ⟨fun h ↦ ha ((hs x).symm.trans ((congrArg s h).trans (hs a)) ▸ hx'.2),?_⟩
          rcases List.mem_cons.mp (hClosed x (List.mem_cons_of_mem a hx'.2)) with h | h
          · exact (hx'.1 ((hs x).symm.trans (congrArg s h))).elim
          · exact h
        obtain ⟨r,hr⟩ := ih (l.erase (s a)) (hl.tail.erase _) hEraseLen hSub
        refine ⟨Atom.pair .adjacency a (s a)::r,?_⟩
        simp only [ite_eq_right he, hOne, List.nil_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil,
          hr,List.map_cons,List.map_nil]

end C173.Call47

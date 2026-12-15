/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodicOccurrenceTranslation
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # The same literal bridge between translated actual prefix cuts -/

@[expose] public section

namespace ART

/-- Equal-length actual intervals in one periodic word agree when their
starting cuts have the same residue. -/
theorem periodic_literal_intervals_eq_of_start_residue {α : Type*}
    (w L u R L' v R' : List α) (p : ℕ) (hperiod : List.HasPeriod w p)
    (hword : w = L ++ u ++ R) (hword' : w = L' ++ v ++ R')
    (hphase : L.length % p = L'.length % p) (hlen : u.length = v.length) : u = v := by
  apply List.ext_getElem hlen
  intro i hi hi'
  have hpos : L.length + i < w.length := by
    rw [hword, List.length_append, List.length_append]
    omega
  have hpos' : L'.length + i < w.length := by
    rw [hword', List.length_append, List.length_append]
    omega
  have hphase' : (L.length + i) % p = (L'.length + i) % p := by
    rw [Nat.add_mod, hphase, ← Nat.add_mod]
  have hletter := periodic_getElem?_eq_of_mod_eq w p _ _ hperiod hpos hpos' hphase'
  rw [getElem?_literal_middle w L u R hword i hi,
    getElem?_literal_middle w L' v R' hword' i hi'] at hletter
  simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.some.injEq] using
      hletter

/-- Two actual prefix cuts inside a displayed periodic middle determine
the SAME bridge after both cuts are moved by one period. The ambient
outer contexts need not be periodic and are retained explicitly. -/
theorem exists_common_periodic_bridge_between_prefix_cuts {α : Type*}
    (word outerLeft middle outerRight : List α) (p : ℕ)
    (hword : word = outerLeft ++ middle ++ outerRight) (hperiod : List.HasPeriod middle p)
    (first last : Bool → List α)
    (hfirst : ∀ t, first t <+: word) (hlast : ∀ t, last t <+: word)
    (horder : ∀ t, (first t).length ≤ (last t).length)
    (hinsideLeft : ∀ t, outerLeft.length ≤ (first t).length)
    (hinsideRight : ∀ t, (last t).length ≤ outerLeft.length + middle.length)
    (hfirstShift : (first true).length = (first false).length + p)
    (hlastShift : (last true).length = (last false).length + p) :
    ∃ bridge : List α, ∀ t, first t ++ bridge = last t := by
  have hpieces (t : Bool) : ∃ bridge after before insideAfter : List α,
      first t ++ bridge = last t ∧
      word = first t ++ bridge ++ after ∧
      middle = before ++ bridge ++ insideAfter ∧
      first t = outerLeft ++ before := by
    obtain ⟨bridge, hbridge⟩ := List.prefix_of_prefix_length_le (hfirst t) (hlast t) (horder t)
    obtain ⟨after, hafter⟩ := hlast t
    have hbridgeword : word = first t ++ bridge ++ after := by rw [hbridge]; exact hafter.symm
    obtain ⟨before, insideAfter, hbefore, _hAfter, hmiddle⟩ :=
      exists_pieces_of_literal_interval_containment word (first t) bridge after
        outerLeft middle outerRight hbridgeword hword (hinsideLeft t) (by
          have hlength := congrArg List.length hbridge
          simp only [List.length_append] at hlength
          have := hinsideRight t
          omega)
    exact ⟨bridge, after, before, insideAfter, hbridge, hbridgeword, hmiddle, hbefore⟩
  choose bridge after before insideAfter hbridge _hBridgeWord hmiddle hbefore using hpieces
  have hphase : (before false).length % p = (before true).length % p := by
    have hlen₀ := congrArg List.length (hbefore false)
    have hlen₁ := congrArg List.length (hbefore true)
    simp only [List.length_append] at hlen₀ hlen₁
    have hstep : (before true).length = (before false).length + p := by omega
    rw [hstep]
    simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  have hlen : (bridge false).length = (bridge true).length := by
    have hlen₀ := congrArg List.length (hbridge false)
    have hlen₁ := congrArg List.length (hbridge true)
    simp only [List.length_append] at hlen₀ hlen₁
    omega
  have heq := periodic_literal_intervals_eq_of_start_residue middle (before false) (bridge false)
    (insideAfter false) (before true) (bridge true) (insideAfter true) p hperiod
    (hmiddle false) (hmiddle true) hphase hlen
  refine ⟨bridge false, ?_⟩
  intro t
  cases t
  · exact hbridge false
  · simpa only [heq] using hbridge true

/-- Actual one-period translates of a strictly interior literal mark have
the same two boundary letters, even though the whole word's outer contexts
need not be periodic. -/
theorem periodic_literal_mark_boundary_letters_eq {α : Type*}
    (word outerLeft middle outerRight u : List α) (p : ℕ)
    (hword : word = outerLeft ++ middle ++ outerRight) (hperiod : List.HasPeriod middle p)
    (L R : Bool → List α) (hmark : ∀ t, word = L t ++ u ++ R t)
    (hleft : ∀ t, outerLeft.length < (L t).length)
    (hright : ∀ t, (L t).length + u.length < outerLeft.length + middle.length)
    (hshift : (L true).length = (L false).length + p) :
    (∀ t, L t ≠ [] ∧ R t ≠ []) ∧
      (L false).getLast? = (L true).getLast? ∧ (R false).head? = (R true).head? := by
  have hpieces (t : Bool) : ∃ P Q : List α, L t = outerLeft ++ P ∧ R t = Q ++ outerRight ∧
      middle = P ++ u ++ Q ∧ P ≠ [] ∧ Q ≠ [] := by
    obtain ⟨P, Q, hL, hR, hmiddle⟩ := exists_pieces_of_literal_interval_containment
      word (L t) u (R t) outerLeft middle outerRight (hmark t) hword (hleft t).le (hright t).le
    have hLlen := congrArg List.length hL
    have hmidlen := congrArg List.length hmiddle
    simp only [List.length_append] at hLlen hmidlen
    refine ⟨P, Q, hL, hR, hmiddle, ?_, ?_⟩
    · intro hz; have := hleft t; simp only [hz, List.length_nil] at hLlen; omega
    · intro hz; have := hright t; simp only [hz, List.length_nil] at hmidlen; omega
  choose P Q hL hR hmiddle hP hQ using hpieces
  have hlength (t : Bool) : (L t).length = outerLeft.length + (P t).length := by
    simp only [hL t, List.length_append]
  have hphase : (P false).length % p = (P true).length % p := by
    have hstep : (P true).length = (P false).length + p := by
      have := hlength false
      have := hlength true
      omega
    rw [hstep]
    simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  obtain ⟨P', Q', hnew, hPlen, hlast, hhead⟩ :=
    exists_periodic_occurrence_translation_with_neighbors middle (P false) u (Q false) p
      (P true).length hperiod (hmiddle false) (hP false) (hQ false)
      hphase (List.length_pos_iff.mpr (hP true)) (by
        have h := hright true
        rw [hlength true] at h
        omega)
  have hPprefix : P' <+: middle := ⟨u ++ Q', by simpa only [List.append_assoc] using hnew.symm⟩
  have hPtrue : P true <+: middle := ⟨u ++ Q true, by simpa only [List.append_assoc] using
      (hmiddle true).symm⟩
  have hPeq : P' = P true :=
    (List.prefix_of_prefix_length_le hPprefix hPtrue hPlen.le).eq_of_length hPlen
  have hQeq : Q' = Q true := by
    apply List.append_cancel_left (as := P true ++ u)
    simpa only [hPeq, List.append_assoc] using hnew.symm.trans (hmiddle true)
  rw [hPeq] at hlast
  rw [hQeq] at hhead
  refine ⟨?_, ?_, ?_⟩
  · intro t
    constructor
    · intro hz
      have hlen := congrArg List.length hz
      have hpos := List.length_pos_iff.mpr (hP t)
      simp only [hL t, List.length_append, List.length_nil] at hlen
      omega
    · intro hz
      have hlen := congrArg List.length hz
      have hpos := List.length_pos_iff.mpr (hQ t)
      simp only [hR t, List.length_append, List.length_nil] at hlen
      omega
  · simpa only [hL false, hL true, List.getLast?_append_of_ne_nil outerLeft (hP false),
      List.getLast?_append_of_ne_nil outerLeft (hP true)] using hlast
  · simpa only [hR false, hR true, List.head?_append_of_ne_nil (Q false) (hQ false),
      List.head?_append_of_ne_nil (Q true) (hQ true)] using hhead

end ART

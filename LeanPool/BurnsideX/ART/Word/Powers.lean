/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Reduction

/-!
# Word: Powers

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- Increasing the repetition count extends a word by a suffix. -/
theorem flatten_replicate_prefix {α : Type*} (L : List α) {i j : ℕ} (h : i ≤ j) :
    (List.replicate i L).flatten <+: (List.replicate j L).flatten := by
  refine ⟨(List.replicate (j - i) L).flatten, ?_⟩
  rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le h]

/-- Reduced contexts ending and beginning in fifteen periods can be glued and
extended to any at least fifteen periods. This is the free-reduction content of
IH 11 at rank zero; the shared nonempty period protects both seams. -/
theorem isReduced_glue_replicate {α : Type*} (a L₁ R₁ L₂ R₂ : List (α × Bool))
    (ha : a ≠ [])
    (h₁ : FreeGroup.IsReduced (L₁ ++ (List.replicate 15 a).flatten ++ R₁))
    (h₂ : FreeGroup.IsReduced (L₂ ++ (List.replicate 15 a).flatten ++ R₂))
    (N : ℕ) (hN : 15 ≤ N) :
    FreeGroup.IsReduced (L₁ ++ (List.replicate N a).flatten ++ R₂) := by
  have hfirst : (List.replicate 15 a).flatten = a ++ (List.replicate 14 a).flatten := by
    rw [show 15 = 14 + 1 by rfl, List.replicate_succ, List.flatten_cons]
  have hlast : (List.replicate 15 a).flatten = (List.replicate 14 a).flatten ++ a := by
    rw [show 15 = 14 + 1 by rfl, List.replicate_succ', List.flatten_append, List.flatten_singleton]
  have hleft : FreeGroup.IsReduced (L₁ ++ a) := by
    apply h₁.infix
    refine ⟨[], (List.replicate 14 a).flatten ++ R₁, ?_⟩
    rw [hfirst]
    simp only [List.nil_append, List.append_assoc]
  have hright : FreeGroup.IsReduced (a ++ R₂) := by
    apply h₂.infix
    refine ⟨L₂ ++ (List.replicate 14 a).flatten, [], ?_⟩
    rw [hlast]
    simp only [List.append_nil, List.append_assoc]
  have hredone := FreeGroup.IsReduced.append_overlap hleft hright ha
  have hredperiod : FreeGroup.IsReduced (List.replicate 15 a).flatten :=
    h₁.infix ⟨L₁, R₁, rfl⟩
  have hdouble : a ++ a <:+: (List.replicate 15 a).flatten := by
    have hp : (List.replicate 2 a).flatten <+: (List.replicate 15 a).flatten :=
      flatten_replicate_prefix a (show 2 ≤ 15 by omega)
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using hp.isInfix
  have hcyc := cyclicallyReduced_of_repeated_infix _ _ hredperiod hdouble
  exact FreeGroup.IsReduced.append_flatten_replicate_append hcyc hredone (by omega : N ≠ 0)

/-- Moving the last part of a period to the front shifts a repeated word. -/
theorem append_flatten_replicate_swap {α : Type*} (P Q : List α) (k : ℕ) :
    Q ++ (List.replicate k (P ++ Q)).flatten =
      (List.replicate k (Q ++ P)).flatten ++ Q := by
  induction k with
  | zero => simp only [List.replicate_zero, List.flatten_nil, List.append_nil, List.nil_append]
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    calc
      _ = (Q ++ P) ++ (Q ++ (List.replicate k (P ++ Q)).flatten) := by
        simp only [List.append_assoc]
      _ = _ := by rw [ih]; simp only [List.append_assoc]

/-- A language closed under splicing at a fixed marker admits periodic pumping
from one occurrence and its doubled word. The marker may lie inside a larger
block; its surrounding fragments are retained explicitly. -/
theorem mem_of_marker_splice_pumping {α : Type*} (S : Set (List α))
    (a P M D R U V : List α) (hM : M = U ++ a ++ V)
    (hsplice : ∀ L₁ R₁ L₂ R₂ : List α,
      L₁ ++ a ++ R₁ ∈ S → L₂ ++ a ++ R₂ ∈ S → L₁ ++ a ++ R₂ ∈ S)
    (hbase : P ++ M ++ R ∈ S) (hdouble : P ++ M ++ D ++ M ++ R ∈ S) :
    ∀ N : ℕ, P ++ M ++ (List.replicate N (D ++ M)).flatten ++ R ∈ S := by
  intro N
  induction N with
  | zero => simpa only [List.replicate_zero, List.flatten_nil, List.append_nil] using hbase
  | succ N ih =>
    have hleft : (P ++ M ++ D ++ U) ++ a ++ (V ++ R) ∈ S := by
      simpa only [hM, List.append_assoc] using hdouble
    have hright : (P ++ U) ++ a ++
        (V ++ (List.replicate N (D ++ M)).flatten ++ R) ∈ S := by
      simpa only [hM, List.append_assoc] using ih
    have h := hsplice (P ++ M ++ D ++ U) (V ++ R) (P ++ U)
      (V ++ (List.replicate N (D ++ M)).flatten ++ R) hleft hright
    simpa only [hM, List.replicate_succ, List.flatten_cons, List.append_assoc] using h

/-- Any factor of a repeated word starts with some cyclic cut of its period.
The conclusion retains the entire factor as a prefix of repetitions of that cut,
so later overlap arguments do not assume that an occurrence starts at a boundary. -/
theorem exists_cyclic_cut_of_replicate_infix {α : Type*} (a u : List α) (k : ℕ)
    (hu : u <:+: (List.replicate k a).flatten) :
    ∃ P Q : List α, a = P ++ Q ∧
      u <+: (List.replicate (k + 1) (Q ++ P)).flatten := by
  induction k with
  | zero =>
    have huempty : u = [] := List.length_eq_zero_iff.mp (by
      have h := hu.length_le
      simpa only [List.replicate_zero, List.flatten_nil, List.length_nil, Nat.le_zero] using h)
    exact ⟨[], a, (List.nil_append a).symm, by rw [huempty]; exact List.nil_prefix⟩
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons] at hu
    rcases List.infix_append_iff.mp hu with hleft | hright | hcross
    · obtain ⟨P, R, ha⟩ := hleft
      refine ⟨P, u ++ R, by simpa only [List.append_assoc] using ha.symm, ?_⟩
      have hp : u <+: (u ++ R) ++ P := ⟨R ++ P, by simp only [List.append_assoc]⟩
      have hfirst : (u ++ R) ++ P <+:
          (List.replicate (k + 1 + 1) ((u ++ R) ++ P)).flatten := by
        simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
          List.flatten_nil, List.append_nil] using
          flatten_replicate_prefix ((u ++ R) ++ P) (show 1 ≤ k + 1 + 1 by omega)
      exact hp.trans hfirst
    · obtain ⟨P, Q, ha, hp⟩ := ih hright
      exact ⟨P, Q, ha, hp.trans (flatten_replicate_prefix _ (by omega))⟩
    · obtain ⟨u₁, u₂, hword, hu₁, hu₂⟩ := hcross
      obtain ⟨P, hP⟩ := hu₁
      refine ⟨P, u₁, hP.symm, ?_⟩
      have hpre : u <+: u₁ ++ (List.replicate k a).flatten := by
        rw [hword]
        exact (List.prefix_append_right_inj u₁).mpr hu₂
      rw [← hP, append_flatten_replicate_swap] at hpre
      have hlast : (List.replicate k (u₁ ++ P)).flatten ++ u₁ <+:
          (List.replicate (k + 1) (u₁ ++ P)).flatten := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
        exact (List.prefix_append_right_inj _).mpr (List.prefix_append _ _)
      exact hpre.trans (hlast.trans (flatten_replicate_prefix _ (by omega)))

/-- A factor at least one period long has a cyclic cut of that period as a
prefix. This is the phase-alignment consequence of the preceding theorem. -/
theorem exists_cyclic_cut_prefix_of_long_factor {α : Type*} (a u : List α) (k : ℕ)
    (hu : u <:+: (List.replicate k a).flatten) (hlen : a.length ≤ u.length) :
    ∃ P Q : List α, a = P ++ Q ∧ Q ++ P <+: u := by
  obtain ⟨P, Q, ha, hp⟩ := exists_cyclic_cut_of_replicate_infix a u k hu
  have hfirst : Q ++ P <+: (List.replicate (k + 1) (Q ++ P)).flatten := by
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using
      flatten_replicate_prefix (Q ++ P) (show 1 ≤ k + 1 by omega)
  refine ⟨P, Q, ha, List.prefix_of_prefix_length_le hfirst hp ?_⟩
  simpa only [ha, List.length_append, Nat.add_comm] using hlen

/-- A fractional factor with room for one extra period contains the requested
number of whole copies of the original period, regardless of its starting phase. -/
theorem replicate_infix_of_long_factor {α : Type*} (a : List α) (t k : ℕ)
    (u : List α) (hu : u <:+: (List.replicate k a).flatten)
    (hlen : (t + 1) * a.length ≤ u.length) :
    (List.replicate t a).flatten <:+: u := by
  by_cases ha : a = []
  · subst a
    simpa only [List.flatten_replicate_nil] using (List.nil_infix (l := u))
  by_cases ht : t = 0
  · subst t
    exact List.nil_infix
  have hapos : 0 < a.length := List.length_pos_iff.mpr ha
  have htwo : 2 * a.length ≤ (t + 1) * a.length :=
    Nat.mul_le_mul_right a.length (by omega)
  induction k generalizing u with
  | zero =>
    have hzero := hu.length_le
    simp only [List.replicate_zero, List.flatten_nil, List.length_nil] at hzero
    omega
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons] at hu
    rcases List.infix_append_iff.mp hu with hleft | hright | hcross
    · have hsmall := hleft.length_le
      omega
    · exact ih u hright hlen
    · obtain ⟨u₁, u₂, hsplit, h₁, h₂⟩ := hcross
      have hsplitlen := congrArg List.length hsplit
      simp only [List.length_append] at hsplitlen
      have hshort := h₁.length_le
      have hneed : t * a.length ≤ u₂.length := by
        rw [Nat.add_mul, Nat.one_mul] at hlen
        omega
      have hmax : u₂.length ≤ k * a.length := by simpa using h₂.length_le
      have htk := Nat.le_of_mul_le_mul_right (hneed.trans hmax) hapos
      have hpre : (List.replicate t a).flatten <+: u₂ :=
        List.prefix_of_prefix_length_le (flatten_replicate_prefix a htk) h₂
          (by simpa using hneed)
      rw [hsplit]
      exact hpre.isInfix.trans List.infix_append_right

/-- Exclusion counts for whole aligned powers add exactly across a seam.
If a full (p+q)-th power crosses the seam, either its first p copies remain
on the left or its last q copies remain on the right. -/
theorem not_replicate_infix_append {α : Type*} (a X Y : List α) (p q : ℕ)
    (hX : ¬(List.replicate p a).flatten <:+: X)
    (hY : ¬(List.replicate q a).flatten <:+: Y) :
    ¬(List.replicate (p + q) a).flatten <:+: X ++ Y := by
  let u := (List.replicate (p + q) a).flatten
  have hsplit : (List.replicate p a).flatten ++ (List.replicate q a).flatten = u := by
    rw [← List.flatten_append, ← List.replicate_add]
  have hpre : (List.replicate p a).flatten <+: u := ⟨_, hsplit⟩
  have hsuf : (List.replicate q a).flatten <:+ u := ⟨_, hsplit⟩
  intro hword
  rcases List.infix_append_iff.mp hword with hleft | hright | hcross
  · exact hX (hpre.isInfix.trans hleft)
  · exact hY (hsuf.isInfix.trans hright)
  · obtain ⟨u₁, u₂, heq, h₁, h₂⟩ := hcross
    have hpre₁ : u₁ <+: u := ⟨u₂, heq.symm⟩
    have hsuf₂ : u₂ <:+ u := ⟨u₁, heq.symm⟩
    by_cases hlen : (List.replicate p a).flatten.length ≤ u₁.length
    · exact hX ((List.prefix_of_prefix_length_le hpre hpre₁ hlen).isInfix.trans h₁.isInfix)
    · have heqlen := congrArg List.length heq
      have hsplitlen := congrArg List.length hsplit
      simp only [List.length_append] at heqlen hsplitlen
      dsimp only [u] at heqlen hsplitlen
      have htail : (List.replicate q a).flatten.length ≤ u₂.length := by omega
      exact hY ((List.suffix_of_suffix_length_le hsuf hsuf₂ htail).isInfix.trans h₂.isInfix)

end ART

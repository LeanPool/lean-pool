/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Data.List.Rotate
public import Mathlib.Algebra.Group.Conj
public import Lean.Elab.Tactic.Omega
public import Mathlib.Data.Nat.Cast.Basic

/-!
# Word: Reduction

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- Reduced multiplication cancels one matching suffix/prefix and leaves a
reduced seam. This is an existence proof using list induction, independent of
any deferred rank-zero selector or canonical-form implementation. -/
theorem exists_reduced_mul_decomposition {α : Type*}
    (A B : List (α × Bool)) (hA : FreeGroup.IsReduced A) (hB : FreeGroup.IsReduced B) :
    ∃ P Q X : List (α × Bool), A = P ++ X ∧ B = FreeGroup.invRev X ++ Q ∧
      FreeGroup.IsReduced (P ++ Q) := by
  classical
  induction A using List.reverseRecOn generalizing B with
  | nil => exact ⟨[], B, [], rfl, by simp only [FreeGroup.invRev_empty, List.nil_append], hB⟩
  | append_singleton A a ih =>
    cases B with
    | nil =>
      exact ⟨A ++ [a], [], [], (List.append_nil _).symm,
        by simp only [FreeGroup.invRev_empty, List.nil_append], by simpa only [List.append_nil]
            using hA⟩
    | cons b B =>
      by_cases hcancel : b = (a.1, !a.2)
      · subst b
        obtain ⟨P, Q, X, hAP, hBQ, hred⟩ := ih B hA.left_of_append hB.tail
        refine ⟨P, Q, X ++ [a], ?_, ?_, hred⟩
        · rw [hAP, List.append_assoc]
        · rw [hBQ, FreeGroup.invRev_append]
          rfl
      · refine ⟨A ++ [a], b :: B, [], (List.append_nil _).symm,
          by simp only [FreeGroup.invRev_empty, List.nil_append], ?_⟩
        apply List.isChain_append.mpr
        refine ⟨hA, hB, ?_⟩
        intro x hx y hy hab
        have hx' : x = a := by simpa only [List.getLast?_concat, Option.mem_def,
          Option.some.injEq] using hx.symm
        have hy' : y = b := by simpa only [List.head?_cons, Option.mem_def,
          Option.some.injEq] using hy.symm
        subst x
        subst y
        by_contra hbool
        exact hcancel (Prod.ext hab.symm (Bool.eq_not.mpr (Ne.symm hbool)))

/-- The cyclic core of a nonidentity free-group element is nonempty, by the
existing cyclic-reduction decomposition. -/
theorem cyclicCore_ne_nil_of_ne_one {α : Type*} [DecidableEq α]
    (x : FreeGroup α) (hx : x ≠ 1) : FreeGroup.reduceCyclically x.toWord ≠ [] := by
  intro hcore
  have hd := congrArg FreeGroup.mk
    (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord)
  apply hx
  simpa only [hcore, List.nil_append, List.append_nil, ← FreeGroup.mul_mk,
    ← FreeGroup.inv_mk, FreeGroup.mk_toWord, mul_inv_cancel] using hd.symm

/-- Every proper positive power of a nonidentity free-group element has strictly
larger reduced-word length. This makes primitive-root extraction well founded. -/
theorem length_lt_length_pow {α : Type*} [DecidableEq α]
    (x : FreeGroup α) (hx : x ≠ 1) (k : ℕ) (hk : 2 ≤ k) :
    x.toWord.length < (x ^ k).toWord.length := by
  have hk0 : k ≠ 0 := by omega
  have hword : (x ^ k).toWord =
      FreeGroup.reduceCyclically.conjugator x.toWord ++
        (List.replicate k (FreeGroup.reduceCyclically x.toWord)).flatten ++
          FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator x.toWord) := by
    rw [FreeGroup.toWord_pow,
      FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord k,
      ite_eq_right hk0]
  have hlenpow := congrArg List.length hword
  have hlen := congrArg List.length
    (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord)
  simp only [List.length_append, FreeGroup.invRev_length, List.length_flatten,
    List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hlenpow hlen
  have hpos : 0 < (FreeGroup.reduceCyclically x.toWord).length :=
    List.length_pos_iff.mpr (cyclicCore_ne_nil_of_ne_one x hx)
  have hmul : (FreeGroup.reduceCyclically x.toWord).length <
      k * (FreeGroup.reduceCyclically x.toWord).length := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < k) hpos
  omega

/-- The cyclic-reduction algorithm strips any explicitly displayed outer
conjugating word. This is a consequence of the existing recursion equations. -/
theorem reduceCyclically_conjugate {α : Type*} [DecidableEq α]
    (P L : List (α × Bool)) :
    FreeGroup.reduceCyclically (P ++ L ++ FreeGroup.invRev P) = FreeGroup.reduceCyclically L := by
  induction P with
  | nil => simp only [List.nil_append, FreeGroup.invRev_empty, List.append_nil]
  | cons a P ih =>
    have hword : (a :: P) ++ L ++ FreeGroup.invRev (a :: P) =
        a :: (P ++ L ++ FreeGroup.invRev P) ++ [(a.1, !a.2)] := by
      rw [FreeGroup.invRev_cons]
      simp only [FreeGroup.invRev, List.map_cons, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.cons_append, List.append_assoc, List.nil_append]
    rw [hword, List.cons_append, FreeGroup.reduceCyclically.cons_append]
    simpa using ih

/-- The cyclic core is a contiguous factor of its original word. -/
theorem cyclicCore_isInfix {α : Type*} [DecidableEq α] (L : List (α × Bool)) :
    FreeGroup.reduceCyclically L <:+: L :=
  ⟨FreeGroup.reduceCyclically.conjugator L, FreeGroup.invRev
    (FreeGroup.reduceCyclically.conjugator L),
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically L⟩

/-- A cyclically reduced word cannot have a nonempty outer conjugating word. -/
theorem conjugator_eq_nil_of_cyclicallyReduced {α : Type*}
    (c L : List (α × Bool))
    (h : FreeGroup.IsCyclicallyReduced (c ++ L ++ FreeGroup.invRev c)) : c = [] := by
  cases c with
  | nil => rfl
  | cons a c =>
    rw [FreeGroup.invRev_cons] at h
    have hc : FreeGroup.IsCyclicallyReduced
        (a :: (c ++ L ++ FreeGroup.invRev c) ++ [(a.1, !a.2)]) := by
      simpa only [FreeGroup.invRev, List.map_cons, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.cons_append, List.append_assoc, List.nil_append] using h
    have hf := (FreeGroup.isCyclicallyReduced_cons_append_iff.mp hc).2 rfl
    cases ha : a.2 <;> simp [ha] at hf

/-- A positive-power root of a cyclically reduced free-group word is cyclically
reduced. This justifies using its literal repetitions in the repaired argument. -/
theorem cyclicallyReduced_of_pow {α : Type*} [DecidableEq α]
    (x : FreeGroup α) (k : ℕ) (hk : 0 < k)
    (h : FreeGroup.IsCyclicallyReduced (x ^ k).toWord) :
    FreeGroup.IsCyclicallyReduced x.toWord := by
  rw [FreeGroup.toWord_pow,
    FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord k,
    ite_eq_right (Nat.ne_of_gt hk)] at h
  have hc := conjugator_eq_nil_of_cyclicallyReduced _ _ h
  have hd := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord
  simp only [hc, FreeGroup.invRev, List.reverse_nil, List.map_nil,
    List.nil_append, List.append_nil] at hd
  rw [← hd]
  exact FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord

/-- Powers of a cyclically reduced word are literal repetitions. -/
theorem word_pow_of_cyclicallyReduced {α : Type*} [DecidableEq α]
    (x : FreeGroup α) (hx : FreeGroup.IsCyclicallyReduced x.toWord) (k : ℕ) :
    (x ^ k).toWord = (List.replicate k x.toWord).flatten := by
  rw [FreeGroup.toWord_pow, (hx.flatten_replicate k).isReduced.reduce_eq]

/-- Repeating the reduced word of a positive power repeats its base block the
product number of times, when the base is cyclically reduced. -/
theorem flatten_replicate_word_pow {α : Type*} [DecidableEq α]
    (a : FreeGroup α) (ha : FreeGroup.IsCyclicallyReduced a.toWord) (k N : ℕ) :
    (List.replicate N (a ^ k).toWord).flatten =
      (List.replicate (k * N) a.toWord).flatten := by
  have hak : FreeGroup.IsCyclicallyReduced (a ^ k).toWord := by
    rw [word_pow_of_cyclicallyReduced a ha k]
    exact ha.flatten_replicate k
  calc
    _ = ((a ^ k) ^ N).toWord := (word_pow_of_cyclicallyReduced (a ^ k) hak N).symm
    _ = (a ^ (k * N)).toWord := by rw [pow_mul]
    _ = _ := word_pow_of_cyclicallyReduced a ha (k * N)

/-- Cyclic reduction is preserved by inversion, by the literal power-word
description and the reducedness of the inverse square. -/
theorem cyclicallyReduced_inv {α : Type*} [DecidableEq α]
    (a : FreeGroup α) (ha : FreeGroup.IsCyclicallyReduced a.toWord) :
    FreeGroup.IsCyclicallyReduced a⁻¹.toWord := by
  have hword : (a⁻¹ ^ 2).toWord = a⁻¹.toWord ++ a⁻¹.toWord := by
    rw [inv_pow, FreeGroup.toWord_inv, word_pow_of_cyclicallyReduced a ha 2]
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, FreeGroup.invRev_append, FreeGroup.toWord_inv]
  have hred : FreeGroup.IsReduced (a⁻¹.toWord ++ a⁻¹.toWord) := by
    rw [← hword]
    exact FreeGroup.isReduced_toWord
  exact ⟨(List.isChain_append.mp hred).1, (List.isChain_append.mp hred).2.2⟩

/-- Two consecutive literal copies inside a reduced word certify cyclic
reduction: the middle seam is exactly the cyclic reduction condition. -/
theorem cyclicallyReduced_of_repeated_infix {α : Type*} (L W : List (α × Bool))
    (hW : FreeGroup.IsReduced W) (h : L ++ L <:+: W) :
    FreeGroup.IsCyclicallyReduced L := by
  have hdouble := hW.infix h
  have hchain := List.isChain_append.mp hdouble
  exact ⟨hchain.1, hchain.2.2⟩

/-- Rotating a cyclically reduced concatenation preserves cyclic reduction.
Two copies of the rotation occur inside three copies of the original word. -/
theorem cyclicallyReduced_append_comm {α : Type*} (A B : List (α × Bool))
    (h : FreeGroup.IsCyclicallyReduced (A ++ B)) :
    FreeGroup.IsCyclicallyReduced (B ++ A) := by
  have hred := (h.flatten_replicate 3).isReduced
  have hdouble : (B ++ A) ++ (B ++ A) <:+: (List.replicate 3 (A ++ B)).flatten := by
    refine ⟨A, B, ?_⟩
    simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  exact cyclicallyReduced_of_repeated_infix _ _ hred hdouble

/-- All list rotations of a cyclically reduced word remain cyclically reduced. -/
theorem cyclicallyReduced_rotate {α : Type*} (L : List (α × Bool))
    (h : FreeGroup.IsCyclicallyReduced L) (i : ℕ) :
    FreeGroup.IsCyclicallyReduced (L.rotate i) := by
  rw [List.rotate_eq_drop_append_take_mod]
  apply cyclicallyReduced_append_comm
  simpa only [List.take_append_drop] using h

/-- Free-group powers have fixed cyclic-reduction ends and a conjugate cyclic
period. This proves the mathematical power law needed at the initial rank. -/
theorem exists_free_power_description {α : Type*} [DecidableEq α] (A : FreeGroup α) :
    ∃ W Z b : FreeGroup α,
      (∀ M : ℕ, 1 ≤ M → (A ^ M).toWord =
        W.toWord ++ (List.replicate M b.toWord).flatten ++ Z.toWord) ∧ IsConj A b := by
  let P := FreeGroup.reduceCyclically.conjugator A.toWord
  let C := FreeGroup.reduceCyclically A.toWord
  let W : FreeGroup α := FreeGroup.mk P
  let b : FreeGroup α := FreeGroup.mk C
  have hdecomp : P ++ C ++ FreeGroup.invRev P = A.toWord :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically A.toWord
  have hP : FreeGroup.IsReduced P := FreeGroup.isReduced_toWord.infix
    ⟨[], C ++ FreeGroup.invRev P, by simpa only [List.nil_append, List.append_assoc] using hdecomp⟩
  have hC : FreeGroup.IsCyclicallyReduced C :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hWword : W.toWord = P := by rw [FreeGroup.toWord_mk, hP.reduce_eq]
  have hbword : b.toWord = C := by rw [FreeGroup.toWord_mk, hC.isReduced.reduce_eq]
  have hAgroup : A = W * b * W⁻¹ := by
    simpa only [W, b, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
      FreeGroup.mk_toWord, mul_assoc] using congrArg FreeGroup.mk hdecomp.symm
  refine ⟨W, W⁻¹, b, ?_, ?_⟩
  · intro M hM
    rw [FreeGroup.toWord_pow,
      FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord M,
      ite_eq_right (by omega : M ≠ 0), hWword, hbword, FreeGroup.toWord_inv, hWword]
  · apply isConj_iff.mpr
    refine ⟨W⁻¹, ?_⟩
    rw [hAgroup]
    simp only [inv_inv, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one]

end ART

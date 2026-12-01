/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PrimitiveRotation
public import LeanPool.BurnsideX.ART.Word.PeriodCuts
public import LeanPool.BurnsideX.ART.Word.EqualLengthAlignedPeriods

/-! # Distinct long fractional periods cannot agree for another full small period

This is the word argument in the paper's fine-period lemma. The actual
fractional prefixes are retained; the proof needs only their length bounds.
-/

@[expose] public section

namespace ART

/-- A primitive fractional power ending in the whole small period is that
period itself. The suffix fixes a rotation of the primitive small word, so
the fractional remainder is empty. -/
theorem primitive_eq_of_periodic_prefix_of_period_suffix {m : ℕ}
    (a C : FreeGroup (Fin m)) (ha : IsPrimitive a) (hC : IsPrimitive C)
    (K : ℕ) (hprefix : C.toWord <+: (List.replicate K a.toWord).flatten)
    (hsuffix : a.toWord <:+ C.toWord) : C = a := by
  have hane : a.toWord ≠ [] := fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  have hapos := List.length_pos_iff.mpr hane
  obtain ⟨U, hU⟩ := hsuffix
  have hcut : U ++ a.toWord <+: (List.replicate K a.toWord).flatten := by
    simpa only [hU] using hprefix
  have hrot := prefix_rotated_period_after_cut a.toWord U a.toWord K hcut
  have heq : a.toWord.rotate U.length = a.toWord :=
    (eq_of_equal_length_periodic_prefixes a.toWord (a.toWord.rotate U.length)
      a.toWord 1 K (by simpa only [List.replicate_one, List.flatten_singleton] using
        List.prefix_refl a.toWord) hrot (by rw [List.length_rotate]) le_rfl).symm
  have hmod : U.length % a.toWord.length = 0 := by
    by_contra hne
    exact ha.not_rotate_eq_self_of_pos_of_lt (U.length % a.toWord.length)
      (by omega) (Nat.mod_lt _ hapos) ((List.rotate_mod _ _).trans heq)
  have hCmod : C.toWord.length % a.toWord.length = 0 := by
    rw [← hU, List.length_append, Nat.add_mod, hmod, Nat.mod_self]
    rfl
  obtain ⟨q, p, _, hpshort, hCword⟩ := PowerRemainder.exists_of_prefix_power
    a.toWord C.toWord hane K hprefix
  have hlength := congrArg List.length hCword
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlength
  have hpmod : C.toWord.length % a.toWord.length = p.length := by
    rw [hlength, Nat.add_mod]
    simp only [Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
      Nat.mod_eq_of_lt hpshort]
  have hpzero : p = [] := List.length_eq_zero_iff.mp (by omega)
  have hpow : a ^ q = C := by
    have hword : C.toWord = (List.replicate q a.toWord).flatten := by
      simpa only [hpzero, List.append_nil] using hCword
    simpa only [← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      (congrArg FreeGroup.mk hword).symm
  have hq := hC.exponent_eq_one hpow
  simpa only [hq, pow_one] using hpow.symm

/-- Two copies following a proper internal cut of a long fractional period
force that cut to end at a whole small period. The wrapping case would fix a
proper positive rotation of the small primitive word. -/
theorem period_isSuffix_of_internal_cut_followed_by_two_copies {m : ℕ}
    (a B : FreeGroup (Fin m)) (ha : IsPrimitive a) (H : ℕ)
    (hBa : B.toWord <+: (List.replicate H a.toWord).flatten)
    (hBlong : 2 * a.toWord.length ≤ B.toWord.length)
    (T : List (Fin m × Bool)) (hTne : T ≠ []) (hTB : T <+: B.toWord)
    (hTshort : T.length < B.toWord.length) (J : ℕ)
    (hpattern : T ++ (List.replicate 2 a.toWord).flatten <+:
      (List.replicate J B.toWord).flatten) : a.toWord <:+ T := by
  have hane : a.toWord ≠ [] := fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  have hapos := List.length_pos_iff.mpr hane
  have hfix (Q : List (Fin m × Bool))
      (hQ : Q ++ a.toWord <+: (List.replicate H a.toWord).flatten) :
      a.toWord.rotate Q.length = a.toWord := by
    have hrot := prefix_rotated_period_after_cut a.toWord Q a.toWord H hQ
    exact (eq_of_equal_length_periodic_prefixes a.toWord (a.toWord.rotate Q.length)
      a.toWord 1 H (by simpa only [List.replicate_one, List.flatten_singleton] using
        List.prefix_refl a.toWord) hrot (by rw [List.length_rotate]) le_rfl).symm
  have hroot (j : ℕ) : B.toWord <+: (List.replicate (j + 1) B.toWord).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix B.toWord (show 1 ≤ j + 1 by omega)
  have hpat : T ++ a.toWord ++ a.toWord <+: (List.replicate J B.toWord).flatten := by
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc] using hpattern
  by_cases hbefore : T.length + a.toWord.length ≤ B.toWord.length
  · have hTA : T ++ a.toWord <+: (List.replicate J B.toWord).flatten :=
      (List.prefix_append _ _).trans hpat
    have hfirst : T ++ a.toWord <+: B.toWord :=
      List.prefix_of_prefix_length_le
        (hTA.trans (flatten_replicate_prefix B.toWord (Nat.le_succ J))) (hroot J)
        (by simpa only [List.length_append] using hbefore)
    have hrotate := hfix T (hfirst.trans hBa)
    have hmod : T.length % a.toWord.length = 0 := by
      by_contra hnonzero
      exact ha.not_rotate_eq_self_of_pos_of_lt (T.length % a.toWord.length)
        (by omega) (Nat.mod_lt _ hapos) ((List.rotate_mod _ _).trans hrotate)
    obtain ⟨q, p, _, hpshort, hword⟩ := PowerRemainder.exists_of_prefix_power a.toWord T hane
      H (hTB.trans hBa)
    have hlength := congrArg List.length hword
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlength
    have hpmod : T.length % a.toWord.length = p.length := by
      rw [hlength, Nat.add_mod]
      simp only [Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
        Nat.mod_eq_of_lt hpshort]
    have hpzero : p = [] := List.length_eq_zero_iff.mp (by omega)
    have hq : 1 ≤ q := by
      by_contra hqzero
      have hz : q = 0 := by omega
      apply hTne
      simp only [hword, hz, hpzero, List.replicate_zero, List.flatten_nil, List.append_nil]
    have hrep : (List.replicate q a.toWord).flatten =
        (List.replicate (q - 1) a.toWord).flatten ++ a.toWord := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega]
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    refine ⟨(List.replicate (q - 1) a.toWord).flatten, ?_⟩
    rw [hword, hpzero, List.append_nil, hrep]
  · have hgap : 0 < B.toWord.length - T.length := by omega
    have hgapshort : B.toWord.length - T.length < a.toWord.length := by omega
    have hJ : 1 ≤ J := by
      by_contra hjzero
      have hz : J = 0 := by omega
      have hlen := hpat.length_le
      simp only [hz, List.replicate_zero, List.flatten_nil, List.length_nil,
        List.length_append] at hlen
      omega
    have hrep : (List.replicate J B.toWord).flatten =
        B.toWord ++ (List.replicate (J - 1) B.toWord).flatten := by
      conv_lhs => rw [show J = (J - 1) + 1 by omega]
      rw [List.replicate_succ, List.flatten_cons]
    have hdrop := hpat.drop B.toWord.length
    have hTdrop : T.drop B.toWord.length = [] := List.drop_eq_nil_of_le hTshort.le
    have hzero : B.toWord.length - (T.length + a.toWord.length) = 0 := by omega
    simp only [hrep, List.drop_append, List.length_append,
      hTdrop, hzero, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append] at hdrop
    let Q := a.toWord.drop (B.toWord.length - T.length)
    have hQlen : Q.length = a.toWord.length - (B.toWord.length - T.length) := by
      simp only [Q, List.length_drop]
    have hQpre : Q ++ a.toWord <+: B.toWord :=
      List.prefix_of_prefix_length_le
        (hdrop.trans (flatten_replicate_prefix B.toWord (Nat.le_succ (J - 1)))) (hroot (J - 1))
        (by simp only [List.length_append]; omega)
    exact False.elim (ha.not_rotate_eq_self_of_pos_of_lt Q.length (by omega) (by omega)
      (hfix Q (hQpre.trans hBa)))

end ART

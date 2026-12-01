/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Relators.Basic
public import LeanPool.BurnsideX.ART.FiniteStages
public import LeanPool.BurnsideX.ART.Word.RotationPowers
public import LeanPool.BurnsideX.ART.Word.Inverse

/-!
# CyclicWords

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A primitive period repeated fifteen times is shorter than the finite cyclic
word containing it. Only the deferred occurrence characterization is used. -/
theorem length_lt_of_isCyclicPowerSubword {m : ℕ} {a b : FreeGroup (Fin m)}
    (hb : IsPrimitive b) (hba : IsCyclicPowerSubword b a) :
    b.toWord.length < a.toWord.length := by
  obtain ⟨i, hsub⟩ := (isCyclicPowerSubword_iff b a).mp hba
  have hlen := hsub.length_le
  simp only [List.length_rotate, List.length_flatten, List.map_replicate,
    List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hlen
  have hpos : 0 < b.toWord.length := List.length_pos_iff.mpr
    (fun h => hb.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  omega

/-- A fixed cyclic word has finitely many primitive periods whose fifteenth
powers occur in it, by the existing bounded-length finiteness theorem. -/
theorem finite_cyclicPowerSubwords {m : ℕ} (a : FreeGroup (Fin m)) :
    {b | IsPrimitive b ∧ IsCyclicPowerSubword b a}.Finite := by
  apply (finite_freeGroup_length_le (α := Fin m) a.toWord.length).subset
  intro b hb
  exact (length_lt_of_isCyclicPowerSubword hb.1 hb.2).le

/-- Every cyclic power occurrence lies in two consecutive copies of its
ambient finite word. -/
theorem IsCyclicPowerSubword.power_isInfix_double {m : ℕ}
    {a b : FreeGroup (Fin m)} (hba : IsCyclicPowerSubword b a) :
    (List.replicate 15 b.toWord).flatten <:+: a.toWord ++ a.toWord := by
  obtain ⟨i, hsub⟩ := (isCyclicPowerSubword_iff b a).mp hba
  let P := a.toWord.take (i % a.toWord.length)
  let Q := a.toWord.drop (i % a.toWord.length)
  have hdecomp : P ++ Q = a.toWord := List.take_append_drop _ _
  have hrot : a.toWord.rotate i = Q ++ P := List.rotate_eq_drop_append_take_mod
  have hrotinfix : a.toWord.rotate i <:+: a.toWord ++ a.toWord := by
    refine ⟨P, Q, ?_⟩
    rw [hrot]
    calc
      _ = (P ++ Q) ++ (P ++ Q) := by simp only [List.append_assoc]
      _ = _ := by rw [hdecomp]
  exact hsub.trans hrotinfix

/-- A cyclic occurrence in one word transfers through fifteen literal copies
of that ambient word, without assumptions on the larger raw word. -/
theorem power_isInfix_word_of_isCyclicPowerSubword {m : ℕ}
    {a b : FreeGroup (Fin m)} {W : List (Fin m × Bool)} (hba : IsCyclicPowerSubword b a)
    (ha : (List.replicate 15 a.toWord).flatten <:+: W) :
    (List.replicate 15 b.toWord).flatten <:+: W := by
  have htwo : a.toWord ++ a.toWord <+: (List.replicate 15 a.toWord).flatten := by
    have heq : (List.replicate 2 a.toWord).flatten = a.toWord ++ a.toWord := by
      simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    have hp := flatten_replicate_prefix a.toWord (show 2 ≤ 15 by omega)
    rw [heq] at hp
    exact hp
  exact (hba.power_isInfix_double.trans htwo.isInfix).trans ha

/-- Group-word specialization of the raw cyclic-occurrence transfer. -/
theorem power_isInfix_of_isCyclicPowerSubword {m : ℕ}
    {a b A : FreeGroup (Fin m)} (hba : IsCyclicPowerSubword b a)
    (ha : (List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    (List.replicate 15 b.toWord).flatten <:+: A.toWord :=
  power_isInfix_word_of_isCyclicPowerSubword hba ha

/-- A cyclic power subword of a cyclic power subword is still a cyclic power
subword of the original finite word. -/
theorem IsCyclicPowerSubword.trans {m : ℕ} {a b c : FreeGroup (Fin m)}
    (hcb : IsCyclicPowerSubword c b) (hba : IsCyclicPowerSubword b a) :
    IsCyclicPowerSubword c a := by
  obtain ⟨i, hocc⟩ := (isCyclicPowerSubword_iff b a).mp hba
  exact (isCyclicPowerSubword_iff c a).mpr
    ⟨i, power_isInfix_word_of_isCyclicPowerSubword hcb hocc⟩

/-- Inverting both the period and the ambient word preserves a cyclic power
occurrence, with the rotation phase reversed explicitly. -/
theorem IsCyclicPowerSubword.inv {m : ℕ} {a b : FreeGroup (Fin m)}
    (hba : IsCyclicPowerSubword b a) : IsCyclicPowerSubword b⁻¹ a⁻¹ := by
  obtain ⟨i, hocc⟩ := (isCyclicPowerSubword_iff b a).mp hba
  apply (isCyclicPowerSubword_iff b⁻¹ a⁻¹).mpr
  refine ⟨a.toWord.length - i % a.toWord.length, ?_⟩
  simpa only [invRev_flatten_replicate, invRev_rotate, FreeGroup.toWord_inv] using
    invRev_isInfix hocc

/-- A cyclic occurrence in a rotated cyclically reduced word is already a
cyclic occurrence in the original word. Only composition of list rotations is used. -/
theorem IsCyclicPowerSubword.of_rotate_ambient {m : ℕ} {a b : FreeGroup (Fin m)}
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord) (j : ℕ)
    (hba : IsCyclicPowerSubword b (FreeGroup.mk (a.toWord.rotate j))) :
    IsCyclicPowerSubword b a := by
  obtain ⟨i, hocc⟩ := (isCyclicPowerSubword_iff b (FreeGroup.mk (a.toWord.rotate j))).mp hba
  have hword : (FreeGroup.mk (a.toWord.rotate j)).toWord = a.toWord.rotate j := by
    rw [FreeGroup.toWord_mk, (cyclicallyReduced_rotate a.toWord hacyc j).isReduced.reduce_eq]
  rw [hword, List.rotate_rotate] at hocc
  exact (isCyclicPowerSubword_iff b a).mpr ⟨j + i, hocc⟩

/-- A factor of repeated b no longer than b fits inside one cyclic cut of b.
This keeps the occurrence's actual phase when transferring a shorter period. -/
theorem isCyclicPowerSubword_of_infix_repetitions {m : ℕ}
    {a b : FreeGroup (Fin m)} (N : ℕ)
    (hsub : (List.replicate 15 a.toWord).flatten <:+: (List.replicate N b.toWord).flatten)
    (hlen : (List.replicate 15 a.toWord).flatten.length ≤ b.toWord.length) :
    IsCyclicPowerSubword a b := by
  obtain ⟨P, Q, hcut, hpre⟩ := exists_cyclic_cut_of_replicate_infix b.toWord
    (List.replicate 15 a.toWord).flatten N hsub
  have hfirst : Q ++ P <+: (List.replicate (N + 1) (Q ++ P)).flatten := by
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using
      flatten_replicate_prefix (Q ++ P) (show 1 ≤ N + 1 by omega)
  have hsize : (List.replicate 15 a.toWord).flatten.length ≤ (Q ++ P).length := by
    simpa only [hcut, List.length_append, Nat.add_comm] using hlen
  have hfactor := List.prefix_of_prefix_length_le hpre hfirst hsize
  apply (isCyclicPowerSubword_iff a b).mpr
  refine ⟨P.length, ?_⟩
  rw [hcut, List.rotate_append_length_eq]
  exact hfactor.isInfix

/-- Extracting a positive power's base preserves a cyclic power occurrence. -/
theorem IsCyclicPowerSubword.of_pow {m : ℕ} {a b : FreeGroup (Fin m)}
    {k : ℕ} (hsub : IsCyclicPowerSubword (b ^ k) a)
    (hbcyc : FreeGroup.IsCyclicallyReduced b.toWord) (hk : 0 < k) :
    IsCyclicPowerSubword b a := by
  obtain ⟨i, hocc⟩ := (isCyclicPowerSubword_iff (b ^ k) a).mp hsub
  rw [flatten_replicate_word_pow b hbcyc k 15] at hocc
  exact (isCyclicPowerSubword_iff b a).mpr
    ⟨i, (flatten_replicate_prefix b.toWord (show 15 ≤ k * 15 by omega)).isInfix.trans hocc⟩

/-- Any nonempty cyclic period has a primitive cyclic subperiod at the same
occurrence, by the proved primitive-root extraction theorem. -/
theorem exists_primitive_cyclicPowerSubword {m : ℕ} {a d : FreeGroup (Fin m)}
    (hd : d ≠ 1) (hdcyc : FreeGroup.IsCyclicallyReduced d.toWord)
    (hsub : IsCyclicPowerSubword d a) :
    ∃ b : FreeGroup (Fin m), IsPrimitive b ∧ FreeGroup.IsCyclicallyReduced b.toWord ∧
      IsCyclicPowerSubword b a := by
  obtain ⟨b, k, hb, hk, hroot⟩ := exists_primitive_root d hd
  have hbcyc := cyclicallyReduced_of_pow b k hk (hroot ▸ hdcyc)
  rw [hroot] at hsub
  exact ⟨b, hb, hbcyc, hsub.of_pow hbcyc hk⟩

/-- A primitive period whose fifteenth power occurs in a canonical word is
cyclically canonical when its n-th power has not appeared through that rank. -/
theorem isCyclicallyCanonical_of_power_occurrence {m n i : ℕ}
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ j ≤ i, relators n j))
    (hocc : ∃ A ∈ canonicalWords n i,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    IsCyclicallyCanonical n i a := by
  obtain ⟨A, hA, hsub⟩ := hocc
  have htwo : a.toWord ++ a.toWord <+: (List.replicate 15 a.toWord).flatten := by
    have heq : (List.replicate 2 a.toWord).flatten = a.toWord ++ a.toWord := by
      simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    have hp := flatten_replicate_prefix a.toWord (show 2 ≤ 15 by omega)
    rw [heq] at hp
    exact hp
  have hcyc := cyclicallyReduced_of_repeated_infix _ _ FreeGroup.isReduced_toWord
    (htwo.isInfix.trans hsub)
  by_cases hi : i = 0
  · subst i
    exact (isCyclicallyCanonical_zero_iff n a).mpr hcyc
  · apply (isCyclicallyCanonical_pos_iff n i (by omega) a).mpr
    exact ⟨hcyc, ⟨A, hA, hsub⟩, a, 1, ha, by omega, (pow_one a).symm, hnot⟩

/-- A primitive cyclic subperiod inherits cyclic canonicality whenever its
n-th power is absent from the earlier relator union. -/
theorem IsCyclicallyCanonical.subperiod {m n i : ℕ} {a b : FreeGroup (Fin m)}
    (ha : IsCyclicallyCanonical n i a) (hb : IsPrimitive b)
    (hsub : IsCyclicPowerSubword b a) (hnot : b ^ n ∉ (⋃ j ≤ i, relators n j)) :
    IsCyclicallyCanonical n i b := by
  by_cases hi : i = 0
  · subst i
    obtain ⟨k, hocc⟩ := (isCyclicPowerSubword_iff b a).mp hsub
    have hrotcyc := cyclicallyReduced_rotate a.toWord ha.cyclicallyReduced k
    have htwo : b.toWord ++ b.toWord <+: (List.replicate 15 b.toWord).flatten := by
      have heq : (List.replicate 2 b.toWord).flatten = b.toWord ++ b.toWord := by
        simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
          List.flatten_nil, List.append_nil]
      have hp := flatten_replicate_prefix b.toWord (show 2 ≤ 15 by omega)
      rw [heq] at hp
      exact hp
    exact (isCyclicallyCanonical_zero_iff n b).mpr
      (cyclicallyReduced_of_repeated_infix _ _ hrotcyc.isReduced (htwo.isInfix.trans hocc))
  · obtain ⟨_, ⟨A, hA, hocc⟩, _⟩ := (isCyclicallyCanonical_pos_iff n i (by omega) a).mp ha
    exact isCyclicallyCanonical_of_power_occurrence b hb hnot
      ⟨A, hA, power_isInfix_of_isCyclicPowerSubword hsub hocc⟩

/-- Persistent literal powers give cyclic canonicality through the deferred
rank-specific characterizations. The period is cyclically reduced because two
copies occur in a reduced canonical word; no additional Basic rule is needed. -/
theorem isCyclicallyCanonical_of_persistent_power {m : ℕ} (n : ℕ)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnever : ∀ r, a ^ n ∉ relators n r)
    (hocc : ∀ i, ∃ A ∈ canonicalWords n i,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    ∀ i, IsCyclicallyCanonical n i a := by
  obtain ⟨A, _, hsub⟩ := hocc 0
  have htwo : a.toWord ++ a.toWord <+: (List.replicate 15 a.toWord).flatten := by
    have heq : (List.replicate 2 a.toWord).flatten = a.toWord ++ a.toWord := by
      simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    have hp := flatten_replicate_prefix a.toWord (show 2 ≤ 15 by omega)
    rw [heq] at hp
    exact hp
  have hcyc := cyclicallyReduced_of_repeated_infix _ _ FreeGroup.isReduced_toWord
    (htwo.isInfix.trans hsub)
  intro i
  cases i with
  | zero => exact (isCyclicallyCanonical_zero_iff n a).mpr hcyc
  | succ i =>
    apply (isCyclicallyCanonical_pos_iff n (i + 1) (by omega) a).mpr
    refine ⟨hcyc, hocc (i + 1), a, 1, ha, by omega, (pow_one a).symm, ?_⟩
    intro hearly
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hearly
    obtain ⟨_, haj⟩ := Set.mem_iUnion.mp hj
    exact hnever j haj

/-- The earlier-period introduction rule follows from the full higher-rank
membership characterization; no separate Basic obligation is required. -/
theorem pow_mem_relators_of_earlier_periods {m : ℕ} (n R : ℕ) (hR : 3 ≤ R)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (R - 1) (a ^ n))
    (hperiods : ∀ b, IsPrimitive b → IsCyclicPowerSubword b a →
      ∃ r < R, b ^ n ∈ relators n r) :
    a ^ n ∈ relators n R := by
  have hn : 0 < n := by
    by_contra hn
    have hnzero : n = 0 := by omega
    exact hcan.ne_one (by omega) (by rw [hnzero, pow_zero])
  apply (mem_relators_ge_three_iff n R hn hR (a ^ n)).mpr
  refine ⟨a, ha, rfl, hcan, ?_⟩
  intro b hb _ hba
  obtain ⟨r, hr, hbrel⟩ := hperiods b hb hba
  exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨by omega, hbrel⟩⟩

end BurnsideX.Proof

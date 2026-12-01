/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicSharpOverlap
public import LeanPool.BurnsideX.ART.Word.FineFractionalPeriods
public import LeanPool.BurnsideX.Proof.Turns.EndpointFreeness
public import LeanPool.BurnsideX.ART.Word.PartialCancellation
public import LeanPool.BurnsideX.Proof.Turns.InversePeriodPhase

/-! # The exceptional overlap of fifteen copies with another current period

Fine--Wilf and same-rank non-nesting leave a very small interval for the
containing period: strictly between fourteen and fifteen marker lengths.
This is the first assertion of the paper's tiny-occurrence preparation.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If a common aligned current-rank fraction contains fifteen copies of
one of two distinct roots, the other root has between fourteen and fifteen
of those lengths. The whole common fraction has fewer than sixteen copies. -/
theorem rank_tiny_period_overlap_lengths {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hne : a ≠ b)
    (u : List (Fin m × Bool)) (H K : ℕ)
    (hua : u <+: (List.replicate H a.toWord).flatten)
    (hub : u <+: (List.replicate K b.toWord).flatten)
    (hlong : 15 * a.toWord.length ≤ u.length) :
    14 * a.toWord.length < b.toWord.length ∧
      b.toWord.length < 15 * a.toWord.length ∧ u.length < 16 * a.toWord.length := by
  have haprop := root_properties_of_pow_mem_relators n r hn hr a ha
  have hbprop := root_properties_of_pow_mem_relators n r hn hr b hb
  have hpre : (List.replicate 15 a.toWord).flatten <+: u := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix a.toWord (le_max_left 15 H))
      (hua.trans (flatten_replicate_prefix a.toWord (le_max_right 15 H)))
    simpa only [PowerRemainder.length_flatten_replicate] using hlong
  have hshortb := relator_root_length_lt_fifteen_of_fifteen_power_infix hn hr
    a b ha hb K (hpre.trans hub).isInfix
  have hpa : u <+: (a ^ (H + K + 1)).toWord := by
    rw [word_pow_of_cyclicallyReduced a haprop.2]
    exact hua.trans (flatten_replicate_prefix a.toWord (by omega))
  have hpb : u <+: (b ^ (H + K + 1)).toWord := by
    rw [word_pow_of_cyclicallyReduced b hbprop.2]
    exact hub.trans (flatten_replicate_prefix b.toWord (by omega))
  have hcommon := common_prefix_length_lt_of_distinct_primitives a b haprop.1 hbprop.1
    haprop.2 hbprop.2 hne (H + K + 1) (by omega) u hpa hpb
  have hsum : u.length < a.toWord.length + b.toWord.length :=
    hcommon.trans_le (Nat.sub_le _ _)
  exact ⟨by omega, hshortb, by omega⟩

/-- The exceptional aligned root is a proper fractional fifteenth copy:
fourteen full marker periods and one nonempty proper prefix. Any displayed
marker exponent at least fifteen is therefore exactly fifteen. -/
theorem rank_tiny_period_overlap_form {m : ℕ} (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hne : a ≠ b)
    (k K : ℕ) (hk : 15 ≤ k) (a₀ : List (Fin m × Bool)) (ha₀ : a₀ <+: a.toWord)
    (hub : (List.replicate k a.toWord).flatten ++ a₀ <+:
      (List.replicate K b.toWord).flatten) :
    k = 15 ∧ ∃ t : List (Fin m × Bool), t ≠ [] ∧ t <+: a.toWord ∧
      t.length < a.toWord.length ∧ b.toWord = (List.replicate 14 a.toWord).flatten ++ t := by
  let u := (List.replicate k a.toWord).flatten ++ a₀
  have hua : u <+: (List.replicate (k + 1) a.toWord).flatten := by
    rw [List.replicate_add, List.flatten_append,
      List.replicate_one, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr ha₀
  have hulen : u.length = k * a.toWord.length + a₀.length := by
    simp only [u, List.length_append, PowerRemainder.length_flatten_replicate]
  have hlong : 15 * a.toWord.length ≤ u.length := by
    have hmul := Nat.mul_le_mul_right a.toWord.length hk
    omega
  obtain ⟨hlow, hhigh, hushort⟩ := rank_tiny_period_overlap_lengths n r hn hr a b ha hb hne
    u (k + 1) K hua hub hlong
  have hk15 : k = 15 := by
    by_contra hneq
    have hmul := Nat.mul_le_mul_right a.toWord.length (show 16 ≤ k by omega)
    omega
  have hK : 1 ≤ K := by
    by_contra hzero
    have hsize := hub.length_le
    have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun hz =>
      (root_properties_of_pow_mem_relators n r hn hr a ha).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz))
    have hz : K = 0 := by omega
    simp only [hz, List.replicate_zero, List.flatten_nil, List.length_nil,
      List.length_append, PowerRemainder.length_flatten_replicate] at hsize
    omega
  have hbpre : b.toWord <+: (List.replicate K b.toWord).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      (flatten_replicate_prefix b.toWord hK)
  have hmarker : (List.replicate 15 a.toWord).flatten <+: u := by
    dsimp only [u]
    rw [hk15]
    exact List.prefix_append _ _
  have hbmarker : b.toWord <+: (List.replicate 15 a.toWord).flatten :=
    List.prefix_of_prefix_length_le hbpre (hmarker.trans hub) (by
      simpa only [PowerRemainder.length_flatten_replicate] using hhigh.le)
  have hfourteen : (List.replicate 14 a.toWord).flatten <+: b.toWord :=
    List.prefix_of_prefix_length_le
      (flatten_replicate_prefix a.toWord (by omega : 14 ≤ 15)) hbmarker (by
        simpa only [PowerRemainder.length_flatten_replicate] using hlow.le)
  obtain ⟨t, ht⟩ := hfourteen
  obtain ⟨rest, hrest⟩ := hbmarker
  have htpre : t <+: a.toWord := by
    refine ⟨rest, ?_⟩
    apply List.append_cancel_left (as := (List.replicate 14 a.toWord).flatten)
    rw [← List.append_assoc, ht, hrest]
    simp only [show 15 = 14 + 1 from rfl, List.replicate_add, List.flatten_append,
      List.replicate_one, List.flatten_singleton]
  have hlength := congrArg List.length ht
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlength
  refine ⟨hk15, t, ?_, htpre, by omega, ht.symm⟩
  intro hz
  simp only [hz, List.length_nil, Nat.add_zero] at hlength
  omega

/-- A primitive absent period starting with fifteen current copies can be
followed by two more small copies inside a current fraction only when it
ends in a whole small period. This is the literal suffix used in the
maximal-occurrence contradiction of tiny-occurrence preparation. -/
theorem rank_tiny_period_followed_by_two_copies_forces_suffix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a C b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hC : IsPrimitive C) (hCcyc : FreeGroup.IsCyclicallyReduced C.toWord)
    (hCnot : C ^ n ∉ (⋃ i ≤ r, relators n i))
    (hprefix : (List.replicate 15 a.toWord).flatten <+: C.toWord)
    (hb : b ^ n ∈ relators n r) (K : ℕ)
    (hwhole : C.toWord ++ (List.replicate 2 a.toWord).flatten <:+:
      (List.replicate K b.toWord).flatten) : a.toWord <:+ C.toWord := by
  let S := C.toWord ++ (List.replicate 2 a.toWord).flatten
  obtain ⟨B, J, hB, _hBlen, hS⟩ := exists_aligned_rank_period m n hm hn hbound r hr
    hprev b hb S K hwhole
  have haprop := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  have hane : a.toWord ≠ [] := fun hz => haprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  have hapos := List.length_pos_iff.mpr hane
  have hCpre : C.toWord <+: (List.replicate J B.toWord).flatten :=
    (List.prefix_append _ _).trans hS
  by_cases hsame : a = B
  · have hCne : C ≠ a := by
      intro heq
      apply hCnot
      exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨le_rfl, by simpa only [heq] using ha⟩⟩
    have htwo : (List.replicate 2 a.toWord).flatten <+: C.toWord :=
      (flatten_replicate_prefix a.toWord (show 2 ≤ 15 by omega)).trans hprefix
    have hSC : S <+: (List.replicate 2 C.toWord).flatten := by
      simpa only [S, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil] using (List.prefix_append_right_inj C.toWord).mpr htwo
    have hpC : S <+: (C ^ (J + 3)).toWord := by
      rw [word_pow_of_cyclicallyReduced C hCcyc]
      exact hSC.trans (flatten_replicate_prefix C.toWord (by omega))
    have hpa : S <+: (a ^ (J + 3)).toWord := by
      rw [word_pow_of_cyclicallyReduced a haprop.2]
      have hSa : S <+: (List.replicate J a.toWord).flatten := by
        simpa only [← hsame] using hS
      exact hSa.trans (flatten_replicate_prefix a.toWord (by omega))
    have hbad := common_prefix_length_lt_of_distinct_primitives C a hC haprop.1 hCcyc
      haprop.2 hCne (J + 3) (by omega) S hpC hpa
    have hsum := hbad.trans_le (Nat.sub_le _ _)
    simp only [S, List.length_append, PowerRemainder.length_flatten_replicate] at hsum
    omega
  · have hmarker : (List.replicate 15 a.toWord).flatten <+: (List.replicate J B.toWord).flatten :=
      hprefix.trans hCpre
    obtain ⟨_, t₀, _, ht₀, _, hBword⟩ := rank_tiny_period_overlap_form n r (by omega) hr
      a B ha hB hsame 15 J le_rfl [] List.nil_prefix (by simpa only [List.append_nil] using hmarker)
    have hBa : B.toWord <+: (List.replicate 15 a.toWord).flatten := by
      rw [hBword, show 15 = 14 + 1 from rfl, List.replicate_add, List.flatten_append,
        List.replicate_one, List.flatten_singleton]
      exact (List.prefix_append_right_inj _).mpr ht₀
    have hBlong : 2 * a.toWord.length ≤ B.toWord.length := by
      have hlen := congrArg List.length hBword
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
      omega
    have hBne : B.toWord ≠ [] := fun hz =>
      (root_properties_of_pow_mem_relators n r (by omega) hr B hB).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz)
    obtain ⟨q, t, ht, htshort, hCword⟩ := PowerRemainder.exists_of_prefix_power
      B.toWord C.toWord hBne J hCpre
    have htne : t ≠ [] := by
      intro hz
      have hCword' : C.toWord = (List.replicate q B.toWord).flatten := by
        simpa only [hz, List.append_nil] using hCword
      have hpow : B ^ q = C := by
        simpa only [← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
          (congrArg FreeGroup.mk hCword').symm
      have hq := hC.exponent_eq_one hpow
      have hCB : C = B := by simpa only [hq, pow_one] using hpow.symm
      apply hCnot
      exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨le_rfl, by simpa only [hCB] using hB⟩⟩
    have hqlength := congrArg List.length hCword
    have hsize := hCpre.length_le
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hqlength hsize
    have hqJ : q ≤ J := le_of_mul_le_mul_right
      (by omega : q * B.toWord.length ≤ J * B.toWord.length) (List.length_pos_iff.mpr hBne)
    have htail : t ++ (List.replicate 2 a.toWord).flatten <+:
        (List.replicate (J - q) B.toWord).flatten := by
      have h := hS
      change C.toWord ++ (List.replicate 2 a.toWord).flatten <+: _ at h
      rw [hCword, List.append_assoc,
        show J = q + (J - q) by omega, List.replicate_add, List.flatten_append] at h
      exact (List.prefix_append_right_inj _).mp h
    have hsuffix := period_isSuffix_of_internal_cut_followed_by_two_copies a B haprop.1
      15 hBa hBlong t htne ht htshort (J - q) htail
    exact hsuffix.trans ⟨(List.replicate q B.toWord).flatten, hCword.symm⟩

/-- The endpoint exclusion needs only the actual free left boundary.
It also covers the case where the selected periodic prefix fills the whole
tested period: primitivity then rules out the suffix forced by an overlap. -/
theorem not_rank_fraction_infix_of_tiny_period_free_left_boundary (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a C b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hC : IsPrimitive C) (hCcyc : FreeGroup.IsCyclicallyReduced C.toWord)
    (hCnot : C ^ n ∉ (⋃ i ≤ r, relators n i))
    (w M : List (Fin m × Bool)) (H : ℕ)
    (hw : w <+: (List.replicate H a.toWord).flatten)
    (hlong : 15 * a.toWord.length ≤ w.length) (hCword : C.toWord = w ++ M)
    (hfree : FreeGroup.IsReduced (M ++ a⁻¹.toWord))
    (hb : b ^ n ∈ relators n r) (K : ℕ) :
    ¬C.toWord ++ (List.replicate 2 a.toWord).flatten <:+:
      (List.replicate K b.toWord).flatten := by
  intro hwhole
  have haprop := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  have hmarker : (List.replicate 15 a.toWord).flatten <+: w := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix a.toWord (le_max_left 15 H))
      (hw.trans (flatten_replicate_prefix a.toWord (le_max_right 15 H)))
    simpa only [PowerRemainder.length_flatten_replicate] using hlong
  have hprefix : (List.replicate 15 a.toWord).flatten <+: C.toWord :=
    hmarker.trans ⟨M, hCword.symm⟩
  have hasuffix := rank_tiny_period_followed_by_two_copies_forces_suffix m n hm hn hbound
    r hr hprev a C b ha hC hCcyc hCnot hprefix hb K hwhole
  by_cases hM : M = []
  · have hCpre : C.toWord <+: (List.replicate H a.toWord).flatten := by
      simpa only [hCword, hM, List.append_nil] using hw
    have hCa := primitive_eq_of_periodic_prefix_of_period_suffix a C haprop.1 hC H hCpre hasuffix
    apply hCnot
    exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨le_rfl, by simpa only [hCa] using ha⟩⟩
  · exact not_isReduced_append_inv_of_common_suffix a M C.toWord hM haprop.1.ne_one
      ⟨w, hCword.symm⟩ hasuffix hfree

end BurnsideX.Proof

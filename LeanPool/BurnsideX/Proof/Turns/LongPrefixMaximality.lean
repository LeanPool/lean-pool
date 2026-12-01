/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LocalMaximality
public import LeanPool.BurnsideX.Proof.Turns.Maximal
public import LeanPool.BurnsideX.ART.Word.PeriodGluing

/-! # A long initial part retains the same maximal left endpoint -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A sixteen-period initial part of a maximal occurrence cannot gain a
left extension at the same preceding letter. Gluing that extension to the
original suffix would contradict the original maximality. -/
theorem IsMaximalRankOccurrence.not_extend_left_long_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L u R v : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten) (hprefix : v <+: u)
    (hlong : 16 * a.toWord.length ≤ v.length)
    (c : Fin m × Bool) (L' : List (Fin m × Bool)) (hL : L = L' ++ [c])
    (b : FreeGroup (Fin m)) (J : ℕ) (hb : b ^ n ∈ relators n r)
    (hcv : c :: v <+: (List.replicate J b.toWord).flatten) : False := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hv := hprefix.trans hu
  have hvin : v <:+: (List.replicate J b.toWord).flatten :=
    (show v <:+: c :: v from ⟨[c], [], by
      simp only [List.append_nil, List.singleton_append]⟩).trans hcv.isInfix
  have hblen := rank_period_length_eq_of_long_overlap m n hm hn hbound r hr hprev
    a b ha hb v K J hv hvin hlong
  obtain ⟨t, ht⟩ := hprefix
  have hfirst : List.HasPeriod ([c] ++ v) b.toWord.length := by
    simpa only [List.singleton_append] using
      (hasPeriod_flatten_replicate b.toWord J).infix hcv.isInfix
  have hsecond : List.HasPeriod (v ++ t) b.toWord.length := by
    simpa only [ht, hblen] using (hasPeriod_flatten_replicate a.toWord K).infix hu.isInfix
  have hall := hasPeriod_append_of_overlap [c] v t b.toWord.length hfirst hsecond (by omega)
  have hbpos : 0 < b.toWord.length := by omega
  have hJ : 1 ≤ J := by
    by_contra hz
    have hzero : J = 0 := by omega
    have hsize := hcv.length_le
    simp only [hzero, List.replicate_zero, List.flatten_nil, List.length_nil,
      List.length_cons] at hsize
    omega
  have hbp : b.toWord <+: (List.replicate J b.toWord).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix b.toWord hJ
  have hbv : b.toWord <+: c :: v := List.prefix_of_prefix_length_le hbp hcv
    (by simp only [List.length_cons]; omega)
  have hcvu : c :: v <+: c :: u :=
    ⟨t, by simpa only [List.cons_append] using congrArg (List.cons c) ht⟩
  obtain ⟨M, hperiod⟩ := exists_replicate_prefix_of_hasPeriod b.toWord (c :: u)
    (List.length_pos_iff.mp hbpos) (hbv.trans hcvu) (by
      simpa only [List.singleton_append, List.cons_append, List.nil_append, ht] using hall)
  exact hmax.not_extend_left b M hb c hperiod L' hL

/-- Extending a long initial part in a new ambient word keeps the original
left context and aligned root. Only the right endpoint may move. -/
theorem exists_maximal_rank_occurrence_of_long_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L u R v S : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten) (hprefix : v <+: u)
    (hlong : 16 * a.toWord.length ≤ v.length) (hwordB : B.toWord = L ++ v ++ S) :
    ∃ w T : List (Fin m × Bool), ∃ J : ℕ,
      IsMaximalRankOccurrence n r B L w T ∧
        w <+: (List.replicate J a.toWord).flatten ∧ v <+: w := by
  have hv := hprefix.trans hu
  obtain ⟨L', w, T, hnew, hstart, hend⟩ :=
    exists_maximalRankOccurrence_containing n r hr B L v S hwordB ⟨a, K, ha, hv⟩
  have hnewword := ((isMaximalRankOccurrence_iff n r B L' w T).mp hnew).2.1
  obtain ⟨s, t, hL, _, hw⟩ := exists_pieces_of_literal_interval_containment
    B.toWord L v S L' w T hwordB hnewword hstart hend
  obtain ⟨b, J, hb, hperiod⟩ :=
    ((isMaximalRankOccurrence_iff n r B L' w T).mp hnew).2.2.1
  have hs : s = [] := by
    by_contra hne
    obtain ⟨s₀, c, hsword⟩ : ∃ s₀ : List (Fin m × Bool), ∃ c, s = s₀ ++ [c] := by
      induction s using List.reverseRecOn with
      | nil => exact False.elim (hne rfl)
      | append_singleton s c _ => exact ⟨s, c, rfl⟩
    have hcv : c :: v <:+: w := ⟨s₀, t, by
      simp only [hw, hsword, List.append_assoc, List.singleton_append]⟩
    obtain ⟨b', J', hb', _, hcvPeriod⟩ := exists_aligned_rank_period
      m n hm hn hbound r hr hprev b hb (c :: v) J (hcv.trans hperiod.isInfix)
    exact hmax.not_extend_left_long_prefix m n hm hn hbound r hr hprev A L u R v
      a ha K hu hprefix hlong c (L' ++ s₀)
      (by simpa only [hsword, List.append_assoc] using hL) b' J' hb' hcvPeriod
  have hLL : L' = L := by simpa only [hs, List.append_nil] using hL.symm
  subst L'
  have hvw : v <+: w := ⟨t, by simpa only [hs, List.nil_append] using hw.symm⟩
  have hab := eq_of_aligned_rank_periods_long n r (by omega) hr a b ha hb v K J hv
    (hvw.trans hperiod) hlong
  subst b
  exact ⟨w, T, J, hnew, hperiod, hvw⟩

end BurnsideX.Proof

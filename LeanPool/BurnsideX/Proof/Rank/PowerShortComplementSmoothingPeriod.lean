/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyMarkInterface
public import LeanPool.BurnsideX.Proof.Turns.LocalMaximality
public import LeanPool.BurnsideX.Proof.Turns.ComplementReduced
public import LeanPool.BurnsideX.Proof.Turns.NearComplementLength
public import LeanPool.BurnsideX.ART.Word.PeriodCuts
public import LeanPool.BurnsideX.ART.Word.PeriodicTemplateUniqueness

/-! # The actual smoothing period of the same marked normalized turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual greedy threshold leaves fewer than 138 periods in the raw
complement. The two orientations use their literal deletion equations;
this says nothing about a normalization or an untouched tail. -/
theorem greedy_raw_complement_length_lt_138 {m n : ℕ}
    (hn : 138 ≤ n) (a : FreeGroup (Fin m))
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord) (hane : a.toWord ≠ [])
    (u : List (Fin m × Bool)) (J : ℕ)
    (hu : u <+: (List.replicate J a.toWord).flatten)
    (hlarge : ((n : ℚ) - 138) * a.toWord.length < (u.length : ℚ))
    (hupper : u.length < (n + 15) * a.toWord.length) :
    ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 138 * a.toWord.length := by
  have hlower : (n - 138) * a.toWord.length < u.length := by
    have hcast : ((n - 138 : ℕ) : ℚ) = (n : ℚ) - 138 := by
      rw [Nat.cast_sub hn]
      norm_num
    exact_mod_cast (by simpa only [Nat.cast_mul, hcast] using hlarge :
      (((n - 138) * a.toWord.length : ℕ) : ℚ) < u.length)
  by_cases hnegative : u.length ≤ n * a.toWord.length
  · have hlength := (complement_prefix_and_length a hacyc n u J hu hnegative
      ((a ^ n)⁻¹ * FreeGroup.mk u) rfl).2
    have hsplit : (n - 138) * a.toWord.length + 138 * a.toWord.length =
        n * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hn]
    omega
  · obtain ⟨_, _, hdelete, _⟩ := positive_complement_word_prefix_and_deletion
      a hacyc hane n J u hu (by omega) ((a ^ n)⁻¹ * FreeGroup.mk u) rfl
    have hlength := congrArg List.length hdelete
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlength
    rw [Nat.add_mul] at hupper
    have hbudget : 15 * a.toWord.length ≤ 138 * a.toWord.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- The actual short greedy mark is maximal in the cut one-period word
as well. Its nonempty tail is literally retained from the same containing
power, so its next-letter exclusion is inherited from the original mark.
This does not assert that the cut period itself is canonical. -/
theorem exists_maximal_short_greedy_period_prefix_with_tail (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (B A : FreeGroup (Fin m)) (hB : FreeGroup.IsCyclicallyReduced B.toWord)
    (X Y L u R : List (Fin m × Bool)) (N : ℕ) (a : FreeGroup (Fin m)) (J : ℕ)
    (hmark : RankGreedyPeriodicMarkHypotheses n r B A X Y L u R N a J)
    (cut : ℕ) (D : FreeGroup (Fin m))
    (hDsource : D = FreeGroup.mk (B.toWord.rotate cut))
    (hposition : L.length = X.length + cut) (hprefix : u <+: D.toWord)
    (htail : u.length < D.toWord.length) :
    ∃ tail : List (Fin m × Bool), D.toWord = u ++ tail ∧ tail ≠ [] ∧ D.toWord <:+ L ∧
      tail <+: R ∧
      IsMaximalRankOccurrence n (r + 1) D [] u tail := by
  have hword := ((isMaximalRankOccurrence_iff n (r + 1) A L u R).mp hmark.maximal).2.1
  obtain ⟨P, Q, hL, hR, hperiod⟩ := exists_pieces_of_literal_interval_containment
    A.toWord L u R X (List.replicate N B.toWord).flatten Y hword hmark.word
      (by have := hmark.second_start.1; omega)
      (by simpa only [PowerRemainder.length_flatten_replicate] using hmark.interior_end.le)
  have hcut : P.length = cut := by
    have hlen := congrArg List.length hL
    simp only [List.length_append] at hlen
    omega
  have hDword : D.toWord = B.toWord.rotate P.length := by
    rw [hDsource, FreeGroup.toWord_mk, (cyclicallyReduced_rotate B.toWord hB
        cut).isReduced.reduce_eq, hcut]
  have hDlen : D.toWord.length = B.toWord.length := by rw [hDword, List.length_rotate]
  have hPbounds : B.toWord.length ≤ P.length ∧ P.length < 2 * B.toWord.length := by
    have hlen := congrArg List.length hL
    have hlo := hmark.second_start.1
    have hhi := hmark.second_start.2
    simp only [List.length_append] at hlen
    omega
  have hBne : B.toWord ≠ [] := by
    intro hz
    simp only [hz, List.length_nil] at hDlen
    omega
  have hPprefix : P <+: (List.replicate N B.toWord).flatten :=
    ⟨u ++ Q, by simpa only [List.append_assoc] using hperiod.symm⟩
  obtain ⟨q, p, hp, hpshort, hPform⟩ :=
    PowerRemainder.exists_of_prefix_power B.toWord P hBne N hPprefix
  have hPlen : P.length = q * B.toWord.length + p.length := by
    rw [hPform, List.length_append, PowerRemainder.length_flatten_replicate]
  have hq : q = 1 := by
    have hlo : 1 ≤ q := by
      by_contra h
      have hzero : q = 0 := by omega
      simp only [hzero, Nat.zero_mul, Nat.zero_add] at hPlen
      omega
    have hhi : q ≤ 1 := by
      by_contra h
      have hmul := Nat.mul_le_mul_right B.toWord.length (show 2 ≤ q by omega)
      omega
    omega
  obtain ⟨s, hpsplit⟩ := hp
  have hPshort : P = B.toWord ++ p := by
    simpa only [hq, List.replicate_one, List.flatten_singleton] using hPform
  have hmod : P.length % B.toWord.length = p.length := by
    simp only [hq, Nat.one_mul] at hPlen
    rw [hPlen, Nat.add_mod]
    simp only [Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hpshort]
  have hDphase : D.toWord = s ++ p := by
    rw [hDword, ← List.rotate_mod B.toWord P.length, hmod, ← hpsplit,
      List.rotate_append_length_eq]
  have hprevious : D.toWord <:+ L := by
    refine ⟨X ++ p, ?_⟩
    rw [hL, hPshort, ← hpsplit, hDphase]
    simp only [List.append_assoc]
  have hremaining : D.toWord.length ≤ (u ++ Q).length := by
    have hlen := congrArg List.length hperiod
    have hbound := hmark.second_start.2
    have hN : 3 ≤ N := by have := hmark.periods; omega
    have hmul := Nat.mul_le_mul_right B.toWord.length hN
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
    simp only [hDlen, List.length_append]
    omega
  have hremainingPrefix : u ++ Q <+: (List.replicate N D.toWord).flatten := by
    rw [hDword]
    apply prefix_rotated_period_after_cut B.toWord P (u ++ Q) N
    exact ⟨[], by simpa only [List.append_nil, List.append_assoc] using hperiod.symm⟩
  have hDprefix : D.toWord <+: u ++ Q := List.prefix_of_prefix_length_le
    (by simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix D.toWord (show 1 ≤ N by have := hmark.periods; omega))
    hremainingPrefix hremaining
  obtain ⟨tail, htailWord⟩ := hprefix
  have htailPrefix : tail <+: Q := (List.prefix_append_right_inj u).mp (by
    simpa only [← htailWord] using hDprefix)
  obtain ⟨extra, hextra⟩ := htailPrefix
  have hne : tail ≠ [] := by
    intro hz
    have hlen := congrArg List.length htailWord
    simp only [hz, List.append_nil] at hlen
    omega
  refine ⟨tail, htailWord.symm, hne, hprevious,
    (show tail <+: Q from ⟨extra, hextra⟩).trans ⟨Y, hR.symm⟩, ?_⟩
  apply isMaximalRankOccurrence_of_no_one_letter_extension m n hm hn hbound (r + 1) (by omega)
    (fun i hi => hprev i (by omega)) D [] u tail
    (by simpa only [List.nil_append] using htailWord.symm)
    ⟨a, J, hmark.relator, hmark.fractional⟩
  · intro c L' hnil b K hb hperiod
    have hlen := congrArg List.length hnil
    simp only [List.length_nil, List.length_append, List.length_singleton] at hlen
    omega
  · intro c tail' hnext b K hb hperiod
    exact (show IsMaximalRankOccurrence _ _ _ _ _ _ from hmark.maximal).not_extend_right b K hb c
        hperiod (tail' ++ extra ++ Y) (by
      rw [hR, ← hextra, hnext]
      simp only [List.cons_append, List.append_assoc])

/-- The supplied old canonical power family has the actual smoothing
period obtained from this same word's square triangle. The marker leaves
fifteen protected periods in its retained middle. This retains literal cuts,
rather than replacing them by quotient conjugacy or a rotation-cost bound. -/
theorem exists_actual_smoothing_period_of_cyclic_core_marker
    {m n r : ℕ} (hn : 0 < n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n r triangles)
    (U : FreeGroup (Fin m)) (hU : U ∈ canonicalWords n r)
    (c : FreeGroup (Fin m)) (hc : IsPrimitive c) (hrel : c ^ n ∈ relators n (r + 1))
    (hmarker : (List.replicate 45 c.toWord).flatten <:+:
      FreeGroup.reduceCyclically U.toWord)
    (C : FreeGroup (Fin m))
    (hperiodic : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (U ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) C.toWord).flatten ++ Z.toWord) :
    ∃ p q X d₁ d₂ d₃ : FreeGroup (Fin m),
      TriangleRealizes n r U U p q X d₁ d₂ d₃ ∧
      ∃ middle : List (Fin m × Bool),
        FreeGroup.reduceCyclically U.toWord = d₂.toWord ++ middle ++ d₁.toWord ∧
        (List.replicate 15 c.toWord).flatten <:+: middle ∧
        List.IsRotated (d₃.toWord ++ middle) C.toWord ∧
        ∀ M : ℕ, (rankCanonicalForm n r (U ^ (M + 1))).toWord =
          FreeGroup.reduceCyclically.conjugator U.toWord ++ d₂.toWord ++ middle ++
            (List.replicate M (d₃.toWord ++ middle)).flatten ++ d₁.toWord ++
              FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord) := by
  have hreal := (hprev.triangle U hU U hU).1
  generalize htuple : triangles r U U = t at hreal
  obtain ⟨p, q, X, d₁, d₂, d₃⟩ := t
  have hnot : c ^ n ∉ (⋃ i ≤ r, relators n i) := by
    simpa only [Nat.add_sub_cancel] using
      relator_not_mem_earlier_of_definition n (r + 1) hn (by omega) (c ^ n) hrel
  obtain ⟨middle, hcore, hprotected, hshape⟩ :=
    TriangleRealizes.canonical_powers_of_marked_core hprev hU hreal c hc hnot hmarker
  obtain ⟨K, M₀, W, Z, hfamily⟩ := hperiodic
  have hraw : ∀ M, 1 ≤ M → (rankCanonicalForm n r (U ^ M)).toWord =
      (FreeGroup.reduceCyclically.conjugator U.toWord ++ d₂.toWord ++ middle) ++
        (List.replicate (M - 1) (d₃.toWord ++ middle)).flatten ++
          (d₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord)) := by
    intro M hM
    simpa only [Nat.sub_add_cancel hM, List.append_assoc] using hshape (M - 1)
  have hrotation := periods_isRotated_of_eventual_literal_templates
    (fun M => (rankCanonicalForm n r (U ^ M)).toWord)
    (FreeGroup.reduceCyclically.conjugator U.toWord ++ d₂.toWord ++ middle)
    (d₃.toWord ++ middle)
    (d₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator U.toWord))
    W.toWord C.toWord Z.toWord 1 K 1 M₀ hraw hfamily
  exact ⟨p, q, X, d₁, d₂, d₃, hreal, middle, hcore, hprotected, hrotation, hshape⟩

end BurnsideX.Proof

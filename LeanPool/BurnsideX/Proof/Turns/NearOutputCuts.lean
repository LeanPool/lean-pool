/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.NearNegative
public import LeanPool.BurnsideX.Proof.Turns.NearNonnegative
public import LeanPool.BurnsideX.Proof.Turns.PositiveComplementWords
public import LeanPool.BurnsideX.Proof.Rank.TriangleFolds

/-! # Actual output cuts for the three near-complement positions -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Export the existing selected output cuts with an arbitrary actual
canonical source. This is the same near-output construction used in the
short-period proof, before any normalization of its source period. -/
theorem exists_actual_near_turn_output_cuts (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (A B a V : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (L u R b : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n (r + 1) A L u R)
    (ha : a ^ n ∈ relators n (r + 1))
    (k : ℕ) (hb : b <+: a.toWord) (hbshort : b.length < a.toWord.length)
    (hk : 15 ≤ k) (hu : u = (List.replicate k a.toWord).flatten ++ b)
    (hv : V = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hValue : B = rankCanonicalForm n r
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)) :
    ∃ P capLeft capRight : FreeGroup (Fin m), ∃ v S : List (Fin m × Bool),
    P.toWord <+: L ∧ S <:+ u ++ R ∧
    S.length < R.length + 30 * a.toWord.length ∧
    B.toWord = P.toWord ++ capLeft.toWord ++ v ++ capRight.toWord ++ S ∧
    IsPowerFreeModulo n r 15 capLeft ∧ IsPowerFreeModulo n r 15 capRight ∧
    v <:+: V.toWord ∧
    (v = [] ∨ (P.toWord = L ∧ S = R ∧ v = V.toWord ∧
        n * a.toWord.length ≤ u.length) ∨
      ∃ d₁ d₂ e₁ e₂ : FreeGroup (Fin m),
        IsCanonicalTriangle n (r + 1 - 1) d₁ d₂ capLeft ∧
        IsCanonicalTriangle n (r + 1 - 1) e₁ e₂ capRight ∧
        L = P.toWord ++ d₁.toWord ∧ R = e₂.toWord ++ S ∧
        V.toWord = d₂.toWord ++ v ++ e₁.toWord ∧
        u.length ≤ n * a.toWord.length) := by
  have hRoot := root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) a ha
  have hane : a.toWord ≠ [] := fun h => hRoot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  have huLength : u.length = k * a.toWord.length + b.length := by
    rw [hu, List.length_append, PowerRemainder.length_flatten_replicate]
  have hLword : (FreeGroup.mk L).toWord = L :=
    FreeGroup.toWord_mk.trans hmax.reduced_parts.1.reduce_eq
  have hAStage : A ∈ canonicalWords n (r + 1 - 1) := by
    simpa only [Nat.add_sub_cancel] using hA
  have hPeriod : u <+: (List.replicate (k + 1) a.toWord).flatten := by
    rw [hu, List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr hb
  have hSameOutput (B' : FreeGroup (Fin m))
      (hTarget : B' = rankCanonicalForm n (r + 1 - 1)
        (FreeGroup.mk L * V * FreeGroup.mk R)) : B' = B := by
    exact hTarget.trans (by simpa only [hv, mul_assoc, Nat.add_sub_cancel] using hValue.symm)
  have hTail (j : ℕ) (hj : j ≤ k) :
      (List.replicate j a.toWord).flatten ++ b ++ R <:+
        u ++ R := by
    refine ⟨(List.replicate (k - j) a.toWord).flatten, ?_⟩
    have hp : (List.replicate k a.toWord).flatten =
        (List.replicate (k - j) a.toWord).flatten ++
          (List.replicate j a.toWord).flatten := by
      rw [← List.flatten_append, ← List.replicate_add, Nat.sub_add_cancel hj]
    rw [hu, hp]
    simp only [List.append_assoc]
  have hAbsorbed (p q d e : FreeGroup (Fin m))
      (hp : p.toWord <+: L) (hq : q.toWord <:+ u ++ R)
      (hqLength : q.toWord.length < R.length + 30 * a.toWord.length)
      (hd : IsPowerFreeModulo n r 15 d) (he : IsPowerFreeModulo n r 15 e)
      (hCases : (∃ X : List (Fin m × Bool), X ≠ [] ∧ X <+: d.toWord ∧
          B.toWord = p.toWord ++ X ++ e.toWord ++ q.toWord) ∨
        ∃ P' : List (Fin m × Bool), P' <+: L ∧
          B.toWord = P' ++ e.toWord ++ q.toWord) :
      ∃ P capLeft capRight : FreeGroup (Fin m), ∃ v S : List (Fin m × Bool),
        P.toWord <+: L ∧ S <:+ u ++ R ∧
        S.length < R.length + 30 * a.toWord.length ∧
        B.toWord = P.toWord ++ capLeft.toWord ++ v ++ capRight.toWord ++ S ∧
        IsPowerFreeModulo n r 15 capLeft ∧ IsPowerFreeModulo n r 15 capRight ∧
        v <:+: V.toWord ∧
        (v = [] ∨ (P.toWord = L ∧ S = R ∧ v = V.toWord ∧
            n * a.toWord.length ≤ u.length) ∨
          ∃ d₁ d₂ e₁ e₂ : FreeGroup (Fin m),
            IsCanonicalTriangle n (r + 1 - 1) d₁ d₂ capLeft ∧
            IsCanonicalTriangle n (r + 1 - 1) e₁ e₂ capRight ∧
            L = P.toWord ++ d₁.toWord ∧ R = e₂.toWord ++ S ∧
            V.toWord = d₂.toWord ++ v ++ e₁.toWord ∧
            u.length ≤ n * a.toWord.length) := by
    rcases hCases with ⟨X, _hXne, hX, hWord⟩ | ⟨P', hP', hWord⟩
    · have hXword : (FreeGroup.mk X).toWord = X :=
        FreeGroup.toWord_mk.trans (FreeGroup.isReduced_toWord.infix hX.isInfix).reduce_eq
      refine ⟨p, FreeGroup.mk X, e, [], q.toWord, hp, hq, hqLength, ?_, ?_, he,
        List.nil_infix, Or.inl rfl⟩
      · simpa only [hXword, List.append_nil] using hWord
      · apply hd.of_infix
        rw [hXword]
        exact hX.isInfix
    · have hP'word : (FreeGroup.mk P').toWord = P' :=
        FreeGroup.toWord_mk.trans (hmax.reduced_parts.1.infix hP'.isInfix).reduce_eq
      refine ⟨FreeGroup.mk P', 1, e, [], q.toWord, ?_, hq, hqLength, ?_,
        isPowerFreeModulo_one n r 15 (by omega), he, List.nil_infix, Or.inl rfl⟩
      · simpa only [hP'word] using hP'
      · simpa only [hP'word, FreeGroup.toWord_one, List.append_nil] using hWord
  by_cases hPositive : n + 15 ≤ k
  · obtain ⟨B', _hTurn, hB'can, hB'group, hB'word⟩ :=
      exists_unchanged_rank_turn_of_long_power n (r + 1) (by omega) (by omega)
        (hprev r le_rfl) A
        hAStage L u R hmax
        a ha k b hu hb hPositive
    have hBU : B' = B := by
      rw [hValue, ← hB'group]
      exact (show rankCanonicalForm n (r + 1 - 1) B' = B' from
        by simpa only [Nat.add_sub_cancel] using (hprev r le_rfl).fixed B' hB'can).symm
    have hRawWord : V.toWord =
        (List.replicate (k - n) a.toWord).flatten ++ b := by
      have hPositiveLength : n * a.toWord.length ≤ u.length :=
        (Nat.mul_le_mul_right a.toWord.length (by omega : n ≤ k)).trans (by omega)
      obtain ⟨_, _, hDelete, _⟩ := positive_complement_word_prefix_and_deletion a
        hRoot.2 hane n (k + 1) u hPeriod
        hPositiveLength V hv
      apply List.append_cancel_left (as := (List.replicate n a.toWord).flatten)
      rw [← hDelete, hu, ← List.append_assoc, ← List.flatten_append,
        ← List.replicate_add, show n + (k - n) = k by omega]
    refine ⟨FreeGroup.mk L, 1, 1, V.toWord, R,
      by rw [hLword], List.suffix_append _ _, ?_, ?_,
      isPowerFreeModulo_one n r 15 (by omega), isPowerFreeModulo_one n r 15 (by omega),
      List.infix_refl _, Or.inr (Or.inl ⟨hLword, rfl, rfl,
        (Nat.mul_le_mul_right a.toWord.length (by omega : n ≤ k)).trans (by omega)⟩)⟩
    · have hpos := List.length_pos_iff.mpr hane
      omega
    · simpa only [hBU, hLword, hRawWord, FreeGroup.toWord_one,
        List.append_nil, List.append_assoc] using hB'word
  · by_cases hNegative : k < n
    · obtain ⟨B', p, q, d₁, d₂, d₃, e₁, e₂, e₃, _hTurn, hTarget, hD, hE,
        hLeft, hSuffix, hSuffixLength, hCases⟩ := exists_near_negative_turn_output m n hm hn hbound
        (r + 1) (by omega) (fun i hi => hprev i (by omega))
        a A V ha hAStage
        L u R b hmax k hb
        hbshort hk hNegative hu hv
      have hBU := hSameOutput B' hTarget
      have hq := hSuffix.trans (hTail 14 (by omega))
      have hqLength : q.toWord.length < R.length + 30 * a.toWord.length := by
        simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hSuffixLength
        omega
      rcases hCases with ⟨v, _hVne, hRight, hRaw, hWord, _hLoss⟩ | hAbsorb
      · refine ⟨p, d₃, e₃, v, q.toWord, ⟨d₁.toWord, hLeft.symm⟩, hq, hqLength,
          ?_, ?_, ?_, ⟨d₂.toWord, e₁.toWord, hRaw.symm⟩,
          Or.inr (Or.inr ⟨d₁, d₂, e₁, e₂, hD, hE, hLeft, hRight, hRaw, ?_⟩)⟩
        · simpa only [hBU] using hWord
        · simpa only [Nat.add_sub_cancel] using hD.free.2.2
        · simpa only [Nat.add_sub_cancel] using hE.free.2.2
        · have hmul := Nat.mul_le_mul_right a.toWord.length
            (show k + 1 ≤ n by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
      · exact hAbsorbed p q d₃ e₃ ⟨d₁.toWord, hLeft.symm⟩ hq hqLength
          (by simpa only [Nat.add_sub_cancel] using hD.free.2.2)
          (by simpa only [Nat.add_sub_cancel] using hE.free.2.2)
          (by simpa only [hBU] using hAbsorb)
    · obtain ⟨B', p, q, d₁, d₂, d₃, e₁, e₂, e₃, _hTurn, hTarget, hD, hE,
        hLeft, hSuffix, hSuffixLength, hCases⟩ := exists_near_nonnegative_turn_output m n hm hn
            hbound
        (r + 1) (by omega) (fun i hi => hprev i (by omega))
        a A V ha hAStage
        L u R b hmax k hb
        (by omega) (by omega) hu hv
      have hBU := hSameOutput B' hTarget
      have hq := hSuffix.trans (hTail (15 + k - n) (by omega))
      have hqLength : q.toWord.length < R.length + 30 * a.toWord.length := by
        simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hSuffixLength
        have hmul := Nat.mul_le_mul_right a.toWord.length
          (show 15 + k - n ≤ 29 by omega)
        omega
      exact hAbsorbed p q d₃ e₃ ⟨d₁.toWord, hLeft.symm⟩ hq hqLength
        (by simpa only [Nat.add_sub_cancel] using hD.free.2.2)
        (by simpa only [Nat.add_sub_cancel] using hE.free.2.2)
        (by simpa only [hBU] using hCases)

end BurnsideX.Proof

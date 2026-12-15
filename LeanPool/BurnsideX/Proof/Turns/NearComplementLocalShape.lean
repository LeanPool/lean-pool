/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LocalShapeInterface
public import LeanPool.BurnsideX.Proof.Turns.NearNegative
public import LeanPool.BurnsideX.Proof.Turns.NearNonnegative
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle
public import LeanPool.BurnsideX.Proof.Rank.TriangleFolds
public import LeanPool.BurnsideX.ART.Word.PowerRemainder

/-! # Actual retained and absorbed outputs for every near complement -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two genuinely absorbed output caps are cropped separately. The actual
right endpoint is retained in uR, with its supplied thirty-period allowance. -/
theorem exists_marked_local_shape_of_two_caps {m n s : ℕ} (hn : 0 < n) (hs : 3 ≤ s)
    (C' P' S' D E a : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (htarget : C' = rankCanonicalForm n (s - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (hprefix : P'.toWord <+: L) (hsuffix : S'.toWord <:+ u ++ R)
    (hsuffixLength : S'.toWord.length < R.length + 30 * a.toWord.length)
    (hword : C'.toWord = P'.toWord ++ D.toWord ++ E.toWord ++ S'.toWord)
    (hD : IsPowerFreeModulo n (s - 1) 15 D)
    (hE : IsPowerFreeModulo n (s - 1) 15 E)
    (hshort : ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length)
    (hSelected :
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
        ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord ++ E.toWord) ∨
      (∃ d : FreeGroup (Fin m), IsPowerFreeModulo n (s - 1) 15 d ∧
        L = P'.toWord ++ d.toWord) ∨
      (∃ e : FreeGroup (Fin m), IsPowerFreeModulo n (s - 1) 15 e ∧
        R = e.toWord ++ S'.toWord)) :
    ∃ Q' : FreeGroup (Fin m),
      RankMarkedTurnLocalShapeHypotheses m n s C' P' Q' S' L u R a := by
  let Q' := FreeGroup.mk (D.toWord ++ E.toWord)
  have hQ : Q'.toWord = D.toWord ++ E.toWord := by
    have hsub : D.toWord ++ E.toWord <:+: C'.toWord :=
      ⟨P'.toWord, S'.toWord, by simpa only [List.append_assoc] using hword.symm⟩
    exact FreeGroup.toWord_mk.trans (FreeGroup.isReduced_toWord.infix hsub).reduce_eq
  refine ⟨Q', {
    target := htarget
    prefix_cut := hprefix
    suffix_cut := hsuffix
    suffix_length := hsuffixLength
    word := by simpa only [hQ, List.append_assoc] using hword
    rank_two_middle := fun heq => False.elim (by omega)
    middle := ⟨D, E, [], ?_, ?_, ?_, Or.inl rfl⟩
    geometry := Or.inr (Or.inl ⟨hshort, D, E, hQ, hD, hE, ?_⟩) }⟩
  · simpa only [List.append_nil] using hQ
  · exact not_rank_power_fifteen_in_free_fragment n s hn (by omega) D hD _ (List.infix_refl _)
  · exact not_rank_power_fifteen_in_free_fragment n s hn (by omega) E hE _ (List.infix_refl _)
  · rcases hSelected with hFree | hLeft | hRight
    · exact Or.inl (by simpa only [hQ] using hFree)
    · exact Or.inr (Or.inl hLeft)
    · exact Or.inr (Or.inr hRight)

/-- Package the actual near-negative and near-nonnegative constructions.
Short raw complements may retain their original fractional middle; only the
two genuinely absorbed positions use the two-cap alternative. This includes
the empty raw complement at k=n and b=[]. -/
theorem exists_near_complement_rank_turn_local_shape (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 3 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (C a : FreeGroup (Fin m)) (hC : C ∈ canonicalWords n (s - 1))
    (L u R : List (Fin m × Bool)) (hmark : IsMaximalRankOccurrence n s C L u R)
    (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hbshort : b.length < a.toWord.length) (hk : 15 ≤ k) (hnear : k < n + 15)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hshort : ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length) :
    ∃ C' P' Q' S' : FreeGroup (Fin m),
      RankMarkedTurnLocalShapeHypotheses m n s C' P' Q' S' L u R a := by
  let v := (a ^ n)⁻¹ * FreeGroup.mk u
  have htail (j : ℕ) (hj : j ≤ k) :
      (List.replicate j a.toWord).flatten ++ b ++ R <:+ u ++ R := by
    refine ⟨(List.replicate (k - j) a.toWord).flatten, ?_⟩
    have hpow : (List.replicate k a.toWord).flatten =
        (List.replicate (k - j) a.toWord).flatten ++ (List.replicate j a.toWord).flatten := by
      rw [← List.flatten_append, ← List.replicate_add, Nat.sub_add_cancel hj]
    rw [hdecomp, hpow]
    simp only [List.append_assoc]
  have absorb (B p q d e : FreeGroup (Fin m))
      (htarget : B = rankCanonicalForm n (s - 1) (FreeGroup.mk L * v * FreeGroup.mk R))
      (hp : p.toWord <+: L) (hq : q.toWord <:+ u ++ R)
      (hqLength : q.toWord.length < R.length + 30 * a.toWord.length)
      (hd : IsPowerFreeModulo n (s - 1) 15 d)
      (he : IsPowerFreeModulo n (s - 1) 15 e)
      (hSourceLeft : ∃ incoming : FreeGroup (Fin m),
        IsPowerFreeModulo n (s - 1) 15 incoming ∧ L = p.toWord ++ incoming.toWord)
      (hcases : (∃ D : List (Fin m × Bool), D ≠ [] ∧ D <+: d.toWord ∧
          B.toWord = p.toWord ++ D ++ e.toWord ++ q.toWord) ∨
        ∃ P : List (Fin m × Bool), P <+: L ∧ B.toWord = P ++ e.toWord ++ q.toWord) :
      ∃ C' P' Q' S' : FreeGroup (Fin m),
        RankMarkedTurnLocalShapeHypotheses m n s C' P' Q' S' L u R a := by
    rcases hcases with ⟨D, _hne, hD, hword⟩ | ⟨P, hP, hword⟩
    · let D' := FreeGroup.mk D
      have hDword : D'.toWord = D := by
        exact FreeGroup.toWord_mk.trans (FreeGroup.isReduced_toWord.infix hD.isInfix).reduce_eq
      have hDfree : IsPowerFreeModulo n (s - 1) 15 D' :=
        hd.of_infix (by simpa only [hDword] using hD.isInfix)
      obtain ⟨Q', hshape⟩ := exists_marked_local_shape_of_two_caps (by omega) hs
        B p q D' e a L u R (by simpa only [v, mul_assoc] using htarget) hp hq hqLength
          (by simpa only [hDword] using hword) hDfree he hshort (Or.inr (Or.inl hSourceLeft))
      exact ⟨B, p, Q', q, hshape⟩
    · let P' := FreeGroup.mk P
      have hPword : P'.toWord = P := by
        exact FreeGroup.toWord_mk.trans (hmark.reduced_parts.1.infix hP.isInfix).reduce_eq
      obtain ⟨Q', hshape⟩ := exists_marked_local_shape_of_two_caps (by omega) hs
        B P' q 1 e a L u R (by simpa only [v, mul_assoc] using htarget)
          (by simpa only [hPword] using hP) hq hqLength
          (by simpa only [hPword, FreeGroup.toWord_one, List.append_nil] using hword)
          (isPowerFreeModulo_one n (s - 1) 15 (by omega)) he hshort (Or.inl (by
            simpa only [FreeGroup.toWord_one, List.nil_append] using
              not_rank_power_fifteen_in_free_fragment n s (by omega) (by omega)
                e he e.toWord (List.infix_refl _)))
      exact ⟨B, P', Q', q, hshape⟩
  by_cases hkn : k < n
  · obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, _hturn, htarget,
      hD, hE, hL, hq, hqShort, hcases⟩ := exists_near_negative_turn_output
      m n hm hn hbound s (by omega) hprev a C v ha hC L u R b hmark k hb hbshort hk hkn hdecomp rfl
    have hqCut := hq.trans (htail 14 (by omega))
    have hqLength : q.toWord.length < R.length + 30 * a.toWord.length := by
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hqShort
      omega
    rcases hcases with ⟨middle, hne, hR, hvword, hword, _hloss⟩ | habsorbed
    · have hroot := root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha
      have hlen := congrArg List.length hdecomp
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
      have hmul := Nat.mul_le_mul_right a.toWord.length (show k + 1 ≤ n by omega)
      simp only [Nat.add_mul, Nat.one_mul] at hmul
      have hulen : u.length ≤ n * a.toWord.length := by omega
      have hvprefix := (complement_prefix_and_length a hroot.2 n u K hu hulen v rfl).1
      have hainv : a⁻¹ ^ n ∈ relators n s := by
        simpa only [inv_pow] using relators_inv_of_core n s (by omega) (by omega) hprev (a ^ n) ha
      have hmiddle : middle <:+: v.toWord := ⟨d₂.toWord, e₁.toWord, hvword.symm⟩
      obtain ⟨c, J, hc, _hclen, hperiod⟩ := exists_aligned_rank_period
        m n hm hn hbound s (by omega) hprev a⁻¹ hainv middle n (hmiddle.trans hvprefix.isInfix)
      let Q' := FreeGroup.mk (d₃.toWord ++ middle ++ e₃.toWord)
      have hQ : Q'.toWord = d₃.toWord ++ middle ++ e₃.toWord := by
        have hsub : d₃.toWord ++ middle ++ e₃.toWord <:+: B.toWord :=
          ⟨p.toWord, q.toWord, by simpa only [List.append_assoc] using hword.symm⟩
        exact FreeGroup.toWord_mk.trans (FreeGroup.isReduced_toWord.infix hsub).reduce_eq
      refine ⟨B, p, Q', q, {
        target := by simpa only [v, mul_assoc] using htarget
        prefix_cut := ⟨d₁.toWord, hL.symm⟩
        suffix_cut := hqCut
        suffix_length := hqLength
        word := by simpa only [hQ, List.append_assoc] using hword
        rank_two_middle := fun heq => False.elim (by omega)
        middle := ⟨d₃, e₃, middle, hQ, ?_, ?_, Or.inr ⟨c, J, hc, hperiod⟩⟩
        geometry := Or.inr (Or.inr ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle,
          hD, hE, hne, hL, hR, hvword, hQ⟩) }⟩
      · exact not_rank_power_fifteen_in_free_fragment n s (by omega) (by omega)
          d₃ hD.free.2.2 _ (List.infix_refl _)
      · exact not_rank_power_fifteen_in_free_fragment n s (by omega) (by omega)
          e₃ hE.free.2.2 _ (List.infix_refl _)
    · exact absorb B p q d₃ e₃ htarget ⟨d₁.toWord, hL.symm⟩ hqCut hqLength
        hD.free.2.2 hE.free.2.2 ⟨d₁, hD.free.1, hL⟩ habsorbed
  · obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, _hturn, htarget,
      hD, hE, hL, hq, hqShort, hcases⟩ := exists_near_nonnegative_turn_output
      m n hm hn hbound s (by omega) hprev a C v ha hC L u R b hmark k hb (by omega) hnear hdecomp
          rfl
    have hqCut := hq.trans (htail (15 + k - n) (by omega))
    have hqLength : q.toWord.length < R.length + 30 * a.toWord.length := by
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hqShort
      have hmul := Nat.mul_le_mul_right a.toWord.length (show 15 + k - n ≤ 29 by omega)
      omega
    exact absorb B p q d₃ e₃ htarget ⟨d₁.toWord, hL.symm⟩ hqCut hqLength
      hD.free.2.2 hE.free.2.2 ⟨d₁, hD.free.1, hL⟩ hcases

end BurnsideX.Proof

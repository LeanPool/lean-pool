/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.SeamTraces
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedShortSeamTraces
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedLastTurnInputCrossers
public import LeanPool.BurnsideX.Proof.Semicanonical.PositivePreparationBound

/-! # Uniqueness of a long occurrence meeting the prepared seam -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem prepared_half_ge_of_twice_le {n k : ℕ} (h : k + k ≤ n) :
    (k : ℚ) ≤ (n : ℚ) / 2 := by
  apply (le_div_iff₀ (zero_lt_two : (0 : ℚ) < 2)).mpr
  rw [mul_comm (k : ℚ), two_mul]
  simpa only [Nat.cast_add] using (Nat.cast_le (α := ℚ)).mpr h

private theorem not_hasLargeRankPower_of_split_fraction_bounds {m n s : ℕ}
    (C : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (hword : C.toWord = P ++ Q)
    (p q : ℚ)
    (hP : ∀ (a : FreeGroup (Fin m)), a ^ n ∈ relators n s → ∀ K u,
      u <:+: P → u <:+: (List.replicate K a.toWord).flatten → (u.length : ℚ) ≤ p * a.toWord.length)
    (hQ : ∀ (a : FreeGroup (Fin m)), a ^ n ∈ relators n s → ∀ K u,
      u <:+: Q → u <:+: (List.replicate K a.toWord).flatten → (u.length : ℚ) ≤ q *
          a.toWord.length) :
    ¬ HasLargeRankPower n s (p + q) C := by
  intro hlarge
  obtain ⟨a, _, _, ha, K, u, hu, hC, hsize⟩ := (hasLargeRankPower_iff n s (p + q) C).mp hlarge
  rw [hword] at hC
  obtain ⟨L, R, hsplit, hL, hR⟩ := exists_infix_append_split u P Q hC
  have hLperiod : L <:+: (List.replicate K a.toWord).flatten :=
    List.infix_append_left.trans (hsplit ▸ hu)
  have hRperiod : R <:+: (List.replicate K a.toWord).flatten :=
    List.infix_append_right.trans (hsplit ▸ hu)
  rw [hsplit, List.length_append, Nat.cast_add, add_mul] at hsize
  exact hsize.not_ge (add_le_add (hP a ha K L hL hLperiod) (hQ a ha K R hR hRperiod))

/-- Canonical input fragments retain the natural-half winner bound. At 491,
the additional 77 periods and the 169-period reserve exactly use the available
integer budget. -/
private theorem prepared_natural_half_reserve_491 {n extra reserve : ℕ}
    (hn : 491 ≤ n) (hSum : extra + reserve ≤ 246) :
    ((n / 2 : ℕ) : ℚ) + (extra : ℚ) ≤ (n : ℚ) - (reserve : ℚ) := by
  have hHalf : n / 2 + 246 ≤ n :=
    nat_div_two_add_le_of_twice_le_succ (Nat.succ_le_succ hn)
  apply (le_sub_iff_add_le).mpr
  have hNat : n / 2 + extra + reserve ≤ n := by
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left hSum _).trans hHalf
  simpa only [Nat.cast_add] using (Nat.cast_le (α := ℚ)).mpr hNat

theorem prepared_short_seam_budget {n : ℕ} (hn : 491 ≤ n) :
    ((n / 2 : ℕ) : ℚ) + 46 + 15 + 16 ≤ (n : ℚ) - 169 := by
  have h77 : (46 : ℚ) + (15 + 16) = 77 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun k : ℕ => (k : ℚ))
      (show 46 + (15 + 16) = 77 from rfl)
  rw [add_assoc, add_assoc, h77]
  exact prepared_natural_half_reserve_491 (extra := 77) (reserve := 169) hn le_rfl

private theorem prepared_natural_half_pair_budget (n : ℕ) :
    (n : ℚ) + 30 ≤ ((((n / 2 : ℕ) : ℚ) + 46) + 46) +
      (((n / 2 : ℕ) : ℚ) + 46) := by
  have hNat : n ≤ 2 * (n / 2) + 1 := by
    calc
      n = n % 2 + 2 * (n / 2) := (Nat.mod_add_div n 2).symm
      _ ≤ 1 + 2 * (n / 2) :=
        Nat.add_le_add_right (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos 1))) _
      _ = _ := Nat.add_comm _ _
  have hPair : n + 30 ≤ ((n / 2 + 46) + 46) + (n / 2 + 46) := by
    calc
      n + 30 ≤ (2 * (n / 2) + 1) + 30 := Nat.add_le_add_right hNat 30
      _ = 2 * (n / 2) + 31 := by rw [Nat.add_assoc]
      _ ≤ 2 * (n / 2) + 138 := Nat.add_le_add_left (Nat.le_add_right 31 107) _
      _ = _ := by
        rw [show (138 : ℕ) = (46 + 46) + 46 from rfl, Nat.two_mul,
          Nat.add_assoc (n / 2) (n / 2) ((46 + 46) + 46),
          Nat.add_left_comm (n / 2) (46 + 46) 46,
          ← Nat.add_assoc (n / 2) (46 + 46) (n / 2 + 46),
          ← Nat.add_assoc (n / 2) 46 46]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hPair

/-- Two oversized marks through a short prepared middle share a sixteen-period
interval starting at its first cut. They are therefore the same maximal mark. -/
theorem prepared_large_marks_eq_of_short_free_middle
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (C P S : FreeGroup (Fin m)) (D Z E : List (Fin m × Bool))
    (hword : C.toWord = (P.toWord ++ D) ++ Z ++ (E ++ S.toWord))
    (hP : ¬ HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46) P)
    (hS : ¬ HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46) S)
    (hD : ∀ a : FreeGroup (Fin m), a ^ n ∈ relators n s →
      ¬ (List.replicate 15 a.toWord).flatten <:+: D)
    (hZ : ∀ a : FreeGroup (Fin m), a ^ n ∈ relators n s →
      ¬ (List.replicate 16 a.toWord).flatten <:+: Z)
    (hE : ∀ a : FreeGroup (Fin m), a ^ n ∈ relators n s →
      ¬ (List.replicate 15 a.toWord).flatten <:+: E)
    (L u R M v T : List (Fin m × Bool))
    (hmaxU : IsMaximalRankOccurrence n s C L u R) (hmaxV : IsMaximalRankOccurrence n s C M v T)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n s) (hb : b ^ n ∈ relators n s)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hLargeU : ((n : ℚ) - 169) * a.toWord.length < (u.length : ℚ))
    (hLargeV : ((n : ℚ) - 169) * b.toWord.length < (v.length : ℚ)) :
    L = M ∧ u = v ∧ R = T := by
  let P' : FreeGroup (Fin m) := FreeGroup.mk (P.toWord ++ D)
  let S' : FreeGroup (Fin m) := FreeGroup.mk (E ++ S.toWord)
  have hInfixP : P.toWord ++ D <:+: C.toWord :=
    ⟨[], Z ++ (E ++ S.toWord), by simpa only [List.nil_append, List.append_assoc] using hword.symm⟩
  have hInfixS : E ++ S.toWord <:+: C.toWord :=
    ⟨(P.toWord ++ D) ++ Z, [], by simpa only [List.append_nil] using hword.symm⟩
  have hP' : P'.toWord = P.toWord ++ D := FreeGroup.toWord_mk.trans
    (FreeGroup.isReduced_toWord.infix hInfixP).reduce_eq
  have hS' : S'.toWord = E ++ S.toWord := FreeGroup.toWord_mk.trans
    (FreeGroup.isReduced_toWord.infix hInfixS).reduce_eq
  have hN : 0 < n := (Nat.succ_pos 490).trans_le hbound
  have hOutside (A : FreeGroup (Fin m)) (hA : ¬ HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46) A)
      (d : FreeGroup (Fin m)) (hd : d ^ n ∈ relators n s) (I : ℕ) (w : List (Fin m × Bool))
      (hw : w <:+: A.toWord) (hperiod : w <:+: (List.replicate I d.toWord).flatten) :
      (w.length : ℚ) ≤ (((n / 2 : ℕ) : ℚ) + 46) * d.toWord.length :=
    rank_fractional_infix_length_le_of_bounded n s hN hs _ A d hA hd I w hw hperiod
  have hFree (cap : List (Fin m × Bool))
      (hcap : ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n s →
        ¬ (List.replicate 15 d.toWord).flatten <:+: cap)
      (d : FreeGroup (Fin m)) (hd : d ^ n ∈ relators n s) (I : ℕ) (w : List (Fin m × Bool))
      (hw : w <:+: cap) (hperiod : w <:+: (List.replicate I d.toWord).flatten) :
      (w.length : ℚ) ≤ 15 * d.toWord.length := by
    have h := rank_fractional_infix_length_lt_of_rank_power_free m n hm hn hbound s hs hprev
      d hd 15 I cap w hcap hw hperiod
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr h.le
  have hP'Bound : ¬ HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46 + 15) P' :=
    not_hasLargeRankPower_of_split_fraction_bounds P' P.toWord D hP' _ _ (hOutside P hP)
        (hFree D hD)
  have hS'Bound : ¬ HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46 + 15) S' := by
    rw [add_comm]
    exact not_hasLargeRankPower_of_split_fraction_bounds S' E S.toWord hS' _ _ (hFree E hE)
        (hOutside S hS)
  have hword' : C.toWord = P'.toWord ++ Z ++ S'.toWord := by rw [hP', hS', hword]
  have hbudget := prepared_short_seam_budget ((Nat.le_add_right 491 0).trans hbound)
  have hCuts (X w Y : List (Fin m × Bool)) (d : FreeGroup (Fin m))
      (hMax : IsMaximalRankOccurrence n s C X w Y) (hd : d ^ n ∈ relators n s)
      (I : ℕ) (hw : w <+: (List.replicate I d.toWord).flatten)
      (hlarge : ((n : ℚ) - 169) * d.toWord.length < (w.length : ℚ)) :
      X.length ≤ P'.toWord.length ∧
        P'.toWord.length + 16 * d.toWord.length ≤ X.length + w.length :=
    bounded_sixteen_free_middle_occurrence_covers_left_cut m n hm hn hbound s hs hprev
      (((n / 2 : ℕ) : ℚ) + 46 + 15) C P' S' d Z hword' hP'Bound hS'Bound hZ
      X w Y hd I hw ((isMaximalRankOccurrence_iff n s C X w Y).mp hMax).2.1
      ((mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _)).trans_lt hlarge)
  have hU := hCuts L u R a hmaxU ha K hu hLargeU
  have hV := hCuts M v T b hmaxV hb J hv hLargeV
  have hInterval {d : ℕ} (ha' : d ≤ a.toWord.length) (hb' : d ≤ b.toWord.length) :
      16 * d ≤ min (L.length + u.length) (M.length + v.length) - max L.length M.length := by
    apply Nat.le_sub_of_add_le
    calc
      16 * d + max L.length M.length ≤ 16 * d + P'.toWord.length :=
        Nat.add_le_add_left (max_le hU.1 hV.1) _
      _ = P'.toWord.length + 16 * d := Nat.add_comm _ _
      _ ≤ min (L.length + u.length) (M.length + v.length) := le_min
        ((Nat.add_le_add_left (Nat.mul_le_mul_left 16 ha') _).trans hU.2)
        ((Nat.add_le_add_left (Nat.mul_le_mul_left 16 hb') _).trans hV.2)
  by_contra hne
  have hMeet := maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound s hs hprev
    C L u R M v T hmaxU hmaxV hne a b ha hb K J hu hv
  rcases le_total a.toWord.length b.toWord.length with hle | hle
  · exact hMeet.1.not_ge (hInterval le_rfl hle)
  · exact hMeet.2.not_ge (hInterval hle le_rfl)

end BurnsideX.Proof


namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

namespace RankPreparedProductHypotheses.bounded_or_short_free_terminal_middle

variable {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    {A B p₀ q₀ X C L Q R U V : FreeGroup (Fin m)}
    (h : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 46) A B p₀ q₀ X C L Q R U V)

include hm hn hbound h in
private theorem bound_the_prepared_middle
    (hN : 0 < n) (hS : 0 < s) :
    let κ : ℚ := (↑(n / 2) : ℚ) + 46
    let Free : ℕ → List (Fin m × Bool) → Prop := fun q W => ∀ (b : FreeGroup (Fin m)), b ^ n ∈
      relators n s → ¬(List.replicate q b.toWord).flatten <:+: W
    ∀ (_ : ∀ i ≤ s - 1, RankCoreHypotheses m n i triangles),
    ∀ (_ : ¬HasLargeRankPower n s κ L),
    ∀ (_ : ¬HasLargeRankPower n s κ R),
    ∀ (_ : ∀ (D : FreeGroup (Fin m)), IsPowerFreeModulo n (s - 1) 15 D → Free 15 D.toWord),
    ∀ (_ : ∀ (q : ℕ), 15 ≤ q → Free q []),
    ∀ (H : FreeGroup (Fin m)),
    ∀ (P : FreeGroup (Fin m)),
    ∀ (M : FreeGroup (Fin m)),
    ∀ (S : FreeGroup (Fin m)),
    ∀ (_ : RankProductPreparationStepHypotheses m n s ((↑n : ℚ) / 2 + 46 + 46) H C P M S L Q
      R),
    ∀ (L₀ : List (Fin m × Bool)),
    ∀ (u : List (Fin m × Bool)),
    ∀ (R₀ : List (Fin m × Bool)),
    ∀ (a : FreeGroup (Fin m)),
    ∀ (K : ℕ),
    ∀ (_ : IsMaximalRankOccurrence n s H L₀ u R₀),
    ∀ (_ : a ^ n ∈ relators n s),
    ∀ (_ : u <+: (List.replicate K a.toWord).flatten),
    ∀ (_ : u = (List.replicate n a.toWord).flatten ++ ((a ^ n)⁻¹ * FreeGroup.mk u).toWord ∧
        L.toWord = L₀ ∧ R.toWord = R₀ ∧ Q.toWord = ((a ^ n)⁻¹ * FreeGroup.mk u).toWord ∨
      (((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length ∧
          ∃ D E,
            Q.toWord = D.toWord ++ E.toWord ∧
              IsPowerFreeModulo n (s - 1) 15 D ∧
                IsPowerFreeModulo n (s - 1) 15 E ∧
                  ((∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n s → ¬(List.replicate 15
      b.toWord).flatten <:+: Q.toWord) ∨
                    (∃ d, IsPowerFreeModulo n (s - 1) 15 d ∧ L₀ = L.toWord ++ d.toWord) ∨
                      ∃ e, IsPowerFreeModulo n (s - 1) 15 e ∧ R₀ = e.toWord ++ R.toWord)) ∨
        ∃ d₁ d₂ d₃ e₁ e₂ e₃ middle,
          IsCanonicalTriangle n (s - 1) d₁ d₂ d₃ ∧
            IsCanonicalTriangle n (s - 1) e₁ e₂ e₃ ∧
              middle ≠ [] ∧
                L₀ = L.toWord ++ d₁.toWord ∧
                  R₀ = e₂.toWord ++ R.toWord ∧
                    ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ middle ++ e₁.toWord ∧
                      Q.toWord = d₃.toWord ++ middle ++ e₃.toWord),
    ∀ (_ : (κ + 46) * (↑a.toWord.length : ℚ) < (↑u.length : ℚ)),
    let v : FreeGroup (Fin m) := (a ^ n)⁻¹ * FreeGroup.mk u
    ∀ (_ : IsPrimitive a ∧ FreeGroup.IsCyclicallyReduced a.toWord),
    ∀ (_ : a.toWord ≠ []),
    ∀ (_ : 0 ≤ κ),
    ∀ (_ : 15 * a.toWord.length ≤ u.length),
    ∀ (_ : n * a.toWord.length ≤ u.length → 16 * a.toWord.length ≤ v.toWord.length →
      ¬HasLargeRankPower n s (κ + 31) C),
    ∀ (_ : ∀ (d e : FreeGroup (Fin m)) (z : List (Fin m × Bool)),
      Q.toWord = d.toWord ++ z ++ e.toWord →
        IsPowerFreeModulo n (s - 1) 15 d →
          IsPowerFreeModulo n (s - 1) 15 e →
            Free 16 z → ∃ D Z E, C.toWord = L.toWord ++ D ++ Z ++ (E ++ R.toWord) ∧ Free 15 D
      ∧ Free 16 Z ∧ Free 15 E),
    ¬HasLargeRankPower n s ((↑(n / 2) : ℚ) + 46 + 31) C ∨
      ∃ D Z E,
        C.toWord = L.toWord ++ D ++ Z ++ (E ++ R.toWord) ∧
          (∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n s → ¬(List.replicate 15
      b.toWord).flatten <:+: D) ∧
            (∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n s → ¬(List.replicate 16
      b.toWord).flatten <:+: Z) ∧
              ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n s → ¬(List.replicate 15
      b.toWord).flatten <:+: E := by
  classical
  intro κ Free hCore hBoundL hBoundR hOldFree hNil H P M S hStep L₀ u R₀ a K hmax ha hu
    hGeometry hlarge v hroot hane hκ hULong hLongPositive hShortTwo
  rcases hGeometry with hPositive | hShort | hTwo
  · obtain ⟨hdelete, _, _, hQ⟩ := hPositive
    have hvPos : n * a.toWord.length ≤ u.length := by
      have huLen := congrArg List.length hdelete
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at huLen
      rw [huLen]
      exact Nat.le_add_right _ _
    by_cases hVLong : 16 * a.toWord.length ≤ v.toWord.length
    · exact Or.inl (hLongPositive hvPos hVLong)
    · obtain ⟨J, hvpre, _, _⟩ := positive_complement_word_prefix_and_deletion a hroot.2 hane n K u
        hu hvPos v rfl
      have hFreeV : Free 16 v.toWord := fun b hb => not_rank_power_sixteen_in_short_fractional
        m n hm hn hbound s hS hCore a ha v.toWord J hvpre.isInfix (lt_of_not_ge hVLong) b hb
      right
      refine ⟨[], v.toWord, [], ?_, hNil 15 le_rfl, hFreeV, hNil 15 le_rfl⟩
      simpa only [List.nil_append, List.append_nil, List.append_assoc, hQ, v] using h.word
  · obtain ⟨_, d, e, hQ, hd, he, _⟩ := hShort
    right
    exact ⟨d.toWord, [], e.toWord,
      by simpa only [List.append_nil, List.append_assoc, hQ] using h.word,
      hOldFree d hd, hNil 16 (Nat.le_succ 15), hOldFree e he⟩
  · obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, z, hD, hE, _, hLeft, hRight, hRaw, hQ⟩ := hTwo
    have hZV : z <:+: v.toWord := ⟨d₂.toWord, e₁.toWord, hRaw.symm⟩
    by_cases hVNegative : u.length ≤ n * a.toWord.length
    · obtain ⟨hVPrefix, _⟩ := complement_prefix_and_length a hroot.2 n u K hu hVNegative v rfl
      have hZPeriod := hZV.trans hVPrefix.isInfix
      have hInv : a⁻¹ ^ n ∈ relators n s := by
        simpa only [inv_pow] using relators_inv_of_core n s hN hS hCore (a ^ n) ha
      by_cases hZLong : 16 * a.toWord.length ≤ z.length
      · have huN := prefix_replicate_of_prefix_length_le a.toWord u K n hu hVNegative
        have hWordH : H.toWord = L.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ R.toWord := by
          simpa only [hLeft, hRight, List.append_assoc] using
            ((isMaximalRankOccurrence_iff n s H L₀ u R₀).mp hmax).2.1
        have hWordC : C.toWord = L.toWord ++ d₃.toWord ++ z ++ e₃.toWord ++ R.toWord := by
          simpa only [hQ, List.append_assoc] using h.word
        obtain ⟨F, v₁, v₂, G, c, J, hmaxC, hc, hfrac, hclen, hF, _hG, _, _, _, htotal⟩ :=
          exists_bounded_maximal_complement_prolongation m n hm hn hbound s hS hCore
            H C a v L R d₁ d₂ d₃ e₁ e₂ e₃ hStep.canonical ha hD hE u z
            hWordH hWordC huN rfl hRaw hULong hZLong
        have htotalQ : (u.length : ℚ) + (v₁ ++ z ++ v₂).length < ((n : ℚ) + 30) *
            a.toWord.length := by
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
            (Nat.cast_lt (α := ℚ)).mpr htotal
        have hRest : (n : ℚ) + 30 ≤ (κ + 46) + κ :=
          prepared_natural_half_pair_budget n
        have hRestMul :=
          mul_le_mul_of_nonneg_right hRest (Nat.cast_nonneg (α := ℚ) a.toWord.length)
        have hCentral : ((v₁ ++ z ++ v₂).length : ℚ) ≤ κ * c.toWord.length := by
          rw [hclen]
          have hsum := htotalQ.trans_le hRestMul
          rw [add_mul] at hsum
          exact (lt_of_add_lt_add_left ((add_lt_add_left hlarge _).trans hsum)).le
        obtain ⟨d, I, hd, hdlen, hseed⟩ := exists_aligned_rank_period m n hm hn hbound s hS
          hCore a⁻¹ hInv z n hZPeriod
        have hdlen' : d.toWord.length = a.toWord.length := by
          simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hdlen
        have hFL := congrArg List.length hF
        simp only [List.length_append] at hFL
        have hStart : F.length ≤ L.toWord.length + d₃.toWord.length := by
          rw [hFL]
          exact Nat.le_add_right _ _
        have hEnd : L.toWord.length + d₃.toWord.length + z.length ≤
            F.length + (v₁ ++ z ++ v₂).length := by
          rw [hFL]
          simpa only [List.length_append, Nat.add_assoc] using
            (Nat.le_add_right (F.length + v₁.length + z.length) v₂.length)
        exact Or.inl (not_hasLargeRankPower_of_bounded_retained_middle
          m n hm hn hbound s hS hCore κ hκ C L R d c d₃.toWord z e₃.toWord F (v₁ ++ z ++ v₂) G
          hWordC hBoundL hBoundR hd hc I J hseed hfrac (by simpa only [hdlen'] using hZLong) hmaxC
          hStart hEnd hCentral
          (hOldFree d₃ hD.free.2.2) (hOldFree e₃ hE.free.2.2))
      · have hZLength : z.length < 16 * a⁻¹.toWord.length := by
          simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using lt_of_not_ge hZLong
        have hZFree : Free 16 z := fun b hb => not_rank_power_sixteen_in_short_fractional
          m n hm hn hbound s hS hCore a⁻¹ hInv z n hZPeriod hZLength b hb
        exact Or.inr (hShortTwo d₃ e₃ z hQ hD.free.2.2 hE.free.2.2 hZFree)
    · have hVPositive : n * a.toWord.length ≤ u.length := (lt_of_not_ge hVNegative).le
      obtain ⟨J, hvpre, _, _⟩ := positive_complement_word_prefix_and_deletion a hroot.2 hane n K u
          hu hVPositive v rfl
      have hZPeriod := hZV.trans hvpre.isInfix
      by_cases hZLong : 16 * a.toWord.length ≤ z.length
      · exact Or.inl (hLongPositive hVPositive (hZLong.trans hZV.length_le))
      · have hZFree : Free 16 z := fun b hb => not_rank_power_sixteen_in_short_fractional
          m n hm hn hbound s hS hCore a ha z J hZPeriod (lt_of_not_ge hZLong) b hb
        exact Or.inr (hShortTwo d₃ e₃ z hQ hD.free.2.2 hE.free.2.2 hZFree)

end RankPreparedProductHypotheses.bounded_or_short_free_terminal_middle

open RankPreparedProductHypotheses.bounded_or_short_free_terminal_middle

/-- A terminal prepared middle is bounded, or consists of a sixteen-free
middle between two fifteen-free fragments. -/
theorem RankPreparedProductHypotheses.bounded_or_short_free_terminal_middle
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    {A B p₀ q₀ X C L Q R U V : FreeGroup (Fin m)}
    (h : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (hA : A ∈ canonicalWords n s) (hB : B ∈ canonicalWords n s) :
    (¬ HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46 + 31) C) ∨
      ∃ D Z E : List (Fin m × Bool), C.toWord = (L.toWord ++ D) ++ Z ++ (E ++ R.toWord) ∧
        (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
          ¬ (List.replicate 15 b.toWord).flatten <:+: D) ∧
        (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
          ¬ (List.replicate 16 b.toWord).flatten <:+: Z) ∧
        (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
          ¬ (List.replicate 15 b.toWord).flatten <:+: E) := by
  have hN : 0 < n := (Nat.zero_lt_succ 490).trans_le hbound
  have hS : 0 < s := (Nat.zero_lt_succ 1).trans_le hs
  let κ : ℚ := ((n / 2 : ℕ) : ℚ) + 46
  let Free (q : ℕ) (W : List (Fin m × Bool)) :=
    ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s → ¬(List.replicate q b.toWord).flatten <:+: W
  have hCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hBoundA := (canonical_source_previous_rank_and_natural_half_bound
    m n hm hn hbound s hs triangles hprev A hA).2
  have hBoundB := (canonical_source_previous_rank_and_natural_half_bound
    m n hm hn hbound s hs triangles hprev B hB).2
  have hBoundL : ¬ HasLargeRankPower n s κ L := not_hasLargeRankPower_of_infix hBoundA
    (show L.toWord <+: A.toWord from ⟨U.toWord ++ X.toWord, by simpa only [List.append_assoc]
        using h.left.symm⟩).isInfix
  have hBoundR : ¬ HasLargeRankPower n s κ R := not_hasLargeRankPower_of_infix hBoundB
    (show R.toWord <:+ B.toWord from ⟨X⁻¹.toWord ++ V.toWord, by simpa only [List.append_assoc]
        using h.right.symm⟩).isInfix
  have hPromote (W : List (Fin m × Bool)) (q q' : ℕ) (hq : q ≤ q') (hFree : Free q W) : Free q'
      W := by
    intro b hb hsub
    exact hFree b hb ((flatten_replicate_prefix b.toWord hq).isInfix.trans hsub)
  have hOldFree (D : FreeGroup (Fin m)) (hD : IsPowerFreeModulo n (s - 1) 15 D) : Free 15
      D.toWord :=
    not_rank_power_fifteen_in_free_fragment n s hN hS D hD D.toWord (List.infix_refl _)
  have hNil (q : ℕ) (hq : 15 ≤ q) : Free q [] := by
    have hOne := hOldFree 1 (isPowerFreeModulo_one n (s - 1) 15 (Nat.zero_lt_succ 14))
    rw [FreeGroup.toWord_one] at hOne
    exact hPromote [] 15 q hq hOne
  rcases h.initial_or_selected_last_step_with_original_contexts with ⟨hC, hL, hR⟩ |
    ⟨H, P, M, S, hStep, hPA, hSB, hFreeM⟩
  · obtain ⟨e₁, e₂, e₃, hTriangle⟩ := h.old_triangle
    obtain ⟨hTri, _, _, _, hWord⟩ :=
      (triangleRealizes_iff n (s - 1) A B p₀ q₀ X e₁ e₂ e₃).mp hTriangle
    right
    refine ⟨e₃.toWord, [], [], ?_, hOldFree e₃ hTri.free.2.2,
      hNil 16 (Nat.le_succ 15), hNil 15 le_rfl⟩
    simpa only [hL, hR, hC, List.nil_append, List.append_nil, List.append_assoc] using hWord
  obtain ⟨L₀, u, R₀, x, y, a, K, hmax, ha, hu, hlargeOld, htarget, hPword, hSword,
    hUword, _, _, hGeometry⟩ := hStep.witness
  have hlarge : (κ + 46) * a.toWord.length < (u.length : ℚ) :=
    (mul_le_mul_of_nonneg_right
      (add_le_add (add_le_add (natural_half_le_rational_half n) le_rfl) le_rfl)
      (Nat.cast_nonneg _)).trans_lt hlargeOld
  let v := (a ^ n)⁻¹ * FreeGroup.mk u
  have hroot := root_properties_of_pow_mem_relators n s hN hS a ha
  have hane : a.toWord ≠ [] := fun hz => hroot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  have hLA : L₀ <+: A.toWord := (show L₀ <+: P.toWord from ⟨x, hPword.symm⟩).trans hPA
  have hRB : R₀ <:+ B.toWord := (show R₀ <:+ S.toWord from ⟨y, hSword.symm⟩).trans hSB
  have hL₀ : (FreeGroup.mk L₀).toWord = L₀ := by
    rw [FreeGroup.toWord_mk, (FreeGroup.isReduced_toWord.infix hLA.isInfix).reduce_eq]
  have hR₀ : (FreeGroup.mk R₀).toWord = R₀ := by
    rw [FreeGroup.toWord_mk, (FreeGroup.isReduced_toWord.infix hRB.isInfix).reduce_eq]
  have hBoundL₀ : ¬HasLargeRankPower n s κ (FreeGroup.mk L₀) :=
    not_hasLargeRankPower_of_infix hBoundA (by rw [hL₀]; exact hLA.isInfix)
  have hBoundR₀ : ¬HasLargeRankPower n s κ (FreeGroup.mk R₀) :=
    not_hasLargeRankPower_of_infix hBoundB (by rw [hR₀]; exact hRB.isInfix)
  obtain ⟨tailA, hTailA⟩ := hPA
  obtain ⟨headB, hHeadB⟩ := hSB
  have hxA : x <:+: A.toWord := ⟨L₀, tailA, by simpa only [hPword, List.append_assoc] using hTailA⟩
  have hyB : y <:+: B.toWord := ⟨headB, R₀, by simpa only [hSword, List.append_assoc] using hHeadB⟩
  have hxU : x <:+: u := by rw [hUword]; exact List.infix_append_left.trans List.infix_append_left
  have hyU : y <:+: u := by rw [hUword]; exact List.infix_append_right
  have hMU : M.toWord <:+: u := ⟨x, y, hUword.symm⟩
  have hxBound := rank_fractional_infix_length_le_of_bounded n s hN hS
    κ A a hBoundA ha K x hxA (hxU.trans hu.isInfix)
  have hyBound := rank_fractional_infix_length_le_of_bounded n s hN hS
    κ B a hBoundB ha K y hyB (hyU.trans hu.isInfix)
  have hMBound := rank_fractional_infix_length_lt_of_rank_power_free m n hm hn hbound s hS
    hCore a ha 46 K M.toWord M.toWord hFreeM (List.infix_refl _) (hMU.trans hu.isInfix)
  have hUpper : (u.length : ℚ) < (2 * κ + 46) * a.toWord.length := by
    have hMiddleQ : (M.toWord.length : ℚ) < 46 * a.toWord.length := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr hMBound
    simp only [hUword, List.length_append, Nat.cast_add, add_assoc]
    calc
      _ < κ * a.toWord.length + (46 * a.toWord.length + κ * a.toWord.length) :=
        add_lt_add_of_le_of_lt hxBound (add_lt_add_of_lt_of_le hMiddleQ hyBound)
      _ = _ := by
        rw [add_comm (46 * (a.toWord.length : ℚ)), ← add_assoc, ← add_mul, ← two_mul, ← add_mul]
  have hκ : 0 ≤ κ :=
    add_nonneg (Nat.cast_nonneg _)
      (show (0 : ℚ) ≤ 46 from Nat.cast_nonneg (α := ℚ) 46)
  have hκ₄₆ : κ + 46 ≤ n := by
    have hHalf : (92 : ℚ) ≤ (n : ℚ) / 2 :=
      prepared_half_ge_of_twice_le (k := 92) ((Nat.le_add_right 184 307).trans hbound)
    have hsum : (46 : ℚ) + 46 = 92 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        congrArg (fun t : ℕ => (t : ℚ)) (show 46 + 46 = 92 from rfl)
    calc
      κ + 46 ≤ (n : ℚ) / 2 + 46 + 46 :=
        add_le_add (add_le_add (natural_half_le_rational_half n) le_rfl) le_rfl
      _ = (n : ℚ) / 2 + 92 := by rw [add_assoc, hsum]
      _ ≤ (n : ℚ) / 2 + (n : ℚ) / 2 := add_le_add_right hHalf _
      _ = n := add_halves _
  have hULong : 15 * a.toWord.length ≤ u.length := by
    have hth : (15 : ℚ) ≤ κ + 46 := by
      have hcast : (15 : ℚ) ≤ 46 := by
        simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr
          (show 15 ≤ (46 : ℕ) from Nat.le_add_right 15 31)
      exact hcast.trans (le_add_of_nonneg_left hκ)
    apply (Nat.cast_le (α := ℚ)).mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      ((mul_le_mul_of_nonneg_right hth (Nat.cast_nonneg _)).trans hlarge.le)
  have hLongPositive (hPos : n * a.toWord.length ≤ u.length)
      (hLong : 16 * a.toWord.length ≤ v.toWord.length) :
      ¬ HasLargeRankPower n s (κ + 31) C :=
    not_hasLargeRankPower_positive_preparation_target m n hm hn hbound s hS hCore κ hκ hκ₄₆
      H a C v hStep.canonical L₀ u R₀ hmax ha K hu hPos rfl hLong hUpper hBoundL₀ hBoundR₀ htarget
  have hShortTwo (d e : FreeGroup (Fin m)) (z : List (Fin m × Bool))
      (hMiddle : Q.toWord = d.toWord ++ z ++ e.toWord)
      (hD : IsPowerFreeModulo n (s - 1) 15 d) (hE : IsPowerFreeModulo n (s - 1) 15 e)
      (hZ : Free 16 z) :
      ∃ D Z E : List (Fin m × Bool), C.toWord = (L.toWord ++ D) ++ Z ++ (E ++ R.toWord) ∧
        Free 15 D ∧ Free 16 Z ∧ Free 15 E := by
    refine ⟨d.toWord, z, e.toWord, ?_, hOldFree d hD, hZ, hOldFree e hE⟩
    simpa only [hMiddle, List.append_assoc] using h.word
  exact bound_the_prepared_middle hm hn hbound h hN hS hCore hBoundL hBoundR hOldFree hNil
    H P M S hStep L₀ u R₀ a K hmax ha hu hGeometry hlarge hroot hane hκ hULong
    hLongPositive hShortTwo

end BurnsideX.Proof

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- At most one maximal occurrence in the actual prepared product exceeds
the forced long-side threshold of a marginal complementary row. -/
theorem RankPreparedProductHypotheses.large_marks_eq
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    {A B p₀ q₀ X C L Q R U V : FreeGroup (Fin m)}
    (h : RankPreparedProductHypotheses m n s ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (hA : A ∈ canonicalWords n s) (hB : B ∈ canonicalWords n s)
    (X₁ u Y₁ X₂ v Y₂ : List (Fin m × Bool))
    (hmaxU : IsMaximalRankOccurrence n s C X₁ u Y₁)
    (hmaxV : IsMaximalRankOccurrence n s C X₂ v Y₂)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n s) (hb : b ^ n ∈ relators n s)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hLargeU : ((n : ℚ) - 169) * a.toWord.length < (u.length : ℚ))
    (hLargeV : ((n : ℚ) - 169) * b.toWord.length < (v.length : ℚ)) :
    X₁ = X₂ ∧ u = v ∧ Y₁ = Y₂ := by
  have hN : 0 < n := (Nat.zero_lt_succ 490).trans_le hbound
  have hS : 0 < s := (Nat.zero_lt_succ 1).trans_le hs
  rcases h.bounded_or_short_free_terminal_middle hm hn hbound hs hprev hA hB with hsmall |
    ⟨D, Z, E, hword, hD, hZ, hE⟩
  · have hth : ((n / 2 : ℕ) : ℚ) + 46 + 31 ≤ (n : ℚ) - 169 := by
      have h31 : (15 : ℚ) + 16 = 31 := (Nat.cast_add 15 16).symm
      rw [← h31, ← add_assoc]
      exact prepared_short_seam_budget ((Nat.le_add_right 491 0).trans hbound)
    have hsmallU := rank_fractional_infix_length_le_of_bounded n s hN hS
      (((n / 2 : ℕ) : ℚ) + 46 + 31) C a hsmall ha K u
      (show u <:+: C.toWord from ⟨X₁, Y₁,
        ((isMaximalRankOccurrence_iff n s C X₁ u Y₁).mp hmaxU).2.1.symm⟩) hu.isInfix
    exact False.elim (hLargeU.not_ge (hsmallU.trans
      (mul_le_mul_of_nonneg_right hth (Nat.cast_nonneg _))))
  · have hCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
      fun i hi => (hprev i hi).toRankCoreHypotheses
    have hBoundA := (canonical_source_previous_rank_and_natural_half_bound
      m n hm hn hbound s hs triangles hprev A hA).2
    have hBoundB := (canonical_source_previous_rank_and_natural_half_bound
      m n hm hn hbound s hs triangles hprev B hB).2
    have hL : L.toWord <+: A.toWord := ⟨U.toWord ++ X.toWord, by
      simpa only [List.append_assoc] using h.left.symm⟩
    have hR : R.toWord <:+ B.toWord := ⟨X⁻¹.toWord ++ V.toWord, by
      simpa only [List.append_assoc] using h.right.symm⟩
    exact prepared_large_marks_eq_of_short_free_middle m n hm hn hbound s hS hCore C L R D Z E hword
      (not_hasLargeRankPower_of_infix hBoundA hL.isInfix)
      (not_hasLargeRankPower_of_infix hBoundB hR.isInfix) hD hZ hE X₁ u Y₁ X₂ v Y₂
      hmaxU hmaxV a b ha hb K J hu hv hLargeU hLargeV

end BurnsideX.Proof

/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CapLetterBound
import LeanPool.BurnsideX.Proof.Semicanonical.RefinementStart
import LeanPool.BurnsideX.Proof.Semicanonical.RefinementTermination
import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # A narrow representative of a normalized product with one letter -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem half_add_nat_le (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    (n : ℚ) / 2 + (a : ℚ) ≤ (n : ℚ) / 2 + (b : ℚ) :=
  add_le_add_right (Nat.cast_le.mpr h) _

private theorem half_add_nat_add (n a b : ℕ) :
    (n : ℚ) / 2 + (a : ℚ) + (b : ℚ) = (n : ℚ) / 2 + ((a + b : ℕ) : ℚ) := by
  rw [Nat.cast_add, add_assoc]

private theorem half_add_fortysix_le_sub (n : ℕ) (hbound : 491 ≤ n) :
    (n : ℚ) / 2 + 46 ≤ (n : ℚ) - 108 := by
  have hn308 : (308 : ℕ) ≤ n := (show 308 ≤ 491 from Nat.le_add_right 308 183).trans hbound
  have hhalf : (154 : ℚ) ≤ (n : ℚ) / 2 := by
    apply (le_div_iff₀ (show (0 : ℚ) < 2 from zero_lt_two)).mpr
    have hcast : ((154 * 2 : ℕ) : ℚ) ≤ n := Nat.cast_le.mpr hn308
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  apply (le_sub_iff_add_le).mpr
  have hsum : (n : ℚ) / 2 + 46 + 108 = (n : ℚ) / 2 + 154 := by
    have h : (n : ℚ) / 2 + (46 : ℕ) + (108 : ℕ) = (n : ℚ) / 2 + (154 : ℕ) :=
      half_add_nat_add n 46 108
    simpa only [Nat.cast_ofNat] using h
  rw [hsum]
  exact (add_le_add_right hhalf ((n : ℚ) / 2)).trans_eq (add_halves _)

/-- An offending occurrence crosses the cut between the retained input and
the free cap followed by at most one letter. Scanning from the cap end makes
the already passed flank bounded by fifteen. The refinement stays within the
auxiliary equivalence band and reaches a representative bounded by half the
exponent plus 46. -/
theorem exists_refined_representative_of_correction_cap (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (W p d q : FreeGroup (Fin m)) (hWcan : W ∈ canonicalWords n (s - 1))
    (hword : W.toWord = p.toWord ++ d.toWord ++ q.toWord)
    (hpSmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) p)
    (hd : IsPowerFreeModulo n (s - 1) 15 d) (hqLen : q.toWord.length ≤ 1) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B ∧
      IsSemicanonicalTurnEquivalent n s W B ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) W B := by
  let θ : ℚ := (n : ℚ) / 2 + 15
  let κ : ℚ := (n : ℚ) / 2 + 46
  let lo : ℚ := (n : ℚ) / 2 + 46
  let μ : ℚ := (n : ℚ) / 2 + 77
  have hnPos : 0 < n := (Nat.succ_pos 490).trans_le hbound
  have hnHalf : (0 : ℚ) ≤ (n : ℚ) / 2 :=
    div_nonneg (Nat.cast_nonneg n) zero_le_two
  have hθmin : (n : ℚ) / 2 + 15 ≤ θ :=
    half_add_nat_le n (show 15 ≤ 15 from Nat.le_add_right 15 0)
  have h15θ : (15 : ℚ) ≤ θ :=
    (show (15 : ℚ) ≤ (n : ℚ) / 2 + 15 from by
      simpa only [zero_add] using add_le_add_left hnHalf (15 : ℚ)).trans hθmin
  have hθLo : θ ≤ lo := half_add_nat_le n (show 15 ≤ 46 from Nat.le_add_right 15 31)
  have hLoκ : lo ≤ κ := half_add_nat_le n (show 46 ≤ 46 from Nat.le_add_right 46 0)
  have hκμ : κ ≤ μ := half_add_nat_le n (show 46 ≤ 77 from Nat.le_add_right 46 31)
  have h61μ : (n : ℚ) / 2 + 61 ≤ μ :=
    half_add_nat_le n (show 61 ≤ 77 from Nat.le_add_right 61 16)
  have hθsum : θ + 31 = κ := by
    have h : (n : ℚ) / 2 + (15 : ℕ) + (31 : ℕ) = (n : ℚ) / 2 + (46 : ℕ) :=
      half_add_nat_add n 15 31
    simpa only [θ, κ, Nat.cast_ofNat] using h
  have hκsum : κ + 31 = μ := by
    have h : (n : ℚ) / 2 + (46 : ℕ) + (31 : ℕ) = (n : ℚ) / 2 + (77 : ℕ) :=
      half_add_nat_add n 46 31
    simpa only [κ, μ, Nat.cast_ofNat] using h
  have hκmax : κ ≤ (n : ℚ) - 108 := half_add_fortysix_le_sub n hbound
  have hκhi : κ + 31 ≤ ((n - 46 : ℕ) : ℚ) := by
    rw [hκsum]
    exact auxiliary_turn_band_bound n hbound
  have hInv {C : FreeGroup (Fin m)} {τ : ℚ} (h : ¬HasLargeRankPower n s τ C) :
      ¬HasLargeRankPower n s τ C⁻¹ := by
    intro hlarge
    apply h
    simpa only [inv_inv] using hlarge.inv_of_core n s hnPos hs hprev
  by_cases hsmallW : ¬HasLargeRankPower n s κ W
  · exact ⟨W, hWcan, hsmallW, (isSemicanonicalTurnEquivalent_iff n s W W).mpr
      ⟨⟨hWcan, fun h => hsmallW (h.mono_threshold hκμ)⟩,
        ⟨hWcan, fun h => hsmallW (h.mono_threshold hκμ)⟩, .refl⟩, .refl⟩
  have hLoNonneg : 0 ≤ lo := by
    change 0 ≤ (n : ℚ) / 2 + 46
    exact add_nonneg hnHalf (Nat.cast_nonneg (46 : ℕ))
  have hW61 : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) W := by
    have hsum : lo + 15 = (n : ℚ) / 2 + 61 := by
      have h : (n : ℚ) / 2 + (46 : ℕ) + (15 : ℕ) = (n : ℚ) / 2 + (61 : ℕ) :=
        half_add_nat_add n 46 15
      simpa only [lo, Nat.cast_ofNat] using h
    rw [← hsum]
    exact not_hasLargeRankPower_of_cap_and_last_letter m n hm hn hbound s hs hprev
      lo hLoNonneg p d q W hword hpSmall hd hqLen
  let cap := FreeGroup.mk (d.toWord ++ q.toWord)
  have hWshape : W.toWord = p.toWord ++ (d.toWord ++ q.toWord) := by
    simpa only [List.append_assoc] using hword
  have hcapRed : FreeGroup.IsReduced (d.toWord ++ q.toWord) := by
    have hred : FreeGroup.IsReduced (p.toWord ++ (d.toWord ++ q.toWord)) :=
      hWshape ▸ FreeGroup.isReduced_toWord
    exact hred.right_of_append
  have hcapWord : cap.toWord = d.toWord ++ q.toWord := by
    rw [FreeGroup.toWord_mk, hcapRed.reduce_eq]
  have hcapSmall : ¬HasLargeRankPower n s 15 cap := by
    have hword : cap.toWord = (1 : FreeGroup (Fin m)).toWord ++ d.toWord ++ q.toWord := by
      rw [hcapWord, FreeGroup.toWord_one, List.nil_append]
    simpa only [zero_add] using not_hasLargeRankPower_of_cap_and_last_letter
      m n hm hn hbound s hs hprev 0 le_rfl 1 d q cap hword
      (not_hasLargeRankPower_one n s 0 le_rfl) hd hqLen
  let U := W⁻¹
  have hUcan : U ∈ canonicalWords n (s - 1) := canonicalWords_inv (hprev (s - 1) le_rfl) W hWcan
  have hUsplit : U.toWord = cap⁻¹.toWord ++ p⁻¹.toWord := by
    have hw : W.toWord = p.toWord ++ cap.toWord := by rw [hcapWord, hWshape]
    simp only [U, FreeGroup.toWord_inv, hw, FreeGroup.invRev_append]
  have hUlarge : HasLargeRankPower n s κ U :=
    (Classical.not_not.mp hsmallW).inv_of_core n s hnPos hs hprev
  have h16κ : (16 : ℚ) ≤ κ := by
    have h16 : (16 : ℕ) ≤ 46 := Nat.le_add_right 16 30
    exact ((Nat.cast_le (α := ℚ)).mpr h16).trans (by
      change (46 : ℚ) ≤ (n : ℚ) / 2 + 46
      simpa only [zero_add] using add_le_add_left hnHalf (46 : ℚ))
  obtain ⟨L, u, R, a, K, hmax, ha, hu, hmeasure⟩ :=
    hUlarge.exists_maximal_occurrence m n hm hn hbound s hs hprev κ h16κ U
  have hmeasureLo : lo * a.toWord.length < (u.length : ℚ) :=
    (mul_le_mul_of_nonneg_right hLoκ (Nat.cast_nonneg _)).trans_lt hmeasure
  have hword := ((isMaximalRankOccurrence_iff n s U L u R).mp hmax).2.1
  have hUlen : cap⁻¹.toWord.length + p⁻¹.toWord.length = L.length + u.length + R.length := by
    rw [← List.length_append, ← hUsplit, hword, List.length_append, List.length_append]
  have hLpos : L.length ≤ cap⁻¹.toWord.length := le_of_not_gt fun h => by
    have hsub : u <:+: p⁻¹.toWord :=
      isInfix_of_literal_interval_containment U.toWord L u R cap⁻¹.toWord p⁻¹.toWord []
        hword (by simpa only [List.append_nil] using hUsplit) h.le
        ((Nat.le_add_right (L.length + u.length) R.length).trans_eq hUlen.symm)
    exact hmeasureLo.not_ge (rank_fractional_infix_length_le_of_bounded n s hnPos hs lo p⁻¹ a
      (hInv hpSmall) ha K u hsub hu.isInfix)
  have hRpos : cap⁻¹.toWord.length ≤ L.length + u.length := le_of_not_gt fun h => by
    have hsub : u <:+: cap⁻¹.toWord :=
      isInfix_of_literal_interval_containment U.toWord L u R [] cap⁻¹.toWord p⁻¹.toWord
        hword (by simpa only [List.nil_append] using hUsplit) (Nat.zero_le _) (by
          simpa only [List.length_nil, Nat.zero_add] using h.le)
    have hsize := rank_fractional_infix_length_le_of_bounded n s hnPos hs 15 cap⁻¹ a
      (hInv hcapSmall) ha K u hsub hu.isInfix
    exact hmeasureLo.not_ge (hsize.trans
      (mul_le_mul_of_nonneg_right (h15θ.trans hθLo) (Nat.cast_nonneg _)))
  have hLeft : ¬HasLargeRankPower n s θ (FreeGroup.mk L) := by
    have hL : L <+: U.toWord := ⟨u ++ R, by simpa only [List.append_assoc] using hword.symm⟩
    have hCap : cap⁻¹.toWord <+: U.toWord := ⟨p⁻¹.toWord, hUsplit.symm⟩
    have hsub := List.prefix_of_prefix_length_le hL hCap hLpos
    have hsmall := hInv hcapSmall
    have hLb : ¬HasLargeRankPower n s 15 (FreeGroup.mk L) := by
      apply not_hasLargeRankPower_of_infix hsmall
      rw [FreeGroup.toWord_mk, hmax.reduced_parts.1.reduce_eq]
      exact hsub.isInfix
    exact fun h => hLb (h.mono_threshold h15θ)
  have hRight : ¬HasLargeRankPower n s κ (FreeGroup.mk R) := by
    have hR : R <:+ U.toWord := ⟨L ++ u, hword.symm⟩
    have hp : p⁻¹.toWord <:+ U.toWord := ⟨cap⁻¹.toWord, hUsplit.symm⟩
    have hlen : R.length ≤ p⁻¹.toWord.length := Nat.le_of_add_le_add_left
      ((Nat.add_le_add_right hRpos R.length).trans_eq hUlen.symm)
    have hsub := List.suffix_of_suffix_length_le hR hp hlen
    have hRb : ¬HasLargeRankPower n s lo (FreeGroup.mk R) := by
      apply not_hasLargeRankPower_of_infix (hInv hpSmall)
      rw [FreeGroup.toWord_mk, hmax.reduced_parts.2.2.reduce_eq]
      exact hsub.isInfix
    exact fun h => hRb (h.mono_threshold hLoκ)
  have hUsmall : ¬HasLargeRankPower n s (κ + 31) U := by
    rw [hκsum]
    exact fun h => hInv hW61 (h.mono_threshold h61μ)
  have hUmeasure := hmax.length_le_of_not_hasLargeRankPower n s hnPos hs (κ + 31)
    U L u R a ha K hu hUsmall
  have hhighNat : u.length ≤ (n - 46) * a.toWord.length :=
    (Nat.cast_le (α := ℚ)).mp (by
      rw [Nat.cast_mul]
      exact hUmeasure.trans (mul_le_mul_of_nonneg_right hκhi (Nat.cast_nonneg _)))
  have hθMeasure : θ * a.toWord.length ≤ (u.length : ℚ) :=
    (mul_le_mul_of_nonneg_right hθLo (Nat.cast_nonneg _)).trans hmeasureLo.le
  have hθκ := hθLo.trans hLoκ
  obtain ⟨C, M, v, T, b, J, hturn, hforward, hboundedC, hmaxC, hb, hv, hblen,
      hlower, hcomplement, _, hprefix, hgeometry⟩ :=
    exists_bounded_long_rank_turn m n hm hn hbound s hs hprev κ θ hθmin hθκ U a hUcan ha L u R K
        hmax hu
      (fun h => hLeft (h.mono_threshold hθκ)) hRight hθMeasure hhighNat
  have hfirstTurn : IsRankTurnAtLeast n s θ U C := (isRankTurnAtLeast_iff n s θ U C).mpr
    ⟨hUcan, L, u, R, a, K, hmax, ha, hu, hθMeasure, hforward⟩
  obtain ⟨hcompLong, hcompShort⟩ := refinement_complement_bounds n a.toWord.length u.length v.length
    hbound θ κ hθmin hκmax hUmeasure hlower hcomplement
  obtain ⟨P, Y, seed, Z, S, c, I, hCword, _, _, hS, hc, hseed, hseedLong, hstart, hend, hY,
      hZ⟩ := hgeometry
  have hstate : SemicanonicalRefinementHypotheses m n s θ κ C P Y seed Z S M v T c b :=
    { canonical := hturn.mem_canonicalWords (hprev (s - 1) le_rfl)
      bounded := hboundedC
      word := hCword
      tail_bounded := hS
      seed_relator := hc
      seed_fractional := ⟨I, hseed⟩
      seed_long := hseedLong
      maximal := hmaxC
      relator := hb
      fractional := ⟨J, hv⟩
      long := by simpa only [hblen] using hcompLong
      short := by simpa only [hblen] using hcompShort.le
      seed_start := hstart
      seed_end := hend
      passed := hprefix θ hθmin hLeft
      left_free := hY
      right_free := hZ }
  obtain ⟨B, hBcan, hBsmall, hpath⟩ :=
    exists_terminal_semicanonical_refinement m n hm hn hbound s hs hprev θ κ hθmin
      hθsum.le hκmax hκhi C P Y seed Z S M v T c b hstate
  have hBκ : ¬HasLargeRankPower n s κ B := by simpa only [hθsum] using hBsmall
  have hfull := hpath.head ⟨hUsmall, hboundedC, hfirstTurn⟩
  have hequiv : IsSemicanonicalTurnEquivalent n s U B := by
    refine (isSemicanonicalTurnEquivalent_iff n s U B).mpr
      ⟨⟨hUcan, by simpa only [hκsum] using hUsmall⟩,
       ⟨hBcan, fun h => hBκ (h.mono_threshold hκμ)⟩, ?_⟩
    apply Relation.ReflTransGen.mono _ _ _ hfull
    intro D E h
    have ht := h.2.2.mono_threshold h15θ
    exact ⟨⟨((isRankTurnAtLeast_iff n s 15 D E).mp ht).1, by simpa only [hκsum] using h.1⟩,
      ⟨ht.isRankTurn.mem_canonicalWords (hprev (s - 1) le_rfl), by simpa only [hκsum] using
          h.2.1⟩, ht⟩
  refine ⟨B⁻¹, canonicalWords_inv (hprev (s - 1) le_rfl) B hBcan, hInv hBκ, ?_, ?_⟩
  · simpa only [U, inv_inv] using hequiv.inv m n hm hn hbound s hs hprev
  · have hinv := Relation.ReflTransGen.lift (fun D : FreeGroup (Fin m) => D⁻¹)
      (fun _ _ h => h.2.2.inv m n hm hn hbound s hs hprev) _ _ hfull
    simpa only [Function.onFun, U, inv_inv] using hinv

/-- A normalized product with one signed letter has a narrow representative
in its actual bounded-turn equivalence class. -/
theorem exists_refined_letter_representative (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A)
    (x : Fin m × Bool) (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1)) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) B ∧
      IsSemicanonicalTurnEquivalent n s (rankCanonicalForm n (s - 1) (A * FreeGroup.mk [x])) B ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15))
        (rankCanonicalForm n (s - 1) (A * FreeGroup.mk [x])) B := by
  rcases hselected : triangles (s - 1) A (FreeGroup.mk [x]) with ⟨p, q, X, d₁, d₂, d₃⟩
  have hreal : TriangleRealizes n (s - 1) A (FreeGroup.mk [x]) p q X d₁ d₂ d₃ := by
    simpa only [hselected] using ((hprev (s - 1) le_rfl).triangle A hA _ hx).1
  obtain ⟨htri, hleft, hright, _, hout⟩ :=
    (triangleRealizes_iff n (s - 1) A (FreeGroup.mk [x]) p q X d₁ d₂ d₃).mp hreal
  have hpA : p.toWord <+: A.toWord :=
    ⟨d₁.toWord ++ X.toWord, by simpa only [List.append_assoc] using hleft.symm⟩
  have hxword : (FreeGroup.mk [x]).toWord = [x] := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq FreeGroup.IsReduced.singleton]
  have hqSuffix : q.toWord <:+ (FreeGroup.mk [x]).toWord :=
    ⟨X⁻¹.toWord ++ d₂.toWord, hright.symm⟩
  exact exists_refined_representative_of_correction_cap m n hm hn hbound s hs hprev
    _ p d₃ q (rankCanonicalForm_mem (hprev (s - 1) le_rfl) _) hout
    (not_hasLargeRankPower_of_infix hsmallA hpA.isInfix) htri.free.2.2
    (hqSuffix.length_le.trans_eq (congrArg List.length hxword))

end BurnsideX.Proof

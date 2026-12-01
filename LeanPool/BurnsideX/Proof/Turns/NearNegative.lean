/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PaddedFactors
public import LeanPool.BurnsideX.Proof.Turns.SecondTriangle
public import LeanPool.BurnsideX.Proof.Turns.NoMiddle
public import LeanPool.BurnsideX.Proof.Turns.ComplementReduced
public import LeanPool.BurnsideX.ART.Turns.ComplementLength

/-! # The three short-complement output positions when k<n -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Below n whole periods, a turn either retains a nonempty part of its
inverse complement or has one of the two no-middle outputs. Its final right
context is a proper suffix of a^14 b R in every case. -/
theorem exists_near_negative_turn_output (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a A v : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hA : A ∈ canonicalWords n (r - 1)) (L u R b : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (k : ℕ) (hb : b <+: a.toWord) (hbshort : b.length < a.toWord.length)
    (hk : 15 ≤ k) (hkn : k < n)
    (hu : u = (List.replicate k a.toWord).flatten ++ b)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u) :
    ∃ B p q d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1) (FreeGroup.mk L * v * FreeGroup.mk R) ∧
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧
      IsCanonicalTriangle n (r - 1) e₁ e₂ e₃ ∧ L = p.toWord ++ d₁.toWord ∧
      q.toWord <:+ (List.replicate 14 a.toWord).flatten ++ b ++ R ∧
      q.toWord.length < ((List.replicate 14 a.toWord).flatten ++ b ++ R).length ∧
      ((∃ v' : List (Fin m × Bool), v' ≠ [] ∧ R = e₂.toWord ++ q.toWord ∧
          v.toWord = d₂.toWord ++ v' ++ e₁.toWord ∧
          B.toWord = p.toWord ++ d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord ∧
          v.toWord.length < v'.length + 30 * a.toWord.length) ∨
        (∃ D' : List (Fin m × Bool), D' ≠ [] ∧ D' <+: d₃.toWord ∧
          B.toWord = p.toWord ++ D' ++ e₃.toWord ++ q.toWord) ∨
        ∃ L' : List (Fin m × Bool), L' <+: L ∧
          B.toWord = L' ++ e₃.toWord ++ q.toWord) := by
  have haprop := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    haprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hlength (N : ℕ) : (List.replicate N a.toWord).flatten.length = N * a.toWord.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  have hup : u <+: (List.replicate (k + 1) a.toWord).flatten := by
    rw [hu, List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr hb
  have hulen : u.length < n * a.toWord.length := by
    have hmul := Nat.mul_le_mul_right a.toWord.length (show k + 1 ≤ n by omega)
    rw [Nat.add_mul, one_mul] at hmul
    rw [hu, List.length_append, hlength]
    omega
  obtain ⟨hvprefix, hsum⟩ := complement_prefix_and_length a haprop.2 n u (k + 1) hup hulen.le v hv
  have hvne : v ≠ 1 := by
    intro hzero
    rw [hzero, FreeGroup.toWord_one, List.length_nil, Nat.add_zero] at hsum
    omega
  have hcomplement := hmax.isReduced_complement m n hm hn hbound r hprev A L u R
    a ha k b hb hu v hv hvne
  have hword : A.toWord = L ++ (List.replicate k a.toWord).flatten ++ b ++ R := by
    simpa only [hu, List.append_assoc] using
      (((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1)
  obtain ⟨Y, X, Z₁, Z₂, Z₃, hZ₁, hZ₂, hZ₃, hw₁, hw₂, hw₃, hnormalize⟩ :=
    exists_canonical_padded_turn_factors m n hm hn hbound r hr hprev
      a A v ha hA L b R hb k 30 hk (by omega) (by omega) hword (by simpa only [← hu] using hv)
  obtain ⟨p, _, d₁, d₂, d₃, V₀, hD, hL, hUV, _, hF, hretained, _⟩ :=
    exists_first_turn_triangle_from_outer_caps m n hm hn hbound r hr hprev
      a A Z₁ Z₂ ha L u R X.toWord Y.toWord hmax (k + 1) hup hZ₁ hZ₂
        30 (2 * 30 + n - k) (by omega) hw₁ (by simpa only [FreeGroup.toWord_inv] using hw₂)
  let J := 30 + n - k
  let T₀ := FreeGroup.invRev b ++ (List.replicate 30 (a⁻¹).toWord).flatten
  let U := (List.replicate J (a⁻¹).toWord).flatten
  let F := rankCanonicalForm n (r - 1) (Z₁ * Z₂)
  have hindex : 2 * 30 + n - k - 30 = J := by dsimp [J]; omega
  have hUV' : U = d₂.toWord ++ V₀ := by simpa only [U, hindex] using hUV
  have hrem := complement_word_append_inverse_remainder a haprop.2 n k hkn.le b u hb hu hulen.le v
      hv
  have hfull : U = v.toWord ++ T₀ := by
    change (List.replicate (30 + n - k) (a⁻¹).toWord).flatten =
      v.toWord ++ (FreeGroup.invRev b ++ (List.replicate 30 (a⁻¹).toWord).flatten)
    rw [show 30 + n - k = (n - k) + 30 by omega, List.replicate_add,
      List.flatten_append, ← hrem, List.append_assoc]
  have hVsuffix : V₀ <:+ U := ⟨d₂.toWord, hUV'.symm⟩
  have hVprefix : FreeGroup.invRev V₀ <+: (List.replicate J a.toWord).flatten := by
    simpa only [U, invRev_flatten_replicate, FreeGroup.toWord_inv,
      FreeGroup.invRev_invRev] using invRev_isSuffix hVsuffix
  have hFword : F.toWord = p.toWord ++ d₃.toWord ++ V₀ ++ FreeGroup.invRev Y.toWord := hF
  let B := rankCanonicalForm n (r - 1) (FreeGroup.mk L * v * FreeGroup.mk R)
  have hB : rankCanonicalForm n (r - 1) (F * Z₃) = B := by
    simpa only [F, B, rankCanonicalForm_mul_left (hprev (r - 1) le_rfl)] using hnormalize
  have hturn : IsRankTurn n r A B := by
    apply (isRankTurn_iff n r A B).mpr
    refine ⟨hA, L, u, R, a, k + 1, hmax, ha, hup, ?_⟩
    simp only [B, hv, mul_assoc]
  by_cases hsmall : d₂.toWord.length < v.toWord.length
  · have hdpre : d₂.toWord <+: v.toWord := List.prefix_of_prefix_length_le
      ⟨V₀, hUV'.symm⟩ ⟨T₀, hfull.symm⟩ hsmall.le
    obtain ⟨V, hvV⟩ := hdpre
    have hVne : V ≠ [] := by
      intro hzero
      rw [hzero, List.append_nil] at hvV
      rw [hvV] at hsmall
      omega
    have hV₀ : V₀ = V ++ T₀ := by
      apply List.append_cancel_left (as := d₂.toWord)
      simpa only [← hvV, List.append_assoc] using hUV'.symm.trans hfull
    let T := T₀ ++ FreeGroup.invRev Y.toWord
    have hwordF : F.toWord = p.toWord ++ d₃.toWord ++ V ++ T := by
      simpa only [hV₀, T, List.append_assoc] using hFword
    have hwordC : Z₃.toWord = FreeGroup.invRev T ++ R := by
      simpa only [T, T₀, FreeGroup.invRev_append, invRev_flatten_replicate,
        FreeGroup.toWord_inv, FreeGroup.invRev_invRev, List.append_assoc] using hw₃
    have hvR : FreeGroup.IsReduced (v.toWord ++ R) := by
      apply hcomplement.infix
      exact ⟨L, [], by simp only [List.append_nil, List.append_assoc]⟩
    obtain ⟨_, q, e₁, e₂, e₃, hE, _, hq, hpositions⟩ :=
      exists_second_turn_triangle_of_complement_remainder (hprev (r - 1) le_rfl)
        F Z₃ (rankCanonicalForm_mem (hprev (r - 1) le_rfl) _) hZ₃
          p.toWord d₃.toWord v.toWord V d₂.toWord R T hvV.symm hVne hwordF hwordC hvR
    have hqR : q.toWord <:+ R := ⟨e₂.toWord, hq⟩
    have hqtail : q.toWord <:+ (List.replicate 14 a.toWord).flatten ++ b ++ R :=
      hqR.trans (List.suffix_append _ _)
    have hqshort : q.toWord.length < ((List.replicate 14 a.toWord).flatten ++ b ++ R).length := by
      have hqle := hqR.length_le
      have hpos : 0 < 14 * a.toWord.length := Nat.mul_pos (by omega) hapos
      rw [List.length_append, List.length_append, hlength]
      omega
    refine ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, hturn, rfl, hD, hE, hL, hqtail, hqshort, ?_⟩
    rcases hpositions with hmiddle | hside | hleftside
    · left
      obtain ⟨v', hv', hV, houtput⟩ := hmiddle
      have hvword : v.toWord = d₂.toWord ++ v' ++ e₁.toWord := by
        rw [← hvV, hV, List.append_assoc]
      have hainv : a⁻¹ ^ n ∈ relators n r := by
        simpa only [inv_pow] using relators_inv_of_core n r (by omega : 0 < n) hr hprev (a ^ n) ha
      have hdsub : d₂.toWord <:+: v.toWord := ⟨[], v' ++ e₁.toWord, by
        simpa only [List.nil_append, List.append_assoc] using hvword.symm⟩
      have hesub : e₁.toWord <:+: v.toWord := ⟨d₂.toWord ++ v', [], by simpa using hvword.symm⟩
      have hdshort := rank_fractional_infix_length_lt_of_powerFreeModulo
        m n hm hn hbound r hr hprev a⁻¹ d₂ hainv 15 n hD.free.2.1 d₂.toWord
          (List.infix_refl _) (hdsub.trans hvprefix.isInfix)
      have heshort := rank_fractional_infix_length_lt_of_powerFreeModulo
        m n hm hn hbound r hr hprev a⁻¹ e₁ hainv 15 n hE.free.1 e₁.toWord
          (List.infix_refl _) (hesub.trans hvprefix.isInfix)
      simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at hdshort heshort
      refine ⟨v', hv', hq.symm, hvword, by simpa only [hB] using houtput, ?_⟩
      have hlen := congrArg List.length hvword
      simp only [List.length_append] at hlen
      omega
    · exact Or.inr (Or.inl (by simpa only [hB] using hside))
    · right
      right
      obtain ⟨L', hpref, houtput⟩ := hleftside
      exact ⟨L', hpref.trans ⟨d₁.toWord, hL.symm⟩, by simpa only [hB] using houtput⟩
  · have hvpre : v.toWord <+: d₂.toWord := List.prefix_of_prefix_length_le
      ⟨T₀, hfull.symm⟩ ⟨V₀, hUV'.symm⟩ (by omega)
    obtain ⟨D, hDword⟩ := hvpre
    have hT₀ : T₀ = D ++ V₀ := by
      apply List.append_cancel_left (as := v.toWord)
      simpa only [← hDword, List.append_assoc] using hfull.symm.trans hUV'
    have hVsufT : V₀ <:+ T₀ := ⟨D, hT₀.symm⟩
    have hshort : V₀.length ≤ ((List.replicate 30 a.toWord).flatten ++ b).length := by
      have h := (invRev_isSuffix hVsufT).length_le
      simpa only [T₀, FreeGroup.invRev_append, invRev_flatten_replicate,
        FreeGroup.toWord_inv, FreeGroup.invRev_invRev, FreeGroup.invRev_length] using h
    have hfirst : (30 + n - k) * a.toWord.length < V₀.length + 15 * a.toWord.length := by
      simpa only [hindex, J, List.length_flatten, List.map_replicate, List.sum_replicate,
        nsmul_eq_mul, Nat.cast_id, FreeGroup.toWord_inv, FreeGroup.invRev_length] using hretained
    have hlong := (turn_tail_length_bounds a.toWord.length 30 n k V₀.length
      (by omega) (by omega) hfirst).1 hkn
    obtain ⟨q, e₁, e₂, e₃, hE, hq, hqlen, hpositions⟩ :=
      exists_no_middle_turn_output_of_short_tail (hprev (r - 1) le_rfl)
        F Z₃ (rankCanonicalForm_mem (hprev (r - 1) le_rfl) _) hZ₃
          p.toWord d₃.toWord V₀ Y.toWord R a.toWord b hapos hb 30 J 14 (by omega) (by omega)
            hFword hw₃ hVprefix hshort hlong
    refine ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, hturn, rfl, hD, hE, hL, hq, hqlen, ?_⟩
    right
    rcases hpositions with hside | hleftside
    · exact Or.inl (by simpa only [hB] using hside)
    · obtain ⟨L', hpref, houtput⟩ := hleftside
      exact Or.inr ⟨L', hpref.trans ⟨d₁.toWord, hL.symm⟩, by simpa only [hB] using houtput⟩

end BurnsideX.Proof

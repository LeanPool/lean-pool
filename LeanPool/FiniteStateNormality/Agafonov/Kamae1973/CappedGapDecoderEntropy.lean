/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CodeMeasurableEntropy
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CappedGapCodeLaw

/-!
# Decoder entropy for capped gaps

A selected-start binary word determines the capped-gap block on the good event.
On the bad event the block lies in the positive `L`-letter alphabet, so its
conditional support has at most `L ^ m` elements. Combining these facts with
the finite code-measurable entropy inequality gives the decoder estimate in
Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- Counting a Boolean predicate over `List.range` agrees with the cardinality
of the corresponding filtered `Finset.range`. This is the finite counting
bridge used in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem card_filter_range_eq_countP (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert,
          List.range_succ, ih, hp]

/-- A one-letter sliding count is the number of indices carrying that letter.
This is the singleton-count specialization used for selected-start laws in
Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem wordCount_singleton_eq_card_filter
    {C : Type*} [DecidableEq C]
    (x : ℕ → C) (a : C) (N : ℕ) :
    wordCount x [a] N =
      ((Finset.range N).filter fun i => x i = a).card := by
  classical
  unfold wordCount
  let p : ℕ → Bool := fun i =>
    decide (prefixList (fun j => x (i + j)) [a].length = [a])
  change (List.range N).countP p =
    ((Finset.range N).filter fun i => x i = a).card
  rw [← card_filter_range_eq_countP p N]
  apply congrArg Finset.card
  ext i
  simp [p, prefixList]

/-- The mass of bad selected-start codes is exactly the empirical fraction of
return spans reaching the half-open window endpoint. This is the bad-event
test in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem gapCodeJointLaw_bad_mass_private
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (L N m R : ℕ) :
    (∑ u : Fin R → Bool,
      if spanBadCode m R u then
        finiteSndMarginal (gapCodeJointLaw τ L N m R) u
      else 0) =
      badSpanFraction τ N m R := by
  classical
  rw [gapCodeJointLaw_snd τ L N m R]
  let badCodes : Finset (Fin R → Bool) :=
    Finset.univ.filter fun u => spanBadCode m R u = true
  have hcount :
      (∑ u : Fin R → Bool,
        if spanBadCode m R u then
          ((Finset.range N).filter fun j =>
            selectedStartWord τ j R = u).card
        else 0) =
        ((Finset.range N).filter fun j =>
          R ≤ selectorSpan τ j m).card := by
    calc
      (∑ u : Fin R → Bool,
        if spanBadCode m R u then
          ((Finset.range N).filter fun j =>
            selectedStartWord τ j R = u).card
        else 0) =
          ∑ u ∈ badCodes,
            ((Finset.range N).filter fun j =>
              selectedStartWord τ j R = u).card := by
        change
          (∑ u : Fin R → Bool,
            if spanBadCode m R u = true then
              ((Finset.range N).filter fun j =>
                selectedStartWord τ j R = u).card
            else 0) =
          ∑ u ∈ (Finset.univ.filter fun u : Fin R → Bool =>
            spanBadCode m R u = true),
              ((Finset.range N).filter fun j =>
                selectedStartWord τ j R = u).card
        rw [Finset.sum_filter]
      _ = ((Finset.range N).filter fun j =>
            selectedStartWord τ j R ∈ badCodes).card := by
        exact Finset.sum_card_fiberwise_eq_card_filter
          (Finset.range N) badCodes
          (fun j => selectedStartWord τ j R)
      _ = ((Finset.range N).filter fun j =>
            R ≤ selectorSpan τ j m).card := by
        apply congrArg Finset.card
        ext j
        simp [badCodes,
          spanBadCode_selectedStartWord τ hτ j m R]
  have hcountReal :
      (∑ u : Fin R → Bool,
        if spanBadCode m R u then
          (((Finset.range N).filter fun j =>
            selectedStartWord τ j R = u).card : ℝ)
        else 0) =
        (((Finset.range N).filter fun j =>
          R ≤ selectorSpan τ j m).card : ℝ) := by
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using
      congrArg (fun n : ℕ => (n : ℝ)) hcount
  unfold selectedStartLaw empiricalAtom badSpanFraction
  simp_rw [wordCount_singleton_eq_card_filter]
  simp only [div_eq_mul_inv]
  calc
    (∑ u : Fin R → Bool,
      if spanBadCode m R u then
        (((Finset.range N).filter fun j =>
          selectedStartWord τ j R = u).card : ℝ) * (N : ℝ)⁻¹
      else 0) =
        (∑ u : Fin R → Bool,
          if spanBadCode m R u then
            (((Finset.range N).filter fun j =>
              selectedStartWord τ j R = u).card : ℝ)
          else 0) * (N : ℝ)⁻¹ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      cases hbad : spanBadCode m R u <;> simp
    _ = (((Finset.range N).filter fun j =>
          R ≤ selectorSpan τ j m).card : ℝ) * (N : ℝ)⁻¹ := by
      rw [hcountReal]

/-- A positive joint atom is realized by an actual selected start. This is the
finite empirical-support fact used in the decoder step of Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem gapCodeJointLaw_positive_witness
    (τ : ℕ → ℕ) (L N m R : ℕ)
    (v : Fin m → Fin (L + 1)) (u : Fin R → Bool)
    (hpos : 0 < gapCodeJointLaw τ L N m R (v, u)) :
    ∃ j ∈ List.range N,
      (cappedGapBlock τ L j m, selectedStartWord τ j R) = (v, u) := by
  classical
  have hN : N ≠ 0 := by
    intro hzero
    subst N
    simp [gapCodeJointLaw, empiricalAtom, wordCount] at hpos
  have hcount :
      0 < wordCount
        (fun j => (cappedGapBlock τ L j m, selectedStartWord τ j R))
        [(v, u)] N := by
    by_contra hnot
    have hz :
        wordCount
          (fun j => (cappedGapBlock τ L j m, selectedStartWord τ j R))
          [(v, u)] N = 0 := Nat.eq_zero_of_not_pos hnot
    simp [gapCodeJointLaw, empiricalAtom, hz] at hpos
  unfold wordCount at hcount
  rcases List.countP_pos_iff.mp hcount with ⟨j, hj, hmatch⟩
  refine ⟨j, hj, ?_⟩
  simpa [prefixList] using hmatch

/-- Every coordinate of a positive joint capped-gap atom is strictly positive.
This is the positive return-time support used in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem gapCodeJointLaw_positive_coordinate
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {L : ℕ} (hL : 0 < L) (N m R : ℕ)
    (u : Fin R → Bool) (v : Fin m → Fin (L + 1))
    (hpos : 0 < gapCodeJointLaw τ L N m R (v, u))
    (r : Fin m) :
    0 < (v r).val := by
  rcases gapCodeJointLaw_positive_witness τ L N m R v u hpos with
    ⟨j, _, hjoint⟩
  have hv : cappedGapBlock τ L j m = v := congrArg Prod.fst hjoint
  have hcoord := congrFun hv r
  have hpositive : 0 < (cappedGap τ L (j + r.val)).val :=
    lt_of_lt_of_le Nat.zero_lt_one
      (cappedGap_mem_Icc τ hτ hL (j + r.val)).1
  rw [← hcoord]
  simpa [cappedGapBlock] using hpositive

/-- Subtracting one from each positive capped gap embeds positive blocks into
words over `Fin L`. This is the finite support coding used in Kamae (1973),
statement (4.9), pp. 142–147. -/
private def positiveBlockCode {L m : ℕ} (hL : 0 < L)
    (v : Fin m → Fin (L + 1)) : Fin m → Fin L :=
  fun r =>
    if hr : 0 < (v r).val then
      ⟨(v r).val - 1, by
        have hbound := (v r).isLt
        omega⟩
    else
      ⟨0, hL⟩

/-- The positive-block code is injective on blocks whose coordinates are all
positive. This is the cardinality step in the decoder estimate of Kamae
(1973), statement (4.9), pp. 142–147. -/
private theorem positiveBlockCode_injective
    {L m : ℕ} (hL : 0 < L)
    {v w : Fin m → Fin (L + 1)}
    (hv : ∀ r, 0 < (v r).val)
    (hw : ∀ r, 0 < (w r).val)
    (hcode : positiveBlockCode hL v = positiveBlockCode hL w) :
    v = w := by
  funext r
  apply Fin.ext
  have hvr : 0 < (v r).val := hv r
  have hwr : 0 < (w r).val := hw r
  have hr := congrArg (fun f => (f r).val) hcode
  simp [positiveBlockCode, hvr, hwr] at hr
  omega

/-- Every code fiber of the empirical joint law has at most `L ^ m` positive
capped-gap atoms. This is the bad-fiber support estimate in Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem gapCodeJointLaw_support_private
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {L : ℕ} (hL : 0 < L) (N m R : ℕ)
    (u : Fin R → Bool) :
    ((Finset.univ.filter fun v : Fin m → Fin (L + 1) =>
      0 < gapCodeJointLaw τ L N m R (v, u)).card ≤ L ^ m) := by
  classical
  calc
    ((Finset.univ.filter fun v : Fin m → Fin (L + 1) =>
      0 < gapCodeJointLaw τ L N m R (v, u)).card) ≤
        (Finset.univ : Finset (Fin m → Fin L)).card := by
      refine Finset.card_le_card_of_injOn (positiveBlockCode hL)
        (fun _ _ => Finset.mem_univ _) ?_
      intro v hv w hw hcode
      apply positiveBlockCode_injective hL
      · intro r
        exact gapCodeJointLaw_positive_coordinate
          τ hτ hL N m R u v (Finset.mem_filter.mp hv).2 r
      · intro r
        exact gapCodeJointLaw_positive_coordinate
          τ hτ hL N m R u w (Finset.mem_filter.mp hw).2 r
      · exact hcode
    _ = L ^ m := by
      simp

/-- The capped-gap block entropy is bounded by the selected-start code entropy
plus the bad-span fraction times `log (L ^ m)`. This is the finite decoder
inequality in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem cappedGap_entropy_le_selectedStart_add_bad
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {L : ℕ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (m R : ℕ) :
    finiteLawEntropy (empiricalLaw (cappedGap τ L) N m) ≤
      finiteLawEntropy (selectedStartLaw τ N R) +
        badSpanFraction τ N m R * Real.log ((L ^ m : ℕ) : ℝ) := by
  classical
  have hentropy :=
    finiteLawEntropy_le_code_add_bad
      (gapCodeJointLaw τ L N m R)
      (gapCodeJointLaw_nonneg τ L N m R)
      (gapCodeJointLaw_sum_eq_one τ L m R hN)
      (spanBadCode m R)
      (decodeCappedGapBlock L m R)
      (L ^ m)
      (Nat.pow_pos hL)
      (fun v u hgood hpos =>
        gapCodeJointLaw_good_decode τ hτ L N m R v u hgood hpos)
      (fun u _ =>
        gapCodeJointLaw_support_private τ hτ hL N m R u)
  rw [gapCodeJointLaw_bad_mass_private τ hτ L N m R] at hentropy
  rw [gapCodeJointLaw_fst τ L N m R,
    gapCodeJointLaw_snd τ L N m R] at hentropy
  exact hentropy

end

end Agafonov.Kamae1973

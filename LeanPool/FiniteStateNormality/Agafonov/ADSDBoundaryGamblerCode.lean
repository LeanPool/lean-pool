/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.ADSDBoundarySupportRestriction
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Finite rational codes for the boundary support face

A code records a finite transition table, a rational probability vector on
the two supported letters, and the transition used by the unsupported
letter. Its natural factor bound controls all three multipliers.

The supported factors are determined by the rational wagers and the
two-letter boundary law. The third-letter factor is the stored natural
bound. The third-letter transition is retained because arbitrary words may
contain that letter and capital comparison must transport the entire state
path. This is the bounded-code construction in the ADSD boundary
counterexample, paper design r11, Module II.
-/

@[expose] public section



namespace Agafonov

open scoped BigOperators

noncomputable section

open Classical in
/-- A finite rational betting table on the supported two-letter face.
The third-letter transition is stored separately, and the natural bound
also controls the multiplier assigned to that letter. -/
structure ADSDBoundaryGamblerCode where
  /-- Number of states in the boundary gambler. -/
  states : ℕ
  states_pos : 0 < states
  /-- Symbol-dependent transition on the binary input. -/
  step : Fin states → Fin 2 → Fin states
  /-- Transition used for the third letter of the ambient alphabet. -/
  thirdStep : Fin states → Fin states
  /-- Capital multiplier for a binary symbol in a given state. -/
  wager : Fin states → Fin 2 → ℚ
  wager_nonneg : ∀ q a, 0 ≤ wager q a
  wager_sum_one : ∀ q, (∑ a : Fin 2, wager q a) = 1
  /-- Uniform upper bound for all capital multipliers. -/
  factorBound : ℕ
  factorBound_pos : 1 ≤ factorBound
  support_factor_le : ∀ q a,
    (wager q a : ℝ) / adsdBoundaryAlpha2.prob a ≤
      (factorBound : ℝ)

open Classical in
/-- The two-letter gambler represented by a boundary code. -/
def ADSDBoundaryGamblerCode.toGambler
    (C : ADSDBoundaryGamblerCode) :
    WeightedGambler adsdBoundaryAlpha2 (Fin C.states) where
  step := C.step
  start := ⟨0, C.states_pos⟩
  factor q a := (C.wager q a : ℝ) / adsdBoundaryAlpha2.prob a
  factor_nonneg q a :=
    div_nonneg (by exact_mod_cast C.wager_nonneg q a)
      (adsdBoundaryAlpha2_fullSupport a).le
  fair q := by
    rw [Fin.sum_univ_two]
    have h0 :
        adsdBoundaryAlpha2.prob (0 : Fin 2) *
          ((C.wager q 0 : ℝ) / adsdBoundaryAlpha2.prob 0) =
          (C.wager q 0 : ℝ) := by
      field_simp [ne_of_gt (adsdBoundaryAlpha2_fullSupport (0 : Fin 2))]
    have h1 :
        adsdBoundaryAlpha2.prob (1 : Fin 2) *
          ((C.wager q 1 : ℝ) / adsdBoundaryAlpha2.prob 1) =
          (C.wager q 1 : ℝ) := by
      field_simp [ne_of_gt (adsdBoundaryAlpha2_fullSupport (1 : Fin 2))]
    rw [h0, h1]
    have hs := C.wager_sum_one q
    rw [Fin.sum_univ_two] at hs
    have hsR :
        ((C.wager q 0 + C.wager q 1 : ℚ) : ℝ) = (1 : ℝ) := by
      exact_mod_cast hs
    push_cast at hsR
    exact hsR

open Classical in
/-- The three-letter extension uses the stored transition and the
bounded multiplier on the unsupported letter. -/
def ADSDBoundaryGamblerCode.toThreeGambler
    (C : ADSDBoundaryGamblerCode) :
    WeightedGambler adsdBoundaryAlpha3 (Fin C.states) where
  step q a :=
    match a.val with
    | 0 => C.step q 0
    | 1 => C.step q 1
    | _ => C.thirdStep q
  start := ⟨0, C.states_pos⟩
  factor q a :=
    match a.val with
    | 0 => (C.wager q 0 : ℝ) / adsdBoundaryAlpha2.prob 0
    | 1 => (C.wager q 1 : ℝ) / adsdBoundaryAlpha2.prob 1
    | _ => (C.factorBound : ℝ)
  factor_nonneg q a := by
    fin_cases a
    · change 0 ≤ (C.wager q 0 : ℝ) / adsdBoundaryAlpha2.prob 0
      exact div_nonneg (by exact_mod_cast C.wager_nonneg q 0)
        (adsdBoundaryAlpha2_fullSupport (0 : Fin 2)).le
    · change 0 ≤ (C.wager q 1 : ℝ) / adsdBoundaryAlpha2.prob 1
      exact div_nonneg (by exact_mod_cast C.wager_nonneg q 1)
        (adsdBoundaryAlpha2_fullSupport (1 : Fin 2)).le
    · change 0 ≤ (C.factorBound : ℝ)
      exact Nat.cast_nonneg _
  fair q := by
    rw [Fin.sum_univ_three]
    change
      (adsdBoundaryAlpha3.prob (0 : Fin 3) *
          ((C.wager q 0 : ℝ) / adsdBoundaryAlpha2.prob (0 : Fin 2)) +
       adsdBoundaryAlpha3.prob (1 : Fin 3) *
          ((C.wager q 1 : ℝ) / adsdBoundaryAlpha2.prob (1 : Fin 2)) +
       adsdBoundaryAlpha3.prob (2 : Fin 3) * (C.factorBound : ℝ)) = 1
    have hz : adsdBoundaryAlpha3.prob (2 : Fin 3) = 0 :=
      adsdBoundaryAlpha3_prob_zero
    have h30 : adsdBoundaryAlpha3.prob (0 : Fin 3) = adsdBoundaryAlpha2.prob (0 : Fin 2) :=
      adsdBoundaryAlpha3_embed_prob (0 : Fin 2)
    have h31 : adsdBoundaryAlpha3.prob (1 : Fin 3) = adsdBoundaryAlpha2.prob (1 : Fin 2) :=
      adsdBoundaryAlpha3_embed_prob (1 : Fin 2)
    rw [h30, h31, hz]
    have h0 :
        adsdBoundaryAlpha2.prob (0 : Fin 2) *
          ((C.wager q 0 : ℝ) / adsdBoundaryAlpha2.prob 0) =
          (C.wager q 0 : ℝ) := by
      field_simp [ne_of_gt (adsdBoundaryAlpha2_fullSupport (0 : Fin 2))]
    have h1 :
        adsdBoundaryAlpha2.prob (1 : Fin 2) *
          ((C.wager q 1 : ℝ) / adsdBoundaryAlpha2.prob 1) =
          (C.wager q 1 : ℝ) := by
      field_simp [ne_of_gt (adsdBoundaryAlpha2_fullSupport (1 : Fin 2))]
    rw [h0, h1]
    simp only [zero_mul, add_zero]
    have hs := C.wager_sum_one q
    rw [Fin.sum_univ_two] at hs
    have hsR :
        ((C.wager q 0 + C.wager q 1 : ℚ) : ℝ) = (1 : ℝ) := by
      exact_mod_cast hs
    push_cast at hsR
    exact hsR

open Classical in
/-- Every code defines a rational-wager gambler on the supported face. -/
theorem ADSDBoundaryGamblerCode.toGambler_rationalWagers
    (C : ADSDBoundaryGamblerCode) :
    C.toGambler.RationalWagers := by
  intro q a
  refine ⟨C.wager q a, ?_⟩
  change (C.wager q a : ℝ) =
    adsdBoundaryAlpha2.prob a *
      ((C.wager q a : ℝ) / adsdBoundaryAlpha2.prob a)
  field_simp [ne_of_gt (adsdBoundaryAlpha2_fullSupport a)]

open Classical in
/-- Every code defines a rational-wager gambler on the three-letter
boundary distribution. The zero-mass letter has rational wager zero. -/
theorem ADSDBoundaryGamblerCode.toThreeGambler_rationalWagers
    (C : ADSDBoundaryGamblerCode) :
    C.toThreeGambler.RationalWagers := by
  intro q a
  refine ⟨(match a.val with
    | 0 => C.wager q 0
    | 1 => C.wager q 1
    | _ => 0), ?_⟩
  fin_cases a
  · change (C.wager q 0 : ℝ) =
      adsdBoundaryAlpha3.prob (adsdBoundaryEmbed (0 : Fin 2)) *
        ((C.wager q 0 : ℝ) / adsdBoundaryAlpha2.prob 0)
    rw [adsdBoundaryAlpha3_embed_prob]
    field_simp [ne_of_gt (adsdBoundaryAlpha2_fullSupport (0 : Fin 2))]
  · change (C.wager q 1 : ℝ) =
      adsdBoundaryAlpha3.prob (adsdBoundaryEmbed (1 : Fin 2)) *
        ((C.wager q 1 : ℝ) / adsdBoundaryAlpha2.prob 1)
    rw [adsdBoundaryAlpha3_embed_prob]
    field_simp [ne_of_gt (adsdBoundaryAlpha2_fullSupport (1 : Fin 2))]
  · have hz : adsdBoundaryAlpha3.prob (2 : Fin 3) = 0 :=
      adsdBoundaryAlpha3_prob_zero
    simp [WeightedGambler.wager, hz]

open Classical in
/-- A rational probability vector on the supported face cannot have
both payoff multipliers equal to one. -/
theorem ADSDBoundaryGamblerCode.state_nonneutral
    (C : ADSDBoundaryGamblerCode) (q : Fin C.states) :
    ∃ a : Fin 2, C.toGambler.factor q a ≠ 1 := by
  by_contra h
  have h0 : C.toGambler.factor q (0 : Fin 2) = 1 := by
    by_contra hn
    exact h ⟨0, hn⟩
  have hw0 : (C.wager q 0 : ℝ) = adsdBoundaryP := by
    change (C.wager q 0 : ℝ) / adsdBoundaryP = 1 at h0
    field_simp [ne_of_gt adsdBoundaryP_pos] at h0
    nlinarith
  exact (adsdBoundaryP_irrational.ne_rat (C.wager q 0)) hw0.symm

open Classical in
/-- The three-letter code's unsupported multiplier is exactly its bound. -/
theorem ADSDBoundaryGamblerCode.toThreeGambler_factor_two
    (C : ADSDBoundaryGamblerCode) (q : Fin C.states) :
    C.toThreeGambler.factor q (2 : Fin 3) = (C.factorBound : ℝ) := by
  simp [ADSDBoundaryGamblerCode.toThreeGambler]

open Classical in
/-- Every finite-state rational-wager gambler on the boundary law has a
bounded code. Supported transitions and factors are represented exactly;
the third transition is retained and all three factors obey the bound.
This is the finite-code representation in the ADSD boundary construction,
paper design r11, Module II. -/
theorem boundaryGambler_has_boundedCode {Q : Type*} [Finite Q]
    (G : WeightedGambler adsdBoundaryAlpha3 Q)
    (hG : G.RationalWagers) :
    ∃ C : ADSDBoundaryGamblerCode,
      ∃ e : Q ≃ Fin C.states,
        (∀ (q : Q) (a : Fin 2),
          e (G.step q (adsdBoundaryEmbed a)) =
            C.step (e q) a) ∧
        (∀ q,
          e (G.step q (⟨2, by decide⟩ : Fin 3)) =
            C.thirdStep (e q)) ∧
        (∀ (q : Q) (a : Fin 2),
          G.factor q (adsdBoundaryEmbed a) =
            (C.wager (e q) a : ℝ) /
              adsdBoundaryAlpha2.prob a) ∧
        (∀ (q : Q) (a : Fin 3),
          G.factor q a ≤ (C.factorBound : ℝ)) := by
  let := Fintype.ofFinite Q
  obtain ⟨B, hBpos, hB⟩ := boundaryGambler_factor_bound G
  obtain ⟨G', hG', e, hstep, hcapital⟩ :=
    boundaryGambler_fin_reindex G hG
  let β : Fin (Fintype.card Q) → Fin 2 → ℚ :=
    fun r => Classical.choose
      (boundaryGambler_rationalSupportWagers G' hG' r)
  have hβ (r : Fin (Fintype.card Q)) :
      (∀ a, 0 ≤ β r a) ∧
      (∑ a : Fin 2, β r a) = 1 ∧
      (∀ a, G'.factor r (adsdBoundaryEmbed a) =
        (β r a : ℝ) / adsdBoundaryAlpha2.prob a) := by
    exact Classical.choose_spec
      (boundaryGambler_rationalSupportWagers G' hG' r)
  have hfactor (q : Q) (a : Fin 3) :
      G.factor q a = G'.factor (e q) a := by
    simpa [WeightedGambler.capital] using hcapital q [a]
  let C : ADSDBoundaryGamblerCode :=
    { states := Fintype.card Q
      states_pos := Fintype.card_pos_iff.mpr ⟨G.start⟩
      step := fun r a => G'.step r (adsdBoundaryEmbed a)
      thirdStep := fun r => G'.step r (⟨2, by decide⟩ : Fin 3)
      wager := β
      wager_nonneg := by
        intro r a
        exact (hβ r).1 a
      wager_sum_one := by
        intro r
        exact (hβ r).2.1
      factorBound := B
      factorBound_pos := hBpos
      support_factor_le := by
        intro r a
        calc
          (β r a : ℝ) / adsdBoundaryAlpha2.prob a =
              G'.factor r (adsdBoundaryEmbed a) :=
            ((hβ r).2.2 a).symm
          _ = G.factor (e.symm r) (adsdBoundaryEmbed a) := by
            symm
            simpa using hfactor (e.symm r) (adsdBoundaryEmbed a)
          _ ≤ (B : ℝ) := hB (e.symm r) (adsdBoundaryEmbed a) }
  refine ⟨C, e, ?_, ?_, ?_, ?_⟩
  · intro q a
    change e (G.step q (adsdBoundaryEmbed a)) =
      G'.step (e q) (adsdBoundaryEmbed a)
    exact hstep q (adsdBoundaryEmbed a)
  · intro q
    change e (G.step q (⟨2, by decide⟩ : Fin 3)) =
      G'.step (e q) (⟨2, by decide⟩ : Fin 3)
    exact hstep q (⟨2, by decide⟩ : Fin 3)
  · intro q a
    calc
      G.factor q (adsdBoundaryEmbed a) =
          G'.factor (e q) (adsdBoundaryEmbed a) :=
        hfactor q (adsdBoundaryEmbed a)
      _ = (β (e q) a : ℝ) / adsdBoundaryAlpha2.prob a :=
        (hβ (e q)).2.2 a
  · intro q a
    exact hB q a

open Classical in
/-- A code dominates the capital of the represented gambler on every
three-letter word. Supported letters preserve both factors and transitions;
the unsupported letter uses the stored transition and the uniform factor
bound. This is the pathwise comparison in the ADSD boundary construction,
paper design r11, Module II. -/
theorem boundedCode_capital_le {Q : Type*}
    (G : WeightedGambler adsdBoundaryAlpha3 Q)
    (C : ADSDBoundaryGamblerCode)
    (e : Q ≃ Fin C.states)
    (hstep : ∀ (q : Q) (a : Fin 2),
      e (G.step q (adsdBoundaryEmbed a)) = C.step (e q) a)
    (hthird : ∀ q,
      e (G.step q (⟨2, by decide⟩ : Fin 3)) = C.thirdStep (e q))
    (hsupported : ∀ (q : Q) (a : Fin 2),
      G.factor q (adsdBoundaryEmbed a) =
        (C.wager (e q) a : ℝ) / adsdBoundaryAlpha2.prob a)
    (hbound : ∀ (q : Q) (a : Fin 3),
      G.factor q a ≤ (C.factorBound : ℝ))
    (q : Q) (w : List (Fin 3)) :
    G.capital q w ≤ C.toThreeGambler.capital (e q) w := by
  have htransition (r : Q) (a : Fin 3) :
      e (G.step r a) = C.toThreeGambler.step (e r) a := by
    fin_cases a
    · simpa [ADSDBoundaryGamblerCode.toThreeGambler, adsdBoundaryEmbed]
        using hstep r (0 : Fin 2)
    · simpa [ADSDBoundaryGamblerCode.toThreeGambler, adsdBoundaryEmbed]
        using hstep r (1 : Fin 2)
    · simpa [ADSDBoundaryGamblerCode.toThreeGambler] using hthird r
  have hfactor_le (r : Q) (a : Fin 3) :
      G.factor r a ≤ C.toThreeGambler.factor (e r) a := by
    fin_cases a
    · simpa [ADSDBoundaryGamblerCode.toThreeGambler, adsdBoundaryEmbed]
        using (hsupported r (0 : Fin 2)).le
    · simpa [ADSDBoundaryGamblerCode.toThreeGambler, adsdBoundaryEmbed]
        using (hsupported r (1 : Fin 2)).le
    · simpa [ADSDBoundaryGamblerCode.toThreeGambler]
        using hbound r (2 : Fin 3)
  induction w generalizing q with
  | nil =>
      rfl
  | cons a w ih =>
      have htail := ih (G.step q a)
      rw [htransition q a] at htail
      change
        G.factor q a * G.capital (G.step q a) w ≤
          C.toThreeGambler.factor (e q) a *
            C.toThreeGambler.capital
              (C.toThreeGambler.step (e q) a) w
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right (hfactor_le q a)
            (G.capital_nonneg (G.step q a) w)
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left htail
            (C.toThreeGambler.factor_nonneg (e q) a)

end
end Agafonov

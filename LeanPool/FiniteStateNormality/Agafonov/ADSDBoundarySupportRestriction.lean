/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedGambler
public import LeanPool.FiniteStateNormality.Agafonov.RationalWeightedGambler
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Restriction to the supported face of a boundary Bernoulli law

This module implements the support-face reduction used in the boundary
counterexample to the unrestricted raw dimension comparison. The three-letter
law has an irrational two-letter face and a zero-mass third letter. A fair
rational-wager gambler restricts to that face without changing capital on
supported words. Its two supported wagers form a rational probability vector,
which cannot coincide with the irrational reference vector. The final
reindexing replaces any finite state type by its canonical finite ordinal.
-/

@[expose] public section



namespace Agafonov

open scoped BigOperators

noncomputable section

open Classical in
/-- The irrational reference probability on the two-letter face. -/
noncomputable def adsdBoundaryP : ℝ := Real.sqrt 2 / 2

open Classical in
/-- The boundary parameter is positive. -/
theorem adsdBoundaryP_pos : 0 < adsdBoundaryP := by
  unfold adsdBoundaryP
  exact div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)

open Classical in
/-- The boundary parameter is strictly smaller than one. -/
theorem adsdBoundaryP_lt_one : adsdBoundaryP < 1 := by
  unfold adsdBoundaryP
  have hs : (Real.sqrt 2) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hslt : Real.sqrt 2 < 2 := by nlinarith
  linarith

open Classical in
/-- The boundary parameter is irrational, since it is the quotient of
the irrational square root of two by a nonzero natural number. -/
theorem adsdBoundaryP_irrational : Irrational adsdBoundaryP := by
  simpa [adsdBoundaryP] using
    irrational_sqrt_two.div_natCast (m := 2) (by norm_num)

open Classical in
/-- The three-letter reference law, with the third letter outside its support. -/
noncomputable def adsdBoundaryAlpha3 : LetterDistribution 3 where
  prob a :=
    if a.val = 0 then adsdBoundaryP
    else if a.val = 1 then 1 - adsdBoundaryP else 0
  nonneg a := by
    fin_cases a
    · change 0 ≤ adsdBoundaryP
      exact adsdBoundaryP_pos.le
    · change 0 ≤ 1 - adsdBoundaryP
      linarith [adsdBoundaryP_lt_one]
    · change 0 ≤ (0 : ℝ)
      exact le_rfl
  sum_eq_one := by
    simp [Fin.sum_univ_succ, adsdBoundaryP]

open Classical in
/-- The full-support two-letter law on the supported face. -/
noncomputable def adsdBoundaryAlpha2 : LetterDistribution 2 where
  prob a := if a.val = 0 then adsdBoundaryP else 1 - adsdBoundaryP
  nonneg a := by
    fin_cases a
    · change 0 ≤ adsdBoundaryP
      exact adsdBoundaryP_pos.le
    · change 0 ≤ 1 - adsdBoundaryP
      linarith [adsdBoundaryP_lt_one]
  sum_eq_one := by
    simp [Fin.sum_univ_succ, adsdBoundaryP]

open Classical in
/-- The order-preserving inclusion of the supported binary alphabet. -/
def adsdBoundaryEmbed (a : Fin 2) : Fin 3 :=
  ⟨a.val, Nat.lt_trans a.isLt (by decide)⟩

open Classical in
/-- The third symbol has zero reference probability. -/
theorem adsdBoundaryAlpha3_prob_zero :
    adsdBoundaryAlpha3.prob (⟨2, by decide⟩ : Fin 3) = 0 := by
  simp [adsdBoundaryAlpha3]

open Classical in
/-- The three-letter law restricts to the two-letter law along the embedding. -/
theorem adsdBoundaryAlpha3_embed_prob (a : Fin 2) :
    adsdBoundaryAlpha3.prob (adsdBoundaryEmbed a) =
      adsdBoundaryAlpha2.prob a := by
  fin_cases a <;>
    simp [adsdBoundaryAlpha3, adsdBoundaryAlpha2, adsdBoundaryEmbed]

open Classical in
/-- The supported face has full support. -/
theorem adsdBoundaryAlpha2_fullSupport :
    adsdBoundaryAlpha2.FullSupport := by
  intro a
  fin_cases a
  · change 0 < adsdBoundaryP
    exact adsdBoundaryP_pos
  · change 0 < 1 - adsdBoundaryP
    linarith [adsdBoundaryP_lt_one]

open Classical in
/-- Restrict a three-letter gambler to the two letters of positive
reference probability. Its state set and state transitions are unchanged. -/
def restrictBoundaryGambler {Q : Type*}
    (G : WeightedGambler adsdBoundaryAlpha3 Q) :
    WeightedGambler adsdBoundaryAlpha2 Q where
  step q a := G.step q (adsdBoundaryEmbed a)
  start := G.start
  factor q a := G.factor q (adsdBoundaryEmbed a)
  factor_nonneg q a := G.factor_nonneg q (adsdBoundaryEmbed a)
  fair q := by
    simpa [adsdBoundaryAlpha2, adsdBoundaryAlpha3, adsdBoundaryEmbed,
      Fin.sum_univ_succ] using G.fair q

open Classical in
/-- Restriction preserves capital on every word over the supported alphabet. -/
theorem restrictBoundaryGambler_capital {Q : Type*}
    (G : WeightedGambler adsdBoundaryAlpha3 Q) (q : Q)
    (w : List (Fin 2)) :
    (restrictBoundaryGambler G).capital q w =
      G.capital q (w.map adsdBoundaryEmbed) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      simpa [restrictBoundaryGambler, WeightedGambler.capital] using Or.inl (ih _)

open Classical in
/-- Rational wagers remain rational after restriction to the supported face. -/
theorem restrictBoundaryGambler_rationalWagers {Q : Type*}
    (G : WeightedGambler adsdBoundaryAlpha3 Q)
    (hG : G.RationalWagers) :
    (restrictBoundaryGambler G).RationalWagers := by
  intro q a
  simpa [WeightedGambler.wager, restrictBoundaryGambler,
    adsdBoundaryAlpha3_embed_prob] using hG q (adsdBoundaryEmbed a)

open Classical in
/-- At every state, rational wagers on the supported letters form a
rational probability vector, even though the original law lacks full support.
This is proved directly from rationality and fairness; the full-support
rational-distribution lemma is not applicable to the three-letter law. -/
theorem boundaryGambler_rationalSupportWagers {Q : Type*}
    (G : WeightedGambler adsdBoundaryAlpha3 Q)
    (hG : G.RationalWagers) :
    ∀ q : Q, ∃ β : Fin 2 → ℚ,
      (∀ a, 0 ≤ β a) ∧
      (∑ a : Fin 2, β a = 1) ∧
      (∀ a, G.factor q (adsdBoundaryEmbed a) =
        (β a : ℝ) / adsdBoundaryAlpha2.prob a) := by
  intro q
  choose β hβ using fun a : Fin 3 => hG q a
  have hsumR : (∑ a : Fin 3, (β a : ℝ)) = 1 := by
    calc
      (∑ a : Fin 3, (β a : ℝ)) =
          ∑ a : Fin 3, G.wager q a := by
            apply Finset.sum_congr rfl
            intro a _
            exact hβ a
      _ = 1 := by
        simpa [WeightedGambler.wager] using G.fair q
  have hβtwoReal :
      (β (⟨2, by decide⟩ : Fin 3) : ℝ) = 0 := by
    calc
      (β (⟨2, by decide⟩ : Fin 3) : ℝ) =
          G.wager q (⟨2, by decide⟩ : Fin 3) := hβ _
      _ = 0 := by
        rw [WeightedGambler.wager, adsdBoundaryAlpha3_prob_zero, zero_mul]
  have hβtwo : β (⟨2, by decide⟩ : Fin 3) = 0 := by
    exact_mod_cast hβtwoReal
  have hβnonneg : ∀ a : Fin 3, 0 ≤ β a := by
    intro a
    have hr : (0 : ℝ) ≤ (β a : ℝ) := by
      rw [hβ a, WeightedGambler.wager]
      exact mul_nonneg (adsdBoundaryAlpha3.nonneg a)
        (G.factor_nonneg q a)
    exact_mod_cast hr
  have hsumQ : (∑ a : Fin 3, β a) = 1 := by
    exact_mod_cast hsumR
  let γ : Fin 2 → ℚ := fun a => β (adsdBoundaryEmbed a)
  have hsumγ : (∑ a : Fin 2, γ a) = 1 := by
    have hβtwo' : β 2 = 0 := hβtwo
    simpa [γ, adsdBoundaryEmbed, Fin.sum_univ_succ, hβtwo'] using hsumQ
  refine ⟨γ, ?_, hsumγ, ?_⟩
  · intro a
    exact hβnonneg (adsdBoundaryEmbed a)
  · intro a
    have hrel :
        (γ a : ℝ) =
          adsdBoundaryAlpha2.prob a *
            G.factor q (adsdBoundaryEmbed a) := by
      change (β (adsdBoundaryEmbed a) : ℝ) = _
      rw [hβ (adsdBoundaryEmbed a), WeightedGambler.wager,
        adsdBoundaryAlpha3_embed_prob]
    have hp : 0 < adsdBoundaryAlpha2.prob a :=
      adsdBoundaryAlpha2_fullSupport a
    calc
      G.factor q (adsdBoundaryEmbed a) =
          (adsdBoundaryAlpha2.prob a *
            G.factor q (adsdBoundaryEmbed a)) /
              adsdBoundaryAlpha2.prob a := by
        field_simp
      _ = (γ a : ℝ) / adsdBoundaryAlpha2.prob a := by
        rw [← hrel]

open Classical in
/-- A rational-wager gambler cannot have all supported multipliers equal
to one: that would force its first rational wager to equal the irrational
reference probability. -/
theorem boundaryGambler_support_nonneutral {Q : Type*}
    (G : WeightedGambler adsdBoundaryAlpha3 Q)
    (hG : G.RationalWagers) :
    ∀ q : Q, ∃ a : Fin 2,
      G.factor q (adsdBoundaryEmbed a) ≠ 1 := by
  intro q
  obtain ⟨β, _hβnonneg, _hβsum, hfactor⟩ :=
    boundaryGambler_rationalSupportWagers G hG q
  by_contra h
  have hone : ∀ a : Fin 2, G.factor q (adsdBoundaryEmbed a) = 1 := by
    simpa only [not_exists, not_not] using h
  have hβp : (β (⟨0, by decide⟩ : Fin 2) : ℝ) = adsdBoundaryP := by
    have h := hfactor (⟨0, by decide⟩ : Fin 2)
    rw [hone] at h
    change 1 = (β (⟨0, by decide⟩ : Fin 2) : ℝ) / adsdBoundaryP at h
    field_simp [ne_of_gt adsdBoundaryP_pos] at h
    linarith
  exact
    (adsdBoundaryP_irrational.ne_rat (β (⟨0, by decide⟩ : Fin 2))) hβp.symm

open Classical in
/-- Every multiplier of a finite-state gambler is bounded by one natural
number. The bound includes the unsupported third-letter multiplier. -/
theorem boundaryGambler_factor_bound {Q : Type*} [Finite Q]
    (G : WeightedGambler adsdBoundaryAlpha3 Q) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ q a, G.factor q a ≤ (B : ℝ) := by
  classical
  let := Fintype.ofFinite Q
  choose N hN using fun x : Q × Fin 3 =>
    exists_nat_gt (G.factor x.1 x.2)
  let B : ℕ := Finset.univ.sup N + 1
  refine ⟨B, by simp [B], ?_⟩
  intro q a
  have hs : N (q, a) ≤ Finset.univ.sup N :=
    Finset.le_sup (Finset.mem_univ (q, a))
  have hle : N (q, a) ≤ B := by
    dsimp [B]
    omega
  have hcast : (N (q, a) : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hle
  exact (hN (q, a)).le.trans hcast

open Classical in
/-- Reindex a finite state type by its canonical finite ordinal, preserving
the transition table and every finite-history capital value. -/
theorem boundaryGambler_fin_reindex {Q : Type*} [Fintype Q]
    (G : WeightedGambler adsdBoundaryAlpha3 Q)
    (hG : G.RationalWagers) :
    ∃ G' : WeightedGambler adsdBoundaryAlpha3
        (Fin (Fintype.card Q)),
      G'.RationalWagers ∧
      ∃ e : Q ≃ Fin (Fintype.card Q),
        (∀ q a, e (G.step q a) = G'.step (e q) a) ∧
        (∀ q w, G.capital q w = G'.capital (e q) w) := by
  classical
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let G' : WeightedGambler adsdBoundaryAlpha3
      (Fin (Fintype.card Q)) :=
    { step := fun q a => e (G.step (e.symm q) a)
      start := e G.start
      factor := fun q a => G.factor (e.symm q) a
      factor_nonneg := fun q a => G.factor_nonneg (e.symm q) a
      fair := fun q => G.fair (e.symm q) }
  refine ⟨G', ?_, e, ?_, ?_⟩
  · intro q a
    exact hG (e.symm q) a
  · intro q a
    simp [G', e]
  · intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
        simp [G', e, WeightedGambler.capital, ih]

end
end Agafonov

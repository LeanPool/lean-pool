/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedGamblerRate

/-! Finite base-two KL risk under strictly positive multipliers. For the public
full-support reference law these are exactly positive wagers. Infinite risk is
never represented by a totalized logarithm of zero. -/

@[expose] public section


namespace Agafonov.WeightedGambler
open scoped BigOperators
noncomputable section
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

open Classical in
/-- State KL risk in bits, only for strictly positive multipliers. -/
def stateRisk (G : WeightedGambler α Q) (_hG : G.Positive) (q : Q) : ℝ :=
  -(∑ a, α.prob a * Real.log (G.factor q a)) / Real.log 2

open Classical in
/-- Cumulative risk over the pre-read states of a finite word, in bits. -/
def risk (G : WeightedGambler α Q) (hG : G.Positive) (q : Q) (w : List (Fin b)) : ℝ :=
  G.machine.pathReward (fun q _ => G.stateRisk hG q) q w

open Classical in
/-- The exact base-two log of positive capital. -/
def logCapitalBits (G : WeightedGambler α Q) (_hG : G.Positive) (q : Q)
    (w : List (Fin b)) : ℝ := Real.log (G.capital q w) / Real.log 2

open Classical in
/-- For a full-support reference law, positive multipliers are exactly positive wagers. -/
theorem positive_iff_wager_pos (G : WeightedGambler α Q) (hα : α.FullSupport) :
    G.Positive ↔ ∀ q a, 0 < G.wager q a := by
  constructor
  · intro h q a
    exact mul_pos (hα a) (h q a)
  · intro h q a
    exact (mul_pos_iff_of_pos_left (hα a)).mp (h q a)

open Classical in
/-- This is exactly the paper's finite KL formula, with the α-to-wager direction
and base-two conversion explicit. -/
theorem stateRisk_eq_KL (G : WeightedGambler α Q) (hG : G.Positive)
    (hα : α.FullSupport) (q : Q) :
    G.stateRisk hG q =
      ∑ a, α.prob a * (Real.log (α.prob a / G.wager q a) / Real.log 2) := by
  have he (a : Fin b) : α.prob a / G.wager q a = (G.factor q a)⁻¹ := by
    dsimp [wager]
    field_simp [ne_of_gt (hα a), ne_of_gt (hG q a)]
  simp only [he, Real.log_inv, ← mul_div_assoc, ← Finset.sum_div, mul_neg,
    Finset.sum_neg_distrib, stateRisk]

open Classical in
theorem stateRisk_nonneg (G : WeightedGambler α Q) (hG : G.Positive) (q : Q) :
    0 ≤ G.stateRisk hG q :=
  div_nonneg (neg_nonneg.mpr (G.meanLog_nonpos q (hG q))) (Real.log_pos (by norm_num)).le

open Classical in
theorem stateRisk_pos (G : WeightedGambler α Q) (hG : G.Positive) (hα : α.FullSupport)
    (q : Q) (hbad : ∃ a, G.factor q a ≠ 1) : 0 < G.stateRisk hG q :=
  div_pos (neg_pos.mpr (G.meanLog_neg hα q (hG q) hbad)) (Real.log_pos (by norm_num))

open Classical in
theorem stateRisk_eq_zero_iff (G : WeightedGambler α Q) (hG : G.Positive)
    (hα : α.FullSupport) (q : Q) : G.stateRisk hG q = 0 ↔ ∀ a, G.factor q a = 1 := by
  constructor
  · intro hz a
    by_contra ha
    have hp := G.stateRisk_pos hG hα q ⟨a, ha⟩
    linarith
  · intro hn
    simp [stateRisk, hn]

open Classical in
@[simp] theorem risk_nil (G : WeightedGambler α Q) (hG : G.Positive) (q : Q) :
    G.risk hG q [] = 0 := rfl

open Classical in
@[simp] theorem risk_cons (G : WeightedGambler α Q) (hG : G.Positive) (q : Q)
    (a : Fin b) (w : List (Fin b)) :
    G.risk hG q (a :: w) = G.stateRisk hG q + G.risk hG (G.step q a) w := rfl

open Classical in
theorem risk_nonneg (G : WeightedGambler α Q) (hG : G.Positive) (q : Q) (w : List (Fin b)) :
    0 ≤ G.risk hG q w := by
  induction w generalizing q with
  | nil => exact le_refl 0
  | cons a w ih => exact add_nonneg (G.stateRisk_nonneg hG q) (ih _)

open Classical in
/-- Exact finite-prefix correction, before any asymptotic argument. -/
theorem risk_append (G : WeightedGambler α Q) (hG : G.Positive) (q : Q)
    (u v : List (Fin b)) :
    G.risk hG q (u ++ v) = G.risk hG q u + G.risk hG (G.run q u) v :=
  G.machine.pathReward_append _ q u v

open Classical in
theorem risk_prefix_eq_sum (G : WeightedGambler α Q) (hG : G.Positive)
    (q : Q) (x : ℕ → Fin b) (n : ℕ) :
    G.risk hG q (prefixList x n) =
      ∑ i ∈ Finset.range n, G.stateRisk hG (G.run q (prefixList x i)) :=
  G.machine.pathReward_prefix_eq_sum _ x q n

open Classical in
theorem risk_eq_zero_of_neutral (G : WeightedGambler α Q) (hG : G.Positive)
    (hn : ∀ q a, G.factor q a = 1) (q : Q) (w : List (Fin b)) : G.risk hG q w = 0 := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp [stateRisk, hn, ih]

open Classical in
theorem restrict_positive (G : WeightedGambler α Q) (hG : G.Positive) (root : Q) :
    (G.restrict root).Positive := fun q a => hG q.val a

open Classical in
@[simp] theorem restrict_stateRisk (G : WeightedGambler α Q) (hG : G.Positive)
    (root : Q) (q : {q : Q // G.machine.Reaches root q}) :
    (G.restrict root).stateRisk (G.restrict_positive hG root) q = G.stateRisk hG q.val := rfl

open Classical in
@[simp] theorem restrict_risk (G : WeightedGambler α Q) (hG : G.Positive)
    (root : Q) (q : {q : Q // G.machine.Reaches root q}) (w : List (Fin b)) :
    (G.restrict root).risk (G.restrict_positive hG root) q w = G.risk hG q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact congrArg (G.stateRisk hG q.val + ·) (ih _)

open Classical in
theorem restrict_start_risk (G : WeightedGambler α Q) (hG : G.Positive)
    (root : Q) (w : List (Fin b)) :
    (G.restrict root).risk (G.restrict_positive hG root) (G.restrict root).start w =
      G.risk hG root w := G.restrict_risk hG root _ w

end
end Agafonov.WeightedGambler

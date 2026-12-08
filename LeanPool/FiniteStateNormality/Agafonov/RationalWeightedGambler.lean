/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedGambler
public import Mathlib.Data.Rat.Cast.Order

/-! Rational-wager approximation with uniform per-letter logarithmic loss.
Approximate unnormalized wagers from below, then normalize exactly in ℚ. -/

@[expose] public section


namespace Agafonov.WeightedGambler
open scoped BigOperators
noncomputable section
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

/-- Rational positive wagers approximate every positive real-wager strategy, preserving
its transition graph and losing at most `ε` in log capital per input symbol. -/
theorem exists_rational_log_approximation (G : WeightedGambler α Q) (hα : α.FullSupport)
    (hG : G.Positive) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : WeightedGambler α Q, H.Positive ∧ H.RationalWagers ∧
      H.start = G.start ∧ H.step = G.step ∧
      ∀ q w, Real.log (G.capital q w) - ε * w.length ≤ Real.log (H.capital q w) := by
  have he : Real.exp (-ε) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_neg_of_pos hε)
  have hw (q : Q) (a : Fin b) :
      Real.exp (-ε) * (α.prob a * G.factor q a) < α.prob a * G.factor q a :=
    mul_lt_of_lt_one_left (mul_pos (hα a) (hG q a)) he
  choose r hlo hhi using fun q a => exists_rat_btwn (hw q a)
  let S (q : Q) : ℝ := ∑ a, (r q a : ℝ)
  have hr (q : Q) (a : Fin b) : 0 < (r q a : ℝ) :=
    lt_trans (mul_pos (Real.exp_pos _) (mul_pos (hα a) (hG q a))) (hlo q a)
  have hS (q : Q) : 0 < S q := by
    obtain ⟨a, _⟩ := α.exists_pos
    exact Finset.sum_pos' (fun a _ => (hr q a).le) ⟨a, Finset.mem_univ _, hr q a⟩
  have hS1 (q : Q) : S q ≤ 1 := by
    rw [← G.fair q]
    exact Finset.sum_le_sum (fun a _ => (hhi q a).le)
  let H : WeightedGambler α Q := {
    step := G.step
    start := G.start
    factor q a := ((r q a : ℝ) / S q) / α.prob a
    factor_nonneg q a := (div_pos (div_pos (hr q a) (hS q)) (hα a)).le
    fair q := by
      have heq (a : Fin b) : α.prob a * (((r q a : ℝ) / S q) / α.prob a) =
          (r q a : ℝ) / S q := by field_simp [ne_of_gt (hα a), ne_of_gt (hS q)]
      simp_rw [heq]
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt (hS q)) }
  have hH : H.Positive := fun q a => div_pos (div_pos (hr q a) (hS q)) (hα a)
  have hrat : H.RationalWagers := by
    intro q a
    refine ⟨r q a / ∑ c, r q c, ?_⟩
    change ((r q a / ∑ c, r q c : ℚ) : ℝ) = α.prob a * (((r q a : ℝ) / S q) / α.prob a)
    push_cast
    dsimp [S]
    field_simp [ne_of_gt (hα a), ne_of_gt (hS q)]
  have hf (q : Q) (a : Fin b) : Real.exp (-ε) * G.factor q a < H.factor q a := by
    change Real.exp (-ε) * G.factor q a < ((r q a : ℝ) / S q) / α.prob a
    apply (lt_div_iff₀ (hα a)).mpr
    have hl : Real.exp (-ε) * G.factor q a * α.prob a < (r q a : ℝ) := by
      nlinarith [hlo q a]
    exact hl.trans_le ((le_div_iff₀ (hS q)).mpr (mul_le_of_le_one_right (hr q a).le (hS1 q)))
  have hlog (q : Q) (a : Fin b) : Real.log (G.factor q a) - ε ≤ Real.log (H.factor q a) := by
    have h := Real.log_lt_log (mul_pos (Real.exp_pos _) (hG q a)) (hf q a)
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (hG q a)), Real.log_exp] at h
    linarith
  refine ⟨H, hH, hrat, rfl, rfl, ?_⟩
  intro q w
  induction w generalizing q with
  | nil => simp [capital]
  | cons a w ih =>
    rw [capital, capital,
      Real.log_mul (ne_of_gt (hG q a)) (ne_of_gt (G.capital_pos hG _ _)),
      Real.log_mul (ne_of_gt (hH q a)) (ne_of_gt (H.capital_pos hH _ _))]
    have hi := ih (G.step q a)
    have hl := hlog q a
    change Real.log (G.factor q a) + Real.log (G.capital (G.step q a) w) -
      ε * (w.length + 1 : ℕ) ≤ Real.log (H.factor q a) + Real.log (H.capital (G.step q a) w)
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

end
end Agafonov.WeightedGambler

namespace Agafonov.WeightedGambler
open scoped BigOperators

/-- The rational-wager predicate yields exactly a rational probability distribution
at each state and the source's multiplier `β(q,a)/α(a)`. -/
theorem RationalWagers.exists_betting_distribution {b : ℕ} {α : LetterDistribution b}
    {Q : Type*} {G : WeightedGambler α Q} (h : G.RationalWagers) (hα : α.FullSupport) :
    ∃ β : Q → Fin b → ℚ, (∀ q a, 0 ≤ β q a) ∧ (∀ q, ∑ a, β q a = 1) ∧
      ∀ q a, G.factor q a = (β q a : ℝ) / α.prob a := by
  choose β hβ using h
  refine ⟨β, ?_, ?_, ?_⟩
  · intro q a
    have hp : (0 : ℝ) ≤ (β q a : ℝ) := by
      rw [hβ]
      exact mul_nonneg (α.nonneg a) (G.factor_nonneg q a)
    exact_mod_cast hp
  · intro q
    have hs : (∑ a, (β q a : ℝ)) = 1 := by simpa only [hβ, wager] using G.fair q
    exact_mod_cast hs
  · intro q a
    rw [hβ]
    simp [wager, ne_of_gt (hα a)]

end Agafonov.WeightedGambler

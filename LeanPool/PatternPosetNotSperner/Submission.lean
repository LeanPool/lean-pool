/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.PatternPosetNotSperner.Family
public import LeanPool.PatternPosetNotSperner.SevenPoint
public import LeanPool.PatternPosetNotSperner.StronglySperner
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_mcnamara_steingrimsson_Q9_5_false :
    ∃ (σ : PatternPoset.Perm) (τ : PatternPoset.Perm),
      σ ≤ τ ∧ ¬PatternPoset.IsSperner (PatternPoset.Interval σ τ) :=
  _root_.PatternPoset.mcnamara_steingrimsson_Q9_5_false

public theorem problem_not_sperner_interval7 :
    ¬PatternPoset.IsSperner (PatternPoset.Interval PatternPoset.σ₇ PatternPoset.τ₇) :=
  _root_.PatternPoset.not_sperner_interval7

public theorem problem_interval7_card :
    (PatternPoset.Interval PatternPoset.σ₇ PatternPoset.τ₇).card = 19 :=
  _root_.PatternPoset.interval7_card

public theorem problem_interval7_largestRank :
    PatternPoset.largestRank (PatternPoset.Interval PatternPoset.σ₇ PatternPoset.τ₇) = 7 :=
  _root_.PatternPoset.interval7_largestRank

public theorem problem_interval7_width :
    PatternPoset.width (PatternPoset.Interval PatternPoset.σ₇ PatternPoset.τ₇) = 8 :=
  _root_.PatternPoset.interval7_width

public theorem problem_family_exact_deficiency :
    ∀ (k : ℕ),
      1 ≤ k →
        PatternPoset.width (PatternPoset.Downset (PatternPoset.tau k)) =
          PatternPoset.largestRank (PatternPoset.Downset (PatternPoset.tau k)) + k :=
  _root_.PatternPoset.family_exact_deficiency

public theorem problem_family_not_sperner :
    ∀ (k : ℕ), 1 ≤ k → ¬PatternPoset.IsSperner (PatternPoset.Downset (PatternPoset.tau k)) :=
  _root_.PatternPoset.family_not_sperner

public theorem problem_family_largestRank :
    ∀ (k : ℕ),
      1 ≤ k →
        PatternPoset.largestRank (PatternPoset.Downset (PatternPoset.tau k)) =
          3 * k ^ 2 + 8 * k + 5 :=
  _root_.PatternPoset.family_largestRank

public theorem problem_family_width :
    ∀ (k : ℕ),
      1 ≤ k →
        PatternPoset.width (PatternPoset.Downset (PatternPoset.tau k)) =
          3 * k ^ 2 + 9 * k + 5 :=
  _root_.PatternPoset.family_width

public theorem problem_mcnamara_steingrimsson_Q9_5_strongly_sperner_false :
    ∃ (σ : PatternPoset.Perm) (τ : PatternPoset.Perm),
      σ ≤ τ ∧
        ¬PatternPoset.IsSperner (PatternPoset.Interval σ τ) ∧
          ¬PatternPoset.IsStronglySperner (PatternPoset.Interval σ τ) :=
  _root_.PatternPoset.mcnamara_steingrimsson_Q9_5_strongly_sperner_false

public theorem problem_downset_tau_classify_iff :
    ∀ {k : ℕ} {π : PatternPoset.Perm},
      π ≤ PatternPoset.tau k ↔
        (∃ (x : ℕ) (y : ℕ) (z : ℕ),
            x ≤ 2 * k + 1 ∧
              y ≤ 2 * k + 1 ∧ z ≤ 2 * k ∧ 1 ≤ x + y ∧ π = PatternPoset.patP x y z) ∨
          (∃ (p : ℕ) (q : ℕ),
              1 ≤ p ∧
                (p ≤ 2 * k + 1 ∧ q ≤ 4 * k + 1 ∨ p ≤ 4 * k + 2 ∧ q ≤ 2 * k) ∧
                  π = PatternPoset.patQ p q) ∨
            ∃ l ≤ 6 * k + 2, π = PatternPoset.patD l :=
  _root_.PatternPoset.downset_tau_classify_iff

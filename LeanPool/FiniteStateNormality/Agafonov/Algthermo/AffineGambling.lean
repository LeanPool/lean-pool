/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AffineNormality
public import LeanPool.FiniteStateNormality.Agafonov.MultiheadPositionalSpeed
public import LeanPool.FiniteStateNormality.Agafonov.MultiheadFiniteWord
public import Mathlib.Tactic.Ring

/-!
# Finite cycle wagers for joint affine normality

The autonomous positional clock and its rational-speed certificate are
supplied by the multi-head model. The finite lemmas below isolate
capital control, equal-speed buffering, and backward summation over
fresh leader letters in Theorem 4.1 of the multi-head Schnorr–Stimm
theorem. The inverse construction of Theorem 5.1 requires empirical
track extraction and the finite probe clock.
-/

@[expose] public section



namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators

noncomputable section

/-- Every fair, nonnegative single-letter capital factor is at most
the alphabet cardinality. This bounds incomplete cycles. -/
theorem factor_le_card {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (state : Fin q) (a : Fin b) :
    G.factor state a ≤ (b : ℝ) := by
  calc
    G.factor state a ≤ ∑ c : Fin b, G.factor state c :=
      Finset.single_le_sum
        (fun c _ => G.factor_nonneg state c)
        (Finset.mem_univ a)
    _ = (b : ℝ) := by
      simpa only [Fintype.card_fin] using G.factor_fair state

/-- A microstep multiplies nonnegative capital by at most the
alphabet size. -/
theorem capital_step_le_card {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (x : ℕ → Fin b) (n : ℕ) :
    G.normalizedCapital x (n + 1) ≤
      (b : ℝ) * G.normalizedCapital x n := by
  calc
    G.normalizedCapital x (n + 1) =
        G.normalizedCapital x n *
          G.factor (G.betState x n) (x n) := rfl
    _ ≤ G.normalizedCapital x n * (b : ℝ) :=
      mul_le_mul_of_nonneg_left
        (factor_le_card G (G.betState x n) (x n))
        (G.normalizedCapital_nonneg x n)
    _ = (b : ℝ) * G.normalizedCapital x n := mul_comm _ _

/-- At most d consecutive microsteps cost a factor b^d,
including d=0 and zero-capital runs. -/
theorem capital_add_le_card_pow {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (x : ℕ → Fin b) (n d : ℕ) :
    G.normalizedCapital x (n + d) ≤
      (b : ℝ) ^ d * G.normalizedCapital x n := by
  induction d with
  | zero =>
      simp
  | succ d ih =>
      have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      calc
        G.normalizedCapital x (n + (d + 1)) =
            G.normalizedCapital x ((n + d) + 1) := by
              rfl
        _ ≤ (b : ℝ) * G.normalizedCapital x (n + d) :=
          capital_step_le_card G x _
        _ ≤ (b : ℝ) * ((b : ℝ) ^ d * G.normalizedCapital x n) :=
          mul_le_mul_of_nonneg_left ih hb
        _ = (b : ℝ) ^ (d + 1) * G.normalizedCapital x n := by
          rw [pow_succ]
          ring

/-- Once nonnegative capital is zero, it remains zero even if the
betting table contains zero wagers. -/
theorem capital_zero_continuation {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (x : ℕ → Fin b) {n m : ℕ}
    (hzero : G.normalizedCapital x n = 0) (hnm : n ≤ m) :
    G.normalizedCapital x m = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hupper := capital_add_le_card_pow G x n d
  have hnonneg := G.normalizedCapital_nonneg x (n + d)
  rw [hzero, mul_zero] at hupper
  exact le_antisymm hupper hnonneg

/-- Heads with equal rational speed stay within a finite buffer.
The bound 2|T| is sufficient for a finite macro-state encoding;
the paper obtains the sharper |T|-1. -/
theorem equalSpeed_position_distance {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (D : MultiheadGambler.PositionalSpeedData G)
    (i j : Fin k) (heq : D.speed i = D.speed j) (n : ℕ) :
    |(G.position n i : ℝ) - (G.position n j : ℝ)| ≤
      2 * (Fintype.card (Fin t) : ℝ) := by
  have hi :
      |(G.position n i : ℝ) - (n : ℝ) * (D.speed i : ℝ)| ≤
        (Fintype.card (Fin t) : ℝ) := by
    rw [D.speed_cast i]
    exact D.approximation i n
  have hj :
      |(G.position n j : ℝ) - (n : ℝ) * (D.speed j : ℝ)| ≤
        (Fintype.card (Fin t) : ℝ) := by
    rw [D.speed_cast j]
    exact D.approximation j n
  rw [heq] at hi
  calc
    |(G.position n i : ℝ) - (G.position n j : ℝ)| ≤
        |(G.position n i : ℝ) - (n : ℝ) * (D.speed j : ℝ)| +
          |(n : ℝ) * (D.speed j : ℝ) -
            (G.position n j : ℝ)| := abs_sub_le _ _ _
    _ = |(G.position n i : ℝ) - (n : ℝ) * (D.speed j : ℝ)| +
          |(G.position n j : ℝ) -
            (n : ℝ) * (D.speed j : ℝ)| := by
              rw [abs_sub_comm ((n : ℝ) * (D.speed j : ℝ))]
    _ ≤ (Fintype.card (Fin t) : ℝ) +
          (Fintype.card (Fin t) : ℝ) := add_le_add hi hj
    _ = 2 * (Fintype.card (Fin t) : ℝ) := by ring

/-- The rational fair factor associated with the existing machine's
probability table, without changing its betting state. -/
theorem rationalFactor_fair {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (state : Fin q) :
    (∑ a : Fin b, (b : ℚ) * G.bet state a) = (b : ℚ) := by
  rw [← Finset.mul_sum, G.bet_sum, mul_one]

/-- Rational fair capital factors are nonnegative, including zero bets. -/
theorem rationalFactor_nonneg {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (state : Fin q) (a : Fin b) :
    (0 : ℚ) ≤ (b : ℚ) * G.bet state a :=
  mul_nonneg (Nat.cast_nonneg _) (G.bet_nonneg state a)

/-- Decompose a nonempty leader word into its initial letter and tail. -/
private def leaderWordEquiv (b n : ℕ) :
    (Fin b × (Fin n → Fin b)) ≃ (Fin (n + 1) → Fin b) where
  toFun z := Fin.cons z.1 z.2
  invFun w := (w 0, fun i => w i.succ)
  left_inv z := by
    cases z
    simp
  right_inv w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- A pre-read multiplier product over a finite leader word while
holding an external side-observation word fixed. -/
def cycleFactor {b : ℕ} {Q Side : Type*}
    (advance : Q → Side → Fin b → Q)
    (factor : Q → Fin b → ℚ) :
    (n : ℕ) → Q → (Fin n → Side) → (Fin n → Fin b) → ℚ
  | 0, _, _, _ => 1
  | n + 1, state, side, word =>
      factor state (word 0) *
        cycleFactor advance factor n
          (advance state (side 0) (word 0))
          (fun j => side j.succ) (fun j => word j.succ)

/-- The cycle product is nonnegative if all multipliers are. -/
theorem cycleFactor_nonneg {b : ℕ} {Q Side : Type*}
    (advance : Q → Side → Fin b → Q)
    (factor : Q → Fin b → ℚ)
    (hfactor : ∀ state a, 0 ≤ factor state a) :
    ∀ n state (side : Fin n → Side) (word : Fin n → Fin b),
      0 ≤ cycleFactor advance factor n state side word := by
  intro n
  induction n with
  | zero =>
      intro state side word
      simp [cycleFactor]
  | succ n ih =>
      intro state side word
      change 0 ≤
        factor state (word 0) *
          cycleFactor advance factor n
            (advance state (side 0) (word 0))
            (fun j => side j.succ) (fun j => word j.succ)
      exact mul_nonneg (hfactor _ _) (ih _ _ _)

/-- Backward summation over the fresh leader letters produces the
exact fair multiplier b^n for every abstract boundary state and
every fixed side-observation word. This is Lemma 4.5. -/
theorem cycleFactor_sum {b : ℕ} {Q Side : Type*}
    (advance : Q → Side → Fin b → Q)
    (factor : Q → Fin b → ℚ)
    (hfair : ∀ state, (∑ a : Fin b, factor state a) = (b : ℚ)) :
    ∀ n state (side : Fin n → Side),
      (∑ word : Fin n → Fin b,
        cycleFactor advance factor n state side word) = (b : ℚ) ^ n := by
  classical
  intro n
  induction n with
  | zero =>
      intro state side
      simp [cycleFactor]
  | succ n ih =>
      intro state side
      calc
        (∑ word : Fin (n + 1) → Fin b,
            cycleFactor advance factor (n + 1) state side word) =
          ∑ z : Fin b × (Fin n → Fin b),
            cycleFactor advance factor (n + 1) state side
              (leaderWordEquiv b n z) :=
            ((leaderWordEquiv b n).sum_comp
              (fun w => cycleFactor advance factor (n + 1) state side w)).symm
        _ = ∑ a : Fin b, ∑ rest : Fin n → Fin b,
              factor state a *
                cycleFactor advance factor n
                  (advance state (side 0) a)
                  (fun j => side j.succ) rest := by
              rw [Fintype.sum_prod_type]
              simp only [leaderWordEquiv, Equiv.coe_fn_mk,
                Fin.cons_zero, Fin.cons_succ, cycleFactor]
        _ = ∑ a : Fin b, factor state a * (b : ℚ) ^ n := by
              apply Finset.sum_congr rfl
              intro a _
              rw [← Finset.mul_sum,
                ih (advance state (side 0) a) (fun j => side j.succ)]
        _ = (b : ℚ) ^ (n + 1) := by
              rw [← Finset.sum_mul, hfair state, pow_succ]
              ring

/-- A finite side code can decode to an arbitrary side-observation
word. All choices of the code contribute the same fair sum over
leader words, even if the decoder is not injective. -/
theorem cycleFactor_encoded_sum {b : ℕ} {Q Side Code : Type*}
    [Fintype Code]
    (advance : Q → Side → Fin b → Q)
    (factor : Q → Fin b → ℚ)
    (hfair : ∀ state, (∑ a : Fin b, factor state a) = (b : ℚ))
    (n : ℕ) (state : Q) (decode : Code → Fin n → Side) :
    (∑ z : Code × (Fin n → Fin b),
      cycleFactor advance factor n state (decode z.1) z.2) =
      (Fintype.card (Code × (Fin n → Fin b)) : ℚ) := by
  classical
  calc
    (∑ z : Code × (Fin n → Fin b),
        cycleFactor advance factor n state (decode z.1) z.2) =
      ∑ c : Code, ∑ word : Fin n → Fin b,
        cycleFactor advance factor n state (decode c) word := by
          rw [Fintype.sum_prod_type]
    _ = ∑ _c : Code, (b : ℚ) ^ n := by
          apply Finset.sum_congr rfl
          intro c _
          exact cycleFactor_sum advance factor hfair n state (decode c)
    _ = (Fintype.card Code : ℚ) * (b : ℚ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card (Code × (Fin n → Fin b)) : ℚ) := by
          simp [Fintype.card_prod, Fintype.card_fin]

/-- Normalize the macro multiplier by the number of macro letters. -/
noncomputable def cycleBet {b : ℕ} {Q Side Code : Type*}
    [Fintype Code]
    (advance : Q → Side → Fin b → Q)
    (factor : Q → Fin b → ℚ)
    (n : ℕ) (state : Q) (decode : Code → Fin n → Side)
    (z : Code × (Fin n → Fin b)) : ℚ :=
  cycleFactor advance factor n state (decode z.1) z.2 /
    (Fintype.card (Code × (Fin n → Fin b)) : ℚ)

/-- A nonnegative microstep factor produces nonnegative macro bets. -/
theorem cycleBet_nonneg {b : ℕ} {Q Side Code : Type*}
    [Fintype Code]
    (advance : Q → Side → Fin b → Q)
    (factor : Q → Fin b → ℚ)
    (hfactor : ∀ state a, 0 ≤ factor state a)
    (n : ℕ) (state : Q) (decode : Code → Fin n → Side)
    (z : Code × (Fin n → Fin b)) :
    0 ≤ cycleBet advance factor n state decode z := by
  unfold cycleBet
  exact div_nonneg
    (cycleFactor_nonneg advance factor hfactor n state (decode z.1) z.2)
    (Nat.cast_nonneg _)

/-- For a nonempty macro side-code type and an alphabet of size at
least two, macro bets form a rational probability distribution. -/
theorem cycleBet_sum {b : ℕ} {Q Side Code : Type*}
    [Fintype Code] [Nonempty Code]
    (hb : 2 ≤ b)
    (advance : Q → Side → Fin b → Q)
    (factor : Q → Fin b → ℚ)
    (hfair : ∀ state, (∑ a : Fin b, factor state a) = (b : ℚ))
    (n : ℕ) (state : Q) (decode : Code → Fin n → Side) :
    (∑ z : Code × (Fin n → Fin b),
      cycleBet advance factor n state decode z) = 1 := by
  classical
  have hbpos : 0 < b := by omega
  let : Nonempty (Fin b) := ⟨⟨0, hbpos⟩⟩
  have hnonempty :
      Nonempty (Code × (Fin n → Fin b)) := inferInstance
  have hcardNat :
      0 < Fintype.card (Code × (Fin n → Fin b)) :=
    Fintype.card_pos_iff.mpr hnonempty
  have hcard :
      (Fintype.card (Code × (Fin n → Fin b)) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcardNat)
  unfold cycleBet
  calc
    (∑ z : Code × (Fin n → Fin b),
        cycleFactor advance factor n state (decode z.1) z.2 /
          (Fintype.card (Code × (Fin n → Fin b)) : ℚ)) =
      (∑ z : Code × (Fin n → Fin b),
        cycleFactor advance factor n state (decode z.1) z.2) /
          (Fintype.card (Code × (Fin n → Fin b)) : ℚ) := by
            simp_rw [div_eq_mul_inv]
            rw [Finset.sum_mul]
    _ = 1 := by
          rw [cycleFactor_encoded_sum advance factor hfair n state decode]
          exact div_self hcard

/-- The fair cycle-betting lemmas apply directly to a microstep
betting table already supplied by the autonomous multi-head model. -/
theorem cycleBet_legal_for_gambler {b t q k : ℕ}
    {Side Code : Type*} [Fintype Code] [Nonempty Code]
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (advance : Fin q → Side → Fin b → Fin q)
    (n : ℕ) (decode : Code → Fin n → Side) :
    (∀ state z, 0 ≤
      cycleBet advance (fun s a => (b : ℚ) * G.bet s a)
        n state decode z) ∧
    (∀ state, (∑ z : Code × (Fin n → Fin b),
      cycleBet advance (fun s a => (b : ℚ) * G.bet s a)
        n state decode z) = 1) := by
  constructor
  · intro state z
    exact cycleBet_nonneg advance
      (fun s a => (b : ℚ) * G.bet s a)
      (rationalFactor_nonneg G) n state decode z
  · intro state
    have hb : 2 ≤ b := by
      simpa only [Fintype.card_fin] using G.alphabet_card
    exact cycleBet_sum hb advance
      (fun s a => (b : ℚ) * G.bet s a)
      (rationalFactor_fair G) n state decode

/-- A finite initial segment combined with a bounded tail gives a
global upper bound for a natural-number sequence. -/
private theorem bddAbove_nat_range_of_tail (f : ℕ → ℝ)
    (N : ℕ) (C : ℝ)
    (h : ∀ n, N ≤ n → f n ≤ C) : BddAbove (Set.range f) := by
  let M : ℝ := max C 0 + ∑ i ∈ Finset.range N, |f i|
  refine ⟨M, ?_⟩
  rintro y ⟨n, rfl⟩
  have hsumNonneg : 0 ≤ ∑ i ∈ Finset.range N, |f i| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg (f i))
  by_cases hn : n < N
  · have hsingle : |f n| ≤ ∑ i ∈ Finset.range N, |f i| :=
      Finset.single_le_sum
        (fun i _ => abs_nonneg (f i)) (Finset.mem_range.mpr hn)
    calc
      f n ≤ |f n| := le_abs_self _
      _ ≤ ∑ i ∈ Finset.range N, |f i| := hsingle
      _ ≤ M := by
        dsimp [M]
        have hmax : (0 : ℝ) ≤ max C 0 := le_max_right _ _
        exact le_add_of_nonneg_left hmax
  · calc
      f n ≤ C := h n (Nat.le_of_not_lt hn)
      _ ≤ max C 0 := le_max_left _ _
      _ ≤ M := by
        dsimp [M]
        simpa using add_le_add
          (le_refl (max C 0)) hsumNonneg

/-- The existing one-head Schnorr–Stimm dichotomy bounds normalized
capital on a normal tape, including an absorbing zero state. -/
theorem oneHead_bddAbove_of_normal {b t q : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) 0)
    (x : ℕ → Fin b) (hx : IsNormal x) :
    BddAbove (Set.range (G.normalizedCapital x)) := by
  rcases G.oneHead_schnorr_stimm x hx with
    ⟨N, hconst⟩ | ⟨r, hrpos, hrlt, N, hdecay⟩
  · apply bddAbove_nat_range_of_tail
      (G.normalizedCapital x) N (G.normalizedCapital x N)
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hshift : ∀ d : ℕ,
        G.normalizedCapital x (N + d) = G.normalizedCapital x N := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          calc
            G.normalizedCapital x (N + (d + 1)) =
                G.normalizedCapital x ((N + d) + 1) := by
                  rfl
            _ = G.normalizedCapital x (N + d) :=
              (hconst (N + d) (by omega)).symm
            _ = G.normalizedCapital x N := ih
    exact le_of_eq (hshift d)
  · have hpow : ∀ n : ℕ, r ^ n ≤ 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          calc
            r ^ (n + 1) = r ^ n * r := pow_succ _ _
            _ ≤ 1 * r := mul_le_mul_of_nonneg_right ih hrpos.le
            _ ≤ 1 := by simpa using hrlt.le
    apply bddAbove_nat_range_of_tail (G.normalizedCapital x) N 1
    intro n hn
    exact (hdecay n hn).trans (hpow n)

/-- A positive logarithmic gain on cofinally many lengths implies
exact exponential gain; no positive lower asymptotic rate is needed. -/
theorem exponentialGain_of_log_subsequence
    (d : ℕ → ℝ) (gamma : ℝ) (hgamma : 0 < gamma)
    (h : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      0 < d n ∧ gamma * (n : ℝ) ≤ Real.log (d n)) :
    ExponentialGain d := by
  have hbase : 1 < Real.exp gamma := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hgamma
  refine ⟨Real.exp gamma, hbase, ?_⟩
  intro N
  obtain ⟨n, hn, hpos, hlog⟩ := h N
  refine ⟨n, hn, ?_⟩
  calc
    (Real.exp gamma) ^ n = Real.exp (gamma * (n : ℝ)) := by
      rw [mul_comm gamma (n : ℝ), Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log (d n)) := Real.exp_le_exp.mpr hlog
    _ = d n := Real.exp_log hpos

end

end Agafonov.Algthermo

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Universal cylinder likelihood

A rational finite mixture of smoothed type laws defines positive consistent
wagers with logarithmic regret against the empirical probabilities.

This construction supports the Lutz–Nandakumar–Pulari entropy formulas
in Theorem 5.1, as used in §3 of *Partition functions of finite-state
energies and loss of normality*.
-/

@[expose] public section



namespace Agafonov.Algthermo
open scoped BigOperators
noncomputable section

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

/-- Positive wager obtained by adding one to each count before normalizing. -/
def countWager {k : ℕ} (c : A → Fin (k + 1)) (a : A) : ℝ :=
  ((c a : ℕ) + 1 : ℝ) / (∑ v, ((c v : ℕ) + 1 : ℝ))

omit [DecidableEq A] in
private theorem countWager_den_pos {k : ℕ} (c : A → Fin (k + 1)) :
    0 < ∑ v, ((c v : ℕ) + 1 : ℝ) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  apply Finset.sum_pos'
  · intro v _
    exact add_nonneg (Nat.cast_nonneg _) zero_le_one
  · exact ⟨a, Finset.mem_univ _, add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one⟩

omit [DecidableEq A] in
/-- Adding one to every symbol count gives a strictly positive wager. -/
theorem countWager_pos {k : ℕ} (c : A → Fin (k + 1)) (a : A) :
    0 < countWager c a :=
  div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) (countWager_den_pos c)

omit [DecidableEq A] in
/-- Smoothed symbol-count wagers sum to one. -/
theorem sum_countWager {k : ℕ} (c : A → Fin (k + 1)) :
    ∑ a, countWager c a = 1 := by
  simp only [countWager, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (countWager_den_pos c))

/-- Universal finite-window mass, averaging the smoothed product laws indexed
by all bounded count vectors. No type-class enumeration is needed. -/
def universalBlockMass (k : ℕ) {n : ℕ} (w : Fin n → A) : ℝ :=
  (∑ c : A → Fin (k + 1), ∏ i, countWager c (w i)) /
    (Fintype.card (A → Fin (k + 1)) : ℝ)

/-- The uniform mixture dominates each smoothed count law divided by the number of count vectors. -/
theorem countWager_product_le_universalBlockMass {k n : ℕ}
    (w : Fin n → A) (c : A → Fin (k + 1)) :
    (∏ i, countWager c (w i)) / ((k + 1 : ℕ) ^ Fintype.card A : ℝ) ≤
      universalBlockMass k w := by
  have hd : 0 ≤ ((k + 1 : ℕ) ^ Fintype.card A : ℝ) := pow_nonneg (Nat.cast_nonneg _) _
  simp only [universalBlockMass, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ hd
  exact Finset.single_le_sum
    (fun d _ => Finset.prod_nonneg fun i _ => (countWager_pos d (w i)).le)
    (Finset.mem_univ c)

/-- Every finite word has positive universal mixture mass. -/
theorem universalBlockMass_pos (k : ℕ) {n : ℕ} (w : Fin n → A) :
    0 < universalBlockMass k w := by
  unfold universalBlockMass
  apply div_pos
  · apply Finset.sum_pos'
    · intro c _
      exact Finset.prod_nonneg fun i _ => (countWager_pos c (w i)).le
    · let c : A → Fin (k + 1) := fun _ => 0
      exact ⟨c, Finset.mem_univ _, Finset.prod_pos fun i _ => countWager_pos c (w i)⟩
  · exact Nat.cast_pos.mpr Fintype.card_pos

omit [Nonempty A] in
/-- The universal mixture assigns mass one to the empty word. -/
theorem universalBlockMass_empty (k : ℕ) (w : Fin 0 → A) :
    universalBlockMass k w = 1 := by
  unfold universalBlockMass
  simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self (ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos))

omit [Nonempty A] [DecidableEq A] in
private theorem countWager_prod_snoc {k n : ℕ} (c : A → Fin (k + 1))
    (w : Fin n → A) (v : A) :
    (∏ i, countWager c (Fin.snoc (α := fun _ => A) w v i)) =
      (∏ i, countWager c (w i)) * countWager c v := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- The uniform mixture is a cylinder mass: summing over extensions returns
the mass before the extension. This permits the induced conditional bets. -/
theorem sum_universalBlockMass_snoc (k : ℕ) {n : ℕ} (w : Fin n → A) :
    (∑ v, universalBlockMass k (Fin.snoc (α := fun _ => A) w v)) = universalBlockMass k w := by
  unfold universalBlockMass
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp only [countWager_prod_snoc, ← Finset.mul_sum, sum_countWager, mul_one]

/-- The observed type is one index of the mixture, even for an empty word. -/
def observedCount {n : ℕ} (w : Fin n → A) (a : A) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i => w i = a).card,
    Nat.lt_succ_of_le (by simpa using
      Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => w i = a))⟩

omit [Nonempty A] in
/-- The symbol counts of a finite word sum to its length. -/
theorem sum_observedCount {n : ℕ} (w : Fin n → A) :
    ∑ a, (observedCount w a : ℕ) = n := by
  change ∑ a, ((Finset.univ : Finset (Fin n)).filter fun i => w i = a).card = n
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have he (i : Fin n) : (∑ a : A, if w i = a then (1 : ℕ) else 0) = 1 := by
    simp_rw [eq_comm (a := w i)]
    simp
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

omit [Nonempty A] in
private theorem observedCount_den {n : ℕ} (w : Fin n → A) :
    (∑ a, ((observedCount w a : ℕ) + 1 : ℝ)) = (n : ℝ) + Fintype.card A := by
  rw [Finset.sum_add_distrib, ← Nat.cast_sum, sum_observedCount]
  simp

/-- The universal mass dominates the fitted (unsmoothed) likelihood with the
explicit smoothing and model-selection penalties. -/
theorem empiricalLikelihood_le_universalBlockMass {n : ℕ} (w : Fin n → A) :
    (∏ i, ((observedCount w (w i) : ℕ) : ℝ) /
        ((n : ℝ) + Fintype.card A)) / ((n + 1 : ℕ) ^ Fintype.card A : ℝ) ≤
      universalBlockMass n w := by
  have hd : 0 ≤ (n : ℝ) + Fintype.card A := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine le_trans (div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _))
    (countWager_product_le_universalBlockMass w (observedCount w))
  apply Finset.prod_le_prod₀
  · intro i _
    exact div_nonneg (Nat.cast_nonneg _) hd
  · intro i _
    rw [countWager, observedCount_den]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd

/-- Relative frequencies on a finite sample. Positive sample length will
only be needed when comparing logarithms. -/
def observedProb {n : ℕ} (w : Fin n → A) (a : A) : ℝ :=
  (observedCount w a : ℕ) / (n : ℝ)

omit [Nonempty A] [Fintype A] in
private theorem positive_observedCount {n : ℕ} (w : Fin n → A) (i : Fin n) :
    0 < (observedCount w (w i) : ℝ) := by
  change 0 < ((Finset.univ.filter (fun j => w j = w i)).card : ℝ)
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)

omit [Nonempty A] in
private theorem sum_observed_log {n : ℕ} (w : Fin n → A) (hn : 0 < n) :
    (∑ i, Real.log (observedProb w (w i))) =
      (n : ℝ) * ∑ a, observedProb w a * Real.log (observedProb w a) := by
  have hn' : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  calc
    _ = ∑ a : A, ∑ _i ∈ Finset.univ.filter (fun i => w i = a),
        Real.log (observedProb w a) := by rw [Finset.sum_fiberwise' Finset.univ w]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_const, nsmul_eq_mul]
      change (observedCount w a : ℝ) * _ =
        (n : ℝ) * (((observedCount w a : ℝ) / (n : ℝ)) * _)
      field_simp [hn']

/-- The universal finite code pays at most logarithmic regret relative to
the fitted empirical law. No probability is assigned by an approximation
to the measured empirical entropy. -/
theorem universalBlockMass_entropy_bound {n : ℕ} (w : Fin n → A) (hn : 0 < n) :
    (n : ℝ) * (∑ a, observedProb w a * Real.log (observedProb w a)) -
        (Fintype.card A : ℝ) * (1 + Real.log (n + 1 : ℕ)) ≤
      Real.log (universalBlockMass n w) := by
  let D := (Fintype.card A : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : 0 ≤ D := Nat.cast_nonneg _
  have hs : 0 < (n : ℝ) + D := add_pos_of_pos_of_nonneg hn' hd
  have hp (i : Fin n) : 0 < ((observedCount w (w i) : ℕ) : ℝ) / ((n : ℝ) + D) :=
    div_pos (positive_observedCount w i) hs
  have hbase : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_succ n)
  have hpos : 0 < (∏ i, ((observedCount w (w i) : ℕ) : ℝ) / ((n : ℝ) + D)) /
      ((n + 1 : ℕ) ^ Fintype.card A : ℝ) :=
    div_pos (Finset.prod_pos (fun i _ => hp i)) (pow_pos hbase _)
  have hc := Real.log_le_log hpos (empiricalLikelihood_le_universalBlockMass w)
  rw [Real.log_div (Finset.prod_pos (fun i _ => hp i)).ne' (pow_pos hbase _).ne',
    Real.log_prod (fun i _ => (hp i).ne'), Real.log_pow] at hc
  have hlog (i : Fin n) :
      Real.log (((observedCount w (w i) : ℕ) : ℝ) / ((n : ℝ) + D)) =
        Real.log (observedProb w (w i)) -
          Real.log (((n : ℝ) + D) / (n : ℝ)) := by
    have hci := (positive_observedCount w i).ne'
    unfold observedProb
    rw [Real.log_div hci hs.ne', Real.log_div hci hn'.ne', Real.log_div hs.ne' hn'.ne']
    ring
  simp_rw [hlog] at hc
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_observed_log w hn] at hc
  have hpen : (n : ℝ) * Real.log (((n : ℝ) + D) / (n : ℝ)) ≤ D := by
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hs hn')) hn'.le
    have e : (n : ℝ) * ((((n : ℝ) + D) / (n : ℝ)) - 1) = D := by
      field_simp [hn'.ne']
      ring
    rw [e] at h
    exact h
  refine le_trans ?_ hc
  rw [mul_add, mul_one, ← sub_sub]
  exact sub_le_sub_right (sub_le_sub_left hpen _) _

omit [Nonempty A] [DecidableEq A] in
/-- The smoothed one-letter wager has exactly rational weight. -/
theorem countWager_rational {k : ℕ} (c : A → Fin (k + 1)) (a : A) :
    ∃ q : ℚ, (q : ℝ) = countWager c a := by
  refine ⟨((c a : ℕ) + 1 : ℚ) / (∑ v, ((c v : ℕ) + 1 : ℚ)), ?_⟩
  simp only [countWager, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_sum]

omit [Nonempty A] in
/-- The finite universal mass itself can be realized by an exact rational
table; no density or approximation step is needed. -/
theorem universalBlockMass_rational (k : ℕ) {n : ℕ} (w : Fin n → A) :
    ∃ q : ℚ, (q : ℝ) = universalBlockMass k w := by
  classical
  choose wq wq_eq using
    (fun (c : A → Fin (k+1)) (a : A) => countWager_rational c a)
  refine ⟨(∑ c : A → Fin (k+1), ∏ i, wq c (w i)) /
    (Fintype.card (A → Fin (k+1)) : ℚ), ?_⟩
  simp only [universalBlockMass, Rat.cast_div, Rat.cast_sum, Rat.cast_prod, Rat.cast_natCast, wq_eq]

/-- Summing the full universal word likelihood gives unit mass at every
specified length. -/
theorem sum_universalBlockMass (k n : ℕ) :
    (∑ w : Fin n → A, universalBlockMass k w) = 1 := by
  induction n with
  | zero =>
    simp only [universalBlockMass_empty, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => A)).sum_comp
      (fun w => universalBlockMass k w), Fintype.sum_prod_type, Finset.sum_comm]
    change (∑ w : Fin n → A, ∑ a : A, universalBlockMass k (Fin.snoc w a)) = 1
    simp only [sum_universalBlockMass_snoc, ih]

end
end Agafonov.Algthermo

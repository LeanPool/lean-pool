/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Helper lemmas for `row_block_mark_prob`

Chebyshev for a block of `b` columns, in three steps:

* the mean of the block sum is `b * mbar` when `q ∣ b` and every `q` consecutive columns have mean
sum `q * mbar`
  (`sum_integral_Ico_of_dvd`);
* the covariance of two bounded columns is at most `B ^ 2` in absolute value
(`abs_covariance_le_sq`), and vanishes when the
  columns are independent, so the block sum has variance at most `2 c b B ^ 2`
  (`variance_block_le`);
* Chebyshev's inequality gives the probability bound (`block_mark_prob_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.RowBlockMarkProbAux

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A bounded measurable function on a probability space is square integrable. -/
lemma memLp_two_of_abs_le {B : ℝ} {X : Ω → ℝ} (hX : Measurable X) (hbd : ∀ ω, |X ω| ≤ B) :
    MemLp X 2 P :=
  MemLp.of_bound hX.aestronglyMeasurable B (Filter.Eventually.of_forall fun ω => by
    simpa [Real.norm_eq_abs] using hbd ω)

/-- The variance of a random variable bounded by `B` is at most `B ^ 2`. -/
lemma variance_le_sq_of_abs_le {B : ℝ} {X : Ω → ℝ} (hX : Measurable X) (hbd : ∀ ω, |X ω| ≤ B) :
    Var[X; P] ≤ B ^ 2 := by
  have h := variance_le_sq_of_bounded (μ := P) (a := -B) (b := B) (X := X)
    (Filter.Eventually.of_forall fun ω => abs_le.mp (hbd ω)) hX.aemeasurable
  have e : (B - -B) / 2 = B := by ring
  simpa [e] using h

/-- Twice the absolute covariance is at most the sum of the variances. -/
lemma two_mul_abs_covariance_le {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    2 * |cov[X, Y; P]| ≤ Var[X; P] + Var[Y; P] := by
  have h1 := variance_nonneg (X + Y) P
  have h2 := variance_nonneg (X - Y) P
  rw [variance_add hX hY] at h1
  rw [variance_sub hX hY] at h2
  have : |cov[X, Y; P]| ≤ (Var[X; P] + Var[Y; P]) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- The covariance of two columns bounded by `B` is at most `B ^ 2` in absolute value. -/
lemma abs_covariance_le_sq {B : ℝ} {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXb : ∀ ω, |X ω| ≤ B) (hYb : ∀ ω, |Y ω| ≤ B) : |cov[X, Y; P]| ≤ B ^ 2 := by
  have h := two_mul_abs_covariance_le (memLp_two_of_abs_le (P := P) hX hXb)
    (memLp_two_of_abs_le (P := P) hY hYb)
  have h1 := variance_le_sq_of_abs_le (P := P) hX hXb
  have h2 := variance_le_sq_of_abs_le (P := P) hY hYb
  linarith

/-- If every `q` consecutive terms of `f` sum to `q * m`, then every block of `q * k` consecutive
terms sums to
`q * k * m`. -/
lemma sum_Ico_of_period {f : ℤ → ℝ} {q : ℕ} {m : ℝ}
    (hmean : ∀ i₀ : ℤ, (∑ i ∈ Finset.Ico i₀ (i₀ + (q : ℤ)), f i) = (q : ℝ) * m) (a : ℤ) (k : ℕ) :
    (∑ i ∈ Finset.Ico a (a + ((q * k : ℕ) : ℤ)), f i) = ((q * k : ℕ) : ℝ) * m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico a (a + ((q * (k + 1) : ℕ) : ℤ)) =
        Finset.Ico a (a + ((q * k : ℕ) : ℤ)) ∪
          Finset.Ico (a + ((q * k : ℕ) : ℤ)) (a + ((q * k : ℕ) : ℤ) + (q : ℤ)) := by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by push_cast; omega)]
      congr 1
      push_cast
      ring
    rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), ih, hmean]
    push_cast
    ring

/-- The block sum of `b = q * k` columns has mean `b * m`. -/
lemma integral_block_sum {W : ℤ → Ω → ℝ} (hW : ∀ i, Measurable (W i)) {B : ℝ}
    (hbd : ∀ i ω, |W i ω| ≤ B) {q b : ℕ} (hqb : q ∣ b) {m : ℝ}
    (hmean : ∀ i₀ : ℤ, (∑ i ∈ Finset.Ico i₀ (i₀ + (q : ℤ)), ∫ ω, W i ω ∂P) = (q : ℝ) * m) (a : ℤ) :
    ∫ ω, (∑ i ∈ Finset.Ico a (a + (b : ℤ)), W i ω) ∂P = (b : ℝ) * m := by
  obtain ⟨k, rfl⟩ := hqb
  have hint : ∀ i, Integrable (W i) P := fun i =>
    (memLp_two_of_abs_le (P := P) (hW i) (hbd i)).integrable (by norm_num)
  rw [integral_finsetSum _ fun i _ => hint i]
  exact sum_Ico_of_period hmean a k

/-- Number of columns of a block within distance `< c` of a given column is at most `2 c`. -/
lemma card_near_le (c : ℕ) (I : Finset ℤ) (i : ℤ) :
    (I.filter fun j => |i - j| < (c : ℤ)).card ≤ 2 * c := by
  calc (I.filter fun j => |i - j| < (c : ℤ)).card ≤ (Finset.Ioo (i - c) (i + c)).card :=
        Finset.card_le_card fun j hj => by
          rw [Finset.mem_filter] at hj
          have := abs_lt.mp hj.2
          rw [Finset.mem_Ioo]
          constructor <;> linarith [this.1, this.2]
    _ = (i + c - (i - c) - 1).toNat := Int.card_Ioo _ _
    _ ≤ 2 * c := by omega

/-- The variance of a block sum of `b` columns, `c`-dependent and bounded by `B`, is at most `2 c b
B ^ 2`.
-/
lemma variance_block_le {W : ℤ → Ω → ℝ} (hW : ∀ i, Measurable (W i)) {B : ℝ}
    (hbd : ∀ i ω, |W i ω| ≤ B) {c : ℕ}
    (hind : ∀ i i' : ℤ, (c : ℤ) ≤ |i - i'| → IndepFun (W i) (W i') P) (b : ℕ) (a : ℤ) :
    Var[fun ω => ∑ i ∈ Finset.Ico a (a + (b : ℤ)), W i ω; P] ≤ 2 * c * b * B ^ 2 := by
  have hL : ∀ i, MemLp (W i) 2 P := fun i => memLp_two_of_abs_le (hW i) (hbd i)
  rw [variance_fun_sum' fun i _ => hL i]
  set I := Finset.Ico a (a + (b : ℤ)) with hI
  have hpair : ∀ i j, cov[W i, W j; P] ≤ if |i - j| < (c : ℤ) then B ^ 2 else 0 := by
    intro i j
    split_ifs with h
    · exact (le_abs_self _).trans (abs_covariance_le_sq (hW i) (hW j) (hbd i) (hbd j))
    · exact ((hind i j (not_lt.mp h)).covariance_eq_zero (hL i) (hL j)).le
  calc ∑ i ∈ I, ∑ j ∈ I, cov[W i, W j; P]
      ≤ ∑ i ∈ I, ∑ j ∈ I, if |i - j| < (c : ℤ) then B ^ 2 else 0 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = ∑ i ∈ I, ((I.filter fun j => |i - j| < (c : ℤ)).card : ℝ) * B ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        simp
    _ ≤ ∑ _i ∈ I, 2 * (c : ℝ) * B ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := card_near_le c I i
        have h' : ((I.filter fun j => |i - j| < (c : ℤ)).card : ℝ) ≤ 2 * (c : ℝ) := by
          exact_mod_cast h
        exact mul_le_mul_of_nonneg_right h' (sq_nonneg B)
    _ = 2 * c * b * B ^ 2 := by
        rw [Finset.sum_const, hI, Int.card_Ico]
        have : (a + (b : ℤ) - a).toNat = b := by omega
        rw [this, nsmul_eq_mul]
        ring

/-- Chebyshev for the average of a block of `b` columns. -/
lemma block_mark_prob_le {W : ℤ → Ω → ℝ} (hW : ∀ i, Measurable (W i)) {B : ℝ}
    (hbd : ∀ i ω, |W i ω| ≤ B) {c : ℕ}
    (hind : ∀ i i' : ℤ, (c : ℤ) ≤ |i - i'| → IndepFun (W i) (W i') P)
    {q b : ℕ} (hb : 0 < b) (hqb : q ∣ b) {m : ℝ}
    (hmean : ∀ i₀ : ℤ, (∑ i ∈ Finset.Ico i₀ (i₀ + (q : ℤ)), ∫ ω, W i ω ∂P) = (q : ℝ) * m)
    (a : ℤ) {t : ℝ} (ht : 0 < t) :
    P {ω | t < |(∑ i ∈ Finset.Ico a (a + (b : ℤ)), W i ω) / (b : ℝ) - m|} ≤
      ENNReal.ofReal (2 * (c : ℝ) * B ^ 2 / ((b : ℝ) * t ^ 2)) := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hL : ∀ i, MemLp (W i) 2 P := fun i => memLp_two_of_abs_le (hW i) (hbd i)
  have hS : MemLp (fun ω => ∑ i ∈ Finset.Ico a (a + (b : ℤ)), W i ω) 2 P := by
    exact memLp_finsetSum (μ := P) (p := 2) (Finset.Ico a (a + (b : ℤ))) fun i _ => hL i
  have hmeanS := integral_block_sum hW hbd hqb hmean a
  have hcheb := meas_ge_le_variance_div_sq hS (mul_pos hbpos ht)
  have hsub : {ω | t < |(∑ i ∈ Finset.Ico a (a + (b : ℤ)), W i ω) / (b : ℝ) - m|} ⊆
      {ω | (b : ℝ) * t ≤ |(∑ i ∈ Finset.Ico a (a + (b : ℤ)), W i ω) -
        P[fun ω => ∑ i ∈ Finset.Ico a (a + (b : ℤ)), W i ω]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hmeanS]
    have : (∑ i ∈ Finset.Ico a (a + (b : ℤ)), W i ω) - (b : ℝ) * m =
        (b : ℝ) * ((∑ i ∈ Finset.Ico a (a + (b : ℤ)), W i ω) / (b : ℝ) - m) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hbpos]
    exact (mul_lt_mul_of_pos_left hω hbpos).le
  refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  have hv := variance_block_le hW hbd hind b a
  have hpos : 0 < ((b : ℝ) * t) ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  calc _ ≤ 2 * (c : ℝ) * b * B ^ 2 * ((b : ℝ) * t ^ 2) :=
        mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by ring

end AhlbergHoffman.Strict.Improvement.RowBlockMarkProbAux

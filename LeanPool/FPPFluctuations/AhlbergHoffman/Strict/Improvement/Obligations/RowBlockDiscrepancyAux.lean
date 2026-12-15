/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.Int.Interval

/-!
# Helper lemmas for `row_block_discrepancy`

Elementary bookkeeping for the pathwise block decomposition of a row sum: the length of a filtered
`List.range` as a sum of indicators, the comparison of integer and natural intervals, the cost of a
single block of columns, the splitting of `range (D * b)` into blocks, and the count of blocks with
an
internal change of row against the total variation of the row list.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.RowBlockDiscrepancyAux

/-- The length of a filtered `List.range` is a sum of indicators. -/
theorem length_filter_range (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    (((List.range n).filter fun v => decide (p v)).length : ℝ) =
      ∑ v ∈ Finset.range n, if p v then (1 : ℝ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ,
      Nat.cast_add, ih]
    by_cases h : p n <;> simp [h]

/-- A sum over an integer interval of natural length is a sum over the corresponding natural
interval. -/
theorem sum_Ico_int (g : ℤ → ℝ) (a b : ℕ) :
    ∑ i ∈ Finset.Ico (a : ℤ) ((a : ℤ) + b), g i = ∑ j ∈ Finset.Ico a (a + b), g (j : ℤ) := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map, Finset.sum_Ico_eq_sum_range]
  simp

/-- The block of columns `[v * b, v * b + b)` contains a change of the row. -/
def Chg (k : ℕ → ℤ) (b v : ℕ) : Prop :=
  ∃ i ∈ Finset.Ico (v * b + 1) (v * b + b), k i ≠ k (i - 1)

/-- Without a change inside the block, the row is constant on it. -/
theorem const_of_not_chg {k : ℕ → ℤ} {b v : ℕ} (h : ¬ Chg k b v) :
    ∀ i ∈ Finset.Ico (v * b) (v * b + b), k i = k (v * b) := by
  intro i hi
  rw [Finset.mem_Ico] at hi
  obtain ⟨h1, h2⟩ := hi
  induction i, h1 using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have hi' := ih (by omega)
    have hstep : k (i + 1) = k i := by
      by_contra hne
      exact h ⟨i + 1, by rw [Finset.mem_Ico]; omega, by simpa using hne⟩
    rw [hstep, hi']

/-- A block with a change of row has total variation at least one inside it. -/
theorem chg_le_variation (k : ℕ → ℤ) (b v : ℕ) [Decidable (Chg k b v)] :
    (if Chg k b v then (1 : ℤ) else 0) ≤
      ∑ i ∈ Finset.Ico (v * b + 1) (v * b + b), |k i - k (i - 1)| := by
  split_ifs with h
  · obtain ⟨i, hi, hne⟩ := h
    calc (1 : ℤ) ≤ |k i - k (i - 1)| := Int.one_le_abs (sub_ne_zero.2 hne)
      _ ≤ _ := Finset.single_le_sum (f := fun i => |k i - k (i - 1)|)
        (fun _ _ => abs_nonneg _) hi
  · exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- Variation inside the first `D` blocks is at most the total variation up to `D * b`. -/
theorem sum_blocks_le (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i) (b : ℕ) (hb : 0 < b) (D : ℕ) :
    ∑ v ∈ Finset.range D, ∑ i ∈ Finset.Ico (v * b + 1) (v * b + b), f i ≤
      ∑ i ∈ Finset.Ico 1 (D * b), f i := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    have e : (D + 1) * b = D * b + b := by ring
    rw [e]
    have h1 : ∑ i ∈ Finset.Ico 1 (D * b), f i ≤ ∑ i ∈ Finset.Ico 1 (D * b + 1), f i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right (Nat.le_succ _)) (fun i _ _ => hf i)
    have h2 := Finset.sum_Ico_consecutive f (m := 1) (n := D * b + 1) (k := D * b + b)
      (by omega) (by omega)
    linarith

/-- The number of blocks with an internal change of row is at most the total variation. -/
theorem count_chg_le (k : ℕ → ℤ) (b : ℕ) (hb : 0 < b) (N : ℕ) [∀ v, Decidable (Chg k b v)] :
    ∑ v ∈ Finset.range (N / b), (if Chg k b v then (1 : ℤ) else 0) ≤
      ∑ i ∈ Finset.Ico 1 N, |k i - k (i - 1)| := by
  have hDb : N / b * b ≤ N := Nat.div_mul_le_self N b
  calc ∑ v ∈ Finset.range (N / b), (if Chg k b v then (1 : ℤ) else 0)
      ≤ ∑ v ∈ Finset.range (N / b), ∑ i ∈ Finset.Ico (v * b + 1) (v * b + b),
          |k i - k (i - 1)| := Finset.sum_le_sum fun v _ => chg_le_variation k b v
    _ ≤ ∑ i ∈ Finset.Ico 1 (N / b * b), |k i - k (i - 1)| :=
        sum_blocks_le (fun i => |k i - k (i - 1)|) (fun _ => abs_nonneg _) b hb _
    _ ≤ ∑ i ∈ Finset.Ico 1 N, |k i - k (i - 1)| :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right hDb) (fun _ _ _ => abs_nonneg _)

/-- A sum over `range (D * b)` splits into the sums over the `D` blocks. -/
theorem sum_range_mul_eq (g : ℕ → ℝ) (b D : ℕ) :
    ∑ i ∈ Finset.range (D * b), g i =
      ∑ v ∈ Finset.range D, ∑ i ∈ Finset.Ico (v * b) (v * b + b), g i := by
  induction D with
  | zero => simp
  | succ D ih =>
    have e : (D + 1) * b = D * b + b := by ring
    rw [Finset.sum_range_succ, ← ih, e]
    exact (Finset.sum_range_add_sum_Ico g (Nat.le_add_right (D * b) b)).symm

/-- The cost of one block of `b` columns: a constant unmarked block costs at most `b t`, every other
block at most `2 B b`. -/
theorem block_bound (B t mbar : ℝ) (hB : 0 ≤ B) (ht : 0 ≤ t) (hm : |mbar| ≤ B)
    (b : ℕ) (hb : 0 < b) (w : ℤ → ℤ → ℝ) (hw : ∀ i k, |w i k| ≤ B) (k : ℕ → ℤ) (v : ℕ)
    (P Q : Prop) [Decidable P] [Decidable Q]
    (hP : ¬ P →
      |(∑ i ∈ Finset.Ico ((v : ℤ) * b) ((v : ℤ) * b + b), w i (k (v * b))) / (b : ℝ) - mbar| ≤ t)
    (hQ : ¬ Q → ∀ i ∈ Finset.Ico (v * b) (v * b + b), k i = k (v * b)) :
    |∑ i ∈ Finset.Ico (v * b) (v * b + b), (w (i : ℤ) (k i) - mbar)| ≤
      b * t + 2 * B * b * (if P then (1 : ℝ) else 0) + 2 * B * b * (if Q then (1 : ℝ) else 0) := by
  have hx : ∀ i : ℕ, |w (i : ℤ) (k i) - mbar| ≤ 2 * B := fun i =>
    (abs_sub _ _).trans (by linarith [hw (i : ℤ) (k i)])
  have hcard : (Finset.Ico (v * b) (v * b + b)).card = b := by simp
  have hcrude : |∑ i ∈ Finset.Ico (v * b) (v * b + b), (w (i : ℤ) (k i) - mbar)| ≤
      2 * B * b := by
    calc _ ≤ ∑ i ∈ Finset.Ico (v * b) (v * b + b), |w (i : ℤ) (k i) - mbar| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Ico (v * b) (v * b + b), 2 * B := Finset.sum_le_sum fun i _ => hx i
      _ = 2 * B * b := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  have hbt : 0 ≤ (b : ℝ) * t := by positivity
  have hb' : 0 ≤ 2 * B * (b : ℝ) := by positivity
  by_cases hP' : P <;> by_cases hQ' : Q
  · simp only [hP', hQ', ↓reduceIte]; linarith
  · simp only [hP', hQ', ↓reduceIte]; linarith
  · simp only [hP', hQ', ↓reduceIte]; linarith
  · simp only [hP', hQ', ↓reduceIte]
    have hconst := hQ hQ'
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
    have h1 : ∑ i ∈ Finset.Ico (v * b) (v * b + b), (w (i : ℤ) (k i) - mbar) =
        ∑ i ∈ Finset.Ico (v * b) (v * b + b), w (i : ℤ) (k (v * b)) - b * mbar := by
      rw [Finset.sum_sub_distrib,
        Finset.sum_congr rfl (fun i hi => by rw [hconst i hi]), Finset.sum_const, hcard,
        nsmul_eq_mul]
    have h2 := sum_Ico_int (fun i => w i (k (v * b))) (v * b) b
    push_cast at h2
    have h3 := hP hP'
    rw [h2] at h3
    rw [h1]
    set S := ∑ i ∈ Finset.Ico (v * b) (v * b + b), w (i : ℤ) (k (v * b)) with hS
    have h4 : S - b * mbar = b * (S / b - mbar) := by field_simp
    rw [h4, abs_mul, abs_of_pos hbpos]
    nlinarith


/-- Pathwise discrepancy bound in terms of the number of marked recorded sites (Part V, Section
6.3).
-/
theorem main_bound (B t mbar δ η : ℝ) (hB : 0 ≤ B) (ht : 0 ≤ t) (hm : |mbar| ≤ B)
    (b N : ℕ) (hb : 0 < b) (w : ℤ → ℤ → ℝ) (hw : ∀ i k, |w i k| ≤ B)
    (k : ℕ → ℤ) (O : Finset ℕ) (hO : O ⊆ Finset.range N)
    (hvar : ((|k 0| + ∑ i ∈ Finset.Ico 1 N, |k i - k (i - 1)| : ℤ) : ℝ) ≤ δ * N)
    (hcard : (O.card : ℝ) ≤ η * N) :
    |∑ i ∈ Finset.range N \ O, (w (i : ℤ) (k i) - mbar)| ≤
      t * N + 2 * B * b *
        (((List.range (N / b)).filter fun v : ℕ =>
            t < |(∑ i ∈ Finset.Ico ((v : ℤ) * b) ((v : ℤ) * b + b), w i (k (v * b))) / (b : ℝ) -
              mbar|).length : ℝ) +
      2 * B * ((b : ℝ) * δ * N + b + η * N) := by
  classical
  set x : ℕ → ℝ := fun i => w (i : ℤ) (k i) - mbar with hxdef
  have hx : ∀ i : ℕ, |x i| ≤ 2 * B := fun i =>
    (abs_sub _ _).trans (by linarith [hw (i : ℤ) (k i)])
  set D := N / b with hD
  have hDb : D * b ≤ N := Nat.div_mul_le_self N b
  have hDmod : D * b + N % b = N := by rw [mul_comm]; exact Nat.div_add_mod N b
  have hmod : N % b < b := Nat.mod_lt N hb
  -- marks and changes
  set mk : ℕ → Prop := fun v =>
    t < |(∑ i ∈ Finset.Ico ((v : ℤ) * b) ((v : ℤ) * b + b), w i (k (v * b))) / (b : ℝ) - mbar|
    with hmk
  have hM := length_filter_range mk D
  have hblock : ∀ v ∈ Finset.range D, |∑ i ∈ Finset.Ico (v * b) (v * b + b), x i| ≤
      b * t + 2 * B * b * (if mk v then (1 : ℝ) else 0) +
        2 * B * b * (if Chg k b v then (1 : ℝ) else 0) := fun v _ =>
    block_bound B t mbar hB ht hm b hb w hw k v (mk v) (Chg k b v)
      (fun h => not_lt.1 h) (fun h => const_of_not_chg h)
  -- the number of changing blocks
  have hC : ∑ v ∈ Finset.range D, (if Chg k b v then (1 : ℝ) else 0) ≤ δ * N := by
    have h1 := count_chg_le k b hb N
    have h2 : (∑ v ∈ Finset.range D, (if Chg k b v then (1 : ℤ) else 0) : ℤ) ≤
        ∑ i ∈ Finset.Ico 1 N, |k i - k (i - 1)| := h1
    have h3 : ((∑ v ∈ Finset.range D, (if Chg k b v then (1 : ℤ) else 0) : ℤ) : ℝ) ≤
        ((|k 0| + ∑ i ∈ Finset.Ico 1 N, |k i - k (i - 1)| : ℤ) : ℝ) :=
      Int.cast_le.2 (by linarith [abs_nonneg (k 0)])
    have h4 : ((∑ v ∈ Finset.range D, (if Chg k b v then (1 : ℤ) else 0) : ℤ) : ℝ) =
        ∑ v ∈ Finset.range D, (if Chg k b v then (1 : ℝ) else 0) := by
      push_cast; rfl
    linarith
  -- splitting the sum
  have hsplit : ∑ i ∈ Finset.range N, x i =
      ∑ v ∈ Finset.range D, ∑ i ∈ Finset.Ico (v * b) (v * b + b), x i +
        ∑ i ∈ Finset.Ico (D * b) N, x i := by
    rw [← sum_range_mul_eq x b D]
    exact (Finset.sum_range_add_sum_Ico x hDb).symm
  have hblocks : |∑ v ∈ Finset.range D, ∑ i ∈ Finset.Ico (v * b) (v * b + b), x i| ≤
      D * (b * t) + 2 * B * b * ∑ v ∈ Finset.range D, (if mk v then (1 : ℝ) else 0) +
        2 * B * b * ∑ v ∈ Finset.range D, (if Chg k b v then (1 : ℝ) else 0) := by
    calc _ ≤ ∑ v ∈ Finset.range D, |∑ i ∈ Finset.Ico (v * b) (v * b + b), x i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Finset.range D, (b * t + 2 * B * b * (if mk v then (1 : ℝ) else 0) +
            2 * B * b * (if Chg k b v then (1 : ℝ) else 0)) := Finset.sum_le_sum hblock
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum (Finset.range D) (fun v => if mk v then (1 : ℝ) else 0) (2 * B * b),
          ← Finset.mul_sum (Finset.range D) (fun v => if Chg k b v then (1 : ℝ) else 0)
            (2 * B * b),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrem : |∑ i ∈ Finset.Ico (D * b) N, x i| ≤ 2 * B * b := by
    calc _ ≤ ∑ i ∈ Finset.Ico (D * b) N, |x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Ico (D * b) N, 2 * B := Finset.sum_le_sum fun i _ => hx i
      _ = 2 * B * ((N - D * b : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ 2 * B * b := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast (by omega : N - D * b ≤ b)
  -- omitted set
  have hOsum : |∑ i ∈ O, x i| ≤ 2 * B * (η * N) := by
    calc _ ≤ ∑ i ∈ O, |x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ O, 2 * B := Finset.sum_le_sum fun i _ => hx i
      _ = 2 * B * (O.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * B * (η * N) := mul_le_mul_of_nonneg_left hcard (by positivity)
  have hdiff : ∑ i ∈ Finset.range N \ O, x i = ∑ i ∈ Finset.range N, x i - ∑ i ∈ O, x i := by
    rw [eq_sub_iff_add_eq]; exact Finset.sum_sdiff hO
  have hDt : (D : ℝ) * (b * t) ≤ t * N := by
    have : (D : ℝ) * b ≤ N := by exact_mod_cast hDb
    nlinarith
  have hCmul : 2 * B * b * ∑ v ∈ Finset.range D, (if Chg k b v then (1 : ℝ) else 0) ≤
      2 * B * b * (δ * N) := mul_le_mul_of_nonneg_left hC (by positivity)
  rw [hM]
  change |∑ i ∈ Finset.range N \ O, x i| ≤ _
  rw [hdiff]
  have habs : |∑ i ∈ Finset.range N, x i - ∑ i ∈ O, x i| ≤
      |∑ i ∈ Finset.range N, x i| + |∑ i ∈ O, x i| := abs_sub _ _
  have habs2 : |∑ i ∈ Finset.range N, x i| ≤
      |∑ v ∈ Finset.range D, ∑ i ∈ Finset.Ico (v * b) (v * b + b), x i| +
        |∑ i ∈ Finset.Ico (D * b) N, x i| := by
    rw [hsplit]; exact abs_add_le _ _
  nlinarith

end AhlbergHoffman.Strict.Improvement.RowBlockDiscrepancyAux

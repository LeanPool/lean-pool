/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two anti-diagonals generate the even-sum lattice in increment coordinates.
This is the algebraic step in Section 4 of Cao–Tang–Wu. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace IrregularRegular

/-- The integer coordinate vector concentrated at index `i`. -/
def unitVec (i : ℕ) : ℕ → ℤ := fun k => if i = k then 1 else 0

/-- An allowed edge type in increment coordinates. -/
def AllowedType (d a b : ℕ) : Prop := a < d ∧ b < d ∧ (a + b = d - 2 ∨ a + b = d - 1)

/-- The increment coordinate `i` corresponds to raising a vertex degree from `i` to `i+1`. -/
def increment (i : ℕ) : ℕ → ℤ := unitVec (i + 1) - unitVec i

/-- Effect on the degree histogram of adding an edge with initial degrees `a,b`. -/
def edgeMove (a b : ℕ) : ℕ → ℤ := increment a + increment b

/-- Suffix coefficient used in the twofold prefix norm. -/
def suffix (d : ℕ) (c : ℕ → ℤ) (i : ℕ) : ℤ := ∑ j ∈ Ico i d, c j

/-- The coordinate sum `S` appearing in the lattice bound. -/
def total (d : ℕ) (c : ℕ → ℤ) : ℤ := ∑ j ∈ range d, c j

/-- The two allowed types giving the adjacent difference at index `j`. -/
theorem allowed_adjacent {d j : ℕ} (hj : j < d - 1) :
    AllowedType d (d - 2 - j) (j + 1) ∧ AllowedType d (d - 2 - j) j := by
  unfold AllowedType
  omega

/-- Each adjacent difference is the difference of two anti-diagonal vectors. -/
theorem adjacent_edgeMove (a j : ℕ) :
    edgeMove a (j + 1) - edgeMove a j = increment (j + 1) - increment j := by
  unfold edgeMove
  abel

/-- One of the two anti-diagonals contains a loop in the type index set. -/
theorem exists_allowed_diagonal {d : ℕ} (hd : 2 ≤ d) :
    ∃ m, AllowedType d m m := by
  refine ⟨(d - 1) / 2, ?_⟩
  unfold AllowedType
  omega

/-- Telescoping identity for adjacent differences with suffix coefficients. -/
theorem suffix_decomposition {A : Type*} [AddCommGroup A]
    (c : ℕ → ℤ) (f : ℕ → A) (d : ℕ) :
    (∑ j ∈ range (d + 1), c j • f j) = total (d + 1) c • f 0 +
      ∑ j ∈ range d, suffix (d + 1) c (j + 1) • (f (j + 1) - f j) := by
  induction d with
  | zero => simp [total]
  | succ d ih =>
    have h₁ : ∀ j ∈ range d, suffix (d + 2) c (j + 1) =
        suffix (d + 1) c (j + 1) + c (d + 1) := by
      intro j hj
      unfold suffix
      exact sum_Ico_succ_top (by simpa using (Nat.succ_le_succ (Nat.le_of_lt (mem_range.mp hj)))) _
    have h₂ : suffix (d + 2) c (d + 1) = c (d + 1) := by simp [suffix]
    have telescoping (n : ℕ) : ∑ j ∈ range n, (f (j + 1) - f j) = f n - f 0 := by
      induction n with
      | zero => simp
      | succ n ihn => rw [sum_range_succ, ihn]; abel
    have h₃ : ∑ j ∈ range d, c (d + 1) • (f (j + 1) - f j) =
        c (d + 1) • (f d - f 0) := by rw [← smul_sum, telescoping]
    rw [sum_range_succ, ih, sum_range_succ, h₂]
    rw [show (∑ j ∈ range d, suffix (d + 2) c (j + 1) • (f (j + 1) - f j)) =
        ∑ j ∈ range d, (suffix (d + 1) c (j + 1) + c (d + 1)) • (f (j + 1) - f j) by
      exact sum_congr rfl fun j hj => by rw [h₁ j hj]]
    simp only [total, add_smul]
    rw [sum_add_distrib, h₃, sum_range_succ (f := c) (n := d + 1), add_smul]
    simp only [smul_sub]
    abel

/-- The alternating anti-diagonal terms and the diagonal term realize any even-sum
increment vector. The displayed cost counts ordered terms before combining repeats. -/
theorem antiDiagonal_decomposition (d : ℕ) (hd : 2 ≤ d) (c : ℕ → ℤ)
    (hEven : Even (total d c)) :
    ∃ (m : ℕ) (k : ℤ) (w : ℕ → ℤ), AllowedType d m m ∧
      (∑ i ∈ range d, c i • increment i) =
        k • edgeMove m m + ∑ j ∈ range (d - 1),
          (w j • edgeMove (d - 2 - j) (j + 1) - w j • edgeMove (d - 2 - j) j) ∧
      |k| + 2 * ∑ j ∈ range (d - 1), |w j| ≤
        3 * ((∑ j ∈ range (d - 1), |suffix d c (j + 1)|) + (d : ℤ) * |total d c|) := by
  obtain ⟨m, hm⟩ := exists_allowed_diagonal hd
  obtain ⟨k, hk⟩ := hEven
  let w : ℕ → ℤ := fun j => suffix d c (j + 1) - if j < m then total d c else 0
  refine ⟨m, k, w, hm, ?_, ?_⟩
  · have ht : d - 1 + 1 = d := by omega
    have hdecomp := suffix_decomposition c increment (d - 1)
    rw [ht] at hdecomp
    rw [hdecomp]
    simp_rw [← smul_sub, adjacent_edgeMove, w, sub_smul, sum_sub_distrib]
    have hs : (∑ j ∈ range (d - 1), (if j < m then total d c else 0) •
        (increment (j + 1) - increment j)) = total d c • (increment m - increment 0) := by
      simp_rw [ite_smul, zero_smul]
      rw [← sum_filter]
      have hf : (range (d - 1)).filter (fun j => j < m) = range m := by
        obtain ⟨hm', _, _⟩ := hm
        ext j
        simp only [mem_filter, mem_range]
        omega
      rw [hf, ← smul_sum]
      congr 1
      have telescoping (l : ℕ) :
          (∑ j ∈ range l, (increment (j + 1) - increment j)) = increment l - increment 0 := by
        induction l with
        | zero => simp
        | succ l ih => rw [sum_range_succ, ih]; abel
      exact telescoping m
    rw [hs, hk]
    simp only [edgeMove, add_smul, smul_sub, smul_add]
    abel
  · have hbound : (∑ j ∈ range (d - 1), |w j|) ≤
        (∑ j ∈ range (d - 1), |suffix d c (j + 1)|) + (d : ℤ) * |total d c| := by
      calc
        _ ≤ ∑ j ∈ range (d - 1), (|suffix d c (j + 1)| + |total d c|) := by
          apply sum_le_sum
          intro j _
          by_cases hj : j < m
          · simpa only [w, ite_eq_left hj, sub_eq_add_neg, abs_neg] using
              (abs_add_le (suffix d c (j + 1)) (-total d c))
          · simp only [w, ite_eq_right hj, sub_zero, le_add_iff_nonneg_right, abs_nonneg]
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
          gcongr
          omega
    have hkabs : |k| ≤ |total d c| := by
      rw [hk, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      have := abs_nonneg k
      omega
    have hdabs : |total d c| ≤ (d : ℤ) * |total d c| := by
      simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ d by omega) (abs_nonneg (total d c))
    have hsnon : 0 ≤ ∑ j ∈ range (d - 1), |suffix d c (j + 1)| := sum_nonneg fun _ _ => abs_nonneg _
    omega

/-- Increment coordinates of a degree discrepancy. -/
def prefixCoord (z : ℕ → ℤ) (i : ℕ) : ℤ := -(∑ j ∈ range (i + 1), z j)

/-- The degree-coordinate vector obtained by extending the first `d+1` entries by zero. -/
def truncateVec (d : ℕ) (z : ℕ → ℤ) : ℕ → ℤ := fun i => if i ≤ d then z i else 0

private theorem prefix_identity (d : ℕ) (z : ℕ → ℤ) :
    (∑ i ∈ range d, prefixCoord z i • increment i) =
      (∑ i ∈ range (d + 1), z i • unitVec i) -
        (∑ i ∈ range (d + 1), z i) • unitVec d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ _ d, ih, sum_range_succ _ (d + 1), sum_range_succ _ (d + 1)]
    simp only [prefixCoord, increment, neg_smul, smul_sub, add_smul]
    abel

private theorem sum_weighted_unit (d : ℕ) (z : ℕ → ℤ) :
    (∑ i ∈ range (d + 1), z i • unitVec i) = truncateVec d z := by
  ext k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, zsmul_eq_mul, unitVec, truncateVec,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, Nat.lt_succ_iff]
  split <;> rfl

/-- Zero-sum discrepancies are reconstructed by their first prefix coordinates. -/
theorem prefix_reconstruct (d : ℕ) (z : ℕ → ℤ) (hz : ∑ i ∈ range (d + 1), z i = 0) :
    (∑ i ∈ range d, prefixCoord z i • increment i) = truncateVec d z := by
  rw [prefix_identity, hz, zero_smul, sub_zero, sum_weighted_unit]

private theorem total_prefix_aux (d : ℕ) (z : ℕ → ℤ) :
    total d (prefixCoord z) = (∑ i ∈ range (d + 1), (i : ℤ) * z i) -
      (d : ℤ) * ∑ i ∈ range (d + 1), z i := by
  induction d with
  | zero => simp [total]
  | succ d ih =>
    rw [show total (d + 1) (prefixCoord z) = total d (prefixCoord z) + prefixCoord z d from
      sum_range_succ _ d, ih, sum_range_succ _ (d + 1), sum_range_succ _ (d + 1)]
    push_cast
    unfold prefixCoord
    ring

/-- For a zero-sum discrepancy, the increment-coordinate sum equals the weighted degree sum. -/
theorem total_prefix (d : ℕ) (z : ℕ → ℤ) (hz : ∑ i ∈ range (d + 1), z i = 0) :
    total d (prefixCoord z) = ∑ i ∈ range (d + 1), (i : ℤ) * z i := by
  rw [total_prefix_aux, hz, mul_zero, sub_zero]

/-- The two anti-diagonals give a representation with a bound in the paper's refined norm.
The positive and negative contributions in the displayed paired sum are counted separately. -/
theorem antiDiagonal_discrepancy (d : ℕ) (hd : 2 ≤ d) (z : ℕ → ℤ)
    (hz : ∑ i ∈ range (d + 1), z i = 0)
    (hEven : Even (∑ i ∈ range (d + 1), (i : ℤ) * z i)) :
    ∃ (m : ℕ) (k : ℤ) (w : ℕ → ℤ), AllowedType d m m ∧
      truncateVec d z = k • edgeMove m m + ∑ j ∈ range (d - 1),
        (w j • edgeMove (d - 2 - j) (j + 1) - w j • edgeMove (d - 2 - j) j) ∧
      |k| + 2 * ∑ j ∈ range (d - 1), |w j| ≤
        3 * ((∑ j ∈ range (d - 1), |suffix d (prefixCoord z) (j + 1)|) +
          (d : ℤ) * |∑ i ∈ range (d + 1), (i : ℤ) * z i|) := by
  have ht := total_prefix d z hz
  have h := antiDiagonal_decomposition d hd (prefixCoord z) (ht ▸ hEven)
  rwa [prefix_reconstruct d z hz, ht] at h

end IrregularRegular

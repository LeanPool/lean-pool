/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeanPool.SolaUnique.Frozen.Definitions

/-!
# Euclidean lengths and coordinate dot products
-/

public section

namespace PLaplace

section

open Topology

/-- The coordinate dot product is jointly continuous. -/
theorem continuous_dot {n : ℕ} :
    Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) => dot q.1 q.2 := by
  unfold dot
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

/-- The Euclidean length is continuous on the coordinate carrier. -/
theorem continuous_len {n : ℕ} : Continuous fun z : Fin n → ℝ => len z := by
  unfold len dot
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))

/-- Euclidean length is the square root of the squared coordinate distance to zero. -/
theorem len_eq_sqrt {n : ℕ} (z : Fin n → ℝ) : len z = Real.sqrt (dot z z) := rfl

/-- The norm after transport to Euclidean space is coordinate length. -/
theorem norm_symm_eq_len {n : ℕ} (v : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ = len v := by
  rw [EuclideanSpace.norm_eq]
  simp [len, dot, Real.norm_eq_abs, sq]

/-- The zero vector has Euclidean length zero. -/
theorem len_zero {n : ℕ} : len (0 : Fin n → ℝ) = 0 := by
  simp [len, dot]

/-- Euclidean length is nonnegative. -/
theorem len_nonneg {n : ℕ} (z : Fin n → ℝ) : 0 ≤ len z := Real.sqrt_nonneg _

/-- The dot product of a vector with itself is nonnegative. -/
theorem dot_self_nonneg {n : ℕ} (z : Fin n → ℝ) : 0 ≤ dot z z :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)

/-- Euclidean length is bounded by the supremum norm with factor `√n`. -/
theorem len_le_sqrt_mul_norm {n : ℕ} (z : Fin n → ℝ) : len z ≤ Real.sqrt n * ‖z‖ := by
  have h : dot z z ≤ n * ‖z‖ ^ 2 := by
    unfold dot
    calc ∑ i, z i * z i ≤ ∑ _i : Fin n, ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i
          nlinarith [abs_nonneg (z i), abs_mul_abs_self (z i)]
      _ = n * ‖z‖ ^ 2 := by simp
  calc len z ≤ Real.sqrt (n * ‖z‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt n * ‖z‖ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg z)]

/-- Negation preserves Euclidean length. -/
theorem len_neg {n : ℕ} (a : Fin n → ℝ) : len (-a) = len a := by
  simp [len, dot]

/-- The absolute value of a coordinate is bounded by Euclidean length. -/
theorem abs_apply_le_len {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : |z i| ≤ len z := by
  unfold len
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => z j * z j) (fun j _ => mul_self_nonneg (z j))
    (Finset.mem_univ i)

/-- The norm of the dot product is bounded by `n` times the two supremum norms. -/
theorem norm_dot_le {n : ℕ} (a d : Fin n → ℝ) : ‖dot a d‖ ≤ (n : ℝ) * ‖a‖ * ‖d‖ := by
  rw [Real.norm_eq_abs]
  unfold dot
  calc |∑ i, a i * d i| ≤ ∑ i, |a i * d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖a‖ * ‖d‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm d i) (abs_nonneg _)
          (norm_nonneg _)
    _ = (n : ℝ) * ‖a‖ * ‖d‖ := by simp [mul_assoc]

/-- The dot product distributes over a linear combination in its second slot. -/
theorem dot_add_smul {n : ℕ} (a c d : Fin n → ℝ) (s t : ℝ) :
    dot a (s • c + t • d) = s * dot a c + t * dot a d := by
  simp [dot, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

/-- The dot product expands over a sum of two scaled vectors. -/
theorem dot_expand {n : ℕ} (a u w : Fin n → ℝ) (c e f h : ℝ) :
    dot a (c • (e • u) + f • (h • w)) = c * e * dot a u + f * h * dot a w := by
  unfold dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Negating the left vector negates the dot product. -/
theorem dot_neg_left {n : ℕ} (a d : Fin n → ℝ) : dot (-a) d = -dot a d := by
  simp [dot, Finset.sum_neg_distrib]

/-- The dot product distributes over subtraction in its left argument. -/
theorem dot_sub_left {n : ℕ} (a b d : Fin n → ℝ) : dot (a - b) d = dot a d - dot b d := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

/-- Subtracting two dot products with the same left vector gives the dot product of the difference.
-/
theorem dot_sub_right {n : ℕ} (a c d : Fin n → ℝ) : dot a c - dot a d = dot a (c - d) := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

/-- The dot product with zero in the right slot is zero. -/
theorem dot_zero {n : ℕ} (a : Fin n → ℝ) : dot a 0 = 0 := by
  simp [dot]

/-- The dot product pulls a scalar out of its right slot. -/
theorem dot_smul {n : ℕ} (a d : Fin n → ℝ) (s : ℝ) : dot a (s • d) = s * dot a d := by
  simp [dot, Finset.mul_sum, mul_left_comm]

/-- The dot product with a fixed left vector is continuous in the right vector. -/
theorem continuous_dot_const_left {n : ℕ} (a : Fin n → ℝ) : Continuous fun c : Fin n → ℝ => dot
    a c :=
  continuous_dot.comp (continuous_const.prodMk continuous_id)

/-- The Euclidean distance to a fixed point is continuous. -/
theorem continuous_len_sub {n : ℕ} (x : Fin n → ℝ) :
    Continuous fun y : Fin n → ℝ => len (y - x) :=
  continuous_len.comp (continuous_id.sub continuous_const)

/-- The length of a transported Euclidean vector is its Euclidean norm. -/
theorem len_equiv {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) :
    len ((EuclideanSpace.equiv (Fin n) ℝ) e) = ‖e‖ := by
  rw [← norm_symm_eq_len, ContinuousLinearEquiv.symm_apply_apply]

/-- Euclidean length satisfies the triangle inequality. -/
theorem len_add_le {n : ℕ} (a d : Fin n → ℝ) : len (a + d) ≤ len a + len d := by
  rw [← norm_symm_eq_len, ← norm_symm_eq_len, ← norm_symm_eq_len, map_add]
  exact norm_add_le _ _

/-- Scaling a vector scales its length by the absolute value of the scalar. -/
theorem len_smul {n : ℕ} (t : ℝ) (a : Fin n → ℝ) : len (t • a) = |t| * len a := by
  rw [← norm_symm_eq_len, ← norm_symm_eq_len, map_smul, norm_smul, Real.norm_eq_abs]

/-- The Euclidean norm of `WithLp.toLp` is the coordinate length. -/
theorem norm_toLp_eq_len {n : ℕ} (z : Fin n → ℝ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ = len z :=
  norm_symm_eq_len z

/-- The supremum norm is at most the Euclidean length. -/
theorem norm_le_len {n : ℕ} (z : Fin n → ℝ) : ‖z‖ ≤ len z := by
  refine (pi_norm_le_iff_of_nonneg (len_nonneg z)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [pow_two]
  exact Finset.single_le_sum (f := fun j => z j * z j) (fun j _ => mul_self_nonneg (z j))
    (Finset.mem_univ i)

/-- The absolute dot product is bounded by the product of Euclidean lengths. -/
theorem abs_dot_le {n : ℕ} (a d : Fin n → ℝ) : |dot a d| ≤ len a * len d := by
  unfold len
  rw [← Real.sqrt_mul (dot_self_nonneg a)]
  refine Real.abs_le_sqrt ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a d
  simpa [dot, pow_two] using h

/-- The absolute dot product is bounded by `n` times the first length and second supremum norm. -/
theorem abs_dot_le_mul_norm {n : ℕ} (a c : Fin n → ℝ) : |dot a c| ≤ n * (len a * ‖c‖) := by
  unfold dot
  calc |∑ i, a i * c i| ≤ ∑ i, |a i * c i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, len a * ‖c‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have hc : |c i| ≤ ‖c‖ := by
          have := norm_le_pi_norm c i
          rwa [Real.norm_eq_abs] at this
        exact mul_le_mul (abs_apply_le_len a i) hc (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = n * (len a * ‖c‖) := by simp

/-- Scaling by a nonnegative scalar scales Euclidean length by that scalar. -/
theorem len_smul_of_nonneg {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (z : Fin n → ℝ) : len (a • z) = a * len
    z := by
  simpa only [abs_of_nonneg ha] using len_smul a z

/-- Coordinate length is the norm under the Euclidean `WithLp` structure. -/
theorem len_eq_euclideanNorm {n : ℕ} (z : Fin n → ℝ) :
    len z = ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ :=
  (norm_toLp_eq_len z).symm

/-- The dot product is bounded above by the product of Euclidean lengths. -/
theorem dot_le {n : ℕ} (a c : Fin n → ℝ) : dot a c ≤ len a * len c :=
  (le_abs_self _).trans (abs_dot_le a c)

/-- Euclidean length is at most the dimension times the supremum norm. -/
theorem len_le {n : ℕ} (z : Fin n → ℝ) : len z ≤ n * ‖z‖ := by
  have h1 := abs_dot_le_mul_norm z z
  have h2 : dot z z = len z * len z := by
    unfold len
    rw [Real.mul_self_sqrt (dot_self_nonneg z)]
  rw [h2, abs_of_nonneg (mul_self_nonneg _)] at h1
  rcases (len_nonneg z).eq_or_lt with h | h
  · rw [← h]
    positivity
  · nlinarith

/-- The length of a difference is at most the sum of the two lengths. -/
theorem len_sub_le {n : ℕ} (a b c : Fin n → ℝ) : len (a - c) ≤ len (a - b) + len (b - c) := by
  rw [len_eq_euclideanNorm, len_eq_euclideanNorm, len_eq_euclideanNorm, WithLp.toLp_sub,
      WithLp.toLp_sub,
    WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end

section

section

open Filter Topology
open scoped ContDiff
variable {n : ℕ}

/-- The Euclidean norm of a vector is the frozen length of its coordinates. -/
theorem norm_ofLp_eq_len (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖ξ‖ = len (WithLp.ofLp ξ) :=
  norm_toLp_eq_len (WithLp.ofLp ξ)

/-- The real norm of the frozen length is the length. -/
theorem norm_len (ξ : Fin n → ℝ) : ‖len ξ‖ = len ξ :=
  Real.norm_of_nonneg (len_nonneg ξ)

end

section

open scoped ContDiff NNReal
open Set Filter Topology Metric
open scoped ENNReal

/-- The Euclidean length of a vector with all coordinates at most `M` is at most `n M`. -/
theorem sqrt_sum_mul_self_le_dim_mul {n : ℕ} (v : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, |v
    i| ≤ M) :
    Real.sqrt (∑ i, v i * v i) ≤ n * M := by
  have h1 : ∑ i, v i * v i ≤ ∑ _i : Fin n, M * M :=
    Finset.sum_le_sum fun i _ => by
      rw [← abs_mul_abs_self]
      exact mul_le_mul (h i) (h i) (abs_nonneg _) hM
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith
  have h2 : (n : ℝ) * (M * M) ≤ (n * M) ^ 2 :=
    calc (n : ℝ) * (M * M) ≤ (n : ℝ) ^ 2 * (M * M) :=
          mul_le_mul_of_nonneg_right hn (mul_self_nonneg M)
      _ = (n * M) ^ 2 := by ring
  calc Real.sqrt (∑ i, v i * v i) ≤ Real.sqrt ((n * M) ^ 2) := Real.sqrt_le_sqrt (h1.trans h2)
    _ = n * M := Real.sqrt_sq (by positivity)

end

section

open Filter Topology
open Set Metric
open scoped ENNReal NNReal

/-- Euclidean distance is symmetric. -/
theorem len_sub_comm {n : ℕ} (a b : Fin n → ℝ) : len (a - b) = len (b - a) := by
  rw [PLaplace.len_eq_euclideanNorm, PLaplace.len_eq_euclideanNorm, WithLp.toLp_sub,
      WithLp.toLp_sub, norm_sub_rev]

end

end

section

section

open Filter Topology
open scoped ContDiff
variable {n : ℕ}

/-- The dot product is additive in its second slot. -/
theorem dot_add_right (ξ η η' : Fin n → ℝ) : dot ξ (η + η') = dot ξ η + dot ξ η' := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

end

section

open Filter Topology
open scoped ContDiff

/-- `dot` against a coordinate vector picks out one coordinate. -/
theorem dot_single_right {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    dot v (Pi.single i t) = v i * t := by
  unfold dot
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

end

section

open Filter Topology

/-- Expansion of `(u - v) · (w - z)`. -/
theorem dot_sub_sub {n : ℕ} (u v w z : Fin n → ℝ) :
    dot (u - v) (w - z) = dot u w - dot u z - dot v w + dot v z := by
  simp only [dot, Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end

section

open Filter Topology
open scoped ContDiff

/-- The dot product is bounded by `n` times the product of the sup norms. -/
theorem abs_dot_le_dim_mul_norm {n : ℕ} (a b : Fin n → ℝ) : |dot a b| ≤ n * (‖a‖ * ‖b‖) := by
  unfold dot
  calc |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (by simpa using norm_le_pi_norm a i) (by simpa using norm_le_pi_norm b i)
          (abs_nonneg _) (norm_nonneg _)
    _ = n * (‖a‖ * ‖b‖) := by simp

end

end

end PLaplace

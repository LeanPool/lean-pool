/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Basic

/-!
# Powers of nonnegative quantities

* **Monotonicity** (`SoS.Derives.pow_le_pow_left`): `{a ≥ 0, b - a ≥ 0} ⊢ a^t ≤ b^t`, for
  `a = X 0` and `b = X 1`, in degree `t`, with at most two hypotheses in each term of the proof, one
  for odd
  `t`, and size `3^t - 1`. Expand `b^t = (a + (b - a))^t`:
  `b^t - a^t = ∑_{k < t} C(t, k) a^k (b - a)^{t-k}`, and each `a^k (b - a)^{t-k}` is a square times
  at most `a (b - a)`. Both counts are optimal: for even `t ≥ 2`, `b^t - a^t` is a form of even
  degree that is negative somewhere.
* **Monotonicity of odd powers** (`SoS.Derives.pow_le_pow_left_odd`): `{b - a ≥ 0} ⊢ a^t ≤ b^t`
  for odd `t = 2m + 1`, in degree `t`, with at most one hypothesis in each term of the proof, and
  size `2t`:
  `2 (b^t - a^t) = (b - a) (a^{2m} + b^{2m} + ∑_{j < m} (bʲ a^{m-1-j} (a + b))²)`.
* **Superadditivity** (`SoS.Derives.sum_pow_le_pow_sum`): `{xᵢ ≥ 0} ⊢ ∑ᵢ xᵢ^p ≤ (∑ᵢ xᵢ)^p`, for
  `n = |s|` variables `xᵢ = X i`, `i ∈ s`, and `p ≥ 1`, in degree `p`, with at most one hypothesis
  in each term of the proof for odd `p` and two for even `p`, and size `n^p - n`. Adding the
  variables one
  at a time, with `S` the sum of the previous ones, the difference telescopes into binomial steps
  `(S + x)^p - S^p - x^p = ∑_{0 < a < p} C(p, a) S^a x^{p-a}`, and each `S^a x^{p-a}` is a square
  times `S^{a % 2} x^{(p-a) % 2}`, with `S = ∑ᵢ xᵢ` expanded outside the square. For `n ≥ 2` both
  counts are optimal: a nonzero form of odd degree needs one hypothesis, and a form of even degree
  that is negative somewhere (here at `x₁ = 1`, `x₂ = -1`) needs two, since with at most one
  hypothesis in each term of the proof its terms of top degree are a sum of squares.

The version of monotonicity for `|a| ≤ b`, `{b - a ≥ 0, b + a ≥ 0} ⊢ a^{2t} ≤ b^{2t}`, is a
substitution (`SoS.Derives.apply`): `a ↦ a²`, `b ↦ b²`, with `b² - a² = (b - a)(b + a)`. Weights
`wᵢ ≥ 0` in superadditivity, `∑ᵢ wᵢ^p xᵢ^p ≤ (∑ᵢ wᵢ xᵢ)^p`, are the substitution `xᵢ ↦ wᵢ xᵢ`.

## References

* [R. O'Donnell and Y. Zhou, *Approximability and proof complexity*][OZ13]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Derives

/-- `(b - a) (a^{2m} + b^{2m} + ∑_{j < m} (bʲ a^{m-1-j} (a + b))²) = 2 (b^{2m+1} - a^{2m+1})`. -/
private theorem pow_sub_pow_odd_eq {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    (b - a) * (a ^ (2 * m) + b ^ (2 * m) +
      ∑ j ∈ range m, (b ^ j * a ^ (m - 1 - j) * (a + b)) ^ 2) =
      2 * (b ^ (2 * m + 1) - a ^ (2 * m + 1)) := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, pow_zero, pow_one, range_zero, sum_empty, add_zero]
    ring
  | succ m ih =>
    have h : ∑ j ∈ range m, (b ^ j * a ^ (m + 1 - 1 - j) * (a + b)) ^ 2 =
        a ^ 2 * ∑ j ∈ range m, (b ^ j * a ^ (m - 1 - j) * (a + b)) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_range] at hj
      rw [show m + 1 - 1 - j = m - 1 - j + 1 by omega, pow_succ]
      ring
    rw [sum_range_succ, h, show m + 1 - 1 - m = 0 by omega, pow_zero, mul_one]
    linear_combination a ^ 2 * ih

/-- **Monotonicity of odd powers** `a^t ≤ b^t` for `a ≤ b` and odd `t`, with `a = X 0` and
`b = X 1`: from the hypothesis `b - a ≥ 0` alone, in degree `t`, with at most one hypothesis in
each term of the proof, and size `2t`.

No SoS source found; for odd `t` without `a ≥ 0`, from `2 (b^t - a^t) = (b - a) σ` with `σ` a sum of
squares. -/
theorem pow_le_pow_left_odd {t : ℕ} (ht : Odd t) :
    Derives (System.ineqs {X 1 - X 0} : System (Fin 2)) t 1 (2 * t) (X 1 ^ t - X 0 ^ t) := by
  obtain ⟨m, rfl⟩ := ht
  have hdd : (X 1 - X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have hdn : coeffNorm1 (X 1 - X 0 : MvPolynomial (Fin 2) ℝ) ≤ 2 :=
    (coeffNorm1_sub_le _ _).trans (by rw [coeffNorm1_X, coeffNorm1_X]; norm_num)
  have hc : Derives (System.ineqs {X 1 - X 0} : System (Fin 2)) 1 1 2 (X 1 - X 0) :=
    (of_mem (by simp) hdd).mono_size hdn
  -- A square `u²`, `deg u ≤ m` and `‖u‖₁ ≤ γ`, times the hypothesis.
  have hsq : ∀ (u : MvPolynomial (Fin 2) ℝ) (γ : ℝ), u.totalDegree ≤ m → coeffNorm1 u ≤ γ →
      Derives (System.ineqs {X 1 - X 0} : System (Fin 2)) (2 * m + 1) 1 (γ ^ 2 * 2)
        (u ^ 2 * (X 1 - X 0)) := fun u γ hud hun ↦ by
    refine (hc.mul_left (IsSumSq.sq u)).mono ?_ ?_
    · have := totalDegree_pow u 2
      omega
    · exact mul_le_mul_of_nonneg_right ((coeffNorm1_pow_le _ _).trans
        (pow_le_pow_left₀ (coeffNorm1_nonneg _) hun 2)) (by norm_num)
  have h₁ := hsq (X 0 ^ m) 1 (totalDegree_X_pow _ _).le (coeffNorm1_X_pow 0 m).le
  have h₂ := hsq (X 1 ^ m) 1 (totalDegree_X_pow _ _).le (coeffNorm1_X_pow 1 m).le
  have h₃ : ∀ j ∈ range m,
      Derives (System.ineqs {X 1 - X 0} : System (Fin 2)) (2 * m + 1) 1 (2 ^ 2 * 2)
      ((X 1 ^ j * X 0 ^ (m - 1 - j) * (X 0 + X 1)) ^ 2 * (X 1 - X 0)) := fun j hj ↦ by
    rw [mem_range] at hj
    refine hsq _ 2 ?_ ?_
    · refine (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_X_pow 1 j).le
        (totalDegree_X_pow 0 (m - 1 - j)).le) (totalDegree_add_le_of_le (totalDegree_X 0).le
        (totalDegree_X 1).le)).trans ?_
      omega
    · refine (coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le (coeffNorm1_X_pow 1 j).le
        (coeffNorm1_X_pow 0 (m - 1 - j)).le) (coeffNorm1_add_le_of_le (coeffNorm1_X 0).le
        (coeffNorm1_X 1).le)).trans_eq ?_
      norm_num
  refine ((((h₁.add h₂).add (sum (range m) h₃)).C_mul (c := 1 / 2) (by norm_num)).mono_size
    (le_of_eq ?_)).congr ?_
  · rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  · have e := pow_sub_pow_odd_eq (X 0 : MvPolynomial (Fin 2) ℝ) (X 1) m
    have h2 : C (1 / 2 : ℝ) * (2 : MvPolynomial (Fin 2) ℝ) = 1 := by
      rw [← map_ofNat C 2, ← C_mul]
      norm_num
    rw [← sum_mul]
    linear_combination C (1 / 2 : ℝ) * e + (X 1 ^ (2 * m + 1) - X 0 ^ (2 * m + 1)) * h2

/-- Monotonicity of powers with at most `min t 2` hypotheses in each term of the proof, by the
binomial
expansion. -/
private theorem pow_le_pow_left_aux (t : ℕ) :
    Derives (System.ineqs {X 0, X 1 - X 0} : System (Fin 2)) t (min t 2) (3 ^ t - 1)
      (X 1 ^ t - X 0 ^ t) := by
  set A : System (Fin 2) := System.ineqs {X 0, X 1 - X 0}
  set d : MvPolynomial (Fin 2) ℝ := X 1 - X 0
  have ha : Derives A 1 1 1 (X 0) :=
    (of_mem (by simp [A]) (totalDegree_X _).le).mono_size (coeffNorm1_X _).le
  have hdd : d.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
  have hdn : coeffNorm1 d ≤ 2 :=
    (coeffNorm1_sub_le _ _).trans (by rw [coeffNorm1_X, coeffNorm1_X]; norm_num)
  have hc : Derives A 1 1 2 d := (of_mem (by simp [A, d]) hdd).mono_size hdn
  -- Each `a^k d^{t-k}` is a square times at most `a d` (`Derives.pow`).
  have hterm : ∀ k ∈ range t, Derives A t (min t 2) ((t.choose k : ℝ) * (1 ^ k * 2 ^ (t - k)))
      (C (t.choose k : ℝ) * (X 0 ^ k * d ^ (t - k))) := fun k hk ↦ by
    rw [mem_range] at hk
    exact ((((ha.pow k).mul (hc.pow (t - k))).mono_degree (by omega)).mono_width
      (by omega)).C_mul (Nat.cast_nonneg _)
  refine ((sum _ hterm).mono_size (le_of_eq ?_)).congr ?_
  · rw [show (3 : ℝ) = 1 + 2 by norm_num, add_pow, sum_range_succ]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, one_pow, Nat.cast_one, mul_one, one_mul,
      add_sub_cancel_right]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  · have h := add_pow (X 0 : MvPolynomial (Fin 2) ℝ) d t
    rw [sum_range_succ, Nat.choose_self, Nat.sub_self] at h
    simp only [d, add_sub_cancel] at h
    rw [h, Nat.cast_one, pow_zero, mul_one, mul_one, add_sub_cancel_right]
    exact sum_congr rfl fun k _ ↦ by rw [map_natCast]; ring

/-- **Monotonicity of powers** `a^t ≤ b^t` for `0 ≤ a ≤ b`, with `a = X 0` and `b = X 1`: from the
hypotheses `a ≥ 0` and `b - a ≥ 0`, in degree `t`, with at most `min t (2 - t % 2)` hypotheses in
each term of the proof (two for even `t ≥ 2`, one for odd `t`), and size `3^t - 1`.

Extends [OZ13, Fact 3.12] (exponent `2`): every exponent. -/
theorem pow_le_pow_left (t : ℕ) :
    Derives (System.ineqs {X 0, X 1 - X 0} : System (Fin 2)) t (min t (2 - t % 2)) (3 ^ t - 1)
      (X 1 ^ t - X 0 ^ t) := by
  rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ht
  · exact (pow_le_pow_left_aux _).mono_width (by omega)
  · have hZ : (2 * t : ℝ) ≤ 3 ^ t - 1 := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 2 by norm_num) t
      norm_num at this
      linarith
    refine ((of_subset ?_ (pow_le_pow_left_odd ht)).mono_size hZ).mono_width ?_
    · simp [System.subset_def]
    · obtain ⟨m, rfl⟩ := ht
      omega

/-- `(u + v)^{m+1} - u^{m+1} - v^{m+1} = ∑_{j < m} C(m+1, j+1) u^{j+1} v^{m-j}`. -/
private theorem add_pow_sub_pow_sub_pow_eq {R : Type*} [CommRing R] (u v : R) (m : ℕ) :
    (u + v) ^ (m + 1) - u ^ (m + 1) - v ^ (m + 1) =
      ∑ j ∈ range m, ((m + 1).choose (j + 1) : R) * (u ^ (j + 1) * v ^ (m - j)) := by
  rw [add_pow, sum_range_succ, sum_range_succ']
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, one_mul,
    Nat.choose_zero_right, Nat.sub_zero]
  have e : ∀ j ∈ range m, u ^ (j + 1) * v ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : R) =
      ((m + 1).choose (j + 1) : R) * (u ^ (j + 1) * v ^ (m - j)) := fun j _ ↦ by
    rw [Nat.add_sub_add_right]
    ring
  rw [sum_congr rfl e]
  ring

variable {σ : Type*}

/-- **The binomial step** of superadditivity: if `A` proves `u ≥ 0` and `v ≥ 0` linearly, in
degree `1` with sizes `Zᵤ` and `Zᵥ`, it proves `(u + v)^{m+1} - u^{m+1} - v^{m+1} ≥ 0`, in degree
`m + 1`, with at most `2 - (m + 1) % 2` hypotheses in each term of the proof, and size
`(Zᵤ + Zᵥ)^{m+1} - Zᵤ^{m+1} - Zᵥ^{m+1}`: each `u^a v^b`, `a + b = m + 1`, is a square times
`u^{a % 2} v^{b % 2}` (`Derives.pow`). -/
private theorem add_pow_sub_pow_sub_pow {A : System σ} {u v : MvPolynomial σ ℝ} {Zu Zv : ℝ}
    (hu : Derives A 1 1 Zu u) (hv : Derives A 1 1 Zv v) (m : ℕ) :
    Derives A (m + 1) (2 - (m + 1) % 2) ((Zu + Zv) ^ (m + 1) - Zu ^ (m + 1) - Zv ^ (m + 1))
      ((u + v) ^ (m + 1) - u ^ (m + 1) - v ^ (m + 1)) := by
  have hterm : ∀ j ∈ range m, Derives A (m + 1) (2 - (m + 1) % 2)
      (((m + 1).choose (j + 1) : ℝ) * (Zu ^ (j + 1) * Zv ^ (m - j)))
      (C (((m + 1).choose (j + 1) : ℕ) : ℝ) * (u ^ (j + 1) * v ^ (m - j))) := fun j hj ↦ by
    rw [mem_range] at hj
    exact ((((hu.pow (j + 1)).mul (hv.pow (m - j))).mono_degree (by omega)).mono_width
      (by omega)).C_mul (Nat.cast_nonneg _)
  refine ((sum _ hterm).mono_size (le_of_eq ?_)).congr ?_
  · rw [add_pow_sub_pow_sub_pow_eq]
  · rw [add_pow_sub_pow_sub_pow_eq]
    exact sum_congr rfl fun j _ ↦ by rw [map_natCast]

variable {ι : Type*}

/-- Superadditivity in any system that contains the hypotheses `xᵢ ≥ 0`, `i ∈ s`, by induction on
the variables: adding `xₐ` to `S = ∑_{i ∈ s} xᵢ` adds the binomial step
`(S + xₐ)^{m+1} - S^{m+1} - xₐ^{m+1}`. -/
private theorem sum_pow_le_pow_sum_aux {A : System ι} (s : Finset ι) (hA : ∀ i ∈ s, X i ∈ A.ineq)
    (m : ℕ) :
    Derives A (m + 1) (2 - (m + 1) % 2) ((s.card : ℝ) ^ (m + 1) - s.card)
      ((∑ i ∈ s, X i) ^ (m + 1) - ∑ i ∈ s, X i ^ (m + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (zero A _ _ (by simp)).congr (by simp)
  | insert a s ha ih =>
    have hX : ∀ i, X i ∈ A.ineq → Derives A 1 1 1 (X i) := fun i hi ↦
      (of_mem (k := 1) (q := 1) hi (totalDegree_X i).le).mono_size (coeffNorm1_X i).le
    have hS : Derives A 1 1 (s.card : ℝ) (∑ i ∈ s, X i) :=
      (sum s fun i hi ↦ hX i (hA i (mem_insert_of_mem hi))).mono_size (le_of_eq (by simp))
    have ht := add_pow_sub_pow_sub_pow hS (hX a (hA a (mem_insert_self a s))) m
    refine (((ih fun i hi ↦ hA i (mem_insert_of_mem hi)).add ht).mono_size
      (le_of_eq ?_)).congr ?_
    · rw [card_insert_of_notMem ha]
      push_cast
      ring
    · rw [sum_insert ha, sum_insert ha]
      ring

/-- **Superadditivity of powers** `∑ᵢ xᵢ^p ≤ (∑ᵢ xᵢ)^p`, for `n = |s|` variables `xᵢ = X i`,
`i ∈ s`, and `p ≥ 1`: from the hypotheses `xᵢ ≥ 0`, in degree `p`, with at most `2 - p % 2`
hypotheses in each term of the proof (one for odd `p`, two for even `p`), and size `n^p - n`.

No SoS source found; classical, by the multinomial expansion. -/
theorem sum_pow_le_pow_sum (s : Finset ι) {p : ℕ} (hp : 1 ≤ p) :
    Derives (System.ineqs (X '' (s : Set _)) : System ι) p (2 - p % 2)
      ((s.card : ℝ) ^ p - s.card) ((∑ i ∈ s, X i) ^ p - ∑ i ∈ s, X i ^ p) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  exact sum_pow_le_pow_sum_aux s (fun _ hi ↦ Set.mem_image_of_mem X hi) m

end Derives

end SoS

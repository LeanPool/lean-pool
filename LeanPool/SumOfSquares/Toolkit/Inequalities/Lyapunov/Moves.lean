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
# The moves of the balancing proof of Lyapunov's inequality

For variables `xᵢ = X i`, `i ∈ s`, weights `wᵢ ≥ 0`, `W = ∑ᵢ wᵢ`, and the weighted power sums
`P_j = ∑ᵢ wᵢ xᵢ^j` (`SoS.Lyapunov.powerSum`), the following hold from `{xᵢ ≥ 0}`
(`SoS.Lyapunov.sys`), in the degree of their index sums:

* `SoS.Lyapunov.derives_gap`: the gap `K_{u,v} = P_u P_v - P_{u+1} P_{v-1} ≥ 0`, `u < v`, with
  `u mod 2 + v mod 2` hypotheses in each term of the proof and size `2 (v - u - 1) W²`;
* `SoS.Lyapunov.derives_forward`, `SoS.Lyapunov.derives_backward`: `P_j P_i² ≥ P_{j+2} P_{i-1}²`
  for `i ≥ j + 2` and `P_j P_i² ≥ P_{j-2} P_{i+1}²` for `i ≤ j - 2`, with `2 - j mod 2`
  hypotheses in each term of the proof and size `4 (|i - j| - 1) W³`;
* `SoS.Lyapunov.derives_pair`: `P_u² P_v² ≥ P_{u+1}² P_{v-1}²` for `v ≥ u + 2`, with two
  hypotheses in each term of the proof and size `4 (v - u) W⁴`;
* `SoS.Lyapunov.derives_finish`: `P_{j-1}² P_{j+1}² ≥ P_j⁴`, with `2 ((j + 1) mod 2)` hypotheses
  in each term of the proof and size `8 W⁴`;
* `SoS.Lyapunov.derives_endpoints`: `P_r P_{r+2k} ≥ P_{r+k}²`, with two hypotheses in each
  term of the proof and size `2 k² W²`.

**Proof.** By Chebyshev's identity (`Finset.two_mul_chebyshev`),
`K_{u,v} = ½ ∑_{a,b} wₐ w_b (xₐ x_b)^u (xₐ - x_b)(xₐ^{v-u-1} - x_b^{v-u-1})`, a sum of terms
`(xₐ - x_b)² xₐ^e x_b^f`; for even `u` and `v` it is a sum of squares, as
`(x - y)(x^{2k+1} - y^{2k+1})` is one (`SoS.isSumSq_sub_mul_pow_sub_pow`). The moves are

* `P_j P_i² - P_{j+2} P_{i-1}² = ∑ₗ wₗ xₗ^j (P_i - P_{i-1} xₗ)² + 2 P_{i-1} K_{j+1,i}`,
* `P_j P_i² - P_{j-2} P_{i+1}² = ∑ₗ wₗ xₗ^{j-2} (P_{i+1} - P_i xₗ)² + 2 P_{i+1} K_{i,j-1}`,
* `P_u² P_v² - P_{u+1}² P_{v-1}² = K² + 2 P_{u+1} P_{v-1} K` with `K = K_{u,v}`, and with
  `P_j²` in place of `P_{u+1} P_{v-1}` for `(u, v) = (j - 1, j + 1)`,

and `P_r P_{r+2k} - P_{r+k}² = ∑_{i<k} K_{r+i,r+2k-i}`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Lyapunov

variable {ι : Type*}

/-- The system `{xᵢ ≥ 0}_{i ∈ s}`. -/
noncomputable abbrev sys (s : Finset ι) : System ι := System.ineqs (X '' (s : Set ι))

/-- The weighted power sum `P_j = ∑ᵢ wᵢ xᵢ^j`. -/
noncomputable def powerSum (s : Finset ι) (w : ι → ℝ) (j : ℕ) : MvPolynomial ι ℝ :=
  ∑ i ∈ s, C (w i) * X i ^ j

/-- The product `∏_{i ∈ L} P_i²`. -/
noncomputable def sqProd (s : Finset ι) (w : ι → ℝ) (L : Multiset ℕ) :
    MvPolynomial ι ℝ :=
  (L.map fun i ↦ powerSum s w i ^ 2).prod

theorem sqProd_cons (s : Finset ι) (w : ι → ℝ) (i : ℕ) (L : Multiset ℕ) :
    sqProd s w (i ::ₘ L) = powerSum s w i ^ 2 * sqProd s w L := by
  simp [sqProd]

theorem sqProd_replicate (s : Finset ι) (w : ι → ℝ) (m i : ℕ) :
    sqProd s w (Multiset.replicate m i) = powerSum s w i ^ (2 * m) := by
  simp [sqProd, Multiset.map_replicate, Multiset.prod_replicate, pow_mul]

theorem sqProd_add (s : Finset ι) (w : ι → ℝ) (L L' : Multiset ℕ) :
    sqProd s w (L + L') = sqProd s w L * sqProd s w L' := by
  simp [sqProd]

/-- `P_j ≥ 0`, in degree `j`, with at most one hypothesis in each term of the proof, none for even
`j`, and
size `W`. -/
theorem derives_powerSum (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (j : ℕ) :
    Derives (sys s) j (j % 2) (∑ i ∈ s, w i) (powerSum s w j) := by
  refine (Derives.sum s fun i hi ↦ ?_).mono_size (le_of_eq (sum_congr rfl fun i _ ↦ mul_one _))
  have h := ((Derives.of_mem (A := sys s) (k := 1) (q := 1)
    (Set.mem_image_of_mem X hi) (totalDegree_X i).le).pow j).C_mul (hw i hi)
  rw [coeffNorm1_X, one_pow, mul_one] at h
  exact (h.mono_width (by omega)).mono_size (by rw [mul_one])

/-- `∏_{i ∈ L} P_i² ≥ 0`, in degree `2 ∑_{i ∈ L} i`, with no hypotheses, and size `W^{2|L|}`. -/
theorem derives_sqProd (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (L : Multiset ℕ) :
    Derives (sys s) (2 * L.sum) 0 ((∑ i ∈ s, w i) ^ (2 * L.card)) (sqProd s w L) := by
  induction L using Multiset.induction_on with
  | empty => simpa [sqProd] using Derives.one (sys s)
  | cons i L ih =>
    rw [sqProd_cons, Multiset.sum_cons, Multiset.card_cons]
    have h := ((derives_powerSum s hw i).pow 2).mul ih
    refine ((h.mono_degree (le_of_eq (by ring))).mono_width (by simp)).mono_size
      (le_of_eq (by ring))

/-- The bound `‖P_u P_v - P_x P_y‖₁ ≤ 2 W²`, and the degree `max (u + v) (x + y)`. -/
theorem gap_bounds (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (u v x y : ℕ) :
    (powerSum s w u * powerSum s w v - powerSum s w x * powerSum s w y).totalDegree ≤
        max (u + v) (x + y) ∧
      coeffNorm1 (powerSum s w u * powerSum s w v - powerSum s w x * powerSum s w y) ≤
        2 * (∑ i ∈ s, w i) ^ 2 := by
  have h₁ := (derives_powerSum s hw u).mul (derives_powerSum s hw v)
  have h₂ := (derives_powerSum s hw x).mul (derives_powerSum s hw y)
  refine ⟨totalDegree_sub_le_of_le h₁.totalDegree_le h₂.totalDegree_le, ?_⟩
  have := coeffNorm1_sub_le_of_le h₁.coeffNorm1_le h₂.coeffNorm1_le
  linarith

/-- `(xₐ - x_b)² xₐ^e x_b^f ≥ 0`, in degree `e + f + 2`, with `e mod 2 + f mod 2` hypotheses in
each term of the proof, and size `4`. -/
theorem derives_sq_sub_mul {s : Finset ι} {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (e f : ℕ) :
    Derives (sys s) (e + f + 2) (e % 2 + f % 2) 4
      ((X a - X b) ^ 2 * (X a ^ e * X b ^ f)) := by
  have hX : ∀ c ∈ s, Derives (sys s) 1 1 1 (X c) := fun c hc ↦
    (Derives.of_mem (Set.mem_image_of_mem X hc) (totalDegree_X c).le).mono_size
      (coeffNorm1_X c).le
  have h := (((hX a ha).pow e).mul ((hX b hb).pow f)).mul_left (IsSumSq.sq (X a - X b))
  refine (h.mono (k' := e + f + 2) (Z' := 4) ?_ ?_).mono_width (by omega)
  · have := totalDegree_pow_le_of_le 2
      (totalDegree_sub_le_of_le (totalDegree_X (R := ℝ) a).le (totalDegree_X (R := ℝ) b).le)
    omega
  · rw [one_pow, one_pow, mul_one, mul_one]
    exact (coeffNorm1_pow_le_of_le (coeffNorm1_sub_le_of_le (coeffNorm1_X a).le
      (coeffNorm1_X b).le) 2).trans (by norm_num)

/-- **Chebyshev's identity** for the gap: `P_u P_{u+c+2} - P_{u+1} P_{u+1+c} =
½ ∑_{a,b} wₐ xₐ^u w_b x_b^u (xₐ - x_b)(xₐ^{c+1} - x_b^{c+1})`. -/
theorem gap_eq (s : Finset ι) (w : ι → ℝ) (u c : ℕ) :
    powerSum s w u * powerSum s w (u + c + 2) - powerSum s w (u + 1) * powerSum s w (u + 1 + c) =
      C (1 / 2) * ∑ a ∈ s, ∑ b ∈ s, C (w a) * X a ^ u * (C (w b) * X b ^ u) *
        ((X a - X b) * (X a ^ (c + 1) - X b ^ (c + 1))) := by
  have hch := two_mul_chebyshev s (fun a ↦ C (w a) * X a ^ u) X (fun a ↦ X a ^ (c + 1))
  have e₁ : ∑ i ∈ s, C (w i) * X i ^ u * (X i * X i ^ (c + 1)) = powerSum s w (u + c + 2) :=
    sum_congr rfl fun i _ ↦ by ring
  have e₂ : ∑ i ∈ s, C (w i) * X i ^ u * X i = powerSum s w (u + 1) :=
    sum_congr rfl fun i _ ↦ by ring
  have e₃ : ∑ i ∈ s, C (w i) * X i ^ u * X i ^ (c + 1) = powerSum s w (u + 1 + c) :=
    sum_congr rfl fun i _ ↦ by ring
  have e₀ : ∑ i ∈ s, C (w i) * X i ^ u = powerSum s w u := rfl
  beta_reduce at hch
  rw [e₀, e₁, e₂, e₃] at hch
  rw [← hch, ← mul_assoc, C_half_mul_two, one_mul]

/-- The gap `P_u P_{u+c+2} - P_{u+1} P_{u+1+c} ≥ 0`, termwise, with `q` hypotheses in each
term of the proof when every term `(xₐ - x_b)² xₐ^{u+j} x_b^{u+c-j}` has at most `q`. -/
theorem derives_base (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (u c q : ℕ)
    (hq : ∀ j ≤ c, (u + j) % 2 + (u + (c - j)) % 2 ≤ q) :
    Derives (sys s) (2 * u + c + 2) q (2 * (c + 1) * (∑ i ∈ s, w i) ^ 2)
      (powerSum s w u * powerSum s w (u + c + 2) -
        powerSum s w (u + 1) * powerSum s w (u + 1 + c)) := by
  have hterm : ∀ a ∈ s, ∀ b ∈ s, ∀ j ∈ range (c + 1),
      Derives (sys s) (2 * u + c + 2) q (2 * (w a * w b))
        (C (w a * w b / 2) * ((X a - X b) ^ 2 * (X a ^ (u + j) * X b ^ (u + (c - j))))) := by
    intro a ha b hb j hj
    rw [mem_range] at hj
    have h := ((derives_sq_sub_mul ha hb (u + j) (u + (c - j))).mono_width
      (hq j (by omega))).C_mul (div_nonneg (mul_nonneg (hw a ha) (hw b hb)) zero_le_two)
    rw [show u + j + (u + (c - j)) + 2 = 2 * u + c + 2 by omega] at h
    exact h.mono_size (le_of_eq (by ring))
  have hsum := Derives.sum s fun a ha ↦ Derives.sum s fun b hb ↦ Derives.sum _ (hterm a ha b hb)
  refine (hsum.mono_size (le_of_eq ?_)).congr ?_
  · simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    push_cast
    ring
  · rw [gap_eq, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    have hw : (C (w a * w b / 2) : MvPolynomial ι ℝ) = C (1 / 2) * C (w a) * C (w b) := by
      rw [← C_mul, ← C_mul]
      congr 1
      ring
    rw [← geom_sum₂_mul, sum_mul, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hw, Nat.add_sub_cancel]
    ring

/-- For even `u` and `c`, the gap `P_u P_{u+c+2} - P_{u+1} P_{u+1+c}` is a sum of squares. -/
theorem isSumSq_gap (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (u k : ℕ) :
    IsSumSq (powerSum s w (2 * u) * powerSum s w (2 * u + 2 * k + 2) -
      powerSum s w (2 * u + 1) * powerSum s w (2 * u + 1 + 2 * k)) := by
  rw [gap_eq]
  refine (isSumSq_C (by norm_num)).mul (IsSumSq.sum fun a ha ↦ IsSumSq.sum fun b hb ↦ ?_)
  rw [show C (w a) * X a ^ (2 * u) * (C (w b) * X b ^ (2 * u)) =
    C (w a) * C (w b) * (X a ^ u * X b ^ u) ^ 2 by ring]
  exact (((isSumSq_C (hw a ha)).mul (isSumSq_C (hw b hb))).mul (IsSumSq.sq _)).mul
    (isSumSq_sub_mul_pow_sub_pow _ _ k)

/-- **The gap** `K_{u,v} = P_u P_v - P_{u+1} P_{v-1} ≥ 0` for `u < v`, in degree `u + v`, with
`u mod 2 + v mod 2` hypotheses in each term of the proof, and size `2 (v - u - 1) W²`. -/
theorem derives_gap (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {u v : ℕ}
    (huv : u + 1 ≤ v) :
    Derives (sys s) (u + v) (u % 2 + v % 2) (2 * ((v - u - 1 : ℕ) : ℝ) * (∑ i ∈ s, w i) ^ 2)
      (powerSum s w u * powerSum s w v - powerSum s w (u + 1) * powerSum s w (v - 1)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le huv
  rcases c with _ | c
  · have e : powerSum s w u * powerSum s w (u + 1 + 0) -
        powerSum s w (u + 1) * powerSum s w (u + 1 + 0 - 1) = 0 := by
      rw [show u + 1 + 0 - 1 = u by omega, add_zero]
      ring
    rw [e]
    exact Derives.zero _ _ _ (by positivity)
  rw [show u + 1 + (c + 1) = u + c + 2 by omega, show u + c + 2 - 1 = u + 1 + c by omega,
    show u + c + 2 - u - 1 = c + 1 by omega]
  by_cases hpar : c % 2 = 1 ∨ u % 2 = 1
  · refine ((derives_base s hw u c _ fun j hj ↦ ?_).mono_degree (by omega)).mono_size
      (le_of_eq (by push_cast; ring))
    omega
  · obtain ⟨u', rfl⟩ : ∃ u', u = 2 * u' := ⟨u / 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, c = 2 * k := ⟨c / 2, by omega⟩
    obtain ⟨hdeg, hnorm⟩ := gap_bounds s hw (2 * u') (2 * u' + 2 * k + 2) (2 * u' + 1)
      (2 * u' + 1 + 2 * k)
    refine Derives.of_isSumSq _ (isSumSq_gap s hw u' k) (hdeg.trans (by omega)) ?_
    refine hnorm.trans ?_
    have hW := sq_nonneg (∑ i ∈ s, w i)
    push_cast
    nlinarith

/-- `∑ₗ wₗ xₗ^e (A - B xₗ)² = A² P_e - 2 A B P_{e+1} + B² P_{e+2}`. -/
theorem sq_sum_eq (s : Finset ι) (w : ι → ℝ) (e : ℕ) (A B : MvPolynomial ι ℝ) :
    ∑ l ∈ s, C (w l) * X l ^ e * (A - B * X l) ^ 2 =
      A ^ 2 * powerSum s w e - 2 * A * B * powerSum s w (e + 1) +
        B ^ 2 * powerSum s w (e + 2) := by
  simp only [powerSum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- `∑ₗ wₗ xₗ^e (P_{n+1} - P_n xₗ)² ≥ 0`, in degree `e + 2 (n + 1)`, with `e mod 2` hypotheses in
each term of the proof, and size `4 W³`. -/
theorem derives_sq_sum (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (e n : ℕ) :
    Derives (sys s) (e + 2 * (n + 1)) (e % 2) (4 * (∑ i ∈ s, w i) ^ 3)
      (∑ l ∈ s, C (w l) * X l ^ e * (powerSum s w (n + 1) - powerSum s w n * X l) ^ 2) := by
  set W := ∑ i ∈ s, w i with hW
  have hA := (derives_powerSum s hw (n + 1)).coeffNorm1_le
  have hB := (derives_powerSum s hw n).coeffNorm1_le
  have hdA := (derives_powerSum s hw (n + 1)).totalDegree_le
  have hdB := (derives_powerSum s hw n).totalDegree_le
  have hterm : ∀ l ∈ s, Derives (sys s) (e + 2 * (n + 1)) (e % 2) (w l * (4 * W ^ 2))
      (C (w l) * X l ^ e * (powerSum s w (n + 1) - powerSum s w n * X l) ^ 2) := by
    intro l hl
    have hX := (Derives.of_mem (A := sys s) (k := 1) (q := 1) (Set.mem_image_of_mem X hl)
      (totalDegree_X l).le).pow e
    have h := (hX.mul_left (IsSumSq.sq (powerSum s w (n + 1) - powerSum s w n * X l))).C_mul
      (hw l hl)
    refine ((h.mono ?_ ?_).mono_width (by simp)).congr (by ring)
    · have := totalDegree_pow_le_of_le 2 (totalDegree_sub_le_of_le hdA
        (totalDegree_mul_le_of_le hdB (totalDegree_X (R := ℝ) l).le))
      omega
    · rw [coeffNorm1_X, one_pow, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (hw l hl)
      refine (coeffNorm1_pow_le_of_le (coeffNorm1_sub_le_of_le hA
        (coeffNorm1_mul_le_of_le hB (coeffNorm1_X l).le)) 2).trans (le_of_eq ?_)
      ring
  refine (Derives.sum s hterm).mono_size (le_of_eq ?_)
  rw [← sum_mul, ← hW]
  ring

/-- **The forward move** `P_j P_i² - P_{j+2} P_{i-1}² ≥ 0` for `i = j + 2 + d`, in degree
`j + 2 i`, with `2 - j mod 2` hypotheses in each term of the proof, and size `4 (d + 1) W³`. -/
theorem derives_forward (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (j d : ℕ) :
    Derives (sys s) (3 * j + 4 + 2 * d) (2 - j % 2) (4 * (d + 1) * (∑ i ∈ s, w i) ^ 3)
      (powerSum s w j * powerSum s w (j + 2 + d) ^ 2 -
        powerSum s w (j + 2) * powerSum s w (j + 1 + d) ^ 2) := by
  have h₁ := derives_sq_sum s hw j (j + 1 + d)
  have h₂ := (derives_powerSum s hw (j + 1 + d)).mul
    (derives_gap s hw (u := j + 1) (v := j + 2 + d) (by omega))
  rw [show j + 2 + d - (j + 1) - 1 = d by omega, show j + 2 + d - 1 = j + 1 + d by omega] at h₂
  have h₁' := (h₁.mono_degree (k' := 3 * j + 4 + 2 * d) (by omega)).mono_width
    (q' := 2 - j % 2) (by omega)
  have h₂' := (h₂.mono_degree (k' := 3 * j + 4 + 2 * d) (by omega)).mono_width
    (q' := 2 - j % 2) (by omega)
  refine ((h₁'.add (h₂'.add h₂')).mono_size (le_of_eq (by ring))).congr ?_
  rw [sq_sum_eq, show j + 1 + d + 1 = j + 2 + d by omega, show j + 1 + 1 = j + 2 by omega]
  ring

/-- **The backward move** `P_j P_i² - P_{j-2} P_{i+1}² ≥ 0` for `j = i + 2 + d`, in degree
`j + 2 i`, with `2 - j mod 2` hypotheses in each term of the proof, and size `4 (d + 1) W³`. -/
theorem derives_backward (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (i d : ℕ) :
    Derives (sys s) (3 * i + 2 + d) (2 - (i + d) % 2) (4 * (d + 1) * (∑ i ∈ s, w i) ^ 3)
      (powerSum s w (i + 2 + d) * powerSum s w i ^ 2 -
        powerSum s w (i + d) * powerSum s w (i + 1) ^ 2) := by
  have h₁ := derives_sq_sum s hw (i + d) i
  have h₂ := (derives_powerSum s hw (i + 1)).mul
    (derives_gap s hw (u := i) (v := i + 1 + d) (by omega))
  rw [show i + 1 + d - i - 1 = d by omega, show i + 1 + d - 1 = i + d by omega] at h₂
  have h₁' := (h₁.mono_degree (k' := 3 * i + 2 + d) (by omega)).mono_width
    (q' := 2 - (i + d) % 2) (by omega)
  have h₂' := (h₂.mono_degree (k' := 3 * i + 2 + d) (by omega)).mono_width
    (q' := 2 - (i + d) % 2) (by omega)
  refine ((h₁'.add (h₂'.add h₂')).mono_size (le_of_eq (by ring))).congr ?_
  rw [sq_sum_eq, show i + d + 1 = i + 1 + d by omega, show i + d + 2 = i + 2 + d by omega]
  ring

/-- **The pair move** `P_u² P_v² - P_{u+1}² P_{v-1}² ≥ 0` for `v = u + 2 + d`, in degree
`2 (u + v)`, with two hypotheses in each term of the proof, and size `4 (d + 2) W⁴`. -/
theorem derives_pair (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (u d : ℕ) :
    Derives (sys s) (4 * u + 4 + 2 * d) 2 (4 * (d + 2) * (∑ i ∈ s, w i) ^ 4)
      (powerSum s w u ^ 2 * powerSum s w (u + 2 + d) ^ 2 -
        powerSum s w (u + 1) ^ 2 * powerSum s w (u + 1 + d) ^ 2) := by
  set K := powerSum s w u * powerSum s w (u + 2 + d) -
    powerSum s w (u + 1) * powerSum s w (u + 1 + d) with hK
  have hk := derives_gap s hw (u := u) (v := u + 2 + d) (by omega)
  rw [show u + 2 + d - u - 1 = d + 1 by omega, show u + 2 + d - 1 = u + 1 + d by omega,
    ← hK] at hk
  obtain ⟨hdeg, hnorm⟩ := gap_bounds s hw u (u + 2 + d) (u + 1) (u + 1 + d)
  rw [← hK] at hdeg hnorm
  have h₁ : Derives (sys s) (4 * u + 4 + 2 * d) 2 (4 * (∑ i ∈ s, w i) ^ 4) (K ^ 2) := by
    refine Derives.of_isSumSq _ (IsSumSq.sq K) ((totalDegree_pow_le_of_le 2 hdeg).trans
      (by omega)) ((coeffNorm1_pow_le_of_le hnorm 2).trans (le_of_eq (by ring)))
  have h₂ := ((derives_powerSum s hw (u + 1)).mul (derives_powerSum s hw (u + 1 + d))).mul hk
  have h₂' := (h₂.mono_degree (k' := 4 * u + 4 + 2 * d) (by omega)).mono_width (q' := 2)
    (by omega)
  refine ((h₁.add (h₂'.add h₂')).mono_size (le_of_eq (by push_cast; ring))).congr ?_
  rw [hK]
  ring

/-- **The finishing move** `P_n² P_{n+2}² - P_{n+1}⁴ ≥ 0`, in degree `4 (n + 1)`, with
`2 (n mod 2)` hypotheses in each term of the proof, and size `8 W⁴`. -/
theorem derives_finish (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (n : ℕ) :
    Derives (sys s) (4 * n + 4) (2 * (n % 2)) (8 * (∑ i ∈ s, w i) ^ 4)
      (powerSum s w n ^ 2 * powerSum s w (n + 2) ^ 2 - powerSum s w (n + 1) ^ 4) := by
  set K := powerSum s w n * powerSum s w (n + 2) -
    powerSum s w (n + 1) * powerSum s w (n + 1) with hK
  have hk := derives_gap s hw (u := n) (v := n + 2) (by omega)
  rw [show n + 2 - n - 1 = 1 by omega, show n + 2 - 1 = n + 1 by omega, ← hK] at hk
  obtain ⟨hdeg, hnorm⟩ := gap_bounds s hw n (n + 2) (n + 1) (n + 1)
  rw [← hK] at hdeg hnorm
  have h₁ : Derives (sys s) (4 * n + 4) (2 * (n % 2)) (4 * (∑ i ∈ s, w i) ^ 4) (K ^ 2) := by
    refine Derives.of_isSumSq _ (IsSumSq.sq K) ((totalDegree_pow_le_of_le 2 hdeg).trans
      (by omega)) ((coeffNorm1_pow_le_of_le hnorm 2).trans (le_of_eq (by ring)))
  have hP := derives_powerSum s hw (n + 1)
  have h₂ := hk.mul_left (IsSumSq.sq (powerSum s w (n + 1)))
  have h₂' := (h₂.mono (k' := 4 * n + 4) (Z' := 2 * (∑ i ∈ s, w i) ^ 4) ?_ ?_).mono_width
    (q' := 2 * (n % 2)) (by omega)
  · refine ((h₁.add (h₂'.add h₂')).mono_size (le_of_eq (by ring))).congr ?_
    rw [hK]
    ring
  · have := totalDegree_pow_le_of_le 2 hP.totalDegree_le
    omega
  · have hW := sq_nonneg (∑ i ∈ s, w i)
    have := coeffNorm1_pow_le_of_le hP.coeffNorm1_le 2
    push_cast
    nlinarith

/-- **The endpoint step** `P_r P_{r+2k} - P_{r+k}² ≥ 0`, a sum of gaps, in degree `2 (r + k)`,
with two hypotheses in each term of the proof, and size `2 k² W²`. -/
theorem derives_endpoints (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∀ k r : ℕ, Derives (sys s) (2 * r + 2 * k) 2 (2 * k ^ 2 * (∑ i ∈ s, w i) ^ 2)
      (powerSum s w r * powerSum s w (r + 2 * k) - powerSum s w (r + k) ^ 2)
  | 0, r => by simpa [sq] using Derives.zero (sys s) (2 * r) 2 le_rfl
  | k + 1, r => by
    have ih := derives_endpoints s hw k (r + 1)
    have hk := derives_gap s hw (u := r) (v := r + 2 * (k + 1)) (by omega)
    rw [show r + 2 * (k + 1) - r - 1 = 2 * k + 1 by omega,
      show r + 2 * (k + 1) - 1 = r + 1 + 2 * k by omega] at hk
    have hk' := (hk.mono_degree (k' := 2 * r + 2 * (k + 1)) (by omega)).mono_width (q' := 2)
      (by omega)
    have ih' := ih.mono_degree (k' := 2 * r + 2 * (k + 1)) (by omega)
    refine ((hk'.add ih').mono_size (le_of_eq (by push_cast; ring))).congr ?_
    rw [show r + 1 + k = r + (k + 1) by omega]
    ring

end Lyapunov

end SoS

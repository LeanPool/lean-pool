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

public import LeanPool.SumOfSquares.Toolkit.Product.Hypercontractivity
public import LeanPool.SumOfSquares.Toolkit.Product.Contraction
public import LeanPool.SumOfSquares.Toolkit.Product.Noise

/-!
# The identity behind global hypercontractivity

For a finite probability space `(Ω, μ)` and the truth table `f(w) = X w`, write
`A_{S,z} = A_{S,z}(T_η f)` (`SoS.FinProb.gA`), `M_S = m^{|S|} Q` (`SoS.FinProb.gM`), and
`W_{S,z} = A ∑_{i < s-1} M^i A^{s-2-i}` (`SoS.FinProb.gW`), so that
`W (M - A) = M^{s-1} A - A^s`.

* `SoS.FinProb.global_identity`: for all reals `w, m, η, ρ` and `s ≥ 1`, with `c = w m^{s-1}`,
  `(∑_S w^{|S|} E_z A_{S,z}^s - E[(T_ρ f)^q]) + Q^{s-1} ∑_E (1 - ((1 + c) η²)^{|E|}) Q_E
    + ∑_S w^{|S|} E_z [W_{S,z} (M_S - A_{S,z})] = Q^s - E[(T_ρ f)^q]`, `q = 2s`:
  `∑_S c^{|S|} E_z A_{S,z} = ∑_E ((1 + c) η²)^{|E|} Q_E` (`SoS.FinProb.expect_derivSq_noise`)
  and `Q = ∑_E Q_E` (`SoS.FinProb.normSq_eq_sum`).
* Sizes: `‖A_{S,z}‖₁ ≤ (4 η²)^{|S|}` for `0 ≤ η ≤ 1` (`SoS.FinProb.coeffNorm1_gA_le`), and
  `‖W_{S,z}‖₁ ≤ (s - 1) b^{s-1}` for `m ≥ 0` and `b ≥ m^{|S|}, (4 η²)^{|S|}`
  (`SoS.FinProb.coeffNorm1_gW_le`), since `‖M_S‖₁ ≤ m^{|S|}`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

/-- **The power reduction** `M^n A - A^{n+1} = W (M - A)`, `W = A ∑_{i < n} M^i A^{n-1-i}`. -/
private theorem pow_mul_sub_pow {σ : Type*} (M A : MvPolynomial σ ℝ) (n : ℕ) :
    M ^ n * A - A ^ (n + 1) = (A * ∑ i ∈ range n, M ^ i * A ^ (n - 1 - i)) * (M - A) := by
  rw [mul_assoc, geom_sum₂_mul, pow_succ]
  ring

/-- `‖A ∑_{i < n} M^i A^{n-1-i}‖₁ ≤ n b^n` for `‖M‖₁ ≤ b` and `‖A‖₁ ≤ b`. -/
private theorem coeffNorm1_mul_geom_le {σ : Type*} {M A : MvPolynomial σ ℝ} {b : ℝ}
    (hM : coeffNorm1 M ≤ b) (hA : coeffNorm1 A ≤ b) (n : ℕ) :
    coeffNorm1 (A * ∑ i ∈ range n, M ^ i * A ^ (n - 1 - i)) ≤ n * b ^ n := by
  have hb : 0 ≤ b := (coeffNorm1_nonneg _).trans hA
  have hsum : coeffNorm1 (∑ i ∈ range n, M ^ i * A ^ (n - 1 - i)) ≤ n * b ^ (n - 1) := by
    refine (coeffNorm1_sum_le _ _).trans ?_
    calc ∑ i ∈ range n, coeffNorm1 (M ^ i * A ^ (n - 1 - i))
        ≤ ∑ i ∈ range n, b ^ (n - 1) := sum_le_sum fun i hi ↦ by
          have hi' := mem_range.1 hi
          calc coeffNorm1 (M ^ i * A ^ (n - 1 - i))
              ≤ b ^ i * b ^ (n - 1 - i) := coeffNorm1_mul_le_of_le
                (coeffNorm1_pow_le_of_le hM i) (coeffNorm1_pow_le_of_le hA _)
            _ = b ^ (n - 1) := by rw [← pow_add]; congr 1; omega
      _ = n * b ^ (n - 1) := by rw [sum_const, card_range, nsmul_eq_mul]
  rcases n with _ | n
  · simp
  · calc coeffNorm1 (A * ∑ i ∈ range (n + 1), M ^ i * A ^ (n + 1 - 1 - i))
        ≤ coeffNorm1 A * coeffNorm1 (∑ i ∈ range (n + 1), M ^ i * A ^ (n + 1 - 1 - i)) :=
          coeffNorm1_mul_le _ _
      _ ≤ b * ((n + 1 : ℕ) * b ^ (n + 1 - 1)) :=
          mul_le_mul hA hsum (coeffNorm1_nonneg _) hb
      _ = (n + 1 : ℕ) * b ^ (n + 1) := by rw [Nat.add_sub_cancel, pow_succ]; ring

namespace FinProb

open Product

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

/-- `A_{S,z}(T_η f)`. -/
noncomputable def gA (η : ℝ) (S : Finset ι) (z : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  aeval (fun v ↦ P.noise η v) (P.derivSq S z)

/-- `M_S = m^{|S|} Q`. -/
noncomputable def gM (m : ℝ) (S : Finset ι) : MvPolynomial (ι → Ω) ℝ :=
  C (m ^ S.card) * P.normSq

/-- `W_{S,z} = A ∑_{i < s-1} M^i A^{s-2-i}`. -/
noncomputable def gW (η m : ℝ) (s : ℕ) (S : Finset ι) (z : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  P.gA η S z * ∑ i ∈ range (s - 1), P.gM m S ^ i * P.gA η S z ^ (s - 1 - 1 - i)

/-- `‖A_{S,z}(T_η f)‖₁ ≤ (4 η²)^{|S|}`, for `0 ≤ η ≤ 1`. -/
theorem coeffNorm1_gA_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (S : Finset ι) (z : ι → Ω) :
    coeffNorm1 (P.gA η S z) ≤ (4 * η ^ 2) ^ S.card :=
  P.coeffNorm1_derivSq_noise_le h0 h1 S z

omit [DecidableEq Ω] in
/-- `‖M_S‖₁ ≤ m^{|S|}`, for `m ≥ 0`. -/
private theorem coeffNorm1_gM_le {m : ℝ} (hm : 0 ≤ m) (S : Finset ι) :
    coeffNorm1 (P.gM m S) ≤ m ^ S.card := by
  rw [gM, coeffNorm1_C_mul, abs_of_nonneg (pow_nonneg hm _)]
  exact mul_le_of_le_one_right (pow_nonneg hm _) P.coeffNorm1_normSq_le

/-- `‖W_{S,z}‖₁ ≤ (s - 1) b^{s-1}`, for `0 ≤ η ≤ 1`, `m ≥ 0`, and `m^{|S|}, (4 η²)^{|S|} ≤ b`. -/
theorem coeffNorm1_gW_le {η m b : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (hm : 0 ≤ m) (s : ℕ)
    (S : Finset ι) (z : ι → Ω) (hMb : m ^ S.card ≤ b) (hAb : (4 * η ^ 2) ^ S.card ≤ b) :
    coeffNorm1 (P.gW η m s S z) ≤ (s - 1 : ℕ) * b ^ (s - 1) :=
  coeffNorm1_mul_geom_le ((P.coeffNorm1_gM_le hm S).trans hMb)
    ((P.coeffNorm1_gA_le h0 h1 S z).trans hAb) (s - 1)

/-- `W_{S,z}` is a sum of squares, for `m ≥ 0`. -/
theorem isSumSq_gW (η : ℝ) {m : ℝ} (hm : 0 ≤ m) (s : ℕ) (S : Finset ι) (z : ι → Ω) :
    IsSumSq (P.gW η m s S z) :=
  have hA : IsSumSq (P.gA η S z) := (P.isSumSq_derivSq S z).map (aeval _)
  hA.mul (IsSumSq.sum fun i _ ↦
    (((isSumSq_C (pow_nonneg hm _)).mul P.isSumSq_normSq).pow i).mul (hA.pow _))

/-- `W_{S,z}` has degree at most `2s - 2`, for `s ≥ 2`. -/
theorem totalDegree_gW_le (η m : ℝ) {s : ℕ} (hs : 2 ≤ s) (S : Finset ι) (z : ι → Ω) :
    (P.gW η m s S z).totalDegree ≤ 2 * s - 2 := by
  have hA : (P.gA η S z).totalDegree ≤ 2 := P.totalDegree_derivSq_noise_le η S z
  have hM : (P.gM m S).totalDegree ≤ 2 :=
    (totalDegree_C_mul_le _ _).trans P.totalDegree_normSq_le
  have hsum : (∑ i ∈ range (s - 1), P.gM m S ^ i * P.gA η S z ^ (s - 1 - 1 - i)).totalDegree ≤
      2 * (s - 2) := totalDegree_finsetSum_le fun i hi ↦ by
    have := mem_range.1 hi
    exact (totalDegree_mul_le_of_le (totalDegree_pow_le_of_le i hM)
      (totalDegree_pow_le_of_le _ hA)).trans (by omega)
  exact (totalDegree_mul_le_of_le hA hsum).trans (by omega)

private theorem gW_mul (η m : ℝ) {s : ℕ} (hs : 1 ≤ s) (S : Finset ι) (z : ι → Ω) :
    P.gW η m s S z * (P.gM m S - P.gA η S z) =
      P.gM m S ^ (s - 1) * P.gA η S z - P.gA η S z ^ s := by
  rw [gW, ← pow_mul_sub_pow, show s - 1 + 1 = s by omega]

/-- **The spectral sum**: `∑_S c^{|S|} E_z A_{S,z}(T_η f) = ∑_E ((1 + c) η²)^{|E|} Q_E`. -/
private theorem sum_expect_gA (η c : ℝ) :
    ∑ S : Finset ι, C (c ^ S.card) * P.expect (fun z ↦ P.gA η S z) =
      ∑ E : Finset ι, C (((1 + c) * η ^ 2) ^ E.card) * P.esSq E := by
  simp only [gA, P.expect_derivSq_noise, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun E _ ↦ ?_
  have h : ∑ S : Finset ι, c ^ S.card * (if S ⊆ E then η ^ (2 * E.card) else 0) =
      ((1 + c) * η ^ 2) ^ E.card := by
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, show (univ.filter fun S : Finset ι ↦ S ⊆ E) = E.powerset by
      ext S; simp, ← sum_mul, mul_pow, ← pow_mul, mul_comm 2 E.card]
    congr 1
    have := sum_pow_mul_eq_add_pow c 1 E
    simp only [one_pow, mul_one] at this
    rw [this, add_comm]
  rw [← h, map_sum, sum_mul]
  exact sum_congr rfl fun S _ ↦ by rw [map_mul, mul_assoc]

/-- **The identity of global hypercontractivity.** -/
theorem global_identity (w m η ρ : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    (∑ S : Finset ι, C (w ^ S.card) * P.expect (fun z ↦ P.gA η S z ^ s) -
        P.expect (fun x ↦ P.noise ρ x ^ (2 * s))) +
      P.normSq ^ (s - 1) * ∑ E : Finset ι,
        C (1 - ((1 + w * m ^ (s - 1)) * η ^ 2) ^ E.card) * P.esSq E +
      ∑ S : Finset ι, ∑ z : ι → Ω, C (w ^ S.card * ∏ i, P.μ (z i)) *
        (P.gW η m s S z * (P.gM m S - P.gA η S z)) =
      P.normSq ^ s - P.expect (fun x ↦ P.noise ρ x ^ (2 * s)) := by
  have h3 : ∑ S : Finset ι, ∑ z : ι → Ω, C (w ^ S.card * ∏ i, P.μ (z i)) *
      (P.gW η m s S z * (P.gM m S - P.gA η S z)) =
      P.normSq ^ (s - 1) * ∑ S : Finset ι, C ((w * m ^ (s - 1)) ^ S.card) *
        P.expect (fun z ↦ P.gA η S z) -
      ∑ S : Finset ι, C (w ^ S.card) * P.expect (fun z ↦ P.gA η S z ^ s) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ ↦ ?_
    simp only [P.gW_mul η m hs]
    simp only [expect, avg, gM, mul_pow, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [map_mul, map_pow, ← pow_mul]
    ring
  have hQ : P.normSq (ι := ι) = ∑ E : Finset ι,
      C (1 - ((1 + w * m ^ (s - 1)) * η ^ 2) ^ E.card) * P.esSq E +
      ∑ E : Finset ι, C (((1 + w * m ^ (s - 1)) * η ^ 2) ^ E.card) * P.esSq E := by
    rw [← sum_add_distrib, P.normSq_eq_sum]
    exact sum_congr rfl fun E _ ↦ by rw [← add_mul, ← map_add, sub_add_cancel, C_1, one_mul]
  rw [h3, P.sum_expect_gA η (w * m ^ (s - 1))]
  have hs' : P.normSq (ι := ι) ^ s = P.normSq ^ (s - 1) * P.normSq := by
    rw [← pow_succ, show s - 1 + 1 = s by omega]
  rw [hs', hQ]
  ring

end FinProb

end SoS

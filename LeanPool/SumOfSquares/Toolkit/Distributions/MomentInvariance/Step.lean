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

public import LeanPool.SumOfSquares.Toolkit.Distributions.MomentInvariance.Basic

/-!
# Moment invariance: one coordinate

Replacing the law of one coordinate `xₑ` in the invariance principle for moments
(`SoS.MomentInvariance.isSumSq_of_bonamiBound`) costs at most
`α θ h N^{t-1} + (β + α θ⁻¹) h² N^{t-2}` (`SoS.MomentInvariance.isSumSq_step`). Write
`F = A + xₑ B` with `B = ∂ₑ F` and `A = F - xₑ B` multilinear and not involving `xₑ`,
`u = W_1(A)`, `h = W_1(B)`, and `N = u + h = W_1(F)`, and let
`E` be the expectation over independent coordinates satisfying the product Bonami bound with
constant `R² ≥ 1` (`SoS.BonamiBound`). Then
`E'[F^{2t}] - E[F^{2t}] = ∑ⱼ C(2t, j) δⱼ E[Bʲ A^{2t-j}]`, with `δⱼ` the difference of the `j`-th
moments of `xₑ`, `δⱼ = 0` for `j ≤ 2`, and `|δⱼ| ≤ Γⱼ`.

* **Even products**: for `A`, `B` of degrees at most `d` and `d - 1`,
  `E[B^{2k} A^{2t-2k}] ≤ R^{2td-2k} u^{t-k} h^k`, by the Bonami bound for `t - k` copies of `A` and
  `k` copies of `B`, as `W_{R²}(A) ≤ R^{2d} u` and `W_{R²}(B) ≤ R^{2d-2} h`. By absorption
  (`SoS.isSumSq_absorb`), this is at most `R^{2td-2} N^{t-1} h` for `k = 1` and
  `R^{2td-2k} N^{t-2} h²` for `k ≥ 2`.
* **Odd products** `UV = B^{2k+1} A^{2t-2k-1}`, `U = B^k A^{t-k}`, `V = B^{k+1} A^{t-k-1}`: by two
  squares (`SoS.MomentInvariance.isSumSq_two_sq`), `δ E[UV] ≤ (Γ/2)(η E[U²] + η⁻¹ E[V²])`, with
  `η = R⁻¹` for `j ≥ 5` and `η = θ/R` for `j = 3`.

Hence `δⱼ E[Bʲ A^{2t-j}] ≤ Γⱼ R^{2td-j} N^{t-2} h²` for `j ≥ 4` and
`δ₃ E[B³ A^{2t-3}] ≤ (Γ₃/2) R^{2td-3} (θ N^{t-1} h + θ⁻¹ N^{t-2} h²)`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace MomentInvariance

variable {ι σ : Type*} [Fintype ι] {μ : ι → ℕ → ℝ} {t d : ℕ} {R : ℝ}
  {A B : MvPolynomial ι (MvPolynomial σ ℝ)}

/-! ### Even products -/

/-- `∏_{j < t} (if j < t - k then a else b) = a^{t-k} b^k`. -/
private theorem prod_ite_lt {M : Type*} [CommMonoid M] {k : ℕ} (hk : k ≤ t) (a b : M) :
    ∏ j : Fin t, (if (j : ℕ) < t - k then a else b) = a ^ (t - k) * b ^ k := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin t)))
    fun j : Fin t ↦ (j : ℕ) < t - k
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin, min_eq_right (Nat.sub_le t k)] at h
  rw [prod_ite, prod_const, prod_const, Fin.card_filter_val_lt, min_eq_right (Nat.sub_le t k),
    show #{j : Fin t | ¬(j : ℕ) < t - k} = k by omega]

/-- `((R²)^d)^{t-k} ((R²)^{d-1})^k = R^{2td-2k}`. -/
private theorem pow_mul_pow_eq (R : ℝ) (hd : 1 ≤ d) {k : ℕ} (hk : k ≤ t) :
    ((R ^ 2) ^ d) ^ (t - k) * ((R ^ 2) ^ (d - 1)) ^ k = R ^ (2 * t * d - 2 * k) := by
  simp only [← pow_mul, ← pow_add]
  congr 1
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    show 2 * (k + s) * (1 + d') = 2 * (1 + d') * s + 2 * d' * k + 2 * k by ring,
    Nat.add_sub_cancel]

/-- **Even products**: for multilinear `A`, `B` of degrees at most `d` and `d - 1` and moments
satisfying the product Bonami bound with constant `R² ≥ 1`,
`R^{2td-2k} W_1(A)^{t-k} W_1(B)^k - E[B^{2k} A^{2t-2k}]` is a sum of squares for `k ≤ t`. -/
private theorem isSumSq_even_product (hR : 1 ≤ R) (hd : 1 ≤ d) (hBon : BonamiBound σ μ t (R ^ 2))
    (hA : ∀ β ∈ A.support, ∀ i, β i ≤ 1) (hB : ∀ β ∈ B.support, ∀ i, β i ≤ 1)
    (hAd : A.totalDegree ≤ d) (hBd : B.totalDegree ≤ d - 1) {k : ℕ} (hk : k ≤ t) :
    IsSumSq (C (R ^ (2 * t * d - 2 * k)) *
        (weightedSqNorm 1 A ^ (t - k) * weightedSqNorm 1 B ^ k) -
      indepExpect μ (B ^ (2 * k) * A ^ (2 * t - 2 * k))) := by
  classical
  have hc : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ hR
  set G : Fin t → MvPolynomial ι (MvPolynomial σ ℝ) := fun j ↦ if (j : ℕ) < t - k then A else B
  have hG := hBon G fun j ↦ by simp only [G]; split_ifs; exacts [hA, hB]
  have hprod := isSumSq_prod_sub_prod univ
    (y := fun j : Fin t ↦ C (if (j : ℕ) < t - k then (R ^ 2) ^ d else (R ^ 2) ^ (d - 1)) *
      weightedSqNorm 1 (G j))
    (z := fun j : Fin t ↦ weightedSqNorm (R ^ 2) (G j))
    (fun j _ ↦ isSumSq_weightedSqNorm (by positivity) _) fun j _ ↦ by
      simp only [G]
      split_ifs
      exacts [isSumSq_sub_weightedSqNorm hc hAd, isSumSq_sub_weightedSqNorm hc hBd]
  have hy : ∀ j : Fin t, C (if (j : ℕ) < t - k then (R ^ 2) ^ d else (R ^ 2) ^ (d - 1)) *
      weightedSqNorm 1 (G j) = if (j : ℕ) < t - k then C ((R ^ 2) ^ d) * weightedSqNorm 1 A
        else C ((R ^ 2) ^ (d - 1)) * weightedSqNorm 1 B := fun j ↦ by
    simp only [G]
    split_ifs <;> rfl
  have hsq : ∀ j : Fin t, G j ^ 2 = if (j : ℕ) < t - k then A ^ 2 else B ^ 2 := fun j ↦ by
    simp only [G]
    split_ifs <;> rfl
  have e1 : ∏ j : Fin t, C (if (j : ℕ) < t - k then (R ^ 2) ^ d else (R ^ 2) ^ (d - 1)) *
      weightedSqNorm 1 (G j) =
        C (R ^ (2 * t * d - 2 * k)) * (weightedSqNorm 1 A ^ (t - k) * weightedSqNorm 1 B ^ k) := by
    rw [prod_congr rfl fun j _ ↦ hy j, prod_ite_lt hk, mul_pow, mul_pow, ← map_pow, ← map_pow,
      ← pow_mul_pow_eq R hd hk, map_mul]
    ring
  have e2 : ∏ j : Fin t, G j ^ 2 = B ^ (2 * k) * A ^ (2 * t - 2 * k) := by
    rw [prod_congr rfl fun j _ ↦ hsq j, prod_ite_lt hk, ← pow_mul, ← pow_mul,
      show 2 * (t - k) = 2 * t - 2 * k by omega, mul_comm, mul_comm 2 k]
  have h := hprod.add hG
  rwa [sub_add_sub_cancel, e1, e2] at h

omit [Fintype ι] in
/-- `B^j A^k` has degree at most `t` in each variable for multilinear `A`, `B` and `j + k ≤ t`. -/
private theorem le_of_mem_support_pow_mul_pow (hA : ∀ β ∈ A.support, ∀ i, β i ≤ 1)
    (hB : ∀ β ∈ B.support, ∀ i, β i ≤ 1) {j k : ℕ} (hjk : j + k ≤ t) :
    ∀ β ∈ (B ^ j * A ^ k).support, ∀ i, β i ≤ t := fun β hβ i ↦
  (le_degreeOf_of_mem_support i hβ).trans ((degreeOf_pow_mul_pow_le
    (degreeOf_le_iff.2 fun β hβ ↦ hA β hβ i) (degreeOf_le_iff.2 fun β hβ ↦ hB β hβ i) j k).trans
      (by omega))

/-- `(b^j a^{t-j})² = b^{2j} a^{2t-2j}`. -/
private theorem sq_pow_mul_pow {S : Type*} [CommRing S] (a b : S) {j : ℕ} (hj : j ≤ t) :
    (b ^ j * a ^ (t - j)) ^ 2 = b ^ (2 * j) * a ^ (2 * t - 2 * j) := by
  rw [mul_pow, ← pow_mul, ← pow_mul, show (t - j) * 2 = 2 * t - 2 * j by omega, mul_comm j 2]

/-! ### The terms -/

/-- `E[B² A^{2t-2}] ≤ R^{2td-2} N^{t-1} h` for `N = W_1(A) + W_1(B)` and `h = W_1(B)`. -/
private theorem isSumSq_even_one (hR : 1 ≤ R) (hd : 1 ≤ d) (hBon : BonamiBound σ μ t (R ^ 2))
    (hA : ∀ β ∈ A.support, ∀ i, β i ≤ 1) (hB : ∀ β ∈ B.support, ∀ i, β i ≤ 1)
    (hAd : A.totalDegree ≤ d) (hBd : B.totalDegree ≤ d - 1) (ht : 1 ≤ t) :
    IsSumSq (C (R ^ (2 * t * d - 2)) *
        ((weightedSqNorm 1 A + weightedSqNorm 1 B) ^ (t - 1) * weightedSqNorm 1 B) -
      indepExpect μ (B ^ 2 * A ^ (2 * t - 2))) := by
  have h := isSumSq_even_product hR hd hBon hA hB hAd hBd ht
  simp only [mul_one, pow_one] at h
  have h' := isSumSq_C_mul (pow_nonneg (zero_le_one.trans hR) (2 * t * d - 2))
    (isSumSq_absorb_one (isSumSq_weightedSqNorm zero_le_one A)
      (isSumSq_weightedSqNorm zero_le_one B) (t - 1))
  convert h'.add h using 1
  ring

/-- `E[B^{2k} A^{2t-2k}] ≤ R^{2td-2k} N^{t-2} h²` for `N = W_1(A) + W_1(B)`, `h = W_1(B)`, and
`2 ≤ k ≤ t`. -/
private theorem isSumSq_even_two_le (hR : 1 ≤ R) (hd : 1 ≤ d) (hBon : BonamiBound σ μ t (R ^ 2))
    (hA : ∀ β ∈ A.support, ∀ i, β i ≤ 1) (hB : ∀ β ∈ B.support, ∀ i, β i ≤ 1)
    (hAd : A.totalDegree ≤ d) (hBd : B.totalDegree ≤ d - 1) {k : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t) :
    IsSumSq (C (R ^ (2 * t * d - 2 * k)) *
        ((weightedSqNorm 1 A + weightedSqNorm 1 B) ^ (t - 2) * weightedSqNorm 1 B ^ 2) -
      indepExpect μ (B ^ (2 * k) * A ^ (2 * t - 2 * k))) := by
  have h := isSumSq_even_product hR hd hBon hA hB hAd hBd hkt
  have h' := isSumSq_C_mul (pow_nonneg (zero_le_one.trans hR) (2 * t * d - 2 * k))
    (isSumSq_absorb (isSumSq_weightedSqNorm zero_le_one A)
      (isSumSq_weightedSqNorm zero_le_one B) hk hkt)
  convert h'.add h using 1
  ring

/-- Two squares with bounds `E[U²] ≤ a P` and `E[V²] ≤ b Q`:
`(Γ/2)(η a P + η⁻¹ b Q) - δ E[UV]` is a sum of squares. -/
private theorem isSumSq_two_sq_of_le (hpos : ∀ i, IsPosMoment (μ i) t)
    {U V : MvPolynomial ι (MvPolynomial σ ℝ)} (hU : ∀ β ∈ U.support, ∀ i, β i ≤ t)
    (hV : ∀ β ∈ V.support, ∀ i, β i ≤ t) {Γ δ η : ℝ} (hδ : |δ| ≤ Γ) (hη : 0 < η) {a b : ℝ}
    {P Q : MvPolynomial σ ℝ} (ha : IsSumSq (C a * P - indepExpect μ (U ^ 2)))
    (hb : IsSumSq (C b * Q - indepExpect μ (V ^ 2))) :
    IsSumSq (C (Γ / 2 * η * a) * P + C (Γ / 2 * η⁻¹ * b) * Q - C δ * indepExpect μ (U * V)) := by
  have hΓ : 0 ≤ Γ := (abs_nonneg δ).trans hδ
  have h := ((isSumSq_two_sq hpos hU hV hδ hη).add
    (isSumSq_C_mul (by positivity : 0 ≤ Γ / 2 * η) ha)).add
      (isSumSq_C_mul (by positivity : 0 ≤ Γ / 2 * η⁻¹) hb)
  convert h using 1
  simp only [map_mul]
  ring

/-- **Even terms**: `Γ R^{2td-2k} N^{t-2} h² - δ E[B^{2k} A^{2t-2k}]` is a sum of squares for
`|δ| ≤ Γ` and `2 ≤ k ≤ t`. -/
private theorem isSumSq_term_even (hpos : ∀ i, IsPosMoment (μ i) t) (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hBon : BonamiBound σ μ t (R ^ 2)) (hA : ∀ β ∈ A.support, ∀ i, β i ≤ 1)
    (hB : ∀ β ∈ B.support, ∀ i, β i ≤ 1) (hAd : A.totalDegree ≤ d)
    (hBd : B.totalDegree ≤ d - 1) {k : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t) {Γ δ : ℝ}
    (hδ : |δ| ≤ Γ) :
    IsSumSq (C (Γ * R ^ (2 * t * d - 2 * k)) *
        ((weightedSqNorm 1 A + weightedSqNorm 1 B) ^ (t - 2) * weightedSqNorm 1 B ^ 2) -
      C δ * indepExpect μ (B ^ (2 * k) * A ^ (2 * t - 2 * k))) := by
  have hE := isSumSq_indepExpect_sq hpos
    (le_of_mem_support_pow_mul_pow hA hB (j := k) (k := t - k) (by omega))
  rw [sq_pow_mul_pow A B hkt] at hE
  have h := (isSumSq_C_mul ((abs_nonneg δ).trans hδ)
    (isSumSq_even_two_le hR hd hBon hA hB hAd hBd hk hkt)).add
      (isSumSq_C_mul (sub_nonneg.2 ((le_abs_self δ).trans hδ)) hE)
  convert h using 1
  rw [map_mul, map_sub]
  ring

/-- **Odd terms**: `Γ R^{2td-2k-1} N^{t-2} h² - δ E[B^{2k+1} A^{2t-2k-1}]` is a sum of squares
for `|δ| ≤ Γ`, `2 ≤ k`, and `k + 1 ≤ t`. -/
private theorem isSumSq_term_odd (hpos : ∀ i, IsPosMoment (μ i) t) (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hBon : BonamiBound σ μ t (R ^ 2)) (hA : ∀ β ∈ A.support, ∀ i, β i ≤ 1)
    (hB : ∀ β ∈ B.support, ∀ i, β i ≤ 1) (hAd : A.totalDegree ≤ d)
    (hBd : B.totalDegree ≤ d - 1) {k : ℕ} (hk : 2 ≤ k) (hkt : k + 1 ≤ t) {Γ δ : ℝ}
    (hδ : |δ| ≤ Γ) :
    IsSumSq (C (Γ * R ^ (2 * t * d - (2 * k + 1))) *
        ((weightedSqNorm 1 A + weightedSqNorm 1 B) ^ (t - 2) * weightedSqNorm 1 B ^ 2) -
      C δ * indepExpect μ (B ^ (2 * k + 1) * A ^ (2 * t - (2 * k + 1)))) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hU := isSumSq_even_two_le (μ := μ) hR hd hBon hA hB hAd hBd hk (by omega)
  rw [← sq_pow_mul_pow A B (by omega : k ≤ t)] at hU
  have hV := isSumSq_even_two_le (μ := μ) hR hd hBon hA hB hAd hBd (by omega) hkt
  rw [← sq_pow_mul_pow A B hkt] at hV
  have h := isSumSq_two_sq_of_le hpos
    (le_of_mem_support_pow_mul_pow hA hB (j := k) (k := t - k) (by omega))
    (le_of_mem_support_pow_mul_pow hA hB (j := k + 1) (k := t - (k + 1)) (by omega)) hδ
    (inv_pos.2 hR0) hU hV
  have eUV : B ^ k * A ^ (t - k) * (B ^ (k + 1) * A ^ (t - (k + 1))) =
      B ^ (2 * k + 1) * A ^ (2 * t - (2 * k + 1)) := by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add, show k + (k + 1) = 2 * k + 1 by ring,
      show t - k + (t - (k + 1)) = 2 * t - (2 * k + 1) by omega]
  have hD : 2 * t ≤ 2 * t * d := Nat.le_mul_of_pos_right _ hd
  have eR : Γ / 2 * R⁻¹ * R ^ (2 * t * d - 2 * k) + Γ / 2 * R⁻¹⁻¹ * R ^ (2 * t * d - 2 * (k + 1)) =
      Γ * R ^ (2 * t * d - (2 * k + 1)) := by
    generalize 2 * t * d = D at hD ⊢
    rw [show D - 2 * k = D - 2 * (k + 1) + 1 + 1 by omega,
      show D - (2 * k + 1) = D - 2 * (k + 1) + 1 by omega]
    field_simp
    ring
  rw [eUV, ← add_mul, ← map_add, eR] at h
  exact h

/-- **The cubic term**: `(Γ/2) R^{2td-3} (θ N^{t-1} h + θ⁻¹ N^{t-2} h²) - δ E[B³ A^{2t-3}]` is a
sum of squares for `|δ| ≤ Γ`, `θ > 0`, and `t ≥ 2`. -/
private theorem isSumSq_term_three (hpos : ∀ i, IsPosMoment (μ i) t) (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hBon : BonamiBound σ μ t (R ^ 2)) (hA : ∀ β ∈ A.support, ∀ i, β i ≤ 1)
    (hB : ∀ β ∈ B.support, ∀ i, β i ≤ 1) (hAd : A.totalDegree ≤ d)
    (hBd : B.totalDegree ≤ d - 1) (ht : 2 ≤ t) {Γ δ θ : ℝ} (hδ : |δ| ≤ Γ) (hθ : 0 < θ) :
    IsSumSq (C (Γ / 2 * R ^ (2 * t * d - 3) * θ) *
        ((weightedSqNorm 1 A + weightedSqNorm 1 B) ^ (t - 1) * weightedSqNorm 1 B) +
      C (Γ / 2 * R ^ (2 * t * d - 3) * θ⁻¹) *
        ((weightedSqNorm 1 A + weightedSqNorm 1 B) ^ (t - 2) * weightedSqNorm 1 B ^ 2) -
      C δ * indepExpect μ (B ^ 3 * A ^ (2 * t - 3))) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hU := isSumSq_even_one (μ := μ) hR hd hBon hA hB hAd hBd (by omega)
  have eU : (B ^ 1 * A ^ (t - 1)) ^ 2 = B ^ 2 * A ^ (2 * t - 2) := by
    rw [sq_pow_mul_pow A B (by omega : 1 ≤ t), mul_one]
  rw [← eU] at hU
  have hV := isSumSq_even_two_le (μ := μ) hR hd hBon hA hB hAd hBd le_rfl ht
  rw [← sq_pow_mul_pow A B ht] at hV
  have h := isSumSq_two_sq_of_le hpos
    (le_of_mem_support_pow_mul_pow hA hB (j := 1) (k := t - 1) (by omega))
    (le_of_mem_support_pow_mul_pow hA hB (j := 2) (k := t - 2) (by omega)) hδ
    (div_pos hθ hR0) hU hV
  have eUV : B ^ 1 * A ^ (t - 1) * (B ^ 2 * A ^ (t - 2)) = B ^ 3 * A ^ (2 * t - 3) := by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add, show t - 1 + (t - 2) = 2 * t - 3 by omega]
  have hD : 2 * t ≤ 2 * t * d := Nat.le_mul_of_pos_right _ hd
  have e1 : Γ / 2 * (θ / R) * R ^ (2 * t * d - 2) = Γ / 2 * R ^ (2 * t * d - 3) * θ := by
    generalize 2 * t * d = D at hD ⊢
    rw [show D - 2 = D - 3 + 1 by omega]
    field_simp
    ring
  have e2 : Γ / 2 * (θ / R)⁻¹ * R ^ (2 * t * d - 2 * 2) = Γ / 2 * R ^ (2 * t * d - 3) * θ⁻¹ := by
    generalize 2 * t * d = D at hD ⊢
    rw [show D - 3 = D - 2 * 2 + 1 by omega]
    field_simp
    ring
  rw [eUV, e1, e2] at h
  exact h

/-- **The terms `j ≥ 4`**: `Γ R^{2td-j} N^{t-2} h² - δ E[Bʲ A^{2t-j}]` is a sum of squares for
`|δ| ≤ Γ` and `4 ≤ j ≤ 2t`. -/
private theorem isSumSq_term_four_le (hpos : ∀ i, IsPosMoment (μ i) t) (hR : 1 ≤ R) (hd : 1 ≤ d)
    (hBon : BonamiBound σ μ t (R ^ 2)) (hA : ∀ β ∈ A.support, ∀ i, β i ≤ 1)
    (hB : ∀ β ∈ B.support, ∀ i, β i ≤ 1) (hAd : A.totalDegree ≤ d)
    (hBd : B.totalDegree ≤ d - 1) {j : ℕ} (hj : 4 ≤ j) (hjt : j ≤ 2 * t) {Γ δ : ℝ}
    (hδ : |δ| ≤ Γ) :
    IsSumSq (C (Γ * R ^ (2 * t * d - j)) *
        ((weightedSqNorm 1 A + weightedSqNorm 1 B) ^ (t - 2) * weightedSqNorm 1 B ^ 2) -
      C δ * indepExpect μ (B ^ j * A ^ (2 * t - j))) := by
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · exact isSumSq_term_even hpos hR hd hBon hA hB hAd hBd (by omega) (by omega) hδ
  · exact isSumSq_term_odd hpos hR hd hBon hA hB hAd hBd (by omega) (by omega) hδ

/-! ### One coordinate -/

/-- **The terms summed**: for `N = W_1(A) + W_1(B)`, `h = W_1(B)`,
`α = ½ C(2t, 3) Γ₃ R^{2td-3}`, and `β = ∑_{4 ≤ r ≤ 2t} C(2t, r) Γᵣ R^{2td-r}`,
`α θ h N^{t-1} + (β + α θ⁻¹) h² N^{t-2} - ∑ⱼ C(2t, j) δⱼ E[Bʲ A^{2t-j}]` is a sum of squares
when `δ₀ = δ₁ = δ₂ = 0` and `|δᵣ| ≤ Γᵣ` for `3 ≤ r ≤ 2t`. -/
private theorem isSumSq_sub_sum (hpos : ∀ i, IsPosMoment (μ i) t) (hR : 1 ≤ R) (ht : 2 ≤ t)
    (hd : 1 ≤ d) (hBon : BonamiBound σ μ t (R ^ 2)) (hA : ∀ β ∈ A.support, ∀ i, β i ≤ 1)
    (hB : ∀ β ∈ B.support, ∀ i, β i ≤ 1) (hAd : A.totalDegree ≤ d)
    (hBd : B.totalDegree ≤ d - 1) {Γ δ : ℕ → ℝ} (h0 : δ 0 = 0) (h1 : δ 1 = 0) (h2 : δ 2 = 0)
    (hδ : ∀ r, 3 ≤ r → r ≤ 2 * t → |δ r| ≤ Γ r) {θ : ℝ} (hθ : 0 < θ) :
    IsSumSq (C (((2 * t).choose 3 : ℝ) / 2 * Γ 3 * R ^ (2 * t * d - 3) * θ) *
        weightedSqNorm 1 B * (weightedSqNorm 1 A + weightedSqNorm 1 B) ^ (t - 1) +
      C (∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r * R ^ (2 * t * d - r) +
          ((2 * t).choose 3 : ℝ) / 2 * Γ 3 * R ^ (2 * t * d - 3) * θ⁻¹) *
        weightedSqNorm 1 B ^ 2 * (weightedSqNorm 1 A + weightedSqNorm 1 B) ^ (t - 2) -
      ∑ j ∈ range (2 * t + 1),
        (((2 * t).choose j : ℝ) * δ j) • indepExpect μ (B ^ j * A ^ (2 * t - j))) := by
  have hc := isSumSq_C_mul (Nat.cast_nonneg ((2 * t).choose 3))
    (isSumSq_term_three hpos hR hd hBon hA hB hAd hBd ht (hδ 3 le_rfl (by omega)) hθ)
  have hr := IsSumSq.sum fun j (hj : j ∈ Ico 4 (2 * t + 1)) ↦
    isSumSq_C_mul (Nat.cast_nonneg ((2 * t).choose j)) (isSumSq_term_four_le hpos hR hd hBon hA
      hB hAd hBd (mem_Ico.1 hj).1 (Nat.lt_succ_iff.1 (mem_Ico.1 hj).2)
      (hδ j (by linarith [(mem_Ico.1 hj).1]) (Nat.lt_succ_iff.1 (mem_Ico.1 hj).2)))
  set N := weightedSqNorm 1 A + weightedSqNorm 1 B
  set h := weightedSqNorm 1 B
  have hsum : ∑ j ∈ Ico 4 (2 * t + 1), C (((2 * t).choose j : ℕ) : ℝ) *
      (C (Γ j * R ^ (2 * t * d - j)) * (N ^ (t - 2) * h ^ 2) -
        C (δ j) * indepExpect μ (B ^ j * A ^ (2 * t - j))) =
      C (∑ r ∈ Ico 4 (2 * t + 1), ((2 * t).choose r : ℝ) * Γ r * R ^ (2 * t * d - r)) *
        (N ^ (t - 2) * h ^ 2) - ∑ j ∈ Ico 4 (2 * t + 1),
          (((2 * t).choose j : ℝ) * δ j) • indepExpect μ (B ^ j * A ^ (2 * t - j)) := by
    rw [map_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [smul_eq_C_mul, map_mul]
    ring
  have e1 : (C (((2 * t).choose 3 : ℝ) / 2 * Γ 3 * R ^ (2 * t * d - 3) * θ) :
      MvPolynomial σ ℝ) =
        C (((2 * t).choose 3 : ℕ) : ℝ) * C (Γ 3 / 2 * R ^ (2 * t * d - 3) * θ) := by
    rw [← map_mul]
    ring_nf
  have e2 : (C (((2 * t).choose 3 : ℝ) / 2 * Γ 3 * R ^ (2 * t * d - 3) * θ⁻¹) :
      MvPolynomial σ ℝ) =
        C (((2 * t).choose 3 : ℕ) : ℝ) * C (Γ 3 / 2 * R ^ (2 * t * d - 3) * θ⁻¹) := by
    rw [← map_mul]
    ring_nf
  rw [← sum_range_add_sum_Ico _ (show 4 ≤ 2 * t + 1 by omega), ← Ico_add_one_right_eq_Icc]
  simp only [sum_range_succ, sum_range_zero, h0, h1, h2, mul_zero, zero_smul, zero_add]
  convert hc.add hr using 1
  rw [hsum, map_add, e1, e2]
  simp only [smul_eq_C_mul, map_mul]
  ring

/-- **One coordinate**: let the moments `μ'` differ from `μ` only at the coordinate `e`, with
`μ e 0 = μ' e 0 = 1`, equal moments of orders `1` and `2`, `|μ' e r - μ e r| ≤ Γᵣ` for
`3 ≤ r ≤ 2t`, `μ` positive up to degree `t` and satisfying the product Bonami bound with constant
`R² ≥ 1`. For multilinear `F` of degree at most `d ≥ 1`, `t ≥ 2`, `θ > 0`, `N = W_1(F)` and
`h = W_1(∂ₑ F)`, `α = ½ C(2t, 3) Γ₃ R^{2td-3}` and `β = ∑_{4 ≤ r ≤ 2t} C(2t, r) Γᵣ R^{2td-r}`,
`α θ h N^{t-1} + (β + α θ⁻¹) h² N^{t-2} - (E'[F^{2t}] - E[F^{2t}])` is a sum of squares. -/
theorem isSumSq_step {μ' : ι → ℕ → ℝ} {e : ι} (hagree : ∀ i, i ≠ e → μ' i = μ i)
    (h0 : μ e 0 = 1) (h0' : μ' e 0 = 1) (h1 : μ e 1 = μ' e 1) (h2 : μ e 2 = μ' e 2)
    {Γ : ℕ → ℝ} (hΓ : ∀ r, 3 ≤ r → r ≤ 2 * t → |μ' e r - μ e r| ≤ Γ r)
    (hpos : ∀ i, IsPosMoment (μ i) t) (hBon : BonamiBound σ μ t (R ^ 2)) (hR : 1 ≤ R)
    (ht : 2 ≤ t) (hd : 1 ≤ d) {θ : ℝ} (hθ : 0 < θ) {F : MvPolynomial ι (MvPolynomial σ ℝ)}
    (hF : ∀ β ∈ F.support, ∀ i, β i ≤ 1) (hFd : F.totalDegree ≤ d) :
    IsSumSq (C (((2 * t).choose 3 : ℝ) / 2 * Γ 3 * R ^ (2 * t * d - 3) * θ) *
        weightedSqNorm 1 (pderiv e F) * weightedSqNorm 1 F ^ (t - 1) +
      C (∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r * R ^ (2 * t * d - r) +
          ((2 * t).choose 3 : ℝ) / 2 * Γ 3 * R ^ (2 * t * d - 3) * θ⁻¹) *
        weightedSqNorm 1 (pderiv e F) ^ 2 * weightedSqNorm 1 F ^ (t - 2) -
      (indepExpect μ' (F ^ (2 * t)) - indepExpect μ (F ^ (2 * t)))) := by
  have hFe : ∀ β ∈ F.support, β e ≤ 1 := fun β hβ ↦ hF β hβ e
  have hFAB : F - X e * pderiv e F + X e * pderiv e F = F := sub_add_cancel _ _
  have hexp := indepExpect_sub_eq_sum hagree h0 h0'
    (fun β hβ ↦ (mem_support_sub_X_mul_pderiv hFe hβ).1)
    (fun β hβ ↦ (mem_support_pderiv hFe hβ).1) (2 * t)
  rw [hFAB] at hexp
  rw [hexp, weightedSqNorm_eq_add_pderiv 1 hFe, one_smul]
  exact isSumSq_sub_sum hpos hR ht hd hBon (le_one_of_mem_support_sub_X_mul_pderiv hF e)
    (le_one_of_mem_support_pderiv hF e) ((totalDegree_sub_X_mul_pderiv_le hFe).trans hFd)
    (totalDegree_pderiv_le_sub_one hFd e) (δ := fun j ↦ μ' e j - μ e j) (by simp [h0, h0'])
    (sub_eq_zero.2 h1.symm) (sub_eq_zero.2 h2.symm) hΓ hθ

end MomentInvariance

end SoS

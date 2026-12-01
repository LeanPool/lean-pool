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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.Hypercontractivity
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Boolean
public import LeanPool.SumOfSquares.Toolkit.Hypercube.Influence

/-!
# The level-`k` inequality and Chang's lemma

For a function `f` with values in `{0, 1}` on the hypercube `ι → Bool`, `n = |ι|`, given by its
truth table (the equalities `f(x)² = f(x)`, `SoS.booleanSystem univ id`), with mean
`μ = E[f] = f̂(∅)` and weight up to level `k`, `W^{≤k}[f] = ∑_{|S| ≤ k} f̂(S)²`:

* **The level-`k` inequality** (`SoS.Derives.level_inequality`): for every `k` and every even
  `s ≥ 2`, `μ W^{≤k}[f]^s ≤ (2s - 1)^{sk} μ^{2s}`, in degree `2s + 2` and size
  `20 s (2s - 1)^{s²k} 4^{sn}`.
* **Chang's lemma** (`SoS.Derives.chang`): `W^{≤1}[f] ≤ μ²/ρ + ρ μ/(1 + ρ)` for every real
  `0 < ρ ≤ 1`, in degree `4` and size `9 · 2^n / ρ`.

**Proof of the level-`k` inequality**, with `g = f^{≤k}` (`SoS.Cube.low`), `E[f g] = W = W^{≤k}[f]`
(`SoS.Cube.sum_X_mul_low`), `B = E[f g^s]`, and `M = (2s - 1)^{sk}`:
* Young: `J = μ^s B - μ W^s = E[f R(μ g, W)] ≥ 0`, for the sum of squares
  `R(u, v) = u^s - s v^{s-1} u + (s - 1) v^s` (`SoS.isSumSq_pow_tangent`, `s` even), with
  `f = f² - (f² - f)`;
* Cauchy–Schwarz and Bonami's lemma for `s` copies of `g` (`SoS.Derives.bonami`):
  `H = M μ W^s - B² = (E[f²] E[g^{2s}] - B²) + E[f²] (M W^s - E[g^{2s}]) - M W^s E[f² - f] ≥ 0`;
* `M μ^{2s} - μ W^s = 2 J + H/M + (B - M μ^s)²/M`.

**Proof of Chang's lemma.** The kernel `K(x, y) = ∏ᵢ (1 - ρ (-1)^{xᵢ} (-1)^{yᵢ})
= ∑_S (-ρ)^{|S|} χ_S(x) χ_S(y)` is nonnegative and `f(x) f(y) ≥ 0`, so
`Stab_{-ρ}[f] = E_{x,y}[K(x, y) f(x) f(y)] ≥ 0`. Coefficientwise, modulo `f² = f`,
`(1 - ρ²) μ² + ρ² μ - (ρ + ρ²) W^{=1}[f] - Stab_{-ρ}[f] = ∑_{|S| ≥ 2} (ρ² - (-ρ)^{|S|}) f̂(S)²`,
which is nonnegative for `ρ ≤ 1`; divide by `ρ (1 + ρ)`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODo14]
* [M.-C. Chang, *A polynomial bound in Freiman's theorem*][Cha02]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Derives

/-! ### The level-`k` inequality -/

omit [Fintype ι] [DecidableEq ι] in
/-- Young's inequality at a point, modulo `f(x)² = f(x)`: `f(x) R(u, W) ≥ 0` for the sum of
squares `R(u, W) = u^s - s W^{s-1} u + (s - 1) W^s`, `s = 2m + 2`, with `u` and `W` of degree at
most `2` and `‖u‖₁, ‖W‖₁ ≤ N`. -/
private theorem young_point {σ : Type*} {A : System σ} {a : σ} (ha : (X a ^ 2 - X a) ∈ A.eq)
    (m : ℕ) {u W : MvPolynomial σ ℝ} (hud : u.totalDegree ≤ 2) (hWd : W.totalDegree ≤ 2)
    {N : ℝ} (hun : coeffNorm1 u ≤ N) (hWn : coeffNorm1 W ≤ N) :
    Derives A (4 * m + 6) 0 (3 * ((4 * m + 4) * N ^ (2 * m + 2)))
      (X a * (u ^ (2 * m + 2) - C (2 * ((m + 1 : ℕ) : ℝ)) * W ^ (2 * m + 1) * u +
        C (2 * ((m + 1 : ℕ) : ℝ) - 1) * W ^ (2 * m + 2))) := by
  set R : MvPolynomial σ ℝ := u ^ (2 * m + 2) - C (2 * ((m + 1 : ℕ) : ℝ)) * W ^ (2 * m + 1) * u +
    C (2 * ((m + 1 : ℕ) : ℝ) - 1) * W ^ (2 * m + 2) with hRdef
  have hN0 : 0 ≤ N := (coeffNorm1_nonneg u).trans hun
  have hRsos : IsSumSq R := by
    have h := isSumSq_pow_tangent u W (n := m + 1) (by omega)
    rwa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by ring] at h
  have hc1 : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) - 1 := by
    push_cast
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hc2 : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) := by positivity
  have hRd : R.totalDegree ≤ 4 * m + 4 := by
    rw [hRdef]
    refine (totalDegree_add_le_of_le (totalDegree_sub_le_of_le (totalDegree_pow_le_of_le _ hud)
      (totalDegree_mul_le_of_le ((totalDegree_C_mul_le _ _).trans
        (totalDegree_pow_le_of_le _ hWd)) hud))
      ((totalDegree_C_mul_le _ _).trans (totalDegree_pow_le_of_le _ hWd))).trans ?_
    simp only [max_le_iff]
    omega
  have hRn : coeffNorm1 R ≤ (4 * m + 4) * N ^ (2 * m + 2) := by
    have h₂ : coeffNorm1 (C (2 * ((m + 1 : ℕ) : ℝ)) * W ^ (2 * m + 1) * u) ≤
        2 * ((m + 1 : ℕ) : ℝ) * N ^ (2 * m + 1) * N := by
      refine coeffNorm1_mul_le_of_le ?_ hun
      rw [coeffNorm1_C_mul, abs_of_nonneg hc2]
      exact mul_le_mul_of_nonneg_left (coeffNorm1_pow_le_of_le hWn _) hc2
    have h₃ : coeffNorm1 (C (2 * ((m + 1 : ℕ) : ℝ) - 1) * W ^ (2 * m + 2)) ≤
        (2 * ((m + 1 : ℕ) : ℝ) - 1) * N ^ (2 * m + 2) := by
      rw [coeffNorm1_C_mul, abs_of_nonneg hc1]
      exact mul_le_mul_of_nonneg_left (coeffNorm1_pow_le_of_le hWn _) hc1
    rw [hRdef]
    refine (coeffNorm1_add_le_of_le (coeffNorm1_sub_le_of_le
      (coeffNorm1_pow_le_of_le hun (2 * m + 2)) h₂) h₃).trans_eq ?_
    push_cast
    ring
  have h₁ := of_isSumSq (k := 4 * m + 6) (q := 0) A ((IsSumSq.sq (X a)).mul hRsos)
    ((totalDegree_mul_le_of_le (totalDegree_X_pow a 2).le hRd).trans (by omega))
    ((coeffNorm1_mul_le_of_le (coeffNorm1_X_pow a 2).le hRn).trans_eq (one_mul _))
  have h₂ := ideal (k := 4 * m + 6) (q := 0) ha (-R) (by
    rw [totalDegree_neg]
    have := totalDegree_X_sq_sub_X_le a
    omega)
  refine ((h₁.add h₂).mono_size ?_).congr (by ring)
  rw [coeffNorm1_neg]
  have := mul_le_mul hRn (coeffNorm1_X_sq_sub_X_le a) (coeffNorm1_nonneg _)
    (mul_nonneg (by positivity) (pow_nonneg hN0 _))
  linarith

/-- Bonami's lemma for `s = 2m + 2` copies of `g = f^{≤k}`, times `E[f²]`:
`E[f²] E[g^{2s}] ≤ (2s - 1)^{sk} E[f²] W^{≤k}[f]^s`. -/
private theorem level_bonami (A : System (ι → Bool)) (k m : ℕ) :
    Derives A (4 * m + 6) 0
      (4 * (2 * ((2 * m + 2 : ℕ) : ℝ) - 1) ^ ((2 * m + 2) ^ 2 * k) *
        (2 ^ Fintype.card ι) ^ (4 * m + 4))
      ((C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, X x ^ 2) *
        (C ((2 * ((2 * m + 2 : ℕ) : ℝ) - 1) ^ ((2 * m + 2) * k)) *
            (∑ S with S.card ≤ k, Cube.coeff S ^ 2) ^ (2 * m + 2) -
          C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ y : ι → Bool, (Cube.low k y ^ 2) ^ (2 * m + 2))) := by
  set N : ℝ := 2 ^ Fintype.card ι with hNdef
  have hNpos : 0 < N := by positivity
  set b : ℝ := 2 * ((2 * m + 2 : ℕ) : ℝ) - 1 with hbdef
  have hb1 : 1 ≤ b := by
    simp only [hbdef]
    push_cast
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hB : Derives A (2 * (2 * m + 2)) 0 (4 * b ^ ((2 * m + 2) ^ 2 * k) * N ^ (4 * m + 4))
      (C (b ^ ((2 * m + 2) * k)) * (∑ S with S.card ≤ k, Cube.coeff S ^ 2) ^ (2 * m + 2) -
        C N⁻¹ * ∑ y : ι → Bool, (Cube.low k y ^ 2) ^ (2 * m + 2)) := by
    have h := (bonami (ι := ι) (2 * m + 2) (fun _ ↦ k)).subst
      (fun j : Fin (2 * m + 2) × Finset ι ↦ Cube.coeff j.2) (e := 1)
      (fun j ↦ Cube.totalDegree_coeff_le _) (L := 1) le_rfl (fun j ↦ Cube.coeffNorm1_coeff_le _)
    refine ((h.of_subset (by simp)).mono (by omega) (le_of_eq ?_)).congr ?_
    · simp only [one_pow, one_mul, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have h4 : (4 : ℝ) ^ ((2 * m + 2) * Fintype.card ι) = N ^ (4 * m + 4) := by
        rw [hNdef, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        ring_nf
      rw [h4, hbdef, show (2 * m + 2) * ((2 * m + 2) * k) = (2 * m + 2) ^ 2 * k by ring]
    · simp only [hbdef, hNdef, Cube.low, map_sub, map_mul, map_prod, map_sum, map_pow, aeval_C,
        aeval_X, algebraMap_eq, prod_const, card_univ, Fintype.card_fin, sum_const, smul_eq_mul]
  have hsumX2 : coeffNorm1 (C N⁻¹ * ∑ x : ι → Bool, (X x : MvPolynomial (ι → Bool) ℝ) ^ 2) ≤ 1 := by
    rw [coeffNorm1_C_mul, abs_of_nonneg (inv_nonneg.2 hNpos.le), coeffNorm1_sum_X_sq,
      Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ hNpos.ne']
  have hsumX2d : (C N⁻¹ * ∑ x : ι → Bool, (X x : MvPolynomial (ι → Bool) ℝ) ^ 2).totalDegree ≤ 2 :=
    (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le fun x _ ↦ (totalDegree_X_pow _ _).le)
  exact (hB.mul_left ((isSumSq_C (inv_nonneg.2 hNpos.le)).mul
    (IsSumSq.sum_sq _ _))).mono (by omega)
    (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg (zero_le_one.trans hb1) _)) (pow_nonneg hNpos.le _)) hsumX2)

/-- Cauchy–Schwarz: `(∑ₓ f(x)²)(∑ₓ g(x)^{2s}) ≥ (∑ₓ f(x) g(x)^s)²` for `g = f^{≤k}` and
`s = 2m + 2`. -/
private theorem level_cauchy_schwarz (A : System (ι → Bool)) (k m : ℕ) :
    Derives A (4 * m + 6) 0 (2 * (2 ^ Fintype.card ι) ^ (4 * m + 6))
      ((∑ x : ι → Bool, X x ^ 2) * (∑ x : ι → Bool, (Cube.low k x ^ (2 * m + 2)) ^ 2) -
        (∑ x : ι → Bool, X x * Cube.low k x ^ (2 * m + 2)) ^ 2) := by
  set N : ℝ := 2 ^ Fintype.card ι with hNdef
  have hcard : ((univ : Finset (ι → Bool)).card : ℝ) = N := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  have hgd := Cube.totalDegree_low_le (ι := ι) k
  have hgn : ∀ x, coeffNorm1 (Cube.low k x) ≤ N := Cube.coeffNorm1_low_le k
  have h2d : ∀ x : ι → Bool, (X x * Cube.low k x ^ (2 * m + 2)).totalDegree ≤ 2 * m + 3 :=
    fun x ↦ (totalDegree_mul_le_of_le (totalDegree_X x).le
      (totalDegree_pow_le_of_le _ (hgd x))).trans (by omega)
  have h2n : ∀ x, coeffNorm1 (X x * Cube.low k x ^ (2 * m + 2)) ≤ N ^ (2 * m + 2) := fun x ↦ by
    rw [coeffNorm1_X_mul]
    exact coeffNorm1_pow_le_of_le (hgn x) _
  refine of_isSumSq A (isSumSq_lagrange univ (fun x ↦ X x) fun x ↦ Cube.low k x ^ (2 * m + 2))
    ?_ ?_
  · have h1 : (∑ x : ι → Bool, (Cube.low k x ^ (2 * m + 2)) ^ 2).totalDegree ≤ 4 * m + 4 :=
      totalDegree_finsetSum_le fun x _ ↦ (totalDegree_pow_le_of_le 2
        (totalDegree_pow_le_of_le (2 * m + 2) (hgd x))).trans (by omega)
    have h3 : (∑ x : ι → Bool, (X x : MvPolynomial (ι → Bool) ℝ) ^ 2).totalDegree ≤ 2 :=
      totalDegree_finsetSum_le fun x _ ↦ (totalDegree_X_pow _ _).le
    refine (totalDegree_sub_le_of_le (totalDegree_mul_le_of_le h3 h1)
      (totalDegree_pow_le_of_le 2 (totalDegree_finsetSum_le fun x _ ↦ h2d x))).trans ?_
    simp only [max_le_iff]
    omega
  · have h1 : coeffNorm1 (∑ x : ι → Bool, (Cube.low k x ^ (2 * m + 2)) ^ 2) ≤ N ^ (4 * m + 5) := by
      refine (coeffNorm1_sum_le_card_mul _ _ fun x _ ↦ coeffNorm1_pow_le_of_le
        (coeffNorm1_pow_le_of_le (hgn x) (2 * m + 2)) 2).trans_eq ?_
      rw [hcard]
      ring
    have h2 : coeffNorm1 (∑ x : ι → Bool, X x * Cube.low k x ^ (2 * m + 2)) ≤ N ^ (2 * m + 3) :=
      (coeffNorm1_sum_le_card_mul _ _ fun x _ ↦ h2n x).trans_eq (by rw [hcard]; ring)
    have h3 : coeffNorm1 (∑ x : ι → Bool, (X x : MvPolynomial (ι → Bool) ℝ) ^ 2) ≤ N :=
      (coeffNorm1_sum_X_sq.trans (by rw [← card_univ, hcard])).le
    exact (coeffNorm1_sub_le_of_le (coeffNorm1_mul_le_of_le h3 h1)
      (coeffNorm1_pow_le_of_le h2 2)).trans_eq (by ring)

/-- The equalities, times `-M W^{≤k}[f]^s / 2^n` for `s = 2m + 2` and `M ≥ 0`. -/
private theorem level_ideal (k m : ℕ) {M : ℝ} (hM0 : 0 ≤ M) :
    Derives (booleanSystem (univ : Finset (ι → Bool)) id) (4 * m + 6) 0
      (2 * M * (2 ^ Fintype.card ι) ^ (2 * m + 2))
      (∑ x : ι → Bool, -(C (M * (2 ^ Fintype.card ι : ℝ)⁻¹) *
        (∑ S with S.card ≤ k, Cube.coeff S ^ 2) ^ (2 * m + 2)) * (X x ^ 2 - X x)) := by
  set N : ℝ := 2 ^ Fintype.card ι with hNdef
  have hNpos : 0 < N := by positivity
  set W : MvPolynomial (ι → Bool) ℝ := ∑ S with S.card ≤ k, Cube.coeff S ^ 2
  have hWd : W.totalDegree ≤ 2 := Cube.totalDegree_sum_coeff_sq_le _
  have hWn : coeffNorm1 W ≤ N := Cube.coeffNorm1_sum_coeff_sq_le _
  have hcard : ((univ : Finset (ι → Bool)).card : ℝ) = N := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  have hA : ∀ x : ι → Bool, (X x ^ 2 - X x) ∈ (booleanSystem (univ : Finset (ι → Bool)) id).eq :=
    fun x ↦ X_sq_sub_X_mem_booleanSystem (mem_univ x)
  have hc : 0 ≤ M * N⁻¹ := mul_nonneg hM0 (inv_nonneg.2 hNpos.le)
  have h := sum (univ : Finset (ι → Bool)) fun x _ ↦
    ideal (k := 4 * m + 6) (q := 0) (hA x) (-(C (M * N⁻¹) * W ^ (2 * m + 2))) (by
      rw [totalDegree_neg]
      have := (totalDegree_C_mul_le (M * N⁻¹) _).trans (totalDegree_pow_le_of_le (2 * m + 2) hWd)
      have := totalDegree_X_sq_sub_X_le x
      omega)
  refine h.mono_size ((sum_le_card_nsmul _ _ (M * N⁻¹ * N ^ (2 * m + 2) * 2)
    fun x _ ↦ ?_).trans_eq ?_)
  · rw [coeffNorm1_neg, coeffNorm1_C_mul, abs_of_nonneg hc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (coeffNorm1_pow_le_of_le hWn _) hc)
      (coeffNorm1_X_sq_sub_X_le x) (coeffNorm1_nonneg _)
      (mul_nonneg hc (pow_nonneg hNpos.le _))
  · rw [nsmul_eq_mul, hcard]
    field_simp

/-- The completed square `(B - M μ^s)² / M` for `B = E[f g^s]`, `g = f^{≤k}`, `s = 2m + 2`, and
`M ≥ 1`. -/
private theorem level_square (A : System (ι → Bool)) (k m : ℕ) {M : ℝ} (hM1 : 1 ≤ M) :
    Derives A (4 * m + 6) 0 (4 * M * (2 ^ Fintype.card ι) ^ (4 * m + 4))
      (C M⁻¹ * (C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x, X x * Cube.low k x ^ (2 * m + 2) -
        C M * Cube.coeff ∅ ^ (2 * m + 2)) ^ 2) := by
  set N : ℝ := 2 ^ Fintype.card ι with hNdef
  have hN1 : 1 ≤ N := one_le_pow₀ one_le_two
  have hNpos : 0 < N := by positivity
  have hM0 : 0 < M := by linarith
  have hcard : ((univ : Finset (ι → Bool)).card : ℝ) = N := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  have hgd := Cube.totalDegree_low_le (ι := ι) k
  have hgn : ∀ x, coeffNorm1 (Cube.low k x) ≤ N := Cube.coeffNorm1_low_le k
  set B : MvPolynomial (ι → Bool) ℝ := C N⁻¹ * ∑ x : ι → Bool, X x * Cube.low k x ^ (2 * m + 2) -
    C M * Cube.coeff ∅ ^ (2 * m + 2) with hBdef
  have hBd : B.totalDegree ≤ 2 * m + 3 := by
    rw [hBdef]
    refine (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans
      (totalDegree_finsetSum_le fun x _ ↦ (totalDegree_mul_le_of_le (totalDegree_X x).le
        (totalDegree_pow_le_of_le _ (hgd x))).trans (by omega)))
      ((totalDegree_C_mul_le _ _).trans ((totalDegree_pow_le_of_le _
        (Cube.totalDegree_coeff_le ∅)).trans (by omega)))).trans_eq (max_self _)
  have hBn : coeffNorm1 B ≤ 2 * M * N ^ (2 * m + 2) := by
    have h1 : coeffNorm1 (C N⁻¹ * ∑ x : ι → Bool, X x * Cube.low k x ^ (2 * m + 2)) ≤
        N ^ (2 * m + 2) := by
      rw [coeffNorm1_C_mul, abs_of_nonneg (inv_nonneg.2 hNpos.le)]
      have : coeffNorm1 (∑ x : ι → Bool, X x * Cube.low k x ^ (2 * m + 2)) ≤ N * N ^ (2 * m + 2) :=
        (coeffNorm1_sum_le_card_mul _ _ fun x _ ↦ by
          rw [coeffNorm1_X_mul]
          exact coeffNorm1_pow_le_of_le (hgn x) _).trans_eq (by rw [hcard])
      calc N⁻¹ * coeffNorm1 (∑ x : ι → Bool, X x * Cube.low k x ^ (2 * m + 2))
          ≤ N⁻¹ * (N * N ^ (2 * m + 2)) := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hNpos.le)
        _ = N ^ (2 * m + 2) := by field_simp
    have h2 : coeffNorm1 (C M * Cube.coeff ∅ ^ (2 * m + 2) : MvPolynomial (ι → Bool) ℝ) ≤ M := by
      rw [coeffNorm1_C_mul, abs_of_nonneg hM0.le]
      exact mul_le_of_le_one_right hM0.le ((coeffNorm1_pow_le_of_le
        (Cube.coeffNorm1_coeff_le ∅) _).trans_eq (one_pow _))
    have hNp : 1 ≤ N ^ (2 * m + 2) := one_le_pow₀ hN1
    rw [hBdef]
    refine (coeffNorm1_sub_le_of_le h1 h2).trans ?_
    linarith [mul_le_mul_of_nonneg_left hNp hM0.le,
      mul_le_mul_of_nonneg_right hM1 (zero_le_one.trans hNp)]
  refine of_isSumSq A ((isSumSq_C (inv_nonneg.2 hM0.le)).mul (IsSumSq.sq B)) ?_ ?_
  · exact (totalDegree_C_mul_le _ _).trans ((totalDegree_pow_le_of_le 2 hBd).trans (by omega))
  · rw [coeffNorm1_C_mul, abs_of_nonneg (inv_nonneg.2 hM0.le)]
    calc M⁻¹ * coeffNorm1 (B ^ 2) ≤ M⁻¹ * (2 * M * N ^ (2 * m + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (coeffNorm1_pow_le_of_le hBn 2) (inv_nonneg.2 hM0.le)
      _ = 4 * M * N ^ (4 * m + 4) := by
          field_simp
          ring

/-- The size of `level_inequality`, for `s = 2m + 2`. -/
private theorem level_size_le (m : ℕ) {N M E : ℝ} (hN1 : 1 ≤ N) (hM1 : 1 ≤ M) (hME : M ≤ E) :
    2 * (N⁻¹ * (N * (3 * ((4 * m + 4) * N ^ (2 * m + 2))))) +
        M⁻¹ * (N⁻¹ ^ 2 * (2 * N ^ (4 * m + 6)) + 4 * E * N ^ (4 * m + 4) +
          2 * M * N ^ (2 * m + 2)) + 4 * M * N ^ (4 * m + 4) ≤
      20 * ((2 * m + 2 : ℕ) : ℝ) * E * N ^ (4 * m + 4) := by
  have hNpos : 0 < N := by linarith
  have hM0 : 0 < M := by linarith
  have hE1 : 1 ≤ E := hM1.trans hME
  set Q : ℝ := N ^ (4 * m + 4) with hQ
  have hP : N ^ (2 * m + 2) ≤ Q := pow_le_pow_right₀ hN1 (by omega)
  have hQ0 : 0 ≤ Q := by positivity
  have e1 : N⁻¹ ^ 2 * (2 * N ^ (4 * m + 6)) = 2 * Q := by
    rw [hQ, show 4 * m + 6 = 4 * m + 4 + 2 by ring, pow_add]
    field_simp
  have e2 : 2 * (N⁻¹ * (N * (3 * ((4 * (m : ℝ) + 4) * N ^ (2 * m + 2))))) =
      6 * (4 * (m : ℝ) + 4) * N ^ (2 * m + 2) := by
    field_simp
    ring
  have e3 : M⁻¹ * (2 * Q + 4 * E * Q + 2 * M * N ^ (2 * m + 2)) =
      M⁻¹ * (2 * Q + 4 * E * Q) + 2 * N ^ (2 * m + 2) := by
    field_simp
  rw [e1, e2, e3]
  have hEQ : Q ≤ E * Q := le_mul_of_one_le_left hQ0 hE1
  have t1 : M⁻¹ * (2 * Q + 4 * E * Q) ≤ 2 * Q + 4 * E * Q :=
    mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hM1)
  have t2 : 6 * (4 * (m : ℝ) + 4) * N ^ (2 * m + 2) ≤ 6 * (4 * (m : ℝ) + 4) * (E * Q) :=
    mul_le_mul_of_nonneg_left (hP.trans hEQ) (by positivity)
  have t3 : M * Q ≤ E * Q := mul_le_mul_of_nonneg_right hME hQ0
  have t4 : 0 ≤ (16 * (m : ℝ) + 4) * (E * Q) := by positivity
  push_cast
  linarith

/-- **The level-`k` inequality** `μ W^{≤k}[f]^s ≤ (2s - 1)^{sk} μ^{2s}`, for a function `f` with
values in `{0, 1}` on the hypercube `ι → Bool`, given by its truth table `f(x) = X x`, with
`μ = E[f] = f̂(∅)` and `W^{≤k}[f] = ∑_{|S| ≤ k} f̂(S)²`, every `k`, and every even `s ≥ 2`: from the
equalities `f(x)² = f(x)`, in degree `2s + 2`, with no hypotheses in any term of the proof, and size
`20 s (2s - 1)^{s²k} 4^{sn}`, `n = |ι|`.

No SoS source found; classical, see [ODo14, §9.5]. -/
theorem level_inequality (k : ℕ) {s : ℕ} (hs : Even s) (hs0 : s ≠ 0) :
    Derives (booleanSystem (univ : Finset (ι → Bool)) id) (2 * s + 2) 0
      (20 * (s : ℝ) * (2 * s - 1) ^ (s ^ 2 * k) * 4 ^ (s * Fintype.card ι))
      (C ((2 * s - 1 : ℝ) ^ (s * k)) * Cube.coeff ∅ ^ (2 * s) -
        Cube.coeff ∅ * (∑ S with S.card ≤ k, Cube.coeff S ^ 2) ^ s) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = 2 * m + 2 := ⟨s / 2 - 1, by obtain ⟨r, hr⟩ := hs; omega⟩
  set A : System (ι → Bool) := booleanSystem univ id with hAdef
  set n := Fintype.card ι with hndef
  set N : ℝ := 2 ^ n with hNdef
  have hN1 : 1 ≤ N := one_le_pow₀ one_le_two
  have hNpos : 0 < N := by positivity
  set R := MvPolynomial (ι → Bool) ℝ
  set W : R := ∑ S with S.card ≤ k, Cube.coeff S ^ 2 with hWdef
  set μ : R := Cube.coeff ∅ with hμdef
  set g : (ι → Bool) → R := Cube.low k with hgdef
  set b : ℝ := 2 * ((2 * m + 2 : ℕ) : ℝ) - 1 with hbdef
  have hb1 : 1 ≤ b := by
    simp only [hbdef]
    push_cast
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set M : ℝ := b ^ ((2 * m + 2) * k) with hMdef
  have hM1 : 1 ≤ M := one_le_pow₀ hb1
  have hM0 : 0 < M := by linarith
  set E : ℝ := b ^ ((2 * m + 2) ^ 2 * k) with hEdef
  have hME : M ≤ E := pow_le_pow_right₀ hb1 (Nat.mul_le_mul_right k (by nlinarith))
  have hA : ∀ x : ι → Bool, (X x ^ 2 - X x) ∈ A.eq := fun x ↦
    X_sq_sub_X_mem_booleanSystem (v := id) (mem_univ x)
  have hcard : ((univ : Finset (ι → Bool)).card : ℝ) = N := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  have hX : ∑ x : ι → Bool, (X x : R) = C N * μ := Cube.sum_X_eq_coeff_empty
  have hXg : ∑ x, X x * g x = C N * W := Cube.sum_X_mul_low k
  -- Young: `f(x) R(μ g(x), W) ≥ 0` at every point.
  set Rx : (ι → Bool) → R := fun x ↦ (μ * g x) ^ (2 * m + 2) -
    C (2 * ((m + 1 : ℕ) : ℝ)) * W ^ (2 * m + 1) * (μ * g x) +
    C (2 * ((m + 1 : ℕ) : ℝ) - 1) * W ^ (2 * m + 2) with hRxdef
  have hJ : Derives A (4 * m + 6) 0 (N⁻¹ * ∑ _x : ι → Bool, 3 * ((4 * m + 4) * N ^ (2 * m + 2)))
      (C N⁻¹ * ∑ x, X x * Rx x) :=
    (sum univ fun x _ ↦ young_point (hA x) m
      (totalDegree_mul_le_of_le (Cube.totalDegree_coeff_le ∅) (Cube.totalDegree_low_le k x))
      (Cube.totalDegree_sum_coeff_sq_le (fun S ↦ S.card ≤ k))
      ((coeffNorm1_mul_le_of_le (Cube.coeffNorm1_coeff_le ∅)
        (Cube.coeffNorm1_low_le k x)).trans_eq (one_mul _))
      (Cube.coeffNorm1_sum_coeff_sq_le (fun S ↦ S.card ≤ k))).C_mul (by positivity)
  -- Cauchy–Schwarz and Bonami's lemma for `s` copies of `g`, and the equalities:
  -- `H = M μ W^s - B² = (E[f²] E[g^{2s}] - B²) + E[f²] (M W^s - E[g^{2s}]) - M W^s E[f² - f]`.
  have hLag : Derives A (4 * m + 6) 0 (2 * N ^ (4 * m + 6))
      ((∑ x : ι → Bool, (X x : R) ^ 2) * (∑ x, (g x ^ (2 * m + 2)) ^ 2) -
        (∑ x, X x * g x ^ (2 * m + 2)) ^ 2) := level_cauchy_schwarz A k m
  have hEB : Derives A (4 * m + 6) 0 (4 * E * N ^ (4 * m + 4))
      ((C N⁻¹ * ∑ x : ι → Bool, (X x : R) ^ 2) *
        (C M * W ^ (2 * m + 2) - C N⁻¹ * ∑ y, (g y ^ 2) ^ (2 * m + 2))) := level_bonami A k m
  have hId : Derives A (4 * m + 6) 0 (2 * M * N ^ (2 * m + 2))
      (∑ x : ι → Bool, -(C (M * N⁻¹) * W ^ (2 * m + 2)) * (X x ^ 2 - X x)) :=
    level_ideal k m hM0.le
  have hH := ((hLag.C_mul (c := N⁻¹ ^ 2) (by positivity)).add hEB).add hId
  -- The square.
  have hSq : Derives A (4 * m + 6) 0 (4 * M * N ^ (4 * m + 4))
      (C M⁻¹ * (C N⁻¹ * ∑ x, X x * g x ^ (2 * m + 2) - C M * μ ^ (2 * m + 2)) ^ 2) :=
    level_square A k m hM1
  -- Together: `M μ^{2s} - μ W^s = 2 J + H/M + (B - M μ^s)²/M`.
  refine ((hJ.C_mul (by norm_num : (0 : ℝ) ≤ 2)).add (hH.C_mul (inv_nonneg.2 hM0.le))
    |>.add hSq |>.mono (by omega) ?_ |>.congr ?_)
  · have h4 : (4 : ℝ) ^ ((2 * m + 2) * n) = N ^ (4 * m + 4) := by
      rw [hNdef, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      ring_nf
    rw [h4, sum_const, nsmul_eq_mul, hcard]
    exact level_size_le m hN1 hM1 hME
  · have hJsum : ∑ x, X x * Rx x = μ ^ (2 * m + 2) * ∑ x, X x * g x ^ (2 * m + 2) -
        C (2 * ((m + 1 : ℕ) : ℝ)) * W ^ (2 * m + 1) * μ * (∑ x, X x * g x) +
        C (2 * ((m + 1 : ℕ) : ℝ) - 1) * W ^ (2 * m + 2) * ∑ x : ι → Bool, (X x : R) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ ↦ by simp only [Rx]; ring
    have hIdsum : ∑ x : ι → Bool, -(C (M * N⁻¹) * W ^ (2 * m + 2)) * (X x ^ 2 - X x : R) =
        -(C (M * N⁻¹) * W ^ (2 * m + 2)) * (∑ x : ι → Bool, (X x : R) ^ 2 - ∑ x, X x) := by
      rw [← mul_sum, sum_sub_distrib]
    have hgg : ∑ y, (g y ^ 2) ^ (2 * m + 2) = ∑ y, (g y ^ (2 * m + 2)) ^ 2 :=
      sum_congr rfl fun y _ ↦ by ring
    have k1 : (C N⁻¹ : R) * C N = 1 := by rw [← C_mul, inv_mul_cancel₀ hNpos.ne', C_1]
    have k2 : (C M⁻¹ : R) * C M = 1 := by rw [← C_mul, inv_mul_cancel₀ hM0.ne', C_1]
    rw [hJsum, hIdsum, hgg, hX, hXg]
    simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, map_natCast]
    linear_combination (W ^ (2 * m + 2) * μ * (C M⁻¹ * C M - 2)) * k1 +
      (W ^ (2 * m + 2) * μ - 2 * C N⁻¹ * μ ^ (2 * m + 2) * ∑ x, X x * g x ^ (2 * m + 2) +
        C M * μ ^ (2 * (2 * m + 2))) * k2

/-! ### Chang's lemma -/

/-- `Stab_{-ρ}[f] ≥ 0` modulo `f(x)² = f(x)`, for `0 ≤ ρ ≤ 1`: it is
`E_{x,y}[K(x, y) f(x) f(y)]` for the nonnegative kernel `K(x, y) = ∏ᵢ (1 - ρ (-1)^{xᵢ} (-1)^{yᵢ})`,
in degree `4` and size `5 · 2^n`. -/
private theorem stab_neg_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Derives (booleanSystem (univ : Finset (ι → Bool)) id) 4 0 (5 * 2 ^ Fintype.card ι)
      (Cube.stab (-ρ)) := by
  set A : System (ι → Bool) := booleanSystem univ id with hAdef
  set N : ℝ := 2 ^ Fintype.card ι with hNdef
  have hNpos : 0 < N := by positivity
  set R := MvPolynomial (ι → Bool) ℝ
  have hA : ∀ x : ι → Bool, (X x ^ 2 - X x) ∈ A.eq := fun x ↦
    X_sq_sub_X_mem_booleanSystem (v := id) (mem_univ x)
  have hcard : ((univ : Finset (ι → Bool)).card : ℝ) = N := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  set K : (ι → Bool) → (ι → Bool) → ℝ := fun x y ↦
    ∏ i, (1 + -ρ * (Cube.sgn (x i) * Cube.sgn (y i))) with hKdef
  have hsgn : ∀ b c : Bool, Cube.sgn b * Cube.sgn c = 1 ∨ Cube.sgn b * Cube.sgn c = -1 := by
    intro b c
    cases b <;> cases c <;> simp [Cube.sgn]
  have hK0 : ∀ x y, 0 ≤ K x y := fun x y ↦ prod_nonneg fun i _ ↦ by
    rcases hsgn (x i) (y i) with h | h <;> rw [h] <;> linarith
  have hKN : ∀ x y, K x y ≤ N := fun x y ↦ by
    calc K x y ≤ ∏ _i : ι, (2 : ℝ) := prod_le_prod₀ (fun i _ ↦ by
          rcases hsgn (x i) (y i) with h | h <;> rw [h] <;> linarith)
          (fun i _ ↦ by rcases hsgn (x i) (y i) with h | h <;> rw [h] <;> linarith)
      _ = N := by rw [prod_const, card_univ]
  have hKexp : ∀ x y, K x y = ∑ S : Finset ι, (-ρ) ^ S.card * (Cube.chi S x * Cube.chi S y) :=
    fun x y ↦ by
      simp only [hKdef]
      rw [prod_one_add, powerset_univ]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [prod_mul_distrib, prod_const, prod_mul_distrib]
      rfl
  have hStab : Derives A 4 0 (5 * N)
      (∑ x, ∑ y, C (N⁻¹ ^ 2 * K x y) * (X x * X y * 1 : R)) := by
    have h := sum (univ : Finset (ι → Bool)) fun x _ ↦ sum (univ : Finset (ι → Bool)) fun y _ ↦
      (mul_mul_of_mem (hA x) (hA y) (IsSumSq.one : IsSumSq (1 : R))).C_mul
        (c := N⁻¹ ^ 2 * K x y) (mul_nonneg (by positivity) (hK0 x y))
    refine h.mono (by simp) ?_
    have hterm : ∀ x ∈ (univ : Finset (ι → Bool)), ∀ y ∈ (univ : Finset (ι → Bool)),
        N⁻¹ ^ 2 * K x y * (5 * coeffNorm1 (1 : R)) ≤ N⁻¹ ^ 2 * N * 5 := fun x _ y _ ↦ by
      rw [coeffNorm1_one, mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKN x y) (by positivity))
        (by norm_num)
    refine (sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦ hterm x hx y hy).trans (le_of_eq ?_)
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
    field_simp
  have hS : ∀ S : Finset ι, C ((-ρ) ^ S.card) * (Cube.coeff S : R) ^ 2 =
      ∑ x : ι → Bool, ∑ y : ι → Bool,
        C (N⁻¹ ^ 2 * ((-ρ) ^ S.card * (Cube.chi S x * Cube.chi S y))) * (X x * X y * 1 : R) :=
    fun S ↦ by
      have hc : (Cube.coeff S : R) = C N⁻¹ * ∑ x, C (Cube.chi S x) * X x := rfl
      rw [hc, mul_pow, sq (∑ x, _), sum_mul_sum]
      simp only [mul_sum]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      simp only [map_mul, map_pow]
      ring
  have hKid : Cube.stab (-ρ) = ∑ x, ∑ y, C (N⁻¹ ^ 2 * K x y) * (X x * X y * 1 : R) := by
    rw [Cube.stab]
    simp_rw [hS]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← sum_mul, ← map_sum, ← mul_sum, hKexp x y]
  exact hStab.congr hKid.symm

/-- Coefficientwise, modulo `f(x)² = f(x)`, for `0 < ρ ≤ 1`:
`Stab_{-ρ}[f] ≤ (1 - ρ²) μ² + ρ² μ - (ρ + ρ²) W^{=1}[f]`, `W^{=1}[f] = ∑_{|S| = 1} f̂(S)²`, in
degree `4` and size `2 · 2^n + 2`. -/
private theorem stab_neg_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Derives (booleanSystem (univ : Finset (ι → Bool)) id) 4 0 (2 * 2 ^ Fintype.card ι + 2)
      (C (1 - ρ ^ 2) * Cube.coeff ∅ ^ 2 + C (ρ ^ 2) * Cube.coeff ∅ -
        C (ρ + ρ ^ 2) * ∑ S with S.card = 1, Cube.coeff S ^ 2 - Cube.stab (-ρ)) := by
  set A : System (ι → Bool) := booleanSystem univ id with hAdef
  set N : ℝ := 2 ^ Fintype.card ι with hNdef
  have hNpos : 0 < N := by positivity
  set R := MvPolynomial (ι → Bool) ℝ
  set μ : R := Cube.coeff ∅ with hμdef
  set W1 : R := ∑ S with S.card = 1, Cube.coeff S ^ 2 with hW1def
  have hA : ∀ x : ι → Bool, (X x ^ 2 - X x) ∈ A.eq := fun x ↦
    X_sq_sub_X_mem_booleanSystem (v := id) (mem_univ x)
  have hcard : ((univ : Finset (ι → Bool)).card : ℝ) = N := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  have hX : ∑ x : ι → Bool, (X x : R) = C N * μ := Cube.sum_X_eq_coeff_empty
  have hpars : ∑ S : Finset ι, (Cube.coeff S : R) ^ 2 = C N⁻¹ * ∑ x : ι → Bool, (X x : R) ^ 2 :=
    Cube.sum_coeff_sq
  have k1 : (C N⁻¹ : R) * C N = 1 := by rw [← C_mul, inv_mul_cancel₀ hNpos.ne', C_1]
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  set w : Finset ι → ℝ := fun S ↦ if 2 ≤ S.card then ρ ^ 2 - (-ρ) ^ S.card else 0 with hwdef
  have hw : ∀ S, 0 ≤ w S ∧ w S ≤ 2 := fun S ↦ by
    simp only [hwdef]
    split_ifs with h2
    · have hp : ρ ^ S.card ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0.le hρ1 h2
      have ha : |(-ρ) ^ S.card| = ρ ^ S.card := by rw [abs_pow, abs_neg, abs_of_pos hρ0]
      have hb := le_abs_self ((-ρ) ^ S.card)
      have hc := neg_abs_le ((-ρ) ^ S.card)
      constructor <;> linarith
    · norm_num
  have hsos : Derives A 4 0 (N * 2) (∑ S, C (w S) * Cube.coeff S ^ 2) :=
    sum_C_mul_coeff_sq A (by norm_num) 0 hw
  -- The equalities, times `-ρ² / 2^n`.
  have hid : Derives A 4 0 (2 * ρ ^ 2)
      (C (-ρ ^ 2 * N⁻¹) * ∑ x : ι → Bool, (X x ^ 2 - X x : R)) := by
    have hc : |-ρ ^ 2 * N⁻¹| = ρ ^ 2 * N⁻¹ := by
      rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    have h := sum (univ : Finset (ι → Bool)) fun x _ ↦ ideal (k := 4) (q := 0) (hA x)
      (C (-ρ ^ 2 * N⁻¹)) (by rw [totalDegree_C]; have := totalDegree_X_sq_sub_X_le x; omega)
    refine (h.mono_size ((sum_le_card_nsmul _ _ (ρ ^ 2 * N⁻¹ * 2) fun x _ ↦ ?_).trans_eq ?_)).congr
      (mul_sum _ _ _).symm
    · rw [coeffNorm1_C, hc]
      exact mul_le_mul_of_nonneg_left (coeffNorm1_X_sq_sub_X_le x) (by positivity)
    · rw [nsmul_eq_mul, hcard]
      field_simp
  refine ((hsos.add hid).mono_size (by linarith)).congr ?_
  have hper : ∀ S : Finset ι, C (w S) * (Cube.coeff S : R) ^ 2 =
      C (if S = ∅ then 1 - ρ ^ 2 else 0) * Cube.coeff S ^ 2 -
        C (if S.card = 1 then ρ + ρ ^ 2 else 0) * Cube.coeff S ^ 2 -
        C ((-ρ) ^ S.card) * Cube.coeff S ^ 2 + C (ρ ^ 2) * Cube.coeff S ^ 2 := fun S ↦ by
    by_cases h0 : S = ∅
    · subst h0
      simp only [hwdef, card_empty, ↓reduceIte, pow_zero]
      simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte, map_zero, map_sub, map_one,
        map_pow, zero_mul, show ¬ ((0 : ℕ) = 1) by omega]
      ring
    · have hc : S.card ≠ 0 := fun h ↦ h0 (card_eq_zero.1 h)
      by_cases h1' : S.card = 1
      · simp only [hwdef, h1', h0, ↓reduceIte, show ¬ (2 ≤ 1) by omega, map_zero,
          pow_one, map_add, map_pow, map_neg]
        ring
      · have h2 : 2 ≤ S.card := by omega
        simp only [hwdef, h2, h0, h1', ↓reduceIte, map_zero, map_sub, map_pow]
        ring
  have hsum : ∑ S : Finset ι, C (w S) * (Cube.coeff S : R) ^ 2 =
      C (1 - ρ ^ 2) * μ ^ 2 - C (ρ + ρ ^ 2) * W1 - Cube.stab (-ρ) +
        C (ρ ^ 2) * ∑ S : Finset ι, Cube.coeff S ^ 2 := by
    rw [sum_congr rfl fun S _ ↦ hper S, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      Cube.stab, hW1def, hμdef, mul_sum, mul_sum, sum_filter]
    congr 2
    simp only [apply_ite C, map_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ,
      ↓reduceIte]
  rw [hsum, sum_sub_distrib, hX, hpars]
  simp only [map_mul, map_neg, map_pow]
  linear_combination (C ρ ^ 2 * μ) * k1

/-- **Chang's lemma** `W^{≤1}[f] ≤ μ²/ρ + ρ μ/(1 + ρ)`, for a function `f` with values in `{0, 1}`
on the hypercube `ι → Bool`, given by its truth table `f(x) = X x`, with `μ = E[f] = f̂(∅)` and
`W^{≤1}[f] = ∑_{|S| ≤ 1} f̂(S)²`, and every real `0 < ρ ≤ 1`: from the equalities `f(x)² = f(x)`,
in degree `4`, with no hypotheses in any term of the proof, and size `9 · 2^n / ρ`, `n = |ι|`. For a
function
with values in `{0, 1}` and mean `α > 0`, `ρ = α^{1/2}` gives `W^{≤1}[f] ≤ 2 α^{3/2}`.

No SoS source found; classical [Cha02] (the bound `O(α² log(1/α))`), see [ODo14, §5.4]; here the
weaker bound `2α^{3/2}`, in degree `4`. -/
theorem chang {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Derives (booleanSystem (univ : Finset (ι → Bool)) id) 4 0
      (9 * 2 ^ Fintype.card ι / ρ)
      (C ρ⁻¹ * Cube.coeff ∅ ^ 2 + C (ρ / (1 + ρ)) * Cube.coeff ∅ -
        ∑ S with S.card ≤ 1, Cube.coeff S ^ 2) := by
  set N : ℝ := 2 ^ Fintype.card ι with hNdef
  have hN1 : 1 ≤ N := one_le_pow₀ one_le_two
  set R := MvPolynomial (ι → Bool) ℝ
  set μ : R := Cube.coeff ∅ with hμdef
  set W1 : R := ∑ S with S.card = 1, Cube.coeff S ^ 2 with hW1def
  have hP : Derives (booleanSystem (univ : Finset (ι → Bool)) id) 4 0 (5 * N + (2 * N + 2))
      (C (1 - ρ ^ 2) * μ ^ 2 + C (ρ ^ 2) * μ - C (ρ + ρ ^ 2) * W1) :=
    ((stab_neg_nonneg hρ0.le hρ1).add (stab_neg_le hρ0 hρ1)).congr (by ring)
  -- Dividing by `ρ (1 + ρ)`.
  have hsplit : ∑ S with S.card ≤ 1, (Cube.coeff S : R) ^ 2 = μ ^ 2 + W1 := by
    have h : ∀ S : Finset ι, (if S.card ≤ 1 then Cube.coeff S ^ 2 else 0 : R) =
        (if S = ∅ then Cube.coeff S ^ 2 else 0) +
          (if S.card = 1 then Cube.coeff S ^ 2 else 0) := fun S ↦ by
      by_cases h0 : S = ∅
      · subst h0
        simp
      · have hc : S.card ≠ 0 := fun h ↦ h0 (card_eq_zero.1 h)
        by_cases h1' : S.card = 1
        · simp [h0, h1']
        · have : ¬ S.card ≤ 1 := by omega
          simp [h0, h1', this]
    rw [sum_filter, sum_congr rfl fun S _ ↦ h S, sum_add_distrib, hW1def, sum_filter, hμdef]
    simp
  have ha : 0 ≤ (ρ * (1 + ρ))⁻¹ := by positivity
  refine ((hP.C_mul ha).mono_size ?_).congr ?_
  · have hat : (ρ * (1 + ρ))⁻¹ ≤ ρ⁻¹ :=
      inv_anti₀ hρ0 (le_mul_of_one_le_right hρ0.le (by linarith))
    have hZ : 5 * N + (2 * N + 2) ≤ 9 * N := by linarith
    calc (ρ * (1 + ρ))⁻¹ * (5 * N + (2 * N + 2)) ≤ ρ⁻¹ * (9 * N) :=
          mul_le_mul hat hZ (by positivity) (inv_nonneg.2 hρ0.le)
      _ = 9 * N / ρ := by rw [div_eq_inv_mul]
  · have g1 : C (ρ * (1 + ρ))⁻¹ * C (1 - ρ ^ 2) = C ρ⁻¹ - (1 : R) := by
      rw [← C_mul, show (ρ * (1 + ρ))⁻¹ * (1 - ρ ^ 2) = ρ⁻¹ - 1 by field_simp; ring, map_sub,
        map_one]
    have g2 : C (ρ * (1 + ρ))⁻¹ * C (ρ ^ 2) = (C (ρ / (1 + ρ)) : R) := by
      rw [← C_mul]
      congr 1
      field_simp
    have g3 : C (ρ * (1 + ρ))⁻¹ * C (ρ + ρ ^ 2) = (1 : R) := by
      rw [← C_mul, show (ρ * (1 + ρ))⁻¹ * (ρ + ρ ^ 2) = 1 by field_simp, C_1]
    rw [hsplit]
    linear_combination μ ^ 2 * g1 + μ * g2 - W1 * g3

end Derives

end SoS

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

public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Local
public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Counting
public import LeanPool.SumOfSquares.Toolkit.Distributions.ProductBonami.Tensor

/-!
# Bonami's lemma for product measures

Let `X = (Xᵢ)_{i ∈ ι}` have independent coordinates with moments `E[Xᵢ^r] = m i r`
(`SoS.indepExpect`), `m i 0 = 1`, positive up to degree `s` (`SoS.IsPosMoment`). For `s`
multilinear `F_j(x) = ∑_S F_{j,S} ∏_{i ∈ S} xᵢ` with coefficients in `ℝ[a]` and
`W_c(F) = ∑_S c^{|S|} F_S²` (`SoS.weightedSqNorm`), the **product Bonami bound** with constant `c`
(`SoS.BonamiBound`) says that `∏_j W_c(F_j) - E[∏_j F_j(X)²]` is a sum of squares in `a`.

* **Bonami's lemma for product measures** (`SoS.bonamiBound_of_moment_le`): if `E Xᵢ = 0` and
  `E[Xᵢ^{2s}] ≤ L^{2s}`, the bound holds with `c = 2(2s - 1)L²`. For example, `|Xᵢ| ≤ K` and
  `E Xᵢ² = 1` give `E[Xᵢ^{2s}] ≤ K^{2s - 2}`, so `L = K^{1 - 1/s}` and `c = 2(2s - 1)K^{2 - 2/s}`.
* **Symmetric coordinates** (`SoS.bonamiBound_of_moment_le_of_odd_eq_zero`): if moreover the odd
  moments vanish up to `2s`, `c = (2s - 1)L²`.
* **Gaussian-dominated coordinates** (`SoS.bonamiBound_of_moment_le_gaussian`): if the odd moments
  vanish and `E[Xᵢ^{2k}] ≤ (2k - 1)!! L^{2k}` for `k ≤ s`, `c = (2s - 1)L²`. For example, `L = 1`
  for uniform signs, standard Gaussians, and mixtures of the two; for `s = 1` this is
  `E[F²] ≤ W_1(F)`, an equality for `E Xᵢ² = 1`.
* **As proofs** (`SoS.Derives.bonami_indep`, `SoS.Derives.bonami_indep_of_moment_le_gaussian`):
  for `f_j(x) = ∑_S f̂_{j,S} ∏_{i ∈ S} xᵢ` with indeterminates `f̂_{j,S} = X (j, S)`,
  `E[∏_j f_j(X)²] ≤ ∏_j ∑_S c^{|S|} f̂_{j,S}²` from no hypotheses, in degree `2s` and size
  `(1 + c)^{sn} + 4^{sn} ∏ᵢ ∑_{k ≤ s} m i (2k)`, `n = |ι|`.

By substitution (`SoS.Derives.subst`): for `f_j` of degree at most `d_j` and `c ≥ 1`,
`∑_S c^{|S|} f̂_{j,S}² ≤ c^{d_j} ‖f_j‖²` coefficientwise, so
`E[∏_j f_j²] ≤ c^{d_1 + ⋯ + d_s} ∏_j ‖f_j‖²` with `‖f‖² = ∑_S f̂_S²`; and `f̂_S ↦ ρ^{|S|} f̂_S` with
`c ρ² ≤ 1` gives the hypercontractive form `E[∏_j (T_ρ f_j)²] ≤ ∏_j ‖f_j‖²` for
`T_ρ f = ∑_S ρ^{|S|} f̂_S ∏_{i ∈ S} xᵢ`.

**Proof.** *One coordinate* (`SoS.ProductBonami.isSumSq_prod_sub_oneExpect`): with
`v_U = ∏_{j ∈ U} b_j ∏_{j ∉ U} a_j` and moments `μ`,
`M[∏_j (a_j + z b_j)²] = ∑_{I, S} 2^{|S|} μ_{2|I| + |S|} v_I v_{I ∪ S}`, over the factors `I`
taking `z² b_j²` and `S` taking `2 z a_j b_j`. As `v_I v_{I ∪ S} = v_{I ∪ T} v_{I ∪ (S \ T)}` for
`T ⊆ S`, averaging over `|T| = ⌊|S|/2⌋` and `μ_r x y ≤ (Γ_r/2)(η x² + η⁻¹ y²)` for `|μ_r| ≤ Γ_r`
(`η = 1` for even `|S|`, `η = θ` for odd `|S|`) bound the terms by squares `v_W²`, whose
coefficient `Γ_{2k} E_k + θ Γ_{2k+1} L_k + θ⁻¹ Γ_{2k-1} H_k`, `k = |W|`, is compared with the
coefficient `c^k` in `∏_j (a_j² + c b_j²) = ∑_W c^{|W|} v_W²` (`SoS.ProductBonami.diagCoeff`).
Hankel positivity gives `|m r| ≤ |L|^r`; with `Γ_r = |L|^r`, `Γ_1 = 0`, and `θ = 1/(s|L|)` the
coefficient is at most `(k + 2)(2s - 1)^k L^{2k}`, and for symmetric coordinates, `Γ_{2k} = m(2k)`,
it is `m(2k) E_k ≤ (2s - 1)^k L^{2k}`, as `(2k - 1)!! E_k ≤ (2s - 1)^k`. *Tensorization*
(`SoS.ProductBonami.bonamiBound_of_isSumSq`), by induction on the coordinates: for
`F_j = A_j + x_e B_j`, `E[∏_j F_j²] = E[M_e(A, B)]` by independence; the certificate at `a = A`,
`b = B` is a sum of squares of degree at most `s` in each variable, whose expectations are sums of
squares, and `E[∏_j (A_j² + c B_j²)]` expands into the products of the induction hypothesis, with
`W_c(A + x_e B) = W_c(A) + c W_c(B)`.

## References

* [M. Kauers, R. O'Donnell, L.-Y. Tan, and Y. Zhou, *Hypercontractive inequalities via SOS, and the
  Frankl–Rödl graph*][KOTZ16]
* [R. O'Donnell and Y. Zhou, *Approximability and proof complexity*][OZ13]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset
open scoped Nat

variable {ι σ : Type*} [Fintype ι] {m : ι → ℕ → ℝ} {s : ℕ}

namespace ProductBonami

/-- With no functions, the product Bonami bound holds for every constant. -/
private theorem bonamiBound_zero (hone : ∀ i, m i 0 = 1) (c : ℝ) : BonamiBound σ m 0 c :=
  fun F _ ↦ by simp [indepExpect_eq_momentExpect, momentExpect_one, hone]

/-- The one-coordinate certificate with constant `(2s - 1)ℓ²` for vanishing odd moments and
`μ(2k) ≤ (2k - 1)!! ℓ^{2k}`. -/
private theorem isSumSq_local_of_even {μ : ℕ → ℝ} {ℓ : ℝ} (hpos : IsPosMoment μ s)
    (hodd : ∀ k, 2 * k + 1 ≤ 2 * s → μ (2 * k + 1) = 0)
    (hle : ∀ k ≤ s, μ (2 * k) ≤ (2 * k - 1)‼ * ℓ ^ (2 * k)) :
    IsSumSq (∏ j : Fin s, ((X (Sum.inl j) : MvPolynomial (Fin s ⊕ Fin s) ℝ) ^ 2 +
      ((2 * s - 1) * ℓ ^ 2) • X (Sum.inr j) ^ 2) -
        oneExpect μ (fun j ↦ X (Sum.inl j)) fun j ↦ X (Sum.inr j)) := by
  refine isSumSq_prod_sub_oneExpect one_pos (fun r hr ↦ ?_)
    (fun k hk ↦ diagCoeff_le_of_even hle hk) _ _
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left (even_two_mul k), abs_of_nonneg (hpos.two_mul_nonneg (by omega))]
  · rw [hodd k hr, abs_zero, ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))]

/-- The one-coordinate certificate with constant `2(2s - 1)L²` for `μ 0 = 1`, `μ 1 = 0`, and
`μ(2s) ≤ L^{2s}`. -/
private theorem isSumSq_local_of_moment_le {μ : ℕ → ℝ} {L : ℝ} (hs : 1 ≤ s) (hone : μ 0 = 1)
    (hmean : μ 1 = 0) (hpos : IsPosMoment μ s) (hle : μ (2 * s) ≤ L ^ (2 * s)) :
    IsSumSq (∏ j : Fin s, ((X (Sum.inl j) : MvPolynomial (Fin s ⊕ Fin s) ℝ) ^ 2 +
      (2 * (2 * s - 1) * L ^ 2) • X (Sum.inr j) ^ 2) -
        oneExpect μ (fun j ↦ X (Sum.inl j)) fun j ↦ X (Sum.inr j)) := by
  rcases eq_or_ne L 0 with rfl | hL
  · -- `L = 0`: the coordinate vanishes, and the symmetric certificate applies with `ℓ = 0`.
    have h := isSumSq_local_of_even (ℓ := 0) hpos (fun k hk ↦ ?_) fun k hk ↦ ?_
    · simpa using h
    · simpa using hpos.abs_le_pow hone hle hk
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [hone]
      · simpa [show 2 * k ≠ 0 by omega] using hpos.le_pow_of_le hone hle hk
  · have hℓ : 0 < |L| := abs_pos.2 hL
    rw [← sq_abs L]
    refine isSumSq_prod_sub_oneExpect (θ := ((s : ℝ) * |L|)⁻¹)
      (inv_pos.2 (mul_pos (Nat.cast_pos.2 hs) hℓ)) (fun r hr ↦ ?_)
      (fun k hk ↦ diagCoeff_le hℓ hs hk) _ _
    split_ifs with h1
    · rw [h1, hmean, abs_zero]
    · exact hpos.abs_le_pow hone hle hr

/-- The product Bonami bound as a proof, for `f_j(x) = ∑_S f̂_{j,S} ∏_{i ∈ S} xᵢ` with
indeterminates `f̂_{j,S} = X (j, S)`, when `|m i r| ≤ bᵢ` for `r ≤ 2s`. -/
private theorem derives_of_bonamiBound {c : ℝ} (hc : 0 ≤ c)
    (hB : BonamiBound (Fin s × Finset ι) m s c) {b : ι → ℝ}
    (hb : ∀ i r, r ≤ 2 * s → |m i r| ≤ b i) :
    Derives (∅ : System (Fin s × Finset ι)) (2 * s) 0
      ((1 + c) ^ (s * Fintype.card ι) + 4 ^ (s * Fintype.card ι) * ∏ i, b i)
      (∏ j : Fin s, ∑ S : Finset ι, C (c ^ #S) * X (j, S) ^ 2 -
        indepExpect m (∏ j : Fin s, (∑ S : Finset ι, C (X (j, S)) * ∏ i ∈ S, X i) ^ 2)) := by
  have h := hB (fun j ↦ ∑ S : Finset ι, C (X (j, S)) * ∏ i ∈ S, X i) fun j β hβ i ↦
    le_one_of_mem_support_sum_C_mul_prod_X _ _ hβ i
  simp only [weightedSqNorm_sum_C_mul_prod_X] at h
  exact Derives.of_isSumSq ∅ h
    ((totalDegree_sub_le_of_le (totalDegree_prod_sum_C_mul_X_sq_le c)
      (totalDegree_indepExpect_prod_sq_le m)).trans_eq (max_self _))
    (coeffNorm1_sub_le_of_le (coeffNorm1_prod_sum_C_mul_X_sq_le hc)
      (coeffNorm1_indepExpect_prod_sq_le hb))

/-- With no functions, `∏_j ∑_S c^{|S|} f̂_{j,S}² - E[∏_j f_j²] = 0`. -/
private theorem derives_zero (hone : ∀ i, m i 0 = 1) (c : ℝ) :
    Derives (∅ : System (Fin 0 × Finset ι)) (2 * 0) 0
      ((1 + c) ^ (0 * Fintype.card ι) +
        4 ^ (0 * Fintype.card ι) * ∏ i, ∑ k ∈ range (0 + 1), m i (2 * k))
      (∏ j : Fin 0, ∑ S : Finset ι, C (c ^ #S) * X (j, S) ^ 2 -
        indepExpect m (∏ j : Fin 0, (∑ S : Finset ι, C (X (j, S)) * ∏ i ∈ S, X i) ^ 2)) :=
  (Derives.zero _ _ _ (by simp [hone])).congr
    (by simp [indepExpect_eq_momentExpect, momentExpect_one, hone])

end ProductBonami

open ProductBonami

/-- **Bonami's lemma for product measures**: if the coordinates `Xᵢ` are independent with moments
`m i`, `E Xᵢ = 0` (`m i 0 = 1`, `m i 1 = 0`), positive up to degree `s`, and with
`E[Xᵢ^{2s}] ≤ L^{2s}`, then they satisfy the product Bonami bound with `c = 2(2s - 1)L²`:
`∏_j W_c(F_j) - E[∏_j F_j²]` is a sum of squares for multilinear `F_j`, `j < s`. -/
theorem bonamiBound_of_moment_le {L : ℝ} (hone : ∀ i, m i 0 = 1) (hmean : ∀ i, m i 1 = 0)
    (hpos : ∀ i, IsPosMoment (m i) s) (hle : ∀ i, m i (2 * s) ≤ L ^ (2 * s)) :
    BonamiBound σ m s (2 * (2 * s - 1) * L ^ 2) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact bonamiBound_zero hone _
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  exact bonamiBound_of_isSumSq (mul_nonneg (by linarith) (sq_nonneg L)) hone hpos
    fun i ↦ isSumSq_local_of_moment_le hs (hone i) (hmean i) (hpos i) (hle i)

/-- **Bonami's lemma for Gaussian-dominated product measures**: if the coordinates `Xᵢ` are
independent with moments `m i`, `m i 0 = 1`, positive up to degree `s`, with vanishing odd
moments up to `2s` and `E[Xᵢ^{2k}] ≤ (2k - 1)!! L^{2k}` for `k ≤ s`, then they satisfy the product
Bonami bound with `c = (2s - 1)L²`. -/
theorem bonamiBound_of_moment_le_gaussian {L : ℝ} (hone : ∀ i, m i 0 = 1)
    (hpos : ∀ i, IsPosMoment (m i) s) (hodd : ∀ i k, 2 * k + 1 ≤ 2 * s → m i (2 * k + 1) = 0)
    (hle : ∀ i k, k ≤ s → m i (2 * k) ≤ (2 * k - 1)‼ * L ^ (2 * k)) :
    BonamiBound σ m s ((2 * s - 1) * L ^ 2) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact bonamiBound_zero hone _
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  exact bonamiBound_of_isSumSq (mul_nonneg (by linarith) (sq_nonneg L)) hone hpos
    fun i ↦ isSumSq_local_of_even (hpos i) (hodd i) (hle i)

/-- **Bonami's lemma for symmetric product measures**: if the coordinates `Xᵢ` are independent
with moments `m i`, `m i 0 = 1`, positive up to degree `s`, with vanishing odd moments up to `2s`
and `E[Xᵢ^{2s}] ≤ L^{2s}`, then they satisfy the product Bonami bound with `c = (2s - 1)L²`. -/
theorem bonamiBound_of_moment_le_of_odd_eq_zero {L : ℝ} (hone : ∀ i, m i 0 = 1)
    (hpos : ∀ i, IsPosMoment (m i) s) (hodd : ∀ i k, 2 * k + 1 ≤ 2 * s → m i (2 * k + 1) = 0)
    (hle : ∀ i, m i (2 * s) ≤ L ^ (2 * s)) :
    BonamiBound σ m s ((2 * s - 1) * L ^ 2) :=
  bonamiBound_of_moment_le_gaussian hone hpos hodd fun i k hk ↦
    ((hpos i).le_pow_of_le (hone i) (hle i) hk).trans (le_mul_of_one_le_left
      (Even.pow_nonneg (even_two_mul k) L) (Nat.one_le_cast.2 (Nat.doubleFactorial_pos _)))

namespace Derives

/-- **Bonami's lemma for product measures**: for independent coordinates with moments `m i` as in
`SoS.bonamiBound_of_moment_le` (`E Xᵢ = 0`, `E[Xᵢ^{2s}] ≤ L^{2s}`) and `c = 2(2s - 1)L²`,
`E[∏_j f_j(X)²] ≤ ∏_j ∑_S c^{|S|} f̂_{j,S}²` for the multilinear
`f_j(x) = ∑_S f̂_{j,S} ∏_{i ∈ S} xᵢ`, `j < s`, with indeterminates `f̂_{j,S} = X (j, S)`: from no
hypotheses, in degree `2s` and size `(1 + c)^{sn} + 4^{sn} ∏ᵢ ∑_{k ≤ s} m i (2k)`, `n = |ι|`.
For `f_j` of degree at most `d_j` and `c ≥ 1` it gives
`E[∏_j f_j²] ≤ c^{d_1 + ⋯ + d_s} ∏_j ∑_S f̂_{j,S}²`, and `f̂_{j,S} ↦ ρ^{|S|} f̂_{j,S}` with
`c ρ² ≤ 1` gives `E[∏_j (T_ρ f_j)²] ≤ ∏_j ∑_S f̂_{j,S}²`.

No SoS source found; [KOTZ16, Theorem 3.4] (vanishing odd moments, variance `1`, and a bound on each
even moment) proves a sharper constant and shows that its conditions cannot be relaxed for that
constant; here only `𝔼 Xᵢ = 0` and the bound on the top moment, at the cost of a factor `2` in the
constant. -/
theorem bonami_indep {L : ℝ} (hone : ∀ i, m i 0 = 1) (hmean : ∀ i, m i 1 = 0)
    (hpos : ∀ i, IsPosMoment (m i) s) (hle : ∀ i, m i (2 * s) ≤ L ^ (2 * s)) :
    Derives (∅ : System (Fin s × Finset ι)) (2 * s) 0
      ((1 + 2 * (2 * s - 1) * L ^ 2) ^ (s * Fintype.card ι) +
        4 ^ (s * Fintype.card ι) * ∏ i, ∑ k ∈ range (s + 1), m i (2 * k))
      (∏ j : Fin s, ∑ S : Finset ι, C ((2 * (2 * s - 1) * L ^ 2) ^ #S) * X (j, S) ^ 2 -
        indepExpect m (∏ j : Fin s, (∑ S : Finset ι, C (X (j, S)) * ∏ i ∈ S, X i) ^ 2)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact derives_zero hone _
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  exact derives_of_bonamiBound (mul_nonneg (by linarith) (sq_nonneg L))
    (bonamiBound_of_moment_le hone hmean hpos hle) fun i r hr ↦ (hpos i).abs_le_sum hr

/-- **Bonami's lemma for Gaussian-dominated product measures**: for independent coordinates with
moments `m i` as in `SoS.bonamiBound_of_moment_le_gaussian` (vanishing odd moments,
`E[Xᵢ^{2k}] ≤ (2k - 1)!! L^{2k}`) and `c = (2s - 1)L²`, `E[∏_j f_j(X)²] ≤ ∏_j ∑_S c^{|S|} f̂_{j,S}²`
for the multilinear `f_j(x) = ∑_S f̂_{j,S} ∏_{i ∈ S} xᵢ`, `j < s`, with indeterminates
`f̂_{j,S} = X (j, S)`: from no hypotheses, in degree `2s` and size
`(1 + c)^{sn} + 4^{sn} ∏ᵢ ∑_{k ≤ s} m i (2k)`, `n = |ι|`.

Known; for vanishing odd moments, it is [KOTZ16, Theorem 3.4] rescaled (for the fourth moment,
[OZ13, Theorem 4.4]) when the variances equal `L²`; here they are at most `L²`. -/
theorem bonami_indep_of_moment_le_gaussian {L : ℝ} (hone : ∀ i, m i 0 = 1)
    (hpos : ∀ i, IsPosMoment (m i) s) (hodd : ∀ i k, 2 * k + 1 ≤ 2 * s → m i (2 * k + 1) = 0)
    (hle : ∀ i k, k ≤ s → m i (2 * k) ≤ (2 * k - 1)‼ * L ^ (2 * k)) :
    Derives (∅ : System (Fin s × Finset ι)) (2 * s) 0
      ((1 + (2 * s - 1) * L ^ 2) ^ (s * Fintype.card ι) +
        4 ^ (s * Fintype.card ι) * ∏ i, ∑ k ∈ range (s + 1), m i (2 * k))
      (∏ j : Fin s, ∑ S : Finset ι, C (((2 * s - 1) * L ^ 2) ^ #S) * X (j, S) ^ 2 -
        indepExpect m (∏ j : Fin s, (∑ S : Finset ι, C (X (j, S)) * ∏ i ∈ S, X i) ^ 2)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact derives_zero hone _
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  exact derives_of_bonamiBound (mul_nonneg (by linarith) (sq_nonneg L))
    (bonamiBound_of_moment_le_gaussian hone hpos hodd hle) fun i r hr ↦ (hpos i).abs_le_sum hr

end Derives

end SoS

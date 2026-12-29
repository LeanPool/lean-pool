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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation
public import LeanPool.SumOfSquares.Toolkit.Distributions.Positive
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Anti-concentration from a Stein pair

Let `Y` be a random vector in `ℝ^ι` with a Stein pair `(H, r)` of order `m` and bounds
`K_s, K_h, η, J, α` (`SoS.AntiConcentration.SteinPair`, `SoS.AntiConcentration.SteinBounds`), and
`q` a polynomial of degree at most `m` with the endpoint bound `E q(Z_μ) ≤ A δ` and the
derivative bounds `B₁` for `q'` and `B₂` for `q''`
(`SoS.AntiConcentration.EndpointBound`, `SoS.AntiConcentration.DerivBound`). Assume
`η (B₁ + B₂) ≤ δ/4` and let `k` be at least
`⌈max {1, (4√6 B₂ K_s/δ)², (4 B₂ (2K_s + K_h)/δ)⁴, (4 B₂ √J/δ)^{4/α}}⌉`
(`SoS.AntiConcentration.steinIndex`), and `D = 2m + 6k + 2`.

* **The pseudo-expectation bound** (`SoS.AntiConcentration.apply_expect_le`): every sphere
  pseudo-expectation of degree at least `D` has `L E q(⟨Y, v⟩) ≤ (A + 1) δ`.
* **Anti-concentration from a Stein pair** (`SoS.Derives.anti_concentration_of_stein`): for even
  `q`, `{‖v‖² = 1} ⊢ E q(⟨Y, v⟩) ≤ (A + 1) δ`, in degree `D`, with size
  `(t + 1) (n + 1)^t (|(A + 1) δ| + ‖q‖₁ V)`, `t = D/2`, `n = |ι|`, `V = E(1 + ‖Y‖²)^m`.
* **Anti-concentration from the pseudo-expectation bound**
  (`SoS.Derives.anti_concentration_of_apply_expect_le`): for `X ∼ μ`, `μ` a finite measure on
  `ℝ^ι` with `V = E(1 + ‖X‖²)^m < ∞`, an even `q` of degree at most `m ≤ t`, if
  every sphere pseudo-expectation of degree `2t` has `L E q(⟨X, v⟩) ≤ c`, then
  `{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ c` in degree `2t`, with size `(t + 1) (n + 1)^t (|c| + ‖q‖₁ V)`.
  The Stein pair case is `X = Y`, `c = (A + 1) δ`, `t = m + 3k + 1`.
* **Empty `ι`**: the sphere system is `{-1 = 0}`, with no pseudo-expectation of degree at least
  `2` (`SoS.AntiConcentration.not_satisfies_sphereSystem_of_isEmpty`), and it derives every `g`
  with size `‖g‖₁` (`SoS.AntiConcentration.derives_of_isEmpty`), in particular
  `E q(⟨X, v⟩) ≤ c` with the size above for a probability measure
  (`SoS.AntiConcentration.derives_sphere_of_isEmpty`), as `‖c - E q(⟨X, v⟩)‖₁ ≤ |c| + ‖q‖₁`
  (`SoS.AntiConcentration.coeffNorm1_C_sub_momentExpect_le_of_isEmpty`).
* **The size of the moments of the pairing**
  (`SoS.AntiConcentration.coeffNorm1_momentExpect_measureMoment_pairing_pow_le`):
  `‖E⟨X, v⟩^{2j}‖₁ ≤ n^j V` for `j ≤ m`.

**Proof sketch.** The argument is Tiegel's [Tie26, Theorem 4.2] (there for laws with a bounded
approximate Stein kernel; for log-concave laws, its Theorems 4.9 and 4.10): a sphere
pseudo-expectation is conditioned into a mixture of children with small covariance, and on
each child the Gaussian interpolation between `⟨Y, v⟩` and the Gaussian endpoint is controlled by
the Stein pair. Combined conditioning (`SoS.PseudoExpectation.exists_mixture_conditioned`,
with `K = K_s`) writes `L` as a mixture `∑ pᵢ Lᵢ` of sphere pseudo-expectations of degree at
least `D - 4k ≥ 2m` with covariances `Σᵢ ≤ ζᵢ I`, `∑ pᵢ ζᵢ ≤ k^{-1/2}`, and
`∑ pᵢ Vᵢ ≤ 6 K_s²/k` for `Vᵢ = E Var_{Lᵢ}(vᵀ H v)`. The one-child bound
(`SoS.AntiConcentration.apply_expect_le_of_cov_le`) gives
`Lᵢ E q(⟨Y, v⟩) ≤ A δ + B₂ [√Vᵢ + (2K_s + K_h) √ζᵢ + √J ζᵢ^{α/2} + η] + η B₁`. By Jensen's
inequality for the concave `√·` and `x ↦ x^{α/2}`, the average is at most
`A δ + B₂ [√6 K_s k^{-1/2} + (2K_s + K_h) k^{-1/4} + √J k^{-α/4}] + η (B₁ + B₂)`, and the choice
of `k` makes each of the four errors at most `δ/4`. For the certificate, an even `q` of degree at
most `m` has `E q(⟨X, v⟩) = ∑_{j ≤ m} q_{2j} E⟨X, v⟩^{2j}`, whose terms are forms of degree `2j`,
so every monomial of `g = c - E q(⟨X, v⟩)` has even degree. As `L g ≥ 0` for every sphere
pseudo-expectation `L` of degree `2t`, duality on the sphere for even polynomials
(`SoS.Derives.of_forall_nonneg_pseudoExpectation_sphere_of_even`) gives `{‖v‖² = 1} ⊢ g ≥ 0` with
size `(t + 1) ∑_m |g_m| (n + 1)^{t - deg m/2}` (`SoS.sphereNorm`); for the Stein pair,
`c = (A + 1) δ` is the pseudo-expectation bound. For the size, `c` contributes `(n + 1)^t |c|` and
the form `q_{2j} E⟨X, v⟩^{2j}` contributes
`(n + 1)^{t-j} |q_{2j}| ‖E⟨X, v⟩^{2j}‖₁ ≤ (n + 1)^t |q_{2j}| V`, as
`‖E⟨X, v⟩^{2j}‖₁ ≤ n^j E‖X‖^{2j}` (`SoS.coeffNorm1_momentExpect_pairing_pow_le_momentExpect`);
finally `∑ⱼ |q_{2j}| ≤ ‖q‖₁`.

## References

* [S. Tiegel, *Dimension-independent anti-concentration certificates for log-concave
  distributions*][Tie26]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory ProbabilityTheory

namespace AntiConcentration

open Conditioning

variable {ι : Type*} [Fintype ι]

/-- The number of conditioning rounds
`⌈max {1, (4√6 B₂ K_s/δ)², (4 B₂ (2K_s + K_h)/δ)⁴, (4 B₂ √J/δ)^{4/α}}⌉`. -/
noncomputable def steinIndex (Ks Kh J α B₂ δ : ℝ) : ℕ :=
  ⌈max (max (max 1 ((4 * √6 * B₂ * Ks / δ) ^ 2)) ((4 * B₂ * (2 * Ks + Kh) / δ) ^ 4))
    ((4 * B₂ * √J / δ) ^ (4 / α))⌉₊

/-- `steinIndex ≥ 1`. -/
theorem one_le_steinIndex (Ks Kh J α B₂ δ : ℝ) : 1 ≤ steinIndex Ks Kh J α B₂ δ :=
  Nat.one_le_ceil_iff.2 <| zero_lt_one.trans_le <|
    le_max_of_le_left <| le_max_of_le_left <| le_max_left _ _

/-! ### Moments of the pairing -/

/-- The coefficients of `⟨a, x⟩^r`, polynomials in `a`, are forms of degree `r`. -/
private theorem isHomogeneous_coeff_pairing_pow (r : ℕ) (β : ι →₀ ℕ) :
    ((pairing ^ r : MvPolynomial ι (MvPolynomial ι ℝ)).coeff β).IsHomogeneous r := by
  classical
  induction r generalizing β with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | succ r ih =>
    rw [pow_succ, coeff_mul]
    refine IsHomogeneous.sum _ _ _ fun x _ ↦ (ih x.1).mul ?_
    rw [pairing, coeff_sum]
    refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    rw [coeff_C_mul, coeff_X]
    split_ifs
    · simpa using isHomogeneous_X ℝ i
    · simpa using isHomogeneous_zero ι ℝ 1

/-- `E⟨a, X⟩^r` is a form of degree `r` in `a`. -/
private theorem isHomogeneous_momentExpect_pairing_pow (M : (ι →₀ ℕ) → ℝ) (r : ℕ) :
    (momentExpect M (pairing ^ r : MvPolynomial ι (MvPolynomial ι ℝ))).IsHomogeneous r := by
  unfold momentExpect
  refine IsHomogeneous.sum _ _ _ fun β _ ↦ ?_
  rw [smul_eq_C_mul]
  exact (isHomogeneous_coeff_pairing_pow r β).C_mul _

/-- `E q(⟨a, X⟩) = ∑_{n ≤ m} q_n E⟨a, X⟩^n` for `q` of degree at most `m`. -/
private theorem momentExpect_aeval_pairing (M : (ι →₀ ℕ) → ℝ) {q : MvPolynomial (Fin 1) ℝ}
    {m : ℕ} (hq : q.totalDegree ≤ m) :
    momentExpect M (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q) =
      ∑ n ∈ range (m + 1), C (q.coeff (Finsupp.single 0 n)) * momentExpect M (pairing ^ n) := by
  classical
  rw [aeval_def, eval₂_eq', momentExpect_sum]
  simp_rw [← Algebra.smul_def, momentExpect_smul, Fin.prod_univ_one, smul_eq_C_mul]
  have hsub : q.support ⊆
      (range (m + 1)).map ⟨Finsupp.single 0, Finsupp.single_injective 0⟩ := by
    intro d hd
    have hd' : d = Finsupp.single 0 (d 0) := Finsupp.unique_single d
    have h1 := le_totalDegree hd
    rw [hd', Finsupp.sum_single_index rfl] at h1
    exact mem_map.2 ⟨d 0, mem_range.2 (by omega), hd'.symm⟩
  rw [sum_subset hsub fun d _ hd ↦ by rw [notMem_support_iff.1 hd, C_0, zero_mul], sum_map]
  simp

/-- `∑_{n ≤ m} f n = ∑_{j ≤ m} f (2j)` when `f` vanishes at odd numbers and beyond `m`. -/
private theorem sum_range_eq_sum_range_two_mul {β : Type*} [AddCommMonoid β] (f : ℕ → β)
    {m : ℕ} (hodd : ∀ n, Odd n → f n = 0) (hbig : ∀ n, m < n → f n = 0) :
    ∑ n ∈ range (m + 1), f n = ∑ j ∈ range (m + 1), f (2 * j) := by
  have h1 : ∑ n ∈ range (m + 1), f n = ∑ n ∈ range (2 * m + 1), f n :=
    sum_subset (range_subset_range.2 (by omega)) fun n hn hn' ↦
      hbig n (by simp only [mem_range] at hn hn'; omega)
  have h2 : ∑ j ∈ range (m + 1), f (2 * j) = ∑ n ∈ (range (m + 1)).image (2 * ·), f n :=
    (sum_image fun a _ b _ h ↦ by simpa using h).symm
  rw [h1, h2]
  refine (sum_subset (fun n hn ↦ ?_) fun n hn hn' ↦ hodd n ?_).symm
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hn
    simp only [mem_range] at hj ⊢
    omega
  · rcases Nat.even_or_odd n with ⟨j, rfl⟩ | h
    · exact absurd (mem_image.2 ⟨j, by simp only [mem_range] at hn ⊢; omega, by ring⟩) hn'
    · exact h

/-- For an even `q` of degree at most `m`: `E q(⟨a, X⟩) = ∑_{j ≤ m} q_{2j} E⟨a, X⟩^{2j}`. -/
private theorem momentExpect_aeval_pairing_even (M : (ι →₀ ℕ) → ℝ) {q : MvPolynomial (Fin 1) ℝ}
    {m : ℕ} (hqe : ∀ n, Odd n → q.coeff (Finsupp.single 0 n) = 0) (hq : q.totalDegree ≤ m) :
    momentExpect M (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q) =
      ∑ j ∈ range (m + 1), C (q.coeff (Finsupp.single 0 (2 * j))) *
        momentExpect M (pairing ^ (2 * j)) := by
  rw [momentExpect_aeval_pairing M hq]
  refine sum_range_eq_sum_range_two_mul
    (fun n ↦ C (q.coeff (Finsupp.single 0 n)) * momentExpect M (pairing ^ n))
    (fun n hn ↦ by rw [hqe n hn, C_0, zero_mul]) fun n hn ↦ ?_
  rw [coeff_eq_zero_of_totalDegree_lt, C_0, zero_mul]
  rw [Finsupp.support_single _ (by omega), sum_singleton, Finsupp.single_eq_same]
  omega

/-- `E q(⟨a, X⟩)` has degree at most `m` in `a`, for `q` of degree at most `m`. -/
private theorem totalDegree_momentExpect_aeval_pairing_le (M : (ι →₀ ℕ) → ℝ)
    {q : MvPolynomial (Fin 1) ℝ} {m : ℕ} (hq : q.totalDegree ≤ m) :
    (momentExpect M (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ)))
      q)).totalDegree ≤ m := by
  rw [momentExpect_aeval_pairing M hq]
  exact totalDegree_finsetSum_le fun n hn ↦ (totalDegree_C_mul_le _ _).trans
    ((totalDegree_momentExpect_pairing_pow_le M n).trans (by simp only [mem_range] at hn; omega))

/-! ### The certificate -/

/-- For an even `q` of degree at most `m`, every monomial of `c - E q(⟨a, X⟩)` has even degree. -/
private theorem even_degree_of_mem_support (M : (ι →₀ ℕ) → ℝ) {q : MvPolynomial (Fin 1) ℝ}
    {m : ℕ} (hqe : ∀ n, Odd n → q.coeff (Finsupp.single 0 n) = 0) (hq : q.totalDegree ≤ m)
    (c : ℝ) {d : ι →₀ ℕ} (hd : d ∈ (C c - momentExpect M
      (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q)).support) :
    Even d.degree := by
  classical
  by_contra hodd
  have h0 : (0 : ι →₀ ℕ) ≠ d := by
    rintro rfl
    simp at hodd
  refine mem_support_iff.1 hd ?_
  rw [momentExpect_aeval_pairing_even M hqe hq, ← lcoeff_apply, map_sub, lcoeff_apply,
    lcoeff_apply, coeff_C, ite_eq_right h0.symm, coeff_sum, zero_sub, neg_eq_zero]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [coeff_C_mul, (isHomogeneous_momentExpect_pairing_pow M (2 * j)).coeff_eq_zero
    fun h ↦ hodd (h ▸ even_two_mul j), mul_zero]

/-! ### The size of the certificate -/

/-- `∑_{j ≤ m} |q_{2j}| ≤ ‖q‖₁`. -/
private theorem sum_abs_coeff_two_mul_le (q : MvPolynomial (Fin 1) ℝ) (m : ℕ) :
    ∑ j ∈ range (m + 1), |q.coeff (Finsupp.single 0 (2 * j))| ≤ coeffNorm1 q := by
  classical
  have h := sum_abs_coeff_le_coeffNorm1 q
    ((range (m + 1)).image fun j ↦ Finsupp.single (0 : Fin 1) (2 * j))
  rwa [sum_image fun a _ b _ hab ↦ by
    have := Finsupp.single_injective (0 : Fin 1) hab
    omega] at h

variable {μ : Measure (ι → ℝ)}

/-- `‖x‖^{2j} ≤ (1 + ‖x‖²)^m` for `j ≤ m`. -/
private theorem sum_sq_pow_le_one_add_pow (x : ι → ℝ) {j m : ℕ} (hj : j ≤ m) :
    (∑ i, x i ^ 2) ^ j ≤ (1 + ∑ i, x i ^ 2) ^ m := by
  have h0 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  exact (pow_le_pow_left₀ h0 (le_add_of_nonneg_left zero_le_one) j).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right h0) hj)

private theorem integrable_sum_sq_pow_of_one_add_pow {j m : ℕ} (hj : j ≤ m)
    (hint : Integrable (fun x ↦ (1 + ∑ i, x i ^ 2) ^ m) μ) :
    Integrable (fun x ↦ (∑ i, x i ^ 2) ^ j) μ :=
  hint.mono' (by fun_prop : Continuous fun x : ι → ℝ ↦ (∑ i, x i ^ 2) ^ j).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact sum_sq_pow_le_one_add_pow x hj)

/-- **The size of the moments of the pairing**: `‖E⟨a, X⟩^{2j}‖₁ ≤ n^j E(1 + ‖X‖²)^m` for
`j ≤ m`, `n = |ι|`, and `X ∼ μ` for a finite measure `μ` with `E(1 + ‖X‖²)^m < ∞`. -/
theorem coeffNorm1_momentExpect_measureMoment_pairing_pow_le [IsFiniteMeasure μ] {j m : ℕ}
    (hj : j ≤ m) (hint : Integrable (fun x ↦ (1 + ∑ i, x i ^ 2) ^ m) μ) :
    coeffNorm1 (momentExpect (measureMoment μ)
        (pairing ^ (2 * j) : MvPolynomial ι (MvPolynomial ι ℝ))) ≤
      (Fintype.card ι : ℝ) ^ j * ∫ x, (1 + ∑ i, x i ^ 2) ^ m ∂μ := by
  have hj' := integrable_sum_sq_pow_of_one_add_pow hj hint
  refine (coeffNorm1_momentExpect_pairing_pow_le_momentExpect fun p hp ↦
    momentExpect_measureMoment_sq_nonneg hj' hp).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [momentExpect_measureMoment _ fun β hβ ↦ integrable_monomial_of_integrable hj'
    ((le_totalDegree hβ).trans (isHomogeneous_sum_X_sq.pow j).totalDegree_le)]
  simp only [map_pow, map_sum, eval_X]
  exact integral_mono hj' hint fun x ↦ sum_sq_pow_le_one_add_pow x hj

/-- **The size of the certificate**:
`sphereNorm t (c - E q(⟨a, X⟩)) ≤ (n + 1)^t (|c| + ‖q‖₁ E(1 + ‖X‖²)^m)` for an even `q` of degree
at most `m ≤ t`, `X ∼ μ`, and `n = |ι|`. -/
private theorem sphereNorm_C_sub_momentExpect_le [IsFiniteMeasure μ]
    {q : MvPolynomial (Fin 1) ℝ} (hqe : ∀ n, Odd n → q.coeff (Finsupp.single 0 n) = 0) {m t : ℕ}
    (hq : q.totalDegree ≤ m) (hmt : m ≤ t) (c : ℝ)
    (hint : Integrable (fun x ↦ (1 + ∑ i, x i ^ 2) ^ m) μ) :
    sphereNorm t (C c - momentExpect (measureMoment μ)
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q)) ≤
      ((Fintype.card ι : ℝ) + 1) ^ t *
        (|c| + coeffNorm1 q * ∫ x, (1 + ∑ i, x i ^ 2) ^ m ∂μ) := by
  set N : ℝ := (Fintype.card ι : ℝ) + 1
  set V := ∫ x, (1 + ∑ i, x i ^ 2) ^ m ∂μ
  have hN : 0 ≤ N := by positivity
  have hV : 0 ≤ V := integral_nonneg fun x ↦ by positivity
  have hj : ∀ j ∈ range (m + 1), sphereNorm t (C (q.coeff (Finsupp.single 0 (2 * j))) *
      momentExpect (measureMoment μ) ((pairing : MvPolynomial ι (MvPolynomial ι ℝ)) ^ (2 * j))) ≤
      |q.coeff (Finsupp.single 0 (2 * j))| * (N ^ t * V) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hE := coeffNorm1_momentExpect_measureMoment_pairing_pow_le hjm hint
    have hn : (Fintype.card ι : ℝ) ^ j ≤ N ^ j :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) j
    rw [sphereNorm_C_mul, sphereNorm_of_isHomogeneous (isHomogeneous_momentExpect_pairing_pow _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc N ^ (t - j) * coeffNorm1 (momentExpect (measureMoment μ)
          ((pairing : MvPolynomial ι (MvPolynomial ι ℝ)) ^ (2 * j))) ≤
          N ^ (t - j) * (N ^ j * V) :=
          mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_right hn hV))
            (pow_nonneg hN _)
      _ = N ^ t * V := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hjm.trans hmt)]
  rw [momentExpect_aeval_pairing_even _ hqe hq, sub_eq_add_neg]
  refine (sphereNorm_add_le _ _ _).trans ?_
  rw [sphereNorm_neg, sphereNorm_of_isHomogeneous (j := 0) (isHomogeneous_C _ c), coeffNorm1_C,
    Nat.sub_zero]
  have h2 := (le_sum_of_subadditive (sphereNorm t) (by simp [sphereNorm]) (sphereNorm_add_le t)
    _ _).trans (sum_le_sum hj)
  rw [← sum_mul] at h2
  have h4 := mul_le_mul_of_nonneg_right (sum_abs_coeff_two_mul_le q m)
    (mul_nonneg (pow_nonneg hN t) hV)
  calc _ ≤ N ^ t * |c| + coeffNorm1 q * (N ^ t * V) := add_le_add le_rfl (h2.trans h4)
    _ = _ := by ring

/-! ### The pseudo-expectation bound -/

/-- `B₂ √(6 K_s²/k) ≤ δ/4` for `k ≥ (4 √6 B₂ K_s/δ)²`. -/
private theorem mul_sqrt_var_le {B₂ Ks δ k : ℝ} (hB₂ : 0 ≤ B₂) (hδ : 0 < δ) (hk0 : 0 < k)
    (hk : (4 * √6 * B₂ * Ks / δ) ^ 2 ≤ k) : B₂ * √(6 * Ks ^ 2 / k) ≤ δ / 4 := by
  rw [← Real.sqrt_sq hB₂, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_le_left (by positivity)]
  rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    div_le_iff₀ (by positivity)] at hk
  rw [mul_div_assoc', div_le_iff₀ hk0]
  nlinarith

/-- `B₂ K √(1/√k) ≤ δ/4` for `k ≥ (4 B₂ K/δ)⁴`. -/
private theorem mul_sqrt_cov_le {B₂ K δ k : ℝ} (hB₂ : 0 ≤ B₂) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hk0 : 0 < k) (hk : (4 * B₂ * K / δ) ^ 4 ≤ k) : B₂ * K * √(1 / √k) ≤ δ / 4 := by
  have hu0 : 0 < √(√k) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hk0)
  have hu4 : √(√k) ^ 4 = k := by
    rw [show √(√k) ^ 4 = (√(√k) ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hk0.le]
  have h1 : √(1 / √k) = 1 / √(√k) := by rw [one_div, Real.sqrt_inv, one_div]
  have h2 : 4 * B₂ * K / δ ≤ √(√k) := by
    rw [← hu4] at hk
    exact (pow_le_pow_iff_left₀ (by positivity) hu0.le (by norm_num)).1 hk
  rw [h1, mul_one_div, div_le_iff₀ hu0]
  rw [div_le_iff₀ hδ] at h2
  nlinarith

/-- `B₂ √J (1/√k)^{α/2} ≤ δ/4` for `k ≥ (4 B₂ √J/δ)^{4/α}`. -/
private theorem mul_rpow_trace_le {B₂ J α δ k : ℝ} (hB₂ : 0 ≤ B₂) (hα : 0 < α) (hδ : 0 < δ)
    (hk0 : 0 < k) (hk : (4 * B₂ * √J / δ) ^ (4 / α) ≤ k) :
    B₂ * √J * (1 / √k) ^ (α / 2) ≤ δ / 4 := by
  have hZ : 0 ≤ 4 * B₂ * √J / δ := by positivity
  have hα0 := hα.ne'
  have hk' : 4 * B₂ * √J / δ ≤ k ^ (α / 4) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hZ _) hk (by positivity : 0 ≤ α / 4)
    rwa [← Real.rpow_mul hZ, show 4 / α * (α / 4) = 1 by field_simp, Real.rpow_one] at h
  have h1 : (1 / √k) ^ (α / 2) = (k ^ (α / 4))⁻¹ := by
    rw [one_div, Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hk0.le,
      show (1 : ℝ) / 2 * (α / 2) = α / 4 by ring]
  have hpos : 0 < k ^ (α / 4) := Real.rpow_pos_of_pos hk0 _
  rw [h1, ← div_eq_mul_inv, div_le_iff₀ hpos]
  rw [div_le_iff₀ hδ] at hk'
  nlinarith

variable [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ι → ℝ}
  {H : Ω → Matrix ι ι ℝ} {r : Ω → ι → ℝ} {m : ℕ} {q : MvPolynomial (Fin 1) ℝ}

/-- **The pseudo-expectation bound**: for `η (B₁ + B₂) ≤ δ/4` and `k ≥ steinIndex`, every sphere
pseudo-expectation of degree at least `2m + 6k + 2` has `L E q(⟨Y, v⟩) ≤ (A + 1) δ`. -/
theorem apply_expect_le [IsProbabilityMeasure P] (hY : SteinPair P Y H r m)
    {Ks Kh η J α : ℝ} (hb : SteinBounds P H r Ks Kh η J α) (hq : q.totalDegree ≤ m)
    {A δ B₁ B₂ : ℝ} (hδ : 0 < δ) (hend : EndpointBound P Y q (A * δ))
    (hB₁ : DerivBound P Y (pderiv 0 q) m B₁) (hB₂ : DerivBound P Y (pderiv 0 (pderiv 0 q)) m B₂)
    (hB₁₀ : 0 ≤ B₁) (hB₂₀ : 0 ≤ B₂) (hη : η * (B₁ + B₂) ≤ δ / 4) {k : ℕ}
    (hk : steinIndex Ks Kh J α B₂ δ ≤ k) {ℓ : ℕ} (hℓ : 2 * m + 6 * k + 2 ≤ ℓ)
    (L : PseudoExpectation ι ℓ) (hL : L.Satisfies (sphereSystem ι)) :
    L (momentExpect (measureMoment (P.map Y))
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q)) ≤
      (A + 1) * δ := by
  have hk1 : 1 ≤ k := (one_le_steinIndex Ks Kh J α B₂ δ).trans hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨Q, ζ, hζ0, hζ, hζs, hVs⟩ :=
    L.exists_mixture_conditioned hL hY.memLp_H hb.sqMeanLE_symmPart hk1 (by omega) (by omega)
  set V : Fin Q.n → ℝ := fun i ↦ ∫ ω, (Q.child i).var (quadForm (H ω)) ∂P
  set K := 2 * Ks + Kh
  have hK : 0 ≤ K := by linarith [hb.Ks_nonneg, hb.Kh_nonneg]
  have hV0 : ∀ i, 0 ≤ V i := fun i ↦ integral_nonneg fun ω ↦
    (Q.child i).var_nonneg ((Nat.mul_le_mul_left 2 (totalDegree_quadForm_le _)).trans (by omega))
  rw [← Q.sum_mul_apply _ ((totalDegree_momentExpect_aeval_pairing_le _ hq).trans (by omega))]
  have hchild : ∀ i, (Q.child i) (momentExpect (measureMoment (P.map Y))
      (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q)) ≤
      A * δ + B₂ * (√(V i) + K * √(ζ i) + √J * ζ i ^ (α / 2) + η) + η * B₁ := fun i ↦
    apply_expect_le_of_cov_le hY hb hq hend hB₁ hB₂ hB₁₀ hB₂₀ (by omega) (Q.child i)
      (Q.satisfies i) (hζ0 i) (hζ i)
  -- averaging: Jensen for the square root and for `x ↦ x^{α/2}`
  have hS1 : ∑ i, Q.p i * √(V i) ≤ √(6 * Ks ^ 2 / k) := by
    refine le_trans ?_ (Real.sqrt_le_sqrt hVs)
    simpa only [smul_eq_mul] using Real.strictConcaveOn_sqrt.concaveOn.le_map_sum
      (t := univ) (w := Q.p) (p := V) (fun i _ ↦ Q.p_nonneg i) Q.sum_p fun i _ ↦ hV0 i
  have hS2 : ∑ i, Q.p i * √(ζ i) ≤ √(1 / √k) := by
    refine le_trans ?_ (Real.sqrt_le_sqrt hζs)
    simpa only [smul_eq_mul] using Real.strictConcaveOn_sqrt.concaveOn.le_map_sum
      (t := univ) (w := Q.p) (p := ζ) (fun i _ ↦ Q.p_nonneg i) Q.sum_p fun i _ ↦ hζ0 i
  have hS3 : ∑ i, Q.p i * ζ i ^ (α / 2) ≤ (1 / √k) ^ (α / 2) := by
    refine le_trans ?_ (Real.rpow_le_rpow (sum_nonneg fun i _ ↦ mul_nonneg (Q.p_nonneg i)
      (hζ0 i)) hζs (by linarith [hb.α_pos]))
    simpa only [smul_eq_mul] using (Real.concaveOn_rpow (by linarith [hb.α_pos])
      (by linarith [hb.α_le_one])).le_map_sum (t := univ) (w := Q.p) (p := ζ)
      (fun i _ ↦ Q.p_nonneg i) Q.sum_p fun i _ ↦ hζ0 i
  -- the choice of `k`
  have hkmax := (Nat.le_ceil _).trans (Nat.cast_le.2 hk : (steinIndex Ks Kh J α B₂ δ : ℝ) ≤ k)
  have e1 := mul_sqrt_var_le hB₂₀ hδ hk0
    (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hkmax)
  have e2 := mul_sqrt_cov_le hB₂₀ hK hδ hk0 (((le_max_right _ _).trans (le_max_left _ _)).trans
    hkmax)
  have e3 := mul_rpow_trace_le hB₂₀ hb.α_pos hδ hk0 ((le_max_right _ _).trans hkmax)
  have hsum : ∑ i, Q.p i * (A * δ + B₂ * (√(V i) + K * √(ζ i) + √J * ζ i ^ (α / 2) + η) +
      η * B₁) = A * δ + B₂ * η + η * B₁ + B₂ * ∑ i, Q.p i * √(V i) +
        B₂ * K * ∑ i, Q.p i * √(ζ i) + B₂ * √J * ∑ i, Q.p i * ζ i ^ (α / 2) := by
    rw [sum_congr rfl fun i _ ↦ show Q.p i * (A * δ + B₂ * (√(V i) + K * √(ζ i) +
        √J * ζ i ^ (α / 2) + η) + η * B₁) = Q.p i * (A * δ + B₂ * η + η * B₁) +
        B₂ * (Q.p i * √(V i)) + B₂ * K * (Q.p i * √(ζ i)) +
        B₂ * √J * (Q.p i * ζ i ^ (α / 2)) by ring]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, Q.sum_p, ← mul_sum,
      ← mul_sum, ← mul_sum, one_mul]
  have h1 := mul_le_mul_of_nonneg_left hS1 hB₂₀
  have h2 := mul_le_mul_of_nonneg_left hS2 (mul_nonneg hB₂₀ hK)
  have h3 := mul_le_mul_of_nonneg_left hS3 (mul_nonneg hB₂₀ (Real.sqrt_nonneg J))
  calc _ ≤ ∑ i, Q.p i * (A * δ + B₂ * (√(V i) + K * √(ζ i) + √J * ζ i ^ (α / 2) + η) +
        η * B₁) := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hchild i) (Q.p_nonneg i)
    _ ≤ (A + 1) * δ := by rw [hsum]; nlinarith

omit [DecidableEq ι] in
/-- For empty `ι` there is no sphere pseudo-expectation of degree at least `2`: the constraint
`‖v‖² - 1` is `-1`. -/
theorem not_satisfies_sphereSystem_of_isEmpty [IsEmpty ι] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (L : PseudoExpectation ι ℓ) : ¬ L.Satisfies (sphereSystem ι) := fun hL ↦ by
  have h := PseudoExpectation.apply_mul_sum_X_sq_sub_one hL (r := 1) (by simpa using hℓ)
  simp at h

omit [DecidableEq ι] in
/-- For empty `ι` the sphere system is `{-1 = 0}`, so it derives every `g`, of any size at least
`‖g‖₁`: `g = (-g) (‖v‖² - 1)`. -/
theorem derives_of_isEmpty [IsEmpty ι] (k : ℕ) {Z : ℝ} (g : MvPolynomial ι ℝ)
    (hZ : coeffNorm1 g ≤ Z) : Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) k 0 Z g := by
  have hs : (∑ i, X i ^ 2 - 1 : MvPolynomial ι ℝ) = -1 := by simp
  have hd : (-g).totalDegree + (∑ i, X i ^ 2 - 1 : MvPolynomial ι ℝ).totalDegree ≤ k := by
    rw [hs, eq_C_of_isEmpty (-g)]
    simp
  refine ((Derives.ideal (A := (System.eqs {∑ i, X i ^ 2 - 1} : System ι)) (q := 0)
    (Set.mem_singleton _) (-g) hd).congr (by rw [hs]; ring)).mono_size ?_
  rw [hs]
  simpa using hZ

omit [DecidableEq ι] in
/-- For empty `ι` and a probability measure `μ`, `‖c - E q(⟨X, v⟩)‖₁ = |c - q(0)| ≤ |c| + ‖q‖₁`. -/
theorem coeffNorm1_C_sub_momentExpect_le_of_isEmpty [IsEmpty ι] (μ : Measure (ι → ℝ))
    [IsProbabilityMeasure μ] (q : MvPolynomial (Fin 1) ℝ) (c : ℝ) :
    coeffNorm1 (C c - momentExpect (measureMoment μ)
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q)) ≤
      |c| + coeffNorm1 q := by
  have hp : (pairing : MvPolynomial ι (MvPolynomial ι ℝ)) = 0 := by simp [pairing]
  have hM : measureMoment μ 0 = 1 := by simp [measureMoment]
  have ha : aeval (fun _ : Fin 1 ↦ (0 : MvPolynomial ι (MvPolynomial ι ℝ))) q =
      C (C (constantCoeff q)) := by
    rw [← Pi.zero_def, aeval_zero, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [hp, ha, momentExpect_C, hM, one_smul, ← map_sub, coeffNorm1_C, constantCoeff_eq]
  exact (abs_sub _ _).trans (add_le_add le_rfl (abs_coeff_le_coeffNorm1 q 0))

omit [DecidableEq ι] in
/-- For empty `ι` and a probability measure `μ`, `{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ c` in every degree,
with size `(t + 1) (n + 1)^t (|c| + ‖q‖₁ E(1 + ‖X‖²)^m)` for all `t, m`. -/
theorem derives_sphere_of_isEmpty [IsEmpty ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (q : MvPolynomial (Fin 1) ℝ) (c : ℝ) (d t m : ℕ) :
    Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) d 0
      (((t : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ t *
        (|c| + coeffNorm1 q * ∫ x, (1 + ∑ i, x i ^ 2) ^ m ∂μ))
      (C c - momentExpect (measureMoment μ)
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q)) := by
  refine derives_of_isEmpty d _ ((coeffNorm1_C_sub_momentExpect_le_of_isEmpty μ q c).trans ?_)
  have hW : 0 ≤ |c| + coeffNorm1 q := add_nonneg (abs_nonneg c) (coeffNorm1_nonneg q)
  simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_add, add_zero, one_pow, mul_one,
    univ_eq_empty, sum_empty, integral_const, probReal_univ, smul_eq_mul]
  nlinarith [mul_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ t) hW]

end AntiConcentration

namespace Derives

open AntiConcentration

variable {ι : Type*} [Fintype ι]

/-- **Anti-concentration from the pseudo-expectation bound**: for a finite measure `μ` on `ℝ^ι`
with `E(1 + ‖X‖²)^m < ∞` for `X ∼ μ`, an even `q` of degree at most `m ≤ t`, if
every sphere pseudo-expectation of degree `2t` has `L E q(⟨X, v⟩) ≤ c`, then
`{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ c` in degree `2t`, with size
`(t + 1) (n + 1)^t (|c| + ‖q‖₁ E(1 + ‖X‖²)^m)`, `n = |ι|`. -/
theorem anti_concentration_of_apply_expect_le (μ : Measure (ι → ℝ))
    [IsFiniteMeasure μ] {q : MvPolynomial (Fin 1) ℝ}
    (hqe : ∀ n, Odd n → q.coeff (Finsupp.single 0 n) = 0) {m t : ℕ} (hq : q.totalDegree ≤ m)
    (hmt : m ≤ t) (hint : Integrable (fun x ↦ (1 + ∑ i, x i ^ 2) ^ m) μ)
    {c : ℝ}
    (h : ∀ L : PseudoExpectation ι (2 * t), L.Satisfies (sphereSystem ι) →
      L (momentExpect (measureMoment μ)
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q)) ≤ c) :
    Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) (2 * t) 0
      (((t : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ t *
        (|c| + coeffNorm1 q * ∫ x, (1 + ∑ i, x i ^ 2) ^ m ∂μ))
      (C c - momentExpect (measureMoment μ)
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q)) := by
  have hZ := mul_le_mul_of_nonneg_left (sphereNorm_C_sub_momentExpect_le hqe hq hmt c hint)
    (by positivity : (0 : ℝ) ≤ t + 1)
  rw [← mul_assoc] at hZ
  rcases isEmpty_or_nonempty ι with _ | _
  · refine derives_of_isEmpty _ _ (le_trans ?_ hZ)
    simp only [sphereNorm, Fintype.card_eq_zero, Nat.cast_zero, zero_add, one_pow, mul_one]
    exact le_mul_of_one_le_left (coeffNorm1_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg t))
  refine (Derives.of_forall_nonneg_pseudoExpectation_sphere_of_even ?_
    (fun d hd ↦ even_degree_of_mem_support _ hqe hq c hd) fun E hE ↦ ?_).mono_size hZ
  · exact (totalDegree_sub _ _).trans (max_le (by simp)
      ((totalDegree_momentExpect_aeval_pairing_le _ hq).trans (by omega)))
  · rw [map_sub, E.map_C]
    exact sub_nonneg.2 (h E hE)

variable [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ι → ℝ}
  {H : Ω → Matrix ι ι ℝ} {r : Ω → ι → ℝ} {m : ℕ} {q : MvPolynomial (Fin 1) ℝ}

/-- **Anti-concentration from a Stein pair**: for an even `q` of degree at most `m` with
`E q(Z_μ) ≤ A δ` and derivative bounds `B₁`, `B₂`, `η (B₁ + B₂) ≤ δ/4`, and `k ≥ steinIndex`:
`{‖v‖² = 1} ⊢ E q(⟨Y, v⟩) ≤ (A + 1) δ`, in degree `2m + 6k + 2`, with size
`(m + 3k + 2) (n + 1)^{m+3k+1} (|(A + 1) δ| + ‖q‖₁ E(1 + ‖Y‖²)^m)`, `n = |ι|`. -/
theorem anti_concentration_of_stein [IsProbabilityMeasure P]
    (hY : SteinPair P Y H r m) {Ks Kh η J α : ℝ} (hb : SteinBounds P H r Ks Kh η J α)
    (hqe : ∀ n, Odd n → q.coeff (Finsupp.single 0 n) = 0) (hq : q.totalDegree ≤ m)
    {A δ B₁ B₂ : ℝ} (hδ : 0 < δ) (hend : EndpointBound P Y q (A * δ))
    (hB₁ : DerivBound P Y (pderiv 0 q) m B₁) (hB₂ : DerivBound P Y (pderiv 0 (pderiv 0 q)) m B₂)
    (hB₁₀ : 0 ≤ B₁) (hB₂₀ : 0 ≤ B₂) (hη : η * (B₁ + B₂) ≤ δ / 4) {k : ℕ}
    (hk : steinIndex Ks Kh J α B₂ δ ≤ k) :
    Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) (2 * m + 6 * k + 2) 0
      (((m : ℝ) + 3 * k + 2) * ((Fintype.card ι : ℝ) + 1) ^ (m + 3 * k + 1) *
        (|(A + 1) * δ| + coeffNorm1 q * ∫ x, (1 + ∑ i, x i ^ 2) ^ m ∂(P.map Y)))
      (C ((A + 1) * δ) - momentExpect (measureMoment (P.map Y))
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q)) := by
  have hk1 : 1 ≤ k := (one_le_steinIndex Ks Kh J α B₂ δ).trans hk
  have hint : Integrable (fun x ↦ (1 + ∑ i, x i ^ 2) ^ m) (P.map Y) :=
    integrable_one_add_sum_sq_pow ((integrable_map_measure
      (Continuous.aestronglyMeasurable (by fun_prop)) hY.aemeasurable).2 hY.integrable_pow)
  rw [show 2 * m + 6 * k + 2 = 2 * (m + 3 * k + 1) by ring]
  refine (anti_concentration_of_apply_expect_le _ hqe hq (by omega) hint
    fun L hL ↦ apply_expect_le hY hb hq hδ hend hB₁ hB₂ hB₁₀ hB₂₀ hη hk (by omega) L
      hL).mono_size (le_of_eq ?_)
  push_cast
  ring

end Derives

end SoS

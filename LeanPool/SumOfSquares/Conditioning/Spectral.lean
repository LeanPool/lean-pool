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

public import LeanPool.SumOfSquares.Conditioning.Basic

/-!
# Spectral conditioning

Let `L` be a pseudo-expectation of degree `ℓ` on the sphere `‖v‖² = 1` (`SoS.sphereSystem`), with
mean `μ` and covariance `Σ` (`SoS.PseudoExpectation.cov`).

* **One spectral split** (`SoS.PseudoExpectation.exists_mixture_trace_cov_le`): for `ℓ ≥ 4` there
  are `ζ ≥ 0` with `Σ ≤ ζ I` and a mixture of degree `2 ⌊ℓ/2⌋ - 2` whose children have average
  covariance trace `∑ pᵢ Tr Σᵢ ≤ Tr Σ - ζ²`.
* **Spectral conditioning** (`SoS.PseudoExpectation.exists_mixture_cov_le`): for `k ≥ 1` and
  `ℓ ≥ 2k + 2`, `L` is a mixture of degree `ℓ - 2k` whose children have `Σᵢ ≤ ζᵢ I` with
  `∑ pᵢ ζᵢ ≤ k^{-1/2}`.

**Proof sketch.** One split: let `b` be a unit maximizer of `xᵀ Σ x` on the unit sphere (it exists
by compactness) and `ζ = bᵀ Σ b`, so `Σ ≤ ζ I`. The weights `r± = ‖v ± b‖²/4` are sums of squares
of degree `2` with `r₊ + r₋ = 1 + (‖v‖² - 1)/2`, so they partition `L`
(`SoS.PseudoExpectation.exists_mixture_of_partition_of_sphere`). With `x = ⟨b, μ⟩` the weights are
`p± = (1 ± x)/2`, and `L (r± v) - p± μ = ± Σ b / 2`, so a child of positive weight has
`p± ‖μ± - μ‖² = ‖Σ b‖²/(4 p±)`. If both weights are positive, `p₊ + p₋ = 1` gives
`∑ p± ‖μ± - μ‖² ≥ ‖Σ b‖² ≥ (bᵀ Σ b)² = ζ²`; if one vanishes, zero factors give `Σ b = 0`, so
`ζ = 0`. The total covariance identity `Σ = ∑ pᵢ (Σᵢ + (μᵢ - μ)(μᵢ - μ)ᵀ)` turns this into the
trace drop. Spectral conditioning: split every child, level after level. At level `t` let
`Zₜ = ∑ pᵢ ζᵢ²`; the average trace starts at `Tr Σ ≤ 1`, drops by `Zₜ` at each level, and stays
`≥ 0`, so one of the levels `0, …, k - 1` has `Zₜ ≤ 1/k`. Cauchy–Schwarz,
`(∑ pᵢ ζᵢ)² ≤ ∑ pᵢ ζᵢ²`, gives the bound at that level, of degree `2 ⌊ℓ/2⌋ - 2t ≥ ℓ - 2k`.

## References

* [S. Tiegel, *Dimension-independent anti-concentration certificates for log-concave
  distributions*][Tie26]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix

namespace PseudoExpectation

open Conditioning

namespace Spectral

variable {ι : Type*} [Fintype ι]

/-- A quadratic form attains its maximum on the unit sphere. -/
theorem exists_max_sphere [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ b : ι → ℝ, ∑ i, b i ^ 2 = 1 ∧
      ∀ x : ι → ℝ, ∑ i, x i ^ 2 = 1 → x ⬝ᵥ (A *ᵥ x) ≤ b ⬝ᵥ (A *ᵥ b) := by
  classical
  set S : Set (ι → ℝ) := {x | ∑ i, x i ^ 2 = 1}
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact (single_le_sum (fun j _ ↦ sq_nonneg (x j)) (mem_univ i)).trans_eq hx
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : S.Nonempty := ⟨Pi.single i₀ 1, by
    simp only [S, Set.mem_ofPred_eq]
    rw [Fintype.sum_eq_single i₀ fun j hj ↦ by simp [hj]]
    simp⟩
  obtain ⟨b, hb, hmax⟩ := hS.exists_isMaxOn hne
    (by fun_prop : Continuous fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x)).continuousOn
  exact ⟨b, hb, fun x hx ↦ isMaxOn_iff.1 hmax x hx⟩

/-- A symmetric matrix whose quadratic form is at most `ζ` on the unit sphere has `A ≤ ζ I`. -/
theorem posSemidef_smul_one_sub [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {ζ : ℝ}
    (h : ∀ x : ι → ℝ, ∑ i, x i ^ 2 = 1 → x ⬝ᵥ (A *ᵥ x) ≤ ζ) :
    (ζ • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · refine IsHermitian.ext fun i j ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij, Ne.symm hij] using hA.apply i j
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  rcases eq_or_ne (∑ i, x i ^ 2) 0 with h0 | h0
  · have hx : x = 0 := funext fun i ↦ by
      have := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j)).1 h0 i (mem_univ i)
      simpa using this
    simp [hx]
  set t := √(∑ i, x i ^ 2)
  have ht : 0 < t := Real.sqrt_pos.2 (lt_of_le_of_ne (sum_nonneg fun i _ ↦ sq_nonneg _) h0.symm)
  have ht2 : t ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _)
  have hy : ∑ i, (t⁻¹ • x) i ^ 2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, ← ht2]
    field_simp
  have := h _ hy
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
  rw [hxx, ← ht2]
  have e : x ⬝ᵥ (A *ᵥ x) = t ^ 2 * (t⁻¹ * (t⁻¹ * (x ⬝ᵥ (A *ᵥ x)))) := by field_simp
  rw [e, mul_comm ζ]
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- A sphere pseudo-expectation needs a nonempty index type. -/
theorem nonempty_of_satisfies {ℓ : ℕ} {L : PseudoExpectation ι ℓ}
    (hL : L.Satisfies (sphereSystem ι)) : Nonempty ι := by
  by_contra hι
  rw [not_nonempty_iff] at hι
  have h0 := hL.2 _ rfl 1 (by simp [Finset.univ_eq_empty])
  simp [Finset.univ_eq_empty] at h0

/-- `(∑ pᵢ ζᵢ)² ≤ ∑ pᵢ ζᵢ²` for probability weights. -/
theorem sq_sum_mul_le {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (ζ : Fin n → ℝ) : (∑ i, p i * ζ i) ^ 2 ≤ ∑ i, p i * ζ i ^ 2 := by
  have e : ∀ m : ℝ, ∑ i, p i * (ζ i - m) ^ 2 =
      ∑ i, p i * ζ i ^ 2 - 2 * m * ∑ i, p i * ζ i + m ^ 2 * ∑ i, p i := fun m ↦ by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h : 0 ≤ ∑ i, p i * (ζ i - ∑ i, p i * ζ i) ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _)
  rw [e, h1] at h
  nlinarith

/-! ### One split -/

variable {ℓ : ℕ} {L : PseudoExpectation ι ℓ}

/-- The splitting weight `‖v + c b‖²/4`, expanded with `‖b‖ = 1` and `c² = 1`. -/
private noncomputable def splitWeight (b : ι → ℝ) (c : ℝ) : MvPolynomial ι ℝ :=
  C 4⁻¹ * ∑ i, X i ^ 2 + C (c / 2) * linForm b + C 4⁻¹

/-- The sign `±1` of the two halves of a split. -/
private def sgn (j : Bool) : ℝ := if j then 1 else -1

private theorem sgn_sq (j : Bool) : sgn j ^ 2 = 1 := by cases j <;> norm_num [sgn]

private theorem splitWeight_eq {b : ι → ℝ} (hb : ∑ i, b i ^ 2 = 1) {c : ℝ} (hc : c ^ 2 = 1) :
    splitWeight b c = ∑ i, (C 2⁻¹ * (X i + C (c * b i))) ^ 2 := by
  refine MvPolynomial.funext fun x ↦ ?_
  have e : ∀ i, (2⁻¹ * (x i + c * b i)) ^ 2 =
      4⁻¹ * x i ^ 2 + c / 2 * (b i * x i) + 4⁻¹ * c ^ 2 * b i ^ 2 := fun i ↦ by ring
  simp only [splitWeight, map_add, map_mul, map_sum, map_pow, eval_C, eval_X, eval_linForm, e,
    sum_add_distrib, ← mul_sum, hb, hc, dotProduct, mul_one]

private theorem isSumSq_splitWeight {b : ι → ℝ} (hb : ∑ i, b i ^ 2 = 1) {c : ℝ} (hc : c ^ 2 = 1) :
    IsSumSq (splitWeight b c) := by
  rw [splitWeight_eq hb hc]
  exact IsSumSq.sum_sq _ _

private theorem totalDegree_splitWeight_le (b : ι → ℝ) (c : ℝ) :
    (splitWeight b c).totalDegree ≤ 2 := by
  refine (totalDegree_add_le_of_le (totalDegree_add_le_of_le
    ((totalDegree_C_mul_le _ _).trans totalDegree_sum_X_sq_le)
    ((totalDegree_C_mul_le _ _).trans ((totalDegree_linForm_le b).trans one_le_two)))
    (totalDegree_C _).le).trans ?_
  simp

/-- The two splitting weights sum to `1 + (‖v‖² - 1)/2`. -/
private theorem sum_splitWeight (b : ι → ℝ) :
    ∑ j : Bool, splitWeight b (sgn j) = 1 + (∑ i, X i ^ 2 - 1) * C 2⁻¹ := by
  refine MvPolynomial.funext fun x ↦ ?_
  simp only [Fintype.sum_bool, splitWeight, sgn, ite_true, Bool.false_eq_true, ite_false]
  simp only [map_add, map_mul, map_sub, _root_.map_one, eval_C]
  ring

private theorem apply_splitWeight (hL : L.Satisfies (sphereSystem ι)) (hℓ : 2 ≤ ℓ) (b : ι → ℝ)
    (c : ℝ) :
    L (splitWeight b c) = 2⁻¹ + c / 2 * (b ⬝ᵥ L.mean) := by
  have h := apply_sum_X_sq_pow_mul hL 1 (f := 1) (by simpa using hℓ)
  rw [pow_one, mul_one, map_one] at h
  rw [splitWeight, map_add, map_add, map_C_mul, map_C_mul, h, apply_linForm, map_C]
  ring

/-- `L (⟨b, v⟩ vₐ) = (M b)ₐ`. -/
private theorem apply_linForm_mul_X (b : ι → ℝ) (a : ι) :
    L (linForm b * X a) = (L.secondMoment *ᵥ b) a := by
  simp only [linForm, sum_mul, map_sum, mul_assoc, map_C_mul, mulVec, dotProduct, secondMoment,
    of_apply]
  exact sum_congr rfl fun c _ ↦ by rw [mul_comm (X c), mul_comm]

private theorem apply_splitWeight_mul_X (hL : L.Satisfies (sphereSystem ι)) (hℓ : 3 ≤ ℓ) (b : ι → ℝ)
    (c : ℝ) (a : ι) :
    L (splitWeight b c * X a) = 2⁻¹ * L.mean a + c / 2 * (L.secondMoment *ᵥ b) a := by
  have h := apply_sum_X_sq_pow_mul hL 1 (f := X a) (by rw [totalDegree_X]; omega)
  rw [pow_one] at h
  rw [show splitWeight b c * X a = C 4⁻¹ * ((∑ i, X i ^ 2) * X a) +
      C (c / 2) * (linForm b * X a) + C 4⁻¹ * X a by rw [splitWeight]; ring,
    map_add, map_add, map_C_mul, map_C_mul, map_C_mul, h, apply_linForm_mul_X]
  simp only [mean]
  ring

/-- The first moment of a split child, centred: `L (r vₐ) - L r μₐ = (c/2) (Σ b)ₐ`. -/
private theorem apply_splitWeight_mul_X_sub (hL : L.Satisfies (sphereSystem ι)) (hℓ : 3 ≤ ℓ)
    (b : ι → ℝ) (c : ℝ) (a : ι) :
    L (splitWeight b c * X a) - L (splitWeight b c) * L.mean a = c / 2 * (L.cov *ᵥ b) a := by
  rw [apply_splitWeight_mul_X hL hℓ, apply_splitWeight hL (by omega), cov, sub_mulVec,
    vecMulVec_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    dotProduct_comm b]
  ring

/-- A split child of positive weight `p` moves the mean by `(c/2) Σ b / p`, so
`p ‖μ' - μ‖² = ‖Σ b‖²/(4 p)`. -/
private theorem mul_dotProduct_sub_eq {p c : ℝ} (hp : 0 < p) (hc : c ^ 2 = 1) {m μ y w : ι → ℝ}
    (hm : ∀ a, m a = y a / p) (hy : ∀ a, y a - p * μ a = c / 2 * w a) :
    p * ((m - μ) ⬝ᵥ (m - μ)) = (w ⬝ᵥ w) / (4 * p) := by
  have e : ∀ a, m a - μ a = c / 2 * w a / p := fun a ↦ by
    rw [hm a, eq_div_iff hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne', ← hy a]
    ring
  simp only [dotProduct, Pi.sub_apply, e, mul_sum, sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  field_simp
  linear_combination (4 * w a ^ 2) * hc

/-- `N ≤ N/(4p) + N/(4q)` for `p, q > 0` with `p + q = 1`. -/
private theorem le_div_add_div {N p q : ℝ} (hN : 0 ≤ N) (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) :
    N ≤ N / (4 * p) + N / (4 * q) := by
  have h1 : 4 * p * q ≤ 1 := by nlinarith [sq_nonneg (p - q)]
  have h2 : N * p + N * q = N := by rw [← mul_add, hpq, mul_one]
  rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hN]

/-- The trace drop of the split: `(bᵀ Σ b)² ≤ ∑ pₓ ‖μₓ - μ‖²` over the children of the partition
by the weights `‖v ± b‖²/4`. -/
private theorem sq_le_sum_mul_dotProduct (hL : L.Satisfies (sphereSystem ι)) (hℓ : 4 ≤ ℓ)
    {b : ι → ℝ} (hb : ∑ i, b i ^ 2 = 1) {ℓ' : ℕ} (Q : L.Mixture (sphereSystem ι) ℓ')
    (e : Fin Q.n ≃ {j // 0 < L (splitWeight b (sgn j))})
    (hQ : ∀ x, Q.p x = L (splitWeight b (sgn (e x))) ∧ ∀ f, Q.child x f =
      L (splitWeight b (sgn (e x)) * f) / L (splitWeight b (sgn (e x)))) :
    (b ⬝ᵥ (L.cov *ᵥ b)) ^ 2 ≤
      ∑ x, Q.p x * (((Q.child x).mean - L.mean) ⬝ᵥ ((Q.child x).mean - L.mean)) := by
  set w := L.cov *ᵥ b
  have hN : 0 ≤ w ⬝ᵥ w := sum_nonneg fun a _ ↦ mul_self_nonneg _
  have hterm : ∀ x, Q.p x * (((Q.child x).mean - L.mean) ⬝ᵥ ((Q.child x).mean - L.mean)) =
      (w ⬝ᵥ w) / (4 * L (splitWeight b (sgn (e x)))) := fun x ↦ by
    rw [(hQ x).1]
    exact mul_dotProduct_sub_eq (e x).property (sgn_sq _) (fun a ↦ (hQ x).2 (X a))
      (fun a ↦ apply_splitWeight_mul_X_sub hL (by omega) b _ a)
  rw [sum_congr rfl fun x _ ↦ hterm x,
    e.sum_comp (fun j ↦ (w ⬝ᵥ w) / (4 * L (splitWeight b (sgn j.val))))]
  by_cases hζ : b ⬝ᵥ w = 0
  · rw [hζ, sq, zero_mul]
    exact sum_nonneg fun j _ ↦ div_nonneg hN (by linarith [j.property])
  have hpos : ∀ j, 0 < L (splitWeight b (sgn j)) := fun j ↦ by
    refine (L.nonneg_of_isSumSq (isSumSq_splitWeight hb (sgn_sq j))
      ((totalDegree_splitWeight_le b _).trans (by omega))).lt_of_ne' fun h0 ↦ hζ ?_
    have hw : w = 0 := funext fun a ↦ by
      have h1 := apply_splitWeight_mul_X_sub hL (by omega) b (sgn j) a
      rw [apply_mul_eq_zero_of_isSumSq hL (isSumSq_splitWeight hb (sgn_sq j))
        (totalDegree_splitWeight_le b _) h0 (by rw [totalDegree_X]; omega), h0, zero_mul,
        sub_zero, eq_comm, mul_eq_zero] at h1
      exact h1.resolve_left (by cases j <;> norm_num [sgn])
    rw [hw, dotProduct_zero]
  rw [← Finset.sum_subtype univ (fun j ↦ by simp [hpos j])
    (fun j ↦ (w ⬝ᵥ w) / (4 * L (splitWeight b (sgn j)))), Fintype.sum_bool]
  have hcs : (b ⬝ᵥ w) ^ 2 ≤ w ⬝ᵥ w := by
    have := sum_mul_sq_le_sq_mul_sq univ b w
    rw [hb, one_mul] at this
    simpa [dotProduct, sq] using this
  refine hcs.trans (le_div_add_div hN (hpos true) (hpos false) ?_)
  rw [apply_splitWeight hL (by omega), apply_splitWeight hL (by omega)]
  norm_num [sgn]
  ring

end Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : ℕ} (L : PseudoExpectation ι ℓ)

/-- **One spectral split**: for `ℓ ≥ 4` there are `ζ ≥ 0` with `Σ ≤ ζ I` and a mixture of degree
`2 ⌊ℓ/2⌋ - 2` whose children have average covariance trace at most `Tr Σ - ζ²`. -/
theorem exists_mixture_trace_cov_le (hL : L.Satisfies (sphereSystem ι)) (hℓ : 4 ≤ ℓ) :
    ∃ ζ : ℝ, 0 ≤ ζ ∧ (ζ • (1 : Matrix ι ι ℝ) - L.cov).PosSemidef ∧
      ∃ Q : L.Mixture (sphereSystem ι) (2 * (ℓ / 2) - 2),
        ∑ i, Q.p i * (Q.child i).cov.trace ≤ L.cov.trace - ζ ^ 2 := by
  have := Spectral.nonempty_of_satisfies hL
  have hcov := L.posSemidef_cov (by omega)
  obtain ⟨b, hb, hmax⟩ := Spectral.exists_max_sphere L.cov
  obtain ⟨Q, e, hQ⟩ := L.exists_mixture_of_partition_of_sphere hL
    (r := fun j ↦ Spectral.splitWeight b (Spectral.sgn j))
    (fun j ↦ Spectral.isSumSq_splitWeight hb (Spectral.sgn_sq j))
    (fun j ↦ Spectral.totalDegree_splitWeight_le b _) (Spectral.sum_splitWeight b)
    (by omega : 2 + (2 * (ℓ / 2) - 2) ≤ 2 * (ℓ / 2))
  refine ⟨b ⬝ᵥ (L.cov *ᵥ b), by simpa using hcov.dotProduct_mulVec_nonneg b,
    Spectral.posSemidef_smul_one_sub hcov.1 hmax, Q, ?_⟩
  have htr := congrArg trace (Q.cov_eq (by omega))
  simp only [trace_sum, trace_smul, trace_add, trace_vecMulVec, smul_eq_mul, mul_add,
    sum_add_distrib] at htr
  have := Spectral.sq_le_sum_mul_dotProduct hL hℓ hb Q e hQ
  linarith

namespace Spectral

variable {L}

/-- The conclusion of spectral conditioning, at degree `m`. -/
private def Good (L : PseudoExpectation ι ℓ) (m k : ℕ) : Prop :=
  ∃ (Q : L.Mixture (sphereSystem ι) m) (ζ : Fin Q.n → ℝ), (∀ i, 0 ≤ ζ i) ∧
    (∀ i, (ζ i • (1 : Matrix ι ι ℝ) - (Q.child i).cov).PosSemidef) ∧ ∑ i, Q.p i * ζ i ≤ 1 / √k

/-- A level with `∑ pᵢ ζᵢ² ≤ 1/k` gives `∑ pᵢ ζᵢ ≤ k^{-1/2}`. -/
private theorem good_of_sum_sq_le {m D k : ℕ} (Q : L.Mixture (sphereSystem ι) D)
    (hD : m ≤ D) {ζ : Fin Q.n → ℝ} (h0 : ∀ i, 0 ≤ ζ i)
    (hpsd : ∀ i, (ζ i • (1 : Matrix ι ι ℝ) - (Q.child i).cov).PosSemidef)
    (hZ : ∑ i, Q.p i * ζ i ^ 2 ≤ 1 / k) : Good L m k := by
  refine ⟨Q.mono hD, ζ, h0, hpsd, ?_⟩
  have h := sq_sum_mul_le Q.p_nonneg Q.sum_p ζ
  calc ∑ i, (Q.mono hD).p i * ζ i = ∑ i, Q.p i * ζ i := rfl
    _ ≤ √(1 / k) := (le_abs_self _).trans (Real.abs_le_sqrt (h.trans hZ))
    _ = 1 / √k := by rw [one_div, Real.sqrt_inv, one_div]

/-- One spectral split of every child of a mixture. -/
private theorem exists_step {D : ℕ} (Q : L.Mixture (sphereSystem ι) D) (hD : 4 ≤ D) :
    ∃ ζ : Fin Q.n → ℝ, (∀ i, 0 ≤ ζ i) ∧
      (∀ i, (ζ i • (1 : Matrix ι ι ℝ) - (Q.child i).cov).PosSemidef) ∧
      ∃ Q' : L.Mixture (sphereSystem ι) (2 * (D / 2) - 2), ∑ x, Q'.p x * (Q'.child x).cov.trace ≤
        ∑ i, Q.p i * (Q.child i).cov.trace - ∑ i, Q.p i * ζ i ^ 2 := by
  choose ζ h0 hpsd R hR using fun i ↦ (Q.child i).exists_mixture_trace_cov_le (Q.satisfies i) hD
  obtain ⟨T, e, hT⟩ := Q.exists_comp R (by omega)
  refine ⟨ζ, h0, hpsd, T, ?_⟩
  have hsum : ∑ x, T.p x * (T.child x).cov.trace =
      ∑ i, Q.p i * ∑ j, (R i).p j * ((R i).child j).cov.trace := by
    rw [sum_congr rfl fun x _ ↦ by rw [(hT x).1, (hT x).2, mul_assoc],
      e.sum_comp (fun y ↦ Q.p y.1 * ((R y.1).p y.2 * ((R y.1).child y.2).cov.trace)),
      Fintype.sum_sigma]
    simp only [mul_sum]
  rw [hsum, ← sum_sub_distrib]
  exact sum_le_sum fun i _ ↦ by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hR i) (Q.p_nonneg i)

/-- The iteration over levels `t < k`: either some level is good, or at level `t` the average
covariance trace is at most `1 - t/k`. -/
private theorem iterate (hL : L.Satisfies (sphereSystem ι)) {k : ℕ} (hk : 1 ≤ k)
    (hℓ : 2 * k + 2 ≤ ℓ) (t : ℕ) (ht : t + 1 ≤ k) : Good L (ℓ - 2 * k) k ∨
      ∃ Q : L.Mixture (sphereSystem ι) (2 * (ℓ / 2) - 2 * t),
        ∑ i, Q.p i * (Q.child i).cov.trace + t / k ≤ 1 := by
  induction t with
  | zero =>
    refine Or.inr ⟨Mixture.single hL (by omega), ?_⟩
    change ∑ _i : Fin 1, (1 : ℝ) * L.cov.trace + ((0 : ℕ) : ℝ) / k ≤ 1
    simpa using trace_cov_le_one hL (by omega)
  | succ t ih =>
    rcases ih (by omega) with hg | ⟨Q, hQ⟩
    · exact Or.inl hg
    obtain ⟨ζ, h0, hpsd, Q', hQ'⟩ := exists_step Q (by omega)
    by_cases hZ : ∑ i, Q.p i * ζ i ^ 2 ≤ 1 / k
    · exact Or.inl (good_of_sum_sq_le Q (by omega) h0 hpsd hZ)
    refine Or.inr ⟨Q'.mono (by omega), ?_⟩
    change ∑ x, Q'.p x * (Q'.child x).cov.trace + _ ≤ 1
    have : ((t + 1 : ℕ) : ℝ) / k = t / k + 1 / k := by push_cast; ring
    linarith

end Spectral

/-- **Spectral conditioning**: for `k ≥ 1` and `ℓ ≥ 2k + 2`, a sphere pseudo-expectation is a
mixture of degree `ℓ - 2k` whose children have `Σᵢ ≤ ζᵢ I` with `∑ pᵢ ζᵢ ≤ k^{-1/2}`.

Known; in [Tie26, Lemma 4.5], by a partition by sums of squares of degree `2k`, which gives a
mixture. -/
theorem exists_mixture_cov_le (hL : L.Satisfies (sphereSystem ι)) {k : ℕ} (hk : 1 ≤ k)
    (hℓ : 2 * k + 2 ≤ ℓ) :
    ∃ (Q : L.Mixture (sphereSystem ι) (ℓ - 2 * k)) (ζ : Fin Q.n → ℝ), (∀ i, 0 ≤ ζ i) ∧
      (∀ i, (ζ i • (1 : Matrix ι ι ℝ) - (Q.child i).cov).PosSemidef) ∧
      ∑ i, Q.p i * ζ i ≤ 1 / √k := by
  rcases Spectral.iterate hL hk hℓ (k - 1) (by omega) with hg | ⟨Q, hQ⟩
  · exact hg
  obtain ⟨ζ, h0, hpsd, Q', hQ'⟩ := Spectral.exists_step Q (by omega)
  refine Spectral.good_of_sum_sq_le Q (by omega) h0 hpsd ?_
  have hΦ : 0 ≤ ∑ x, Q'.p x * (Q'.child x).cov.trace := sum_nonneg fun x _ ↦
    mul_nonneg (Q'.p_nonneg x) ((Q'.child x).posSemidef_cov (by omega)).trace_nonneg
  have hk' : ((k - 1 : ℕ) : ℝ) / k = 1 - 1 / k := by
    rw [Nat.cast_sub hk, Nat.cast_one, sub_div, div_self (by positivity)]
  linarith

end PseudoExpectation

end SoS

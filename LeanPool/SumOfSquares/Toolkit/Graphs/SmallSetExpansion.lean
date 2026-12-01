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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Quadratic

/-!
# Hypercontractivity implies small-set expansion

Let `V` be a finite set with weights `p_v ≥ 0` (such as a probability distribution), so that
`E_p h = ∑_v p_v h_v` and `⟨h, h'⟩_p = E_p[h h']`. Real matrices `G` and `M` on `V` act by
`(Gy)(v) = ∑_w G_{vw} y(w)`. A function `f` with values in `{-1, 0, 1}` on `V` is given by its
values `f(v) = X v` and the equalities `f(v)³ = f(v)`.

* **Small-set expansion from hypercontractivity**
  (`SoS.Derives.small_set_expansion_of_hypercontractive`): if
  `⟨y, Gy⟩_p ≤ λ E_p y² + ⟨y, My⟩_p` for every real vector `y`, then for all reals `K` and
  `ε > 0`,
  `{f(v)³ = f(v)}_v ∪ {E_p (Mf)⁴ ≤ K (E_p f²)²} ⊢
    ⟨f, Gf⟩_p ≤ λ E_p f² + E_p f² (3ε/4 + K E_p f²/(4ε³))`,
  in degree `4`, with at most one hypothesis in each term of the proof, and size
  `P (|λ| + g + (5 (ε + m)⁴ + |K| P)/ε³)`, with `P = ∑_v p_v`, `g = ∑_{v,w} |G_{vw}|`, and
  `m = ∑_{v,w} |M_{vw}|`.

The spectral hypothesis holds, for instance, for weights `p_v > 0`, a matrix `G` with
`p_v G_{vw} = p_w G_{wv}` (self-adjoint for `⟨·, ·⟩_p`) and eigenvalues at most `1 + λ` (such as a
`p`-reversible Markov chain and `λ ≥ 0`), and the `⟨·, ·⟩_p`-orthogonal projection `M` onto the
span of its eigenvectors with eigenvalue greater than `λ`. The hypothesis
`E_p (Mf)⁴ ≤ K (E_p f²)²` is then `(2, 4)`-hypercontractivity of that projection. The
noisy-hypercube Fact `SoS.Derives.small_set_expansion` is the case `G = M = T_ρ` with uniform
weights, `λ = 0`, and `K = 1`, where the hypothesis is `(2, 4)`-hypercontractivity, proved from no
hypotheses for `3ρ² ≤ 1` (`SoS.Derives.hypercontractive`).

For an actual function with `K E_p f² > 0`, `ε = (K E_p f²)^{1/4}` gives
`⟨f, Gf⟩_p ≤ λ E_p f² + K^{1/4} (E_p f²)^{5/4}`. For a Markov chain `G` and the indicator of a set
of `p`-measure `μ`, a step of `G` from a `p`-random point of the set stays in it with probability
at most `λ + (K μ)^{1/4}`.

**Proof.**
* The spectral hypothesis: `λ E_p f² + ⟨f, Mf⟩_p - ⟨f, Gf⟩_p` is a quadratic form that is
  nonnegative on every real vector, so a sum of squares (`SoS.Derives.quadratic`).
* Young's inequality `4ε³ y z ≤ 3ε⁴ y² + z⁴` modulo `y³ = y`:
  `3ε⁴ y² + z⁴ - 4ε³ y z = (εy - z)² (2ε² y² + (εy + z)²) + (4ε³ z - 3ε⁴ y)(y³ - y)`, at
  `y = f(v)` and `z = (Mf)(v)`, averaged with the weights `p_v`:
  `⟨f, Mf⟩_p ≤ (3ε/4) E_p f² + E_p (Mf)⁴/(4ε³)`.
* The hypothesis: `E_p (Mf)⁴ ≤ K (E_p f²)²`.

## References

* [M. Bafna, B. Barak, P. K. Kothari, T. Schramm, and D. Steurer, *Playing unique games on certified
  small-set expanders*][BBKSS21]
* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Derives

/-- **Young's inequality** `4ε³ y z ≤ 3ε⁴ y² + z⁴` modulo `y³ = y`, for a linear `z`. -/
theorem young_of_mem {σ : Type*} {A : System σ} {a : σ} (ha : (X a ^ 3 - X a) ∈ A.eq)
    {z : MvPolynomial σ ℝ} (hz : z.totalDegree ≤ 1) {B : ℝ} (hB : coeffNorm1 z ≤ B) {ε : ℝ}
    (hε : 0 ≤ ε) :
    Derives A 4 0 (17 * (ε + B) ^ 4)
      (3 * C ε ^ 4 * X a ^ 2 + z ^ 4 - 4 * C ε ^ 3 * X a * z) := by
  have hB0 : 0 ≤ B := (coeffNorm1_nonneg z).trans hB
  have hyn : coeffNorm1 (C ε * X a : MvPolynomial σ ℝ) = ε := by
    rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_of_nonneg hε]
  have hεyd : (C ε * X a : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
    (totalDegree_C_mul_le _ _).trans (totalDegree_X a).le
  set u : MvPolynomial σ ℝ := C ε * X a - z
  set v : MvPolynomial σ ℝ := C (2 * ε ^ 2) * X a ^ 2 + (C ε * X a + z) ^ 2
  set r : MvPolynomial σ ℝ := C (4 * ε ^ 3) * z - C (3 * ε ^ 4) * X a
  have hsos : IsSumSq (u ^ 2 * v) :=
    (IsSumSq.sq u).mul (((isSumSq_C (by positivity)).mul (IsSumSq.sq _)).add (IsSumSq.sq _))
  have hud : u.totalDegree ≤ 1 := (totalDegree_sub_le_of_le hεyd hz).trans_eq (max_self 1)
  have hun : coeffNorm1 u ≤ ε + B := coeffNorm1_sub_le_of_le hyn.le hB
  have hvd : v.totalDegree ≤ 2 := (totalDegree_add_le_of_le
    ((totalDegree_C_mul_le _ _).trans (totalDegree_X_pow _ _).le)
    (totalDegree_pow_le_of_le 2 ((totalDegree_add_le_of_le hεyd hz).trans_eq (max_self 1)))).trans
    (by norm_num)
  have hvn : coeffNorm1 v ≤ 3 * (ε + B) ^ 2 := by
    have h₁ : coeffNorm1 (C (2 * ε ^ 2) * X a ^ 2 : MvPolynomial σ ℝ) = 2 * ε ^ 2 := by
      rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (by positivity)]
    have h₂ := coeffNorm1_pow_le_of_le (coeffNorm1_add_le_of_le hyn.le hB) 2
    have h₃ : ε ^ 2 ≤ (ε + B) ^ 2 := pow_le_pow_left₀ hε (by linarith) 2
    linarith [coeffNorm1_add_le_of_le h₁.le h₂]
  have hrn : coeffNorm1 r ≤ 7 * (ε + B) ^ 4 := by
    refine (coeffNorm1_sub_le _ _).trans ?_
    rw [coeffNorm1_C_mul, coeffNorm1_C_mul, coeffNorm1_X, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), mul_one]
    have h1 : ε ^ 3 * B ≤ (ε + B) ^ 4 := by
      rw [pow_succ (ε + B) 3]
      exact mul_le_mul (pow_le_pow_left₀ hε (by linarith) 3) (by linarith) hB0
        (pow_nonneg (by linarith) 3)
    have h2 : ε ^ 4 ≤ (ε + B) ^ 4 := pow_le_pow_left₀ hε (by linarith) 4
    linarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 4 * ε ^ 3)]
  have hrd : r.totalDegree ≤ 1 := (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans hz)
    ((totalDegree_C_mul_le _ _).trans (totalDegree_X a).le)).trans_eq (max_self 1)
  have hhd : (X a ^ 3 - X a : MvPolynomial σ ℝ).totalDegree ≤ 3 :=
    (totalDegree_sub_le_of_le (totalDegree_X_pow _ _).le (totalDegree_X a).le).trans
      (by norm_num)
  have hhn : coeffNorm1 (X a ^ 3 - X a : MvPolynomial σ ℝ) ≤ 2 :=
    (coeffNorm1_sub_le_of_le (coeffNorm1_X_pow a 3).le (coeffNorm1_X a).le).trans_eq
      one_add_one_eq_two
  have h₁ := of_isSumSq (k := 4) (q := 0) A hsos
    ((totalDegree_mul_le_of_le (totalDegree_pow_le_of_le 2 hud) hvd).trans (by norm_num))
    (coeffNorm1_mul_le_of_le (coeffNorm1_pow_le_of_le hun 2) hvn)
  have h₂ := ideal (k := 4) (q := 0) ha r (by omega)
  refine ((h₁.add h₂).mono_size ?_).congr ?_
  · have := mul_le_mul hrn hhn (coeffNorm1_nonneg _) (by positivity)
    linarith
  · simp only [u, v, r, map_mul, map_pow, map_ofNat]
    ring

end Derives

variable {V : Type*} [Fintype V]

/-! ### Degrees and sizes -/

/-- `(My)(v) = ∑_w M_{vw} y(w)` is linear. -/
private theorem totalDegree_mulVec_le (M : Matrix V V ℝ) (v : V) :
    (∑ w, C (M v w) * X w : MvPolynomial V ℝ).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun w _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X w).le

/-- `‖(My)(v)‖₁ ≤ ∑_{v,w} |M_{vw}|`. -/
private theorem coeffNorm1_mulVec_le (M : Matrix V V ℝ) (v : V) :
    coeffNorm1 (∑ w, C (M v w) * X w : MvPolynomial V ℝ) ≤ ∑ v, ∑ w, |M v w| :=
  calc coeffNorm1 (∑ w, C (M v w) * X w : MvPolynomial V ℝ)
      ≤ ∑ w, coeffNorm1 (C (M v w) * X w : MvPolynomial V ℝ) := coeffNorm1_sum_le _ _
    _ = ∑ w, |M v w| := sum_congr rfl fun w _ ↦ by rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one]
    _ ≤ ∑ v, ∑ w, |M v w| := single_le_sum (f := fun v ↦ ∑ w, |M v w|)
        (fun v _ ↦ sum_nonneg fun w _ ↦ abs_nonneg _) (mem_univ v)

/-- `E_p y² = ∑_v p_v y(v)²` has degree at most `2`. -/
private theorem totalDegree_expect_sq_le (p : V → ℝ) :
    (∑ v, C (p v) * X v ^ 2 : MvPolynomial V ℝ).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun v _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow v 2).le

/-- `‖E_p y²‖₁ = ∑_v p_v`. -/
private theorem coeffNorm1_expect_sq_le {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    coeffNorm1 (∑ v, C (p v) * X v ^ 2 : MvPolynomial V ℝ) ≤ ∑ v, p v :=
  (coeffNorm1_sum_le _ _).trans_eq (sum_congr rfl fun v _ ↦ by
    rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (hp v)])

/-- `⟨y, My⟩_p = ∑_v p_v y(v) (My)(v)` has degree at most `2`. -/
private theorem totalDegree_inner_mulVec_le (p : V → ℝ) (M : Matrix V V ℝ) :
    (∑ v, C (p v) * X v * ∑ w, C (M v w) * X w : MvPolynomial V ℝ).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun v _ ↦ totalDegree_mul_le_of_le
    ((totalDegree_C_mul_le _ _).trans (totalDegree_X v).le) (totalDegree_mulVec_le M v)

/-- `‖⟨y, My⟩_p‖₁ ≤ (∑_v p_v) ∑_{v,w} |M_{vw}|`. -/
private theorem coeffNorm1_inner_mulVec_le {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (M : Matrix V V ℝ) :
    coeffNorm1 (∑ v, C (p v) * X v * ∑ w, C (M v w) * X w : MvPolynomial V ℝ) ≤
      (∑ v, p v) * ∑ v, ∑ w, |M v w| := by
  rw [sum_mul]
  refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun v _ ↦
    coeffNorm1_mul_le_of_le ?_ (coeffNorm1_mulVec_le M v))
  rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_of_nonneg (hp v)]

/-- The hypothesis `K (E_p y²)² - E_p (My)⁴` has degree at most `4`. -/
private theorem totalDegree_hyp_le (p : V → ℝ) (M : Matrix V V ℝ) (K : ℝ) :
    (C K * (∑ v, C (p v) * X v ^ 2) ^ 2 - ∑ v, C (p v) * (∑ w, C (M v w) * X w) ^ 4 :
      MvPolynomial V ℝ).totalDegree ≤ 4 :=
  (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans
    (totalDegree_pow_le_of_le 2 (totalDegree_expect_sq_le p)))
    (totalDegree_finsetSum_le fun v _ ↦ (totalDegree_C_mul_le _ _).trans
      (totalDegree_pow_le_of_le 4 (totalDegree_mulVec_le M v)))).trans (by norm_num)

/-- `‖K (E_p y²)² - E_p (My)⁴‖₁ ≤ |K| P² + P m⁴`, `P = ∑_v p_v`, `m = ∑_{v,w} |M_{vw}|`. -/
private theorem coeffNorm1_hyp_le {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (M : Matrix V V ℝ) (K : ℝ) :
    coeffNorm1 (C K * (∑ v, C (p v) * X v ^ 2) ^ 2 - ∑ v, C (p v) * (∑ w, C (M v w) * X w) ^ 4 :
      MvPolynomial V ℝ) ≤ |K| * (∑ v, p v) ^ 2 + (∑ v, p v) * (∑ v, ∑ w, |M v w|) ^ 4 := by
  refine coeffNorm1_sub_le_of_le ?_ ?_
  · rw [coeffNorm1_C_mul]
    exact mul_le_mul_of_nonneg_left
      (coeffNorm1_pow_le_of_le (coeffNorm1_expect_sq_le hp) 2) (abs_nonneg K)
  · rw [sum_mul]
    refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun v _ ↦ ?_)
    rw [coeffNorm1_C_mul, abs_of_nonneg (hp v)]
    exact mul_le_mul_of_nonneg_left
      (coeffNorm1_pow_le_of_le (coeffNorm1_mulVec_le M v) 4) (hp v)

/-- The size arithmetic of `SoS.Derives.small_set_expansion_of_hypercontractive`. -/
private theorem size_le {P m g l K ε : ℝ} (hP : 0 ≤ P) (hm : 0 ≤ m) (hK : 0 ≤ K) (hε : 0 < ε) :
    P * (l + m + g) + (4 * ε ^ 3)⁻¹ * (P * (17 * (ε + m) ^ 4) + (K * P ^ 2 + P * m ^ 4)) ≤
      P * (l + g + (5 * (ε + m) ^ 4 + K * P) / ε ^ 3) := by
  have h4 : m ^ 4 + 4 * ε ^ 3 * m ≤ (ε + m) ^ 4 := by
    have e : (ε + m) ^ 4 = m ^ 4 + 4 * ε ^ 3 * m + (ε ^ 4 + 6 * ε ^ 2 * m ^ 2 + 4 * ε * m ^ 3) := by
      ring
    have : 0 ≤ ε ^ 4 + 6 * ε ^ 2 * m ^ 2 + 4 * ε * m ^ 3 := by positivity
    linarith
  have h3 : 0 ≤ 3 * (ε + m) ^ 4 - m ^ 4 - 4 * ε ^ 3 * m := by
    linarith [pow_nonneg (add_nonneg hε.le hm) 4]
  have e : P * (l + g + (5 * (ε + m) ^ 4 + K * P) / ε ^ 3) -
      (P * (l + m + g) + (4 * ε ^ 3)⁻¹ * (P * (17 * (ε + m) ^ 4) + (K * P ^ 2 + P * m ^ 4))) =
      (P * (3 * (ε + m) ^ 4 - m ^ 4 - 4 * ε ^ 3 * m) + 3 * K * P ^ 2) / (4 * ε ^ 3) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  exact div_nonneg (add_nonneg (mul_nonneg hP h3) (by positivity)) (by positivity)

/-! ### The proof -/

/-- The spectral hypothesis as a sum of squares: `⟨y, Gy⟩_p ≤ λ E_p y² + ⟨y, My⟩_p`. -/
private theorem spectral {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) {G M : Matrix V V ℝ} {lam : ℝ}
    (hGM : ∀ y : V → ℝ, ∑ v, p v * y v * ∑ w, G v w * y w ≤
      lam * ∑ v, p v * y v ^ 2 + ∑ v, p v * y v * ∑ w, M v w * y w) (A : System V) :
    Derives A 4 1 ((∑ v, p v) * (|lam| + ∑ v, ∑ w, |M v w| + ∑ v, ∑ w, |G v w|))
      (C lam * ∑ v, C (p v) * X v ^ 2 + ∑ v, C (p v) * X v * ∑ w, C (M v w) * X w -
        ∑ v, C (p v) * X v * ∑ w, C (G v w) * X w) := by
  have hdeg : (C lam * ∑ v, C (p v) * X v ^ 2 + ∑ v, C (p v) * X v * ∑ w, C (M v w) * X w -
      ∑ v, C (p v) * X v * ∑ w, C (G v w) * X w : MvPolynomial V ℝ).totalDegree ≤ 2 :=
    (totalDegree_sub_le_of_le (totalDegree_add_le_of_le
      ((totalDegree_C_mul_le _ _).trans (totalDegree_expect_sq_le p))
      (totalDegree_inner_mulVec_le p M)) (totalDegree_inner_mulVec_le p G)).trans (by simp)
  have hnn : ∀ y : V → ℝ, 0 ≤ eval y (C lam * ∑ v, C (p v) * X v ^ 2 +
      ∑ v, C (p v) * X v * ∑ w, C (M v w) * X w - ∑ v, C (p v) * X v * ∑ w, C (G v w) * X w) :=
    fun y ↦ by
      have := hGM y
      simp only [map_add, map_sub, map_mul, map_sum, map_pow, eval_C, eval_X]
      linarith
  refine (((Derives.quadratic hdeg hnn).of_subset System.empty_subset).mono
    (hdeg.trans (by norm_num)) ?_).mono_width (Nat.zero_le 1)
  have h₁ : coeffNorm1 (C lam * ∑ v, C (p v) * X v ^ 2 : MvPolynomial V ℝ) ≤
      |lam| * ∑ v, p v := by
    rw [coeffNorm1_C_mul]
    exact mul_le_mul_of_nonneg_left (coeffNorm1_expect_sq_le hp) (abs_nonneg lam)
  have h := coeffNorm1_sub_le_of_le (coeffNorm1_add_le_of_le h₁ (coeffNorm1_inner_mulVec_le hp M))
    (coeffNorm1_inner_mulVec_le hp G)
  linarith

/-- Young's inequality at every point, averaged: `4ε³ ⟨y, My⟩_p ≤ 3ε⁴ E_p y² + E_p (My)⁴` modulo
`y³ = y`. -/
private theorem young_expect {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (M : Matrix V V ℝ) {A : System V}
    (hA : ∀ v, (X v ^ 3 - X v : MvPolynomial V ℝ) ∈ A.eq) {ε : ℝ} (hε : 0 ≤ ε) :
    Derives A 4 1 ((∑ v, p v) * (17 * (ε + ∑ v, ∑ w, |M v w|) ^ 4))
      (∑ v, C (p v) * (3 * C ε ^ 4 * X v ^ 2 + (∑ w, C (M v w) * X w) ^ 4 -
        4 * C ε ^ 3 * X v * ∑ w, C (M v w) * X w)) := by
  rw [sum_mul]
  exact Derives.sum univ fun v _ ↦ ((Derives.young_of_mem (hA v) (totalDegree_mulVec_le M v)
    (coeffNorm1_mulVec_le M v) hε).C_mul (hp v)).mono_width (Nat.zero_le 1)

/-- The identity behind `SoS.Derives.small_set_expansion_of_hypercontractive`. -/
private theorem expansion_eq (p : V → ℝ) (G M : Matrix V V ℝ) {lam K ε : ℝ} (hε : 0 < ε) :
    C lam * ∑ v, C (p v) * X v ^ 2 + ∑ v, C (p v) * X v * ∑ w, C (M v w) * X w -
        ∑ v, C (p v) * X v * ∑ w, C (G v w) * X w +
      C (4 * ε ^ 3)⁻¹ * (∑ v, C (p v) * (3 * C ε ^ 4 * X v ^ 2 + (∑ w, C (M v w) * X w) ^ 4 -
          4 * C ε ^ 3 * X v * ∑ w, C (M v w) * X w) +
        (C K * (∑ v, C (p v) * X v ^ 2) ^ 2 - ∑ v, C (p v) * (∑ w, C (M v w) * X w) ^ 4)) =
      (C lam * ∑ v, C (p v) * X v ^ 2 + (∑ v, C (p v) * X v ^ 2) *
          (C (3 * ε / 4) + C (K / (4 * ε ^ 3)) * ∑ v, C (p v) * X v ^ 2) -
        ∑ v, C (p v) * X v * ∑ w, C (G v w) * X w : MvPolynomial V ℝ) := by
  set E : MvPolynomial V ℝ := ∑ v, C (p v) * X v ^ 2
  set L : V → MvPolynomial V ℝ := fun v ↦ ∑ w, C (M v w) * X w
  set I : MvPolynomial V ℝ := ∑ v, C (p v) * X v * L v
  have hS : ∑ v, C (p v) * (3 * C ε ^ 4 * X v ^ 2 + L v ^ 4 - 4 * C ε ^ 3 * X v * L v) =
      3 * C ε ^ 4 * E + ∑ v, C (p v) * L v ^ 4 - 4 * C ε ^ 3 * I := by
    simp only [E, I, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ ↦ by ring
  have hε3 : (4 * ε ^ 3 : ℝ) ≠ 0 := by positivity
  have k₁ : C (4 * ε ^ 3)⁻¹ * (3 * C ε ^ 4) = (C (3 * ε / 4) : MvPolynomial V ℝ) := by
    rw [← map_ofNat C 3, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    field_simp
  have k₂ : C (4 * ε ^ 3)⁻¹ * (4 * C ε ^ 3) = (1 : MvPolynomial V ℝ) := by
    rw [← map_ofNat C 4, ← map_pow, ← map_mul, ← map_mul, ← C_1]
    congr 1
    field_simp
  have k₃ : C (4 * ε ^ 3)⁻¹ * C K = (C (K / (4 * ε ^ 3)) : MvPolynomial V ℝ) := by
    rw [← map_mul]
    congr 1
    field_simp
  rw [hS]
  linear_combination E * k₁ - I * k₂ + E ^ 2 * k₃

namespace Derives

/-- **Hypercontractivity implies small-set expansion**: for weights `p_v ≥ 0` on a finite set `V`,
`E_p h = ∑_v p_v h_v` and `⟨h, h'⟩_p = E_p[h h']`, real matrices `G` and `M` on `V`, acting by
`(Gy)(v) = ∑_w G_{vw} y(w)`, with `⟨y, Gy⟩_p ≤ λ E_p y² + ⟨y, My⟩_p` for every real vector `y`,
a function `f` with values in `{-1, 0, 1}` on `V`, given by its values `f(v) = X v`, and reals
`K` and `ε > 0`,
`{f(v)³ = f(v)}_v ∪ {E_p (Mf)⁴ ≤ K (E_p f²)²} ⊢
  ⟨f, Gf⟩_p ≤ λ E_p f² + E_p f² (3ε/4 + K E_p f²/(4ε³))`,
in degree `4`, with at most one hypothesis in each term of the proof, and size
`P (|λ| + g + (5 (ε + m)⁴ + |K| P)/ε³)`, `P = ∑_v p_v`, `g = ∑_{v,w} |G_{vw}|`,
`m = ∑_{v,w} |M_{vw}|`.

Extends the first part of [BBKSS21, Lemma 4.3] (for a Laplacian `L`, the projection onto its
eigenvectors with eigenvalue at most `λ`, and Boolean `f`: `⟨f, Lf⟩ ≥ (λ/2) 𝔼 f` when `𝔼 f ≤
λ⁴/(16K)`; its proof, in [BBKSS21, Appendix B], gives the bound here for every `ε > 0` before
taking `ε = λ/2`): any two matrices with the spectral bound, and `f³ = f`. [BBHKSZ12, Lemma 6.7]
is a pseudo-expectation form for noise graphs, under `f² ≤ f`. -/
theorem small_set_expansion_of_hypercontractive {p : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    {G M : Matrix V V ℝ} {lam : ℝ}
    (hGM : ∀ y : V → ℝ, ∑ v, p v * y v * ∑ w, G v w * y w ≤
      lam * ∑ v, p v * y v ^ 2 + ∑ v, p v * y v * ∑ w, M v w * y w)
    {K ε : ℝ} (hε : 0 < ε) :
    Derives (System.eqs (Set.range fun v ↦ X v ^ 3 - X v) ∪ System.ineqs
        {C K * (∑ v, C (p v) * X v ^ 2) ^ 2 - ∑ v, C (p v) * (∑ w, C (M v w) * X w) ^ 4}) 4 1
      ((∑ v, p v) * (|lam| + ∑ v, ∑ w, |G v w| +
        (5 * (ε + ∑ v, ∑ w, |M v w|) ^ 4 + |K| * ∑ v, p v) / ε ^ 3))
      (C lam * ∑ v, C (p v) * X v ^ 2 + (∑ v, C (p v) * X v ^ 2) *
          (C (3 * ε / 4) + C (K / (4 * ε ^ 3)) * ∑ v, C (p v) * X v ^ 2) -
        ∑ v, C (p v) * X v * ∑ w, C (G v w) * X w) := by
  set A : System V := System.eqs (Set.range fun v ↦ X v ^ 3 - X v) ∪ System.ineqs
    {C K * (∑ v, C (p v) * X v ^ 2) ^ 2 - ∑ v, C (p v) * (∑ w, C (M v w) * X w) ^ 4}
  have hA : ∀ v, (X v ^ 3 - X v : MvPolynomial V ℝ) ∈ A.eq := fun v ↦ Or.inl ⟨v, rfl⟩
  have hH := (of_mem (A := A) (k := 4) (q := 1) (Or.inr rfl) (totalDegree_hyp_le p M K)).mono_size
    (coeffNorm1_hyp_le hp M K)
  have h := (spectral hp hGM A).add (((young_expect hp M hA hε.le).add hH).C_mul
    (c := (4 * ε ^ 3)⁻¹) (by positivity))
  refine (h.mono_size ?_).congr (expansion_eq p G M hε)
  exact size_le (sum_nonneg fun v _ ↦ hp v) (sum_nonneg fun v _ ↦ sum_nonneg fun w _ ↦
    abs_nonneg _) (abs_nonneg K) hε

end Derives

end SoS

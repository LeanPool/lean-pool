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

public import LeanPool.SumOfSquares.Mixture
public import LeanPool.SumOfSquares.Gram
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Conditioning pseudo-expectations on the sphere: basic notions

Pseudo-expectations `L` in the indeterminates `v = (vᵢ)_{i ∈ ι}` on the sphere `s = ‖v‖² = 1`
(`SoS.sphereSystem`). Their moments are in `SumOfSquares/Covariance.lean`, and mixtures, zero
factors, and partitions for any system in `SumOfSquares/Mixture.lean`.

* Polynomials of matrices and vectors: the quadratic form `SoS.Conditioning.quadForm B = vᵀ B v`,
  the linear form `SoS.Conditioning.linForm c = ⟨c, v⟩`, and the symmetric part
  `SoS.Conditioning.symmPart B = (B + Bᵀ)/2`, with `quadForm (symmPart B) = quadForm B`;
  `L (vᵀ B v) = Tr (B M)` and `Var_L ⟨c, v⟩ = cᵀ Σ c`.
* Sphere reductions: `L ((s - 1) r) = 0` and `L (s^j f) = L f` within the degree; `Tr M = 1` and
  `Tr Σ = 1 - ‖μ‖² ≤ 1`.
* **Zero factors** (`apply_mul_eq_zero_of_isSumSq`, `apply_mul_eq_zero_of_apply_sq_eq_zero`): a sum
  of squares `r` of degree `≤ a` with `L r = 0` has `L (r f) = 0` for `a + deg f ≤ 2 ⌊ℓ/2⌋`; a
  linear `h` with `L (h²) = 0` has `L (h f) = 0` for `deg f + 1 ≤ 2 ⌊ℓ/2⌋`.
* **Range restriction** (`apply_aeval_eq_of_apply_sq_eq_zero`): if every coordinate of `v - A v`
  is a kernel direction of `L`, then `L (F (A v)) = L (F v)` for `deg F ≤ 2 ⌊ℓ/2⌋`.
* **Partitions** (`exists_mixture_of_partition_of_sphere`): sums of squares `r_j` of degree `≤ a`
  with `∑ r_j = 1 + (s - 1) h` give a mixture of degree `ℓ'` on the sphere
  (`SoS.PseudoExpectation.Mixture L (sphereSystem ι) ℓ'`) for `a + ℓ' ≤ 2 ⌊ℓ/2⌋`, with weights
  `L r_j` and children `f ↦ L (r_j f) / L r_j`, over the `j` with `L r_j > 0`.

**Proof sketch.** Write `T = ⌊ℓ/2⌋`. Zero factors: if `L (g²) = 0` and `deg g < T`, then
`∑ᵢ L ((g vᵢ)²) = L (g² s) = L (g²) = 0`, so every `L ((g vᵢ)²)` vanishes, and the general zero
factors (`SoS.PseudoExpectation.apply_mul_eq_zero_of_apply_mul_self_eq_zero`) apply. A sum of
squares `r = ∑ qₖ²` of degree `≤ a` has `2 deg qₖ ≤ a` (no cancellation of leading terms), and
`L r = 0` forces `L (qₖ²) = 0`. For odd `ℓ` the top degree is not controlled, whence `2T`. Range
restriction: replacing the variables of a monomial one at a time by the coordinates of `A v`
changes it by terms `(vₐ - (A v)ₐ) g` with `deg g < 2T`, which vanish by the linear case.
Partitions: by the general partitions (`SoS.PseudoExpectation.exists_mixture_of_partition`), zero
weights dropping out by zero factors, and `∑ⱼ L (r_j f) = L f` is `L ((s - 1) h f) = 0`, within
the degree since `deg h + deg (s - 1) = deg ((s - 1) h) ≤ a` (real polynomials have no zero
divisors).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix

namespace Conditioning

variable {ι : Type*} [Fintype ι]

/-- The quadratic form `vᵀ B v = ∑ₐ ∑_b B_{ab} vₐ v_b` of a matrix `B`, as a polynomial. -/
noncomputable def quadForm (B : Matrix ι ι ℝ) : MvPolynomial ι ℝ :=
  ∑ a, ∑ b, C (B a b) * X a * X b

/-- The linear form `⟨c, v⟩ = ∑ₐ cₐ vₐ`, as a polynomial. -/
noncomputable def linForm (c : ι → ℝ) : MvPolynomial ι ℝ := ∑ a, C (c a) * X a

/-- The symmetric part `(B + Bᵀ)/2` of a matrix. -/
noncomputable def symmPart {κ : Type*} (B : Matrix κ κ ℝ) : Matrix κ κ ℝ := (2⁻¹ : ℝ) • (B + Bᵀ)

/-- The symmetric part is symmetric. -/
theorem isSymm_symmPart {κ : Type*} (B : Matrix κ κ ℝ) : (symmPart B).IsSymm := by
  rw [symmPart, Matrix.IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- A quadratic form only depends on the symmetric part. -/
theorem quadForm_symmPart (B : Matrix ι ι ℝ) : quadForm (symmPart B) = quadForm B := by
  have hT : ∑ a, ∑ b, C (B b a) * X a * X b = quadForm B := by
    rw [quadForm, Finset.sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  calc quadForm (symmPart B)
      = C 2⁻¹ * quadForm B + C 2⁻¹ * ∑ a, ∑ b, C (B b a) * X a * X b := by
        simp only [quadForm, symmPart, Matrix.smul_apply, Matrix.add_apply,
          Matrix.transpose_apply, smul_eq_mul,
          mul_sum, ← sum_add_distrib, map_mul, map_add]
        exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    _ = quadForm B := by
        rw [hT, ← add_mul, ← C_add]
        norm_num

/-- `quadForm` is additive. -/
theorem quadForm_add (B B' : Matrix ι ι ℝ) : quadForm (B + B') = quadForm B + quadForm B' := by
  simp only [quadForm, Matrix.add_apply, map_add, add_mul, sum_add_distrib]

/-- `quadForm` commutes with subtraction. -/
theorem quadForm_sub (B B' : Matrix ι ι ℝ) : quadForm (B - B') = quadForm B - quadForm B' := by
  simp only [quadForm, Matrix.sub_apply, map_sub, sub_mul, sum_sub_distrib]

/-- `vᵀ (c B) v = c vᵀ B v`. -/
theorem quadForm_smul (c : ℝ) (B : Matrix ι ι ℝ) : quadForm (c • B) = C c * quadForm B := by
  simp only [quadForm, Matrix.smul_apply, smul_eq_mul, map_mul, mul_sum, mul_assoc]

/-- `vᵀ I v = ‖v‖²`. -/
theorem quadForm_one [DecidableEq ι] : quadForm (1 : Matrix ι ι ℝ) = ∑ i, X i ^ 2 := by
  simp [quadForm, Matrix.one_apply, sq, apply_ite C, ite_mul]

/-- `vᵀ (c cᵀ) v = ⟨c, v⟩²`. -/
theorem quadForm_vecMulVec (c : ι → ℝ) : quadForm (vecMulVec c c) = linForm c ^ 2 := by
  rw [quadForm, linForm, sq, sum_mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.vecMulVec_apply, map_mul]
  ring

/-- The quadratic form at a point `x` is `xᵀ B x`. -/
theorem eval_quadForm (B : Matrix ι ι ℝ) (x : ι → ℝ) : eval x (quadForm B) = x ⬝ᵥ (B *ᵥ x) := by
  simp only [quadForm, map_sum, map_mul, eval_C, eval_X, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

/-- The linear form at a point `x` is `⟨c, x⟩`. -/
theorem eval_linForm (c x : ι → ℝ) : eval x (linForm c) = c ⬝ᵥ x := by
  simp [linForm, dotProduct]

/-- A quadratic form has degree at most `2`. -/
theorem totalDegree_quadForm_le (B : Matrix ι ι ℝ) : (quadForm B).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun a _ ↦ totalDegree_finsetSum_le fun b _ ↦
    totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_C _).le (totalDegree_X a).le)
      (totalDegree_X b).le

/-- A linear form has degree at most `1`. -/
theorem totalDegree_linForm_le (c : ι → ℝ) : (linForm c).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun a _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X a).le

/-- The quadratic form of a positive semidefinite matrix is a sum of squares. -/
theorem isSumSq_quadForm {B : Matrix ι ι ℝ} (hB : B.PosSemidef) : IsSumSq (quadForm B) :=
  isSumSq_quad_form hB

end Conditioning

namespace PseudoExpectation

open Conditioning

variable {ι : Type*} {ℓ : ℕ}

variable (L : PseudoExpectation ι ℓ)

/-! ### Linear and quadratic forms -/

variable [Fintype ι]

/-- `L ⟨c, v⟩ = ⟨c, μ⟩`. -/
theorem apply_linForm (c : ι → ℝ) : L (linForm c) = c ⬝ᵥ L.mean := by
  rw [linForm, apply_sum_C_mul_X]
  rfl

/-- `L (vᵀ B v) = Tr (B M)`. -/
theorem apply_quadForm (B : Matrix ι ι ℝ) : L (quadForm B) = (B * L.secondMoment).trace := by
  simp only [quadForm, map_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, secondMoment,
    Matrix.of_apply]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc, map_C_mul, mul_comm (X a)]

/-- `Var_L ⟨c, v⟩ = cᵀ Σ c`. -/
theorem var_linForm (c : ι → ℝ) : L.var (linForm c) = c ⬝ᵥ (L.cov *ᵥ c) := by
  rw [var, linForm, apply_sum_C_mul_X_sq, apply_sum_C_mul_X, sq, sum_mul_sum, ← sum_sub_distrib]
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [cov, secondMoment, Matrix.sub_apply, Matrix.of_apply, Matrix.vecMulVec_apply]
  ring

/-! ### Sphere reductions -/

variable {L}

/-- `L ((‖v‖² - 1) r) = 0` for `deg r + 2 ≤ ℓ`. -/
theorem apply_mul_sum_X_sq_sub_one (hL : L.Satisfies (sphereSystem ι)) {r : MvPolynomial ι ℝ}
    (hr : r.totalDegree + 2 ≤ ℓ) : L (r * (∑ i, X i ^ 2 - 1)) = 0 :=
  hL.2 _ (by simp [sphereSystem]) r
    ((Nat.add_le_add_left totalDegree_sum_X_sq_sub_one_le _).trans hr)

/-- `L (‖v‖^{2j} f) = L f` for `2 j + deg f ≤ ℓ`. -/
theorem apply_sum_X_sq_pow_mul (hL : L.Satisfies (sphereSystem ι)) (j : ℕ)
    {f : MvPolynomial ι ℝ} (hf : 2 * j + f.totalDegree ≤ ℓ) :
    L ((∑ i, X i ^ 2) ^ j * f) = L f := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hd : ((∑ i, X i ^ 2) ^ j * f).totalDegree ≤ j * 2 + f.totalDegree :=
      totalDegree_mul_le_of_le (totalDegree_pow_le_of_le j totalDegree_sum_X_sq_le) le_rfl
    have h0 := apply_mul_sum_X_sq_sub_one hL (r := (∑ i, X i ^ 2) ^ j * f) (by omega)
    rw [← ih (by omega), show (∑ i, X i ^ 2) ^ (j + 1) * f = (∑ i, X i ^ 2) ^ j * f +
      (∑ i, X i ^ 2) ^ j * f * (∑ i, X i ^ 2 - 1) by ring, map_add, h0, add_zero]

/-- `Tr M = 1`. -/
theorem trace_secondMoment (hL : L.Satisfies (sphereSystem ι)) (hℓ : 2 ≤ ℓ) :
    L.secondMoment.trace = 1 := by
  have h := apply_sum_X_sq_pow_mul hL 1 (f := 1) (by simpa using hℓ)
  rw [pow_one, mul_one, map_one, map_sum] at h
  simpa [Matrix.trace, secondMoment, sq] using h

/-- `Tr Σ = 1 - ‖μ‖²`. -/
theorem trace_cov (hL : L.Satisfies (sphereSystem ι)) (hℓ : 2 ≤ ℓ) :
    L.cov.trace = 1 - ∑ i, L.mean i ^ 2 := by
  rw [cov, trace_sub, trace_secondMoment hL hℓ]
  simp [Matrix.trace, Matrix.vecMulVec_apply, sq]

/-- `‖μ‖² ≤ 1`. -/
theorem sum_mean_sq_le_one (hL : L.Satisfies (sphereSystem ι)) (hℓ : 2 ≤ ℓ) :
    ∑ i, L.mean i ^ 2 ≤ 1 := by
  have := (L.posSemidef_cov hℓ).trace_nonneg
  rw [trace_cov hL hℓ] at this
  linarith

/-- `Tr Σ ≤ 1`. -/
theorem trace_cov_le_one (hL : L.Satisfies (sphereSystem ι)) (hℓ : 2 ≤ ℓ) :
    L.cov.trace ≤ 1 := by
  rw [trace_cov hL hℓ]
  have := sum_nonneg fun i (_ : i ∈ univ) ↦ sq_nonneg (L.mean i)
  linarith

/-! ### Zero factors and range restriction -/

/-- Raising the degree of a kernel element: `L (g²) = 0` with `2 deg g + 2 ≤ ℓ` gives
`L ((g vᵢ)²) = 0`. -/
private theorem apply_mul_X_mul_self_eq_zero (hL : L.Satisfies (sphereSystem ι))
    {g : MvPolynomial ι ℝ} (hg : 2 * g.totalDegree + 2 ≤ ℓ) (h0 : L (g * g) = 0) (i : ι) :
    L (g * X i * (g * X i)) = 0 := by
  have hdeg : ∀ j, 2 * (g * X j).totalDegree ≤ ℓ := fun j ↦ by
    have := totalDegree_mul_le_of_le (le_refl g.totalDegree) (totalDegree_X (R := ℝ) j).le
    omega
  have hsum : ∑ j, L (g * X j * (g * X j)) = 0 := by
    have hs : ∑ j, g * X j * (g * X j) = g * g + g * g * (∑ j, X j ^ 2 - 1) := by
      rw [show g * g + g * g * (∑ j, X j ^ 2 - 1) = g * g * ∑ j, X j ^ 2 by ring, mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    have := totalDegree_mul g g
    rw [← map_sum, hs, map_add, h0, apply_mul_sum_X_sq_sub_one hL (by omega), add_zero]
  exact (sum_eq_zero_iff_of_nonneg fun j _ ↦ L.map_mul_self_nonneg (hdeg j)).1 hsum i
    (mem_univ i)

/-- Zero factors on the sphere: `L (g²) = 0` with `2 deg g ≤ ℓ` gives `L (g q) = 0` for
`deg q + deg g ≤ 2 ⌊ℓ/2⌋`. -/
private theorem apply_mul_eq_zero_aux (hL : L.Satisfies (sphereSystem ι)) {g : MvPolynomial ι ℝ}
    (hg : 2 * g.totalDegree ≤ ℓ) (h0 : L (g * g) = 0) {q : MvPolynomial ι ℝ}
    (hq : q.totalDegree + g.totalDegree ≤ 2 * (ℓ / 2)) : L (g * q) = 0 :=
  apply_mul_eq_zero_of_apply_mul_self_eq_zero
    (fun _ hg' h0' i ↦ apply_mul_X_mul_self_eq_zero hL hg' h0' i) hg h0 hq

/-- **Zero factors**: a sum of squares `r` of degree at most `a` with `L r = 0` has `L (r f) = 0`
for `a + deg f ≤ 2 ⌊ℓ/2⌋`. -/
theorem apply_mul_eq_zero_of_isSumSq (hL : L.Satisfies (sphereSystem ι))
    {r : MvPolynomial ι ℝ} (hr : IsSumSq r) {a : ℕ} (hra : r.totalDegree ≤ a) (h0 : L r = 0)
    {f : MvPolynomial ι ℝ} (hf : a + f.totalDegree ≤ 2 * (ℓ / 2)) : L (r * f) = 0 := by
  obtain ⟨l, rfl, hl⟩ := IsSumSq.exists_list_of_totalDegree_le hr hra
  have hℓ : 2 * (ℓ / 2) ≤ ℓ := Nat.mul_div_le ℓ 2
  have hq : ∀ q ∈ l, L (q * q) = 0 := by
    rw [map_list_sum, List.map_map] at h0
    intro q hq
    refine List.all_zero_of_le_zero_le_of_sum_eq_zero (fun x hx ↦ ?_) h0 (List.mem_map_of_mem hq)
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hx
    exact L.map_mul_self_nonneg (by have := hl q' hq'; omega)
  rw [← List.sum_map_mul_right, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 hx
  have h1 := hl q hqm
  have h2 := totalDegree_mul q f
  simp only [Function.comp_apply, mul_assoc]
  exact apply_mul_eq_zero_aux hL (by omega) (hq q hqm) (by omega)

/-- **Zero factors, linear case**: a polynomial `h` of degree at most one with `L (h²) = 0` has
`L (h f) = 0` for `deg f + 1 ≤ 2 ⌊ℓ/2⌋`. -/
theorem apply_mul_eq_zero_of_apply_sq_eq_zero (hL : L.Satisfies (sphereSystem ι))
    {h : MvPolynomial ι ℝ} (hh : h.totalDegree ≤ 1) (h0 : L (h ^ 2) = 0)
    {f : MvPolynomial ι ℝ} (hf : f.totalDegree + 1 ≤ 2 * (ℓ / 2)) : L (h * f) = 0 := by
  rw [sq] at h0
  exact apply_mul_eq_zero_aux hL (by omega) h0 (by omega)

/-- Range restriction at a monomial, by induction on its degree `n`. -/
private theorem apply_mul_aeval_monomial (hL : L.Satisfies (sphereSystem ι)) (A : Matrix ι ι ℝ)
    (hA : ∀ a, L ((X a - linForm (A a)) ^ 2) = 0) (n : ℕ) :
    ∀ m : ι →₀ ℕ, m.degree = n → ∀ p : MvPolynomial ι ℝ, p.totalDegree + n ≤ 2 * (ℓ / 2) →
      L (p * aeval (fun a ↦ linForm (A a)) (monomial m (1 : ℝ))) = L (p * monomial m 1) := by
  induction n with
  | zero =>
    intro m hm p _
    rw [(Finsupp.degree_eq_zero_iff m).1 hm]
    simp
  | succ n ih =>
    intro m hm p hp
    obtain ⟨i, m', rfl, hdeg⟩ :=
      Finsupp.exists_eq_single_add_of_ne_zero (m := m) (by rintro rfl; simp at hm)
    have hpi := totalDegree_mul_le_of_le (le_refl p.totalDegree) (totalDegree_linForm_le (A i))
    have hpm := totalDegree_mul_le_of_le (le_refl p.totalDegree)
      (totalDegree_monomial_one (R := ℝ) m').le
    simp only [monomial_single_add, pow_one, map_mul, aeval_X, ← mul_assoc]
    rw [ih m' (by omega) _ (by omega)]
    have hk := apply_mul_eq_zero_of_apply_sq_eq_zero hL (h := X i - linForm (A i))
      ((totalDegree_sub_le_of_le (totalDegree_X i).le (totalDegree_linForm_le (A i))).trans
        (by simp)) (hA i) (f := p * monomial m' 1) (by omega)
    rw [show p * X i * monomial m' 1 = p * linForm (A i) * monomial m' 1 +
      (X i - linForm (A i)) * (p * monomial m' 1) by ring, map_add, hk, add_zero]

/-- **Range restriction**: if every coordinate of `v - A v` is a kernel direction,
`L ((vₐ - (A v)ₐ)²) = 0`, then `L (F (A v)) = L (F v)` for `deg F ≤ 2 ⌊ℓ/2⌋`. -/
theorem apply_aeval_eq_of_apply_sq_eq_zero (hL : L.Satisfies (sphereSystem ι))
    (A : Matrix ι ι ℝ) (hA : ∀ a, L ((X a - linForm (A a)) ^ 2) = 0) {F : MvPolynomial ι ℝ}
    (hF : F.totalDegree ≤ 2 * (ℓ / 2)) : L (aeval (fun a ↦ linForm (A a)) F) = L F := by
  have key : ∀ m ∈ F.support, L (aeval (fun a ↦ linForm (A a)) (monomial m (F.coeff m))) =
      L (monomial m (F.coeff m)) := by
    intro m hm
    have hmF : m.degree ≤ F.totalDegree := le_totalDegree hm
    have h := apply_mul_aeval_monomial hL A hA m.degree m rfl 1 (by simp; omega)
    rw [one_mul, one_mul] at h
    rw [show monomial m (F.coeff m) = C (F.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one],
      map_mul, aeval_C, algebraMap_eq, map_C_mul, map_C_mul, h]
  conv_lhs => rw [F.as_sum, map_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  exact sum_congr rfl key

/-! ### Partitions -/

/-- `deg h + deg (‖v‖² - 1) ≤ a` when `(‖v‖² - 1) h = ∑ r j - 1` has degree at most `a`. -/
private theorem totalDegree_add_le_of_mul_eq {κ : Type*} [Fintype κ] {r : κ → MvPolynomial ι ℝ}
    {a : ℕ} (hra : ∀ j, (r j).totalDegree ≤ a) {h : MvPolynomial ι ℝ} (h0 : h ≠ 0)
    (hsum : ∑ j, r j = 1 + (∑ i, X i ^ 2 - 1) * h) :
    h.totalDegree + (∑ i, X i ^ 2 - 1 : MvPolynomial ι ℝ).totalDegree ≤ a := by
  have hs : (∑ i, X i ^ 2 - 1 : MvPolynomial ι ℝ) ≠ 0 := fun hs ↦ by
    simpa using congrArg constantCoeff hs
  rw [add_comm, ← totalDegree_mul_of_isDomain hs h0,
    show (∑ i, X i ^ 2 - 1) * h = ∑ j, r j - 1 by rw [hsum]; ring]
  exact (totalDegree_sub_le_of_le (totalDegree_finsetSum_le fun j _ ↦ hra j)
    totalDegree_one.le).trans (by simp)

/-- `L (∑ r j g) = L g` for `deg g ≤ ℓ'`, when `∑ r j = 1 + (‖v‖² - 1) h` has degree at most `a`
and `a + ℓ' ≤ ℓ`. -/
private theorem apply_sum_mul_eq (hL : L.Satisfies (sphereSystem ι)) {κ : Type*} [Fintype κ]
    {r : κ → MvPolynomial ι ℝ} {a ℓ' : ℕ} (hra : ∀ j, (r j).totalDegree ≤ a)
    {h : MvPolynomial ι ℝ} (hsum : ∑ j, r j = 1 + (∑ i, X i ^ 2 - 1) * h) (hℓ : a + ℓ' ≤ ℓ)
    {g : MvPolynomial ι ℝ} (hg : g.totalDegree ≤ ℓ') : L ((∑ j, r j) * g) = L g := by
  rw [hsum, add_mul, one_mul, map_add, add_eq_left]
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have := totalDegree_add_le_of_mul_eq hra h0 hsum
  have := totalDegree_mul h g
  rw [show (∑ i, X i ^ 2 - 1) * h * g = h * g * (∑ i, X i ^ 2 - 1) by ring]
  exact hL.2 _ (by simp [sphereSystem]) _ (by omega)

/-- **Partitions on the sphere**: sums of squares `r j` of degree at most `a` with
`∑ r j = 1 + (‖v‖² - 1) h` give a mixture of degree `ℓ'` on the sphere, for `a + ℓ' ≤ 2 ⌊ℓ/2⌋`,
indexed by the `j` with `L (r j) > 0`, with weights `L (r j)` and children
`f ↦ L (r j f) / L (r j)`. -/
theorem exists_mixture_of_partition_of_sphere (hL : L.Satisfies (sphereSystem ι)) {κ : Type*}
    [Fintype κ] {r : κ → MvPolynomial ι ℝ} (hr : ∀ j, IsSumSq (r j)) {a ℓ' : ℕ}
    (hra : ∀ j, (r j).totalDegree ≤ a) {h : MvPolynomial ι ℝ}
    (hsum : ∑ j, r j = 1 + (∑ i, X i ^ 2 - 1) * h) (hℓ : a + ℓ' ≤ 2 * (ℓ / 2)) :
    ∃ (Q : L.Mixture (sphereSystem ι) ℓ') (e : Fin Q.n ≃ {j // 0 < L (r j)}), ∀ x,
      Q.p x = L (r (e x)) ∧ ∀ f, Q.child x f = L (r (e x) * f) / L (r (e x)) := by
  have hℓ2 : 2 * (ℓ / 2) ≤ ℓ := Nat.mul_div_le ℓ 2
  refine L.exists_mixture_of_partition hL hr hra (by omega) (fun g hg ↦ ?_)
    (fun j h0 g hg ↦ apply_mul_eq_zero_of_isSumSq hL (hr j) (hra j) h0 (by omega))
  rw [← map_sum, ← sum_mul]
  exact apply_sum_mul_eq hL hra hsum (by omega) hg

end PseudoExpectation

end SoS

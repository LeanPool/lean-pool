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

public import LeanPool.SumOfSquares.Covariance

/-!
# Mixtures of pseudo-expectations

* **Finite mixtures** (`SoS.PseudoExpectation.Mixture L A ℓ'`): weights `pᵢ ≥ 0` with `∑ pᵢ = 1`
  and pseudo-expectations `Lᵢ` of degree `ℓ'` that satisfy the system `A`, with
  `∑ pᵢ Lᵢ f = L f` for `deg f ≤ ℓ'`. They restrict to lower degrees (`Mixture.mono`), compose
  with product weights (`Mixture.exists_comp`), average the mean and the second moment
  (`Mixture.mean_eq`, `Mixture.secondMoment_eq`), split the covariance into within and between
  parts (`Mixture.cov_eq`), and do not increase the variance on average
  (`Mixture.sum_mul_var_le`).
* **Zero factors** (`SoS.PseudoExpectation.apply_mul_eq_zero_of_apply_mul_self_eq_zero`): if
  `L (g²) = 0` gives `L ((g xᵢ)²) = 0` for every `i` below the top degree, as on the sphere and on
  the hypercube, then `L (g²) = 0` with `2 deg g ≤ ℓ` gives `L (g f) = 0` for
  `deg f + deg g ≤ 2 ⌊ℓ/2⌋`.
* **Partitions** (`SoS.PseudoExpectation.exists_mixture_of_partition`): sums of squares `r_j` of
  degree `≤ a` with `∑ⱼ L (r_j g) = L g` for `deg g ≤ ℓ'`, whose zero weights `L r_j = 0` have
  `L (r_j g) = 0`, give a mixture of degree `ℓ'` for `a + ℓ' ≤ ℓ`, with weights `L r_j` and
  children `f ↦ L (r_j f) / L r_j`, over the `j` with `L r_j > 0`.

**Proof sketch.** Zero factors: write `T = ⌊ℓ/2⌋`. If `L (g²) = 0` and `deg g < T`, then
`L ((g xᵢ)²) = 0` by hypothesis. Hence, peeling off one variable at a time, `L (g xᵐ) = 0` for every
monomial `xᵐ` with `|m| + deg g ≤ 2T`, by Cauchy–Schwarz once `|m| ≤ T`. Partitions: the children
are reweightings (`SoS.PseudoExpectation.reweight`), which satisfy the systems `L` satisfies, and
the zero weights drop out. The moment identities are linearity, and
`∑ pᵢ yᵢ² - (∑ pᵢ yᵢ)² = ∑ pᵢ (yᵢ - y_bar)² ≥ 0`.
-/

@[expose] public section

namespace SoS.PseudoExpectation

open MvPolynomial Finset Matrix

variable {σ : Type*} {ℓ : ℕ}

/-! ### Finite mixtures -/

variable (L : PseudoExpectation σ ℓ)

/-- A **mixture decomposition** of `L` at degree `ℓ'` with children satisfying the system `A`:
weights `p i ≥ 0` with `∑ p i = 1` and pseudo-expectations `child i` of degree `ℓ'` that satisfy
`A`, with `∑ p i (child i) f = L f` for every `f` of degree at most `ℓ'`. -/
structure Mixture (A : System σ) (ℓ' : ℕ) where
  /-- The number of children. -/
  n : ℕ
  /-- The weights. -/
  p : Fin n → ℝ
  /-- The children. -/
  child : Fin n → PseudoExpectation σ ℓ'
  /-- The weights are nonnegative. -/
  p_nonneg : ∀ i, 0 ≤ p i
  /-- The weights sum to one. -/
  sum_p : ∑ i, p i = 1
  /-- The children satisfy the system. -/
  satisfies : ∀ i, (child i).Satisfies A
  /-- The children average to `L` in degree at most `ℓ'`. -/
  sum_mul_apply : ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ ℓ' → ∑ i, p i * child i f = L f

namespace Mixture

variable {L} {A : System σ} {ℓ' ℓ'' : ℕ}

/-- The trivial mixture: `L` itself, restricted to degree `ℓ' ≤ ℓ`. -/
def single (hL : L.Satisfies A) (h : ℓ' ≤ ℓ) : L.Mixture A ℓ' where
  n := 1
  p _ := 1
  child _ := L.mono h
  p_nonneg _ := zero_le_one
  sum_p := by simp
  satisfies _ := hL.mono h
  sum_mul_apply f _ := by simp

/-- A mixture at degree `ℓ'` is one at every lower degree. -/
def mono (Q : L.Mixture A ℓ') (h : ℓ'' ≤ ℓ') : L.Mixture A ℓ'' where
  n := Q.n
  p := Q.p
  child i := (Q.child i).mono h
  p_nonneg := Q.p_nonneg
  sum_p := Q.sum_p
  satisfies i := (Q.satisfies i).mono h
  sum_mul_apply f hf := Q.sum_mul_apply f (hf.trans h)

@[simp] theorem single_n (hL : L.Satisfies A) (h : ℓ' ≤ ℓ) : (single hL h).n = 1 := rfl

@[simp] theorem single_p (hL : L.Satisfies A) (h : ℓ' ≤ ℓ) (i : Fin 1) :
    (single hL h).p i = 1 := rfl

@[simp] theorem single_child (hL : L.Satisfies A) (h : ℓ' ≤ ℓ) (i : Fin 1) :
    (single hL h).child i = L.mono h := rfl

@[simp] theorem mono_n (Q : L.Mixture A ℓ') (h : ℓ'' ≤ ℓ') : (Q.mono h).n = Q.n := rfl

@[simp] theorem mono_p (Q : L.Mixture A ℓ') (h : ℓ'' ≤ ℓ') : (Q.mono h).p = Q.p := rfl

@[simp] theorem mono_child (Q : L.Mixture A ℓ') (h : ℓ'' ≤ ℓ') (i : Fin Q.n) :
    (Q.mono h).child i = (Q.child i).mono h := rfl

/-- **Composition**: mixtures `R i` of the children of `Q` give a mixture of `L`, whose children
are those of the `R i` with the product weights. -/
theorem exists_comp (Q : L.Mixture A ℓ') (R : ∀ i, (Q.child i).Mixture A ℓ'') (h : ℓ'' ≤ ℓ') :
    ∃ (T : L.Mixture A ℓ'') (e : Fin T.n ≃ (i : Fin Q.n) × Fin (R i).n), ∀ x,
      T.p x = Q.p (e x).1 * (R (e x).1).p (e x).2 ∧ T.child x = (R (e x).1).child (e x).2 := by
  let e : Fin (∑ i, (R i).n) ≃ (i : Fin Q.n) × Fin (R i).n := finSigmaFinEquiv.symm
  have hsum : ∀ g : (i : Fin Q.n) × Fin (R i).n → ℝ, ∑ x, g (e x) = ∑ i, ∑ j, g ⟨i, j⟩ :=
    fun g ↦ by rw [e.sum_comp g, Fintype.sum_sigma]
  refine ⟨⟨∑ i, (R i).n, fun x ↦ Q.p (e x).1 * (R (e x).1).p (e x).2,
    fun x ↦ (R (e x).1).child (e x).2, fun x ↦ mul_nonneg (Q.p_nonneg _) ((R _).p_nonneg _), ?_,
    fun x ↦ (R _).satisfies _, fun f hf ↦ ?_⟩, e, fun x ↦ ⟨rfl, rfl⟩⟩
  · refine (hsum fun y ↦ Q.p y.1 * (R y.1).p y.2).trans ?_
    simp only [← mul_sum, Mixture.sum_p, mul_one]
  · refine (hsum fun y ↦ Q.p y.1 * (R y.1).p y.2 * (R y.1).child y.2 f).trans ?_
    simp only [mul_assoc, ← mul_sum]
    rw [← Q.sum_mul_apply f (hf.trans h)]
    exact sum_congr rfl fun i _ ↦ by rw [(R i).sum_mul_apply f hf]

/-- The mean of `L` is the average of the means of the children. -/
theorem mean_eq (Q : L.Mixture A ℓ') (h : 1 ≤ ℓ') :
    L.mean = ∑ i, Q.p i • (Q.child i).mean := by
  funext a
  rw [Finset.sum_apply]
  exact (Q.sum_mul_apply (X a) ((totalDegree_X a).le.trans h)).symm

/-- The second moment of `L` is the average of those of the children. -/
theorem secondMoment_eq (Q : L.Mixture A ℓ') (h : 2 ≤ ℓ') :
    L.secondMoment = ∑ i, Q.p i • (Q.child i).secondMoment := by
  ext a b
  rw [Matrix.sum_apply]
  exact (Q.sum_mul_apply (X a * X b)
    ((totalDegree_mul_le_of_le (totalDegree_X a).le (totalDegree_X b).le).trans h)).symm

/-- **Total covariance**: `Σ = ∑ pᵢ Σᵢ + ∑ pᵢ (μᵢ - μ)(μᵢ - μ)ᵀ`. -/
theorem cov_eq (Q : L.Mixture A ℓ') (h : 2 ≤ ℓ') :
    L.cov = ∑ i, Q.p i • ((Q.child i).cov +
      vecMulVec ((Q.child i).mean - L.mean) ((Q.child i).mean - L.mean)) := by
  ext a b
  have hM := congrFun (congrFun (Q.secondMoment_eq h) a) b
  have hμa := congrFun (Q.mean_eq (by omega)) a
  have hμb := congrFun (Q.mean_eq (by omega)) b
  simp only [Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    at hM hμa hμb
  simp only [cov, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply,
    Pi.sub_apply, smul_eq_mul]
  have e : ∀ i, Q.p i * ((Q.child i).secondMoment a b - (Q.child i).mean a * (Q.child i).mean b
      + ((Q.child i).mean a - L.mean a) * ((Q.child i).mean b - L.mean b)) =
      Q.p i * (Q.child i).secondMoment a b - Q.p i * (Q.child i).mean a * L.mean b -
        L.mean a * (Q.p i * (Q.child i).mean b) + Q.p i * (L.mean a * L.mean b) :=
    fun i ↦ by ring
  rw [sum_congr rfl fun i _ ↦ e i, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, ← sum_mul, ← hM, ← hμa, ← hμb, Q.sum_p]
  ring

/-- **Total variance**: `∑ pᵢ Var_{Lᵢ} f ≤ Var_L f` for `2 deg f ≤ ℓ'`. -/
theorem sum_mul_var_le (Q : L.Mixture A ℓ') {f : MvPolynomial σ ℝ}
    (hf : 2 * f.totalDegree ≤ ℓ') : ∑ i, Q.p i * (Q.child i).var f ≤ L.var f := by
  have h1 := Q.sum_mul_apply (f ^ 2) ((totalDegree_pow_le_of_le 2 le_rfl).trans hf)
  have h2 := Q.sum_mul_apply f (by omega)
  have h3 : 0 ≤ ∑ i, Q.p i * ((Q.child i) f - L f) ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (Q.p_nonneg i) (sq_nonneg _)
  have h4 : ∑ i, Q.p i * ((Q.child i) f - L f) ^ 2 = ∑ i, Q.p i * (Q.child i) f ^ 2 -
      2 * L f * ∑ i, Q.p i * (Q.child i) f + L f ^ 2 * ∑ i, Q.p i := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h5 : ∑ i, Q.p i * (Q.child i).var f =
      ∑ i, Q.p i * (Q.child i) (f ^ 2) - ∑ i, Q.p i * (Q.child i) f ^ 2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [var]; ring
  rw [h5, h1, var]
  rw [h4, h2, Q.sum_p] at h3
  linarith

end Mixture

/-! ### Zero factors -/

/-- Cauchy–Schwarz: `L (g²) = 0` gives `L (g q) = 0` for `2 deg g ≤ ℓ` and `2 deg q ≤ ℓ`. -/
private theorem apply_mul_eq_zero_of_mul_self {g q : MvPolynomial σ ℝ}
    (hg : 2 * g.totalDegree ≤ ℓ) (hq : 2 * q.totalDegree ≤ ℓ) (h0 : L (g * g) = 0) :
    L (g * q) = 0 := by
  have h := L.sq_apply_mul_le hg hq
  rw [h0, zero_mul] at h
  exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h (sq_nonneg _))

variable {L}

/-- Zero factors at a monomial, by induction on `⌊ℓ/2⌋ - d`: `L (g²) = 0` with `deg g ≤ d`
gives `L (g xᵐ) = 0` for `|m| + d ≤ 2 ⌊ℓ/2⌋`. -/
private theorem apply_mul_monomial_eq_zero
    (hX : ∀ g : MvPolynomial σ ℝ, 2 * g.totalDegree + 2 ≤ ℓ → L (g * g) = 0 →
      ∀ i, L (g * X i * (g * X i)) = 0) (k : ℕ) :
    ∀ d, d + k = ℓ / 2 → ∀ g : MvPolynomial σ ℝ, g.totalDegree ≤ d → L (g * g) = 0 →
      ∀ m : σ →₀ ℕ, m.degree + d ≤ 2 * (ℓ / 2) → L (g * monomial m 1) = 0 := by
  have hℓ : 2 * (ℓ / 2) ≤ ℓ := Nat.mul_div_le ℓ 2
  induction k with
  | zero =>
    intro d hd g hg h0 m hm
    refine apply_mul_eq_zero_of_mul_self L (by omega) ?_ h0
    rw [totalDegree_monomial_one]
    omega
  | succ k ih =>
    intro d hd g hg h0 m hm
    by_cases hmT : m.degree ≤ ℓ / 2
    · refine apply_mul_eq_zero_of_mul_self L (by omega) ?_ h0
      rw [totalDegree_monomial_one]
      omega
    · obtain ⟨i, m', rfl, hdeg⟩ :=
        Finsupp.exists_eq_single_add_of_ne_zero (m := m) (by rintro rfl; simp at hmT)
      rw [monomial_single_add, pow_one, ← mul_assoc]
      exact ih (d + 1) (by omega) (g * X i) (totalDegree_mul_le_of_le hg (totalDegree_X i).le)
        (hX g (by omega) h0 i) m' (by omega)

/-- **Zero factors**: suppose that `L (g²) = 0` gives `L ((g xᵢ)²) = 0` for every `i` when
`2 deg g + 2 ≤ ℓ`, as on the sphere and on the hypercube. Then `L (g²) = 0` with `2 deg g ≤ ℓ`
gives `L (g f) = 0` for `deg f + deg g ≤ 2 ⌊ℓ/2⌋`. -/
theorem apply_mul_eq_zero_of_apply_mul_self_eq_zero
    (hX : ∀ g : MvPolynomial σ ℝ, 2 * g.totalDegree + 2 ≤ ℓ → L (g * g) = 0 →
      ∀ i, L (g * X i * (g * X i)) = 0)
    {g : MvPolynomial σ ℝ} (hg : 2 * g.totalDegree ≤ ℓ) (h0 : L (g * g) = 0)
    {f : MvPolynomial σ ℝ} (hf : f.totalDegree + g.totalDegree ≤ 2 * (ℓ / 2)) :
    L (g * f) = 0 := by
  conv_lhs => rw [f.as_sum, mul_sum, map_sum]
  refine sum_eq_zero fun m hm ↦ ?_
  have hmf : m.degree ≤ f.totalDegree := le_totalDegree hm
  rw [show monomial m (f.coeff m) = C (f.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one],
    mul_left_comm, map_C_mul, apply_mul_monomial_eq_zero hX (ℓ / 2 - g.totalDegree)
      g.totalDegree (by omega) g le_rfl h0 m (by omega), mul_zero]

/-! ### Partitions -/

/-- **Partitions**: sums of squares `r j` of degree at most `a` that partition `L` in degree `ℓ'`,
`∑ⱼ L (r j g) = L g` for `deg g ≤ ℓ'`, and whose zero weights `L (r j) = 0` have `L (r j g) = 0`
for `deg g ≤ ℓ'`, give a mixture of degree `ℓ'` for `a + ℓ' ≤ ℓ`, with children satisfying every
system `L` satisfies, indexed by the `j` with `L (r j) > 0`, with weights `L (r j)` and children
`f ↦ L (r j f) / L (r j)`. -/
theorem exists_mixture_of_partition {A : System σ} (hL : L.Satisfies A) {κ : Type*} [Fintype κ]
    {r : κ → MvPolynomial σ ℝ} (hr : ∀ j, IsSumSq (r j)) {a ℓ' : ℕ}
    (hra : ∀ j, (r j).totalDegree ≤ a) (hℓ : a + ℓ' ≤ ℓ)
    (hsum : ∀ g : MvPolynomial σ ℝ, g.totalDegree ≤ ℓ' → ∑ j, L (r j * g) = L g)
    (h0 : ∀ j, L (r j) = 0 → ∀ g : MvPolynomial σ ℝ, g.totalDegree ≤ ℓ' → L (r j * g) = 0) :
    ∃ (Q : L.Mixture A ℓ') (e : Fin Q.n ≃ {j // 0 < L (r j)}), ∀ x,
      Q.p x = L (r (e x)) ∧ ∀ f, Q.child x f = L (r (e x) * f) / L (r (e x)) := by
  classical
  have haℓ : a ≤ ℓ := by omega
  let e : Fin (Fintype.card {j // 0 < L (r j)}) ≃ {j // 0 < L (r j)} :=
    (Fintype.equivFin _).symm
  have hsub : ∀ g, g.totalDegree ≤ ℓ' → ∑ x, L (r (e x) * g) = L g := by
    intro g hg
    rw [e.sum_comp (fun j ↦ L (r j * g)), ← hsum g hg,
      ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ 0 < L (r j)) (fun j ↦ L (r j * g)),
      left_eq_add]
    exact sum_eq_zero fun j _ ↦ h0 j
      (le_antisymm (not_lt.1 j.property) (L.nonneg_of_isSumSq (hr j) ((hra j).trans haℓ))) g hg
  refine ⟨⟨Fintype.card {j // 0 < L (r j)}, fun x ↦ L (r (e x)),
    fun x ↦
      (L.reweight a (r (e x)) (hr _) (hra _) haℓ (e x).property.ne').mono (by omega : ℓ' ≤ ℓ - a),
    fun x ↦ (e x).property.le, ?_, fun x ↦ hL.reweight.mono _, fun f hf ↦ ?_⟩, e,
    fun x ↦ ⟨rfl, fun f ↦ by simp⟩⟩
  · simpa using hsub 1 (by simp)
  · simp only [mono_apply, reweight_apply]
    rw [← hsub f hf]
    exact sum_congr rfl fun x _ ↦ mul_div_cancel₀ _ (e x).property.ne'

end SoS.PseudoExpectation

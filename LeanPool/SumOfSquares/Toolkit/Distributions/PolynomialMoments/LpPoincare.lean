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

public import LeanPool.SumOfSquares.Toolkit.Distributions.PolynomialMoments.Size

/-!
# The Poincaré inequality in `L^{2q}`

Let `X = (Xᵢ)_{i ∈ ι}` be given by its moments `E[X^β] = M β` (`SoS.momentExpect`), with `M 0 = 1`,
positive on squares, and with the Poincaré inequality `E[f²] - E[f]² ≤ c ∑ᵢ E[(∂ᵢ f)²]` for
polynomials of degree at most `r q`. For polynomials `P = (Pⱼ)_{j ∈ κ}` of degree at most `r` in
`x`, with coefficients in `ℝ[a]`:

* **The Poincaré inequality in `L^{2q}`** (`SoS.isSumSq_lpPoincare`):
  `[c (1 + q²)]^q E[‖∇P‖^{2q}] - E[‖P - E P‖^{2q}]` is a sum of squares in `a`.
* **The Poincaré inequality in `L^{2t}` for a polynomial with indeterminate coefficients**
  (`SoS.Derives.lp_poincare`): for `p = ∑_{α ∈ A} p_α x^α` (`SoS.genericPoly`) with every
  `|α| ≤ d` and indeterminates `p_α = X α`, with the hypotheses up to degree `d t`,
  `E[(p - E p)^{2t}] ≤ [c (1 + t²)]^t E[‖∇p‖^{2t}]`, from no hypotheses, in degree `2t` and size
  `μ (c (1 + t²) n d² N²)^t + μ (N (1 + μ))^{2t}`, `μ = E[(1 + ‖X‖²)^{d t}]`, `n = |ι|`,
  `N = |A|`.

**Proof sketch.** Let `Uⱼ = Pⱼ - E Pⱼ`, `R = ‖U‖²`, `W = ‖∇P‖²`, and `H = c (1 + q²)`, and write
`M_q = E[R^q]`, `G = E[W^q]`, `L = E[R^{q-1}]`, and `X₁ = E[R^{q-1} W]`. For tuples `J : [q] → κ`
let `f_J = ∏ₐ U_{J a}`, so that `∑_J f_J² = R^q`. Then `Q = c q² X₁ + c L E[W] - M_q` is the sum of
four sums of squares:

* the Poincaré gaps of the `f_J`;
* `c E[q ∑ₐ zₐ² - (∑ₐ zₐ)²]`, for the Leibniz rule `∂ᵢ f_J = ∑ₐ zₐ`, where
  `∑_{J, i, a} zₐ² = q R^{q-1} W`;
* the Cauchy–Schwarz gaps of `f_J = U_{J 0} ∏_{b ≠ 0} U_{J b}`;
* `L` times the Poincaré gaps of the `Uⱼ`, as `E Uⱼ = 0`.

Young's inequality `(q - 1) a^q + b^q - q a^{q-1} b ≥ 0` at `a = R`, `b = H W` gives
`Y = (q - 1) M_q + H^q G - q H X₁`, and at `a = R(x)`, `b = H W(y)` for two independent copies `x`,
`y` of `X` (`SoS.copyMoment`) gives `Y' = (q - 1) M_q + H^q G - q H L E[W]`. Then
`H^q G - M_q = q Q + q²/(1 + q²) Y + 1/(1 + q²) Y'`.

For the size, every moment of degree at most `2 d t` is at most `μ` in absolute value
(`SoS.abs_moment_le_momentExpect_one_add_sum_X_sq_pow`), so `‖E F‖₁ ≤ μ ‖F‖₁`
(`SoS.coeffNorm1_momentExpect_le`); and `‖p‖₁ ≤ N`, `‖∂ᵢ p‖₁ ≤ d N`, and `‖E p‖₁ ≤ μ N`.

## References

* [R. Adamczak and P. Wolff, *Concentration inequalities for non-Lipschitz functions with bounded
  derivatives of higher order*][AW15]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι σ κ : Type*} [Fintype ι] [Fintype κ] {M : (ι →₀ ℕ) → ℝ}

namespace LpPoincare

/-! ### Sums over tuples and degrees -/

/-- `∑_{J : [q] → κ} g(J a) ∏_{b ≠ a} h(J b) = (∑ⱼ gⱼ) (∑ⱼ hⱼ)^{q-1}`. -/
private theorem sum_mul_prod_erase {S : Type*} [CommSemiring S] {q : ℕ} (a : Fin q)
    (g h : κ → S) :
    ∑ J : Fin q → κ, g (J a) * ∏ b ∈ univ.erase a, h (J b) =
      (∑ j, g j) * (∑ j, h j) ^ (q - 1) := by
  let k : Fin q → κ → S := fun b ↦ if b = a then g else h
  have hka : k a = g := ite_eq_left rfl
  have hk : ∀ b ∈ univ.erase a, k b = h := fun b hb ↦ ite_eq_right (ne_of_mem_erase hb)
  have e : ∀ J : Fin q → κ, g (J a) * ∏ b ∈ univ.erase a, h (J b) = ∏ b, k b (J b) := fun J ↦ by
    rw [← mul_prod_erase univ (fun b ↦ k b (J b)) (mem_univ a), hka]
    congr 1
    exact prod_congr rfl fun b hb ↦ by rw [hk b hb]
  have hprod : ∏ b ∈ univ.erase a, ∑ j, k b j = ∏ b ∈ univ.erase a, ∑ j, h j :=
    prod_congr rfl fun b hb ↦ by rw [hk b hb]
  rw [sum_congr rfl fun J _ ↦ e J, ← Fintype.prod_sum k,
    ← mul_prod_erase univ (fun b ↦ ∑ j, k b j) (mem_univ a), hka, hprod, prod_const,
    card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]

omit [Fintype ι] [Fintype κ] in
/-- `∏ₐ U_{J a}` has degree at most `r q`. -/
private theorem totalDegree_prod_tuple_le {R : Type*} [CommSemiring R]
    {U : κ → MvPolynomial ι R} {r : ℕ} (hU : ∀ j, (U j).totalDegree ≤ r) {q : ℕ}
    (J : Fin q → κ) : (∏ a, U (J a)).totalDegree ≤ r * q :=
  (totalDegree_prod_le_of_le univ fun a _ ↦ hU (J a)).trans_eq
    (by rw [card_univ, Fintype.card_fin, mul_comm])

omit [Fintype ι] [Fintype κ] in
/-- `∑ⱼ Fⱼ²` has degree at most `2d` when every `Fⱼ` has degree at most `d`. -/
theorem totalDegree_sum_sq_le {τ R : Type*} [Fintype τ] [CommSemiring R]
    {F : τ → MvPolynomial ι R} {d : ℕ} (hF : ∀ j, (F j).totalDegree ≤ d) :
    (∑ j, F j ^ 2).totalDegree ≤ 2 * d :=
  totalDegree_finsetSum_le fun j _ ↦ totalDegree_pow_le_of_le 2 (hF j)

omit [Fintype ι] [Fintype κ] in
/-- `m ∑ₐ zₐ² - (∑ₐ zₐ)²` is a sum of squares, for `m` terms with coefficients in `ℝ[a]`. -/
private theorem isSumSq_natCast_mul_sum_sq_sub {m : ℕ}
    (z : Fin m → MvPolynomial ι (MvPolynomial σ ℝ)) :
    IsSumSq (C (m : MvPolynomial σ ℝ) * ∑ a, z a ^ 2 - (∑ a, z a) ^ 2) := by
  have h := (isSumSq_card_mul_sum_sq_sub univ fun a ↦ (sumAlgEquiv ℝ ι σ).symm (z a)).map
    (sumAlgEquiv ℝ ι σ)
  rw [map_natCast (C : MvPolynomial σ ℝ →+* MvPolynomial ι (MvPolynomial σ ℝ))]
  simpa only [map_sub, map_mul, map_natCast, map_pow, map_sum, AlgEquiv.apply_symm_apply,
    card_univ, Fintype.card_fin] using h

/-! ### The four sums of squares behind `Q = c q² X₁ + c L E[W] - M_q` -/

/-- **The Poincaré gaps of the products** `f_J = ∏ₐ U_{J a}`, `J : [n + 1] → κ`:
`c ∑_J ∑ᵢ E[(∂ᵢ f_J)²] - E[R^{n+1}] + ∑_J E[f_J]²` is a sum of squares, `R = ∑ⱼ Uⱼ²`. -/
private theorem isSumSq_gap_prod {c : ℝ} {r n : ℕ}
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ r * (n + 1) →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    {U : κ → MvPolynomial ι (MvPolynomial σ ℝ)} (hU : ∀ j, (U j).totalDegree ≤ r) :
    IsSumSq (C c * ∑ J : Fin (n + 1) → κ, ∑ i, momentExpect M (pderiv i (∏ a, U (J a)) ^ 2) -
      momentExpect M ((∑ j, U j ^ 2) ^ (n + 1)) +
      ∑ J : Fin (n + 1) → κ, momentExpect M (∏ a, U (J a)) ^ 2) := by
  have e : momentExpect M ((∑ j, U j ^ 2) ^ (n + 1)) =
      ∑ J : Fin (n + 1) → κ, momentExpect M ((∏ a, U (J a)) ^ 2) := by
    rw [Fintype.sum_pow, momentExpect_sum]
    exact sum_congr rfl fun J _ ↦ by rw [prod_pow]
  rw [e, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact IsSumSq.sum fun J _ ↦ isSumSq_poincareGap hpoinc (totalDegree_prod_tuple_le hU J)

/-- **The Leibniz rule for the products**: with `zₐ = (∏_{b ≠ a} U_{J b}) ∂ᵢ U_{J a}`, so that
`∂ᵢ f_J = ∑ₐ zₐ` and `∑_{J, i, a} zₐ² = (n + 1) R^n W`, the sum over `J`, `i` of
`c E[(n + 1) ∑ₐ zₐ² - (∑ₐ zₐ)²]` is `c ((n + 1)² E[R^n W] - ∑_J ∑ᵢ E[(∂ᵢ f_J)²])`. -/
private theorem isSumSq_leibniz_prod {c : ℝ} (hc : 0 ≤ c) {r n : ℕ}
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ r * (n + 1) → 0 ≤ momentExpect M (p ^ 2))
    {U : κ → MvPolynomial ι (MvPolynomial σ ℝ)} (hU : ∀ j, (U j).totalDegree ≤ r) :
    IsSumSq (C c * (((n + 1 : ℕ) : MvPolynomial σ ℝ) ^ 2 *
        momentExpect M ((∑ j, U j ^ 2) ^ n * ∑ j, ∑ i, pderiv i (U j) ^ 2) -
      ∑ J : Fin (n + 1) → κ, ∑ i, momentExpect M (pderiv i (∏ a, U (J a)) ^ 2))) := by
  have hd : ∀ (J : Fin (n + 1) → κ) i a,
      ((∏ b ∈ univ.erase a, U (J b)) * pderiv i (U (J a))).totalDegree ≤ r * (n + 1) :=
    fun J i a ↦ (totalDegree_mul_le_of_le (totalDegree_prod_le_of_le _ fun b _ ↦ hU (J b))
      (((totalDegree_pderiv_le i _).trans tsub_le_self).trans (hU (J a)))).trans_eq (by
        rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
        ring)
  have hF : ∀ (J : Fin (n + 1) → κ) i, IsSumSq (momentExpect M
      (C ((n + 1 : ℕ) : MvPolynomial σ ℝ) *
          ∑ a, ((∏ b ∈ univ.erase a, U (J b)) * pderiv i (U (J a))) ^ 2 -
        (∑ a, (∏ b ∈ univ.erase a, U (J b)) * pderiv i (U (J a))) ^ 2)) := fun J i ↦
    isSumSq_momentExpect_of_isSumSq hpos (isSumSq_natCast_mul_sum_sq_sub _)
      ((totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans
        (totalDegree_finsetSum_le fun a _ ↦ totalDegree_pow_le_of_le 2 (hd J i a)))
        (totalDegree_pow_le_of_le 2 (totalDegree_finsetSum_le fun a _ ↦ hd J i a))).trans_eq
        (max_self _))
  have hz : ∀ i, ∑ J : Fin (n + 1) → κ,
      ∑ a, ((∏ b ∈ univ.erase a, U (J b)) * pderiv i (U (J a))) ^ 2 =
      ((n + 1 : ℕ) : MvPolynomial ι (MvPolynomial σ ℝ)) *
        ((∑ j, U j ^ 2) ^ n * ∑ j, pderiv i (U j) ^ 2) := fun i ↦ by
    have e : ∀ a : Fin (n + 1), ∑ J : Fin (n + 1) → κ,
        ((∏ b ∈ univ.erase a, U (J b)) * pderiv i (U (J a))) ^ 2 =
        (∑ j, U j ^ 2) ^ n * ∑ j, pderiv i (U j) ^ 2 := fun a ↦ by
      have := sum_mul_prod_erase a (fun j ↦ pderiv i (U j) ^ 2) fun j ↦ U j ^ 2
      rw [Nat.add_sub_cancel] at this
      rw [mul_comm ((∑ j, U j ^ 2) ^ n), ← this]
      exact sum_congr rfl fun J _ ↦ by rw [mul_pow, prod_pow]; ring
    rw [sum_comm, sum_congr rfl fun a _ ↦ e a, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsum : ∑ J : Fin (n + 1) → κ, ∑ i, momentExpect M
      (∑ a, ((∏ b ∈ univ.erase a, U (J b)) * pderiv i (U (J a))) ^ 2) =
      ((n + 1 : ℕ) : MvPolynomial σ ℝ) *
        momentExpect M ((∑ j, U j ^ 2) ^ n * ∑ j, ∑ i, pderiv i (U j) ^ 2) := by
    simp only [← momentExpect_sum]
    rw [sum_comm (s := (univ : Finset (Fin (n + 1) → κ))), sum_congr rfl fun i _ ↦ hz i,
      ← mul_sum, ← mul_sum, sum_comm (s := (univ : Finset ι)),
      ← map_natCast (C : MvPolynomial σ ℝ →+* MvPolynomial ι (MvPolynomial σ ℝ)),
      momentExpect_C_mul]
  have h := (isSumSq_C hc).mul (IsSumSq.sum fun (J : Fin (n + 1) → κ) (_ : J ∈ univ) ↦
    IsSumSq.sum fun i (_ : i ∈ univ) ↦ hF J i)
  convert h using 2
  simp only [pderiv_prod, momentExpect_sub, momentExpect_C_mul, sum_sub_distrib, ← mul_sum,
    hsum]
  ring

omit [Fintype ι] in
/-- **Cauchy–Schwarz for the products**: `E[R] E[R^n] - ∑_J E[f_J]²` is the sum over `J` of the
Cauchy–Schwarz gaps `E[U_{J 0}²] E[(∏_{b ≠ 0} U_{J b})²] - E[f_J]²`. -/
private theorem isSumSq_cauchySchwarz_prod {r n : ℕ}
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ r * (n + 1) → 0 ≤ momentExpect M (p ^ 2))
    {U : κ → MvPolynomial ι (MvPolynomial σ ℝ)} (hU : ∀ j, (U j).totalDegree ≤ r) :
    IsSumSq (momentExpect M (∑ j, U j ^ 2) * momentExpect M ((∑ j, U j ^ 2) ^ n) -
      ∑ J : Fin (n + 1) → κ, momentExpect M (∏ a, U (J a)) ^ 2) := by
  have hd : ∀ J : Fin (n + 1) → κ, (∏ b ∈ univ.erase 0, U (J b)).totalDegree ≤ r * (n + 1) :=
    fun J ↦ (totalDegree_prod_le_of_le _ fun b _ ↦ hU (J b)).trans (by
      rw [card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
        mul_comm]
      exact Nat.mul_le_mul le_rfl (Nat.le_add_right n 1))
  have e1 : ∀ J : Fin (n + 1) → κ, U (J 0) * ∏ b ∈ univ.erase 0, U (J b) = ∏ a, U (J a) :=
    fun J ↦ mul_prod_erase univ (fun a ↦ U (J a)) (mem_univ 0)
  have h := IsSumSq.sum fun (J : Fin (n + 1) → κ) (_ : J ∈ univ) ↦
    isSumSq_momentExpect_mul_sub_sq hpos
      ((hU (J 0)).trans (Nat.le_mul_of_pos_right r n.succ_pos)) (hd J)
  simp only [e1] at h
  have e : ∑ J : Fin (n + 1) → κ, momentExpect M (U (J 0) ^ 2) *
      momentExpect M ((∏ b ∈ univ.erase 0, U (J b)) ^ 2) =
      momentExpect M (∑ j, U j ^ 2) * momentExpect M ((∑ j, U j ^ 2) ^ n) := by
    have := sum_mul_prod_erase (0 : Fin (n + 1)) (fun j ↦ C (momentExpect M (U j ^ 2)))
      fun j ↦ U j ^ 2
    rw [Nat.add_sub_cancel, ← map_sum, ← momentExpect_sum] at this
    rw [← momentExpect_C_mul, ← this, momentExpect_sum]
    exact sum_congr rfl fun J _ ↦ by rw [momentExpect_C_mul, prod_pow]
  rw [← e, ← sum_sub_distrib]
  exact h

/-- **The Poincaré gaps of the coordinates**, times `E[R^n]`: as `E[Uⱼ] = 0`,
`E[R^n] (c E[W] - E[R])` is a sum of squares, `W = ∑ⱼ ∑ᵢ (∂ᵢ Uⱼ)²`. -/
private theorem isSumSq_gap_coord {c : ℝ} {r n : ℕ}
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ r * (n + 1) → 0 ≤ momentExpect M (p ^ 2))
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ r * (n + 1) →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    {U : κ → MvPolynomial ι (MvPolynomial σ ℝ)} (hU : ∀ j, (U j).totalDegree ≤ r)
    (hU0 : ∀ j, momentExpect M (U j) = 0) :
    IsSumSq (momentExpect M ((∑ j, U j ^ 2) ^ n) *
      (C c * momentExpect M (∑ j, ∑ i, pderiv i (U j) ^ 2) - momentExpect M (∑ j, U j ^ 2))) := by
  have hg : ∀ j, IsSumSq (C c * ∑ i, momentExpect M (pderiv i (U j) ^ 2) -
      momentExpect M (U j ^ 2)) := fun j ↦ by
    have := isSumSq_poincareGap hpoinc
      ((hU j).trans (Nat.le_mul_of_pos_right r n.succ_pos))
    rwa [hU0, zero_pow two_ne_zero, add_zero] at this
  refine (isSumSq_momentExpect_of_isSumSq hpos ((IsSumSq.sum_sq univ U).pow n)
    ((totalDegree_pow_le_of_le n (totalDegree_sum_sq_le hU)).trans
      ((Nat.mul_le_mul_right _ (Nat.le_add_right n 1)).trans_eq (by ring)))).mul ?_
  convert IsSumSq.sum fun j (_ : j ∈ univ) ↦ hg j using 1
  rw [momentExpect_sum, momentExpect_sum, mul_sum, ← sum_sub_distrib]
  simp only [momentExpect_sum]

/-! ### Young's inequality under the expectation -/

/-- `R = ∑ⱼ Uⱼ²` and `W = ∑ⱼ ∑ᵢ (∂ᵢ Uⱼ)²` are sums of squares of degree at most `2r`. -/
private theorem isSumSq_sumSq_gradSq {r : ℕ} {U : κ → MvPolynomial ι (MvPolynomial σ ℝ)}
    (hU : ∀ j, (U j).totalDegree ≤ r) :
    (IsSumSq (∑ j, U j ^ 2) ∧ (∑ j, U j ^ 2).totalDegree ≤ 2 * r) ∧
      (IsSumSq (∑ j, ∑ i, pderiv i (U j) ^ 2) ∧
        (∑ j, ∑ i, pderiv i (U j) ^ 2).totalDegree ≤ 2 * r) :=
  ⟨⟨IsSumSq.sum_sq _ _, totalDegree_sum_sq_le hU⟩, IsSumSq.sum fun _ _ ↦ IsSumSq.sum_sq _ _,
    totalDegree_finsetSum_le fun j _ ↦
      totalDegree_sum_sq_le fun i ↦ ((totalDegree_pderiv_le i _).trans tsub_le_self).trans (hU j)⟩

/-- **Young's inequality under an expectation** `E'` that maps sums of squares of degree at most
`2r (n + 1)` in `x` to sums of squares: for sums of squares `A`, `B` of degree at most `2r` and
`H ≥ 0`, `n E'[A^{n+1}] + H^{n+1} E'[B^{n+1}] - (n + 1) H E'[A^n B]` is a sum of squares. -/
private theorem isSumSq_momentExpect_young {ι' : Type*} {M' : (ι' →₀ ℕ) → ℝ} {r n : ℕ}
    (hE : ∀ F : MvPolynomial ι' (MvPolynomial σ ℝ), IsSumSq F →
      F.totalDegree ≤ 2 * (r * (n + 1)) → IsSumSq (momentExpect M' F))
    {H : ℝ} (hH : 0 ≤ H) {A B : MvPolynomial ι' (MvPolynomial σ ℝ)} (hA : IsSumSq A)
    (hB : IsSumSq B) (hAd : A.totalDegree ≤ 2 * r) (hBd : B.totalDegree ≤ 2 * r) :
    IsSumSq ((n : MvPolynomial σ ℝ) * momentExpect M' (A ^ (n + 1)) +
      C (H ^ (n + 1)) * momentExpect M' (B ^ (n + 1)) -
      ((n : MvPolynomial σ ℝ) + 1) * C H * momentExpect M' (A ^ n * B)) := by
  have hy := isSumSq_young_of_isSumSq hA (((isSumSq_C hH).map
    (C : MvPolynomial σ ℝ →+* MvPolynomial ι' (MvPolynomial σ ℝ))).mul hB) (q := n + 1)
    (by omega)
  have hy' : IsSumSq (C (n : MvPolynomial σ ℝ) * A ^ (n + 1) + C (C (H ^ (n + 1))) * B ^ (n + 1) -
      C (((n : MvPolynomial σ ℝ) + 1) * C H) * (A ^ n * B)) := by
    convert hy using 1
    simp only [map_natCast, map_mul, map_add, map_one, map_pow, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    ring
  have h1 : (A ^ (n + 1)).totalDegree ≤ 2 * (r * (n + 1)) :=
    (totalDegree_pow_le_of_le _ hAd).trans_eq (by ring)
  have h2 : (B ^ (n + 1)).totalDegree ≤ 2 * (r * (n + 1)) :=
    (totalDegree_pow_le_of_le _ hBd).trans_eq (by ring)
  have h3 : (A ^ n * B).totalDegree ≤ 2 * (r * (n + 1)) :=
    (totalDegree_mul_le_of_le (totalDegree_pow_le_of_le n hAd) hBd).trans_eq (by ring)
  have := hE _ hy' ((totalDegree_sub_le_of_le
    ((totalDegree_add_le_of_le ((totalDegree_C_mul_le _ _).trans h1)
      ((totalDegree_C_mul_le _ _).trans h2)).trans_eq (max_self _))
    ((totalDegree_C_mul_le _ _).trans h3)).trans_eq (max_self _))
  rwa [momentExpect_sub, momentExpect_add, momentExpect_C_mul, momentExpect_C_mul,
    momentExpect_C_mul] at this

/-- **Young's inequality for two independent copies** `x`, `y` of `X`, at `R(x)` and `H W(y)`:
`n E[R^{n+1}] + H^{n+1} E[W^{n+1}] - (n + 1) H E[R^n] E[W]` is a sum of squares. -/
private theorem isSumSq_momentExpect_young_copy (hone : M 0 = 1) {r n : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ r * (n + 1) → 0 ≤ momentExpect M (p ^ 2))
    {U : κ → MvPolynomial ι (MvPolynomial σ ℝ)} (hU : ∀ j, (U j).totalDegree ≤ r) :
    IsSumSq ((n : MvPolynomial σ ℝ) * momentExpect M ((∑ j, U j ^ 2) ^ (n + 1)) +
      C (H ^ (n + 1)) * momentExpect M ((∑ j, ∑ i, pderiv i (U j) ^ 2) ^ (n + 1)) -
      ((n : MvPolynomial σ ℝ) + 1) * C H * (momentExpect M ((∑ j, U j ^ 2) ^ n) *
        momentExpect M (∑ j, ∑ i, pderiv i (U j) ^ 2))) := by
  obtain ⟨⟨hRs, hRd⟩, hWs, hWd⟩ := isSumSq_sumSq_gradSq hU
  have hl : ∀ F : MvPolynomial ι (MvPolynomial σ ℝ),
      momentExpect (copyMoment M) (rename Sum.inl F) = momentExpect M F := fun F ↦ by
    simpa [momentExpect_one, hone] using momentExpect_copy_rename_mul (M := M) F 1
  have hr : ∀ G : MvPolynomial ι (MvPolynomial σ ℝ),
      momentExpect (copyMoment M) (rename Sum.inr G) = momentExpect M G := fun G ↦ by
    simpa [momentExpect_one, hone] using momentExpect_copy_rename_mul (M := M) 1 G
  have h := isSumSq_momentExpect_young
    (fun F hF hd ↦ isSumSq_momentExpect_of_isSumSq (copyMoment_pos hpos) hF hd) hH
    (hRs.map (rename (Sum.inl : ι → ι ⊕ ι))) (hWs.map (rename (Sum.inr : ι → ι ⊕ ι)))
    ((totalDegree_rename_le _ _).trans hRd) ((totalDegree_rename_le _ _).trans hWd)
  simpa only [← map_pow, hl, hr, momentExpect_copy_rename_mul] using h

/-! ### The final identity -/

/-- **The final identity**: with `k = n + 1`, `H = c (1 + k²)`, and `u (1 + k²) = 1`,
`H^k G - M_q = u (k (1 + k²) Q + k² Y + Y')` for
`Q = c k² X₁ + c L E[W] - M_q`, `Y = n M_q + H^k G - k H X₁`, and
`Y' = n M_q + H^k G - k H L E[W]`. -/
private theorem isSumSq_of_identity {S : Type*} [CommRing S] {u m c' h g Mq X L EW : S}
    (hu : u * (1 + (m + 1) ^ 2) = 1) (hh : h = c' * (1 + (m + 1) ^ 2)) (hu' : IsSumSq u)
    (hm : IsSumSq m) (hQ : IsSumSq (c' * (m + 1) ^ 2 * X + c' * L * EW - Mq))
    (hY : IsSumSq (m * Mq + g - (m + 1) * h * X))
    (hY' : IsSumSq (m * Mq + g - (m + 1) * h * (L * EW))) :
    IsSumSq (g - Mq) := by
  have e : g - Mq = u * ((m + 1) * (1 + (m + 1) ^ 2) * (c' * (m + 1) ^ 2 * X + c' * L * EW - Mq) +
      (m + 1) ^ 2 * (m * Mq + g - (m + 1) * h * X) + (m * Mq + g - (m + 1) * h * (L * EW))) := by
    linear_combination (Mq - g) * hu + u * ((m + 1) ^ 3 * X + (m + 1) * L * EW) * hh
  have hm1 : IsSumSq (m + 1) := hm.add IsSumSq.one
  rw [e]
  exact hu'.mul ((((hm1.mul (IsSumSq.one.add (hm1.pow 2))).mul hQ).add
    ((hm1.pow 2).mul hY)).add hY')

/-- The Poincaré inequality in `L^{2(n+1)}` for centered `Uⱼ`: with `R = ∑ⱼ Uⱼ²` and
`W = ∑ⱼ ∑ᵢ (∂ᵢ Uⱼ)²`, `[c (1 + (n + 1)²)]^{n+1} E[W^{n+1}] - E[R^{n+1}]` is a sum of squares. -/
private theorem isSumSq_lpPoincare_succ {c : ℝ} (hc : 0 ≤ c) (hone : M 0 = 1) {r n : ℕ}
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ r * (n + 1) → 0 ≤ momentExpect M (p ^ 2))
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ r * (n + 1) →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    {U : κ → MvPolynomial ι (MvPolynomial σ ℝ)} (hU : ∀ j, (U j).totalDegree ≤ r)
    (hU0 : ∀ j, momentExpect M (U j) = 0) :
    IsSumSq (C ((c * (1 + ((n + 1 : ℕ) : ℝ) ^ 2)) ^ (n + 1)) *
        momentExpect M ((∑ j, ∑ i, pderiv i (U j) ^ 2) ^ (n + 1)) -
      momentExpect M ((∑ j, U j ^ 2) ^ (n + 1))) := by
  have hq : (0 : ℝ) < 1 + ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  obtain ⟨⟨hRs, hRd⟩, hWs, hWd⟩ := isSumSq_sumSq_gradSq hU
  have hQ : IsSumSq (C c * ((n : MvPolynomial σ ℝ) + 1) ^ 2 *
        momentExpect M ((∑ j, U j ^ 2) ^ n * ∑ j, ∑ i, pderiv i (U j) ^ 2) +
      C c * momentExpect M ((∑ j, U j ^ 2) ^ n) * momentExpect M (∑ j, ∑ i, pderiv i (U j) ^ 2) -
      momentExpect M ((∑ j, U j ^ 2) ^ (n + 1))) := by
    have h := (((isSumSq_gap_prod hpoinc hU).add (isSumSq_leibniz_prod hc hpos hU)).add
      (isSumSq_cauchySchwarz_prod hpos hU)).add (isSumSq_gap_coord hpos hpoinc hU hU0)
    convert h using 1
    push_cast
    ring
  have hH : 0 ≤ c * (1 + ((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have hu : (C (1 + ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ : MvPolynomial σ ℝ) *
      (1 + ((n : MvPolynomial σ ℝ) + 1) ^ 2) = 1 := by
    rw [show (1 + ((n : MvPolynomial σ ℝ) + 1) ^ 2) = C (1 + ((n + 1 : ℕ) : ℝ) ^ 2) by simp,
      ← map_mul, inv_mul_cancel₀ hq.ne', map_one]
  have hh : (C (c * (1 + ((n + 1 : ℕ) : ℝ) ^ 2)) : MvPolynomial σ ℝ) =
      C c * (1 + ((n : MvPolynomial σ ℝ) + 1) ^ 2) := by
    simp
  exact isSumSq_of_identity hu hh (isSumSq_C (inv_nonneg.2 hq.le)) (IsSumSq.natCast n) hQ
    (isSumSq_momentExpect_young (fun F hF hd ↦ isSumSq_momentExpect_of_isSumSq hpos hF hd) hH
      hRs hWs hRd hWd)
    (isSumSq_momentExpect_young_copy hone hH hpos hU)

end LpPoincare

/-- **The Poincaré inequality in `L^{2q}`**: for polynomials `Pⱼ` of degree at most `r` in `x` with
coefficients in `ℝ[a]`, `[c (1 + q²)]^q E[‖∇P‖^{2q}] - E[‖P - E P‖^{2q}]` is a sum of squares in
`a`. -/
theorem isSumSq_lpPoincare {c : ℝ} (hc : 0 ≤ c) (hone : M 0 = 1) {r q : ℕ}
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ r * q → 0 ≤ momentExpect M (p ^ 2))
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ r * q →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    (P : κ → MvPolynomial ι (MvPolynomial σ ℝ)) (hP : ∀ j, (P j).totalDegree ≤ r) :
    IsSumSq (C ((c * (1 + (q : ℝ) ^ 2)) ^ q) * momentExpect M (gradSqNorm P ^ q) -
      momentExpect M (centeredSqNorm M P ^ q)) := by
  have hU0 : ∀ j, momentExpect M (P j - C (momentExpect M (P j))) = 0 := fun j ↦ by
    rw [momentExpect_sub, momentExpect_C, hone, one_smul, sub_self]
  have hU : ∀ j, (P j - C (momentExpect M (P j))).totalDegree ≤ r := fun j ↦
    (totalDegree_sub_le_of_le (hP j) (totalDegree_C _).le).trans_eq (max_eq_left (Nat.zero_le r))
  have hW : gradSqNorm P = ∑ j, ∑ i, pderiv i (P j - C (momentExpect M (P j))) ^ 2 := by
    simp only [gradSqNorm, map_sub, pderiv_C, sub_zero]
  rw [hW, centeredSqNorm]
  obtain _ | n := q
  · rw [pow_zero, pow_zero, pow_zero, map_one, one_mul, sub_self]
    exact IsSumSq.zero
  · exact LpPoincare.isSumSq_lpPoincare_succ hc hone hpos hpoinc hU hU0

namespace LpPoincare

/-! ### Sizes for a polynomial with indeterminate coefficients -/

/-- `E[‖∇p‖^{2t}]` has degree at most `2t`, for `p = ∑_{α ∈ A} p_α x^α`. -/
private theorem totalDegree_momentExpect_gradSq_genericPoly_pow_le (A : Finset (ι →₀ ℕ))
    (t : ℕ) : (momentExpect M ((∑ i, pderiv i (genericPoly A) ^ 2) ^ t)).totalDegree ≤ 2 * t := by
  have hc := totalDegree_coeff_pderiv_le (totalDegree_coeff_genericPoly_le A)
  have hcoeff : ∀ β, ((∑ i, pderiv i (genericPoly A) ^ 2).coeff β).totalDegree ≤ 2 := fun β ↦ by
    rw [coeff_sum]
    exact totalDegree_finsetSum_le fun i _ ↦ by
      rw [sq]
      exact totalDegree_coeff_mul_le (hc i) (hc i) β
  exact (totalDegree_momentExpect_le (totalDegree_coeff_pow_le hcoeff t)).trans_eq (mul_comm t 2)

/-- `‖E[‖∇p‖^{2t}]‖₁ ≤ B (n d² |A|²)^t` for `p = ∑_{α ∈ A} p_α x^α` with every `|α| ≤ d`, when
`|M β| ≤ B` for `|β| ≤ D` and `2 d t ≤ D`, `n = |ι|`. -/
private theorem coeffNorm1_momentExpect_gradSq_genericPoly_pow_le {A : Finset (ι →₀ ℕ)} {d : ℕ}
    (hA : ∀ α ∈ A, α.degree ≤ d) {B : ℝ} {D t : ℕ} (hB : ∀ β : ι →₀ ℕ, β.degree ≤ D → |M β| ≤ B)
    (ht : 2 * (d * t) ≤ D) :
    coeffNorm1 (momentExpect M ((∑ i, pderiv i (genericPoly A) ^ 2) ^ t)) ≤
      B * (Fintype.card ι * d ^ 2 * A.card ^ 2) ^ t := by
  have hp := totalDegree_genericPoly_le hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  have hdeg : (∑ i, pderiv i (genericPoly A) ^ 2).totalDegree ≤ 2 * d :=
    totalDegree_finsetSum_le fun i _ ↦
      totalDegree_pow_le_of_le 2 (((totalDegree_pderiv_le i _).trans tsub_le_self).trans hp)
  have hnorm : iterCoeffNorm1 (∑ i, pderiv i (genericPoly A) ^ 2) ≤
      Fintype.card ι * d ^ 2 * A.card ^ 2 :=
    (iterCoeffNorm1_sum_le_card_mul _ _ (b := (d * A.card) ^ 2) fun i _ ↦
      iterCoeffNorm1_pow_le_of_le ((iterCoeffNorm1_pderiv_le hp i).trans
        (mul_le_mul_of_nonneg_left (iterCoeffNorm1_genericPoly_le A) (Nat.cast_nonneg d)))
        2).trans_eq (by rw [card_univ]; ring)
  exact (coeffNorm1_momentExpect_le hB ((totalDegree_pow_le_of_le t hdeg).trans
    ((show t * (2 * d) = 2 * (d * t) by ring).trans_le ht))).trans
    (mul_le_mul_of_nonneg_left (iterCoeffNorm1_pow_le_of_le hnorm t) hB0)

end LpPoincare

namespace Derives

/-- **The Poincaré inequality in `L^{2t}`** for a polynomial with indeterminate coefficients:
for `X` with moments `E[X^β] = M β`, `M 0 = 1`, positive on squares, and with the Poincaré
inequality `E[f²] - E[f]² ≤ c ∑ᵢ E[(∂ᵢ f)²]` for polynomials `f` of degree at most `d t`, and
`p = ∑_{α ∈ A} p_α x^α` (`SoS.genericPoly`) with every `|α| ≤ d` and indeterminates `p_α = X α`,
`E[(p - E p)^{2t}] ≤ [c (1 + t²)]^t E[‖∇p‖^{2t}]`, from no hypotheses, in degree `2t` and size
`μ (c (1 + t²) n d² N²)^t + μ (N (1 + μ))^{2t}`, `μ = E[(1 + ‖X‖²)^{d t}]`, `n = |ι|`,
`N = |A|`.

No SoS source found; for the Poincaré inequality in `L^{2t}`, an SoS form with an explicit constant,
see [AW15, §3]. -/
theorem lp_poincare {c : ℝ} (hc : 0 ≤ c) (hone : M 0 = 1) {d t : ℕ}
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ d * t → 0 ≤ momentExpect M (p ^ 2))
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ d * t →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    {A : Finset (ι →₀ ℕ)} (hA : ∀ α ∈ A, α.degree ≤ d) :
    Derives (∅ : System (ι →₀ ℕ)) (2 * t) 0
      (momentExpect M ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ (d * t)) *
          (c * (1 + (t : ℝ) ^ 2) * Fintype.card ι * d ^ 2 * A.card ^ 2) ^ t +
        momentExpect M ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ (d * t)) *
          (A.card * (1 + momentExpect M ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ (d * t)))) ^
            (2 * t))
      (C ((c * (1 + (t : ℝ) ^ 2)) ^ t) *
          momentExpect M ((∑ i, pderiv i (genericPoly A) ^ 2) ^ t) -
        momentExpect M ((genericPoly A - C (momentExpect M (genericPoly A))) ^ (2 * t))) := by
  have hμ : ∀ β : ι →₀ ℕ, β.degree ≤ 2 * (d * t) →
      |M β| ≤ momentExpect M ((1 + ∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ (d * t)) :=
    fun β hβ ↦ abs_moment_le_momentExpect_one_add_sum_X_sq_pow hpos hβ
  have hsos := isSumSq_lpPoincare hc hone hpos hpoinc (fun _ : Unit ↦ genericPoly A)
    fun _ ↦ totalDegree_genericPoly_le hA
  simp only [gradSqNorm, centeredSqNorm, Fintype.sum_unique, ← pow_mul] at hsos
  have hK : 0 ≤ (c * (1 + (t : ℝ) ^ 2)) ^ t := by positivity
  refine of_isSumSq ∅ hsos ((totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans
    (LpPoincare.totalDegree_momentExpect_gradSq_genericPoly_pow_le A t))
    (totalDegree_momentExpect_genericPoly_sub_pow_le A (2 * t))).trans_eq (max_self _)) ?_
  refine (coeffNorm1_sub_le_of_le (coeffNorm1_mul_le_of_le (coeffNorm1_C _).le
    (LpPoincare.coeffNorm1_momentExpect_gradSq_genericPoly_pow_le hA hμ le_rfl))
    (coeffNorm1_momentExpect_genericPoly_sub_pow_le hA hμ (le_of_eq (by ring)))).trans_eq ?_
  rw [abs_of_nonneg hK, mul_left_comm, ← mul_pow]
  ring

end Derives

end SoS

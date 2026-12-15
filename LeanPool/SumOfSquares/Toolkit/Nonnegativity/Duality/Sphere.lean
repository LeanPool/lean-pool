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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Cone
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Extension
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Duality.Gaussian
public import LeanPool.SumOfSquares.Proof
public import LeanPool.SumOfSquares.Soundness

/-!
# Duality on the sphere

Let `f` be a form of degree `2t` in `v = (vᵢ)_{i ∈ ι}`, `ι` nonempty.

* **Duality on the sphere** (`SoS.isSumSq_of_forall_nonneg_pseudoExpectation_sphere`): if
  `𝔼 f ≥ 0` for every degree-`2t` pseudo-expectation `𝔼` satisfying `‖v‖² = 1`
  (`SoS.sphereSystem`), then `f` is a sum of squares (of forms of degree `t`). As a proof:
  `f ≥ 0` from no hypotheses, in degree `2t` and size `‖f‖₁`
  (`SoS.Derives.of_forall_nonneg_pseudoExpectation_sphere`).
* **Even polynomials** (`SoS.Derives.of_forall_nonneg_pseudoExpectation_sphere_of_even`): if every
  monomial of `g` has even degree at most `2t` and `𝔼 g ≥ 0` for all these pseudo-expectations,
  then `g ≥ 0` from `‖v‖² = 1`, in degree `2t` and size `(t + 1) ∑_m |g_m| (n + 1)^{t - deg m/2}`
  (`SoS.sphereNorm`): pad `g` to the form `G = ∑_m g_m v^m ‖v‖^{2t - deg m}`
  (`SoS.Duality.homogenize`), apply the form case to `G`, and `g - G` is a multiple of
  `‖v‖² - 1` (`SoS.Duality.derives_sphere_of_homogenize`, also used for Reznick's theorem on the
  sphere).

**Proof.** In the coefficient space of the forms of degree `2t`, apply conic duality with a
margin (`SoS.Duality.exists_posSemidef_of_forall_nonneg`) to the products `q_a q_c` of a
Gaussian-orthonormal basis `(q_a)` of the forms of degree `t`
(`SoS.Duality.exists_orthonormal_forms`), with `W = 0` and `ℓ₀` the Gaussian expectation: then
`ℓ₀(∑ xₐ x_c q_a q_c) = ‖x‖²`. A functional `L` with `L(p²) ≥ 0` for every form `p` of degree `t`
has `L f ≥ 0` (`SoS.Duality.nonneg_of_forall_pseudoExpectation`), so `f = ∑ Y_{ac} q_a q_c` for
some `Y ≥ 0`, a sum of squares (`SoS.isSumSq_kernel`).

## References

* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
* [C. Josz and D. Henrion, *Strong duality in Lasserre's hierarchy for polynomial
  optimization*][JH16]
* [K. Fang and H. Fawzi, *The sum-of-squares hierarchy on the sphere and applications in quantum
  information theory*][FF21]
-/

@[expose] public section

namespace SoS

open MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- **Duality on the sphere**: if a form `f` of degree `2t` has `𝔼 f ≥ 0` for every degree-`2t`
pseudo-expectation on the sphere, then `f` is a sum of squares.

Known; by duality, as the cone of sums of squares is closed [Lau09, Corollary 3.50]. [JH16, Theorem
1] gives no duality gap for constraints that include a ball, and [FF21, Lemma 13] shows that a form
with a proof on the sphere in its own degree is a sum of squares. -/
theorem isSumSq_of_forall_nonneg_pseudoExpectation_sphere [Nonempty ι] {t : ℕ}
    {f : MvPolynomial ι ℝ} (hf : f.IsHomogeneous (2 * t))
    (h : ∀ E : PseudoExpectation ι (2 * t), E.Satisfies (sphereSystem ι) → 0 ≤ E f) :
    IsSumSq f := by
  classical
  -- the coefficients of the forms of degree `2t`, and back
  let J := Finset.finsuppAntidiag (Finset.univ : Finset ι) (2 * t)
  let cf : MvPolynomial ι ℝ →ₗ[ℝ] J → ℝ := LinearMap.pi fun β ↦ lcoeff ℝ (β : ι →₀ ℕ)
  let poly : (J → ℝ) →ₗ[ℝ] MvPolynomial ι ℝ :=
    ∑ β : J, (monomial (β : ι →₀ ℕ)).comp (LinearMap.proj β)
  have hpoly : ∀ g : MvPolynomial ι ℝ, g.IsHomogeneous (2 * t) → poly (cf g) = g := fun g hg ↦ by
    refine Eq.trans ?_ (Duality.eq_sum_monomial_of_isHomogeneous hg).symm
    simp [poly, cf, J]
  obtain ⟨q, hq, horth, hspan⟩ := Duality.exists_orthonormal_forms (ι := ι) t
  have hgen : ∀ x : Finset.finsuppAntidiag (Finset.univ : Finset ι) t → ℝ,
      ∑ a, ∑ c, (x a * x c) • cf (q a * q c) = cf ((∑ a, C (x a) * q a) * ∑ a, C (x a) * q a) :=
      fun x ↦ by
    funext β
    have e := Duality.apply_sum_mul_sum (lcoeff ℝ (β : ι →₀ ℕ)) q x x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cf, LinearMap.pi_apply,
      lcoeff_apply] at e ⊢
    exact e.symm
  have hP : ∀ x : Finset.finsuppAntidiag (Finset.univ : Finset ι) t → ℝ,
      ((∑ a, C (x a) * q a) * ∑ a, C (x a) * q a).IsHomogeneous (2 * t) := fun x ↦ by
    have hx : (∑ a, C (x a) * q a).IsHomogeneous t :=
      IsHomogeneous.sum _ _ _ fun a _ ↦ (hq a).C_mul (x a)
    rw [two_mul]
    exact hx.mul hx
  obtain ⟨Y, hY, -, hYf⟩ := Duality.exists_posSemidef_of_forall_nonneg
    (fun a c ↦ cf (q a * q c)) ⊥ ((Duality.gaussianExpect ι).comp poly) one_pos
    (fun w hw ↦ by rw [(Submodule.mem_bot ℝ).1 hw, map_zero]) (fun x ↦ by
      rw [hgen, LinearMap.comp_apply, hpoly _ (hP x), Duality.apply_sum_mul_sum, one_mul]
      simp [horth, sq])
    (g := cf f) fun ℓ _ hℓ ↦ Duality.nonneg_of_forall_pseudoExpectation hf h (ℓ.comp cf)
      fun p hp ↦ by
        obtain ⟨x, rfl⟩ := hspan p hp
        rw [LinearMap.comp_apply, ← hgen]
        exact hℓ x
  have hG : (∑ a, ∑ c, C (Y a c) * (q a * q c)).IsHomogeneous (2 * t) := by
    refine IsHomogeneous.sum _ _ _ fun a _ ↦ IsHomogeneous.sum _ _ _ fun c _ ↦ ?_
    rw [two_mul]
    exact ((hq a).mul (hq c)).C_mul _
  have hcf : cf f = cf (∑ a, ∑ c, C (Y a c) * (q a * q c)) := by
    rw [sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 hYf)]
    simp only [map_sum, ← smul_eq_C_mul, map_smul]
  rw [← hpoly f hf, hcf, hpoly _ hG]
  exact isSumSq_kernel (Duality.posSemidef_apply_comm hY) (Duality.posSemidef_sum_mul_nonneg hY) q

/-- The weighted norm `∑_m |g_m| (n + 1)^{t - deg m/2}` of `g`, `n = |ι|`: the weight of a
monomial of degree `2j ≤ 2t` is the size factor of padding it with `‖v‖^{2(t - j)}`. -/
noncomputable def sphereNorm (t : ℕ) (g : MvPolynomial ι ℝ) : ℝ :=
  ∑ m ∈ g.support, |g.coeff m| * ((Fintype.card ι : ℝ) + 1) ^ (t - m.degree / 2)

/-- `sphereNorm t g` may be computed over any finite set of monomials containing the support. -/
private theorem sphereNorm_eq_of_support_subset {t : ℕ} {g : MvPolynomial ι ℝ}
    {U : Finset (ι →₀ ℕ)} (h : g.support ⊆ U) :
    sphereNorm t g = ∑ m ∈ U, |g.coeff m| * ((Fintype.card ι : ℝ) + 1) ^ (t - m.degree / 2) := by
  refine Finset.sum_subset h fun m _ hm ↦ ?_
  rw [notMem_support_iff.1 hm, abs_zero, zero_mul]

theorem sphereNorm_add_le (t : ℕ) (g h : MvPolynomial ι ℝ) :
    sphereNorm t (g + h) ≤ sphereNorm t g + sphereNorm t h := by
  classical
  set U := g.support ∪ h.support
  rw [sphereNorm_eq_of_support_subset (support_add.trans le_rfl : (g + h).support ⊆ U),
    sphereNorm_eq_of_support_subset (Finset.subset_union_left : g.support ⊆ U),
    sphereNorm_eq_of_support_subset (Finset.subset_union_right : h.support ⊆ U),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

theorem sphereNorm_C_mul (t : ℕ) (c : ℝ) (g : MvPolynomial ι ℝ) :
    sphereNorm t (C c * g) = |c| * sphereNorm t g := by
  rw [← smul_eq_C_mul, sphereNorm_eq_of_support_subset support_smul, sphereNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, abs_mul, mul_assoc]

theorem sphereNorm_neg (t : ℕ) (g : MvPolynomial ι ℝ) : sphereNorm t (-g) = sphereNorm t g := by
  have h := sphereNorm_C_mul t (-1) g
  rwa [C_neg, C_1, neg_one_mul, abs_neg, abs_one, one_mul] at h

/-- For a form `f` of degree `2j`, `sphereNorm t f = (n + 1)^{t - j} ‖f‖₁`. -/
theorem sphereNorm_of_isHomogeneous {t j : ℕ} {f : MvPolynomial ι ℝ}
    (hf : f.IsHomogeneous (2 * j)) :
    sphereNorm t f = ((Fintype.card ι : ℝ) + 1) ^ (t - j) * coeffNorm1 f := by
  rw [sphereNorm, coeffNorm1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : m.degree = 2 * j := by
    by_contra h
    exact mem_support_iff.1 hm (hf.coeff_eq_zero h)
  rw [hdeg, Nat.mul_div_cancel_left j two_pos, mul_comm]

theorem sphereNorm_le (t : ℕ) (g : MvPolynomial ι ℝ) :
    sphereNorm t g ≤ ((Fintype.card ι : ℝ) + 1) ^ t * coeffNorm1 g := by
  rw [sphereNorm, coeffNorm1, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (Nat.sub_le _ _))
    (abs_nonneg _)

theorem sphereNorm_nonneg (t : ℕ) (g : MvPolynomial ι ℝ) : 0 ≤ sphereNorm t g :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- On polynomials of degree at most `2t`, `sphereNorm (r + t) g = (n + 1)^r sphereNorm t g`. -/
theorem sphereNorm_add_eq_pow_mul {t : ℕ} (r : ℕ) {g : MvPolynomial ι ℝ}
    (hg : g.totalDegree ≤ 2 * t) :
    sphereNorm (r + t) g = ((Fintype.card ι : ℝ) + 1) ^ r * sphereNorm t g := by
  rw [sphereNorm, sphereNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m.degree ≤ 2 * t := (le_totalDegree hm).trans hg
  rw [show r + t - m.degree / 2 = r + (t - m.degree / 2) by omega, pow_add]
  ring

/-! ### Padding even polynomials to forms -/

/-- For even `|m|`, padding `v^m` gives `v^m ‖v‖^{2(t - |m|/2)}`. -/
private theorem liftMonomial_of_even {t : ℕ} {m : ι →₀ ℕ} (hev : Even m.degree) :
    Duality.liftMonomial t m = monomial m 1 * (∑ i, X i ^ 2) ^ (t - m.degree / 2) := by
  rw [Duality.liftMonomial, ite_eq_left (Nat.even_iff.1 hev)]

/-- `c v^m - c v^m ‖v‖^{2j} = -c v^m (∑_{l<j} ‖v‖^{2l}) (‖v‖² - 1)`, `j = t - |m|/2`, is derived
from `‖v‖² = 1` in degree `2t` with size `t |c| (n + 1)^j`. -/
private theorem derivesEq_monomial_sub_liftMonomial {t : ℕ} {m : ι →₀ ℕ} (hev : Even m.degree)
    (c : ℝ) :
    DerivesEq (sphereSystem ι) (2 * t)
      (t * (|c| * ((Fintype.card ι : ℝ) + 1) ^ (t - m.degree / 2)))
      (monomial m c - C c * Duality.liftMonomial t m) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  rw [liftMonomial_of_even hev]
  generalize hj : t - m.degree / 2 = j
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · refine (DerivesEq.zero _ _ (by positivity)).congr ?_
    rw [pow_zero, mul_one, C_mul_monomial, mul_one, sub_self]
  set s : MvPolynomial ι ℝ := ∑ i, X i ^ 2
  set r : MvPolynomial ι ℝ := ∑ l ∈ Finset.range j, C (-c) * (monomial m 1 * s ^ l) with hr
  have he : r * (s - 1) = monomial m c - C c * (monomial m 1 * s ^ j) := by
    have hg := geom_sum_mul s j
    have hmc : monomial m c = C c * monomial m 1 := by rw [C_mul_monomial, mul_one]
    rw [hr, ← Finset.mul_sum, ← Finset.mul_sum, C_neg, hmc]
    linear_combination (-(C c * monomial m 1)) * hg
  have hdeg : r.totalDegree + (s - 1).totalDegree ≤ 2 * t := by
    have h1 : r.totalDegree ≤ m.degree + 2 * (j - 1) :=
      totalDegree_finsetSum_le fun l hl ↦ ((((isHomogeneous_monomial (d := m) (1 : ℝ) rfl).mul
        (isHomogeneous_sum_X_sq.pow l)).C_mul _).totalDegree_le).trans
          (by have := Finset.mem_range.1 hl; omega)
    have h2 : (s - 1).totalDegree ≤ 2 := totalDegree_sum_X_sq_sub_one_le
    obtain ⟨k, hk⟩ := hev
    omega
  have hsize : coeffNorm1 r * coeffNorm1 (s - 1) ≤ t * (|c| * (n + 1) ^ j) := by
    calc coeffNorm1 r * coeffNorm1 (s - 1) ≤ (∑ l ∈ Finset.range j, |c| * n ^ l) * (n + 1) := by
          refine mul_le_mul ((coeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
            (coeffNorm1_sub_le_of_le coeffNorm1_sum_X_sq.le coeffNorm1_one.le)
            (coeffNorm1_nonneg _) (Finset.sum_nonneg fun l _ ↦ by positivity)
          rw [coeffNorm1_C_mul, coeffNorm1_monomial_mul, abs_neg]
          exact mul_le_mul_of_nonneg_left (coeffNorm1_pow_le_of_le coeffNorm1_sum_X_sq.le l)
            (abs_nonneg c)
      _ ≤ ∑ _l ∈ Finset.range j, |c| * (n + 1) ^ j := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun l hl ↦ ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
          calc n ^ l * (n + 1) ≤ (n + 1) ^ l * (n + 1) := by gcongr; linarith
            _ = (n + 1) ^ (l + 1) := (pow_succ _ _).symm
            _ ≤ (n + 1) ^ j := pow_le_pow_right₀ (by linarith) (Finset.mem_range.1 hl)
      _ ≤ t * (|c| * (n + 1) ^ j) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          gcongr
          exact_mod_cast (by omega : j ≤ t)
  exact ((DerivesEq.ideal (h := ∑ i, X i ^ 2 - 1) (Set.mem_singleton _) r hdeg).mono_size
    hsize).congr he

/-- `g - G`, for the padding `G` of `g` to a form of degree `2t`, is derived from `‖v‖² = 1` in
degree `2t` with size `t · sphereNorm t g`. -/
private theorem derivesEq_sub_homogenize {t : ℕ} {g : MvPolynomial ι ℝ}
    (heven : ∀ m ∈ g.support, Even m.degree) :
    DerivesEq (sphereSystem ι) (2 * t) (t * sphereNorm t g) (g - Duality.homogenize t g) := by
  have e : g - Duality.homogenize t g =
      ∑ m ∈ g.support, (monomial m (g.coeff m) - C (g.coeff m) * Duality.liftMonomial t m) := by
    rw [Duality.homogenize_eq_sum, Finset.sum_sub_distrib, ← g.as_sum]
  rw [e, sphereNorm, Finset.mul_sum]
  exact DerivesEq.sum _ fun m hm ↦ derivesEq_monomial_sub_liftMonomial (heven m hm) _

/-- The padding of `g` is a form of degree `2t`. -/
theorem Duality.isHomogeneous_homogenize {t : ℕ} {g : MvPolynomial ι ℝ}
    (hg : g.totalDegree ≤ 2 * t) : (Duality.homogenize t g).IsHomogeneous (2 * t) := by
  rw [Duality.homogenize_eq_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ IsHomogeneous.C_mul ?_ _
  have hm2 : m.degree ≤ 2 * t := (le_totalDegree hm).trans hg
  unfold Duality.liftMonomial
  split_ifs with h
  · have := (isHomogeneous_monomial (d := m) (1 : ℝ) rfl).mul
      (isHomogeneous_sum_X_sq.pow (t - m.degree / 2))
    rwa [show m.degree + 2 * (t - m.degree / 2) = 2 * t by omega] at this
  · exact isHomogeneous_zero _ _ _

/-- The padding of `g` has `‖G‖₁ ≤ sphereNorm t g`. -/
theorem Duality.coeffNorm1_homogenize_le {t : ℕ} {g : MvPolynomial ι ℝ} :
    coeffNorm1 (Duality.homogenize t g) ≤ sphereNorm t g := by
  rw [Duality.homogenize_eq_sum, sphereNorm]
  refine (coeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [coeffNorm1_C_mul]
  unfold Duality.liftMonomial
  split_ifs with h
  · rw [coeffNorm1_monomial_mul]
    refine mul_le_mul_of_nonneg_left
      ((coeffNorm1_pow_le_of_le coeffNorm1_sum_X_sq.le _).trans ?_) (abs_nonneg _)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
  · simp only [coeffNorm1_zero, mul_zero]
    positivity

/-- On the unit sphere, the padding of `g` takes the values of `g`. -/
theorem Duality.eval_homogenize {t : ℕ} {g : MvPolynomial ι ℝ}
    (heven : ∀ m ∈ g.support, Even m.degree) {u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    eval u (Duality.homogenize t g) = eval u g := by
  have h := (derivesEq_sub_homogenize (t := t) heven).eval_eq_zero (y := u) fun h hh ↦ by
    rw [Set.mem_singleton_iff.1 hh]
    simp [hu]
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- If the padding of `g` to a form of degree `2t` is `≥ 0` from no hypotheses, in degree `2t`
and size `Z`, then `g ≥ 0` from `‖v‖² = 1`, in degree `2t` and size `Z + t · sphereNorm t g`. -/
theorem Duality.derives_sphere_of_homogenize {t : ℕ} {g : MvPolynomial ι ℝ}
    (heven : ∀ m ∈ g.support, Even m.degree) {Z : ℝ}
    (h : Derives (∅ : System ι) (2 * t) 0 Z (Duality.homogenize t g)) :
    Derives (sphereSystem ι) (2 * t) 0 (Z + t * sphereNorm t g) g :=
  ((h.of_subset System.empty_subset).add (derivesEq_sub_homogenize heven).derives).congr
    (add_sub_cancel _ _)

namespace Derives

/-- **Duality on the sphere**: if a form `f` of degree `2t` has `𝔼 f ≥ 0` for every degree-`2t`
pseudo-expectation on the sphere, then `f ≥ 0` from no hypotheses, in degree `2t` and size
`‖f‖₁`.

Known; by duality, as the cone of sums of squares is closed [Lau09, Corollary 3.50]. [JH16, Theorem
1] gives no duality gap for constraints that include a ball, and [FF21, Lemma 13] shows that a form
with a proof on the sphere in its own degree is a sum of squares. -/
theorem of_forall_nonneg_pseudoExpectation_sphere [Nonempty ι] {t : ℕ} {f : MvPolynomial ι ℝ}
    (hf : f.IsHomogeneous (2 * t))
    (h : ∀ E : PseudoExpectation ι (2 * t), E.Satisfies (sphereSystem ι) → 0 ≤ E f) :
    Derives (∅ : System ι) (2 * t) 0 (coeffNorm1 f) f :=
  of_isSumSq ∅ (isSumSq_of_forall_nonneg_pseudoExpectation_sphere hf h) hf.totalDegree_le le_rfl

/-- **Duality on the sphere for even polynomials**: if every monomial of `g` has even degree, at
most `2t`, and `𝔼 g ≥ 0` for every degree-`2t` pseudo-expectation on the sphere, then `g ≥ 0` from
`‖v‖² = 1`, in degree `2t` and size `(t + 1) ∑_m |g_m| (n + 1)^{t - deg m/2}` (`SoS.sphereNorm`),
at most `(t + 1)(n + 1)^t ‖g‖₁`.

Known; by duality, as the cone of sums of squares is closed [Lau09, Corollary 3.50]. [JH16, Theorem
1] gives no duality gap for constraints that include a ball, and [FF21, Lemma 13] shows that a form
with a proof on the sphere in its own degree is a sum of squares. -/
theorem of_forall_nonneg_pseudoExpectation_sphere_of_even [Nonempty ι] {t : ℕ}
    {g : MvPolynomial ι ℝ} (hg : g.totalDegree ≤ 2 * t) (heven : ∀ m ∈ g.support, Even m.degree)
    (h : ∀ E : PseudoExpectation ι (2 * t), E.Satisfies (sphereSystem ι) → 0 ≤ E g) :
    Derives (sphereSystem ι) (2 * t) 0 ((t + 1) * sphereNorm t g) g := by
  have hI := derivesEq_sub_homogenize (t := t) heven
  have hG := of_forall_nonneg_pseudoExpectation_sphere
    (Duality.isHomogeneous_homogenize hg) fun E hE ↦ by
      have h0 := hI.apply_eq_zero hE le_rfl
      rw [map_sub, sub_eq_zero] at h0
      rw [← h0]
      exact h E hE
  refine (Duality.derives_sphere_of_homogenize heven hG).mono_size ?_
  linarith [Duality.coeffNorm1_homogenize_le (t := t) (g := g)]

end Derives

end SoS

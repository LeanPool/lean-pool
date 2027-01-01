/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/DerivativeSkorokhod/Basic.lean
-/

public import LeanPool.GaussianFourthMoment.GaussianSteinFisher
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval

/-!
# The Malliavin derivative on a finite product of standard Gaussian measures

Let `ι` be finite and let `γ^ι` be the product of standard Gaussian measures on `ι → ℝ`. This file
defines the classical divergence and Ornstein–Uhlenbeck operators and the weak Malliavin derivative
on `L²(γ^ι)`, and proves integrability of functions of polynomial growth, rules for partial
derivatives, integration by parts, and linearity and uniqueness of the weak derivative.

## Main declarations

* `ProbabilityTheory.classicalSkorokhodDiv`, `ProbabilityTheory.classicalOrnsteinUhlenbeck`: the
  divergence and Ornstein–Uhlenbeck operators on functions.
* `ProbabilityTheory.HasMalliavinDerivative`, `ProbabilityTheory.InMalliavinSobolev`,
  `ProbabilityTheory.malliavinDeriv`: the weak derivative, defined by duality with admissible vector
  fields, and its domain.
* `ProbabilityTheory.hermitePiFun`,
  `ProbabilityTheory.coeFn_gaussianHermitePiBasis_eq_hermitePiFun`,
  `ProbabilityTheory.gaussianHermitePiBasis_repr_eq_integral_hermitePiFun`,
  `ProbabilityTheory.isAdmissibleObservable_hermitePiFun`: the normalized Hermite functions in
  several variables and their relation to `TauCeti.gaussianHermitePiBasis`.
* `ProbabilityTheory.memLp_two_pi_gaussianReal_of_hasPolynomialGrowth`,
  `ProbabilityTheory.integrable_pi_gaussianReal_of_hasPolynomialGrowth`: integrability of continuous
  functions of polynomial growth.
* `ProbabilityTheory.coordPartial_mul_of_differentiableAt`,
  `ProbabilityTheory.coordPartial_finsetSum_of_differentiableAt`,
  `ProbabilityTheory.coordPartial_comp_of_differentiableAt`: product, sum and chain rules for
  partial derivatives.
* `ProbabilityTheory.integral_coordPartial_mul_eq_integral_mul_sub_coordPartial`,
  `ProbabilityTheory.sum_integral_coordPartial_mul_eq_integral_mul_classicalSkorokhodDiv`:
  integration by parts.
* `ProbabilityTheory.IsAdmissibleObservable.hasMalliavinDerivative_toLp`,
  `ProbabilityTheory.HasMalliavinDerivative.unique`,
  `ProbabilityTheory.HasMalliavinDerivative.malliavinDeriv_eq`: the weak derivative of an admissible
  function, and uniqueness.
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

section ClassicalAndWeakDefinitions

section FiniteCoord
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Classical Skorokhod divergence $\delta_{\mathrm{cl}}(u) = \sum_i (x_i u_i - \partial_i u_i)$. -/
noncomputable def classicalSkorokhodDiv (u : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, (x i * u x i - coordPartial i (fun y ↦ u y i) x)

/-- Definitional expansion of `classicalSkorokhodDiv u`. -/
lemma classicalSkorokhodDiv_def (u : (ι → ℝ) → ι → ℝ) :
    classicalSkorokhodDiv u = fun x ↦ ∑ i : ι, (x i * u x i - coordPartial i (fun y ↦ u y i) x) :=
  rfl

/-- Pointwise evaluation of `classicalSkorokhodDiv`. -/
@[simp, grind =] lemma classicalSkorokhodDiv_apply (u : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    classicalSkorokhodDiv u x = ∑ i : ι, (x i * u x i - coordPartial i (fun y ↦ u y i) x) := rfl

/-- Classical Ornstein–Uhlenbeck operator
$L_{\mathrm{cl}} F = \sum_i (\partial_i^2 F - x_i \partial_i F)$. -/
noncomputable def classicalOrnsteinUhlenbeck (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, (coordPartial i (coordPartial i F) x - x i * coordPartial i F x)

/-- Definitional expansion of `classicalOrnsteinUhlenbeck F`. -/
lemma classicalOrnsteinUhlenbeck_def (F : (ι → ℝ) → ℝ) : classicalOrnsteinUhlenbeck F =
    fun x ↦ ∑ i : ι, (coordPartial i (coordPartial i F) x - x i * coordPartial i F x) := rfl

/-- Pointwise evaluation of `classicalOrnsteinUhlenbeck`. -/
@[simp, grind =] lemma classicalOrnsteinUhlenbeck_apply (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    classicalOrnsteinUhlenbeck F x =
      ∑ i : ι, (coordPartial i (coordPartial i F) x - x i * coordPartial i F x) := rfl

/-- Weak Malliavin derivative relation on $L^2(\gamma^\iota)$ against admissible vector fields. -/
def HasMalliavinDerivative (F : Lp ℝ 2 γ^[ι]) (G : ι → Lp ℝ 2 γ^[ι]) : Prop :=
  ∀ u : ι → (ι → ℝ) → ℝ, (∀ i, IsAdmissibleObservable (u i)) →
    ∑ i : ι, ∫ x, G i x * u i x ∂γ^[ι] = ∫ x, F x * classicalSkorokhodDiv (fun x i ↦ u i x) x ∂γ^[ι]

/-- Definitional characterization of `HasMalliavinDerivative`. -/
@[simp, grind =] lemma hasMalliavinDerivative_iff (F : Lp ℝ 2 γ^[ι]) (G : ι → Lp ℝ 2 γ^[ι]) :
    HasMalliavinDerivative F G ↔ ∀ u : ι → (ι → ℝ) → ℝ, (∀ i, IsAdmissibleObservable (u i)) →
      ∑ i : ι, ∫ x, G i x * u i x ∂γ^[ι] =
        ∫ x, F x * classicalSkorokhodDiv (fun x i ↦ u i x) x ∂γ^[ι] := Iff.rfl

/-- Membership in the Malliavin–Sobolev space $\mathbb{D}^{1,2}(\gamma^\iota)$. -/
def InMalliavinSobolev (F : Lp ℝ 2 γ^[ι]) : Prop := ∃ G, HasMalliavinDerivative F G

/-- Weak Malliavin derivative operator $D : L^2(\gamma^\iota) \to \iota \to L^2(\gamma^\iota)$,
returning $0$ outside $\mathbb{D}^{1,2}(\gamma^\iota)$. -/
noncomputable def malliavinDeriv (F : Lp ℝ 2 γ^[ι]) : ι → Lp ℝ 2 γ^[ι] := by
  classical exact if h : InMalliavinSobolev F then h.choose else 0

/-- Every $F \in \mathbb{D}^{1,2}(\gamma^\iota)$ has weak Malliavin derivative
`malliavinDeriv F`. -/
theorem InMalliavinSobolev.hasMalliavinDerivative {F : Lp ℝ 2 γ^[ι]} (hF : InMalliavinSobolev F) :
    HasMalliavinDerivative F (malliavinDeriv F) := by
  have heq : malliavinDeriv F = hF.choose := by
    classical change (if h : InMalliavinSobolev F then h.choose else 0) = _; exact dite_eq_left hF
  rw [heq]; exact hF.choose_spec

end FiniteCoord
end ClassicalAndWeakDefinitions

section PolynomialGrowthAndHermiteBasis

section FintypeOnly
variable {ι : Type*} [Fintype ι]

/-- Every a.e.-strongly measurable polynomial-growth observable belongs to $L^2(\gamma^\iota)$. -/
theorem memLp_two_pi_gaussianReal_of_aestronglyMeasurable_of_hasPolynomialGrowth {F : (ι → ℝ) → ℝ}
    (hF_meas : AEStronglyMeasurable F γ^[ι]) (hF_poly : HasPolynomialGrowth F) :
    MemLp F 2 γ^[ι] := by
  rw [memLp_two_iff_integrable_sq hF_meas, ← gaussianRefMeasure_def ι 1]
  exact integrable_gaussianRefMeasure_of_aestronglyMeasurable_of_hasPolynomialGrowth 1
    (by simpa only [gaussianRefMeasure_def, Pi.pow_def] using hF_meas.pow 2) hF_poly.sq

/-- Every continuous polynomial-growth observable belongs to $L^2(\gamma^\iota)$. -/
theorem memLp_two_pi_gaussianReal_of_hasPolynomialGrowth {F : (ι → ℝ) → ℝ}
    (hF_cont : Continuous F) (hF_poly : HasPolynomialGrowth F) : MemLp F 2 γ^[ι] :=
  memLp_two_pi_gaussianReal_of_aestronglyMeasurable_of_hasPolynomialGrowth
    hF_cont.aestronglyMeasurable hF_poly

/-- Every admissible observable belongs to $L^2(\gamma^\iota)$. -/
theorem IsAdmissibleObservable.memLp_two_pi_gaussianReal {F : (ι → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) : MemLp F 2 γ^[ι] :=
  memLp_two_pi_gaussianReal_of_hasPolynomialGrowth hF.contDiff.continuous hF.hasPolynomialGrowth

/-- Coordinatewise products $x_i F(x)$ of admissible observables belong to $L^2(\gamma^\iota)$. -/
theorem IsAdmissibleObservable.memLp_eval_mul_two_pi_gaussianReal (i : ι) {F : (ι → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) : MemLp (fun x ↦ x i * F x) 2 γ^[ι] :=
  memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
    ((continuous_apply i).mul hF.contDiff.continuous) (hF.hasPolynomialGrowth.eval_mul i)

/-- Every continuous polynomial-growth observable is integrable under $\gamma^\iota$. -/
theorem integrable_pi_gaussianReal_of_hasPolynomialGrowth {F : (ι → ℝ) → ℝ}
    (hF_cont : Continuous F) (hF_poly : HasPolynomialGrowth F) : Integrable F γ^[ι] := by
  rw [← gaussianRefMeasure_def ι 1]
  exact integrable_gaussianRefMeasure_of_hasPolynomialGrowth 1 hF_cont hF_poly

/-- Normalized multivariate probabilists' Hermite product
$\Psi_a(x) = \prod_i H_{a_i}(x_i)/\sqrt{a_i!}$. -/
noncomputable def hermitePiFun (a : ι → ℕ) (x : ι → ℝ) : ℝ :=
  ∏ i, aeval (x i) (Polynomial.hermite (a i)) / Real.sqrt ((a i).factorial : ℝ)

/-- Pointwise evaluation of `hermitePiFun`. -/
@[simp, grind =] lemma hermitePiFun_apply (a : ι → ℕ) (x : ι → ℝ) : hermitePiFun a x =
    ∏ i, aeval (x i) (Polynomial.hermite (a i)) / Real.sqrt ((a i).factorial : ℝ) := rfl

/-- Pointwise $\gamma^\iota$-a.e. agreement between `TauCeti.gaussianHermitePiBasis` and
`hermitePiFun`. -/
theorem coeFn_gaussianHermitePiBasis_eq_hermitePiFun (a : ι → ℕ) :
    ⇑(TauCeti.gaussianHermitePiBasis ℝ ι a) =ᵐ[γ^[ι]] hermitePiFun a :=
  (TauCeti.coeFn_gaussianHermitePiBasis ℝ ι a).mono fun _ hx ↦ by
    simpa [hermitePiFun_apply] using hx

/-- Coordinate integral formula for `TauCeti.gaussianHermitePiBasis` against `hermitePiFun`. -/
theorem gaussianHermitePiBasis_repr_eq_integral_hermitePiFun (F : Lp ℝ 2 γ^[ι]) (a : ι → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr F a = ∫ x, hermitePiFun a x * F x ∂γ^[ι] := by
  simpa [hermitePiFun_apply] using TauCeti.gaussianHermitePiBasis_repr_apply (𝕜 := ℝ) F a

end FintypeOnly

/-- Coordinate partial derivatives of admissible observables belong to $L^2(\gamma^\iota)$. -/
theorem IsAdmissibleObservable.memLp_coordPartial_two_pi_gaussianReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : ι) {F : (ι → ℝ) → ℝ} (hF : IsAdmissibleObservable F) :
    MemLp (coordPartial i F) 2 γ^[ι] := memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
    (hF.coordPartial_contDiff_and_poly i).1.continuous (hF.coordPartial_contDiff_and_poly i).2.1

private lemma isAdmissibleObservable_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℝ} (hF : IsAdmissibleObservable F) (hG : IsAdmissibleObservable G) :
    IsAdmissibleObservable (fun x ↦ F x * G x) := by
  rcases (isAdmissibleObservable_iff F).mp hF with ⟨hcF, hpF, hd1F, hd2F⟩
  rcases (isAdmissibleObservable_iff G).mp hG with ⟨hcG, hpG, hd1G, hd2G⟩
  have hdF := hcF.differentiable (by simp); have hdG := hcG.differentiable (by simp)
  have hdfF := (hcF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hdfG := (hcG.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hfd1 : fderiv ℝ (fun y ↦ F y * G y) = fun x ↦ F x • fderiv ℝ G x + G x • fderiv ℝ F x :=
    funext fun x ↦ fderiv_mul (hdF x) (hdG x)
  rw [isAdmissibleObservable_iff]; refine ⟨hcF.mul hcG, hpF.mul hpG, ?_, ?_⟩
  · refine (((hasPolynomialGrowth_norm_iff F).mpr hpF |>.mul hd1G).add
      ((hasPolynomialGrowth_norm_iff G).mpr hpG |>.mul hd1F)).of_le fun x ↦ ?_
    rw [abs_of_nonneg (norm_nonneg _), hfd1]
    exact (norm_add_le _ _).trans (by simp [norm_smul, Real.norm_eq_abs])
  · have hsmul : ∀ {A : E → ℝ} {B : E → E →L[ℝ] ℝ}, Differentiable ℝ A → Differentiable ℝ B →
        ∀ x : E, ‖fderiv ℝ (fun y ↦ A y • B y) x‖ ≤
          ‖A x‖ * ‖fderiv ℝ B x‖ + ‖fderiv ℝ A x‖ * ‖B x‖ := fun {A B} hA hB x ↦ by
      have hfd : fderiv ℝ (fun y ↦ A y • B y) x =
          A x • fderiv ℝ B x + (fderiv ℝ A x).smulRight (B x) :=
        ((hA x).hasFDerivAt.smul (hB x).hasFDerivAt).fderiv
      rw [hfd]; refine (norm_add_le _ _).trans
        (add_le_add (ContinuousLinearMap.opNorm_smul_le (A x) (fderiv ℝ B x))
          (ContinuousLinearMap.opNorm_le_bound _
            (mul_nonneg (norm_nonneg (fderiv ℝ A x)) (norm_nonneg (B x))) fun v ↦ ?_))
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
      have hv := (fderiv ℝ A x).le_opNorm v; rw [Real.norm_eq_abs] at hv
      exact (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans_eq (by ring)
    refine (((((hasPolynomialGrowth_norm_iff F).mpr hpF).mul hd2G).add (hd1F.mul hd1G)).add
      ((((hasPolynomialGrowth_norm_iff G).mpr hpG).mul hd2F).add (hd1G.mul hd1F))).of_le fun x ↦ ?_
    have hfd2 : fderiv ℝ (fun y ↦ F y • fderiv ℝ G y + G y • fderiv ℝ F y) x =
        fderiv ℝ (fun y ↦ F y • fderiv ℝ G y) x + fderiv ℝ (fun y ↦ G y • fderiv ℝ F y) x :=
      fderiv_add ((hdF x).smul (hdfG x)) ((hdG x).smul (hdfF x))
    rw [abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _), hfd1, hfd2]
    exact (norm_add_le _ _).trans (add_le_add (hsmul hdF hdfG x) (hsmul hdG hdfF x))

/-- Finite sums of admissible observables are admissible. -/
theorem isAdmissibleObservable_finsetSum {E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset κ) {F : κ → E → ℝ} (hF : ∀ k ∈ s, IsAdmissibleObservable (F k)) :
    IsAdmissibleObservable (fun x ↦ ∑ k ∈ s, F k x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using isAdmissibleObservable_const (E := E) 0
  | @insert k s hk ih =>
    rw [show (fun x ↦ ∑ l ∈ insert k s, F l x) = fun x ↦ F k x + ∑ l ∈ s, F l x from
      funext fun _ ↦ Finset.sum_insert hk]
    exact (hF k (Finset.mem_insert_self k s)).add (ih fun l hl ↦ hF l (Finset.mem_insert_of_mem hl))

/-- Every normalized multivariate Hermite polynomial `hermitePiFun a` is admissible. -/
theorem isAdmissibleObservable_hermitePiFun {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    IsAdmissibleObservable (hermitePiFun a) := by
  have hpoly : ∀ (i : ι) (p : Polynomial ℝ),
      IsAdmissibleObservable (fun x : ι → ℝ ↦ p.eval (x i)) := fun i p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
    | monomial n c =>
      have hpow : ∀ m : ℕ, IsAdmissibleObservable (fun x : ι → ℝ ↦ (x i) ^ m) := fun m ↦ by
        induction m with
        | zero => simpa using isAdmissibleObservable_const (E := ι → ℝ) 1
        | succ m ih =>
          simpa only [pow_succ'] using isAdmissibleObservable_mul (isAdmissibleObservable_eval i) ih
      simpa only [Polynomial.eval_monomial] using (hpow n).const_mul c
  have hprod : ∀ s : Finset ι, IsAdmissibleObservable (fun x : ι → ℝ ↦
      ∏ i ∈ s, aeval (x i) (Polynomial.hermite (a i)) / Real.sqrt ((a i).factorial : ℝ)) := by
    classical intro s; induction s using Finset.induction_on with
    | empty => simpa using isAdmissibleObservable_const (E := ι → ℝ) 1
    | @insert i s hi ih =>
      rw [show (fun x : ι → ℝ ↦ ∏ j ∈ insert i s,
            aeval (x j) (Polynomial.hermite (a j)) / Real.sqrt ((a j).factorial : ℝ)) =
          fun x ↦ ((Real.sqrt ((a i).factorial : ℝ))⁻¹ *
            ((Polynomial.hermite (a i)).map (algebraMap ℤ ℝ)).eval (x i)) *
            ∏ j ∈ s, aeval (x j) (Polynomial.hermite (a j)) / Real.sqrt ((a j).factorial : ℝ) from
        funext fun x ↦ by
          rw [Finset.prod_insert hi, Polynomial.eval_map_algebraMap, div_eq_inv_mul]]
      exact isAdmissibleObservable_mul ((hpoly i _).const_mul _) ih
  exact hprod Finset.univ

section CoordCalculus
variable {ι : Type*} [DecidableEq ι]

variable [Finite ι] in
/-- Leibniz product rule for `coordPartial` at a point of differentiability. -/
theorem coordPartial_mul_of_differentiableAt (i : ι) {F G : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordPartial i (fun y ↦ F y * G y) x =
      coordPartial i F x * G x + F x * coordPartial i G x := by
  cases nonempty_fintype ι
  have hd : HasDerivAt (fun t : ℝ ↦ F (x + t • Pi.single i 1) * G (x + t • Pi.single i 1))
      (lineDeriv ℝ F x (Pi.single i 1) * G (x + (0 : ℝ) • Pi.single i 1) +
        F (x + (0 : ℝ) • Pi.single i 1) * lineDeriv ℝ G x (Pi.single i 1)) 0 :=
    (hF.lineDifferentiableAt (v := Pi.single i 1)).hasLineDerivAt.mul
      (hG.lineDifferentiableAt (v := Pi.single i 1)).hasLineDerivAt
  simp only [zero_smul, add_zero] at hd
  rw [coordPartial_apply, lineDeriv, hd.deriv, coordPartial_apply, coordPartial_apply]

variable [Finite ι] in
/-- Finite-sum rule for `coordPartial` at a point of differentiability. -/
theorem coordPartial_finsetSum_of_differentiableAt {κ : Type*} (s : Finset κ) (i : ι)
    {F : κ → (ι → ℝ) → ℝ} {x : ι → ℝ} (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    coordPartial i (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, coordPartial i (F k) x := by
  cases nonempty_fintype ι
  classical induction s using Finset.induction_on with
  | empty => simp [coordPartial_const]
  | @insert k s hk ih =>
    have hdk := hF k (Finset.mem_insert_self k s)
    have hds := DifferentiableAt.fun_sum fun l hl ↦ hF l (Finset.mem_insert_of_mem hl)
    have hd : HasDerivAt (fun t : ℝ ↦ F k (x + t • Pi.single i 1) +
          ∑ l ∈ s, F l (x + t • Pi.single i 1))
        (lineDeriv ℝ (F k) x (Pi.single i 1) +
          lineDeriv ℝ (fun y ↦ ∑ l ∈ s, F l y) x (Pi.single i 1)) 0 :=
      (hdk.lineDifferentiableAt (v := Pi.single i 1)).hasLineDerivAt.add
        (hds.lineDifferentiableAt (v := Pi.single i 1)).hasLineDerivAt
    rw [show (fun y ↦ ∑ l ∈ insert k s, F l y) = fun y ↦ F k y + ∑ l ∈ s, F l y from
        funext fun _ ↦ Finset.sum_insert hk, coordPartial_apply, lineDeriv, hd.deriv,
      ← coordPartial_apply, ← coordPartial_apply,
      ih (fun l hl ↦ hF l (Finset.mem_insert_of_mem hl)), Finset.sum_insert hk]

variable [Finite ι] in
/-- Chain rule for `coordPartial` under a scalar post-composition at a point of
differentiability. -/
theorem coordPartial_comp_of_differentiableAt (i : ι) {φ : ℝ → ℝ} {F : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hφ : DifferentiableAt ℝ φ (F x)) (hF : DifferentiableAt ℝ F x) :
    coordPartial i (fun y ↦ φ (F y)) x = deriv φ (F x) * coordPartial i F x := by
  cases nonempty_fintype ι
  have hd : HasDerivAt (fun t : ℝ ↦ φ (F (x + t • Pi.single i 1)))
      (deriv φ (F (x + (0 : ℝ) • Pi.single i 1)) * lineDeriv ℝ F x (Pi.single i 1)) 0 :=
    (by simpa using hφ.hasDerivAt : HasDerivAt φ _ (F (x + (0 : ℝ) • Pi.single i 1))).comp 0
      (hF.lineDifferentiableAt (v := Pi.single i 1)).hasLineDerivAt
  simp only [zero_smul, add_zero] at hd
  rw [coordPartial_apply, lineDeriv, hd.deriv, coordPartial_apply]

variable [Fintype ι] in
/-- Coordinatewise Gaussian Stein integration-by-parts duality between `coordPartial i` and
$u \mapsto x_i u - \partial_i u$ on $L^2(\gamma^\iota)$. -/
theorem integral_coordPartial_mul_eq_integral_mul_sub_coordPartial (i : ι) {F u : (ι → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hu : Differentiable ℝ u) (hF_lp : MemLp F 2 γ^[ι])
    (hu_lp : MemLp u 2 γ^[ι]) (hdF_lp : MemLp (coordPartial i F) 2 γ^[ι])
    (hdu_lp : MemLp (coordPartial i u) 2 γ^[ι]) (hxu_lp : MemLp (fun x ↦ x i * u x) 2 γ^[ι]) :
    ∫ x, coordPartial i F x * u x ∂γ^[ι] = ∫ x, F x * (x i * u x - coordPartial i u x) ∂γ^[ι] := by
  have hint1 : Integrable (fun x ↦ coordPartial i F x * u x) γ^[ι] := hdF_lp.integrable_mul hu_lp
  have hint2 : Integrable (fun x ↦ F x * coordPartial i u x) γ^[ι] := hF_lp.integrable_mul hdu_lp
  have hint_Fxu : Integrable (fun x ↦ F x * (x i * u x)) γ^[ι] := hF_lp.integrable_mul hxu_lp
  have hint_x : Integrable (fun x ↦ x i * (F x * u x)) γ^[ι] :=
    hint_Fxu.congr (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hleib : coordPartial i (fun y ↦ F y * u y) =
      fun x ↦ coordPartial i F x * u x + F x * coordPartial i u x :=
    funext fun x ↦ coordPartial_mul_of_differentiableAt i (hF x) (hu x)
  have hstein := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i 1
    (F := fun x ↦ F x * u x) (fun x ↦ (hF.mul hu).comp (differentiable_update_coord x i))
    (by rw [gaussianRefMeasure_def, hleib]; exact hint1.add hint2)
    (by simpa only [gaussianRefMeasure_def] using hint_x)
  simp only [gaussianRefMeasure_def, NNReal.coe_one, one_mul] at hstein
  have hstein' : ∫ x, x i * (F x * u x) ∂γ^[ι] =
      (∫ x, coordPartial i F x * u x ∂γ^[ι]) + ∫ x, F x * coordPartial i u x ∂γ^[ι] := by
    rw [← integral_add hint1 hint2]; exact hstein.trans (by rw [hleib])
  rw [show (fun x ↦ F x * (x i * u x - coordPartial i u x)) =
      fun x ↦ F x * (x i * u x) - F x * coordPartial i u x from funext fun _ ↦ by ring,
    integral_sub hint_Fxu hint2,
    show ∫ x, F x * (x i * u x) ∂γ^[ι] = ∫ x, x i * (F x * u x) ∂γ^[ι] from
      integral_congr_ae (ae_of_all _ fun _ ↦ by ring)]
  linarith

end CoordCalculus
end PolynomialGrowthAndHermiteBasis

section IntegrationByPartsAndUniqueness

section LpIntegralHelpers
variable {ι : Type*} [Fintype ι]

private lemma integral_toLp_mul {f : (ι → ℝ) → ℝ} (hf : MemLp f 2 γ^[ι]) (g : (ι → ℝ) → ℝ) :
    ∫ x, (hf.toLp f) x * g x ∂γ^[ι] = ∫ x, f x * g x ∂γ^[ι] :=
  integral_congr_ae <| hf.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]
private lemma eq_zero_of_integral_mul_admissible_eq_zero {H : Lp ℝ 2 γ^[ι]}
    (hH : ∀ φ : (ι → ℝ) → ℝ, IsAdmissibleObservable φ → ∫ x, H x * φ x ∂γ^[ι] = 0) : H = 0 := by
  apply (TauCeti.gaussianHermitePiBasis ℝ ι).repr.injective
  rw [map_zero]; ext a; rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun]
  simpa only [mul_comm, FunLike.coe_zero, Pi.zero_apply] using
    hH (hermitePiFun a) (isAdmissibleObservable_hermitePiFun a)
private lemma integral_lp_add_mul (A B : Lp ℝ 2 γ^[ι]) {g : (ι → ℝ) → ℝ} (hg : MemLp g 2 γ^[ι]) :
    ∫ x, (A + B) x * g x ∂γ^[ι] = ∫ x, A x * g x ∂γ^[ι] + ∫ x, B x * g x ∂γ^[ι] := by
  have hiA : Integrable (fun x ↦ A x * g x) γ^[ι] := (Lp.memLp A).integrable_mul hg
  have hiB : Integrable (fun x ↦ B x * g x) γ^[ι] := (Lp.memLp B).integrable_mul hg
  rw [← integral_add hiA hiB]; exact integral_congr_ae ((Lp.coeFn_add A B).mono fun _ hx ↦ by
    dsimp only; rw [hx, Pi.add_apply, add_mul])
private lemma integral_lp_smul_mul (c : ℝ) (A : Lp ℝ 2 γ^[ι]) (g : (ι → ℝ) → ℝ) :
    ∫ x, (c • A) x * g x ∂γ^[ι] = c * ∫ x, A x * g x ∂γ^[ι] := by
  rw [← integral_const_mul]; exact integral_congr_ae ((Lp.coeFn_smul c A).mono fun _ hx ↦ by
    dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc])

end LpIntegralHelpers

section DualityAndLinearity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Aggregates coordinatewise Gaussian duality identities into a single integral against
`classicalSkorokhodDiv`. -/
theorem sum_eq_integral_mul_classicalSkorokhodDiv {F : (ι → ℝ) → ℝ} (hF : MemLp F 2 γ^[ι])
    {u : ι → (ι → ℝ) → ℝ} (hu : ∀ i, IsAdmissibleObservable (u i)) {lhs : ι → ℝ}
    (hcoord : ∀ i, lhs i = ∫ x, F x * (x i * u i x - coordPartial i (u i) x) ∂γ^[ι]) :
    ∑ i : ι, lhs i = ∫ x, F x * classicalSkorokhodDiv (fun x i ↦ u i x) x ∂γ^[ι] := by
  have hint : ∀ i : ι, Integrable (fun x ↦ F x * (x i * u i x - coordPartial i (u i) x)) γ^[ι] :=
    fun i ↦ hF.integrable_mul (((hu i).memLp_eval_mul_two_pi_gaussianReal i).sub
      ((hu i).memLp_coordPartial_two_pi_gaussianReal i))
  rw [Finset.sum_congr rfl fun i _ ↦ hcoord i, ← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [classicalSkorokhodDiv_apply, Finset.mul_sum])

/-- Classical Gaussian integration-by-parts duality between $\partial_i$ and
$\delta_{\mathrm{cl}}$. -/
theorem sum_integral_coordPartial_mul_eq_integral_mul_classicalSkorokhodDiv
    {F : (ι → ℝ) → ℝ} {u : ι → (ι → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) (hu : ∀ i, IsAdmissibleObservable (u i)) :
    ∑ i : ι, ∫ x, coordPartial i F x * u i x ∂γ^[ι] =
      ∫ x, F x * classicalSkorokhodDiv (fun x i ↦ u i x) x ∂γ^[ι] :=
  sum_eq_integral_mul_classicalSkorokhodDiv hF.memLp_two_pi_gaussianReal hu fun i ↦
    integral_coordPartial_mul_eq_integral_mul_sub_coordPartial i
      (hF.contDiff.differentiable (by simp)) ((hu i).contDiff.differentiable (by simp))
      hF.memLp_two_pi_gaussianReal (hu i).memLp_two_pi_gaussianReal
      (hF.memLp_coordPartial_two_pi_gaussianReal i)
      ((hu i).memLp_coordPartial_two_pi_gaussianReal i)
      ((hu i).memLp_eval_mul_two_pi_gaussianReal i)

/-- Polynomial growth of `classicalSkorokhodDiv` on coordinatewise admissible vector fields. -/
theorem classicalSkorokhodDiv_hasPolynomialGrowth {u : ι → (ι → ℝ) → ℝ}
    (hu : ∀ i, IsAdmissibleObservable (u i)) :
    HasPolynomialGrowth (classicalSkorokhodDiv (fun x i ↦ u i x)) :=
  HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦
    ((hu i).hasPolynomialGrowth.eval_mul i).sub ((hu i).coordPartial_contDiff_and_poly i).2.1

/-- Continuity of `classicalSkorokhodDiv` on coordinatewise admissible vector fields. -/
theorem continuous_classicalSkorokhodDiv {u : ι → (ι → ℝ) → ℝ}
    (hu : ∀ i, IsAdmissibleObservable (u i)) :
    Continuous (classicalSkorokhodDiv (fun x i ↦ u i x)) := by
  rw [classicalSkorokhodDiv_def]; exact continuous_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).mul (hu i).contDiff.continuous).sub
      ((hu i).coordPartial_contDiff_and_poly i).1.continuous

/-- Every admissible observable $F \in \mathcal{P}^\infty(\iota \to \mathbb{R})$ has weak Malliavin
derivative $i \mapsto [\partial_i F]_{L^2}$ in $L^2(\gamma^\iota)$. -/
theorem IsAdmissibleObservable.hasMalliavinDerivative_toLp {F : (ι → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) :
    HasMalliavinDerivative (hF.memLp_two_pi_gaussianReal.toLp F)
      (fun i ↦ (hF.memLp_coordPartial_two_pi_gaussianReal i).toLp (coordPartial i F)) := by
  intro u hu; rw [Finset.sum_congr rfl fun i _ ↦
      integral_toLp_mul (hF.memLp_coordPartial_two_pi_gaussianReal i) (u i),
    integral_toLp_mul hF.memLp_two_pi_gaussianReal]
  exact sum_integral_coordPartial_mul_eq_integral_mul_classicalSkorokhodDiv hF hu

/-- Zero has weak Malliavin derivative $0$. -/
theorem HasMalliavinDerivative.zero : HasMalliavinDerivative (0 : Lp ℝ 2 γ^[ι]) 0 := by
  intro u _; have h0 := Lp.coeFn_zero ℝ 2 γ^[ι]; simp only [Pi.zero_apply]
  rw [Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
        (h0.mono fun _ hx ↦ by dsimp only; rw [hx, Pi.zero_apply, zero_mul]), integral_zero],
    integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      (h0.mono fun _ hx ↦ by dsimp only; rw [hx, Pi.zero_apply, zero_mul]), integral_zero]

/-- Linearity of `HasMalliavinDerivative` under addition. -/
theorem HasMalliavinDerivative.add {F₁ F₂ : Lp ℝ 2 γ^[ι]} {G₁ G₂ : ι → Lp ℝ 2 γ^[ι]}
    (h₁ : HasMalliavinDerivative F₁ G₁) (h₂ : HasMalliavinDerivative F₂ G₂) :
    HasMalliavinDerivative (F₁ + F₂) (G₁ + G₂) := by
  intro u hu
  have hdiv := memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
    (continuous_classicalSkorokhodDiv hu) (classicalSkorokhodDiv_hasPolynomialGrowth hu)
  rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.add_apply, integral_lp_add_mul (G₁ i) (G₂ i) (hu i).memLp_two_pi_gaussianReal],
    Finset.sum_add_distrib, h₁ u hu, h₂ u hu, ← integral_lp_add_mul F₁ F₂ hdiv]

/-- Linearity of `HasMalliavinDerivative` under real scalar multiplication. -/
theorem HasMalliavinDerivative.smul (c : ℝ) {F : Lp ℝ 2 γ^[ι]} {G : ι → Lp ℝ 2 γ^[ι]}
    (hFG : HasMalliavinDerivative F G) : HasMalliavinDerivative (c • F) (c • G) := by
  intro u hu
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, integral_lp_smul_mul c (G i) (u i)],
    ← Finset.mul_sum, hFG u hu, integral_lp_smul_mul c F]

/-- Linearity of `HasMalliavinDerivative` under negation. -/
theorem HasMalliavinDerivative.neg {F : Lp ℝ 2 γ^[ι]} {G : ι → Lp ℝ 2 γ^[ι]}
    (hFG : HasMalliavinDerivative F G) : HasMalliavinDerivative (-F) (-G) := by
  simpa using hFG.smul (-1 : ℝ)

/-- Linearity of `HasMalliavinDerivative` under subtraction. -/
theorem HasMalliavinDerivative.sub {F₁ F₂ : Lp ℝ 2 γ^[ι]} {G₁ G₂ : ι → Lp ℝ 2 γ^[ι]}
    (h₁ : HasMalliavinDerivative F₁ G₁) (h₂ : HasMalliavinDerivative F₂ G₂) :
    HasMalliavinDerivative (F₁ - F₂) (G₁ - G₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Uniqueness of weak Malliavin derivatives in $L^2(\gamma^\iota)$. -/
theorem HasMalliavinDerivative.unique {F : Lp ℝ 2 γ^[ι]} {G₁ G₂ : ι → Lp ℝ 2 γ^[ι]}
    (h₁ : HasMalliavinDerivative F G₁) (h₂ : HasMalliavinDerivative F G₂) : G₁ = G₂ := by
  have hsub := h₁.sub h₂; rw [sub_self] at hsub
  funext i₀; rw [← sub_eq_zero]
  refine eq_zero_of_integral_mul_admissible_eq_zero fun φ hφ ↦ ?_
  let u : ι → (ι → ℝ) → ℝ := fun j x ↦ if j = i₀ then φ x else 0
  have hu : ∀ j, IsAdmissibleObservable (u j) := fun j ↦ by
    by_cases hj : j = i₀
    · simpa [u, hj] using hφ
    · simpa [u, hj] using isAdmissibleObservable_const (E := ι → ℝ) 0
  have h0 := (hsub u hu).trans (HasMalliavinDerivative.zero u hu).symm
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [u, hj])
    (fun hi₀ ↦ False.elim (hi₀ (Finset.mem_univ i₀))), Finset.sum_eq_zero (fun _ _ ↦ by
      rw [Pi.zero_apply, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
        ((Lp.coeFn_zero ℝ 2 γ^[ι]).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.zero_apply, zero_mul]),
        integral_zero])] at h0
  simpa only [u, ↓reduceIte, Pi.sub_apply] using h0

/-- If `HasMalliavinDerivative F G` holds, then `malliavinDeriv F = G`. -/
theorem HasMalliavinDerivative.malliavinDeriv_eq {F : Lp ℝ 2 γ^[ι]} {G : ι → Lp ℝ 2 γ^[ι]}
    (hFG : HasMalliavinDerivative F G) : malliavinDeriv F = G :=
  (InMalliavinSobolev.hasMalliavinDerivative ⟨G, hFG⟩).unique hFG

end DualityAndLinearity
end IntegrationByPartsAndUniqueness

end ProbabilityTheory

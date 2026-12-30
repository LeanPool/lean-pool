/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/IsonormalChaos/FourthMomentPi.lean
-/

public import LeanPool.GaussianFourthMoment.ClarkOconeSteinBasic
public import LeanPool.GaussianFourthMoment.SteinWeight

import LeanPool.GaussianFourthMoment.HermiteProduct
import LeanPool.GaussianFourthMoment.HermiteSobolev
import LeanPool.GaussianFourthMoment.NourdinPeccati
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# The fourth-moment bound for the Stein weight in finite dimension

For `F` in the Wiener chaos of order `q ≥ 1` of a finite product of standard Gaussian measures, this
file bounds the variance of the Stein weight of `F` by `(q - 1) / (3 * q)` times
`E[F⁴] - 3 * E[F²]²`. The proof compares the Hermite coefficients of `F²` and of the weight. The
bound is then transferred to finite sums of Hermite polynomials of an isonormal Gaussian process.

## Main declarations

* `GaussianFourthMoment.aeval_hermite_neg`, `GaussianFourthMoment.hermitePiFun_neg`: parity of
  Hermite polynomials and functions.
* `GaussianFourthMoment.classicalOrnsteinUhlenbeck_sq_eq`: the formula
  `L(f²) = 2 * f * L f + 2 * ∑ i, (∂_i f)²`.
* `GaussianFourthMoment.wienerChaosSubmodule_fourthMoment_steinWeight_variance_le`: the bound on
  `wienerChaosSubmodule ι q`.
* `GaussianFourthMoment.span_isonormalWienerChaos_fourthMoment_steinWeight_variance_le`: the bound
  on the linear span of the `H_q (W h)` with `‖h‖ = 1`.

## References

* I. Nourdin and G. Peccati (2012), *Normal Approximations with Malliavin Calculus*,
  Cambridge University Press, Lemma 5.2.4 and Theorem 5.2.6.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace GaussianFourthMoment

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

/-! ### 1. Hermite Parity and Classical Carré-du-Champ Identity -/

section ParityAndCarreDuChamp

/-- Parity of the probabilists' Hermite polynomials: `H_n(-x) = (-1)^n H_n(x)`. -/
theorem aeval_hermite_neg (n : ℕ) (x : ℝ) :
    aeval (-x) (hermite n) = (-1 : ℝ) ^ n * aeval x (hermite n) :=
  Polynomial.hermite_aeval_neg n x

/-- Parity of the normalized multivariate Hermite functions:
`Ψ_a(-x) = (-1)^{|a|} Ψ_a(x)`. -/
theorem hermitePiFun_neg {ι : Type*} [Fintype ι] (a : ι → ℕ) (x : ι → ℝ) :
    hermitePiFun a (-x) = (-1 : ℝ) ^ (multiIndexDeg a) * hermitePiFun a x := by
  rw [hermitePiFun_apply, hermitePiFun_apply, multiIndexDeg_apply, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, aeval_hermite_neg, mul_div_assoc]

private lemma coordPartial_sq_eq {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι) {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) :
    coordPartial i (fun y ↦ f y ^ 2) = fun y ↦ 2 * f y * coordPartial i f y := funext fun y ↦ by
  let : Fintype ι := Fintype.ofFinite ι
  have hsq : (fun z ↦ f z ^ 2) = fun z ↦ f z * f z := funext fun z ↦ sq (f z)
  rw [hsq, coordPartial_mul_of_differentiableAt i (hf y) (hf y)]; ring

private lemma coordPartial_coordPartial_sq_eq {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι)
    {f : (ι → ℝ) → ℝ} (hf : Differentiable ℝ f) (hcp : Differentiable ℝ (coordPartial i f))
    (x : ι → ℝ) :
    coordPartial i (coordPartial i (fun y ↦ f y ^ 2)) x =
      2 * (coordPartial i f x) ^ 2 + 2 * f x * coordPartial i (coordPartial i f) x := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [coordPartial_sq_eq i hf]
  have hmul := coordPartial_mul_of_differentiableAt i (F := fun y ↦ (2 : ℝ) * f y)
    (G := coordPartial i f) ((hf x).const_mul (2 : ℝ)) (hcp x)
  have hconst := coordPartial_mul_of_differentiableAt i (F := fun _ ↦ (2 : ℝ)) (G := f)
    (differentiableAt_const (2 : ℝ)) (hf x)
  rw [coordPartial_const, zero_mul, zero_add] at hconst
  rw [hmul, hconst]; ring

/-- Classical Ornstein–Uhlenbeck carré-du-champ identity on `C²(ι → ℝ)`:
`L(f²) = 2 f L(f) + 2 ∑ i, (∂_i f)²`. -/
theorem classicalOrnsteinUhlenbeck_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : ι → ℝ) :
    classicalOrnsteinUhlenbeck (fun y ↦ f y ^ 2) x =
      2 * f x * classicalOrnsteinUhlenbeck f x + 2 * ∑ i : ι, (coordPartial i f x) ^ 2 := by
  have hdf : Differentiable ℝ f := hf.differentiable (by decide)
  have hdf' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  have hdiff_cp : ∀ i : ι, Differentiable ℝ (coordPartial i f) := fun i ↦ by
    have hcp : coordPartial i f = fun y ↦ fderiv ℝ f y (Pi.single i 1) :=
      funext fun y ↦ (hdf y).lineDeriv_eq_fderiv
    rw [hcp]; exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).differentiable.comp hdf'
  rw [classicalOrnsteinUhlenbeck_apply, classicalOrnsteinUhlenbeck_apply, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordPartial_coordPartial_sq_eq i hdf (hdiff_cp i) x, coordPartial_sq_eq i hdf]; ring

end ParityAndCarreDuChamp

/-! ### 2. Fourth-Moment Stein-Weight Variance Inequality on `wienerChaosSubmodule` -/

section FiniteDimFourthMoment

private lemma memLp_four_pi_gaussianReal_of_hasPolynomialGrowth {ι : Type*} [Fintype ι]
    {g : (ι → ℝ) → ℝ} (hg_cont : Continuous g) (hg_poly : HasPolynomialGrowth g) :
    MemLp g 4 γ^[ι] := by
  have hint4 : Integrable (fun x : ι → ℝ ↦ (g x ^ 2) ^ 2) γ^[ι] :=
    integrable_pi_gaussianReal_of_hasPolynomialGrowth ((hg_cont.pow 2).pow 2) hg_poly.sq.sq
  have hfin := hint4.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hg_cont.aestronglyMeasurable]
  convert hfin using 1
  refine lintegral_congr fun x ↦ ?_
  rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, ENNReal.rpow_natCast, eNorm_pow, eNorm_pow,
    ← pow_mul]

private lemma integral_mul_classicalOrnsteinUhlenbeck_eq_neg_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g h : (ι → ℝ) → ℝ}
    (hg_diff : Differentiable ℝ g) (hg_lp : MemLp g 2 γ^[ι])
    (hdg_lp : ∀ i, MemLp (coordPartial i g) 2 γ^[ι])
    (hh_diff : ∀ i, Differentiable ℝ (coordPartial i h))
    (hdh_lp : ∀ i, MemLp (coordPartial i h) 2 γ^[ι])
    (hd2h_lp : ∀ i, MemLp (coordPartial i (coordPartial i h)) 2 γ^[ι])
    (hxdh_lp : ∀ i, MemLp (fun x ↦ x i * coordPartial i h x) 2 γ^[ι]) :
    ∫ x, g x * classicalOrnsteinUhlenbeck h x ∂γ^[ι] =
      - ∑ i : ι, ∫ x, coordPartial i g x * coordPartial i h x ∂γ^[ι] := by
  have hint : ∀ i : ι, Integrable (fun x ↦
      g x * (coordPartial i (coordPartial i h) x - x i * coordPartial i h x)) γ^[ι] := fun i ↦
    hg_lp.integrable_mul ((hd2h_lp i).sub (hxdh_lp i))
  have hfn : (fun x ↦ g x * classicalOrnsteinUhlenbeck h x) = fun x ↦
      ∑ i : ι, g x * (coordPartial i (coordPartial i h) x - x i * coordPartial i h x) := by
    ext x; rw [classicalOrnsteinUhlenbeck_apply, Finset.mul_sum]
  rw [hfn, integral_finsetSum Finset.univ fun i _ ↦ hint i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp := integral_coordPartial_mul_eq_integral_mul_sub_coordPartial i hg_diff (hh_diff i)
    hg_lp (hdh_lp i) (hdg_lp i) (hd2h_lp i) (hxdh_lp i)
  rw [hibp, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma integral_hermitePiFun_mul_classicalOrnsteinUhlenbeck
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) {g : (ι → ℝ) → ℝ}
    (hg_diff : Differentiable ℝ g) (hg_lp : MemLp g 2 γ^[ι])
    (hdg_diff : ∀ i, Differentiable ℝ (coordPartial i g))
    (hdg_lp : ∀ i, MemLp (coordPartial i g) 2 γ^[ι])
    (hd2g_lp : ∀ i, MemLp (coordPartial i (coordPartial i g)) 2 γ^[ι])
    (hxdg_lp : ∀ i, MemLp (fun x ↦ x i * coordPartial i g x) 2 γ^[ι]) :
    ∫ x, hermitePiFun a x * classicalOrnsteinUhlenbeck g x ∂γ^[ι] =
      -(multiIndexDeg a : ℝ) * ∫ x, hermitePiFun a x * g x ∂γ^[ι] := by
  have ha_adm := isAdmissibleObservable_hermitePiFun a
  have hibp1 := integral_mul_classicalOrnsteinUhlenbeck_eq_neg_sum
    (ha_adm.contDiff.differentiable (by simp)) ha_adm.memLp_two_pi_gaussianReal
    (fun i ↦ ha_adm.memLp_coordPartial_two_pi_gaussianReal i)
    hdg_diff hdg_lp hd2g_lp hxdg_lp
  have hibp2 := integral_mul_classicalOrnsteinUhlenbeck_eq_neg_sum
    hg_diff hg_lp hdg_lp
    (fun i ↦ (ha_adm.coordPartial_contDiff_and_poly i).1.differentiable (by simp))
    (fun i ↦ ha_adm.memLp_coordPartial_two_pi_gaussianReal i)
    (fun i ↦ memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      (ha_adm.coordPartial_contDiff_and_poly i).2.2.1.continuous
      (ha_adm.coordPartial_contDiff_and_poly i).2.2.2)
    (fun i ↦ memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      ((continuous_apply i).mul (ha_adm.coordPartial_contDiff_and_poly i).1.continuous)
      ((ha_adm.coordPartial_contDiff_and_poly i).2.1.eval_mul i))
  have hcomm : (∑ i : ι, ∫ x, coordPartial i (hermitePiFun a) x * coordPartial i g x ∂γ^[ι]) =
      ∑ i : ι, ∫ x, coordPartial i g x * coordPartial i (hermitePiFun a) x ∂γ^[ι] :=
    Finset.sum_congr rfl fun i _ ↦
      integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hibp1, hcomm, ← hibp2]
  have hLa : (fun x ↦ g x * classicalOrnsteinUhlenbeck (hermitePiFun a) x) =
      fun x ↦ -(multiIndexDeg a : ℝ) * (hermitePiFun a x * g x) := by
    ext x; rw [classicalOrnsteinUhlenbeck_hermitePiFun, multiIndexDeg_apply, Nat.cast_sum]; ring
  rw [hLa, integral_const_mul]

private lemma measurePreserving_neg_pi_gaussianReal (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun x : ι → ℝ ↦ -x) γ^[ι] γ^[ι] := by
  refine ⟨measurable_neg, ?_⟩
  have hmap : Measure.map (fun x : ι → ℝ ↦ fun i ↦ -(x i)) γ^[ι] =
      Measure.pi (fun _ : ι ↦ (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun t : ℝ ↦ -t)) :=
    Measure.pi_map_pi fun _ ↦ measurable_neg.aemeasurable
  rw [show (fun x : ι → ℝ ↦ -x) = fun x i ↦ -(x i) from rfl, hmap]
  congr 1; funext i
  exact ProbabilityTheory.IsGaussian.map_neg_eq_self (gaussianReal 0 1) integral_id_gaussianReal

private lemma coeFn_sum_smul_hermitePiBasis {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    (⇑(∑ a ∈ s, c a • TauCeti.gaussianHermitePiBasis ℝ ι a) : (ι → ℝ) → ℝ) =ᵐ[γ^[ι]]
      fun x ↦ ∑ a ∈ s, c a * hermitePiFun a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 γ^[ι]] with x hx
    simp only [Finset.sum_empty, hx, Pi.zero_apply]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    filter_upwards [Lp.coeFn_add (c k • TauCeti.gaussianHermitePiBasis ℝ ι k)
      (∑ a ∈ s, c a • TauCeti.gaussianHermitePiBasis ℝ ι a),
      Lp.coeFn_smul (c k) (TauCeti.gaussianHermitePiBasis ℝ ι k),
      coeFn_gaussianHermitePiBasis_eq_hermitePiFun k, ih] with x hadd hsmul hk_eq hs_eq
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hk_eq, hs_eq,
      Finset.sum_insert hk]

private lemma classicalOrnsteinUhlenbeck_finsetSum_hermite {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) (x : ι → ℝ) :
    classicalOrnsteinUhlenbeck (fun y ↦ ∑ a ∈ s, c a * hermitePiFun a y) x =
      ∑ a ∈ s, c a * (-(multiIndexDeg a : ℝ) * hermitePiFun a x) := by
  have hcp_smul : ∀ (r : ℝ) (i : ι) {g : (ι → ℝ) → ℝ} (y : ι → ℝ), DifferentiableAt ℝ g y →
      coordPartial i (fun z ↦ r * g z) y = r * coordPartial i g y := fun r i g y hg ↦ by
    rw [coordPartial_mul_of_differentiableAt i (differentiableAt_const r) hg,
      coordPartial_const, zero_mul, zero_add]
  have hcp1 : ∀ i : ι, coordPartial i (fun y ↦ ∑ a ∈ s, c a * hermitePiFun a y) =
      fun y ↦ ∑ a ∈ s, c a * coordPartial i (hermitePiFun a) y := fun i ↦ funext fun y ↦ by
    rw [coordPartial_finsetSum_of_differentiableAt s i fun a _ ↦
      ((isAdmissibleObservable_hermitePiFun a).contDiff.differentiable (by simp) y).const_mul _]
    exact Finset.sum_congr rfl fun a _ ↦ hcp_smul (c a) i y
      ((isAdmissibleObservable_hermitePiFun a).contDiff.differentiable (by simp) y)
  have hcp2 : ∀ i : ι, coordPartial i (coordPartial i (fun y ↦ ∑ a ∈ s, c a * hermitePiFun a y)) x =
      ∑ a ∈ s, c a * coordPartial i (coordPartial i (hermitePiFun a)) x := fun i ↦ by
    rw [hcp1 i, coordPartial_finsetSum_of_differentiableAt s i fun a _ ↦
      (((isAdmissibleObservable_hermitePiFun a).coordPartial_contDiff_and_poly i).1.differentiable
        (by simp) x).const_mul _]
    exact Finset.sum_congr rfl fun a _ ↦ hcp_smul (c a) i x
      (((isAdmissibleObservable_hermitePiFun a).coordPartial_contDiff_and_poly i).1.differentiable
        (by simp) x)
  rw [classicalOrnsteinUhlenbeck_apply]
  have hterm : ∀ i : ι,
      coordPartial i (coordPartial i (fun y ↦ ∑ a ∈ s, c a * hermitePiFun a y)) x -
        x i * coordPartial i (fun y ↦ ∑ a ∈ s, c a * hermitePiFun a y) x =
      ∑ a ∈ s, c a * (coordPartial i (coordPartial i (hermitePiFun a)) x -
        x i * coordPartial i (hermitePiFun a) x) := fun i ↦ by
    rw [hcp2 i, hcp1 i, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum, ← classicalOrnsteinUhlenbeck_apply,
    classicalOrnsteinUhlenbeck_hermitePiFun, multiIndexDeg_apply, Nat.cast_sum]

private lemma hermitePiFun_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    hermitePiFun (0 : ι → ℕ) x = 1 := by simp [hermitePiFun_apply]

private lemma gaussianHermitePiBasis_repr_const {ι : Type*} [Fintype ι] (μ : ℝ) (a : ι → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr (Lp.const 2 γ^[ι] μ) a =
      if a = 0 then μ else 0 := by
  classical
  rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun]
  have h1 : ∫ x, hermitePiFun a x * (Lp.const 2 γ^[ι] μ) x ∂γ^[ι] =
      μ * ∫ x, hermitePiFun a x * hermitePiFun (0 : ι → ℕ) x ∂γ^[ι] := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 γ^[ι] μ] with x hx
    rw [hx, Function.const_apply, hermitePiFun_zero, mul_one, mul_comm]
  have hinner : ∫ x, hermitePiFun a x * hermitePiFun (0 : ι → ℕ) x ∂γ^[ι] =
      inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) (TauCeti.gaussianHermitePiBasis ℝ ι 0) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gaussianHermitePiBasis_eq_hermitePiFun a,
      coeFn_gaussianHermitePiBasis_eq_hermitePiFun (0 : ι → ℕ)] with x ha h0
    rw [ha, h0, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1, hinner, orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ ι).orthonormal a 0]
  split_ifs <;> ring

private lemma repr_sq_eq_zero_of_deg_gt {ι : Type*} [Fintype ι]
    {q : ℕ} {c : (ι → ℕ) → ℝ} {a : ι → ℕ} (ha : 2 * q < multiIndexDeg a) :
    ∫ x, hermitePiFun a x *
        (∑ m ∈ multiIndexFiber ι q, c m * hermitePiFun m x) ^ 2 ∂γ^[ι] = 0 := by
  set S := multiIndexFiber ι q
  have hexp : ∀ x : ι → ℝ, hermitePiFun a x * (∑ m ∈ S, c m * hermitePiFun m x) ^ 2 =
      ∑ m ∈ S, ∑ n ∈ S, c m * c n *
        (hermitePiFun m x * hermitePiFun n x * hermitePiFun a x) := fun x ↦ by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hint_mn : ∀ m n : ι → ℕ, Integrable (fun x ↦
      c m * c n * (hermitePiFun m x * hermitePiFun n x * hermitePiFun a x)) γ^[ι] := fun m n ↦ by
    have hm := isAdmissibleObservable_hermitePiFun m
    have hn := isAdmissibleObservable_hermitePiFun n
    have ha_adm := isAdmissibleObservable_hermitePiFun a
    exact (integrable_pi_gaussianReal_of_hasPolynomialGrowth
      ((hm.contDiff.continuous.mul hn.contDiff.continuous).mul ha_adm.contDiff.continuous)
      ((hm.hasPolynomialGrowth.mul hn.hasPolynomialGrowth).mul
        ha_adm.hasPolynomialGrowth)).const_mul _
  simp_rw [hexp]
  rw [integral_finsetSum S fun m _ ↦ integrable_finsetSum S fun n _ ↦ hint_mn m n]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [integral_finsetSum S fun n _ ↦ hint_mn m n]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [integral_const_mul, integral_hermitePiFun_mul_mul]
  have hsum_mn : ∑ i : ι, (m i + n i) = 2 * q := by
    rw [Finset.sum_add_distrib, mem_multiIndexFiber_iff.mp hm, mem_multiIndexFiber_iff.mp hn]; omega
  have hex : ∃ i : ι, m i + n i < a i := by
    by_contra hall; push Not at hall
    have hle : ∑ i : ι, a i ≤ ∑ i : ι, (m i + n i) := Finset.sum_le_sum fun i _ ↦ hall i
    rw [← multiIndexDeg_apply, hsum_mn] at hle; omega
  rcases hex with ⟨i, hi⟩
  have h0 : hermiteTripleCoeff (m i) (n i) (a i) = 0 := by
    by_contra hne; have hrel := eq_sub_add_of_hermiteTripleCoeff_ne_zero hne; omega
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]

private lemma repr_sq_eq_zero_of_odd_deg {ι : Type*} [Fintype ι]
    {q : ℕ} {c : (ι → ℕ) → ℝ} {a : ι → ℕ} (ha : Odd (multiIndexDeg a)) :
    ∫ x, hermitePiFun a x *
        (∑ m ∈ multiIndexFiber ι q, c m * hermitePiFun m x) ^ 2 ∂γ^[ι] = 0 := by
  set S := multiIndexFiber ι q
  let g : (ι → ℝ) → ℝ := fun x ↦ hermitePiFun a x * (∑ m ∈ S, c m * hermitePiFun m x) ^ 2
  have hg_cont : Continuous g :=
    (isAdmissibleObservable_hermitePiFun a).contDiff.continuous.mul <|
      (continuous_finsetSum S fun m _ ↦
        continuous_const.mul (isAdmissibleObservable_hermitePiFun m).contDiff.continuous).pow 2
  have hg_neg : ∀ x : ι → ℝ, g (-x) = -g x := fun x ↦ by
    dsimp only [g]
    have hf_neg : (∑ m ∈ S, c m * hermitePiFun m (-x)) =
        (-1 : ℝ) ^ q * ∑ m ∈ S, c m * hermitePiFun m x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hermitePiFun_neg, multiIndexDeg_apply, mem_multiIndexFiber_iff.mp hm]; ring
    rw [hermitePiFun_neg, ha.neg_one_pow, hf_neg, mul_pow, ← pow_mul,
      show q * 2 = 2 * q from mul_comm q 2, pow_mul, neg_one_sq, one_pow, one_mul]; ring
  have hmp := measurePreserving_neg_pi_gaussianReal ι
  have hcomp : ∫ x, g (-x) ∂γ^[ι] = ∫ x, g x ∂γ^[ι] := by
    have hmap := integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hg_cont.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap; exact hmap.symm
  have hneg_int : ∫ x, g (-x) ∂γ^[ι] = -(∫ x, g x ∂γ^[ι]) := by
    simp_rw [hg_neg]; exact integral_neg g
  linarith

/-- For an admissible observable `f`, `L(f²)` is square-integrable and its integral against the
Hermite function `Ψ_a` is `-|a|` times that of `f²`. -/
private lemma memLp_and_integral_hermitePiFun_mul_classicalOrnsteinUhlenbeck_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} (hf_adm : IsAdmissibleObservable f) :
    MemLp (classicalOrnsteinUhlenbeck (fun y ↦ f y ^ 2)) 2 γ^[ι] ∧
      ∀ a : ι → ℕ, ∫ x, hermitePiFun a x * classicalOrnsteinUhlenbeck (fun y ↦ f y ^ 2) x ∂γ^[ι] =
        -(multiIndexDeg a : ℝ) * ∫ x, hermitePiFun a x * f x ^ 2 ∂γ^[ι] := by
  have hf_cont : Continuous f := hf_adm.contDiff.continuous
  have hf_diff : Differentiable ℝ f := hf_adm.contDiff.differentiable (by simp)
  have hf_poly : HasPolynomialGrowth f := hf_adm.hasPolynomialGrowth
  have hf2_lp2 : MemLp (fun x ↦ f x ^ 2) 2 γ^[ι] :=
    memLp_two_pi_gaussianReal_of_hasPolynomialGrowth (hf_cont.pow 2) hf_poly.sq
  have hf2_diff : Differentiable ℝ (fun y ↦ f y ^ 2) := hf_diff.pow 2
  have hcp_f2_diff : ∀ i : ι, Differentiable ℝ (coordPartial i (fun y ↦ f y ^ 2)) := fun i ↦ by
    rw [coordPartial_sq_eq i hf_diff]
    exact (hf_diff.const_mul 2).mul
      ((hf_adm.coordPartial_contDiff_and_poly i).1.differentiable (by simp))
  have hcp_f2_lp : ∀ i : ι, MemLp (coordPartial i (fun y ↦ f y ^ 2)) 2 γ^[ι] := fun i ↦ by
    rw [coordPartial_sq_eq i hf_diff]
    exact memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      ((continuous_const.mul hf_cont).mul (hf_adm.coordPartial_contDiff_and_poly i).1.continuous)
      ((hf_poly.const_mul 2).mul (hf_adm.coordPartial_contDiff_and_poly i).2.1)
  have hcp2_f2_lp : ∀ i : ι,
      MemLp (coordPartial i (coordPartial i (fun y ↦ f y ^ 2))) 2 γ^[ι] := fun i ↦ by
    obtain ⟨hc1, hp1, hc2, hp2⟩ := hf_adm.coordPartial_contDiff_and_poly i
    rw [funext (coordPartial_coordPartial_sq_eq i hf_diff (hc1.differentiable (by simp)))]
    exact memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      ((continuous_const.mul (hc1.continuous.pow 2)).add
        ((continuous_const.mul hf_cont).mul hc2.continuous))
      ((hp1.sq.const_mul 2).add ((hf_poly.const_mul 2).mul hp2))
  have hxcp_f2_lp : ∀ i : ι, MemLp (fun x ↦ x i * coordPartial i (fun y ↦ f y ^ 2) x) 2 γ^[ι] :=
    fun i ↦ by
      rw [coordPartial_sq_eq i hf_diff]
      exact memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
        ((continuous_apply i).mul ((continuous_const.mul hf_cont).mul
          (hf_adm.coordPartial_contDiff_and_poly i).1.continuous))
        (((hf_poly.const_mul 2).mul (hf_adm.coordPartial_contDiff_and_poly i).2.1).eval_mul i)
  have hLf2_lp : MemLp (classicalOrnsteinUhlenbeck (fun y ↦ f y ^ 2)) 2 γ^[ι] := by
    rw [classicalOrnsteinUhlenbeck_def]
    exact memLp_finsetSum Finset.univ fun i _ ↦ (hcp2_f2_lp i).sub (hxcp_f2_lp i)
  exact ⟨hLf2_lp, fun a ↦ integral_hermitePiFun_mul_classicalOrnsteinUhlenbeck a hf2_diff hf2_lp2
    hcp_f2_diff hcp_f2_lp hcp2_f2_lp hxcp_f2_lp⟩

/-- Fourth-moment integration by parts: if `L(f) = -q f` then
`E[f⁴] = 3 E[f² θ]`, where `θ = q⁻¹ ∑ i, (∂_i f)²`. -/
private lemma integral_pow_four_eq_of_classicalOrnsteinUhlenbeck_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (hq_ne : (q : ℝ) ≠ 0) {f : (ι → ℝ) → ℝ}
    (hf_adm : IsAdmissibleObservable f)
    (hLf : ∀ x : ι → ℝ, classicalOrnsteinUhlenbeck f x = -(q : ℝ) * f x) :
    ∫ x, f x ^ 4 ∂γ^[ι] =
      3 * ∫ x, f x ^ 2 * ((q : ℝ)⁻¹ * ∑ i : ι, (coordPartial i f x) ^ 2) ∂γ^[ι] := by
  have hf_cont : Continuous f := hf_adm.contDiff.continuous
  have hf_diff : Differentiable ℝ f := hf_adm.contDiff.differentiable (by simp)
  have hf_poly : HasPolynomialGrowth f := hf_adm.hasPolynomialGrowth
  have hf2_diff : Differentiable ℝ (fun y ↦ f y ^ 2) := hf_diff.pow 2
  have hf3_diff : Differentiable ℝ (fun y ↦ f y ^ 3) := hf_diff.pow 3
  have hf3_lp : MemLp (fun y ↦ f y ^ 3) 2 γ^[ι] :=
    memLp_two_pi_gaussianReal_of_hasPolynomialGrowth (hf_cont.pow 3)
      (by simpa [pow_succ, pow_two] using hf_poly.sq.mul hf_poly)
  have hcp_f3 : ∀ i : ι, coordPartial i (fun y ↦ f y ^ 3) =
      fun y ↦ 3 * f y ^ 2 * coordPartial i f y := fun i ↦ funext fun y ↦ by
    have hpow : (fun z ↦ f z ^ 3) = fun z ↦ f z ^ 2 * f z := funext fun z ↦ by ring
    rw [hpow, coordPartial_mul_of_differentiableAt i (hf2_diff y) (hf_diff y),
      coordPartial_sq_eq i hf_diff]; ring
  have hibp := integral_mul_classicalOrnsteinUhlenbeck_eq_neg_sum hf3_diff hf3_lp
    (fun i ↦ by
      rw [hcp_f3 i]
      exact memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
        ((continuous_const.mul (hf_cont.pow 2)).mul
          (hf_adm.coordPartial_contDiff_and_poly i).1.continuous)
        ((hf_poly.sq.const_mul 3).mul (hf_adm.coordPartial_contDiff_and_poly i).2.1))
    (fun i ↦ (hf_adm.coordPartial_contDiff_and_poly i).1.differentiable (by simp))
    (fun i ↦ hf_adm.memLp_coordPartial_two_pi_gaussianReal i)
    (fun i ↦ memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      (hf_adm.coordPartial_contDiff_and_poly i).2.2.1.continuous
      (hf_adm.coordPartial_contDiff_and_poly i).2.2.2)
    (fun i ↦ memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      ((continuous_apply i).mul (hf_adm.coordPartial_contDiff_and_poly i).1.continuous)
      ((hf_adm.coordPartial_contDiff_and_poly i).2.1.eval_mul i))
  have hf4_eq : (fun x ↦ f x ^ 4) =
      fun x ↦ -(q : ℝ)⁻¹ * (f x ^ 3 * classicalOrnsteinUhlenbeck f x) := by
    ext x; rw [hLf x]; field_simp
  have hint_i : ∀ i : ι, Integrable (fun x ↦ 3 * f x ^ 2 * (coordPartial i f x) ^ 2) γ^[ι] :=
    fun i ↦ integrable_pi_gaussianReal_of_hasPolynomialGrowth
      ((continuous_const.mul (hf_cont.pow 2)).mul
        ((hf_adm.coordPartial_contDiff_and_poly i).1.continuous.pow 2))
      ((hf_poly.sq.const_mul 3).mul (hf_adm.coordPartial_contDiff_and_poly i).2.1.sq)
  have hsum_eq : (∑ i : ι, ∫ x, coordPartial i (fun y ↦ f y ^ 3) x * coordPartial i f x ∂γ^[ι]) =
      3 * (q : ℝ) * ∫ x, f x ^ 2 * ((q : ℝ)⁻¹ * ∑ i : ι, (coordPartial i f x) ^ 2) ∂γ^[ι] := by
    simp_rw [show ∀ i : ι, (fun x ↦ coordPartial i (fun y ↦ f y ^ 3) x * coordPartial i f x) =
        fun x ↦ 3 * f x ^ 2 * (coordPartial i f x) ^ 2 from
      fun i ↦ funext fun x ↦ by rw [hcp_f3 i]; ring]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← Finset.mul_sum]; field_simp
  rw [hf4_eq, integral_const_mul, hibp, hsum_eq]; field_simp

/-- Term-by-term spectral bound: for `a ≠ 0`, `t = 1 - |a| / (2q)` and the Hermite coefficient `r`
of index `a` of the square of a function of the `q`-th chaos, `t² r² ≤ ((q - 1) / q) (t r²)`.
The coefficient vanishes unless `|a|` is even and at most `2q`. -/
private lemma spectral_term_le {ι : Type*} [Fintype ι] {q : ℕ} (hq_pos : (0 : ℝ) < (q : ℝ))
    {c : (ι → ℕ) → ℝ} {a : ι → ℕ} (ha : a ≠ 0) {r : ℝ}
    (hr : r = ∫ x, hermitePiFun a x *
      (∑ m ∈ multiIndexFiber ι q, c m * hermitePiFun m x) ^ 2 ∂γ^[ι]) :
    (1 - (multiIndexDeg a : ℝ) / (2 * (q : ℝ))) ^ 2 * r ^ 2 ≤
      (((q : ℝ) - 1) / (q : ℝ)) * ((1 - (multiIndexDeg a : ℝ) / (2 * (q : ℝ))) * r ^ 2) := by
  by_cases h0 : r = 0
  · simp [h0]
  · rw [hr] at h0
    have hdeg_ne0 : multiIndexDeg a ≠ 0 :=
      mt multiIndexDeg_eq_zero_iff.mp ha
    have hdeg_ge2 : 2 ≤ multiIndexDeg a := by
      have hnot_odd : ¬ Odd (multiIndexDeg a) := fun hodd ↦
        h0 (repr_sq_eq_zero_of_odd_deg hodd)
      rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨k, hk⟩; omega
    have hdeg_le : multiIndexDeg a ≤ 2 * q := by
      by_contra hgt; push Not at hgt
      exact h0 (repr_sq_eq_zero_of_deg_gt hgt)
    set t : ℝ := 1 - (multiIndexDeg a : ℝ) / (2 * (q : ℝ))
    have ht_nonneg : 0 ≤ t := by
      dsimp only [t]; rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hdeg_le
    have ht_le : t ≤ ((q : ℝ) - 1) / (q : ℝ) := by
      dsimp only [t]
      have hgeR : (2 : ℝ) ≤ (multiIndexDeg a : ℝ) := by exact_mod_cast hdeg_ge2
      have hdiv : (1 : ℝ) / (q : ℝ) ≤ (multiIndexDeg a : ℝ) / (2 * (q : ℝ)) := by
        rw [div_le_div_iff₀ hq_pos (by positivity)]; nlinarith
      have heq : ((q : ℝ) - 1) / (q : ℝ) = 1 - 1 / (q : ℝ) := by field_simp
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by rw [sq]; exact mul_le_mul_of_nonneg_right ht_le ht_nonneg) (sq_nonneg _)

/-- **Homogeneous fourth-moment Stein-weight variance inequality on finite-dimensional Wiener
chaos**: for `q ≥ 1` and `F ∈ wienerChaosSubmodule ι q`, `F ∈ L⁴(γ^ι)`,
`malliavinSteinWeight F ∈ L²(γ^ι)`, and
`∫ (E[F²] - W_F)² dγ^ι ≤ ((q - 1) / (3q)) (E[F⁴] - 3 E[F²]²)`. -/
theorem wienerChaosSubmodule_fourthMoment_steinWeight_variance_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (hq : 1 ≤ q)
    {F : Lp ℝ 2 γ^[ι]} (hF : F ∈ wienerChaosSubmodule ι q) :
    MemLp F 4 γ^[ι] ∧
      MemLp (malliavinSteinWeight F) 2 γ^[ι] ∧
      ∫ x, ((∫ y, F y ^ 2 ∂γ^[ι]) - malliavinSteinWeight F x) ^ 2 ∂γ^[ι] ≤
        ((q : ℝ) - 1) / (3 * (q : ℝ)) *
          (∫ x, F x ^ 4 ∂γ^[ι] - 3 * (∫ x, F x ^ 2 ∂γ^[ι]) ^ 2) := by
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  set B := TauCeti.gaussianHermitePiBasis ℝ ι
  set S := multiIndexFiber ι q
  let c : (ι → ℕ) → ℝ := fun a ↦ B.repr F a
  let f : (ι → ℝ) → ℝ := fun x ↦ ∑ a ∈ S, c a * hermitePiFun a x
  -- 1. Smooth polynomial representative `f` of `F`
  have hF_sum : F = ∑ a ∈ S, c a • B a := by
    have hproj := wienerChaosProj_eq_self_of_mem hF
    rw [wienerChaosProj_apply_eq_sum] at hproj
    rw [← hproj]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [c, B.repr_apply_apply]; rfl
  have hF_ae : (⇑F : (ι → ℝ) → ℝ) =ᵐ[γ^[ι]] f := by
    conv_lhs => rw [hF_sum]
    exact coeFn_sum_smul_hermitePiBasis S c
  have hf_adm : IsAdmissibleObservable f :=
    isAdmissibleObservable_finsetSum S fun a _ ↦ (isAdmissibleObservable_hermitePiFun a).const_mul _
  have hf_cont : Continuous f := hf_adm.contDiff.continuous
  have hf_diff : Differentiable ℝ f := hf_adm.contDiff.differentiable (by simp)
  have hf_poly : HasPolynomialGrowth f := hf_adm.hasPolynomialGrowth
  have hF_mem4 : MemLp F 4 γ^[ι] :=
    (memLp_four_pi_gaussianReal_of_hasPolynomialGrowth hf_cont hf_poly).ae_eq hF_ae.symm
  -- 2. Eigenvalue equation `L(f) = -q * f` and Stein weight `θ`
  have hLf : ∀ x : ι → ℝ, classicalOrnsteinUhlenbeck f x = -(q : ℝ) * f x := fun x ↦ by
    dsimp only [f]
    rw [classicalOrnsteinUhlenbeck_finsetSum_hermite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [multiIndexDeg_apply, mem_multiIndexFiber_iff.mp ha]; ring
  have hDF_ae : ∀ i : ι, (⇑(malliavinDeriv F i) : (ι → ℝ) → ℝ) =ᵐ[γ^[ι]] coordPartial i f := by
    have hF_toLp : F = hf_adm.memLp_two_pi_gaussianReal.toLp f :=
      Lp.ext (hF_ae.trans hf_adm.memLp_two_pi_gaussianReal.coeFn_toLp.symm)
    have hmal := hf_adm.hasMalliavinDerivative_toLp
    rw [← hF_toLp] at hmal
    intro i; rw [hmal.malliavinDeriv_eq]
    exact (hf_adm.memLp_coordPartial_two_pi_gaussianReal i).coeFn_toLp
  let θ : (ι → ℝ) → ℝ := fun x ↦ (q : ℝ)⁻¹ * ∑ i : ι, (coordPartial i f x) ^ 2
  have hW_ae : malliavinSteinWeight F =ᵐ[γ^[ι]] θ := by
    filter_upwards [malliavinSteinWeight_ae_eq_of_mem_wienerChaosSubmodule hq0 hF,
      ae_all_iff.mpr hDF_ae] with x hW hD
    rw [hW]; dsimp only [θ]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hD i]
  have hθ_lp2 : MemLp θ 2 γ^[ι] := memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
    (continuous_const.mul <| continuous_finsetSum Finset.univ fun i _ ↦
      ((hf_adm.coordPartial_contDiff_and_poly i).1.continuous).pow 2)
    ((HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦
      (hf_adm.coordPartial_contDiff_and_poly i).2.1.sq).const_mul _)
  have hW_mem2 : MemLp (malliavinSteinWeight F) 2 γ^[ι] := hθ_lp2.ae_eq hW_ae.symm
  -- 3. Carré-du-champ formula for `θ` and Hermite coordinate relation
  have hθ_eq : ∀ x : ι → ℝ,
      θ x = f x ^ 2 + (2 * (q : ℝ))⁻¹ * classicalOrnsteinUhlenbeck (fun y ↦ f y ^ 2) x := fun x ↦ by
    have hsq := classicalOrnsteinUhlenbeck_sq_eq (hf_adm.contDiff.of_le (by simp)) x
    rw [hLf x] at hsq; dsimp only [θ]; rw [hsq]; field_simp; ring
  have hf2_lp2 : MemLp (fun x ↦ f x ^ 2) 2 γ^[ι] :=
    memLp_two_pi_gaussianReal_of_hasPolynomialGrowth (hf_cont.pow 2) hf_poly.sq
  let F2 : Lp ℝ 2 γ^[ι] := hf2_lp2.toLp (fun x ↦ f x ^ 2)
  let Θ : Lp ℝ 2 γ^[ι] := hθ_lp2.toLp θ
  obtain ⟨hLf2_lp, hLf2_int⟩ :=
    memLp_and_integral_hermitePiFun_mul_classicalOrnsteinUhlenbeck_sq hf_adm
  have hrepr_F2 : ∀ a : ι → ℕ, B.repr F2 a = ∫ x, hermitePiFun a x * f x ^ 2 ∂γ^[ι] := fun a ↦ by
    rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun]
    exact integral_congr_ae (hf2_lp2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hrepr_Θ : ∀ a : ι → ℕ,
      B.repr Θ a = (1 - (multiIndexDeg a : ℝ) / (2 * (q : ℝ))) * B.repr F2 a := fun a ↦ by
    have ha_adm := isAdmissibleObservable_hermitePiFun a
    have h1 : B.repr Θ a = ∫ x, hermitePiFun a x * θ x ∂γ^[ι] := by
      rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun]
      exact integral_congr_ae (hθ_lp2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    have hsplit : ∫ x, hermitePiFun a x * θ x ∂γ^[ι] =
        (∫ x, hermitePiFun a x * f x ^ 2 ∂γ^[ι]) + (2 * (q : ℝ))⁻¹ *
          ∫ x, hermitePiFun a x * classicalOrnsteinUhlenbeck (fun y ↦ f y ^ 2) x ∂γ^[ι] := by
      have hfn : (fun x ↦ hermitePiFun a x * θ x) = fun x ↦ hermitePiFun a x * f x ^ 2 +
          (2 * (q : ℝ))⁻¹ * (hermitePiFun a x *
            classicalOrnsteinUhlenbeck (fun y ↦ f y ^ 2) x) := by
        ext x; rw [hθ_eq x]; ring
      have hint1 : Integrable (fun x ↦ hermitePiFun a x * f x ^ 2) γ^[ι] :=
        ha_adm.memLp_two_pi_gaussianReal.integrable_mul hf2_lp2
      have hint2 : Integrable (fun x ↦ (2 * (q : ℝ))⁻¹ * (hermitePiFun a x *
          classicalOrnsteinUhlenbeck (fun y ↦ f y ^ 2) x)) γ^[ι] :=
        (ha_adm.memLp_two_pi_gaussianReal.integrable_mul hLf2_lp).const_mul _
      rw [hfn, integral_add hint1 hint2, integral_const_mul]
    rw [h1, hsplit, hLf2_int a, hrepr_F2 a]; ring
  -- 4. Fourth-moment IBP identity `∫ f^4 = 3 * inner ℝ F2 Θ`
  have hfourth_ibp : ∫ x, f x ^ 4 ∂γ^[ι] = 3 * inner ℝ F2 Θ := by
    have hinner : inner ℝ F2 Θ = ∫ x, f x ^ 2 * θ x ∂γ^[ι] := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf2_lp2.coeFn_toLp, hθ_lp2.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner]
    exact integral_pow_four_eq_of_classicalOrnsteinUhlenbeck_eq hq_ne hf_adm hLf
  -- 5. Finite-support Parseval identities and term-by-term spectral bound
  let μ2 : ℝ := ∫ x, f x ^ 2 ∂γ^[ι]
  let C0 : Lp ℝ 2 γ^[ι] := Lp.const 2 γ^[ι] μ2
  let S2 : Finset (ι → ℕ) := Fintype.piFinset fun _ : ι ↦ Finset.range (2 * q + 1)
  have h0_mem : (0 : ι → ℕ) ∈ S2 := by simp [S2]
  have hF2_zero_of_notMem : ∀ a : ι → ℕ, a ∉ S2 → B.repr F2 a = 0 := fun a ha ↦ by
    rw [hrepr_F2 a]
    refine repr_sq_eq_zero_of_deg_gt ?_
    have hex : ∃ i : ι, 2 * q + 1 ≤ a i := by
      by_contra hall; push Not at hall
      exact ha (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hall i))
    rcases hex with ⟨i, hi⟩
    have hle : a i ≤ multiIndexDeg a :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hF2_zero_eval : B.repr F2 0 = μ2 := by
    rw [hrepr_F2 0]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [hermitePiFun_zero, one_mul])
  have hΘ_zero_eval : B.repr Θ 0 = μ2 := by
    rw [hrepr_Θ 0, multiIndexDeg_zero]; simp [hF2_zero_eval]
  have hvar_sum : ∫ x, (μ2 - θ x) ^ 2 ∂γ^[ι] =
      ∑ a ∈ S2.erase 0, (1 - (multiIndexDeg a : ℝ) / (2 * (q : ℝ))) ^ 2 * (B.repr F2 a) ^ 2 := by
    have hnorm : ∫ x, (μ2 - θ x) ^ 2 ∂γ^[ι] = ‖C0 - Θ‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub C0 Θ, Lp.coeFn_const 2 γ^[ι] μ2, hθ_lp2.coeFn_toLp]
        with x hsub hc hθx
      rw [hsub, Pi.sub_apply, hc, Function.const_apply, hθx, Real.norm_eq_abs, sq_abs]
    rw [hnorm, ← (B.hasSum_norm_inner_sq (C0 - Θ)).tsum_eq,
      tsum_eq_sum (s := S2) fun a ha ↦ ?_]
    · rw [← Finset.add_sum_erase S2 _ h0_mem]
      have h0_term : ‖inner ℝ (B 0) (C0 - Θ)‖ ^ 2 = 0 := by
        rw [← B.repr_apply_apply, map_sub, FunLike.coe_sub, Pi.sub_apply,
          gaussianHermitePiBasis_repr_const, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          hΘ_zero_eval, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [h0_term, zero_add]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      rw [← B.repr_apply_apply, map_sub, FunLike.coe_sub, Pi.sub_apply,
        gaussianHermitePiBasis_repr_const, ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
        zero_sub, norm_neg, Real.norm_eq_abs, sq_abs, hrepr_Θ a, mul_pow]
    · have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ h0_mem)
      rw [← B.repr_apply_apply, map_sub, FunLike.coe_sub, Pi.sub_apply,
        gaussianHermitePiBasis_repr_const, ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
        zero_sub, hrepr_Θ a, hF2_zero_of_notMem a ha, mul_zero, neg_zero, norm_zero,
        zero_pow two_ne_zero]
  have hcum_sum : ∫ x, f x ^ 4 ∂γ^[ι] - 3 * μ2 ^ 2 =
      3 * ∑ a ∈ S2.erase 0, (1 - (multiIndexDeg a : ℝ) / (2 * (q : ℝ))) * (B.repr F2 a) ^ 2 := by
    have hinner_tsum : inner ℝ F2 Θ = μ2 ^ 2 + ∑ a ∈ S2.erase 0,
          (1 - (multiIndexDeg a : ℝ) / (2 * (q : ℝ))) * (B.repr F2 a) ^ 2 := by
      rw [← B.repr.inner_map_map F2 Θ, lp.inner_eq_tsum, tsum_eq_sum (s := S2) fun a ha ↦ ?_]
      · rw [← Finset.add_sum_erase S2 _ h0_mem]
        congr 1
        · simp only [RCLike.inner_apply, conj_trivial, hF2_zero_eval, hΘ_zero_eval, sq]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial, hrepr_Θ a]; ring
      · simp only [RCLike.inner_apply, conj_trivial, hF2_zero_of_notMem a ha, mul_zero]
    rw [hfourth_ibp, hinner_tsum]; ring
  have hineq_f : ∫ x, (μ2 - θ x) ^ 2 ∂γ^[ι] ≤
      ((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ x, f x ^ 4 ∂γ^[ι] - 3 * μ2 ^ 2) := by
    rw [hvar_sum, hcum_sum,
      show ((q : ℝ) - 1) / (3 * (q : ℝ)) * (3 * ∑ a ∈ S2.erase 0,
          (1 - (multiIndexDeg a : ℝ) / (2 * (q : ℝ))) * (B.repr F2 a) ^ 2) =
        ∑ a ∈ S2.erase 0, (((q : ℝ) - 1) / (q : ℝ)) *
          ((1 - (multiIndexDeg a : ℝ) / (2 * (q : ℝ))) * (B.repr F2 a) ^ 2) by
        rw [← Finset.mul_sum]; field_simp]
    exact Finset.sum_le_sum fun a ha ↦
      spectral_term_le hq_pos (Finset.ne_of_mem_erase ha) (hrepr_F2 a)
  -- 6. Transfer from `(f, θ)` back to `(F, malliavinSteinWeight F)`
  have hμ2_eq : ∫ y, F y ^ 2 ∂γ^[ι] = μ2 :=
    integral_congr_ae (hF_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hF4_eq : ∫ x, F x ^ 4 ∂γ^[ι] = ∫ x, f x ^ 4 ∂γ^[ι] :=
    integral_congr_ae (hF_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hvar_eq : ∫ x, ((∫ y, F y ^ 2 ∂γ^[ι]) - malliavinSteinWeight F x) ^ 2 ∂γ^[ι] =
      ∫ x, (μ2 - θ x) ^ 2 ∂γ^[ι] := by
    rw [hμ2_eq]
    exact integral_congr_ae (hW_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  refine ⟨hF_mem4, hW_mem2, ?_⟩
  rw [hvar_eq, hF4_eq, hμ2_eq]; exact hineq_f

end FiniteDimFourthMoment

/-! ### 3. Extension to the Algebraic Span of Unit-Vector Hermite Generators -/

section SpanIsonormalFourthMoment

private lemma hermite_ode_poly (q : ℕ) :
    derivative (derivative (hermite q)) - X * derivative (hermite q) = -(q : ℤ[X]) * hermite q := by
  cases q with
  | zero => simp [Polynomial.hermite_zero]
  | succ n =>
    rw [Polynomial.derivative_hermite_add_one, Polynomial.derivative_mul, Polynomial.hermite_succ]
    simp only [Polynomial.derivative_add, Polynomial.derivative_natCast, Polynomial.derivative_one,
      Nat.cast_succ]
    ring

private lemma hasPolynomialGrowth_eval_linear {m : ℕ} (v : Fin m → ℝ) (p : ℝ[X]) :
    HasPolynomialGrowth (fun x : Fin m → ℝ ↦ p.eval (∑ i : Fin m, v i * x i)) := by
  have hlin : HasPolynomialGrowth (fun x : Fin m → ℝ ↦ ∑ i : Fin m, v i * x i) :=
    HasPolynomialGrowth.finsetSum Finset.univ fun i _ ↦
      (isAdmissibleObservable_eval i).hasPolynomialGrowth.const_mul (v i)
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simpa only [Polynomial.eval_add] using ih₁.add ih₂
  | monomial n r =>
    simp only [Polynomial.eval_monomial]
    have hpow : ∀ k : ℕ,
        HasPolynomialGrowth (fun x : Fin m → ℝ ↦ (∑ i : Fin m, v i * x i) ^ k) := fun k ↦ by
      induction k with
      | zero => simp [hasPolynomialGrowth_const]
      | succ k ihk => simpa only [pow_succ] using ihk.mul hlin
    exact (hpow n).const_mul r

private lemma coordPartial_eval_linear {m : ℕ} (v : Fin m → ℝ) (p : ℝ[X]) (i : Fin m)
    (x : Fin m → ℝ) :
    coordPartial i (fun y : Fin m → ℝ ↦ p.eval (∑ j : Fin m, v j * y j)) x =
      v i * p.derivative.eval (∑ j : Fin m, v j * x j) := by
  rw [coordPartial_eq_deriv_update]
  have hsum : (fun t : ℝ ↦ ∑ j : Fin m, v j * Function.update x i t j) =
      fun t ↦ v i * t + ∑ j ∈ Finset.univ.erase i, v j * x j := by
    ext t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hd1 : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin m, v j * Function.update x i t j) (v i) (x i) := by
    rw [hsum]
    simpa using ((hasDerivAt_id (x i)).const_mul (v i)).add_const
      (∑ j ∈ Finset.univ.erase i, v j * x j)
  have hd2 := (p.hasDerivAt (∑ j : Fin m, v j * Function.update x i (x i) j)).comp (x i) hd1
  simp only [Function.update_eq_self] at hd2
  have hd2' := hd2.deriv
  change deriv (fun t : ℝ ↦ p.eval (∑ j : Fin m, v j * Function.update x i t j)) (x i) = _ at hd2'
  rw [hd2', mul_comm]

private lemma aeval_linear_hermite_mem_wienerChaosSubmodule {m q : ℕ} {v : Fin m → ℝ}
    (hv : ∑ i : Fin m, v i ^ 2 = 1) :
    let g : (Fin m → ℝ) → ℝ := fun x ↦ aeval (∑ i : Fin m, v i * x i) (hermite q)
    ∃ hg : MemLp g 2 γ^[Fin m], hg.toLp g ∈ wienerChaosSubmodule (Fin m) q := by
  intro g
  let P : ℝ[X] := (hermite q).map (algebraMap ℤ ℝ)
  have hg_eq : g = fun x ↦ P.eval (∑ i : Fin m, v i * x i) := funext fun x ↦ by
    dsimp only [g, P]; rw [Polynomial.eval_map_algebraMap]
  have hlin_cont : Continuous (fun x : Fin m → ℝ ↦ ∑ i : Fin m, v i * x i) :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hlin_diff : Differentiable ℝ (fun x : Fin m → ℝ ↦ ∑ i : Fin m, v i * x i) :=
    Differentiable.fun_sum fun i _ ↦ (differentiable_apply i).const_mul (v i)
  have hg_diff : Differentiable ℝ g := by rw [hg_eq]; exact P.differentiable.comp hlin_diff
  have hg_lp : MemLp g 2 γ^[Fin m] :=
    memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      (by rw [hg_eq]; exact P.continuous.comp hlin_cont)
      (by rw [hg_eq]; exact hasPolynomialGrowth_eval_linear v P)
  refine ⟨hg_lp, ?_⟩
  let G0 : Lp ℝ 2 γ^[Fin m] := hg_lp.toLp g
  have hcp1 : ∀ i : Fin m, coordPartial i g =
      fun x ↦ v i * P.derivative.eval (∑ j : Fin m, v j * x j) := fun i ↦ funext fun x ↦ by
    rw [hg_eq]; exact coordPartial_eval_linear v P i x
  have hcp2 : ∀ i : Fin m, coordPartial i (coordPartial i g) =
      fun x ↦ v i ^ 2 * P.derivative.derivative.eval (∑ j : Fin m, v j * x j) :=
    fun i ↦ funext fun x ↦ by
      rw [hcp1 i]
      have hmul := coordPartial_mul_of_differentiableAt i
        (F := fun _ ↦ v i) (G := fun y ↦ P.derivative.eval (∑ j : Fin m, v j * y j))
        (differentiableAt_const (v i)) (P.derivative.differentiable.comp hlin_diff x)
      rw [coordPartial_const, zero_mul, zero_add, coordPartial_eval_linear v P.derivative i x]
        at hmul
      rw [hmul]; ring
  have hLg : ∀ x : Fin m → ℝ, classicalOrnsteinUhlenbeck g x = -(q : ℝ) * g x := fun x ↦ by
    set u : ℝ := ∑ j : Fin m, v j * x j
    rw [classicalOrnsteinUhlenbeck_apply]
    have hsum : (∑ i : Fin m, (coordPartial i (coordPartial i g) x - x i * coordPartial i g x)) =
        (∑ i : Fin m, v i ^ 2) * P.derivative.derivative.eval u -
          (∑ i : Fin m, v i * x i) * P.derivative.eval u := by
      rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hcp2 i])
        (Finset.sum_congr rfl fun i _ ↦ by rw [hcp1 i]; ring)
    rw [hsum, hv, one_mul]
    have hode := congrArg (Polynomial.aeval u) (hermite_ode_poly q)
    simp only [map_sub, map_mul, map_neg, map_natCast, aeval_X] at hode
    have hd1 : P.derivative.eval u = aeval u (derivative (hermite q)) := by
      dsimp only [P]; rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    have hd2 : P.derivative.derivative.eval u = aeval u (derivative (derivative (hermite q))) := by
      dsimp only [P]
      rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    rw [hd1, hd2]; exact hode
  rw [← wienerChaosProj_eq_self_iff]
  apply (TauCeti.gaussianHermitePiBasis ℝ (Fin m)).repr.injective
  ext a
  rw [gaussianHermitePiBasis_repr_wienerChaosProj]
  split_ifs with ha
  · rfl
  · have hdeg_ne : (multiIndexDeg a : ℝ) ≠ (q : ℝ) := by
      intro heq; apply ha; rw [mem_multiIndexFiber_iff, ← multiIndexDeg_apply]
      exact_mod_cast heq
    have hsymm := integral_hermitePiFun_mul_classicalOrnsteinUhlenbeck a hg_diff hg_lp
      (fun i ↦ by rw [hcp1 i]; exact (P.derivative.differentiable.comp hlin_diff).const_mul (v i))
      (fun i ↦ by
        rw [hcp1 i]
        exact memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
          (continuous_const.mul (P.derivative.continuous.comp hlin_cont))
          ((hasPolynomialGrowth_eval_linear v P.derivative).const_mul (v i)))
      (fun i ↦ by
        rw [hcp2 i]
        exact memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
          (continuous_const.mul (P.derivative.derivative.continuous.comp hlin_cont))
          ((hasPolynomialGrowth_eval_linear v P.derivative.derivative).const_mul (v i ^ 2)))
      (fun i ↦ by
        rw [hcp1 i]
        exact memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
          ((continuous_apply i).mul (continuous_const.mul (P.derivative.continuous.comp hlin_cont)))
          (((hasPolynomialGrowth_eval_linear v P.derivative).const_mul (v i)).eval_mul i))
    have hrepr_g : (TauCeti.gaussianHermitePiBasis ℝ (Fin m)).repr G0 a =
        ∫ x, hermitePiFun a x * g x ∂γ^[Fin m] := by
      rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun]
      exact integral_congr_ae (hg_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    have hlhs : ∫ x, hermitePiFun a x * classicalOrnsteinUhlenbeck g x ∂γ^[Fin m] =
        -(q : ℝ) * (TauCeti.gaussianHermitePiBasis ℝ (Fin m)).repr G0 a := by
      rw [hrepr_g, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hLg x]; ring)
    rw [hlhs, ← hrepr_g] at hsymm
    have hmul0 : ((multiIndexDeg a : ℝ) - (q : ℝ)) *
        (TauCeti.gaussianHermitePiBasis ℝ (Fin m)).repr G0 a = 0 := by linarith
    exact ((mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hdeg_ne)).symm

private lemma norm_sum_smul_orthonormal_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} {e : Fin m → H} (he : Orthonormal ℝ e) (w : Fin m → ℝ) :
    ‖∑ i : Fin m, w i • e i‖ ^ 2 = ∑ i : Fin m, (w i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp he i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp he i j]
    split_ifs with h
    · exact absurd h.symm hji
    · ring
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- **Homogeneous fourth-moment Stein-weight variance inequality on the algebraic span of
unit-vector Hermite generators**: for any isonormal Gaussian process `W` over a complete real
Hilbert space `H`, `q ≥ 1`, and any finite linear combination `G` of `H_q(W(h))` (`‖h‖ = 1`),
`G ∈ L⁴(P)`, `isonormalSteinWeight hW G ∈ L²(P)`, and
`∫ (E[G²] - W_G)² dP ≤ ((q - 1) / (3q)) (E[G⁴] - 3 E[G²]²)`. -/
theorem span_isonormalWienerChaos_fourthMoment_steinWeight_variance_le
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q) {G : Lp ℝ 2 P}
    (hG : G ∈ Submodule.span ℝ
      { X : Lp ℝ 2 P | ∃ h : H, ‖h‖ = 1 ∧ ⇑X =ᵐ[P] fun ω ↦ aeval (W h ω) (hermite q) }) :
    MemLp G 4 P ∧
      MemLp (isonormalSteinWeight hW G) 2 P ∧
      ∫ ω, ((∫ ω', G ω' ^ 2 ∂P) - isonormalSteinWeight hW G ω) ^ 2 ∂P ≤
        ((q : ℝ) - 1) / (3 * (q : ℝ)) *
          (∫ ω, G ω ^ 4 ∂P - 3 * (∫ ω, G ω ^ 2 ∂P) ^ 2) := by
  classical
  have hq0 : q ≠ 0 := by omega
  have hG_chaos : G ∈ isonormalWienerChaos W P q := by
    rw [isonormalWienerChaos_def]; exact Submodule.le_topologicalClosure _ hG
  -- 1. Express `G` as a finite linear combination of Hermite generators `H_q(W(h k))`
  rw [Submodule.mem_span_set] at hG
  obtain ⟨c, hc_supp, hc_sum⟩ := hG
  let s : Finset (Lp ℝ 2 P) := c.support
  choose h hh_norm hk_ae using fun k : s ↦ hc_supp k.property
  -- 2. Orthonormal basis `e : Fin m → H` spanning `{h k | k : s}`
  let K : Submodule ℝ H := Submodule.span ℝ (Set.range h)
  have hK_fin : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range h)
  let m : ℕ := Module.finrank ℝ K
  let bK : OrthonormalBasis (Fin m) ℝ K := stdOrthonormalBasis ℝ K
  let e : Fin m → H := fun i ↦ (bK i : H)
  have he : Orthonormal ℝ e :=
    orthonormal_iff_ite.mpr fun i j ↦ orthonormal_iff_ite.mp bK.orthonormal i j
  let v : s → Fin m → ℝ := fun k i ↦ inner ℝ (e i) (h k)
  have hh_expand : ∀ k : s, h k = ∑ i : Fin m, v k i • e i := fun k ↦ by
    let hkK : K := ⟨h k, Submodule.subset_span ⟨k, rfl⟩⟩
    have hcoe := congrArg K.subtype (bK.sum_repr hkK)
    rw [map_sum] at hcoe
    change (∑ i : Fin m, K.subtype (bK.repr hkK i • bK i)) = h k at hcoe
    rw [← hcoe]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, bK.repr_apply_apply]; rfl
  have hv_sq : ∀ k : s, ∑ i : Fin m, (v k i) ^ 2 = 1 := fun k ↦ by
    rw [← norm_sum_smul_orthonormal_sq he (v k), ← hh_expand k, hh_norm k, one_pow]
  -- 3. Pullback `F ∈ wienerChaosSubmodule (Fin m) q` along `Xmap : Ω → Fin m → ℝ`
  let Xmap : Ω → Fin m → ℝ := fun ω i ↦ W (e i) ω
  have hmp : MeasurePreserving Xmap P γ^[Fin m] := hW.measurePreserving_orthonormal_pi he
  have hWh_eq : ∀ (k : s) (ω : Ω), W (h k) ω = ∑ i : Fin m, v k i * Xmap ω i := fun k ω ↦ by
    rw [hh_expand k, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  choose hg_k hFk_chaos using fun k : s ↦ aeval_linear_hermite_mem_wienerChaosSubmodule (hv_sq k)
  let Fk : s → Lp ℝ 2 γ^[Fin m] := fun k ↦
    (hg_k k).toLp (fun x : Fin m → ℝ ↦ aeval (∑ i : Fin m, v k i * x i) (hermite q))
  let F : Lp ℝ 2 γ^[Fin m] := ∑ k : s, c (k : Lp ℝ 2 P) • Fk k
  have hF_chaos : F ∈ wienerChaosSubmodule (Fin m) q :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hFk_chaos k)
  -- 4. Identify `G = Lp.compMeasurePreserving Xmap hmp F` and transfer Stein weight
  let J : Lp ℝ 2 γ^[Fin m] →ₗᵢ[ℝ] Lp ℝ 2 P := Lp.compMeasurePreservingₗᵢ ℝ Xmap hmp
  have hJ_k : ∀ k : s, J (Fk k) = (k : Lp ℝ 2 P) := fun k ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Fk k) hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp (hg_k k).coeFn_toLp, hk_ae k] with ω h1 h2 h3
    change (Lp.compMeasurePreserving Xmap hmp (Fk k)) ω = _
    dsimp only [Function.comp_apply] at h1 h2; rw [h1]
    change (hg_k k).toLp _ (Xmap ω) = _; rw [h2, h3, hWh_eq k ω]
  have hJF : Lp.compMeasurePreserving Xmap hmp F = G := by
    change J F = G
    rw [map_sum, show ∑ k : s, J (c (k : Lp ℝ 2 P) • Fk k) =
        ∑ k : s, c (k : Lp ℝ 2 P) • (k : Lp ℝ 2 P) from
      Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hJ_k k],
      Finset.sum_coe_sort s (fun X ↦ c X • X)]
    exact hc_sum
  have hG_ae : (⇑G : Ω → ℝ) =ᵐ[P] fun ω ↦ F (Xmap ω) := by
    rw [← hJF]; exact Lp.coeFn_compMeasurePreserving F hmp
  have hDG := HasIsonormalDeriv.comp_orthonormal_pi hW he
    (inMalliavinSobolev_of_mem_wienerChaosSubmodule hF_chaos).hasMalliavinDerivative
  rw [hJF] at hDG
  have hDG_ae : (⇑(isonormalDeriv W P G) : Ω → H) =ᵐ[P]
      fun ω ↦ ∑ i : Fin m, malliavinDeriv F i (Xmap ω) • e i := by
    rw [hDG.isonormalDeriv_eq hW]
    have hterm : ∀ i : Fin m,
        ⇑((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e i)).compLp
          (Lp.compMeasurePreserving Xmap hmp (malliavinDeriv F i))) =ᵐ[P]
        fun ω ↦ malliavinDeriv F i (Xmap ω) • e i := fun i ↦ by
      filter_upwards [(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e i)).coeFn_compLp
        (Lp.compMeasurePreserving Xmap hmp (malliavinDeriv F i)),
        Lp.coeFn_compMeasurePreserving (malliavinDeriv F i) hmp] with ω h1 h2
      rw [h1, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, h2, Function.comp_apply]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin m ↦
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e i)).compLp
        (Lp.compMeasurePreserving Xmap hmp (malliavinDeriv F i))),
      ae_all_iff.mpr hterm] with ω hsum ht
    rw [hsum]; exact Finset.sum_congr rfl fun i _ ↦ ht i
  have hW_pull : isonormalSteinWeight hW G =ᵐ[P] fun ω ↦ malliavinSteinWeight F (Xmap ω) := by
    filter_upwards [isonormalSteinWeight_ae_eq_of_mem_isonormalWienerChaos hW hq0 hG_chaos,
      hDG_ae, hmp.quasiMeasurePreserving.ae_eq_comp
        (malliavinSteinWeight_ae_eq_of_mem_wienerChaosSubmodule hq0 hF_chaos)]
      with ω hWG hD hWF
    dsimp only [Function.comp_apply] at hWF
    rw [hWG, hD, norm_sum_smul_orthonormal_sq he, hWF]
  -- 5. Apply finite-dimensional bound to `F` and transfer along `hmp`
  obtain ⟨hF4, hWF2, hineq⟩ := wienerChaosSubmodule_fourthMoment_steinWeight_variance_le hq hF_chaos
  have hint_transfer : ∀ {φ : (Fin m → ℝ) → ℝ}, AEStronglyMeasurable φ γ^[Fin m] →
      ∫ ω, φ (Xmap ω) ∂P = ∫ x, φ x ∂γ^[Fin m] := fun {φ} hφ ↦ by
    have hm := integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hφ)
    rw [hmp.map_eq] at hm; exact hm.symm
  have hG_pow : ∀ n : ℕ, ∫ ω, G ω ^ n ∂P = ∫ x, F x ^ n ∂γ^[Fin m] := fun n ↦ by
    have hae : (fun ω ↦ G ω ^ n) =ᵐ[P] fun ω ↦ F (Xmap ω) ^ n :=
      hG_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]
    rw [integral_congr_ae hae]
    exact hint_transfer (φ := fun x ↦ F x ^ n) ((Lp.aestronglyMeasurable F).pow n)
  have hvar_int : ∫ ω, ((∫ ω', G ω' ^ 2 ∂P) - isonormalSteinWeight hW G ω) ^ 2 ∂P =
      ∫ x, ((∫ y, F y ^ 2 ∂γ^[Fin m]) - malliavinSteinWeight F x) ^ 2 ∂γ^[Fin m] := by
    rw [hG_pow 2]
    have hae : (fun ω ↦ ((∫ x, F x ^ 2 ∂γ^[Fin m]) - isonormalSteinWeight hW G ω) ^ 2) =ᵐ[P]
        fun ω ↦ ((∫ x, F x ^ 2 ∂γ^[Fin m]) - malliavinSteinWeight F (Xmap ω)) ^ 2 :=
      hW_pull.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]
    rw [integral_congr_ae hae]
    exact hint_transfer (φ := fun x ↦ ((∫ y, F y ^ 2 ∂γ^[Fin m]) - malliavinSteinWeight F x) ^ 2)
      ((aestronglyMeasurable_const.sub hWF2.aestronglyMeasurable).pow 2)
  refine ⟨(hF4.comp_measurePreserving hmp).ae_eq hG_ae.symm,
    (hWF2.comp_measurePreserving hmp).ae_eq hW_pull.symm, ?_⟩
  rw [hvar_int, hG_pow 4, hG_pow 2]; exact hineq

end SpanIsonormalFourthMoment

end GaussianFourthMoment

/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/IsonormalChaos/ChaosHypercontractivity.lean
-/

public import LeanPool.GaussianFourthMoment.Hypercontractivity
public import LeanPool.GaussianFourthMoment.IsonormalDerivative

import LeanPool.GaussianFourthMoment.PolynomialHypercontractivity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Hypercontractivity on the Wiener chaos of an isonormal Gaussian process

For an isonormal Gaussian process `W` over a real inner product space `H`, this file proves that an
element of the Wiener chaos of order `q` has finite moments of all orders `p ≥ 2`, bounded by its
`L²` norm. The bound is first proved on finite sums of Hermite polynomials and then extended to the
closure. The space `H` is not assumed to be complete or finite-dimensional.

## Main declarations

* `GaussianFourthMoment.stdGaussianMehler_aeval_hermite_inner`: a Hermite polynomial in the
  direction of a unit vector is an eigenfunction of the Mehler semigroup.
* `GaussianFourthMoment.eLpNorm_le_of_mem_span_hermite_isonormal`: the moment bound on the linear
  span of the `H_q (W h)` with `‖h‖ = 1`.
* `GaussianFourthMoment.isonormalWienerChaos_eLpNorm_le`: the moment bound on the chaos of order
  `q`.
* `GaussianFourthMoment.tendsto_integral_pow_four_of_tendsto_isonormalWienerChaos`: inside a fixed
  chaos, convergence in `L²` implies convergence of fourth moments.

## References

* E. Nelson (1973), *The free Markoff field*, J. Funct. Anal. 12, 211–227.
* I. Nourdin and G. Peccati (2012), *Normal Approximations with Malliavin Calculus*,
  Cambridge University Press, Theorem 2.7.2.
-/

public section

noncomputable section

open Filter MeasureTheory MvPolynomial Polynomial ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace GaussianFourthMoment

section MehlerHermiteInner

/-- Eigenfunction identity for the multivariate Mehler semigroup `stdGaussianMehler t` (`0 ≤ t`) on
a one-dimensional Hermite polynomial along a unit direction `v : EuclideanSpace ℝ σ` (`‖v‖ = 1`). -/
theorem stdGaussianMehler_aeval_hermite_inner {σ : Type*} [Fintype σ]
    {v : EuclideanSpace ℝ σ} (hv : ‖v‖ = 1) (q : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ σ) :
    stdGaussianMehler t (fun z : EuclideanSpace ℝ σ ↦ aeval (inner ℝ v z) (hermite q)) x =
      Real.exp (-(q : ℝ) * t) * aeval (inner ℝ v x) (hermite q) := by
  have hlaw_raw := (isIsonormalProcess_stdGaussian (EuclideanSpace ℝ σ)).hasLaw v
  have hv_nn : ‖v‖₊ ^ 2 = 1 := by
    ext
    simp [hv]
  have hlaw : HasLaw (fun y : EuclideanSpace ℝ σ ↦ inner ℝ v y) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ σ)) := by
    simpa only [stdGaussianLinearObservable_def, hv_nn] using hlaw_raw
  let g : ℝ → ℝ := fun u ↦
    aeval (Real.exp (-t) * inner ℝ v x + Real.sqrt (1 - Real.exp (-2 * t)) * u) (hermite q)
  have hg_cont : Continuous g := by
    have hpoly : Continuous (fun r : ℝ ↦ aeval r (hermite q)) := by
      have heq : (fun r : ℝ ↦ aeval r (hermite q)) = fun r : ℝ ↦ (TauCeti.hermiteℝ q).eval r :=
        funext fun r ↦ (TauCeti.eval_hermiteℝ q r).symm
      rw [heq]
      exact (TauCeti.hermiteℝ q).continuous
    exact hpoly.comp (by fun_prop)
  rw [stdGaussianMehler_def]
  have harg : (fun y : EuclideanSpace ℝ σ ↦
      aeval (inner ℝ v (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y))
        (hermite q)) = fun y ↦ g (inner ℝ v y) := by
    ext y
    simp only [g, inner_add_right, real_inner_smul_right]
  rw [harg,
    ← integral_map hlaw.aemeasurable
      (by rw [hlaw.map_eq]; exact hg_cont.aestronglyMeasurable),
    hlaw.map_eq]
  dsimp only [g]
  rw [← TauCeti.Probability.mehler_def (f := fun u : ℝ ↦ aeval u (hermite q))]
  exact mehler_aeval_hermite q ht (inner ℝ v x)

end MehlerHermiteInner

section SpanHypercontractivity

private lemma memLp_pow_gaussianReal (k : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (fun x : ℝ ↦ x ^ k) (ENNReal.ofReal p) (gaussianReal 0 1) := by
  let m : ℕ := max 1 ⌈p⌉₊
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.one_pos (le_max_left 1 ⌈p⌉₊)
  have h2m_ne_zero : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (by decide : 0 < 2) hm_pos).ne'
  have h2m_ne_top : ((2 * m : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (2 * m)
  have hp_le : ENNReal.ofReal p ≤ ((2 * m : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : p ≤ (⌈p⌉₊ : ℝ) := Nat.le_ceil p
    have h2 : (⌈p⌉₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right 1 ⌈p⌉₊)
    have h3 : (m : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
      push_cast
      linarith
    exact h1.trans (h2.trans h3)
  have hmem2m : MemLp (fun x : ℝ ↦ x ^ k) ((2 * m : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
    refine (integrable_norm_rpow_iff (continuous_pow k).aestronglyMeasurable
      h2m_ne_zero h2m_ne_top).mp ?_
    have hrew : (fun x : ℝ ↦ ‖x ^ k‖ ^ ((2 * m : ℕ) : ℝ≥0∞).toReal) =
        fun x : ℝ ↦ x ^ (k * (2 * m)) := by
      ext x
      rw [ENNReal.toReal_natCast, Real.rpow_natCast, norm_pow, Real.norm_eq_abs, ← pow_mul,
        show k * (2 * m) = 2 * (k * m) by ring, pow_mul, sq_abs, ← pow_mul]
    rw [hrew]
    exact TauCeti.integrable_pow_gaussianReal 0 1 (k * (2 * m))
  exact hmem2m.mono_exponent hp_le

private lemma memLp_aeval_hermite_gaussianReal (q : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (fun x : ℝ ↦ aeval x (hermite q)) (ENNReal.ofReal p) (gaussianReal 0 1) := by
  have hrew : (fun x : ℝ ↦ aeval x (hermite q)) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range ((hermite q).natDegree + 1),
        (((hermite q).coeff k : ℤ) : ℝ) * x ^ k := by
    ext x
    rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zsmul_eq_mul]
  rw [hrew]
  refine memLp_finsetSum _ fun k _ ↦ ?_
  exact (memLp_pow_gaussianReal k hp).const_mul _

private lemma integrable_aeval_hermite_shift_stdGaussian {σ : Type*} [Fintype σ]
    {v : EuclideanSpace ℝ σ} (hv : ‖v‖ = 1) (q : ℕ) (t : ℝ) (x : EuclideanSpace ℝ σ) :
    Integrable (fun y : EuclideanSpace ℝ σ ↦
        aeval (inner ℝ v (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y))
          (hermite q))
      (stdGaussian (EuclideanSpace ℝ σ)) := by
  have hlaw_raw := (isIsonormalProcess_stdGaussian (EuclideanSpace ℝ σ)).hasLaw v
  have hv_nn : ‖v‖₊ ^ 2 = 1 := by
    ext
    simp [hv]
  have hlaw : HasLaw (fun y : EuclideanSpace ℝ σ ↦ inner ℝ v y) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ σ)) := by
    simpa only [stdGaussianLinearObservable_def, hv_nn] using hlaw_raw
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ σ ↦ inner ℝ v y)
      (stdGaussian (EuclideanSpace ℝ σ)) (gaussianReal 0 1) :=
    ⟨(continuous_const.inner continuous_id).measurable, hlaw.map_eq⟩
  let a : ℝ := Real.exp (-t) * inner ℝ v x
  let b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  let P : ℝ[X] := (TauCeti.hermiteℝ q).comp (Polynomial.C a + Polynomial.C b * Polynomial.X)
  have hint1 : Integrable (fun u : ℝ ↦ P.eval u) (gaussianReal 0 1) :=
    TauCeti.integrable_eval_of_forall_integrable_pow
      (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k) P
  have hint2 := hmp.integrable_comp_of_integrable hint1
  refine hint2.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [Function.comp_apply, P, a, b, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, TauCeti.eval_hermiteℝ,
    inner_add_right, real_inner_smul_right]

private lemma eLpNorm_eq_ofReal_rpow_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) μ) :
    eLpNorm f (ENNReal.ofReal r) μ = ENNReal.ofReal ((∫ x, |f x| ^ r ∂μ) ^ (1 / r)) := by
  have hr_ne_zero : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_ne_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne_zero hr_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le]
  have hint : Integrable (fun x ↦ |f x| ^ r) μ := by
    simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using
      hf.integrable_norm_rpow hr_ne_zero hr_ne_top
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ r ∂μ = ENNReal.ofReal (∫ x, |f x| ^ r ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) r)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) r) (by positivity)]

private lemma exists_fin_rep_of_mem_span_hermite {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {q : ℕ} {G : Lp ℝ 2 P}
    (hG : G ∈ Submodule.span ℝ { X : Lp ℝ 2 P |
      ∃ h : H, ‖h‖ = 1 ∧ ⇑X =ᵐ[P] fun ω ↦ aeval (W h ω) (hermite q) }) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (h : Fin n → H),
      (∀ k, ‖h k‖ = 1) ∧
      ⇑G =ᵐ[P] fun ω ↦ ∑ k : Fin n, c k * aeval (W (h k) ω) (hermite q) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hG
  · rintro X ⟨h₀, hh₀, hX⟩
    refine ⟨1, fun _ ↦ 1, fun _ ↦ h₀, fun _ ↦ hh₀, ?_⟩
    exact hX.mono fun ω hω ↦ by simp [hω]
  · refine ⟨0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, ?_⟩
    exact (Lp.coeFn_zero ℝ 2 P).mono fun ω hω ↦ by simpa using hω
  · rintro X Y _ _ ⟨n₁, c₁, h₁, hh₁, hX⟩ ⟨n₂, c₂, h₂, hh₂, hY⟩
    refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append h₁ h₂, ?_, ?_⟩
    · intro k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simpa only [Fin.append_left] using hh₁ i
      · simpa only [Fin.append_right] using hh₂ j
    · filter_upwards [Lp.coeFn_add X Y, hX, hY] with ω hadd hXω hYω
      rw [hadd, Pi.add_apply, hXω, hYω, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left]
      · refine Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_right]
  · rintro a X _ ⟨n, c, h, hh, hX⟩
    refine ⟨n, fun k ↦ a * c k, h, hh, ?_⟩
    filter_upwards [Lp.coeFn_smul a X, hX] with ω hsmul hXω
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hXω, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma stdGaussianMehler_sum_hermite_inner {σ : Type*} [Fintype σ] {n : ℕ}
    (c : Fin n → ℝ) (v : Fin n → EuclideanSpace ℝ σ) (hv : ∀ k, ‖v k‖ = 1)
    (q : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ σ) :
    stdGaussianMehler t
        (fun z : EuclideanSpace ℝ σ ↦ ∑ k : Fin n, c k * aeval (inner ℝ (v k) z) (hermite q)) x =
      Real.exp (-(q : ℝ) * t) * ∑ k : Fin n, c k * aeval (inner ℝ (v k) x) (hermite q) := by
  have hsum : ∀ s : Finset (Fin n),
      stdGaussianMehler t
          (fun z : EuclideanSpace ℝ σ ↦ ∑ k ∈ s, c k * aeval (inner ℝ (v k) z) (hermite q)) x =
        Real.exp (-(q : ℝ) * t) * ∑ k ∈ s, c k * aeval (inner ℝ (v k) x) (hermite q) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have hpt : (fun z : EuclideanSpace ℝ σ ↦
          ∑ j ∈ insert k s, c j * aeval (inner ℝ (v j) z) (hermite q)) =
          fun z ↦ (c k * aeval (inner ℝ (v k) z) (hermite q)) +
            ∑ j ∈ s, c j * aeval (inner ℝ (v j) z) (hermite q) := by
        ext z
        exact Finset.sum_insert hk
      have hint1 : Integrable (fun y : EuclideanSpace ℝ σ ↦
          c k * aeval (inner ℝ (v k)
            (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)) (hermite q))
          (stdGaussian (EuclideanSpace ℝ σ)) :=
        (integrable_aeval_hermite_shift_stdGaussian (hv k) q t x).const_mul (c k)
      have hint2 : Integrable (fun y : EuclideanSpace ℝ σ ↦
          ∑ j ∈ s, c j * aeval (inner ℝ (v j)
            (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)) (hermite q))
          (stdGaussian (EuclideanSpace ℝ σ)) :=
        integrable_finsetSum s fun j _ ↦
          (integrable_aeval_hermite_shift_stdGaussian (hv j) q t x).const_mul (c j)
      rw [hpt, stdGaussianMehler_add t x hint1 hint2, stdGaussianMehler_const_mul,
        stdGaussianMehler_aeval_hermite_inner (hv k) q ht x, ih, Finset.sum_insert hk]
      ring
  exact hsum Finset.univ

/-- Nelson's hypercontractive `L^p` bound on the algebraic linear span of the `q`-th Hermite
generators `{ H_q(W h) : ‖h‖ = 1 }` of an isonormal Gaussian process `W`. -/
theorem eLpNorm_le_of_mem_span_hermite_isonormal {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P) {q : ℕ}
    {G : Lp ℝ 2 P}
    (hG : G ∈ Submodule.span ℝ { X : Lp ℝ 2 P |
      ∃ h : H, ‖h‖ = 1 ∧ ⇑X =ᵐ[P] fun ω ↦ aeval (W h ω) (hermite q) })
    {p : ℝ} (hp : 2 ≤ p) :
    MemLp G (ENNReal.ofReal p) P ∧
      eLpNorm G (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((p - 1) ^ ((q : ℝ) / 2)) * eLpNorm G 2 P := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have h1 : ENNReal.ofReal (((2 : ℝ) - 1) ^ ((q : ℝ) / 2)) = 1 := by norm_num
    rw [h2, h1, one_mul]
    exact ⟨Lp.memLp G, le_rfl⟩
  · have hp_pos : 0 < p := by linarith
    have hp1_gt : 1 < p - 1 := by linarith
    have hp1_pos : 0 < p - 1 := by linarith
    obtain ⟨n, c, h, hh, hG_ae⟩ := exists_fin_rep_of_mem_span_hermite hG
    let V : Submodule ℝ H := Submodule.span ℝ (Set.range h)
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range h)
    let m : ℕ := Module.finrank ℝ V
    let b : OrthonormalBasis (Fin m) ℝ V := stdOrthonormalBasis ℝ V
    let e : Fin m → H := fun i ↦ (b i : H)
    have he : Orthonormal ℝ e := by
      refine orthonormal_iff_ite.mpr fun i j ↦ ?_
      simpa only [e, Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal i j
    let hV : Fin n → V := fun k ↦ ⟨h k, Submodule.subset_span ⟨k, rfl⟩⟩
    let v : Fin n → EuclideanSpace ℝ (Fin m) := fun k ↦ b.repr (hV k)
    have hv_norm : ∀ k, ‖v k‖ = 1 := fun k ↦ by
      dsimp only [v]
      rw [b.repr.norm_map]
      exact hh k
    have hh_eq : ∀ k, h k = ∑ i : Fin m, (v k).ofLp i • e i := fun k ↦ by
      have hrepr : ∑ i : Fin m, (v k).ofLp i • b i = hV k := b.sum_repr (hV k)
      exact (congrArg (fun u : V ↦ (u : H)) hrepr).symm.trans (by simp [e])
    let Q : MvPolynomial (Fin m) ℝ :=
      ∑ k : Fin n, MvPolynomial.C (c k) *
        Polynomial.aeval (∑ i : Fin m, MvPolynomial.C ((v k).ofLp i) * MvPolynomial.X i)
          (hermite q)
    have hQ_eval : ∀ x : Fin m → ℝ,
        MvPolynomial.eval x Q =
          ∑ k : Fin n, c k * aeval (∑ i : Fin m, (v k).ofLp i * x i) (hermite q) := fun x ↦ by
      dsimp only [Q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, MvPolynomial.eval_C]
      congr 1
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      · exact RingHom.ext_int _ _
      · simp
    have hQ_euclid : ∀ z : EuclideanSpace ℝ (Fin m),
        MvPolynomial.eval z.ofLp Q =
          ∑ k : Fin n, c k * aeval (inner ℝ (v k) z) (hermite q) := fun z ↦ by
      rw [hQ_eval]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hinner : ∑ i : Fin m, (v k).ofLp i * z.ofLp i = inner ℝ (v k) z := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      rw [hinner]
    let Φ : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ WithLp.toLp 2 (fun i : Fin m ↦ W (e i) ω)
    have hmp_toLp : MeasurePreserving (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
        (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))
        (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
      ⟨WithLp.measurable_toLp 2 (Fin m → ℝ), map_pi_eq_stdGaussian⟩
    have hmp_Φ : MeasurePreserving Φ P (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
      hmp_toLp.comp (hW.measurePreserving_orthonormal_pi he)
    have hG_comp : ⇑G =ᵐ[P]
      (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval z.ofLp Q) ∘ Φ := by
      refine hG_ae.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Function.comp_apply, Φ]
      rw [hQ_eval]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hWk : W (h k) ω = ∑ i : Fin m, (v k).ofLp i * W (e i) ω := by
        conv_lhs => rw [hh_eq k]
        simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
      rw [hWk]
    have hmem_Q : ∀ r : ℝ, 1 ≤ r →
        MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval z.ofLp Q)
          (ENNReal.ofReal r) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
      intro r hr
      have hrew : (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval z.ofLp Q) =
          fun z ↦ ∑ k : Fin n, c k * aeval (inner ℝ (v k) z) (hermite q) := funext hQ_euclid
      rw [hrew]
      refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
      have hlaw_raw := (isIsonormalProcess_stdGaussian (EuclideanSpace ℝ (Fin m))).hasLaw (v k)
      have hvk_nn : ‖v k‖₊ ^ 2 = 1 := by
        ext
        simp [hv_norm k]
      have hlaw_k : HasLaw (fun z : EuclideanSpace ℝ (Fin m) ↦ inner ℝ (v k) z) (gaussianReal 0 1)
          (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
        simpa only [stdGaussianLinearObservable_def, hvk_nn] using hlaw_raw
      have hmp_k : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin m) ↦ inner ℝ (v k) z)
          (stdGaussian (EuclideanSpace ℝ (Fin m))) (gaussianReal 0 1) :=
        ⟨(continuous_const.inner continuous_id).measurable, hlaw_k.map_eq⟩
      exact ((memLp_aeval_hermite_gaussianReal q hr).comp_measurePreserving hmp_k).const_mul (c k)
    have hmem_Qp : MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval z.ofLp Q)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ (Fin m))) := hmem_Q p (by linarith)
    have hmem_Q2 : MemLp (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval z.ofLp Q)
        (ENNReal.ofReal 2) (stdGaussian (EuclideanSpace ℝ (Fin m))) := hmem_Q 2 (by norm_num)
    have hmem_Gp : MemLp G (ENNReal.ofReal p) P :=
      (hmem_Qp.comp_measurePreserving hmp_Φ).ae_eq hG_comp.symm
    refine ⟨hmem_Gp, ?_⟩
    set t : ℝ := (1 / 2 : ℝ) * Real.log (p - 1)
    have ht : 0 ≤ t := mul_nonneg (by positivity) (Real.log_pos hp1_gt).le
    have hcond : Real.exp (-t) ≤ Real.sqrt ((2 - 1 : ℝ) / (p - 1)) := by
      have hrw : -t = Real.log ((p - 1) ^ (-(1 / 2 : ℝ))) := by
        rw [Real.log_rpow hp1_pos]
        dsimp only [t]
        ring
      rw [hrw, Real.exp_log (Real.rpow_pos_of_pos hp1_pos _), Real.sqrt_div (by positivity),
        show (2 - 1 : ℝ) = 1 by norm_num, Real.sqrt_one, one_div, Real.sqrt_eq_rpow,
        Real.rpow_neg hp1_pos.le]
      norm_num
    have hhyper := hypercontractivity_stdGaussian_mvPolynomial (σ := Fin m)
      one_lt_two hp ht hcond Q
    have hmehler_Q : ∀ x : EuclideanSpace ℝ (Fin m),
        stdGaussianMehler t (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval z.ofLp Q) x =
          Real.exp (-(q : ℝ) * t) * MvPolynomial.eval x.ofLp Q := fun x ↦ by
      have hfn : (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval z.ofLp Q) =
          fun z ↦ ∑ k : Fin n, c k * aeval (inner ℝ (v k) z) (hermite q) := funext hQ_euclid
      rw [hfn, stdGaussianMehler_sum_hermite_inner c v hv_norm q ht x, ← hQ_euclid x]
    have hLHS_eq :
        (∫ x : EuclideanSpace ℝ (Fin m),
          |stdGaussianMehler t (fun z : EuclideanSpace ℝ (Fin m) ↦
              MvPolynomial.eval z.ofLp Q) x| ^ p
            ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / p) =
        Real.exp (-(q : ℝ) * t) *
          (∫ x : EuclideanSpace ℝ (Fin m), |MvPolynomial.eval x.ofLp Q| ^ p
            ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / p) := by
      have hcongr : (∫ x : EuclideanSpace ℝ (Fin m),
          |stdGaussianMehler t (fun z : EuclideanSpace ℝ (Fin m) ↦
              MvPolynomial.eval z.ofLp Q) x| ^ p
            ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
          Real.exp (-(q : ℝ) * t) ^ p *
            ∫ x : EuclideanSpace ℝ (Fin m), |MvPolynomial.eval x.ofLp Q| ^ p
              ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [hmehler_Q x, abs_mul, abs_of_pos (Real.exp_pos _),
          Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _)]
      rw [hcongr, Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos _).le _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    rw [hLHS_eq] at hhyper
    have hreal_bound :
        (∫ x : EuclideanSpace ℝ (Fin m), |MvPolynomial.eval x.ofLp Q| ^ p
          ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / p) ≤
        (p - 1) ^ ((q : ℝ) / 2) *
          (∫ x : EuclideanSpace ℝ (Fin m), |MvPolynomial.eval x.ofLp Q| ^ (2 : ℝ)
            ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / (2 : ℝ)) := by
      have hexp_inv : Real.exp ((q : ℝ) * t) = (p - 1) ^ ((q : ℝ) / 2) := by
        rw [Real.rpow_def_of_pos hp1_pos]
        congr 1
        dsimp only [t]
        ring
      have hmul := mul_le_mul_of_nonneg_left hhyper (Real.exp_pos ((q : ℝ) * t)).le
      rw [← mul_assoc, ← Real.exp_add, show (q : ℝ) * t + -(q : ℝ) * t = 0 by ring,
        Real.exp_zero, one_mul, hexp_inv] at hmul
      exact hmul
    have heLp_p : eLpNorm G (ENNReal.ofReal p) P =
        ENNReal.ofReal ((∫ x : EuclideanSpace ℝ (Fin m), |MvPolynomial.eval x.ofLp Q| ^ p
          ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / p)) := by
      rw [eLpNorm_congr_ae hG_comp,
        eLpNorm_comp_measurePreserving (g := fun z : EuclideanSpace ℝ (Fin m) ↦
          MvPolynomial.eval z.ofLp Q) hmem_Qp.aestronglyMeasurable hmp_Φ,
        eLpNorm_eq_ofReal_rpow_integral hp_pos hmem_Qp]
    have heLp_2 : eLpNorm G 2 P =
        ENNReal.ofReal ((∫ x : EuclideanSpace ℝ (Fin m), |MvPolynomial.eval x.ofLp Q| ^ (2 : ℝ)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / (2 : ℝ))) := by
      rw [eLpNorm_congr_ae hG_comp,
        eLpNorm_comp_measurePreserving (g := fun z : EuclideanSpace ℝ (Fin m) ↦
          MvPolynomial.eval z.ofLp Q) hmem_Q2.aestronglyMeasurable hmp_Φ]
      simpa only [ENNReal.ofReal_ofNat] using
        eLpNorm_eq_ofReal_rpow_integral (by norm_num : (0 : ℝ) < 2) hmem_Q2
    rw [heLp_p, heLp_2, ← ENNReal.ofReal_mul (Real.rpow_nonneg hp1_pos.le _)]
    exact ENNReal.ofReal_le_ofReal hreal_bound

end SpanHypercontractivity

section ChaosHypercontractivity

/-- **Nelson's Wiener-chaos hypercontractivity** on an arbitrary isonormal Gaussian process:
for every `F ∈ isonormalWienerChaos W P q` and every `p ≥ 2`, `F` belongs to `L^p(P)` and
satisfies `‖F‖_{L^p} ≤ (p - 1)^{q/2} ‖F‖_{L²}`. -/
theorem isonormalWienerChaos_eLpNorm_le {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P) {q : ℕ}
    {F : Lp ℝ 2 P} (hF : F ∈ isonormalWienerChaos W P q) {p : ℝ} (hp : 2 ≤ p) :
    MemLp F (ENNReal.ofReal p) P ∧
      eLpNorm F (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((p - 1) ^ ((q : ℝ) / 2)) * eLpNorm F 2 P := by
  have hp_pos : 0 < p := by linarith
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let S : Submodule ℝ (Lp ℝ 2 P) := Submodule.span ℝ { X : Lp ℝ 2 P |
    ∃ h : H, ‖h‖ = 1 ∧ ⇑X =ᵐ[P] fun ω ↦ aeval (W h ω) (hermite q) }
  have hF_cl : F ∈ closure (S : Set (Lp ℝ 2 P)) := by
    rw [isonormalWienerChaos_def] at hF
    exact hF
  obtain ⟨Gn, hGn_mem, hGn_tend⟩ := mem_closure_iff_seq_limit.mp hF_cl
  have hGn_eLp : Tendsto (fun n ↦ eLpNorm (⇑(Gn n) - ⇑F) 2 P) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' Gn F).mp hGn_tend
  have hmeas : TendstoInMeasure P (fun n ↦ (Gn n : Ω → ℝ)) atTop (F : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hGn_eLp
  obtain ⟨ns, hns_mono, hae⟩ := hmeas.exists_seq_tendsto_ae
  set C : ℝ≥0∞ := ENNReal.ofReal ((p - 1) ^ ((q : ℝ) / 2))
  have hlint_le : ∫⁻ ω, ‖F ω‖ₑ ^ p ∂P ≤ (C * eLpNorm F 2 P) ^ p := by
    have hae_liminf : (fun ω ↦ ‖F ω‖ₑ ^ p) =ᵐ[P]
        fun ω ↦ Filter.liminf (fun k ↦ ‖Gn (ns k) ω‖ₑ ^ p) atTop := by
      refine hae.mono fun ω hω ↦ ?_
      have hcont : Continuous (fun r : ℝ ↦ ‖r‖ₑ ^ p) :=
        (ENNReal.continuous_rpow_const).comp continuous_eNorm
      exact ((hcont.tendsto (F ω)).comp hω).liminf_eq.symm
    have hfatou : ∫⁻ ω, ‖F ω‖ₑ ^ p ∂P ≤
        Filter.liminf (fun k ↦ ∫⁻ ω, ‖Gn (ns k) ω‖ₑ ^ p ∂P) atTop := by
      rw [lintegral_congr_ae hae_liminf]
      exact lintegral_liminf_le' fun k ↦
        ((Lp.memLp (Gn (ns k))).aestronglyMeasurable.eNorm.pow_const p)
    have hstep : ∀ k, ∫⁻ ω, ‖Gn (ns k) ω‖ₑ ^ p ∂P ≤ (C * eLpNorm (Gn (ns k)) 2 P) ^ p := by
      intro k
      have hbound := (eLpNorm_le_of_mem_span_hermite_isonormal hW (hGn_mem (ns k)) hp).2
      have hpow := ENNReal.rpow_le_rpow hbound hp_pos.le
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
          (Lp.memLp (Gn (ns k))).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
      exact hpow
    have hnorm_tend : Tendsto (fun k ↦ eLpNorm (Gn (ns k)) 2 P) atTop (𝓝 (eLpNorm F 2 P)) := by
      have hsub : Tendsto (fun k ↦ Gn (ns k)) atTop (𝓝 F) :=
        hGn_tend.comp hns_mono.tendsto_atTop
      have hnorm : Tendsto (fun k ↦ ‖Gn (ns k)‖) atTop (𝓝 ‖F‖) :=
        (continuous_norm.tendsto F).comp hsub
      have hofReal : Tendsto (fun k ↦ ENNReal.ofReal ‖Gn (ns k)‖) atTop (𝓝 (ENNReal.ofReal ‖F‖)) :=
        (ENNReal.continuous_ofReal.tendsto ‖F‖).comp hnorm
      have heq : ∀ X : Lp ℝ 2 P, ENNReal.ofReal ‖X‖ = eLpNorm X 2 P := fun X ↦ by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp X).eLpNorm_ne_top]
      simpa only [heq] using hofReal
    have hrhs_tend : Tendsto (fun k ↦ (C * eLpNorm (Gn (ns k)) 2 P) ^ p) atTop
        (𝓝 ((C * eLpNorm F 2 P) ^ p)) := by
      have hmul : Tendsto (fun k ↦ C * eLpNorm (Gn (ns k)) 2 P) atTop
          (𝓝 (C * eLpNorm F 2 P)) :=
        ENNReal.Tendsto.const_mul hnorm_tend (Or.inr ENNReal.ofReal_ne_top)
      exact (ENNReal.continuous_rpow_const.tendsto _).comp hmul
    refine hfatou.trans ?_
    have hliminf_le : Filter.liminf (fun k ↦ ∫⁻ ω, ‖Gn (ns k) ω‖ₑ ^ p ∂P) atTop ≤
        Filter.liminf (fun k ↦ (C * eLpNorm (Gn (ns k)) 2 P) ^ p) atTop :=
      Filter.liminf_le_liminf (Filter.Eventually.of_forall hstep)
    exact hliminf_le.trans_eq hrhs_tend.liminf_eq
  have heLp_le : eLpNorm F (ENNReal.ofReal p) P ≤ C * eLpNorm F 2 P := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
        (Lp.memLp F).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
    have h := ENNReal.rpow_le_rpow hlint_le (by positivity : (0 : ℝ) ≤ 1 / p)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at h
  have hlt_top : eLpNorm F (ENNReal.ofReal p) P < ∞ :=
    lt_of_le_of_lt heLp_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp F).eLpNorm_lt_top)
  exact ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp_pos)).2 hlt_top, heLp_le⟩

private lemma integral_pow_four_eq_norm_toLp_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Lp ℝ 2 P} (hX4 : MemLp X 4 P) :
    ∫ ω, X ω ^ 4 ∂P = ‖hX4.toLp X‖ ^ 4 := by
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  have hmem : MemLp X (ENNReal.ofReal 4) P := h4 ▸ hX4
  have heq := eLpNorm_eq_ofReal_rpow_integral (by norm_num : (0 : ℝ) < 4) hmem
  have hnorm : ‖hX4.toLp X‖ = (∫ ω, |X ω| ^ (4 : ℝ) ∂P) ^ (1 / (4 : ℝ)) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hX4.coeFn_toLp, h4, heq,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)]
  rw [hnorm]
  have hnn : 0 ≤ ∫ ω, |X ω| ^ (4 : ℝ) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn,
    show (1 / (4 : ℝ)) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

/-- Convergence in `L²(P)` inside a fixed Wiener chaos `isonormalWienerChaos W P q` implies
convergence of fourth moments `∫ ω, Gn n ω ^ 4 ∂P → ∫ ω, F ω ^ 4 ∂P`. -/
theorem tendsto_integral_pow_four_of_tendsto_isonormalWienerChaos {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P) {q : ℕ}
    {Gn : ℕ → Lp ℝ 2 P} {F : Lp ℝ 2 P}
    (hGn : ∀ n, Gn n ∈ isonormalWienerChaos W P q) (hF : F ∈ isonormalWienerChaos W P q)
    (htend : Tendsto Gn atTop (𝓝 F)) :
    Tendsto (fun n ↦ ∫ ω, Gn n ω ^ 4 ∂P) atTop (𝓝 (∫ ω, F ω ^ 4 ∂P)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have h4_eq : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  have hGn4 : ∀ n, MemLp (Gn n) 4 P := fun n ↦
    h4_eq ▸ (isonormalWienerChaos_eLpNorm_le hW (hGn n) (by norm_num : (2 : ℝ) ≤ 4)).1
  have hF4 : MemLp F 4 P :=
    h4_eq ▸ (isonormalWienerChaos_eLpNorm_le hW hF (by norm_num : (2 : ℝ) ≤ 4)).1
  let Yn : ℕ → Lp ℝ 4 P := fun n ↦ (hGn4 n).toLp (Gn n)
  let Y : Lp ℝ 4 P := hF4.toLp F
  have hYn_tend : Tendsto Yn atTop (𝓝 Y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C : ℝ := ((4 : ℝ) - 1) ^ ((q : ℝ) / 2)
    have hC_nn : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
    have hbound : ∀ n, ‖Yn n - Y‖ ≤ C * ‖Gn n - F‖ := by
      intro n
      have hdiff_mem : Gn n - F ∈ isonormalWienerChaos W P q :=
        (isonormalWienerChaos W P q).sub_mem (hGn n) hF
      have hhyper := (isonormalWienerChaos_eLpNorm_le hW hdiff_mem
        (by norm_num : (2 : ℝ) ≤ 4)).2
      rw [h4_eq] at hhyper
      have hdiff_ae : ⇑(Yn n - Y) =ᵐ[P] ⇑(Gn n - F) := by
        filter_upwards [Lp.coeFn_sub (Yn n) Y, (hGn4 n).coeFn_toLp, hF4.coeFn_toLp,
          Lp.coeFn_sub (Gn n) F] with ω hsub1 h1 h2 hsub2
        rw [hsub1, hsub2, Pi.sub_apply, Pi.sub_apply, h1, h2]
      rw [Lp.norm_def, eLpNorm_congr_ae hdiff_ae]
      have hfin : ENNReal.ofReal C * eLpNorm (Gn n - F) 2 P ≠ ∞ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp (Gn n - F)).eLpNorm_lt_top).ne
      have htoReal := ENNReal.toReal_mono hfin hhyper
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn, ← Lp.norm_def] at htoReal
      exact htoReal
    have hrhs_tend : Tendsto (fun n ↦ C * ‖Gn n - F‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ ‖Gn n - F‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp htend
      simpa only [mul_zero] using h0.const_mul C
    exact squeeze_zero (fun n ↦ norm_nonneg _) hbound hrhs_tend
  have hpow_tend : Tendsto (fun n ↦ ‖Yn n‖ ^ 4) atTop (𝓝 (‖Y‖ ^ 4)) :=
    ((continuous_norm.pow 4).tendsto Y).comp hYn_tend
  simpa only [integral_pow_four_eq_norm_toLp_pow_four (hGn4 _),
    integral_pow_four_eq_norm_toLp_pow_four hF4] using hpow_tend

end ChaosHypercontractivity

end GaussianFourthMoment

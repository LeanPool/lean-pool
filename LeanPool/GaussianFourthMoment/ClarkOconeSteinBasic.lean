/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/ClarkOconeStein/Basic.lean
-/

public import LeanPool.GaussianFourthMoment.DerivativeSkorokhod
public import LeanPool.GaussianFourthMoment.WienerChaos

import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# The pseudo-inverse Ornstein–Uhlenbeck operator, the Stein weight and prefix projections

On a finite product `γ^ι` of standard Gaussian measures, this file defines the pseudo-inverse of the
Ornstein–Uhlenbeck operator and the Malliavin–Stein weight. On `Fin d → ℝ`, it also defines the
conditional expectation given the first `k` coordinates and proves its basic properties.

## Main declarations

* `ProbabilityTheory.pseudoInvOU`, `ProbabilityTheory.gaussianHermitePiBasis_repr_pseudoInvOU`: the
  operator that divides each Hermite coefficient by its degree and sends constants to `0`.
* `ProbabilityTheory.malliavinSteinWeight`: the weight `∑ i, (D F)_i * (D (pseudoInvOU F))_i`.
* `ProbabilityTheory.coordPrefixSplice`, `ProbabilityTheory.coordPrefixProj`,
  `ProbabilityTheory.coordMartingaleInc`: the point with first `k` coordinates from `x` and the
  others from `y`, the conditional expectation given the first `k` coordinates, and its increments
  in `k`.
* `ProbabilityTheory.continuous_coordPrefixProj_of_cont_poly`,
  `ProbabilityTheory.hasPolynomialGrowth_coordPrefixProj`: continuity and polynomial growth of the
  conditional expectation.
* `ProbabilityTheory.coordPrefixProj_zero`, `ProbabilityTheory.coordPrefixProj_of_le`,
  `ProbabilityTheory.coordPrefixProj_congr_prefix`: the cases `k = 0` and `d ≤ k`, and dependence on
  the first `k` coordinates only.
* `ProbabilityTheory.integrable_coordPrefixProj`, `ProbabilityTheory.integral_coordPrefixProj`,
  `ProbabilityTheory.memLp_two_coordPrefixProj`: integrability, mean and square-integrability.
* `ProbabilityTheory.coordPrefixProj_coordPrefixProj`,
  `ProbabilityTheory.integral_coordPrefixProj_mul_eq`: the tower property and the symmetry of the
  projection.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology lp

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

/-! ### 1. Pseudo-Inverse Ornstein–Uhlenbeck Operator, Stein Weight, and Prefix Projections -/

section Definitions

private lemma abs_pseudoInvOUMultiplier_le_one {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    |if multiIndexDeg a = 0 then (0 : ℝ) else (multiIndexDeg a : ℝ)⁻¹| ≤ 1 := by
  split_ifs with h0
  · simp
  · have hpos : (1 : ℝ) ≤ (multiIndexDeg a : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hpos

/-- Spectral **pseudo-inverse Ornstein–Uhlenbeck operator** `K_OU = (-L)⁻¹` on `L²(γ^ι)`,
annihilating the zeroth chaos (`|a| = 0`) and multiplying each Hermite mode `Ψ_a` (`|a| ≥ 1`) by
`(|a| : ℝ)⁻¹`. -/
def pseudoInvOU (ι : Type*) [Fintype ι] : Lp ℝ 2 γ^[ι] →L[ℝ] Lp ℝ 2 γ^[ι] :=
  let m : (ι → ℕ) → ℝ := fun a ↦ if multiIndexDeg a = 0 then 0 else (multiIndexDeg a : ℝ)⁻¹
  let mulCLM : ℓ²(ι → ℕ, ℝ) →L[ℝ] ℓ²(ι → ℕ, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨fun a ↦ m a * f a, (lp.memℓp f).mono' fun a ↦ by
          change ‖m a * f a‖ ≤ ‖f a‖; rw [norm_mul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (abs_pseudoInvOUMultiplier_le_one a)
            (norm_nonneg _)).trans_eq (one_mul _)⟩
        map_add' := fun f g ↦ by ext a; exact mul_add (m a) (f a) (g a)
        map_smul' := fun c f ↦ by ext a; simp [mul_left_comm] }
      1 fun f ↦ by
        rw [one_mul]; refine lp.norm_mono two_ne_zero fun a ↦ ?_
        change ‖m a * f a‖ ≤ ‖f a‖; rw [norm_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (abs_pseudoInvOUMultiplier_le_one a)
          (norm_nonneg _)).trans_eq (one_mul _)
  (TauCeti.gaussianHermitePiBasis ℝ ι).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (mulCLM.comp
      (TauCeti.gaussianHermitePiBasis ℝ ι).repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Multivariate Hermite coordinates of `pseudoInvOU ι F`. -/
@[simp, grind =]
theorem gaussianHermitePiBasis_repr_pseudoInvOU {ι : Type*} [Fintype ι]
    (F : Lp ℝ 2 γ^[ι]) (a : ι → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr (pseudoInvOU ι F) a =
      if multiIndexDeg a = 0 then 0
      else (multiIndexDeg a : ℝ)⁻¹ * (TauCeti.gaussianHermitePiBasis ℝ ι).repr F a := by
  let b := TauCeti.gaussianHermitePiBasis ℝ ι
  have hsymm : ∀ g : ℓ²(ι → ℕ, ℝ),
      b.repr (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap g) = g :=
    fun g ↦ b.repr.apply_symm_apply g
  dsimp only [pseudoInvOU, ContinuousLinearMap.comp_apply]; rw [hsymm]
  change (if multiIndexDeg a = 0 then (0 : ℝ) else (multiIndexDeg a : ℝ)⁻¹) * b.repr F a = _
  split_ifs with h0
  · exact zero_mul _
  · rfl

/-- Coordinate prefix splice `(x_{<k}, y_{≥k})` on `Fin d → ℝ`, taking `x j` for `(j : ℕ) < k` and
`y j` for `k ≤ (j : ℕ)`. -/
def coordPrefixSplice {d : ℕ} (k : ℕ) (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ if (j : ℕ) < k then x j else y j

/-- Coordinatewise evaluation of `coordPrefixSplice`. -/
@[simp, grind =]
lemma coordPrefixSplice_apply {d : ℕ} (k : ℕ) (x y : Fin d → ℝ) (j : Fin d) :
    coordPrefixSplice k x y j = if (j : ℕ) < k then x j else y j := rfl

/-- Coordinate prefix conditional expectation `(P_k F)(x) = ∫ F(x_{<k}, y_{≥k}) dγ^d(y)` on
`(Fin d → ℝ, γ^d)`. -/
def coordPrefixProj {d : ℕ} (k : ℕ) (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ y, F (coordPrefixSplice k x y) ∂γ^[Fin d]

/-- Pointwise evaluation of `coordPrefixProj`. -/
@[simp, grind =]
lemma coordPrefixProj_apply {d : ℕ} (k : ℕ) (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordPrefixProj k F x = ∫ y, F (coordPrefixSplice k x y) ∂γ^[Fin d] := rfl

/-- Coordinate martingale difference increment `(Δ_k F)(x) = (P_{k+1} F)(x) - (P_k F)(x)`. -/
def coordMartingaleInc {d : ℕ} (k : ℕ) (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  coordPrefixProj (k + 1) F x - coordPrefixProj k F x

/-- Pointwise evaluation of `coordMartingaleInc`. -/
@[simp, grind =]
lemma coordMartingaleInc_apply {d : ℕ} (k : ℕ) (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordMartingaleInc k F x = coordPrefixProj (k + 1) F x - coordPrefixProj k F x := rfl

/-- **Malliavin–Stein weight** `W_F(x) = ∑ i, (D F)_i(x) (D K_OU F)_i(x)` on `(ι → ℝ, γ^ι)`. -/
def malliavinSteinWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Lp ℝ 2 γ^[ι]) : (ι → ℝ) → ℝ :=
  fun x ↦ ∑ i : ι, malliavinDeriv F i x * malliavinDeriv (pseudoInvOU ι F) i x

/-- Pointwise evaluation of `malliavinSteinWeight`. -/
@[simp, grind =]
lemma malliavinSteinWeight_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Lp ℝ 2 γ^[ι]) (x : ι → ℝ) :
    malliavinSteinWeight F x =
      ∑ i : ι, malliavinDeriv F i x * malliavinDeriv (pseudoInvOU ι F) i x := rfl

end Definitions

/-! ### 2. Regularity, Integrability, Tower Laws, and Projection Pairing for `coordPrefixProj` -/

section PrefixProjection

private lemma measurePreserving_coordPrefixSplice {d : ℕ} (k : ℕ) :
    MeasurePreserving
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ coordPrefixSplice k p.1 p.2)
      (γ^[Fin d].prod γ^[Fin d]) γ^[Fin d] := by
  let p : Fin d → Prop := fun j ↦ (j : ℕ) < k
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) p
  have he := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin d ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) p
  have hfst : MeasurePreserving (fun q : ((Subtype p → ℝ) × ({i // ¬p i} → ℝ)) ↦ q.1)
      ((Measure.pi fun _ : Subtype p ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : {i // ¬p i} ↦ gaussianReal 0 1))
      (Measure.pi fun _ : Subtype p ↦ gaussianReal 0 1) := measurePreserving_fst
  have hsnd : MeasurePreserving (fun q : ((Subtype p → ℝ) × ({i // ¬p i} → ℝ)) ↦ q.2)
      ((Measure.pi fun _ : Subtype p ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : {i // ¬p i} ↦ gaussianReal 0 1))
      (Measure.pi fun _ : {i // ¬p i} ↦ gaussianReal 0 1) := measurePreserving_snd
  have hcomp : MeasurePreserving
      (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ e.symm ((e q.1).1, (e q.2).2))
      (γ^[Fin d].prod γ^[Fin d]) γ^[Fin d] :=
    he.symm.comp ((hfst.prod hsnd).comp (he.prod he))
  have heq : (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ coordPrefixSplice k q.1 q.2) =
      fun q ↦ e.symm ((e q.1).1, (e q.2).2) := by
    ext ⟨x, y⟩ j; by_cases hj : (j : ℕ) < k <;> simp [coordPrefixSplice, e, p, hj]
  rwa [heq]

private lemma norm_coordPrefixSplice_le {d : ℕ} (k : ℕ) (x y : Fin d → ℝ) :
    ‖coordPrefixSplice k x y‖ ≤ ‖x‖ + ‖y‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
  by_cases hj : (j : ℕ) < k
  · simpa [coordPrefixSplice, hj] using (norm_le_pi_norm x j).trans (by linarith [norm_nonneg y])
  · simpa [coordPrefixSplice, hj] using (norm_le_pi_norm y j).trans (by linarith [norm_nonneg x])

/-- Composing a function of polynomial growth with `coordPrefixSplice k x` preserves polynomial
growth in the suffix argument. -/
lemma hasPolynomialGrowth_splice_right {d : ℕ} (k : ℕ) {G : (Fin d → ℝ) → ℝ}
    (hpoly : HasPolynomialGrowth G) (x : Fin d → ℝ) :
    HasPolynomialGrowth (fun y ↦ G (coordPrefixSplice k x y)) := by
  rcases (hasPolynomialGrowth_real_iff G).mp hpoly with ⟨C, m, hC, hb⟩
  rw [hasPolynomialGrowth_real_iff]
  refine ⟨C * (1 + 2 ^ (m - 1) * (1 + ‖x‖ ^ m)), m, by positivity, fun y ↦ ?_⟩
  have hpow := (pow_le_pow_left₀ (norm_nonneg _) (norm_coordPrefixSplice_le k x y) m).trans
    (add_pow_le (norm_nonneg x) (norm_nonneg y) m)
  calc |G (coordPrefixSplice k x y)|
      ≤ C * (1 + ‖coordPrefixSplice k x y‖ ^ m) := hb _
    _ ≤ C * (1 + 2 ^ (m - 1) * (‖x‖ ^ m + ‖y‖ ^ m)) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ C * (1 + 2 ^ (m - 1) * (1 + ‖x‖ ^ m)) * (1 + ‖y‖ ^ m) := by
        have : 0 ≤ (2 : ℝ) ^ (m - 1) * ‖x‖ ^ m * ‖y‖ ^ m := by positivity
        have : 0 ≤ ‖y‖ ^ m := pow_nonneg (norm_nonneg y) m
        have : 0 ≤ (2 : ℝ) ^ (m - 1) := by positivity
        nlinarith

/-- For fixed prefix `x`, the splice map `y ↦ coordPrefixSplice k x y` is continuous. -/
lemma continuous_coordPrefixSplice_right {d : ℕ} (k : ℕ) (x : Fin d → ℝ) :
    Continuous (fun y : Fin d → ℝ ↦ coordPrefixSplice k x y) :=
  continuous_pi fun j ↦ by
    by_cases hj : (j : ℕ) < k <;> simp only [coordPrefixSplice_apply, hj, ↓reduceIte] <;> fun_prop

/-- Every continuous function of polynomial growth on `Fin d → ℝ` is `γ^d`-integrable along
every fixed-prefix splice `y ↦ F (coordPrefixSplice k x y)`. -/
lemma integrable_coordPrefixSplice_of_cont_poly {d : ℕ} (k : ℕ) {F : (Fin d → ℝ) → ℝ}
    (hcont : Continuous F) (hpoly : HasPolynomialGrowth F) (x : Fin d → ℝ) :
    Integrable (fun y ↦ F (coordPrefixSplice k x y)) γ^[Fin d] :=
  integrable_pi_gaussianReal_of_hasPolynomialGrowth
    (hcont.comp (continuous_coordPrefixSplice_right k x))
    (hasPolynomialGrowth_splice_right k hpoly x)

/-- `coordPrefixProj k` preserves continuity on continuous functions of polynomial growth. -/
lemma continuous_coordPrefixProj_of_cont_poly {d : ℕ} (k : ℕ) {H : (Fin d → ℝ) → ℝ}
    (hH_cont : Continuous H) (hH_poly : HasPolynomialGrowth H) :
    Continuous (coordPrefixProj k H) := by
  rcases (hasPolynomialGrowth_real_iff H).mp hH_poly with ⟨C, m, hC, hb⟩
  rw [continuous_iff_continuousAt]; intro x₀
  let A : ℝ := ‖x₀‖ + 1
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hint_w : Integrable (fun w : Fin d → ℝ ↦ ‖w‖ ^ m) γ^[Fin d] :=
    integrable_pi_gaussianReal_of_hasPolynomialGrowth (continuous_norm.pow m)
      ⟨1, m, zero_le_one, fun w ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) m)]; linarith⟩
  let bound : (Fin d → ℝ) → ℝ := fun w ↦ C * (1 + 2 ^ (m - 1) * (A ^ m + ‖w‖ ^ m))
  have hbound_int : Integrable bound γ^[Fin d] :=
    ((integrable_const _).add
      (((integrable_const (A ^ m)).add hint_w).const_mul (2 ^ (m - 1)))).const_mul C
  refine continuousAt_of_dominated
    (Eventually.of_forall fun x ↦
      (hH_cont.comp (continuous_coordPrefixSplice_right k x)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦
      ae_of_all _ fun w ↦ ?_)
    hbound_int
    (ae_of_all _ fun w ↦ ?_)
  · have hx_lt : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
    have hnx : ‖x‖ ≤ A := by dsimp [A]; linarith [norm_sub_norm_le x x₀]
    have hns : ‖coordPrefixSplice k x w‖ ≤ A + ‖w‖ :=
      (norm_coordPrefixSplice_le k x w).trans (by linarith)
    have hpow := (pow_le_pow_left₀ (norm_nonneg _) hns m).trans
      (add_pow_le hA0 (norm_nonneg w) m)
    rw [Real.norm_eq_abs]
    exact (hb _).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  · have hsc : Continuous (fun x : Fin d → ℝ ↦ coordPrefixSplice k x w) :=
      continuous_pi fun j ↦ by
        by_cases hj : (j : ℕ) < k <;>
          simp only [coordPrefixSplice_apply, hj, ↓reduceIte] <;> fun_prop
    exact (hH_cont.comp hsc).continuousAt

/-- `coordPrefixProj k` preserves polynomial growth on continuous functions of polynomial growth. -/
lemma hasPolynomialGrowth_coordPrefixProj {d : ℕ} (k : ℕ) {H : (Fin d → ℝ) → ℝ}
    (hH_cont : Continuous H) (hH_poly : HasPolynomialGrowth H) :
    HasPolynomialGrowth (coordPrefixProj k H) := by
  rcases (hasPolynomialGrowth_real_iff H).mp hH_poly with ⟨C, m, hC, hb⟩
  rw [hasPolynomialGrowth_real_iff]
  have hint_w : Integrable (fun w : Fin d → ℝ ↦ ‖w‖ ^ m) γ^[Fin d] :=
    integrable_pi_gaussianReal_of_hasPolynomialGrowth (continuous_norm.pow m)
      ⟨1, m, zero_le_one, fun w ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) m)]; linarith⟩
  let Mw : ℝ := ∫ w : Fin d → ℝ, ‖w‖ ^ m ∂γ^[Fin d]
  have hMw_nn : 0 ≤ Mw := integral_nonneg fun w ↦ pow_nonneg (norm_nonneg w) m
  refine ⟨C * (1 + 2 ^ (m - 1) * (1 + Mw)), m, by positivity, fun x ↦ ?_⟩
  rw [coordPrefixProj_apply]
  have hmaj : Integrable (fun w : Fin d → ℝ ↦
      C * (1 + 2 ^ (m - 1) * (‖x‖ ^ m + ‖w‖ ^ m))) γ^[Fin d] :=
    ((integrable_const _).add (((integrable_const _).add hint_w).const_mul (2 ^ (m - 1)))).const_mul
      C
  have hle : |∫ w, H (coordPrefixSplice k x w) ∂γ^[Fin d]| ≤
      ∫ w, C * (1 + 2 ^ (m - 1) * (‖x‖ ^ m + ‖w‖ ^ m)) ∂γ^[Fin d] := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (integrable_coordPrefixSplice_of_cont_poly k hH_cont hH_poly x).norm hmaj fun w ↦ ?_)
    rw [Real.norm_eq_abs]
    have hpow := (pow_le_pow_left₀ (norm_nonneg _) (norm_coordPrefixSplice_le k x w) m).trans
      (add_pow_le (norm_nonneg x) (norm_nonneg w) m)
    exact (hb _).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have hval : ∫ w, C * (1 + 2 ^ (m - 1) * (‖x‖ ^ m + ‖w‖ ^ m)) ∂γ^[Fin d] =
      C * (1 + 2 ^ (m - 1) * (‖x‖ ^ m + Mw)) := by
    have hi_inner : Integrable (fun w : Fin d → ℝ ↦ (2 : ℝ) ^ (m - 1) * (‖x‖ ^ m + ‖w‖ ^ m))
        γ^[Fin d] := ((integrable_const (‖x‖ ^ m)).add hint_w).const_mul (2 ^ (m - 1))
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hi_inner, integral_const,
      probReal_univ, one_smul, integral_const_mul,
      integral_add (integrable_const (‖x‖ ^ m)) hint_w, integral_const, probReal_univ, one_smul]
  refine hle.trans (hval.le.trans ?_)
  have : 0 ≤ (2 : ℝ) ^ (m - 1) * Mw * ‖x‖ ^ m := by positivity
  have : 0 ≤ ‖x‖ ^ m := pow_nonneg (norm_nonneg x) m
  have : 0 ≤ (2 : ℝ) ^ (m - 1) := by positivity
  nlinarith

/-- At `k = 0`, `coordPrefixProj 0 F` is the constant full expectation `∫ y, F y ∂γ^d`. -/
theorem coordPrefixProj_zero {d : ℕ} (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordPrefixProj 0 F x = ∫ y, F y ∂γ^[Fin d] := by
  have heq : ∀ y, coordPrefixSplice 0 x y = y := fun y ↦ by ext j; simp [coordPrefixSplice]
  simp_rw [coordPrefixProj_apply, heq]

/-- Whenever `d ≤ k`, `coordPrefixProj k F x = F x`. -/
theorem coordPrefixProj_of_le {d k : ℕ} (hk : d ≤ k) (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordPrefixProj k F x = F x := by
  have heq : ∀ y, coordPrefixSplice k x y = x := fun y ↦ by
    ext j; exact ite_eq_left (j.isLt.trans_le hk)
  simp_rw [coordPrefixProj_apply, heq, integral_const, probReal_univ, one_smul]

/-- At `k = d`, `coordPrefixProj d F x = F x`. -/
theorem coordPrefixProj_self {d : ℕ} (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordPrefixProj d F x = F x :=
  coordPrefixProj_of_le le_rfl F x

/-- `coordPrefixProj k F x` depends on `x` only through its coordinates `j` with `(j : ℕ) < k`. -/
theorem coordPrefixProj_congr_prefix {d : ℕ} {k : ℕ} {x₁ x₂ : Fin d → ℝ}
    (h : ∀ j : Fin d, (j : ℕ) < k → x₁ j = x₂ j) (F : (Fin d → ℝ) → ℝ) :
    coordPrefixProj k F x₁ = coordPrefixProj k F x₂ := by
  have heq : ∀ y, coordPrefixSplice k x₁ y = coordPrefixSplice k x₂ y := fun y ↦ by
    ext j; by_cases hj : (j : ℕ) < k <;> simp [coordPrefixSplice, hj, h j]
  simp_rw [coordPrefixProj_apply, heq]

/-- Coordinate prefix projection preserves `γ^d`-integrability. -/
theorem integrable_coordPrefixProj {d : ℕ} (k : ℕ) {F : (Fin d → ℝ) → ℝ}
    (hF : Integrable F γ^[Fin d]) : Integrable (coordPrefixProj k F) γ^[Fin d] :=
  ((measurePreserving_coordPrefixSplice k).integrable_comp_of_integrable hF).integral_prod_left

/-- Expectation invariance `∫ x, coordPrefixProj k F x ∂γ^d = ∫ x, F x ∂γ^d`. -/
theorem integral_coordPrefixProj {d : ℕ} (k : ℕ) {F : (Fin d → ℝ) → ℝ}
    (hF : Integrable F γ^[Fin d]) :
    ∫ x, coordPrefixProj k F x ∂γ^[Fin d] = ∫ x, F x ∂γ^[Fin d] := by
  have hmp := measurePreserving_coordPrefixSplice (d := d) k
  exact (integral_prod _ (hmp.integrable_comp_of_integrable hF)).symm.trans
    (hmp.hasLaw.integral_comp hF.aestronglyMeasurable)

/-- Coordinate prefix projection is a contraction on `L²(γ^d)` and preserves `MemLp _ 2`. -/
theorem memLp_two_coordPrefixProj {d : ℕ} (k : ℕ) {F : (Fin d → ℝ) → ℝ}
    (hF : MemLp F 2 γ^[Fin d]) : MemLp (coordPrefixProj k F) 2 γ^[Fin d] := by
  have hmp := measurePreserving_coordPrefixSplice (d := d) k
  have hcomp : MemLp (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ F (coordPrefixSplice k p.1 p.2))
      2 (γ^[Fin d].prod γ^[Fin d]) := hF.comp_measurePreserving hmp
  have haesm : AEStronglyMeasurable (coordPrefixProj k F) γ^[Fin d] :=
    hcomp.aestronglyMeasurable.integral_prod_right'
  rw [memLp_two_iff_integrable_sq haesm]
  have hdom : Integrable (fun x ↦ ∫ y, (F (coordPrefixSplice k x y)) ^ 2 ∂γ^[Fin d]) γ^[Fin d] :=
    hcomp.integrable_sq.integral_prod_left
  refine hdom.mono' (haesm.pow 2) ?_
  filter_upwards [MemLp.ae_memLp_prod_right hcomp] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), coordPrefixProj_apply]
  simpa only [Pi.pow_apply] using sub_nonneg.mp (variance_eq_sub hx ▸ variance_nonneg _ _)

/-- Coordinate martingale increments preserve `L²(γ^d)` membership. -/
lemma memLp_two_coordMartingaleInc {d : ℕ} (k : ℕ) {F : (Fin d → ℝ) → ℝ}
    (hF : MemLp F 2 γ^[Fin d]) : MemLp (coordMartingaleInc k F) 2 γ^[Fin d] :=
  (memLp_two_coordPrefixProj (k + 1) hF).sub (memLp_two_coordPrefixProj k hF)

/-- Pointwise tower law `P_j (P_k F) = P_{min j k} F` whenever the prefix-spliced slices of `F` at
level `min j k` are `γ^d`-integrable. -/
theorem coordPrefixProj_coordPrefixProj_of_integrable_slice {d : ℕ} (j k : ℕ)
    {F : (Fin d → ℝ) → ℝ}
    (hslice : ∀ x, Integrable (fun y ↦ F (coordPrefixSplice (min j k) x y)) γ^[Fin d]) :
    coordPrefixProj j (coordPrefixProj k F) = coordPrefixProj (min j k) F := by
  ext x
  rcases le_total k j with hkj | hjk
  · rw [min_eq_right hkj, coordPrefixProj_apply]
    have hconst : ∀ y, coordPrefixProj k F (coordPrefixSplice j x y) = coordPrefixProj k F x :=
      fun y ↦ coordPrefixProj_congr_prefix
        (fun m hm ↦ by simp [coordPrefixSplice, hm.trans_le hkj]) F
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  · rw [min_eq_left hjk] at hslice ⊢
    have hsplice : ∀ y z, coordPrefixSplice k (coordPrefixSplice j x y) z =
        coordPrefixSplice j x (coordPrefixSplice k y z) := fun y z ↦ by
      ext m
      by_cases hmj : (m : ℕ) < j
      · simp [coordPrefixSplice, hmj, hmj.trans_le hjk]
      · by_cases hmk : (m : ℕ) < k <;> simp [coordPrefixSplice, hmj, hmk]
    have hmp := measurePreserving_coordPrefixSplice (d := d) k
    have hint := hmp.integrable_comp_of_integrable (hslice x)
    rw [coordPrefixProj_apply]
    simp_rw [coordPrefixProj_apply, hsplice]
    exact (integral_prod _ hint).symm.trans
      (hmp.hasLaw.integral_comp (hslice x).aestronglyMeasurable)

/-- Pointwise tower law `P_j (P_k F) = P_{min j k} F` for admissible observables `F`. -/
theorem coordPrefixProj_coordPrefixProj {d : ℕ} (j k : ℕ) {F : (Fin d → ℝ) → ℝ}
    (hF : IsAdmissibleObservable F) :
    coordPrefixProj j (coordPrefixProj k F) = coordPrefixProj (min j k) F :=
  coordPrefixProj_coordPrefixProj_of_integrable_slice j k fun x ↦
    integrable_coordPrefixSplice_of_cont_poly (min j k) hF.contDiff.continuous
      hF.hasPolynomialGrowth x

/-- Symmetric `L²(γ^d)` projection identity
`∫ (P_k F) G dγ^d = ∫ (P_k F) (P_k G) dγ^d`. -/
theorem integral_coordPrefixProj_mul_eq {d : ℕ} (k : ℕ) {F G : (Fin d → ℝ) → ℝ}
    (hF : MemLp F 2 γ^[Fin d]) (hG : MemLp G 2 γ^[Fin d]) :
    ∫ x, coordPrefixProj k F x * G x ∂γ^[Fin d] =
      ∫ x, coordPrefixProj k F x * coordPrefixProj k G x ∂γ^[Fin d] := by
  have hPF := memLp_two_coordPrefixProj k hF
  have hmp := measurePreserving_coordPrefixSplice (d := d) k
  have hprod_meas : AEStronglyMeasurable (fun x ↦ coordPrefixProj k F x * G x) γ^[Fin d] :=
    (hPF.integrable_mul hG).aestronglyMeasurable
  have hcomp_int : Integrable
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        coordPrefixProj k F (coordPrefixSplice k p.1 p.2) * G (coordPrefixSplice k p.1 p.2))
      (γ^[Fin d].prod γ^[Fin d]) :=
    hmp.integrable_comp_of_integrable (hPF.integrable_mul hG)
  have hpref : ∀ p : (Fin d → ℝ) × (Fin d → ℝ),
      coordPrefixProj k F (coordPrefixSplice k p.1 p.2) = coordPrefixProj k F p.1 := fun p ↦
    coordPrefixProj_congr_prefix (fun j hj ↦ by simp [coordPrefixSplice, hj]) F
  rw [← hmp.hasLaw.integral_comp hprod_meas, Function.comp_def, integral_prod _ hcomp_int]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  simp_rw [hpref (_, _)]
  rw [integral_const_mul, coordPrefixProj_apply k G x]

end PrefixProjection

end ProbabilityTheory

/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/IsonormalChaos/FourthMoment.lean
-/

public import LeanPool.GaussianFourthMoment.SteinWeight

import LeanPool.GaussianFourthMoment.ChaosHypercontractivity
import LeanPool.GaussianFourthMoment.FourthMomentPi
import LeanPool.GaussianFourthMoment.MehlerContraction
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The fourth-moment bound for normal approximation on a Wiener chaos

Let `F` have unit variance and belong to the Wiener chaos of order `q ≥ 1` of an isonormal Gaussian
process over a complete real inner product space. This file bounds the mean square distance between
the Stein weight of `F` and `1` by `(q - 1) / (3 * q) * (E[F⁴] - 3)`, and deduces bounds for the
Kolmogorov and `1`-Wasserstein distances between the law of `F` and the standard Gaussian law. It
also contains bounds in `ℝ≥0∞` without a moment assumption on the weight, moment bounds on a chaos,
and examples in the chaos of orders `1` and `2`.

## Main declarations

* `ProbabilityTheory.eLpNorm_isonormalNegDerivPseudoInvOU_two_le_eLpNorm_deriv`,
  `ProbabilityTheory.wassersteinEDist_one_isonormal_le_eLpNorm`,
  `ProbabilityTheory.wassersteinEDist_one_isonormal_le_eLpNorm_two`,
  `ProbabilityTheory.ofReal_abs_measureReal_le_sub_cdf_le_eLpNorm_isonormal`: the bounds in `ℝ≥0∞`.
* `ProbabilityTheory.isonormalNegDerivPseudoInvOU_memLp_of_memLp_deriv`,
  `ProbabilityTheory.memLp_and_eLpNorm_le_of_mem_isonormalWienerChaos`: the `Lᵖ` bound for `-D L⁻¹`
  and the moment bound on a chaos.
* `ProbabilityTheory.fourthMoment_steinWeight_variance_le`: the fourth-moment bound for the Stein
  weight.
* `ProbabilityTheory.memLp_isonormalNegDerivPseudoInvOU_four_of_inIsonormalSobolevFour`,
  `ProbabilityTheory.memLp_isonormalSteinWeight_two_of_inIsonormalSobolevFour`,
  `ProbabilityTheory.integral_abs_one_sub_isonormalSteinWeight_le_sqrt_variance`: integrability of
  `-D L⁻¹ F` and of the weight when `F` and `D F` have fourth moments.
* `ProbabilityTheory.memLp_pow_even_of_mem_isonormalWienerChaos`,
  `ProbabilityTheory.integrable_pow_even_of_mem_isonormalWienerChaos`,
  `ProbabilityTheory.integral_pow_even_le_of_mem_isonormalWienerChaos`,
  `ProbabilityTheory.integral_pow_six_le_of_mem_isonormalWienerChaos`: even moments on a chaos.
* `ProbabilityTheory.abs_measureReal_le_sub_cdf_le_fourthMoment`,
  `ProbabilityTheory.wassersteinEDist_one_isonormal_le_fourthMoment`: the bounds for the Kolmogorov
  and `1`-Wasserstein distances.
* `ProbabilityTheory.three_le_integral_pow_four_of_mem_isonormalWienerChaos`: the fourth moment is
  at least `3` when `2 ≤ q`.
* `ProbabilityTheory.exists_isonormal_second_chaos_fourth_moment_exact_witness`: an element of the
  chaos of order `2` for which the bound for the Stein weight is an equality.
* `ProbabilityTheory.exists_isonormal_fourth_moment_unit_variance_sharpness`: an element of the
  chaos of order `1` with variance `2` for which the bound fails.
* `ProbabilityTheory.isonormal_first_chaos_memLp_negDerivPseudoInvOU`: fourth moments for the chaos
  of order `1`.

## References

* I. Nourdin and G. Peccati (2009), *Stein's method on Wiener chaos*, Probab. Theory Relat. Fields
  145, 75–118.
* I. Nourdin and G. Peccati (2012), *Normal Approximations with Malliavin Calculus*,
  Cambridge University Press, Lemma 5.2.4 and Theorem 5.2.6.
-/

public section

noncomputable section

open Filter MeasureTheory GaussianFourthMoment Polynomial Set
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Unconditional `L²` Contraction and `ENNReal` Bounds -/

section UnconditionalENNRealBounds

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω]

private lemma eLpNorm_one_sub_isonormalSteinWeight_eq {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P}
    (hW2 : MemLp (isonormalSteinWeight hW F) 2 P) :
    eLpNorm (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P)) := by
  have := hW.isProbabilityMeasure
  let g : Ω → ℝ := fun ω ↦ 1 - isonormalSteinWeight hW F ω
  have hg : MemLp g 2 P := (memLp_const (1 : ℝ)).sub hW2
  have hsq : ‖hg.toLp g‖ ^ 2 = ∫ ω, g ω ^ 2 ∂P := by
    rw [hg.norm_toLp_sq]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hnorm : ‖hg.toLp g‖ = Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [← ENNReal.ofReal_toReal hg.eLpNorm_ne_top, ← Lp.norm_toLp g hg, hnorm]

private lemma eLpNorm_one_sub_isonormalSteinWeight_eq_top {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P}
    (hnot : ¬ MemLp (isonormalSteinWeight hW F) 2 P) :
    eLpNorm (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P = ⊤ := by
  have := hW.isProbabilityMeasure
  let g : Ω → ℝ := fun ω ↦ 1 - isonormalSteinWeight hW F ω
  have hg_not : ¬ MemLp g 2 P := by
    intro hg
    have hrec : MemLp (isonormalSteinWeight hW F) 2 P :=
      ((memLp_const (1 : ℝ)).sub hg).ae_eq (Eventually.of_forall fun ω ↦ by
        dsimp only [g, Pi.sub_apply]; ring)
    exact hnot hrec
  apply eq_top_iff.mpr
  apply not_lt.mp
  intro hlt
  apply hg_not
  exact (memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)).2 hlt

/-- Unconditional `L²` contraction of `-D L⁻¹` relative to `D` on `InIsonormalSobolev W P`:
`eLpNorm (isonormalNegDerivPseudoInvOU hW F) 2 P ≤ eLpNorm (isonormalDeriv W P F) 2 P`. -/
theorem eLpNorm_isonormalNegDerivPseudoInvOU_two_le_eLpNorm_deriv
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) :
    eLpNorm (isonormalNegDerivPseudoInvOU hW F) 2 P ≤ eLpNorm (isonormalDeriv W P F) 2 P := by
  have hsq : ‖isonormalNegDerivPseudoInvOU hW F‖ ^ 2 ≤ ‖isonormalDeriv W P F‖ ^ 2 :=
    (norm_isonormalNegDerivPseudoInvOU_sq_le_variance hW F).trans
      (hF.variance_le_norm_isonormalDeriv_sq hW)
  have hnorm : ‖isonormalNegDerivPseudoInvOU hW F‖ ≤ ‖isonormalDeriv W P F‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (isonormalNegDerivPseudoInvOU hW F)),
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (isonormalDeriv W P F)),
    ← Lp.norm_def, ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- Unconditional `ENNReal` Nourdin–Peccati `1`-Wasserstein bound on general Hilbert spaces:
holds for all centered `F ∈ InIsonormalSobolev W P`, even without assuming
`isonormalSteinWeight hW F ∈ L²(P)` (whence the right-hand side equals `⊤`). -/
theorem wassersteinEDist_one_isonormal_le_eLpNorm
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0) :
    TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi)) *
        eLpNorm (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P := by
  by_cases hW2 : MemLp (isonormalSteinWeight hW F) 2 P
  · rw [eLpNorm_one_sub_isonormalSteinWeight_eq hW hW2,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact wassersteinEDist_one_isonormal_le_sqrt hW hF hmean hW2
  · rw [eLpNorm_one_sub_isonormalSteinWeight_eq_top hW hW2]
    have hpos : 0 < Real.sqrt (2 / Real.pi) :=
      Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top

/-- Constant-`1` unconditional `ENNReal` Nourdin–Peccati `1`-Wasserstein bound on general Hilbert
spaces: `d_W(P.map F, N(0, 1)) ≤ eLpNorm (1 - isonormalSteinWeight hW F) 2 P`. -/
theorem wassersteinEDist_one_isonormal_le_eLpNorm_two
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0) :
    TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
      eLpNorm (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P := by
  have hpi : Real.sqrt (2 / Real.pi) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
  calc TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1)
      ≤ ENNReal.ofReal (Real.sqrt (2 / Real.pi)) *
          eLpNorm (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P :=
        wassersteinEDist_one_isonormal_le_eLpNorm hW hF hmean
    _ ≤ 1 * eLpNorm (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P := by
        gcongr; exact ENNReal.ofReal_le_one.mpr hpi
    _ = eLpNorm (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P := one_mul _

/-- Unconditional `ENNReal` Kolmogorov (Berry–Esseen) bound on general Hilbert spaces:
`ENNReal.ofReal |P.real {ω | F ω ≤ z} - Φ(z)| ≤ eLpNorm (1 - isonormalSteinWeight hW F) 2 P`. -/
theorem ofReal_abs_measureReal_le_sub_cdf_le_eLpNorm_isonormal
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0) (z : ℝ) :
    ENNReal.ofReal |P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      eLpNorm (fun ω ↦ 1 - isonormalSteinWeight hW F ω) 2 P := by
  by_cases hW2 : MemLp (isonormalSteinWeight hW F) 2 P
  · rw [eLpNorm_one_sub_isonormalSteinWeight_eq hW hW2]
    exact ENNReal.ofReal_le_ofReal (abs_measureReal_le_sub_cdf_le_sqrt_isonormal hW hF hmean hW2 z)
  · rw [eLpNorm_one_sub_isonormalSteinWeight_eq_top hW hW2]
    exact le_top

end UnconditionalENNRealBounds

/-! ### 2. Meyer–Malliavin Contraction, Nelson Hypercontractivity, and Fourth-Moment Bounds -/

section CoreTheorems

/-- **Meyer–Malliavin `Lᵖ` contraction for `-D L⁻¹`** (I. Nourdin and G. Peccati (2012),
*Normal Approximations with Malliavin Calculus*, Cambridge Univ. Press, Proposition 2.9.4;
I. Nourdin and G. Peccati (2009), *Probab. Theory Relat. Fields* 145, Lemma 3.5): for any
`F ∈ InIsonormalSobolev W P` and `1 ≤ p` with `isonormalDeriv W P F ∈ Lᵖ(P; H)`, one has
`isonormalNegDerivPseudoInvOU hW F ∈ Lᵖ(P; H)` and
`eLpNorm (isonormalNegDerivPseudoInvOU hW F) (ENNReal.ofReal p) P ≤`
`eLpNorm (isonormalDeriv W P F) (ENNReal.ofReal p) P`. -/
theorem isonormalNegDerivPseudoInvOU_memLp_of_memLp_deriv
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F)
    {p : ℝ} (hp : 1 ≤ p) (hDp : MemLp (isonormalDeriv W P F) (ENNReal.ofReal p) P) :
    MemLp (isonormalNegDerivPseudoInvOU hW F) (ENNReal.ofReal p) P ∧
      eLpNorm (isonormalNegDerivPseudoInvOU hW F) (ENNReal.ofReal p) P ≤
        eLpNorm (isonormalDeriv W P F) (ENNReal.ofReal p) P :=
  isonormalNegDerivPseudoInvOU_contraction_lp hW hF hp hDp

/-- **Nelson's Wiener-chaos hypercontractivity** (I. Nourdin and G. Peccati (2012), *Normal
Approximations with Malliavin Calculus*, Cambridge Univ. Press, Theorem 2.7.2 and
Corollary 2.8.14): every observable `F ∈ isonormalWienerChaos W P q` belongs to `Lᵖ(P)` for
all `2 ≤ p` with `‖F‖_{Lᵖ(P)} ≤ (p - 1) ^ (q / 2) * ‖F‖_{L²(P)}`. -/
theorem memLp_and_eLpNorm_le_of_mem_isonormalWienerChaos
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) {p : ℝ} (hp : 2 ≤ p) :
    MemLp F (ENNReal.ofReal p) P ∧
      eLpNorm F (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((p - 1) ^ ((q : ℝ) / 2)) * eLpNorm F 2 P :=
  isonormalWienerChaos_eLpNorm_le hW hF hp

private lemma integral_sq_eq_norm_sq_lp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : Lp ℝ 2 P) : ∫ ω, G ω ^ 2 ∂P = ‖G‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_eq_abs, sq_abs])

private lemma integral_pow_four_le_of_mem_isonormalWienerChaos
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} {G : Lp ℝ 2 P}
    (hG : G ∈ isonormalWienerChaos W P q) :
    ∫ ω, G ω ^ 4 ∂P ≤ (3 : ℝ) ^ (2 * q) * (∫ ω, G ω ^ 2 ∂P) ^ 2 := by
  obtain ⟨hG4, hle⟩ := memLp_and_eLpNorm_le_of_mem_isonormalWienerChaos hW hG
    (by norm_num : (2 : ℝ) ≤ 4)
  have h4_eq : ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) := by norm_num
  rw [h4_eq] at hG4 hle
  have h4_0 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4_top : (4 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [hG4.eLpNorm_eq_integral_rpow_norm h4_0 h4_top,
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G), ← Lp.norm_def,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)] at hle
  have hreal : (∫ ω, ‖G ω‖ ^ (4 : ℝ) ∂P) ^ ((4 : ℝ)⁻¹) ≤
      (4 - 1 : ℝ) ^ ((q : ℝ) / 2) * ‖G‖ := by
    have htoReal : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    rw [htoReal] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (norm_nonneg G))).mp hle
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
    hreal (by norm_num : (0 : ℝ) ≤ 4)
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ (by norm_num), Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (norm_nonneg G),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 - 1)] at hpow
  have hexp : (q : ℝ) / 2 * 4 = ((2 * q : ℕ) : ℝ) := by push_cast; ring
  have h4_nat : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast, h4_nat, Real.rpow_natCast] at hpow
  have hint4 : ∫ ω, ‖G ω‖ ^ ((4 : ℕ) : ℝ) ∂P = ∫ ω, G ω ^ 4 ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.rpow_natCast, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul,
      sq_abs]
  rw [hint4, show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num,
    show ‖G‖ ^ 4 = (‖G‖ ^ 2) ^ 2 by ring, ← integral_sq_eq_norm_sq_lp G] at hpow
  exact hpow

private lemma memLp_four_and_eLpNorm_isonormalDeriv_le_of_mem_span
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q) {G : Lp ℝ 2 P}
    (hG : G ∈ Submodule.span ℝ { X : Lp ℝ 2 P |
      ∃ h : H, ‖h‖ = 1 ∧ ⇑X =ᵐ[P] fun ω ↦ aeval (W h ω) (hermite q) }) :
    MemLp (isonormalDeriv W P G) 4 P ∧
      eLpNorm (isonormalDeriv W P G) 4 P ≤
        ENNReal.ofReal (((q : ℝ) ^ 2 * (1 + (3 : ℝ) ^ (2 * q))) ^ ((4 : ℝ)⁻¹)) *
          eLpNorm G 2 P := by
  have := hW.isProbabilityMeasure
  have hG_chaos : G ∈ isonormalWienerChaos W P q := by
    rw [isonormalWienerChaos_def]; exact Submodule.le_topologicalClosure _ hG
  have hq0 : q ≠ 0 := by omega
  obtain ⟨_, hWG2, hbd⟩ := span_isonormalWienerChaos_fourthMoment_steinWeight_variance_le hW hq hG
  have hmean_G : ∫ ω, G ω ∂P = 0 := hW.integral_eq_zero_of_mem_isonormalWienerChaos hq hG_chaos
  have hmean_W : ∫ ω, isonormalSteinWeight hW G ω ∂P = ∫ ω, G ω ^ 2 ∂P := by
    rw [integral_isonormalSteinWeight_eq_variance hW
      (hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hG_chaos),
      variance_of_integral_eq_zero (Lp.aestronglyMeasurable G).aemeasurable hmean_G]
  set m : ℝ := ∫ ω, G ω ^ 2 ∂P
  have hW_int : Integrable (isonormalSteinWeight hW G) P := integrable_isonormalSteinWeight hW G
  have hW_sq_int : Integrable (fun ω ↦ isonormalSteinWeight hW G ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using hWG2.integrable_norm_pow (by norm_num : 2 ≠ 0)
  have hexpand : ∫ ω, (m - isonormalSteinWeight hW G ω) ^ 2 ∂P =
      (∫ ω, isonormalSteinWeight hW G ω ^ 2 ∂P) - m ^ 2 := by
    have h1 : (fun ω ↦ (m - isonormalSteinWeight hW G ω) ^ 2) =
        fun ω ↦ (isonormalSteinWeight hW G ω ^ 2 - (2 * m) * isonormalSteinWeight hW G ω) + m ^ 2 :=
      funext fun ω ↦ by ring
    have hsub_int : Integrable
        (fun ω ↦ isonormalSteinWeight hW G ω ^ 2 - (2 * m) * isonormalSteinWeight hW G ω) P :=
      hW_sq_int.sub (hW_int.const_mul (2 * m))
    rw [h1, integral_add hsub_int (integrable_const _),
      integral_sub hW_sq_int (hW_int.const_mul (2 * m)), integral_const_mul, hmean_W,
      integral_const, probReal_univ, one_smul]
    ring
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hcoeff_nn : 0 ≤ ((q : ℝ) - 1) / (3 * (q : ℝ)) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_nonneg (sub_nonneg.mpr hq1) (by positivity)
  have hcoeff_le : ((q : ℝ) - 1) / (3 * (q : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hG4_le : ∫ ω, G ω ^ 4 ∂P ≤ (3 : ℝ) ^ (2 * q) * m ^ 2 :=
    integral_pow_four_le_of_mem_isonormalWienerChaos hW hG_chaos
  have hG4_sub_le : ∫ ω, G ω ^ 4 ∂P - 3 * m ^ 2 ≤ (3 : ℝ) ^ (2 * q) * m ^ 2 := by
    nlinarith [sq_nonneg m]
  have hW_sq_le : ∫ ω, isonormalSteinWeight hW G ω ^ 2 ∂P ≤ (1 + (3 : ℝ) ^ (2 * q)) * m ^ 2 := by
    have hvar_le : ∫ ω, (m - isonormalSteinWeight hW G ω) ^ 2 ∂P ≤
        (3 : ℝ) ^ (2 * q) * m ^ 2 := by
      calc ∫ ω, (m - isonormalSteinWeight hW G ω) ^ 2 ∂P
          ≤ ((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, G ω ^ 4 ∂P - 3 * m ^ 2) := hbd
        _ ≤ ((q : ℝ) - 1) / (3 * (q : ℝ)) * ((3 : ℝ) ^ (2 * q) * m ^ 2) :=
            mul_le_mul_of_nonneg_left hG4_sub_le hcoeff_nn
        _ ≤ 1 * ((3 : ℝ) ^ (2 * q) * m ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
        _ = (3 : ℝ) ^ (2 * q) * m ^ 2 := one_mul _
    linarith [hexpand]
  have hW_ae := isonormalSteinWeight_ae_eq_of_mem_isonormalWienerChaos hW hq0 hG_chaos
  have hDG_norm_sq : (fun ω ↦ ‖isonormalDeriv W P G ω‖ ^ 2) =ᵐ[P]
      fun ω ↦ (q : ℝ) * isonormalSteinWeight hW G ω :=
    hW_ae.mono fun ω hω ↦ by
      dsimp only
      rw [hω, ← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul]
  have hDG_norm_four : (fun ω ↦ ‖isonormalDeriv W P G ω‖ ^ (4 : ℝ)) =ᵐ[P]
      fun ω ↦ (q : ℝ) ^ 2 * isonormalSteinWeight hW G ω ^ 2 :=
    hDG_norm_sq.mono fun ω hω ↦ by
      dsimp only at hω ⊢
      have h4r : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4r, Real.rpow_natCast, show ‖isonormalDeriv W P G ω‖ ^ 4 =
        (‖isonormalDeriv W P G ω‖ ^ 2) ^ 2 by ring, hω, mul_pow]
  have hDG_four_int : Integrable (fun ω ↦ ‖isonormalDeriv W P G ω‖ ^ (4 : ℝ)) P :=
    (hW_sq_int.const_mul ((q : ℝ) ^ 2)).congr hDG_norm_four.symm
  have hDG4 : MemLp (isonormalDeriv W P G) 4 P := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable _), eLpNorm']
    have htoReal : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    rw [htoReal]
    have hlin : ∫⁻ ω, ‖isonormalDeriv W P G ω‖ₑ ^ (4 : ℝ) ∂P < ⊤ := by
      have hcongr : (fun ω ↦ ‖isonormalDeriv W P G ω‖ₑ ^ (4 : ℝ)) =
          fun ω ↦ ‖‖isonormalDeriv W P G ω‖ ^ (4 : ℝ)‖ₑ := funext fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          show ENNReal.ofReal ‖isonormalDeriv W P G ω‖ = ‖isonormalDeriv W P G ω‖ₑ from
            (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).trans rfl]
      rw [hcongr]
      exact hDG_four_int.hasFiniteIntegral
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlin.ne
  refine ⟨hDG4, ?_⟩
  have hDG_int_eq : ∫ ω, ‖isonormalDeriv W P G ω‖ ^ (4 : ℝ) ∂P =
      (q : ℝ) ^ 2 * ∫ ω, isonormalSteinWeight hW G ω ^ 2 ∂P := by
    rw [integral_congr_ae hDG_norm_four, integral_const_mul]
  have hm_eq : m = ‖G‖ ^ 2 := integral_sq_eq_norm_sq_lp G
  have hDG_int_le : ∫ ω, ‖isonormalDeriv W P G ω‖ ^ (4 : ℝ) ∂P ≤
      ((q : ℝ) ^ 2 * (1 + (3 : ℝ) ^ (2 * q))) * ‖G‖ ^ 4 := by
    rw [hDG_int_eq, show ‖G‖ ^ 4 = m ^ 2 by rw [hm_eq]; ring]
    calc (q : ℝ) ^ 2 * ∫ ω, isonormalSteinWeight hW G ω ^ 2 ∂P
        ≤ (q : ℝ) ^ 2 * ((1 + (3 : ℝ) ^ (2 * q)) * m ^ 2) :=
          mul_le_mul_of_nonneg_left hW_sq_le (sq_nonneg _)
      _ = ((q : ℝ) ^ 2 * (1 + (3 : ℝ) ^ (2 * q))) * m ^ 2 := by ring
  set C : ℝ := ((q : ℝ) ^ 2 * (1 + (3 : ℝ) ^ (2 * q))) ^ ((4 : ℝ)⁻¹)
  have hC_nn : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  have hroot : (∫ ω, ‖isonormalDeriv W P G ω‖ ^ (4 : ℝ) ∂P) ^ ((4 : ℝ)⁻¹) ≤ C * ‖G‖ := by
    have hpow := Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hDG_int_le (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
    rw [Real.mul_rpow (by positivity) (pow_nonneg (norm_nonneg G) 4),
      ← Real.rpow_natCast ‖G‖ 4, ← Real.rpow_mul (norm_nonneg G),
      show ((4 : ℕ) : ℝ) * (4 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one] at hpow
    exact hpow
  rw [hDG4.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G), ← Lp.norm_def,
    ← ENNReal.ofReal_mul hC_nn]
  have htoReal : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [htoReal]
  exact ENNReal.ofReal_le_ofReal hroot

/-- The exponent `4` is at least `1`, so that `L⁴` is a normed space. -/
private instance fact_one_le_four_ennreal : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- In the span of the degree-`q` Hermite generators, the derivatives of an `L²`-convergent sequence
form a Cauchy sequence in `L⁴(P; H)`. -/
private lemma cauchySeq_toLp_isonormalDeriv_four
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q) {Gn : ℕ → Lp ℝ 2 P} {F : Lp ℝ 2 P}
    (hGn_mem : ∀ n, Gn n ∈ Submodule.span ℝ { X : Lp ℝ 2 P |
      ∃ h : H, ‖h‖ = 1 ∧ ⇑X =ᵐ[P] fun ω ↦ aeval (W h ω) (hermite q) })
    (hGn_chaos : ∀ n, Gn n ∈ isonormalWienerChaos W P q)
    (hGn_tend : Tendsto Gn atTop (𝓝 F))
    (hDGn4 : ∀ n, MemLp (isonormalDeriv W P (Gn n)) 4 P) :
    CauchySeq fun n ↦ (hDGn4 n).toLp (isonormalDeriv W P (Gn n)) := by
  set C : ℝ := ((q : ℝ) ^ 2 * (1 + (3 : ℝ) ^ (2 * q))) ^ ((4 : ℝ)⁻¹)
  have hC_nn : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  let U4 : ℕ → Lp H 4 P := fun n ↦ (hDGn4 n).toLp (isonormalDeriv W P (Gn n))
  change CauchySeq U4
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hGn_tend.cauchySeq (ε / (C + 1)) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hsub_mem := Submodule.sub_mem _ (hGn_mem m) (hGn_mem n)
  have hD_sub : isonormalDeriv W P (Gn m - Gn n) =
      isonormalDeriv W P (Gn m) - isonormalDeriv W P (Gn n) :=
    isonormalDeriv_sub hW (hW.inIsonormalSobolev_of_mem_isonormalWienerChaos (hGn_chaos m))
      (hW.inIsonormalSobolev_of_mem_isonormalWienerChaos (hGn_chaos n))
  have hbd := (memLp_four_and_eLpNorm_isonormalDeriv_le_of_mem_span hW hq hsub_mem).2
  rw [hD_sub] at hbd
  have hU_sub :
      ⇑(U4 m - U4 n) =ᵐ[P] ⇑(isonormalDeriv W P (Gn m) - isonormalDeriv W P (Gn n)) := by
    filter_upwards [Lp.coeFn_sub (U4 m) (U4 n), (hDGn4 m).coeFn_toLp, (hDGn4 n).coeFn_toLp,
      Lp.coeFn_sub (isonormalDeriv W P (Gn m)) (isonormalDeriv W P (Gn n))] with ω h1 h2 h3 h4
    rw [h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]
  have hdist_le : ‖U4 m - U4 n‖ ≤ C * ‖Gn m - Gn n‖ := by
    have heLp : eLpNorm (U4 m - U4 n) 4 P ≤ ENNReal.ofReal (C * ‖Gn m - Gn n‖) := by
      calc eLpNorm (U4 m - U4 n) 4 P
          = eLpNorm (isonormalDeriv W P (Gn m) - isonormalDeriv W P (Gn n)) 4 P :=
            eLpNorm_congr_ae hU_sub
        _ ≤ ENNReal.ofReal C * eLpNorm (Gn m - Gn n) 2 P := hbd
        _ = ENNReal.ofReal C * ENNReal.ofReal ‖Gn m - Gn n‖ := by
            rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (Gn m - Gn n)), ← Lp.norm_def]
        _ = ENNReal.ofReal (C * ‖Gn m - Gn n‖) := (ENNReal.ofReal_mul hC_nn).symm
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (U4 m - U4 n)), ← Lp.norm_def] at heLp
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn (norm_nonneg _))).mp heLp
  have hGn_lt : ‖Gn m - Gn n‖ < ε / (C + 1) := by
    simpa [dist_eq_norm] using hN m hm n hn
  rw [dist_eq_norm]
  calc ‖U4 m - U4 n‖ ≤ C * ‖Gn m - Gn n‖ := hdist_le
    _ ≤ (C + 1) * ‖Gn m - Gn n‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hGn_lt (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- On the `q`-th Wiener chaos, `L²` convergence implies `L²(P; H)` convergence of the
derivatives. -/
private lemma tendsto_isonormalDeriv_of_tendsto_isonormalWienerChaos
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q) {Gn : ℕ → Lp ℝ 2 P} {F : Lp ℝ 2 P}
    (hGn_chaos : ∀ n, Gn n ∈ isonormalWienerChaos W P q)
    (hF : F ∈ isonormalWienerChaos W P q) (hGn_tend : Tendsto Gn atTop (𝓝 F)) :
    Tendsto (fun n ↦ isonormalDeriv W P (Gn n)) atTop (𝓝 (isonormalDeriv W P F)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < q))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hGn_tend (ε / Real.sqrt (q : ℝ)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub_chaos : Gn n - F ∈ isonormalWienerChaos W P q :=
    (isonormalWienerChaos W P q).sub_mem (hGn_chaos n) hF
  have hD_sub : isonormalDeriv W P (Gn n) - isonormalDeriv W P F =
      isonormalDeriv W P (Gn n - F) :=
    (isonormalDeriv_sub hW (hW.inIsonormalSobolev_of_mem_isonormalWienerChaos (hGn_chaos n))
      (hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hF)).symm
  have hnorm_sq : ‖isonormalDeriv W P (Gn n - F)‖ ^ 2 = (q : ℝ) * ‖Gn n - F‖ ^ 2 := by
    have hinner := hW.inner_isonormalDeriv_of_mem_isonormalWienerChaos hsub_chaos
      (hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hsub_chaos).hasIsonormalDeriv
    simpa only [real_inner_self_eq_norm_sq] using hinner
  have hnorm : ‖isonormalDeriv W P (Gn n) - isonormalDeriv W P F‖ =
      Real.sqrt (q : ℝ) * ‖Gn n - F‖ := by
    rw [hD_sub, ← Real.sqrt_sq (norm_nonneg _), hnorm_sq,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  rw [dist_eq_norm, hnorm]
  have hlt : ‖Gn n - F‖ < ε / Real.sqrt (q : ℝ) := by simpa [dist_eq_norm] using hN n hn
  calc Real.sqrt (q : ℝ) * ‖Gn n - F‖ < Real.sqrt (q : ℝ) * (ε / Real.sqrt (q : ℝ)) :=
        mul_lt_mul_of_pos_left hlt hsq_pos
    _ = ε := mul_div_cancel₀ ε hsq_pos.ne'

/-- The derivatives of an `L²`-convergent sequence in the span of the degree-`q` Hermite generators
converge in `L⁴(P; H)`, and the limit is the derivative of the `L²` limit. -/
private lemma exists_tendsto_toLp_isonormalDeriv_four
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q) {Gn : ℕ → Lp ℝ 2 P} {F : Lp ℝ 2 P}
    (hGn_mem : ∀ n, Gn n ∈ Submodule.span ℝ { X : Lp ℝ 2 P |
      ∃ h : H, ‖h‖ = 1 ∧ ⇑X =ᵐ[P] fun ω ↦ aeval (W h ω) (hermite q) })
    (hGn_chaos : ∀ n, Gn n ∈ isonormalWienerChaos W P q)
    (hF : F ∈ isonormalWienerChaos W P q) (hGn_tend : Tendsto Gn atTop (𝓝 F))
    (hDGn4 : ∀ n, MemLp (isonormalDeriv W P (Gn n)) 4 P) :
    ∃ V4 : Lp H 4 P,
      Tendsto (fun n ↦ (hDGn4 n).toLp (isonormalDeriv W P (Gn n))) atTop (𝓝 V4) ∧
        ⇑(isonormalDeriv W P F) =ᵐ[P] ⇑V4 := by
  have := hW.isProbabilityMeasure
  let U4 : ℕ → Lp H 4 P := fun n ↦ (hDGn4 n).toLp (isonormalDeriv W P (Gn n))
  obtain ⟨V4, hU4_tend⟩ : ∃ V4, Tendsto U4 atTop (𝓝 V4) := cauchySeq_tendsto_of_complete
    (cauchySeq_toLp_isonormalDeriv_four hW hq hGn_mem hGn_chaos hGn_tend hDGn4)
  have hV4_mem2 : MemLp V4 2 P := (Lp.memLp V4).mono_exponent (by norm_num)
  let V2 : Lp H 2 P := hV4_mem2.toLp V4
  have hDG_tend_V2 : Tendsto (fun n ↦ isonormalDeriv W P (Gn n)) atTop (𝓝 V2) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hU4_tend ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hae : ⇑(isonormalDeriv W P (Gn n) - V2) =ᵐ[P] ⇑(U4 n - V4) := by
      filter_upwards [Lp.coeFn_sub (isonormalDeriv W P (Gn n)) V2, hV4_mem2.coeFn_toLp,
        Lp.coeFn_sub (U4 n) V4, (hDGn4 n).coeFn_toLp] with ω h1 h2 h3 h4
      rw [h1, h3, Pi.sub_apply, Pi.sub_apply, h2, h4]
    have hle : ‖isonormalDeriv W P (Gn n) - V2‖ ≤ ‖U4 n - V4‖ := by
      have heLp : eLpNorm (isonormalDeriv W P (Gn n) - V2) 2 P ≤ eLpNorm (U4 n - V4) 4 P := by
        rw [eLpNorm_congr_ae hae]
        exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (isonormalDeriv W P (Gn n) - V2)),
        ← Lp.norm_def, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (U4 n - V4)),
        ← Lp.norm_def] at heLp
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp heLp
    rw [dist_eq_norm]
    exact hle.trans_lt (by simpa [dist_eq_norm] using hN n hn)
  have hDF_eq_V2 : isonormalDeriv W P F = V2 := tendsto_nhds_unique
    (tendsto_isonormalDeriv_of_tendsto_isonormalWienerChaos hW hq hGn_chaos hF hGn_tend) hDG_tend_V2
  exact ⟨V4, hU4_tend, by rw [hDF_eq_V2]; exact hV4_mem2.coeFn_toLp⟩

/-- On the `q`-th Wiener chaos, `L⁴(P; H)` convergence of the derivatives implies `L²(P)`
convergence of the Stein weights. -/
private lemma tendsto_toLp_isonormalSteinWeight_two
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q) {Gn : ℕ → Lp ℝ 2 P} {F : Lp ℝ 2 P}
    (hGn_chaos : ∀ n, Gn n ∈ isonormalWienerChaos W P q)
    (hF : F ∈ isonormalWienerChaos W P q)
    (hDGn4 : ∀ n, MemLp (isonormalDeriv W P (Gn n)) 4 P)
    {V4 : Lp H 4 P}
    (hU4_tend : Tendsto (fun n ↦ (hDGn4 n).toLp (isonormalDeriv W P (Gn n))) atTop (𝓝 V4))
    (hDF_ae_V4 : ⇑(isonormalDeriv W P F) =ᵐ[P] ⇑V4)
    (hW_Gn2 : ∀ n, MemLp (isonormalSteinWeight hW (Gn n)) 2 P)
    (hWF2 : MemLp (isonormalSteinWeight hW F) 2 P) :
    Tendsto (fun n ↦ (hW_Gn2 n).toLp (isonormalSteinWeight hW (Gn n))) atTop
      (𝓝 (hWF2.toLp (isonormalSteinWeight hW F))) := by
  have hq0 : q ≠ 0 := by omega
  let U4 : ℕ → Lp H 4 P := fun n ↦ (hDGn4 n).toLp (isonormalDeriv W P (Gn n))
  let W2_n : ℕ → Lp ℝ 2 P := fun n ↦ (hW_Gn2 n).toLp (isonormalSteinWeight hW (Gn n))
  let W2_F : Lp ℝ 2 P := hWF2.toLp (isonormalSteinWeight hW F)
  change Tendsto U4 atTop (𝓝 V4) at hU4_tend
  change Tendsto W2_n atTop (𝓝 W2_F)
  have hU4_norm_tend : Tendsto (fun n ↦ ‖U4 n‖) atTop (𝓝 ‖V4‖) :=
    continuous_norm.continuousAt.tendsto.comp hU4_tend
  obtain ⟨M, hM⟩ := hU4_norm_tend.isBoundedUnder_le
  rw [Filter.eventually_map] at hM
  have hM_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖U4 n‖ + ‖V4‖ ≤ B := by
    rw [Filter.eventually_atTop] at hM
    obtain ⟨N₀, hN₀⟩ := hM
    let s := (Finset.range (N₀ + 1)).image (fun n ↦ ‖U4 n‖)
    refine ⟨max (max M 0) (s.sup' ⟨‖U4 0‖, Finset.mem_image_of_mem _ (by simp)⟩ id) + ‖V4‖,
      by positivity, fun n ↦ ?_⟩
    by_cases hn : N₀ ≤ n
    · linarith [hN₀ n hn, le_max_left M 0,
        le_max_left (max M 0) (s.sup' ⟨‖U4 0‖, Finset.mem_image_of_mem _ (by simp)⟩ id)]
    · have hmem : ‖U4 n‖ ∈ s := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      have hle : ‖U4 n‖ ≤ s.sup' ⟨‖U4 0‖, Finset.mem_image_of_mem _ (by simp)⟩ id :=
        Finset.le_sup' id hmem
      linarith [le_max_right (max M 0) (s.sup' ⟨‖U4 0‖, Finset.mem_image_of_mem _ (by simp)⟩ id)]
  obtain ⟨B, hB_nn, hB⟩ := hM_bound
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hU4_tend (ε * (q : ℝ) / (B + 1)) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff_ae : ∀ᵐ ω ∂P, ‖(W2_n n - W2_F) ω‖ ≤
      (q : ℝ)⁻¹ * ‖‖(U4 n - V4) ω‖ * (‖U4 n ω‖ + ‖V4 ω‖)‖ := by
    filter_upwards [Lp.coeFn_sub (W2_n n) W2_F, (hW_Gn2 n).coeFn_toLp, hWF2.coeFn_toLp,
      isonormalSteinWeight_ae_eq_of_mem_isonormalWienerChaos hW hq0 (hGn_chaos n),
      isonormalSteinWeight_ae_eq_of_mem_isonormalWienerChaos hW hq0 hF,
      (hDGn4 n).coeFn_toLp, hDF_ae_V4, Lp.coeFn_sub (U4 n) V4]
      with ω h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.sub_apply, h2, h3, h4, h5, ← h6, h7, ← mul_sub, Real.norm_eq_abs,
      abs_mul, abs_of_pos (inv_pos.mpr hq_pos), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
    gcongr
    rw [show ‖U4 n ω‖ ^ 2 - ‖V4 ω‖ ^ 2 = (‖U4 n ω‖ - ‖V4 ω‖) * (‖U4 n ω‖ + ‖V4 ω‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), h8, Pi.sub_apply]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have htriple : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = (4 : ℝ≥0) from rfl, show (2 : ℝ≥0∞) = (2 : ℝ≥0) from rfl]
    norm_cast; norm_num⟩
  have hsum_lp4 : MemLp (fun ω ↦ ‖U4 n ω‖ + ‖V4 ω‖) 4 P :=
    (Lp.memLp (U4 n)).norm.add (Lp.memLp V4).norm
  have hsum_eLp : eLpNorm (fun ω ↦ ‖U4 n ω‖ + ‖V4 ω‖) 4 P ≤ ENNReal.ofReal B := by
    have hadd : eLpNorm (fun ω ↦ ‖U4 n ω‖ + ‖V4 ω‖) 4 P ≤
        eLpNorm (fun ω ↦ ‖U4 n ω‖) 4 P + eLpNorm (fun ω ↦ ‖V4 ω‖) 4 P :=
      eLpNorm_add_le (f := fun ω ↦ ‖U4 n ω‖) (g := fun ω ↦ ‖V4 ω‖) (by norm_num)
    calc eLpNorm (fun ω ↦ ‖U4 n ω‖ + ‖V4 ω‖) 4 P
        ≤ eLpNorm (fun ω ↦ ‖U4 n ω‖) 4 P + eLpNorm (fun ω ↦ ‖V4 ω‖) 4 P := hadd
      _ = eLpNorm (U4 n) 4 P + eLpNorm V4 4 P := by
          rw [eLpNorm_norm (U4 n) (Lp.aestronglyMeasurable _),
            eLpNorm_norm V4 (Lp.aestronglyMeasurable _)]
      _ = ENNReal.ofReal ‖U4 n‖ + ENNReal.ofReal ‖V4‖ := by
          rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (U4 n)), ← Lp.norm_def,
            ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top V4), ← Lp.norm_def]
      _ = ENNReal.ofReal (‖U4 n‖ + ‖V4‖) :=
          (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hB n)
  have hprod_eLp : eLpNorm (W2_n n - W2_F) 2 P ≤
      ENNReal.ofReal ((q : ℝ)⁻¹ * (‖U4 n - V4‖ * B)) := by
    have h1 : eLpNorm (W2_n n - W2_F) 2 P ≤ ENNReal.ofReal (q : ℝ)⁻¹ *
        eLpNorm (fun ω ↦ ‖(U4 n - V4) ω‖ * (‖U4 n ω‖ + ‖V4 ω‖)) 2 P :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hdiff_ae 2
    have h3 : eLpNorm (fun ω ↦ ‖(U4 n - V4) ω‖ * (‖U4 n ω‖ + ‖V4 ω‖)) 2 P ≤
        eLpNorm (fun ω ↦ ‖(U4 n - V4) ω‖) 4 P * eLpNorm (fun ω ↦ ‖U4 n ω‖ + ‖V4 ω‖) 4 P := by
      simpa only [ENNReal.coe_one, one_mul] using
        eLpNorm_le_eLpNorm_mul_eLpNorm (μ := P) (p := 4) (q := 4) (r := 2)
          (fun a b : ℝ ↦ a * b) (1 : ℝ≥0) continuous_mul
          (Lp.aestronglyMeasurable (U4 n - V4)).norm hsum_lp4.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by simp [nnNorm_mul])
    calc eLpNorm (W2_n n - W2_F) 2 P
        ≤ ENNReal.ofReal (q : ℝ)⁻¹ *
            (eLpNorm (U4 n - V4) 4 P * eLpNorm (fun ω ↦ ‖U4 n ω‖ + ‖V4 ω‖) 4 P) := by
          rw [eLpNorm_norm (U4 n - V4) (Lp.aestronglyMeasurable _)] at h3
          exact h1.trans (by gcongr)
      _ ≤ ENNReal.ofReal (q : ℝ)⁻¹ * (ENNReal.ofReal ‖U4 n - V4‖ * ENNReal.ofReal B) := by
          rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (U4 n - V4)), ← Lp.norm_def]
          gcongr
      _ = ENNReal.ofReal ((q : ℝ)⁻¹ * (‖U4 n - V4‖ * B)) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (W2_n n - W2_F)), ← Lp.norm_def] at hprod_eLp
  have hnorm_le : ‖W2_n n - W2_F‖ ≤ (q : ℝ)⁻¹ * (‖U4 n - V4‖ * B) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hprod_eLp
  have hlt : ‖U4 n - V4‖ < ε * (q : ℝ) / (B + 1) := by simpa [dist_eq_norm] using hN n hn
  rw [dist_eq_norm]
  calc ‖W2_n n - W2_F‖ ≤ (q : ℝ)⁻¹ * (‖U4 n - V4‖ * B) := hnorm_le
    _ ≤ (q : ℝ)⁻¹ * (‖U4 n - V4‖ * (B + 1)) := by gcongr; linarith
    _ < (q : ℝ)⁻¹ * ((ε * (q : ℝ) / (B + 1)) * (B + 1)) := by
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (by positivity))
          (inv_pos.mpr hq_pos)
    _ = ε := by field_simp [hq_pos.ne', (show (B + 1 : ℝ) ≠ 0 by positivity)]

/-- **Nourdin–Peccati fourth-moment Stein-weight variance bound** (I. Nourdin and G. Peccati
(2012), *Normal Approximations with Malliavin Calculus*, Cambridge Univ. Press, Lemma 5.2.4 and
Theorem 5.2.6): for `1 ≤ q` and unit-variance `F ∈ isonormalWienerChaos W P q`, `F ∈ L⁴(P)`,
`isonormalSteinWeight hW F ∈ L²(P)`, and
`∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P ≤ ((q - 1) / (3 q)) * (∫ ω, F ω ^ 4 ∂P - 3)`. -/
theorem fourthMoment_steinWeight_variance_le
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q)
    {F : Lp ℝ 2 P} (hF : F ∈ isonormalWienerChaos W P q)
    (hvar : ∫ ω, F ω ^ 2 ∂P = 1) :
    MemLp F 4 P ∧
      MemLp (isonormalSteinWeight hW F) 2 P ∧
      ∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P ≤
        ((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, F ω ^ 4 ∂P - 3) := by
  have := hW.isProbabilityMeasure
  have hq0 : q ≠ 0 := by omega
  have hF4 : MemLp F 4 P := by
    have h4 := (memLp_and_eLpNorm_le_of_mem_isonormalWienerChaos hW hF
      (by norm_num : (2 : ℝ) ≤ 4)).1
    rwa [show ENNReal.ofReal (4 : ℝ) = (4 : ℝ≥0∞) by norm_num] at h4
  let S : Submodule ℝ (Lp ℝ 2 P) := Submodule.span ℝ { X : Lp ℝ 2 P |
    ∃ h : H, ‖h‖ = 1 ∧ ⇑X =ᵐ[P] fun ω ↦ aeval (W h ω) (hermite q) }
  have hF_cl : F ∈ closure (S : Set (Lp ℝ 2 P)) := by
    rw [isonormalWienerChaos_def] at hF; exact hF
  obtain ⟨Gn, hGn_mem, hGn_tend⟩ := mem_closure_iff_seq_limit.mp hF_cl
  have hGn_chaos : ∀ n, Gn n ∈ isonormalWienerChaos W P q := fun n ↦ by
    rw [isonormalWienerChaos_def]; exact Submodule.le_topologicalClosure _ (hGn_mem n)
  have hDGn4 : ∀ n, MemLp (isonormalDeriv W P (Gn n)) 4 P :=
    fun n ↦ (memLp_four_and_eLpNorm_isonormalDeriv_le_of_mem_span hW hq (hGn_mem n)).1
  obtain ⟨V4, hU4_tend, hDF_ae_V4⟩ :=
    exists_tendsto_toLp_isonormalDeriv_four hW hq hGn_mem hGn_chaos hF hGn_tend hDGn4
  have hDF4 : MemLp (isonormalDeriv W P F) 4 P := (Lp.memLp V4).ae_eq hDF_ae_V4.symm
  have hF_sob4 : InIsonormalSobolevFour W P F :=
    inIsonormalSobolevFour_iff.mpr ⟨hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hF, hF4, hDF4⟩
  have hWF2 : MemLp (isonormalSteinWeight hW F) 2 P :=
    memLp_isonormalSteinWeight_two_of_mem_isonormalWienerChaos hW hq0 hF hF_sob4
  refine ⟨hF4, hWF2, ?_⟩
  have hW_Gn2 : ∀ n, MemLp (isonormalSteinWeight hW (Gn n)) 2 P :=
    fun n ↦ (span_isonormalWienerChaos_fourthMoment_steinWeight_variance_le hW hq (hGn_mem n)).2.1
  let W2_n : ℕ → Lp ℝ 2 P := fun n ↦ (hW_Gn2 n).toLp (isonormalSteinWeight hW (Gn n))
  let W2_F : Lp ℝ 2 P := hWF2.toLp (isonormalSteinWeight hW F)
  have hW2_tend : Tendsto W2_n atTop (𝓝 W2_F) :=
    tendsto_toLp_isonormalSteinWeight_two hW hq hGn_chaos hF hDGn4 hU4_tend hDF_ae_V4 hW_Gn2 hWF2
  have hsq_tend : Tendsto (fun n ↦ ∫ ω, Gn n ω ^ 2 ∂P) atTop (𝓝 (1 : ℝ)) := by
    simp_rw [integral_sq_eq_norm_sq_lp]
    have hF_norm_sq : ‖F‖ ^ 2 = 1 := (integral_sq_eq_norm_sq_lp F).symm.trans hvar
    rw [← hF_norm_sq]
    exact ((continuous_pow 2).continuousAt.tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hGn_tend))
  have hm4_tend : Tendsto (fun n ↦ ∫ ω, Gn n ω ^ 4 ∂P) atTop (𝓝 (∫ ω, F ω ^ 4 ∂P)) :=
    tendsto_integral_pow_four_of_tendsto_isonormalWienerChaos hW hGn_chaos hF hGn_tend
  have hconst_tend : Tendsto (fun n ↦ Lp.const 2 P (∫ ω, Gn n ω ^ 2 ∂P)) atTop
      (𝓝 (Lp.const 2 P (1 : ℝ))) := by
    have hclm : Continuous (fun c : ℝ ↦ c • Lp.const 2 P (1 : ℝ)) :=
      continuous_id.smul continuous_const
    have hcongr : (fun n ↦ Lp.const 2 P (∫ ω, Gn n ω ^ 2 ∂P)) =
        fun n ↦ (∫ ω, Gn n ω ^ 2 ∂P) • Lp.const 2 P (1 : ℝ) := funext fun n ↦ by
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 P (∫ ω, Gn n ω ^ 2 ∂P),
        Lp.coeFn_smul (∫ ω, Gn n ω ^ 2 ∂P) (Lp.const 2 P (1 : ℝ)),
        Lp.coeFn_const 2 P (1 : ℝ)] with ω h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, Function.const_apply, Function.const_apply, smul_eq_mul,
        mul_one]
    have ht := hclm.continuousAt.tendsto.comp hsq_tend
    simpa only [Function.comp_def, ← hcongr, one_smul] using ht
  have hlhs_tend : Tendsto
      (fun n ↦ ∫ ω, ((∫ ω', Gn n ω' ^ 2 ∂P) - isonormalSteinWeight hW (Gn n) ω) ^ 2 ∂P)
      atTop (𝓝 (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P)) := by
    have hlhs_eq : ∀ n, ∫ ω, ((∫ ω', Gn n ω' ^ 2 ∂P) - isonormalSteinWeight hW (Gn n) ω) ^ 2 ∂P =
        ‖Lp.const 2 P (∫ ω', Gn n ω' ^ 2 ∂P) - W2_n n‖ ^ 2 := fun n ↦ by
      rw [← integral_sq_eq_norm_sq_lp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Lp.const 2 P (∫ ω', Gn n ω' ^ 2 ∂P)) (W2_n n),
        Lp.coeFn_const 2 P (∫ ω', Gn n ω' ^ 2 ∂P), (hW_Gn2 n).coeFn_toLp] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Function.const_apply]
    have hlim_eq : ∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P =
        ‖Lp.const 2 P (1 : ℝ) - W2_F‖ ^ 2 := by
      rw [← integral_sq_eq_norm_sq_lp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Lp.const 2 P (1 : ℝ)) W2_F,
        Lp.coeFn_const 2 P (1 : ℝ), hWF2.coeFn_toLp] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Function.const_apply]
    simp_rw [hlhs_eq, hlim_eq]
    exact (continuous_pow 2).continuousAt.tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp (hconst_tend.sub hW2_tend))
  have hrhs_tend : Tendsto (fun n ↦ ((q : ℝ) - 1) / (3 * (q : ℝ)) *
      (∫ ω, Gn n ω ^ 4 ∂P - 3 * (∫ ω, Gn n ω ^ 2 ∂P) ^ 2)) atTop
      (𝓝 (((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, F ω ^ 4 ∂P - 3))) := by
    have hsub := hm4_tend.sub ((tendsto_const_nhds (x := (3 : ℝ))).mul
      ((continuous_pow 2).continuousAt.tendsto.comp hsq_tend))
    simpa only [Function.comp_def, one_pow, mul_one] using
      (tendsto_const_nhds (x := ((q : ℝ) - 1) / (3 * (q : ℝ)))).mul hsub
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    (Eventually.of_forall fun n ↦
      (span_isonormalWienerChaos_fourthMoment_steinWeight_variance_le hW hq (hGn_mem n)).2.2)

end CoreTheorems

section FourthMomentCorollaries

/-- If `F ∈ InIsonormalSobolevFour W P`, then `isonormalNegDerivPseudoInvOU hW F ∈ L⁴(P; H)`. -/
theorem memLp_isonormalNegDerivPseudoInvOU_four_of_inIsonormalSobolevFour
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolevFour W P F) :
    MemLp (isonormalNegDerivPseudoInvOU hW F) 4 P := by
  obtain ⟨hSob, _, hD4⟩ := inIsonormalSobolevFour_iff.mp hF
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [h4]
  exact (isonormalNegDerivPseudoInvOU_memLp_of_memLp_deriv hW hSob (by norm_num)
    (by simpa [← h4] using hD4)).1

/-- For every `F ∈ InIsonormalSobolevFour W P`, the Malliavin–Stein weight
`isonormalSteinWeight hW F` belongs to `L²(P)`. -/
theorem memLp_isonormalSteinWeight_two_of_inIsonormalSobolevFour
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolevFour W P F) :
    MemLp (isonormalSteinWeight hW F) 2 P := by
  have hDF4 : MemLp (fun ω ↦ ‖isonormalDeriv W P F ω‖) 4 P :=
    (inIsonormalSobolevFour_iff.mp hF).2.2.norm
  have hOU4 : MemLp (fun ω ↦ ‖isonormalNegDerivPseudoInvOU hW F ω‖) 4 P :=
    (memLp_isonormalNegDerivPseudoInvOU_four_of_inIsonormalSobolevFour hW hF).norm
  have htriple : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = (4 : ℝ≥0) from rfl, show (2 : ℝ≥0∞) = (2 : ℝ≥0) from rfl]
    norm_cast; norm_num⟩
  have hprod : MemLp (fun ω ↦ ‖isonormalDeriv W P F ω‖ *
      ‖isonormalNegDerivPseudoInvOU hW F ω‖) 2 P := hDF4.fun_mul hOU4
  exact hprod.mono' (integrable_isonormalSteinWeight hW F).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, isonormalSteinWeight_apply]
      exact abs_real_inner_le_norm _ _)

/-- For centered unit-variance `F ∈ InIsonormalSobolevFour W P`,
`isonormalSteinWeight hW F ∈ L²(P)` and
`∫ ω, |1 - isonormalSteinWeight hW F ω| ∂P ≤ √(Var[isonormalSteinWeight hW F; P])`. -/
theorem integral_abs_one_sub_isonormalSteinWeight_le_sqrt_variance
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolevFour W P F)
    (hvar : ∫ ω, F ω ^ 2 ∂P = 1) (hmean : ∫ ω, F ω ∂P = 0) :
    MemLp (isonormalSteinWeight hW F) 2 P ∧
      ∫ ω, |1 - isonormalSteinWeight hW F ω| ∂P ≤
        Real.sqrt (Var[isonormalSteinWeight hW F; P]) := by
  have hW2 : MemLp (isonormalSteinWeight hW F) 2 P :=
    memLp_isonormalSteinWeight_two_of_inIsonormalSobolevFour hW hF
  have hint_W : ∫ ω, isonormalSteinWeight hW F ω ∂P = 1 := by
    rw [integral_isonormalSteinWeight_eq_variance hW (inIsonormalSobolevFour_iff.mp hF).1,
      variance_of_integral_eq_zero (Lp.aestronglyMeasurable F).aemeasurable hmean, hvar]
  have hvar_eq : Var[isonormalSteinWeight hW F; P] =
      ∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P := by
    rw [variance_eq_integral hW2.aestronglyMeasurable.aemeasurable, hint_W]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; ring)
  refine ⟨hW2, ?_⟩
  rw [hvar_eq]
  exact integral_abs_one_sub_isonormalSteinWeight_le_sqrt hW hW2

/-- Every `F ∈ isonormalWienerChaos W P q` belongs to `L^{2k}(P)` for all `1 ≤ k`. -/
theorem memLp_pow_even_of_mem_isonormalWienerChaos
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q k : ℕ} (hk : 1 ≤ k) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) :
    MemLp F ((2 * k : ℕ) : ℝ≥0∞) P := by
  have hp2 : (2 : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
  have hmem := (memLp_and_eLpNorm_le_of_mem_isonormalWienerChaos hW hF hp2).1
  rwa [show ((2 * k : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * k : ℝ) by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl]

/-- For all `1 ≤ k` and `F ∈ isonormalWienerChaos W P q`, `F ^ (2 * k)` is `P`-integrable. -/
theorem integrable_pow_even_of_mem_isonormalWienerChaos
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q k : ℕ} (hk : 1 ≤ k) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) :
    Integrable (fun ω ↦ F ω ^ (2 * k)) P := by
  have hmem := memLp_pow_even_of_mem_isonormalWienerChaos hW hk hF
  refine (hmem.integrable_norm_pow (by omega : 2 * k ≠ 0)).congr
    (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs])

/-- **Hypercontractive even-moment bound on Wiener chaos**: for `1 ≤ k` and unit-second-moment
`F ∈ isonormalWienerChaos W P q`, `∫ ω, F ω ^ (2 * k) ∂P ≤ ((2 * k : ℝ) - 1) ^ (k * q)`. -/
theorem integral_pow_even_le_of_mem_isonormalWienerChaos
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q k : ℕ} (hk : 1 ≤ k) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) (hvar : ∫ ω, F ω ^ 2 ∂P = 1) :
    ∫ ω, F ω ^ (2 * k) ∂P ≤ ((2 * k : ℝ) - 1) ^ (k * q) := by
  have hp2 : (2 : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
  obtain ⟨hmem, hle⟩ := memLp_and_eLpNorm_le_of_mem_isonormalWienerChaos hW hF hp2
  have hF_norm : ‖F‖ = 1 := by
    have hsq : ‖F‖ ^ 2 = 1 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← hvar]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs])
    nlinarith [norm_nonneg F]
  have heLp2 : eLpNorm F 2 P = 1 := by
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F), ← Lp.norm_def, hF_norm, ENNReal.ofReal_one]
  rw [heLp2, mul_one] at hle
  set p : ℝ≥0∞ := ENNReal.ofReal (2 * k : ℝ)
  have hp0 : p ≠ 0 := by
    dsimp only [p]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_real : p.toReal = (2 * k : ℝ) := ENNReal.toReal_ofReal (by linarith)
  rw [hmem.eLpNorm_eq_integral_rpow_norm hp0 hp_top, hp_real] at hle
  have hbase_nn : 0 ≤ (2 * k : ℝ) - 1 := by linarith
  have hroot_le : (∫ ω, ‖F ω‖ ^ (2 * k : ℝ) ∂P) ^ (2 * k : ℝ)⁻¹ ≤
      ((2 * k : ℝ) - 1) ^ ((q : ℝ) / 2) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hbase_nn _)).mp hle
  have hpow_le := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
    hroot_le (by linarith : (0 : ℝ) ≤ (2 * k : ℝ))
  have hk_ne : (2 * k : ℝ) ≠ 0 := by linarith
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hk_ne, Real.rpow_one, ← Real.rpow_mul hbase_nn,
    show ((q : ℝ) / 2) * (2 * k : ℝ) = ((k * q : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at hpow_le
  have hint_eq : ∫ ω, ‖F ω‖ ^ (2 * k : ℝ) ∂P = ∫ ω, F ω ^ (2 * k) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hev : (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; rfl
    rw [hev, Real.rpow_natCast, Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]
  rwa [hint_eq] at hpow_le

/-- Sixth-moment specialization (`k = 3`) of `integral_pow_even_le_of_mem_isonormalWienerChaos`:
`∫ ω, F ω ^ 6 ∂P ≤ 5 ^ (3 * q)`. -/
theorem integral_pow_six_le_of_mem_isonormalWienerChaos
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) (hvar : ∫ ω, F ω ^ 2 ∂P = 1) :
    ∫ ω, F ω ^ 6 ∂P ≤ (5 : ℝ) ^ (3 * q) := by
  have h := integral_pow_even_le_of_mem_isonormalWienerChaos hW (k := 3) (by norm_num) hF hvar
  norm_num at h ⊢
  exact h

/-- **Nourdin–Peccati fourth-moment Kolmogorov bound**: for `1 ≤ q` and unit-variance
`F ∈ isonormalWienerChaos W P q`,
`|P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z| ≤`
`√(((q - 1) / (3 q)) * (∫ ω, F ω ^ 4 ∂P - 3))`. -/
theorem abs_measureReal_le_sub_cdf_le_fourthMoment
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) (hvar : ∫ ω, F ω ^ 2 ∂P = 1) (z : ℝ) :
    |P.real {ω | F ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      Real.sqrt (((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, F ω ^ 4 ∂P - 3)) := by
  obtain ⟨_, hW2, hbd⟩ := fourthMoment_steinWeight_variance_le hW hq hF hvar
  have hSob := hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hF
  have hmean := hW.integral_eq_zero_of_mem_isonormalWienerChaos hq hF
  exact (abs_measureReal_le_sub_cdf_le_sqrt_isonormal hW hSob hmean hW2 z).trans
    (Real.sqrt_le_sqrt hbd)

/-- **Nourdin–Peccati fourth-moment `1`-Wasserstein bound**: for `1 ≤ q` and unit-variance
`F ∈ isonormalWienerChaos W P q`,
`d_W(P.map F, N(0, 1)) ≤ √(2 / π) * √(((q - 1) / (3 q)) * (∫ ω, F ω ^ 4 ∂P - 3))`. -/
theorem wassersteinEDist_one_isonormal_le_fourthMoment
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 1 ≤ q) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) (hvar : ∫ ω, F ω ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) *
        Real.sqrt (((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, F ω ^ 4 ∂P - 3))) := by
  obtain ⟨_, hW2, hbd⟩ := fourthMoment_steinWeight_variance_le hW hq hF hvar
  have hSob := hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hF
  have hmean := hW.integral_eq_zero_of_mem_isonormalWienerChaos hq hF
  exact (wassersteinEDist_one_isonormal_le_sqrt hW hSob hmean hW2).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbd)
      (Real.sqrt_nonneg _)))

/-- For `2 ≤ q` and unit-variance `F ∈ isonormalWienerChaos W P q`, the fourth moment satisfies
`3 ≤ ∫ ω, F ω ^ 4 ∂P`. -/
theorem three_le_integral_pow_four_of_mem_isonormalWienerChaos
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {q : ℕ} (hq : 2 ≤ q) {F : Lp ℝ 2 P}
    (hF : F ∈ isonormalWienerChaos W P q) (hvar : ∫ ω, F ω ^ 2 ∂P = 1) :
    3 ≤ ∫ ω, F ω ^ 4 ∂P := by
  obtain ⟨_, _, hbd⟩ := fourthMoment_steinWeight_variance_le hW (by omega : 1 ≤ q) hF hvar
  have hnn : 0 ≤ ((q : ℝ) - 1) / (3 * (q : ℝ)) * (∫ ω, F ω ^ 4 ∂P - 3) :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans hbd
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq3 : (0 : ℝ) < 3 * (q : ℝ) := by positivity
  have hcoeff : 0 < ((q : ℝ) - 1) / (3 * (q : ℝ)) := div_pos hq1 hq3
  linarith [(mul_nonneg_iff_of_pos_left hcoeff).mp hnn]

end FourthMomentCorollaries

/-! ### 3. Exactness, Sharpness, and First-Chaos Witnesses (Standard Lean Axioms) -/

section FourthMomentWitnesses

private lemma integral_pow_two_mul_gaussianReal_zero_one (m : ℕ) :
    ∫ u : ℝ, u ^ (2 * m) ∂(gaussianReal 0 1) = ((2 * m - 1 : ℕ)‼ : ℝ) := by
  simpa only [sub_zero, NNReal.coe_one, one_pow, one_mul] using
    TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m

private lemma hasLaw_stdGaussianLinearObservable_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {h : E} (hh : ‖h‖ = 1) :
    HasLaw (stdGaussianLinearObservable E h) (gaussianReal 0 1) (stdGaussian E) := by
  have hlaw := (isIsonormalProcess_stdGaussian E).hasLaw h
  have hnn : ‖h‖₊ ^ 2 = (1 : ℝ≥0) := by
    ext; simp [hh]
  rwa [hnn] at hlaw

/-- **Second-chaos fourth-moment exactness witness (standard Lean axioms)**: on
`EuclideanSpace ℝ (Fin 2)` under `stdGaussian`, the normalized second-chaos observable
`F = (1 / √2) • H₂(W e₀)` has `∫ F = 0`, `∫ F ^ 2 = 1`, `F ∈ L⁴`, `Θ_F ∈ L²`,
`∫ F ^ 4 = 15`, `∫ (1 - Θ_F) ^ 2 = 2`, and achieves exact equality
`∫ (1 - Θ_F) ^ 2 = ((2 - 1) / (3 * 2)) * (∫ F ^ 4 - 3)`. -/
theorem exists_isonormal_second_chaos_fourth_moment_exact_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let W := stdGaussianLinearObservable E
    let P := stdGaussian E
    let hW := isIsonormalProcess_stdGaussian E
    ∃ F : Lp ℝ 2 P,
      F ∈ isonormalWienerChaos W P 2 ∧
      (∫ x, F x ∂P = 0) ∧
      (∫ x, F x ^ 2 ∂P = 1) ∧
      MemLp F 4 P ∧
      MemLp (isonormalSteinWeight hW F) 2 P ∧
      (∫ x, F x ^ 4 ∂P = 15) ∧
      (∫ x, (1 - isonormalSteinWeight hW F x) ^ 2 ∂P = 2) ∧
      (∫ x, (1 - isonormalSteinWeight hW F x) ^ 2 ∂P =
        ((2 : ℝ) - 1) / (3 * 2) * (∫ x, F x ^ 4 ∂P - 3)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let W := stdGaussianLinearObservable E
  let P := stdGaussian E
  let hW := isIsonormalProcess_stdGaussian E
  let h : E := PiLp.single (2 : ℝ≥0∞) (0 : Fin 2) (1 : ℝ)
  have hh : ‖h‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have hlaw := hasLaw_stdGaussianLinearObservable_unit hh
  let G : Lp ℝ 2 P := (hW.memLp_two_aeval_hermite 2 h).toLp (fun x ↦ aeval (W h x) (hermite 2))
  let F : Lp ℝ 2 P := (1 / Real.sqrt 2 : ℝ) • G
  have hG_c2 : G ∈ isonormalWienerChaos W P 2 :=
    hermite_mem_isonormalWienerChaos hh (hW.memLp_two_aeval_hermite 2 h).coeFn_toLp
  have hF_c2 : F ∈ isonormalWienerChaos W P 2 := (isonormalWienerChaos W P 2).smul_mem _ hG_c2
  have hh2 : hermite 2 = X ^ 2 - 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, hermite_succ, hermite_one, derivative_X]; ring
  have hF_ae : ⇑F =ᵐ[P] fun x ↦ (1 / Real.sqrt 2) * (W h x ^ 2 - 1) := by
    filter_upwards [Lp.coeFn_smul (1 / Real.sqrt 2 : ℝ) G,
      (hW.memLp_two_aeval_hermite 2 h).coeFn_toLp] with x hsm hto
    rw [hsm, Pi.smul_apply, smul_eq_mul, hto, hh2, map_sub, map_pow, aeval_X, map_one]
  have hmean : ∫ x, F x ∂P = 0 :=
    hW.integral_eq_zero_of_mem_isonormalWienerChaos (by norm_num) hF_c2
  have hint_g : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1
  have hm2 : ∫ u : ℝ, u ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simpa [Nat.doubleFactorial] using integral_pow_two_mul_gaussianReal_zero_one 1
  have hm4 : ∫ u : ℝ, u ^ 4 ∂(gaussianReal 0 1) = 3 := by
    simpa [Nat.doubleFactorial] using integral_pow_two_mul_gaussianReal_zero_one 2
  have hm6 : ∫ u : ℝ, u ^ 6 ∂(gaussianReal 0 1) = 15 := by
    have h6 := integral_pow_two_mul_gaussianReal_zero_one 3
    have hd : ((2 * 3 - 1 : ℕ)‼ : ℝ) = 15 := by
      exact_mod_cast (by decide : (2 * 3 - 1 : ℕ)‼ = 15)
    linarith
  have hm8 : ∫ u : ℝ, u ^ 8 ∂(gaussianReal 0 1) = 105 := by
    have h8 := integral_pow_two_mul_gaussianReal_zero_one 4
    have hd : ((2 * 4 - 1 : ℕ)‼ : ℝ) = 105 := by
      exact_mod_cast (by decide : (2 * 4 - 1 : ℕ)‼ = 105)
    linarith
  have hsq2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsq4 : (1 / Real.sqrt 2 : ℝ) ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq2]; norm_num
  have hvar : ∫ x, F x ^ 2 ∂P = 1 := by
    rw [integral_congr_ae (g := fun x ↦ ((1 / Real.sqrt 2) * (W h x ^ 2 - 1)) ^ 2)
        (hF_ae.mono fun x hx ↦ by dsimp only; rw [hx]),
      show (∫ x, ((1 / Real.sqrt 2) * (W h x ^ 2 - 1)) ^ 2 ∂P) =
          ∫ x, ((fun u : ℝ ↦ ((1 / Real.sqrt 2) * (u ^ 2 - 1)) ^ 2) ∘
            stdGaussianLinearObservable E h) x ∂(stdGaussian E) from rfl,
      hlaw.integral_comp (f := fun u : ℝ ↦ ((1 / Real.sqrt 2) * (u ^ 2 - 1)) ^ 2) (by fun_prop)]
    have hpoly : (fun u : ℝ ↦ ((1 / Real.sqrt 2) * (u ^ 2 - 1)) ^ 2) =
        fun u ↦ (1 / 2 : ℝ) * (u ^ 4 + (-2) * u ^ 2 + 1) := by
      ext u; rw [mul_pow, hsq2]; ring
    have hi_var : Integrable (fun u : ℝ ↦ u ^ 4 + (-2) * u ^ 2) (gaussianReal 0 1) :=
      (hint_g 4).add ((hint_g 2).const_mul (-2))
    rw [hpoly, integral_const_mul, integral_add hi_var (integrable_const 1),
      integral_add (hint_g 4) ((hint_g 2).const_mul (-2)), integral_const_mul, hm4, hm2,
      integral_const, probReal_univ, one_smul]
    norm_num
  have hF4 : MemLp F 4 P := by
    have hWh8 : MemLp (W h) 8 P := hW.memLp h (by norm_num)
    have hsq4_lp : MemLp (fun x ↦ W h x ^ 2) 4 P := by
      have hr := hWh8.norm_rpow_div (q := 2) (.inr two_ne_zero) ENNReal.ofNat_ne_top
      have hp : ((8 : ℝ≥0∞) / 2) = 4 := by
        rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num,
          ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
      rw [hp] at hr
      exact hr.congr_norm ((hW.measurable h).aestronglyMeasurable.pow 2)
        (Eventually.of_forall fun x ↦ by simp [sq_abs])
    exact (((hsq4_lp.sub (memLp_const 1)).const_mul (1 / Real.sqrt 2)).ae_eq hF_ae.symm)
  have hm4_F : ∫ x, F x ^ 4 ∂P = 15 := by
    rw [integral_congr_ae (g := fun x ↦ ((1 / Real.sqrt 2) * (W h x ^ 2 - 1)) ^ 4)
        (hF_ae.mono fun x hx ↦ by dsimp only; rw [hx]),
      show (∫ x, ((1 / Real.sqrt 2) * (W h x ^ 2 - 1)) ^ 4 ∂P) =
          ∫ x, ((fun u : ℝ ↦ ((1 / Real.sqrt 2) * (u ^ 2 - 1)) ^ 4) ∘
            stdGaussianLinearObservable E h) x ∂(stdGaussian E) from rfl,
      hlaw.integral_comp (f := fun u : ℝ ↦ ((1 / Real.sqrt 2) * (u ^ 2 - 1)) ^ 4) (by fun_prop)]
    have hpoly : (fun u : ℝ ↦ ((1 / Real.sqrt 2) * (u ^ 2 - 1)) ^ 4) =
        fun u ↦ (1 / 4 : ℝ) * (u ^ 8 + (-4) * u ^ 6 + 6 * u ^ 4 + (-4) * u ^ 2 + 1) := by
      ext u; rw [mul_pow, hsq4]; ring
    have hi1 : Integrable (fun u : ℝ ↦ u ^ 8 + (-4) * u ^ 6) (gaussianReal 0 1) :=
      (hint_g 8).add ((hint_g 6).const_mul (-4))
    have hi2 : Integrable (fun u : ℝ ↦ u ^ 8 + (-4) * u ^ 6 + 6 * u ^ 4) (gaussianReal 0 1) :=
      hi1.add ((hint_g 4).const_mul 6)
    have hi3 : Integrable
        (fun u : ℝ ↦ u ^ 8 + (-4) * u ^ 6 + 6 * u ^ 4 + (-4) * u ^ 2) (gaussianReal 0 1) :=
      hi2.add ((hint_g 2).const_mul (-4))
    rw [hpoly, integral_const_mul, integral_add hi3 (integrable_const 1),
      integral_add hi2 ((hint_g 2).const_mul (-4)), integral_add hi1 ((hint_g 4).const_mul 6),
      integral_add (hint_g 8) ((hint_g 6).const_mul (-4)),
      integral_const_mul, integral_const_mul, integral_const_mul, hm8, hm6, hm4, hm2,
      integral_const, probReal_univ, one_smul]
    norm_num
  have hW_ae : isonormalSteinWeight hW F =ᵐ[P] fun x ↦ W h x ^ 2 := by
    let U : Lp E 2 P := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h).compLp
      ((hW.memLp_two_aeval_hermite 1 h).toLp (fun ω ↦ aeval (W h ω) (hermite 1)))
    have hDG : isonormalDeriv W P G = (2 : ℝ) • U := by
      simpa only [Nat.cast_ofNat] using
        (hW.isCylindricalObservable_hermite hh 2).hasIsonormalDeriv.isonormalDeriv_eq hW
    have hDF : isonormalDeriv W P F = (1 / Real.sqrt 2 : ℝ) • isonormalDeriv W P G :=
      isonormalDeriv_smul hW (1 / Real.sqrt 2) G
    have h1 := Lp.coeFn_smul (1 / Real.sqrt 2 : ℝ) (isonormalDeriv W P G)
    have h2 := Lp.coeFn_smul (2 : ℝ) U
    have h3 := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h).coeFn_compLp
      ((hW.memLp_two_aeval_hermite 1 h).toLp (fun ω ↦ aeval (W h ω) (hermite 1)))
    have h4 := (hW.memLp_two_aeval_hermite 1 h).coeFn_toLp
    filter_upwards [isonormalSteinWeight_ae_eq_of_mem_isonormalWienerChaos hW (by norm_num) hF_c2,
      h1, h2, h3, h4] with x hst hsm1 hsm2 hc hto
    have hDF_x : isonormalDeriv W P F x = ((1 / Real.sqrt 2) * (2 * W h x)) • h := by
      rw [hDF, hsm1, Pi.smul_apply, hDG]
      change (1 / Real.sqrt 2 : ℝ) • ((2 : ℝ) • U) x = _
      rw [hsm2, Pi.smul_apply]
      have hUx : U x = W h x • h := by
        dsimp only [U]
        rw [hc, hto, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, hermite_one, aeval_X]
      rw [hUx, smul_smul, smul_smul, mul_assoc]
    rw [hst, hDF_x, norm_smul, Real.norm_eq_abs, hh, mul_one, sq_abs, mul_pow, mul_pow, hsq2]
    norm_num; ring
  have hW_lp2 : MemLp (isonormalSteinWeight hW F) 2 P := by
    have hWh4 : MemLp (W h) 4 P := hW.memLp h (by norm_num)
    have hsq2_lp : MemLp (fun x ↦ W h x ^ 2) 2 P := by
      have hr := hWh4.norm_rpow_div (q := 2) (.inr two_ne_zero) ENNReal.ofNat_ne_top
      have hp : ((4 : ℝ≥0∞) / 2) = 2 := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
      rw [hp] at hr
      exact hr.congr_norm ((hW.measurable h).aestronglyMeasurable.pow 2)
        (Eventually.of_forall fun x ↦ by simp [sq_abs])
    exact hsq2_lp.ae_eq hW_ae.symm
  have hW_var : ∫ x, (1 - isonormalSteinWeight hW F x) ^ 2 ∂P = 2 := by
    rw [integral_congr_ae (g := fun x ↦ (1 - W h x ^ 2) ^ 2)
        (hW_ae.mono fun x hx ↦ by dsimp only; rw [hx]),
      show (∫ x, (1 - W h x ^ 2) ^ 2 ∂P) =
          ∫ x, ((fun u : ℝ ↦ (1 - u ^ 2) ^ 2) ∘
            stdGaussianLinearObservable E h) x ∂(stdGaussian E) from rfl,
      hlaw.integral_comp (f := fun u : ℝ ↦ (1 - u ^ 2) ^ 2) (by fun_prop)]
    have hpoly : (fun u : ℝ ↦ (1 - u ^ 2) ^ 2) = fun u ↦ 1 + (-2) * u ^ 2 + u ^ 4 := by
      ext u; ring
    have hi_w : Integrable (fun u : ℝ ↦ 1 + (-2) * u ^ 2) (gaussianReal 0 1) :=
      (integrable_const 1).add ((hint_g 2).const_mul (-2))
    rw [hpoly, integral_add hi_w (hint_g 4),
      integral_add (integrable_const 1) ((hint_g 2).const_mul (-2)), integral_const_mul,
      integral_const, probReal_univ, one_smul, hm2, hm4]
    norm_num
  refine ⟨F, hF_c2, hmean, hvar, hF4, hW_lp2, hm4_F, hW_var, ?_⟩
  rw [hW_var, hm4_F]; norm_num

/-- **Unit-variance hypothesis sharpness witness (standard Lean axioms)**: on
`EuclideanSpace ℝ (Fin 2)` under `stdGaussian`, `F = √2 • toL2Isometry e₀ ∈ ℋ₁(W, P)` has
`∫ F ^ 2 = 2 ≠ 1`, `∫ (1 - Θ_F) ^ 2 = 1`, and strictly violates the `q = 1` fourth-moment bound
(`0 < 1`). -/
theorem exists_isonormal_fourth_moment_unit_variance_sharpness :
    let E := EuclideanSpace ℝ (Fin 2)
    let W := stdGaussianLinearObservable E
    let P := stdGaussian E
    let hW := isIsonormalProcess_stdGaussian E
    ∃ F : Lp ℝ 2 P,
      F ∈ isonormalWienerChaos W P 1 ∧
      (∫ x, F x ^ 2 ∂P = 2) ∧
      (∫ x, F x ^ 2 ∂P ≠ 1) ∧
      (∫ x, (1 - isonormalSteinWeight hW F x) ^ 2 ∂P = 1) ∧
      ((1 : ℝ) - 1) / (3 * 1) * (∫ x, F x ^ 4 ∂P - 3) <
        ∫ x, (1 - isonormalSteinWeight hW F x) ^ 2 ∂P := by
  let E := EuclideanSpace ℝ (Fin 2)
  let W := stdGaussianLinearObservable E
  let P := stdGaussian E
  let hW := isIsonormalProcess_stdGaussian E
  let h : E := PiLp.single (2 : ℝ≥0∞) (0 : Fin 2) (1 : ℝ)
  have hh : ‖h‖ = 1 := by rw [PiLp.norm_single, norm_one]
  let F : Lp ℝ 2 P := (Real.sqrt 2 : ℝ) • hW.toL2Isometry h
  have hF_c1 : F ∈ isonormalWienerChaos W P 1 :=
    (isonormalWienerChaos W P 1).smul_mem _ (hW.toL2Isometry_mem_isonormalWienerChaos_one h)
  have hF_ae : ⇑F =ᵐ[P] fun x ↦ Real.sqrt 2 * W h x := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt 2 : ℝ) (hW.toL2Isometry h),
      hW.coeFn_toL2Isometry h] with x hsm hto
    rw [hsm, Pi.smul_apply, smul_eq_mul, hto]
  have hvar : ∫ x, F x ^ 2 ∂P = 2 := by
    have hsq : ∫ x, F x ^ 2 ∂P = (Real.sqrt 2) ^ 2 * ∫ x, W h x ^ 2 ∂P := by
      rw [integral_congr_ae (g := fun x ↦ (Real.sqrt 2) ^ 2 * W h x ^ 2)
          (hF_ae.mono fun x hx ↦ by dsimp only; rw [hx, mul_pow]), integral_const_mul]
    rw [hsq, Real.sq_sqrt (by norm_num), hW.integral_sq h, hh]; norm_num
  have hW_ae : isonormalSteinWeight hW F =ᵐ[P] fun _ ↦ (2 : ℝ) := by
    have hDF : isonormalDeriv W P F = (Real.sqrt 2 : ℝ) • Lp.const 2 P h := by
      rw [isonormalDeriv_smul hW, hW.isonormalDeriv_toL2Isometry h]
    filter_upwards [isonormalSteinWeight_ae_eq_of_mem_isonormalWienerChaos hW one_ne_zero hF_c1,
      Lp.coeFn_smul (Real.sqrt 2 : ℝ) (Lp.const 2 P h),
      Lp.coeFn_const 2 P h] with x hst hsm hc
    rw [hst, hDF, hsm, Pi.smul_apply, hc, Function.const_apply, norm_smul, Real.norm_eq_abs, hh,
      mul_one, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  have hW_var : ∫ x, (1 - isonormalSteinWeight hW F x) ^ 2 ∂P = 1 := by
    have hcongr : (fun x ↦ (1 - isonormalSteinWeight hW F x) ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
      hW_ae.mono fun x hx ↦ by dsimp only; rw [hx]; norm_num
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  refine ⟨F, hF_c1, hvar, by rw [hvar]; norm_num, hW_var, ?_⟩
  rw [hW_var]; norm_num

/-- **First-chaos `𝔻^{1,4}` and `-D L⁻¹` `L⁴` regularity (standard Lean axioms)**: for every
`h : H`, `hW.toL2Isometry h` lies in `InIsonormalSobolevFour W P` and
`isonormalNegDerivPseudoInvOU hW (hW.toL2Isometry h)` lies in `L⁴(P; H)` directly via
`isonormalNegDerivPseudoInvOU_of_mem_isonormalWienerChaos`. -/
theorem isonormal_first_chaos_memLp_negDerivPseudoInvOU
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) (h : H) :
    InIsonormalSobolevFour W P (hW.toL2Isometry h) ∧
      MemLp (isonormalNegDerivPseudoInvOU hW (hW.toL2Isometry h)) 4 P := by
  have := hW.isProbabilityMeasure
  let F : Lp ℝ 2 P := hW.toL2Isometry h
  have hF_sob : InIsonormalSobolev W P F := (hW.hasIsonormalDeriv_toL2Isometry h).inIsonormalSobolev
  have hF_4 : MemLp F 4 P := (hW.memLp h (by norm_num)).ae_eq (hW.coeFn_toL2Isometry h).symm
  have hDF_4 : MemLp (isonormalDeriv W P F) 4 P := by
    dsimp only [F]
    rw [hW.isonormalDeriv_toL2Isometry h]
    exact (memLp_const h).ae_eq (Lp.coeFn_const 2 P h).symm
  have hOU_eq : isonormalNegDerivPseudoInvOU hW F = isonormalDeriv W P F := by
    rw [isonormalNegDerivPseudoInvOU_of_mem_isonormalWienerChaos hW one_ne_zero
      (hW.toL2Isometry_mem_isonormalWienerChaos_one h)]
    simp [F]
  refine ⟨inIsonormalSobolevFour_iff.mpr ⟨hF_sob, hF_4, hDF_4⟩, ?_⟩
  rw [hOU_eq]
  exact hDF_4

end FourthMomentWitnesses

end ProbabilityTheory

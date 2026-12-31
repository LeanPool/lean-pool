/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/NourdinPeccati.lean
-/

public import LeanPool.GaussianFourthMoment.ClarkOconeSteinBasic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import LeanPool.GaussianFourthMoment.HermiteSobolev

/-!
# The pseudo-inverse Ornstein–Uhlenbeck operator and the Stein weight on a Wiener chaos

On a finite product `γ^ι` of standard Gaussian measures, this file computes `pseudoInvOU` on each
Wiener chaos, proves the duality between this operator and the Malliavin derivative, and gives a
formula for the Malliavin–Stein weight of an element of a fixed chaos.

## Main declarations

* `ProbabilityTheory.pseudoInvOU_wienerChaosProj`,
  `ProbabilityTheory.pseudoInvOU_eq_inv_smul_of_mem_wienerChaosSubmodule`: on the chaos of order
  `n ≠ 0` the operator is multiplication by `n⁻¹`.
* `ProbabilityTheory.inMalliavinSobolev_pseudoInvOU`,
  `ProbabilityTheory.gaussianHermitePiBasis_repr_malliavinDeriv_pseudoInvOU`: the image of the
  operator is in the domain of the derivative, with the Hermite coefficients of the derivative.
* `ProbabilityTheory.sum_integral_hasMalliavinDerivative_mul_pseudoInvOU_eq`,
  `ProbabilityTheory.sum_integral_malliavinDeriv_mul_pseudoInvOU_eq`: the duality formula for
  centered `F`.
* `ProbabilityTheory.inMalliavinSobolev_of_mem_wienerChaosSubmodule`,
  `ProbabilityTheory.malliavinDeriv_pseudoInvOU_of_mem_wienerChaosSubmodule`,
  `ProbabilityTheory.malliavinSteinWeight_ae_eq_of_mem_wienerChaosSubmodule`: on a fixed chaos, the
  domain of the derivative and the formula for the weight.
* `ProbabilityTheory.hasFiniteMoment_one_gaussianReal`: the standard Gaussian measure on `ℝ` has a
  finite first moment.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology lp

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

/-! ### 1. Spectral Properties of `pseudoInvOU` -/

section SpectralPseudoInvOU

variable {ι : Type*} [Fintype ι]

/-- Eigenvalue action of `pseudoInvOU ι` on the `n`-th Wiener chaos projection. -/
theorem pseudoInvOU_wienerChaosProj (n : ℕ) (F : Lp ℝ 2 γ^[ι]) :
    pseudoInvOU ι (wienerChaosProj ι n F) =
      if n = 0 then 0 else (n : ℝ)⁻¹ • wienerChaosProj ι n F := by
  apply (TauCeti.gaussianHermitePiBasis ℝ ι).repr.injective
  ext a
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl, gaussianHermitePiBasis_repr_pseudoInvOU,
      gaussianHermitePiBasis_repr_wienerChaosProj, map_zero, FunLike.coe_zero, Pi.zero_apply]
    by_cases h0 : multiIndexDeg a = 0
    · rw [ite_eq_left h0]
    · have ha : a ∉ multiIndexFiber ι 0 := by
        rw [mem_multiIndexFiber_iff, ← multiIndexDeg_apply]; exact h0
      rw [ite_eq_right h0, ite_eq_right ha, mul_zero]
  · rw [ite_eq_right hn, gaussianHermitePiBasis_repr_pseudoInvOU,
      gaussianHermitePiBasis_repr_wienerChaosProj, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, gaussianHermitePiBasis_repr_wienerChaosProj]
    by_cases ha : a ∈ multiIndexFiber ι n
    · have hdeg : multiIndexDeg a = n := by
        rw [multiIndexDeg_apply]; exact mem_multiIndexFiber_iff.mp ha
      rw [hdeg, ite_eq_right hn, ite_eq_left ha]
    · rw [ite_eq_right ha, mul_zero, mul_zero, ite_self]

/-- On any nonzero Wiener chaos `wienerChaosSubmodule ι n` (`n ≠ 0`), `pseudoInvOU ι` acts as
scalar multiplication by `n⁻¹`. -/
theorem pseudoInvOU_eq_inv_smul_of_mem_wienerChaosSubmodule {n : ℕ} (hn : n ≠ 0)
    {F : Lp ℝ 2 γ^[ι]} (hF : F ∈ wienerChaosSubmodule ι n) :
    pseudoInvOU ι F = (n : ℝ)⁻¹ • F := by
  rw [← wienerChaosProj_eq_self_of_mem hF, pseudoInvOU_wienerChaosProj, ite_eq_right hn]

private lemma summable_degree_mul_norm_repr_pseudoInvOU_sq (F : Lp ℝ 2 γ^[ι]) :
    Summable (fun a : ι → ℕ ↦
      (∑ i : ι, (a i : ℝ)) *
        ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr (pseudoInvOU ι F) a‖ ^ 2) := by
  let B := TauCeti.gaussianHermitePiBasis ℝ ι
  have hparseval : Summable (fun a : ι → ℕ ↦ ‖B.repr F a‖ ^ 2) := by
    simpa only [B.repr_apply_apply] using (B.hasSum_norm_inner_sq F).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun a ↦ ?_) hparseval
  dsimp only [B]
  rw [gaussianHermitePiBasis_repr_pseudoInvOU]
  split_ifs with h0
  · rw [norm_zero, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
  · have hdeg_eq : (∑ i : ι, (a i : ℝ)) = (multiIndexDeg a : ℝ) := by
      rw [multiIndexDeg_apply, Nat.cast_sum]
    have hpos : (1 : ℝ) ≤ (multiIndexDeg a : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hne : (multiIndexDeg a : ℝ) ≠ 0 := by positivity
    rw [hdeg_eq, norm_mul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow,
      ← mul_assoc]
    have hmul : (multiIndexDeg a : ℝ) * ((multiIndexDeg a : ℝ) ^ 2)⁻¹ =
        (multiIndexDeg a : ℝ)⁻¹ := by field_simp
    rw [hmul]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpos) (sq_nonneg _)).trans_eq
      (one_mul _)

end SpectralPseudoInvOU

/-! ### 2. Malliavin–Sobolev Regularity and Inverse-OU Dirichlet Duality -/

section InverseOUDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `pseudoInvOU ι` maps every `F ∈ L²(γ^ι)` into the Malliavin–Sobolev space `D^{1,2}(γ^ι)`. -/
theorem inMalliavinSobolev_pseudoInvOU (F : Lp ℝ 2 γ^[ι]) :
    InMalliavinSobolev (pseudoInvOU ι F) :=
  (inMalliavinSobolev_iff_summable (pseudoInvOU ι F)).mpr
    (summable_degree_mul_norm_repr_pseudoInvOU_sq F)

/-- Multivariate Hermite coordinate formula for the weak Malliavin derivative of `pseudoInvOU ι F`:
`⟨Ψ_b, (D K_OU F)_i⟩ = √(b_i + 1) * (|b| + 1)⁻¹ * ⟨Ψ_{b + e_i}, F⟩`. -/
theorem gaussianHermitePiBasis_repr_malliavinDeriv_pseudoInvOU
    (F : Lp ℝ 2 γ^[ι]) (i : ι) (b : ι → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr (malliavinDeriv (pseudoInvOU ι F) i) b =
      Real.sqrt ((b i + 1 : ℕ) : ℝ) * ((multiIndexDeg b + 1 : ℕ) : ℝ)⁻¹ *
        (TauCeti.gaussianHermitePiBasis ℝ ι).repr F (Function.update b i (b i + 1)) := by
  have hmal := (inMalliavinSobolev_pseudoInvOU F).hasMalliavinDerivative
  rw [hmal.gaussianHermitePiBasis_repr_eq i b, gaussianHermitePiBasis_repr_pseudoInvOU,
    multiIndexDeg_update_succ, ite_eq_right (Nat.succ_ne_zero _), mul_assoc]

/-- **Inverse-OU Dirichlet duality (`HasMalliavinDerivative` form)**: for any centered
`F ∈ L²(γ^ι)` (`∫ F dγ^ι = 0`) and any `G` with weak Malliavin derivative `DG`,
`∑ i : ι, ∫ DG i x * malliavinDeriv (pseudoInvOU ι F) i x ∂γ^ι = ∫ G x * F x ∂γ^ι`. -/
theorem sum_integral_hasMalliavinDerivative_mul_pseudoInvOU_eq
    {F G : Lp ℝ 2 γ^[ι]} {DG : ι → Lp ℝ 2 γ^[ι]}
    (hmean : ∫ x, F x ∂γ^[ι] = 0) (hG : HasMalliavinDerivative G DG) :
    ∑ i : ι, ∫ x, DG i x * malliavinDeriv (pseudoInvOU ι F) i x ∂γ^[ι] =
      ∫ x, G x * F x ∂γ^[ι] := by
  let B := TauCeti.gaussianHermitePiBasis ℝ ι
  have hcoord : ∀ i : ι, HasSum
      (fun a : ι → ℕ ↦ (a i : ℝ) *
        (if multiIndexDeg a = 0 then 0 else (multiIndexDeg a : ℝ)⁻¹) *
        (B.repr G a * B.repr F a))
      (∫ x, DG i x * malliavinDeriv (pseudoInvOU ι F) i x ∂γ^[ι]) := fun i ↦ by
    have hin_eq : ∫ x, DG i x * malliavinDeriv (pseudoInvOU ι F) i x ∂γ^[ι] =
        inner ℝ (DG i) (malliavinDeriv (pseudoInvOU ι F) i) := by
      rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    rw [hin_eq, ← B.repr.inner_map_map]
    have hlp := lp.hasSum_inner (𝕜 := ℝ) (B.repr (DG i))
      (B.repr (malliavinDeriv (pseudoInvOU ι F) i))
    let f : (ι → ℕ) → (ι → ℕ) := fun b ↦ Function.update b i (b i + 1)
    rw [← hasSum_update_succ_iff i (fun a ha ↦ by simp [ha])]
    refine hlp.congr_fun fun b ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp only [B]
    rw [hG.gaussianHermitePiBasis_repr_eq i b,
      gaussianHermitePiBasis_repr_malliavinDeriv_pseudoInvOU F i b]
    have hfb_i : f b i = b i + 1 := Function.update_self i (b i + 1) b
    have hfb_deg : multiIndexDeg (f b) = multiIndexDeg b + 1 := multiIndexDeg_update_succ b i
    change (f b i : ℝ) * (if multiIndexDeg (f b) = 0 then 0 else (multiIndexDeg (f b) : ℝ)⁻¹) *
        (B.repr G (f b) * B.repr F (f b)) =
      (Real.sqrt ((b i + 1 : ℕ) : ℝ) * ((multiIndexDeg b + 1 : ℕ) : ℝ)⁻¹ * B.repr F (f b)) *
        (Real.sqrt ((b i + 1 : ℕ) : ℝ) * B.repr G (f b))
    rw [hfb_i, hfb_deg, ite_eq_right (Nat.succ_ne_zero _)]
    have hsq : Real.sqrt ((b i + 1 : ℕ) : ℝ) * Real.sqrt ((b i + 1 : ℕ) : ℝ) =
        ((b i + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    linear_combination ((multiIndexDeg b + 1 : ℕ) : ℝ)⁻¹ * B.repr F (f b) * B.repr G (f b) *
      hsq.symm
  have hsum_lhs := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  have hsum_rhs : HasSum (fun a : ι → ℕ ↦ B.repr G a * B.repr F a)
      (∫ x, G x * F x ∂γ^[ι]) := by
    have hin_GF : ∫ x, G x * F x ∂γ^[ι] = inner ℝ F G := by
      rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun _ ↦ rfl)
    rw [hin_GF, ← B.repr.inner_map_map F G]
    refine (lp.hasSum_inner (𝕜 := ℝ) (B.repr F) (B.repr G)).congr_fun fun a ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
  have hF0 : B.repr F 0 = 0 := by rw [gaussianHermitePiBasis_repr_zero, hmean]
  refine hsum_lhs.unique (hsum_rhs.congr_fun fun a ↦ ?_)
  by_cases ha0 : multiIndexDeg a = 0
  · rcases multiIndexDeg_eq_zero_iff.mp ha0 with rfl
    simp [hF0]
  · simp_rw [ite_eq_right ha0]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hdeg_eq : (∑ i : ι, (a i : ℝ)) = (multiIndexDeg a : ℝ) := by
      rw [multiIndexDeg_apply, Nat.cast_sum]
    rw [hdeg_eq, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ha0), one_mul]

/-- **Inverse-OU Dirichlet duality**: for any centered `F ∈ L²(γ^ι)` (`∫ F dγ^ι = 0`) and any
`G ∈ D^{1,2}(γ^ι)`,
`∑ i : ι, ∫ malliavinDeriv G i x * malliavinDeriv (pseudoInvOU ι F) i x ∂γ^ι = ∫ G x * F x ∂γ^ι`. -/
theorem sum_integral_malliavinDeriv_mul_pseudoInvOU_eq
    {F G : Lp ℝ 2 γ^[ι]} (hmean : ∫ x, F x ∂γ^[ι] = 0) (hG : InMalliavinSobolev G) :
    ∑ i : ι, ∫ x, malliavinDeriv G i x * malliavinDeriv (pseudoInvOU ι F) i x ∂γ^[ι] =
      ∫ x, G x * F x ∂γ^[ι] :=
  sum_integral_hasMalliavinDerivative_mul_pseudoInvOU_eq hmean hG.hasMalliavinDerivative

end InverseOUDuality

/-! ### 3. Malliavin–Stein Covariance Identity and Single Wiener Chaos -/

section MalliavinSteinCovariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every element of a fixed Wiener chaos `wienerChaosSubmodule ι n` belongs to
`D^{1,2}(γ^ι)`. -/
theorem inMalliavinSobolev_of_mem_wienerChaosSubmodule {n : ℕ} {F : Lp ℝ 2 γ^[ι]}
    (hF : F ∈ wienerChaosSubmodule ι n) : InMalliavinSobolev F := by
  rw [inMalliavinSobolev_iff_summable]
  refine summable_of_ne_finset_zero (s := multiIndexFiber ι n) fun a ha ↦ ?_
  rw [← wienerChaosProj_eq_self_of_mem hF, gaussianHermitePiBasis_repr_wienerChaosProj,
    ite_eq_right ha]
  simp

/-- On `wienerChaosSubmodule ι n` (`n ≠ 0`), `malliavinDeriv (pseudoInvOU ι F) i =
n⁻¹ • malliavinDeriv F i`. -/
theorem malliavinDeriv_pseudoInvOU_of_mem_wienerChaosSubmodule {n : ℕ} (hn : n ≠ 0)
    {F : Lp ℝ 2 γ^[ι]} (hF : F ∈ wienerChaosSubmodule ι n) (i : ι) :
    malliavinDeriv (pseudoInvOU ι F) i = (n : ℝ)⁻¹ • malliavinDeriv F i := by
  have hmal : HasMalliavinDerivative ((n : ℝ)⁻¹ • F) ((n : ℝ)⁻¹ • malliavinDeriv F) :=
    (inMalliavinSobolev_of_mem_wienerChaosSubmodule hF).hasMalliavinDerivative.smul (n : ℝ)⁻¹
  rw [pseudoInvOU_eq_inv_smul_of_mem_wienerChaosSubmodule hn hF, hmal.malliavinDeriv_eq,
    Pi.smul_apply]

/-- On `wienerChaosSubmodule ι n` (`n ≠ 0`), the Malliavin–Stein weight simplifies almost
everywhere to `n⁻¹ * ∑ i : ι, (malliavinDeriv F i x) ^ 2`. -/
theorem malliavinSteinWeight_ae_eq_of_mem_wienerChaosSubmodule {n : ℕ} (hn : n ≠ 0)
    {F : Lp ℝ 2 γ^[ι]} (hF : F ∈ wienerChaosSubmodule ι n) :
    malliavinSteinWeight F =ᵐ[γ^[ι]]
      fun x ↦ (n : ℝ)⁻¹ * ∑ i : ι, (malliavinDeriv F i x) ^ 2 := by
  have hsmul : ∀ᵐ x ∂γ^[ι], ∀ i : ι,
      malliavinDeriv (pseudoInvOU ι F) i x = (n : ℝ)⁻¹ * malliavinDeriv F i x :=
    ae_all_iff.mpr fun i ↦ by
      rw [malliavinDeriv_pseudoInvOU_of_mem_wienerChaosSubmodule hn hF i]
      filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (malliavinDeriv F i)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hsmul] with x hx
  rw [malliavinSteinWeight_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx i]; ring

end MalliavinSteinCovariance

/-! ### 4. First Moment of the Standard Gaussian Measure -/

section GaussianFirstMoment

/-- The standard Gaussian measure `gaussianReal 0 1` on `ℝ` has finite first moment. -/
theorem hasFiniteMoment_one_gaussianReal :
    TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
    measurable_edist_right.aestronglyMeasurable]
  exact (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
    (.of_forall fun y ↦ by simp [edist_comm 0 y, eDist_eq_eNorm_sub])).mp
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)

end GaussianFirstMoment

end ProbabilityTheory

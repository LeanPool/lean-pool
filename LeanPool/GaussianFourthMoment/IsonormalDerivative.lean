/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/IsonormalChaos/Derivative.lean
-/

public import LeanPool.GaussianFourthMoment.DerivativeSkorokhod
public import LeanPool.GaussianFourthMoment.IsonormalChaos
public import LeanPool.GaussianFourthMoment.ObservableGrowth

import LeanPool.GaussianFourthMoment.HermiteSobolev
import LeanPool.GaussianFourthMoment.Poincare
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Wiener chaos and Malliavin derivative of an isonormal Gaussian process

For an isonormal Gaussian process `W` over a real inner product space `H`, this file defines the
Wiener chaos of order `q` as a closed subspace of `L²(P)` and the Malliavin derivative as the
closure of the derivative on smooth functions of finitely many Gaussian variables. It proves
integration by parts, uniqueness and linearity of the derivative, and the Poincaré inequality. The
space `H` is not assumed to be finite-dimensional.

## Main declarations

* `ProbabilityTheory.IsIsonormalProcess.hasLaw_orthonormal_pi`,
  `ProbabilityTheory.IsIsonormalProcess.measurePreserving_orthonormal_pi`,
  `ProbabilityTheory.IsIsonormalProcess.hasLaw_pair`: the law of `W` on a finite orthonormal family
  and on two unit vectors.
* `ProbabilityTheory.IsIsonormalProcess.integral_hermite_mul_hermite`: the integral of
  `H_m (W h₁) * H_n (W h₂)` for unit vectors.
* `ProbabilityTheory.isonormalWienerChaos`, `ProbabilityTheory.hermite_mem_isonormalWienerChaos`,
  `ProbabilityTheory.IsIsonormalProcess.toL2Isometry_mem_isonormalWienerChaos_one`,
  `ProbabilityTheory.IsIsonormalProcess.integral_eq_zero_of_mem_isonormalWienerChaos`: the chaos of
  order `q`, some of its elements, and the mean when `1 ≤ q`.
* `ProbabilityTheory.IsCylindricalObservable`, `ProbabilityTheory.HasIsonormalDeriv`,
  `ProbabilityTheory.InIsonormalSobolev`, `ProbabilityTheory.isonormalDeriv`: smooth functions of
  finitely many Gaussian variables, the Malliavin derivative and its domain.
* `ProbabilityTheory.HasIsonormalDeriv.of_tendsto`,
  `ProbabilityTheory.HasIsonormalDeriv.integral_inner_cylindrical_eq`,
  `ProbabilityTheory.HasIsonormalDeriv.unique`: closedness, integration by parts and uniqueness.
* `ProbabilityTheory.IsIsonormalProcess.isonormalDeriv_toL2Isometry`: the derivative of `W h` is the
  constant `h`.
* `ProbabilityTheory.HasIsonormalDeriv.variance_le_norm_sq`,
  `ProbabilityTheory.InIsonormalSobolev.variance_le_norm_isonormalDeriv_sq`: the Poincaré
  inequality.
* `ProbabilityTheory.HasIsonormalDeriv.comp_orthonormal_pi`: the derivative of a function of
  finitely many Gaussian variables, from the weak derivative on `Fin m → ℝ`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

/-! ### 1. Orthonormal Tuple Law and Correlated Hermite Covariance -/

section OrthonormalLawAndHermite

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}

private lemma norm_sum_smul_sq_of_orthonormal {ι : Type*} [Fintype ι] {e : ι → H}
    (he : Orthonormal ℝ e) (c : ι → ℝ) :
    ‖∑ i : ι, c i • e i‖ ^ 2 = ∑ i : ι, c i ^ 2 := by
  classical
  have hite := orthonormal_iff_ite.mp he
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  have hterm : ∀ j ∈ Finset.univ, ⟪c i • e i, c j • e j⟫ = if i = j then c i ^ 2 else 0 :=
    fun j _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, hite i j]
      split_ifs with hij <;> [subst hij; skip] <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq Finset.univ i,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]

private lemma integral_Lp_eq_inner {P : Measure Ω} [IsFiniteMeasure P] (G : Lp ℝ 2 P) :
    ∫ ω, G ω ∂P = inner ℝ (Lp.const 2 P (1 : ℝ)) G := by
  rw [L2.inner_def]
  refine integral_congr_ae ((Lp.coeFn_const 2 P (1 : ℝ)).mono fun ω hω ↦ ?_)
  change G ω = inner ℝ ((Lp.const 2 P (1 : ℝ)) ω) (G ω)
  rw [RCLike.inner_apply, conj_trivial, hω, Function.const_apply, mul_one]

/-- For an isonormal Gaussian process `W` and any finite orthonormal family `e : ι → H`, the
coordinate tuple `ω ↦ (fun i ↦ W (e i) ω)` has product standard Gaussian law `γ^[ι]`. -/
theorem IsIsonormalProcess.hasLaw_orthonormal_pi {ι : Type*} [Fintype ι]
    (hW : IsIsonormalProcess W P) {e : ι → H} (he : Orthonormal ℝ e) :
    HasLaw (fun ω (i : ι) ↦ W (e i) ω) γ^[ι] P := by
  have := hW.isProbabilityMeasure
  let Φ : Ω → ι → ℝ := fun ω i ↦ W (e i) ω
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i ↦ hW.measurable (e i)
  refine ⟨hΦ.aemeasurable, ?_⟩
  let L : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  refine L.map_measurableEquiv_injective ?_
  change (P.map Φ).map (WithLp.toLp 2) = γ^[ι].map (WithLp.toLp 2)
  rw [map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) hΦ]
  apply Measure.ext_of_charFun; ext t
  let v : H := ∑ i : ι, t.ofLp i • e i
  rw [charFun_stdGaussian, charFun_apply,
    integral_map ((by fun_prop : Measurable (WithLp.toLp 2 : (ι → ℝ) → _)).comp hΦ).aemeasurable
      (by fun_prop)]
  have hlhs : (fun x : Ω ↦ Complex.exp (↑⟪(WithLp.toLp 2 ∘ Φ) x, t⟫ * Complex.I)) =
      fun x : Ω ↦ Complex.exp (↑(1 : ℝ) * ↑(W v x) * Complex.I) := by
    ext ω; congr 1
    simp [Function.comp_apply, PiLp.inner_apply, Φ, v, map_sum, map_smul, Finset.sum_apply,
      smul_eq_mul]
  have hmap_v : ∫ x : Ω, Complex.exp (↑(1 : ℝ) * ↑(W v x) * Complex.I) ∂P =
      charFun (P.map (W v)) (1 : ℝ) := by
    rw [charFun_apply_real, integral_map (hW.measurable v).aemeasurable (by fun_prop)]
  have hnorm_v : ‖v‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [norm_sum_smul_sq_of_orthonormal he, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ (sq_abs (t.ofLp i)).symm.trans (by simp [Real.norm_eq_abs])
  rw [hlhs, hmap_v, (hW.hasLaw v).map_eq, charFun_gaussianReal]
  congr 1
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, one_pow, mul_one,
    zero_sub, NNReal.coe_pow, coe_nnNorm]
  rw [← Complex.ofReal_pow, hnorm_v, Complex.ofReal_pow]; ring

/-- For an isonormal Gaussian process `W` and any finite orthonormal family `e : ι → H`, the
coordinate evaluation `ω ↦ (fun i ↦ W (e i) ω)` is measure-preserving from `P` to `γ^[ι]`. -/
theorem IsIsonormalProcess.measurePreserving_orthonormal_pi {ι : Type*} [Fintype ι]
    (hW : IsIsonormalProcess W P) {e : ι → H} (he : Orthonormal ℝ e) :
    MeasurePreserving (fun ω (i : ι) ↦ W (e i) ω) P γ^[ι] :=
  ⟨measurable_pi_iff.mpr fun i ↦ hW.measurable (e i), (hW.hasLaw_orthonormal_pi he).map_eq⟩

/-- Joint correlated planar Gaussian law of `(W h₁, W h₂)` for unit vectors `h₁, h₂ : H` under any
isonormal Gaussian process `W`. -/
theorem IsIsonormalProcess.hasLaw_pair (hW : IsIsonormalProcess W P)
    {h₁ h₂ : H} (hh₁ : ‖h₁‖ = 1) (hh₂ : ‖h₂‖ = 1) :
    HasLaw (fun ω ↦ (W h₁ ω, W h₂ ω))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          (p.1, inner ℝ h₁ h₂ * p.1 + Real.sqrt (1 - inner ℝ h₁ h₂ ^ 2) * p.2))) P := by
  have := hW.isProbabilityMeasure
  set ρ : ℝ := inner ℝ h₁ h₂
  have hρ_abs : |ρ| ≤ 1 := by simpa [hh₁, hh₂] using abs_real_inner_le_norm h₁ h₂
  have hρ2 : ρ ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_one₀ (abs_nonneg ρ) hρ_abs (n := 2)
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ2 : ρ ^ 2 + σ ^ 2 = 1 := by dsimp only [σ]; linarith [Real.sq_sqrt (sub_nonneg.mpr hρ2)]
  have hmeas_pair : Measurable (fun ω ↦ (W h₁ ω, W h₂ ω)) :=
    (hW.measurable h₁).prodMk (hW.measurable h₂)
  refine ⟨hmeas_pair.aemeasurable, ?_⟩
  apply Measure.ext_of_charFunDual; ext L
  rw [charFunDual_apply, integral_map hmeas_pair.aemeasurable (by fun_prop),
    charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
  set t₁ : ℝ := L (1, 0); set t₂ : ℝ := L (0, 1)
  have hL_eq : ∀ a b : ℝ, L (a, b) = t₁ * a + t₂ * b := fun a b ↦ by
    have hab : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm b]
  let v : H := t₁ • h₁ + t₂ • h₂
  have hlhs : (fun x : Ω ↦ Complex.exp (↑(L (W h₁ x, W h₂ x)) * Complex.I)) =
      fun x : Ω ↦ Complex.exp (↑(1 : ℝ) * ↑(W v x) * Complex.I) := by
    ext ω; rw [hL_eq]; congr 1; simp [v, smul_eq_mul]
  have hmap_v : ∫ x : Ω, Complex.exp (↑(1 : ℝ) * ↑(W v x) * Complex.I) ∂P =
      charFun (P.map (W v)) (1 : ℝ) := by
    rw [charFun_apply_real, integral_map (hW.measurable v).aemeasurable (by fun_prop)]
  have hrhs : (fun p : ℝ × ℝ ↦ Complex.exp (↑(L (p.1, ρ * p.1 + σ * p.2)) * Complex.I)) =
      fun p : ℝ × ℝ ↦ Complex.exp (↑(t₁ + t₂ * ρ) * ↑p.1 * Complex.I) *
        Complex.exp (↑(t₂ * σ) * ↑p.2 * Complex.I) := by
    ext p; rw [hL_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hlhs, hmap_v, (hW.hasLaw v).map_eq, charFun_gaussianReal, hrhs,
    integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun u : ℝ ↦ Complex.exp (↑(t₁ + t₂ * ρ) * ↑u * Complex.I))
      (fun u : ℝ ↦ Complex.exp (↑(t₂ * σ) * ↑u * Complex.I)),
    ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  have hnorm : ‖v‖ ^ 2 = (t₁ + t₂ * ρ) ^ 2 + (t₂ * σ) ^ 2 := by
    dsimp only [v]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hh₁, hh₂,
      mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      show inner ℝ h₁ h₂ = ρ from rfl]
    linear_combination -t₂ ^ 2 * hσ2
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, one_pow, mul_one,
    zero_sub, NNReal.coe_pow, coe_nnNorm, NNReal.coe_one]
  rw [← Complex.ofReal_pow, congrArg Complex.ofReal hnorm]; push_cast; ring

/-- **Correlated Hermite covariance identity on general real inner product spaces**: for any
isonormal Gaussian process `W` and any unit vectors `h₁, h₂ : H` (`‖h₁‖ = 1`, `‖h₂‖ = 1`),
`∫ ω, H_m(W h₁ ω) * H_n(W h₂ ω) ∂P = if m = n then n! * (inner ℝ h₁ h₂) ^ n else 0`. -/
theorem IsIsonormalProcess.integral_hermite_mul_hermite (hW : IsIsonormalProcess W P)
    {h₁ h₂ : H} (hh₁ : ‖h₁‖ = 1) (hh₂ : ‖h₂‖ = 1) (m n : ℕ) :
    ∫ ω, aeval (W h₁ ω) (hermite m) * aeval (W h₂ ω) (hermite n) ∂P =
      if m = n then (n.factorial : ℝ) * inner ℝ h₁ h₂ ^ n else 0 :=
  hW.integral_hermite_mul_hermite_of_hasLaw hh₁ hh₂ (hW.hasLaw_pair hh₁ hh₂) m n

/-- Every polynomial observable `ω ↦ p.eval (W h ω)` of an isonormal Gaussian process belongs to
`L²(P)`. -/
theorem IsIsonormalProcess.memLp_two_eval (hW : IsIsonormalProcess W P) (p : ℝ[X]) (h : H) :
    MemLp (fun ω ↦ p.eval (W h ω)) 2 P :=
  (TauCeti.memLp_eval_gaussianReal 0 (‖h‖₊ ^ 2) p ENNReal.ofNat_ne_top).comp_measurePreserving
    ⟨hW.measurable h, (hW.hasLaw h).map_eq⟩

/-- Every probabilists' Hermite observable `ω ↦ aeval (W h ω) (hermite q)` belongs to `L²(P)`. -/
theorem IsIsonormalProcess.memLp_two_aeval_hermite (hW : IsIsonormalProcess W P) (q : ℕ) (h : H) :
    MemLp (fun ω ↦ aeval (W h ω) (hermite q)) 2 P := by
  simpa only [TauCeti.eval_hermiteℝ] using hW.memLp_two_eval (TauCeti.hermiteℝ q) h

end OrthonormalLawAndHermite

/-! ### 2. General Hilbert-Space Wiener Chaos `isonormalWienerChaos` -/

section IsonormalWienerChaos

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]

/-- The `q`-th **Wiener chaos** `isonormalWienerChaos W P q` of an isonormal Gaussian process `W`,
defined as the closed linear span in `L²(P)` of `{ H_q(W h) : ‖h‖ = 1 }`. -/
def isonormalWienerChaos (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) (q : ℕ) :
    Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ { G : Lp ℝ 2 P |
    ∃ h : H, ‖h‖ = 1 ∧ ⇑G =ᵐ[P] fun ω ↦ aeval (W h ω) (hermite q) }).topologicalClosure

/-- Definitional expansion of `ProbabilityTheory.isonormalWienerChaos`. -/
theorem isonormalWienerChaos_def (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) (q : ℕ) :
    isonormalWienerChaos W P q =
      (Submodule.span ℝ { G : Lp ℝ 2 P |
        ∃ h : H, ‖h‖ = 1 ∧ ⇑G =ᵐ[P] fun ω ↦ aeval (W h ω) (hermite q) }).topologicalClosure := by
  rfl

/-- For any unit vector `h : H` (`‖h‖ = 1`), any `G : Lp ℝ 2 P` representing
`ω ↦ aeval (W h ω) (hermite q)` belongs to `isonormalWienerChaos W P q`. -/
theorem hermite_mem_isonormalWienerChaos {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {q : ℕ}
    {G : Lp ℝ 2 P} {h : H} (hh : ‖h‖ = 1)
    (hG : ⇑G =ᵐ[P] fun ω ↦ aeval (W h ω) (hermite q)) :
    G ∈ isonormalWienerChaos W P q :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h, hh, hG⟩)

/-- For every `h : H`, `hW.toL2Isometry h` belongs to `isonormalWienerChaos W P 1`. -/
theorem IsIsonormalProcess.toL2Isometry_mem_isonormalWienerChaos_one
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P) (h : H) :
    hW.toL2Isometry h ∈ isonormalWienerChaos W P 1 := by
  by_cases hh0 : ‖h‖ = 0
  · rw [norm_eq_zero.mp hh0, map_zero]; exact (isonormalWienerChaos W P 1).zero_mem
  · let u : H := ‖h‖⁻¹ • h
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hh0]
    have hu_mem : hW.toL2Isometry u ∈ isonormalWienerChaos W P 1 :=
      hermite_mem_isonormalWienerChaos hu_norm <| (hW.coeFn_toL2Isometry u).mono fun ω hω ↦ by
        rw [hω, hermite_one]; simp [aeval_X]
    have h_eq : h = ‖h‖ • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hh0, one_smul]
    rw [h_eq, map_smul]; exact (isonormalWienerChaos W P 1).smul_mem ‖h‖ hu_mem

/-- Every observable `F` in a positive-order Wiener chaos (`1 ≤ q`) has mean zero under `P`. -/
theorem IsIsonormalProcess.integral_eq_zero_of_mem_isonormalWienerChaos
    {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {q : ℕ} (hq : 1 ≤ q) {F : Lp ℝ 2 P} (hF : F ∈ isonormalWienerChaos W P q) :
    ∫ ω, F ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  let oneLp : Lp ℝ 2 P := Lp.const 2 P (1 : ℝ)
  have hmemK : F ∈ (Submodule.span ℝ ({oneLp} : Set (Lp ℝ 2 P)))ᗮ := by
    refine (Submodule.span ℝ _).topologicalClosure_minimal ?_ (Submodule.isClosed_orthogonal _) hF
    refine Submodule.span_le.mpr fun G ⟨h, hh, hG⟩ ↦ (Submodule.mem_orthogonal _ _).mpr fun y hy ↦
      Submodule.span_induction (fun u hu ↦ ?_) (inner_zero_left G)
        (fun _ _ _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
        (fun _ _ _ hu ↦ by rw [inner_smul_left, RCLike.conj_to_real, hu, mul_zero]) hy
    rcases Set.mem_singleton_iff.mp hu with rfl
    rw [← integral_Lp_eq_inner G,
      integral_congr_ae (g := fun ω ↦ aeval (W h ω) (hermite 0) * aeval (W h ω) (hermite q))
        (hG.mono fun ω hω ↦ by simp [hω, hermite_zero]),
      hW.integral_hermite_mul_hermite hh hh 0 q,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hq)]
  rw [integral_Lp_eq_inner F]
  exact (Submodule.mem_orthogonal _ _).mp hmemK oneLp (Submodule.subset_span (Set.mem_singleton _))

end IsonormalWienerChaos

/-! ### 3. Hilbert-Space Malliavin Derivative, Closability, Poincaré, and Pullback -/

section MalliavinDerivative

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]

private abbrev smulLp {P : Measure Ω} (v : H) : Lp ℝ 2 P →L[ℝ] Lp H 2 P :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).compLpL 2 P

private lemma coeFn_smulLp {P : Measure Ω} (v : H) (G : Lp ℝ 2 P) :
    ⇑(smulLp v G) =ᵐ[P] fun ω ↦ G ω • v := by
  filter_upwards [(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).coeFn_compLp G] with ω hω
  change ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).compLp G) ω = G ω • v
  rw [hω, ContinuousLinearMap.smulRight_apply, one_apply_eq_self]

/-- `(F, DF)` is a **smooth cylindrical pair** for `W` under `P` if there exist `m : ℕ`, an
orthonormal tuple `e : Fin m → H`, and `g : (Fin m → ℝ) → ℝ` with `IsAdmissibleObservable g` such
that `F =ᵐ[P] g(W e ·)` and `DF =ᵐ[P] ∑ i, ∂_i g(W e ·) • e i`. -/
def IsCylindricalObservable (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (F : Lp ℝ 2 P) (DF : Lp H 2 P) : Prop :=
  ∃ (m : ℕ) (e : Fin m → H) (g : (Fin m → ℝ) → ℝ),
    Orthonormal ℝ e ∧ IsAdmissibleObservable g ∧
    ⇑F =ᵐ[P] (fun ω ↦ g (fun i ↦ W (e i) ω)) ∧
    ⇑DF =ᵐ[P] (fun ω ↦ ∑ i : Fin m, coordPartial i g (fun j ↦ W (e j) ω) • e i)

/-- Definitional characterization of `ProbabilityTheory.IsCylindricalObservable`. -/
@[simp, grind =]
theorem isCylindricalObservable_iff {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {F : Lp ℝ 2 P} {DF : Lp H 2 P} :
    IsCylindricalObservable W P F DF ↔
      ∃ (m : ℕ) (e : Fin m → H) (g : (Fin m → ℝ) → ℝ),
        Orthonormal ℝ e ∧ IsAdmissibleObservable g ∧
        ⇑F =ᵐ[P] (fun ω ↦ g (fun i ↦ W (e i) ω)) ∧
        ⇑DF =ᵐ[P] (fun ω ↦ ∑ i : Fin m, coordPartial i g (fun j ↦ W (e j) ω) • e i) :=
  Iff.rfl

/-- `F ∈ L²(P)` has **isonormal Malliavin derivative** `DF ∈ L²(P; H)` (`HasIsonormalDeriv`) if
`(F, DF)` is the `L²(P) × L²(P; H)` limit of smooth cylindrical pairs. -/
def HasIsonormalDeriv (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (F : Lp ℝ 2 P) (DF : Lp H 2 P) : Prop :=
  ∃ (Fn : ℕ → Lp ℝ 2 P) (DFn : ℕ → Lp H 2 P),
    (∀ n, IsCylindricalObservable W P (Fn n) (DFn n)) ∧
    Tendsto Fn atTop (𝓝 F) ∧ Tendsto DFn atTop (𝓝 DF)

/-- Definitional characterization of `ProbabilityTheory.HasIsonormalDeriv`. -/
@[simp, grind =]
theorem hasIsonormalDeriv_iff {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {F : Lp ℝ 2 P} {DF : Lp H 2 P} :
    HasIsonormalDeriv W P F DF ↔
      ∃ (Fn : ℕ → Lp ℝ 2 P) (DFn : ℕ → Lp H 2 P),
        (∀ n, IsCylindricalObservable W P (Fn n) (DFn n)) ∧
        Tendsto Fn atTop (𝓝 F) ∧ Tendsto DFn atTop (𝓝 DF) :=
  Iff.rfl

/-- Membership in the Hilbert-space Malliavin–Sobolev domain `𝔻^{1,2}(W, P)`. -/
def InIsonormalSobolev (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) (F : Lp ℝ 2 P) : Prop :=
  ∃ DF, HasIsonormalDeriv W P F DF

/-- Definitional characterization of `ProbabilityTheory.InIsonormalSobolev`. -/
@[simp, grind =]
theorem inIsonormalSobolev_iff {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {F : Lp ℝ 2 P} :
    InIsonormalSobolev W P F ↔ ∃ DF, HasIsonormalDeriv W P F DF :=
  Iff.rfl

/-- The Hilbert-space **Malliavin derivative** `isonormalDeriv W P F : Lp H 2 P`, returning `0`
outside `InIsonormalSobolev W P`. -/
def isonormalDeriv (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) (F : Lp ℝ 2 P) : Lp H 2 P :=
  @dite _ (InIsonormalSobolev W P F) (Classical.propDecidable _)
    (fun h ↦ (inIsonormalSobolev_iff.mp h).choose) (fun _ ↦ 0)

/-- Definitional characterization of `ProbabilityTheory.isonormalDeriv`. -/
theorem isonormalDeriv_def (W : H →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω) (F : Lp ℝ 2 P) :
    isonormalDeriv W P F =
      @dite _ (InIsonormalSobolev W P F) (Classical.propDecidable _)
        (fun h ↦ (inIsonormalSobolev_iff.mp h).choose) (fun _ ↦ 0) := by
  rfl

/-- Every `F ∈ InIsonormalSobolev W P` has Malliavin derivative `isonormalDeriv W P F`. -/
theorem InIsonormalSobolev.hasIsonormalDeriv {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) :
    HasIsonormalDeriv W P F (isonormalDeriv W P F) := by
  have heq : isonormalDeriv W P F = (inIsonormalSobolev_iff.mp hF).choose := by
    rw [isonormalDeriv_def]; split_ifs; rfl
  rw [heq]; exact (inIsonormalSobolev_iff.mp hF).choose_spec

/-- Every `HasIsonormalDeriv W P F DF` witnesses `InIsonormalSobolev W P F`. -/
theorem HasIsonormalDeriv.inIsonormalSobolev {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {F : Lp ℝ 2 P} {DF : Lp H 2 P} (h : HasIsonormalDeriv W P F DF) :
    InIsonormalSobolev W P F := ⟨DF, h⟩

/-- Every smooth cylindrical pair satisfies `HasIsonormalDeriv`. -/
theorem IsCylindricalObservable.hasIsonormalDeriv {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {F : Lp ℝ 2 P} {DF : Lp H 2 P} (h : IsCylindricalObservable W P F DF) :
    HasIsonormalDeriv W P F DF :=
  ⟨fun _ ↦ F, fun _ ↦ DF, fun _ ↦ h, tendsto_const_nhds, tendsto_const_nhds⟩

private lemma tendsto_of_norm_sub_lt_one_div {X : Type*} [SeminormedAddCommGroup X]
    {a b : ℕ → X} {c : X} (hlt : ∀ k, ‖a k - b k‖ < (1 : ℝ) / (k + 1))
    (hlim : Tendsto b atTop (𝓝 c)) : Tendsto a atTop (𝓝 c) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hkN₂ : (N₂ : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right ((le_max_right N₁ N₂).trans hk) 1
    have hdiv : (1 : ℝ) / (k + 1) < ε / 2 :=
      (one_div_le_one_div_of_le (by positivity) hkN₂).trans_lt hN₂
    have hdb : ‖b k - c‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₁ k ((le_max_left _ _).trans hk)
    rw [dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (a k) (b k) c, hlt k]

/-- Diagonalization closure: the graph of `HasIsonormalDeriv W P` is closed in
`Lp ℝ 2 P × Lp H 2 P`. -/
theorem HasIsonormalDeriv.of_tendsto {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {Gn : ℕ → Lp ℝ 2 P} {DGn : ℕ → Lp H 2 P} {F : Lp ℝ 2 P} {DF : Lp H 2 P}
    (hG : ∀ n, HasIsonormalDeriv W P (Gn n) (DGn n))
    (hlimF : Tendsto Gn atTop (𝓝 F)) (hlimDF : Tendsto DGn atTop (𝓝 DF)) :
    HasIsonormalDeriv W P F DF := by
  have hex : ∀ k : ℕ, ∃ (Fk : Lp ℝ 2 P) (DFk : Lp H 2 P),
      IsCylindricalObservable W P Fk DFk ∧
      ‖Fk - Gn k‖ < (1 : ℝ) / (k + 1) ∧ ‖DFk - DGn k‖ < (1 : ℝ) / (k + 1) := fun k ↦ by
    obtain ⟨Fn, DFn, hcyl, htF, htDF⟩ := hG k
    have hpos : (0 : ℝ) < (1 : ℝ) / (k + 1) := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htF _ hpos
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htDF _ hpos
    refine ⟨Fn (max N₁ N₂), DFn (max N₁ N₂), hcyl _, ?_, ?_⟩
    · simpa [dist_eq_norm] using hN₁ (max N₁ N₂) (le_max_left _ _)
    · simpa [dist_eq_norm] using hN₂ (max N₁ N₂) (le_max_right _ _)
  choose Fk DFk hcyl hF_lt hDF_lt using hex
  exact ⟨Fk, DFk, hcyl, tendsto_of_norm_sub_lt_one_div hF_lt hlimF,
    tendsto_of_norm_sub_lt_one_div hDF_lt hlimDF⟩

private lemma hasPolynomialGrowth_comp_clm {E₁ E₂ F' : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] [SeminormedAddCommGroup F']
    {G : E₂ → F'} (hG : HasPolynomialGrowth G) (A : E₁ →L[ℝ] E₂) :
    HasPolynomialGrowth (fun x ↦ G (A x)) := by
  obtain ⟨C, k, hC, hbound⟩ := (hasPolynomialGrowth_iff G).mp hG
  refine (hasPolynomialGrowth_iff _).mpr ⟨C * max 1 (‖A‖ ^ k), k, by positivity, fun x ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ max 1 (‖A‖ ^ k) := le_max_left _ _
  have h2 : ‖A‖ ^ k * ‖x‖ ^ k ≤ max 1 (‖A‖ ^ k) * ‖x‖ ^ k :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg x) k)
  calc ‖G (A x)‖ ≤ C * (1 + ‖A x‖ ^ k) := hbound (A x)
    _ ≤ C * (1 + (‖A‖ * ‖x‖) ^ k) := mul_le_mul_of_nonneg_left
          (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm x) k) 1) hC
    _ = C * (1 + ‖A‖ ^ k * ‖x‖ ^ k) := by rw [mul_pow]
    _ ≤ C * (max 1 (‖A‖ ^ k) + max 1 (‖A‖ ^ k) * ‖x‖ ^ k) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC
    _ = C * max 1 (‖A‖ ^ k) * (1 + ‖x‖ ^ k) := by ring

private lemma isAdmissibleObservable_comp_clm {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₂ → ℝ} (hg : IsAdmissibleObservable g) (A : E₁ →L[ℝ] E₂) :
    IsAdmissibleObservable (fun x ↦ g (A x)) := by
  obtain ⟨hc, hp0, hp1, hp2⟩ := (isAdmissibleObservable_iff_fderiv g).mp hg
  rw [isAdmissibleObservable_iff]
  refine ⟨hc.comp A.contDiff, hasPolynomialGrowth_comp_clm hp0 A, ?_, ?_⟩
  · obtain ⟨C, k, hC, hb⟩ := (hasPolynomialGrowth_iff _).mp (hasPolynomialGrowth_comp_clm hp1 A)
    refine (hasPolynomialGrowth_real_iff _).mpr ⟨C * ‖A‖, k, by positivity, fun x ↦ ?_⟩
    rw [abs_norm]
    have hfd : fderiv ℝ (g ∘ ⇑A) x = (fderiv ℝ g (A x)).comp A := by
      rw [fderiv_comp x (hc.differentiable (by simp) (A x)) A.differentiableAt, A.fderiv]
    calc ‖fderiv ℝ (fun y ↦ g (A y)) x‖ = ‖fderiv ℝ (g ∘ ⇑A) x‖ := rfl
      _ ≤ ‖fderiv ℝ g (A x)‖ * ‖A‖ := by rw [hfd]; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * (1 + ‖x‖ ^ k) * ‖A‖ := mul_le_mul_of_nonneg_right (hb x) (norm_nonneg A)
      _ = C * ‖A‖ * (1 + ‖x‖ ^ k) := by ring
  · let L : (E₂ →L[ℝ] ℝ) →L[ℝ] (E₁ →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E₁ E₂ ℝ).flip A
    have hfd1 : fderiv ℝ (fun y ↦ g (A y)) = fun x ↦ L (fderiv ℝ g (A x)) := by
      ext x v; change (fderiv ℝ (g ∘ ⇑A) x) v = _
      rw [fderiv_comp x (hc.differentiable (by simp) (A x)) A.differentiableAt, A.fderiv]; rfl
    have hdiff1 : Differentiable ℝ (fderiv ℝ g) :=
      (hc.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
    obtain ⟨C, k, hC, hb⟩ := (hasPolynomialGrowth_iff _).mp (hasPolynomialGrowth_comp_clm hp2 A)
    refine (hasPolynomialGrowth_real_iff _).mpr ⟨‖L‖ * C * ‖A‖, k, by positivity, fun x ↦ ?_⟩
    rw [abs_norm, hfd1]
    have hfd2 : fderiv ℝ (⇑L ∘ fderiv ℝ g ∘ ⇑A) x =
        L.comp ((fderiv ℝ (fderiv ℝ g) (A x)).comp A) := by
      have h_in : DifferentiableAt ℝ (fderiv ℝ g ∘ ⇑A) x := (hdiff1 (A x)).comp x A.differentiableAt
      rw [fderiv_comp x L.differentiableAt h_in, L.fderiv,
        fderiv_comp x (hdiff1 (A x)) A.differentiableAt, A.fderiv]
    calc ‖fderiv ℝ (fun y ↦ L (fderiv ℝ g (A y))) x‖ = ‖fderiv ℝ (⇑L ∘ fderiv ℝ g ∘ ⇑A) x‖ := rfl
      _ ≤ ‖L‖ * ‖(fderiv ℝ (fderiv ℝ g) (A x)).comp A‖ := by
          rw [hfd2]; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L‖ * (‖fderiv ℝ (fderiv ℝ g) (A x)‖ * ‖A‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg L)
      _ ≤ ‖L‖ * (C * (1 + ‖x‖ ^ k) * ‖A‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg A))
            (norm_nonneg L)
      _ = ‖L‖ * C * ‖A‖ * (1 + ‖x‖ ^ k) := by ring

private lemma exists_orthonormal_fin_span (S : Finset H) :
    ∃ (d : ℕ) (f : Fin d → H), Orthonormal ℝ f ∧
      ∀ u ∈ S, ∑ k : Fin d, inner ℝ (f k) u • f k = u := by
  let V : Submodule ℝ H := Submodule.span ℝ (S : Set H)
  have hfd : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let b := stdOrthonormalBasis ℝ V
  refine ⟨Module.finrank ℝ V, fun k ↦ (b k : H),
    V.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal, fun u hu ↦ ?_⟩
  simpa [OrthonormalBasis.repr_apply_apply] using
    congrArg Subtype.val (b.sum_repr ⟨u, Submodule.subset_span hu⟩)

omit [MeasurableSpace Ω] in
private lemma cylindrical_reindex {W : H →ₗ[ℝ] (Ω → ℝ)} {m d : ℕ}
    {e : Fin m → H} {g : (Fin m → ℝ) → ℝ} (hg : IsAdmissibleObservable g)
    {f : Fin d → H} (hspan : ∀ i : Fin m, ∑ k : Fin d, inner ℝ (f k) (e i) • f k = e i) :
    ∃ g' : (Fin d → ℝ) → ℝ, IsAdmissibleObservable g' ∧
      (∀ ω, g' (fun k ↦ W (f k) ω) = g (fun i ↦ W (e i) ω)) ∧
      (∀ ω, ∑ k : Fin d, coordPartial k g' (fun l ↦ W (f l) ω) • f k =
        ∑ i : Fin m, coordPartial i g (fun j ↦ W (e j) ω) • e i) := by
  let A : (Fin d → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ∑ k : Fin d, inner ℝ (f k) (e i) • ContinuousLinearMap.proj k
  have hAy : ∀ ω, A (fun l ↦ W (f l) ω) = fun j ↦ W (e j) ω := fun ω ↦ by
    ext i
    simp only [A, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    calc ∑ k : Fin d, inner ℝ (f k) (e i) * W (f k) ω
        = W (∑ k : Fin d, inner ℝ (f k) (e i) • f k) ω := by
          simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = W (e i) ω := by rw [hspan i]
  refine ⟨fun y ↦ g (A y), isAdmissibleObservable_comp_clm hg A,
    fun ω ↦ congrArg g (hAy ω), fun ω ↦ ?_⟩
  let y : Fin d → ℝ := fun l ↦ W (f l) ω
  have hcp : ∀ k : Fin d, coordPartial k (g ∘ ⇑A) y =
      ∑ i : Fin m, inner ℝ (f k) (e i) * coordPartial i g (A y) := fun k ↦ by
    have hdg : DifferentiableAt ℝ g (A y) := hg.contDiff.differentiable (by simp) (A y)
    have hdgA : DifferentiableAt ℝ (g ∘ ⇑A) y := hdg.comp y A.differentiableAt
    rw [coordPartial_apply, hdgA.lineDeriv_eq_fderiv, fderiv_comp y hdg A.differentiableAt,
      A.fderiv, ContinuousLinearMap.comp_apply]
    have hAs : A (Pi.single k 1) = ∑ i : Fin m, inner ℝ (f k) (e i) • Pi.single i 1 := by
      ext j; simp [A, Finset.sum_apply, Pi.single_apply, mul_ite]
    rw [hAs, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_eq_mul, ← hdg.lineDeriv_eq_fderiv, ← coordPartial_apply]
  change ∑ k : Fin d, coordPartial k (g ∘ ⇑A) y • f k = _
  simp_rw [hcp, show A y = fun j ↦ W (e j) ω from hAy ω, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_comm (inner ℝ _ _) (coordPartial i g _), mul_smul, ← Finset.smul_sum, hspan i]

/-- Constant functions in `L²(P)` are smooth cylindrical observables with derivative `0`. -/
theorem IsCylindricalObservable.const {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    [IsFiniteMeasure P] (c : ℝ) : IsCylindricalObservable W P (Lp.const 2 P c) 0 := by
  refine ⟨0, Fin.elim0, fun _ ↦ c,
    orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i, isAdmissibleObservable_const c,
    Lp.coeFn_const 2 P c, ?_⟩
  filter_upwards [Lp.coeFn_zero H 2 P] with ω hω
  rw [hω, Pi.zero_apply]; simp

/-- Zero has smooth cylindrical Malliavin derivative `0`. -/
theorem IsCylindricalObservable.zero {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} :
    IsCylindricalObservable W P 0 0 := by
  refine ⟨0, Fin.elim0, fun _ ↦ 0,
    orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i, isAdmissibleObservable_const 0,
    Lp.coeFn_zero ℝ 2 P, ?_⟩
  filter_upwards [Lp.coeFn_zero H 2 P] with ω hω
  rw [hω, Pi.zero_apply]; simp

/-- Scalar multiples of smooth cylindrical observables remain smooth cylindrical observables. -/
theorem IsCylindricalObservable.smul {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (c : ℝ)
    {F : Lp ℝ 2 P} {DF : Lp H 2 P} (h : IsCylindricalObservable W P F DF) :
    IsCylindricalObservable W P (c • F) (c • DF) := by
  obtain ⟨m, e, g, he, hg, hF, hDF⟩ := h
  refine ⟨m, e, fun x ↦ c * g x, he, hg.const_mul c, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c F, hF] with ω hsm hω
    rw [hsm, Pi.smul_apply, hω, smul_eq_mul]
  · filter_upwards [Lp.coeFn_smul c DF, hDF] with ω hsm hω
    rw [hsm, Pi.smul_apply, hω, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordPartial_mul_of_differentiableAt i (differentiableAt_const c)
      (hg.contDiff.differentiable (by simp) _), coordPartial_const, zero_mul, zero_add, mul_smul]

/-- Sums of smooth cylindrical observables remain smooth cylindrical observables. -/
theorem IsCylindricalObservable.add {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {F₁ F₂ : Lp ℝ 2 P} {DF₁ DF₂ : Lp H 2 P}
    (h₁ : IsCylindricalObservable W P F₁ DF₁) (h₂ : IsCylindricalObservable W P F₂ DF₂) :
    IsCylindricalObservable W P (F₁ + F₂) (DF₁ + DF₂) := by
  classical
  obtain ⟨m₁, e₁, g₁, _, hg₁, hF₁, hDF₁⟩ := h₁
  obtain ⟨m₂, e₂, g₂, _, hg₂, hF₂, hDF₂⟩ := h₂
  let S : Finset H := Finset.univ.image e₁ ∪ Finset.univ.image e₂
  obtain ⟨d, f, hf, hspan⟩ := exists_orthonormal_fin_span S
  obtain ⟨g₁', hg₁', hv₁, hd₁⟩ := cylindrical_reindex (W := W) hg₁ fun i ↦
    hspan (e₁ i) (Finset.mem_union_left _ (Finset.mem_image_of_mem e₁ (Finset.mem_univ i)))
  obtain ⟨g₂', hg₂', hv₂, hd₂⟩ := cylindrical_reindex (W := W) hg₂ fun i ↦
    hspan (e₂ i) (Finset.mem_union_right _ (Finset.mem_image_of_mem e₂ (Finset.mem_univ i)))
  refine ⟨d, f, fun y ↦ g₁' y + g₂' y, hf, hg₁'.add hg₂', ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add F₁ F₂, hF₁, hF₂] with ω hadd h₁ω h₂ω
    rw [hadd, Pi.add_apply, h₁ω, h₂ω, ← hv₁ ω, ← hv₂ ω]
  · filter_upwards [Lp.coeFn_add DF₁ DF₂, hDF₁, hDF₂] with ω hadd h₁ω h₂ω
    rw [hadd, Pi.add_apply, h₁ω, h₂ω, ← hd₁ ω, ← hd₂ ω, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcp : coordPartial k (fun y ↦ g₁' y + g₂' y) (fun l ↦ W (f l) ω) =
        coordPartial k g₁' (fun l ↦ W (f l) ω) + coordPartial k g₂' (fun l ↦ W (f l) ω) := by
      have hd_a := hg₁'.contDiff.differentiable (by simp) (fun l ↦ W (f l) ω)
      have hd_b := hg₂'.contDiff.differentiable (by simp) (fun l ↦ W (f l) ω)
      simpa using coordPartial_finsetSum_of_differentiableAt ({0, 1} : Finset ℕ) k
        (F := fun r y ↦ if r = 0 then g₁' y else g₂' y) (x := fun l ↦ W (f l) ω)
        (fun r _ ↦ by split_ifs <;> assumption)
    rw [hcp, add_smul]

/-- Constant functions in `L²(P)` have isonormal Malliavin derivative `0`. -/
theorem HasIsonormalDeriv.const {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    [IsFiniteMeasure P] (c : ℝ) : HasIsonormalDeriv W P (Lp.const 2 P c) 0 :=
  (IsCylindricalObservable.const c).hasIsonormalDeriv

/-- Zero in `L²(P)` has isonormal Malliavin derivative `0`. -/
theorem HasIsonormalDeriv.zero {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} :
    HasIsonormalDeriv W P 0 0 :=
  IsCylindricalObservable.zero.hasIsonormalDeriv

/-- Linearity of `HasIsonormalDeriv` under scalar multiplication. -/
theorem HasIsonormalDeriv.smul {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (c : ℝ)
    {F : Lp ℝ 2 P} {DF : Lp H 2 P} (h : HasIsonormalDeriv W P F DF) :
    HasIsonormalDeriv W P (c • F) (c • DF) := by
  obtain ⟨Fn, DFn, hcyl, htF, htDF⟩ := h
  exact ⟨fun n ↦ c • Fn n, fun n ↦ c • DFn n, fun n ↦ (hcyl n).smul c,
    htF.const_smul c, htDF.const_smul c⟩

/-- Linearity of `HasIsonormalDeriv` under addition. -/
theorem HasIsonormalDeriv.add {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {F₁ F₂ : Lp ℝ 2 P} {DF₁ DF₂ : Lp H 2 P}
    (h₁ : HasIsonormalDeriv W P F₁ DF₁) (h₂ : HasIsonormalDeriv W P F₂ DF₂) :
    HasIsonormalDeriv W P (F₁ + F₂) (DF₁ + DF₂) := by
  obtain ⟨Fn₁, DFn₁, hcyl₁, htF₁, htDF₁⟩ := h₁
  obtain ⟨Fn₂, DFn₂, hcyl₂, htF₂, htDF₂⟩ := h₂
  exact ⟨fun n ↦ Fn₁ n + Fn₂ n, fun n ↦ DFn₁ n + DFn₂ n, fun n ↦ (hcyl₁ n).add (hcyl₂ n),
    htF₁.add htF₂, htDF₁.add htDF₂⟩

/-- Linearity of `HasIsonormalDeriv` under negation. -/
theorem HasIsonormalDeriv.neg {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {F : Lp ℝ 2 P} {DF : Lp H 2 P} (h : HasIsonormalDeriv W P F DF) :
    HasIsonormalDeriv W P (-F) (-DF) := by
  simpa using h.smul (-1 : ℝ)

/-- Linearity of `HasIsonormalDeriv` under subtraction. -/
theorem HasIsonormalDeriv.sub {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {F₁ F₂ : Lp ℝ 2 P} {DF₁ DF₂ : Lp H 2 P}
    (h₁ : HasIsonormalDeriv W P F₁ DF₁) (h₂ : HasIsonormalDeriv W P F₂ DF₂) :
    HasIsonormalDeriv W P (F₁ - F₂) (DF₁ - DF₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Linearity of `HasIsonormalDeriv` over finite sums. -/
theorem HasIsonormalDeriv.finsetSum {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} {κ : Type*}
    (s : Finset κ) {F : κ → Lp ℝ 2 P} {DF : κ → Lp H 2 P}
    (h : ∀ k ∈ s, HasIsonormalDeriv W P (F k) (DF k)) :
    HasIsonormalDeriv W P (∑ k ∈ s, F k) (∑ k ∈ s, DF k) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasIsonormalDeriv.zero
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (h a (Finset.mem_cons_self a s)).add
        (ih fun k hk ↦ h k (Finset.mem_cons_of_mem hk))

private lemma norm_sq_eq_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Measure Ω} (G : Lp E 2 P) :
    ‖G‖ ^ 2 = ∫ ω, ‖G ω‖ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq (G ω))

/-- **Gaussian integration by parts for `HasIsonormalDeriv`**: against any cylindrical vector field
`ω ↦ ψ(W e₂ ω) • v` (`Orthonormal ℝ e₂`, `IsAdmissibleObservable ψ`, `v : H`),
`∫ ω, ⟪DF ω, ψ(W e₂ ω) • v⟫ ∂P =`
`∫ ω, F ω * (W v ω * ψ(W e₂ ω) - ∑ j, ∂_j ψ(W e₂ ω) * ⟪e₂ j, v⟫) ∂P`. -/
theorem HasIsonormalDeriv.integral_inner_cylindrical_eq {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} {DF : Lp H 2 P}
    (hFG : HasIsonormalDeriv W P F DF) {m₂ : ℕ} {e₂ : Fin m₂ → H} (he₂ : Orthonormal ℝ e₂)
    {ψ : (Fin m₂ → ℝ) → ℝ} (hψ : IsAdmissibleObservable ψ) (v : H) :
    ∫ ω, inner ℝ (DF ω) (ψ (fun j ↦ W (e₂ j) ω) • v) ∂P =
      ∫ ω, F ω * (W v ω * ψ (fun j ↦ W (e₂ j) ω) -
        ∑ j : Fin m₂, coordPartial j ψ (fun l ↦ W (e₂ l) ω) * inner ℝ (e₂ j) v) ∂P := by
  classical
  let K : Ω → ℝ := fun ω ↦ W v ω * ψ (fun j ↦ W (e₂ j) ω) -
    ∑ j : Fin m₂, coordPartial j ψ (fun l ↦ W (e₂ l) ω) * inner ℝ (e₂ j) v
  let U : Ω → H := fun ω ↦ ψ (fun j ↦ W (e₂ j) ω) • v
  have hmp₂ := hW.measurePreserving_orthonormal_pi he₂
  have hU_lp : MemLp U 2 P :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp_memLp'
      (hψ.memLp_two_pi_gaussianReal.comp_measurePreserving hmp₂)
  obtain ⟨d₀, f₀, hf₀, hspan₀⟩ :=
    exists_orthonormal_fin_span (Finset.univ.image e₂ ∪ {v})
  obtain ⟨ψ₀, hψ₀, hv₀, hd₀⟩ := cylindrical_reindex (W := W) hψ fun j ↦
    hspan₀ (e₂ j) (Finset.mem_union_left _ (Finset.mem_image_of_mem e₂ (Finset.mem_univ j)))
  have hv_f₀ : ∑ k : Fin d₀, inner ℝ (f₀ k) v • f₀ k = v :=
    hspan₀ v (Finset.mem_union_right _ (Finset.mem_singleton_self v))
  have hK_eq_div : ∀ {d : ℕ} {f : Fin d → H} {ψ' : (Fin d → ℝ) → ℝ},
      IsAdmissibleObservable ψ' →
      (∀ ω, ψ' (fun k ↦ W (f k) ω) = ψ (fun j ↦ W (e₂ j) ω)) →
      (∀ ω, ∑ k : Fin d, coordPartial k ψ' (fun l ↦ W (f l) ω) • f k =
        ∑ j : Fin m₂, coordPartial j ψ (fun l ↦ W (e₂ l) ω) • e₂ j) →
      (∑ k : Fin d, inner ℝ (f k) v • f k = v) →
      ∀ ω, classicalSkorokhodDiv (fun y k ↦ inner ℝ (f k) v * ψ' y) (fun k ↦ W (f k) ω) = K ω := by
    intro d f ψ' hψ'_adm hval hgrad hv_sp ω
    have hWv : ∑ k : Fin d, W (f k) ω * (inner ℝ (f k) v * ψ' (fun l ↦ W (f l) ω)) =
        W v ω * ψ (fun j ↦ W (e₂ j) ω) := by
      have hWv0 : W v ω = ∑ k : Fin d, inner ℝ (f k) v * W (f k) ω := by
        conv_lhs => rw [← hv_sp]
        simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hval ω, hWv0, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hcp_sum : ∑ k : Fin d,
        coordPartial k (fun y ↦ inner ℝ (f k) v * ψ' y) (fun l ↦ W (f l) ω) =
        ∑ j : Fin m₂, coordPartial j ψ (fun l ↦ W (e₂ l) ω) * inner ℝ (e₂ j) v := by
      have hterm : ∀ k : Fin d,
          coordPartial k (fun y ↦ inner ℝ (f k) v * ψ' y) (fun l ↦ W (f l) ω) =
          inner ℝ (coordPartial k ψ' (fun l ↦ W (f l) ω) • f k) v := fun k ↦ by
        rw [coordPartial_mul_of_differentiableAt k (differentiableAt_const _)
          (hψ'_adm.contDiff.differentiable (by simp) _), coordPartial_const, zero_mul, zero_add,
          real_inner_smul_left, mul_comm]
      simp_rw [hterm, ← sum_inner, hgrad ω, sum_inner, real_inner_smul_left]
    rw [classicalSkorokhodDiv_apply, Finset.sum_sub_distrib, hWv, hcp_sum]
  have hu₀ : ∀ k : Fin d₀, IsAdmissibleObservable (fun y ↦ inner ℝ (f₀ k) v * ψ₀ y) :=
    fun k ↦ hψ₀.const_mul _
  have hK_lp : MemLp K 2 P := by
    have hdiv₀ := (memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      (continuous_classicalSkorokhodDiv hu₀) (classicalSkorokhodDiv_hasPolynomialGrowth hu₀))
      |>.comp_measurePreserving (hW.measurePreserving_orthonormal_pi hf₀)
    exact hdiv₀.ae_eq (Eventually.of_forall (hK_eq_div hψ₀ hv₀ hd₀ hv_f₀))
  have hcyl_ibp : ∀ {F₁ : Lp ℝ 2 P} {DF₁ : Lp H 2 P}, IsCylindricalObservable W P F₁ DF₁ →
      ∫ ω, inner ℝ (DF₁ ω) (U ω) ∂P = ∫ ω, F₁ ω * K ω ∂P := by
    rintro F₁ DF₁ ⟨m₁, e₁, g₁, _, hg₁, hF₁, hDF₁⟩
    let S : Finset H := Finset.univ.image e₁ ∪ (Finset.univ.image e₂ ∪ {v})
    obtain ⟨d, f, hf, hspan⟩ := exists_orthonormal_fin_span S
    obtain ⟨g₁', hg₁', hv₁, hd₁⟩ := cylindrical_reindex (W := W) hg₁ fun i ↦
      hspan (e₁ i) (Finset.mem_union_left _ (Finset.mem_image_of_mem e₁ (Finset.mem_univ i)))
    obtain ⟨ψ', hψ', hv₂, hd₂⟩ := cylindrical_reindex (W := W) hψ fun j ↦
      hspan (e₂ j) (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem e₂ (Finset.mem_univ j))))
    have hv_f : ∑ k : Fin d, inner ℝ (f k) v • f k = v :=
      hspan v (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self v)))
    let u : Fin d → (Fin d → ℝ) → ℝ := fun k y ↦ inner ℝ (f k) v * ψ' y
    have hu : ∀ k : Fin d, IsAdmissibleObservable (u k) := fun k ↦ hψ'.const_mul _
    have hmp := hW.measurePreserving_orthonormal_pi hf
    have hlhs : ∫ ω, inner ℝ (DF₁ ω) (U ω) ∂P =
        ∑ k : Fin d, ∫ x, coordPartial k g₁' x * u k x ∂γ^[Fin d] := by
      have hcongr : (fun ω ↦ inner ℝ (DF₁ ω) (U ω)) =ᵐ[P]
          fun ω ↦ ∑ k : Fin d, coordPartial k g₁' (fun l ↦ W (f l) ω) *
            u k (fun l ↦ W (f l) ω) := by
        filter_upwards [hDF₁] with ω hDF₁ω
        rw [hDF₁ω, ← hd₁ ω]; dsimp only [U, u]; rw [← hv₂ ω, sum_inner]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]; ring
      have hint_k : ∀ k : Fin d, Integrable (fun ω ↦ coordPartial k g₁' (fun l ↦ W (f l) ω) *
          u k (fun l ↦ W (f l) ω)) P := fun k ↦
        ((hg₁'.memLp_coordPartial_two_pi_gaussianReal k).comp_measurePreserving hmp).integrable_mul
          ((hu k).memLp_two_pi_gaussianReal.comp_measurePreserving hmp)
      rw [integral_congr_ae hcongr, integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (f := fun x ↦ coordPartial k g₁' x * u k x)
        (((hg₁'.coordPartial_contDiff_and_poly k).1.continuous.mul
          (hu k).contDiff.continuous).aestronglyMeasurable)]
    have hrhs : ∫ ω, F₁ ω * K ω ∂P =
        ∫ x, g₁' x * classicalSkorokhodDiv (fun x k ↦ u k x) x ∂γ^[Fin d] := by
      have hcongr : (fun ω ↦ F₁ ω * K ω) =ᵐ[P] fun ω ↦
          g₁' (fun l ↦ W (f l) ω) *
            classicalSkorokhodDiv (fun x k ↦ u k x) (fun l ↦ W (f l) ω) := by
        filter_upwards [hF₁] with ω hF₁ω
        rw [hF₁ω, ← hv₁ ω, hK_eq_div hψ' hv₂ hd₂ hv_f ω]
      rw [integral_congr_ae hcongr, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (f := fun x ↦ g₁' x * classicalSkorokhodDiv (fun x k ↦ u k x) x)
        ((hg₁'.contDiff.continuous.mul
          (continuous_classicalSkorokhodDiv hu)).aestronglyMeasurable)]
    rw [hlhs, hrhs]
    exact sum_integral_coordPartial_mul_eq_integral_mul_classicalSkorokhodDiv hg₁' hu
  obtain ⟨Fn, DFn, hcyl, htF, htDF⟩ := hFG
  let U_lp : Lp H 2 P := hU_lp.toLp U
  let K_lp : Lp ℝ 2 P := hK_lp.toLp K
  have hlhs_eq : ∀ G : Lp H 2 P, ∫ ω, inner ℝ (G ω) (U ω) ∂P = inner ℝ U_lp G := fun G ↦ by
    rw [real_inner_comm, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hU_lp.coeFn_toLp] with ω hω; rw [hω]
  have hrhs_eq : ∀ G : Lp ℝ 2 P, ∫ ω, G ω * K ω ∂P = inner ℝ K_lp G := fun G ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hK_lp.coeFn_toLp] with ω hω
    rw [RCLike.inner_apply, conj_trivial, hω]
  have hlim_l : Tendsto (fun n ↦ inner ℝ U_lp (DFn n)) atTop (𝓝 (inner ℝ U_lp DF)) :=
    ((innerSL ℝ U_lp).continuous.tendsto DF).comp htDF
  have hlim_r : Tendsto (fun n ↦ inner ℝ K_lp (Fn n)) atTop (𝓝 (inner ℝ K_lp F)) :=
    ((innerSL ℝ K_lp).continuous.tendsto F).comp htF
  rw [hlhs_eq DF, hrhs_eq F]
  exact tendsto_nhds_unique hlim_l (hlim_r.congr fun n ↦ by
    rw [← hrhs_eq (Fn n), ← hcyl_ibp (hcyl n), hlhs_eq (DFn n)])

/-- **Uniqueness and closability of `HasIsonormalDeriv`**: on any real inner product space `H`, an
observable `F ∈ L²(P)` has at most one isonormal Malliavin derivative in `L²(P; H)`. -/
theorem HasIsonormalDeriv.unique {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} {G₁ G₂ : Lp H 2 P}
    (h₁ : HasIsonormalDeriv W P F G₁) (h₂ : HasIsonormalDeriv W P F G₂) : G₁ = G₂ := by
  have h0 : HasIsonormalDeriv W P 0 (G₁ - G₂) := by simpa using h₁.sub h₂
  set G : Lp H 2 P := G₁ - G₂
  obtain ⟨Fn, DFn, hcyl, _, htDF⟩ := id h0
  have hgv_lp : ∀ v : H, MemLp (fun ω ↦ inner ℝ (G ω) v) 2 P := fun v ↦
    (innerSLFlip ℝ v).comp_memLp G
  have horth_cyl : ∀ (m : ℕ) (e : Fin m → H), Orthonormal ℝ e →
      ∀ (φ : Lp ℝ 2 γ^[Fin m]) (v : H),
        ∫ ω, φ (fun j ↦ W (e j) ω) * inner ℝ (G ω) v ∂P = 0 := by
    intro m e he φ v
    have hmp := hW.measurePreserving_orthonormal_pi he
    let gv : Lp ℝ 2 P := (hgv_lp v).toLp (fun ω ↦ inner ℝ (G ω) v)
    let J : Lp ℝ 2 γ^[Fin m] →L[ℝ] Lp ℝ 2 P :=
      (Lp.compMeasurePreservingₗᵢ ℝ (fun ω j ↦ W (e j) ω) hmp).toContinuousLinearMap
    let L : Lp ℝ 2 γ^[Fin m] →L[ℝ] ℝ := (innerSL ℝ gv).comp J
    have hL_eq : ∀ ψ : Lp ℝ 2 γ^[Fin m],
        L ψ = ∫ ω, ψ (fun j ↦ W (e j) ω) * inner ℝ (G ω) v ∂P := fun ψ ↦ by
      change ⟪gv, Lp.compMeasurePreserving (fun ω j ↦ W (e j) ω) hmp ψ⟫ = _
      rw [real_inner_comm, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving ψ hmp, (hgv_lp v).coeFn_toLp] with ω h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, Function.comp_apply, h2, mul_comm]
    let B := TauCeti.gaussianHermitePiBasis ℝ (Fin m)
    have hbasis : ∀ a : Fin m → ℕ, L (B a) = 0 := fun a ↦ by
      have hibp := HasIsonormalDeriv.integral_inner_cylindrical_eq hW h0 he
        (isAdmissibleObservable_hermitePiFun a) v
      have hrhs0 : ∫ ω, (0 : Lp ℝ 2 P) ω * (W v ω * hermitePiFun a (fun j ↦ W (e j) ω) -
          ∑ j : Fin m, coordPartial j (hermitePiFun a) (fun l ↦ W (e l) ω) *
            inner ℝ (e j) v) ∂P = 0 := by
        rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
          ((Lp.coeFn_zero ℝ 2 P).mono fun _ hω ↦ by dsimp only; rw [hω, Pi.zero_apply, zero_mul]),
          integral_zero]
      rw [hrhs0] at hibp
      refine (hL_eq (B a)).trans ((integral_congr_ae ?_).trans hibp)
      filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
        (coeFn_gaussianHermitePiBasis_eq_hermitePiFun a)] with ω hω
      change (B a) (fun j ↦ W (e j) ω) * inner ℝ (G ω) v = _
      have hω' : (B a) (fun j ↦ W (e j) ω) = hermitePiFun a (fun j ↦ W (e j) ω) := hω
      rw [hω', real_inner_smul_right]
    rw [← hL_eq φ]
    exact (((B.hasSum_repr φ).mapL L).congr_fun fun a ↦ by
      rw [map_smul, hbasis a, smul_zero]).unique hasSum_zero
  have horth_n : ∀ n : ℕ, inner ℝ G (DFn n) = 0 := fun n ↦ by
    obtain ⟨m, e, g, he, hg, _, hDFn⟩ := hcyl n
    have hmp := hW.measurePreserving_orthonormal_pi he
    let cpLp : Fin m → Lp ℝ 2 γ^[Fin m] := fun i ↦
      (hg.memLp_coordPartial_two_pi_gaussianReal i).toLp (coordPartial i g)
    rw [L2.inner_def]
    have hcongr : (fun ω ↦ inner ℝ (G ω) (DFn n ω)) =ᵐ[P]
        fun ω ↦ ∑ i : Fin m, cpLp i (fun j ↦ W (e j) ω) * inner ℝ (G ω) (e i) := by
      have hall : ∀ᵐ ω ∂P, ∀ i : Fin m,
          cpLp i (fun j ↦ W (e j) ω) = coordPartial i g (fun j ↦ W (e j) ω) :=
        ae_all_iff.mpr fun i ↦ hmp.quasiMeasurePreserving.ae_eq_comp
          (hg.memLp_coordPartial_two_pi_gaussianReal i).coeFn_toLp
      filter_upwards [hDFn, hall] with ω h1 h2
      rw [h1, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, h2 i]
    have hint_i : ∀ i : Fin m, Integrable
        (fun ω ↦ cpLp i (fun j ↦ W (e j) ω) * inner ℝ (G ω) (e i)) P := fun i ↦
      ((hg.memLp_coordPartial_two_pi_gaussianReal i).comp_measurePreserving hmp |>.ae_eq
        (hmp.quasiMeasurePreserving.ae_eq_comp
          (hg.memLp_coordPartial_two_pi_gaussianReal i).coeFn_toLp).symm).integrable_mul
        (hgv_lp (e i))
    rw [integral_congr_ae hcongr, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    exact Finset.sum_eq_zero fun i _ ↦ horth_cyl m e he (cpLp i) (e i)
  have hlim_G : Tendsto (fun n ↦ inner ℝ G (DFn n)) atTop (𝓝 (inner ℝ G G)) :=
    ((innerSL ℝ G).continuous.tendsto G).comp htDF
  have hlim_0 : Tendsto (fun n ↦ inner ℝ G (DFn n)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (horth_n n).symm
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (tendsto_nhds_unique hlim_G hlim_0))

/-- `HasIsonormalDeriv W P F DF` identifies `isonormalDeriv W P F = DF`. -/
theorem HasIsonormalDeriv.isonormalDeriv_eq {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} {DF : Lp H 2 P}
    (h : HasIsonormalDeriv W P F DF) : isonormalDeriv W P F = DF :=
  h.inIsonormalSobolev.hasIsonormalDeriv.unique hW h

/-- `isonormalDeriv` of `0` is `0`. -/
theorem isonormalDeriv_zero {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) : isonormalDeriv W P 0 = 0 :=
  HasIsonormalDeriv.zero.isonormalDeriv_eq hW

/-- `isonormalDeriv` of any constant in `L²(P)` is `0`. -/
theorem isonormalDeriv_const {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) [IsFiniteMeasure P] (c : ℝ) :
    isonormalDeriv W P (Lp.const 2 P c) = 0 :=
  (HasIsonormalDeriv.const c).isonormalDeriv_eq hW

/-- Linearity of `isonormalDeriv` under addition on `InIsonormalSobolev W P`. -/
theorem isonormalDeriv_add {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F₁ F₂ : Lp ℝ 2 P} (h₁ : InIsonormalSobolev W P F₁) (h₂ : InIsonormalSobolev W P F₂) :
    isonormalDeriv W P (F₁ + F₂) = isonormalDeriv W P F₁ + isonormalDeriv W P F₂ :=
  (h₁.hasIsonormalDeriv.add h₂.hasIsonormalDeriv).isonormalDeriv_eq hW

/-- Linearity of `isonormalDeriv` under scalar multiplication. -/
theorem isonormalDeriv_smul {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    (c : ℝ) (F : Lp ℝ 2 P) : isonormalDeriv W P (c • F) = c • isonormalDeriv W P F := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [isonormalDeriv_zero hW]
  · by_cases hF : InIsonormalSobolev W P F
    · exact (hF.hasIsonormalDeriv.smul c).isonormalDeriv_eq hW
    · have hcF : ¬ InIsonormalSobolev W P (c • F) := fun h ↦
        hF ⟨c⁻¹ • isonormalDeriv W P (c • F), by
          simpa [smul_smul, inv_mul_cancel₀ hc] using h.hasIsonormalDeriv.smul c⁻¹⟩
      have h1 : isonormalDeriv W P (c • F) = 0 := by
        rw [isonormalDeriv_def]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hcF
      have h2 : isonormalDeriv W P F = 0 := by
        rw [isonormalDeriv_def]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hF
      rw [h1, h2, smul_zero]

/-- Linearity of `isonormalDeriv` under subtraction on `InIsonormalSobolev W P`. -/
theorem isonormalDeriv_sub {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F₁ F₂ : Lp ℝ 2 P} (h₁ : InIsonormalSobolev W P F₁) (h₂ : InIsonormalSobolev W P F₂) :
    isonormalDeriv W P (F₁ - F₂) = isonormalDeriv W P F₁ - isonormalDeriv W P F₂ :=
  (h₁.hasIsonormalDeriv.sub h₂.hasIsonormalDeriv).isonormalDeriv_eq hW

/-- Every linear Gaussian observable `hW.toL2Isometry h` has constant Malliavin derivative
`Lp.const 2 P h`. -/
theorem IsIsonormalProcess.hasIsonormalDeriv_toL2Isometry {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) (h : H) :
    HasIsonormalDeriv W P (hW.toL2Isometry h)
      (have := hW.isProbabilityMeasure; Lp.const 2 P h) := by
  have := hW.isProbabilityMeasure
  by_cases hh0 : ‖h‖ = 0
  · rw [norm_eq_zero.mp hh0, map_zero]
    have hc0 : Lp.const 2 P (0 : H) = 0 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 P (0 : H), Lp.coeFn_zero H 2 P] with ω h1 h2
      rw [h1, h2, Function.const_apply, Pi.zero_apply]
    rw [hc0]; exact HasIsonormalDeriv.zero
  · let u : H := ‖h‖⁻¹ • h
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hh0]
    have he : Orthonormal ℝ (fun _ : Fin 1 ↦ u) := by
      rw [orthonormal_iff_ite]; intro i j
      rw [Subsingleton.elim i j, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
        real_inner_self_eq_norm_sq, hu_norm, one_pow]
    have hcyl_u : IsCylindricalObservable W P (hW.toL2Isometry u) (Lp.const 2 P u) := by
      refine ⟨1, fun _ ↦ u, fun x ↦ x 0, he, isAdmissibleObservable_eval 0,
        hW.coeFn_toL2Isometry u, ?_⟩
      filter_upwards [Lp.coeFn_const 2 P u] with ω hω
      rw [hω, Function.const_apply, Fin.sum_univ_one, coordPartial_eval,
        ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, one_smul]
    have h_eq : h = ‖h‖ • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hh0, one_smul]
    have hc_eq : Lp.const 2 P h = ‖h‖ • Lp.const 2 P u := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 P h, Lp.coeFn_smul ‖h‖ (Lp.const 2 P u),
        Lp.coeFn_const 2 P u] with ω h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, Function.const_apply, Function.const_apply, ← h_eq]
    rw [h_eq, map_smul, ← h_eq, hc_eq]
    exact (hcyl_u.smul ‖h‖).hasIsonormalDeriv

/-- `isonormalDeriv` of `hW.toL2Isometry h` equals `Lp.const 2 P h`. -/
@[simp]
theorem IsIsonormalProcess.isonormalDeriv_toL2Isometry {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) [IsFiniteMeasure P] (h : H) :
    isonormalDeriv W P (hW.toL2Isometry h) = Lp.const 2 P h :=
  (hW.hasIsonormalDeriv_toL2Isometry h).isonormalDeriv_eq hW

/-- **Gaussian Poincaré inequality** on general real inner product spaces: for any
`HasIsonormalDeriv W P F DF`, `Var[F; P] ≤ ‖DF‖ ^ 2`. -/
theorem HasIsonormalDeriv.variance_le_norm_sq {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} {DF : Lp H 2 P}
    (hFG : HasIsonormalDeriv W P F DF) : Var[F; P] ≤ ‖DF‖ ^ 2 := by
  have := hW.isProbabilityMeasure
  have hcyl_poinc : ∀ {F₁ : Lp ℝ 2 P} {DF₁ : Lp H 2 P}, IsCylindricalObservable W P F₁ DF₁ →
      Var[F₁; P] ≤ ‖DF₁‖ ^ 2 := by
    rintro F₁ DF₁ ⟨m, e, g, he, hg, hF₁, hDF₁⟩
    have hmp := hW.measurePreserving_orthonormal_pi he
    have hvar : Var[F₁; P] = Var[g; γ^[Fin m]] := by
      rw [variance_congr hF₁]
      change Var[g ∘ (fun ω i ↦ W (e i) ω); P] = _
      rw [← hmp.map_eq,
        variance_map hg.contDiff.continuous.aemeasurable hmp.measurable.aemeasurable]
    have hnorm : ‖DF₁‖ ^ 2 = ∑ i : Fin m, ∫ x, (coordPartial i g x) ^ 2 ∂γ^[Fin m] := by
      rw [norm_sq_eq_integral_norm_sq]
      have hcongr : (fun ω ↦ ‖DF₁ ω‖ ^ 2) =ᵐ[P]
          fun ω ↦ ∑ i : Fin m, (coordPartial i g (fun j ↦ W (e j) ω)) ^ 2 := by
        filter_upwards [hDF₁] with ω hω
        rw [hω, norm_sum_smul_sq_of_orthonormal he]
      have hint_i : ∀ i : Fin m, Integrable (fun ω ↦
          (coordPartial i g (fun j ↦ W (e j) ω)) ^ 2) P := fun i ↦
        ((hg.memLp_coordPartial_two_pi_gaussianReal i).comp_measurePreserving hmp).integrable_sq
      rw [integral_congr_ae hcongr, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (f := fun x ↦ (coordPartial i g x) ^ 2)
        (((hg.coordPartial_contDiff_and_poly i).1.continuous.pow 2).aestronglyMeasurable)]
    rw [hvar, hnorm]
    exact variance_le_sum_integral_coordPartial_sq hg
  obtain ⟨Fn, DFn, hcyl, htF, htDF⟩ := hFG
  have hvar_eq : ∀ G : Lp ℝ 2 P, Var[G; P] = ‖G - Lp.const 2 P (∫ ω, G ω ∂P)‖ ^ 2 := fun G ↦ by
    rw [variance_eq_integral (Lp.aestronglyMeasurable G).aemeasurable,
      norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub G (Lp.const 2 P (∫ ω, G ω ∂P)),
      Lp.coeFn_const 2 P (∫ ω, G ω ∂P)] with ω hsub hc
    rw [hsub, Pi.sub_apply, hc, Function.const_apply, Real.norm_eq_abs, sq_abs]
  have ht_mean : Tendsto (fun n ↦ ∫ ω, Fn n ω ∂P) atTop (𝓝 (∫ ω, F ω ∂P)) := by
    simp_rw [integral_Lp_eq_inner]
    exact ((innerSL ℝ (Lp.const 2 P (1 : ℝ))).continuous.tendsto F).comp htF
  have ht_const : Tendsto (fun n ↦ Lp.const 2 P (∫ ω, Fn n ω ∂P)) atTop
      (𝓝 (Lp.const 2 P (∫ ω, F ω ∂P))) :=
    ((Lp.constL 2 P ℝ).continuous.tendsto _).comp ht_mean
  have ht_lhs : Tendsto (fun n ↦ Var[Fn n; P]) atTop (𝓝 (Var[F; P])) := by
    simp_rw [hvar_eq]; exact (htF.sub ht_const).norm.pow 2
  exact le_of_tendsto_of_tendsto ht_lhs (htDF.norm.pow 2)
    (Eventually.of_forall fun n ↦ hcyl_poinc (hcyl n))

/-- **Gaussian Poincaré inequality** on `InIsonormalSobolev W P`. -/
theorem InIsonormalSobolev.variance_le_norm_isonormalDeriv_sq {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) :
    Var[F; P] ≤ ‖isonormalDeriv W P F‖ ^ 2 :=
  hF.hasIsonormalDeriv.variance_le_norm_sq hW

/-- Pullback of a finite-dimensional Gaussian Malliavin derivative `HasMalliavinDerivative`
along an orthonormal tuple `e : Fin m → H` of an isonormal Gaussian process `W`. -/
theorem HasIsonormalDeriv.comp_orthonormal_pi {W : H →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {m : ℕ} {e : Fin m → H} (he : Orthonormal ℝ e)
    {G : Lp ℝ 2 γ^[Fin m]} {DG : Fin m → Lp ℝ 2 γ^[Fin m]}
    (hG : HasMalliavinDerivative G DG) :
    HasIsonormalDeriv W P
      (Lp.compMeasurePreserving (fun ω i ↦ W (e i) ω)
        (hW.measurePreserving_orthonormal_pi he) G)
      (∑ i : Fin m, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e i)).compLp
        (Lp.compMeasurePreserving (fun ω j ↦ W (e j) ω)
          (hW.measurePreserving_orthonormal_pi he) (DG i))) := by
  classical
  have hmp := hW.measurePreserving_orthonormal_pi he
  let J : Lp ℝ 2 γ^[Fin m] →L[ℝ] Lp ℝ 2 P :=
    (Lp.compMeasurePreservingₗᵢ ℝ (fun ω i ↦ W (e i) ω) hmp).toContinuousLinearMap
  let Jv : Fin m → Lp ℝ 2 γ^[Fin m] →L[ℝ] Lp H 2 P := fun i ↦ (smulLp (e i)).comp J
  let B := TauCeti.gaussianHermitePiBasis ℝ (Fin m)
  let c : (Fin m → ℕ) → ℝ := fun a ↦ B.repr G a
  let da : Fin m → (Fin m → ℕ) → Lp ℝ 2 γ^[Fin m] := fun i a ↦
    if a i = 0 then 0 else Real.sqrt (a i : ℝ) • B (Function.update a i (a i - 1))
  let Fa : (Fin m → ℕ) → Lp ℝ 2 P := fun a ↦ J (B a)
  let DFa : (Fin m → ℕ) → Lp H 2 P := fun a ↦ ∑ i : Fin m, Jv i (da i a)
  have hcyl_a : ∀ a : Fin m → ℕ, IsCylindricalObservable W P (Fa a) (DFa a) := fun a ↦ by
    refine ⟨m, e, hermitePiFun a, he, isAdmissibleObservable_hermitePiFun a, ?_, ?_⟩
    · exact (Lp.coeFn_compMeasurePreserving (B a) hmp).trans
        (hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_gaussianHermitePiBasis_eq_hermitePiFun a))
    · have hterm : ∀ i : Fin m, ⇑(Jv i (da i a)) =ᵐ[P]
          fun ω ↦ coordPartial i (hermitePiFun a) (fun j ↦ W (e j) ω) • e i := fun i ↦ by
        have hcomp : ⇑(Jv i (da i a)) =ᵐ[P] fun ω ↦ (da i a) (fun j ↦ W (e j) ω) • e i := by
          filter_upwards [coeFn_smulLp (e i) (J (da i a)),
            Lp.coeFn_compMeasurePreserving (da i a) hmp] with ω h1 h2
          change (smulLp (e i) (J (da i a))) ω = _
          rw [h1]
          have h2' : (J (da i a)) ω = (da i a) (fun j ↦ W (e j) ω) := h2
          rw [h2']
        dsimp only [da]; split_ifs with ha0
        · filter_upwards [hcomp,
            hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_zero ℝ 2 γ^[Fin m])] with ω h1 h0
          have h0' : (0 : Lp ℝ 2 γ^[Fin m]) (fun j ↦ W (e j) ω) = 0 := h0
          change (Jv i 0) ω = _
          have hcomp' : (Jv i 0) ω = ((0 : Lp ℝ 2 γ^[Fin m]) (fun j ↦ W (e j) ω)) • e i := by
            simpa [da, ha0] using h1
          rw [hcomp', h0', zero_smul, coordPartial_hermitePiFun,
            ite_eq_left_iff.mpr fun hne ↦ absurd ha0 hne, zero_smul]
        · let b := Function.update a i (a i - 1)
          filter_upwards [hcomp, hmp.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_smul (Real.sqrt (a i : ℝ)) (B b)),
            hmp.quasiMeasurePreserving.ae_eq_comp
              (coeFn_gaussianHermitePiBasis_eq_hermitePiFun b)] with ω h1 hsm hhb
          have hsm' : (Real.sqrt (a i : ℝ) • B b) (fun j ↦ W (e j) ω) =
              Real.sqrt (a i : ℝ) * B b (fun j ↦ W (e j) ω) := hsm
          have hhb' : B b (fun j ↦ W (e j) ω) = hermitePiFun b (fun j ↦ W (e j) ω) := hhb
          have hcomp' : (Jv i (Real.sqrt (a i : ℝ) • B b)) ω =
              ((Real.sqrt (a i : ℝ) • B b) (fun j ↦ W (e j) ω)) • e i := by
            simpa [da, ha0, b] using h1
          change (Jv i (Real.sqrt (a i : ℝ) • B b)) ω = _
          rw [hcomp', hsm', hhb', coordPartial_hermitePiFun,
            ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ha0]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ Jv i (da i a)),
        ae_all_iff.mpr hterm] with ω hsum ht
      rw [hsum]; exact Finset.sum_congr rfl fun i _ ↦ ht i
  have hsum_da : ∀ i : Fin m, HasSum (fun a ↦ c a • da i a) (DG i) := fun i ↦ by
    rw [← hasSum_update_succ_iff i (f := fun a ↦ c a • da i a) (fun a ha ↦ by simp [da, ha])]
    refine (B.hasSum_repr (DG i)).congr_fun fun b ↦ ?_
    let f : (Fin m → ℕ) → (Fin m → ℕ) := fun b ↦ Function.update b i (b i + 1)
    have hfb_nz : f b i ≠ 0 := by simp [f]
    have hfb_sub : Function.update (f b) i (f b i - 1) = b := by
      ext j; by_cases hj : j = i <;> simp [f, hj]
    have hfb_eq : f b i = b i + 1 := Function.update_self i (b i + 1) b
    rw [hG.gaussianHermitePiBasis_repr_eq i b]
    change c (f b) • da i (f b) = (Real.sqrt ((b i + 1 : ℕ) : ℝ) * c (f b)) • B b
    dsimp only [da]
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hfb_nz, hfb_sub, hfb_eq, smul_smul, mul_comm]
  have hsum_F : HasSum (fun a ↦ c a • Fa a) (J G) := by simpa [Fa] using (B.hasSum_repr G).mapL J
  have hsum_DF : HasSum (fun a ↦ c a • DFa a) (∑ i : Fin m, Jv i (DG i)) := by
    have h_each : ∀ i : Fin m,
        HasSum (fun a ↦ Jv i (c a • da i a)) (Jv i (DG i)) :=
      fun i ↦ (hsum_da i).mapL (Jv i)
    have hsum_s : ∀ s : Finset (Fin m),
        HasSum (fun a ↦ ∑ i ∈ s, Jv i (c a • da i a)) (∑ i ∈ s, Jv i (DG i)) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp [hasSum_zero]
      | cons j s hj ih =>
          simp_rw [Finset.sum_cons]
          exact (h_each j).add ih
    refine (hsum_s Finset.univ).congr_fun fun a ↦ ?_
    simp only [DFa, Finset.smul_sum, map_smul]
  let S : ℕ → Finset (Fin m → ℕ) :=
    fun n ↦ (Finset.range n).biUnion fun k ↦ (Encodable.decode (α := Fin m → ℕ) k).toFinset
  have hS : Tendsto S atTop atTop := tendsto_atTop_atTop.mpr fun t ↦
    ⟨t.sup fun a ↦ Encodable.encode a + 1, fun n hn a ha ↦
      Finset.mem_biUnion.mpr ⟨Encodable.encode a,
        Finset.mem_range.mpr ((Finset.le_sup (f := fun b ↦ Encodable.encode b + 1) ha).trans hn),
        by simp [Encodable.encodek]⟩⟩
  exact HasIsonormalDeriv.of_tendsto
    (fun n ↦ HasIsonormalDeriv.finsetSum (S n) fun a _ ↦ ((hcyl_a a).smul (c a)).hasIsonormalDeriv)
    (hsum_F.comp hS) (hsum_DF.comp hS)

end MalliavinDerivative

end ProbabilityTheory

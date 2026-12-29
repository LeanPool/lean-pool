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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interface
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Derivatives
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Endpoint
public import LeanPool.SumOfSquares.Toolkit.Distributions.Subgaussian
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Anti-concentration from a Stein pair and a subgaussian moment generating function

Let `Y` be a random vector in `ℝ^ι` on a probability space `(Ω, P)` and `G` a standard Gaussian
independent of `Y`, and assume that the law of `(Y, G)` (`SoS.AntiConcentration.jointLaw`) has
`E e^{⟨h, (Y, G)⟩} ≤ e^{c ‖h‖²/2}` for every `h : Option ι → ℝ`.

* `SoS.AntiConcentration.endpointLaw_eq_map`: the law of `Z_θ = ⟨θ, Y⟩ + √(1 - ‖θ‖²) G` is the
  law of the pairing of `(Y, G)` with `(θ, √(1 - ‖θ‖²))`, a unit vector for `‖θ‖ ≤ 1`
  (`SoS.AntiConcentration.sum_endpointWeight_sq`); it is a probability measure
  (`SoS.AntiConcentration.isProbabilityMeasure_endpointLaw`).
* `SoS.AntiConcentration.one_le_of_integral_exp_jointLaw_le`: the bound forces `c ≥ 1`, as the
  Gaussian coordinate alone has `E e^G = e^{1/2}`.
* **The projections are sub-Gaussian**
  (`SoS.AntiConcentration.hasSubgaussianMGF_endpointLaw_of_mgf_le`): for `c ≥ 0` and `‖θ‖ ≤ 1`,
  `Z_θ` is sub-Gaussian with variance proxy `c`.
* **Certified moments** (`SoS.AntiConcentration.isSumSq_jointLaw_of_mgf_le`): for `c ≥ 0`,
  `(2j - 1)‼ (384² c)^j ‖a‖^{2j} - E ⟨a, (Y, G)⟩^{2j}` is a sum of squares in `a`.
* **Derivative bounds** (`SoS.AntiConcentration.derivBound_scaledBoxMajorant_of_mgf_le`): for
  `0 < δ ≤ 1`, `E ‖Y‖^{2m} < ∞`, and the box majorant `q` rescaled to
  `u = √(2^27 c log (112/δ))` with `deg q ≤ m`, the derivatives `q^{(r)}`, `r ≤ 2`, have the
  derivative bound `16 δ^{-r}`.
* **Anti-concentration from a Stein pair and a subgaussian moment generating function**
  (`SoS.Derives.anti_concentration_of_mgf_le`): if moreover `Y` has a Stein pair `(H, r)`
  of order `m ≥ 2^26 c log (112/δ)/δ²` with bounds `K_s, K_h, η, J, α` and
  `η (16/δ + 16/δ²) ≤ δ/4`, `k ≥ steinIndex K_s K_h J α (16/δ²) δ`, and every `Z_θ`, `‖θ‖ ≤ 1`,
  has density at most `B`, then `{‖v‖² = 1} ⊢ E q(⟨Y, v⟩) ≤ (18 B + 2) δ`, in degree
  `2m + 6k + 2`, with size `(m + 3k + 2) (n + 1)^{m+3k+1} ((18 B + 2) δ + ‖q‖₁ E(1 + ‖Y‖²)^m)`,
  `n = |ι|`.

**Proof sketch.** `Z_θ` pairs `(Y, G)` with a unit vector, so `E e^{t Z_θ} ≤ e^{c t²/2}`. The
certified moments are `SoS.Subgaussian.isSumSq_of_mgf_le` with `σ = √c`. For the
derivative bounds, the envelope `|q^{(r)}(t)| ≤ (27/4) δ^{-r} e^{b t²}`, `b = 1/(2u²)`
(`SoS.AntiConcentration.abs_eval_iterate_pderiv_scaledBoxMajorant_le`), and
`SoS.AntiConcentration.derivBound_of_abs_le_exp_sq` leave
`2 (27/4)² ∑_{j ≤ m} (144 b)^j D_j 2^j / j! ≤ 16²` with `D_j = (2j - 1)‼ (384² c)^j`. As
`(2j - 1)‼ ≤ 2^j j!` and `ℓ = log (112/δ) ≥ 2`, the terms are at most
`(81/(256 ℓ))^j ≤ 4^{-j}`, the sum is at most `4/3`, and `2 (27/4)² 4/3 = 243/2 ≤ 16²`. The
endpoint bound `E q(Z_θ) ≤ (18 B + 1) δ` is `SoS.AntiConcentration.endpointBound_scaledBoxMajorant`,
`deg q ≤ 2^26 c ℓ/δ² ≤ m` is `SoS.AntiConcentration.four_mul_boxIndex_div_sqrt_le`, and
`SoS.Derives.anti_concentration_of_stein` concludes.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset MeasureTheory ProbabilityTheory
open scoped Nat

namespace AntiConcentration

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : Ω → ι → ℝ} {c : ℝ}

/-! ### Constants -/

section Constants

/-- `(2j - 1)‼ ≤ 2^j j!`. -/
private theorem doubleFactorial_le (j : ℕ) : (2 * j - 1)‼ ≤ 2 ^ j * j ! := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, Nat.factorial_succ, pow_succ]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have e : 2 * j + 1 = 2 * j - 1 + 2 := by omega
      rw [e, Nat.doubleFactorial_add_two, ← e]
      calc (2 * j + 1) * (2 * j - 1)‼ ≤ (2 * j + 1) * (2 ^ j * j !) := Nat.mul_le_mul_left _ ih
        _ ≤ (2 * (j + 1)) * (2 ^ j * j !) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ j * 2 * ((j + 1) * j !) := by ring

/-- `log (112/δ) ≥ 2` for `δ ≤ 1`. -/
private theorem two_le_log {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : 2 ≤ Real.log (112 / δ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have h3 : (112 : ℝ) ≤ 112 / δ := by rw [le_div_iff₀ hδ]; nlinarith
  nlinarith [Real.exp_pos 1]

private theorem pow_mul_eq (a c D f : ℝ) (j : ℕ) :
    a ^ j * (D * c ^ j * 2 ^ j) / f = D / f * (a * c * 2) ^ j := by
  rw [mul_pow, mul_pow]
  ring

/-- `(144 b)^j D_j 2^j / j! ≤ (1/4)^j` for `b = 1/(2^28 c ℓ)`, `D_j = (2j - 1)‼ (384² c)^j`,
and `ℓ ≥ 2`. -/
private theorem moment_term_le {K ℓ : ℝ} (hK : 0 < K) (hℓ : 2 ≤ ℓ) (j : ℕ) :
    (144 * (1 / (2 * (2 ^ 27 * K * ℓ)))) ^ j *
        (((2 * j - 1)‼ : ℝ) * (384 ^ 2 * K) ^ j * 2 ^ j) / j ! ≤ (1 / 4) ^ j := by
  have hD : ((2 * j - 1)‼ : ℝ) ≤ 2 ^ j * j ! := by exact_mod_cast doubleFactorial_le j
  have hx : 144 * (1 / (2 * (2 ^ 27 * K * ℓ))) * (384 ^ 2 * K) * 2 = 81 / (512 * ℓ) := by
    field_simp
    ring
  have hf : (0 : ℝ) < j ! := by positivity
  have hz : 81 / (512 * ℓ) ≤ 81 / 1024 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  calc _ = ((2 * j - 1)‼ : ℝ) / j ! *
        (144 * (1 / (2 * (2 ^ 27 * K * ℓ))) * (384 ^ 2 * K) * 2) ^ j := pow_mul_eq _ _ _ _ j
    _ ≤ 2 ^ j * (81 / (512 * ℓ)) ^ j := by
        rw [hx]
        gcongr
        rw [div_le_iff₀ hf]
        exact hD
    _ = (2 * (81 / (512 * ℓ))) ^ j := by rw [mul_pow]
    _ ≤ (1 / 4) ^ j := by gcongr; linarith

/-- `∑_{j ≤ m} (144 b)^j D_j 2^j / j! ≤ 4/3` for `b = 1/(2^28 c ℓ)`,
`D_j = (2j - 1)‼ (384² c)^j`, and `ℓ ≥ 2`. -/
private theorem moment_sum_le {K ℓ : ℝ} (hK : 0 < K) (hℓ : 2 ≤ ℓ) (m : ℕ) :
    ∑ j ∈ range (m + 1), (144 * (1 / (2 * (2 ^ 27 * K * ℓ)))) ^ j *
        (((2 * j - 1)‼ : ℝ) * (384 ^ 2 * K) ^ j * 2 ^ j) / j ! ≤ 4 / 3 := by
  have hg := geom_sum_Ico_le_of_lt_one (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    (m := 0) (n := m + 1)
  rw [← range_eq_Ico] at hg
  calc _ ≤ ∑ j ∈ range (m + 1), (1 / 4 : ℝ) ^ j := sum_le_sum fun j _ ↦ moment_term_le hK hℓ j
    _ ≤ 4 / 3 := by norm_num at hg ⊢; linarith

end Constants

/-! ### The projections -/

/-- The weights `(√(1 - ‖θ‖²), θ)` of `Z_θ` have norm one for `‖θ‖ ≤ 1`. -/
theorem sum_endpointWeight_sq {θ : ι → ℝ} (hθ : ∑ i, θ i ^ 2 ≤ 1) :
    ∑ o : Option ι, o.elim (√(1 - ∑ i, θ i ^ 2)) θ ^ 2 = 1 := by
  rw [Fintype.sum_option]
  change √(1 - ∑ i, θ i ^ 2) ^ 2 + ∑ i, θ i ^ 2 = 1
  rw [Real.sq_sqrt (sub_nonneg.2 hθ)]
  ring

/-- The law of `Z_θ = ⟨θ, Y⟩ + √(1 - ‖θ‖²) G` is the law of the pairing of `(Y, G)` with the
weights `(θ, √(1 - ‖θ‖²))`. -/
theorem endpointLaw_eq_map (hY : AEMeasurable Y P) (θ : ι → ℝ) :
    endpointLaw P Y θ = (jointLaw P Y).map
      fun x ↦ ∑ o, o.elim (√(1 - ∑ i, θ i ^ 2)) θ * x o := by
  rw [jointLaw_eq_map, AEMeasurable.map_map_of_aemeasurable
    (by fun_prop : Continuous fun x : Option ι → ℝ ↦
      ∑ o, o.elim (√(1 - ∑ i, θ i ^ 2)) θ * x o).aemeasurable (aemeasurable_jointVec hY),
    endpointLaw]
  congr 1
  funext z
  rw [Function.comp_apply, Fintype.sum_option, add_comm]
  rfl

/-- The law of `Z_θ = ⟨θ, Y⟩ + √(1 - ‖θ‖²) G` is a probability measure. -/
theorem isProbabilityMeasure_endpointLaw [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    (θ : ι → ℝ) : IsProbabilityMeasure (endpointLaw P Y θ) := by
  rw [endpointLaw_eq_map hY]
  infer_instance

/-- If the joint law of `(Y, G)` has `E e^{⟨h, (Y, G)⟩} ≤ e^{c ‖h‖²/2}` for every `h`, then
`c ≥ 1`: the Gaussian coordinate alone has `E e^G = e^{1/2}`. -/
theorem one_le_of_integral_exp_jointLaw_le [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    (hmgf : ∀ h : Option ι → ℝ,
      ∫ x, Real.exp (∑ o, h o * x o) ∂jointLaw P Y ≤ Real.exp (c * (∑ o, h o ^ 2) / 2)) :
    1 ≤ c := by
  have h := hmgf fun o ↦ o.elim 1 0
  have e1 (x : Option ι → ℝ) : ∑ o, (o.elim 1 0 : ℝ) * x o = x none := by
    simp [Fintype.sum_option]
  have e2 : ∑ o : Option ι, (o.elim 1 0 : ℝ) ^ 2 = 1 := by simp [Fintype.sum_option]
  simp only [e1, e2, mul_one] at h
  rw [jointLaw_eq_map, integral_map (aemeasurable_jointVec hY)
    (by fun_prop : Continuous fun x : Option ι → ℝ ↦ Real.exp (x none)).aestronglyMeasurable]
    at h
  have h2 : ∫ z, Real.exp (jointVec Y z none) ∂P.prod (gaussianReal 0 1) = Real.exp (1 / 2) := by
    change ∫ z, Real.exp z.2 ∂P.prod (gaussianReal 0 1) = _
    rw [integral_fun_snd (f := Real.exp), probReal_univ, one_smul]
    simpa using integral_exp_mul_gaussianReal 1
  rw [h2, Real.exp_le_exp] at h
  linarith

variable (hint : ∀ h : Option ι → ℝ,
    Integrable (fun x ↦ Real.exp (∑ o, h o * x o)) (jointLaw P Y))
  (hmgf : ∀ h : Option ι → ℝ,
    ∫ x, Real.exp (∑ o, h o * x o) ∂jointLaw P Y ≤ Real.exp (c * (∑ o, h o ^ 2) / 2))
include hint hmgf

/-- **The projections are sub-Gaussian**: if the joint law of `(Y, G)` has
`E e^{⟨h, (Y, G)⟩} ≤ e^{c ‖h‖²/2}` for every `h`, with `c ≥ 0`, then every
`Z_θ = ⟨θ, Y⟩ + √(1 - ‖θ‖²) G`, `‖θ‖ ≤ 1`, is sub-Gaussian with variance proxy `c`. -/
theorem hasSubgaussianMGF_endpointLaw_of_mgf_le (hY : AEMeasurable Y P) (hc : 0 ≤ c)
    {θ : ι → ℝ} (hθ : ∑ i, θ i ^ 2 ≤ 1) :
    HasSubgaussianMGF id c.toNNReal (endpointLaw P Y θ) := by
  have hw := sum_endpointWeight_sq hθ
  have hg : Measurable fun x : Option ι → ℝ ↦ ∑ o, o.elim (√(1 - ∑ i, θ i ^ 2)) θ * x o :=
    (by fun_prop : Continuous fun x : Option ι → ℝ ↦
      ∑ o, o.elim (√(1 - ∑ i, θ i ^ 2)) θ * x o).measurable
  have e (t : ℝ) (x : Option ι → ℝ) : t * id (∑ o, o.elim (√(1 - ∑ i, θ i ^ 2)) θ * x o) =
      ∑ o, t * o.elim (√(1 - ∑ i, θ i ^ 2)) θ * x o := by
    simp only [id, mul_sum, mul_assoc]
  have hcont (t : ℝ) : Continuous fun x : ℝ ↦ Real.exp (t * id x) := by fun_prop
  rw [endpointLaw_eq_map hY θ]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [integrable_map_measure (hcont t).aestronglyMeasurable hg.aemeasurable]
    refine (hint fun o ↦ t * o.elim (√(1 - ∑ i, θ i ^ 2)) θ).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, e]
  · rw [mgf, integral_map hg.aemeasurable (hcont t).aestronglyMeasurable]
    simp only [e]
    refine (hmgf _).trans (Real.exp_le_exp.2 (le_of_eq ?_))
    rw [Real.coe_toNNReal c hc]
    simp only [mul_pow]
    rw [← mul_sum, hw, mul_one]

/-- **Certified moments of `(Y, G)`**: if the joint law of `(Y, G)` has
`E e^{⟨h, (Y, G)⟩} ≤ e^{c ‖h‖²/2}` for every `h`, with `c ≥ 0`, then
`(2j - 1)‼ (384² c)^j ‖a‖^{2j} - E ⟨a, (Y, G)⟩^{2j}` is a sum of squares in `a`. -/
theorem isSumSq_jointLaw_of_mgf_le [IsProbabilityMeasure P] (hc : 0 ≤ c) (j : ℕ) :
    IsSumSq (C (((2 * j - 1)‼ : ℝ) * (384 ^ 2 * c) ^ j) * (∑ o, X o ^ 2) ^ j -
      momentExpect (measureMoment (jointLaw P Y)) (pairing ^ (2 * j))) := by
  have h := Subgaussian.isSumSq_of_mgf_le (μ := jointLaw P Y) (σ := √c) hint (fun h ↦ by
    rw [Real.sq_sqrt hc]
    exact hmgf h) j
  have hK : (384 * √c) ^ (2 * j) * ((2 * j - 1)‼ : ℝ) = ((2 * j - 1)‼ : ℝ) * (384 ^ 2 * c) ^ j := by
    rw [pow_mul, mul_pow (384 : ℝ) √c 2, Real.sq_sqrt hc]
    ring
  rwa [hK] at h

/-- **Derivative bounds from a subgaussian moment generating function**: if the joint law of
`(Y, G)` has `E e^{⟨h, (Y, G)⟩} ≤ e^{c ‖h‖²/2}` for every `h` and
`E ‖Y‖^{2m} < ∞`, then the derivatives `q^{(r)}`, `r ≤ 2`, of the box majorant `q` rescaled to
`u = √(2^27 c log (112/δ))` have `DerivBound` with `B_r = 16 δ^{-r}`, for `0 < δ ≤ 1` and
`deg q ≤ m`. -/
theorem derivBound_scaledBoxMajorant_of_mgf_le [IsProbabilityMeasure P] (hY : AEMeasurable Y P)
    {m : ℕ} (hYm : Integrable (fun ω ↦ (∑ i, Y ω i ^ 2) ^ m) P) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {r : ℕ} (hr : r ≤ 2)
    (hm : (scaledBoxMajorant (√(2 ^ 27 * c * Real.log (112 / δ))) δ).totalDegree ≤ m) :
    DerivBound P Y ((pderiv 0)^[r] (scaledBoxMajorant (√(2 ^ 27 * c * Real.log (112 / δ))) δ))
      m (16 / δ ^ r) := by
  have hc : 0 < c := zero_lt_one.trans_le (one_le_of_integral_exp_jointLaw_le hY hmgf)
  have hℓ := two_le_log hδ hδ1
  have hu2 : √(2 ^ 27 * c * Real.log (112 / δ)) ^ 2 = 2 ^ 27 * c * Real.log (112 / δ) :=
    Real.sq_sqrt (by positivity)
  have hu : 0 < √(2 ^ 27 * c * Real.log (112 / δ)) := Real.sqrt_pos.2 (by positivity)
  refine derivBound_of_abs_le_exp_sq hY hYm
    (((totalDegree_iterate_pderiv_le 0 r _).trans (Nat.sub_le _ r)).trans hm)
    (b := 1 / (2 * (2 ^ 27 * c * Real.log (112 / δ)))) (c := 27 / 4 / δ ^ r) (by positivity)
    (fun t ↦ ?_) (D := fun j ↦ ((2 * j - 1)‼ : ℝ) * (384 ^ 2 * c) ^ j)
    (fun j _ ↦ by positivity) (fun j _ ↦ isSumSq_jointLaw_of_mgf_le hint hmgf hc.le j) ?_
  · have h := abs_eval_iterate_pderiv_scaledBoxMajorant_le hu hδ hr t
    rw [hu2] at h
    convert h using 3
    ring
  · have hS := moment_sum_le hc hℓ m
    have hw : 0 ≤ (1 / δ ^ r) ^ 2 := sq_nonneg _
    have e1 : (27 / 4 / δ ^ r) ^ 2 = 729 / 16 * (1 / δ ^ r) ^ 2 := by ring
    have e2 : (16 / δ ^ r) ^ 2 = 256 * (1 / δ ^ r) ^ 2 := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left hS hw]

end AntiConcentration

namespace Derives

open AntiConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ι → ℝ} {H : Ω → Matrix ι ι ℝ}
  {r : Ω → ι → ℝ} {m k : ℕ} {c B δ : ℝ}

/-- **Anti-concentration from a Stein pair and a subgaussian moment generating function**: let
`Y` have a Stein pair `(H, r)` of order `m` with bounds `K_s, K_h, η, J, α`, let the joint law
of `(Y, G)` have `E e^{⟨h, (Y, G)⟩} ≤ e^{c ‖h‖²/2}` for every `h`, and let every
`Z_θ = ⟨θ, Y⟩ + √(1 - ‖θ‖²) G`, `‖θ‖ ≤ 1`, have density at most `B`. For `0 < δ ≤ 1`, `q` the
box majorant rescaled to `u = √(2^27 c log (112/δ))`, `m ≥ 2^26 c log (112/δ)/δ²`,
`k ≥ steinIndex K_s K_h J α (16/δ²) δ`, and `η (16/δ + 16/δ²) ≤ δ/4`:
`{‖v‖² = 1} ⊢ E q(⟨Y, v⟩) ≤ (18 B + 2) δ`, in degree `2m + 6k + 2`, with size
`(m + 3k + 2) (n + 1)^{m+3k+1} ((18 B + 2) δ + ‖q‖₁ E(1 + ‖Y‖²)^m)`, `n = |ι|`. -/
theorem anti_concentration_of_mgf_le (hY : SteinPair P Y H r m) {Ks Kh η J α : ℝ}
    (hb : SteinBounds P H r Ks Kh η J α)
    (hint : ∀ h : Option ι → ℝ,
      Integrable (fun x ↦ Real.exp (∑ o, h o * x o)) (jointLaw P Y))
    (hmgf : ∀ h : Option ι → ℝ,
      ∫ x, Real.exp (∑ o, h o * x o) ∂jointLaw P Y ≤ Real.exp (c * (∑ o, h o ^ 2) / 2))
    (hν : ∀ θ : ι → ℝ, ∑ i, θ i ^ 2 ≤ 1 → endpointLaw P Y θ ≤ ENNReal.ofReal B • volume)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 2 ^ 26 * c * Real.log (112 / δ) / δ ^ 2 ≤ m)
    (hk : steinIndex Ks Kh J α (16 / δ ^ 2) δ ≤ k) (hη : η * (16 / δ + 16 / δ ^ 2) ≤ δ / 4) :
    Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) (2 * m + 6 * k + 2) 0
      (((m : ℝ) + 3 * k + 2) * ((Fintype.card ι : ℝ) + 1) ^ (m + 3 * k + 1) *
        ((18 * B + 2) * δ + coeffNorm1 (scaledBoxMajorant (√(2 ^ 27 * c * Real.log (112 / δ))) δ) *
          ∫ x, (1 + ∑ i, x i ^ 2) ^ m ∂(P.map Y)))
      (C ((18 * B + 2) * δ) - momentExpect (measureMoment (P.map Y))
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ)))
          (scaledBoxMajorant (√(2 ^ 27 * c * Real.log (112 / δ))) δ))) := by
  have := isProbabilityMeasure_endpointLaw hY.aemeasurable (0 : ι → ℝ)
  have hc : 0 < c :=
    zero_lt_one.trans_le (one_le_of_integral_exp_jointLaw_le hY.aemeasurable hmgf)
  have hB : 0 ≤ B := (pos_of_le_ofReal_smul (hν 0 (by simp))).le
  have hdeg := four_mul_boxIndex_div_sqrt_le (c := c.toNNReal) hδ hδ1
  rw [Real.coe_toNNReal c hc.le] at hdeg
  have hq : (scaledBoxMajorant (√(2 ^ 27 * c * Real.log (112 / δ))) δ).totalDegree ≤ m :=
    (totalDegree_scaledBoxMajorant_le _ _).trans (by exact_mod_cast hdeg.trans hm)
  have hend := endpointBound_scaledBoxMajorant (c := c.toNNReal) hY.aemeasurable hδ hδ1
    (Real.toNNReal_pos.2 hc) hB hν
    fun θ hθ ↦ hasSubgaussianMGF_endpointLaw_of_mgf_le hint hmgf hY.aemeasurable hc.le hθ
  rw [Real.coe_toNNReal c hc.le] at hend
  have h := anti_concentration_of_stein hY hb (coeff_scaledBoxMajorant_of_odd _ _) hq hδ hend
    (derivBound_scaledBoxMajorant_of_mgf_le hint hmgf hY.aemeasurable hY.integrable_pow hδ
      hδ1 (r := 1) (by norm_num) hq)
    (derivBound_scaledBoxMajorant_of_mgf_le hint hmgf hY.aemeasurable hY.integrable_pow hδ
      hδ1 (r := 2) (by norm_num) hq)
    (by positivity) (by positivity) (by rwa [pow_one]) hk
  rwa [show 18 * B + 1 + 1 = 18 * B + 2 by ring,
    abs_of_nonneg (mul_nonneg (by linarith) hδ.le : 0 ≤ (18 * B + 2) * δ)] at h

end Derives

end SoS

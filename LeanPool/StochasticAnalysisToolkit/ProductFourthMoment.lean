/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.HoeffdingDecompositionL2
public import LeanPool.StochasticAnalysisToolkit.GaussianSteinLipschitz
public import LeanPool.StochasticAnalysisToolkit.DiscreteMalliavinStein
public import LeanPool.StochasticAnalysisToolkit.SubgaussianTransport

/-!
# A fourth-moment bound for chaos functionals of independent variables with arbitrary laws

Let `(Ω_i, μ_i)`, `i ∈ ι` (finite), be probability spaces, `P = ⊗ μ_i`, and let
`F = ∑_{I ∈ 𝒮} W_I` be a completely degenerate form of order `k ≥ 1` in `L⁴(P)`: `#I = k`,
`W_I` depends only on the coordinates in `I` and `∫ W_I(x with x_a := z) dμ_a(z) = 0` for
`a ∈ I`. No assumption is made on the laws `μ_i` (they may have infinitely many atoms, or none).
Write `Δ_a F (x, z) = F x - F (x with x_a := z)`,
`Γ(x) = ½ ∑_a ∫ (Δ_a F)² dμ_a` and `R = E[∑_a ∫ (Δ_a F)⁴ dμ_a]`.

This file proves, by Stein's method with the resampling of one coordinate, a fourth-moment
bound in the style of Döbler–Peccati (2017, Theorem 1.3, whose proof it follows), with the
constant `√(2/π)` of the Stein solution and the remainder `R` kept explicit:

`|E[h(F)] - E[h(N)]| ≤ √(2/π) √((E[F⁴] - 3)/3 + R/(12k)) + √(R/(2k))`

for every `1`-Lipschitz `h`, when `E[F²] = 1`. It is stated for any `F ∈ L⁴` in the `k`-th
chaos (`∑_a (F - E_a F) = k F`) whose square has no Hoeffding components of order `> 2k`; both
are hypotheses. A completely degenerate form satisfies the first
(`IsDegenerateForm.sum_sub_condOn_ae`); the second, which follows from the product formula for
Hoeffding components, is not proved here.

## Main results

* `integral_sub_mul_sub_resample`: the integration by parts
  `E ∫ (Δ_a G)(Δ_a H) dμ_a = 2 (E[G H] - E[G E_a H])`.
* `IsDegenerateForm.sum_sub_condOn_ae`: `∑_a (F - E_a F) = k F` for a completely degenerate
  form of order `k` (the number operator on the `k`-th chaos).
* `abs_integral_sub_gaussianReal_le_pi`: the Stein bound
  `|E[h(F)] - E[h(N)]| ≤ √(2/π) E|1 - Γ/k| + (1/2k) E[∑_a ∫ |Δ_a F|³ dμ_a]`.
* `integral_one_sub_gammaPi_sq_le`: the carré du champ bound of Döbler–Peccati for arbitrary
  laws, `E[(1 - Γ/k)²] ≤ (E[F⁴] - 3)/3 + R/(12k)` when `E[F²] = 1` and `F² - 1` has no Hoeffding
  components of order `> 2k`.
* `cubic_le_sqrt_remainderPi`: `(1/2k) E[∑_a ∫ |Δ_a F|³ dμ_a] ≤ √(R/(2k))`.
* `abs_integral_sub_gaussianReal_le_fourthMoment_pi`: the fourth-moment bound above, for any
  `F ∈ L⁴` with `∑_a (F - E_a F) = k F` whose square has no components of order `> 2k`.

## Implementation notes

The resampled point is `{a}.piecewise y x` for `y` drawn from `P` (`Finset.piecewise_singleton`),
so that the lemmas of `HoeffdingDecompositionL2` on `condOn μ {a}` apply. Every integrand is a
polynomial of degree at most `4` in `F(x)` and `F(x with x_a := z)` (or a function of linear
growth of them), and is integrable by domination (`integrable_of_abs_le_sum_four`). The carré
du champ bound uses the Hoeffding decomposition of `F² - 1`, whose components of order `> 2k`
vanish, and its orthogonality (`integral_sum_mul_sum_hoeffding`); the identity
`3 (s² - t²)² = 4 (s³ - t³)(s - t) - (s - t)⁴` turns `E[(F² - 1) L(F² - 1)]` into
`(8k E[F⁴] - R)/6`.

## References

* C. Döbler, G. Peccati, *Quantitative de Jong theorems in any dimension*, Electron. J. Probab.
  22 (2017), paper no. 2, doi:10.1214/16-EJP19, arXiv:1603.00804.
* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, Ann. Math.
  Statist. 19 (1948), 293–325, doi:10.1214/aoms/1177730196.
* B. Efron, C. Stein, *The jackknife estimate of variance*, Ann. Statist. 9 (1981), 586–596,
  doi:10.1214/aos/1176345462.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory ProbabilityTheory.ProductMalliavin
open scoped NNReal

namespace ProbabilityTheory.ProductMalliavin

/-! ### Integrability by domination -/

section Domination

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]

/-- A function dominated by `C (1 + ∑_j u_j⁴)` with every `u_j ∈ L⁴` is integrable. -/
theorem integrable_of_abs_le_sum_four {n : ℕ} (u : Fin n → X → ℝ)
    (hu : ∀ j, MemLp (u j) 4 ν) {g : X → ℝ} (hg : AEStronglyMeasurable g ν) (C : ℝ)
    (h : ∀ x, |g x| ≤ C * (1 + ∑ j, u j x ^ 4)) : Integrable g ν := by
  have hu4 : ∀ j, Integrable (fun x => u j x ^ 4) ν := fun j => by
    have h4 : MemLp (u j) ((4 : ℕ) : ENNReal) ν := by exact_mod_cast hu j
    refine (h4.integrable_norm_pow (by norm_num)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs]
    exact Even.pow_abs (by decide) _
  have hb : Integrable (fun x => C * (1 + ∑ j, u j x ^ 4)) ν :=
    ((integrable_const 1).add (integrable_finsetSum univ fun j _ => hu4 j)).const_mul C
  refine Integrable.mono' hb hg (Filter.Eventually.of_forall fun x => ?_)
  simpa only [Real.norm_eq_abs] using h x

end Domination

/-! ### Resampling one coordinate -/

section Resample

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- Integration along a measure-preserving map. -/
theorem integral_comp_of_measurePreserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ν' : Measure Y} {f : X → Y} (hf : MeasurePreserving f ν ν') {g : Y → ℝ}
    (hg : AEStronglyMeasurable g ν') : ∫ x, g (f x) ∂ν = ∫ y, g y ∂ν' := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (hf.map_eq ▸ hg)]

/-- `E_a G(x) = ∫ G(x with x_a := z) dμ_a(z)`. -/
theorem condOn_singleton_apply {G : (∀ i, Ω i) → ℝ} (hG : Measurable G) (a : ι)
    (x : ∀ i, Ω i) : condOn μ {a} G x = ∫ z, G (Function.update x a z) ∂μ a := by
  simp only [condOn, Finset.piecewise_singleton]
  exact integral_comp_of_measurePreserving (g := fun z => G (Function.update x a z))
    (measurePreserving_eval μ a)
    (hG.comp (measurable_update x)).aestronglyMeasurable

omit [∀ i, MeasurableSpace (Ω i)] [Fintype ι] in
/-- A functional that does not depend on the `a`-th coordinate is unchanged by its resampling. -/
theorem apply_piecewise_singleton_of_invariant {G : (∀ i, Ω i) → ℝ} {a : ι}
    (hG : ∀ x (z : Ω a), G (Function.update x a z) = G x) (x y : ∀ i, Ω i) :
    G (({a} : Finset ι).piecewise y x) = G x := by
  rw [Finset.piecewise_singleton, hG]

/-- `E_a G = G` if `G` does not depend on the `a`-th coordinate. -/
theorem condOn_singleton_of_invariant {G : (∀ i, Ω i) → ℝ} {a : ι}
    (hG : ∀ x (z : Ω a), G (Function.update x a z) = G x) (x : ∀ i, Ω i) :
    condOn μ {a} G x = G x := by
  simp only [condOn, apply_piecewise_singleton_of_invariant hG, integral_const, probReal_univ,
    one_smul]

omit [DecidableEq ι] in
/-- The first sample of a pair is a sample. -/
theorem measurePreserving_fst_pi :
    MeasurePreserving (fun z : (∀ i, Ω i) × (∀ i, Ω i) => z.1)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) :=
  measurePreserving_fst

/-- **Integration by parts for the resampling of a coordinate**:
`E ∫ (G - G^a)(H - H^a) = 2 (E[G H] - E[G E_a H])`, where `G^a` is `G` with its `a`-th coordinate
resampled. -/
theorem integral_sub_mul_sub_resample (a : ι) {G H : (∀ i, Ω i) → ℝ}
    (hGH : Integrable (fun x => G x * H x) (Measure.pi μ))
    (h2 : Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      G z.1 * H (({a} : Finset ι).piecewise z.2 z.1)) ((Measure.pi μ).prod (Measure.pi μ)))
    (h3 : Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      G (({a} : Finset ι).piecewise z.2 z.1) * H z.1) ((Measure.pi μ).prod (Measure.pi μ))) :
    ∫ z, (G z.1 - G (({a} : Finset ι).piecewise z.2 z.1)) *
        (H z.1 - H (({a} : Finset ι).piecewise z.2 z.1)) ∂(Measure.pi μ).prod (Measure.pi μ) =
      2 * (∫ x, G x * H x ∂Measure.pi μ - ∫ x, G x * condOn μ {a} H x ∂Measure.pi μ) := by
  set P := Measure.pi μ
  set r : (∀ i, Ω i) × (∀ i, Ω i) → ∀ i, Ω i := fun z => ({a} : Finset ι).piecewise z.2 z.1
  have hr : MeasurePreserving r (P.prod P) P := measurePreserving_piecewise_swap {a}
  have hGHm : AEStronglyMeasurable (fun x => G x * H x) P := hGH.aestronglyMeasurable
  have h1 : Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) => G z.1 * H z.1) (P.prod P) :=
    measurePreserving_fst_pi.integrable_comp_of_integrable hGH
  have h4 : Integrable (fun z => G (r z) * H (r z)) (P.prod P) :=
    hr.integrable_comp_of_integrable hGH
  have e : (fun z : (∀ i, Ω i) × (∀ i, Ω i) => (G z.1 - G (r z)) * (H z.1 - H (r z))) =
      fun z => G z.1 * H z.1 - G z.1 * H (r z) - G (r z) * H z.1 + G (r z) * H (r z) := by
    funext z
    ring
  have i1 : ∫ z, G z.1 * H z.1 ∂P.prod P = ∫ x, G x * H x ∂P :=
    integral_comp_of_measurePreserving (g := fun x => G x * H x) measurePreserving_fst_pi hGHm
  have i4 : ∫ z, G (r z) * H (r z) ∂P.prod P = ∫ x, G x * H x ∂P :=
    integral_comp_of_measurePreserving (g := fun x => G x * H x) hr hGHm
  have i2 : ∫ z, G z.1 * H (r z) ∂P.prod P = ∫ x, G x * condOn μ {a} H x ∂P := by
    rw [integral_prod _ h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only [condOn, r]
      exact integral_const_mul _ _)
  have i3 : ∫ z, G (r z) * H z.1 ∂P.prod P = ∫ x, H x * condOn μ {a} G x ∂P := by
    rw [integral_prod _ h3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [condOn]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
  -- symmetry: both cross terms equal `E[E_a G E_a H]`
  have hI2 : Integrable (fun x => G x * condOn μ {a} H x) P := by
    have := h2.integral_prod_left
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [condOn]
    exact integral_const_mul _ _
  have hI3 : Integrable (fun x => H x * condOn μ {a} G x) P := by
    have := h3.integral_prod_left
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [condOn]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have sym : ∀ {A B : (∀ i, Ω i) → ℝ}, Integrable (fun x => A x * condOn μ {a} B x) P →
      ∫ x, A x * condOn μ {a} B x ∂P = ∫ x, condOn μ {a} A x * condOn μ {a} B x ∂P := by
    intro A B hAB
    have hc := integral_condOn_of_integrable hAB {a}
    have hinv : ∀ x y, condOn μ {a} B (({a} : Finset ι).piecewise y x) = condOn μ {a} B x :=
      fun x y => condOn_piecewise _ _ x y
    have hm := condOn_mul_of_invariant (μ := μ) hinv A
    have e' : (fun x => A x * condOn μ {a} B x) = condOn μ {a} B * A := by
      funext x
      simp only [Pi.mul_apply]
      ring
    rw [← hc, e', hm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [Pi.mul_apply]
      ring)
  have hsym : ∫ x, H x * condOn μ {a} G x ∂P = ∫ x, G x * condOn μ {a} H x ∂P := by
    rw [sym hI3, sym hI2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  change ∫ z, (G z.1 - G (r z)) * (H z.1 - H (r z)) ∂P.prod P = _
  have hA : Integrable (fun z => G z.1 * H z.1 - G z.1 * H (r z) - G (r z) * H z.1)
      (P.prod P) := (h1.sub h2).sub h3
  have hB : Integrable (fun z => G z.1 * H z.1 - G z.1 * H (r z)) (P.prod P) := h1.sub h2
  rw [e, integral_add hA h4, integral_sub hB h3, integral_sub h1 h2, i1, i2, i3, i4, hsym]
  ring

/-- The cross term of the integration by parts is integrable. -/
theorem integrable_mul_condOn_of_integrable_prod {a : ι} {G H : (∀ i, Ω i) → ℝ}
    (h2 : Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      G z.1 * H (({a} : Finset ι).piecewise z.2 z.1)) ((Measure.pi μ).prod (Measure.pi μ))) :
    Integrable (fun x => G x * condOn μ {a} H x) (Measure.pi μ) :=
  h2.integral_prod_left.congr (Filter.Eventually.of_forall fun x => by
    dsimp only [condOn]
    exact integral_const_mul _ _)

/-- **Integration by parts against the number operator** `L H = ∑_a (H - E_a H)`:
`∑_a E ∫ (G - G^a)(H - H^a) = 2 E[G L H]`. -/
theorem sum_integral_sub_mul_sub_resample_eq_numberOp {G H : (∀ i, Ω i) → ℝ}
    (hGH : Integrable (fun x => G x * H x) (Measure.pi μ))
    (h2 : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      G z.1 * H (({a} : Finset ι).piecewise z.2 z.1)) ((Measure.pi μ).prod (Measure.pi μ)))
    (h3 : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      G (({a} : Finset ι).piecewise z.2 z.1) * H z.1) ((Measure.pi μ).prod (Measure.pi μ))) :
    ∑ a, ∫ z, (G z.1 - G (({a} : Finset ι).piecewise z.2 z.1)) *
        (H z.1 - H (({a} : Finset ι).piecewise z.2 z.1)) ∂(Measure.pi μ).prod (Measure.pi μ) =
      2 * ∫ x, G x * numberOp μ H x ∂Measure.pi μ := by
  simp only [integral_sub_mul_sub_resample _ hGH (h2 _) (h3 _)]
  have hi : ∀ a, Integrable (fun x => G x * H x - G x * condOn μ {a} H x) (Measure.pi μ) :=
    fun a => hGH.sub (integrable_mul_condOn_of_integrable_prod (h2 a))
  have e1 : ∀ a, ∫ x, G x * H x ∂Measure.pi μ - ∫ x, G x * condOn μ {a} H x ∂Measure.pi μ =
      ∫ x, (G x * H x - G x * condOn μ {a} H x) ∂Measure.pi μ := fun a =>
    (integral_sub hGH (integrable_mul_condOn_of_integrable_prod (h2 a))).symm
  rw [← Finset.mul_sum]
  simp only [e1]
  rw [← integral_finsetSum _ fun a _ => hi a]
  congr 1
  refine integral_congr_ae (μ := Measure.pi μ) (Filter.Eventually.of_forall fun x => ?_)
  simp only [numberOp, grad, Finset.sum_apply, Pi.sub_apply, Finset.mul_sum, mul_sub]

/-- **Integration by parts on an eigenspace of the number operator**: if `∑_a (H - E_a H) = c H`,
then `∑_a E ∫ (G - G^a)(H - H^a) = 2c E[G H]`. -/
theorem sum_integral_sub_mul_sub_resample {G H : (∀ i, Ω i) → ℝ}
    (hGH : Integrable (fun x => G x * H x) (Measure.pi μ))
    (h2 : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      G z.1 * H (({a} : Finset ι).piecewise z.2 z.1)) ((Measure.pi μ).prod (Measure.pi μ)))
    (h3 : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      G (({a} : Finset ι).piecewise z.2 z.1) * H z.1) ((Measure.pi μ).prod (Measure.pi μ)))
    {c : ℝ} (hL : ∀ᵐ x ∂Measure.pi μ, ∑ a, (H x - condOn μ {a} H x) = c * H x) :
    ∑ a, ∫ z, (G z.1 - G (({a} : Finset ι).piecewise z.2 z.1)) *
        (H z.1 - H (({a} : Finset ι).piecewise z.2 z.1)) ∂(Measure.pi μ).prod (Measure.pi μ) =
      2 * c * ∫ x, G x * H x ∂Measure.pi μ := by
  rw [sum_integral_sub_mul_sub_resample_eq_numberOp hGH h2 h3, mul_assoc,
    ← integral_const_mul c]
  congr 1
  refine integral_congr_ae (μ := Measure.pi μ) (hL.mono fun x hx => ?_)
  simp only [numberOp, grad, Finset.sum_apply, Pi.sub_apply, hx]
  ring

end Resample

/-! ### Functions of `F(x)` and of `F` resampled -/

section Growth

/-- Elementary bounds by `1 + s⁴ + t⁴`. -/
theorem abs_le_one_add_pow_four (s : ℝ) : |s| ≤ 1 + s ^ 4 := by
  rcases le_total |s| 1 with h | h
  · nlinarith [pow_nonneg (sq_nonneg s) 2]
  · have h4 : s ^ 4 = |s| ^ 4 := (Even.pow_abs (by decide) s).symm
    nlinarith [pow_le_pow_left₀ zero_le_one h 3]

theorem abs_mul_le_one_add_pow_four (s t : ℝ) : |s * t| ≤ 1 + s ^ 4 + t ^ 4 := by
  rw [abs_mul]
  have h1 : |s| * |t| ≤ (s ^ 2 + t ^ 2) / 2 := by
    nlinarith [sq_nonneg (|s| - |t|), sq_abs s, sq_abs t]
  nlinarith [sq_nonneg (s ^ 2 - 1), sq_nonneg (t ^ 2 - 1)]

theorem sub_sq_le_one_add_pow_four (s t : ℝ) : (s - t) ^ 2 ≤ 2 * (1 + s ^ 4 + t ^ 4) := by
  nlinarith [sq_nonneg (s + t), sq_nonneg (s ^ 2 - 1), sq_nonneg (t ^ 2 - 1)]

theorem sub_pow_four_le_one_add_pow_four (s t : ℝ) :
    (s - t) ^ 4 ≤ 8 * (1 + s ^ 4 + t ^ 4) := by
  have h1 : (s - t) ^ 2 ≤ 2 * (s ^ 2 + t ^ 2) := by nlinarith [sq_nonneg (s + t)]
  have h2 : (s - t) ^ 4 ≤ 4 * (s ^ 2 + t ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg (s - t)) h1 2
    nlinarith
  nlinarith [sq_nonneg (s ^ 2 - t ^ 2)]

theorem abs_pow_three_le_one_add_pow_four (d : ℝ) : |d| ^ 3 ≤ 1 + d ^ 4 := by
  have h4 : d ^ 4 = |d| ^ 4 := (Even.pow_abs (by decide) d).symm
  rcases le_total |d| 1 with h | h
  · nlinarith [pow_le_one₀ (abs_nonneg d) h (n := 3), pow_nonneg (abs_nonneg d) 4]
  · rw [h4]
    nlinarith [pow_le_pow_left₀ zero_le_one h 3, pow_nonneg (abs_nonneg d) 3]

theorem abs_pow_three_mul_le_one_add_pow_four (s t : ℝ) : |s ^ 3 * t| ≤ 1 + s ^ 4 + t ^ 4 := by
  rw [abs_mul, abs_pow]
  have ha := abs_nonneg s
  have hb := abs_nonneg t
  have h4s : s ^ 4 = |s| ^ 4 := (Even.pow_abs (by decide) s).symm
  have h4t : t ^ 4 = |t| ^ 4 := (Even.pow_abs (by decide) t).symm
  have key : |s| ^ 3 * |t| ≤ (3 * |s| ^ 4 + |t| ^ 4) / 4 := by
    nlinarith [mul_nonneg (sq_nonneg (|s| - |t|))
      (by positivity : (0 : ℝ) ≤ 3 * |s| ^ 2 + 2 * |s| * |t| + |t| ^ 2)]
  rw [h4s, h4t]
  nlinarith [pow_nonneg ha 4, pow_nonneg hb 4]

theorem sq_mul_sq_le_one_add_pow_four (s t : ℝ) : s ^ 2 * t ^ 2 ≤ 1 + s ^ 4 + t ^ 4 := by
  nlinarith [sq_nonneg (s ^ 2 - t ^ 2)]

theorem sq_le_one_add_pow_four (s : ℝ) : s ^ 2 ≤ 1 + s ^ 4 := by
  nlinarith [sq_nonneg (s ^ 2 - 1)]

end Growth

section Resample

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

omit [DecidableEq ι] in
/-- A continuous function of `F` dominated by `C (1 + s⁴)` is integrable when `F ∈ L⁴`. -/
theorem integrable_comp_of_abs_le {F : (∀ i, Ω i) → ℝ} (hFm : Measurable F)
    (hF4 : MemLp F 4 (Measure.pi μ)) {g : ℝ → ℝ} (hg : Continuous g) (C : ℝ)
    (hb : ∀ s, |g s| ≤ C * (1 + s ^ 4)) : Integrable (fun x => g (F x)) (Measure.pi μ) :=
  integrable_of_abs_le_sum_four ![F] (fun j => by fin_cases j; exact hF4)
    (hg.measurable.comp hFm).aestronglyMeasurable C fun x => by simpa using hb (F x)

/-- A continuous function of `F(x)` and of `F` with its `a`-th coordinate resampled, dominated by
`C (1 + s⁴ + t⁴)`, is integrable when `F ∈ L⁴`. -/
theorem integrable_resample_of_abs_le {F : (∀ i, Ω i) → ℝ} (hFm : Measurable F)
    (hF4 : MemLp F 4 (Measure.pi μ)) (a : ι) {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (C : ℝ) (hb : ∀ s t, |g s t| ≤ C * (1 + s ^ 4 + t ^ 4)) :
    Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      g (F z.1) (F (({a} : Finset ι).piecewise z.2 z.1))) ((Measure.pi μ).prod (Measure.pi μ)) := by
  have hr : MeasurePreserving (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      ({a} : Finset ι).piecewise z.2 z.1) ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) :=
    measurePreserving_piecewise_swap {a}
  have hu : MemLp (fun z : (∀ i, Ω i) × (∀ i, Ω i) => F z.1) 4
      ((Measure.pi μ).prod (Measure.pi μ)) := hF4.comp_measurePreserving measurePreserving_fst_pi
  have hv : MemLp (fun z : (∀ i, Ω i) × (∀ i, Ω i) => F (({a} : Finset ι).piecewise z.2 z.1)) 4
      ((Measure.pi μ).prod (Measure.pi μ)) := hF4.comp_measurePreserving hr
  have hm : Measurable fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      g (F z.1) (F (({a} : Finset ι).piecewise z.2 z.1)) :=
    hg.measurable.comp ((hFm.comp measurable_fst).prodMk (hFm.comp hr.measurable))
  refine integrable_of_abs_le_sum_four ![fun z => F z.1, fun z => F (({a} : Finset ι).piecewise
    z.2 z.1)] (fun j => by fin_cases j; exacts [hu, hv]) hm.aestronglyMeasurable C fun z => ?_
  simpa [Fin.sum_univ_two, add_assoc] using hb (F z.1) (F (({a} : Finset ι).piecewise z.2 z.1))

end Resample

/-! ### Completely degenerate forms -/

section Form

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- A **completely degenerate form of order `k`** in independent variables with laws `μ_i`: for
`I ∈ 𝒮`, `#I = k`, `W_I ∈ L⁴` is measurable, depends only on the coordinates in `I`, and is
centred in each of them. -/
structure IsDegenerateForm (μ : ∀ i, Measure (Ω i)) (𝒮 : Finset (Finset ι)) (k : ℕ)
    (W : Finset ι → (∀ i, Ω i) → ℝ) : Prop where
  card_eq : ∀ I ∈ 𝒮, #I = k
  measurable : ∀ I ∈ 𝒮, Measurable (W I)
  memLp : ∀ I ∈ 𝒮, MemLp (W I) 4 (Measure.pi μ)
  update_eq : ∀ I ∈ 𝒮, ∀ a, a ∉ I → ∀ x (z : Ω a), W I (Function.update x a z) = W I x
  integral_update : ∀ I ∈ 𝒮, ∀ a ∈ I, ∀ x, ∫ z, W I (Function.update x a z) ∂μ a = 0

variable {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {𝒮 : Finset (Finset ι)}
  {k : ℕ} {W : Finset ι → (∀ i, Ω i) → ℝ}

namespace IsDegenerateForm

/-- `E_a W_I = 0` for `a ∈ I` and `E_a W_I = W_I` for `a ∉ I`. -/
theorem condOn_eq (hW : IsDegenerateForm μ 𝒮 k W) {I : Finset ι} (hI : I ∈ 𝒮) (a : ι)
    (x : ∀ i, Ω i) : condOn μ {a} (W I) x = if a ∈ I then 0 else W I x := by
  split_ifs with ha
  · rw [condOn_singleton_apply (hW.measurable I hI)]
    exact hW.integral_update I hI a ha x
  · exact condOn_singleton_of_invariant (hW.update_eq I hI a ha) x

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem measurable_sum (hW : IsDegenerateForm μ 𝒮 k W) :
    Measurable (fun x => ∑ I ∈ 𝒮, W I x) :=
  Finset.measurable_fun_sum _ fun I hI => hW.measurable I hI

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem memLp_sum (hW : IsDegenerateForm μ 𝒮 k W) :
    MemLp (fun x => ∑ I ∈ 𝒮, W I x) 4 (Measure.pi μ) :=
  memLp_finsetSum _ fun I hI => hW.memLp I hI

/-- **The number operator on the `k`-th chaos**: `∑_a (F - E_a F) = k F` almost everywhere. -/
theorem sum_sub_condOn_ae (hW : IsDegenerateForm μ 𝒮 k W) :
    ∀ᵐ x ∂Measure.pi μ, ∑ a, ((∑ I ∈ 𝒮, W I x) - condOn μ {a} (fun x => ∑ I ∈ 𝒮, W I x) x) =
      k * ∑ I ∈ 𝒮, W I x := by
  have hint : ∀ I ∈ 𝒮, Integrable (W I) (Measure.pi μ) := fun I hI =>
    (hW.memLp I hI).integrable (by norm_num)
  have he : (fun x => ∑ I ∈ 𝒮, W I x) = ∑ I ∈ 𝒮, W I := by
    funext x
    rw [Finset.sum_apply]
  have h := ae_all_iff.2 fun a => condOn_sum_ae (μ := μ) 𝒮 hint {a}
  filter_upwards [h] with x hx
  rw [he]
  simp only [hx, Finset.sum_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hW.condOn_eq hI]
  have : ∑ a, (W I x - if a ∈ I then 0 else W I x) = ∑ a, if a ∈ I then W I x else 0 :=
    Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hW.card_eq I hI,
    nsmul_eq_mul]

/-- **A free index kills the expectation**: if `a ∈ I` and `G` does not depend on the `a`-th
coordinate, then `E[W_I G] = 0`. -/
theorem integral_mul_eq_zero (hW : IsDegenerateForm μ 𝒮 k W) {I : Finset ι} (hI : I ∈ 𝒮)
    {a : ι} (ha : a ∈ I) {G : (∀ i, Ω i) → ℝ}
    (hG : ∀ x (z : Ω a), G (Function.update x a z) = G x)
    (hint : Integrable (fun x => W I x * G x) (Measure.pi μ)) :
    ∫ x, W I x * G x ∂Measure.pi μ = 0 := by
  rw [← integral_condOn_of_integrable hint {a}]
  have hinv : ∀ x y, G (({a} : Finset ι).piecewise y x) = G x :=
    apply_piecewise_singleton_of_invariant hG
  have e : (fun x => W I x * G x) = G * W I := by
    funext x
    simp only [Pi.mul_apply]
    ring
  rw [e, condOn_mul_of_invariant hinv]
  simp [hW.condOn_eq hI, ha]

end IsDegenerateForm

end Form

/-! ### Stein's method with the resampling of one coordinate -/

section Stein

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

variable (μ : ∀ i, Measure (Ω i)) in
/-- The carré du champ `Γ(F, F)(x) = ½ ∑_a E'[(F x - F x^a)²]`, where `x^a` is `x` with its
`a`-th coordinate resampled. -/
noncomputable def gammaPi (F : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  1 / 2 * ∑ a, ∫ y, (F x - F (({a} : Finset ι).piecewise y x)) ^ 2 ∂Measure.pi μ

variable (μ : ∀ i, Measure (Ω i)) in
/-- The fourth-order remainder `R = ∑_a E E'[(F x - F x^a)⁴]`. -/
noncomputable def remainderPi (F : (∀ i, Ω i) → ℝ) : ℝ :=
  ∑ a, ∫ z, (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 4
    ∂(Measure.pi μ).prod (Measure.pi μ)

variable {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- `∫ g(x) (F x - F x^a)² dP dP' = ∫ g(x) ∫ (F x - F x^a)² dP' dP`. -/
theorem integral_mul_resample_sq {F g : (∀ i, Ω i) → ℝ} (a : ι)
    (hi : Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      g z.1 * (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 2)
      ((Measure.pi μ).prod (Measure.pi μ))) :
    ∫ z, g z.1 * (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 2
        ∂(Measure.pi μ).prod (Measure.pi μ) =
      ∫ x, g x * ∫ y, (F x - F (({a} : Finset ι).piecewise y x)) ^ 2 ∂Measure.pi μ
        ∂Measure.pi μ := by
  rw [integral_prod _ hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    dsimp only
    exact integral_const_mul _ _)

theorem integrable_mul_integral_resample_sq {F g : (∀ i, Ω i) → ℝ} (a : ι)
    (hi : Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      g z.1 * (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 2)
      ((Measure.pi μ).prod (Measure.pi μ))) :
    Integrable (fun x => g x * ∫ y, (F x - F (({a} : Finset ι).piecewise y x)) ^ 2
      ∂Measure.pi μ) (Measure.pi μ) :=
  hi.integral_prod_left.congr (Filter.Eventually.of_forall fun x => by
    dsimp only
    exact integral_const_mul _ _)

/-- `E[g Γ(F, F)] = ½ ∑_a E E'[g(x) (F x - F x^a)²]`. -/
theorem integral_mul_gammaPi {F g : (∀ i, Ω i) → ℝ}
    (hi : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      g z.1 * (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 2)
      ((Measure.pi μ).prod (Measure.pi μ))) :
    ∫ x, g x * gammaPi μ F x ∂Measure.pi μ = 1 / 2 * ∑ a, ∫ z, g z.1 *
      (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 2 ∂(Measure.pi μ).prod (Measure.pi μ) := by
  simp only [integral_mul_resample_sq _ (hi _)]
  rw [← integral_finsetSum _ fun a _ => integrable_mul_integral_resample_sq a (hi a),
    ← integral_const_mul (1 / 2 : ℝ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [gammaPi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem integrable_gammaPi {F : (∀ i, Ω i) → ℝ} (hFm : Measurable F)
    (hF4 : MemLp F 4 (Measure.pi μ)) : Integrable (gammaPi μ F) (Measure.pi μ) := by
  have hi : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 2)
      ((Measure.pi μ).prod (Measure.pi μ)) := fun a =>
    integrable_resample_of_abs_le (g := fun s t => (s - t) ^ 2) hFm hF4 a
      (by fun_prop) 2 fun s t => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact sub_sq_le_one_add_pow_four s t
  have := (integrable_finsetSum univ fun a _ => (hi a).integral_prod_left)
  exact this.const_mul (1 / 2)

/-- **Stein's bound for the resampling of one coordinate**: if `∑_a (F - E_a F) = k F`
(`k ≥ 1`) and `F ∈ L⁴`, then for every `1`-Lipschitz `h`,
`|E[h(F)] - E[h(N)]| ≤ √(2/π) E|1 - Γ/k| + (1/2k) ∑_a E E'|F - F^a|³`. -/
theorem abs_integral_sub_gaussianReal_le_pi {F : (∀ i, Ω i) → ℝ} (hFm : Measurable F)
    (hF4 : MemLp F 4 (Measure.pi μ)) {k : ℕ} (hk : 1 ≤ k)
    (hL : ∀ᵐ x ∂Measure.pi μ, ∑ a, (F x - condOn μ {a} F x) = k * F x) {h : ℝ → ℝ}
    (hh : LipschitzWith 1 h) :
    |∫ x, h (F x) ∂Measure.pi μ - ∫ z, h z ∂gaussianReal 0 1| ≤
      √(2 / Real.pi) * ∫ x, |1 - gammaPi μ F x / k| ∂Measure.pi μ +
        1 / (2 * k) * ∑ a, ∫ z, |F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)| ^ 3
          ∂(Measure.pi μ).prod (Measure.pi μ) := by
  set P := Measure.pi μ
  set N := ∫ z, h z ∂gaussianReal 0 1
  set L := √(2 / Real.pi)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  obtain ⟨f, f', hfd, hfeq, hb, hL2⟩ : ∃ f f' : ℝ → ℝ, (∀ w, HasDerivAt f (f' w) w) ∧
      (∀ w, f' w = w * f w + (h w - N)) ∧ (∀ w, |f' w| ≤ L) ∧ LipschitzWith 2 f' := by
    refine ⟨steinSolution h, deriv (steinSolution h), fun w =>
      (hasDerivAt_steinSolution hh w).differentiableAt.hasDerivAt, deriv_steinSolution hh,
      fun w => ?_, ?_⟩
    · have := abs_deriv_steinSolution_le_sqrt_two_div_pi hh w
      rwa [NNReal.coe_one, mul_one] at this
    · have := lipschitzWith_deriv_steinSolution hh
      rwa [mul_one] at this
  have htay : ∀ u v, |f v - f u - f' u * (v - u)| ≤ (v - u) ^ 2 := fun u v => by
    have := abs_sub_sub_mul_le_of_lipschitzWith hfd hL2 u v
    norm_num at this
    exact this
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun w => (hfd w).continuousAt
  have hf'c : Continuous f' := hL2.continuous
  have hgrowth : ∀ w, |f w| ≤ |f 0| + L * |w| := by
    have hlip : LipschitzWith L.toNNReal f :=
      lipschitzWith_of_nnNorm_deriv_le (fun w => (hfd w).differentiableAt) fun w => by
        rw [(hfd w).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL0,
          Real.norm_eq_abs]
        exact hb w
    intro w
    have := hlip.dist_le_mul w 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, Real.coe_toNNReal _ hL0] at this
    linarith [abs_sub_abs_le_abs_sub (f w) (f 0)]
  set A := |f 0| + L with hA
  have hA0 : 0 ≤ A := by positivity
  have hfmul : ∀ s t, |f s * t| ≤ 2 * A * (1 + s ^ 4 + t ^ 4) := fun s t => by
    rw [abs_mul]
    have h1 := abs_le_one_add_pow_four t
    have h2 := abs_mul_le_one_add_pow_four s t
    rw [abs_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right (hgrowth s) (abs_nonneg t)
    have h4 : 0 ≤ s ^ 4 := by positivity
    have h5 : 0 ≤ t ^ 4 := by positivity
    nlinarith [abs_nonneg t, abs_nonneg (f 0), abs_nonneg s]
  -- integrability
  have iF : Integrable F P := hF4.integrable (by norm_num)
  have ifF : Integrable (fun x => f (F x) * F x) P :=
    integrable_comp_of_abs_le hFm hF4 (g := fun s => f s * s) (by fun_prop) (4 * A) fun s => by
      nlinarith [hfmul s s]
  have if' : Integrable (fun x => f' (F x)) P :=
    integrable_comp_of_abs_le hFm hF4 hf'c L fun s => by
      nlinarith [hb s, pow_nonneg (sq_nonneg s) 2]
  have ih : Integrable (fun x => h (F x)) P := by
    refine integrable_comp_of_abs_le hFm hF4 hh.continuous (|h 0| + 1) fun s => ?_
    have := hh.dist_le_mul s 0
    simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at this
    have h1 := abs_le_one_add_pow_four s
    have h2 : 0 ≤ s ^ 4 := by positivity
    nlinarith [abs_sub_abs_le_abs_sub (h s) (h 0), abs_nonneg (h 0)]
  have i2 : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      f (F z.1) * F (({a} : Finset ι).piecewise z.2 z.1)) (P.prod P) := fun a =>
    integrable_resample_of_abs_le hFm hF4 a (g := fun s t => f s * t) (by fun_prop) (2 * A)
      hfmul
  have i3 : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      f (F (({a} : Finset ι).piecewise z.2 z.1)) * F z.1) (P.prod P) := fun a =>
    integrable_resample_of_abs_le hFm hF4 a (g := fun s t => f t * s) (by fun_prop) (2 * A)
      fun s t => by linarith [hfmul t s]
  have iq : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      f' (F z.1) * (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 2) (P.prod P) := fun a =>
    integrable_resample_of_abs_le hFm hF4 a (g := fun s t => f' s * (s - t) ^ 2) (by fun_prop)
      (2 * L) fun s t => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (s - t))]
        nlinarith [hb s, sub_sq_le_one_add_pow_four s t, sq_nonneg (s - t), abs_nonneg (f' s)]
  set ρ : ℝ → ℝ → ℝ := fun u v => f v - f u - f' u * (v - u) with hρ
  have iρ : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      ρ (F z.1) (F (({a} : Finset ι).piecewise z.2 z.1)) *
        (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1))) (P.prod P) := fun a =>
    integrable_resample_of_abs_le hFm hF4 a (g := fun s t => ρ s t * (s - t)) (by fun_prop) 9
      fun s t => by
        rw [abs_mul]
        have h1 : |ρ s t| ≤ (s - t) ^ 2 := by
          have := htay s t
          rwa [show (t - s) ^ 2 = (s - t) ^ 2 by ring] at this
        have h2 := abs_pow_three_le_one_add_pow_four (s - t)
        have h3 := sub_pow_four_le_one_add_pow_four s t
        have h4 : (s - t) ^ 2 * |s - t| = |s - t| ^ 3 := by rw [← sq_abs]; ring
        have h5 : 0 ≤ s ^ 4 + t ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (s - t))]
  have ic : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      |F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)| ^ 3) (P.prod P) := fun a =>
    integrable_resample_of_abs_le hFm hF4 a (g := fun s t => |s - t| ^ 3) (by fun_prop) 9
      fun s t => by
        rw [abs_of_nonneg (by positivity)]
        have h5 : 0 ≤ s ^ 4 + t ^ 4 := by positivity
        nlinarith [abs_pow_three_le_one_add_pow_four (s - t), sub_pow_four_le_one_add_pow_four s t]
  have iΓ := integrable_gammaPi hFm hF4 (μ := μ)
  -- the integration by parts
  have hK : ∑ a, ∫ z, (f (F z.1) - f (F (({a} : Finset ι).piecewise z.2 z.1))) *
      (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ∂P.prod P =
      2 * k * ∫ x, f (F x) * F x ∂P :=
    sum_integral_sub_mul_sub_resample (G := fun x => f (F x)) (H := F) ifF i2 i3 hL
  have hsplit : ∀ a : ι, ∫ z, (f (F z.1) - f (F (({a} : Finset ι).piecewise z.2 z.1))) *
      (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ∂P.prod P =
      ∫ z, f' (F z.1) * (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 2 ∂P.prod P -
        ∫ z, ρ (F z.1) (F (({a} : Finset ι).piecewise z.2 z.1)) *
          (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ∂P.prod P := fun a => by
    rw [← integral_sub (iq a) (iρ a)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hρ]
    ring
  simp only [hsplit, Finset.sum_sub_distrib] at hK
  have hΓ := integral_mul_gammaPi (μ := μ) (F := F) (g := fun x => f' (F x)) iq
  -- the Stein equation
  have hstein : ∫ x, h (F x) ∂P - N = ∫ x, f' (F x) ∂P - ∫ x, f (F x) * F x ∂P := by
    have e : (fun x => h (F x)) = fun x => (f' (F x) - f (F x) * F x) + N := by
      funext x
      rw [hfeq]
      ring
    have i' : Integrable (fun x => f' (F x) - f (F x) * F x) P := if'.sub ifF
    rw [e, integral_add i' (integrable_const N), integral_sub if' ifF,
      integral_const, probReal_univ, one_smul]
    ring
  set T := ∑ a, ∫ z, ρ (F z.1) (F (({a} : Finset ι).piecewise z.2 z.1)) *
    (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ∂P.prod P with hT
  have i1Γ : Integrable (fun x => 1 - gammaPi μ F x / k) P :=
    (integrable_const 1).sub (iΓ.div_const _)
  have if'Γ : Integrable (fun x => f' (F x) * (1 - gammaPi μ F x / k)) P :=
    i1Γ.bdd_mul if'.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hb (F x))
  have if'Γ' : Integrable (fun x => f' (F x) * gammaPi μ F x) P :=
    iΓ.bdd_mul if'.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hb (F x))
  have hmain : ∫ x, h (F x) ∂P - N =
      ∫ x, f' (F x) * (1 - gammaPi μ F x / k) ∂P + T / (2 * k) := by
    have e1 : ∫ x, f' (F x) * (1 - gammaPi μ F x / k) ∂P =
        ∫ x, f' (F x) ∂P - (∫ x, f' (F x) * gammaPi μ F x ∂P) / k := by
      rw [← integral_div, ← integral_sub if' (if'Γ'.div_const _)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    rw [hstein, e1, hΓ]
    have hfF : ∫ x, f (F x) * F x ∂P = (∑ a, ∫ z, f' (F z.1) *
        (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 2 ∂P.prod P - T) / (2 * k) := by
      rw [hT, hK]
      field_simp
    rw [hfF]
    field_simp
    ring
  have hb1 : |∫ x, f' (F x) * (1 - gammaPi μ F x / k) ∂P| ≤
      L * ∫ x, |1 - gammaPi μ F x / k| ∂P := by
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine integral_mono if'Γ.abs (i1Γ.abs.const_mul L) fun x => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb (F x)) (abs_nonneg _)
  have hb2 : |T| ≤ ∑ a, ∫ z, |F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)| ^ 3
      ∂P.prod P := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (abs_integral_le_integral_abs).trans (integral_mono (iρ a).abs (ic a) fun z => ?_)
    have h1 := htay (F z.1) (F (({a} : Finset ι).piecewise z.2 z.1))
    rw [show (F (({a} : Finset ι).piecewise z.2 z.1) - F z.1) ^ 2 =
      |F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)| ^ 2 by rw [sq_abs]; ring] at h1
    dsimp only
    rw [abs_mul, hρ]
    calc _ ≤ |F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)| ^ 2 *
          |F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := by ring
  rw [hmain]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * k)]
  have : |T| / (2 * k) ≤ 1 / (2 * k) * ∑ a, ∫ z, |F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)|
      ^ 3 ∂P.prod P := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hb2 (by positivity)
  linarith

end Stein

/-! ### The spectral inequalities -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- `E[(∑_S c_S H_S)(∑_T d_T H_T)] = ∑_S c_S d_S E[H_S²]`, by orthogonality of the Hoeffding
components. -/
theorem integral_sum_mul_sum_hoeffding {H : (∀ i, Ω i) → ℝ} (hH : MemLp H 2 (Measure.pi μ))
    (c d : Finset ι → ℝ) :
    ∫ x, (∑ S, c S * hoeffding μ S H x) * (∑ T, d T * hoeffding μ T H x) ∂Measure.pi μ =
      ∑ S, c S * d S * ∫ x, hoeffding μ S H x ^ 2 ∂Measure.pi μ := by
  have hint : ∀ S T, Integrable (fun x => c S * hoeffding μ S H x * (d T * hoeffding μ T H x))
      (Measure.pi μ) := fun S T =>
    (((memLp_hoeffding one_le_two hH S).integrable_mul
      (memLp_hoeffding one_le_two hH T)).const_mul (c S * d T)).congr
      (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  simp only [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun S _ => integrable_finsetSum _ fun T _ => hint S T]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_finsetSum _ fun T _ => hint S T, Finset.sum_eq_single S]
  · rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  · intro T _ hT
    have h0 := integral_hoeffding_mul_hoeffding_of_memLp (μ := μ) hH hH (Ne.symm hT)
    rw [show (fun x => c S * hoeffding μ S H x * (d T * hoeffding μ T H x)) =
      fun x => (c S * d T) * (hoeffding μ S H x * hoeffding μ T H x) from
        funext fun x => by ring, integral_const_mul, h0, mul_zero]
  · simp

/-- `L H = ∑_S |S| H_S` almost everywhere, for integrable `H`. -/
theorem numberOp_ae_eq_sum_hoeffding {H : (∀ i, Ω i) → ℝ} (hH : Integrable H (Measure.pi μ)) :
    numberOp μ H =ᵐ[Measure.pi μ] fun x => ∑ S, (#S : ℝ) * hoeffding μ S H x := by
  have h1 : ∀ a : ι, condOn μ {a} H =ᵐ[Measure.pi μ] ∑ S, condOn μ {a} (hoeffding μ S H) := by
    intro a
    have := condOn_sum_ae (μ := μ) univ (fun S _ => integrable_hoeffding hH S) {a}
    rwa [sum_hoeffding] at this
  have h2 : ∀ S : Finset ι, numberOp μ (hoeffding μ S H) =ᵐ[Measure.pi μ]
      (#S : ℝ) • hoeffding μ S H := fun S => numberOp_hoeffding_ae hH S
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with x hx1 hx2
  have hHx : H x = ∑ S, hoeffding μ S H x := by
    conv_lhs => rw [← sum_hoeffding (μ := μ) H]
    rw [Finset.sum_apply]
  have e : numberOp μ H x = ∑ S, numberOp μ (hoeffding μ S H) x := by
    simp only [numberOp, grad, Finset.sum_apply, Pi.sub_apply]
    simp only [hx1, Finset.sum_apply]
    rw [hHx]
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_comm
  rw [e]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hx2 S, Pi.smul_apply, smul_eq_mul]

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem integral_hoeffding_sq_nonneg (H : (∀ i, Ω i) → ℝ) (S : Finset ι) :
    0 ≤ ∫ x, hoeffding μ S H x ^ 2 ∂Measure.pi μ :=
  integral_nonneg fun _ => sq_nonneg _

/-- The three quadratic forms in the Hoeffding components. -/
theorem integral_sq_numberOp_eq_sum_hoeffding {H : (∀ i, Ω i) → ℝ}
    (hH : MemLp H 2 (Measure.pi μ)) :
    (∫ x, H x ^ 2 ∂Measure.pi μ = ∑ S, ∫ x, hoeffding μ S H x ^ 2 ∂Measure.pi μ) ∧
    (∫ x, H x * numberOp μ H x ∂Measure.pi μ =
      ∑ S, (#S : ℝ) * ∫ x, hoeffding μ S H x ^ 2 ∂Measure.pi μ) ∧
    ∀ q : ℝ, ∫ x, (numberOp μ H x - q * H x) ^ 2 ∂Measure.pi μ =
      ∑ S, ((#S : ℝ) - q) ^ 2 * ∫ x, hoeffding μ S H x ^ 2 ∂Measure.pi μ := by
  have hHx : ∀ x, H x = ∑ S, 1 * hoeffding μ S H x := fun x => by
    conv_lhs => rw [← sum_hoeffding (μ := μ) H]
    simp [Finset.sum_apply]
  have hL := numberOp_ae_eq_sum_hoeffding (μ := μ) (hH.integrable one_le_two)
  refine ⟨?_, ?_, fun q => ?_⟩
  · have := integral_sum_mul_sum_hoeffding hH (fun _ => 1) (fun _ => 1)
    simp only [one_mul] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [sq]
    congr 1 <;> simpa using hHx x
  · have := integral_sum_mul_sum_hoeffding hH (fun _ => 1) (fun S => (#S : ℝ))
    simp only [one_mul] at this
    rw [← this]
    refine integral_congr_ae (hL.mono fun x hx => ?_)
    dsimp only
    rw [hx]
    congr 1
    simpa using hHx x
  · have := integral_sum_mul_sum_hoeffding hH (fun S => (#S : ℝ) - q) (fun S => (#S : ℝ) - q)
    simp only [← sq] at this
    rw [← this]
    refine integral_congr_ae (hL.mono fun x hx => ?_)
    dsimp only
    rw [hx, hHx x]
    simp only [one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, sub_mul]

/-- **The spectral inequality on the chaoses of order at most `q`**: if the Hoeffding components
of `H` of order `> q` vanish, then `E[(L H - q H)²] ≤ q (q E[H²] - E[H L H])`. -/
theorem integral_numberOp_sub_sq_le {H : (∀ i, Ω i) → ℝ} (hH : MemLp H 2 (Measure.pi μ))
    {q : ℕ} (hq : ∀ S : Finset ι, q < #S → ∫ x, hoeffding μ S H x ^ 2 ∂Measure.pi μ = 0) :
    ∫ x, (numberOp μ H x - q * H x) ^ 2 ∂Measure.pi μ ≤
      q * (q * ∫ x, H x ^ 2 ∂Measure.pi μ - ∫ x, H x * numberOp μ H x ∂Measure.pi μ) := by
  obtain ⟨h1, h2, h3⟩ := integral_sq_numberOp_eq_sum_hoeffding hH
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  have h0 := integral_hoeffding_sq_nonneg (μ := μ) H S
  by_cases hS : q < #S
  · rw [hq S hS]
    simp
  · have hS' : (#S : ℝ) ≤ q := by exact_mod_cast not_lt.1 hS
    have hS0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
    have : ((#S : ℝ) - q) ^ 2 ≤ q * (q - #S) := by nlinarith
    nlinarith

/-- **The Efron–Stein inequality** in the form `Var H ≤ E[H L H]`. -/
theorem integral_sq_sub_sq_le_integral_mul_numberOp {H : (∀ i, Ω i) → ℝ}
    (hH : MemLp H 2 (Measure.pi μ)) :
    ∫ x, H x ^ 2 ∂Measure.pi μ - (∫ x, H x ∂Measure.pi μ) ^ 2 ≤
      ∫ x, H x * numberOp μ H x ∂Measure.pi μ := by
  obtain ⟨h1, h2, -⟩ := integral_sq_numberOp_eq_sum_hoeffding hH
  have h0 : ∫ x, hoeffding μ ∅ H x ^ 2 ∂Measure.pi μ = (∫ x, H x ∂Measure.pi μ) ^ 2 := by
    rw [hoeffding_empty]
    simp
  rw [h1, h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), h0]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add, add_sub_cancel_left]
  refine Finset.sum_le_sum fun S hS => ?_
  have hS1 : (1 : ℝ) ≤ #S := by
    have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hS))
    exact_mod_cast this
  have h0 := integral_hoeffding_sq_nonneg (μ := μ) H S
  nlinarith

/-- A Hoeffding component `H_S` vanishes if `H` does not depend on some coordinate of `S`. -/
theorem hoeffding_ae_eq_zero_of_invariant {H : (∀ i, Ω i) → ℝ} (hH : Integrable H (Measure.pi μ))
    {S : Finset ι} {b : ι} (hb : b ∈ S) (hinv : ∀ x (z : Ω b), H (Function.update x b z) = H x) :
    hoeffding μ S H =ᵐ[Measure.pi μ] 0 := by
  have hc : ∀ U : Finset ι, ∀ x (z : Ω b),
      condOn μ U H (Function.update x b z) = condOn μ U H x := by
    intro U x z
    simp only [condOn]
    congr 1
    funext y
    by_cases hbU : b ∈ U
    · congr 1
      funext i
      by_cases hi : i ∈ U
      · simp [hi]
      · have hib : i ≠ b := fun h => hi (h ▸ hbU)
        simp [hi, hib]
    · rw [← Finset.update_piecewise_of_notMem (hi := hbU), hinv]
  have hS : ∀ x (z : Ω b), hoeffding μ S H (Function.update x b z) = hoeffding μ S H x := by
    intro x z
    simp only [hoeffding, Finset.sum_apply, Pi.smul_apply, hc]
  have h1 := condOn_hoeffding_of_mem_ae (μ := μ) hH hb
  filter_upwards [h1] with x hx
  rw [← hx, condOn_singleton_of_invariant hS]

/-- `π_S` is additive almost everywhere on integrable functionals. -/
theorem hoeffding_sum_ae {κ : Type*} (s : Finset κ) {G : κ → (∀ i, Ω i) → ℝ}
    (hG : ∀ j ∈ s, Integrable (G j) (Measure.pi μ)) (S : Finset ι) :
    hoeffding μ S (∑ j ∈ s, G j) =ᵐ[Measure.pi μ] ∑ j ∈ s, hoeffding μ S (G j) := by
  have h : ∀ T ∈ S.powerset, condOn μ Tᶜ (∑ j ∈ s, G j) =ᵐ[Measure.pi μ]
      ∑ j ∈ s, condOn μ Tᶜ (G j) := fun T _ => condOn_sum_ae s hG Tᶜ
  filter_upwards [(Filter.eventually_all_finset _).2 h] with x hx
  simp only [hoeffding, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [hx T hT, Finset.sum_apply, Finset.mul_sum]

end Spectral

/-! ### The fourth-moment bound -/

section FourthMoment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- `E|X| ≤ √(E[X²])` on a probability space. -/
theorem integral_abs_le_sqrt_integral_sq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {f : X → ℝ} (hf : MemLp f 2 ν) :
    ∫ x, |f x| ∂ν ≤ √(∫ x, f x ^ 2 ∂ν) := by
  set m := ∫ x, |f x| ∂ν
  have hf1 : Integrable (fun x => |f x|) ν := (hf.integrable one_le_two).abs
  have hf2 : Integrable (fun x => f x ^ 2) ν := hf.integrable_sq
  have h0 : 0 ≤ ∫ x, (|f x| - m) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have e : ∫ x, (|f x| - m) ^ 2 ∂ν = ∫ x, f x ^ 2 ∂ν - m ^ 2 := by
    have hA : Integrable (fun x => f x ^ 2 - 2 * m * |f x|) ν := hf2.sub (hf1.const_mul _)
    have e1 : (fun x => (|f x| - m) ^ 2) = fun x => (f x ^ 2 - 2 * m * |f x|) + m ^ 2 := by
      funext x
      rw [sub_sq, sq_abs]
      ring
    rw [e1, integral_add hA (integrable_const _), integral_sub hf2 (hf1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  rw [e] at h0
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- `Γ(F, F) - k = -½ (L(F² - 1) - 2k (F² - 1))` on the `k`-th chaos. -/
theorem gammaPi_sub_ae {F : (∀ i, Ω i) → ℝ} (hFm : Measurable F)
    (hF4 : MemLp F 4 (Measure.pi μ)) {k : ℕ}
    (hL : ∀ᵐ x ∂Measure.pi μ, ∑ a, (F x - condOn μ {a} F x) = k * F x) :
    ∀ᵐ x ∂Measure.pi μ, gammaPi μ F x - k = -(1 / 2) *
      (numberOp μ (fun x => F x ^ 2 - 1) x - 2 * k * (F x ^ 2 - 1)) := by
  have iF : Integrable F (Measure.pi μ) := hF4.integrable (by norm_num)
  have iF2 : Integrable (fun x => F x ^ 2) (Measure.pi μ) :=
    integrable_comp_of_abs_le hFm hF4 (g := fun s => s ^ 2) (by fun_prop) 1 fun s => by
      rw [abs_of_nonneg (sq_nonneg s), one_mul]; exact sq_le_one_add_pow_four s
  have h1 := ae_all_iff.2 fun a : ι => ae_integrable_comp_piecewise (μ := μ) iF {a}
  have h2 := ae_all_iff.2 fun a : ι => ae_integrable_comp_piecewise (μ := μ) iF2 {a}
  filter_upwards [hL, h1, h2] with x hx hx1 hx2
  have e1 : ∀ a : ι, ∫ y, (F x - F (({a} : Finset ι).piecewise y x)) ^ 2 ∂Measure.pi μ =
      F x ^ 2 - 2 * F x * condOn μ {a} F x + condOn μ {a} (fun x => F x ^ 2) x := by
    intro a
    have e : (fun y => (F x - F (({a} : Finset ι).piecewise y x)) ^ 2) = fun y =>
        (F x ^ 2 - 2 * F x * F (({a} : Finset ι).piecewise y x)) +
          F (({a} : Finset ι).piecewise y x) ^ 2 := by
      funext y
      ring
    have hA : Integrable (fun y => F x ^ 2 - 2 * F x * F (({a} : Finset ι).piecewise y x))
        (Measure.pi μ) := (integrable_const _).sub ((hx1 a).const_mul _)
    rw [e, integral_add hA (hx2 a), integral_sub (integrable_const _) ((hx1 a).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    rfl
  have e2 : ∀ a : ι, condOn μ {a} (fun x => F x ^ 2 - 1) x =
      condOn μ {a} (fun x => F x ^ 2) x - 1 := by
    intro a
    simp only [condOn]
    rw [integral_sub (hx2 a) (integrable_const _), integral_const, probReal_univ, one_smul]
  have hc : ∑ a : ι, condOn μ {a} F x = Fintype.card ι * F x - k * F x := by
    rw [← hx, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  simp only [gammaPi, numberOp, grad, Finset.sum_apply, Pi.sub_apply, e1, e2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- `∑_a E E'[(F - F^a)²] = 2k E[F²]` on the `k`-th chaos. -/
theorem sum_integral_resample_sq {F : (∀ i, Ω i) → ℝ} (hFm : Measurable F)
    (hF4 : MemLp F 4 (Measure.pi μ)) {k : ℕ}
    (hL : ∀ᵐ x ∂Measure.pi μ, ∑ a, (F x - condOn μ {a} F x) = k * F x) :
    ∑ a, ∫ z, (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 2
        ∂(Measure.pi μ).prod (Measure.pi μ) = 2 * k * ∫ x, F x ^ 2 ∂Measure.pi μ := by
  have h := sum_integral_sub_mul_sub_resample (G := F) (H := F)
    (integrable_comp_of_abs_le hFm hF4 (g := fun s => s * s) (by fun_prop) 1 fun s => by
      rw [one_mul, ← sq, abs_of_nonneg (sq_nonneg s)]; exact sq_le_one_add_pow_four s)
    (fun a => integrable_resample_of_abs_le hFm hF4 a (g := fun s t => s * t) (by fun_prop) 1
      fun s t => by rw [one_mul]; exact abs_mul_le_one_add_pow_four s t)
    (fun a => integrable_resample_of_abs_le hFm hF4 a (g := fun s t => t * s) (by fun_prop) 1
      fun s t => by rw [one_mul, mul_comm]; exact abs_mul_le_one_add_pow_four s t) hL
  simp only [← sq] at h
  exact h

/-- `3 (s² - t²)² = 4 (s³ - t³)(s - t) - (s - t)⁴`. -/
theorem three_mul_sq_sub_sq (s t : ℝ) :
    3 * (s ^ 2 - t ^ 2) ^ 2 = 4 * ((s ^ 3 - t ^ 3) * (s - t)) - (s - t) ^ 4 := by
  ring

/-- `E[H L H] = (8k E[F⁴] - R) / 6` for `H = F² - 1` on the `k`-th chaos. -/
theorem integral_mul_numberOp_sq_sub_one {F : (∀ i, Ω i) → ℝ} (hFm : Measurable F)
    (hF4 : MemLp F 4 (Measure.pi μ)) {k : ℕ}
    (hL : ∀ᵐ x ∂Measure.pi μ, ∑ a, (F x - condOn μ {a} F x) = k * F x) :
    ∫ x, (F x ^ 2 - 1) * numberOp μ (fun x => F x ^ 2 - 1) x ∂Measure.pi μ =
      (8 * k * ∫ x, F x ^ 4 ∂Measure.pi μ - remainderPi μ F) / 6 := by
  set P := Measure.pi μ
  have hb2 : ∀ s t : ℝ, |(s ^ 2 - 1) * (t ^ 2 - 1)| ≤ 3 * (1 + s ^ 4 + t ^ 4) := fun s t => by
    rw [abs_le]
    have h1 := sq_le_one_add_pow_four s
    have h2 := sq_le_one_add_pow_four t
    have h3 := sq_mul_sq_le_one_add_pow_four s t
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg t, pow_nonneg (sq_nonneg s) 2,
      pow_nonneg (sq_nonneg t) 2, mul_nonneg (sq_nonneg s) (sq_nonneg t)]
  have hA := sum_integral_sub_mul_sub_resample_eq_numberOp (μ := μ)
    (G := fun x => F x ^ 2 - 1) (H := fun x => F x ^ 2 - 1)
    (integrable_comp_of_abs_le hFm hF4 (g := fun s => (s ^ 2 - 1) * (s ^ 2 - 1)) (by fun_prop)
      6 fun s => by nlinarith [hb2 s s])
    (fun a => integrable_resample_of_abs_le hFm hF4 a
      (g := fun s t => (s ^ 2 - 1) * (t ^ 2 - 1)) (by fun_prop) 3 hb2)
    (fun a => integrable_resample_of_abs_le hFm hF4 a
      (g := fun s t => (t ^ 2 - 1) * (s ^ 2 - 1)) (by fun_prop) 3 fun s t => by
        rw [mul_comm]; exact hb2 s t)
  have hB := sum_integral_sub_mul_sub_resample (μ := μ) (G := fun x => F x ^ 3) (H := F)
    (integrable_comp_of_abs_le hFm hF4 (g := fun s => s ^ 3 * s) (by fun_prop) 2 fun s => by
      nlinarith [abs_pow_three_mul_le_one_add_pow_four s s])
    (fun a => integrable_resample_of_abs_le hFm hF4 a (g := fun s t => s ^ 3 * t)
      (by fun_prop) 1 fun s t => by rw [one_mul]; exact abs_pow_three_mul_le_one_add_pow_four s t)
    (fun a => integrable_resample_of_abs_le hFm hF4 a (g := fun s t => t ^ 3 * s)
      (by fun_prop) 1 fun s t => by
        rw [one_mul]; linarith [abs_pow_three_mul_le_one_add_pow_four t s]) hL
  have i3 : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      (F z.1 ^ 3 - F (({a} : Finset ι).piecewise z.2 z.1) ^ 3) *
        (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1))) (P.prod P) := fun a =>
    integrable_resample_of_abs_le hFm hF4 a (g := fun s t => (s ^ 3 - t ^ 3) * (s - t))
      (by fun_prop) 3 fun s t => by
        have e : (s ^ 3 - t ^ 3) * (s - t) = s ^ 4 + t ^ 4 - (s ^ 3 * t + t ^ 3 * s) := by ring
        rw [e]
        have h1 := abs_pow_three_mul_le_one_add_pow_four s t
        have h2 := abs_pow_three_mul_le_one_add_pow_four t s
        rw [abs_le] at h1 h2 ⊢
        constructor <;> nlinarith [pow_nonneg (sq_nonneg s) 2, pow_nonneg (sq_nonneg t) 2]
  have i4 : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 4) (P.prod P) := fun a =>
    integrable_resample_of_abs_le hFm hF4 a (g := fun s t => (s - t) ^ 4) (by fun_prop) 8
      fun s t => by
        rw [abs_of_nonneg (by positivity)]; exact sub_pow_four_le_one_add_pow_four s t
  have hC : ∀ a : ι, ∫ z, ((F z.1 ^ 2 - 1) - (F (({a} : Finset ι).piecewise z.2 z.1) ^ 2 - 1)) *
      ((F z.1 ^ 2 - 1) - (F (({a} : Finset ι).piecewise z.2 z.1) ^ 2 - 1)) ∂P.prod P =
      (4 * ∫ z, (F z.1 ^ 3 - F (({a} : Finset ι).piecewise z.2 z.1) ^ 3) *
        (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ∂P.prod P -
        ∫ z, (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 4 ∂P.prod P) / 3 := by
    intro a
    rw [← integral_const_mul, ← integral_sub ((i3 a).const_mul 4) (i4 a), ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← three_mul_sq_sub_sq]
    ring
  beta_reduce at hA hB
  rw [Finset.sum_congr rfl fun a _ => hC a] at hA
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hB] at hA
  have e4 : ∫ x, F x ^ 3 * F x ∂P = ∫ x, F x ^ 4 ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; ring)
  rw [e4] at hA
  simp only [remainderPi]
  linarith

/-- **The variance of the carré du champ** (as in Döbler–Peccati) for a general product space:
if `F` lies in the `k`-th chaos, `E[F²] = 1`, and `F² - 1` has no Hoeffding components of
order `> 2k`, then `E[(1 - Γ/k)²] ≤ (E[F⁴] - 3)/3 + R/(12k)`. -/
theorem integral_one_sub_gammaPi_sq_le {F : (∀ i, Ω i) → ℝ} (hFm : Measurable F)
    (hF4 : MemLp F 4 (Measure.pi μ)) {k : ℕ} (hk : 1 ≤ k)
    (hL : ∀ᵐ x ∂Measure.pi μ, ∑ a, (F x - condOn μ {a} F x) = k * F x)
    (hq : ∀ S : Finset ι, 2 * k < #S →
      hoeffding μ S (fun x => F x ^ 2 - 1) =ᵐ[Measure.pi μ] 0)
    (h2 : ∫ x, F x ^ 2 ∂Measure.pi μ = 1) :
    ∫ x, (1 - gammaPi μ F x / k) ^ 2 ∂Measure.pi μ ≤
      (∫ x, F x ^ 4 ∂Measure.pi μ - 3) / 3 + remainderPi μ F / (12 * k) := by
  set P := Measure.pi μ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have iF2 : Integrable (fun x => F x ^ 2) P :=
    integrable_comp_of_abs_le hFm hF4 (g := fun s => s ^ 2) (by fun_prop) 1 fun s => by
      rw [abs_of_nonneg (sq_nonneg s), one_mul]; exact sq_le_one_add_pow_four s
  have iF4 : Integrable (fun x => F x ^ 4) P :=
    integrable_comp_of_abs_le hFm hF4 (g := fun s => s ^ 4) (by fun_prop) 1 fun s => by
      rw [abs_of_nonneg (by positivity), one_mul]; linarith
  have hH : MemLp (fun x => F x ^ 2 - 1) 2 P := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    exact integrable_comp_of_abs_le hFm hF4 (g := fun s => (s ^ 2 - 1) ^ 2) (by fun_prop) 3
      fun s => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_le_one_add_pow_four s, sq_nonneg s]
  have hq' : ∀ S : Finset ι, 2 * k < #S →
      ∫ x, hoeffding μ S (fun x => F x ^ 2 - 1) x ^ 2 ∂P = 0 := fun S hS => by
    rw [integral_congr_ae ((hq S hS).mono fun x hx => by rw [hx])]
    simp
  have hspec := integral_numberOp_sub_sq_le hH (q := 2 * k) hq'
  have hLH := integral_mul_numberOp_sq_sub_one hFm hF4 hL
  have hH2 : ∫ x, (F x ^ 2 - 1) ^ 2 ∂P = ∫ x, F x ^ 4 ∂P - 1 := by
    have e : (fun x => (F x ^ 2 - 1) ^ 2) = fun x => (F x ^ 4 - 2 * F x ^ 2) + 1 := by
      funext x; ring
    have iA : Integrable (fun x => F x ^ 4 - 2 * F x ^ 2) P := iF4.sub (iF2.const_mul 2)
    rw [e, integral_add iA (integrable_const _),
      integral_sub iF4 (iF2.const_mul 2), integral_const_mul, h2, integral_const,
      probReal_univ, one_smul]
    ring
  have hΓ := gammaPi_sub_ae hFm hF4 hL
  have e : ∫ x, (1 - gammaPi μ F x / k) ^ 2 ∂P = 1 / (4 * (k : ℝ) ^ 2) *
      ∫ x, (numberOp μ (fun x => F x ^ 2 - 1) x - ((2 * k : ℕ) : ℝ) * (F x ^ 2 - 1)) ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hΓ.mono fun x hx => ?_)
    dsimp only
    have : gammaPi μ F x = k + -(1 / 2) *
        (numberOp μ (fun x => F x ^ 2 - 1) x - 2 * k * (F x ^ 2 - 1)) := by linarith
    rw [this]
    push_cast
    field_simp
    ring
  rw [e]
  rw [hH2, hLH] at hspec
  push_cast at hspec
  have h4 : 0 < 4 * (k : ℝ) ^ 2 := by positivity
  calc 1 / (4 * (k : ℝ) ^ 2) * ∫ x, (numberOp μ (fun x => F x ^ 2 - 1) x -
        ((2 * k : ℕ) : ℝ) * (F x ^ 2 - 1)) ^ 2 ∂P
      ≤ 1 / (4 * (k : ℝ) ^ 2) * (2 * k * (2 * k * (∫ x, F x ^ 4 ∂P - 1) -
        (8 * k * ∫ x, F x ^ 4 ∂P - remainderPi μ F) / 6)) := by
        push_cast
        exact mul_le_mul_of_nonneg_left hspec (by positivity)
    _ = _ := by
        field_simp
        ring

/-- **The cubic remainder**: `(1/2k) ∑_a E E'|F - F^a|³ ≤ √(R/(2k))` if `E[F²] = 1`. -/
theorem cubic_le_sqrt_remainderPi {F : (∀ i, Ω i) → ℝ} (hFm : Measurable F)
    (hF4 : MemLp F 4 (Measure.pi μ)) {k : ℕ} (hk : 1 ≤ k)
    (hL : ∀ᵐ x ∂Measure.pi μ, ∑ a, (F x - condOn μ {a} F x) = k * F x)
    (h2 : ∫ x, F x ^ 2 ∂Measure.pi μ = 1) :
    1 / (2 * k) * ∑ a, ∫ z, |F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)| ^ 3
        ∂(Measure.pi μ).prod (Measure.pi μ) ≤ √(remainderPi μ F / (2 * k)) := by
  set P := Measure.pi μ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq := sum_integral_resample_sq hFm hF4 hL
  rw [h2, mul_one] at hsq
  have i2 : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 2) (P.prod P) := fun a =>
    integrable_resample_of_abs_le (g := fun s t => (s - t) ^ 2) hFm hF4 a
      (by fun_prop) 2 fun s t => by
        rw [abs_of_nonneg (sq_nonneg _)]; exact sub_sq_le_one_add_pow_four s t
  have i4 : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 4) (P.prod P) := fun a =>
    integrable_resample_of_abs_le hFm hF4 a (g := fun s t => (s - t) ^ 4) (by fun_prop) 8
      fun s t => by
        rw [abs_of_nonneg (by positivity)]; exact sub_pow_four_le_one_add_pow_four s t
  have ic : ∀ a : ι, Integrable (fun z : (∀ i, Ω i) × (∀ i, Ω i) =>
      |F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)| ^ 3) (P.prod P) := fun a =>
    integrable_resample_of_abs_le hFm hF4 a (g := fun s t => |s - t| ^ 3) (by fun_prop) 9
      fun s t => by
        rw [abs_of_nonneg (by positivity)]
        have h5 : 0 ≤ s ^ 4 + t ^ 4 := by positivity
        nlinarith [abs_pow_three_le_one_add_pow_four (s - t), sub_pow_four_le_one_add_pow_four s t]
  have key : ∀ t : ℝ, 0 < t → 1 / (2 * k) * ∑ a, ∫ z,
      |F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)| ^ 3 ∂P.prod P ≤
      t * (1 / 2) + remainderPi μ F / (4 * k) / t := by
    intro t ht
    have hpt : ∀ a : ι, ∫ z, |F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)| ^ 3 ∂P.prod P ≤
        t / 2 * ∫ z, (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 2 ∂P.prod P +
        1 / (2 * t) * ∫ z, (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 4 ∂P.prod P := by
      intro a
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((i2 a).const_mul _) ((i4 a).const_mul _)]
      refine integral_mono (ic a) (((i2 a).const_mul _).add ((i4 a).const_mul _)) fun z => ?_
      dsimp only
      set d := F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)
      have e2 : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
      have e4 : d ^ 4 = |d| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      rw [e2, e4]
      have h0 := sq_nonneg (t * |d| - |d| ^ 2)
      have : 2 * t * |d| ^ 3 ≤ t ^ 2 * |d| ^ 2 + |d| ^ 4 := by nlinarith
      have h2t : 0 < 2 * t := by positivity
      rw [show t / 2 * |d| ^ 2 + 1 / (2 * t) * |d| ^ 4 =
        (t ^ 2 * |d| ^ 2 + |d| ^ 4) / (2 * t) by field_simp]
      rw [le_div_iff₀ h2t]
      linarith
    have hs := Finset.sum_le_sum fun a (_ : a ∈ univ) => hpt a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsq] at hs
    have hR : ∑ a, ∫ z, (F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)) ^ 4 ∂P.prod P =
      remainderPi μ F := rfl
    rw [hR] at hs
    calc 1 / (2 * k) * ∑ a, ∫ z, |F z.1 - F (({a} : Finset ι).piecewise z.2 z.1)| ^ 3 ∂P.prod P
        ≤ 1 / (2 * k) * (t / 2 * (2 * k) + 1 / (2 * t) * remainderPi μ F) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by field_simp; ring
  have := Real.le_sqrt_of_forall_le_mul_add_div (by norm_num) key
  convert this using 2
  field_simp

/-- **The fourth-moment bound on a general product space**: if `F` lies in the `k`-th chaos of
an arbitrary finite product of probability spaces, `E[F²] = 1`, `F ∈ L⁴`, and `F² - 1` has no
Hoeffding components of order `> 2k`, then for every `1`-Lipschitz `h`,
`|E h(F) - E h(N)| ≤ √(2/π) √((E F⁴ - 3)/3 + R/(12k)) + √(R/(2k))`. -/
theorem abs_integral_sub_gaussianReal_le_fourthMoment_pi {F : (∀ i, Ω i) → ℝ}
    (hFm : Measurable F) (hF4 : MemLp F 4 (Measure.pi μ)) {k : ℕ} (hk : 1 ≤ k)
    (hL : ∀ᵐ x ∂Measure.pi μ, ∑ a, (F x - condOn μ {a} F x) = k * F x)
    (hq : ∀ S : Finset ι, 2 * k < #S →
      hoeffding μ S (fun x => F x ^ 2 - 1) =ᵐ[Measure.pi μ] 0)
    (h2 : ∫ x, F x ^ 2 ∂Measure.pi μ = 1) {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |∫ x, h (F x) ∂Measure.pi μ - ∫ z, h z ∂gaussianReal 0 1| ≤
      √(2 / Real.pi) * √((∫ x, F x ^ 4 ∂Measure.pi μ - 3) / 3 +
        remainderPi μ F / (12 * k)) + √(remainderPi μ F / (2 * k)) := by
  have h1 := abs_integral_sub_gaussianReal_le_pi hFm hF4 hk hL hh
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hH : MemLp (fun x => F x ^ 2 - 1) 2 (Measure.pi μ) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    exact integrable_comp_of_abs_le hFm hF4 (g := fun s => (s ^ 2 - 1) ^ 2) (by fun_prop) 3
      fun s => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_le_one_add_pow_four s, sq_nonneg s]
  have hLH : MemLp (numberOp μ (fun x => F x ^ 2 - 1)) 2 (Measure.pi μ) := by
    unfold numberOp grad
    exact memLp_finsetSum' _ fun a _ => hH.sub (memLp_condOn one_le_two hH {a})
  have hΓ2 : MemLp (fun x => 1 - gammaPi μ F x / k) 2 (Measure.pi μ) := by
    refine ((hLH.sub (hH.const_mul (2 * k))).const_mul (1 / (2 * k))).ae_eq ?_
    filter_upwards [gammaPi_sub_ae hFm hF4 hL] with x hx
    have : gammaPi μ F x = k + -(1 / 2) *
        (numberOp μ (fun x => F x ^ 2 - 1) x - 2 * k * (F x ^ 2 - 1)) := by linarith
    simp only [Pi.sub_apply]
    rw [this]
    field_simp
    ring
  have h3 := integral_abs_le_sqrt_integral_sq hΓ2
  have h4 := Real.sqrt_le_sqrt (integral_one_sub_gammaPi_sq_le hFm hF4 hk hL hq h2)
  have h5 := cubic_le_sqrt_remainderPi hFm hF4 hk hL h2
  have h6 := mul_le_mul_of_nonneg_left (h3.trans h4) (Real.sqrt_nonneg (2 / Real.pi))
  linarith

end FourthMoment

end ProbabilityTheory.ProductMalliavin

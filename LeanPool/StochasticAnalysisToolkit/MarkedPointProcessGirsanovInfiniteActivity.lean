/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessCompensatedIntegral
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessWatanabePoisson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Probability.PointProcess.OccurrenceTime.Count

/-!
# Girsanov densities for a random measure in infinite activity

The Girsanov density `exp(∫ log φ dξ + ∫ (1 - φ) dλ)` of a random predictable factor `φ`, for a
random measure `ξ` with compensator `λ = ds ν(dz)` and `ν` σ-finite, where the points cannot be
enumerated in time: its mean on boxes `[0, T] × B` with `ν(B) < ∞`, and its `L¹` limit over the
boxes when `∫ |φ - 1| dλ` is bounded.

## Setting

* `ξ` is a random measure on `ℝ≥0 × E` with an intensity (`HasRandomMeasureIntensity P ℱ ξ ν ψ₀`
  of `MarkedPointProcessIntensityBridge`, any filtration) equal to `1` up to the horizon,
  `ψ₀ = 1` on `[0, T] × E`: its compensator there is `λ = ds ν(dz)`, `ν` σ-finite, infinite
  activity allowed. A Poisson random measure in its natural filtration is an instance
  (`IsPoissonRandomMeasure.hasRandomMeasureIntensity`,
  `IsPoissonRandomMeasure.isAdaptedRandomMeasure`, Tau Ceti's integer-valuedness and
  `IsPoissonRandomMeasure.ae_measure_singleton_prod_le_one`).
* `ξ` is an adapted random measure (`IsAdaptedRandomMeasure` of
  `MarkedPointProcessCompensatedIntegral`), almost surely integer-valued, with at most one point
  on each time slice `{t} × E`.
* The factor `φ` is predictable for `𝒫 ⊗ 𝓔`, with values in `[0, ∞]`, and unbounded; it may
  vanish and take the value `∞`.

## Main definitions

* `atomProduct ρ f`: the product of `f` over the atoms of `ρ`, written
  `exp(∫ log⁺ f dρ) e^{-∫ log⁻ f dρ}` so that it is defined for every measure.
* `girsanovBoxDensity ξ ν φ T B ω`: the density on the box `[0, T] × B`,
  `∏_{atoms in [0, T] × B} φ · exp ∫_{[0, T] × B} (1 - φ) dλ`, for `ν(B) < ∞` (finitely many
  atoms almost surely); it is `0` where `∫ φ dλ = ∞`.
* `girsanovHorizonDensity ξ ν φ T ω`: the density of the horizon `[0, T] × E`,
  `∏_{atoms in [0, T] × E} φ · exp(∫ (1 - φ)⁺ dλ - ∫ (φ - 1)⁺ dλ)`, the formula
  `exp(∫ log φ dξ + ∫ (1 - φ) dλ)`.

## Main results

* `HasRandomMeasureIntensity.lintegral_girsanovBoxDensity_le`: `E L ≤ 1` on every box, for every
  predictable `φ ≥ 0` (the supermartingale inequality).
* `HasRandomMeasureIntensity.lintegral_girsanovBoxDensity_eq_one`: `E L = 1` on a box when
  `∫_{[0, T] × B} |φ - 1| dλ ≤ C` almost surely.
* `HasRandomMeasureIntensity.tendsto_girsanovBoxDensity`: if `∫_{[0, T] × E} |φ - 1| dλ ≤ K`
  almost surely, the box densities converge in `L¹(P)` along every `Bₙ ↑ E` with `ν(Bₙ) < ∞` to
  `girsanovHorizonDensity`, which has mean one (the analogue of Jacod 1979, Proposition 8.28);
  `IsPoissonRandomMeasure.tendsto_girsanovBoxDensity`, the same for a Poisson random measure.
* Tools: `atomProduct_add_measure`, `atomProduct_of_ae_eq_const`, `atomProduct_mono`,
  `exists_ae_eq_const_of_isIntegerValued` (an integer-valued measure of mass one is a point mass for
  every measurable function), `tendsto_atomProduct_min`, `girsanovBoxDensity_eq_mul`,
  `HasRandomMeasureIntensity.ae_measure_box_ne_top` (finitely many points in a box),
  `IsAdaptedRandomMeasure.aemeasurable_setLIntegral_comp`, `tendsto_setLIntegral_Iic_prod` and
  `exp_coe_mul_expNeg`.

## Proof

A pathwise product formula, by induction on the number of points as in
`MarkedPointProcessWatanabePoisson` (whose `exists_first_atom_Ioc` cuts at the first point): for a
finite integer-valued measure `ρ` with at most one point at each time, a bounded factor `φ`,
`Z_t = ∏_{atoms in [0, t]} φ · exp ∫_{[0, t] × E} (1 - φ) dλ` and a weight
`A = a + ∫ α dρ + ∫ β dλ`, `Z_t A_t + ∫ Z₋A₋ dρ + ∫ Z₋A₋ φ dλ` equals
`Z_u A_u + ∫ Z₋A₋ φ dρ + ∫ Z₋ φ α dρ + ∫ Z₋ β dλ + ∫ Z₋A₋ dλ` over `(u, t]` (private
`productFormula`; between two points it is the product rule for absolutely continuous functions).
With `A = 1`, predictable versions of `Z₋` (`exists_predictable_ae_eq_leftIntegral`) and the
compensator identity give `E Z_T = 1` for a factor truncated at `k` and stopped after the `k`-th
point of the box, whose left limits are bounded. Fatou's lemma gives `E L ≤ 1`; under the `L¹`
bound, `e^{λ(box)} ∏ max(φ, 1)` is integrable (by the inequality applied to `max(φ, 1)`) and
dominated convergence gives `E L = 1`. Over the boxes, the four factors `exp ∫ log⁺ φ dξ`,
`e^{-∫ log⁻ φ dξ}`, `exp ∫ (1 - φ)⁺ dλ`, `e^{-∫ (φ - 1)⁺ dλ}` converge monotonically, and dominated
convergence again gives the `L¹` limit.

## Conventions

* Time is `ℝ≥0` with `TauCeti.nnvolume`, as in `MarkedPointProcessIntensityBridge`. The horizon
  is `[0, T]`, `T < ∞`; the boxes are `[0, T] × B`, and the truncation of the factor is `φ` on
  `[0, T] × Bₙ` and `1` elsewhere.
* For a random `φ`, `φ - 1 ∈ L¹(P ⊗ λ)` is not enough for the `L¹` limit; the statement here asks
  `∫ |φ - 1| dλ ≤ K` almost surely. Positivity is not needed for the density and its mean.
* `MarkedPointProcessGirsanovHellingerLimit` treats the Hellinger bound `∫ (√φ - 1)² dλ ≤ K`.
  It extends Leskelä's compensated Poisson ratio to a random predictable factor, using the
  setting of Jacod 1979, Theorem 8.25 and Corollary 8.30.
  `MarkedPointProcessGirsanovInfiniteIntensity` proves the change of intensity for the limit
  density.

## References

* J. Jacod, *Calcul stochastique et problèmes de martingales*, LNM 714, Springer (1979),
  doi:10.1007/BFb0064907, Chapter III, (3.18), §3c; Chapter VIII, 8.25, 8.28, 8.30.
* L. Leskelä, *Information divergences and likelihood ratios of Poisson processes and point
  patterns*, IEEE Trans. Inf. Theory 70 (2024), doi:10.1109/TIT.2024.3472448, Theorem 4
  (arXiv:2404.00294, Theorem 4.4), for the deterministic Poisson likelihood ratio.
-/

@[expose] public section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

/-! ### The product rule on the real line -/

section Calculus

/-- **The product rule** for `D(x) X(x)`, `D(x) = exp ∫ᵤˣ (a - b)` and `X(x) = X₀ + ∫ᵤˣ h`, with
`a`, `b`, `h` bounded and measurable, in a form without subtraction:
`D(s) X(s) + ∫ᵤˢ D b X = X₀ + ∫ᵤˢ D h + ∫ᵤˢ D a X`; the three integrands are integrable. -/
private theorem exp_integral_mul_add_eq {a b h : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hh : Measurable h) {M : ℝ} (haM : ∀ x, |a x| ≤ M) (hbM : ∀ x, |b x| ≤ M)
    (hhM : ∀ x, |h x| ≤ M) (X₀ : ℝ) {u s : ℝ} (hus : u ≤ s) :
    IntervalIntegrable (fun x => Real.exp (∫ y in u..x, (a y - b y)) * b x *
      (X₀ + ∫ y in u..x, h y)) volume u s ∧
    IntervalIntegrable (fun x => Real.exp (∫ y in u..x, (a y - b y)) * h x) volume u s ∧
    IntervalIntegrable (fun x => Real.exp (∫ y in u..x, (a y - b y)) * a x *
      (X₀ + ∫ y in u..x, h y)) volume u s ∧
    Real.exp (∫ y in u..s, (a y - b y)) * (X₀ + ∫ y in u..s, h y) +
        ∫ x in u..s, Real.exp (∫ y in u..x, (a y - b y)) * b x * (X₀ + ∫ y in u..x, h y) =
      X₀ + (∫ x in u..s, Real.exp (∫ y in u..x, (a y - b y)) * h x) +
        ∫ x in u..s, Real.exp (∫ y in u..x, (a y - b y)) * a x * (X₀ + ∫ y in u..x, h y) := by
  set g : ℝ → ℝ := fun x => a x - b x with hgdef
  have hg : Measurable g := ha.sub hb
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (haM 0)
  have hgM : ∀ x, |g x| ≤ 2 * M := fun x => (abs_sub _ _).trans (by linarith [haM x, hbM x])
  have hloc : ∀ {f : ℝ → ℝ} {C : ℝ}, Measurable f → (∀ x, |f x| ≤ C) →
      LocallyIntegrable f volume :=
    fun {f} {C} hf hfM => (locallyIntegrable_iff (μ := volume)).2 fun k hk =>
      Measure.integrableOn_of_bounded (M := C) hk.measure_lt_top.ne hf.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hfM x)
  have hii : ∀ {f : ℝ → ℝ} {C : ℝ}, Measurable f → (∀ x, |f x| ≤ C) → ∀ a b,
      IntervalIntegrable f volume a b := fun {f} {C} hf hfM a b =>
    ((hloc hf hfM).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hlip : ∀ {f : ℝ → ℝ} {C : ℝ}, 0 ≤ C → Measurable f → (∀ x, |f x| ≤ C) → ∀ c : ℝ,
      LipschitzWith C.toNNReal fun x => c + ∫ y in u..x, f y := by
    intro f C hC hf hfM c
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have e : (c + ∫ z in u..x, f z) - (c + ∫ z in u..y, f z) = ∫ z in y..x, f z := by
      rw [add_sub_add_left_eq_sub]
      exact intervalIntegral.integral_interval_sub_left (hii hf hfM u x) (hii hf hfM u y)
    rw [Real.coe_toNNReal _ hC, Real.dist_eq, Real.dist_eq, e, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun z _ => by
      rw [Real.norm_eq_abs]; exact hfM z
  set F : ℝ → ℝ := fun x => ∫ y in u..x, g y with hF
  set X : ℝ → ℝ := fun x => X₀ + ∫ y in u..x, h y with hX
  have hFlip : LipschitzWith (2 * M).toNNReal F := by
    have := hlip (by linarith) hg hgM 0
    simpa only [zero_add] using this
  have hFb : ∀ x ∈ uIcc u s, F x ∈ Icc (-(2 * M * (s - u))) (2 * M * (s - u)) := by
    intro x hx
    rw [uIcc_of_le hus] at hx
    have hb : |F x| ≤ 2 * M * |x - u| := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := x)
        (C := 2 * M) (f := g) fun z _ => by rw [Real.norm_eq_abs]; exact hgM z
      rw [Real.norm_eq_abs] at this
      exact this
    have hxu : |x - u| ≤ s - u := by
      rw [abs_of_nonneg (sub_nonneg.2 hx.1)]; linarith [hx.2]
    exact abs_le.1 (hb.trans (mul_le_mul_of_nonneg_left hxu (by linarith)))
  obtain ⟨L, hL⟩ := Real.contDiff_exp.contDiffOn.exists_lipschitzOnWith (n := 1) (by decide)
    (convex_Icc (-(2 * M * (s - u))) (2 * M * (s - u))) isCompact_Icc
  have hDac : AbsolutelyContinuousOnInterval (Real.exp ∘ F) u s :=
    hL.comp_absolutelyContinuousOnInterval hFb
      hFlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hXlip := hlip hM0 hh hhM X₀
  have hXac : AbsolutelyContinuousOnInterval X u s :=
    hXlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hDc : Continuous fun x => Real.exp (F x) := Real.continuous_exp.comp hFlip.continuous
  have hXc : Continuous X := hXlip.continuous
  have hI : ∀ {f : ℝ → ℝ}, Measurable f → (∀ x, |f x| ≤ 2 * M) →
      IntervalIntegrable (fun x => Real.exp (F x) * f x * X x) volume u s := by
    intro f hf hfM
    have := ((hii hf hfM u s).continuousOn_mul hDc.continuousOn).mul_continuousOn
      hXc.continuousOn
    exact this
  have hIa := hI ha fun x => (haM x).trans (by linarith)
  have hIb := hI hb fun x => (hbM x).trans (by linarith)
  have hIh : IntervalIntegrable (fun x => Real.exp (F x) * h x) volume u s :=
    (hii hh hhM u s).continuousOn_mul hDc.continuousOn
  refine ⟨hIb, hIh, hIa, ?_⟩
  have key := hDac.integral_deriv_mul_eq_sub hXac
  have hFu : F u = 0 := intervalIntegral.integral_same
  have hXu : X u = X₀ := by simp [hX]
  simp only [Function.comp_apply, hFu, Real.exp_zero, hXu, one_mul] at key
  have hderiv : ∫ x in u..s, (deriv (Real.exp ∘ F) x * X x + Real.exp (F x) * deriv X x) =
      ∫ x in u..s, (Real.exp (F x) * a x * X x - Real.exp (F x) * b x * X x +
        Real.exp (F x) * h x) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (hloc hg hgM),
      LocallyIntegrable.ae_hasDerivAt_integral (hloc hh hhM)] with x hgx hhx _
    have hd1 : deriv (Real.exp ∘ F) x = Real.exp (F x) * g x := ((hgx u).exp).deriv
    have hd2 : deriv X x = h x := ((hhx u).const_add X₀).deriv
    rw [hd1, hd2]
    simp only [hgdef]
    ring
  rw [hderiv, intervalIntegral.integral_add (hIa.sub hIb) hIh,
    intervalIntegral.integral_sub hIa hIb] at key
  change Real.exp (F s) * X s + _ = X₀ + _ + _
  linarith

end Calculus

/-! ### Products over the atoms of a measure -/

section AtomProduct

variable {X : Type*} [MeasurableSpace X]

/-- **The product of `f` over the atoms of `ρ`**: `∏ f(x)` for `ρ = ∑ δ_x` a finite sum of point
masses, written `exp(∫ log⁺ f dρ) e^{-∫ log⁻ f dρ}` so that it is defined for every measure and
every `f` with values in `[0, ∞]`. A factor `0` gives `0`, and a factor `∞` gives `∞` unless a
factor `0` is present (`0 · ∞ = 0`). -/
noncomputable def atomProduct (ρ : Measure X) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  EReal.exp ((∫⁻ x, (ENNReal.log (max (f x) 1)).toENNReal ∂ρ : ℝ≥0∞) : EReal) *
    ENNReal.expNeg (∫⁻ x, (-ENNReal.log (min (f x) 1)).toENNReal ∂ρ)

theorem measurable_toENNReal_log_max :
    Measurable fun y : ℝ≥0∞ => (ENNReal.log (max y 1)).toENNReal :=
  (ENNReal.measurable_log.comp (measurable_id.max measurable_const)).ereal_toENNReal

theorem measurable_toENNReal_neg_log_min :
    Measurable fun y : ℝ≥0∞ => (-ENNReal.log (min y 1)).toENNReal :=
  (ENNReal.measurable_log.comp (measurable_id.min measurable_const)).neg.ereal_toENNReal

/-- A single factor: `exp(log⁺ y) e^{-log⁻ y} = y`. -/
theorem exp_toENNReal_log_max_mul_expNeg (y : ℝ≥0∞) :
    EReal.exp (((ENNReal.log (max y 1)).toENNReal : ℝ≥0∞) : EReal) *
      ENNReal.expNeg (-ENNReal.log (min y 1)).toENNReal = y := by
  have h1 : 0 ≤ ENNReal.log (max y 1) := ENNReal.zero_le_log_iff.2 (le_max_right y 1)
  rw [EReal.coe_toENNReal h1, ENNReal.exp_log,
    ENNReal.coe_expNeg_toENNReal_neg_log (min_le_right y 1)]
  rcases le_total y 1 with hy | hy
  · rw [max_eq_right hy, min_eq_left hy, one_mul]
  · rw [max_eq_left hy, min_eq_right hy, mul_one]

@[simp] theorem atomProduct_zero (f : X → ℝ≥0∞) : atomProduct 0 f = 1 := by
  simp [atomProduct]

theorem atomProduct_add_measure (ρ₁ ρ₂ : Measure X) (f : X → ℝ≥0∞) :
    atomProduct (ρ₁ + ρ₂) f = atomProduct ρ₁ f * atomProduct ρ₂ f := by
  simp only [atomProduct, lintegral_add_measure, EReal.coe_ennreal_add, EReal.exp_add,
    ENNReal.expNeg_add, ENNReal.coe_mul]
  ring

theorem atomProduct_congr {ρ : Measure X} {f g : X → ℝ≥0∞} (h : f =ᵐ[ρ] g) :
    atomProduct ρ f = atomProduct ρ g := by
  have h1 : (fun x => (ENNReal.log (max (f x) 1)).toENNReal) =ᵐ[ρ]
      fun x => (ENNReal.log (max (g x) 1)).toENNReal := h.mono fun x hx => by simp only [hx]
  have h2 : (fun x => (-ENNReal.log (min (f x) 1)).toENNReal) =ᵐ[ρ]
      fun x => (-ENNReal.log (min (g x) 1)).toENNReal := h.mono fun x hx => by simp only [hx]
  simp only [atomProduct, lintegral_congr_ae h1, lintegral_congr_ae h2]

/-- On a measure of mass one on which `f` is a.e. constant (a point mass), the product is the
value. -/
theorem atomProduct_of_ae_eq_const {κ : Measure X} (h1 : κ univ = 1) {f : X → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : f =ᵐ[κ] fun _ => c) : atomProduct κ f = c := by
  rw [atomProduct_congr hc]
  simp only [atomProduct, lintegral_const, h1, mul_one]
  exact exp_toENNReal_log_max_mul_expNeg c

theorem atomProduct_eq_one {ρ : Measure X} {f : X → ℝ≥0∞} (h : ∀ᵐ x ∂ρ, f x = 1) :
    atomProduct ρ f = 1 := by
  rw [atomProduct_congr (g := fun _ => 1) h]
  simp [atomProduct]

theorem atomProduct_mono (ρ : Measure X) {f g : X → ℝ≥0∞} (h : f ≤ g) :
    atomProduct ρ f ≤ atomProduct ρ g := by
  refine mul_le_mul' (EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2
    (lintegral_mono fun x => EReal.toENNReal_le_toENNReal
      (ENNReal.log_monotone (max_le_max_right 1 (h x)))))) ?_
  refine ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg (lintegral_mono fun x => ?_))
  exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2
    (ENNReal.log_monotone (min_le_min_right 1 (h x))))

/-- **An integer-valued measure of mass one** makes every measurable function into `[0, ∞]`
almost everywhere constant: its sets have measure `0` or `1`. -/
theorem exists_ae_eq_const_of_isIntegerValued {κ : Measure X} (hκ : κ.IsIntegerValued)
    (h1 : κ univ = 1) {f : X → ℝ≥0∞} (hf : Measurable f) : ∃ c, f =ᵐ[κ] fun _ => c := by
  have : IsProbabilityMeasure κ := ⟨h1⟩
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  obtain ⟨m, hm⟩ := hκ.exists_eq_natCast (hf hU) (measure_lt_top κ _)
  have hm1 : m ≤ 1 := by exact_mod_cast hm ▸ prob_le_one
  interval_cases m
  · right
    exact measure_eq_zero_iff_ae_notMem.1 (by simpa using hm)
  · left
    have := (prob_compl_eq_zero_iff (hf hU)).2 (by simpa using hm)
    rw [ae_iff]
    exact this

/-- The truncations `min f (j + 1)` of the factor increase the product to the product of `f`. -/
theorem tendsto_atomProduct_min {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    Tendsto (fun j : ℕ => atomProduct ρ fun x => min (f x) ((j : ℝ≥0∞) + 1)) atTop
      (𝓝 (atomProduct ρ f)) := by
  have hneg : ∀ j : ℕ, (fun x => (-ENNReal.log (min (min (f x) ((j : ℝ≥0∞) + 1)) 1)).toENNReal) =
      fun x => (-ENNReal.log (min (f x) 1)).toENNReal := fun j => by
    funext x
    rw [min_assoc, min_eq_right (le_add_self : (1 : ℝ≥0∞) ≤ j + 1)]
  simp only [atomProduct, hneg]
  refine ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.coe_ne_top)
  refine (ENNReal.continuous_exp.tendsto _).comp ((continuous_coe_ennreal_ereal.tendsto _).comp ?_)
  have hlp : Continuous fun y : ℝ≥0∞ => (ENNReal.log (max y 1)).toENNReal :=
    EReal.continuous_toENNReal.comp (ENNReal.continuous_log.comp (continuous_id.max
      continuous_const))
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun j => (measurable_toENNReal_log_max.comp (hf.min measurable_const)).aemeasurable)
    (ae_of_all _ fun x i j hij => EReal.toENNReal_le_toENNReal (ENNReal.log_monotone
      (max_le_max_right 1 (min_le_min_left _ (by gcongr))))) (ae_of_all _ fun x => ?_)
  refine (hlp.tendsto _).comp ?_
  have h1 : Tendsto (fun j : ℕ => (j : ℝ≥0∞) + 1) atTop (𝓝 ∞) := by
    have := ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using this
  have := (tendsto_const_nhds (x := f x)).min h1
  rwa [min_top_right] at this

/-- The truncations `min f (j + 1)` of the factor increase its integral. -/
theorem tendsto_expNeg_lintegral_min {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    Tendsto (fun j : ℕ => (ENNReal.expNeg (∫⁻ x, min (f x) ((j : ℝ≥0∞) + 1) ∂μ) : ℝ≥0∞))
      atTop (𝓝 (ENNReal.expNeg (∫⁻ x, f x ∂μ))) := by
  refine (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).tendsto _ |>.comp ?_
  refine lintegral_tendsto_of_tendsto_of_monotone (fun j => (hf.min measurable_const).aemeasurable)
    (ae_of_all _ fun x i j hij => min_le_min_left _ (by gcongr)) (ae_of_all _ fun x => ?_)
  have h1 : Tendsto (fun j : ℕ => (j : ℝ≥0∞) + 1) atTop (𝓝 ∞) := by
    have := ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using this
  have := (tendsto_const_nhds (x := f x)).min h1
  rwa [min_top_right] at this

end AtomProduct

/-! ### The pathwise product formula -/

section Pathwise

variable {E : Type*} [MeasurableSpace E] {ν' : Measure E} {φ α β : ℝ≥0 × E → ℝ≥0∞}

/-- Integrals over `S × E` of `G(s) g(s, z)` against `ds ν'(dz)`. -/
private theorem setLIntegral_prod_univ_mul [SFinite ν'] (S : Set ℝ≥0) {G : ℝ≥0 → ℝ≥0∞}
    (hG : Measurable G) {g : ℝ≥0 × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in S ×ˢ univ, G x.1 * g x ∂(nnvolume.prod ν') =
      ∫⁻ r in S, G r * ∫⁻ z, g (r, z) ∂ν' ∂nnvolume := by
  have e : (nnvolume.prod ν').restrict (S ×ˢ univ) = (nnvolume.restrict S).prod ν' := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e, lintegral_prod (fun x : ℝ≥0 × E => G x.1 * g x)
    ((hG.comp measurable_fst).mul hg).aemeasurable]
  refine lintegral_congr fun r => ?_
  exact lintegral_const_mul (G r) (hg.comp measurable_prodMk_left)

/-- The drift factor `exp ∫_{S × E} (1 - φ) dλ`, `λ = ds ν'(dz)`, written
`e^{λ(S × E)} e^{-∫_{S × E} φ dλ}`. -/
private noncomputable def driftOn (ν' : Measure E) (φ : ℝ≥0 × E → ℝ≥0∞) (S : Set ℝ≥0) : ℝ≥0∞ :=
  EReal.exp (((nnvolume.prod ν') (S ×ˢ univ) : ℝ≥0∞) : EReal) *
    ENNReal.expNeg (∫⁻ x in S ×ˢ univ, φ x ∂(nnvolume.prod ν'))

private theorem driftOn_union {S S' : Set ℝ≥0} (hS' : MeasurableSet S')
    (hd : Disjoint S S') : driftOn ν' φ (S ∪ S') = driftOn ν' φ S * driftOn ν' φ S' := by
  have hd' : Disjoint (S ×ˢ (univ : Set E)) (S' ×ˢ univ) := disjoint_prod.2 (Or.inl hd)
  simp only [driftOn, union_prod, measure_union hd' (hS'.prod MeasurableSet.univ),
    lintegral_union (hS'.prod MeasurableSet.univ) hd', EReal.coe_ennreal_add, EReal.exp_add,
    ENNReal.expNeg_add, ENNReal.coe_mul]
  ring

/-- `Z_s = ∏_{atoms in [0, s]} φ · exp ∫_{[0, s] × E} (1 - φ) dλ`. -/
private noncomputable def zRight (ρ : Measure (ℝ≥0 × E)) (ν' : Measure E)
    (φ : ℝ≥0 × E → ℝ≥0∞) (s : ℝ≥0) : ℝ≥0∞ :=
  atomProduct (ρ.restrict (Iic s ×ˢ univ)) φ * driftOn ν' φ (Iic s)

/-- The left limit `Z_{s-}`. -/
private noncomputable def zLeft (ρ : Measure (ℝ≥0 × E)) (ν' : Measure E)
    (φ : ℝ≥0 × E → ℝ≥0∞) (s : ℝ≥0) : ℝ≥0∞ :=
  atomProduct (ρ.restrict (Iio s ×ˢ univ)) φ * driftOn ν' φ (Iic s)

/-- The weight `A_s = a + ∫_{[0, s] × E} α dρ + ∫_{[0, s] × E} β dλ`. -/
private noncomputable def wRight (ρ : Measure (ℝ≥0 × E)) (ν' : Measure E) (a : ℝ≥0∞)
    (α β : ℝ≥0 × E → ℝ≥0∞) (s : ℝ≥0) : ℝ≥0∞ :=
  a + ∫⁻ x in Iic s ×ˢ univ, α x ∂ρ + ∫⁻ x in Iic s ×ˢ univ, β x ∂(nnvolume.prod ν')

/-- The left limit `A_{s-}`. -/
private noncomputable def wLeft (ρ : Measure (ℝ≥0 × E)) (ν' : Measure E) (a : ℝ≥0∞)
    (α β : ℝ≥0 × E → ℝ≥0∞) (s : ℝ≥0) : ℝ≥0∞ :=
  a + ∫⁻ x in Iio s ×ˢ univ, α x ∂ρ + ∫⁻ x in Iic s ×ˢ univ, β x ∂(nnvolume.prod ν')

/-- The product formula on `(u, t]`, in a form without subtraction:
`Z_t A_t + ∫ Z₋A₋ dρ + ∫ Z₋A₋φ dλ = Z_u A_u + ∫ Z₋A₋φ dρ + ∫ Z₋φα dρ + ∫ Z₋β dλ + ∫ Z₋A₋ dλ`,
all integrals over `(u, t] × E`. -/
private def ProductFormula (ρ : Measure (ℝ≥0 × E)) (ν' : Measure E) (φ : ℝ≥0 × E → ℝ≥0∞)
    (a : ℝ≥0∞) (α β : ℝ≥0 × E → ℝ≥0∞) (u t : ℝ≥0) : Prop :=
  zRight ρ ν' φ t * wRight ρ ν' a α β t +
      ∫⁻ x in Ioc u t ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 ∂ρ +
      ∫⁻ x in Ioc u t ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 * φ x
        ∂(nnvolume.prod ν') =
    zRight ρ ν' φ u * wRight ρ ν' a α β u +
      ∫⁻ x in Ioc u t ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 * φ x ∂ρ +
      ∫⁻ x in Ioc u t ×ˢ univ, zLeft ρ ν' φ x.1 * φ x * α x ∂ρ +
      ∫⁻ x in Ioc u t ×ˢ univ, zLeft ρ ν' φ x.1 * β x ∂(nnvolume.prod ν') +
      ∫⁻ x in Ioc u t ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 ∂(nnvolume.prod ν')

/-- The formula is additive over adjacent intervals. -/
private theorem ProductFormula.trans {ρ : Measure (ℝ≥0 × E)} {a : ℝ≥0∞} {u r t : ℝ≥0}
    (hur : u ≤ r) (hrt : r ≤ t) (h₁ : ProductFormula ρ ν' φ a α β u r)
    (h₂ : ProductFormula ρ ν' φ a α β r t) : ProductFormula ρ ν' φ a α β u t := by
  unfold ProductFormula at *
  simp only [setLIntegral_Ioc_prod_add _ hur hrt]
  set Z := zRight ρ ν' φ
  set W := wRight ρ ν' a α β
  set lam := nnvolume.prod ν'
  calc _ = (Z t * W t + ∫⁻ x in Ioc r t ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 ∂ρ +
        ∫⁻ x in Ioc r t ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 * φ x ∂lam) +
        ∫⁻ x in Ioc u r ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 ∂ρ +
        ∫⁻ x in Ioc u r ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 * φ x ∂lam := by ring
    _ = (Z r * W r + ∫⁻ x in Ioc u r ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 ∂ρ +
        ∫⁻ x in Ioc u r ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 * φ x ∂lam) +
        (∫⁻ x in Ioc r t ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 * φ x ∂ρ +
        ∫⁻ x in Ioc r t ×ˢ univ, zLeft ρ ν' φ x.1 * φ x * α x ∂ρ +
        ∫⁻ x in Ioc r t ×ˢ univ, zLeft ρ ν' φ x.1 * β x ∂lam +
        ∫⁻ x in Ioc r t ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 ∂lam) := by
          rw [h₂]; ring
    _ = _ := by rw [h₁]; ring

/-- Integrals over `(u, r] × E` against `ds ν'(dz)` of a bounded `f` with a continuous weight
`G(s) ≥ 0`, as real integrals over `(u, r]`. -/
private theorem setLIntegral_Ioc_prod_eq_ofReal [IsFiniteMeasure ν'] {f : ℝ≥0 × E → ℝ≥0∞}
    (hf : Measurable f) {C : ℝ≥0} (hfC : ∀ x, f x ≤ C) {G : ℝ → ℝ} (hG : Continuous G)
    {u r : ℝ≥0} (hG0 : ∀ x ∈ Ioc (u : ℝ) r, 0 ≤ G x) (hur : u ≤ r) :
    ∫⁻ x in Ioc u r ×ˢ univ, ENNReal.ofReal (G x.1) * f x ∂(nnvolume.prod ν') =
      ENNReal.ofReal (∫ y in (u : ℝ)..r, G y * (∫⁻ z, f (y.toNNReal, z) ∂ν').toReal) := by
  set m : ℝ → ℝ := fun y => (∫⁻ z, f (y.toNNReal, z) ∂ν').toReal with hm
  have hmeas0 : Measurable fun q : ℝ≥0 => ∫⁻ z, f (q, z) ∂ν' := hf.lintegral_prod_right'
  have hle : ∀ q : ℝ≥0, ∫⁻ z, f (q, z) ∂ν' ≤ C * ν' univ := fun q =>
    (lintegral_mono fun z => hfC _).trans_eq (lintegral_const _)
  have hCne : (C : ℝ≥0∞) * ν' univ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν' univ)
  have hmb : ∀ y, ‖m y‖ ≤ (C * ν' univ).toReal := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hCne (hle _)
  have hGm : Measurable fun q : ℝ≥0 => ENNReal.ofReal (G q) :=
    ENNReal.measurable_ofReal.comp (hG.measurable.comp NNReal.continuous_coe.measurable)
  have hm' : IntervalIntegrable m volume u r :=
    (Measure.integrableOn_of_bounded (s := uIcc (u : ℝ) r) (M := (C * ν' univ).toReal)
      measure_Icc_lt_top.ne
      (hmeas0.comp measurable_real_toNNReal).ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ hmb)).intervalIntegrable
  have hint : IntegrableOn (fun y => G y * m y) (Ioc (u : ℝ) r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.2 hur)).1
      (hm'.continuousOn_mul hG.continuousOn)
  rw [setLIntegral_prod_univ_mul _ hGm hf,
    setLIntegral_Ioc_nnvolume (F := fun q => ENNReal.ofReal (G q) * ∫⁻ z, f (q, z) ∂ν')
      (hGm.mul hmeas0),
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hur),
    ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun x hx => mul_nonneg (hG0 x hx) ENNReal.toReal_nonneg))]
  refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have hx0 : 0 ≤ x := (lt_of_le_of_lt u.val_nonneg hx.1).le
  simp only [Real.coe_toNNReal _ hx0, hm]
  rw [ENNReal.ofReal_mul (hG0 x hx), ENNReal.ofReal_toReal (ne_top_of_le_ne_top hCne (hle _))]


/-- **The continuous part of the product formula**: on `(u, s]`, with
`D(r) = exp ∫_{(u, r] × E} (1 - φ) dλ` and `X(r) = X₀ + ∫_{(u, r] × E} β dλ`,
`D(s) X(s) + ∫ D X φ dλ = X₀ + ∫ D β dλ + ∫ D X dλ`, the integrals over `(u, s] × E`. -/
private theorem driftOn_mul_add_eq [IsFiniteMeasure ν'] (hφ : Measurable φ) {K : ℝ≥0}
    (hφK : ∀ x, φ x ≤ K) (hβ : Measurable β) {c : ℝ≥0} (hβc : ∀ x, β x ≤ c) {X₀ : ℝ≥0∞}
    (hX₀ : X₀ ≠ ∞) {u s : ℝ≥0} (hus : u ≤ s) :
    driftOn ν' φ (Ioc u s) * (X₀ + ∫⁻ y in Ioc u s ×ˢ univ, β y ∂(nnvolume.prod ν')) +
      ∫⁻ x in Ioc u s ×ˢ univ, driftOn ν' φ (Ioc u x.1) *
        (X₀ + ∫⁻ y in Ioc u x.1 ×ˢ univ, β y ∂(nnvolume.prod ν')) * φ x ∂(nnvolume.prod ν') =
    X₀ + ∫⁻ x in Ioc u s ×ˢ univ, driftOn ν' φ (Ioc u x.1) * β x ∂(nnvolume.prod ν') +
      ∫⁻ x in Ioc u s ×ˢ univ, driftOn ν' φ (Ioc u x.1) *
        (X₀ + ∫⁻ y in Ioc u x.1 ×ˢ univ, β y ∂(nnvolume.prod ν')) ∂(nnvolume.prod ν') := by
  set lam := nnvolume.prod ν' with hlam
  set m1 : ℝ := (ν' univ).toReal with hm1
  set b : ℝ → ℝ := fun y => (∫⁻ z, φ (y.toNNReal, z) ∂ν').toReal with hbdef
  set h : ℝ → ℝ := fun y => (∫⁻ z, β (y.toNNReal, z) ∂ν').toReal with hhdef
  have hm10 : 0 ≤ m1 := ENNReal.toReal_nonneg
  have hmeas : ∀ {f : ℝ≥0 × E → ℝ≥0∞}, Measurable f →
      Measurable fun y : ℝ => (∫⁻ z, f (y.toNNReal, z) ∂ν').toReal := fun {f} hf =>
    ((hf.lintegral_prod_right').comp measurable_real_toNNReal).ennreal_toReal
  have hbound : ∀ {f : ℝ≥0 × E → ℝ≥0∞} {C : ℝ≥0}, (∀ x, f x ≤ C) → ∀ y : ℝ,
      (∫⁻ z, f (y.toNNReal, z) ∂ν').toReal ≤ C * m1 := by
    intro f C hfC y
    have hle : ∫⁻ z, f (y.toNNReal, z) ∂ν' ≤ C * ν' univ :=
      (lintegral_mono fun z => hfC _).trans_eq (lintegral_const _)
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν' univ))
      hle).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  set M : ℝ := (K + c + 1 : ℝ) * m1 with hM
  have hKc : 0 ≤ (K : ℝ) ∧ 0 ≤ (c : ℝ) := ⟨K.val_nonneg, c.val_nonneg⟩
  have haM : ∀ y : ℝ, |(fun _ : ℝ => m1) y| ≤ M := fun y => by
    rw [abs_of_nonneg hm10, hM]; nlinarith
  have hbM : ∀ y, |b y| ≤ M := fun y => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg, hM]
    exact (hbound hφK y).trans (by nlinarith)
  have hhM : ∀ y, |h y| ≤ M := fun y => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg, hM]
    exact (hbound hβc y).trans (by nlinarith)
  obtain ⟨hIb, hIh, hIa, key⟩ := exp_integral_mul_add_eq measurable_const (hmeas hφ) (hmeas hβ)
    haM hbM hhM X₀.toReal (NNReal.coe_le_coe.2 hus)
  set D : ℝ → ℝ := fun x => Real.exp (∫ y in (u : ℝ)..x, ((fun _ : ℝ => m1) y - b y)) with hD
  set Xr : ℝ → ℝ := fun x => X₀.toReal + ∫ y in (u : ℝ)..x, h y with hXr
  have hloc : ∀ {f : ℝ → ℝ}, Measurable f → (∀ x, |f x| ≤ M) → ∀ a b,
      IntervalIntegrable f volume a b := fun {f} hf hfM a b =>
    (Measure.integrableOn_of_bounded (s := uIcc a b) (M := M) measure_Icc_lt_top.ne
      hf.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hfM x)).intervalIntegrable
  have hbi : ∀ a b', IntervalIntegrable b volume a b' := hloc (hmeas hφ) hbM
  have hhi : ∀ a b', IntervalIntegrable h volume a b' := hloc (hmeas hβ) hhM
  have hgi : ∀ a b', IntervalIntegrable (fun y => (fun _ : ℝ => m1) y - b y) volume a b' :=
    fun a b' => intervalIntegrable_const.sub (hbi a b')
  have hDc : Continuous D :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive hgi u)
  have hXc : Continuous Xr := continuous_const.add (intervalIntegral.continuous_primitive hhi u)
  have hD0 : ∀ x, 0 ≤ D x := fun x => (Real.exp_pos _).le
  have hX0 : ∀ x : ℝ, (u : ℝ) ≤ x → 0 ≤ Xr x := fun x hx =>
    add_nonneg ENNReal.toReal_nonneg (intervalIntegral.integral_nonneg hx fun y _ =>
      ENNReal.toReal_nonneg)
  -- the plain integrals
  have hplain : ∀ {f : ℝ≥0 × E → ℝ≥0∞} {C : ℝ≥0}, Measurable f → (∀ x, f x ≤ C) →
      ∀ r : ℝ≥0, u ≤ r → ∫⁻ x in Ioc u r ×ˢ univ, f x ∂lam =
        ENNReal.ofReal (∫ y in (u : ℝ)..r, (∫⁻ z, f (y.toNNReal, z) ∂ν').toReal) := by
    intro f C hf hfC r hur
    have := setLIntegral_Ioc_prod_eq_ofReal (ν' := ν') hf hfC continuous_const
      (fun _ _ => zero_le_one) hur
    simpa only [ENNReal.ofReal_one, one_mul] using this
  -- the drift
  have hC1 : ∀ r : ℝ≥0, u ≤ r → driftOn ν' φ (Ioc u r) = ENNReal.ofReal (D r) := by
    intro r hur
    have hr : (u : ℝ) ≤ r := NNReal.coe_le_coe.2 hur
    have hA : lam (Ioc u r ×ˢ univ) = ENNReal.ofReal (((r : ℝ) - u) * m1) := by
      rw [hlam, Measure.prod_prod, nnvolume_Ioc, ENNReal.ofReal_mul (sub_nonneg.2 hr),
        ← NNReal.coe_sub hur, ENNReal.ofReal_coe_nnreal, hm1,
        ENNReal.ofReal_toReal (measure_ne_top ν' univ)]
    have hB0 : 0 ≤ ∫ y in (u : ℝ)..r, b y :=
      intervalIntegral.integral_nonneg hr fun y _ => ENNReal.toReal_nonneg
    rw [driftOn, hA, hplain hφ hφK r hur, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg (sub_nonneg.2 hr) hm10), EReal.exp_coe]
    change ENNReal.ofReal _ * ((ENNReal.expNeg (((∫ y in (u : ℝ)..r, b y).toNNReal : ℝ≥0) :
      ℝ≥0∞) : ℝ≥0) : ℝ≥0∞) = _
    rw [ENNReal.expNeg_coe, Real.coe_toNNReal _ hB0, ENNReal.ofReal_coe_nnreal.symm.trans rfl,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.coe_toNNReal _ (Real.exp_pos _).le,
      ← Real.exp_add, hD]
    congr 2
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hbi _ _),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- the weight
  have hC2 : ∀ r : ℝ≥0, u ≤ r →
      X₀ + ∫⁻ y in Ioc u r ×ˢ univ, β y ∂lam = ENNReal.ofReal (Xr r) := by
    intro r hur
    rw [hplain hβ hβc r hur, hXr, ENNReal.ofReal_add ENNReal.toReal_nonneg
      (intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hur) fun y _ =>
        ENNReal.toReal_nonneg), ENNReal.ofReal_toReal hX₀]
  have hus' : (u : ℝ) ≤ s := NNReal.coe_le_coe.2 hus
  have hS : MeasurableSet (Ioc u s ×ˢ (univ : Set E)) := measurableSet_Ioc.prod MeasurableSet.univ
  have hT1 : driftOn ν' φ (Ioc u s) * (X₀ + ∫⁻ y in Ioc u s ×ˢ univ, β y ∂lam) =
      ENNReal.ofReal (D s * Xr s) := by
    rw [hC1 s hus, hC2 s hus, ← ENNReal.ofReal_mul (hD0 _)]
  have hT2 : ∫⁻ x in Ioc u s ×ˢ univ, driftOn ν' φ (Ioc u x.1) *
      (X₀ + ∫⁻ y in Ioc u x.1 ×ˢ univ, β y ∂lam) * φ x ∂lam =
      ENNReal.ofReal (∫ y in (u : ℝ)..s, D y * Xr y * b y) := by
    rw [setLIntegral_congr_fun hS (g := fun x => ENNReal.ofReal (D x.1 * Xr x.1) * φ x)
      fun x hx => by rw [hC1 _ hx.1.1.le, hC2 _ hx.1.1.le, ← ENNReal.ofReal_mul (hD0 _)]]
    exact setLIntegral_Ioc_prod_eq_ofReal hφ hφK (hDc.mul hXc)
      (fun x hx => mul_nonneg (hD0 x) (hX0 x hx.1.le)) hus
  have hT3 : ∫⁻ x in Ioc u s ×ˢ univ, driftOn ν' φ (Ioc u x.1) * β x ∂lam =
      ENNReal.ofReal (∫ y in (u : ℝ)..s, D y * h y) := by
    rw [setLIntegral_congr_fun hS (g := fun x => ENNReal.ofReal (D x.1) * β x)
      fun x hx => by rw [hC1 _ hx.1.1.le]]
    exact setLIntegral_Ioc_prod_eq_ofReal hβ hβc hDc (fun x _ => hD0 x) hus
  have hT4 : ∫⁻ x in Ioc u s ×ˢ univ, driftOn ν' φ (Ioc u x.1) *
      (X₀ + ∫⁻ y in Ioc u x.1 ×ˢ univ, β y ∂lam) ∂lam =
      ENNReal.ofReal (∫ y in (u : ℝ)..s, D y * Xr y * m1) := by
    have h4 := setLIntegral_Ioc_prod_eq_ofReal (ν' := ν') (f := fun _ => (1 : ℝ≥0∞)) (C := 1)
      measurable_const (fun _ => by simp) (hDc.mul hXc)
      (fun x hx => mul_nonneg (hD0 x) (hX0 x hx.1.le)) hus
    simp only [mul_one, lintegral_const, one_mul, Pi.mul_apply] at h4
    rw [setLIntegral_congr_fun hS (g := fun x => ENNReal.ofReal (D x.1 * Xr x.1))
      fun x hx => by rw [hC1 _ hx.1.1.le, hC2 _ hx.1.1.le, ← ENNReal.ofReal_mul (hD0 _)]]
    exact h4
  rw [hT1, hT2, hT3, hT4]
  have hn : ∀ {f : ℝ → ℝ}, (∀ y, 0 ≤ f y) → 0 ≤ ∫ y in (u : ℝ)..s, D y * Xr y * f y :=
    fun {f} hf => intervalIntegral.integral_nonneg hus' fun y hy =>
      mul_nonneg (mul_nonneg (hD0 y) (hX0 y hy.1)) (hf y)
  have e1 : ∫ y in (u : ℝ)..s, D y * Xr y * b y = ∫ y in (u : ℝ)..s, D y * b y * Xr y :=
    intervalIntegral.integral_congr fun y _ => by ring
  have e2 : ∫ y in (u : ℝ)..s, D y * Xr y * m1 = ∫ y in (u : ℝ)..s, D y * m1 * Xr y :=
    intervalIntegral.integral_congr fun y _ => by ring
  have hDh : 0 ≤ ∫ y in (u : ℝ)..s, D y * h y :=
    intervalIntegral.integral_nonneg hus' fun y _ => mul_nonneg (hD0 y) ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_add (mul_nonneg (hD0 _) (hX0 _ hus')) (hn fun _ => ENNReal.toReal_nonneg),
    e1, key, ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg hDh) (e2 ▸ hn fun _ => hm10),
    ENNReal.ofReal_add ENNReal.toReal_nonneg hDh, ENNReal.ofReal_toReal hX₀, e2]

theorem atomProduct_ne_top {X : Type*} [MeasurableSpace X] {ρ : Measure X} (hρ : ρ univ ≠ ∞)
    {f : X → ℝ≥0∞} {K : ℝ≥0} (hf : ∀ x, f x ≤ K) : atomProduct ρ f ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (atomProduct_mono ρ (g := fun _ => (K : ℝ≥0∞)) hf)
  simp only [atomProduct, lintegral_const]
  refine ENNReal.mul_ne_top ?_ ENNReal.coe_ne_top
  rw [Ne, EReal.exp_eq_top_iff, EReal.coe_ennreal_eq_top_iff]
  refine ENNReal.mul_ne_top ?_ hρ
  rw [Ne, EReal.toENNReal_eq_top_iff, ENNReal.log_eq_top_iff]
  exact (max_lt ENNReal.coe_lt_top ENNReal.one_lt_top).ne

private theorem driftOn_ne_top [IsFiniteMeasure ν'] {S : Set ℝ≥0} (hS : nnvolume S ≠ ∞) :
    driftOn ν' φ S ≠ ∞ := by
  refine ENNReal.mul_ne_top ?_ ENNReal.coe_ne_top
  rw [Ne, EReal.exp_eq_top_iff, EReal.coe_ennreal_eq_top_iff, Measure.prod_prod]
  exact ENNReal.mul_ne_top hS (measure_ne_top ν' univ)

/-- **One atom**: if `ρ` has no mass on `(u, s) × E` and is integer-valued with mass at most one
on `{s} × E`, the product formula holds on `(u, s]`. -/
private theorem productFormula_of_atom [IsFiniteMeasure ν'] {ρ : Measure (ℝ≥0 × E)}
    [IsFiniteMeasure ρ] (hρ : ρ.IsIntegerValued) (hφ : Measurable φ) {K : ℝ≥0}
    (hφK : ∀ x, φ x ≤ K) (hα : Measurable α) (hβ : Measurable β) {c : ℝ≥0}
    (hβc : ∀ x, β x ≤ c) {a : ℝ≥0∞} {u s : ℝ≥0} (hus : u ≤ s)
    (hw : wRight ρ ν' a α β u ≠ ∞) (h0 : ρ (Ioo u s ×ˢ univ) = 0)
    (h1 : ρ ({s} ×ˢ univ) ≤ 1) : ProductFormula ρ ν' φ a α β u s := by
  rcases hus.eq_or_lt with rfl | hus'
  · simp [ProductFormula]
  set lam := nnvolume.prod ν' with hlam
  set ρs := ρ.restrict ({s} ×ˢ univ) with hρs
  set jU := atomProduct (ρ.restrict (Iic u ×ˢ univ)) φ with hjU
  set j := atomProduct ρs φ with hj
  set Du := driftOn ν' φ (Iic u) with hDu
  set W := wRight ρ ν' a α β u with hW
  set X : ℝ≥0 → ℝ≥0∞ := fun r => W + ∫⁻ y in Ioc u r ×ˢ univ, β y ∂lam with hX
  have hmeasP : ∀ {S : Set ℝ≥0}, MeasurableSet S → MeasurableSet (S ×ˢ (univ : Set E)) :=
    fun hS => hS.prod MeasurableSet.univ
  -- restrictions of `ρ`
  have hR1 : ∀ r, u < r → r ≤ s → ρ.restrict (Iio r ×ˢ univ) = ρ.restrict (Iic u ×ˢ univ) := by
    intro r hur hrs
    rw [← Iic_union_Ioo_eq_Iio hur, union_prod, Measure.restrict_union
      (disjoint_prod.2 (Or.inl ((Iic_disjoint_Ioi le_rfl).mono_right Ioo_subset_Ioi_self)))
      (hmeasP measurableSet_Ioo), Measure.restrict_eq_zero.2 (measure_mono_null
        (prod_mono (Ioo_subset_Ioo_right hrs) subset_rfl) h0), add_zero]
  have hR2 : ρ.restrict (Iic s ×ˢ univ) = ρ.restrict (Iic u ×ˢ univ) + ρs := by
    rw [← Iio_union_right, union_prod, Measure.restrict_union
      (disjoint_prod.2 (Or.inl (disjoint_singleton_right.2 (lt_irrefl s))))
      (hmeasP (measurableSet_singleton s)), hR1 s hus' le_rfl]
  have hRs : ρ.restrict (Ioc u s ×ˢ univ) = ρs := by
    rw [← Ioo_union_right hus', union_prod, Measure.restrict_union
      (disjoint_prod.2 (Or.inl (disjoint_singleton_right.2 fun (h : s ∈ Ioo u s) =>
        lt_irrefl s h.2))) (hmeasP (measurableSet_singleton s)),
      Measure.restrict_eq_zero.2 h0, zero_add]
  have hDsplit : ∀ r, u ≤ r → driftOn ν' φ (Iic r) = Du * driftOn ν' φ (Ioc u r) := by
    intro r hur
    rw [← Iic_union_Ioc_eq_Iic hur, driftOn_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl)]
  -- the processes on `(u, s]`
  have hZL : ∀ r, u < r → r ≤ s → zLeft ρ ν' φ r = jU * Du * driftOn ν' φ (Ioc u r) := by
    intro r hur hrs
    rw [zLeft, hR1 r hur hrs, hDsplit r hur.le, mul_assoc]
  have hβsplit : ∀ r, u ≤ r → ∫⁻ x in Iic r ×ˢ univ, β x ∂lam =
      ∫⁻ x in Iic u ×ˢ univ, β x ∂lam + ∫⁻ x in Ioc u r ×ˢ univ, β x ∂lam := by
    intro r hur
    rw [← Iic_union_Ioc_eq_Iic hur, union_prod, lintegral_union (hmeasP measurableSet_Ioc)
      (disjoint_prod.2 (Or.inl (Iic_disjoint_Ioc le_rfl)))]
  have hWL : ∀ r, u < r → r ≤ s → wLeft ρ ν' a α β r = X r := by
    intro r hur hrs
    simp only [wLeft, hX, hW, wRight]
    rw [hR1 r hur hrs, hβsplit r hur.le]
    simp only [hlam]
    ring
  have hZR : zRight ρ ν' φ s = jU * j * (Du * driftOn ν' φ (Ioc u s)) := by
    rw [zRight, hR2, atomProduct_add_measure, hDsplit s hus]
  have hWR : wRight ρ ν' a α β s = X s + ∫⁻ x, α x ∂ρs := by
    simp only [wRight, hX, hW]
    rw [hR2, lintegral_add_measure, hβsplit s hus]
    ring
  -- the integrals against `ρ`, carried by the atom at `s`
  have hae : ∀ᵐ x ∂ρs, x.1 = s :=
    (ae_restrict_mem (hmeasP (measurableSet_singleton s))).mono fun x hx => hx.1
  have hZs := hZL s hus' le_rfl
  have hWs := hWL s hus' le_rfl
  have hI1 : ∫⁻ x in Ioc u s ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 ∂ρ =
      jU * Du * driftOn ν' φ (Ioc u s) * X s * ρs univ := by
    rw [hRs, lintegral_congr_ae (hae.mono fun x hx => by rw [hx]), lintegral_const, hZs, hWs]
  have hI2 : ∫⁻ x in Ioc u s ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 * φ x ∂ρ =
      jU * Du * driftOn ν' φ (Ioc u s) * X s * ∫⁻ x, φ x ∂ρs := by
    rw [hRs, lintegral_congr_ae (g := fun x => zLeft ρ ν' φ s * wLeft ρ ν' a α β s * φ x)
      (hae.mono fun x hx => by rw [hx]), lintegral_const_mul _ hφ, hZs, hWs]
  have hI3 : ∫⁻ x in Ioc u s ×ˢ univ, zLeft ρ ν' φ x.1 * φ x * α x ∂ρ =
      jU * Du * driftOn ν' φ (Ioc u s) * ∫⁻ x, φ x * α x ∂ρs := by
    rw [hRs, lintegral_congr_ae (g := fun x => zLeft ρ ν' φ s * (φ x * α x))
      (hae.mono fun x hx => by rw [hx, mul_assoc]),
      lintegral_const_mul (zLeft ρ ν' φ s) (f := fun x => φ x * α x) (hφ.mul hα), hZs]
  -- the integrals against `λ`
  have hfin : jU * Du ≠ ∞ := ENNReal.mul_ne_top
    (atomProduct_ne_top (measure_ne_top _ _) hφK) (driftOn_ne_top (by
      rw [nnvolume_Iic]; exact ENNReal.coe_ne_top))
  have hL : ∀ G : ℝ≥0 → ℝ≥0 × E → ℝ≥0∞,
      ∫⁻ x in Ioc u s ×ˢ univ, G x.1 x * zLeft ρ ν' φ x.1 ∂lam =
        jU * Du * ∫⁻ x in Ioc u s ×ˢ univ, G x.1 x * driftOn ν' φ (Ioc u x.1) ∂lam := by
    intro G
    rw [← lintegral_const_mul' _ _ hfin]
    refine setLIntegral_congr_fun (hmeasP measurableSet_Ioc) fun x hx => ?_
    rw [hZL _ hx.1.1 hx.1.2]
    ring
  have hL1 : ∫⁻ x in Ioc u s ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 * φ x ∂lam =
      jU * Du * ∫⁻ x in Ioc u s ×ˢ univ, driftOn ν' φ (Ioc u x.1) * X x.1 * φ x ∂lam := by
    have := hL fun r x => X r * φ x
    rw [setLIntegral_congr_fun (hmeasP measurableSet_Ioc) (g := fun x => X x.1 * φ x *
      zLeft ρ ν' φ x.1) fun x hx => by rw [hWL _ hx.1.1 hx.1.2]; ring, this]
    congr 1
    exact lintegral_congr fun x => by ring
  have hL2 : ∫⁻ x in Ioc u s ×ˢ univ, zLeft ρ ν' φ x.1 * β x ∂lam =
      jU * Du * ∫⁻ x in Ioc u s ×ˢ univ, driftOn ν' φ (Ioc u x.1) * β x ∂lam := by
    have := hL fun _ x => β x
    rw [lintegral_congr (g := fun x => β x * zLeft ρ ν' φ x.1) fun x => mul_comm _ _, this]
    congr 1
    exact lintegral_congr fun x => mul_comm _ _
  have hL3 : ∫⁻ x in Ioc u s ×ˢ univ, zLeft ρ ν' φ x.1 * wLeft ρ ν' a α β x.1 ∂lam =
      jU * Du * ∫⁻ x in Ioc u s ×ˢ univ, driftOn ν' φ (Ioc u x.1) * X x.1 ∂lam := by
    have := hL fun r _ => X r
    rw [setLIntegral_congr_fun (hmeasP measurableSet_Ioc) (g := fun x => X x.1 *
      zLeft ρ ν' φ x.1) fun x hx => by rw [hWL _ hx.1.1 hx.1.2]; ring, this]
    congr 1
    exact lintegral_congr fun x => mul_comm _ _
  -- the atom
  have hAI : j * (X s + ∫⁻ x, α x ∂ρs) + X s * ρs univ =
      X s * ∫⁻ x, φ x ∂ρs + ∫⁻ x, φ x * α x ∂ρs + X s := by
    have hρsi : ρs.IsIntegerValued := hρ.restrict
    obtain ⟨n, hn⟩ := hρsi.exists_eq_natCast MeasurableSet.univ (measure_lt_top ρs univ)
    have hn1 : n ≤ 1 := by
      have : (n : ℝ≥0∞) ≤ 1 := hn ▸ (by rw [Measure.restrict_apply_univ]; exact h1)
      exact_mod_cast this
    interval_cases n
    · have h0' : ρs = 0 := Measure.measure_univ_eq_zero.1 (by simpa using hn)
      rw [hj, h0']
      simp
    · obtain ⟨cφ, hcφ⟩ := exists_ae_eq_const_of_isIntegerValued hρsi (by simpa using hn) hφ
      obtain ⟨cα, hcα⟩ := exists_ae_eq_const_of_isIntegerValued hρsi (by simpa using hn) hα
      have hu1 : ρs univ = 1 := by simpa using hn
      have e3 : ∫⁻ x, φ x * α x ∂ρs = cφ * cα := by
        rw [lintegral_congr_ae (g := fun _ => cφ * cα) (by
          filter_upwards [hcφ, hcα] with x h₁ h₂
          rw [h₁, h₂])]
        simp [hu1]
      rw [hj, atomProduct_of_ae_eq_const hu1 hcφ, lintegral_congr_ae hcα,
        lintegral_congr_ae hcφ, e3]
      simp only [lintegral_const, hu1, mul_one]
      ring
  have hCI := driftOn_mul_add_eq (ν' := ν') hφ hφK hβ hβc hw hus
  unfold ProductFormula
  rw [hZR, hWR, hI1, hI2, hI3, hL1, hL2, hL3]
  change jU * j * (Du * driftOn ν' φ (Ioc u s)) * (X s + ∫⁻ x, α x ∂ρs) + _ + _ =
    jU * Du * W + _ + _ + _ + _
  calc _ = jU * Du * (driftOn ν' φ (Ioc u s) * (j * (X s + ∫⁻ x, α x ∂ρs) + X s * ρs univ)) +
        jU * Du * ∫⁻ x in Ioc u s ×ˢ univ, driftOn ν' φ (Ioc u x.1) * X x.1 * φ x ∂lam := by
          ring
    _ = jU * Du * (driftOn ν' φ (Ioc u s) * X s * ∫⁻ x, φ x ∂ρs +
          driftOn ν' φ (Ioc u s) * ∫⁻ x, φ x * α x ∂ρs) +
        jU * Du * (driftOn ν' φ (Ioc u s) * X s +
          ∫⁻ x in Ioc u s ×ˢ univ, driftOn ν' φ (Ioc u x.1) * X x.1 * φ x ∂lam) := by
          rw [hAI]; ring
    _ = _ := by rw [hCI]; ring

/-- **The pathwise product formula** for a finite integer-valued measure `ρ` on `ℝ≥0 × E` with
at most one point on each time slice, a bounded factor `φ`, and the weight
`A = a + ∫ α dρ + ∫ β dλ` (`β` bounded, `A` finite), on every interval `(u, t]`. The proof is by
induction on the number of points in `(u, t] × E`, cutting at the first one. -/
private theorem productFormula [IsFiniteMeasure ν'] {ρ : Measure (ℝ≥0 × E)} [IsFiniteMeasure ρ]
    (hρ : ρ.IsIntegerValued) (hs : ∀ t, ρ ({t} ×ˢ univ) ≤ 1) (hφ : Measurable φ) {K : ℝ≥0}
    (hφK : ∀ x, φ x ≤ K) (hα : Measurable α) (hβ : Measurable β) {c : ℝ≥0}
    (hβc : ∀ x, β x ≤ c) {a : ℝ≥0∞} (hw : ∀ u, wRight ρ ν' a α β u ≠ ∞) {u t : ℝ≥0}
    (hut : u ≤ t) : ProductFormula ρ ν' φ a α β u t := by
  obtain ⟨n, hn⟩ := hρ.exists_eq_natCast (measurableSet_Ioc.prod MeasurableSet.univ)
    (measure_lt_top ρ (Ioc u t ×ˢ univ))
  induction n generalizing u with
  | zero =>
    exact productFormula_of_atom hρ hφ hφK hα hβ hβc hut (hw u) (measure_mono_null
      (prod_mono Ioo_subset_Ioc_self subset_rfl) (by simpa using hn)) (hs t)
  | succ n ih =>
    obtain ⟨s, hus, hst, h0, hn'⟩ := exists_first_atom_Ioc hρ hs (by simpa using hn)
    exact (productFormula_of_atom hρ hφ hφK hα hβ hβc hus.le (hw u) h0 (hs s)).trans hus.le hst
      (ih hst hn')

/-- **At most `k` points have fewer than `k` points strictly before them.** -/
private theorem measure_setOf_measure_Iio_lt_le {ρ : Measure (ℝ≥0 × E)} [IsFiniteMeasure ρ]
    (hρ : ρ.IsIntegerValued) (hs : ∀ t, ρ ({t} ×ˢ univ) ≤ 1) (k : ℕ) :
    ρ {x | ρ (Iio x.1 ×ˢ univ) < k} ≤ k := by
  rcases k with _ | j
  · simp
  set m := ρ.map Prod.fst with hmdef
  have hm : ∀ A, MeasurableSet A → m A = ρ (A ×ˢ univ) := fun A hA => by
    rw [hmdef, Measure.map_apply measurable_fst hA, ← prod_univ]
  have hmi : m.IsIntegerValued := hρ.map
  by_cases hτ : m.occurrenceTime j = ∞
  · rw [Measure.occurrenceTime_eq_top_iff] at hτ
    refine (measure_mono (subset_univ _)).trans ?_
    have hU : (⋃ n : ℕ, Iic (n : ℝ≥0)) = univ :=
      eq_univ_of_forall fun t => mem_iUnion.2 ⟨⌈t⌉₊, Nat.le_ceil t⟩
    rw [← univ_prod_univ, ← hm _ MeasurableSet.univ, ← hU,
      Monotone.measure_iUnion fun a b hab => Iic_subset_Iic.2 (by exact_mod_cast hab)]
    exact iSup_le fun n => by exact_mod_cast (hτ n).le
  · set s := (m.occurrenceTime j).toNNReal
    have hsing : m {s} ≤ 1 := by rw [hm _ (measurableSet_singleton s)]; exact hs s
    have hIic := hmi.apply_Iic_toNNReal_occurrenceTime hτ hsing
    rw [hm _ measurableSet_Iic] at hIic
    refine (measure_mono (t := Iic s ×ˢ univ) fun x hx => ⟨?_, mem_univ _⟩).trans ?_
    · by_contra hxs
      have hle : ρ (Iic s ×ˢ univ) ≤ ρ (Iio x.1 ×ˢ univ) :=
        measure_mono (prod_mono (Iic_subset_Iio.2 (not_le.1 hxs)) subset_rfl)
      rw [hIic] at hle
      have : ρ (Iio x.1 ×ˢ univ) < (j : ℝ≥0∞) + 1 := by exact_mod_cast hx
      exact absurd (hle.trans_lt this) (lt_irrefl _)
    · rw [hIic]; push_cast; exact le_rfl

/-- **The left product of a stopped factor is bounded**: if `f = 1` at the points with `k` or
more points strictly before them, and `f ≤ max k 1`, then every product of `f` over a part of `ρ`
is at most `e^{k log⁺ k}`. -/
private theorem atomProduct_le_of_stopped {ρ μ : Measure (ℝ≥0 × E)} [IsFiniteMeasure ρ]
    (hρ : ρ.IsIntegerValued) (hs : ∀ t, ρ ({t} ×ˢ univ) ≤ 1) (hμ : μ ≤ ρ) {k : ℕ}
    {f : ℝ≥0 × E → ℝ≥0∞} (hf : ∀ x, f x ≠ 1 → ρ (Iio x.1 ×ˢ univ) < k)
    (hfk : ∀ x, f x ≤ max (k : ℝ≥0∞) 1) :
    atomProduct μ f ≤
      EReal.exp (((k : ℝ≥0∞) * (ENNReal.log (max (k : ℝ≥0∞) 1)).toENNReal : ℝ≥0∞) : EReal) := by
  set c := (ENNReal.log (max (k : ℝ≥0∞) 1)).toENNReal
  have hint : ∫⁻ x, (ENNReal.log (max (f x) 1)).toENNReal ∂μ ≤ k * c := by
    calc ∫⁻ x, (ENNReal.log (max (f x) 1)).toENNReal ∂μ ≤
        ∫⁻ x, {x | ρ (Iio x.1 ×ˢ univ) < k}.indicator (fun _ => c) x ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : f x = 1
          · simp [hx]
          · rw [indicator_of_mem (hf x hx)]
            exact EReal.toENNReal_le_toENNReal (ENNReal.log_monotone
              (max_le (hfk x) (le_max_right _ _)))
      _ ≤ c * μ {x | ρ (Iio x.1 ×ˢ univ) < k} := lintegral_indicator_const_le _ _
      _ ≤ c * k := by
          gcongr
          exact (hμ _).trans (measure_setOf_measure_Iio_lt_le hρ hs k)
      _ = k * c := mul_comm _ _
  calc atomProduct μ f ≤ EReal.exp ((∫⁻ x, (ENNReal.log (max (f x) 1)).toENNReal ∂μ : ℝ≥0∞) :
      EReal) * 1 := by
        unfold atomProduct
        gcongr
        exact ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
    _ ≤ _ := by
      rw [mul_one]
      exact EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2 hint)

end Pathwise

/-! ### The density of a factor on a box -/

section Density

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {ξ : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
  {ψ₀ φ : (ℝ≥0 × Ω) × E → ℝ≥0∞} {T : ℝ≥0} {B : Set E}

/-- **The density of the factor `φ` on the box `[0, T] × B`** against a random measure `ξ` with
compensator `ds ν(dz)` there:
`L(ω) = ∏_{atoms of ξ(ω) in [0, T] × B} φ · exp ∫_{[0, T] × B} (1 - φ) ds ν(dz)`, written
`atomProduct (ξ(ω)|_{[0, T] × B}) φ · e^{λ([0, T] × B)} e^{-∫_{[0, T] × B} φ dλ}` so that it is
defined for every `φ` with values in `[0, ∞]` (it is `0` where `∫ φ dλ = ∞`). For `ν(B) < ∞`
the box carries finitely many atoms almost surely. -/
noncomputable def girsanovBoxDensity (ξ : Ω → Measure (ℝ≥0 × E)) (ν : Measure E)
    (φ : (ℝ≥0 × Ω) × E → ℝ≥0∞) (T : ℝ≥0) (B : Set E) (ω : Ω) : ℝ≥0∞ :=
  atomProduct ((ξ ω).restrict (Iic T ×ˢ B)) (fun x => φ ((x.1, ω), x.2)) *
    (EReal.exp (((nnvolume.prod ν) (Iic T ×ˢ B) : ℝ≥0∞) : EReal) *
      ENNReal.expNeg (∫⁻ x in Iic T ×ˢ B, φ ((x.1, ω), x.2) ∂(nnvolume.prod ν)))

/-- The predictable box `[0, T] × B`. -/
theorem measurableSet_predictable_box (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (hB : MeasurableSet B) :
    MeasurableSet[ℱ.predictable.prod (inferInstance : MeasurableSpace E)]
      {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T ∧ y.2 ∈ B} :=
  (measurableSet_predictable_time_le ℱ T).inter
    ((@measurable_snd (ℝ≥0 × Ω) E ℱ.predictable _) hB)

/-- **Mean count of a box**: under an intensity equal to `1` on `[0, T] × E`, the mean number of
points in a predictable set `S ⊆ [0, T] × E` is `E λ(S)`. -/
theorem HasRandomMeasureIntensity.lintegral_indicator_eq
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    {S : Set ((ℝ≥0 × Ω) × E)} (hS : MeasurableSet[ℱ.predictable.prod inferInstance] S)
    (hST : ∀ y ∈ S, y.1.1 ≤ T) {H : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hH : Measurable[ℱ.predictable.prod inferInstance] H) :
    ∫⁻ ω, ∫⁻ x, S.indicator H ((x.1, ω), x.2) ∂ξ ω ∂P =
      ∫⁻ ω, ∫⁻ x, S.indicator H ((x.1, ω), x.2) ∂(nnvolume.prod ν) ∂P := by
  rw [h.lintegral_eq _ (hH.indicator hS)]
  refine lintegral_congr fun ω => lintegral_congr fun x => ?_
  by_cases hx : ((x.1, ω), x.2) ∈ S
  · rw [indicator_of_mem hx, hψ₀ _ (hST _ hx), mul_one]
  · rw [indicator_of_notMem hx, zero_mul]

/-- **Finitely many points in a box**: under an intensity `1` on `[0, T] × E`, a box
`[0, T] × B` with `ν(B) < ∞` carries finitely many points almost surely. -/
theorem HasRandomMeasureIntensity.ae_measure_box_ne_top [IsProbabilityMeasure P] [SFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hB : MeasurableSet B) (hνB : ν B ≠ ∞) : ∀ᵐ ω ∂P, ξ ω (Iic T ×ˢ B) ≠ ∞ := by
  have hS := measurableSet_predictable_box ℱ T hB (Ω := Ω)
  have key := h.lintegral_indicator_eq hψ₀ hS (fun y hy => hy.1) (H := 1) measurable_const
  have hbox : MeasurableSet (Iic T ×ˢ B) := measurableSet_Iic.prod hB
  have e : ∀ (μ : Measure (ℝ≥0 × E)) (ω : Ω),
      ∫⁻ x, {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ T ∧ y.2 ∈ B}.indicator 1 ((x.1, ω), x.2) ∂μ =
        μ (Iic T ×ˢ B) := fun μ ω => by
    rw [← lintegral_indicator_one hbox]
    rfl
  simp only [e] at key
  refine (ae_lt_top' ((h.measurable_apply T B hB).mono (ℱ.le T) le_rfl).aemeasurable ?_).mono
    fun ω hω => hω.ne
  rw [key, lintegral_const, measure_univ, mul_one, Measure.prod_prod, nnvolume_Iic]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB

private theorem ae_measure_zero_prod_eq_zero [SFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) :
    ∀ᵐ ω ∂P, ξ ω (Iic 0 ×ˢ univ) = 0 := by
  have hS := measurableSet_predictable_time_le ℱ 0 (E := E) (Ω := Ω)
  have key := h.lintegral_indicator_eq hψ₀ hS (fun y hy => le_trans hy zero_le) (H := 1)
    measurable_const
  have hbox : MeasurableSet (Iic (0 : ℝ≥0) ×ˢ (univ : Set E)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  have e : ∀ (μ : Measure (ℝ≥0 × E)) (ω : Ω),
      ∫⁻ x, {y : (ℝ≥0 × Ω) × E | y.1.1 ≤ 0}.indicator 1 ((x.1, ω), x.2) ∂μ =
        μ (Iic 0 ×ˢ univ) := fun μ ω => by
    rw [← lintegral_indicator_one hbox]
    refine lintegral_congr fun x => ?_
    simp only [indicator, mem_ofPred_eq, mem_prod, mem_Iic, mem_univ, and_true, Pi.one_apply]
  simp only [e, Measure.prod_prod, nnvolume_Iic, ENNReal.coe_zero, zero_mul, lintegral_zero]
    at key
  exact (lintegral_eq_zero_iff ((h.measurable_apply 0 univ MeasurableSet.univ).mono
    (ℱ.le 0) le_rfl)).1 key

/-- Predictable versions of the left integrals `s ↦ ∫_{[0, s) × E} V dξ` of a predictable `V`
against an adapted random measure (`exists_predictable_ae_eq_leftIntegral`). -/
private theorem IsAdaptedRandomMeasure.exists_predictable_leftIntegral
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) {V : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hV : Measurable[ℱ.predictable.prod inferInstance] V) :
    ∃ G : ℝ≥0 × Ω → ℝ≥0∞, Measurable[ℱ.predictable] G ∧
      ∀ᵐ ω ∂P, ∀ s, G (s, ω) = ∫⁻ x in Iio s ×ˢ univ, V ((x.1, ω), x.2) ∂ξ ω :=
  exists_predictable_ae_eq_leftIntegral ξ (hV.mono (predictable_prod_le ℱ) le_rfl)
    fun r => hξ.exists_measurable_ae_eq_setLIntegral r hV

/-- Predictable versions of `s ↦ ∫_{[0, s] × E} V ds ν(dz)` for a predictable `V`. -/
private theorem exists_predictable_setLIntegral_prod [SFinite ν]
    {V : (ℝ≥0 × Ω) × E → ℝ≥0∞} (hV : Measurable[ℱ.predictable.prod inferInstance] V) :
    ∃ G : ℝ≥0 × Ω → ℝ≥0∞, Measurable[ℱ.predictable] G ∧
      ∀ᵐ ω ∂P, ∀ s, G (s, ω) = ∫⁻ x in Iic s ×ˢ univ, V ((x.1, ω), x.2) ∂(nnvolume.prod ν) := by
  obtain ⟨G, hG, hae⟩ := exists_predictable_ae_eq_leftIntegral (P := P) (ℱ := ℱ)
    (fun _ => nnvolume.prod ν) (hV.mono (predictable_prod_le ℱ) le_rfl) fun r => by
      refine ⟨_, ?_, EventuallyEq.rfl⟩
      have := measurable_setLIntegral_intensityMeasure (ν := ν) (ψ := 1) measurable_const r hV
      simpa only [intensityMeasure_one] using this
  refine ⟨G, hG, hae.mono fun ω hω s => ?_⟩
  rw [hω s]
  refine setLIntegral_congr ?_
  rw [← Iio_union_right, union_prod]
  exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (by
    rw [Measure.prod_prod, measure_singleton, zero_mul]))).symm

/-- The density on a box is the pathwise `Z_T`. -/
private theorem girsanovBoxDensity_eq_zRight [SFinite ν] (ω : Ω) :
    girsanovBoxDensity ξ ν φ T B ω = zRight ((ξ ω).restrict (Iic T ×ˢ B)) (ν.restrict B)
      (fun x => φ ((x.1, ω), x.2)) T := by
  have e1 : ((ξ ω).restrict (Iic T ×ˢ B)).restrict (Iic T ×ˢ univ) =
      (ξ ω).restrict (Iic T ×ˢ B) := by
    rw [Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ), prod_inter_prod,
      inter_self, univ_inter]
  have e2 : (nnvolume.prod (ν.restrict B)).restrict (Iic T ×ˢ univ) =
      (nnvolume.prod ν).restrict (Iic T ×ˢ B) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict]
  have e3 : (nnvolume.prod (ν.restrict B)) (Iic T ×ˢ univ) = (nnvolume.prod ν) (Iic T ×ˢ B) := by
    rw [Measure.prod_prod, Measure.prod_prod, Measure.restrict_apply_univ]
  rw [girsanovBoxDensity, zRight, e1, driftOn, e3, e2]

/-- Integrals of `g ∘ φ` over a box `[0, T] × B` against an adapted random measure are a.s.
measurable. -/
theorem IsAdaptedRandomMeasure.aemeasurable_setLIntegral_comp
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hφ : Measurable φ) (hB : MeasurableSet B)
    {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun ω => ∫⁻ x, g (φ ((x.1, ω), x.2)) ∂(ξ ω).restrict (Iic T ×ˢ B)) P := by
  have hbox : MeasurableSet (Iic T ×ˢ B) := measurableSet_Iic.prod hB
  have hS : MeasurableSet ((univ : Set Ω) ×ˢ (Iic T ×ˢ B)) := MeasurableSet.univ.prod hbox
  have hφ' : Measurable fun p : Ω × (ℝ≥0 × E) => φ ((p.2.1, p.1), p.2.2) := hφ.comp (by fun_prop)
  have := hξ.aemeasurable_lintegral ((hg.comp hφ').indicator hS)
  refine this.congr (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← lintegral_indicator hbox]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Iic T ×ˢ B
  · rw [indicator_of_mem (show (ω, x) ∈ (univ : Set Ω) ×ˢ (Iic T ×ˢ B) from ⟨mem_univ _, hx⟩),
      indicator_of_mem hx]
    rfl
  · rw [indicator_of_notMem (show (ω, x) ∉ (univ : Set Ω) ×ˢ (Iic T ×ˢ B) from
      fun h => hx h.2), indicator_of_notMem hx]

theorem IsAdaptedRandomMeasure.aemeasurable_girsanovBoxDensity [SFinite ν]
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hφ : Measurable φ) (hB : MeasurableSet B) :
    AEMeasurable (girsanovBoxDensity ξ ν φ T B) P := by
  have hJ : Measurable fun ω => ∫⁻ x in Iic T ×ˢ B, φ ((x.1, ω), x.2) ∂(nnvolume.prod ν) :=
    (hφ.comp (by fun_prop) : Measurable fun p : Ω × (ℝ≥0 × E) => φ ((p.2.1, p.1), p.2.2))
      |>.lintegral_prod_right'
  exact ((EReal.measurable_exp.comp_aemeasurable (measurable_coe_ennreal_ereal.comp_aemeasurable
    (hξ.aemeasurable_setLIntegral_comp (T := T) hφ hB measurable_toENNReal_log_max))).mul
    (measurable_coe_nnreal_ennreal.comp_aemeasurable (ENNReal.measurable_expNeg.comp_aemeasurable
      (hξ.aemeasurable_setLIntegral_comp (T := T) hφ hB measurable_toENNReal_neg_log_min)))).mul
    (aemeasurable_const.mul (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp hJ)).aemeasurable)

/-- `girsanovBoxDensity` depends only on the slice `φ((·, ω), ·)`. -/
theorem girsanovBoxDensity_congr {φ' : (ℝ≥0 × Ω) × E → ℝ≥0∞} {ω : Ω}
    (h : ∀ x : ℝ≥0 × E, φ ((x.1, ω), x.2) = φ' ((x.1, ω), x.2)) :
    girsanovBoxDensity ξ ν φ T B ω = girsanovBoxDensity ξ ν φ' T B ω := by
  simp only [girsanovBoxDensity, h]

/-- A predictable version of the left count of the box,
`G(s, ω) = ξ(ω)([0, s) × E ∩ [0, T] × B)`. -/
private theorem exists_predictable_leftCount (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hB : MeasurableSet B) :
    ∃ G : ℝ≥0 × Ω → ℝ≥0∞, Measurable[ℱ.predictable] G ∧
      ∀ᵐ ω ∂P, ∀ s, G (s, ω) = ξ ω ((Iio s ×ˢ univ) ∩ (Iic T ×ˢ B)) := by
  have hbox' := measurableSet_predictable_box ℱ T hB (Ω := Ω)
  obtain ⟨G, hG, hae⟩ := hξ.exists_predictable_leftIntegral
    ((@measurable_one ℝ≥0∞ _ _ (ℱ.predictable.prod inferInstance) _).indicator hbox')
  refine ⟨G, hG, hae.mono fun ω hω s => ?_⟩
  rw [hω s]
  change ∫⁻ x in Iio s ×ˢ univ, (Iic T ×ˢ B).indicator 1 x ∂ξ ω = _
  rw [lintegral_indicator_one (measurableSet_Iic.prod hB),
    Measure.restrict_apply (measurableSet_Iic.prod hB), inter_comm]

/-- The expectation step of `lintegral_girsanovBoxDensity_stopped`: if, almost surely,
`D + ∫ H₁ dξ + ∫ H₂ dλ = 1 + ∫ H₂ dξ + ∫ H₁ dλ` for two predictable integrands `H₁`, `H₂`
supported in `[0, T] × E` and bounded by constants on a set `R` of finite `λ`-measure, then
`E D = 1`. -/
private theorem lintegral_eq_one_of_ae_add_eq [IsProbabilityMeasure P] [SFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) {S : Set ((ℝ≥0 × Ω) × E)}
    (hS : MeasurableSet[ℱ.predictable.prod inferInstance] S) (hST : ∀ y ∈ S, y.1.1 ≤ T)
    {R : Set (ℝ≥0 × E)} (hR : MeasurableSet R) (hRfin : (nnvolume.prod ν) R ≠ ∞)
    {D : Ω → ℝ≥0∞} {K₁ K₂ : (ℝ≥0 × Ω) × E → ℝ≥0∞}
    (hK₁ : Measurable[ℱ.predictable.prod inferInstance] K₁)
    (hK₂ : Measurable[ℱ.predictable.prod inferInstance] K₂) {C₁ C₂ : ℝ≥0∞} (hC₁ : C₁ ≠ ∞)
    (hC₂ : C₂ ≠ ∞)
    (hgood : ∀ᵐ ω ∂P,
      (D ω + ∫⁻ x, S.indicator K₁ ((x.1, ω), x.2) ∂ξ ω +
          ∫⁻ x, S.indicator K₂ ((x.1, ω), x.2) ∂(nnvolume.prod ν) =
        1 + ∫⁻ x, S.indicator K₂ ((x.1, ω), x.2) ∂ξ ω +
          ∫⁻ x, S.indicator K₁ ((x.1, ω), x.2) ∂(nnvolume.prod ν)) ∧
      (∀ x, S.indicator K₁ ((x.1, ω), x.2) ≤ R.indicator (fun _ => C₁) x) ∧
      (∀ x, S.indicator K₂ ((x.1, ω), x.2) ≤ R.indicator (fun _ => C₂) x)) :
    ∫⁻ ω, D ω ∂P = 1 := by
  have hle := predictable_prod_le (E := E) ℱ
  have hξI : ∀ {H : (ℝ≥0 × Ω) × E → ℝ≥0∞}, Measurable[ℱ.predictable.prod inferInstance] H →
      AEMeasurable (fun ω => ∫⁻ x, H ((x.1, ω), x.2) ∂ξ ω) P := fun {H} hH =>
    hξ.aemeasurable_lintegral (f := fun p : Ω × (ℝ≥0 × E) => H ((p.2.1, p.1), p.2.2))
      ((hH.mono hle le_rfl).comp (by fun_prop))
  have hlamI : ∀ {H : (ℝ≥0 × Ω) × E → ℝ≥0∞}, Measurable[ℱ.predictable.prod inferInstance] H →
      AEMeasurable (fun ω => ∫⁻ x, H ((x.1, ω), x.2) ∂(nnvolume.prod ν)) P := fun {H} hH =>
    ((hH.mono hle le_rfl).comp (by fun_prop : Measurable fun p : Ω × (ℝ≥0 × E) =>
      ((p.2.1, p.1), p.2.2))).lintegral_prod_right'.aemeasurable
  have hJ : ∀ {H : (ℝ≥0 × Ω) × E → ℝ≥0∞} {C : ℝ≥0∞}, C ≠ ∞ →
      (∀ᵐ ω ∂P, ∀ x, H ((x.1, ω), x.2) ≤ R.indicator (fun _ => C) x) →
      ∫⁻ ω, ∫⁻ x, H ((x.1, ω), x.2) ∂(nnvolume.prod ν) ∂P ≠ ∞ := by
    intro H C hC hHC
    refine ne_top_of_le_ne_top (b := C * (nnvolume.prod ν) R) (ENNReal.mul_ne_top hC hRfin) ?_
    calc ∫⁻ ω, ∫⁻ x, H ((x.1, ω), x.2) ∂(nnvolume.prod ν) ∂P ≤
        ∫⁻ _, C * (nnvolume.prod ν) R ∂P := lintegral_mono_ae (hHC.mono fun ω hω =>
          (lintegral_mono hω).trans_eq (lintegral_indicator_const hR _))
      _ = C * (nnvolume.prod ν) R := by rw [lintegral_const, measure_univ, mul_one]
  have key := lintegral_congr_ae (hgood.mono fun ω hω => hω.1)
  rw [lintegral_add_right' _ (hlamI (hK₂.indicator hS)),
    lintegral_add_right' _ (hξI (hK₁.indicator hS)),
    lintegral_add_right' _ (hlamI (hK₁.indicator hS)),
    lintegral_add_right' _ (hξI (hK₂.indicator hS)), lintegral_const, measure_univ, mul_one,
    h.lintegral_indicator_eq hψ₀ hS hST hK₁, h.lintegral_indicator_eq hψ₀ hS hST hK₂] at key
  refine (ENNReal.add_left_inj (ENNReal.add_ne_top.2 ⟨hJ hC₁ (hgood.mono fun ω hω => hω.2.1),
    hJ hC₂ (hgood.mono fun ω hω => hω.2.2)⟩)).1 ?_
  rw [← add_assoc, key]
  ring

/-- **The core**: the density of a bounded factor, stopped after the `k`-th point of the box,
has mean one. `G` is a predictable version of the left count of the box. -/
private theorem lintegral_girsanovBoxDensity_stopped [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued)
    (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1) (hB : MeasurableSet B) (hνB : ν B ≠ ∞)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) {G : ℝ≥0 × Ω → ℝ≥0∞}
    (hG : Measurable[ℱ.predictable] G)
    (hGeq : ∀ᵐ ω ∂P, ∀ s, G (s, ω) = ξ ω ((Iio s ×ˢ univ) ∩ (Iic T ×ˢ B))) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫⁻ ω, girsanovBoxDensity ξ ν (fun y => if G y.1 < k then min (φ y) k else 1) T B ω ∂P = 1 := by
  have hle := predictable_prod_le (E := E) ℱ
  set box := Iic T ×ˢ B with hboxdef
  have hbox : MeasurableSet box := measurableSet_Iic.prod hB
  set box' : Set ((ℝ≥0 × Ω) × E) := {y | y.1.1 ≤ T ∧ y.2 ∈ B} with hbox'def
  have hbox' := measurableSet_predictable_box ℱ T hB (Ω := Ω)
  set φk : (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun y => if G y.1 < k then min (φ y) k else 1 with hφkdef
  have hφk : Measurable[ℱ.predictable.prod inferInstance] φk :=
    Measurable.ite (measurableSet_lt (hG.comp measurable_fst) measurable_const)
      (hφ.min measurable_const) measurable_const
  have hk1 : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast hk
  have hφkK : ∀ y, φk y ≤ ((k : ℝ≥0) : ℝ≥0∞) := fun y => by
    simp only [hφkdef, ENNReal.coe_natCast]
    split_ifs
    · exact min_le_right _ _
    · exact hk1
  -- predictable versions of the left limit of the density
  set V₁ : (ℝ≥0 × Ω) × E → ℝ≥0∞ :=
    box'.indicator fun y => (ENNReal.log (max (φk y) 1)).toENNReal with hV₁def
  set V₂ : (ℝ≥0 × Ω) × E → ℝ≥0∞ :=
    box'.indicator fun y => (-ENNReal.log (min (φk y) 1)).toENNReal with hV₂def
  set V₃ : (ℝ≥0 × Ω) × E → ℝ≥0∞ := {y : (ℝ≥0 × Ω) × E | y.2 ∈ B}.indicator φk with hV₃def
  have hV₁ : Measurable[ℱ.predictable.prod inferInstance] V₁ :=
    (measurable_toENNReal_log_max.comp hφk).indicator hbox'
  have hV₂ : Measurable[ℱ.predictable.prod inferInstance] V₂ :=
    (measurable_toENNReal_neg_log_min.comp hφk).indicator hbox'
  have hV₃ : Measurable[ℱ.predictable.prod inferInstance] V₃ :=
    hφk.indicator ((@measurable_snd (ℝ≥0 × Ω) E ℱ.predictable _) hB)
  obtain ⟨G₁, hG₁, hae₁⟩ := hξ.exists_predictable_leftIntegral hV₁
  obtain ⟨G₂, hG₂, hae₂⟩ := hξ.exists_predictable_leftIntegral hV₂
  obtain ⟨G₃, hG₃, hae₃⟩ := exists_predictable_setLIntegral_prod (P := P) (ν := ν) hV₃
  set W : ℝ≥0 × Ω → ℝ≥0∞ := fun p => EReal.exp ((G₁ p : ℝ≥0∞) : EReal) *
    ENNReal.expNeg (G₂ p) * (EReal.exp (((p.1 : ℝ≥0∞) * ν B : ℝ≥0∞) : EReal) *
      ENNReal.expNeg (G₃ p)) with hWdef
  have hW : Measurable[ℱ.predictable] W := by
    have hp1 : Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω => ((p.1 : ℝ≥0∞) * ν B : ℝ≥0∞) :=
      (measurable_coe_nnreal_ennreal.comp (measurable_fst_predictable_nnreal ℱ)).mul_const _
    refine Measurable.mul (Measurable.mul ?_ ?_) (Measurable.mul ?_ ?_)
    · exact EReal.measurable_exp.comp (measurable_coe_ennreal_ereal.comp hG₁)
    · exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hG₂)
    · exact EReal.measurable_exp.comp (measurable_coe_ennreal_ereal.comp hp1)
    · exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hG₃)
  set H₁ : (ℝ≥0 × Ω) × E → ℝ≥0∞ := box'.indicator fun y => W y.1 with hH₁def
  set H₂ : (ℝ≥0 × Ω) × E → ℝ≥0∞ := box'.indicator fun y => W y.1 * φk y with hH₂def
  have hW1 : Measurable[ℱ.predictable.prod inferInstance] fun y : (ℝ≥0 × Ω) × E => W y.1 :=
    hW.comp measurable_fst
  have hH₁ : Measurable[ℱ.predictable.prod inferInstance] H₁ := hW1.indicator hbox'
  have hH₂ : Measurable[ℱ.predictable.prod inferInstance] H₂ := (hW1.mul hφk).indicator hbox'
  -- the bound of the left limit on the box
  set Ck : ℝ≥0∞ := EReal.exp (((k : ℝ≥0∞) * (ENNReal.log (max (k : ℝ≥0∞) 1)).toENNReal :
    ℝ≥0∞) : EReal) * EReal.exp ((((T : ℝ≥0∞) * ν B : ℝ≥0∞)) : EReal) with hCk
  have hCk_ne : Ck ≠ ∞ := by
    refine ENNReal.mul_ne_top ?_ ?_ <;>
      rw [Ne, EReal.exp_eq_top_iff, EReal.coe_ennreal_eq_top_iff]
    · refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) ?_
      rw [Ne, EReal.toENNReal_eq_top_iff, ENNReal.log_eq_top_iff]
      exact (max_lt (ENNReal.natCast_lt_top k) ENNReal.one_lt_top).ne
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB
  have hgood : ∀ᵐ ω ∂P,
      (girsanovBoxDensity ξ ν φk T B ω + ∫⁻ x, H₁ ((x.1, ω), x.2) ∂ξ ω +
          ∫⁻ x, H₂ ((x.1, ω), x.2) ∂(nnvolume.prod ν) =
        1 + ∫⁻ x, H₂ ((x.1, ω), x.2) ∂ξ ω + ∫⁻ x, H₁ ((x.1, ω), x.2) ∂(nnvolume.prod ν)) ∧
      (∀ x, H₁ ((x.1, ω), x.2) ≤ box.indicator (fun _ => Ck) x) ∧
      (∀ x, H₂ ((x.1, ω), x.2) ≤ box.indicator (fun _ => Ck * k) x) := by
    filter_upwards [h.ae_measure_box_ne_top hψ₀ hB hνB, ae_measure_zero_prod_eq_zero h hψ₀,
      hint, hs, hGeq, hae₁, hae₂, hae₃] with ω hfin h0 hiω hsω hGω h₁ω h₂ω h₃ω
    set ρ := (ξ ω).restrict box with hρdef
    have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.2 hfin
    have : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.2 hνB
    set f : ℝ≥0 × E → ℝ≥0∞ := fun x => φk ((x.1, ω), x.2) with hfdef
    have hf : Measurable f := (hφk.mono hle le_rfl).comp (by fun_prop)
    have hρi : ρ.IsIntegerValued := hiω.restrict
    have hρs : ∀ t, ρ ({t} ×ˢ univ) ≤ 1 := fun t => (Measure.restrict_apply_le _ _).trans (hsω t)
    have hcount : ∀ s, G (s, ω) = ρ (Iio s ×ˢ univ) := fun s => by
      rw [hGω s, hρdef, Measure.restrict_apply (measurableSet_Iio.prod MeasurableSet.univ)]
    have hrestr : ∀ (S : Set (ℝ≥0 × E)) (g : ℝ≥0 × E → ℝ≥0∞), MeasurableSet S →
        ∫⁻ x, g x ∂(ρ.restrict S) = ∫⁻ x in S, box.indicator g x ∂ξ ω := by
      intro S g hS
      rw [hρdef, Measure.restrict_comm hS, lintegral_indicator hbox]
    have hνB' : nnvolume.prod (ν.restrict B) = (nnvolume.prod ν).restrict (univ ×ˢ B) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hZL : ∀ s, zLeft ρ (ν.restrict B) f s = W (s, ω) := by
      intro s
      have e1 : ∫⁻ x, (ENNReal.log (max (f x) 1)).toENNReal ∂ρ.restrict (Iio s ×ˢ univ) =
          G₁ (s, ω) := by
        rw [h₁ω s, hrestr _ _ (measurableSet_Iio.prod MeasurableSet.univ)]
        rfl
      have e2 : ∫⁻ x, (-ENNReal.log (min (f x) 1)).toENNReal ∂ρ.restrict (Iio s ×ˢ univ) =
          G₂ (s, ω) := by
        rw [h₂ω s, hrestr _ _ (measurableSet_Iio.prod MeasurableSet.univ)]
        rfl
      have e3 : ∫⁻ x in Iic s ×ˢ univ, f x ∂(nnvolume.prod (ν.restrict B)) = G₃ (s, ω) := by
        rw [h₃ω s, hνB', Measure.restrict_comm (measurableSet_Iic.prod MeasurableSet.univ),
          ← lintegral_indicator (MeasurableSet.univ.prod hB)]
        refine lintegral_congr fun x => ?_
        simp only [indicator, hV₃def, hfdef]
        congr 1
        simp only [mem_prod, mem_univ, true_and, mem_ofPred_eq]
      have e4 : (nnvolume.prod (ν.restrict B)) (Iic s ×ˢ univ) = (s : ℝ≥0∞) * ν B := by
        rw [Measure.prod_prod, nnvolume_Iic, Measure.restrict_apply_univ]
      rw [zLeft, atomProduct, driftOn, e1, e2, e3, e4]
    have hρ0 : ρ (Iic 0 ×ˢ univ) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) zero_le
    have hZ0 : zRight ρ (ν.restrict B) f 0 = 1 := by
      have hl0 : (nnvolume.prod (ν.restrict B)) (Iic 0 ×ˢ univ) = 0 := by
        rw [Measure.prod_prod, nnvolume_Iic, ENNReal.coe_zero, zero_mul]
      rw [zRight, Measure.restrict_eq_zero.2 hρ0, atomProduct_zero, one_mul, driftOn, hl0,
        setLIntegral_measure_zero _ _ hl0]
      simp
    have hρIoc : ρ.restrict (Ioc 0 T ×ˢ univ) = ρ := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      have hc : ρ boxᶜ = 0 := by
        rw [hρdef, Measure.restrict_apply hbox.compl, compl_inter_self, measure_empty]
      refine measure_mono_null (t := Iic 0 ×ˢ univ ∪ boxᶜ) (fun x hx => ?_)
        (measure_union_null hρ0 hc)
      by_cases hxb : x ∈ box
      · refine Or.inl ⟨?_, mem_univ _⟩
        by_contra hx0
        exact hx ⟨⟨lt_of_not_ge hx0, hxb.1⟩, mem_univ _⟩
      · exact Or.inr hxb
    have hlamIoc : (nnvolume.prod (ν.restrict B)).restrict (Ioc 0 T ×ˢ univ) =
        (nnvolume.prod ν).restrict box := by
      have hIic : Iic T = Icc 0 T := by ext; simp
      rw [← Measure.prod_restrict, Measure.restrict_univ, hboxdef, ← Measure.prod_restrict,
        Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := nnvolume) (a := 0) (b := T)), hIic]
    have hw : ∀ u, wRight ρ (ν.restrict B) 1 (fun _ => 0) (fun _ => 0) u ≠ ∞ := fun u => by
      simp [wRight]
    have hPF := productFormula (ν' := ν.restrict B) (α := fun _ => 0) (β := fun _ => 0) hρi hρs hf
      (K := (k : ℝ≥0)) (fun x => hφkK _) measurable_const measurable_const (c := 0)
      (fun _ => by simp) hw (zero_le : (0 : ℝ≥0) ≤ T)
    unfold ProductFormula at hPF
    simp only [wRight, wLeft, lintegral_zero, add_zero, mul_one, mul_zero] at hPF
    have hZT : zRight ρ (ν.restrict B) f T = girsanovBoxDensity ξ ν φk T B ω :=
      (girsanovBoxDensity_eq_zRight ω).symm
    rw [hρIoc, hlamIoc, hZ0, hZT] at hPF
    simp only [hZL] at hPF
    have hI : ∀ g : ℝ≥0 × E → ℝ≥0∞, ∫⁻ x, g x ∂ρ = ∫⁻ x, box.indicator g x ∂ξ ω := fun g => by
      rw [hρdef, lintegral_indicator hbox]
    have hJ : ∀ g : ℝ≥0 × E → ℝ≥0∞, ∫⁻ x in box, g x ∂(nnvolume.prod ν) =
        ∫⁻ x, box.indicator g x ∂(nnvolume.prod ν) := fun g => (lintegral_indicator hbox _).symm
    have hfstop : ∀ x, f x ≠ 1 → ρ (Iio x.1 ×ˢ univ) < k := by
      intro x hx
      rw [← hcount]
      by_contra hG'
      exact hx (by simp [hfdef, hφkdef, hG'])
    have hfk : ∀ x, f x ≤ max (k : ℝ≥0∞) 1 := fun x =>
      (hφkK _).trans (by rw [ENNReal.coe_natCast]; exact le_max_left _ _)
    have hZb : ∀ s, s ≤ T → zLeft ρ (ν.restrict B) f s ≤ Ck := by
      intro s hsT
      rw [zLeft]
      refine mul_le_mul' (atomProduct_le_of_stopped hρi hρs Measure.restrict_le_self hfstop hfk)
        ?_
      have e4 : (nnvolume.prod (ν.restrict B)) (Iic s ×ˢ univ) = (s : ℝ≥0∞) * ν B := by
        rw [Measure.prod_prod, nnvolume_Iic, Measure.restrict_apply_univ]
      rw [driftOn, e4]
      calc _ ≤ EReal.exp ((((s : ℝ≥0∞) * ν B : ℝ≥0∞)) : EReal) * 1 := by
            gcongr
            exact ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
        _ ≤ _ := by
            rw [mul_one]
            exact EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2 (by gcongr))
    refine ⟨?_, fun x => ?_, fun x => ?_⟩
    · rw [hI, hI, hJ, hJ] at hPF
      exact hPF
    · by_cases hx : x ∈ box
      · rw [indicator_of_mem hx]
        change box'.indicator (fun y => W y.1) ((x.1, ω), x.2) ≤ Ck
        rw [indicator_of_mem (show ((x.1, ω), x.2) ∈ box' from hx), ← hZL]
        exact hZb _ hx.1
      · rw [indicator_of_notMem hx]
        change box'.indicator (fun y => W y.1) ((x.1, ω), x.2) ≤ 0
        rw [indicator_of_notMem (show ((x.1, ω), x.2) ∉ box' from hx)]
    · by_cases hx : x ∈ box
      · rw [indicator_of_mem hx]
        change box'.indicator (fun y => W y.1 * φk y) ((x.1, ω), x.2) ≤ Ck * k
        rw [indicator_of_mem (show ((x.1, ω), x.2) ∈ box' from hx), ← hZL]
        exact mul_le_mul' (hZb _ hx.1) ((hφkK _).trans (by rw [ENNReal.coe_natCast]))
      · rw [indicator_of_notMem hx]
        change box'.indicator (fun y => W y.1 * φk y) ((x.1, ω), x.2) ≤ 0
        rw [indicator_of_notMem (show ((x.1, ω), x.2) ∉ box' from hx)]
  have hboxfin : (nnvolume.prod ν) box ≠ ∞ := by
    rw [hboxdef, Measure.prod_prod, nnvolume_Iic]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB
  exact lintegral_eq_one_of_ae_add_eq h hψ₀ hξ hbox' (fun y hy => hy.1) hbox hboxfin hW1
    (hW1.mul hφk) hCk_ne (ENNReal.mul_ne_top hCk_ne (ENNReal.natCast_ne_top k)) hgood

/-- The stopped truncations of `φ` agree with `min φ (j + 1)` once `j + 1` exceeds the number of
points in the box. -/
private theorem ae_eventually_girsanovBoxDensity_stopped_eq [IsProbabilityMeasure P] [SFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hB : MeasurableSet B) (hνB : ν B ≠ ∞) {G : ℝ≥0 × Ω → ℝ≥0∞}
    (hGeq : ∀ᵐ ω ∂P, ∀ s, G (s, ω) = ξ ω ((Iio s ×ˢ univ) ∩ (Iic T ×ˢ B))) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop,
      girsanovBoxDensity ξ ν (fun y => if G y.1 < ((j + 1 : ℕ) : ℝ≥0∞) then
          min (φ y) ((j + 1 : ℕ) : ℝ≥0∞) else 1) T B ω =
        girsanovBoxDensity ξ ν (fun y => min (φ y) ((j : ℝ≥0∞) + 1)) T B ω := by
  filter_upwards [h.ae_measure_box_ne_top hψ₀ hB hνB, hGeq] with ω hfin hGω
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hfin
  filter_upwards [eventually_ge_atTop N] with j hj
  refine girsanovBoxDensity_congr fun x => ?_
  have hlt : G (x.1, ω) < ((j + 1 : ℕ) : ℝ≥0∞) := by
    rw [hGω]
    refine (measure_mono inter_subset_right).trans_lt (hN.trans_le ?_)
    exact_mod_cast hj.trans (Nat.le_succ j)
  have hlt' : G (x.1, ω) < (j : ℝ≥0∞) + 1 := by exact_mod_cast hlt
  simp only [Nat.cast_add, Nat.cast_one, hlt', ite_true]

/-- **The density on a box, `E L ≤ 1`** (the supermartingale property of a positive local
martingale): for a random measure with intensity
`1` on `[0, T] × E`, almost surely integer-valued with at most one point at each time, and every
predictable factor `φ ≥ 0` (unbounded, possibly `0` or `∞`), the density on the box
`[0, T] × B`, `ν(B) < ∞`, has mean at most one. -/
theorem HasRandomMeasureIntensity.lintegral_girsanovBoxDensity_le [IsProbabilityMeasure P]
    [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hB : MeasurableSet B) (hνB : ν B ≠ ∞)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) :
    ∫⁻ ω, girsanovBoxDensity ξ ν φ T B ω ∂P ≤ 1 := by
  have hle := predictable_prod_le (E := E) ℱ
  obtain ⟨G, hG, hGeq⟩ := exists_predictable_leftCount (T := T) hξ hB
  set Z : ℕ → Ω → ℝ≥0∞ := fun j => girsanovBoxDensity ξ ν (fun y => if G y.1 < ((j + 1 : ℕ) : ℝ≥0∞)
    then min (φ y) ((j + 1 : ℕ) : ℝ≥0∞) else 1) T B with hZ
  have hZ1 : ∀ j, ∫⁻ ω, Z j ω ∂P = 1 := fun j =>
    lintegral_girsanovBoxDensity_stopped h hψ₀ hξ hint hs hB hνB hφ hG hGeq (Nat.le_add_left 1 j)
  have hZm : ∀ j, AEMeasurable (Z j) P := fun j =>
    hξ.aemeasurable_girsanovBoxDensity ((Measurable.ite (measurableSet_lt (hG.comp measurable_fst)
      measurable_const) (hφ.min measurable_const) measurable_const).mono hle le_rfl) hB
  have hlim : ∀ᵐ ω ∂P, girsanovBoxDensity ξ ν φ T B ω ≤ liminf (fun j => Z j ω) atTop := by
    filter_upwards [ae_eventually_girsanovBoxDensity_stopped_eq (φ := φ) h hψ₀ hB hνB hGeq]
      with ω hω
    set f : ℝ≥0 × E → ℝ≥0∞ := fun x => φ ((x.1, ω), x.2) with hf
    have hfm : Measurable f := (hφ.mono hle le_rfl).comp (by fun_prop)
    set c := EReal.exp (((nnvolume.prod ν) (Iic T ×ˢ B) : ℝ≥0∞) : EReal)
    set D := (ENNReal.expNeg (∫⁻ x in Iic T ×ˢ B, f x ∂(nnvolume.prod ν)) : ℝ≥0∞)
    have hcD : c * D ≠ ∞ := by
      refine ENNReal.mul_ne_top ?_ ENNReal.coe_ne_top
      rw [Ne, EReal.exp_eq_top_iff, EReal.coe_ennreal_eq_top_iff, Measure.prod_prod,
        nnvolume_Iic]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB
    have htend := ENNReal.Tendsto.mul_const (tendsto_atomProduct_min
      ((ξ ω).restrict (Iic T ×ˢ B)) hfm) (Or.inr hcD)
    change atomProduct ((ξ ω).restrict (Iic T ×ˢ B)) f * (c * D) ≤ _
    rw [← htend.liminf_eq]
    refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hω] with j hj
    rw [hZ]
    dsimp only
    rw [hj]
    unfold girsanovBoxDensity
    gcongr
    exact ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg (lintegral_mono fun x => min_le_left _ _))
  calc ∫⁻ ω, girsanovBoxDensity ξ ν φ T B ω ∂P ≤ ∫⁻ ω, liminf (fun j => Z j ω) atTop ∂P :=
        lintegral_mono_ae hlim
    _ ≤ liminf (fun j => ∫⁻ ω, Z j ω ∂P) atTop := lintegral_liminf_le' hZm
    _ = 1 := by simp only [hZ1, liminf_const]

/-- The domination and the convergence of the stopped truncations, under
`∫_{[0, T] × B} |φ - 1| dλ ≤ C` almost surely. -/
private theorem stopped_dominated [IsProbabilityMeasure P] [SigmaFinite ν]
    (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀) (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1)
    (hξ : IsAdaptedRandomMeasure P ℱ ξ) (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued)
    (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1) (hB : MeasurableSet B) (hνB : ν B ≠ ∞)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hφC : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ B, ((φ ((x.1, ω), x.2) - 1) + (1 - φ ((x.1, ω), x.2)))
      ∂(nnvolume.prod ν) ≤ C) {G : ℝ≥0 × Ω → ℝ≥0∞}
    (hGeq : ∀ᵐ ω ∂P, ∀ s, G (s, ω) = ξ ω ((Iio s ×ˢ univ) ∩ (Iic T ×ˢ B))) :
    ∃ g : Ω → ℝ≥0∞, ∫⁻ ω, g ω ∂P ≠ ∞ ∧
      (∀ j : ℕ, ∀ ω, girsanovBoxDensity ξ ν (fun y => if G y.1 < ((j + 1 : ℕ) : ℝ≥0∞) then
        min (φ y) ((j + 1 : ℕ) : ℝ≥0∞) else 1) T B ω ≤ g ω) ∧
      (∀ ω, girsanovBoxDensity ξ ν φ T B ω ≤ g ω) ∧
      ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => girsanovBoxDensity ξ ν (fun y => if G y.1 <
        ((j + 1 : ℕ) : ℝ≥0∞) then min (φ y) ((j + 1 : ℕ) : ℝ≥0∞) else 1) T B ω) atTop
        (𝓝 (girsanovBoxDensity ξ ν φ T B ω)) := by
  have hle := predictable_prod_le (E := E) ℱ
  set box := Iic T ×ˢ B with hboxdef
  set c := EReal.exp (((nnvolume.prod ν) box : ℝ≥0∞) : EReal) with hc
  have hlambox : (nnvolume.prod ν) box ≠ ∞ := by
    rw [hboxdef, Measure.prod_prod, nnvolume_Iic]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB
  have hc_ne : c ≠ ∞ := by
    rw [hc, Ne, EReal.exp_eq_top_iff, EReal.coe_ennreal_eq_top_iff]; exact hlambox
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, EReal.exp_eq_zero_iff]; exact EReal.coe_ennreal_ne_bot _
  set g : Ω → ℝ≥0∞ := fun ω =>
    atomProduct ((ξ ω).restrict box) (fun x => max (φ ((x.1, ω), x.2)) 1) * c with hg
  -- the integral of `max φ 1` on the box
  have hmax : ∀ᵐ ω ∂P, ∫⁻ x in box, max (φ ((x.1, ω), x.2)) 1 ∂(nnvolume.prod ν) ≤
      (nnvolume.prod ν) box + C := by
    filter_upwards [hφC] with ω hω
    calc ∫⁻ x in box, max (φ ((x.1, ω), x.2)) 1 ∂(nnvolume.prod ν) ≤
        ∫⁻ x in box, (1 + ((φ ((x.1, ω), x.2) - 1) + (1 - φ ((x.1, ω), x.2))))
          ∂(nnvolume.prod ν) := by
          refine lintegral_mono fun x => ?_
          rcases le_total (φ ((x.1, ω), x.2)) 1 with hx | hx
          · rw [max_eq_right hx]; exact le_self_add
          · rw [max_eq_left hx, ← add_assoc, add_tsub_cancel_of_le hx]
            exact le_self_add
      _ = (nnvolume.prod ν) box + ∫⁻ x in box, ((φ ((x.1, ω), x.2) - 1) +
            (1 - φ ((x.1, ω), x.2))) ∂(nnvolume.prod ν) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
      _ ≤ _ := by gcongr
  set δ : ℝ≥0∞ := (ENNReal.expNeg ((nnvolume.prod ν) box + C) : ℝ≥0∞) with hδ
  have hδ0 : δ ≠ 0 := by
    rw [hδ, ENNReal.coe_ne_zero, Ne, ENNReal.expNeg_eq_zero_iff]
    exact ENNReal.add_ne_top.2 ⟨hlambox, hC⟩
  have hφmax : Measurable[ℱ.predictable.prod inferInstance] fun y => max (φ y) 1 :=
    hφ.max measurable_const
  have hA := h.lintegral_girsanovBoxDensity_le hψ₀ hξ hint hs hB hνB hφmax
  have hgfin : ∫⁻ ω, g ω ∂P ≠ ∞ := by
    have hgδ : ∫⁻ ω, g ω * δ ∂P ≤ 1 := by
      refine (lintegral_mono_ae (hmax.mono fun ω hω => ?_)).trans hA
      change _ ≤ atomProduct ((ξ ω).restrict box) (fun x => max (φ ((x.1, ω), x.2)) 1) *
        (c * ENNReal.expNeg (∫⁻ x in box, max (φ ((x.1, ω), x.2)) 1 ∂(nnvolume.prod ν)))
      rw [hg, mul_assoc]
      gcongr
      exact ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg hω)
    rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top] at hgδ
    intro htop
    rw [htop, ENNReal.top_mul hδ0] at hgδ
    exact absurd hgδ (by simp)
  refine ⟨g, hgfin, fun j ω => ?_, fun ω => ?_, ?_⟩
  · change atomProduct _ _ * (c * _) ≤ _
    refine mul_le_mul' (atomProduct_mono _ fun x => ?_) ?_
    · dsimp only
      split_ifs
      · exact (min_le_left _ _).trans (le_max_left _ _)
      · exact le_max_right _ _
    · calc c * _ ≤ c * 1 := by
            gcongr
            exact ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
        _ = c := mul_one c
  · change atomProduct _ _ * (c * _) ≤ _
    refine mul_le_mul' (atomProduct_mono _ fun x => le_max_left _ _) ?_
    calc c * _ ≤ c * 1 := by
          gcongr
          exact ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
      _ = c := mul_one c
  · filter_upwards [ae_eventually_girsanovBoxDensity_stopped_eq (φ := φ) h hψ₀ hB hνB hGeq, hmax]
      with ω hω hmω
    refine Tendsto.congr' (EventuallyEq.symm hω) ?_
    set f : ℝ≥0 × E → ℝ≥0∞ := fun x => φ ((x.1, ω), x.2) with hf
    have hfm : Measurable f := (hφ.mono hle le_rfl).comp (by fun_prop)
    have hfin : ∫⁻ x in box, f x ∂(nnvolume.prod ν) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hlambox, hC⟩)
        ((lintegral_mono fun x => le_max_left _ _).trans hmω)
    have hD := tendsto_expNeg_lintegral_min ((nnvolume.prod ν).restrict box) hfm
    have hA := tendsto_atomProduct_min ((ξ ω).restrict box) hfm
    have hD0 : (ENNReal.expNeg (∫⁻ x in box, f x ∂(nnvolume.prod ν)) : ℝ≥0∞) ≠ 0 := by
      rw [ENNReal.coe_ne_zero, Ne, ENNReal.expNeg_eq_zero_iff]; exact hfin
    exact ENNReal.Tendsto.mul hA (Or.inr (ENNReal.mul_ne_top hc_ne ENNReal.coe_ne_top))
      (ENNReal.Tendsto.const_mul hD (Or.inr hc_ne)) (Or.inl (mul_ne_zero hc0 hD0))

/-- **The density on a box, `E L = 1`**: under the hypotheses of
`HasRandomMeasureIntensity.lintegral_girsanovBoxDensity_le`, if moreover
`∫_{[0, T] × B} |φ - 1| dλ ≤ C` almost surely, the density on the box has mean one. The factor
need not be bounded: the proof stops it after `k` points and truncates it at `k`, and passes to
the limit by dominated convergence, with the bound `e^{λ([0, T] × B)} ∏ max(φ, 1)`, integrable by
the first part. -/
theorem HasRandomMeasureIntensity.lintegral_girsanovBoxDensity_eq_one [IsProbabilityMeasure P]
    [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hB : MeasurableSet B) (hνB : ν B ≠ ∞)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hφC : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ B, ((φ ((x.1, ω), x.2) - 1) + (1 - φ ((x.1, ω), x.2)))
      ∂(nnvolume.prod ν) ≤ C) :
    ∫⁻ ω, girsanovBoxDensity ξ ν φ T B ω ∂P = 1 := by
  have hle := predictable_prod_le (E := E) ℱ
  obtain ⟨G, hG, hGeq⟩ := exists_predictable_leftCount (T := T) hξ hB
  obtain ⟨g, hgfin, hbound, -, hlim⟩ :=
    stopped_dominated h hψ₀ hξ hint hs hB hνB hφ hC hφC hGeq
  have hZm : ∀ j : ℕ, AEMeasurable (girsanovBoxDensity ξ ν (fun y => if G y.1 <
      ((j + 1 : ℕ) : ℝ≥0∞) then min (φ y) ((j + 1 : ℕ) : ℝ≥0∞) else 1) T B) P := fun j =>
    hξ.aemeasurable_girsanovBoxDensity ((Measurable.ite (measurableSet_lt (hG.comp measurable_fst)
      measurable_const) (hφ.min measurable_const) measurable_const).mono hle le_rfl) hB
  have hT := tendsto_lintegral_of_dominated_convergence' g hZm
    (fun j => ae_of_all _ (hbound j)) hgfin hlim
  simp only [fun j : ℕ => lintegral_girsanovBoxDensity_stopped h hψ₀ hξ hint hs hB hνB hφ hG hGeq
    (Nat.le_add_left 1 j)] at hT
  exact (tendsto_nhds_unique tendsto_const_nhds hT).symm

/-! ### Infinite activity: the limit over boxes when `∫ |φ - 1| dλ` is bounded -/

/-- `exp(m) e^{-m} = 1` at a finite `m`. -/
theorem exp_coe_mul_expNeg {m : ℝ≥0∞} (hm : m ≠ ∞) :
    EReal.exp ((m : ℝ≥0∞) : EReal) * (ENNReal.expNeg m : ℝ≥0∞) = 1 := by
  lift m to ℝ≥0 using hm
  rw [ENNReal.expNeg_coe, EReal.coe_nnreal_eq_coe_real, EReal.exp_coe]
  change ENNReal.ofReal _ * ENNReal.ofReal _ = 1
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

/-- **The density of the horizon** `[0, T] × E` in the absolutely summable case:
`∏_{atoms of ξ(ω) in [0, T] × E} φ · exp ∫_{[0, T] × E} (1 - φ) dλ`, the formula
`exp(∫ log φ dN + ∫ (1 - φ) dλ)`, with `∫ (1 - φ) dλ` written
`∫ (1 - φ)⁺ dλ - ∫ (φ - 1)⁺ dλ`. -/
noncomputable def girsanovHorizonDensity (ξ : Ω → Measure (ℝ≥0 × E)) (ν : Measure E)
    (φ : (ℝ≥0 × Ω) × E → ℝ≥0∞) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  atomProduct ((ξ ω).restrict (Iic T ×ˢ univ)) (fun x => φ ((x.1, ω), x.2)) *
    (EReal.exp ((∫⁻ x in Iic T ×ˢ univ, (1 - φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) : ℝ≥0∞) :
      EReal) * ENNReal.expNeg (∫⁻ x in Iic T ×ˢ univ, (φ ((x.1, ω), x.2) - 1) ∂(nnvolume.prod ν)))

/-- On a box of finite `λ`-measure, the drift of the density is
`exp ∫ (1 - φ)⁺ dλ · e^{-∫ (φ - 1)⁺ dλ}`. -/
theorem girsanovBoxDensity_eq_mul [SFinite ν] (hνB : ν B ≠ ∞)
    (hφ : Measurable φ) (ω : Ω) :
    girsanovBoxDensity ξ ν φ T B ω =
      atomProduct ((ξ ω).restrict (Iic T ×ˢ B)) (fun x => φ ((x.1, ω), x.2)) *
        (EReal.exp ((∫⁻ x in Iic T ×ˢ B, (1 - φ ((x.1, ω), x.2)) ∂(nnvolume.prod ν) : ℝ≥0∞) :
          EReal) * ENNReal.expNeg (∫⁻ x in Iic T ×ˢ B, (φ ((x.1, ω), x.2) - 1)
            ∂(nnvolume.prod ν))) := by
  set f : ℝ≥0 × E → ℝ≥0∞ := fun x => φ ((x.1, ω), x.2)
  have hf : Measurable f := hφ.comp (by fun_prop)
  set μ := (nnvolume.prod ν).restrict (Iic T ×ˢ B)
  have hμ : μ univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ, Measure.prod_prod, nnvolume_Iic]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hνB
  have hm : ∫⁻ x, min (f x) 1 ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hμ ((lintegral_mono fun x => min_le_right _ _).trans_eq (by simp))
  have e1 : (nnvolume.prod ν) (Iic T ×ˢ B) = ∫⁻ x, min (f x) 1 ∂μ + ∫⁻ x, (1 - f x) ∂μ := by
    rw [← lintegral_add_left (hf.min measurable_const),
      ← Measure.restrict_apply_univ (s := Iic T ×ˢ B),
      ← lintegral_one]
    refine lintegral_congr fun x => ?_
    rcases le_total (f x) 1 with hx | hx
    · rw [min_eq_left hx, add_tsub_cancel_of_le hx]
    · rw [min_eq_right hx, tsub_eq_zero_of_le hx, add_zero]
  have e2 : ∫⁻ x, f x ∂μ = ∫⁻ x, min (f x) 1 ∂μ + ∫⁻ x, (f x - 1) ∂μ := by
    rw [← lintegral_add_left (hf.min measurable_const)]
    refine lintegral_congr fun x => ?_
    rcases le_total (f x) 1 with hx | hx
    · rw [min_eq_left hx, tsub_eq_zero_of_le hx, add_zero]
    · rw [min_eq_right hx, add_tsub_cancel_of_le hx]
  rw [girsanovBoxDensity, e1]
  change _ * (_ * (ENNReal.expNeg (∫⁻ x, f x ∂μ) : ℝ≥0∞)) = _ * (_ * (ENNReal.expNeg
    (∫⁻ x, (f x - 1) ∂μ) : ℝ≥0∞))
  rw [e2, EReal.coe_ennreal_add, EReal.exp_add, ENNReal.expNeg_add, ENNReal.coe_mul]
  calc _ = atomProduct ((ξ ω).restrict (Iic T ×ˢ B)) f *
        ((EReal.exp ((∫⁻ x, min (f x) 1 ∂μ : ℝ≥0∞) : EReal) *
          (ENNReal.expNeg (∫⁻ x, min (f x) 1 ∂μ) : ℝ≥0∞)) *
        (EReal.exp ((∫⁻ x, (1 - f x) ∂μ : ℝ≥0∞) : EReal) *
          (ENNReal.expNeg (∫⁻ x, (f x - 1) ∂μ) : ℝ≥0∞))) := by ring
    _ = _ := by rw [exp_coe_mul_expNeg hm, one_mul]

/-- Integrals over `[0, T] × Bₙ` increase to the integral over `[0, T] × E` for `Bₙ ↑ E`. -/
theorem tendsto_setLIntegral_Iic_prod (μ : Measure (ℝ≥0 × E)) {g : ℝ≥0 × E → ℝ≥0∞}
    (hg : Measurable g) {B : ℕ → Set E} (hBm : ∀ n, MeasurableSet (B n)) (hmono : Monotone B)
    (hU : ⋃ n, B n = univ) :
    Tendsto (fun n => ∫⁻ x in Iic T ×ˢ B n, g x ∂μ) atTop
      (𝓝 (∫⁻ x in Iic T ×ˢ univ, g x ∂μ)) := by
  simp_rw [← lintegral_indicator (measurableSet_Iic.prod (hBm _))]
  rw [← lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hg.indicator (measurableSet_Iic.prod (hBm n))).aemeasurable)
    (ae_of_all _ fun x i j hij => indicator_le_indicator_of_subset
      (prod_mono subset_rfl (hmono hij)) (fun _ => zero_le) x) (ae_of_all _ fun x => ?_)
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hU.symm ▸ mem_univ x.2 : x.2 ∈ ⋃ n, B n)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  by_cases hx : x.1 ≤ T
  · rw [indicator_of_mem (show x ∈ Iic T ×ˢ B m from ⟨hx, hmono hm hn⟩),
      indicator_of_mem (show x ∈ Iic T ×ˢ (univ : Set E) from ⟨hx, mem_univ _⟩)]
  · rw [indicator_of_notMem (fun (h : x ∈ Iic T ×ˢ B m) => hx h.1),
      indicator_of_notMem (fun (h : x ∈ Iic T ×ˢ (univ : Set E)) => hx h.1)]

/-- **The Girsanov density in infinite activity, the limit over boxes** (Jacod 1979, Proposition
3.71 for the `L¹` integral; no compensated limit is needed in this case): for a random measure with
intensity `1` on `[0, T] × E`, almost surely integer-valued with at most one point at each time, and
a predictable factor `φ ≥ 0` with `∫_{[0, T] × E} |φ - 1| dλ ≤ K` almost surely, the densities on
the boxes `[0, T] × Bₙ`, `Bₙ ↑ E`, `ν(Bₙ) < ∞`, converge in `L¹(P)` to the density of the horizon
(`girsanovHorizonDensity`), which has mean one. -/
theorem HasRandomMeasureIntensity.tendsto_girsanovBoxDensity [IsProbabilityMeasure P]
    [SigmaFinite ν] (h : HasRandomMeasureIntensity P ℱ ξ ν ψ₀)
    (hψ₀ : ∀ y, y.1.1 ≤ T → ψ₀ y = 1) (hξ : IsAdaptedRandomMeasure P ℱ ξ)
    (hint : ∀ᵐ ω ∂P, (ξ ω).IsIntegerValued) (hs : ∀ᵐ ω ∂P, ∀ t, ξ ω ({t} ×ˢ univ) ≤ 1)
    (hφ : Measurable[ℱ.predictable.prod inferInstance] φ) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, ((φ ((x.1, ω), x.2) - 1) + (1 - φ ((x.1, ω), x.2)))
      ∂(nnvolume.prod ν) ≤ K)
    {B : ℕ → Set E} (hBm : ∀ n, MeasurableSet (B n)) (hBf : ∀ n, ν (B n) ≠ ∞)
    (hmono : Monotone B) (hU : ⋃ n, B n = univ) :
    Tendsto (fun n => ∫⁻ ω, ((girsanovBoxDensity ξ ν φ T (B n) ω -
      girsanovHorizonDensity ξ ν φ T ω) +
      (girsanovHorizonDensity ξ ν φ T ω - girsanovBoxDensity ξ ν φ T (B n) ω)) ∂P) atTop (𝓝 0) ∧
      ∫⁻ ω, girsanovHorizonDensity ξ ν φ T ω ∂P = 1 := by
  have hle := predictable_prod_le (E := E) ℱ
  have hφm : Measurable φ := hφ.mono hle le_rfl
  set lam := nnvolume.prod ν with hlam
  set f : Ω → ℝ≥0 × E → ℝ≥0∞ := fun ω x => φ ((x.1, ω), x.2) with hfdef
  have hf : ∀ ω, Measurable (f ω) := fun ω => hφm.comp (by fun_prop)
  set lp : ℝ≥0∞ → ℝ≥0∞ := fun y => (ENNReal.log (max y 1)).toENNReal with hlp
  set ln : ℝ≥0∞ → ℝ≥0∞ := fun y => (-ENNReal.log (min y 1)).toENNReal with hln
  set aP : Set E → Ω → ℝ≥0∞ := fun S ω =>
    EReal.exp ((∫⁻ x in Iic T ×ˢ S, lp (f ω x) ∂ξ ω : ℝ≥0∞) : EReal) with haP
  set aN : Set E → Ω → ℝ≥0∞ := fun S ω =>
    (ENNReal.expNeg (∫⁻ x in Iic T ×ˢ S, ln (f ω x) ∂ξ ω) : ℝ≥0∞) with haN
  set cP : Set E → Ω → ℝ≥0∞ := fun S ω =>
    EReal.exp ((∫⁻ x in Iic T ×ˢ S, (1 - f ω x) ∂lam : ℝ≥0∞) : EReal) with hcP
  set dN : Set E → Ω → ℝ≥0∞ := fun S ω =>
    (ENNReal.expNeg (∫⁻ x in Iic T ×ˢ S, (f ω x - 1) ∂lam) : ℝ≥0∞) with hdN
  have hL : ∀ n ω, girsanovBoxDensity ξ ν φ T (B n) ω =
      aP (B n) ω * aN (B n) ω * (cP (B n) ω * dN (B n) ω) := fun n ω => by
    rw [girsanovBoxDensity_eq_mul (hBf n) hφm ω]
    rfl
  have hH : ∀ ω,
      girsanovHorizonDensity ξ ν φ T ω = aP univ ω * aN univ ω * (cP univ ω * dN univ ω) :=
    fun ω => rfl
  have hce : Continuous fun y : ℝ≥0∞ => EReal.exp (y : EReal) :=
    ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal
  have hcn : Continuous fun y : ℝ≥0∞ => (ENNReal.expNeg y : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp ENNReal.continuous_expNeg
  have htA : ∀ ω, Tendsto (fun n => aP (B n) ω) atTop (𝓝 (aP univ ω)) := fun ω =>
    (hce.tendsto _).comp (tendsto_setLIntegral_Iic_prod (ξ ω)
      (measurable_toENNReal_log_max.comp (hf ω)) hBm hmono hU)
  have htN : ∀ ω, Tendsto (fun n => aN (B n) ω) atTop (𝓝 (aN univ ω)) := fun ω =>
    (hcn.tendsto _).comp (tendsto_setLIntegral_Iic_prod (ξ ω)
      (measurable_toENNReal_neg_log_min.comp (hf ω)) hBm hmono hU)
  have htC : ∀ ω, Tendsto (fun n => cP (B n) ω) atTop (𝓝 (cP univ ω)) := fun ω =>
    (hce.tendsto _).comp (tendsto_setLIntegral_Iic_prod lam
      (measurable_const.sub (hf ω)) hBm hmono hU)
  have htD : ∀ ω, Tendsto (fun n => dN (B n) ω) atTop (𝓝 (dN univ ω)) := fun ω =>
    (hcn.tendsto _).comp (tendsto_setLIntegral_Iic_prod lam
      ((hf ω).sub measurable_const) hBm hmono hU)
  have hsub : ∀ n, Iic T ×ˢ B n ⊆ Iic T ×ˢ (univ : Set E) := fun n =>
    prod_mono subset_rfl (subset_univ _)
  have hexpK : EReal.exp ((K : ℝ≥0∞) : EReal) ≠ ∞ := by
    rw [Ne, EReal.exp_eq_top_iff, EReal.coe_ennreal_eq_top_iff]; exact hK
  have hδ0 : (ENNReal.expNeg K : ℝ≥0∞) ≠ 0 := by
    rw [ENNReal.coe_ne_zero, Ne, ENNReal.expNeg_eq_zero_iff]; exact hK
  have hparts : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, (1 - f ω x) ∂lam ≤ K ∧
      ∫⁻ x in Iic T ×ˢ univ, (f ω x - 1) ∂lam ≤ K := by
    filter_upwards [hφK] with ω hω
    exact ⟨(lintegral_mono fun x => le_add_self).trans hω,
      (lintegral_mono fun x => le_self_add).trans hω⟩
  -- the integrability of `∏ max(φ, 1)`
  have haPm : ∀ S, MeasurableSet S → AEMeasurable (aP S) P := fun S hS =>
    (hce.measurable.comp_aemeasurable (hξ.aemeasurable_setLIntegral_comp hφm hS
      measurable_toENNReal_log_max))
  have haPint : ∫⁻ ω, aP univ ω ∂P ≤ (ENNReal.expNeg K : ℝ≥0∞)⁻¹ := by
    have hbound : ∀ n, ∫⁻ ω, aP (B n) ω ∂P ≤ (ENNReal.expNeg K : ℝ≥0∞)⁻¹ := by
      intro n
      have hφmax : Measurable[ℱ.predictable.prod inferInstance] fun y => max (φ y) 1 :=
        hφ.max measurable_const
      have hA := h.lintegral_girsanovBoxDensity_le hψ₀ hξ hint hs (hBm n) (hBf n) hφmax (T := T)
      rw [ENNReal.le_inv_iff_mul_le, ← lintegral_mul_const' _ _ ENNReal.coe_ne_top]
      refine (lintegral_mono_ae (hparts.mono fun ω hω => ?_)).trans hA
      rw [girsanovBoxDensity_eq_mul (hBf n) (hφm.max measurable_const) ω]
      have e1 : ∀ y : ℝ≥0∞, lp (max y 1) = lp y := fun y => by
        simp only [hlp, max_assoc, max_self]
      have e3 : ∀ y : ℝ≥0∞, 1 - max y 1 = 0 := fun y => tsub_eq_zero_of_le (le_max_right y 1)
      have e4 : ∀ y : ℝ≥0∞, max y 1 - 1 = y - 1 := fun y => by
        rcases le_total y 1 with hy | hy
        · rw [max_eq_right hy, tsub_self, tsub_eq_zero_of_le hy]
        · rw [max_eq_left hy]
      simp only [atomProduct, max_assoc, max_self, min_eq_right (le_max_right _ (1 : ℝ≥0∞)),
        ENNReal.log_one, neg_zero, EReal.toENNReal_zero, lintegral_zero, ENNReal.expNeg_zero,
        ENNReal.coe_one, mul_one, e3, e4, EReal.coe_ennreal_zero, EReal.exp_zero, one_mul]
      gcongr
      exact ENNReal.antitone_expNeg ((lintegral_mono_set (hsub n)).trans hω.2)
    have hmono' : ∀ ω, Monotone fun n => aP (B n) ω := fun ω i j hij =>
      EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2
        (lintegral_mono_set (prod_mono subset_rfl (hmono hij))))
    exact le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
      (fun n => haPm _ (hBm n)) (ae_of_all _ hmono') (ae_of_all _ htA)) hbound
  have haPfin : ∀ᵐ ω ∂P, aP univ ω ≠ ∞ :=
    (ae_lt_top' (haPm univ MeasurableSet.univ) (ne_top_of_le_ne_top
      (ENNReal.inv_ne_top.2 hδ0) haPint)).mono fun ω hω => hω.ne
  -- domination and convergence
  set G : Ω → ℝ≥0∞ := fun ω => aP univ ω * EReal.exp ((K : ℝ≥0∞) : EReal) with hG
  have hGfin : ∫⁻ ω, G ω ∂P ≠ ∞ := by
    rw [hG, lintegral_mul_const' _ _ hexpK]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 hδ0) haPint) hexpK
  have hN1 : ∀ S ω, aN S ω ≤ 1 := fun S ω =>
    ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
  have hD1 : ∀ S ω, dN S ω ≤ 1 := fun S ω =>
    ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
  have hCK : ∀ᵐ ω ∂P, ∀ n, cP (B n) ω ≤ EReal.exp ((K : ℝ≥0∞) : EReal) := by
    filter_upwards [hparts] with ω hω n
    exact EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2
      ((lintegral_mono_set (hsub n)).trans hω.1))
  have hbound : ∀ n, ∀ᵐ ω ∂P, girsanovBoxDensity ξ ν φ T (B n) ω ≤ G ω := fun n => by
    filter_upwards [hCK] with ω hω
    rw [hL, hG]
    calc aP (B n) ω * aN (B n) ω * (cP (B n) ω * dN (B n) ω) ≤
        aP univ ω * 1 * (EReal.exp ((K : ℝ≥0∞) : EReal) * 1) := by
          gcongr
          · exact EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2
              (lintegral_mono_set (hsub n)))
          · exact hN1 _ _
          · exact hω n
          · exact hD1 _ _
      _ = _ := by ring
  have hHG : ∀ᵐ ω ∂P, girsanovHorizonDensity ξ ν φ T ω ≤ G ω := by
    filter_upwards [hparts] with ω hω
    rw [hH, hG]
    calc aP univ ω * aN univ ω * (cP univ ω * dN univ ω) ≤
        aP univ ω * 1 * (EReal.exp ((K : ℝ≥0∞) : EReal) * 1) := by
          gcongr
          · exact hN1 _ _
          · exact EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2 hω.1)
          · exact hD1 _ _
      _ = _ := by ring
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => girsanovBoxDensity ξ ν φ T (B n) ω) atTop
      (𝓝 (girsanovHorizonDensity ξ ν φ T ω)) := by
    filter_upwards [haPfin, hparts] with ω hA hω
    simp only [hL, hH]
    have hC0 : cP univ ω ≠ 0 := by
      rw [hcP, Ne, EReal.exp_eq_zero_iff]; exact EReal.coe_ennreal_ne_bot _
    have hCt : cP univ ω ≠ ∞ := by
      rw [hcP, Ne, EReal.exp_eq_top_iff, EReal.coe_ennreal_eq_top_iff]
      exact ne_top_of_le_ne_top hK hω.1
    have hD0 : dN univ ω ≠ 0 := by
      rw [hdN, ENNReal.coe_ne_zero, Ne, ENNReal.expNeg_eq_zero_iff]
      exact ne_top_of_le_ne_top hK hω.2
    have hNt : aN univ ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hN1 _ _)
    have hDt : dN univ ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hD1 _ _)
    exact ENNReal.Tendsto.mul (ENNReal.Tendsto.mul (htA ω) (Or.inr hNt) (htN ω) (Or.inr hA))
      (Or.inr (ENNReal.mul_ne_top hCt hDt))
      (ENNReal.Tendsto.mul (htC ω) (Or.inr hDt) (htD ω) (Or.inr hCt))
      (Or.inl (mul_ne_zero hC0 hD0))
  have hLm : ∀ n, AEMeasurable (girsanovBoxDensity ξ ν φ T (B n)) P := fun n =>
    hξ.aemeasurable_girsanovBoxDensity hφm (hBm n)
  have hHm : AEMeasurable (girsanovHorizonDensity ξ ν φ T) P :=
    aemeasurable_of_tendsto_metrizable_ae' hLm hlim
  have hL1 : ∀ n, ∫⁻ ω, girsanovBoxDensity ξ ν φ T (B n) ω ∂P = 1 := fun n =>
    h.lintegral_girsanovBoxDensity_eq_one hψ₀ hξ hint hs (hBm n) (hBf n) hφ hK
      (hφK.mono fun ω hω => (lintegral_mono_set (hsub n)).trans hω)
  have hT := tendsto_lintegral_of_dominated_convergence' G hLm hbound hGfin hlim
  simp only [hL1] at hT
  have hH1 : ∫⁻ ω, girsanovHorizonDensity ξ ν φ T ω ∂P = 1 :=
    (tendsto_nhds_unique tendsto_const_nhds hT).symm
  refine ⟨?_, hH1⟩
  have hHfin : ∀ᵐ ω ∂P, girsanovHorizonDensity ξ ν φ T ω ≠ ∞ :=
    (ae_lt_top' hHm (by rw [hH1]; exact ENNReal.one_ne_top)).mono fun ω hω => hω.ne
  have hT2 := tendsto_lintegral_of_dominated_convergence' (fun ω => G ω + G ω)
    (F := fun n ω => (girsanovBoxDensity ξ ν φ T (B n) ω - girsanovHorizonDensity ξ ν φ T ω) +
      (girsanovHorizonDensity ξ ν φ T ω - girsanovBoxDensity ξ ν φ T (B n) ω)) (f := fun _ => 0)
    (fun n => ((hLm n).sub hHm).add (hHm.sub (hLm n)))
    (fun n => by
      filter_upwards [hbound n, hHG] with ω h₁ h₂
      exact add_le_add (tsub_le_self.trans h₁) (tsub_le_self.trans h₂))
    (by rw [lintegral_add_left' (by exact (haPm univ MeasurableSet.univ).mul_const _)]
        exact ENNReal.add_ne_top.2 ⟨hGfin, hGfin⟩)
    (by
      filter_upwards [hlim, hHfin] with ω h₁ h₂
      have := (ENNReal.Tendsto.sub h₁ tendsto_const_nhds (Or.inr h₂)).add
        (ENNReal.Tendsto.sub tendsto_const_nhds h₁ (Or.inl h₂))
      simpa only [tsub_self, add_zero] using this)
  simpa only [lintegral_zero] using hT2

end Density

/-! ### The Poisson reference -/

section Poisson

open TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω}
  {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} {φ : (ℝ≥0 × Ω) × E → ℝ≥0∞} {T : ℝ≥0}

/-- **The Girsanov density in infinite activity, for a Poisson random measure**: for a Poisson
random measure `N` of intensity `ds ⊗ ν` (`ν` σ-finite, infinite activity allowed, marks in a
countably generated space, for Tau Ceti's integer-valuedness of `N`), its natural filtration and a
predictable factor `φ ≥ 0` with `∫_{[0, T] × E} |φ - 1| dλ ≤ K` almost surely, the box densities
converge in `L¹` to the density of the horizon, which has mean one. -/
theorem IsPoissonRandomMeasure.tendsto_girsanovBoxDensity [SigmaFinite ν]
    [MeasurableSpace.CountablyGenerated E] (h : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hφ : Measurable[(poissonFiltration N h.measurable).predictable.prod inferInstance] φ)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hφK : ∀ᵐ ω ∂P, ∫⁻ x in Iic T ×ˢ univ, ((φ ((x.1, ω), x.2) - 1) + (1 - φ ((x.1, ω), x.2)))
      ∂(nnvolume.prod ν) ≤ K)
    {B : ℕ → Set E} (hBm : ∀ n, MeasurableSet (B n)) (hBf : ∀ n, ν (B n) ≠ ∞)
    (hmono : Monotone B) (hU : ⋃ n, B n = univ) :
    Tendsto (fun n => ∫⁻ ω, ((girsanovBoxDensity N ν φ T (B n) ω -
      girsanovHorizonDensity N ν φ T ω) +
      (girsanovHorizonDensity N ν φ T ω - girsanovBoxDensity N ν φ T (B n) ω)) ∂P) atTop (𝓝 0) ∧
      ∫⁻ ω, girsanovHorizonDensity N ν φ T ω ∂P = 1 := by
  have := h.isProbabilityMeasure
  exact (IsPoissonRandomMeasure.hasRandomMeasureIntensity h).tendsto_girsanovBoxDensity
    (fun _ _ => rfl) (IsPoissonRandomMeasure.isAdaptedRandomMeasure h
      (IsPoissonRandomMeasure.measurable_restrict_poissonFiltration h)) h.ae_isIntegerValued
    (IsPoissonRandomMeasure.ae_measure_singleton_prod_le_one h) hφ hK hφK hBm hBf hmono hU

end Poisson

end ProbabilityTheory.MarkedPointProcess

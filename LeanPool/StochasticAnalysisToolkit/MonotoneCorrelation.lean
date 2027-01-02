/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Harris's inequality for product measures, and the domination of a monotone part

Two functions of independent real variables that are nondecreasing in each variable are positively
correlated (Harris 1960; the product case of the FKG inequality). It is proved here in `ℝ≥0∞`, for
finite products of probability measures on a linear order, with no integrability hypothesis.

The consequence used for point processes is `IsHarris.lintegral_exp_centered_le` and
`IsHarris.variance_le_variance_add`: if `A` and `B` are both nondecreasing, then the centred `A` has
a smaller Laplace transform, at every real argument, and a smaller variance, than the centred
`A + B`. So a function `A` of independent variables such that `A` and `c ∑ xᵢ - A` are both
nondecreasing concentrates at least as well as `c ∑ xᵢ`.

## Main results

* `IsHarris`: the property `(∫ f) (∫ g) ≤ ∫ f g`, for `f`, `g` both monotone or both antitone.
* `isHarris_of_linearOrder` (Chebyshev), `IsHarris.prod`, `isHarris_pi`.
* `IsHarris.lintegral_exp_centered_le`, `IsHarris.integral_mul_le`,
  `IsHarris.variance_le_variance_add`.

Harris's inequality itself is already formalised in several forms: for Bernoulli products in
`LeanPool.StochasticAnalysisToolkit.HarrisBernoulli`, for products of laws on `Prop` in Tau Ceti's
`TauCeti.Probability.ProductMeasure.Harris`, and for bounded functions on products of linear orders
in `LeanPool.FPPLimitShape`. The form below is for `ℝ≥0∞`-valued functions, possibly unbounded and
not integrable, as the exponentials of the comparison theorems require.

## References

* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Proc. Cambridge Philos. Soc. 56 (1960), 13–20, doi:10.1017/S0305004100034241.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Harris's property**: functions that are both monotone, or both antitone, are positively
correlated. -/
structure IsHarris [Preorder X] (μ : Measure X) : Prop where
  /-- monotone functions are positively correlated -/
  mono : ∀ f g : X → ℝ≥0∞, Measurable f → Measurable g → Monotone f → Monotone g →
    (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ ≤ ∫⁻ x, f x * g x ∂μ
  /-- antitone functions are positively correlated -/
  anti : ∀ f g : X → ℝ≥0∞, Measurable f → Measurable g → Antitone f → Antitone g →
    (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ ≤ ∫⁻ x, f x * g x ∂μ

private theorem rearrange {a b a' b' : ℝ≥0∞} (h : a ≤ a') (h' : b ≤ b') :
    a * b' + a' * b ≤ a * b + a' * b' := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  obtain ⟨d, rfl⟩ := exists_add_of_le h'
  calc a * (b + d) + (a + c) * b ≤ a * (b + d) + (a + c) * b + c * d := le_self_add
    _ = _ := by ring

private theorem lintegral_mul_le_of_rearrange {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x y, f x * g y + f y * g x ≤ f x * g x + f y * g y) :
    (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ ≤ ∫⁻ x, f x * g x ∂μ := by
  have hfg : Measurable fun x => f x * g x := hf.mul hg
  have key : ∫⁻ x, ∫⁻ y, f x * g y + f y * g x ∂μ ∂μ ≤
      ∫⁻ x, ∫⁻ y, f x * g x + f y * g y ∂μ ∂μ :=
    lintegral_mono fun x => lintegral_mono fun y => h x y
  have e1 : ∫⁻ x, ∫⁻ y, f x * g y + f y * g x ∂μ ∂μ =
      2 * ((∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ) := by
    simp_rw [lintegral_add_left (hg.const_mul _), lintegral_const_mul _ hg,
      lintegral_mul_const _ hf]
    rw [lintegral_add_left (hf.mul_const _), lintegral_mul_const _ hf, lintegral_const_mul _ hg,
      two_mul]
  have e2 : ∫⁻ x, ∫⁻ y, f x * g x + f y * g y ∂μ ∂μ = 2 * ∫⁻ x, f x * g x ∂μ := by
    simp_rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    rw [lintegral_add_left hfg, lintegral_const, measure_univ, mul_one, two_mul]
  rw [e1, e2] at key
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 key

/-- **Chebyshev's association inequality** on a linear order. -/
theorem isHarris_of_linearOrder [LinearOrder X] (μ : Measure X) [IsProbabilityMeasure μ] :
    IsHarris μ where
  mono f g hf hg hfm hgm := lintegral_mul_le_of_rearrange hf hg fun x y => by
    rcases le_total x y with h | h
    · exact rearrange (hfm h) (hgm h)
    · rw [add_comm (f x * g y), add_comm (f x * g x)]
      exact rearrange (hfm h) (hgm h)
  anti f g hf hg hfm hgm := lintegral_mul_le_of_rearrange hf hg fun x y => by
    rcases le_total y x with h | h
    · exact rearrange (hfm h) (hgm h)
    · rw [add_comm (f x * g y), add_comm (f x * g x)]
      exact rearrange (hfm h) (hgm h)

/-- Harris's property passes to products. -/
theorem IsHarris.prod [Preorder X] [Preorder Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    (hμ : IsHarris μ) (hν : IsHarris ν) : IsHarris (μ.prod ν) where
  mono f g hf hg hfm hgm := by
    rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hg.aemeasurable,
      lintegral_prod _ (show Measurable fun x => f x * g x from hf.mul hg).aemeasurable]
    refine (hμ.mono _ _ hf.lintegral_prod_right' hg.lintegral_prod_right'
      (fun a b h => lintegral_mono fun y => hfm ⟨h, le_rfl⟩)
      (fun a b h => lintegral_mono fun y => hgm ⟨h, le_rfl⟩)).trans (lintegral_mono fun x => ?_)
    exact hν.mono _ _ (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)
      (fun a b h => hfm ⟨le_rfl, h⟩) (fun a b h => hgm ⟨le_rfl, h⟩)
  anti f g hf hg hfm hgm := by
    rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hg.aemeasurable,
      lintegral_prod _ (show Measurable fun x => f x * g x from hf.mul hg).aemeasurable]
    refine (hμ.anti _ _ hf.lintegral_prod_right' hg.lintegral_prod_right'
      (fun a b h => lintegral_mono fun y => hfm ⟨h, le_rfl⟩)
      (fun a b h => lintegral_mono fun y => hgm ⟨h, le_rfl⟩)).trans (lintegral_mono fun x => ?_)
    exact hν.anti _ _ (hf.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)
      (fun a b h => hfm ⟨le_rfl, h⟩) (fun a b h => hgm ⟨le_rfl, h⟩)

/-- Harris's property passes to the image by a measurable monotone map. -/
theorem IsHarris.map [Preorder X] [Preorder Y] {μ : Measure X} (hμ : IsHarris μ) {φ : X → Y}
    (hφ : Measurable φ) (hm : Monotone φ) : IsHarris (μ.map φ) where
  mono f g hf hg hfm hgm := by
    rw [lintegral_map hf hφ, lintegral_map hg hφ,
      lintegral_map (show Measurable fun x => f x * g x from hf.mul hg) hφ]
    exact hμ.mono _ _ (hf.comp hφ) (hg.comp hφ) (hfm.comp hm) (hgm.comp hm)
  anti f g hf hg hfm hgm := by
    rw [lintegral_map hf hφ, lintegral_map hg hφ,
      lintegral_map (show Measurable fun x => f x * g x from hf.mul hg) hφ]
    exact hμ.anti _ _ (hf.comp hφ) (hg.comp hφ) (hfm.comp_monotone hm) (hgm.comp_monotone hm)

/-- **Harris's inequality for independent variables** in linear orders. -/
theorem isHarris_pi [LinearOrder X] : ∀ {n : ℕ} (μ : Fin n → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)], IsHarris (Measure.pi μ)
  | 0, μ, _ => by
    rw [Measure.pi_of_empty μ (fun i => i.elim0)]
    exact ⟨fun f g hf hg _ _ => by simp [lintegral_dirac], fun f g hf hg _ _ => by
      simp [lintegral_dirac]⟩
  | n + 1, μ, _ => by
    have h := measurePreserving_piFinSuccAbove μ 0
    have e : Measure.pi μ = ((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))).map
        (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm := by
      rw [← h.map_eq, Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
      simp
    rw [e]
    refine ((isHarris_of_linearOrder (μ 0)).prod (isHarris_pi _)).map
      (MeasurableEquiv.measurable _) fun a b hab i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hab.1
    · simpa using hab.2 j

section Domination

variable [Preorder X] {μ : Measure X} [IsProbabilityMeasure μ] {A B : X → ℝ}

omit [Preorder X] in
private theorem ofReal_exp_integral_le {B : X → ℝ} (hB : Integrable B μ) (s : ℝ) :
    ENNReal.ofReal (Real.exp (s * ∫ x, B x ∂μ)) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (s * B x)) ∂μ := by
  by_cases h : Integrable (fun x => Real.exp (s * B x)) μ
  · rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← integral_const_mul]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) (hB.const_mul s) h
  · have hm : AEStronglyMeasurable (fun x => Real.exp (s * B x)) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable (hB.aestronglyMeasurable.const_mul s)
    have : ∫⁻ x, ENNReal.ofReal (Real.exp (s * B x)) ∂μ = ∞ := by
      by_contra hne
      exact h ⟨hm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).2
        (lt_top_iff_ne_top.2 hne)⟩
    rw [this]
    exact le_top

/-- **The Laplace transform of a monotone part.** If `A` and `B` are nondecreasing, the centred
`A` has a smaller Laplace transform than the centred `A + B`, at every real `s`. -/
theorem IsHarris.lintegral_exp_centered_le (hμ : IsHarris μ) (hAm : Measurable A)
    (hBm : Measurable B) (hA : Monotone A) (hB : Monotone B) (hAi : Integrable A μ)
    (hBi : Integrable B μ) (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (s * (A x - ∫ y, A y ∂μ))) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (s * (A x + B x - ∫ y, A y + B y ∂μ))) ∂μ := by
  have hmeas : ∀ {C : X → ℝ}, Measurable C →
      Measurable fun x => ENNReal.ofReal (Real.exp (s * C x)) := fun hC => by fun_prop
  have hH : (∫⁻ x, ENNReal.ofReal (Real.exp (s * A x)) ∂μ) *
      ∫⁻ x, ENNReal.ofReal (Real.exp (s * B x)) ∂μ ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (s * A x)) * ENNReal.ofReal (Real.exp (s * B x)) ∂μ := by
    rcases le_total 0 s with hs | hs
    · refine hμ.mono _ _ (hmeas hAm) (hmeas hBm) (fun a b h => ?_) fun a b h => ?_
      · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hA h) hs))
      · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hB h) hs))
    · refine hμ.anti _ _ (hmeas hAm) (hmeas hBm) (fun a b h => ?_) fun a b h => ?_
      · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (hA h) hs))
      · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (hB h) hs))
  have hJ := (mul_le_mul_right (ofReal_exp_integral_le hBi s) _).trans hH
  set a := ∫ y, A y ∂μ
  set b := ∫ y, B y ∂μ
  have hab : ∫ y, A y + B y ∂μ = a + b := integral_add hAi hBi
  have e1 : ∀ x, ENNReal.ofReal (Real.exp (s * (A x - a))) =
      ENNReal.ofReal (Real.exp (s * A x)) * ENNReal.ofReal (Real.exp (-(s * a))) := fun x => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  have e2 : ∀ x, ENNReal.ofReal (Real.exp (s * (A x + B x - (a + b)))) =
      ENNReal.ofReal (Real.exp (s * A x)) * ENNReal.ofReal (Real.exp (s * B x)) *
        ENNReal.ofReal (Real.exp (-(s * (a + b)))) := fun x => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  simp_rw [hab, e1, e2]
  have hABm : Measurable fun x =>
      ENNReal.ofReal (Real.exp (s * A x)) * ENNReal.ofReal (Real.exp (s * B x)) :=
    (hmeas hAm).mul (hmeas hBm)
  rw [lintegral_mul_const _ (hmeas hAm), lintegral_mul_const _ hABm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_left hJ _)
  rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3; ring

omit [IsProbabilityMeasure μ] in
private theorem IsHarris.integral_mul_le_of_nonneg (hμ : IsHarris μ) {F G : X → ℝ}
    (hFm : Measurable F) (hGm : Measurable G) (hF : Monotone F) (hG : Monotone G)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x) (hFi : Integrable F μ) (hGi : Integrable G μ)
    (hFG : Integrable (fun x => F x * G x) μ) :
    (∫ x, F x ∂μ) * ∫ x, G x ∂μ ≤ ∫ x, F x * G x ∂μ := by
  have h := hμ.mono (fun x => ENNReal.ofReal (F x)) (fun x => ENNReal.ofReal (G x))
    hFm.ennreal_ofReal hGm.ennreal_ofReal (fun a b h => ENNReal.ofReal_le_ofReal (hF h))
    fun a b h => ENNReal.ofReal_le_ofReal (hG h)
  simp_rw [← ENNReal.ofReal_mul (hF0 _)] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0),
    ← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG0),
    ← ofReal_integral_eq_lintegral_ofReal hFG (ae_of_all _ fun x => mul_nonneg (hF0 x) (hG0 x)),
    ← ENNReal.ofReal_mul (integral_nonneg hF0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => mul_nonneg (hF0 x) (hG0 x))).1 h

/-- **Harris's inequality for square-integrable functions**: nondecreasing functions have a
nonnegative covariance. -/
theorem IsHarris.integral_mul_le (hμ : IsHarris μ) (hAm : Measurable A) (hBm : Measurable B)
    (hA : Monotone A) (hB : Monotone B) (hA2 : MemLp A 2 μ) (hB2 : MemLp B 2 μ) :
    (∫ x, A x ∂μ) * ∫ x, B x ∂μ ≤ ∫ x, A x * B x ∂μ := by
  have hAi : Integrable A μ := hA2.integrable (by norm_num)
  have hBi : Integrable B μ := hB2.integrable (by norm_num)
  have hABi : Integrable (fun x => A x * B x) μ := hA2.integrable_mul hB2
  set tr : (X → ℝ) → ℕ → X → ℝ := fun C k x => max (C x) (-k) with htr
  have hle : ∀ (C : X → ℝ) k x, |tr C k x| ≤ |C x| := fun C k x => by
    simp only [htr]
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rcases le_total (C x) (-k) with h | h
    · rw [max_eq_right h, abs_neg, abs_of_nonneg hk, abs_of_nonpos (h.trans (by linarith))]
      linarith
    · rw [max_eq_left h]
  have hlim : ∀ (C : X → ℝ) x, Tendsto (fun k => tr C k x) atTop (𝓝 (C x)) := fun C x => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-C x)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun k hk => ?_)
    have : (n : ℝ) ≤ k := by exact_mod_cast hk
    exact (max_eq_left (by linarith)).symm
  have hm : ∀ {C : X → ℝ}, Measurable C → ∀ k, Measurable (tr C k) := fun hC k =>
    hC.max measurable_const
  have hti : ∀ {C : X → ℝ}, Measurable C → Integrable C μ → ∀ k, Integrable (tr C k) μ :=
    fun hC hCi k => hCi.mono (hm hC k).aestronglyMeasurable (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs] using hle _ k x)
  have hABt : ∀ k, Integrable (fun x => tr A k x * tr B k x) μ := fun k =>
    hABi.mono ((hm hAm k).mul (hm hBm k)).aestronglyMeasurable (ae_of_all _ fun x => by
      simpa [Real.norm_eq_abs, abs_mul] using
        mul_le_mul (hle A k x) (hle B k x) (abs_nonneg _) (abs_nonneg _))
  have hk : ∀ k, (∫ x, tr A k x ∂μ) * ∫ x, tr B k x ∂μ ≤ ∫ x, tr A k x * tr B k x ∂μ := fun k => by
    have h := hμ.integral_mul_le_of_nonneg (F := fun x => tr A k x + k) (G := fun x => tr B k x + k)
      ((hm hAm k).add_const _) ((hm hBm k).add_const _)
      (fun a b h => add_le_add_left (max_le_max_right _ (hA h)) _)
      (fun a b h => add_le_add_left (max_le_max_right _ (hB h)) _)
      (fun x => by have := le_max_right (A x) (-(k : ℝ)); simp only [htr]; linarith)
      (fun x => by have := le_max_right (B x) (-(k : ℝ)); simp only [htr]; linarith)
      ((hti hAm hAi k).add (integrable_const _)) ((hti hBm hBi k).add (integrable_const _))
      (by
        have : (fun x => (tr A k x + k) * (tr B k x + k)) = fun x =>
            tr A k x * tr B k x + (k * tr A k x + k * tr B k x + k * k) := by funext x; ring
        rw [this]
        exact (hABt k).add ((((hti hAm hAi k).const_mul _).add ((hti hBm hBi k).const_mul _)).add
          (integrable_const _)))
    have e : ∫ x, (tr A k x + k) * (tr B k x + k) ∂μ =
        ∫ x, tr A k x * tr B k x ∂μ + (k * ∫ x, tr A k x ∂μ + k * ∫ x, tr B k x ∂μ + k * k) := by
      have : (fun x => (tr A k x + k) * (tr B k x + k)) = fun x =>
          tr A k x * tr B k x + (k * tr A k x + k * tr B k x + k * k) := by funext x; ring
      have h1 := (hti hAm hAi k).const_mul (k : ℝ)
      have h2 := (hti hBm hBi k).const_mul (k : ℝ)
      have h3 : Integrable (fun x => k * tr A k x + k * tr B k x) μ := h1.add h2
      have h4 : Integrable (fun x => k * tr A k x + k * tr B k x + (k : ℝ) * k) μ :=
        h3.add (integrable_const _)
      rw [this, integral_add (hABt k) h4, integral_add h3 (integrable_const _),
        integral_add h1 h2, integral_const_mul, integral_const_mul]
      simp
    rw [e, integral_add (hti hAm hAi k) (integrable_const _),
      integral_add (hti hBm hBi k) (integrable_const _)] at h
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    linarith
  refine le_of_tendsto_of_tendsto' (b := (atTop : Filter ℕ)) (Tendsto.mul ?_ ?_) ?_ hk
  · exact tendsto_integral_of_dominated_convergence (fun x => |A x|)
      (fun k => (hm hAm k).aestronglyMeasurable) hAi.abs
      (fun k => ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hle A k x)
      (ae_of_all _ (hlim A))
  · exact tendsto_integral_of_dominated_convergence (fun x => |B x|)
      (fun k => (hm hBm k).aestronglyMeasurable) hBi.abs
      (fun k => ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hle B k x)
      (ae_of_all _ (hlim B))
  · exact tendsto_integral_of_dominated_convergence (fun x => |A x * B x|)
      (fun k => ((hm hAm k).mul (hm hBm k)).aestronglyMeasurable) hABi.abs
      (fun k => ae_of_all _ fun x => by
        simpa [Real.norm_eq_abs, abs_mul] using
          mul_le_mul (hle A k x) (hle B k x) (abs_nonneg _) (abs_nonneg _))
      (ae_of_all _ fun x => (hlim A x).mul (hlim B x))

/-- **The variance of a monotone part** is at most the variance of the sum. -/
theorem IsHarris.variance_le_variance_add (hμ : IsHarris μ) (hAm : Measurable A)
    (hBm : Measurable B) (hA : Monotone A) (hB : Monotone B) (hA2 : MemLp A 2 μ)
    (hB2 : MemLp B 2 μ) : Var[A; μ] ≤ Var[fun x => A x + B x; μ] := by
  have h := hμ.integral_mul_le hAm hBm hA hB hA2 hB2
  have e : Var[fun x => A x + B x; μ] = Var[A; μ] + 2 * cov[A, B; μ] + Var[B; μ] :=
    variance_add hA2 hB2
  rw [e, covariance_eq_sub hA2 hB2]
  have h0 := variance_nonneg B μ
  have h1 : (∫ x, A x ∂μ) * ∫ x, B x ∂μ ≤ ∫ x, (A * B) x ∂μ := h
  linarith

end Domination

end ProbabilityTheory

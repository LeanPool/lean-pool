/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.FactorialMeasure

/-!
# The multivariate Mecke equation for a Poisson random measure

Let `N` be a Poisson random measure (Tau Ceti's `IsPoissonRandomMeasure P N Λ`) with a σ-finite
intensity `Λ` on a measurable space `X` whose diagonal is measurable. For every `k` and every
measurable `f : X^k × Measure X → [0, ∞]`,

  `E ∫ f(x, N) N^{(k)}(dx) = ∫ E f(x, N + δ_{x₁} + ⋯ + δ_{x_k}) Λ^{⊗k}(dx)`

(`IsPoissonRandomMeasure.lintegral_factorialMeasure_mecke`), where `N^{(k)}` is the factorial
measure `PoissonMecke.factorialMeasure`, which counts multiplicities. The intensity may have atoms,
so that `N` may have multiple points.

For a diffuse intensity, `N^{(k)}` can be replaced by `N^{⊗k}` restricted to the tuples of pairwise
distinct points (`IsPoissonRandomMeasure.lintegral_pi_injective_mecke_of_diffuse`).

## Sources

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2017,
  doi:10.1017/9781316104477 (numbering of the authors' version of 21 August 2017): Theorem 4.4,
  the multivariate Mecke equation; (4.5) and Proposition 4.3, the factorial measures.
* G. Last, G. Peccati and D. Yogeshwaran, *Phase transitions and noise sensitivity on the Poisson
  space via stopping sets and decision trees*, arXiv:2101.07180v3, equation (1.9), with
  the description of `N^{(k)}` given there for a simple `N`.

## Differences from the sources

Theorem 4.4 is stated for an s-finite intensity on an arbitrary measurable space. Here `Λ` is
σ-finite and the diagonal of `X` is measurable (`MeasurableEq X`), which holds for instance on every
Borel space.

## Proof

Induction on `k`, choosing the first point with the univariate Mecke equation
`IsPoissonRandomMeasure.lintegral_mecke` of `LeanPool.PoissonClarkOcone.Mecke`. Last and Penrose
prove Theorem 4.4 through mixed binomial processes and leave an inductive proof as Exercise 4.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

open PoissonMecke

universe u

variable {Ω : Type*} {X : Type u} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

private theorem measurable_sum_dirac_fin {k : ℕ} :
    Measurable fun x : Fin k → X => ∑ i, Measure.dirac (x i) :=
  Finset.measurable_sum _ fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i)

/-- Almost surely, `N` is finite on each piece of the disjointed spanning sequence of `Λ`. -/
theorem IsPoissonRandomMeasure.ae_disjointed_lt_top [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, ∀ n, N ω (disjointed (spanningSets Λ) n) < ∞ :=
  ae_all_iff.2 fun n => h.ae_lt_top
    (MeasurableSet.disjointed (fun k => measurableSet_spanningSets Λ k) n)
    ((measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top Λ n))

/-- The integral over the last `k` points, the first one being `p.1`, made measurable through
`sfPart`. -/
private def innerLIntegral (Λ : Measure X) [SigmaFinite Λ] (k : ℕ)
    (f : (Fin (k + 1) → X) × Measure X → ℝ≥0∞) (p : X × Measure X) : ℝ≥0∞ :=
  factorialLIntegral (removePoint (sfPart Λ p.2) p.1) k fun y => f (Fin.cons p.1 y, p.2)

private theorem measurable_innerLIntegral [MeasurableEq X] (Λ : Measure X) [SigmaFinite Λ] (k : ℕ)
    {f : (Fin (k + 1) → X) × Measure X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (innerLIntegral Λ k f) := by
  have hm : Measurable fun p : X × Measure X => removePoint (sfPart Λ p.2) p.1 :=
    measurable_removePoint Λ ((measurable_sfPart Λ).comp measurable_snd)
      (fun p => sfPart_lt_top Λ p.2) measurable_fst
  have hF : Measurable fun q : (X × Measure X) × (Fin k → X) =>
      f (Fin.cons q.1.1 q.2, q.1.2) :=
    hf.comp ((measurable_finCons.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))
  exact measurable_factorialLIntegral Λ k hm
    (fun p n => (removePoint_le _ _ _).trans_lt (sfPart_lt_top Λ p.2 n))
    (F := fun p y => f (Fin.cons p.1 y, p.2)) hF

private theorem IsPoissonRandomMeasure.lintegral_factorialLIntegral_mecke [SigmaFinite Λ]
    [MeasurableEq X] (h : IsPoissonRandomMeasure P N Λ) (k : ℕ)
    {f : (Fin k → X) × Measure X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, factorialLIntegral (N ω) k (fun x => f (x, N ω)) ∂P =
      ∫⁻ x, ∫⁻ ω, f (x, N ω + ∑ i, Measure.dirac (x i)) ∂P ∂Measure.pi fun _ => Λ := by
  have := h.isProbabilityMeasure
  induction k with
  | zero =>
    simp only [factorialLIntegral_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → X), lintegral_dirac' _ Subsingleton.measurable]
  | succ k ih =>
    have hae := h.ae_disjointed_lt_top
    have hF : Measurable fun z : Fin (k + 1) → X =>
        ∫⁻ ω, f (z, N ω + ∑ i, Measure.dirac (z i)) ∂P :=
      Measurable.lintegral_prod_right' (f := fun q : (Fin (k + 1) → X) × Ω =>
        f (q.1, N q.2 + ∑ i, Measure.dirac (q.1 i)))
        (hf.comp (measurable_fst.prodMk ((h.measurable.comp measurable_snd).add
          (measurable_sum_dirac_fin.comp measurable_fst))))
    calc ∫⁻ ω, factorialLIntegral (N ω) (k + 1) (fun x => f (x, N ω)) ∂P
        = ∫⁻ ω, ∫⁻ x, innerLIntegral Λ k f (x, N ω) ∂N ω ∂P := by
          refine lintegral_congr_ae (hae.mono fun ω hω => ?_)
          simp only [factorialLIntegral_succ, innerLIntegral, sfPart_eq_self Λ hω]
      _ = ∫⁻ x, ∫⁻ ω, innerLIntegral Λ k f (x, N ω + Measure.dirac x) ∂P ∂Λ :=
          h.lintegral_mecke (measurable_innerLIntegral Λ k hf)
      _ = ∫⁻ x, ∫⁻ ω, factorialLIntegral (N ω) k
            (fun y => f (Fin.cons x y, N ω + Measure.dirac x)) ∂P ∂Λ := by
          refine lintegral_congr fun x => lintegral_congr_ae (hae.mono fun ω hω => ?_)
          have hω' : ∀ n, (N ω + Measure.dirac x) (disjointed (spanningSets Λ) n) < ∞ :=
            fun n => ENNReal.add_lt_top.2 ⟨hω n, measure_lt_top _ _⟩
          simp only [innerLIntegral, sfPart_eq_self Λ hω', removePoint_add_dirac]
      _ = ∫⁻ x, ∫⁻ y, ∫⁻ ω, f (Fin.cons x y, N ω + ∑ i, Measure.dirac (y i) + Measure.dirac x)
            ∂P ∂Measure.pi (fun _ => Λ) ∂Λ := by
          refine lintegral_congr fun x =>
            ih (f := fun p => f (Fin.cons x p.1, p.2 + Measure.dirac x)) ?_
          exact hf.comp ((measurable_finCons.comp (measurable_const.prodMk measurable_fst)).prodMk
            (measurable_snd.add_const _))
      _ = _ := by
          rw [lintegral_pi_finCons Λ k hF]
          refine lintegral_congr fun x => lintegral_congr fun y => lintegral_congr fun ω => ?_
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          congr 2
          abel

/-- **Multivariate Mecke equation**, for a σ-finite intensity `Λ`, possibly with atoms, on a space
with a measurable diagonal: for every `k` and every measurable `f ≥ 0`,

`E ∫ f(x₁, …, x_k, N) N^{(k)}(dx) = ∫ E f(x, N + δ_{x₁} + ⋯ + δ_{x_k}) Λ^{⊗k}(dx)`,

where `N^{(k)}` is the factorial measure, which counts multiplicities
(`PoissonMecke.factorialMeasure_sum_dirac`). This is Last–Penrose, *Lectures on the Poisson
Process*, Theorem 4.4, for σ-finite intensities; the theorem is stated there for s-finite ones. -/
theorem IsPoissonRandomMeasure.lintegral_factorialMeasure_mecke [SigmaFinite Λ]
    [MeasurableEq X] (h : IsPoissonRandomMeasure P N Λ) (k : ℕ)
    {f : (Fin k → X) × Measure X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f (x, N ω) ∂factorialMeasure (N ω) k ∂P =
      ∫⁻ x, ∫⁻ ω, f (x, N ω + ∑ i, Measure.dirac (x i)) ∂P ∂Measure.pi fun _ => Λ := by
  rw [← h.lintegral_factorialLIntegral_mecke k hf]
  refine lintegral_congr_ae (h.ae_disjointed_lt_top.mono fun ω hω => ?_)
  have := sigmaFinite_of_forall_lt_top Λ hω
  exact lintegral_factorialMeasure (N ω) k (hf.comp measurable_prodMk_right)

/-- For a diffuse σ-finite measure, almost all tuples have pairwise distinct entries. -/
theorem PoissonMecke.ae_injective_pi [MeasurableEq X] [SigmaFinite Λ] (hdiff : ∀ x, Λ {x} = 0)
    (k : ℕ) : ∀ᵐ x ∂Measure.pi fun _ : Fin k => Λ, Function.Injective x := by
  have : NullSingletonClass Λ := ⟨hdiff⟩
  have hI := fun k => (measurableSet_injective (X := X) k).compl
  induction k with
  | zero => exact ae_of_all _ fun x => Function.injective_of_subsingleton x
  | succ k ih =>
    change (Measure.pi fun _ => Λ) {x : Fin (k + 1) → X | Function.Injective x}ᶜ = 0
    rw [← lintegral_indicator_one (hI _),
      lintegral_pi_finCons Λ k (measurable_one.indicator (hI _))]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have hne : ∀ᵐ y ∂Measure.pi fun _ : Fin k => Λ, ∀ i, y i ≠ x :=
      ae_all_iff.2 fun i => Measure.ae_eval_ne (fun _ => Λ) i x
    filter_upwards [ih, hne] with y hy hyx
    refine indicator_of_notMem (not_not.2 (Fin.cons_injective_iff.2 ⟨?_, hy⟩)) _
    rintro ⟨i, hi⟩
    exact hyx i hi

/-- **Multivariate Mecke equation for a diffuse intensity**: the integral against `N^{(k)}` is the
integral against `N^{⊗k}` over the tuples of pairwise distinct points. This is equation (1.9) of
Last–Peccati–Yogeshwaran, arXiv:2101.07180v3, for a diffuse intensity, with the description of
`N^{(k)}` that they give for a simple `N`. -/
theorem IsPoissonRandomMeasure.lintegral_pi_injective_mecke_of_diffuse [SigmaFinite Λ]
    [MeasurableEq X] (h : IsPoissonRandomMeasure P N Λ) (hdiff : ∀ x, Λ {x} = 0) (k : ℕ)
    {f : (Fin k → X) × Measure X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x in {x | Function.Injective x}, f (x, N ω) ∂Measure.pi (fun _ => N ω) ∂P =
      ∫⁻ x, ∫⁻ ω, f (x, N ω + ∑ i, Measure.dirac (x i)) ∂P ∂Measure.pi fun _ => Λ := by
  have hI := measurableSet_injective (X := X) k
  have hg : Measurable ({p : (Fin k → X) × Measure X | Function.Injective p.1}.indicator f) :=
    hf.indicator (measurable_fst hI)
  calc _ = ∫⁻ ω, ∫⁻ x, {p : (Fin k → X) × Measure X | Function.Injective p.1}.indicator f
            (x, N ω) ∂factorialMeasure (N ω) k ∂P := by
        refine lintegral_congr_ae (h.ae_disjointed_lt_top.mono fun ω hω => ?_)
        have := sigmaFinite_of_forall_lt_top Λ hω
        dsimp only
        rw [← factorialMeasure_restrict_injective, ← lintegral_indicator hI]
        rfl
    _ = _ := h.lintegral_factorialMeasure_mecke k hg
    _ = _ := by
        refine lintegral_congr_ae ((ae_injective_pi hdiff k).mono fun x hx => ?_)
        exact lintegral_congr fun ω => indicator_of_mem (by exact hx) f

end TauCeti.Probability

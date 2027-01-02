/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import TauCeti.MeasureTheory.Measure.Measurability
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import LeanPool.PoissonClarkOcone.Mecke

/-!
# The multivariate Mecke equation for a Poisson random measure with diffuse intensity

Let `N` be a Poisson random measure (Tau Ceti's `IsPoissonRandomMeasure P N Λ`) with a σ-finite
diffuse intensity `Λ` on a measurable space `X` whose diagonal is measurable. For every `k` and
every measurable `f : X^k × Measure X → [0, ∞]`,

  `E ∫ f(x, N) N^{(k)}(dx) = ∫ E f(x, N + δ_{x₁} + ⋯ + δ_{x_k}) Λ^{⊗k}(dx)`

(`IsPoissonRandomMeasure.lintegral_factorialLIntegral_mecke`), the integral against `N^{(k)}` being
the iterated integral over `k`-tuples of pairwise distinct points
(`PoissonMecke.factorialLIntegral`).

## Sources

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2017,
  doi:10.1017/9781316104477 (numbering of the authors' version of 21 August 2017): Theorem 4.4,
  the multivariate Mecke equation; (4.4) and Proposition 4.3, the factorial measures.
* G. Last, G. Peccati and D. Yogeshwaran, *Phase transitions and noise sensitivity on the Poisson
  space via stopping sets and decision trees*, arXiv:2101.07180v3, equation (1.9).

## Differences from the sources

* Theorem 4.4 holds for every s-finite intensity on every measurable space. Here `Λ` is σ-finite,
  every singleton is `Λ`-null, and the diagonal of `X` is measurable (`MeasurableEq X`).
* `factorialLIntegral μ k` is the integral against the factorial measure `μ^{(k)}` of (4.4) only
  for a simple counting measure `μ`; points with multiplicity are excluded instead of being counted
  with falling factorials. For σ-finite `μ` it is the integral against `μ^{⊗k}` restricted to the
  injective tuples (`PoissonMecke.factorialLIntegral_eq_setLIntegral_pi`).

## Proof

Induction on `k`, peeling off the last point with the univariate Mecke equation
`IsPoissonRandomMeasure.lintegral_mecke` of `LeanPool.PoissonClarkOcone.Mecke`. Last and Penrose
prove Theorem 4.4 through mixed binomial processes and leave an inductive proof as Exercise 4.8.

Measurability of `μ ↦ ∫ g(y, μ) μ(dy)` is only proved for the part of `μ` that is finite on each
piece of a countable partition (`PoissonMecke.sfPart`). This suffices, since almost surely `N` is
finite on each piece of finite intensity.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability.PoissonMecke

variable {X : Type*} [MeasurableSpace X]

/-! ### Measurability of `μ ↦ ∫ g(y, μ) μ(dy)` on finite measures -/

/-- The normalised finite part of a measure: `μ / μ(X)` if `μ` is finite, `0` otherwise. -/
def normKernel : Kernel (Measure X) X where
  toFun μ := by
    classical
    exact if μ univ < ∞ then (μ univ)⁻¹ • μ else 0
  measurable' := by
    classical
    refine Measurable.ite (measurableSet_lt (Measure.measurable_coe .univ) measurable_const)
      (Measure.measurable_of_measurable_coe _ fun s hs => ?_) measurable_const
    simp only [_root_.smul_apply, smul_eq_mul]
    exact (Measure.measurable_coe .univ).inv.mul (Measure.measurable_coe hs)

instance : IsFiniteKernel (normKernel (X := X)) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun μ => ?_⟩⟩
  simp only [normKernel, Kernel.coe_mk]
  split_ifs with h
  · simp only [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  · simp

/-- The finite part of a measure: itself if finite, `0` otherwise. -/
def finPart (μ : Measure X) : Measure X := by
  classical
  exact if μ univ < ∞ then μ else 0

theorem finPart_of_lt_top {μ : Measure X} (h : μ univ < ∞) : finPart μ = μ := by
  simp [finPart, h]

theorem finPart_eq_smul (μ : Measure X) : finPart μ = μ univ • normKernel μ := by
  simp only [finPart, normKernel, Kernel.coe_mk]
  split_ifs with h
  · by_cases h0 : μ univ = 0
    · rw [Measure.measure_univ_eq_zero.mp h0]; simp
    · rw [smul_smul, ENNReal.mul_inv_cancel h0 h.ne, one_smul]
  · simp

/-- Integrals against the finite part of a measurably parametrised measure are measurable. -/
theorem measurable_lintegral_finPart {β : Type*} [MeasurableSpace β] {f : β → Measure X}
    (hf : Measurable f) {G : β → X → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    Measurable fun b => ∫⁻ y, G b y ∂finPart (f b) := by
  simp_rw [finPart_eq_smul, lintegral_smul_measure]
  refine ((Measure.measurable_coe .univ).comp hf).mul ?_
  exact Measurable.lintegral_kernel_prod_right (κ := normKernel.comap f hf) hG

/-! ### Locally finite parts -/

/-- The part of `μ` that is finite on each piece of the disjointed spanning sequence of `Λ`:
`∑ₙ finPart (μ|_{Dₙ})`. It equals `μ` when every `μ(Dₙ)` is finite (`sfPart_eq_self`). -/
def sfPart (Λ : Measure X) [SigmaFinite Λ] (μ : Measure X) : Measure X :=
  Measure.sum fun n => finPart (μ.restrict (disjointed (spanningSets Λ) n))

theorem sfPart_eq_self (Λ : Measure X) [SigmaFinite Λ] {μ : Measure X}
    (h : ∀ n, μ (disjointed (spanningSets Λ) n) < ∞) : sfPart Λ μ = μ := by
  have e : ∀ n, finPart (μ.restrict (disjointed (spanningSets Λ) n)) =
      μ.restrict (disjointed (spanningSets Λ) n) := fun n =>
    finPart_of_lt_top (by rw [Measure.restrict_apply_univ]; exact h n)
  simp_rw [sfPart, e]
  exact sum_restrict_disjointed_spanningSets μ Λ

/-- Integrals against the locally finite part of a measurably parametrised measure are
measurable. -/
theorem measurable_lintegral_sfPart (Λ : Measure X) [SigmaFinite Λ] {β : Type*}
    [MeasurableSpace β] {f : β → Measure X} (hf : Measurable f) {G : β → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) :
    Measurable fun b => ∫⁻ y, G b y ∂sfPart Λ (f b) := by
  simp_rw [sfPart, lintegral_sum_measure]
  refine Measurable.tsum fun n => measurable_lintegral_finPart ?_ hG
  exact (Measure.measurable_restrict
    (MeasurableSet.disjointed (fun k => measurableSet_spanningSets Λ k) n)).comp hf

/-! ### Factorial measures as iterated integrals -/

/-- `factorialLIntegral μ k f` is the iterated integral of `f` over the `k`-tuples of pairwise
distinct points: the last point `y` ranges over `μ` off the previous ones. For a simple counting
measure `μ` (all multiplicities at most one) this is the integral of `f` against the `k`-th
factorial measure `μ^{(k)}` of Last–Penrose, *Lectures on the Poisson Process*, (4.4). For a point
of multiplicity at least two the two notions differ: here repeated points are excluded, whereas
`μ^{(k)}` counts them with falling factorials. -/
def factorialLIntegral (μ : Measure X) : (k : ℕ) → ((Fin k → X) → ℝ≥0∞) → ℝ≥0∞
  | 0, f => f Fin.elim0
  | k + 1, f => factorialLIntegral μ k fun x =>
      ∫⁻ y, {y | ∀ i, y ≠ x i}.indicator (fun y => f (Fin.snoc x y)) y ∂μ

theorem factorialLIntegral_zero (μ : Measure X) (f : (Fin 0 → X) → ℝ≥0∞) :
    factorialLIntegral μ 0 f = f Fin.elim0 := rfl

theorem factorialLIntegral_succ (μ : Measure X) (k : ℕ) (f : (Fin (k + 1) → X) → ℝ≥0∞) :
    factorialLIntegral μ (k + 1) f = factorialLIntegral μ k fun x =>
      ∫⁻ y, {y | ∀ i, y ≠ x i}.indicator (fun y => f (Fin.snoc x y)) y ∂μ := rfl

private theorem measurable_finSnoc {k : ℕ} :
    Measurable fun q : (Fin k → X) × X => (Fin.snoc q.1 q.2 : Fin (k + 1) → X) := by
  refine measurable_pi_iff.2 fun j => ?_
  induction j using Fin.lastCases with
  | last => simpa using measurable_snd
  | cast i =>
    simpa using (show Measurable fun q : (Fin k → X) × X => q.1 i by fun_prop)

end TauCeti.Probability.PoissonMecke

namespace TauCeti.Probability

open PoissonMecke

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- The set `{(x, y) | y ∉ {x₀, …, x_{k-1}}}` is measurable for a measurable diagonal. -/
private theorem measurableSet_offDiag_snoc [MeasurableEq X] {β : Type*} [MeasurableSpace β]
    {k : ℕ} {u : β → Fin k → X} (hu : Measurable u) {v : β → X} (hv : Measurable v) :
    MeasurableSet {b | ∀ i, v b ≠ u b i} := by
  simp only [ne_eq, ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_eq_fun hv (hu.eval (a := i))).compl

private theorem measurable_sum_dirac_fin {k : ℕ} :
    Measurable fun x : Fin k → X => ∑ i, Measure.dirac (x i) :=
  Finset.measurable_sum _ fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i)

/-- **Multivariate Mecke equation**, for a diffuse σ-finite intensity `Λ` on a space with a
measurable diagonal: for every `k` and every measurable `f ≥ 0`,

`E ∫ f(x₁, …, x_k, N) N^{(k)}(dx) = ∫ E f(x, N + δ_{x₁} + ⋯ + δ_{x_k}) Λ^{⊗k}(dx)`,

where the integral against `N^{(k)}` is the iterated integral over pairwise distinct points
`factorialLIntegral`. This is a special case of Last–Penrose, *Lectures on the Poisson Process*,
Theorem 4.4, which allows every s-finite intensity and uses the factorial measures that count
multiplicities; it is equation (1.9) of Last–Peccati–Yogeshwaran, arXiv:2101.07180v3. -/
theorem IsPoissonRandomMeasure.lintegral_factorialLIntegral_mecke [SigmaFinite Λ]
    [MeasurableEq X] (h : IsPoissonRandomMeasure P N Λ) (hdiff : ∀ x, Λ {x} = 0) (k : ℕ)
    {f : (Fin k → X) × Measure X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, factorialLIntegral (N ω) k (fun x => f (x, N ω)) ∂P =
      ∫⁻ x, ∫⁻ ω, f (x, N ω + ∑ i, Measure.dirac (x i)) ∂P ∂Measure.pi fun _ => Λ := by
  have := h.isProbabilityMeasure
  induction k with
  | zero =>
    simp only [factorialLIntegral_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → X), lintegral_dirac' _ Subsingleton.measurable]
  | succ k ih =>
    let D := disjointed (spanningSets Λ)
    have hD : ∀ n, MeasurableSet (D n) := fun n =>
      MeasurableSet.disjointed (fun k => measurableSet_spanningSets Λ k) n
    have hΛD : ∀ n, Λ (D n) < ∞ := fun n =>
      (measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top Λ n)
    have hae : ∀ᵐ ω ∂P, ∀ n, N ω (D n) < ∞ :=
      ae_all_iff.2 fun n => h.ae_lt_top (hD n) (hΛD n)
    -- the integrand of the last point, made measurable through `sfPart`
    let G : (Fin k → X) × Measure X → X → ℝ≥0∞ := fun p y =>
      {y | ∀ i, y ≠ p.1 i}.indicator (fun y => f (Fin.snoc p.1 y, p.2)) y
    have hG : Measurable (Function.uncurry G) := by
      have hT := measurableSet_offDiag_snoc (β := ((Fin k → X) × Measure X) × X)
        (measurable_fst.fst) measurable_snd
      have hF : Measurable fun q : ((Fin k → X) × Measure X) × X =>
          f (Fin.snoc q.1.1 q.2, q.1.2) :=
        hf.comp ((measurable_finSnoc.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
          measurable_fst.snd)
      exact hF.indicator hT
    let f' : (Fin k → X) × Measure X → ℝ≥0∞ := fun p => ∫⁻ y, G p y ∂sfPart Λ p.2
    have hf' : Measurable f' := measurable_lintegral_sfPart Λ measurable_snd hG
    have hfin : ∀ ν : Measure X, (∀ n, ν (D n) < ∞) → ∀ x : Fin k → X,
        ∀ n, (ν + ∑ i, Measure.dirac (x i)) (D n) < ∞ := by
      intro ν hν x n
      rw [add_apply, ← Measure.sum_fintype, Measure.sum_apply _ (hD n), tsum_fintype]
      exact ENNReal.add_lt_top.2 ⟨hν n, ENNReal.sum_lt_top.2 fun i _ => measure_lt_top _ _⟩
    -- step 1: replace the last integral by `f'`
    have h1 : ∫⁻ ω, factorialLIntegral (N ω) (k + 1) (fun x => f (x, N ω)) ∂P =
        ∫⁻ ω, factorialLIntegral (N ω) k (fun x => f' (x, N ω)) ∂P := by
      refine lintegral_congr_ae (hae.mono fun ω hω => ?_)
      simp only [factorialLIntegral_succ, f', sfPart_eq_self Λ hω, G]
    -- step 3: for fixed `x`, the univariate Mecke equation for the last point
    have h3 : ∀ x : Fin k → X, ∫⁻ ω, f' (x, N ω + ∑ i, Measure.dirac (x i)) ∂P =
        ∫⁻ y, ∫⁻ ω, f (Fin.snoc x y, N ω + Measure.dirac y + ∑ i, Measure.dirac (x i)) ∂P ∂Λ := by
      intro x
      let g : X × Measure X → ℝ≥0∞ := fun p =>
        {y | ∀ i, y ≠ x i}.indicator (fun y => f (Fin.snoc x y, p.2 + ∑ i, Measure.dirac (x i)))
          p.1
      have hg : Measurable g := by
        have hT := measurableSet_offDiag_snoc (β := X × Measure X) (u := fun _ => x)
          measurable_const measurable_fst
        refine Measurable.indicator ?_ hT
        exact hf.comp ((measurable_finSnoc.comp (measurable_const.prodMk measurable_fst)).prodMk
          (measurable_snd.add_const _))
      calc ∫⁻ ω, f' (x, N ω + ∑ i, Measure.dirac (x i)) ∂P
          = ∫⁻ ω, ∫⁻ y, g (y, N ω) ∂N ω ∂P := by
            refine lintegral_congr_ae (hae.mono fun ω hω => ?_)
            simp only [f', sfPart_eq_self Λ (hfin _ hω x), G, g]
            rw [lintegral_add_measure, lintegral_finsetSum_measure]
            simp only [lintegral_dirac]
            rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem
              (fun hi => (show ∀ j, x i ≠ x j from hi) i rfl) _,
              add_zero]
        _ = ∫⁻ y, ∫⁻ ω, g (y, N ω + Measure.dirac y) ∂P ∂Λ := h.lintegral_mecke hg
        _ = _ := by
            refine lintegral_congr_ae ?_
            have hnull : Λ {y | ¬ ∀ i, y ≠ x i} = 0 := by
              refine measure_mono_null (fun y hy => ?_) (measure_iUnion_null fun i => hdiff (x i))
              simp only [ne_eq, not_forall, not_not, mem_ofPred_eq] at hy
              obtain ⟨i, rfl⟩ := hy
              exact mem_iUnion.2 ⟨i, rfl⟩
            filter_upwards [ae_iff.2 hnull] with y hy
            simp only [g, indicator_of_mem (show y ∈ {y | ∀ i, y ≠ x i} from hy)]
    -- step 4: peel off the last coordinate of `Λ^{⊗(k+1)}`
    have hF : Measurable fun z : Fin (k + 1) → X =>
        ∫⁻ ω, f (z, N ω + ∑ i, Measure.dirac (z i)) ∂P :=
      Measurable.lintegral_prod_right' (f := fun q : (Fin (k + 1) → X) × Ω =>
        f (q.1, N q.2 + ∑ i, Measure.dirac (q.1 i)))
        (hf.comp (measurable_fst.prodMk ((h.measurable.comp measurable_snd).add
          (measurable_sum_dirac_fin.comp measurable_fst))))
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => Λ) (Fin.last k)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => X) (Fin.last k)
    have hFe : Measurable fun q => (fun z : Fin (k + 1) → X =>
        ∫⁻ ω, f (z, N ω + ∑ i, Measure.dirac (z i)) ∂P) (e.symm q) :=
      hF.comp e.symm.measurable
    have h4 : ∫⁻ z, ∫⁻ ω, f (z, N ω + ∑ i, Measure.dirac (z i)) ∂P ∂Measure.pi (fun _ => Λ) =
        ∫⁻ x, ∫⁻ y, ∫⁻ ω, f (Fin.snoc x y, N ω + Measure.dirac y + ∑ i, Measure.dirac (x i))
          ∂P ∂Λ ∂Measure.pi (fun _ => Λ) := by
      calc _ = ∫⁻ q, (fun z : Fin (k + 1) → X =>
              ∫⁻ ω, f (z, N ω + ∑ i, Measure.dirac (z i)) ∂P) (e.symm q)
              ∂Λ.prod (Measure.pi fun _ => Λ) :=
            ((MeasurePreserving.symm e mp).lintegral_comp_emb e.symm.measurableEmbedding _).symm
        _ = _ := lintegral_prod _ hFe.aemeasurable
        _ = _ := lintegral_lintegral_swap hFe.aemeasurable
        _ = _ := ?_
      refine lintegral_congr fun x => lintegral_congr fun y => lintegral_congr fun ω => ?_
      have hs : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => X) (Fin.last k)).symm
          (y, x) = Fin.snoc x y := by
        simp [MeasurableEquiv.piFinSuccAbove]
      rw [hs, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      congr 2
      abel
    rw [h1, ih hf', h4]
    exact lintegral_congr fun x => h3 x

/-- The set of injective `k`-tuples is measurable for a measurable diagonal. -/
theorem PoissonMecke.measurableSet_injective [MeasurableEq X] (k : ℕ) :
    MeasurableSet {x : Fin k → X | Function.Injective x} := by
  have e : {x : Fin k → X | Function.Injective x} =
      ⋂ i, ⋂ j, {x : Fin k → X | x i = x j → i = j} := by
    ext x
    simp [Function.Injective]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, imp_false]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

/-- For σ-finite `μ` on a space with a measurable diagonal, `factorialLIntegral μ k f` is the
integral of `f` against the product measure `μ^{⊗k}` restricted to the injective tuples. -/
theorem PoissonMecke.factorialLIntegral_eq_setLIntegral_pi [MeasurableEq X] (μ : Measure X)
    [SigmaFinite μ] (k : ℕ) {f : (Fin k → X) → ℝ≥0∞} (hf : Measurable f) :
    factorialLIntegral μ k f =
      ∫⁻ x in {x : Fin k → X | Function.Injective x}, f x ∂Measure.pi fun _ => μ := by
  induction k with
  | zero =>
    rw [show {x : Fin 0 → X | Function.Injective x} = univ from
      eq_univ_of_forall fun x => Function.injective_of_subsingleton x, Measure.restrict_univ,
      Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → X), lintegral_dirac' _ hf,
      factorialLIntegral_zero]
  | succ k ih =>
    let G : (Fin k → X) → X → ℝ≥0∞ := fun x y =>
      {y | ∀ i, y ≠ x i}.indicator (fun y => f (Fin.snoc x y)) y
    have hG : Measurable (Function.uncurry G) :=
      (hf.comp measurable_finSnoc).indicator
        (measurableSet_offDiag_snoc measurable_fst measurable_snd)
    have hint : Measurable fun x => ∫⁻ y, G x y ∂μ := hG.lintegral_prod_right
    rw [factorialLIntegral_succ, ih hint, ← lintegral_indicator (measurableSet_injective k),
      ← lintegral_indicator (measurableSet_injective (k + 1))]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => X) (Fin.last k)
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (Fin.last k)
    let F := {x : Fin (k + 1) → X | Function.Injective x}.indicator f
    have hFe : Measurable fun q => F (e.symm q) :=
      (hf.indicator (measurableSet_injective _)).comp e.symm.measurable
    have hs : ∀ x y, e.symm (y, x) = Fin.snoc x y := fun x y => by
      simp [e, MeasurableEquiv.piFinSuccAbove]
    symm
    calc ∫⁻ z, F z ∂Measure.pi (fun _ => μ)
        = ∫⁻ q, F (e.symm q) ∂μ.prod (Measure.pi fun _ => μ) :=
          ((MeasurePreserving.symm e mp).lintegral_comp_emb e.symm.measurableEmbedding _).symm
      _ = _ := lintegral_prod _ hFe.aemeasurable
      _ = _ := lintegral_lintegral_swap hFe.aemeasurable
      _ = _ := by
        refine lintegral_congr fun x => ?_
        simp only [hs, F, G]
        by_cases hx : Function.Injective x
        · rw [indicator_of_mem (show x ∈ {x : Fin k → X | Function.Injective x} from hx)]
          refine lintegral_congr fun y => ?_
          by_cases hy : ∀ i, y ≠ x i
          · rw [indicator_of_mem (show y ∈ {y | ∀ i, y ≠ x i} from hy),
              indicator_of_mem (show Fin.snoc x y ∈ {x : Fin (k + 1) → X | Function.Injective x}
                from Fin.snoc_injective_iff.2 ⟨hx, by rintro ⟨i, rfl⟩; exact hy i rfl⟩)]
          · rw [indicator_of_notMem (show y ∉ {y | ∀ i, y ≠ x i} from hy),
              indicator_of_notMem (show Fin.snoc x y ∉ {x : Fin (k + 1) → X | Function.Injective x}
                from fun h => hy fun i hi => (Fin.snoc_injective_iff.1 h).2 ⟨i, hi.symm⟩)]
        · rw [indicator_of_notMem (show x ∉ {x : Fin k → X | Function.Injective x} from hx)]
          refine (lintegral_congr fun y => ?_).trans lintegral_zero
          exact indicator_of_notMem
            (show Fin.snoc x y ∉ {x : Fin (k + 1) → X | Function.Injective x}
              from fun h => hx (Fin.snoc_injective_iff.1 h).1) _

end TauCeti.Probability

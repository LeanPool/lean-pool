/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.PoissonGirsanovMapping
public import LeanPool.StochasticAnalysisToolkit.Kakutani
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
public import Mathlib.Probability.Martingale.Convergence

/-!
# Kakutani's dichotomy for Poisson random measures with σ-finite intensity

Let `Λ` be a σ-finite measure on a measurable space `X` and `φ : X → ℝ≥0∞` measurable with
`0 < φ < ∞`, with `φΛ` also σ-finite. The Poisson laws `π = Po(Λ)` and `π_φ = Po(φΛ)` (Tau Ceti's `Measure.poissonLaw`)
are mutually absolutely continuous if `∫ (1 - √φ)² dΛ < ∞` and mutually singular otherwise.
In the equivalent case `d π_φ / d π` is the `L¹(π)` limit of the localised densities
`Λ_φ^{B_n}(ξ) = exp (Λ(B_n) - (φΛ)(B_n)) ∏_{x ∈ ξ ∩ B_n} φ(x)` along any `B_n ↑ X` of finite
`Λ`- and `φΛ`-mass, and the Girsanov identity `E_π[f(Γξ) Z(ξ)] = E_π[f(ξ)]`, `Γξ = γ_# ξ`,
holds with `Z = d π_φ / d π` when `γ` sends `φΛ` to `Λ`.

## Main results

* `hellingerAffinity_poissonLaw_withDensity`: for finite `Λ` and `φΛ`,
  `H(Po(Λ), Po(φΛ)) = exp (-(1/2) ∫ (1 - √φ)² dΛ)`.
* `map_restrict_poissonLaw`, `poissonLaw_eq_map_sum`: on a countable measurable partition
  `(B_i)`, `ξ ↦ (ξ|_{B_i})_i` sends `Po(Λ)` to `⊗_i Po(Λ|_{B_i})`, and summation sends it back.
* `poissonLaw_withDensity_equivalent`, `poissonLaw_mutuallySingular_withDensity`,
  `poissonLaw_withDensity_absolutelyContinuous_iff`,
  `poissonLaw_absolutelyContinuous_withDensity_iff`,
  `poissonLaw_mutuallySingular_withDensity_iff`,
  `poissonLaw_withDensity_equivalent_or_mutuallySingular`: the dichotomy.
* `poissonLaw_withDensity_equivalent_of_lintegral_abs`: equivalence under
  `∫ |φ - 1| dΛ < ∞`, since `(1 - √φ)² ≤ |φ - 1|`.
* `poissonLawDensityOn_ae_eq_condExp`, `tendsto_eLpNorm_poissonLawDensityOn_sub_rnDeriv`: the
  localised density is the conditional expectation of `d π_φ / d π` given `ξ|_B`, and converges
  to it in `L¹(π)` (Lévy's upward theorem for the filtration `restrictFiltration`).
* `lintegral_comp_map_mul_rnDeriv_poissonLaw`, `integral_comp_map_mul_rnDeriv_poissonLaw`,
  `IsPoissonRandomMeasure.lintegral_comp_map_mul_rnDeriv_poissonLaw`: the Girsanov identity.

## Proof

Cut `X` into disjoint cells `B_i` of finite `Λ`- and `φΛ`-mass. Restrictions of a Poisson random
measure to disjoint sets are independent (Tau Ceti's `IsPoissonRandomMeasure.iIndepFun_restrict`),
so `π` and `π_φ` are images under `η ↦ ∑_i η_i` of the products `⊗ Po(Λ|_{B_i})` and
`⊗ Po(φΛ|_{B_i})`, whose factors are equivalent (`Measure.poissonLaw_withDensity_equiv`).
Kakutani's theorem (`ProbabilityTheory.Kakutani`) applies with
`∏_i H_i = exp (-(1/2) ∑_i ∫_{B_i} (1 - √φ)² dΛ)`. The affinity of one cell is computed from the
finite-intensity density `Λ_φ`: `√Λ_φ = exp (∫ √φ dΛ - (Λ(X) + ∫ φ dΛ)/2) Λ_{√φ}` and
`E_π Λ_{√φ} = 1`.

## References

* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224,
  doi:10.2307/1969123.
* Y. Takahashi, *Absolute continuity of Poisson random fields*, Publ. Res. Inst. Math. Sci. 26
  (1990), 629–647, doi:10.2977/prims/1195170849 (the Radon case).
* L. Leskelä, *Information divergences and likelihood ratios of Poisson processes and point
  patterns*, arXiv:2404.00294, Theorems 5.5–5.6 (general measurable spaces).
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2017),
  doi:10.1017/9781316104477 (Poisson processes, restrictions and independence).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability MeasureTheory.Measure Filter Topology
open ProbabilityTheory.Kakutani
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- `Λ_φ(ξ)` as a real exponential. -/
theorem toReal_poissonLawDensity (Λ : Measure X) (φ : X → ℝ≥0∞) (ξ : Measure X) :
    (poissonLawDensity Λ φ ξ).toReal = Real.exp ((Λ univ).toReal -
      (Λ.withDensity φ univ).toReal +
      ((∫⁻ x, ENNReal.ofReal (Real.log (φ x).toReal) ∂ξ).toReal -
        (∫⁻ x, ENNReal.ofReal (-Real.log (φ x).toReal) ∂ξ).toReal)) := by
  rw [poissonLawDensity, atomProd, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]

/-- The square root of the Girsanov density `Λ_φ` is a multiple of the Girsanov density of
`√φ`: `√Λ_φ(ξ) = exp (∫ √φ dΛ - (Λ(X) + ∫ φ dΛ) / 2) · Λ_{√φ}(ξ)`. -/
theorem sqrt_toReal_poissonLawDensity (Λ : Measure X) (φ : X → ℝ≥0∞) (ξ : Measure X) :
    √(poissonLawDensity Λ φ ξ).toReal =
      Real.exp ((Λ.withDensity (fun x => ENNReal.ofReal √(φ x).toReal) univ).toReal -
        ((Λ univ).toReal + (Λ.withDensity φ univ).toReal) / 2) *
      (poissonLawDensity Λ (fun x => ENNReal.ofReal √(φ x).toReal) ξ).toReal := by
  have hlog (x : X) : Real.log (ENNReal.ofReal √(φ x).toReal).toReal =
      Real.log (φ x).toReal / 2 := by
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.log_sqrt ENNReal.toReal_nonneg]
  have hhalf (a : ℝ) : ENNReal.ofReal (a / 2) = ENNReal.ofReal a / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hint (g : X → ℝ) : (∫⁻ x, ENNReal.ofReal (g x / 2) ∂ξ).toReal =
      (∫⁻ x, ENNReal.ofReal (g x) ∂ξ).toReal / 2 := by
    simp_rw [hhalf, div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by simp), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
  rw [toReal_poissonLawDensity, toReal_poissonLawDensity, ← Real.exp_half, ← Real.exp_add]
  simp_rw [hlog, ← neg_div]
  rw [hint, hint]
  congr 1
  ring


/-- `∫ √φ dΛ ≤ Λ(X) + ∫ φ dΛ`. -/
theorem lintegral_ofReal_sqrt_le (Λ : Measure X) {φ : X → ℝ≥0∞} (hφt : ∀ x, φ x ≠ ∞) :
    ∫⁻ x, ENNReal.ofReal √(φ x).toReal ∂Λ ≤ Λ univ + ∫⁻ x, φ x ∂Λ := by
  rw [← lintegral_one, ← lintegral_add_left measurable_const]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_toReal (hφt x), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
    ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  set t := (φ x).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t, sq_nonneg (√t - 1)]

/-- **Hellinger affinity of Poisson laws** of finite intensities `Λ` and `φΛ`:
`H(Po(Λ), Po(φΛ)) = exp (-(1/2) ∫ (1 - √φ)² dΛ)`. -/
theorem hellingerAffinity_poissonLaw_withDensity (Λ : Measure X) [IsFiniteMeasure Λ]
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) [IsFiniteMeasure (Λ.withDensity φ)]
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) :
    TauCeti.hellingerAffinity Λ.poissonLaw (Λ.withDensity φ).poissonLaw =
      Real.exp (-(∫ x, (1 - √(φ x).toReal) ^ 2 ∂Λ) / 2) := by
  set ψ : X → ℝ≥0∞ := fun x => ENNReal.ofReal √(φ x).toReal
  have hψ : Measurable ψ := by fun_prop
  have hφfin : ∫⁻ x, φ x ∂Λ ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact measure_ne_top _ _
  have hψfin : ∫⁻ x, ψ x ∂Λ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hφfin⟩)
      (lintegral_ofReal_sqrt_le Λ hφt)
  have : IsFiniteMeasure (Λ.withDensity ψ) := isFiniteMeasure_withDensity hψfin
  have hψ0 : ∀ x, ψ x ≠ 0 := fun x => by
    simp only [ψ, ne_eq, ENNReal.ofReal_eq_zero, not_le, Real.sqrt_pos]
    exact ENNReal.toReal_pos (hφ0 x) (hφt x)
  have hψt : ∀ x, ψ x ≠ ∞ := fun x => ENNReal.ofReal_ne_top
  set P := Λ.poissonLaw
  have hD := measurable_poissonLawDensity Λ hφ
  have hDψ := measurable_poissonLawDensity Λ hψ
  have hQ := poissonLaw_withDensity_eq Λ hφ hφ0 hφt
  have hac := (poissonLaw_withDensity_equiv Λ hφ hφ0 hφt).1
  rw [hellingerAffinity_eq_integral_sqrt_rnDeriv hac]
  have hrn := Measure.rnDeriv_withDensity P hD
  rw [← hQ] at hrn
  rw [integral_congr_ae (hrn.mono fun ξ h => by rw [h])]
  simp_rw [sqrt_toReal_poissonLawDensity]
  rw [integral_const_mul]
  have h1 : ∫ ξ, (poissonLawDensity Λ ψ ξ).toReal ∂P = 1 := by
    rw [integral_toReal hDψ.aemeasurable
      (.of_forall fun ξ => (poissonLawDensity_ne_top Λ ψ ξ).lt_top),
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← poissonLaw_withDensity_eq Λ hψ hψ0 hψt, measure_univ, ENNReal.toReal_one]
  rw [h1, mul_one]
  congr 1
  have hsq (x : X) : (1 - √(φ x).toReal) ^ 2 = 1 - 2 * √(φ x).toReal + (φ x).toReal := by
    rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg]; ring
  have hiψ : Integrable (fun x => √(φ x).toReal) Λ := by
    have := integrable_toReal_of_lintegral_ne_top hψ.aemeasurable hψfin
    simpa only [ψ, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using this
  have hiφ : Integrable (fun x => (φ x).toReal) Λ :=
    integrable_toReal_of_lintegral_ne_top hφ.aemeasurable hφfin
  simp_rw [hsq]
  rw [integral_add (f := fun x => 1 - 2 * √(φ x).toReal) (g := fun x => (φ x).toReal)
      ((integrable_const _).sub (hiψ.const_mul 2)) hiφ,
    integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => 2 * √(φ x).toReal)
      (integrable_const _) (hiψ.const_mul 2), integral_const_mul, integral_const,
    smul_eq_mul, mul_one, withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    integral_toReal hφ.aemeasurable (.of_forall fun x => (hφt x).lt_top), measureReal_def]
  have : (∫⁻ x, ψ x ∂Λ).toReal = ∫ x, √(φ x).toReal ∂Λ := by
    rw [← integral_toReal hψ.aemeasurable (.of_forall fun x => (hψt x).lt_top)]
    simp only [ψ, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  rw [this]
  ring


/-- On a countable disjoint measurable family `(B_i)`, the restrictions `(ξ|_{B_i})_i` of a
Poisson random measure are independent Poisson random measures: their joint law is
`⊗_i Po(Λ|_{B_i})`. -/
theorem map_restrict_poissonLaw (Λ : Measure X) [SigmaFinite Λ] {B : ℕ → Set X}
    (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Function.onFun Disjoint B)) :
    Λ.poissonLaw.map (fun ξ i => ξ.restrict (B i)) =
      Measure.infinitePi (fun i => (Λ.restrict (B i)).poissonLaw) := by
  have hπ := isPoissonRandomMeasure_poissonLaw Λ
  have hind := hπ.iIndepFun_restrict hB hd
  simp only [id_eq] at hind
  rw [hind.map_fun_eq_infinitePi_map fun i => Measure.measurable_restrict (hB i)]
  congr 1
  funext i
  have := (hπ.restrict (hB i)).hasLaw_poissonLaw.map_eq
  simpa only [id_eq] using this

/-- On a countable measurable partition `(B_i)` of `X`, `Po(Λ)` is the image of
`⊗_i Po(Λ|_{B_i})` under `η ↦ ∑_i η_i`. -/
theorem poissonLaw_eq_map_sum (Λ : Measure X) [SigmaFinite Λ] {B : ℕ → Set X}
    (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Function.onFun Disjoint B))
    (hU : ⋃ i, B i = univ) :
    Λ.poissonLaw = (Measure.infinitePi fun i => (Λ.restrict (B i)).poissonLaw).map
      (fun η => Measure.sum η) := by
  rw [← map_restrict_poissonLaw Λ hB hd,
    Measure.map_map TauCeti.MeasureTheory.measurable_measure_sum
    (Measurable.of_eval fun i => Measure.measurable_restrict (hB i))]
  have : ((fun η : ℕ → Measure X => Measure.sum η) ∘ fun ξ i => ξ.restrict (B i)) = id := by
    funext ξ
    simp only [Function.comp_apply, id_eq]
    rw [← Measure.restrict_iUnion hd hB, hU, Measure.restrict_univ]
  rw [this, Measure.map_id]

/-- Mutual singularity of the images under a measurable map implies that of the measures. -/
theorem mutuallySingular_of_map_map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ ν : Measure Y} {f : Y → Z} (hf : Measurable f) (h : μ.map f ⟂ₘ ν.map f) : μ ⟂ₘ ν := by
  obtain ⟨s, hs, h1, h2⟩ := h
  refine ⟨f ⁻¹' s, hf hs, ?_, ?_⟩
  · rwa [Measure.map_apply hf hs] at h1
  · rwa [Measure.map_apply hf hs.compl, preimage_compl] at h2

/-- `(1 - √t)² ≤ 1 + t`. -/
theorem ofReal_one_sub_sqrt_sq_le {t : ℝ≥0∞} (ht : t ≠ ∞) :
    ENNReal.ofReal ((1 - √t.toReal) ^ 2) ≤ 1 + t := by
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
    ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ t.toReal := ENNReal.toReal_nonneg
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg t.toReal]


section SigmaFinite

variable {Λ : Measure X} [SigmaFinite Λ] {φ : X → ℝ≥0∞}

/-- A countable measurable partition of `X` into cells of finite `Λ`- and `φΛ`-mass. -/
theorem exists_partition_withDensity (hφt : ∀ x, φ x ≠ ∞) :
    ∃ B : ℕ → Set X, (∀ i, MeasurableSet (B i)) ∧ Pairwise (Function.onFun Disjoint B) ∧
      ⋃ i, B i = univ ∧ (∀ i, Λ (B i) ≠ ∞) ∧ ∀ i, ∫⁻ x in B i, φ x ∂Λ ≠ ∞ := by
  have : SigmaFinite (Λ.withDensity φ) := SigmaFinite.withDensity_of_ne_top' hφt
  set μ := Λ + Λ.withDensity φ
  have hB : ∀ i, MeasurableSet (disjointed (spanningSets μ) i) :=
    MeasurableSet.disjointed (measurableSet_spanningSets μ)
  have hfin (i : ℕ) : μ (disjointed (spanningSets μ) i) ≠ ∞ :=
    ((measure_mono (disjointed_subset _ i)).trans_lt (measure_spanningSets_lt_top μ i)).ne
  refine ⟨disjointed (spanningSets μ), hB, disjoint_disjointed _,
    by rw [iUnion_disjointed, iUnion_spanningSets], fun i => ?_, fun i => ?_⟩
  · refine ne_top_of_le_ne_top (hfin i) ?_
    rw [add_apply]
    exact le_self_add
  · refine ne_top_of_le_ne_top (hfin i) ?_
    rw [add_apply, ← withDensity_apply _ (hB i)]
    exact le_add_self

/-- On a partition into cells `B_i` of finite `Λ`- and `φΛ`-mass, the product of the Hellinger
affinities of the restricted Poisson laws has a positive infimum iff `∫ (1 - √φ)² dΛ < ∞`. -/
theorem iInf_prod_hellingerAffinity_poissonLaw_pos_iff (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) {B : ℕ → Set X} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (Function.onFun Disjoint B)) (hU : ⋃ i, B i = univ)
    (hΛB : ∀ i, Λ (B i) ≠ ∞) (hφB : ∀ i, ∫⁻ x in B i, φ x ∂Λ ≠ ∞) :
    haveI := fun i => isFiniteMeasure_restrict.2 (hΛB i)
    haveI := fun i => isFiniteMeasure_withDensity (μ := Λ.restrict (B i)) (hφB i)
    0 < ⨅ n, ∏ i ∈ Finset.range n, TauCeti.hellingerAffinity (Λ.restrict (B i)).poissonLaw
        ((Λ.restrict (B i)).withDensity φ).poissonLaw ↔
      ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ ≠ ∞ := by
  have := fun i => isFiniteMeasure_restrict.2 (hΛB i)
  have := fun i => isFiniteMeasure_withDensity (μ := Λ.restrict (B i)) (hφB i)
  set f : X → ℝ≥0∞ := fun x => ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2)
  have hf : Measurable f := by fun_prop
  have hfB (i : ℕ) : ∫⁻ x in B i, f x ∂Λ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hΛB i, hφB i⟩) ?_
    calc ∫⁻ x in B i, f x ∂Λ ≤ ∫⁻ x in B i, (1 + φ x) ∂Λ :=
          lintegral_mono fun x => ofReal_one_sub_sqrt_sq_le (hφt x)
      _ = Λ (B i) + ∫⁻ x in B i, φ x ∂Λ := by
          rw [lintegral_add_left measurable_const, lintegral_one, Measure.restrict_apply_univ]
  set D : ℕ → ℝ := fun i => ∫ x in B i, (1 - √(φ x).toReal) ^ 2 ∂Λ
  have hD (i : ℕ) : D i = (∫⁻ x in B i, f x ∂Λ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
      (by fun_prop : Measurable fun x => (1 - √(φ x).toReal) ^ 2).aestronglyMeasurable
  have hH (i : ℕ) : TauCeti.hellingerAffinity (Λ.restrict (B i)).poissonLaw
      ((Λ.restrict (B i)).withDensity φ).poissonLaw = Real.exp (-D i / 2) :=
    hellingerAffinity_poissonLaw_withDensity _ hφ hφ0 hφt
  simp_rw [hH]
  rw [iInf_prod_exp_pos_iff_summable fun i => integral_nonneg fun _ => sq_nonneg _]
  have htsum : ∑' i, ∫⁻ x in B i, f x ∂Λ = ∫⁻ x, f x ∂Λ := by
    rw [← lintegral_iUnion hB hd, hU, Measure.restrict_univ]
  simp only [D] at hD
  simp only [hD]
  constructor
  · intro hs
    rw [← htsum]
    have := ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hs
    simp only [ENNReal.ofReal_toReal (hfB _)] at this
    rw [← this]
    exact ENNReal.ofReal_ne_top
  · intro h
    rw [← htsum] at h
    exact ENNReal.summable_toReal h


/-- The Kakutani alternative for the Poisson laws `Po(Λ)` and `Po(φΛ)`: equivalent if
`∫ (1 - √φ)² dΛ < ∞`, mutually singular if it is infinite. -/
theorem poissonLaw_kakutani_aux (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)] :
    (∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ ≠ ∞ →
      (Λ.withDensity φ).poissonLaw ≪ Λ.poissonLaw ∧
        Λ.poissonLaw ≪ (Λ.withDensity φ).poissonLaw) ∧
    (∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ = ∞ →
      Λ.poissonLaw ⟂ₘ (Λ.withDensity φ).poissonLaw) := by
  obtain ⟨B, hB, hd, hU, hΛB, hφB⟩ := exists_partition_withDensity (Λ := Λ) hφt
  have := fun i => isFiniteMeasure_restrict.2 (hΛB i)
  have := fun i => isFiniteMeasure_withDensity (μ := Λ.restrict (B i)) (hφB i)
  have hiff := iInf_prod_hellingerAffinity_poissonLaw_pos_iff hφ hφ0 hφt hB hd hU hΛB hφB
  have hac : ∀ i, ((Λ.restrict (B i)).withDensity φ).poissonLaw ≪
      (Λ.restrict (B i)).poissonLaw := fun i =>
    (poissonLaw_withDensity_equiv _ hφ hφ0 hφt).1
  have hac' : ∀ i, (Λ.restrict (B i)).poissonLaw ≪
      ((Λ.restrict (B i)).withDensity φ).poissonLaw := fun i =>
    (poissonLaw_withDensity_equiv _ hφ hφ0 hφt).2
  have hπ := poissonLaw_eq_map_sum Λ hB hd hU
  have hπφ := poissonLaw_eq_map_sum (Λ.withDensity φ) hB hd hU
  have hR := map_restrict_poissonLaw Λ hB hd
  have hRφ := map_restrict_poissonLaw (Λ.withDensity φ) hB hd
  have hcell (i : ℕ) : ((Λ.withDensity φ).restrict (B i)).poissonLaw =
      ((Λ.restrict (B i)).withDensity φ).poissonLaw :=
    poissonLaw_congr (restrict_withDensity (hB i) φ)
  simp_rw [hcell] at hπφ hRφ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := (infinitePi_equivalent_iff hac hac').2 (hiff.2 h)
    rw [hπ, hπφ]
    exact ⟨h1.map TauCeti.MeasureTheory.measurable_measure_sum,
      h2.map TauCeti.MeasureTheory.measurable_measure_sum⟩
  · have h0 : ⨅ n, ∏ i ∈ Finset.range n, TauCeti.hellingerAffinity
        (Λ.restrict (B i)).poissonLaw ((Λ.restrict (B i)).withDensity φ).poissonLaw = 0 :=
      (iInf_prod_hellingerAffinity_nonneg.lt_or_eq.resolve_left fun hpos =>
        hiff.1 hpos h).symm
    have hs := (infinitePi_mutuallySingular_iff hac).2 h0
    rw [← hR, ← hRφ] at hs
    exact mutuallySingular_of_map_map
      (Measurable.of_eval fun i => Measure.measurable_restrict (hB i)) hs


/-- The filtration of `Measure X` generated by the restrictions `ξ ↦ ξ|_{B_n}` to an increasing
sequence of measurable sets. -/
noncomputable def restrictFiltration {B : ℕ → Set X} (hB : ∀ n, MeasurableSet (B n))
    (hmono : Monotone B) :
    Filtration ℕ (inferInstance : MeasurableSpace (Measure X)) where
  seq n := MeasurableSpace.comap (fun ξ : Measure X => ξ.restrict (B n)) inferInstance
  mono' n m hnm := by
    refine Measurable.comap_le ?_
    have : (fun ξ : Measure X => ξ.restrict (B n)) =
        (fun ξ : Measure X => ξ.restrict (B n)) ∘ fun ξ : Measure X => ξ.restrict (B m) := by
      funext ξ
      simp only [Function.comp_apply, Measure.restrict_restrict (hB n),
        inter_eq_left.2 (hmono hnm)]
    rw [this]
    exact (Measure.measurable_restrict (hB n)).comp (comap_measurable _)
  le' n := (Measure.measurable_restrict (hB n)).comap_le

/-- The restrictions to `B_n ↑ X` generate the σ-algebra of `Measure X`. -/
theorem iSup_restrictFiltration {B : ℕ → Set X} (hB : ∀ n, MeasurableSet (B n))
    (hmono : Monotone B) (hU : ⋃ n, B n = univ) :
    ⨆ n, restrictFiltration hB hmono n = (inferInstance : MeasurableSpace (Measure X)) := by
  refine le_antisymm (iSup_le (restrictFiltration hB hmono).le) ?_
  have : Measurable[⨆ n, restrictFiltration hB hmono n] (id : Measure X → Measure X) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : (fun ξ : Measure X => id ξ s) = fun ξ => ⨆ n, ξ.restrict (B n) s := by
      funext ξ
      rw [id_eq, ← Measure.restrict_iUnion_apply_eq_iSup hmono.directed_le hs, hU,
        Measure.restrict_univ]
    rw [heq]
    refine Measurable.iSup fun n => ?_
    exact ((Measure.measurable_coe hs).comp (comap_measurable _)).mono
      (le_iSup (fun n => restrictFiltration hB hmono n) n) le_rfl
  have h := this.comap_le
  rwa [MeasurableSpace.comap_id] at h


/-- Conditionally on the restriction to a set `B` of finite `Λ`- and `φΛ`-mass, the density
`d Po(φΛ) / d Po(Λ)` is the localised density `Λ_φ^B(ξ) = Λ_φ(ξ|_B)` computed for `Λ|_B`. -/
theorem poissonLawDensityOn_ae_eq_condExp (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)]
    (hac : (Λ.withDensity φ).poissonLaw ≪ Λ.poissonLaw) {B : Set X} (hB : MeasurableSet B)
    (hΛB : Λ B ≠ ∞) (hφB : ∫⁻ x in B, φ x ∂Λ ≠ ∞) :
    (fun ξ => (poissonLawDensityOn Λ B φ ξ).toReal) =ᵐ[Λ.poissonLaw]
      Λ.poissonLaw[fun ξ => ((Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw ξ).toReal |
        MeasurableSpace.comap (fun ξ : Measure X => ξ.restrict B) inferInstance] := by
  have : IsFiniteMeasure (Λ.restrict B) := isFiniteMeasure_restrict.2 hΛB
  have : IsFiniteMeasure ((Λ.restrict B).withDensity φ) := isFiniteMeasure_withDensity hφB
  have hR : Measurable fun ξ : Measure X => ξ.restrict B := Measure.measurable_restrict hB
  have hm : Λ.poissonLaw.map (fun ξ => ξ.restrict B) = (Λ.restrict B).poissonLaw := by
    have := ((isPoissonRandomMeasure_poissonLaw Λ).restrict hB).hasLaw_poissonLaw.map_eq
    simpa only [id_eq] using this
  have hmφ : (Λ.withDensity φ).poissonLaw.map (fun ξ => ξ.restrict B) =
      ((Λ.restrict B).withDensity φ).poissonLaw := by
    have := ((isPoissonRandomMeasure_poissonLaw (Λ.withDensity φ)).restrict
      hB).hasLaw_poissonLaw.map_eq
    simp only [id_eq] at this
    rw [this]
    exact poissonLaw_congr (restrict_withDensity hB φ)
  have : SigmaFinite (Λ.poissonLaw.map fun ξ => ξ.restrict B) := by rw [hm]; infer_instance
  have hce := toReal_rnDeriv_map hac hR
  refine (Filter.EventuallyEq.trans ?_ hce)
  rw [hmφ, hm, poissonLaw_withDensity_eq _ hφ hφ0 hφt]
  have hrn := Measure.rnDeriv_withDensity (Λ.restrict B).poissonLaw
    (measurable_poissonLawDensity (Λ.restrict B) hφ)
  rw [← hm] at hrn
  filter_upwards [ae_of_ae_map hR.aemeasurable hrn] with ξ hξ
  rw [hm] at hξ
  rw [hξ, poissonLawDensityOn]


/-- **The density of `Po(φΛ)` against `Po(Λ)` is the `L¹` limit of the localised densities**:
if `Po(φΛ) ≪ Po(Λ)` and `B_n ↑ X` with `Λ(B_n) < ∞` and `∫_{B_n} φ dΛ < ∞`, then
`Λ_φ^{B_n}(ξ) = exp (Λ(B_n) - (φΛ)(B_n)) ∏_{x ∈ ξ ∩ B_n} φ(x)` tends to `d Po(φΛ) / d Po(Λ)`
in `L¹(Po(Λ))` (Lévy's upward theorem). -/
theorem tendsto_eLpNorm_poissonLawDensityOn_sub_rnDeriv (hφ : Measurable φ)
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)]
    (hac : (Λ.withDensity φ).poissonLaw ≪ Λ.poissonLaw) {B : ℕ → Set X}
    (hB : ∀ n, MeasurableSet (B n)) (hmono : Monotone B) (hU : ⋃ n, B n = univ)
    (hΛB : ∀ n, Λ (B n) ≠ ∞) (hφB : ∀ n, ∫⁻ x in B n, φ x ∂Λ ≠ ∞) :
    Tendsto (fun n => eLpNorm (fun ξ => (poissonLawDensityOn Λ (B n) φ ξ).toReal -
      ((Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw ξ).toReal) 1 Λ.poissonLaw)
      atTop (𝓝 0) := by
  set ℱ := restrictFiltration hB hmono
  set g : Measure X → ℝ := fun ξ => ((Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw ξ).toReal
  have hg : Integrable g Λ.poissonLaw := Measure.integrable_toReal_rnDeriv
  have hgm : StronglyMeasurable[⨆ n, ℱ n] g := by
    rw [iSup_restrictFiltration hB hmono hU]
    exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable
  refine (hg.tendsto_eLpNorm_condExp hgm).congr fun n => eLpNorm_congr_ae ?_
  exact (poissonLawDensityOn_ae_eq_condExp hφ hφ0 hφt hac (hB n) (hΛB n) (hφB n)).symm.sub
    (Filter.EventuallyEq.refl _ _)


/-- An increasing sequence `B_n ↑ X` of measurable sets of finite `Λ`- and `φΛ`-mass. -/
theorem exists_monotone_withDensity (hφt : ∀ x, φ x ≠ ∞) :
    ∃ B : ℕ → Set X, (∀ n, MeasurableSet (B n)) ∧ Monotone B ∧ ⋃ n, B n = univ ∧
      (∀ n, Λ (B n) ≠ ∞) ∧ ∀ n, ∫⁻ x in B n, φ x ∂Λ ≠ ∞ := by
  have : SigmaFinite (Λ.withDensity φ) := SigmaFinite.withDensity_of_ne_top' hφt
  set μ := Λ + Λ.withDensity φ
  refine ⟨spanningSets μ, measurableSet_spanningSets μ, monotone_spanningSets μ,
    iUnion_spanningSets μ, fun n => ?_, fun n => ?_⟩
  · refine ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne ?_
    rw [add_apply]
    exact le_self_add
  · refine ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne ?_
    rw [add_apply, ← withDensity_apply _ (measurableSet_spanningSets μ n)]
    exact le_add_self

/-- **Kakutani's theorem for Poisson laws, equivalent case**: if `∫ (1 - √φ)² dΛ < ∞`, the
Poisson laws with intensities `φΛ` and `Λ` are mutually absolutely continuous. -/
theorem poissonLaw_withDensity_equivalent (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)]
    (h : ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ ≠ ∞) :
    (Λ.withDensity φ).poissonLaw ≪ Λ.poissonLaw ∧ Λ.poissonLaw ≪ (Λ.withDensity φ).poissonLaw :=
  (poissonLaw_kakutani_aux hφ hφ0 hφt).1 h

/-- **Kakutani's theorem for Poisson laws, singular case**: if `∫ (1 - √φ)² dΛ = ∞`, the
Poisson laws with intensities `Λ` and `φΛ` are mutually singular. -/
theorem poissonLaw_mutuallySingular_withDensity (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)]
    (h : ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ = ∞) :
    Λ.poissonLaw ⟂ₘ (Λ.withDensity φ).poissonLaw :=
  (poissonLaw_kakutani_aux hφ hφ0 hφt).2 h

/-- `Po(φΛ) ≪ Po(Λ)` iff `∫ (1 - √φ)² dΛ < ∞`. -/
theorem poissonLaw_withDensity_absolutelyContinuous_iff (hφ : Measurable φ)
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)] :
    (Λ.withDensity φ).poissonLaw ≪ Λ.poissonLaw ↔
      ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ ≠ ∞ := by
  refine ⟨fun hac h => ?_, fun h => (poissonLaw_withDensity_equivalent hφ hφ0 hφt h).1⟩
  exact IsProbabilityMeasure.ne_zero _ (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    hac (poissonLaw_mutuallySingular_withDensity hφ hφ0 hφt h).symm)

/-- `Po(Λ) ≪ Po(φΛ)` iff `∫ (1 - √φ)² dΛ < ∞`. -/
theorem poissonLaw_absolutelyContinuous_withDensity_iff (hφ : Measurable φ)
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)] :
    Λ.poissonLaw ≪ (Λ.withDensity φ).poissonLaw ↔
      ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ ≠ ∞ := by
  refine ⟨fun hac h => ?_, fun h => (poissonLaw_withDensity_equivalent hφ hφ0 hφt h).2⟩
  exact IsProbabilityMeasure.ne_zero _ (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    hac (poissonLaw_mutuallySingular_withDensity hφ hφ0 hφt h))

/-- `Po(Λ) ⟂ Po(φΛ)` iff `∫ (1 - √φ)² dΛ = ∞`. -/
theorem poissonLaw_mutuallySingular_withDensity_iff (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)] :
    Λ.poissonLaw ⟂ₘ (Λ.withDensity φ).poissonLaw ↔
      ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ = ∞ := by
  refine ⟨fun hs => ?_, poissonLaw_mutuallySingular_withDensity hφ hφ0 hφt⟩
  by_contra h
  exact IsProbabilityMeasure.ne_zero _ (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    (poissonLaw_withDensity_equivalent hφ hφ0 hφt h).2 hs)

/-- **Dichotomy**: the Poisson laws with intensities `Λ` and `φΛ` are either equivalent or
mutually singular. -/
theorem poissonLaw_withDensity_equivalent_or_mutuallySingular (hφ : Measurable φ)
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)] :
    ((Λ.withDensity φ).poissonLaw ≪ Λ.poissonLaw ∧
      Λ.poissonLaw ≪ (Λ.withDensity φ).poissonLaw) ∨
      Λ.poissonLaw ⟂ₘ (Λ.withDensity φ).poissonLaw := by
  by_cases h : ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ = ∞
  · exact .inr (poissonLaw_mutuallySingular_withDensity hφ hφ0 hφt h)
  · exact .inl (poissonLaw_withDensity_equivalent hφ hφ0 hφt h)

/-- `(1 - √t)² ≤ |t - 1|`. -/
theorem ofReal_one_sub_sqrt_sq_le_abs (t : ℝ≥0∞) :
    ENNReal.ofReal ((1 - √t.toReal) ^ 2) ≤ ENNReal.ofReal |t.toReal - 1| := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ t.toReal := ENNReal.toReal_nonneg
  have hs := Real.sq_sqrt h0
  have hs0 := Real.sqrt_nonneg t.toReal
  rcases le_total (√t.toReal) 1 with h | h
  · rw [abs_of_nonpos (by nlinarith)]
    nlinarith
  · rw [abs_of_nonneg (by nlinarith)]
    nlinarith

/-- **Equivalence of Poisson laws under `∫ |φ - 1| dΛ < ∞`**, a sufficient condition since
`(1 - √φ)² ≤ |φ - 1|`. -/
theorem poissonLaw_withDensity_equivalent_of_lintegral_abs (hφ : Measurable φ)
    (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)]
    (h : ∫⁻ x, ENNReal.ofReal |(φ x).toReal - 1| ∂Λ ≠ ∞) :
    (Λ.withDensity φ).poissonLaw ≪ Λ.poissonLaw ∧ Λ.poissonLaw ≪ (Λ.withDensity φ).poissonLaw :=
  poissonLaw_withDensity_equivalent hφ hφ0 hφt
    (ne_top_of_le_ne_top h (lintegral_mono fun x => ofReal_one_sub_sqrt_sq_le_abs (φ x)))

/-- Under `∫ (1 - √φ)² dΛ < ∞`, `Po(φΛ)` has the density `d Po(φΛ) / d Po(Λ)`. -/
theorem poissonLaw_withDensity_eq_withDensity_rnDeriv (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)]
    (h : ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ ≠ ∞) :
    (Λ.withDensity φ).poissonLaw =
      Λ.poissonLaw.withDensity ((Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw) :=
  (Measure.withDensity_rnDeriv_eq _ _ (poissonLaw_withDensity_equivalent hφ hφ0 hφt h).1).symm

/-- **Girsanov theorem with a deterministic factor, σ-finite intensity, under
`∫ (1 - √φ)² dΛ < ∞`**: if `γ` sends `φΛ` to `Λ` and `Z = d Po(φΛ) / d Po(Λ)`, then
`E_π[f(Γξ) Z(ξ)] = E_π[f(ξ)]` for every measurable `f ≥ 0`, with `Γξ = γ_# ξ`. -/
theorem lintegral_comp_map_mul_rnDeriv_poissonLaw (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)]
    (h : ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ ≠ ∞) {γ : X → X}
    (hγ : Measurable γ) (hmap : (Λ.withDensity φ).map γ = Λ) {f : Measure X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ξ, f (ξ.map γ) * (Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw ξ ∂Λ.poissonLaw =
      ∫⁻ ξ, f ξ ∂Λ.poissonLaw := by
  have : SigmaFinite ((Λ.withDensity φ).map γ) := by rw [hmap]; infer_instance
  have hm : (Λ.withDensity φ).poissonLaw.map (fun ξ => ξ.map γ) = Λ.poissonLaw := by
    rw [map_poissonLaw _ hγ]
    exact poissonLaw_congr hmap
  have hZ := poissonLaw_withDensity_eq_withDensity_rnDeriv hφ hφ0 hφt h
  have hg : Measurable fun ξ : Measure X => f (ξ.map γ) := hf.comp (Measure.measurable_map γ hγ)
  calc ∫⁻ ξ, f (ξ.map γ) * (Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw ξ ∂Λ.poissonLaw
      = ∫⁻ ξ, f (ξ.map γ) ∂(Λ.poissonLaw.withDensity
          ((Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw)) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) hg]
        exact lintegral_congr fun ξ => by simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ ξ, f (ξ.map γ) ∂(Λ.withDensity φ).poissonLaw := by rw [← hZ]
    _ = ∫⁻ ξ, f ξ ∂Λ.poissonLaw := by
        rw [← lintegral_map hf (Measure.measurable_map γ hγ), hm]


/-- **Girsanov theorem, σ-finite intensity, under `∫ (1 - √φ)² dΛ < ∞`**, real form:
`E_π[f(Γξ) Z(ξ)] = E_π[f(ξ)]` for every `f` a.e. strongly measurable for `π` (both sides are `0`
together when not integrable). -/
theorem integral_comp_map_mul_rnDeriv_poissonLaw (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0)
    (hφt : ∀ x, φ x ≠ ∞) [SigmaFinite (Λ.withDensity φ)]
    (h : ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ ≠ ∞) {γ : X → X}
    (hγ : Measurable γ) (hmap : (Λ.withDensity φ).map γ = Λ) {f : Measure X → ℝ}
    (hf : AEStronglyMeasurable f Λ.poissonLaw) :
    ∫ ξ, f (ξ.map γ) * ((Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw ξ).toReal
      ∂Λ.poissonLaw = ∫ ξ, f ξ ∂Λ.poissonLaw := by
  have : SigmaFinite ((Λ.withDensity φ).map γ) := by rw [hmap]; infer_instance
  have hm : (Λ.withDensity φ).poissonLaw.map (fun ξ => ξ.map γ) = Λ.poissonLaw := by
    rw [map_poissonLaw _ hγ]
    exact poissonLaw_congr hmap
  have hZ := poissonLaw_withDensity_eq_withDensity_rnDeriv hφ hφ0 hφt h
  calc ∫ ξ, f (ξ.map γ) * ((Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw ξ).toReal
        ∂Λ.poissonLaw
      = ∫ ξ, f (ξ.map γ) ∂(Λ.poissonLaw.withDensity
          ((Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw)) := by
        rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
          (Measure.rnDeriv_lt_top _ _)]
        exact integral_congr_ae (.of_forall fun ξ => by simp only [smul_eq_mul, mul_comm])
    _ = ∫ ξ, f (ξ.map γ) ∂(Λ.withDensity φ).poissonLaw := by rw [← hZ]
    _ = ∫ ξ, f ξ ∂Λ.poissonLaw := by
        rw [← hm] at hf ⊢
        rw [integral_map (Measure.measurable_map γ hγ).aemeasurable hf]

end SigmaFinite

end MeasureTheory.Measure

namespace TauCeti.Probability.IsPoissonRandomMeasure

variable {X : Type*} [MeasurableSpace X] {Λ : Measure X} [SigmaFinite Λ] {φ : X → ℝ≥0∞}

/-- **Girsanov theorem, σ-finite intensity, under `∫ (1 - √φ)² dΛ < ∞`**, for a Poisson random
measure `N` with intensity `Λ` on any probability space: `E_P[f(γ_# N) Z(N)] = E_P[f(N)]`. -/
theorem lintegral_comp_map_mul_rnDeriv_poissonLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure X} (hN : IsPoissonRandomMeasure P N Λ)
    (hφ : Measurable φ) (hφ0 : ∀ x, φ x ≠ 0) (hφt : ∀ x, φ x ≠ ∞)
    [SigmaFinite (Λ.withDensity φ)]
    (h : ∫⁻ x, ENNReal.ofReal ((1 - √(φ x).toReal) ^ 2) ∂Λ ≠ ∞) {γ : X → X}
    (hγ : Measurable γ) (hmap : (Λ.withDensity φ).map γ = Λ) {f : Measure X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, f ((N ω).map γ) * (Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw (N ω) ∂P =
      ∫⁻ ω, f (N ω) ∂P := by
  have hl := hN.hasLaw_poissonLaw.map_eq
  have hg : Measurable fun ξ : Measure X =>
      f (ξ.map γ) * (Λ.withDensity φ).poissonLaw.rnDeriv Λ.poissonLaw ξ :=
    (hf.comp (Measure.measurable_map γ hγ)).mul (Measure.measurable_rnDeriv _ _)
  rw [← lintegral_map hg hN.measurable, ← lintegral_map hf hN.measurable, hl]
  exact Measure.lintegral_comp_map_mul_rnDeriv_poissonLaw hφ hφ0 hφt h hγ hmap hf

end TauCeti.Probability.IsPoissonRandomMeasure

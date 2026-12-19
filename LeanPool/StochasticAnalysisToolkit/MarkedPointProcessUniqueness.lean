/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessLocalMartingale
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.WithDensity

/-!
# Uniqueness of the compensator of a marked point process (Jacod 1975)

Let `T₀ ≤ T₁ ≤ ⋯` be points in `[0, ∞]`, strictly increasing while finite, with marks `Zₙ` in a
standard Borel space, histories `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`, counting measure
`ξ = ∑ₙ δ_{(Tₙ₊₁, Zₙ₊₁)} 1{Tₙ₊₁ < ∞}` and Jacod's compensator `ν` (`mppCompensator`).
`lintegral_mppCounting_eq_lintegral_mppCompensator_of_predictable` shows that `ν` satisfies
`E ∫ H dξ = E ∫ H dν` for every predictable `H ≥ 0`. This file proves the uniqueness half of
Jacod's Theorem 2.1: `ν` is the only predictable random measure with this property, up to a null
set.

A predictable random measure is described here by its strata: `ν'` puts no mass outside
`⋃ₙ (Tₙ, Tₙ₊₁] × E`, and on `(Tₙ, Tₙ₊₁] × E` it agrees with `κ'ₙ(Yₙ)` for an s-finite kernel
`κ'ₙ` of the history. No finiteness assumption on `ν'` is needed.

The proof tests the compensator property with the predictable integrands
`1{Tₙ < t ≤ Tₙ₊₁} h(Yₙ, t, z)`. Conditioning on `Yₙ = y`, with `G_y` the conditional law of the
next point, it becomes the equality of measures
`G_y([t, ∞] × E) 1{t > tₙ(y)} κ'ₙ(y)(dt, dz) = G_y(dt, dz) 1{t < ∞}` for almost every `y`. The
hazard measure `L_{G_y}` satisfies the same equality, so `κ'ₙ(y)` and `L_{G_y}` agree where the
survival function `G_y([t, ∞] × E)` is positive, and that region contains `(Tₙ, Tₙ₊₁]` almost
surely.

## Main results

* `ae_restrict_eq_markedHazard_of_lintegral_eq`: uniqueness of the compensator of one point,
  the converse of `lintegral_dirac_eq_lintegral_markedHazard`.
* `measurable_predictable_indicator_mppHist`: the integrands `1{Tₙ < t ≤ Tₙ₊₁} h(Yₙ, t, z)` are
  predictable.
* `ae_eq_mppCompensator_of_isCompensator`: a predictable random measure `ν'` with
  `E ∫ H dξ = E ∫ H dν'` for every predictable `H ≥ 0` equals `ν` almost surely.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Theorem 2.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Deterministic lemmas -/

section Deterministic

/-- Two measures with the same density `g < ∞` against them agree on `{g ≠ 0}`. -/
theorem restrict_eq_of_withDensity_eq {α : Type*} [MeasurableSpace α] {μ μ' : Measure α}
    {g : α → ℝ≥0∞} (hg : Measurable g) (hg_top : ∀ x, g x ≠ ∞)
    (h : μ.withDensity g = μ'.withDensity g) :
    μ.restrict {x | g x ≠ 0} = μ'.restrict {x | g x ≠ 0} := by
  have hU : MeasurableSet {x | g x ≠ 0} := hg (measurableSet_singleton 0).compl
  have key : ∀ ν : Measure α, ν.restrict {x | g x ≠ 0} =
      ((ν.withDensity g).restrict {x | g x ≠ 0}).withDensity fun x => (g x)⁻¹ := by
    intro ν
    rw [restrict_withDensity hU]
    exact (withDensity_inv_same hg ((ae_restrict_iff' hU).2 (ae_of_all _ fun x hx => hx))
      (ae_of_all _ fun x => hg_top x)).symm
  rw [key μ, key μ', h]

variable {E : Type*} [MeasurableSpace E]

/-- The survival function `(y, t) ↦ κ(y)([t, ∞] × E)` of an s-finite kernel is measurable. -/
theorem measurable_kernel_markedSurvival {H : Type*} [MeasurableSpace H]
    (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ] :
    Measurable fun x : H × ℝ≥0∞ => κ x.1 (Ici x.2 ×ˢ univ) := by
  have hm := Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst)
    (t := {w : (H × ℝ≥0∞) × (ℝ≥0∞ × E) | w.1.2 ≤ w.2.1})
    (measurableSet_le (by fun_prop) (by fun_prop))
  convert hm using 1
  funext x
  simp only [Kernel.comap_apply]
  congr 1
  ext p
  simp [mem_prod]

/-- **Integrating out the next point.** For a finite measure `G` and an s-finite measure `κ` on
`[0, ∞] × E`, `∫ G(dp) ∫_{(a, p₁] × E} f dκ = ∫_{(a, ∞] × E} G([t, ∞] × E) f(t, z) κ(dt, dz)`. -/
theorem lintegral_lintegral_Ioc_eq (G : Measure (ℝ≥0∞ × E)) [IsFiniteMeasure G]
    (κ : Measure (ℝ≥0∞ × E)) [SFinite κ] (a : ℝ≥0∞) {f : ℝ≥0∞ × E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p, ∫⁻ q, (Ioc a p.1 ×ˢ univ).indicator f q ∂κ ∂G =
      ∫⁻ q, (Ioi a ×ˢ univ).indicator (fun q => G (Ici q.1 ×ˢ univ)) q * f q ∂κ := by
  have hmeas : Measurable (Function.uncurry fun (p q : ℝ≥0∞ × E) =>
      (Ioc a p.1 ×ˢ univ).indicator f q) := by
    have : (Function.uncurry fun (p q : ℝ≥0∞ × E) => (Ioc a p.1 ×ˢ univ).indicator f q) =
        {x : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) | a < x.2.1 ∧ x.2.1 ≤ x.1.1}.indicator
          (fun x => f x.2) := by
      funext x
      simp [indicator_apply, mem_prod, Function.uncurry]
    rw [this]
    exact (hf.comp measurable_snd).indicator ((measurableSet_lt measurable_const
      (measurable_fst.comp measurable_snd)).inter (measurableSet_le
      (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun q => ?_
  by_cases hq : a < q.1
  · have : (fun p : ℝ≥0∞ × E => (Ioc a p.1 ×ˢ univ).indicator f q) =
        (Ici q.1 ×ˢ univ).indicator (fun _ => f q) := by
      funext p
      simp only [indicator_apply, mem_prod, mem_Ioc, mem_Ici, mem_univ, and_true, hq, true_and]
    rw [this, lintegral_indicator_const (measurableSet_Ici.prod MeasurableSet.univ),
      indicator_of_mem (by simp [mem_prod, hq]), mul_comm]
  · simp [mem_prod, hq]

/-- The compensator integral `(y, p) ↦ ∫_{(τ(y), p₁] × E} h(y, ·) dκ(y)` of an s-finite kernel
is measurable. -/
theorem measurable_lintegral_kernel_Ioc {H : Type*} [MeasurableSpace H]
    (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ] {τ : H → ℝ≥0∞} (hτ : Measurable τ)
    {h : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun x : H × (ℝ≥0∞ × E) =>
      ∫⁻ q, (Ioc (τ x.1) x.2.1 ×ˢ univ).indicator (fun q => h (x.1, q)) q ∂(κ x.1) := by
  set f : (H × (ℝ≥0∞ × E)) × (ℝ≥0∞ × E) → ℝ≥0∞ :=
    {z : (H × (ℝ≥0∞ × E)) × (ℝ≥0∞ × E) | τ z.1.1 < z.2.1 ∧ z.2.1 ≤ z.1.2.1}.indicator
      (fun z => h (z.1.1, z.2)) with hfdef
  have hf : Measurable f :=
    (hh.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator
      ((measurableSet_lt (hτ.comp (measurable_fst.comp measurable_fst))
        (measurable_fst.comp measurable_snd)).inter (measurableSet_le
        (measurable_fst.comp measurable_snd)
        (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  convert hf.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst) using 1
  funext x
  simp only [Kernel.comap_apply]
  refine lintegral_congr fun q => ?_
  simp [hfdef, indicator_apply, mem_prod]

end Deterministic

/-! ### Uniqueness of the compensator of one point -/

section NextPoint

variable {E Ω H : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} [MeasurableSpace H]
  {P : Measure Ω} [StandardBorelSpace E] [Nonempty E]

/-- **Uniqueness of the compensator of one point** (Jacod 1975, Theorem 2.1, one-point case).
Let `Y` be the history, `W = (S, Z)` the next point with `τ(Y) < S` or `S = ∞` almost surely,
`G = condDistrib W Y P` and `κ'` an s-finite kernel such that, for every measurable `h ≥ 0`,
`E[h(Y, W) 1{S < ∞}] = E ∫_{(τ(Y), S] × E} h(Y, ·) dκ'(Y)`. Then `κ'(Y)` and the hazard measure
`L_{G(Y)}` agree on `(τ(Y), S] × E` almost surely. This is the converse of
`lintegral_dirac_eq_lintegral_markedHazard`. -/
theorem ae_restrict_eq_markedHazard_of_lintegral_eq [IsFiniteMeasure P] {Y : Ω → H}
    {W : Ω → ℝ≥0∞ × E} (hY : Measurable Y) (hW : Measurable W) {τ : H → ℝ≥0∞}
    (hτ : Measurable τ) (hsupp : ∀ᵐ ω ∂P, τ (Y ω) < (W ω).1 ∨ (W ω).1 = ⊤)
    (κ' : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ']
    (hκ' : ∀ h : H × (ℝ≥0∞ × E) → ℝ≥0∞, Measurable h →
      ∫⁻ ω, (Iio ⊤ ×ˢ univ).indicator (fun q => h (Y ω, q)) (W ω) ∂P =
        ∫⁻ ω, ∫⁻ q, (Ioc (τ (Y ω)) (W ω).1 ×ˢ univ).indicator (fun q => h (Y ω, q)) q
          ∂(κ' (Y ω)) ∂P) :
    ∀ᵐ ω ∂P, (κ' (Y ω)).restrict (Ioc (τ (Y ω)) (W ω).1 ×ˢ univ) =
      (markedHazard (condDistrib W Y P (Y ω))).restrict (Ioc (τ (Y ω)) (W ω).1 ×ˢ univ) := by
  set G := condDistrib W Y P with hGdef
  set μY := P.map Y with hμY
  have hYW : Measurable fun ω => (Y ω, W ω) := hY.prodMk hW
  have hcompG : μY ⊗ₘ G = P.map (fun ω => (Y ω, W ω)) :=
    compProd_map_condDistrib hY.aemeasurable hW.aemeasurable
  have hS : MeasurableSet (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  -- the density `g(y, q) = 1{τ(y) < q₁} G(y)([q₁, ∞] × E)`
  set g : H → ℝ≥0∞ × E → ℝ≥0∞ := fun y q =>
    (Ioi (τ y) ×ˢ univ).indicator (fun q => G y (Ici q.1 ×ˢ univ)) q with hgdef
  have hg : Measurable (Function.uncurry g) := by
    have : Function.uncurry g = {x : H × (ℝ≥0∞ × E) | τ x.1 < x.2.1}.indicator
        (fun x => G x.1 (Ici x.2.1 ×ˢ univ)) := by
      funext x
      simp [hgdef, Function.uncurry, indicator_apply, mem_prod]
    rw [this]
    exact ((measurable_kernel_markedSurvival G).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).indicator
      (measurableSet_lt (hτ.comp measurable_fst) (measurable_fst.comp measurable_snd))
  have hg_top : ∀ y q, g y q ≠ ∞ := fun y q => by
    simp only [hgdef, indicator_apply]
    split_ifs
    · exact measure_ne_top _ _
    · exact ENNReal.zero_ne_top
  set K := Kernel.withDensity κ' g with hKdef
  have hKs : IsSFiniteKernel K := Kernel.IsSFiniteKernel.withDensity κ' hg_top
  set G'' := G.restrict hS with hG''def
  -- the integral identity, as an equality of measures
  have hcomp : μY ⊗ₘ K = μY ⊗ₘ G'' := by
    ext s hs
    set f₁ : H × (ℝ≥0∞ × E) → ℝ≥0∞ := s.indicator 1 with hf₁
    have hsm : Measurable f₁ := measurable_one.indicator hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, ← hf₁,
      Measure.lintegral_compProd hsm, Measure.lintegral_compProd hsm]
    have key := hκ' _ hsm
    -- left-hand side of `hκ'`
    have hf : Measurable fun x : H × (ℝ≥0∞ × E) =>
        (Iio ⊤ ×ˢ univ).indicator (fun q => f₁ (x.1, q)) x.2 := by
      have : (fun x : H × (ℝ≥0∞ × E) =>
          (Iio ⊤ ×ˢ univ).indicator (fun q => f₁ (x.1, q)) x.2) =
          {x : H × (ℝ≥0∞ × E) | x.2.1 < ⊤}.indicator f₁ := by
        funext x
        simp [indicator_apply, mem_prod]
      rw [this]
      exact hsm.indicator (measurableSet_lt (measurable_fst.comp measurable_snd)
        measurable_const)
    have hL : ∫⁻ ω, (Iio ⊤ ×ˢ univ).indicator (fun q => f₁ (Y ω, q)) (W ω) ∂P =
        ∫⁻ y, ∫⁻ p, f₁ (y, p) ∂G'' y ∂μY := by
      rw [← lintegral_map (f := fun x : H × (ℝ≥0∞ × E) =>
          (Iio ⊤ ×ˢ univ).indicator (fun q => f₁ (x.1, q)) x.2) hf hYW,
        ← hcompG, Measure.lintegral_compProd hf]
      refine lintegral_congr fun y => ?_
      rw [hG''def, Kernel.restrict_apply]
      exact lintegral_indicator hS _
    -- right-hand side of `hκ'`
    have hφ := measurable_lintegral_kernel_Ioc κ' hτ hsm
    have hR : ∫⁻ ω, ∫⁻ q, (Ioc (τ (Y ω)) (W ω).1 ×ˢ univ).indicator
        (fun q => f₁ (Y ω, q)) q ∂(κ' (Y ω)) ∂P =
        ∫⁻ y, ∫⁻ q, f₁ (y, q) ∂K y ∂μY := by
      rw [← lintegral_map (f := fun x : H × (ℝ≥0∞ × E) =>
          ∫⁻ q, (Ioc (τ x.1) x.2.1 ×ˢ univ).indicator (fun q => f₁ (x.1, q)) q ∂(κ' x.1)) hφ hYW,
        ← hcompG, Measure.lintegral_compProd hφ]
      refine lintegral_congr fun y => ?_
      refine (lintegral_lintegral_Ioc_eq (G y) (κ' y) (τ y)
        (f := fun q => f₁ (y, q))
        (hsm.comp measurable_prodMk_left)).trans ?_
      rw [hKdef, Kernel.lintegral_withDensity κ' hg y
        (g := fun q => f₁ (y, q))
        (hsm.comp measurable_prodMk_left)]
    rw [hL, hR] at key
    exact key.symm
  -- `K` has the same total mass as `G''`, hence is finite almost everywhere
  have hmass : ∀ᵐ y ∂μY, K y univ = G'' y univ := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Kernel.measurable_coe K
      MeasurableSet.univ) (Kernel.measurable_coe G'' MeasurableSet.univ) fun C hC _ => ?_
    rw [← Measure.compProd_apply_prod hC MeasurableSet.univ,
      ← Measure.compProd_apply_prod hC MeasurableSet.univ, hcomp]
  have hG''1 : ∀ y, G'' y univ ≤ 1 := fun y => by
    rw [hG''def, Kernel.restrict_apply, Measure.restrict_apply_univ]
    exact prob_le_one
  have hB : MeasurableSet {y | K y univ ≤ 1} :=
    measurableSet_le (Kernel.measurable_coe K MeasurableSet.univ) measurable_const
  set K₁ := Kernel.piecewise hB K 0 with hK₁def
  have hK₁ : IsFiniteKernel K₁ := ⟨⟨1, ENNReal.one_lt_top, fun y => by
    rw [hK₁def, Kernel.piecewise_apply]
    split_ifs with h
    · exact h
    · simp⟩⟩
  have hK₁K : K₁ =ᵐ[μY] K := by
    filter_upwards [hmass] with y hy
    have hy1 : y ∈ {y | K y univ ≤ 1} := show K y univ ≤ 1 from hy ▸ hG''1 y
    rw [hK₁def, Kernel.piecewise_apply, ite_eq_left_iff.2 fun h => absurd hy1 h]
  have hKG : K =ᵐ[μY] G'' := by
    have h1 : K₁ =ᵐ[μY] G'' :=
      Kernel.ae_eq_of_compProd_eq ((Measure.compProd_congr hK₁K).trans hcomp)
    filter_upwards [hK₁K, h1] with y hy1 hy2
    rw [← hy1, hy2]
  -- the support condition under the conditional law
  have hsupp' : ∀ᵐ y ∂μY, ∀ᵐ p ∂G y, τ y < p.1 ∨ p.1 = ⊤ := by
    refine Measure.ae_ae_of_ae_compProd (p := fun x : H × (ℝ≥0∞ × E) =>
      τ x.1 < x.2.1 ∨ x.2.1 = ⊤) ?_
    rw [hcompG]
    exact (ae_map_iff hYW.aemeasurable ((measurableSet_lt (hτ.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).union (measurableSet_eq_fun
      (measurable_fst.comp measurable_snd) measurable_const))).2 hsupp
  -- for almost every history, `κ'` and the hazard measure agree on `{g ≠ 0}`
  have hy : ∀ᵐ y ∂μY, (κ' y).restrict {q | g y q ≠ 0} =
      (markedHazard (G y)).restrict {q | g y q ≠ 0} := by
    filter_upwards [hKG, hsupp'] with y hy hsy
    have hI : MeasurableSet (Ioi (τ y) ×ˢ univ : Set (ℝ≥0∞ × E)) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    have h1 : (κ' y).withDensity (g y) = (G y).restrict (Iio ⊤ ×ˢ univ) := by
      rw [← Kernel.withDensity_apply κ' hg y, ← hKdef, hy, hG''def, Kernel.restrict_apply]
    have h2 : (markedHazard (G y)).withDensity (g y) = (G y).restrict (Iio ⊤ ×ˢ univ) := by
      rw [hgdef]
      simp only
      rw [withDensity_indicator hI, ← restrict_withDensity hI,
        withDensity_markedSurvival_markedHazard, Measure.restrict_restrict hI]
      refine Measure.restrict_congr_set ?_
      filter_upwards [hsy] with p hp
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      have hp' : p.1 < ⊤ := h.1
      exact ⟨hp.resolve_right hp'.ne, mem_univ _⟩
    exact restrict_eq_of_withDensity_eq (hg.of_uncurry_left) (hg_top y) (h1.trans h2.symm)
  -- the survival function is positive up to the next point
  have hpos : ∀ᵐ ω ∂P, G (Y ω) (Ici (W ω).1 ×ˢ univ) ≠ 0 := by
    have h : ∀ᵐ x ∂(μY ⊗ₘ G), G x.1 (Ici x.2.1 ×ˢ univ) ≠ 0 :=
      Measure.ae_compProd_of_ae_ae (p := fun x : H × (ℝ≥0∞ × E) =>
        G x.1 (Ici x.2.1 ×ˢ univ) ≠ 0)
        (((measurable_kernel_markedSurvival G).comp (measurable_fst.prodMk
          (measurable_fst.comp measurable_snd))) (measurableSet_singleton 0).compl)
        (ae_of_all _ fun y => ae_markedSurvival_ne_zero (G y))
    rw [hcompG] at h
    exact ae_of_ae_map hYW.aemeasurable h
  filter_upwards [ae_of_ae_map hY.aemeasurable hy, hpos] with ω h1 h2
  have hsub : Ioc (τ (Y ω)) (W ω).1 ×ˢ (univ : Set E) ⊆ {q | g (Y ω) q ≠ 0} := by
    rintro q ⟨hq, -⟩
    simp only [hgdef, mem_ofPred_eq]
    rw [indicator_of_mem (mem_prod.2 ⟨hq.1, mem_univ _⟩)]
    exact ne_bot_of_le_ne_bot h2 (antitone_markedSurvival (G (Y ω)) hq.2)
  rw [← Measure.restrict_restrict_of_subset hsub, h1, Measure.restrict_restrict_of_subset hsub]

end NextPoint

/-! ### Predictable test integrands -/

section Predictable

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞}
  {Z : ℕ → Ω → E}

/-- The time coordinate is predictable. -/
theorem measurable_predictable_fst (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n)) :
    Measurable[(mppFiltration hT hZ).predictable] (Prod.fst : ℝ≥0∞ × Ω → ℝ≥0∞) := by
  let _ : MeasurableSpace (ℝ≥0∞ × Ω) := (mppFiltration hT hZ).predictable
  refine measurable_of_Ioi fun x => ?_
  have : (Prod.fst ⁻¹' Ioi x : Set (ℝ≥0∞ × Ω)) = Ioi x ×ˢ univ := by
    ext
    simp
  rw [this]
  exact measurableSet_predictable_Ioi_prod (@MeasurableSet.univ Ω (mppFiltration hT hZ x))

variable (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
  (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
include hT hZ hinc

/-- `{(t, ω) : Tₙ(ω) < t, Yₙ(ω) ∈ C}` is predictable. -/
theorem measurableSet_predictable_lt_mppTime_mppHist_mem (n : ℕ)
    {C : Set (Fin (n + 1) → ℝ≥0∞ × E)} (hC : MeasurableSet C) :
    MeasurableSet[(mppFiltration hT hZ).predictable]
      {x : ℝ≥0∞ × Ω | T n x.2 < x.1 ∧ mppHist T Z n x.2 ∈ C} := by
  set q : ℚ → ℝ≥0∞ := fun p => ((Real.toNNReal p : NNReal) : ℝ≥0∞) with hq
  have hc : {x : ℝ≥0∞ × Ω | T n x.2 < x.1 ∧ mppHist T Z n x.2 ∈ C} =
      ⋃ p : ℚ, Ioi (q p) ×ˢ {ω | T n ω ≤ q p ∧ T n ω ≠ ⊤ ∧ mppHist T Z n ω ∈ C} := by
    ext ⟨r, ω⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioi]
    constructor
    · rintro ⟨h, hC'⟩
      obtain ⟨p, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
      exact ⟨p, h2, h1.le, ne_top_of_lt h1, hC'⟩
    · rintro ⟨p, h1, h2, -, hC'⟩
      exact ⟨h2.trans_lt h1, hC'⟩
  rw [hc]
  exact @MeasurableSet.iUnion _ _ (mppFiltration hT hZ).predictable _ _ fun p =>
    measurableSet_predictable_Ioi_prod (measurableSet_mppHist_mem hT hZ hinc n (q p) hC)

/-- **Test integrands.** For a measurable `h ≥ 0` of the history and of `(t, z)`, the integrand
`H(ω, t, z) = 1{Tₙ < t ≤ Tₙ₊₁} h(Yₙ(ω), t, z)` is predictable. -/
theorem measurable_predictable_indicator_mppHist (n : ℕ)
    {h : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hh : Measurable h) :
    Measurable[(mppFiltration hT hZ).predictable.prod inferInstance]
      fun x : (ℝ≥0∞ × Ω) × E => (Ioc (T n x.1.2) (T (n + 1) x.1.2) ×ˢ univ).indicator
        (fun q => h (mppHist T Z n x.1.2, q)) (x.1.1, x.2) := by
  set mP := (mppFiltration hT hZ).predictable with hmP
  set m : MeasurableSpace ((ℝ≥0∞ × Ω) × E) := mP.prod inferInstance with hm
  set D : Set ((ℝ≥0∞ × Ω) × E) :=
    {x | T n x.1.2 < x.1.1 ∧ x.1.1 ≤ T (n + 1) x.1.2} with hD
  have hfst : Measurable[m, mP] (Prod.fst : (ℝ≥0∞ × Ω) × E → ℝ≥0∞ × Ω) :=
    @measurable_fst _ _ mP _
  have hDm : MeasurableSet[m] D := by
    have h1 := measurableSet_predictable_le_mppTime hT hZ hinc n
    have h2 := measurableSet_predictable_le_mppTime hT hZ hinc (n + 1)
    have : D = Prod.fst ⁻¹' ({x : ℝ≥0∞ × Ω | x.1 ≤ T n x.2}ᶜ ∩
        {x : ℝ≥0∞ × Ω | x.1 ≤ T (n + 1) x.2}) := by
      ext x
      simp [hD, not_le]
    rw [this]
    exact hfst (@MeasurableSet.inter _ mP _ _ (@MeasurableSet.compl _ _ mP h1) h2)
  have heq : (fun x : (ℝ≥0∞ × Ω) × E => (Ioc (T n x.1.2) (T (n + 1) x.1.2) ×ˢ univ).indicator
      (fun q => h (mppHist T Z n x.1.2, q)) (x.1.1, x.2)) =
      D.indicator fun x => h (mppHist T Z n x.1.2, (x.1.1, x.2)) := by
    funext x
    simp [hD, indicator_apply, mem_prod]
  rw [heq]
  refine measurable_indicator_of_comapOn_id hDm ?_
  have hmono := le_comapOn_id m D
  have hY : Measurable[@comapOn _ _ m id D] fun x : (ℝ≥0∞ × Ω) × E => mppHist T Z n x.1.2 := by
    intro C hC
    refine ⟨Prod.fst ⁻¹' {x : ℝ≥0∞ × Ω | T n x.2 < x.1 ∧ mppHist T Z n x.2 ∈ C},
      hfst (measurableSet_predictable_lt_mppTime_mppHist_mem hT hZ hinc n hC), ?_⟩
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, preimage_id, hD]
    tauto
  have ht : Measurable[@comapOn _ _ m id D] fun x : (ℝ≥0∞ × Ω) × E => x.1.1 :=
    (((measurable_predictable_fst hT hZ).comp hfst).mono hmono le_rfl)
  have hz : Measurable[@comapOn _ _ m id D] fun x : (ℝ≥0∞ × Ω) × E => x.2 :=
    ((@measurable_snd _ _ mP _).mono hmono le_rfl)
  exact hh.comp (hY.prodMk (ht.prodMk hz))

end Predictable

/-! ### Uniqueness of the compensator of a marked point process -/

section MPP

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞}
  {Z : ℕ → Ω → E}

/-- On increasing outcomes, integrating `1{Tₙ < t ≤ Tₙ₊₁} h(Yₙ, t, z)` against the counting
measure `ξ` picks the point `(Tₙ₊₁, Zₙ₊₁)` if it is finite. -/
theorem lintegral_mppCounting_indicator_Ioc {ω : Ω} (hω : ω ∈ mppIncreasing T) (n : ℕ)
    {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator f q ∂(mppCounting T Z ω) =
      (Iio ⊤ ×ˢ univ).indicator f (mppNext T Z n ω) := by
  have hmon := monotone_of_mem_mppIncreasing hω
  have hS : MeasurableSet (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  have hI : MeasurableSet (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ : Set (ℝ≥0∞ × E)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  rw [mppCounting, lintegral_sum_measure]
  have hterm : ∀ m, ∫⁻ q, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator f q
      ∂((Measure.dirac (mppNext T Z m ω)).restrict (Iio ⊤ ×ˢ univ)) =
      (Iio ⊤ ×ˢ univ).indicator ((Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator f)
        (mppNext T Z m ω) := fun m => by
    rw [← lintegral_indicator hS, lintegral_dirac' _ ((hf.indicator hI).indicator hS)]
  simp_rw [hterm]
  rw [tsum_eq_single n]
  · by_cases hfin : (mppNext T Z n ω).1 < ⊤
    · have hmem : mppNext T Z n ω ∈ Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E) :=
        ⟨⟨(hω n).resolve_right hfin.ne, le_rfl⟩, mem_univ _⟩
      have hmem' : mppNext T Z n ω ∈ (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E)) := ⟨hfin, mem_univ _⟩
      rw [indicator_of_mem hmem', indicator_of_mem hmem', indicator_of_mem hmem]
    · have hnot : mppNext T Z n ω ∉ (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E)) := fun h => hfin h.1
      rw [indicator_of_notMem hnot, indicator_of_notMem hnot]
  · intro m hm
    by_cases hfin : (mppNext T Z m ω).1 < ⊤
    · have hm' : (mppNext T Z m ω).1 ∈ Ioc (T m ω) (T (m + 1) ω) :=
        ⟨(hω m).resolve_right hfin.ne, le_rfl⟩
      rw [indicator_of_mem (show mppNext T Z m ω ∈ (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E)) from
        ⟨hfin, mem_univ _⟩)]
      exact indicator_of_notMem (fun (h : mppNext T Z m ω ∈
        Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E)) =>
        hm (eq_of_mem_Ioc_of_mem_Ioc hmon h.1 hm')) _
    · exact indicator_of_notMem (fun (h : mppNext T Z m ω ∈ (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E))) =>
        hfin h.1) _

omit [MeasurableSpace E] in
/-- The intervals `(Tₙ, Tₙ₊₁] × E` are pairwise disjoint on increasing outcomes. -/
theorem pairwise_disjoint_Ioc_mppTime {ω : Ω} (hω : ω ∈ mppIncreasing T) :
    Pairwise fun m n => Disjoint (Ioc (T m ω) (T (m + 1) ω) ×ˢ (univ : Set E))
      (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ) := by
  intro m n hmn
  refine disjoint_left.2 fun q hm hn => hmn ?_
  exact eq_of_mem_Ioc_of_mem_Ioc (monotone_of_mem_mppIncreasing hω) hn.1 hm.1

variable [StandardBorelSpace E] [Nonempty E]

/-- **Uniqueness of the compensator of a marked point process** (Jacod 1975, Theorem 2.1).
Let `T₀ ≤ T₁ ≤ ⋯` be increasing for every outcome, marks `Zₙ` in a standard Borel space,
`ξ` the counting measure and `ν` Jacod's compensator. Let `ν'` be a predictable random measure
in the following sense: almost surely, `ν'` puts no mass outside `⋃ₙ (Tₙ, Tₙ₊₁] × E`, and on each
`(Tₙ, Tₙ₊₁] × E` it agrees with `κ'ₙ(Yₙ)` for an s-finite kernel `κ'ₙ` of the history. If
`E ∫ H dξ = E ∫ H dν'` for every predictable `H ≥ 0`, then `ν' = ν` almost surely. -/
theorem ae_eq_mppCompensator_of_isCompensator {P : Measure Ω} [IsFiniteMeasure P]
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) {ν' : Ω → Measure (ℝ≥0∞ × E)}
    (κ' : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)) [∀ n, IsSFiniteKernel (κ' n)]
    (hκ' : ∀ᵐ ω ∂P, ∀ n, (ν' ω).restrict (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ) =
      (κ' n (mppHist T Z n ω)).restrict (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ))
    (hout : ∀ᵐ ω ∂P, ν' ω (⋃ n, Ioc (T n ω) (T (n + 1) ω) ×ˢ univ)ᶜ = 0)
    (hν' : ∀ H : (ℝ≥0∞ × Ω) × E → ℝ≥0∞,
      Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] H →
      ∫⁻ ω, ∫⁻ q, H ((q.1, ω), q.2) ∂(mppCounting T Z ω) ∂P =
        ∫⁻ ω, ∫⁻ q, H ((q.1, ω), q.2) ∂(ν' ω) ∂P) :
    ∀ᵐ ω ∂P, ν' ω = mppCompensator T Z P ω := by
  have hn : ∀ n, ∀ᵐ ω ∂P, (κ' n (mppHist T Z n ω)).restrict
      (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ) = (markedHazard (condDistrib (mppNext T Z n)
        (mppHist T Z n) P (mppHist T Z n ω))).restrict (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ) := by
    intro n
    have hτ : Measurable fun y : Fin (n + 1) → ℝ≥0∞ × E => (y (Fin.last n)).1 :=
      measurable_fst.comp (measurable_pi_apply _)
    refine ae_restrict_eq_markedHazard_of_lintegral_eq (measurable_mppHist hT hZ n)
      (measurable_mppNext hT hZ n) hτ (ae_of_all _ fun ω => hinc ω n) (κ' n) fun h hh => ?_
    have hH := measurable_predictable_indicator_mppHist hT hZ hinc n hh
    have key := hν' _ hH
    simp only [Prod.mk.eta] at key
    calc ∫⁻ ω, (Iio ⊤ ×ˢ univ).indicator (fun q => h (mppHist T Z n ω, q))
          (mppNext T Z n ω) ∂P
        = ∫⁻ ω, ∫⁻ q, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
            (fun q => h (mppHist T Z n ω, q)) q ∂(mppCounting T Z ω) ∂P :=
          lintegral_congr fun ω => (lintegral_mppCounting_indicator_Ioc (hinc ω) n
            (hh.comp measurable_prodMk_left)).symm
      _ = ∫⁻ ω, ∫⁻ q, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
            (fun q => h (mppHist T Z n ω, q)) q ∂(ν' ω) ∂P := key
      _ = ∫⁻ ω, ∫⁻ q, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
            (fun q => h (mppHist T Z n ω, q)) q ∂(κ' n (mppHist T Z n ω)) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hκ'] with ω hω
          rw [lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
            lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), hω n]
  rw [← ae_all_iff] at hn
  filter_upwards [hn, hκ', hout] with ω h1 h2 h3
  have hd := pairwise_disjoint_Ioc_mppTime (E := E) (hinc ω)
  have hm : ∀ n, MeasurableSet (Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E)) :=
    fun n => measurableSet_Ioc.prod MeasurableSet.univ
  have hae : ∀ᵐ q ∂(ν' ω), q ∈ ⋃ n, Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E) :=
    mem_ae_iff.2 h3
  rw [← Measure.restrict_eq_self_of_ae_mem hae,
    Measure.restrict_iUnion hd hm, mppCompensator]
  congr 1
  funext n
  rw [h2 n, h1 n]

end MPP

end ProbabilityTheory.MarkedPointProcess

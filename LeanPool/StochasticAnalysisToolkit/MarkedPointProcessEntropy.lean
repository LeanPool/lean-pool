/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanov
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import LeanPool.StochasticAnalysisToolkit.KLDivergenceInvertible

/-!
# Relative entropy of a Girsanov change of measure for marked point processes

# Relative entropy of a Girsanov change of measure for marked point processes

Let `G` be a probability law on `[0, ∞] × E` (the law of the next point `(T, Z)`) whose hazard
measure `L = L_G` (`markedHazard`) has no atoms, and let `Gʸ` be the law with hazard measure `y L`
(`hazardLaw`), which is `G` with Jacod's density (`hazardLaw_withDensity_eq_withDensity`). With
`Sʸ(t) = Gʸ(T > t) = e^{-(y L)([0, t) × E)}`, this file computes the relative entropy
(Kullback–Leibler divergence, Mathlib's `InformationTheory.klDiv`, valued in `[0, ∞]`) of `Gʸ`
with respect to `G` when `ε ≤ y ≤ C` for constants `0 < ε ≤ C < ∞`, and sums these one-point
entropies along the strata of a marked point process by the chain rule for `klDiv`.

With `φ(u) = u log u - u + 1` (Mathlib's `klFun`), the result is
`H(Gʸ | G) = ∫ φ(y) Sʸ dL = E_{Gʸ}[∫_{[0, T) × E} φ(y) dL]` for one point, and on `σ(Yₙ)`,
`Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`,
`H(Pʸ | P) = Eʸ[∑_{k < n} ∫_{(Tₖ, Tₖ₊₁] × E} φ(yₖ(Yₖ, ·)) dL_{Gₖ(Yₖ)}]`, which is
`Eʸ[∫_{(T₀, Tₙ] × E} φ(y) dν]` for the compensator `ν` of `P` and the predictable factor `y`
equal to `yₖ(Yₖ, ·)` on `(Tₖ, Tₖ₊₁]`.

## Main results

* `GirsanovAdmissible.of_le_of_le`: the hypotheses of Girsanov's theorem for one point hold when
  `L_G` has no atoms, `G` puts the mark `z₀` at `t = ∞`, and `ε ≤ y ≤ C`.
* `lintegral_hazardLaw_withDensity_setLIntegral_Iio_prod`:
  `E_{Gʸ}[∫_{[0, T) × E} g dL] = ∫ g Sʸ dL` for measurable `g ≥ 0`.
* `klDiv_hazardLaw_withDensity_eq_lintegral_hazardSurvival`, `klDiv_hazardLaw_withDensity`:
  **relative entropy for one point**, `H(Gʸ | G) = ∫ φ(y) Sʸ dL = E_{Gʸ}[∫_{[0, T) × E} φ(y) dL]`.
* `klDiv_compProd_withDensity`: `H(μ ⊗ κ_f | μ ⊗ κ) = ∫ H(κ_f(x) | κ(x)) μ(dx)` for a Markov
  kernel `κ_f = κ.withDensity f`.
* `klDiv_map_mppHist_mppLaw_girsanovKernel`: **chain rule along the strata**,
  `H(Pʸ|σ(Yₙ) | P|σ(Yₙ)) = ∑_{k < n} Eʸ[H(Gʸₖ(Yₖ) | Gₖ(Yₖ))]`, with no integrability hypothesis.
* `klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum`,
  `klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum_Ioc`: **relative entropy of `Pʸ` with respect
  to `P` on `σ(Yₙ)`**, `Eʸ[∑_{k < n} ∫_{[0, Tₖ₊₁) × E} φ(yₖ) dL_{Gₖ(Yₖ)}]`, and with the
  intervals `(Tₖ, Tₖ₊₁]` of the compensator when each `Gₙ(x)` is carried by
  `{T > Tₙ(x)} ∪ {T = ∞}`.

The bounds `ε ≤ y ≤ C` make `log y` bounded and give `E_{Gʸ}[L([0, T) × E)] ≤ ε⁻¹`, so that the
log-likelihood ratio is integrable; the identities are not proved here without them.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (§4–5).
* S. Kullback, R. A. Leibler, *On information and sufficiency*, Ann. Math. Statist. 22 (1951),
  79–86.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Integrals before a random time -/

section Fubini

variable {E : Type*} [MeasurableSpace E]

/-- **Fubini before a random time**: `E_Q[∫_{[0, T) × E} g dL] = ∫ g(t, z) Q(T > t) L(dt, dz)`. -/
theorem lintegral_setLIntegral_Iio_prod (Q L : Measure (ℝ≥0∞ × E)) [SFinite Q] [SFinite L]
    {g : ℝ≥0∞ × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, (∫⁻ p in Iio q.1 ×ˢ univ, g p ∂L) ∂Q = ∫⁻ p, g p * Q (Ioi p.1 ×ˢ univ) ∂L := by
  set S := {x : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) | x.2.1 < x.1.1} with hSdef
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
  have hF : Measurable (S.indicator fun x => g x.2) := (hg.comp measurable_snd).indicator hS
  calc ∫⁻ q, (∫⁻ p in Iio q.1 ×ˢ univ, g p ∂L) ∂Q
      = ∫⁻ q, ∫⁻ p, S.indicator (fun x => g x.2) (q, p) ∂L ∂Q := by
        refine lintegral_congr fun q => ?_
        rw [← lintegral_indicator (measurableSet_Iio.prod MeasurableSet.univ)]
        refine lintegral_congr fun p => ?_
        by_cases h : p.1 < q.1 <;> simp [hSdef, h]
    _ = ∫⁻ p, ∫⁻ q, S.indicator (fun x => g x.2) (q, p) ∂Q ∂L :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ p, g p * Q (Ioi p.1 ×ˢ univ) ∂L := by
        refine lintegral_congr fun p => ?_
        rw [← lintegral_indicator_const (measurableSet_Ioi.prod MeasurableSet.univ)]
        refine lintegral_congr fun q => ?_
        by_cases h : p.1 < q.1 <;> simp [hSdef, h]

/-- The hazard measure is carried by finite times. -/
theorem ae_markedHazard_lt_top (G : Measure (ℝ≥0∞ × E)) : ∀ᵐ p ∂markedHazard G, p.1 < ⊤ := by
  have hsub : {q : ℝ≥0∞ × E | ¬ q.1 < ⊤} ⊆ ({⊤} : Set ℝ≥0∞) ×ˢ univ := fun q hq => by
    simpa using hq
  exact ae_iff.2 (measure_mono_null hsub (markedHazard_singleton_top_prod G))

/-- If `G` is carried by `{T > s} ∪ {T = ∞}` and `L_G` has no atoms, integrals against `L_G`
over `[0, t) × E` and over `(s, t] × E` agree. -/
theorem setLIntegral_markedHazard_Iio_prod_eq_Ioc {G : Measure (ℝ≥0∞ × E)}
    (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0) {s : ℝ≥0∞} (hG : ∀ᵐ q ∂G, s < q.1 ∨ q.1 = ⊤)
    (t : ℝ≥0∞) (f : ℝ≥0∞ × E → ℝ≥0∞) :
    ∫⁻ p in Iio t ×ˢ univ, f p ∂markedHazard G = ∫⁻ p in Ioc s t ×ˢ univ, f p ∂markedHazard G := by
  have hac : markedHazard G ≪ G := withDensity_absolutelyContinuous _ _
  have hne : ∀ᵐ p ∂markedHazard G, p.1 ≠ t := by
    refine ae_iff.2 ?_
    have : {p : ℝ≥0∞ × E | ¬ p.1 ≠ t} = {t} ×ˢ univ := by ext; simp
    rw [this, hL]
  refine setLIntegral_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hac.ae_le hG, ae_markedHazard_lt_top G, hne] with p h1 h2 h3
  simp only [mem_prod, mem_Iio, mem_Ioc, mem_univ, and_true]
  rcases h1 with h1 | h1
  · exact ⟨fun h => ⟨h1, h.le⟩, fun h => lt_of_le_of_ne h.2 h3⟩
  · exact absurd h1 h2.ne

end Fubini

/-! ### The law `Gʸ` before and at its jump -/

section OneStep

variable {E : Type*} [MeasurableSpace E] {G : Measure (ℝ≥0∞ × E)} {y : ℝ≥0∞ × E → ℝ≥0∞}
  {z₀ : E}

/-- On `[0, ∞) × E`, integrating against `Gʸ` is integrating against `y Sʸ L_G`. -/
theorem setLIntegral_hazardLaw_withDensity_Iio_top (hy : Measurable y) (z₀ : E)
    {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q in Iio ⊤ ×ˢ univ, f q ∂hazardLaw ((markedHazard G).withDensity y) z₀ =
      ∫⁻ p, y p * hazardSurvival ((markedHazard G).withDensity y) p.1 * f p
        ∂markedHazard G := by
  have hS : Measurable fun q : ℝ≥0∞ × E => hazardSurvival ((markedHazard G).withDensity y) q.1 :=
    (measurable_hazardSurvival _).comp measurable_fst
  rw [restrict_hazardLaw (withDensity_absolutelyContinuous _ _
      (markedHazard_singleton_top_prod G)),
    lintegral_withDensity_eq_lintegral_mul _ hS hf,
    lintegral_withDensity_eq_lintegral_mul _ hy (hS.mul hf)]
  simp only [Pi.mul_apply, mul_assoc]

variable [MeasurableSingletonClass E] [IsProbabilityMeasure G]

omit [MeasurableSingletonClass E] in
/-- If `L_G` has no atoms, `G` puts the mark `z₀` at `t = ∞` and `ε ≤ y ≤ C` with `0 < ε`,
`C < ∞`, the hypotheses of Girsanov's theorem for one point hold. -/
theorem GirsanovAdmissible.of_le_of_le (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0)
    {ε C : ℝ≥0} (hε : ε ≠ 0) (hyε : ∀ q, (ε : ℝ≥0∞) ≤ y q) (hyC : ∀ q, y q ≤ C)
    (hz : ∀ᵐ q ∂G, q.1 = ⊤ → q.2 = z₀) : GirsanovAdmissible G y z₀ := by
  refine GirsanovAdmissible.of_le hL ENNReal.coe_ne_top hyC (fun h0 => ?_) hz
  have hS := markedSurvival_eq_expNeg hL ⊤
  rw [Ici_top, h0, eq_comm, ENNReal.coe_eq_zero, ENNReal.expNeg_eq_zero_iff] at hS
  have hm : MeasurableSet (Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ε * markedHazard G (Iio ⊤ ×ˢ univ) := by
        rw [hS, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hε)]
    _ = ∫⁻ _ in Iio ⊤ ×ˢ univ, (ε : ℝ≥0∞) ∂markedHazard G := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ q in Iio ⊤ ×ˢ univ, y q ∂markedHazard G := lintegral_mono fun q => hyε q
    _ = (markedHazard G).withDensity y (Iio ⊤ ×ˢ univ) := (withDensity_apply _ hm).symm

omit [MeasurableSingletonClass E] in
theorem isProbabilityMeasure_hazardLaw_withDensity (hadm : GirsanovAdmissible G y z₀) :
    IsProbabilityMeasure (hazardLaw ((markedHazard G).withDensity y) z₀) :=
  isProbabilityMeasure_hazardLaw (fun t => withDensity_absolutelyContinuous _ _ (hadm.noAtom t))
    hadm.exists_gt z₀

/-- Under `Gʸ`, `Gʸ(T > t) = Sʸ(t)` at every finite time `t`. -/
theorem hazardLaw_withDensity_Ioi_prod (hadm : GirsanovAdmissible G y z₀) (hy : Measurable y)
    {t : ℝ≥0∞} (ht : t < ⊤) :
    hazardLaw ((markedHazard G).withDensity y) z₀ (Ioi t ×ˢ univ) =
      hazardSurvival ((markedHazard G).withDensity y) t := by
  have hatom : ∀ s, (markedHazard G).withDensity y ({s} ×ˢ univ) = 0 := fun s =>
    withDensity_absolutelyContinuous _ _ (hadm.noAtom s)
  have h0 : hazardLaw ((markedHazard G).withDensity y) z₀ ({t} ×ˢ univ) = 0 := by
    rw [hazardLaw_withDensity_eq_withDensity hadm.noAtom hy hadm.exists_gt hadm.mass_top z₀
      hadm.mark_top]
    exact withDensity_absolutelyContinuous _ _
      (measure_singleton_prod_eq_zero_of_markedHazard hadm.noAtom ht)
  rw [← hazardLaw_Ici_prod hatom hadm.exists_gt z₀ t, ← Ioi_union_left, union_prod,
    measure_union (disjoint_left.2 fun q (h : q ∈ Ioi t ×ˢ univ) (h' : q ∈ {t} ×ˢ univ) =>
      (ne_of_gt h.1) h'.1) ((measurableSet_singleton t).prod MeasurableSet.univ), h0, add_zero]

/-- **Fubini under `Gʸ`**: `E_{Gʸ}[∫_{[0, T) × E} g dL_G] = ∫ g Sʸ dL_G`. -/
theorem lintegral_hazardLaw_withDensity_setLIntegral_Iio_prod (hadm : GirsanovAdmissible G y z₀)
    (hy : Measurable y) {g : ℝ≥0∞ × E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, (∫⁻ p in Iio q.1 ×ˢ univ, g p ∂markedHazard G)
        ∂hazardLaw ((markedHazard G).withDensity y) z₀ =
      ∫⁻ p, g p * hazardSurvival ((markedHazard G).withDensity y) p.1 ∂markedHazard G := by
  have := isProbabilityMeasure_hazardLaw_withDensity hadm
  rw [lintegral_setLIntegral_Iio_prod _ _ hg]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_markedHazard_lt_top G] with p hp
  rw [hazardLaw_withDensity_Ioi_prod hadm hy hp]

omit [MeasurableSingletonClass E] in
/-- `∫ y Sʸ dL_G = Gʸ([0, ∞) × E) ≤ 1`. -/
theorem lintegral_mul_hazardSurvival_le_one (hadm : GirsanovAdmissible G y z₀)
    (hy : Measurable y) :
    ∫⁻ p, y p * hazardSurvival ((markedHazard G).withDensity y) p.1 ∂markedHazard G ≤ 1 := by
  have := isProbabilityMeasure_hazardLaw_withDensity hadm
  have h := setLIntegral_hazardLaw_withDensity_Iio_top (G := G) hy z₀ (f := fun _ => 1)
    measurable_const
  simp only [mul_one] at h
  rw [← h, setLIntegral_one]
  exact prob_le_one

omit [MeasurableSingletonClass E] in
/-- If `y ≥ ε > 0`, `E_{Gʸ}[L_G([0, T) × E)] = ∫ Sʸ dL_G ≤ ε⁻¹`. -/
theorem lintegral_hazardSurvival_le_inv (hadm : GirsanovAdmissible G y z₀) (hy : Measurable y)
    {ε : ℝ≥0} (hε : ε ≠ 0) (hyε : ∀ q, (ε : ℝ≥0∞) ≤ y q) :
    ∫⁻ p, hazardSurvival ((markedHazard G).withDensity y) p.1 ∂markedHazard G ≤ (ε : ℝ≥0∞)⁻¹ := by
  set S := fun p : ℝ≥0∞ × E => hazardSurvival ((markedHazard G).withDensity y) p.1
  have hε' : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε
  calc ∫⁻ p, S p ∂markedHazard G
      ≤ ∫⁻ p, (ε : ℝ≥0∞)⁻¹ * (y p * S p) ∂markedHazard G := by
        refine lintegral_mono fun p => ?_
        calc S p = (ε : ℝ≥0∞)⁻¹ * ε * S p := by
              rw [ENNReal.inv_mul_cancel hε' ENNReal.coe_ne_top, one_mul]
          _ ≤ (ε : ℝ≥0∞)⁻¹ * (y p * S p) := by
              rw [mul_assoc]
              gcongr
              exact hyε p
    _ = (ε : ℝ≥0∞)⁻¹ * ∫⁻ p, y p * S p ∂markedHazard G :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hε')
    _ ≤ (ε : ℝ≥0∞)⁻¹ * 1 := by gcongr; exact lintegral_mul_hazardSurvival_le_one hadm hy
    _ = (ε : ℝ≥0∞)⁻¹ := mul_one _

/-- **Relative entropy of `Gʸ` with respect to `G`, survival form.** Let `G` satisfy the
hypotheses of Girsanov's theorem for one point and let `ε ≤ y ≤ C` with `0 < ε`, `C < ∞`. Then
`H(Gʸ | G) = ∫ (y log y - y + 1)(t, z) Sʸ(t) L_G(dt, dz)`, with `Sʸ(t) = Gʸ(T > t)` the survival
function of `Gʸ`. -/
theorem klDiv_hazardLaw_withDensity_eq_lintegral_hazardSurvival
    (hadm : GirsanovAdmissible G y z₀) (hy : Measurable y) {ε C : ℝ≥0} (hε : ε ≠ 0)
    (hyε : ∀ q, (ε : ℝ≥0∞) ≤ y q) (hyC : ∀ q, y q ≤ C) :
    klDiv (hazardLaw ((markedHazard G).withDensity y) z₀) G =
      ∫⁻ p, ENNReal.ofReal (klFun (y p).toReal) *
        hazardSurvival ((markedHazard G).withDensity y) p.1 ∂markedHazard G := by
  have := isProbabilityMeasure_hazardLaw_withDensity hadm
  have hGy : hazardLaw ((markedHazard G).withDensity y) z₀ =
      G.withDensity (markedGirsanovDensity G y) :=
    hazardLaw_withDensity_eq_withDensity hadm.noAtom hy hadm.exists_gt hadm.mass_top z₀
      hadm.mark_top
  have hac : hazardLaw ((markedHazard G).withDensity y) z₀ ≪ G := by
    rw [hGy]
    exact withDensity_absolutelyContinuous _ _
  have hD : Measurable (markedGirsanovDensity G y) := measurable_markedGirsanovDensity G hy
  have hSm : Measurable fun q : ℝ≥0∞ × E => hazardSurvival ((markedHazard G).withDensity y) q.1 :=
    (measurable_hazardSurvival _).comp measurable_fst
  have hmono : ∀ M : Measure (ℝ≥0∞ × E), Measurable fun q : ℝ≥0∞ × E => M (Iio q.1 ×ˢ univ) :=
    fun M => (Monotone.measurable fun (a b : ℝ≥0∞) h =>
      measure_mono (prod_mono (Iio_subset_Iio h) subset_rfl)).comp measurable_fst
  have hset : ∀ t : ℝ≥0∞, MeasurableSet (Iio t ×ˢ (univ : Set E)) := fun t =>
    measurableSet_Iio.prod MeasurableSet.univ
  have hintΛ : ∫⁻ q, markedHazard G (Iio q.1 ×ˢ univ)
      ∂hazardLaw ((markedHazard G).withDensity y) z₀ =
        ∫⁻ p, hazardSurvival ((markedHazard G).withDensity y) p.1 ∂markedHazard G := by
    have h := lintegral_hazardLaw_withDensity_setLIntegral_Iio_prod hadm hy
      (g := fun _ => 1) measurable_const
    simp only [setLIntegral_one, one_mul] at h
    exact h
  have hintΛy : ∫⁻ q, (markedHazard G).withDensity y (Iio q.1 ×ˢ univ)
      ∂hazardLaw ((markedHazard G).withDensity y) z₀ =
        ∫⁻ p, y p * hazardSurvival ((markedHazard G).withDensity y) p.1 ∂markedHazard G := by
    rw [← lintegral_hazardLaw_withDensity_setLIntegral_Iio_prod hadm hy hy]
    exact lintegral_congr fun q => withDensity_apply _ (hset q.1)
  have hfinS : ∫⁻ p, hazardSurvival ((markedHazard G).withDensity y) p.1 ∂markedHazard G ≠ ⊤ :=
    ((lintegral_hazardSurvival_le_inv hadm hy hε hyε).trans_lt
      (ENNReal.inv_lt_top.2 (ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)))).ne
  have hfinyS : ∫⁻ p, y p * hazardSurvival ((markedHazard G).withDensity y) p.1
      ∂markedHazard G ≠ ⊤ :=
    ((lintegral_mul_hazardSurvival_le_one hadm hy).trans_lt ENNReal.one_lt_top).ne
  have haeΛ : ∀ᵐ q ∂hazardLaw ((markedHazard G).withDensity y) z₀,
      markedHazard G (Iio q.1 ×ˢ univ) < ⊤ := ae_lt_top (hmono _) (hintΛ ▸ hfinS)
  have haeΛy : ∀ᵐ q ∂hazardLaw ((markedHazard G).withDensity y) z₀,
      (markedHazard G).withDensity y (Iio q.1 ×ˢ univ) < ⊤ := ae_lt_top (hmono _) (hintΛy ▸ hfinyS)
  -- bounds on `y` and `log y`
  have hyne : ∀ q, y q ≠ ⊤ := fun q => ne_top_of_le_ne_top ENNReal.coe_ne_top (hyC q)
  have hyR : ∀ q, (ε : ℝ) ≤ (y q).toReal ∧ (y q).toReal ≤ C := fun q =>
    ⟨by simpa using ENNReal.toReal_mono (hyne q) (hyε q),
      by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hyC q)⟩
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  have hlog : ∀ q, |Real.log (y q).toReal| ≤ |Real.log ε| + |Real.log C| := fun q => by
    have h1 := Real.log_le_log hεpos (hyR q).1
    have h2 := Real.log_le_log (hεpos.trans_le (hyR q).1) (hyR q).2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log ε), abs_nonneg (Real.log C)]
    · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log ε)]
  have hlogm : Measurable fun q => Real.log (y q).toReal := hy.ennreal_toReal.log
  -- the log-likelihood ratio
  have hllr : ∀ᵐ q ∂hazardLaw ((markedHazard G).withDensity y) z₀,
      llr (hazardLaw ((markedHazard G).withDensity y) z₀) G q =
        (Iio ⊤ ×ˢ univ).indicator (fun q => Real.log (y q).toReal) q +
          (markedHazard G (Iio q.1 ×ˢ univ)).toReal -
            ((markedHazard G).withDensity y (Iio q.1 ×ˢ univ)).toReal := by
    have hrn : ∀ᵐ q ∂hazardLaw ((markedHazard G).withDensity y) z₀,
        (hazardLaw ((markedHazard G).withDensity y) z₀).rnDeriv G q =
          markedGirsanovDensity G y q := by
      rw [hGy]
      exact (withDensity_absolutelyContinuous G _).ae_le (Measure.rnDeriv_withDensity G hD)
    filter_upwards [hrn, haeΛ, haeΛy] with q hq hΛq hΛyq
    have hrpos : 0 < (if q.1 < ⊤ then y q else 1).toReal := by
      split_ifs
      · exact hεpos.trans_le (hyR q).1
      · simp
    have hra : Real.log (if q.1 < ⊤ then y q else 1).toReal =
        (Iio ⊤ ×ˢ univ).indicator (fun q => Real.log (y q).toReal) q := by
      by_cases h : q.1 < ⊤ <;> simp [h]
    rw [llr_def]
    dsimp only
    rw [hq, markedGirsanovDensity, hazardSurvival, hazardSurvival, coe_expNeg_of_ne_top hΛyq.ne,
      coe_expNeg_of_ne_top hΛq.ne, ENNReal.toReal_div, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_div (mul_pos hrpos (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hrpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, hra]
    ring
  have hia : Integrable ((Iio ⊤ ×ˢ univ).indicator fun q => Real.log (y q).toReal)
      (hazardLaw ((markedHazard G).withDensity y) z₀) :=
    Integrable.of_bound (hlogm.indicator (hset ⊤)).aestronglyMeasurable _
      (ae_of_all _ fun q => (norm_indicator_le_norm_self _ q).trans
        (by rw [Real.norm_eq_abs]; exact hlog q))
  have hib : Integrable (fun q => (markedHazard G (Iio q.1 ×ˢ univ)).toReal)
      (hazardLaw ((markedHazard G).withDensity y) z₀) :=
    integrable_toReal_of_lintegral_ne_top (hmono _).aemeasurable (hintΛ ▸ hfinS)
  have hic : Integrable (fun q => ((markedHazard G).withDensity y (Iio q.1 ×ˢ univ)).toReal)
      (hazardLaw ((markedHazard G).withDensity y) z₀) :=
    integrable_toReal_of_lintegral_ne_top (hmono _).aemeasurable (hintΛy ▸ hfinyS)
  have hint : Integrable (llr (hazardLaw ((markedHazard G).withDensity y) z₀) G)
      (hazardLaw ((markedHazard G).withDensity y) z₀) :=
    ((hia.add hib).sub hic).congr (hllr.mono fun q hq => hq.symm)
  have hIa : ∫ q, (Iio ⊤ ×ˢ univ).indicator (fun q => Real.log (y q).toReal) q
      ∂hazardLaw ((markedHazard G).withDensity y) z₀ =
        ∫ p, (y p * hazardSurvival ((markedHazard G).withDensity y) p.1).toReal *
          Real.log (y p).toReal ∂markedHazard G := by
    rw [integral_indicator (hset ⊤), restrict_hazardLaw (withDensity_absolutelyContinuous _ _
      (markedHazard_singleton_top_prod G)), ← withDensity_mul _ hy hSm,
      integral_withDensity_eq_integral_toReal_smul (hy.mul hSm)
        (ae_of_all _ fun p => ENNReal.mul_lt_top (hyne p).lt_top
          (hazardSurvival_ne_top _ _).lt_top)]
    rfl
  -- the right-hand side
  have hg1 : Integrable
      (fun p => (y p * hazardSurvival ((markedHazard G).withDensity y) p.1).toReal)
      (markedHazard G) :=
    integrable_toReal_of_lintegral_ne_top (hy.mul hSm).aemeasurable hfinyS
  have hg0 : Integrable (fun p => (hazardSurvival ((markedHazard G).withDensity y) p.1).toReal)
      (markedHazard G) :=
    integrable_toReal_of_lintegral_ne_top hSm.aemeasurable hfinS
  have hg1l : Integrable (fun p =>
      (y p * hazardSurvival ((markedHazard G).withDensity y) p.1).toReal *
        Real.log (y p).toReal) (markedHazard G) :=
    hg1.mul_bdd hlogm.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hlog p)
  have hKeq : ∀ p, (y p * hazardSurvival ((markedHazard G).withDensity y) p.1).toReal *
      Real.log (y p).toReal + (hazardSurvival ((markedHazard G).withDensity y) p.1).toReal -
        (y p * hazardSurvival ((markedHazard G).withDensity y) p.1).toReal =
      klFun (y p).toReal * (hazardSurvival ((markedHazard G).withDensity y) p.1).toReal :=
    fun p => by
      rw [ENNReal.toReal_mul, klFun_apply]
      ring
  have hK : ∀ p, ENNReal.ofReal (klFun (y p).toReal) *
      hazardSurvival ((markedHazard G).withDensity y) p.1 =
      ENNReal.ofReal ((y p * hazardSurvival ((markedHazard G).withDensity y) p.1).toReal *
        Real.log (y p).toReal + (hazardSurvival ((markedHazard G).withDensity y) p.1).toReal -
          (y p * hazardSurvival ((markedHazard G).withDensity y) p.1).toReal) := fun p => by
    rw [hKeq, ENNReal.ofReal_mul (klFun_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal (hazardSurvival_ne_top _ _)]
  have hiab : Integrable (fun q => (Iio ⊤ ×ˢ univ).indicator (fun q => Real.log (y q).toReal) q +
      (markedHazard G (Iio q.1 ×ˢ univ)).toReal)
      (hazardLaw ((markedHazard G).withDensity y) z₀) := hia.add hib
  have hg10 : Integrable (fun p =>
      (y p * hazardSurvival ((markedHazard G).withDensity y) p.1).toReal * Real.log (y p).toReal +
        (hazardSurvival ((markedHazard G).withDensity y) p.1).toReal) (markedHazard G) :=
    hg1l.add hg0
  have hg101 : Integrable (fun p =>
      (y p * hazardSurvival ((markedHazard G).withDensity y) p.1).toReal * Real.log (y p).toReal +
        (hazardSurvival ((markedHazard G).withDensity y) p.1).toReal -
          (y p * hazardSurvival ((markedHazard G).withDensity y) p.1).toReal) (markedHazard G) :=
    hg10.sub hg1
  rw [klDiv_of_ac_of_integrable hac hint]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae hllr, integral_sub hiab hic, integral_add hia hib, hIa,
    integral_toReal (hmono _).aemeasurable haeΛ, integral_toReal (hmono _).aemeasurable haeΛy,
    hintΛ, hintΛy, lintegral_congr hK, ← ofReal_integral_eq_lintegral_ofReal hg101
      (ae_of_all _ fun p => by
        simp only [Pi.zero_apply]
        rw [hKeq]
        exact mul_nonneg (klFun_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg),
    integral_sub hg10 hg1, integral_add hg1l hg0,
    integral_toReal hSm.aemeasurable (ae_of_all _ fun p => (hazardSurvival_ne_top _ _).lt_top),
    integral_toReal (f := fun p => y p * hazardSurvival ((markedHazard G).withDensity y) p.1)
      (hy.mul hSm).aemeasurable (ae_of_all _ fun p => ENNReal.mul_lt_top (hyne p).lt_top
        (hazardSurvival_ne_top _ _).lt_top)]

/-- **Relative entropy of `Gʸ` with respect to `G`** (the one-point case of Jacod 1975, §5):
under the hypotheses of `klDiv_hazardLaw_withDensity_eq_lintegral_hazardSurvival`,
`H(Gʸ | G) = E_{Gʸ}[∫_{[0, T) × E} (y log y - y + 1) dL_G]`, where `(T, Z)` has law `Gʸ`. -/
theorem klDiv_hazardLaw_withDensity (hadm : GirsanovAdmissible G y z₀) (hy : Measurable y)
    {ε C : ℝ≥0} (hε : ε ≠ 0) (hyε : ∀ q, (ε : ℝ≥0∞) ≤ y q) (hyC : ∀ q, y q ≤ C) :
    klDiv (hazardLaw ((markedHazard G).withDensity y) z₀) G =
      ∫⁻ q, (∫⁻ p in Iio q.1 ×ˢ univ, ENNReal.ofReal (klFun (y p).toReal) ∂markedHazard G)
        ∂hazardLaw ((markedHazard G).withDensity y) z₀ := by
  rw [klDiv_hazardLaw_withDensity_eq_lintegral_hazardSurvival hadm hy hε hyε hyC,
    lintegral_hazardLaw_withDensity_setLIntegral_Iio_prod hadm hy (by fun_prop)]

end OneStep

/-! ### Conditional relative entropy of a kernel with a density -/

section CompProd

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- **Conditional relative entropy**: for a Markov kernel `κ` and a measurable density `f` such
that `κ_f = κ.withDensity f` is Markov, `H(μ ⊗ κ_f | μ ⊗ κ) = ∫ H(κ_f(x) | κ(x)) μ(dx)`. -/
theorem klDiv_compProd_withDensity (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β)
    [IsMarkovKernel κ] {f : α → β → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    [IsMarkovKernel (κ.withDensity f)] :
    klDiv (μ ⊗ₘ κ.withDensity f) (μ ⊗ₘ κ) = ∫⁻ x, klDiv (κ.withDensity f x) (κ x) ∂μ := by
  have hf' : Measurable fun p : α × β => f p.1 p.2 := hf
  have hac : μ ⊗ₘ κ.withDensity f ≪ μ ⊗ₘ κ := by
    rw [Measure.compProd_withDensity hf]
    exact withDensity_absolutelyContinuous _ _
  have hrn : (μ ⊗ₘ κ.withDensity f).rnDeriv (μ ⊗ₘ κ) =ᵐ[μ ⊗ₘ κ] fun p => f p.1 p.2 := by
    rw [Measure.compProd_withDensity hf]
    exact Measure.rnDeriv_withDensity _ hf'
  rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_congr_ae (hrn.mono fun p hp => by rw [hp]),
    Measure.lintegral_compProd (by fun_prop)]
  refine lintegral_congr fun x => ?_
  have hacx : κ.withDensity f x ≪ κ x := by
    rw [Kernel.withDensity_apply κ hf x]
    exact withDensity_absolutelyContinuous _ _
  have hrnx : (κ.withDensity f x).rnDeriv (κ x) =ᵐ[κ x] f x := by
    rw [Kernel.withDensity_apply κ hf x]
    exact Measure.rnDeriv_withDensity _ hf.of_uncurry_left
  rw [klDiv_eq_lintegral_klFun_of_ac hacx]
  refine lintegral_congr_ae (hrnx.mono fun p hp => ?_)
  simp only [hp]

end CompProd

/-! ### Relative entropy of two marked point processes on `σ(Yₙ)` -/

section MPP

variable {E : Type*} [MeasurableSpace E] {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}

/-- **Chain rule along the strata**: with `P = mppLaw G μ₀` and `Pʸ = mppLaw Gʸ μ₀`, the relative
entropy on `σ(Yₙ)` is the sum over `k < n` of the `Pʸ`-averaged relative entropies of the
conditional laws `Gʸₖ(Yₖ)` and `Gₖ(Yₖ)` of the next point. -/
theorem klDiv_map_mppHist_mppLaw_girsanovKernel [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] (hy : ∀ n, Measurable (y n)) (n : ℕ) :
    klDiv ((mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).map (mppHist seqTime seqMark n))
        ((mppLaw G μ₀).map (mppHist seqTime seqMark n)) =
      ∑ k ∈ Finset.range n, ∫⁻ x, klDiv (girsanovKernel (G k) (y k) x) (G k x)
        ∂((mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).map (mppHist seqTime seqMark k)) := by
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark
  have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark
  induction n with
  | zero =>
    rw [map_mppHist_zero_seq, map_mppHist_zero_seq, map_apply_zero_mppLaw, map_apply_zero_mppLaw,
      klDiv_self, Finset.sum_range_zero]
  | succ n ih =>
    have hsucc : ∀ M : Measure (ℕ → ℝ≥0∞ × E), M.map (mppHist seqTime seqMark (n + 1)) =
        (M.map fun ω => (mppHist seqTime seqMark n ω, mppNext seqTime seqMark n ω)).map
          fun x => Fin.snoc (α := fun _ => ℝ≥0∞ × E) x.1 x.2 := by
      intro M
      rw [Measure.map_map (measurable_snoc_prod n) ((hY n).prodMk (hW n))]
      congr 1
      funext ω
      exact mppHist_succ n ω
    have hinv : Measurable fun w : Fin (n + 1 + 1) → ℝ≥0∞ × E =>
        (Fin.init w, w (Fin.last (n + 1))) :=
      (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have : IsMarkovKernel ((G n).withDensity fun x q =>
        markedGirsanovDensity (G n x) (fun q => y n (x, q)) q) :=
      inferInstanceAs (IsMarkovKernel (girsanovKernel (G n) (y n)))
    have hlast := klDiv_compProd_withDensity
      ((mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).map (mppHist seqTime seqMark n)) (G n)
      (measurable_markedGirsanovDensity_uncurry (G n) (hy n))
    rw [hsucc, hsucc, map_mppHist_mppNext_mppLaw, map_mppHist_mppNext_mppLaw,
      klDiv_map_eq_of_ae_leftInverse (measurable_snoc_prod n) hinv
        (ae_of_all _ fun x => by simp [Fin.init_snoc, Fin.snoc_last])
        (ae_of_all _ fun x => by simp [Fin.init_snoc, Fin.snoc_last]),
      klDiv_compProd_eq_add, ih, Finset.sum_range_succ]
    exact congrArg _ hlast

/-- **Relative entropy of `Pʸ` with respect to `P` on `σ(Yₙ)`** (Jacod 1975, §5): if every
`Gₖ(x)` satisfies the hypotheses of Girsanov's theorem for one point and `ε ≤ yₖ ≤ C` with
`0 < ε`, `C < ∞`, then `H(Pʸ|σ(Yₙ) | P|σ(Yₙ))` equals
`Eʸ[∑_{k < n} ∫_{[0, Tₖ₊₁) × E} (yₖ log yₖ - yₖ + 1)(Yₖ, ·) dL_{Gₖ(Yₖ)}]`. -/
theorem klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum [MeasurableSingletonClass E]
    [∀ n, IsMarkovKernel (G n)] [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))]
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (hy : ∀ n, Measurable (y n)) {z₀ : E}
    (hadm : ∀ n x, GirsanovAdmissible (G n x) (fun q => y n (x, q)) z₀) {ε C : ℝ≥0}
    (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C) (n : ℕ) :
    klDiv ((mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).map (mppHist seqTime seqMark n))
        ((mppLaw G μ₀).map (mppHist seqTime seqMark n)) =
      ∑ k ∈ Finset.range n, ∫⁻ ω, (∫⁻ p in Iio (seqTime (k + 1) ω) ×ˢ univ,
          ENNReal.ofReal (klFun (y k (mppHist seqTime seqMark k ω, p)).toReal)
            ∂markedHazard (G k (mppHist seqTime seqMark k ω)))
        ∂mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ := by
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark
  have hW := measurable_mppNext (measurable_seqTime (E := E)) measurable_seqMark
  rw [klDiv_map_mppHist_mppLaw_girsanovKernel hy n]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hh : Measurable fun x : (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
      ENNReal.ofReal (klFun (y k x).toReal) :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp (hy k).ennreal_toReal)
  have hF : Measurable fun x : (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
      ∫⁻ p in Iio x.2.1 ×ˢ univ, ENNReal.ofReal (klFun (y k (x.1, p)).toReal)
        ∂markedHazard (G k x.1) := by
    have h := (measurable_withDensity_markedHazard_Iio (G k) hh).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
        Measurable fun x : (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => (x.1, x.2.1))
    convert h using 1
    funext x
    exact (withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ)).symm
  calc ∫⁻ x, klDiv (girsanovKernel (G k) (y k) x) (G k x)
        ∂((mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).map (mppHist seqTime seqMark k))
      = ∫⁻ x, ∫⁻ q, (∫⁻ p in Iio q.1 ×ˢ univ, ENNReal.ofReal (klFun (y k (x, p)).toReal)
          ∂markedHazard (G k x)) ∂(girsanovKernel (G k) (y k) x)
        ∂((mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).map (mppHist seqTime seqMark k)) := by
        refine lintegral_congr fun x => ?_
        rw [girsanovKernel_apply_eq_hazardLaw (G k) (hy k) x (hadm k x).noAtom
          (hadm k x).exists_gt (hadm k x).mass_top z₀ (hadm k x).mark_top]
        exact klDiv_hazardLaw_withDensity (hadm k x) ((hy k).comp measurable_prodMk_left) hε
          (fun _ => hyε k _) (fun _ => hyC k _)
    _ = ∫⁻ x, (∫⁻ p in Iio x.2.1 ×ˢ univ, ENNReal.ofReal (klFun (y k (x.1, p)).toReal)
          ∂markedHazard (G k x.1))
        ∂((mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).map
          (fun ω => (mppHist seqTime seqMark k ω, mppNext seqTime seqMark k ω))) := by
        rw [map_mppHist_mppNext_mppLaw, Measure.lintegral_compProd hF]
    _ = _ := lintegral_map hF ((hY k).prodMk (hW k))

/-- **Relative entropy of `Pʸ` with respect to `P` on `σ(Yₙ)`, written with the compensator**
(Jacod 1975, §5): if moreover every `Gₙ(x)` is carried by `{T > Tₙ(x)} ∪ {T = ∞}`, then
`H(Pʸ|σ(Yₙ) | P|σ(Yₙ))` equals
`Eʸ[∑_{k < n} ∫_{(Tₖ, Tₖ₊₁] × E} (yₖ log yₖ - yₖ + 1)(Yₖ, ·) dL_{Gₖ(Yₖ)}]`, i.e.
`Eʸ[∫_{(T₀, Tₙ] × E} (y log y - y + 1) dν]` with `ν` the compensator of `P` and
`y = yₖ(Yₖ, ·)` on `(Tₖ, Tₖ₊₁]`. -/
theorem klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum_Ioc [MeasurableSingletonClass E]
    [∀ n, IsMarkovKernel (G n)] [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))]
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (hy : ∀ n, Measurable (y n)) {z₀ : E}
    (hadm : ∀ n x, GirsanovAdmissible (G n x) (fun q => y n (x, q)) z₀)
    (hG : ∀ n x, ∀ᵐ q ∂(G n x), (x (Fin.last n)).1 < q.1 ∨ q.1 = ⊤) {ε C : ℝ≥0}
    (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) (hyC : ∀ n p, y n p ≤ C) (n : ℕ) :
    klDiv ((mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).map (mppHist seqTime seqMark n))
        ((mppLaw G μ₀).map (mppHist seqTime seqMark n)) =
      ∑ k ∈ Finset.range n, ∫⁻ ω, (∫⁻ p in Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ,
          ENNReal.ofReal (klFun (y k (mppHist seqTime seqMark k ω, p)).toReal)
            ∂markedHazard (G k (mppHist seqTime seqMark k ω)))
        ∂mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀ := by
  rw [klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum hy hadm hε hyε hyC n]
  refine Finset.sum_congr rfl fun k _ => lintegral_congr fun ω => ?_
  exact setLIntegral_markedHazard_Iio_prod_eq_Ioc (hadm k _).noAtom (hG k _) _ _

end MPP

end ProbabilityTheory.MarkedPointProcess

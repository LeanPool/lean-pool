/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovEntropy
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensityLaw

/-!
# The entropy of a Girsanov–Poisson law with an unbounded factor

The relative entropy of the law `Pʸ` with compensator `φ(t, ω, z) dt ν(dz)` with respect to the
Poisson law `P`, for a time-dependent random predictable factor with values in `[0, ∞]` and no
bound:

`KL(Pʸ ‖ P) = E_{Pʸ} ∫_{(T₀, T] × E} (φ log φ - φ + 1)(s, z) ds ν(dz)` in `[0, ∞]`,

both sides possibly infinite. lean-pool's one-point identity `klDiv_hazardLaw_withDensity`,
summed in `MarkedPointProcessEntropy`, assumes `ε ≤ y ≤ C`; here the bounds are removed.

## Setting and conventions

* lean-pool's canonical space `ℕ → [0, ∞] × E` (coordinates `seqTime`, `seqMark`), `P` the
  Poisson process with finite mark intensity `ν` (finite activity) and `Pʸ` the law built from
  Jacod's Girsanov kernels (`girsanovKernel`) of a factor `yₙ(Yₙ, ·)` of the history, read on the
  stratum `(Tₙ, Tₙ₊₁]` as `φ = mppPredFactor y`. This is the law of
  `MarkedPointProcessIntensityLaw`: its compensator is `φ(t, z) dt ν(dz)`, a time-dependent
  compensator.
* The factor takes values in `[0, ∞]`. The hypotheses are: measurable; admissible on every
  stratum (`GirsanovAdmissible`, equivalently Markov Girsanov kernels;
  `IsMPPLocallyFinite.girsanovAdmissible` of `MarkedPointProcessHellingerUnbounded` gives it for
  a locally integrable factor); finite almost everywhere for the Poisson hazard
  (`IsMPPLocallyFinite.ae_ne_top`); equal to `1` after the horizon `T < ∞`.
* **The horizon.** The finite horizon `T` is the case where the factor is `1` after `T`, and the
  entropy is taken on the whole canonical space (`𝓕_∞`). For a general factor, the entropy on
  `𝓕_T` is that of the factor stopped at `T` (`mppFactorUpTo`): the two laws agree on `𝓕_T` and
  the second has an `𝓕_T`-measurable density. This identification is not formalised here.
* `𝔥(x - 1) = x log x - x + 1` is Mathlib's `klFun x`; `KL(Q ‖ P)` is `klDiv Q P`.

## Main results

* `klDiv_hazardLaw_withDensity_eq_lintegral_hazardSurvival_of_ne_top`,
  `klDiv_hazardLaw_withDensity_of_ne_top`: **the entropy of one point for an unbounded factor**,
  `H(Gʸ | G) = ∫ 𝔥(y) Sʸ dL_G = E_{Gʸ} ∫_{[0, T) × E} 𝔥(y) dL_G`, for `y` finite
  `L_G`-almost everywhere with `∫ Sʸ dL_G = E_{Gʸ}[L_G([0, T) × E)] < ∞`, with no other bound;
  `lintegral_hazardSurvival_ne_top_of_eq_one`: the last condition holds when `y = 1` after a time
  at which `L_G` is finite.
* `klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum_of_ne_top`: the chain rule along the strata on
  `σ(Yₙ)`, for unbounded factors (lean-pool's `klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum`
  without `ε ≤ y ≤ C`);
  `klDiv_map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel_of_ne_top`: its Poisson form,
  `H(Pʸ|σ(Yₙ) | P|σ(Yₙ)) = Eʸ ∫_{(T₀, Tₙ] × E} 𝔥(φ) ds ν(dz)`, when
  `E_{Gʸ}[L([0, T) × E)] < ∞` on every stratum
  (`lintegral_hazardSurvival_poissonHazard_ne_top_of_eq_one` for a factor equal to `1` after `T`).
* `klDiv_mppLaw_girsanovKernel_poissonMPPKernel_of_ne_top`: on `𝓕_∞`, `(T₀, ∞]`, for a
  non-explosive `Pʸ`; `klDiv_mppLaw_girsanovKernel_poissonMPPKernel_of_le`: the case `y ≥ ε > 0`,
  unbounded above (lean-pool's identity without `y ≤ C`).
* `klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral_Ioc`: **the entropy identity on
  the horizon `[0, T]`**, with **no non-explosion hypothesis**;
  `IsMPPLocallyFinite.klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral_Ioc`: the same
  for a locally integrable factor with Markov Girsanov kernels.
* Tools: `lintegral_hazardLaw_withDensity_eq_add` (`∫ f dGʸ = ∫ y Sʸ f dL_G + Sʸ(∞) f(∞, z₀)`),
  `lintegral_eq_lintegral_markedHazard_add` (the same for `G`), `expNeg_mul_ofReal_klFun_add` and
  `klFun_mul_exp_add` (the pointwise identity), `aemeasurable_setLIntegral_Ioi_mppPredFactor`,
  `setLIntegral_Ioi_prod_eq_setLIntegral_Ioc_prod`, `ofReal_klFun_mppPredFactor_eq_zero`,
  `poissonHazard_Iic_prod_ne_top`.

## Proofs

**One point, by an exact identity in `[0, ∞]`, not by truncation.** With `S = e^{-Λ}`,
`Sʸ = e^{-Λʸ}`, `Λ = L_G([0, t) × E)`, `Λʸ = (y L_G)([0, t) × E)` and Jacod's density
`D = y Sʸ / S`, the identity
`S 𝔥(D) + y Sʸ Λʸ + Sʸ = Sʸ 𝔥(y) + y Sʸ Λ + S`
holds pointwise in `[0, ∞]` (also where `Λʸ = ∞`), and every term is nonnegative. Integrated
against `L_G`, it is the entropy formula once three Fubini identities are used:
`∫ y Sʸ Λ dL_G + Sʸ(∞) Λ(∞) = E_{Gʸ}[Λ(T)] = ∫ Sʸ dL_G`,
`∫ y Sʸ Λʸ dL_G + Sʸ(∞) Λʸ(∞) = E_{Gʸ}[Λʸ(T)] = ∫ y Sʸ dL_G`, and the total masses of `G` and
`Gʸ`. The only cancellation is that of `∫ y Sʸ Λ dL_G ≤ ∫ Sʸ dL_G`, hence the hypothesis
`∫ Sʸ dL_G < ∞`. The masses at `t = ∞` satisfy the same identity with `y = 1`.

**The process.** lean-pool's chain rule `klDiv_map_mppHist_mppLaw_girsanovKernel` has no
integrability hypothesis; summed along the strata, the one-point identity gives the entropy on
`σ(Yₙ)`, and lean-pool's `tendsto_klDiv_map_of_iSup_comap_eq` gives `𝓕_∞`. On `[0, T]`: if the
entropy is finite, `Pʸ ≪ P`, so `Pʸ` does not explode and monotone convergence applies; if it is
infinite, the right side dominates the entropies on `σ(Yₙ)`, which tend to it.

## Remarks

* No truncation of `y` (to `y ∧ n ∨ 1/n`) and no lower semicontinuity argument is needed: the
  identity is exact. Neither the density `L_t` of `MarkedPointProcessHellingerUnbounded` nor its
  Hellinger criteria are used, only their hypotheses (`IsMPPLocallyFinite`, the Markov Girsanov
  kernels).
* The one-point identity needs `E_{Gʸ}[L_G([0, T) × E)] < ∞`. On a finite horizon this is
  automatic; on `𝓕_∞` it holds for `y ≥ ε > 0` (lean-pool's `lintegral_hazardSurvival_le_inv`),
  hence `klDiv_mppLaw_girsanovKernel_poissonMPPKernel_of_le`, with non-explosion as a hypothesis.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (§5, the one-point likelihood ratio).
* S. Kullback, R. A. Leibler, *On information and sufficiency*, Ann. Math. Statist. 22 (1951),
  79–86.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

/-! ### The pointwise identity -/

/-- The real identity behind the entropy of one point: with `x = r e^{-b} / e^{-a}`,
`𝔥(x) e^{-a} + r e^{-b} b + e^{-b} = 𝔥(r) e^{-b} + r e^{-b} a + e^{-a}`, `𝔥 = klFun`. -/
theorem klFun_mul_exp_add (r a b : ℝ) :
    klFun (r * Real.exp (-b) / Real.exp (-a)) * Real.exp (-a) + r * Real.exp (-b) * b +
        Real.exp (-b) =
      klFun r * Real.exp (-b) + r * Real.exp (-b) * a + Real.exp (-a) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [zero_mul, zero_div, klFun_zero, one_mul, add_zero]
    ring
  · rw [klFun_apply, klFun_apply, Real.log_div (by positivity) (Real.exp_pos _).ne',
      Real.log_mul hr (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    field_simp
    ring

/-- **The pointwise identity in `[0, ∞]`.** For `Y, A < ∞` and any `B`,
`S 𝔥(Y Sʸ / S) + Y Sʸ B + Sʸ = Sʸ 𝔥(Y) + Y Sʸ A + S`, with `S = e^{-A}`, `Sʸ = e^{-B}`. -/
theorem expNeg_mul_ofReal_klFun_add {Y A : ℝ≥0∞} (B : ℝ≥0∞) (hY : Y ≠ ⊤) (hA : A ≠ ⊤) :
    (ENNReal.expNeg A : ℝ≥0∞) *
          ENNReal.ofReal (klFun (Y * ENNReal.expNeg B / ENNReal.expNeg A).toReal) +
        Y * ENNReal.expNeg B * B + ENNReal.expNeg B =
      ENNReal.expNeg B * ENNReal.ofReal (klFun Y.toReal) + Y * ENNReal.expNeg B * A +
        ENNReal.expNeg A := by
  rcases eq_or_ne B ⊤ with rfl | hB
  · simp [klFun_zero]
  have hk : ∀ x : ℝ, 0 ≤ x → 0 ≤ klFun x := fun x hx => klFun_nonneg hx
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ Y = ENNReal.ofReal r :=
    ⟨Y.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hY).symm⟩
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ A = ENNReal.ofReal a :=
    ⟨A.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hA).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 ≤ b ∧ B = ENNReal.ofReal b :=
    ⟨B.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hB).symm⟩
  rw [coe_expNeg_of_ne_top ENNReal.ofReal_ne_top, coe_expNeg_of_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hr]
  have he : ∀ c : ℝ, 0 < Real.exp c := Real.exp_pos
  rw [← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_div_of_pos (he _),
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hr (he _).le) (he _).le),
    ← ENNReal.ofReal_mul (he _).le, ← ENNReal.ofReal_mul (mul_nonneg hr (he _).le),
    ← ENNReal.ofReal_mul (he _).le, ← ENNReal.ofReal_mul (mul_nonneg hr (he _).le),
    ← ENNReal.ofReal_add (mul_nonneg (he _).le (hk _ (div_nonneg (mul_nonneg hr (he _).le)
      (he _).le))) (mul_nonneg (mul_nonneg hr (he _).le) hb),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (he _).le (hk _ (div_nonneg
      (mul_nonneg hr (he _).le) (he _).le))) (mul_nonneg (mul_nonneg hr (he _).le) hb)) (he _).le,
    ← ENNReal.ofReal_add (mul_nonneg (he _).le (hk _ hr)) (mul_nonneg (mul_nonneg hr (he _).le) ha),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (he _).le (hk _ hr))
      (mul_nonneg (mul_nonneg hr (he _).le) ha)) (he _).le]
  congr 1
  have h := klFun_mul_exp_add r a b
  linarith

/-- The bookkeeping of the entropy of one point, in `[0, ∞]`. -/
private theorem entropy_bookkeeping {KL K I₂ I₃ R I₄ I₅ Iy a b A B c : ℝ≥0∞}
    (hKL : KL = K + b * c) (h1 : K + I₂ + I₃ = R + I₄ + I₅) (ha : I₃ = I₄ + a * A)
    (hc : Iy = I₂ + a * B) (hd : Iy + a = 1) (he : I₅ + b = 1)
    (hstar : a * A + b = a * B + a + b * c) (hS : I₃ ≠ ⊤) : KL = R := by
  have hI₄ : I₄ ≠ ⊤ := ne_top_of_le_ne_top hS (ha ▸ le_self_add)
  have key : KL + (I₄ + 1) = R + (I₄ + 1) := by
    calc KL + (I₄ + 1) = (K + b * c) + (I₄ + (I₂ + a * B + a)) := by rw [hKL, ← hc, hd]
      _ = K + I₂ + I₄ + (a * B + a + b * c) := by ring
      _ = K + I₂ + (I₄ + a * A) + b := by rw [← hstar]; ring
      _ = R + (I₄ + (I₅ + b)) := by rw [← ha, h1]; ring
      _ = R + (I₄ + 1) := by rw [he]
  exact (ENNReal.add_left_inj (ENNReal.add_ne_top.2 ⟨hI₄, ENNReal.one_ne_top⟩)).1 key

/-! ### One point -/

section OneStep

variable {E : Type*} [MeasurableSpace E] {G : Measure (ℝ≥0∞ × E)} {y : ℝ≥0∞ × E → ℝ≥0∞}
  {z₀ : E}

/-- **Integrals against `Gʸ`**: `∫ f dGʸ = ∫ y Sʸ f dL_G + Sʸ(∞) f(∞, z₀)`. -/
theorem lintegral_hazardLaw_withDensity_eq_add (hy : Measurable y) (z₀ : E)
    {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂hazardLaw ((markedHazard G).withDensity y) z₀ =
      ∫⁻ p, y p * hazardSurvival ((markedHazard G).withDensity y) p.1 * f p ∂markedHazard G +
        hazardSurvival ((markedHazard G).withDensity y) ⊤ * f (⊤, z₀) := by
  have hS : Measurable fun q : ℝ≥0∞ × E => hazardSurvival ((markedHazard G).withDensity y) q.1 :=
    (measurable_hazardSurvival _).comp measurable_fst
  rw [hazardLaw, lintegral_add_measure, lintegral_withDensity_eq_lintegral_mul _ hS hf,
    lintegral_withDensity_eq_lintegral_mul _ hy (hS.mul hf), lintegral_smul_measure,
    lintegral_dirac' _ hf]
  simp only [Pi.mul_apply, mul_assoc, smul_eq_mul]

/-- **Integrals against `G`**: `∫ f dG = ∫ S f dL_G + S(∞) f(∞, z₀)` when `L_G` has no atoms and
`G` puts the mark `z₀` at `t = ∞`. -/
theorem lintegral_eq_lintegral_markedHazard_add [IsProbabilityMeasure G]
    (hL : ∀ t, markedHazard G ({t} ×ˢ univ) = 0) (hz : ∀ᵐ q ∂G, q.1 = ⊤ → q.2 = z₀)
    {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂G = ∫⁻ p, hazardSurvival (markedHazard G) p.1 * f p ∂markedHazard G +
      hazardSurvival (markedHazard G) ⊤ * f (⊤, z₀) := by
  have hA : MeasurableSet (Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  have hcompl : (Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E))ᶜ = {⊤} ×ˢ univ := by
    ext q
    simp
  have hS : ∀ t, G (Ici t ×ˢ univ) = hazardSurvival (markedHazard G) t := fun t =>
    markedSurvival_eq_expNeg hL t
  rw [← lintegral_add_compl f hA, ← withDensity_markedSurvival_markedHazard G,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_markedSurvival G) hf, hcompl,
    setLIntegral_congr_fun_ae ((measurableSet_singleton _).prod MeasurableSet.univ)
      (g := fun _ => f (⊤, z₀)) (hz.mono fun q hq hmem => ?_), setLIntegral_const, ← Ici_top,
    hS ⊤, mul_comm (f (⊤, z₀))]
  · simp only [Pi.mul_apply, hS]
  · have h1 : q.1 = ⊤ := hmem.1
    rw [show q = (⊤, z₀) from Prod.ext h1 (hq h1)]

variable [MeasurableSingletonClass E] [IsProbabilityMeasure G]

/-- **The entropy of one point for an unbounded factor, survival form.** Let `G` satisfy the
hypotheses of Girsanov's theorem for one point (`GirsanovAdmissible`), with a measurable factor
`y ≥ 0`, finite `L_G`-almost everywhere and with no other bound, such that
`E_{Gʸ}[L_G([0, T) × E)] = ∫ Sʸ dL_G` is finite. Then
`H(Gʸ | G) = ∫ (y log y - y + 1) Sʸ dL_G` in `[0, ∞]`. -/
theorem klDiv_hazardLaw_withDensity_eq_lintegral_hazardSurvival_of_ne_top
    (hadm : GirsanovAdmissible G y z₀) (hy : Measurable y)
    (hyt : ∀ᵐ p ∂markedHazard G, y p ≠ ⊤)
    (hS : ∫⁻ p, hazardSurvival ((markedHazard G).withDensity y) p.1 ∂markedHazard G ≠ ⊤) :
    klDiv (hazardLaw ((markedHazard G).withDensity y) z₀) G =
      ∫⁻ p, ENNReal.ofReal (klFun (y p).toReal) *
        hazardSurvival ((markedHazard G).withDensity y) p.1 ∂markedHazard G := by
  set L := markedHazard G with hLdef
  set μ := L.withDensity y with hμdef
  have := isProbabilityMeasure_hazardLaw_withDensity hadm
  have hGy : hazardLaw μ z₀ = G.withDensity (markedGirsanovDensity G y) :=
    hazardLaw_withDensity_eq_withDensity hadm.noAtom hy hadm.exists_gt hadm.mass_top z₀
      hadm.mark_top
  have hD : Measurable (markedGirsanovDensity G y) := measurable_markedGirsanovDensity G hy
  have hac : hazardLaw μ z₀ ≪ G := by
    rw [hGy]
    exact withDensity_absolutelyContinuous _ _
  have hset : ∀ t : ℝ≥0∞, MeasurableSet (Iio t ×ˢ (univ : Set E)) := fun t =>
    measurableSet_Iio.prod MeasurableSet.univ
  have hmono : ∀ M : Measure (ℝ≥0∞ × E), Measurable fun q : ℝ≥0∞ × E => M (Iio q.1 ×ˢ univ) :=
    fun M => (Monotone.measurable fun (a b : ℝ≥0∞) h =>
      measure_mono (prod_mono (Iio_subset_Iio h) subset_rfl)).comp measurable_fst
  have hSy : Measurable fun q : ℝ≥0∞ × E => hazardSurvival μ q.1 :=
    (measurable_hazardSurvival _).comp measurable_fst
  have hSL : Measurable fun q : ℝ≥0∞ × E => hazardSurvival L q.1 :=
    (measurable_hazardSurvival _).comp measurable_fst
  have hF : Measurable fun q => ENNReal.ofReal (klFun (markedGirsanovDensity G y q).toReal) :=
    (measurable_klFun.comp hD.ennreal_toReal).ennreal_ofReal
  have hFy : Measurable fun q => ENNReal.ofReal (klFun (y q).toReal) :=
    (measurable_klFun.comp hy.ennreal_toReal).ennreal_ofReal
  -- the entropy as an integral against `L_G`, plus the mass at `t = ∞`
  have hKL : klDiv (hazardLaw μ z₀) G =
      ∫⁻ p, hazardSurvival L p.1 * ENNReal.ofReal (klFun (markedGirsanovDensity G y p).toReal)
        ∂L + hazardSurvival L ⊤ *
          ENNReal.ofReal (klFun (hazardSurvival μ ⊤ / hazardSurvival L ⊤).toReal) := by
    have hrn : (hazardLaw μ z₀).rnDeriv G =ᵐ[G] markedGirsanovDensity G y := by
      rw [hGy]
      exact Measure.rnDeriv_withDensity G hD
    rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_congr_ae (hrn.mono fun q hq => by rw [hq]),
      lintegral_eq_lintegral_markedHazard_add hadm.noAtom hadm.mark_top hF]
    simp only [markedGirsanovDensity, lt_self_iff_false, ↓reduceIte, one_mul, hLdef, hμdef]
  -- the pointwise identity, `L_G`-almost everywhere
  have hfinL : ∀ᵐ p ∂L, L (Iio p.1 ×ˢ univ) ≠ ⊤ := by
    filter_upwards [(withDensity_absolutelyContinuous G (markedHazardDensity G)).ae_le
      (ae_markedSurvival_ne_zero G)] with p hp
    rw [markedSurvival_eq_expNeg hadm.noAtom, ne_eq, ENNReal.coe_eq_zero,
      ENNReal.expNeg_eq_zero_iff] at hp
    exact hp
  have hP : ∀ᵐ p ∂L,
      hazardSurvival L p.1 * ENNReal.ofReal (klFun (markedGirsanovDensity G y p).toReal) +
          y p * hazardSurvival μ p.1 * μ (Iio p.1 ×ˢ univ) + hazardSurvival μ p.1 =
        hazardSurvival μ p.1 * ENNReal.ofReal (klFun (y p).toReal) +
          y p * hazardSurvival μ p.1 * L (Iio p.1 ×ˢ univ) + hazardSurvival L p.1 := by
    filter_upwards [ae_markedHazard_lt_top G, hyt, hfinL] with p hp1 hp2 hp3
    have h := expNeg_mul_ofReal_klFun_add (μ (Iio p.1 ×ˢ univ)) hp2 hp3
    simp only [markedGirsanovDensity, hp1, ↓reduceIte]
    exact h
  -- integrating it
  have h1 : ∫⁻ p, hazardSurvival L p.1 *
        ENNReal.ofReal (klFun (markedGirsanovDensity G y p).toReal) ∂L +
      ∫⁻ p, y p * hazardSurvival μ p.1 * μ (Iio p.1 ×ˢ univ) ∂L +
      ∫⁻ p, hazardSurvival μ p.1 ∂L =
        ∫⁻ p, hazardSurvival μ p.1 * ENNReal.ofReal (klFun (y p).toReal) ∂L +
          ∫⁻ p, y p * hazardSurvival μ p.1 * L (Iio p.1 ×ˢ univ) ∂L +
          ∫⁻ p, hazardSurvival L p.1 ∂L := by
    have m1 : Measurable fun p : ℝ≥0∞ × E => hazardSurvival L p.1 *
        ENNReal.ofReal (klFun (markedGirsanovDensity G y p).toReal) := hSL.mul hF
    have m2 : Measurable fun p : ℝ≥0∞ × E => y p * hazardSurvival μ p.1 * μ (Iio p.1 ×ˢ univ) :=
      (hy.mul hSy).mul (hmono μ)
    have m3 : Measurable fun p : ℝ≥0∞ × E =>
        hazardSurvival μ p.1 * ENNReal.ofReal (klFun (y p).toReal) := hSy.mul hFy
    have m4 : Measurable fun p : ℝ≥0∞ × E => y p * hazardSurvival μ p.1 * L (Iio p.1 ×ˢ univ) :=
      (hy.mul hSy).mul (hmono L)
    have m12 : Measurable fun p : ℝ≥0∞ × E => hazardSurvival L p.1 *
        ENNReal.ofReal (klFun (markedGirsanovDensity G y p).toReal) +
          y p * hazardSurvival μ p.1 * μ (Iio p.1 ×ˢ univ) := m1.add m2
    have m34 : Measurable fun p : ℝ≥0∞ × E =>
        hazardSurvival μ p.1 * ENNReal.ofReal (klFun (y p).toReal) +
          y p * hazardSurvival μ p.1 * L (Iio p.1 ×ˢ univ) := m3.add m4
    rw [← lintegral_add_left m1, ← lintegral_add_left m12, lintegral_congr_ae hP,
      lintegral_add_left m34, lintegral_add_left m3]
  -- Fubini under `Gʸ`, with `g = 1` and `g = y`
  have ha : ∫⁻ p, hazardSurvival μ p.1 ∂L =
      ∫⁻ p, y p * hazardSurvival μ p.1 * L (Iio p.1 ×ˢ univ) ∂L +
        hazardSurvival μ ⊤ * L (Iio ⊤ ×ˢ univ) := by
    have h := lintegral_hazardLaw_withDensity_setLIntegral_Iio_prod hadm hy (g := fun _ => 1)
      measurable_const
    simp only [setLIntegral_one, one_mul] at h
    rw [← h, lintegral_hazardLaw_withDensity_eq_add hy z₀ (hmono L)]
  have hc : ∫⁻ p, y p * hazardSurvival μ p.1 ∂L =
      ∫⁻ p, y p * hazardSurvival μ p.1 * μ (Iio p.1 ×ˢ univ) ∂L +
        hazardSurvival μ ⊤ * μ (Iio ⊤ ×ˢ univ) := by
    have h := lintegral_hazardLaw_withDensity_setLIntegral_Iio_prod hadm hy hy
    rw [← h, ← lintegral_hazardLaw_withDensity_eq_add hy z₀ (hmono μ)]
    exact lintegral_congr fun q => (withDensity_apply _ (hset q.1)).symm
  have hd : ∫⁻ p, y p * hazardSurvival μ p.1 ∂L + hazardSurvival μ ⊤ = 1 := by
    have h := lintegral_hazardLaw_withDensity_eq_add (G := G) hy z₀ (f := fun _ => 1)
      measurable_const
    simp only [lintegral_const, measure_univ, mul_one] at h
    exact h.symm
  have he : ∫⁻ p, hazardSurvival L p.1 ∂L + hazardSurvival L ⊤ = 1 := by
    have h := lintegral_eq_lintegral_markedHazard_add hadm.noAtom hadm.mark_top (f := fun _ => 1)
      measurable_const
    simp only [lintegral_const, measure_univ, mul_one] at h
    exact h.symm
  -- the masses at `t = ∞`
  have hstar : hazardSurvival μ ⊤ * L (Iio ⊤ ×ˢ univ) + hazardSurvival L ⊤ =
      hazardSurvival μ ⊤ * μ (Iio ⊤ ×ˢ univ) + hazardSurvival μ ⊤ + hazardSurvival L ⊤ *
        ENNReal.ofReal (klFun (hazardSurvival μ ⊤ / hazardSurvival L ⊤).toReal) := by
    rcases eq_or_ne (L (Iio ⊤ ×ˢ univ)) ⊤ with hL | hL
    · have h0 : hazardSurvival L ⊤ = 0 := hazardSurvival_eq_zero_iff.2 hL
      have hG0 : G ({⊤} ×ˢ univ) = 0 := by
        rw [← Ici_top, markedSurvival_eq_expNeg hadm.noAtom]
        exact h0
      have h0' : hazardSurvival μ ⊤ = 0 := hazardSurvival_eq_zero_iff.2 (hadm.mass_top hG0)
      rw [h0, h0']
      simp
    · have h := expNeg_mul_ofReal_klFun_add (Y := 1) (μ (Iio ⊤ ×ˢ univ)) ENNReal.one_ne_top hL
      simp only [one_mul, ENNReal.toReal_one, klFun_one, ENNReal.ofReal_zero, mul_zero,
        zero_add] at h
      have e1 : hazardSurvival μ ⊤ = ENNReal.expNeg (μ (Iio ⊤ ×ˢ univ)) := rfl
      have e2 : hazardSurvival L ⊤ = ENNReal.expNeg (L (Iio ⊤ ×ˢ univ)) := rfl
      rw [e1, e2, ← h]
      ring
  -- the bookkeeping
  rw [entropy_bookkeeping hKL h1 ha hc hd he hstar hS]
  exact lintegral_congr fun p => mul_comm _ _

/-- **The entropy of one point for an unbounded factor** (the expectation form of lean-pool's
`klDiv_hazardLaw_withDensity`, without its bounds `ε ≤ y ≤ C`): under the hypotheses of
`klDiv_hazardLaw_withDensity_eq_lintegral_hazardSurvival_of_ne_top`,
`H(Gʸ | G) = E_{Gʸ}[∫_{[0, T) × E} (y log y - y + 1) dL_G]`, where `(T, Z)` has law `Gʸ`. -/
theorem klDiv_hazardLaw_withDensity_of_ne_top (hadm : GirsanovAdmissible G y z₀)
    (hy : Measurable y) (hyt : ∀ᵐ p ∂markedHazard G, y p ≠ ⊤)
    (hS : ∫⁻ p, hazardSurvival ((markedHazard G).withDensity y) p.1 ∂markedHazard G ≠ ⊤) :
    klDiv (hazardLaw ((markedHazard G).withDensity y) z₀) G =
      ∫⁻ q, (∫⁻ p in Iio q.1 ×ˢ univ, ENNReal.ofReal (klFun (y p).toReal) ∂markedHazard G)
        ∂hazardLaw ((markedHazard G).withDensity y) z₀ := by
  rw [klDiv_hazardLaw_withDensity_eq_lintegral_hazardSurvival_of_ne_top hadm hy hyt hS,
    lintegral_hazardLaw_withDensity_setLIntegral_Iio_prod hadm hy (by fun_prop)]

omit [MeasurableSingletonClass E] in
/-- **The finiteness condition holds when the factor is `1` after a time `T`** at which `L_G` is
finite: `∫ Sʸ dL_G ≤ L_G([0, T] × E) + 1`. -/
theorem lintegral_hazardSurvival_ne_top_of_eq_one (hadm : GirsanovAdmissible G y z₀)
    (hy : Measurable y) {T : ℝ≥0∞} (hT : markedHazard G (Iic T ×ˢ univ) ≠ ⊤)
    (h1 : ∀ p, T < p.1 → y p = 1) :
    ∫⁻ p, hazardSurvival ((markedHazard G).withDensity y) p.1 ∂markedHazard G ≠ ⊤ := by
  have hm : MeasurableSet (Iic T ×ˢ (univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
  have hle : ∀ p, hazardSurvival ((markedHazard G).withDensity y) p.1 ≤
      (Iic T ×ˢ univ).indicator 1 p + y p * hazardSurvival ((markedHazard G).withDensity y) p.1 :=
    fun p => by
      by_cases hp : p.1 ≤ T
      · rw [indicator_of_mem (show p ∈ Iic T ×ˢ univ from ⟨hp, mem_univ _⟩), Pi.one_apply]
        exact (hazardSurvival_le_one _ _).trans le_self_add
      · rw [h1 p (not_le.1 hp), one_mul]
        exact le_add_self
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_add_left (measurable_one.indicator hm), lintegral_indicator_one hm]
  exact ENNReal.add_ne_top.2 ⟨hT, ((lintegral_mul_hazardSurvival_le_one hadm hy).trans_lt
    ENNReal.one_lt_top).ne⟩

end OneStep


/-! ### Marked point processes on `σ(Yₙ)` -/

section MPP

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞}

/-- **The entropy on `σ(Yₙ)` for unbounded factors, along the strata.** If every `Gₖ(x)` and
`yₖ(x, ·)` satisfy the hypotheses of
`klDiv_hazardLaw_withDensity_eq_lintegral_hazardSurvival_of_ne_top`, then
`H(Pʸ|σ(Yₙ) | P|σ(Yₙ)) = Eʸ[∑_{k < n} ∫_{[0, Tₖ₊₁) × E} (yₖ log yₖ - yₖ + 1)(Yₖ, ·) dL_{Gₖ(Yₖ)}]`.
This is lean-pool's `klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum` without `ε ≤ y ≤ C`. -/
theorem klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum_of_ne_top
    {G : ∀ n, Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E)} [∀ n, IsMarkovKernel (G n)]
    [∀ n, IsMarkovKernel (girsanovKernel (G n) (y n))] {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] (hy : ∀ n, Measurable (y n)) {z₀ : E}
    (hadm : ∀ n x, GirsanovAdmissible (G n x) (fun q => y n (x, q)) z₀)
    (hyt : ∀ n x, ∀ᵐ q ∂markedHazard (G n x), y n (x, q) ≠ ⊤)
    (hS : ∀ n x, ∫⁻ q, hazardSurvival ((markedHazard (G n x)).withDensity fun q => y n (x, q))
      q.1 ∂markedHazard (G n x) ≠ ⊤) (n : ℕ) :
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
        exact klDiv_hazardLaw_withDensity_of_ne_top (hadm k x)
          ((hy k).comp measurable_prodMk_left) (hyt k x) (hS k x)
    _ = ∫⁻ x, (∫⁻ p in Iio x.2.1 ×ˢ univ, ENNReal.ofReal (klFun (y k (x.1, p)).toReal)
          ∂markedHazard (G k x.1))
        ∂((mppLaw (fun n => girsanovKernel (G n) (y n)) μ₀).map
          (fun ω => (mppHist seqTime seqMark k ω, mppNext seqTime seqMark k ω))) := by
        rw [map_mppHist_mppNext_mppLaw, Measure.lintegral_compProd hF]
    _ = _ := lintegral_map hF ((hY k).prodMk (hW k))

variable {ν : Measure E}

omit [MeasurableSingletonClass E] in
/-- After a point at time `s`, the Poisson hazard has finite mass on `[0, T] × E`, `T < ∞`. -/
theorem poissonHazard_Iic_prod_ne_top [IsFiniteMeasure ν] (s : ℝ≥0∞) {T : ℝ≥0∞} (hT : T ≠ ⊤) :
    poissonHazard ν s (Iic T ×ˢ univ) ≠ ⊤ := by
  rw [poissonHazard_prod s measurableSet_Iic MeasurableSet.univ]
  exact ENNReal.mul_ne_top (ne_top_of_le_ne_top (by rw [ennvolume_Iic]; exact hT)
    (measure_mono inter_subset_left)) (measure_ne_top _ _)

omit [MeasurableSingletonClass E] in
/-- On a stratum of the Poisson process, a factor equal to `1` after `T < ∞` has
`E_{Gʸ}[L([0, T) × E)] < ∞`. -/
theorem lintegral_hazardSurvival_poissonHazard_ne_top_of_eq_one [IsFiniteMeasure ν]
    (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀)
    {T : ℝ≥0∞} (hT : T ≠ ⊤) (hy1 : ∀ n x q, T < q.1 → y n (x, q) = 1) (n : ℕ)
    (x : Fin (n + 1) → ℝ≥0∞ × E) :
    ∫⁻ q, hazardSurvival ((poissonHazard ν (x (Fin.last n)).1).withDensity
      fun q => y n (x, q)) q.1 ∂poissonHazard ν (x (Fin.last n)).1 ≠ ⊤ := by
  have h := lintegral_hazardSurvival_ne_top_of_eq_one (hadm n x)
    ((hy n).comp measurable_prodMk_left) (T := T) (by
      rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
      exact poissonHazard_Iic_prod_ne_top _ hT) fun q hq => hy1 n x q hq
  rwa [poissonMPPKernel_apply, markedHazard_poissonNextKernel] at h

/-- **The entropy of the Girsanov–Poisson law on `σ(Yₙ)` for an unbounded factor**:
`H(Pʸ|σ(Yₙ) | P|σ(Yₙ)) = Eʸ[∫_{(T₀, Tₙ] × E} (φ log φ - φ + 1) ds ν(dz)]`, `φ = mppPredFactor y`,
for a factor admissible on every stratum, finite almost everywhere, with no bound, and such that
`E_{Gʸ}[L([0, T) × E)] = ∫ Sʸ dL` is finite on every stratum (`L` the Poisson hazard). -/
theorem klDiv_map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel_of_ne_top [IsFiniteMeasure ν]
    (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀)
    (hyt : ∀ n x, ∀ᵐ q ∂poissonHazard ν (x (Fin.last n)).1, y n (x, q) ≠ ⊤)
    (hS : ∀ n x, ∫⁻ q, hazardSurvival ((poissonHazard ν (x (Fin.last n)).1).withDensity
      fun q => y n (x, q)) q.1 ∂poissonHazard ν (x (Fin.last n)).1 ≠ ⊤)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (n : ℕ) :
    klDiv ((mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀).map
          (mppHist seqTime seqMark n))
        ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (mppHist seqTime seqMark n)) =
      ∫⁻ ω, (∫⁻ p in Ioc (seqTime 0 ω) (seqTime n ω) ×ˢ univ,
          ENNReal.ofReal (klFun (mppPredFactor y ω p).toReal) ∂(ennvolume.prod ν))
        ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ := by
  have hL : ∀ k (x : Fin (k + 1) → ℝ≥0∞ × E),
      markedHazard (poissonMPPKernel ν z₀ k x) = poissonHazard ν (x (Fin.last k)).1 := fun k x => by
    rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
  have hF : Measurable fun u : ℝ≥0∞ => ENNReal.ofReal (klFun u.toReal) :=
    ENNReal.measurable_ofReal.comp (continuous_klFun.measurable.comp ENNReal.measurable_toReal)
  rw [klDiv_map_mppHist_mppLaw_girsanovKernel_eq_sum_of_ne_top hy hadm
    (fun k x => by rw [hL]; exact hyt k x) (fun k x => by rw [hL]; exact hS k x) n]
  have hterm : ∀ k (ω : ℕ → ℝ≥0∞ × E),
      ∫⁻ p in Iio (seqTime (k + 1) ω) ×ˢ univ,
          ENNReal.ofReal (klFun (y k (mppHist seqTime seqMark k ω, p)).toReal)
            ∂markedHazard (poissonMPPKernel ν z₀ k (mppHist seqTime seqMark k ω)) =
        ∫⁻ p in Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ,
          ENNReal.ofReal (klFun (y k (mppHist seqTime seqMark k ω, p)).toReal)
            ∂(ennvolume.prod ν) := fun k ω => by
    rw [setLIntegral_markedHazard_Iio_prod_eq_Ioc (hadm k _).noAtom
      (ae_poissonMPPKernel_lt_or_eq_top z₀ k _), hL]
    exact setLIntegral_poissonHazard_Ioc_prod _ _ _
  simp only [hterm]
  have hmeas : ∀ k, Measurable fun ω : ℕ → ℝ≥0∞ × E =>
      ∫⁻ p in Ioc (seqTime k ω) (seqTime (k + 1) ω) ×ˢ univ,
        ENNReal.ofReal (klFun (y k (mppHist seqTime seqMark k ω, p)).toReal)
          ∂(ennvolume.prod ν) := fun k =>
    measurable_setLIntegral_Ioc_seqTime _ k (hF.comp (hy k))
  rw [← lintegral_finsetSum _ fun k _ => hmeas k]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_mppIncreasing_mppLaw_girsanovKernel (ν := ν) z₀ hy (μ₀ := μ₀)] with ω hω
  exact (setLIntegral_mppPredFactor_eq_sum _ (fun u => ENNReal.ofReal (klFun u.toReal)) hω n).symm

omit [MeasurableSingletonClass E] in
/-- An integrand that vanishes after `T` integrates over `(a, ∞] × E` as over `(a, T] × E`. -/
theorem setLIntegral_Ioi_prod_eq_setLIntegral_Ioc_prod {μ : Measure (ℝ≥0∞ × E)}
    {f : ℝ≥0∞ × E → ℝ≥0∞} {a T : ℝ≥0∞} (hf : ∀ p, T < p.1 → f p = 0) :
    ∫⁻ p in Ioi a ×ˢ univ, f p ∂μ = ∫⁻ p in Ioc a T ×ˢ univ, f p ∂μ := by
  rw [← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
    ← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  refine lintegral_congr fun p => ?_
  by_cases h1 : p ∈ Ioc a T ×ˢ univ
  · rw [indicator_of_mem h1, indicator_of_mem (prod_mono Ioc_subset_Ioi_self subset_rfl h1)]
  · rw [indicator_of_notMem h1]
    by_cases h2 : p ∈ Ioi a ×ˢ univ
    · rw [indicator_of_mem h2, hf p (not_le.1 fun h => h1 ⟨⟨h2.1, h⟩, mem_univ _⟩)]
    · rw [indicator_of_notMem h2]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- A factor equal to `1` after `T` has the entropy integrand `𝔥(φ) = 0` after `T`. -/
theorem ofReal_klFun_mppPredFactor_eq_zero {T : ℝ≥0∞} (hy1 : ∀ n x q, T < q.1 → y n (x, q) = 1)
    (ω : ℕ → ℝ≥0∞ × E) (p : ℝ≥0∞ × E) (hp : T < p.1) :
    ENNReal.ofReal (klFun (mppPredFactor y ω p).toReal) = 0 := by
  rw [mppPredFactor, hy1 _ _ _ hp, ENNReal.toReal_one, klFun_one, ENNReal.ofReal_zero]

omit [MeasurableSingletonClass E] in
/-- The integrand `ω ↦ ∫_{(T₀, ∞] × E} F(φ) ds ν(dz)` is almost everywhere measurable under a
non-explosive Girsanov transform of the Poisson law, for an unbounded factor. -/
theorem aemeasurable_setLIntegral_Ioi_mppPredFactor [IsFiniteMeasure ν] (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {F : ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F)
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω) :
    AEMeasurable (fun ω => ∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ, F (mppPredFactor y ω p)
      ∂(ennvolume.prod ν))
      (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀) := by
  have hinc := ae_mem_mppIncreasing_mppLaw_girsanovKernel (ν := ν) z₀ hy (μ₀ := μ₀)
  have hexp : ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀),
      ∀ m : ℕ, ∃ n, (m : ℝ≥0∞) < seqTime n ω :=
    ae_all_iff.2 fun m => (hexpl m).mono fun ω h => by simpa using h
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n ω =>
    ∫⁻ p in Ioc (seqTime 0 ω) (seqTime n ω) ×ˢ univ, F (mppPredFactor y ω p)
      ∂(ennvolume.prod ν)) (fun n => ?_) ?_
  · refine (Finset.measurable_sum (Finset.range n) fun k _ =>
      measurable_setLIntegral_Ioc_seqTime (ennvolume.prod ν) k (hF.comp (hy k))).aemeasurable.congr
      ?_
    filter_upwards [hinc] with ω hω
    exact (setLIntegral_mppPredFactor_eq_sum _ F hω n).symm
  · filter_upwards [hinc, hexp] with ω hω hωe
    exact tendsto_setLIntegral_Ioc_seqTime ν (hF.comp (measurable_mppPredFactor hy ω))
      (monotone_of_mem_mppIncreasing hω) hωe

/-- **The entropy of the Girsanov–Poisson law on `𝓕_∞` for an unbounded factor, non-explosive
form.** Under the hypotheses of
`klDiv_map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel_of_ne_top`, if `Pʸ` does not explode,
`H(Pʸ | P) = Eʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]`. -/
theorem klDiv_mppLaw_girsanovKernel_poissonMPPKernel_of_ne_top [IsFiniteMeasure ν] (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀)
    (hyt : ∀ n x, ∀ᵐ q ∂poissonHazard ν (x (Fin.last n)).1, y n (x, q) ≠ ⊤)
    (hS : ∀ n x, ∫⁻ q, hazardSurvival ((poissonHazard ν (x (Fin.last n)).1).withDensity
      fun q => y n (x, q)) q.1 ∂poissonHazard ν (x (Fin.last n)).1 ≠ ⊤)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω) :
    klDiv (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀)
        (mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
          ENNReal.ofReal (klFun (mppPredFactor y ω p).toReal) ∂(ennvolume.prod ν))
        ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ := by
  set Py := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hPy
  have hF : Measurable fun u : ℝ≥0∞ => ENNReal.ofReal (klFun u.toReal) :=
    ENNReal.measurable_ofReal.comp (continuous_klFun.measurable.comp ENNReal.measurable_toReal)
  have hlim := tendsto_klDiv_map_of_iSup_comap_eq
    (Y := fun n => mppHist (seqTime (E := E)) seqMark n)
    (fun n => measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n)
    (fun _ _ hmn => comap_mppHist_le_comap_mppHist hmn) iSup_comap_mppHist_seqTime_seqMark
    Py (mppLaw (poissonMPPKernel ν z₀) μ₀)
  simp only [hPy, klDiv_map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel_of_ne_top z₀ hy hadm
    hyt hS] at hlim
  refine tendsto_nhds_unique hlim ?_
  have hinc := ae_mem_mppIncreasing_mppLaw_girsanovKernel (ν := ν) z₀ hy (μ₀ := μ₀)
  have hexp : ∀ᵐ ω ∂Py, ∀ m : ℕ, ∃ n, (m : ℝ≥0∞) < seqTime n ω :=
    ae_all_iff.2 fun m => (hexpl m).mono fun ω h => by simpa using h
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) ?_ ?_
  · refine (Finset.measurable_sum (Finset.range n) fun k _ =>
      measurable_setLIntegral_Ioc_seqTime (ennvolume.prod ν) k (hF.comp (hy k))).aemeasurable.congr
      ?_
    filter_upwards [hinc] with ω hω
    exact (setLIntegral_mppPredFactor_eq_sum _ (fun u => ENNReal.ofReal (klFun u.toReal)) hω
      n).symm
  · filter_upwards [hinc] with ω hω m n hmn
    exact lintegral_mono_set (prod_mono (Ioc_subset_Ioc_right
      (monotone_of_mem_mppIncreasing hω hmn)) subset_rfl)
  · filter_upwards [hinc, hexp] with ω hω hωe
    exact tendsto_setLIntegral_Ioc_seqTime ν (hF.comp (measurable_mppPredFactor hy ω))
      (monotone_of_mem_mppIncreasing hω) hωe

/-- **The entropy on `𝓕_∞` for a factor bounded below and unbounded above**: lean-pool's
`klDiv_mppLaw_girsanovKernel_poissonMPPKernel` without its upper bound `y ≤ C`. For an admissible
factor `y ≥ ε > 0`, finite almost everywhere, and a non-explosive `Pʸ`,
`H(Pʸ | P) = Eʸ[∫_{(T₀, ∞] × E} (φ log φ - φ + 1) ds ν(dz)]`. -/
theorem klDiv_mppLaw_girsanovKernel_poissonMPPKernel_of_le [IsFiniteMeasure ν] (z₀ : E)
    (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀)
    (hyt : ∀ n x, ∀ᵐ q ∂poissonHazard ν (x (Fin.last n)).1, y n (x, q) ≠ ⊤) {ε : ℝ≥0}
    (hε : ε ≠ 0) (hyε : ∀ n p, (ε : ℝ≥0∞) ≤ y n p) {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀]
    (hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂(mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n))
      μ₀), ∃ n, (t : ℝ≥0∞) < seqTime n ω) :
    klDiv (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀)
        (mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ∫⁻ ω, (∫⁻ p in Ioi (seqTime 0 ω) ×ˢ univ,
          ENNReal.ofReal (klFun (mppPredFactor y ω p).toReal) ∂(ennvolume.prod ν))
        ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ := by
  refine klDiv_mppLaw_girsanovKernel_poissonMPPKernel_of_ne_top z₀ hy hadm hyt (fun n x => ?_) hexpl
  have h := lintegral_hazardSurvival_le_inv (hadm n x) ((hy n).comp measurable_prodMk_left) hε
    fun q => hyε n (x, q)
  rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel] at h
  exact (h.trans_lt (ENNReal.inv_lt_top.2 (ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)))).ne

/-- **The entropy identity for an unbounded factor on the horizon `[0, T]`**. Let `P` be the Poisson
process with finite mark intensity `ν` and `Pʸ` its Girsanov law for a factor `y` with values in
`[0, ∞]`, admissible on every stratum, finite almost everywhere, with no bound, and equal to `1`
after the horizon `T < ∞` (no change after `T`). Then
`H(Pʸ | P) = Eʸ[∫_{(T₀, T] × E} (φ log φ - φ + 1) ds ν(dz)]` in `[0, ∞]`, both sides possibly
infinite. No non-explosion hypothesis: if the entropy is finite, `Pʸ ≪ P` does not explode; if it is
infinite, so is the right side. -/
theorem klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral_Ioc [IsFiniteMeasure ν]
    (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))]
    (hadm : ∀ n x, GirsanovAdmissible (poissonMPPKernel ν z₀ n x) (fun q => y n (x, q)) z₀)
    (hyt : ∀ n x, ∀ᵐ q ∂poissonHazard ν (x (Fin.last n)).1, y n (x, q) ≠ ⊤) {T : ℝ≥0∞}
    (hT : T ≠ ⊤) (hy1 : ∀ n x q, T < q.1 → y n (x, q) = 1) {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] :
    klDiv (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀)
        (mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ∫⁻ ω, (∫⁻ p in Ioc (seqTime 0 ω) T ×ˢ univ,
          ENNReal.ofReal (klFun (mppPredFactor y ω p).toReal) ∂(ennvolume.prod ν))
        ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ := by
  set Py := mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ with hPy
  set P := mppLaw (poissonMPPKernel ν z₀) μ₀ with hP
  have hzero := ofReal_klFun_mppPredFactor_eq_zero hy1
  have hS := lintegral_hazardSurvival_poissonHazard_ne_top_of_eq_one z₀ hy hadm hT hy1
  rcases eq_or_ne (klDiv Py P) ⊤ with htop | hne
  · -- infinite entropy: the right side dominates the entropies on `σ(Yₙ)`
    rw [htop, eq_comm, ← top_le_iff, ← htop]
    have hlim := tendsto_klDiv_map_of_iSup_comap_eq
      (Y := fun n => mppHist (seqTime (E := E)) seqMark n)
      (fun n => measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n)
      (fun _ _ hmn => comap_mppHist_le_comap_mppHist hmn) iSup_comap_mppHist_seqTime_seqMark Py P
    refine le_of_tendsto' hlim fun n => ?_
    rw [klDiv_map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel_of_ne_top z₀ hy hadm hyt hS]
    refine lintegral_mono fun ω => ?_
    rw [← setLIntegral_Ioi_prod_eq_setLIntegral_Ioc_prod (hzero ω)]
    exact lintegral_mono_set (prod_mono Ioc_subset_Ioi_self subset_rfl)
  · -- finite entropy: `Pʸ ≪ P`, so `Pʸ` does not explode
    have hac : Py ≪ P := (klDiv_ne_top_iff.1 hne).1
    have hexpl : ∀ t : ℝ≥0, ∀ᵐ ω ∂Py, ∃ n, (t : ℝ≥0∞) < seqTime n ω := fun t =>
      hac.ae_le (ae_exists_lt_seqTime_mppLaw_poissonMPPKernel z₀ ENNReal.coe_ne_top)
    rw [klDiv_mppLaw_girsanovKernel_poissonMPPKernel_of_ne_top z₀ hy hadm hyt hS hexpl]
    exact lintegral_congr fun ω => setLIntegral_Ioi_prod_eq_setLIntegral_Ioc_prod (hzero ω)

/-- **Item 1 for a locally finite factor**: the entropy identity on `[0, T]` for a factor that is
integrable on bounded time intervals on every stratum (`IsMPPLocallyFinite`) and whose Girsanov
kernels are Markov, equal to `1` after `T < ∞`. -/
theorem IsMPPLocallyFinite.klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral_Ioc
    [IsFiniteMeasure ν] (hloc : IsMPPLocallyFinite ν y) (z₀ : E) (hy : ∀ n, Measurable (y n))
    [∀ n, IsMarkovKernel (girsanovKernel (poissonMPPKernel ν z₀ n) (y n))] {T : ℝ≥0∞}
    (hT : T ≠ ⊤) (hy1 : ∀ n x q, T < q.1 → y n (x, q) = 1) {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] :
    klDiv (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀)
        (mppLaw (poissonMPPKernel ν z₀) μ₀) =
      ∫⁻ ω, (∫⁻ p in Ioc (seqTime 0 ω) T ×ˢ univ,
          ENNReal.ofReal (klFun (mppPredFactor y ω p).toReal) ∂(ennvolume.prod ν))
        ∂mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ :=
  MarkedPointProcess.klDiv_mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral_Ioc z₀ hy
    (hloc.girsanovAdmissible hy z₀) (hloc.ae_ne_top hy) hT hy1

end MPP

end ProbabilityTheory.MarkedPointProcess


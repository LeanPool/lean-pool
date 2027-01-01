/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Inputs
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law
import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.Halves
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Mixture.U7m
import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.AiryRows
import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.AirySheetInputs
import LeanPool.KPZDirectedLandscape.Identification.Transport.FieldEquiv

/-! # U7m in the form consumed by the Dauvergne–Zhang assembly

`airyBrownianMixtureDensity_of_isDirectedLandscapeLaw`: for a directed landscape law `P` and
`a < b`, the law of the increments `A(t) - A(a)`, `t ∈ [a, b]`, of `A(x) = L(0, 0; x, 1)` is at
most `C` times a mixture over drifts `σ ~ ρ` (`ρ` a probability with exponential tails) of the laws
of the increments of the host's Brownian motion `brownianLaw 2 σ`. This is the mixture replacement
(ruling R-U7) of `KPZIdentification.DZ.AiryBrownianDensityStatement`.

Steps: `A` is the top line of a parabolic Airy line ensemble (`map_landscapeRow` at unit time);
`u7mWindowStatement` on `[a, a + (b - a)]`; `brownianLaw 2 σ` has stationary increments and its
positive half is the rate-2 Wiener law plus the drift. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Mixture

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.BrownianBridgeGibbs KPZDirectedLandscape
  KPZDirectedLandscape.Brownian KPZIdentification.Dau24.Interface KPZIdentification.DZ
  KPZIdentification.LandscapeFacts KPZIdentification.Transport KPZIdentification.DZ.Brownian

/-- The increments of a path after time `a`: `u ↦ f(a + u) - f(a)`. -/
private def shiftIncr (a : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun u => f (a + u) - f a, by fun_prop⟩

private theorem measurable_shiftIncr (a : ℝ) : Measurable (shiftIncr a) :=
  ContinuousMap.measurable_iff_eval.mpr fun u =>
    (ContinuousMap.measurable_eval (a + u)).sub (ContinuousMap.measurable_eval a)

/-- The host's two-sided Brownian motion has stationary increments. -/
private theorem map_shiftIncr_brownianLaw (d : ℝ≥0) (m a : ℝ) :
    (brownianLaw d m : Measure C(ℝ, ℝ)).map (shiftIncr a) = brownianLaw d m := by
  have hm := measurable_shiftIncr a
  obtain ⟨-, h1, h2⟩ := is_two_sided_brownian_brownianLaw d m
  have hincr (s t : ℝ) (f : C(ℝ, ℝ)) :
      shiftIncr a f t - shiftIncr a f s = f (a + t) - f (a + s) := by
    change (f (a + t) - f a) - (f (a + s) - f a) = _
    ring
  have hmi (s t : ℝ) : Measurable fun f : C(ℝ, ℝ) => f t - f s :=
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  have key : isTwoSidedBrownian d m ((brownianLaw d m).map (shiftIncr a)) := by
    refine ⟨?_, fun s t hst => ?_, fun k s t hst hdis => ?_⟩
    · rw [ProbabilityMeasure.toMeasure_map]
      refine (ae_map_iff hm.aemeasurable
        (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).2
        (Filter.Eventually.of_forall fun f => ?_)
      change f (a + 0) - f a = 0
      rw [add_zero, sub_self]
    · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (hmi s t) hm]
      have := h1 (a + s) (a + t) (by linarith)
      rw [show a + t - (a + s) = t - s by ring] at this
      rw [← this]
      exact congrArg (fun g : C(ℝ, ℝ) → ℝ => (brownianLaw d m : Measure C(ℝ, ℝ)).map g)
        (funext fun f => hincr s t f)
    · have hdis' : Pairwise fun i j => Disjoint (Ioo (a + s i) (a + t i))
          (Ioo (a + s j) (a + t j)) := by
        intro i j hij
        rw [Set.disjoint_left]
        intro x hx hx'
        have m1 : x - a ∈ Ioo (s i) (t i) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have m2 : x - a ∈ Ioo (s j) (t j) := ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
        exact Set.disjoint_left.1 (hdis hij) m1 m2
      have h3 := h2 k (fun i => a + s i) (fun i => a + t i) (fun i => by linarith [hst i]) hdis'
      rw [ProbabilityMeasure.toMeasure_map,
        iIndepFun_iff_map_fun_eq_pi_map fun i => (hmi (s i) (t i)).aemeasurable,
        Measure.map_map (measurable_pi_iff.2 fun i => hmi (s i) (t i)) hm]
      have h4 := (iIndepFun_iff_map_fun_eq_pi_map fun i =>
        (hmi (a + s i) (a + t i)).aemeasurable).1 h3
      have e1 : (fun (f : C(ℝ, ℝ)) (i : Fin k) => f (t i) - f (s i)) ∘ shiftIncr a =
          fun f i => f (a + t i) - f (a + s i) := by
        funext f i; exact hincr _ _ f
      rw [e1, h4]
      congr 1
      funext i
      rw [Measure.map_map (hmi (s i) (t i)) hm]
      exact congrArg (fun g : C(ℝ, ℝ) → ℝ => (brownianLaw d m : Measure C(ℝ, ℝ)).map g)
        (funext fun f => (hincr (s i) (t i) f).symm)
  rw [← ProbabilityMeasure.toMeasure_map, eq_brownianLaw_of_is_two_sided_brownian key]

/-- Reparametrisation of a path on `[0, b - a]` by `[a, b]`. -/
private def windowShift {a b : ℝ} (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) = b - a)
    (X : C(Icc (0 : ℝ) (ℓ : ℝ), ℝ)) : C(Icc a b, ℝ) :=
  X.comp ⟨fun t => ⟨t.val - a, sub_nonneg.2 t.property.1,
      by rw [hℓ]; exact sub_le_sub_right t.property.2 a⟩,
    by fun_prop⟩

private theorem measurable_windowShift {a b : ℝ} (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) = b - a) :
    Measurable (windowShift ℓ hℓ) := (ContinuousMap.continuous_precomp _).measurable

/-- Increments of the host's `brownianLaw 2 σ` on `[a, b]`: rate-2 Wiener plus drift. -/
private theorem map_incrementWindow_brownianLaw {a b : ℝ} (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) = b - a)
    (σ : ℝ) : (brownianLaw 2 σ : Measure C(ℝ, ℝ)).map (incrementWindow a b) =
      (driftedWienerWindowLaw ℓ σ).map (windowShift ℓ hℓ) := by
  have h2 : (0 : ℝ≥0) < 2 := by norm_num
  have hsm : Measurable fun w : C(ℝ≥0, ℝ) => Real.sqrt ((2 : ℝ≥0) : ℝ) • w :=
    (continuous_const_smul _).measurable
  have hw := measurable_windowShift (a := a) (b := b) ℓ hℓ
  have hd := measurable_driftedWienerPath ℓ σ
  rw [driftedWienerWindowLaw, scaledPathLaw, ProbabilityMeasure.toMeasure_map,
    ← map_posHalf_brownianLaw h2 σ, Measure.map_map hsm (measurable_posHalf 2 σ),
    Measure.map_map hd (hsm.comp (measurable_posHalf 2 σ)),
    Measure.map_map hw (hd.comp (hsm.comp (measurable_posHalf 2 σ)))]
  conv_rhs => rw [← map_shiftIncr_brownianLaw 2 σ a]
  rw [Measure.map_map (hw.comp (hd.comp (hsm.comp (measurable_posHalf 2 σ))))
    (measurable_shiftIncr a)]
  refine congrArg (fun g : C(ℝ, ℝ) → C(Icc a b, ℝ) => (brownianLaw 2 σ : Measure C(ℝ, ℝ)).map g)
    (funext fun f => ?_)
  ext t
  have h0 : (0 : ℝ) ≤ t.val - a := sub_nonneg.2 t.property.1
  have h := eq_posHalf h2 σ (shiftIncr a f) ⟨t.val - a, h0⟩
  change f t.val - f a = (0 + Real.sqrt ((2 : ℝ≥0) : ℝ) *
    posHalf 2 σ (shiftIncr a f) ⟨t.val - a, h0⟩) + σ * (t.val - a)
  have h' : f (a + (t.val - a)) - f a = σ * (t.val - a) + Real.sqrt ((2 : ℝ≥0) : ℝ) *
    posHalf 2 σ (shiftIncr a f) ⟨t.val - a, h0⟩ := h
  rw [add_sub_cancel] at h'
  rw [h']; ring

/-- **U7m for the DOV landscape** (mixture replacement of DZ Lemma 2.8). `C`, `c` and `ρ` depend on
the window `[a, b]`; nothing is claimed uniformly in its position. -/
theorem airyBrownianMixtureDensity_of_isDirectedLandscapeLaw
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)} (hP : IsDirectedLandscapeLaw P) :
    ∀ a b : ℝ, a < b → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
        (∀ u : ℝ, 0 ≤ u → ρ {σ | u < |σ|} ≤ ENNReal.ofReal (C * Real.exp (-(c * u)))) ∧
        ∀ S : Set C(Icc a b, ℝ), MeasurableSet S →
          (dovFieldLaw P : Measure Field).map
              (fun K => incrementWindow a b (fieldRow 0 1 zero_lt_one 0 K)) S ≤
            ENNReal.ofReal C *
              ∫⁻ σ, (brownianLaw 2 σ : Measure C(ℝ, ℝ)).map (incrementWindow a b) S ∂ρ := by
  intro a b hab
  obtain ⟨sheet, hsheet, -⟩ := id hP
  obtain ⟨Lens, hLens, -⟩ := exists_lineEnsemble_of_isAirySheet hsheet
  let ℓ : ℝ≥0 := ⟨b - a, (sub_pos.2 hab).le⟩
  have hℓ : (ℓ : ℝ) = b - a := rfl
  obtain ⟨C, c, hC, hc, ρ, hρ, htail, hdom⟩ :=
    u7mWindowStatement Lens hLens ℓ (sub_pos.2 hab : (0 : ℝ) < b - a) a
  refine ⟨C, c, hC, hc, ρ, hρ, htail, fun U hU => ?_⟩
  have hw := measurable_windowShift (a := a) (b := b) ℓ hℓ
  have hrow := measurable_landscapeRow 0 0 1 zero_lt_one
  have hinc := measurable_incrementWindow a b
  have hres : ∀ A : C(ℝ, ℝ), airyRowRescale (1 - 0) 0 A = A := by
    intro A
    ext y
    simp [airyRowRescale]
  have hlaw : (P : Measure C(DirectedLandscapeDomain, ℝ)).map (landscapeRow 0 0 1 zero_lt_one) =
      (Lens : Measure LineEnsemble).map (fun F => F 0) := by
    rw [map_landscapeRow hP hLens]
    exact congrArg (fun g : LineEnsemble → C(ℝ, ℝ) => (Lens : Measure LineEnsemble).map g)
      (funext fun F => hres (F 0))
  have hleft : (dovFieldLaw P : Measure Field).map
      (fun K => incrementWindow a b (fieldRow 0 1 zero_lt_one 0 K)) =
      ((Lens : Measure LineEnsemble).map (airyIncrementWindow ℓ a)).map (windowShift ℓ hℓ) := by
    have hfr : Measurable fun K : Field => incrementWindow a b (fieldRow 0 1 zero_lt_one 0 K) :=
      hinc.comp (ContinuousMap.continuous_precomp _).measurable
    rw [toMeasure_dovFieldLaw, Measure.map_map hfr dovToField.continuous.measurable,
      Measure.map_map hw (measurable_airyIncrementWindow ℓ a)]
    have e1 : (fun K : Field => incrementWindow a b (fieldRow 0 1 zero_lt_one 0 K)) ∘ dovToField =
        incrementWindow a b ∘ landscapeRow 0 0 1 zero_lt_one := rfl
    have e2 : windowShift ℓ hℓ ∘ airyIncrementWindow ℓ a =
        incrementWindow a b ∘ fun F : LineEnsemble => F 0 := by
      funext F
      ext t
      change F 0 (a + (t.val - a)) - F 0 a = F 0 t.val - F 0 a
      rw [add_sub_cancel]
    rw [e1, e2, ← Measure.map_map hinc hrow, hlaw,
      Measure.map_map hinc (measurable_pi_apply 0)]
  rw [hleft, Measure.map_apply hw hU]
  refine (hdom _ (hw hU)).trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun σ => ?_
  rw [map_incrementWindow_brownianLaw ℓ hℓ σ, Measure.map_apply hw hU]

end KPZIdentification.Dau24.Mixture

end

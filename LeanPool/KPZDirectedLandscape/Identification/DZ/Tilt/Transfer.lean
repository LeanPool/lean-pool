/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Transferring a joint-law identity to absolutely continuous inputs

DZ (arXiv:2412.13032, §3.4): "since Proposition 3.8 makes a claim about the joint laws of
`(R, R ◇ M_{0,1})` and `(R, R ◇ L_{0,1})`, for any random function `Q` whose law is absolutely
continuous with respect to the law of `R`, (22) holds with `Q` in place of `R`."

Abstractly: if `(R, Φ(R, K))` has the same law for `R ~ μR` independent of `K ~ μ` and of
`K ~ ν`, then the conditional laws of `Φ(r, K)` agree for `μR`-almost every `r`, hence the
identity holds for every `Q ≪ μR` in place of `μR` (`map_prod_eq_of_absolutelyContinuous`).
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ.Tilt

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- **DZ §3.4, first step.** A joint-law identity `(R, Φ(R, K))` for `R ~ μR` transfers to any
`Q ≪ μR`. -/
theorem map_prod_eq_of_absolutelyContinuous {μR Q : Measure X} [SigmaFinite μR]
    {μ ν : Measure Y} [SFinite μ] [SFinite ν] {Φ : X × Y → Z} (hΦ : Measurable Φ)
    (h : (μR.prod μ).map (fun p => (p.1, Φ p)) = (μR.prod ν).map (fun p => (p.1, Φ p)))
    (hQ : Q ≪ μR) :
    (Q.prod μ).map (fun p => (p.1, Φ p)) = (Q.prod ν).map (fun p => (p.1, Φ p)) := by
  have hF : Measurable fun p : X × Y => (p.1, Φ p) := measurable_fst.prodMk hΦ
  ext S hS
  rw [Measure.map_apply hF hS, Measure.map_apply hF hS]
  have hT : MeasurableSet ((fun p : X × Y => (p.1, Φ p)) ⁻¹' S) := hF hS
  rw [Measure.prod_apply hT, Measure.prod_apply hT]
  refine lintegral_congr_ae (hQ.ae_eq ?_)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_measure_prodMk_left hT)
    (measurable_measure_prodMk_left hT) fun A hA _ => ?_
  have key : ∀ (ρ : Measure Y) [SFinite ρ],
      ∫⁻ r in A, ρ (Prod.mk r ⁻¹' ((fun p : X × Y => (p.1, Φ p)) ⁻¹' S)) ∂μR =
        (μR.prod ρ).map (fun p => (p.1, Φ p)) (S ∩ (A ×ˢ univ)) := by
    intro ρ _
    rw [← Measure.prod_apply hT, ← Measure.restrict_univ (μ := ρ), Measure.prod_restrict,
      Measure.restrict_univ, Measure.restrict_apply hT,
      Measure.map_apply hF (hS.inter (hA.prod MeasurableSet.univ))]
    rfl
  rw [key μ, key ν, h]

/-- The transfer for any measurable function of `(R, Φ(R, K))`. -/
theorem map_prod_comp_eq_of_absolutelyContinuous {W : Type*} [MeasurableSpace W]
    {μR Q : Measure X} [SigmaFinite μR] {μ ν : Measure Y} [SFinite μ] [SFinite ν]
    {Φ : X × Y → Z} (hΦ : Measurable Φ)
    (h : (μR.prod μ).map (fun p => (p.1, Φ p)) = (μR.prod ν).map (fun p => (p.1, Φ p)))
    (hQ : Q ≪ μR) {Ψ : X × Z → W} (hΨ : Measurable Ψ) :
    (Q.prod μ).map (fun p => Ψ (p.1, Φ p)) = (Q.prod ν).map (fun p => Ψ (p.1, Φ p)) := by
  have hF : Measurable fun p : X × Y => (p.1, Φ p) := measurable_fst.prodMk hΦ
  have e : (fun p : X × Y => Ψ (p.1, Φ p)) = Ψ ∘ fun p => (p.1, Φ p) := rfl
  rw [e, ← Measure.map_map hΨ hF, ← Measure.map_map hΨ hF,
    map_prod_eq_of_absolutelyContinuous hΦ h hQ]

end KPZIdentification.DZ.Tilt

end

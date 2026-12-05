/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoMeasurableRepresentative

/-! # Literal additivity -/

@[expose] public section

open Filter MeasureTheory Metric Set

namespace C187.PassB

/-- A locally integrable planar weight that is additive almost everywhere
already has locally integrable coordinate terms. Restrict the Fubini
argument to a compact set on one axis and a fixed interval on the other. -/
theorem additiveWitnesses_locallyIntegrable {w : KatoPlane → ℝ} {F H : ℝ → ℝ}
    (hw : LocallyIntegrable w volume)
    (h : ∀ᵐ z ∂volume, w z = F z.1 + H z.2) :
    LocallyIntegrable F volume ∧ LocallyIntegrable H volume := by
  let μr : Measure ℝ := volume
  let S := closedBall (0 : ℝ) 1
  let ν := μr.restrict S
  have hν : ν ≠ 0 := by
    intro hzero
    have hmass : ν univ = 2 := by
      unfold ν μr S
      rw [Measure.restrict_apply_univ, Real.volume_closedBall]
      norm_num
    simp [hzero] at hmass
  have : (ae ν).NeBot := ae_neBot.2 hν
  have hprod : ∀ᵐ z ∂μr.prod μr, w z = F z.1 + H z.2 := by
    change ∀ᵐ z ∂(volume : Measure ℝ).prod volume, w z = F z.1 + H z.2
    rwa [← Measure.volume_eq_prod]
  have hH : ∀ᵐ x ∂ν, ∀ᵐ y ∂μr, w (x,y) = F x + H y :=
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hprod)
  have hswap : ∀ᵐ z ∂μr.prod μr, w (z.2,z.1) = F z.2 + H z.1 := by
    exact (Measure.measurePreserving_swap (μ := μr) (ν := μr)).quasiMeasurePreserving.ae hprod
  have hF : ∀ᵐ y ∂ν, ∀ᵐ x ∂μr, w (x,y) = F x + H y :=
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hswap)
  constructor
  · refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    have : IsFiniteMeasure (μr.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
    have hi : Integrable w ((μr.restrict K).prod ν) := by
      change Integrable w ((μr.restrict K).prod (μr.restrict S))
      rw [Measure.prod_restrict]
      exact hw.integrableOn_isCompact (hK.prod (isCompact_closedBall _ _))
    obtain ⟨y, hy, hye⟩ := (hi.prod_left_ae.and hF).exists
    have hsub := hy.sub (integrable_const (H y))
    refine hsub.congr ?_
    filter_upwards [ae_restrict_of_ae (s := K) hye] with x hx
    change w (x,y) - H y = F x
    linarith
  · refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    have : IsFiniteMeasure (μr.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
    have hi : Integrable w (ν.prod (μr.restrict K)) := by
      change Integrable w ((μr.restrict S).prod (μr.restrict K))
      rw [Measure.prod_restrict]
      exact hw.integrableOn_isCompact ((isCompact_closedBall _ _).prod hK)
    obtain ⟨x, hx, hxe⟩ := (hi.prod_right_ae.and hH).exists
    have hsub := hx.sub (integrable_const (F x))
    refine hsub.congr ?_
    filter_upwards [ae_restrict_of_ae (s := K) hxe] with y hy
    change w (x,y) - F x = H y
    linarith

end C187.PassB

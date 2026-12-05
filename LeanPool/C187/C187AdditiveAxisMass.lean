/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoAdditive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! # Additive axis mass -/

public section

open Filter MeasureTheory Metric Set
open scoped Distributions Topology

namespace C187.PassB

private lemma real_volume_unit_restriction (a : ℝ) :
    ((volume : Measure ℝ).restrict (closedBall a 1)).real univ = 2 := by
  rw [measureReal_restrict_apply_univ, Measure.real, Real.volume_closedBall]
  norm_num

private lemma uniformUnitMass_fst_of_ae_additive
    {w : KatoPlane → ℝ} {f h : ℝ → ℝ}
    (hint : ∀ a : KatoPlane, IntegrableOn w (closedBall a 1))
    (hf : LocallyIntegrable f volume) (hh : LocallyIntegrable h volume)
    (hae : ∀ᵐ z ∂volume, w z = f z.1 + h z.2) {B : ℝ}
    (hmass : ∀ a : KatoPlane, (∫ z in closedBall a 1, |w z|) ≤ B) :
    ∃ A : ℝ, ∀ a : ℝ, (∫ x in closedBall a 1, |f x|) ≤ A := by
  refine ⟨B / 2 + ∫ y in closedBall (0 : ℝ) 1, |h y|, fun a => ?_⟩
  let μ := (volume : Measure ℝ).restrict (closedBall a 1)
  let ν := (volume : Measure ℝ).restrict (closedBall (0 : ℝ) 1)
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hprod : μ.prod ν = (volume : Measure KatoPlane).restrict (closedBall (a, 0) 1) := by
    rw [← closedBall_prod_same, Measure.volume_eq_prod]
    exact Measure.prod_restrict _ _
  have hW : Integrable (fun z => |w z|) (μ.prod ν) :=
    hprod ▸ (hint (a, 0)).abs
  have hF : Integrable (fun z : KatoPlane => |f z.1|) (μ.prod ν) :=
    (hf.integrableOn_isCompact (isCompact_closedBall a 1)).abs.comp_fst ν
  have hH : Integrable (fun z : KatoPlane => |h z.2|) (μ.prod ν) :=
    (hh.integrableOn_isCompact (isCompact_closedBall 0 1)).abs.comp_snd μ
  have hlocal : ∀ᵐ z ∂μ.prod ν, w z = f z.1 + h z.2 :=
    hprod ▸ ae_restrict_of_ae hae
  have hle : (∫ z : KatoPlane, |f z.1| ∂μ.prod ν) ≤
      (∫ z : KatoPlane, (|w z| + |h z.2|) ∂μ.prod ν) := by
    apply integral_mono_ae hF (hW.add hH)
    filter_upwards [hlocal] with z hz
    change |f z.1| ≤ |w z| + |h z.2|
    have hidentity : f z.1 = w z + -(h z.2) := by linarith
    simpa only [← hidentity, abs_neg] using abs_add_le (w z) (-h z.2)
  have hfst := integral_fun_fst (μ := μ) (ν := ν) (fun x => |f x|)
  have hsnd := integral_fun_snd (μ := μ) (ν := ν) (fun y => |h y|)
  have hμ : μ.real univ = 2 := real_volume_unit_restriction a
  have hν : ν.real univ = 2 := real_volume_unit_restriction 0
  rw [integral_add hW hH, hfst, hsnd, hμ, hν, smul_eq_mul, smul_eq_mul] at hle
  have hWle : (∫ z, |w z| ∂μ.prod ν) ≤ B := hprod ▸ hmass (a, 0)
  change (∫ x, |f x| ∂μ) ≤ B / 2 + (∫ y, |h y| ∂ν)
  linarith

/-- Every locally integrable additive representation of a locally integrable
interaction with uniform local mass has uniform one-dimensional local mass
on both axes. The estimate integrates one axis over the fixed interval
[-1, 1] and takes the unit-mass bound on the resulting square. -/
theorem uniformAxisMass_of_ae_additive
    {w : KatoPlane → ℝ} {f h : ℝ → ℝ} (hw : LocallyIntegrable w volume)
    (hf : LocallyIntegrable f volume) (hh : LocallyIntegrable h volume)
    (hae : ∀ᵐ z ∂volume, w z = f z.1 + h z.2)
    (hmass : ∃ B : ℝ, ∀ a : KatoPlane, (∫ z in closedBall a 1, |w z|) ≤ B) :
    (∃ A : ℝ, ∀ a : ℝ, (∫ x in closedBall a 1, |f x|) ≤ A) ∧
      (∃ A : ℝ, ∀ a : ℝ, (∫ y in closedBall a 1, |h y|) ≤ A) := by
  obtain ⟨B, hB⟩ := hmass
  have hwi (a : KatoPlane) : IntegrableOn w (closedBall a 1) :=
    hw.integrableOn_isCompact (isCompact_closedBall a 1)
  refine ⟨uniformUnitMass_fst_of_ae_additive hwi hf hh hae hB, ?_⟩
  let wswap : KatoPlane → ℝ := w ∘ Prod.swap
  have hswapi (a : KatoPlane) : IntegrableOn wswap (closedBall a 1) := by
    have h := hwi a.swap
    rw [← closedBall_prod_same, Measure.volume_eq_prod] at h ⊢
    exact h.swap
  have hswap_ae : ∀ᵐ z ∂volume, wswap z = h z.1 + f z.2 := by
    rw [Measure.volume_eq_prod] at hae ⊢
    have hpres := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume :
        Measure ℝ))
    filter_upwards [hpres.quasiMeasurePreserving.ae_eq_comp hae] with z hz
    simpa only [wswap, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, add_comm] using hz
  have hswap_mass (a : KatoPlane) : (∫ z in closedBall a 1, |wswap z|) ≤ B := by
    have h := hB a.swap
    rw [← closedBall_prod_same, Measure.volume_eq_prod] at h ⊢
    exact (setIntegral_prod_swap _ _ (fun z => |w z|)).le.trans h
  exact uniformUnitMass_fst_of_ae_additive hswapi hh hf hswap_ae hswap_mass

/-- The additive branch provides the local one-dimensional control for the
axis interactions directly from the printed planar Kato hypothesis. -/
theorem exists_axisMass_representatives_of_planarKato_distributionDerivative_eq_zero
    (k : ℕ) (hk : 0 < k) {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hD : passBDistributionDerivative k (Distribution.ofFun ⊤ w volume ⊤) = 0) :
    ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
      (∀ᵐ z ∂volume, w z = f z.1 + h z.2) ∧
      (∃ A : ℝ, ∀ a : ℝ, (∫ x in closedBall a 1, |f x|) ≤ A) ∧
      (∃ A : ℝ, ∀ a : ℝ, (∫ y in closedBall a 1, |h y|) ≤ A) := by
  obtain ⟨f, h, hf, hh, hae⟩ :=
    (planarKato_distributionDerivative_eq_zero_iff_ae_additive k hk hw hKato).1 hD
  obtain ⟨hi, hmass⟩ := locallyIntegrable_and_uniformUnitMass_of_planarKato hw hKato
  exact ⟨f, h, hf, hh, hae, uniformAxisMass_of_ae_additive hi hf hh hae hmass⟩

end C187.PassB

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Measurability of the charge and integration of comparisons at fixed lag. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem sc_shift_measurable_local_weight (k N : ℤ) (p : Vertex 1) :
    Measurable (fun ω : Config 1 => corLocalWeight k N ω p) := by
  unfold corLocalWeight
  exact measurable_const.add (Measurable.tsum fun e => measurable_pi_apply (e : Edge 1))

private theorem sc_shift_measurable_charge_contact (k N : ℤ) (S T : Finset ℤ)
    (G H f : ℤ → ℝ) (p : Vertex 1) : MeasurableSet {v : ℝ × Config 1 |
      corContact k N S T G H f ↑(corLocalWeight k N v.2 p) v.1 v.2 p} := by
  let q (v : ℝ × Config 1) : ℝ × (ℝ × Config 1) := (corLocalWeight k N v.2 p, v)
  have hwp : Measurable (fun v : ℝ × Config 1 => corLocalWeight k N v.2 p) :=
    (sc_shift_measurable_local_weight k N p).comp measurable_snd
  have hq : Measurable q := hwp.coe_nnreal_real.prodMk measurable_id
  have hh := (measurableSet_corContact k N S T G H f p).preimage hq
  convert hh using 1
  ext v
  rfl

private theorem sc_shift_measurable_charge_term (k N : ℤ) (S T : Finset ℤ)
    (G H f : ℤ → ℝ) (p : Vertex 1) :
    letI := Classical.propDecidable
    Measurable (fun v : ℝ × Config 1 =>
      if corContact k N S T G H f ↑(corLocalWeight k N v.2 p) v.1 v.2 p then
        (corLocalWeight k N v.2 p : ℝ≥0∞) else 0) := by
  classical
  have hwp : Measurable (fun v : ℝ × Config 1 => corLocalWeight k N v.2 p) :=
    (sc_shift_measurable_local_weight k N p).comp measurable_snd
  exact Measurable.ite (sc_shift_measurable_charge_contact k N S T G H f p)
    hwp.coe_nnreal_ennreal measurable_const

theorem sc_shift_measurable_charge (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ) :
    Measurable (fun v : ℝ × Config 1 => corShiftCharge k N S T G H f v.1 v.2) := by
  classical
  unfold corShiftCharge
  exact Measurable.tsum (sc_shift_measurable_charge_term k N S T G H f)

theorem sc_shift_charge_integral_le (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (charge : ℝ → Config 1 → ℝ≥0∞) (hm : Measurable (Function.uncurry charge))
    (C : ℝ) (hC : 0 ≤ C) (hbudget : (∫⁻ l, ∫⁻ ω, charge l ω ∂P) ≤ ENNReal.ofReal C) :
    (∀ᵐ l ∂(volume : Measure ℝ), (∫⁻ ω, charge l ω ∂P) ≠ ⊤) ∧
    Integrable (fun l => ∫ ω, (charge l ω).toReal ∂P) ∧
    (∫ l, ∫ ω, (charge l ω).toReal ∂P) ≤ C := by
  let J (l : ℝ) := ∫⁻ ω, charge l ω ∂P
  have hJ : Measurable J := hm.lintegral_prod_right'
  have hJfin : (∫⁻ l, J l) ≠ ⊤ := (hbudget.trans_lt ENNReal.ofReal_lt_top).ne
  have hret : ∀ᵐ l ∂(volume : Measure ℝ), J l < ⊤ := ae_lt_top hJ hJfin
  have heq : (fun l => ∫ ω, (charge l ω).toReal ∂P) =ᵐ[volume] fun l => (J l).toReal := by
    filter_upwards [hret] with l hl
    have hc : Measurable (charge l) := hm.comp measurable_prodMk_left
    exact integral_toReal hc.aemeasurable (ae_lt_top hc hl.ne)
  refine ⟨hret.mono (fun _ hl => hl.ne), (integrable_toReal_of_lintegral_ne_top
    hJ.aemeasurable hJfin).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_toReal hJ.aemeasurable hret]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget).trans_eq (ENNReal.toReal_ofReal hC)

theorem sc_shift_integrable_mean (P : Measure (Config 1)) [SFinite P] (ν : Measure ℝ)
  [IsFiniteMeasure ν]
    (f : ℝ → Config 1 → ℝ) (hf : Measurable (Function.uncurry f))
    (B : Config 1 → ℝ) (hB : Integrable B P)
    (hbound : ∀ᵐ l ∂ν, ∀ᵐ ω ∂P, ‖f l ω‖ ≤ B ω) :
    Integrable (fun l => ∫ ω, f l ω ∂P) ν := by
  refine (integrable_const (∫ ω, B ω ∂P)).mono'
    hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  exact hbound.mono fun _ hl => norm_integral_le_of_norm_le hB hl

theorem sc_shift_tendsto_mean_integral (P : Measure (Config 1)) [SFinite P] (ν : Measure ℝ)
    [IsFiniteMeasure ν] (f : ℕ → ℝ → Config 1 → ℝ) (g : ℝ → Config 1 → ℝ)
    (hf : ∀ n, Measurable (Function.uncurry (f n))) (B : Config 1 → ℝ) (hB : Integrable B P)
    (hbound : ∀ᵐ l ∂ν, ∀ n, ∀ᵐ ω ∂P, ‖f n l ω‖ ≤ B ω)
    (hlim : ∀ᵐ l ∂ν, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, f n l ω = g l ω) :
    Tendsto (fun n => ∫ l, ∫ ω, f n l ω ∂P ∂ν) atTop (𝓝 (∫ l, ∫ ω, g l ω ∂P ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ∫ ω, B ω ∂P)
    (fun n => (hf n).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (integrable_const _) (fun n => hbound.mono fun _ hl => norm_integral_le_of_norm_le hB (hl n)) ?_
  filter_upwards [hbound, hlim] with l hl he
  exact tendsto_integral_of_dominated_convergence B
    (fun n => ((hf n).comp measurable_prodMk_left).aestronglyMeasurable)
    hB hl (he.mono fun _ h => tendsto_const_nhds.congr' (h.mono fun _ hn => hn.symm))

theorem sc_shift_integral_le_of_coupling (P : Measure (Config 1))
    (Q : Measure (Config 1 × Config 1)) (hfst : Measure.map Prod.fst Q = P)
    (hsnd : Measure.map Prod.snd Q = P) (U V D : Config 1 → ℝ)
    (hU : Integrable U P) (hV : Integrable V P) (hD : Integrable D P)
    (h : ∀ᵐ u ∂Q, U u.2 ≤ V u.1 + D u.1) :
    (∫ ω, U ω ∂P) ≤ (∫ ω, V ω ∂P) + ∫ ω, D ω ∂P := by
  have hu : Integrable (U ∘ Prod.snd) Q :=
    Integrable.comp_measurable (hsnd.symm ▸ hU) measurable_snd
  have hv : Integrable (V + D) (Measure.map Prod.fst Q) := hfst.symm ▸ hV.add hD
  have hh := integral_mono_ae hu (hv.comp_measurable measurable_fst) h
  change (∫ x, U x.2 ∂Q) ≤ ∫ x, (V + D) x.1 ∂Q at hh
  have huMap : AEStronglyMeasurable U (Measure.map Prod.snd Q) :=
    hsnd.symm ▸ hU.aestronglyMeasurable
  rw [← integral_map measurable_snd.aemeasurable huMap,
    ← integral_map measurable_fst.aemeasurable hv.aestronglyMeasurable, hsnd, hfst] at hh
  change _ ≤ ∫ ω, V ω + D ω ∂P at hh
  rw [integral_add hV hD] at hh
  exact hh

end FPPLattice

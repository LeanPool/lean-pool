/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
import LeanPool.FPPFluctuations.Shift.Explore.Geometry
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.PassageBounds
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Cell arrival times, their proper sublevels, and removal of source ties. -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set Metric MeasureTheory
open IsotropicVariance.Infra
open scoped ENNReal NNReal

namespace FPPFluctuations.Shift

open Strip

/-- Arrival time from a fixed source to a cell neighborhood. -/
def explorationCellTime (M : ℝ) (ρ : Pt 1 → ℝ) (n : ℝ) (z : Pt 1) (i : ℤ × ℤ) : ℝ :=
  ⨅ x : cellK n i, stripDist M ρ n z x

private theorem exploration_continuous_cellDist {m M n : ℝ} {ρ : Pt 1 → ℝ}
    (hρ : DensityBounds m M ρ) (z : Pt 1) (hz : z ∈ strip n) (i : ℤ × ℤ) :
    Continuous (fun x : cellK n i => stripDist M ρ n z x) := by
  let sl := e1Slab (m := 1) 0 n
  let B : ℝ≥0 := ⟨M, hρ.upper_pos.le⟩
  let α := fun x => ENNReal.ofReal (Slab.extDensity sl M ρ x)
  have hα : Measurable α := (Slab.measurable_extDensity _ _ hρ.measurable).ennreal_ofReal
  have hb (x : Pt 1) : α x ≤ (B : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (Slab.extDensity_le _ hρ.upper x)
  have he (x : cellK n i) :
      stripDist M ρ n z x = (Measurability.passageTime α z x).toReal := by
    exact Slab.passTime_eq_passageTime_extDensity sl M ρ
      ((strip_eq_set n) ▸ hz) ((strip_eq_set n) ▸ x.property.2)
  simp_rw [he]
  exact (Measurability.lipschitzWith_passageTime hα hb).continuous.comp
    (continuous_const.prodMk continuous_subtype_val)

theorem exploration_cellTime_attain {m M n : ℝ} {ρ : Pt 1 → ℝ} (hρ : DensityBounds m M ρ)
    (z : Pt 1) (hz : z ∈ strip n) {i : ℤ × ℤ} (hi : relevantCell n i) :
    ∃ x ∈ cellK n i, stripDist M ρ n z x = explorationCellTime M ρ n z i := by
  have : Nonempty (cellK n i) := hi.to_subtype
  have : CompactSpace (cellK n i) := isCompact_iff_compactSpace.mp (exploration_cellK_isCompact n i)
  let f := fun x : cellK n i => stripDist M ρ n z x
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (exploration_continuous_cellDist hρ z hz i).continuousOn
  have hxl (y : cellK n i) : f x ≤ f y := hx (mem_univ y)
  have he : f x = ⨅ y, f y := le_antisymm (le_ciInf hxl)
    (ciInf_le ⟨f x, forall_mem_range.mpr hxl⟩ x)
  exact ⟨x, x.property, he⟩

theorem exploration_cellTime_le {m M n : ℝ} {ρ : Pt 1 → ℝ} (hρ : DensityBounds m M ρ)
    (z : Pt 1) (hz : z ∈ strip n) {i : ℤ × ℤ} {x : Pt 1} (hx : x ∈ cellK n i) :
    explorationCellTime M ρ n z i ≤ stripDist M ρ n z x := by
  let f := fun y : cellK n i => stripDist M ρ n z y
  have hf : BddBelow (range f) := by
    refine ⟨0, forall_mem_range.mpr fun y => ?_⟩
    exact (mul_nonneg hρ.pos.le dist_nonneg).trans (mul_dist_le_stripDist hρ hz y.property.2)
  exact ciInf_le hf ⟨x, hx⟩

theorem exploration_cellTime_sublevel_finite {m M n : ℝ} {ρ : Pt 1 → ℝ}
    (hρ : DensityBounds m M ρ) (z : Pt 1) (hz : z ∈ strip n) (t : ℝ) :
    {i : ℤ × ℤ | relevantCell n i ∧ explorationCellTime M ρ n z i ≤ t}.Finite := by
  refine (exploration_cellK_finite_hits n z (t / m)).subset ?_
  rintro i ⟨hi, ht⟩
  obtain ⟨x, hx, he⟩ := exploration_cellTime_attain hρ z hz hi
  refine ⟨x, hx, mem_closedBall.mpr ((le_div_iff₀ hρ.pos).mpr ?_)⟩
  simpa only [dist_comm x z, mul_comm _ m] using
    (mul_dist_le_stripDist hρ hz hx.2).trans (he.le.trans ht)

theorem exploration_cellTime_aemeasurable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [SFinite μ] {m M n : ℝ} {ρ : Ω → Pt 1 → ℝ}
    (hρ : Measurable (Function.uncurry ρ)) (hb : ∀ ω, DensityBounds m M (ρ ω))
    (z : Pt 1) (hz : z ∈ strip n) {i : ℤ × ℤ} (hi : relevantCell n i) :
    AEMeasurable (fun ω => explorationCellTime M (ρ ω) n z i) μ := by
  have : Nonempty (cellK n i) := hi.to_subtype
  let e := TopologicalSpace.denseSeq (cellK n i)
  have hm (j : ℕ) : AEMeasurable (fun ω => stripDist M (ρ ω) n z (e j)) μ := by
    let sl := e1Slab (m := 1) 0 n
    have hα : Measurable (fun p : Ω × Pt 1 => ENNReal.ofReal (Slab.extDensity sl M (ρ p.1) p.2)) :=
      (Slab.measurable_extDensity_uncurry sl M hρ).ennreal_ofReal
    have he (ω : Ω) : stripDist M (ρ ω) n z (e j) =
        (Measurability.passageTime (fun x => ENNReal.ofReal (Slab.extDensity sl M (ρ ω) x))
          z (e j)).toReal :=
      Slab.passTime_eq_passageTime_extDensity sl M (ρ ω) ((strip_eq_set n) ▸ hz)
        ((strip_eq_set n) ▸ (e j).property.2)
    simp_rw [he]
    exact (Measurability.nullMeasurable_passageTime μ hα z (e j)).aemeasurable.ennreal_toReal
  have heq (ω : Ω) : explorationCellTime M (ρ ω) n z i =
      ⨅ j, stripDist M (ρ ω) n z (e j) := by
    apply le_antisymm
    · exact le_ciInf fun j => exploration_cellTime_le (hb ω) z hz (e j).property
    · let f := fun x : cellK n i => stripDist M (ρ ω) n z x
      have hl (x : cellK n i) : 0 ≤ f x :=
        (mul_nonneg (hb ω).pos.le dist_nonneg).trans
          (mul_dist_le_stripDist (hb ω) hz x.property.2)
      apply le_ciInf
      intro x
      exact (TopologicalSpace.denseRange_denseSeq _).induction_on x
        (isClosed_le continuous_const (exploration_continuous_cellDist (hb ω) z hz i))
        (fun j => ciInf_le ⟨0, forall_mem_range.mpr fun k => hl (e k)⟩ j)
  simp_rw [heq]
  exact AEMeasurable.iInf hm

/-- Outside a null set of offsets every relevant cell has distinct source arrival times. -/
theorem exploration_ae_cellTime_ne {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [SFinite μ] {m M n : ℝ} {ρ : Ω → Pt 1 → ℝ}
    (hρ : Measurable (Function.uncurry ρ)) (hb : ∀ ω, DensityBounds m M (ρ ω))
    (a b : Pt 1) (ha : a ∈ strip n) (hbs : b ∈ strip n) :
    ∀ᵐ c : ℝ, ∀ᵐ ω ∂μ, ∀ i, relevantCell n i →
      explorationCellTime M (ρ ω) n a i ≠ explorationCellTime M (ρ ω) n b i + c := by
  suffices hh : ∀ i : ℤ × ℤ, ∀ᵐ c : ℝ, ∀ᵐ ω ∂μ, relevantCell n i →
      explorationCellTime M (ρ ω) n a i ≠ explorationCellTime M (ρ ω) n b i + c by
    exact (ae_all_iff.mpr hh).mono fun _ hc => ae_all_iff.mpr hc
  intro i
  by_cases hi : relevantCell n i
  · have hA := exploration_cellTime_aemeasurable μ hρ hb a ha hi
    have hB := exploration_cellTime_aemeasurable μ hρ hb b hbs hi
    let f := hA.mk _
    let g := hB.mk _
    have hf : Measurable f := hA.measurable_mk
    have hg : Measurable g := hB.measurable_mk
    have hset : MeasurableSet {p : Ω × ℝ | f p.1 ≠ g p.1 + p.2} :=
      (measurableSet_eq_fun (hf.comp measurable_fst) ((hg.comp measurable_fst).add
        measurable_snd)).compl
    have hgood : ∀ᵐ c : ℝ, ∀ᵐ ω ∂μ, f ω ≠ g ω + c := by
      apply (Measure.ae_ae_comm hset).mp
      exact Filter.Eventually.of_forall fun ω =>
        (volume.ae_ne (f ω - g ω)).mono fun c hc he => hc (by linarith)
    filter_upwards [hgood] with c hc
    filter_upwards [hc, hA.ae_eq_mk, hB.ae_eq_mk] with ω hw hfa hgb _
    exact fun h => hw (hfa.symm.trans (h.trans (congrArg (· + c) hgb)))
  · exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ h => (hi h).elim

end FPPFluctuations.Shift

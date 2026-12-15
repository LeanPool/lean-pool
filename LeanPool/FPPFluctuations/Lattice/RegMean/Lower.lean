/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import LeanPool.FPPFluctuations.Lattice.RegStop
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.IdentDistrib
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.RegFlat.Symmetry
import LeanPool.FPPFluctuations.Lattice.RegGreedy.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Negative strip costs

The full-plane lower tail applies to the actual optimizing strip walk
started at the origin. Translation and central reflection give the other
starts and the opposite traversal direction.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem regMean_identDistrib_flat (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b : ℝ) (a a' x : ℤ) {n : ℕ} (hn : 0 < n) (hw : |a' - a| = n) :
    IdentDistrib (fun ω => (regFlat μ t b a a' x ω).toReal)
      (fun ω => (regFlat μ t b 0 n 0 ω).toReal) P P := by
  suffices H : IdentDistrib (regFlat μ t b a a' x) (regFlat μ t b 0 n 0) P P from
    H.comp measurable_ereal_toReal
  have hforward (a x : ℤ) :
      IdentDistrib (regFlat μ t b a (a + n) x) (regFlat μ t b 0 n 0) P P := by
    have he (ω : Config 1) :
        regFlat μ t b 0 n 0 (translate (vtx a x) ω) = regFlat μ t b a (a + n) x ω := by
      conv_rhs => rw [regFlat, ← Equiv.iInf_comp (Equiv.addLeft x)]
      simp only [regFlat, show ∀ y : ℤ, Equiv.addLeft x y = x + y from fun _ => rfl,
        regGreedy_cost_translate μ t b a (Int.natCast_nonneg n), add_comm (n : ℤ) a]
    have hp := IsIIDWeights.measurePreserving_translate hP (vtx a x)
    have hlaw : IdentDistrib (translate (vtx a x)) id P P :=
      ⟨hp.measurable.aemeasurable, measurable_id.aemeasurable, hp.map_eq.trans Measure.map_id.symm⟩
    simpa only [Function.comp_def, id_eq, he] using hlaw.comp (regFlat_measurable μ t b 0 n 0)
  by_cases ha : a ≤ a'
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hw
    rw [show a' = a + (n : ℤ) by omega]
    exact hforward a x
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge ha))] at hw
    have href := identDistrib_regFlat_neg F P hP μ t b (a := -a) (a' := -a')
      (by omega) (-x)
    rw [neg_neg, neg_neg, neg_neg] at href
    rw [show -a' = -a + (n : ℤ) by omega] at href
    exact href.trans (hforward (-a) (-x))

theorem regMean_measure_negPart_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (t b : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hatt : ∀ᵐ ω ∂P, ∃ y : ℤ,
      regFlat μ t b 0 n 0 ω = regStripCost μ t b 0 n 0 y ω)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    P {ω | d < max 0 (-(regFlat μ t b 0 n 0 ω).toReal)} ≤
      P (regLowFailure μ t b n 0 c d) := by
  apply measure_mono_ae
  filter_upwards [hatt, ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F hW.2 P hP]
    with ω hω hgeo
  intro hneg
  have hpos := Int.natCast_nonneg n
  have hn' : 2 ≤ |(n : ℤ) - 0| := by
    rw [sub_zero, abs_of_nonneg hpos]
    exact_mod_cast hn
  obtain ⟨y, hy⟩ := hω
  obtain ⟨p, _, _, hp⟩ := hgeo 0 n (by exact_mod_cast hn) (vtx 0 0) (vtx n y)
    ⟨le_rfl, hpos⟩ ⟨hpos, le_rfl⟩
  have hl : (regFlat μ t b 0 n 0 ω).toReal =
      (walkCost ω p : ℝ) - regLinear μ t b (vtx 0 0) (vtx n y) := by
    rw [hy, regStripCost_eq_coe μ t b hn', min_eq_left hpos, max_eq_right hpos, ← hp,
      ENNReal.coe_toReal, regForwardCharge, ite_eq_left hpos, EReal.toReal_coe]
  change d < max 0 (-(regFlat μ t b 0 n 0 ω).toReal) at hneg
  have hcost : (regFlat μ t b 0 n 0 ω).toReal < -d := by
    have h := (lt_max_iff.mp hneg).resolve_left (not_lt.mpr hd)
    linarith only [h]
  refine ⟨0, y, p, ⟨by norm_num, by simpa only [Int.cast_zero, zero_add] using sq_nonneg (scaleR μ
    n t)⟩, ?_⟩
  have hp := mul_nonneg hc (abs_nonneg (regTransverse t (vtx 0 0) (vtx n y)))
  exact (hl ▸ hcost).trans_le (by linarith only [hp])

theorem regMean_variance_lower {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (h₂ : MemLp X 2 P)
    (hmean : 0 ≤ ∫ ω, X ω ∂P) {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (he : ENNReal.ofReal p ≤ P {ω | X ω < -d}) :
    p * d ^ 2 ≤ variance X P := by
  let E : Set Ω := {ω | X ω < -d}
  have hmE : MeasurableSet E := measurableSet_lt hX measurable_const
  have hpE : p ≤ P.real E := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hp]
    exact ENNReal.toReal_mono (measure_ne_top P E) he
  let m := ∫ ω, X ω ∂P
  have hi := (memLp_two_iff_integrable_sq (hX.sub_const m).aestronglyMeasurable).mp
    (h₂.sub (memLp_const m))
  have hind : Integrable (E.indicator (fun _ => d ^ 2)) P :=
    (integrable_const _).indicator hmE
  rw [variance_eq_integral hX.aemeasurable]
  calc
    _ ≤ P.real E * d ^ 2 := mul_le_mul_of_nonneg_right hpE (sq_nonneg _)
    _ = ∫ ω, E.indicator (fun _ => d ^ 2) ω ∂P := by
      rw [integral_indicator_const _ hmE, smul_eq_mul]
    _ ≤ _ := by
      apply integral_mono hind hi
      intro ω
      by_cases hw : ω ∈ E
      · rw [indicator_of_mem hw]
        have hω : X ω < -d := hw
        have hle : d ≤ -(X ω - m) := by dsimp [m]; linarith only [hmean, hω]
        simpa only [neg_sq] using pow_le_pow_left₀ hd hle 2
      · rw [indicator_of_notMem hw]
        exact sq_nonneg _

end FPPLattice

/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PotentialIntegrableAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Inputs
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Measurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Tracking
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Potential at the random cuts of a road (helper for `periodMean_nonneg`)

Source: Part V, Lemma 3.3 and Section 3.2 (Lemma 3.3). The potential interpolated at the first cut
of a road at a
fixed level is measurable, and dominated by the sum of the potentials over a deterministic finite
box (tracking keeps
the incident edge of the cut in a box), hence integrable once the potential has finite mean at every
vertex. The
interpolated potential is covariant under reindexing of the walk by a lattice shift.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PeriodMeanNonnegAux

variable {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
variable {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}

/-- The interpolated potential at the first cut of the road at nominal level `t`. -/
noncomputable def cutPotential (h : Plane →L[ℝ] ℝ) (n : ℕ+) (R : AdmissibleRoad P n frame d r U)
    (q : Config × (U.Index → U.Sample)) (t : ℝ) : ℝ≥0∞ :=
  occurrencePotential h n q.1 (R.rule q) (cutParameter (R.rule q) t)

/-- The potential at a random cut is measurable in the configuration and the private field. -/
theorem measurable_cutPotential (h : Plane →L[ℝ] ℝ) (R : AdmissibleRoad P n frame d r U) (t : ℝ) :
    letI := U.sampleMeasurable
    Measurable (fun q => cutPotential h n R q t) := by
  let := U.sampleMeasurable
  have hR := R.measurable_rule
  have hu := Roads.measurable_cutParameter hR t
  have hf : Measurable (fun q => ⌊cutParameter (R.rule q) t⌋) := Int.measurable_floor.comp hu
  have hc : Measurable (fun q => cutParameter (R.rule q) t - (⌊cutParameter (R.rule q) t⌋ : ℤ)) :=
    hu.sub ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hf)
  have hb : Measurable (fun p : Config × (ℤ × ℤ) => potential h n p.1 p.2) :=
    measurable_from_prod_countable_left fun z => PotentialIntegrableAux.measurable_potential h n z
  have h0 := hb.comp (measurable_fst.prodMk (Roads.measurable_walkVertex hR hf))
  have h1 := hb.comp (measurable_fst.prodMk (Roads.measurable_walkVertex hR (hf.add_const 1)))
  unfold cutPotential occurrencePotential
  exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub hc)).mul h0).add
    ((ENNReal.measurable_ofReal.comp hc).mul h1)

/-- The interpolated potential is dominated by the sum of the potentials over any finite set
containing both
endpoints of the occurrence edge. -/
theorem occurrencePotential_le_sum (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk)
    (u : ℝ) (S : Finset (ℤ × ℤ)) (h0 : p.val.1 ⌊u⌋ ∈ S) (h1 : p.val.1 (⌊u⌋ + 1) ∈ S) :
    occurrencePotential h n ω p u ≤ ∑ z ∈ S, potential h n ω z := by
  have hθ0 : 0 ≤ u - (⌊u⌋ : ℤ) := Roads.occurrenceFraction_nonneg u
  have hθ1 : u - (⌊u⌋ : ℤ) ≤ 1 := Roads.occurrenceFraction_le_one u
  have hsum : ENNReal.ofReal (1 - (u - (⌊u⌋ : ℤ))) + ENNReal.ofReal (u - (⌊u⌋ : ℤ)) = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hθ1) hθ0, sub_add_cancel, ENNReal.ofReal_one]
  have e0 : potential h n ω (p.val.1 ⌊u⌋) ≤ ∑ z ∈ S, potential h n ω z :=
    Finset.single_le_sum (f := fun z => potential h n ω z) (fun _ _ => zero_le) h0
  have e1 : potential h n ω (p.val.1 (⌊u⌋ + 1)) ≤ ∑ z ∈ S, potential h n ω z :=
    Finset.single_le_sum (f := fun z => potential h n ω z) (fun _ _ => zero_le) h1
  unfold occurrencePotential
  calc
    _ ≤ ENNReal.ofReal (1 - (u - (⌊u⌋ : ℤ))) * ∑ z ∈ S, potential h n ω z +
        ENNReal.ofReal (u - (⌊u⌋ : ℤ)) * ∑ z ∈ S, potential h n ω z :=
      add_le_add (by gcongr) (by gcongr)
    _ = _ := by rw [← add_mul, hsum, one_mul]

/-- The real part of the potential at a random cut is integrable when the potential has finite mean
at every
vertex. -/
theorem integrable_cutPotential (h : Plane →L[ℝ] ℝ)
    (hint : ∀ x : ℤ × ℤ, ∫⁻ ω, potential h n ω x ∂P ≠ ∞)
    (R : AdmissibleRoad P n frame d r U) (t : ℝ) :
    letI := U.sampleMeasurable
    Integrable (fun q => (cutPotential h n R q t).toReal) (P.prod (Measure.infinitePi U.law)) := by
  let := U.sampleMeasurable
  have := U.countable_index
  have (i : U.Index) := U.probability i
  obtain ⟨N, hN⟩ := Roads.exists_ae_cut_vertices_mem_box R t
  have hmp : MeasurePreserving Prod.fst (P.prod (Measure.infinitePi U.law)) P :=
    measurePreserving_fst
  refine integrable_toReal_of_lintegral_ne_top (measurable_cutPotential h R t).aemeasurable ?_
  refine ne_top_of_le_ne_top (b := ∫⁻ q : Config × (U.Index → U.Sample),
    ∑ z ∈ Calibration.vertexBox N, potential h n q.1 z ∂(P.prod (Measure.infinitePi U.law))) ?_ ?_
  · have hm : ∀ z ∈ Calibration.vertexBox N, Measurable
        (fun q : Config × (U.Index → U.Sample) => potential h n q.1 z) := fun z _ =>
      (PotentialIntegrableAux.measurable_potential h n z).comp measurable_fst
    rw [lintegral_finsetSum _ hm]
    refine (ENNReal.sum_lt_top.2 fun z _ => ?_).ne
    rw [hmp.lintegral_comp (PotentialIntegrableAux.measurable_potential h n z)]
    exact (hint z).lt_top
  · refine lintegral_mono_ae ?_
    filter_upwards [hN] with q hq
    exact occurrencePotential_le_sum h n q.1 (R.rule q) _ _ hq.1 hq.2

/-- Reindexing the walk by a lattice shift reindexes the interpolated potential, with the shifted
configuration.
-/
theorem occurrencePotential_reindex (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config)
    {p q : ParametrizedWalk} (k : ℤ) (z : ℤ × ℤ)
    (hv : ∀ j : ℤ, p.val.1 (j + k) = q.val.1 j + z) (u : ℝ) :
    occurrencePotential h n ω p (u + k) =
      occurrencePotential h n (ω ∘ Bridge.edgeShift z) q u := by
  have hf : u + (k : ℝ) - ((⌊u⌋ + k : ℤ) : ℝ) = u - (⌊u⌋ : ℤ) := by
    push_cast
    ring
  unfold occurrencePotential
  simp only [Int.floor_add_intCast, hf]
  rw [show ⌊u⌋ + k + 1 = (⌊u⌋ + 1) + k by omega, hv, hv,
    PotentialIntegrableAux.potential_shift, PotentialIntegrableAux.potential_shift]

end AhlbergHoffman.Strict.Improvement.PeriodMeanNonnegAux

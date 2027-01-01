/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.IntEpigraph
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Metrizable.Urysohn

/-!
Subsequential laws of natural-scale strip epigraphs for all positive rational durations,
and the regime in which central cheap crossings vanish (intrinsic.tex, lines 220 and 389–397).
-/

public section

open CurvatureVariance Filter MeasureTheory
open scoped ENNReal Topology

namespace FPPLattice

/-- The compactified strip epigraph with natural time scale and squared transverse scale. -/
@[expose] noncomputable def intNaturalEpi (μ : PtNorm 1) (n : ℕ) (t : ℝ)
    (hq : 0 < scaleR μ n t) (N : ℕ) (ω : Config 1) : intEpiSpace :=
  let q := scaleR μ n t
  let w := q ^ 2
  intGridEpi μ t (symmSecant μ t (w / n)) q w hq (sq_pos_of_pos hq) 0 N ω

/-- At every positive rational duration, the probability of a fixed saving tends to zero. -/
@[expose] def intNoNegative (P : Measure (Config 1)) (μ : PtNorm 1)
    (n : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  ∀ h : ℚ, 0 < h → ∀ η : ℝ, 0 < η →
    Tendsto (fun j => P (intCheapEvent μ (n j) (t j) h η)) atTop (𝓝 0)

/-- A single subsequence gives weak convergence at every positive rational duration. -/
theorem int_exists_limit_laws
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (μ : PtNorm 1)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hq : ∀ j, 0 < scaleR μ (n j) (t j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
        (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace),
        (∀ j h, (Ldisc j h : Measure intEpiSpace) =
          P.map (intNaturalEpi μ (n (φ j)) (t (φ j)) (hq (φ j))
            (intDuration h.val (n (φ j))))) ∧
        ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)) := by
  let law (j : ℕ) (h : {h : ℚ // 0 < h}) : ProbabilityMeasure intEpiSpace := by
    let epi := intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))
    have hmeas : Measurable epi :=
      int_measurable_gridEpi μ (t j) _ _ _ (hq j) (sq_pos_of_pos (hq j)) 0 _
    exact ⟨P.map epi, (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance⟩
  let : FirstCountableTopology (ProbabilityMeasure intEpiSpace) := inferInstance
  obtain ⟨L, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq law
  exact ⟨φ, hφ, L, law ∘ φ, fun _ _ => rfl, tendsto_pi_nhds.mp hlim⟩

end FPPLattice

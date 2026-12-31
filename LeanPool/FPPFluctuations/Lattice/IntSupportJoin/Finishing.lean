/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Measure.Support
import LeanPool.FPPFluctuations.Lattice.IntSupportJoin
import LeanPool.FPPFluctuations.Lattice.IntCaps.Finishing
import LeanPool.FPPFluctuations.Lattice.IntLimitGeom

/-! Unconditional exports for INT-SUPPORT-JOIN. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem int_support_point_connection
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
    (h : {h : ℚ // 0 < h}) (E : intEpiSpace)
    (hE : E ∈ (L h : Measure intEpiSpace).support)
    (x y z : ℝ) (hreach : intEpiReach E x y z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℚ, 0 < τ ∧ ∃ p : ℝ, 0 < p ∧
      ∀ᶠ j in atTop, ∀ a i : ℤ,
        let m := intDuration (h.val + 2 * τ) (n j)
        let q := scaleR μ (n j) (t j)
        let w := q ^ 2
        let b := symmSecant μ (t j) (w / n j)
        let u := vtx a i
        let v := vtx (a + m) (i + round ((m : ℝ) * t j + (y - x) * w))
        ENNReal.ofReal p ≤ P {ω | intFreeCost μ (t j) b q (hq j) ω u v ≤ z + ε} := by
  exact int_support_point_connection_of_inputs (Adm := fun F _ => F {minWeight F} < 1 / 2)
    @int_free_connect (fun F _ P _ => int_limit_epi_symmetries F P)
    (fun F _ P _ => int_tendsto_translated_strip_law F P) F hexp hatom P hP μ hμ n t hn ht hq K hK
    hcmp L Ldisc hmap
    hlim h E hE x y z hreach ε hε

end FPPLattice

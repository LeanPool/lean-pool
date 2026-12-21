/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.PackedLimit.DeterminantLimit
import LeanPool.KPZDirectedLandscape.TASEP.Law.Mass
import Mathlib.Topology.Order.OrderClosed

/-! The packed probabilities give the closed unit interval bound at the limit. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open KPZFixedPoint

private theorem packedLimit_cdf_mem_Icc {k m : ℕ} (h : PackedWedge k)
    (ε t : Positive) (ξ a : Fin m → ℝ) :
    packedCdf h ε t ξ a ∈ Icc (0 : ℝ) 1 := by
  let : IsProbabilityMeasure (law (packedMicroTime ε t) (configOfSites (packedSites h ε))) :=
    law_isProbabilityMeasure _ _
  change (law (packedMicroTime ε t) (configOfSites (packedSites h ε))).real
    {y | ∀ i, packedHeight h ε t y (ξ i) ≤ a i} ∈ Icc (0 : ℝ) 1
  exact ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩

theorem one_sided_fredholm_mem_Icc_of_inputs
    (h_packedHit_core_coupling :
      ∀ {k m : ℕ} (h : PackedWedge k)
        (r : Positive) (ξ b : Fin m → ℝ) (R η : ℝ) (_hR : 0 < R) (_hη : 0 < η)
        (_hnull : continuumHitMeasure h (frontier (hitCore R)) = 0),
        let μ := fredholmMeasure b
        ∀ᶠ ε in positiveAtZero, ∃ ν : Measure ((Unit ⊕ HitPoint) × (Unit ⊕ HitPoint)),
          IsFiniteMeasure ν ∧
          ((ν.map Prod.fst).restrict (range (Sum.inr : HitPoint → Unit ⊕ HitPoint))) =
            ((packedHitMeasure h ε).restrict (hitCore R)).map Sum.inr ∧
          ((ν.map Prod.snd).restrict (range (Sum.inr : HitPoint → Unit ⊕ HitPoint))) =
            ((continuumHitMeasure h).restrict (hitCore R)).map Sum.inr ∧
          let A := fun p : (Unit ⊕ HitPoint) =>
            Sum.elim (fun _ => 0) (packedHittingFactor h ε r ξ b) p
          let B := fun p : (Unit ⊕ HitPoint) =>
            Sum.elim (fun _ => 0) (fun q => packedFreeFactor h ε r ξ b q.1) p
          let a := fun p : (Unit ⊕ HitPoint) =>
            Sum.elim (fun _ => 0) (continuumHittingFactor h r ξ) p
          let c := fun p : (Unit ⊕ HitPoint) =>
            Sum.elim (fun _ => 0) (fun q => continuumFreeFactor h r ξ q.1) p
          let mass := fun p : (Unit ⊕ HitPoint) × (Unit ⊕ HitPoint) =>
            factorL2 μ (A p.1 - a p.2) * factorL2 μ (B p.1) +
              factorL2 μ (a p.2) * factorL2 μ (B p.1 - c p.2)
          Integrable mass ν ∧ (∫ p, mass p ∂ν) ≤ η)
    {k m : ℕ} (h : PackedWedge k) (t : Positive)
    (ξ a : Fin m → ℝ) (hξ : Function.Injective ξ) :
    letI : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
    Fredholm.detOneSub ⟨KPZFixedPoint.oneSidedPackedKernel h 0 t ξ,
      KPZFixedPoint.isAdmissible_oneSidedPackedKernel h t ξ a hξ⟩ ∈ Set.Icc (0 : ℝ) 1 := by
  let : positiveAtZero.NeBot := by
    unfold positiveAtZero Positive
    exact comap_coe_neBot_of_le_principal inf_le_right
  exact isClosed_Icc.mem_of_tendsto
    (packed_one_sided_limit_of_inputs h_packedHit_core_coupling h t ξ a hξ)
    (Eventually.of_forall fun ε => packedLimit_cdf_mem_Icc h ε t ξ a)

end KPZDirectedLandscape.TASEP

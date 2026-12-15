/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalHardRateBothVariables
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10OriginalCompactCount
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10UnnormalizedCampbellCount

/-! One sample configuration across all radii and the same deterministic scalar
whose exchange symmetry and weak BM inequalities were independently checked. -/
public section
noncomputable section

open Set MeasureTheory Filter
open scoped Pointwise Topology
namespace C181Broader

/-- For one actual simple, locally finite determinantal random configuration
with the manuscript's ordered angular correlations, the hole exponent is a
positive function of the compact convex bodies alone, not of the probability
space, version of the random set, or chosen encoding of each count. -/
theorem observed_canonical_Fermi_hole {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cA : Convex ℝ A) (cF : Convex ℝ F)
    (aI : (interior A).Nonempty) (fI : (interior F).Nonempty) :
    0 < physicalHardRate A F ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P]
      (X : Ω → Set (PhysicalSpace d))
      (finite : ∀ R : ℝ, ∀ ω, ((X ω) ∩ R • A).Finite),
      (∀ R : ℝ, 1 ≤ R → AEMeasurable (fun ω => (finite R ω).toFinset.card) P) →
      (∀ R : ℝ, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal P
        (fun ω => (finite R ω).toFinset) (volume.restrict (R • A)) (eq10AngularCountKernel F)) →
      (∀ R : ℝ, 1 ≤ R → 0 < P.real {ω | X ω ∩ R • A = ∅}) ∧
      Tendsto (fun R : ℝ => -Real.log (P.real {ω | X ω ∩ R • A = ∅}) / R^(d + 1)) atTop (𝓝
        (physicalHardRate A F)) := by
  classical
  obtain ⟨jp, rate⟩ := physicalHardRate_exists_pos hd A F hA hF cA cF aI fI
  refine ⟨jp, ?_⟩
  intro Ω _ P _ X finite hN hcor
  let N (R : ℝ) (ω : Ω) := (finite R ω).toFinset.card
  let ρ (R : ℝ) := P.map (N R)
  have law (R : ℝ) (r : 1 ≤ R) (n : ℕ) :=
    CampbellWindow.pushforward_choose P (fun ω => (finite R ω).toFinset)
      (volume.restrict (R • A)) (eq10AngularCountKernel F) (hN R r) (hcor R r) n
  have asymptotic := canonical_rate_count_law hd A F hA hF rate ρ law
  have positive (R : ℝ) (r : 1 ≤ R) := (eq10Original_compact_count hd A F hA hF r (ρ R) (law R
    r)).2.1
  have atom (R : ℝ) (r : 1 ≤ R) : (ρ R).real {0} = P.real {ω | X ω ∩ R • A = ∅} := by
    rw [show ρ R = P.map (N R) from rfl, map_measureReal_apply_of_aemeasurable (hN R r)
      (measurableSet_singleton 0)]
    congr 1
    ext ω
    exact Finset.card_eq_zero.trans Set.Finite.toFinset_eq_empty
  constructor
  · intro R r
    rw [← atom R r]
    exact positive R r
  · apply asymptotic.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R r
    rw [atom R r]

end C181Broader

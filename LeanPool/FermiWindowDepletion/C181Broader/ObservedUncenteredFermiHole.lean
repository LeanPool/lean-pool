/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ArbitraryConvexFermiHole
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10UnnormalizedCampbellCount

/-! One sample configuration across all radii, and the probability that its
actual intersection with the scaled body is empty. Source only until its
two independent kernel-checked lineages are formally joined. -/
public section
noncomputable section

open Set MeasureTheory Filter
open scoped Pointwise Topology
namespace C181Broader

/-- For one actual simple, locally finite determinantal random configuration
with the manuscript's ordered angular correlations, the hole exponent is a
positive function of the compact convex bodies alone, not of the probability
space, version of the random set, or chosen encoding of each count. -/
theorem observed_arbitrary_convex_Fermi_hole {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cA : Convex ℝ A) (cF : Convex ℝ F)
    (aI : (interior A).Nonempty) (fI : (interior F).Nonempty) :
    ∃ J > 0, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Set (PhysicalSpace d))
      (finite : ∀ R : ℝ, ∀ ω, ((X ω) ∩ R • A).Finite),
      (∀ R : ℝ, 1 ≤ R → AEMeasurable (fun ω => (finite R ω).toFinset.card) P) →
      (∀ R : ℝ, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal P
        (fun ω => (finite R ω).toFinset) (volume.restrict (R • A)) (eq10AngularCountKernel F)) →
      (∀ R : ℝ, 1 ≤ R → 0 < P.real {ω | X ω ∩ R • A = ∅}) ∧
      Tendsto (fun R : ℝ => -Real.log (P.real {ω | X ω ∩ R • A = ∅}) / R^(d + 1)) atTop (𝓝 J) := by
  classical
  obtain ⟨J, hJ, h⟩ := arbitrary_convex_angular_count_hole hd A F hA hF cA cF aI fI
  refine ⟨J, hJ, ?_⟩
  intro Ω _ P _ X finite hN hcor
  let N (R : ℝ) (ω : Ω) := (finite R ω).toFinset.card
  let ρ (R : ℝ) := P.map (N R)
  obtain ⟨positive, asymptotic⟩ := h ρ (fun R r n =>
    CampbellWindow.pushforward_choose P (fun ω => (finite R ω).toFinset)
      (volume.restrict (R • A)) (eq10AngularCountKernel F) (hN R r) (hcor R r) n)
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

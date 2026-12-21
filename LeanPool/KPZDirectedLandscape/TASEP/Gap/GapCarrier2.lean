/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Gap.GapCarrier
public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Points
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
import Mathlib.Probability.ConditionalProbability

/-! The gap window embeds in each sufficiently large rectangle, and the gap
tuple measure is the restriction to the product of the forbidden half-lines. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem tupleMeasure_gapMeasure {m : ℕ} (a : Fin m → ℝ) (k : ℕ) :
    Fredholm.tupleMeasure (gapMeasure a) k =
      (Fredholm.tupleMeasure (Measure.count : Measure (Fin m × ℤ)) k).restrict
        (Set.univ.pi fun _ : Fin k => {z | (z.2 : ℝ) ≤ a z.1}) :=
  (Measure.restrict_pi_pi (fun _ : Fin k => Measure.count) _).symm

open Classical in
/-- Send a site indexed by an observation to its site at the actual particle level. -/
def gapRectangleEmbedding {N m : ℕ} (labels : Fin m ↪ Fin N) (a : Fin m → ℝ)
    {L U : ℤ} (hU : ∀ i, ⌊a i⌋ ≤ U) : ↥(gapWindow a L) ↪ RectanglePoint N L U where
  toFun z := (labels z.val.1, ⟨z.val.2, Finset.mem_Icc.mpr
    ⟨(mem_gapWindow.mp z.property).1,
      (Int.le_floor.mpr (mem_gapWindow.mp z.property).2).trans (hU _)⟩⟩)
  inj' := by
    intro x y h
    apply Subtype.ext
    apply Prod.ext
    · exact labels.injective (congrArg Prod.fst h)
    · exact congrArg (fun p : RectanglePoint N L U => p.2.val) h

open Classical in
/-- The gap sites in a finite rectangle, indexed by actual particle levels. -/
noncomputable def gapRectangleSites {N m : ℕ} (labels : Fin m ↪ Fin N) (a : Fin m → ℝ)
    {L U : ℤ} (hU : ∀ i, ⌊a i⌋ ≤ U) : Finset (RectanglePoint N L U) :=
  Finset.univ.map (gapRectangleEmbedding labels a hU)

open Classical in
/-- The map on observations identifies the two finite indexing types. -/
noncomputable def gapRectangleEquiv {N m : ℕ} (labels : Fin m ↪ Fin N) (a : Fin m → ℝ)
    {L U : ℤ} (hU : ∀ i, ⌊a i⌋ ≤ U) :
    ↥(gapWindow a L) ≃ ↥(gapRectangleSites labels a (L := L) hU) :=
  Equiv.ofBijective
    (fun z => ⟨gapRectangleEmbedding labels a hU z,
      Finset.mem_map.mpr ⟨z, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => (gapRectangleEmbedding labels a hU).injective (congrArg Subtype.val h),
     fun p => by
       obtain ⟨z, _, hz⟩ := Finset.mem_map.mp p.property
       exact ⟨z, Subtype.ext hz⟩⟩

open Classical in
theorem eventually_gapRectangle_upper {m : ℕ} (a : Fin m → ℝ) :
    ∀ᶠ U : ℤ in atTop, ∀ i, ⌊a i⌋ ≤ U := by
  obtain ⟨U, hU⟩ := (Set.finite_range fun i => ⌊a i⌋).bddAbove
  filter_upwards [eventually_ge_atTop U] with V hV i
  exact (hU (Set.mem_range_self i)).trans hV

end KPZDirectedLandscape.TASEP

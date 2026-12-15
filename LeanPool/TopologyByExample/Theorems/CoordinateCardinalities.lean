/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ExactCardinalityTransfers
public import LeanPool.TopologyByExample.Spaces.PowerCardinalities
public import LeanPool.TopologyByExample.Spaces.AlexandroffPlank
public import LeanPool.TopologyByExample.Spaces.ButterflySpace
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.NiemytzkiPlane
public import LeanPool.TopologyByExample.Spaces.DeletedDiameter
public import LeanPool.TopologyByExample.Spaces.DeletedRadius
public import LeanPool.TopologyByExample.Spaces.EverywhereDoubledLine
public import LeanPool.TopologyByExample.Spaces.ConcentricCircles
public import LeanPool.TopologyByExample.Spaces.RationalSequence
public import LeanPool.TopologyByExample.Spaces.StrongParallelLine
public import LeanPool.TopologyByExample.Spaces.Mysior
public import LeanPool.TopologyByExample.Spaces.ThomasPlank
public import LeanPool.TopologyByExample.Spaces.InterlockingInterval
public import LeanPool.TopologyByExample.Spaces.ConeLexicographicSquare
public import LeanPool.TopologyByExample.Theorems.CardinalityBoundCoverage
public import LeanPool.TopologyByExample.Theorems.LinesWithOrigins

/-!
# Cardinalities of spaces with real coordinates

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Cardinal Topology
namespace TopologyByExample.CoordinateCardinalities

private theorem plane : CardinalityContinuum (ℝ × ℝ) :=
  ExactCardinalityTransfers.prod mk_real mk_real

private theorem halfPlane : CardinalityContinuum {p : ℝ × ℝ // 0 ≤ p.2} := by
  apply le_antisymm
  · exact (mk_set_le {p : ℝ × ℝ | 0 ≤ p.2}).trans_eq plane
  · let f : ℝ → {p : ℝ × ℝ // 0 ≤ p.2} := fun x => ⟨(x, 0), le_rfl⟩
    have hf : Function.Injective f := fun x y h => congrArg (fun z => z.val.1) h
    simpa only [mk_real] using mk_le_of_injective hf

/-- The butterfly space has continuum cardinality. -/
theorem butterfly : CardinalityContinuum Butterfly := halfPlane

/-- The half-disc topology has continuum cardinality. -/
theorem halfDisc : CardinalityContinuum HalfDisc := halfPlane

/-- The Niemytzki plane has continuum cardinality. -/
theorem niemytzki : CardinalityContinuum Niemytzki := halfPlane

/-- The deleted-diameter topology has continuum cardinality. -/
theorem deletedDiameter : CardinalityContinuum DeletedDiameter := plane

/-- The deleted-radius topology has continuum cardinality. -/
theorem deletedRadius : CardinalityContinuum DeletedRadius := plane

/-- The everywhere doubled line has continuum cardinality. -/
theorem everywhereDoubled : CardinalityContinuum EverywhereDoubledLine := by
  change #(ℝ × Bool) = continuum
  exact ExactCardinalityTransfers.prod_left mk_real
    (by rw [mk_bool]; exact (natCast_le_aleph0 (n := 2)).trans aleph0_le_continuum)

/-- The circle has continuum cardinality. -/
theorem circle : CardinalityContinuum Circle := by
  unfold CardinalityContinuum
  rw [← mk_congr Circle.nonempty_onePoint_real_homeomorph.some.toEquiv]
  exact ExactCardinalityTransfers.option mk_real

/-- The two concentric circles have continuum cardinality. -/
theorem concentricCircles : CardinalityContinuum ConcentricCircles := by
  change #(Circle × Bool) = continuum
  exact ExactCardinalityTransfers.prod_left circle
    (by rw [mk_bool]; exact (natCast_le_aleph0 (n := 2)).trans aleph0_le_continuum)

/-- The rational-sequence topology has continuum cardinality. -/
theorem rationalSequence : CardinalityContinuum RationalSequence := mk_real

/-- The strong parallel line has continuum cardinality. -/
theorem strongParallelLine : CardinalityContinuum StrongParallelLine :=
  PowerCardinalities.doubleArrow

/-- The Alexandroff plank has continuum cardinality. -/
theorem alexandroffPlank : CardinalityContinuum AlexandroffPlank := by
  change #(OnePoint OmegaOne × Icc (-1 : ℝ) 1) = continuum
  rw [mk_prod, lift_id, lift_id, mk_Icc_real (by norm_num)]
  have h : #(OnePoint OmegaOne) ≤ continuum := by
    change #(Option OmegaOne) ≤ continuum
    rw [mk_option]
    exact (add_le_add omegaOne_cardinal_le_continuum
      (one_le_aleph0.trans aleph0_le_continuum)).trans_eq (add_eq_self aleph0_le_continuum)
  rw [mul_comm]
  exact mul_eq_left aleph0_le_continuum h (mk_ne_zero _)

/-- Mysior's original space has continuum cardinality. -/
theorem mysior : CardinalityContinuum Mysior := by
  let f : Mysior → Option (ℝ × ℝ)
    | .infty => none
    | .mk x y => some (x, y.val)
  have hf : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp_all [f]
  apply le_antisymm
  · exact (mk_le_of_injective hf).trans_eq (ExactCardinalityTransfers.option plane)
  · have hi : Function.Injective (fun x : ℝ => Mysior.mk x 0) := by
      intro x y h
      exact (Mysior.mk.inj h).1
    simpa only [mk_real] using mk_le_of_injective hi

/-- The Thomas plank has continuum cardinality. -/
theorem thomasPlank : CardinalityContinuum ThomasPlank := by
  have hc : CardinalityContinuum (OnePoint (WithDiscreteTopology ℝ) × OnePoint ℕ) := by
    have : Nonempty (OnePoint ℕ) := ⟨OnePoint.infty⟩
    apply ExactCardinalityTransfers.prod_left
      (ExactCardinalityTransfers.option discreteReals_cardinalityContinuum)
    change #(Option ℕ) ≤ continuum
    rw [mk_option, mk_nat, add_eq_left le_rfl one_le_aleph0]
    exact aleph0_le_continuum
  apply le_antisymm
  · exact (mk_set_le _).trans_eq hc
  · let f : WithDiscreteTopology ℝ → ThomasPlank := fun x => ThomasPlank.mkNat x 0
    have hf : Function.Injective f := by
      intro x y h
      exact OnePoint.coe_injective (congrArg (fun z : ThomasPlank => z.val.1) h)
    exact (show #(WithDiscreteTopology ℝ) = continuum from
      discreteReals_cardinalityContinuum) ▸ mk_le_of_injective hf

/-- The interlocking interval topology has continuum cardinality. -/
theorem interlockingInterval : CardinalityContinuum InterlockingInterval := by
  apply le_antisymm
  · exact (mk_set_le {x : ℝ | 0 < x ∧ ∀ n : ℤ, x ≠ n}).trans_eq mk_real
  · let f : Ioo (0 : ℝ) 1 → InterlockingInterval := fun x =>
      InterlockingInterval.mk x 0 (by simpa using x.property.1) (by simpa using x.property.2)
    have hf : Function.Injective f := by
      intro x y h
      exact Subtype.ext (congrArg InterlockingInterval.toReal h)
    simpa only [mk_Ioo_real zero_lt_one] using mk_le_of_injective hf

/-- The cone over the lexicographic square has continuum cardinality. -/
theorem coneLexicographicSquare : CardinalityContinuum ConeLexicographicSquare := by
  have : Nonempty (Iio (1 : unitInterval)) := ⟨⟨0, zero_lt_one⟩⟩
  exact ExactCardinalityTransfers.option (ExactCardinalityTransfers.prod_left
    CardinalityBoundCoverage.lexicographicSquare
    ((mk_set_le (Iio (1 : unitInterval))).trans_eq mk_unitInterval))

/-- The line with continuum many origins has continuum cardinality. -/
theorem lineContinuumOrigins : CardinalityContinuum (LineWithOrigins ℝ) := by
  apply le_antisymm
  · have h := mk_le_of_surjective (Quotient.mk_surjective (s := WithOrigins.setoid ℝ 0 ℝ))
    have he : #(Σ _ : ℝ, ℝ) = continuum := by
      rw [mk_congr (Equiv.sigmaEquivProd ℝ ℝ)]
      exact plane
    exact h.trans_eq he
  · simpa only [mk_real] using mk_le_of_injective
      (WithOrigins.chart_injective (X := ℝ) (p := 0) (I := ℝ) 0)

end TopologyByExample.CoordinateCardinalities

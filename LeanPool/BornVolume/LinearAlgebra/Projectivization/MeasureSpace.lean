/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import TauCeti.Topology.Algebra.Projectivization
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable structure on projective space

For `[RCLike K]` and finite-dimensional normed `V`, `ℙ K V` carries the Borel σ-algebra of its
quotient topology from Mathlib.

## Main results

- `Projectivization.instMeasurableSpace`, `Projectivization.instBorelSpace`.
- `Projectivization.measurable_mk'`: the quotient map is measurable.
- `Projectivization.borel_eq_map_mk'`: the Borel σ-algebra on `ℙ K V` is the one coinduced by
  `mk'`.
- `Projectivization.measurable_iff_measurable_comp_mk'`: a function out of `ℙ K V` is
  measurable iff its composition with `mk'` is.
-/

@[expose] public section

open MeasureTheory Topology
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K V : Type*}
variable [RCLike K] [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]

/-- The Borel σ-algebra on `Projectivization K V`, derived from its
quotient topology from Mathlib.

Gated on `[RCLike K]` and finite-dim normed `V` so it does not shadow
the generic `Quotient.instMeasurableSpace` in algebraic-geometry
contexts (where `K` is an abstract field and the analytic structure is
not relevant). -/
instance instMeasurableSpace : MeasurableSpace (ℙ K V) := borel _

/-- `Projectivization K V` is a `BorelSpace`: the installed measurable
space agrees with `borel _` by definition. -/
instance instBorelSpace : BorelSpace (ℙ K V) := ⟨rfl⟩

omit [FiniteDimensional K V] in
/-- The canonical surjection `{v : V // v ≠ 0} → ℙ K V` is measurable.
Follows from continuity (`continuous_mk'`) via
`Continuous.measurable`.

Stated under additional `[MeasurableSpace V] [BorelSpace V]` hypotheses
so the source subtype `{v : V // v ≠ 0}` inherits a Borel `MeasurableSpace`
via `Subtype.borelSpace`. Most callers will supply these (typically via
`borelize V`); the resulting `MeasurableSpace V` agrees with `borel V`. -/
theorem measurable_mk' [MeasurableSpace V] [BorelSpace V] :
    Measurable (mk' K : { v : V // v ≠ 0 } → ℙ K V) :=
  continuous_mk'.measurable

/-! ### Coincidence of Borel and coinduced σ-algebras

The key fact behind `measurable_iff_measurable_comp_mk'`: under `[RCLike K]` +
finite-dim normed `V`, the Borel σ-algebra on `ℙ K V` (the one
installed as `instMeasurableSpace`) coincides with the σ-algebra
obtained by pushing the Borel σ-algebra on `{v : V // v ≠ 0}` along
`mk'`. Mathlib's `Continuous.map_borel_eq` (`Polish.Basic`) discharges
this given `PolishSpace` on the source.

`PolishSpace V` is automatic for finite-dim normed `V` over `[RCLike K]`
(separable + completely metrizable). The subtype `{v : V // v ≠ 0}` is
open in `V` (complement of the closed singleton `{0}`), hence Polish
via `IsOpen.polishSpace`. -/

/-- The Borel σ-algebra on `ℙ K V` coincides with the σ-algebra
coinduced from the Borel σ-algebra on `{v : V // v ≠ 0}` via `mk'`.

It lets `measurable_iff_measurable_comp_mk'` (below) reduce measurability of
a function on `ℙ K V` (against the Borel σ-algebra) to measurability of its
composition with `mk'` (against the Borel σ-algebra on the nonzero subtype).

`V` is Polish under our hypotheses (`ProperSpace V` via
`FiniteDimensional.proper_rclike` gives second-countable + complete +
metrizable, hence Polish via the `Mathlib.Topology.MetricSpace.Polish`
`PolishSpace` instance for separable + completely metrizable). The
nonzero subtype is open in `V`, hence also Polish via
`IsOpen.polishSpace`. -/
theorem borel_eq_map_mk' :
    MeasurableSpace.map
      (mk' K : { v : V // v ≠ 0 } → ℙ K V)
      (borel _) = borel (ℙ K V) := by
  have : ProperSpace V := FiniteDimensional.proper_rclike K V
  have : PolishSpace V := inferInstance
  have : PolishSpace ({ v : V // v ≠ 0 }) :=
    isClosed_singleton.isOpen_compl.polishSpace
  exact continuous_mk'.map_borel_eq Quot.mk_surjective

/-! ### The measurability characterisation -/

/-- A function out of `ℙ K V` is measurable iff its precomposition with
`mk'` is measurable. -/
theorem measurable_iff_measurable_comp_mk' [MeasurableSpace V] [BorelSpace V]
    {α : Type*} [MeasurableSpace α] (g : ℙ K V → α) :
    Measurable g ↔ Measurable (g ∘ (mk' K : _ → ℙ K V)) := by
  refine ⟨fun hg => hg.comp measurable_mk', fun hg => ?_⟩
  intro B hB
  -- Transport along `borel_eq_map_mk'`.
  have : BorelSpace ({ v : V // v ≠ 0 }) := Subtype.borelSpace _
  have h_subtype :
      @MeasurableSet { v : V // v ≠ 0 } (borel _) ((mk' K : _ → ℙ K V) ⁻¹' (g ⁻¹' B)) := by
    rw [← ‹BorelSpace ({ v : V // v ≠ 0 })›.measurable_eq]
    exact hg hB
  have h1 : @MeasurableSet (ℙ K V)
              (MeasurableSpace.map (mk' K : _ → ℙ K V) (borel _))
              (g ⁻¹' B) :=
    MeasurableSpace.map_def.mpr h_subtype
  rwa [borel_eq_map_mk'] at h1

end Projectivization

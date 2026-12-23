/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Definition of the Riesz measure of a superharmonic function

`IsRieszMeasure` describes a measure through the flux identity for smooth tests.

* `IsRieszMeasure Q b u μ` (spec `RieszIdentity`): `u` is finite a.e. on `Q`, `μ` is a regular
  locally finite measure on the subtype `↥Q`, and some weak gradient `G` of the real version of
  `u` in `W^{1,1}_loc(Q)` has a locally integrable flux `b(·, G)` with
  `∫_Q b(x, G) · Dφ dx = ∫_Q φ dμ` for every smooth `φ` with compact support in `Q`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Positive

/-- `μ` is the Riesz measure of `u` for the field `b` in the open `Q` (spec `RieszIdentity`): `u`
is finite a.e. on `Q`, `μ` is a regular locally finite measure on `Q`, and some weak gradient `G`
of `(u x).toReal` in `W^{1,1}_loc(Q)`, with `b(·, G) ∈ L¹_loc(Q)`, satisfies
`∫_Q b(x, G) · Dφ dx = ∫_Q φ dμ` for every smooth `φ` with compact support in `Q`. -/
def IsRieszMeasure {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (u : (Fin n → ℝ) → EReal)
    (μ : Measure Q) : Prop :=
  (∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), u x ≠ ⊥ ∧ u x ≠ ⊤) ∧ μ.Regular ∧
    IsLocallyFiniteMeasure μ ∧ ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      MemSobolevLoc Q 1 le_rfl (fun x => (u x).toReal) G ∧
      MemLpLoc Q 1 le_rfl (fun x => b x (G x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Q : Set (Fin n → ℝ)) →
        ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ y : Q, φ y ∂μ

end PLaplace.Positive

end

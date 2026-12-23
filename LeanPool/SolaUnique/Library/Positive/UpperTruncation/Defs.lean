/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Definition of superharmonic functions

`IsSuperharmonic` specifies lower semicontinuity and comparison with weak solutions.

* `IsSuperharmonic Q p b u` (spec `BSuper`): the field guard (`b` structural on `Q` for some
  `0 < ν`, `0 < Λ`, strictly monotone a.e. on `Q`), `1 < p`, `u: ℝⁿ → EReal` never `⊥` on `Q`,
  lower semicontinuous on `Q`, finite somewhere in each connected component of `Q`, and above
  every continuous weak solution on a compactly contained open `D` that lies below it on `∂D`.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Positive

/-- `u : ℝⁿ → EReal` is `b`-superharmonic in the open `Q` (spec `BSuper`): `1 < p`, `u` never takes
the value `-∞` on `Q`, is lower semicontinuous on `Q`, is finite at some point of each connected
component of `Q`, and satisfies the comparison principle: for every open `D` with compact closure
in `Q` and every `h` continuous on `closure D` that is a weak solution of `-div b(x, Dh) = 0` in
`D` with `h ≤ u` on `∂D`, also `h ≤ u` in `D`. The field guard comes first: `b` is structural on
`Q` for some `0 < ν`, `0 < Λ` and strictly monotone a.e. on `Q`, so the comparison class is never
vacuously empty. -/
def IsSuperharmonic {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (u : (Fin n → ℝ) → EReal) : Prop :=
  (∃ ν Λ : ℝ, 0 < ν ∧ 0 < Λ ∧ StructureOn Q p ν Λ b ∧
    (∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      ξ ≠ η → 0 < dot (b x ξ - b x η) (ξ - η))) ∧
  1 < p ∧ (∀ x ∈ (Q : Set (Fin n → ℝ)), u x ≠ ⊥) ∧
    LowerSemicontinuousOn u (Q : Set (Fin n → ℝ)) ∧
    (∀ x ∈ (Q : Set (Fin n → ℝ)),
      ∃ y ∈ connectedComponentIn (Q : Set (Fin n → ℝ)) x, u y ≠ ⊥ ∧ u y ≠ ⊤) ∧
    ∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure (D : Set (Fin n → ℝ))) →
      closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      ∀ h : (Fin n → ℝ) → ℝ, ContinuousOn h (closure (D : Set (Fin n → ℝ))) →
        (∃ H : (Fin n → ℝ) → (Fin n → ℝ),
          IsSubsolution D p b h H ∧ IsSupersolution D p b h H) →
        (∀ y ∈ frontier (D : Set (Fin n → ℝ)), (h y : EReal) ≤ u y) →
        ∀ y ∈ (D : Set (Fin n → ℝ)), (h y : EReal) ≤ u y

end PLaplace.Positive

end

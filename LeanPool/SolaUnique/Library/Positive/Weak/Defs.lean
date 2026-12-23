/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Definitions for weak sub- and supersolutions

* `StructureOn Q p ν Λ b`: `1 < p`, `b` is Carathéodory on `Q`, and the coercivity and growth
  bounds hold for a.e. `x ∈ Q` and every `ξ`.
* `IsSubsolution Q p b v G`, `IsSupersolution Q p b v G`: `v ∈ W^{1,p}_loc(Q)` with weak gradient
  `G`, and the weak sign of `-div b(x, Dv)` against nonnegative smooth tests with compact support.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Positive

/-- The structural conditions on the field `b` in `Q` with exponent `p` and constants `ν, Λ`:
`b` is Carathéodory on `Q`, and for a.e. `x ∈ Q` and every `ξ`,
`ν |ξ|^p ≤ b(x, ξ) · ξ` and `|b(x, ξ)| ≤ Λ |ξ|^(p-1)` (spec `StructureOn`). -/
def StructureOn {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p ν Λ : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  1 < p ∧ IsCaratheodory Q b ∧
    ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ : Fin n → ℝ,
      ν * len ξ ^ p ≤ dot (b x ξ) ξ ∧ len (b x ξ) ≤ Λ * len ξ ^ (p - 1)

/-- `v` with gradient `G` is a weak subsolution of `-div b(x, Dv) = 0` in `Q`:
`v ∈ W^{1,p}_loc(Q)` with weak gradient `G`, and `∫_Q b(x, G) · Dφ ≤ 0` (an integrable
integrand) for every nonnegative smooth `φ` with compact support in `Q` (spec `Sub`). -/
def IsSubsolution {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (v : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ hp : 1 ≤ p, MemSobolevLoc Q p hp v G ∧
    ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      Integrable (fun x => dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))
          ≤ 0

/-- `v` with gradient `G` is a weak supersolution of `-div b(x, Dv) = 0` in `Q`:
`v ∈ W^{1,p}_loc(Q)` with weak gradient `G`, and `∫_Q b(x, G) · Dφ ≥ 0` (an integrable
integrand) for every nonnegative smooth `φ` with compact support in `Q` (spec `Super`). -/
def IsSupersolution {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (v : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ hp : 1 ≤ p, MemSobolevLoc Q p hp v G ∧
    ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      Integrable (fun x => dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        0 ≤ ∫ x in (Q : Set (Fin n → ℝ)),
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))

end PLaplace.Positive

end

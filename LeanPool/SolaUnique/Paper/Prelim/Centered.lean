/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Prelim: Centered -/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `def:centered`: the centered-field conditions with fixed constants. -/
def SatisfiesCenteredStructure {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (_hp : 2 < p) (_hpn : p < n) (ν Λ : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  IsCaratheodory Q b ∧ 0 < ν ∧ ν ≤ 1 ∧ 1 ≤ Λ ∧
    ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z z₁ z₂ : Fin n → ℝ,
      len (b x z) ≤ Λ * len z ^ (p - 1) ∧
      ν * len (z₁ - z₂) ^ p ≤ dot (b x z₁ - b x z₂) (z₁ - z₂)

/-- `def:centered`: a centered field has one pair of constants for all the
structural inequalities on `Q`. -/
def IsCenteredField {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ ν Λ : ℝ, SatisfiesCenteredStructure Q p hp hpn ν Λ b

/-- `def:centered`: a centered field with recession rate is the pointwise
sum on `Q` of a principal homogeneous field and a Carathéodory error with the Dini rate
`(eq:bAE)`. The centered and principal fields share the structure constants. The witnesses can be
taken with
`ν < Λ` for the frozen `SatisfiesHomogeneity`, since replacing `ν` by `ν / 2` preserves both
monotonicity inequalities. Only values of `ω` on `[1, ∞)` enter. The lower integral uses
`(1, ∞)` since the endpoint has zero Lebesgue measure. -/
def IsCenteredFieldWithRecessionRate {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ),
    SatisfiesCenteredStructure Q p hp hpn ν Λ b ∧
    ∃ (A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ω : ℝ → ℝ),
      (∀ x ∈ (Q : Set (Fin n → ℝ)), ∀ z, b x z = A x z + E x z) ∧
      IsCaratheodory Q A ∧ IsCaratheodory Q E ∧
      SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A ∧
      BddAbove (ω '' Set.Ici 1) ∧ AntitoneOn ω (Set.Ici 1) ∧
      (∀ r : ℝ, 1 ≤ r → 0 ≤ ω r) ∧
      (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, 1 ≤ len z →
        len (E x z) ≤ Λ + len z ^ (p - 1) * ω (len z)) ∧
      ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (ω r ^ conjExponent n p hp hpn / r) < ⊤

/-- `def:centered`: the conjugate of any field is
`b⁻(x, z) = -b(x, -z)`. -/
def conjugateField {n : ℕ} (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) :=
  fun x z => -b x (-z)

end PLaplace.Paper

end

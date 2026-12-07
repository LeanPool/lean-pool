/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179.IntegerBias
public import LeanPool.C179Clock.C179Recovered.C179.RationalRate

/-! # Chart Interfaces

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
open Polynomial
/-- Sufficient field data only, not a conull physical-realization theorem. -/
structure RootChart (a : Cell → ℝ) (q : ℕ) where
  /-- The ambient field containing the local roots and primitive phase. -/
  K : Type
  /-- The field structure on the ambient root field. -/
  [field : Field K]
  /-- The sampled exponential in the root field at each cell. -/
  W : Cell → K
  /-- The candidate primitive phase for the root rotation. -/
  z : K
  prim : IsPrimitiveRoot z q
  /-- The local root data isolating each cell. -/
  localRoot : ∀ i, PrivateRoot W z q i
  irr : ∀ i, Irreducible (X^q-C (localRoot i).rad)
  /-- The realization of the root field in the complex numbers. -/
  embed : K →+* ℂ
  evalW : ∀ i, embed (W i) = ((Real.exp (a i/q) : ℝ) : ℂ)
/-- Field data for independent sign changes of the sampled hyperbolic sine values. -/
structure SignChart (a : Cell → ℝ) (j : ℕ) where
  /-- The field containing the realized sign-chart samples. -/
  K : Type
  /-- The field structure on the ambient sign-chart field. -/
  [field : Field K]
  /-- The subfield fixed by the sign changes. -/
  S : Subfield K
  /-- The sampled hyperbolic cosines in the fixed subfield. -/
  C : Cell → S
  /-- The sampled hyperbolic sines in the ambient field. -/
  J : Cell → K
  moveO : ∀ r, MoveAt S J (outerPiv r)
  moveM : ∀ r, MoveAt S J (middlePiv r)
  /-- The realization of the sign-chart field in the complex numbers. -/
  embed : K →+* ℂ
  evalC : ∀ i, embed (C i) = ((Real.cosh (j*a i) : ℝ) : ℂ)
  evalJ : ∀ i, embed (J i) = ((Real.sinh (j*a i) : ℝ) : ℂ)
theorem rootChart_exclusion {a : Cell → ℝ} {q m : ℕ} (D : RootChart a q)
    (hq : 1 < q) (hm : 0 < m) (cop : m.Coprime q) (ha : StrictMono a) (h τ : ℝ) :
    ¬ fourRowTrace (fun i => Real.cosh (((m:ℝ)/q)*a i+h)) τ := by
  let := D.field
  exact rational_no_trace D.W hq hm cop D.prim D.localRoot D.irr D.embed a ha D.evalW h τ
theorem signChart_elimination {a : Cell → ℝ} {j : ℕ} (D : SignChart a j)
    (hj : 0 < j) (ha : StrictMono a) (nonneg : ∀ i, 0 ≤ a i) (h τ : ℝ)
    (fit : fourRowTrace (fun i => Real.cosh (j * a i + h)) τ) : h=0 := by
  let := D.field
  exact zero_bias j hj a ha nonneg D.S D.C D.J D.moveO D.moveM D.embed D.evalC D.evalJ h τ fit
end C179

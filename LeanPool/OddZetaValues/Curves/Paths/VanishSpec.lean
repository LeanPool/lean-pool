/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Curves.AlgebraDefs
public import LeanPool.OddZetaValues.Geo.An.SolAff
public import LeanPool.OddZetaValues.Geo.Betti.Wrapper

/-! # Vanishing of higher Betti cohomology of smooth affine curves (target) -/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Curves

open Betti Cell

/-- The compatibility conditions on the `Curves` data given by `cohom`. -/
class CurveVanish : Prop where
  cohom {k : Type} [Field k] (s : k →+* ℂ)
    (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A]
    (R : Type) [AddCommGroup R] {i : ℤ} (hi : 1 < i) :
    Subsingleton (Betti.cohom R (Sol s A) i)

namespace CurveVanish

variable (curveVanish : CurveVanish) {k : Type} [Field k] (s : k →+* ℂ)
    (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A]
    (R : Type)

include curveVanish in
lemma aff [AddCommGroup R] {i : ℤ} (hi : 1 < i) :
    Subsingleton (Betti.cohom R ((SFT.aff k A).pt (Sp.pt s)) i) := by
  let := curveVanish.cohom s A R hi
  exact (Betti.pull_qiso_equiv (A := R) (Sol.affPtHomeo s A).toHomotopyEquiv i).1.subsingleton

include curveVanish in
lemma single [Ring R] {i : ℤ} (hi : 1 < i) :
    Subsingleton ((Cell.single (SFT.aff k A)).HB (Sp.pt s) R i) :=
  let := aff curveVanish s A R hi
  (singleB ..).injective.subsingleton

end CurveVanish
end OAI.NumberTheory.Transcendence.Curves

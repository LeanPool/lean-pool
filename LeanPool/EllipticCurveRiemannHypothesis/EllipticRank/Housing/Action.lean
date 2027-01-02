/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Ops
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Hom

/-! # Actions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.HX
variable {G : Scale} {kx : Sig G} {C : HX G kx}

/-- Scalar/gate action by legal HX arrows.
Maps are total, used at admissible operations. -/
structure Action (e : ★(Env)) (S : ★(Stock e.d)) (V : C.Obj) where
  /-- The endomorphism of `V` attached to each element of `S.Scalar`. -/
  scalar : ★(S.Scalar) → (V ⟶ₕ V)
  /-- The endomorphism of `V` attached to each element of `S.Table`. -/
  gate : ★(S.Table) → (V ⟶ₕ V)
  legal_scalar : Legal scalar
  legal_gate : Legal gate
  identity : scalar ★(S.identity) = HX.Hom.id V
  mul {a b : ★(S.Scalar)} : ★(Scalar S a) → ★(Scalar S b) →
    scalar ★(S.mul a b) = (scalar a).comp (scalar b)
  add_scalar {a b : ★(S.Scalar)} : ★(Scalar S a) → ★(Scalar S b) → ★(Scalar S (a+b)) →
    scalar ★(a+b) = scalar a + scalar b
  add_gate {a b : ★(S.Table)} : ★(Gate S a) → ★(Gate S b) → ★(Gate S (a+b)) →
    gate ★(a+b) = gate a + gate b
  post {u : ★(S.Scalar)} {a : ★(S.Table)} : ★(Scalar S u) → ★(Gate S a) →
    gate ★(S.post u a) = (scalar u).comp (gate a)
  pre {a : ★(S.Table)} {u : ★(S.Scalar)} : ★(Gate S a) → ★(Scalar S u) →
    gate ★(S.pre a u) = (gate a).comp (scalar u)
  missing {a : ★(S.Table)} : ★(Gate S a) → ★(Missing e S a) → gate a = 0
  square {a b c d : ★(S.Table)} :
    ★(Gate S a) → ★(Gate S b) → ★(Gate S c) → ★(Gate S d) →
    ★(Square e S a b c d) → (gate a).comp (gate b) = (gate c).comp (gate d)

attribute [legal] Action.legal_scalar Action.legal_gate

end OAI.NumberTheory.EllipticRank.Housing

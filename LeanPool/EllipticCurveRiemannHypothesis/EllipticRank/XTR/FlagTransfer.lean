/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Bad
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Flag

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA HX HX.Obj Growth

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {G' : Scale} {κ' : HX.Sig G'} {C' : HX G' κ'} {V' : C'.Obj}
variable {I : Type}

def lit (X : I → V.Flag) (a : I × ℝˢ) := (X a.1).cut a.2

def litLen (X : I → V.Flag) (a : I × ℝˢ) := (lit X a).dim / V.dim

def litBad (X : I → V.Flag) (a a' b b' c : I × ℝˢ) :=
  bad (lit X a) (lit X a') (lit X b) (lit X b') (lit X c) / V.dim

/-- One-sided length control with cost factor `L`. And: any `bad`
test that vanishes on source also vanishes on target. Through `T`,
lengths normalized. This local guarantee suffices for transporting the
wave computations — see `Lab/Lift`. -/
structure FlagTransfer (T : Scale) (L : ℝˢ) (X : I → V.Flag) (Y : I → V'.Flag) : Prop where
  len (a) : (litLen Y a).val ≤ₐ[T.v] L * (litLen X a).val
  good (a a' b b' c) :
    T.Tiny (litBad X a a' b b' c).val → T.Tiny (litBad Y a a' b b' c).val

end OAI.NumberTheory.RankCircuits.XTR

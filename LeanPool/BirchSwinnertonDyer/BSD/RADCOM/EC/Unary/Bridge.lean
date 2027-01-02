/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofCover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofStable
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Rank
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.DivisionProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR

/-! Bridge jet inputs. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open AG

instance unaryStableInput : UnaryStableInput where
  eval {_ _} _ _ {_ _ _} h _ {_} _ hι x hi hx := h.eval_bijective x hi hι.symm hx

instance unaryDivide : UnaryDivide where
  divide {E F} _ _ {L s} hs {ι} _ x hi hx := by
    simpa using Curve.divide_many_field (fun i => (x i).toProj)
      ((E.project F).injective.comp hi) (fun _ => 1) Finset.univ hs
      (fun i _ => (Curve.van_one_iff_eval _ hs).mpr (hx i))

end OAI.NumberTheory.BSD.RADCOM

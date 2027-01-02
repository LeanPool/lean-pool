/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Prism.Sale.Routes
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Prism.Sale.Laws
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Scored
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Width.Basic

/-! # Proof of the sale results -/

namespace OAI.NumberTheory.HeckeWeil.Prism.SaleProof

open T

public instance : SaleAPI where
  rules P := {
    sale_finite := sale_finite P
    sale_bot := sale_bot P
    sale_one := sale_one P
    sale_shift := sale_shift P
    sale_mul := sale_mul P
    sale_prod := sale_prod P
    sale_atom := sale_atom P
    sale_match := sale_match P
    sale_push := sale_push P
    sale_face := sale_face P
    sale_cut := sale_cut P
    sale_sum_le := sale_sum_le P
    sale_chord := sale_chord P
  }

end OAI.NumberTheory.HeckeWeil.Prism.SaleProof

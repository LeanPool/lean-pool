/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Spec
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Induction
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Barrier
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Stamp
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Diag.Close
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Result
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Geo.Strategy
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Deploy.Result
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Euc.Orientation
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Euc.MeshProof
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Radix.Proof
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Box
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Assemble

/-! # Assembly of the flats proof -/

namespace OAI.NumberTheory.HeckeWeil.Flats

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

public instance api : API := by
  let := Laws.hwAssembled
  let := Speed.Box.boxAPI
  let := Speed.Assemble.speedAPI
  exact inductionAPI

end OAI.NumberTheory.HeckeWeil.Flats

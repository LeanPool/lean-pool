/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.FeedbackAPI
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Iteration
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Finale
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Deploy.Result
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Geo.Strategy
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Stamp

/-! # Resulting statement of the compression argument -/

public section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

instance : FeedbackAPI where
  feedback k _ fail :=
    ((Tune.compressed k fail).and (Scale.DeployAPI.large k)).mono
      fun _ _ h => feedback h.1 h.2

end OAI.NumberTheory.HeckeWeil.Flats.Press

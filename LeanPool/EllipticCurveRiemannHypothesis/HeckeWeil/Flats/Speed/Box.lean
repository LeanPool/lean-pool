/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.BoxSpec
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.StampSpec
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Box.Transfer
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Box.Price
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Box.Machine
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Euc.Orientation
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Radix.Pair
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Stamp

/-!
# Box assembly
-/

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box

-- Large nested data types

open scoped Classical in
private theorem boxed {c : Scale} (g : Data c) : Boxed c := by
  refine ⟨g.layout, fun f => ⟨?_⟩⟩
  exact {
    coeff := g.coeff f
    total := g.total f
    balance := g.balance f
    price := g.price f
    bank := { α := g.Guess f }
    small := g.small f
    run := g.run f
    gates := g.gates f
    spec := g.spec f
    visited := g.visited f
  }

open scoped Classical in
public instance boxAPI : BoxAPI where
  boxes _ hk fail :=
    (data_large (by omega) fail).mono fun _ _ ⟨g⟩ => boxed g

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box

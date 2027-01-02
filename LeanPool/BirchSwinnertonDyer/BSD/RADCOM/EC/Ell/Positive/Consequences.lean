/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Space
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Ample
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Positive
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.PositiveProof

/-! # Consequences of `ThetaPositive` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG

variable (E : Curve) (A : Type) [CommRing A]

theorem theta_polar : (E.theta A).Polar :=
  ⟨E.ampleCover A, 1, fun n hn => ThetaPositive.positive E A n hn⟩

theorem theta_acyclic : (E.theta A).Acyclic := by
  simpa only [one_smul] using (ThetaPositive.positive E A 1 (by decide)).1

instance : (E.X A).Projective := (E.theta_polar A).projective

end OAI.NumberTheory.BSD.RADCOM.Curve

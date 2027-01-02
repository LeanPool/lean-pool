/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Search.Gauss
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.Push
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Arith
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.M.Gauss.Mills

/-! # Canonical lifts of flag maps -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.M.Gauss

/-- Transport to canonical flags. -/
def canonLift {X Y : Type 1} [Flags X] [Flags Y] (G : X → Y)
    (f : F (Obj X)) : F (Obj Y) :=
  canonical (G ((canonicalEquiv X).symm f))

lemma canonLift_canonical {X Y : Type 1} [Flags X] [Flags Y] (G : X → Y)
    (f : X) : canonLift G (canonical f) = canonical (G f) := by
  change canonical (G ((canonicalEquiv X).symm ((canonicalEquiv X) f))) = _
  rw [OrderIso.symm_apply_apply]

/-- The part of the Gaussian lift used in `Found`, for one component. -/
structure IsLink {I : Type} {w : I → ℝ} (A B : Arith.{1} w) (G : A.X → B.X) : Prop where
  gauss : IsGauss (canonLift G)
  solar_dist (v) (x y) : dist (B.R v (G x)) (B.R v (G y)) = dist (A.R v x) (A.R v y)
  spike {x : A.X} (hx : 0 < size x) (z : ℝ) :
    B.ht (cut (G x) (z * size x)) = ↑(dens z / size x : ℝ) * A.h x

end OAI.NumberTheory.BSD.RADCOM.Find

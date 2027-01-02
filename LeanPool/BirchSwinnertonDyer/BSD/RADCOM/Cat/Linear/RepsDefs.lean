/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.LinkDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Tower
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.ScalarReps
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Scalar extensions in ultraproducts

Compatibility of a linear structure on the target of a cone with
representatives for the extension field.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.ScalarReps
open Sheet

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length] {D : Sheet}
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Compatibility of scalar representatives with the cone map: scalar actions on sources are carried
to scalar actions on the target. -/
structure Compatible (R : ScalarReps U k K) (F : (UP U C).Map D)
    [∀ i, (C i).Linear k] [D.Linear K] : Prop where
  sca (l : F.UPLink) (a : K) :
    l.Arr l (fun i => (l.src i).sca (R.rep a i)) (l.tgt.sca a)

end OAI.NumberTheory.BSD.RADCOM.ScalarReps

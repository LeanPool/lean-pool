/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.LimitHere
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.HereComp
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Diag
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.DiagPlace
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Diagonal respects rational places -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter

variable {ι : Type*} [Small.{1} ι]
variable {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Here]
variable {V Z : Coh} [V.Here] [Z.Here]
variable {L : Ultra U W V} [L.BundleLaws] [L.FractionLaws] [L.CutLaws] [L.Here]
variable {F : ∀ i, Z.Strong (W i)}

lemma Diag.here (D : L.Diag F) (h : ∀ᶠ i in U, (F i).Here) : D.Here where
  places r := D.specPlaces (L.place r) (h.mono fun i _ => (F i).place r)

instance (D : L.Diag F) [∀ i, (F i).Here] : D.Here :=
  D.here (Eventually.of_forall fun _ => inferInstance)

example {L : Ultra U (fun _ => Z) V} [L.BundleLaws] [L.FractionLaws] [L.CutLaws] [L.Here]
    (D : L.Const) : D.Here := inferInstance

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra

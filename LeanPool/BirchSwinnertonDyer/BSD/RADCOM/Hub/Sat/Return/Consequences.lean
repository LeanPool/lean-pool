/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.ReturnTheory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Trim.API
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.LinkCut
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Return
import all LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Return
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Assembly
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.DiagProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.ConstSpect

/-! # Consequences of `ConstSpect` -/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology
open Cardinal hiding mk

universe u

variable {k : Cardinal.{1}} {W V : Coh} [W.Core] [V.Core]

section weight

variable {ι : Type u} [Small.{0} ι] {U : Ultrafilter ι}

variable [Small.{1} ι]
variable (L : Limit U (fun _ => W) V)

include L
omit [W.Core] [V.Core]
end weight

public instance provideReturnTheory [ConstSpect.{u}]
: ReturnTheory.{u} where
  returns L D := const_returns.{u} L D
  complete W _ _ := by
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
    obtain ⟨V,_,L⟩ := Limit.Theory.exists_limit U (fun _ => W)
    obtain ⟨L⟩ := L
    have := L.formComplete
    have := L.torComplete
    have r := const_returns L L.const
    exact ⟨rfc r, rtc r⟩

end OAI.NumberTheory.BSD.RADCOM.Coh

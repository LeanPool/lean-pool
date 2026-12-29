/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.NTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.ReturnTheory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.DiagNeutral
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Neutral
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Ret
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Assembly
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.DiagProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Return
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.ReturnTheory.Consequences

/-!
# Saturation on the neutral category

Use the return for the diagonal extension. Compose neutral ultralimit
and neutral-category return. Both have monoidal comparison isomorphisms
on the way up; pasting gives a comparison with the strict roundtrip
functor. Then strictify the square, so the return is exactly the
roundtrip on constants.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Map Filter

public instance nSatTheory
:
    NSatTheory where
  sat W := by
    intro _ _
    constructor
    intro ι U _ Z _
    obtain ⟨V, _, L⟩ := Limit.Theory.exists_limit U (fun _ => W)
    obtain ⟨L⟩ := L
    let D := L.const
    have pin : ∀ᶠ F in W.near, ∀ a : Z, F.n.arr a = a.val :=
      W.near_forall (fun a => W.near_n_arr a)
    obtain ⟨T, _, _, _, r, fix⟩ := ReturnTheory.returns L D pin
    let η : ((r.n.comp L.neutral).comp (UP.diag U W.N)).MonIso r.roundtrip.n :=
      ((MonIso.assoc _ _ _).trans (D.nConstIso.post r.n)).trans r.nRoundtrip
    obtain ⟨ret,hret⟩ := ret_of_iso _ _ _ η.toTrans η.isIso η.monoidal
    exact ⟨ret, fun a ha => hret a (fix ⟨a, ha⟩)⟩

end OAI.NumberTheory.BSD.RADCOM.Coh

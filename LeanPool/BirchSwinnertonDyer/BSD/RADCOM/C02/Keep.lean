/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepKeep
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepCatService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralLinear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Extras
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Maps.Quasi
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length.Map
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepMap

/-!
# Proof of separating-test preservation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open Sheet Filter

universe u

instance keep : Keep where
  strong F _ h r d := Transfer.map F.n ⟨inferInstance⟩ ⟨inferInstance⟩ (h r d)

private lemma quasi {C D : Sheet} [C.Length] [D.Length] [D.Ab] (F : C.Map D)
    [F.Total] [F.PP] [F.IsEquiv] [F.LengthPreserving] :
    F.quasi.LengthPreserving := by
  refine .of_rk fun X _ => ?_
  rw [← F.rk_ob (by simp)]
  have e := (F.isIso_quasiTarget X (by simp)).rk_eq
  rw [Map.Trans.src_app,Map.Trans.tgt_app] at e
  exact e

instance keepLimit [UPTransfer.{u}] : LimitKeep.{u} where
  limitTrim := by
    intro ι _ U _ W _ _ _ _ _ _ _ _ _ L F _ _ h r d
    have := quasi F.n
    apply Transfer.map (F.n.quasi.comp L.neutral) ⟨inferInstance⟩ ⟨inferInstance⟩
    exact UPTransfer.up U (fun i => (W i).N) (fun _ => ⟨inferInstance⟩)
      (h.mono fun _ t => t r d) ⟨inferInstance⟩

end OAI.NumberTheory.BSD.RADCOM.Sep

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Catalytic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Ultra
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.MapDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.CatalyticUP
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.CatalyticMap
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Diag
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Catalyst assembly -/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
variable {W V D : Coh} [W.Strict] [V.Strict] [W.Scaled]

public theorem Ultra.catalytic (L : Ultra U (fun _ => V) D) (F : W.Map V) :
    D.G.Catalytic := by
  apply L.g.catalytic
  apply UP.catalytic
  obtain ⟨A, _, _, _, _, h, _⟩ := Scaled.exists_scale (W := W) (1/2) (by norm_num)
  refine ⟨(UP.diag U V.G).ob (F.g.ob (W.η.ob A)), ?_⟩
  rw [Sheet.Map.rk_ob, F.rk, ← Coh.r, h]
  · norm_num
  · exact Sheet.Map.dom_all _ _

end OAI.NumberTheory.BSD.RADCOM.Coh

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Outer
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.GeomWall
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.MixOutput
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.RealExtend
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Extend
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.PaddedBasic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Agree
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.PaddedMap
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.Iterate
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Proof of the preparation step for coupling -/

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

public instance preparation : Preparation where
  prepare := by
    intro T _ _ C _ _ _ _ _ _ _ _ _ Y pool hy tri k c hc
    have sub (b) : side k b pool ⊆ pool := fun _ h ↦ h.1
    obtain ⟨U, _, P, mark, right⟩ := Geom.exists_marked T (hy.mono (sub true))
      (fun i hi ↦ hc i hi.1 hi.2)
    let M : Mix T (UPow U C) k pool := {
      L := ⟨_, (hy.mono (sub false)).map (UP.diag U C) (UP.injective_diag_ob ..)⟩
      P := P
      marked := mark
    }
    have both := M.triangles ((tri.mono (sub false)).map _) right
    obtain ⟨V, h, ag⟩ := realExtend M.two U
    have triangles : TensorTriangles V.toTensorWalls k pool :=
      fun b ↦ (ag.mono (sub b)).triangle ((both b).map _)
    obtain ⟨G⟩ := Iteration.exists_flatten C U (fun _ ↦ U)
    refine ⟨G.W, G.free, V.map G.F, h.map G.F G.injective, triangles.map G.F, ?_⟩
    rw [← G.diag_tensorWalls]
    exact ((ag.mono (sub false)).trans (M.agree_false.map _)).map G.F

end OAI.NumberTheory.BSD.RADCOM.C05

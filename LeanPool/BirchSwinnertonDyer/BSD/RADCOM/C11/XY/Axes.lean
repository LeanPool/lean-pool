/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Probe

/-! Axis syntax. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open CategoryTheory AG AG.Space C11EC

/-- The `i`-th standard basis vector of binary integer vectors. -/
abbrev dir (i : Fin 2) : BVec := Pi.single i 1
/-- The point of the two-torus with value `t` on the other axis and 0 on axis `i`. -/
def anchor (i : Fin 2) (t : Γ) : Tor2 := fun j => if i = j then 0 else t

lemma dir_prim (i : Fin 2) : IsCoprime (dir i 0) (dir i 1) := by
  refine ⟨1,1,?_⟩
  fin_cases i <;> simp [dir]

lemma hor (t r : Γ) : pathT (anchor 0 t) (dir 0) r = ![r,t] := by
  funext i; fin_cases i <;> simp [dir,pathT,anchor]

lemma vert (t r : Γ) : pathT (anchor 1 t) (dir 1) r = ![t,r] := by
  funext i; fin_cases i <;> simp [dir,pathT,anchor]

lemma along (i : Fin 2) (t : Γ) :
    path (anchor i t) (dir i) ≫ axis i = 𝟙 _ := by
  rw [path_axis]
  simp [anchor,dir,stepM]

lemma across {i j : Fin 2} (h : j ≠ i) (t : Γ) :
    path (anchor i t) (dir i) ≫ axis j = tor t := by
  rw [path_axis]
  simp [anchor,dir,h,h.symm,stepM]

end OAI.NumberTheory.BSD.RADCOM.C11.XY

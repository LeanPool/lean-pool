/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Cfg
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.QMat.Defs

/-! Probe vector of configurations on a finite family. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Cfg

variable {G : QGroup} {ι : Type*} {C : Type}

/-- The vertical configurations with directions `x i` and translation `1`. -/
def allV (x : QCol C) : C → Cfg G ι := fun i => .V (x i ()) 1
/-- The horizontal configurations with directions `x i`. -/
def allH (x : QCol C) : C → Cfg G ι := fun i => .H (x i ())

theorem isV_allV (x : QCol C) (i : C) :
    (allV (G := G) (ι := ι) x i).IsV := trivial

theorem isH_allH (x : QCol C) (i : C) :
    (allH (G := G) (ι := ι) x i).IsH := trivial

variable [Finite C] (U : Ultrafilter ι)

/-- Effective probe vector. -/
def probe (c : C → Cfg G ι) : QCol C :=
  .ofMatrix (.of fun i _ => (c i).value U)

@[simp] theorem probe_apply (c : C → Cfg G ι) (i j) :
    probe U c i j = (c i).value U := rfl

@[simp] theorem probe_zero : probe U (0 : C → Cfg G ι) = 0 := by
  refine QMat.ext fun i j => ?_
  rfl

@[simp] theorem probe_allV (x : QCol C) :
    probe U (allV (G := G) x) = x := by
  refine QMat.ext fun i j => ?_
  exact value_V_one U _

@[simp] theorem probe_allH (x : QCol C) :
    probe U (allH (G := G) x) = x := by
  refine QMat.ext fun i j => ?_
  rfl

end OAI.NumberTheory.BSD.RADCOM.C10.Cfg

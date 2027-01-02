/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Zonal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Back.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Back.Kit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Back.Defs.Consequences

/-! # Back-of-sheet sector projector -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Zonal] {r : RP}

/-- Sector projector on local dual objects. -/
def bpjt (S : Zone r) (A : W.C.Back.Ob) : W.C.Back.Arr :=
  (W.project S A.front).back

@[simp] theorem front_bpjt (S : Zone r) (A) :
    (W.bpjt S A).front = W.project S A.front := Arr.front_back _

theorem bpjt_back (S : Zone r) (A) :
    W.bpjt S A.back = (W.project S A).back := by
  rw [bpjt, Ob.front_back]

@[simp] theorem src_bpjt (S : Zone r) (A) : (W.bpjt S A).src = A := by simp [bpjt]

@[simp] theorem tgt_bpjt (S : Zone r) (A) : (W.bpjt S A).tgt = A := by simp [bpjt]

theorem bpjt_on (S : Zone r) (A) : W.bpjt S A :ₒ A ⟶ A :=
  ⟨W.src_bpjt S A, W.tgt_bpjt S A⟩

end OAI.NumberTheory.BSD.RADCOM.Coh

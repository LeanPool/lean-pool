/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Peer32Linear
public import LeanPool.ShortBinaryCodes.Peer32Action

/-! The intrinsic core of a code and transport by coordinate permutations. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32 Group32 Sharp32
noncomputable section

open scoped Classical in
/-- The words on which every automorphism squaring to the identity acts
by either identity or complementation. -/
def Core (D : Space 32) : Set W :=
  {w | w ∈ D ∧ ∀ p ∈ isometries D, p*p = 1 →
    (fun i => w (p i)) = w ∨ (fun i => w (p i)) = w + ones}

/-- The affine Boolean functions in the standard binary labelling of the positions. -/
def flat : Set W := {w | ∀ x y : Fin 32, w (x ^^^ y) = w x + w y + w 0}

variable {D E : Space 32} {p : P}

open scoped Classical in
private theorem transport (h : Carries D E p) {w : W} (hw : w ∈ Core D) :
    (fun i => w (p i)) ∈ Core E := by
  refine ⟨(h w).mp hw.1,?_⟩
  intro q hq hq2
  have hp : p * q * p⁻¹ ∈ isometries D := (h.trans hq).trans h.symm
  have sq : p * q * p⁻¹ * (p * q * p⁻¹) = 1 := by
    rw [mul_assoc,← mul_assoc p⁻¹,← mul_assoc p⁻¹,inv_mul_cancel,one_mul,
      ← mul_assoc, mul_assoc p q, hq2,mul_one,mul_inv_cancel]
  have eq (i : I) : (p * q * p⁻¹) (p i) = p (q i) := by
    change p (q (p.symm (p i))) = _
    rw [p.symm_apply_apply]
  rcases hw.2 _ hp sq with hu|hu
  · left
    exact funext fun i => (congrArg w (eq i).symm).trans (congrFun hu (p i))
  · right
    exact funext fun i => (congrArg w (eq i).symm).trans (congrFun hu (p i))

open scoped Classical in
theorem core_move (h : Carries D E p) (w : W) :
    w ∈ Core D ↔ (fun i => w (p i)) ∈ Core E := by
  refine ⟨transport h, fun hw => ?_⟩
  have hh : (fun i => w (p (p.symm i))) ∈ Core D := transport h.symm hw
  simpa only [Equiv.apply_symm_apply] using hh

end
end LeanPool.ShortBinaryCodes.General.Peer32

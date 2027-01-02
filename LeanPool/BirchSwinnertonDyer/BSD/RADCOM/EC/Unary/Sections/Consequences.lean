/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Sections
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR

/-! # Consequences of `Unary` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG Module

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]

open Line.HasDiv

namespace AG.Line.HasDiv

variable {L : Line (E.X F)} {d e : ℤ} {a b : E.Point F}
  (h : L.HasDiv d a)

include h

lemma unique (h' : L.HasDiv e b) : d = e ∧ a = b := Unary.unique h h'

lemma pic_eq_iff {M : Line (E.X F)} (h' : M.HasDiv e b) :
    L.pic = M.pic ↔ d = e ∧ a = b :=
  ⟨fun p => unique (h.of_pic_eq p) h', by rintro ⟨rfl,rfl⟩; exact pic_eq h h'⟩

lemma pic_eq_zero_iff : L.pic = 0 ↔ d = 0 ∧ a = 0 := by
  simpa using pic_eq_iff h zero

lemma finite : Module.Finite F L.sects := (Unary.sections h).1

lemma finrank_sects : finrank F L.sects = h0 d a := (Unary.sections h).2

lemma finrank_pos (hd : 0 < d) : finrank F L.sects = d.toNat := by
  simp [finrank_sects h, h0, hd.ne']

lemma finrank_pos' (hd : 0 < d) : (finrank F L.sects : ℤ) = d := by
  rw [finrank_pos h hd, Int.toNat_of_nonneg hd.le]

lemma subsingleton_neg (hd : d < 0) : Subsingleton L.sects := by
  have := finite h
  apply (finrank_zero_iff (R := F)).mp
  simp [finrank_sects h, h0, hd.ne, Int.toNat_of_nonpos hd.le]

lemma subsingleton_ne (hd : d = 0) (ha : a ≠ 0) : Subsingleton L.sects := by
  have := finite h
  apply (finrank_zero_iff (R := F)).mp
  simp [finrank_sects h, h0, hd, ha]

end AG.Line.HasDiv
end OAI.NumberTheory.BSD.RADCOM

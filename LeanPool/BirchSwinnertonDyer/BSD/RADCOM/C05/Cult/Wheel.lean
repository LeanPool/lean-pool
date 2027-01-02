/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.Term
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length

/-! # Wheel parameters and kits -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

/-- Wheel parameters. -/
structure Wheel where
  /-- The axis index of the wheel. -/
  e : ℕ
  /-- The number of read operators of the wheel, greater than one. -/
  N : ℕ
  gt : 1 < N

variable {T : Tower} {C : Sheet}

/-- Lattice for terms on a carrier. -/
abbrev Slots [C.Tensor] (W : World T C) (c : Carrier C) :=
  Set.Iic (c.full W)

namespace Wheel

variable (w : Wheel)

/-- The reciprocal `1 / N` of the wheel size. -/
def H : ℝ := (w.N : ℝ)⁻¹

/-- The number `H / (N - 1)`. -/
def d : ℝ := w.H / ((w.N : ℝ) - 1)

/-- The rank-one width given by the unit column of axis `w.e`. -/
def axis : HMat ℕ := (QMat.unitCol w.e).cov

/-- The width `H` times the axis width. -/
def gap : HMat ℕ := w.H • w.axis

theorem one_lt : 1 < (w.N : ℝ) := by exact_mod_cast w.gt

theorem pos : 0 < (w.N : ℝ) := one_pos.trans w.one_lt

theorem H_pos : 0 < w.H := inv_pos_of_pos w.pos

theorem d_pos : 0 < w.d := div_pos w.H_pos (sub_pos.mpr w.one_lt)

theorem d_mul : w.d * ((w.N : ℝ) - 1) = w.H :=
  div_mul_cancel₀ _ (sub_pos.mpr w.one_lt).ne'

open OAI.NumberTheory.HeckeWeil.AR

variable [C.Tensor] [C.Length]

/-- Pair of centers related by the wheel. -/
structure Active (W : World T C) (s : Finset ℕ) (c : Carrier C) (A B : HMat ℕ) : Prop where
  mem : w.e ∈ s
  carrier : c.Valid W s
  valid : W.Valid s A
  width : B = A + w.gap
  positive (a) : 0 < ((c.lane a).X W s ∅ A).rk
  growth (a) : w.N * ((c.lane a).X W s ∅ A).rk ≤ ((c.lane a).X W s ∅ B).rk

/-- Send and read operators on slots for a wheel, with monotonicity, preservation of terms and
length identities. -/
structure Kit (W : World T C) (c : Carrier C) where
  /-- The send operator on slots for the wheel. -/
  send : Slots W c → Slots W c
  /-- The family of read operators on slots, indexed by `Fin w.N`. -/
  read : Fin w.N → Slots W c → Slots W c
  mono : Monotone send
  term_send {s} : w.e ∈ s → ∀ {U : Slots W c}, Term W s c U.val → Term W s c (send U).val
  term_read {s} (k) : w.e ∈ s → ∀ {U : Slots W c}, Term W s c U.val →
    Term W s c (read k U).val

  send_len {s A B} : w.Active W s c A B → ∀ U,
    len ((send U).val s ∅ B) = w.N * len (U.val s ∅ A)
  send_le {s A B} : w.Active W s c A B → ∀ {U : Slots W c}, Term W s c U.val →
    (send U).val s ∅ B ≤ U.val s ∅ B
  read_len {s A B} : w.Active W s c A B → ∀ U, ∃ k,
    len ((send ⊤ ⊓ U).val s ∅ B) ≤ w.N * len ((read k U).val s ∅ A)
  split {s} : w.e ∈ W.pool → w.e ∉ s →
    ∀ {A₀}, W.Valid s A₀ → (∀ a, 0 < ((c.lane a).X W s ∅ A₀).rk) →
    ∀ {b}, 0 < b → b ≤ w.d → ∀ {A}, A = A₀ + b • w.axis →
    ∀ {U : Slots W c}, Term W s c U.val → ∀ k,
    (read k U).val (insert w.e s) ∅ A = U.val (insert w.e s) ∅ A

end Wheel
end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

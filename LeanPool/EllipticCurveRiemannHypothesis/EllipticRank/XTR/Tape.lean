/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HPerm
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.HMeasure

/-! # Tapes and finite sets of coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR
open NSA

/-- The internal type `fixed Bool` of bits. -/
abbrev Bit := fixed Bool
/-- Bit packet (one tape letter). -/
abbrev Packet (U : Obj.{0}) := U ⟶ᵢ Bit
/-- The type `R ⟶ᵢ Packet U` of tapes, a packet over `U` for each row in `R`. -/
abbrev Tape (U R : Obj.{0}) := R ⟶ᵢ Packet U
/-- List of packets each decorated with one inert bit. -/
abbrev Lane (I : Obj.{0}) (n : ℕˢ) := HFin n ⟶ᵢ (Packet I ×ᵢ Bit)
/-- Recoding menu to test. -/
abbrev Menu (U : Obj.{0}) := HFinset (HPerm (Packet U))

variable {U : Obj.{0}}

/-- Reindex a packet; bit at u moves to g u. -/
@[internal] def sew (g : HPerm U) : HPerm (Packet U) :=
  ★(Equiv.arrowCongr g (Equiv.refl _))

/-- Apply recoding throughout. -/
@[internal] def align {R : Obj.{0}} (g : HPerm (Packet U)) : HPerm (Tape U R) :=
  ★(Equiv.arrowCongr (Equiv.refl _) g)

/-- Per-item simultaneous recoding; inert bit untouched. -/
@[internal] def relay {n} (g : HPerm (Packet U)) : HPerm (Lane U n) :=
  ★(Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr g (Equiv.refl _)))

/-- Stabilizes partition by reading bit set s. -/
def Preserves (g : HPerm (Packet U)) (s : HFinset U) : Prop :=
  ∀ x y, (∀ u ∈ s, g x u = g y u) ↔ (∀ u ∈ s, x u = y u)

/-- Acts on reading or the complement, possibly controlled by reading. -/
def Pure (g : HPerm (Packet U)) (s : HFinset U) : Prop :=
  Preserves g s ∧
    ((∀ x u, u ∈ s → g x u = x u) ∨ (∀ x u, u ∉ s → g x u = x u))

/-- The internal image of the finite set `s` under the permutation `g`. -/
@[internal] def himage (g : HPerm U) (s : HFinset U) : HFinset U :=
  ★(s.map g.toEmbedding)

/-- The internal complement of the finite set `s` in the finite type `U`. -/
@[internal] def oppSet [h : HFinite U] (s : HFinset U) : HFinset U :=
  ★(letI : Finite U := h; ((s : Set U)ᶜ).toFinite.toFinset)

instance packet_nonempty : Nonempty (Packet U) := by standardize; infer_instance
instance tape_nonempty (R) : Nonempty (Tape U R) := by standardize; infer_instance
instance lane_nonempty (n) : Nonempty (Lane U n) := by standardize; infer_instance

end OAI.NumberTheory.RankCircuits.XTR

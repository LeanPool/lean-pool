/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.PassageFare
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Motorway
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Pilots, high automorphisms and insertions of packets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck

variable {g : Scale} {z : Archive} {s : Slot}

/-- Main-width action. -/
def atSlot (s : Slot) (U : z.main.branch) : (z.stageView s).Aut :=
  (z.stageView s).act (z.main.pilot s U)

/-- Send from low side. -/
def inbound (s : Slot) (U : z.main.branch) : (z.Pool s).Aut :=
  z.poolDrive s (Cab.branch U)

/-- Send from high side. -/
def outbound (s : Slot) (U : z.main.branch) : (z.Pool s).Aut :=
  z.poolDrive s (Cab.branch U).hiToLo

@[legal] theorem legal_atSlot : Legal (atSlot (z:=z)) := by unfold atSlot; legal
@[legal] theorem legal_inbound : Legal (inbound (z:=z)) := by unfold inbound; legal
@[legal] theorem legal_outbound : Legal (outbound (z:=z)) := by unfold outbound; legal

namespace Clearance
variable (l : Low s) {U : z.main.branch} (h : Clearance U)
include l h

theorem tether {t} (ht : z.main.Live t) :
    ∀ p, z.Stop s p → z.main.Tether t p (z.main.pilot t U) (Cab.branch U) :=
  fun _ hp => z.main.tether_branch ht (z.main.hits_has hp) (z.stop_unram l _ hp)
    h.ready (h.unit (z.pool_test l hp))

theorem fueled : z.Fueled s (Cab.branch U) :=
  fun _ hp => .branch (h.unit (z.pool_test l hp))

theorem fueled_out : z.Fueled s (Cab.branch U).hiToLo :=
  fun _ hp => (h.fueled l _ hp).hiToLo

theorem outbound_projects {X y}
    (p : (z.Pool s).Projects ((z.main.poolHigh s hiSlot).map X) y) :
    (z.Pool s).Projects ((z.main.poolHigh s hiSlot).map ((z.main.pilot hiSlot U).move X))
      (outbound s U y) := by
  rw [z.main.poolHigh_tether (z.stop_unram l) (h.tether l (by trop))]
  exact p.act _

theorem inbound_projects {X y}
    (p : (z.Pool s).Projects ((z.main.poolLow s hiSlot).map X) y) :
    (z.Pool s).Projects ((z.main.poolLow s hiSlot).map ((z.main.pilot s U).move X))
      (inbound s U y) := by
  rw [z.main.poolLow_tether (z.stop_unram l) (h.tether l (by trop [l.good]))]
  exact p.act _

end Clearance

namespace Course
variable (C : Course z)

/-- Main high board matrix. -/
@[internal] def packet := C.board C.base

theorem clearance : Clearance C.packet := C.admits_base.clearance

@[legal] theorem legal_packet : Legal (packet (z:=z)) := by
  legal_intro J C h
  obtain ⟨C,rfl⟩ := h.internal
  apply (plot_internal _).mpr
  unfold IsInternal
  simp only [funext_iff]
  standardize
  exact ⟨_,fun _ => rfl⟩

/-- The pilot of the course's packet at the high slot of the main object. -/
def pilot := z.main.pilot hiSlot C.packet
/-- The high automorphism of the course's packet at the high slot. -/
def high : z.High.Aut := atSlot hiSlot C.packet
/-- The outbound action of the course's packet at the slot `s`. -/
def insert (s : Slot) := outbound s C.packet

@[legal] theorem legal_pilot : Legal (pilot (z:=z)) := by unfold pilot; legal

@[legal] theorem legal_high : Legal (high (z:=z)) := by unfold high; legal

@[legal] theorem legal_insert : Legal (insert (z:=z)) := by unfold insert; legal

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Course

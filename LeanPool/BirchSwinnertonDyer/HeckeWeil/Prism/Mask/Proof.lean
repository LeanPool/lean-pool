/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Prism.Shot.Bank
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Prism.Pupil.Kernel
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Prism.Sale.Proof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Scored
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.Width.Basic

/-! # Proof of the mask results -/

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Bell

public instance : MaskAPI where
  rules P A := {
    packet_tap := Mask.packet_tap
    packet_ge h := h.ge
    packet_read := packet_read
    read_mul h := h.stay
    add_packet good _ _ _ h := h.sound.add good
    add_free good _ _ h := h.sound.free good
    send_packet m y _ _ _ g := m.packet_send y g
    read_send h _ _ _ g := h.send g
    tap_ge a y := Has.tap_ge y a
    tap_read := tap_read
    tap_free h := h.tap_free
    read_of_tap := read_of_tap
    bank_ge h := h.ge
    add_bank good _ _ _ h lo := by rw [excess_eq_gap (Bank.le_raise _ _)]; exact good.add h lo
    bank_read good _ _ _ h := good.read h
    bank_free good _ _ h := good.free h
    via_root_tap r i x := by rw [← bill, bill_tap, bill]
    via_roots r _ good low := by rw [← bill]; exact Bank.bill_many r good low
  }

end OAI.NumberTheory.HeckeWeil.Prism

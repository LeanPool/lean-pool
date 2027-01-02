/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.Transport
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.JetLaw
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.AxisTransport
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.MapPrice
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.RightTransport
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.IsoTransport
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Packet.PlusTransport
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.JetFinish

/-! # Proof of packet transport -/

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF

public instance transport : Transport where
  basic_iso := basic_iso
  price_iso h _ i := price_iso h i
  mark_iso h gc _ u := mark_iso h gc u
  basic_plus := basic_plus
  price_plus := price_plus
  mark_plus i i' gc h h' := mark_plus i i' gc h.toCore h'.toCore
  basic_right h Y := basic_right Y h
  price_right h Y := price_right Y h
  mark_right := mark_right
  iso_right i t t' Y := iso_right Y i t t'
  basic_preRen := basic_preRen
  full_preRen := full_preRen
  basic_pad := basic_pad
  full_pad := full_pad
  marked_pad := marked_pad
  basic_map_iff F := basic_map_iff F
  price_map F := price_map F
  mark_map_iff F := mark_map_iff F
  iso_map_iff F := iso_map_iff F

end OAI.NumberTheory.BSD.RADCOM.PacketRF

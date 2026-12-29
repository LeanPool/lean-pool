/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.RatPacket
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.PacketTensor
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.PacketLex
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.PacketRegular
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Back.Kit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Proof

/-! Packet toolkit. -/

namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

public instance packetAPI : PacketAPI where
  packets M := {
    packet_eq := M.packet_rat _
    dualPacket_eq := M.dualPacket_rat _
    reg_packet := M.reg_packet _
    regular_dualPacket := M.regular_dualPacket _
    len_packet := M.len_packet _
    len_dualPacket := M.len_dualPacket _
    dualPacket_zero := fun hq hv => M.dualPacket_nonpos _ hv hq le_rfl
    packet_lexCut := M.packet_lexCut _
    packet_add_left := fun hd hq hr hv => M.packet_tensor_left _ hd hq hr hv _
    packet_add_right := fun hd hq hr hv => M.packet_tensor_right _ hd hq hr hv _
    dualPacket_add_left := fun hd hq hr hv => M.dualPacket_tensor_left _ hd hq hr hv _
    dualPacket_add_right := fun hd hq hr hv => M.dualPacket_tensor_right _ hd hq hr hv _
    rank_post := M.rank_post
    len_bpacket := M.len_bpacket _
    bpacket_full := M.bpacket_full _
  }

end OAI.NumberTheory.BSD.RADCOM.Mix

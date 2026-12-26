/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import LeanPool.LonelyRunnerTen.LRC89.LaneFarkasVM
import LeanPool.LonelyRunnerTen.LRC89.LRC7.Segs.P23Segment000

public section


namespace LonelyRunner.LRC7

private theorem hdr_P23 :
    LaneFarkasVM.verifyGateHeader 7 23 11
      0x10001000000010001000000000000000100000000010000000000000000000100000100000001000000000000010000000000010000000100000000000100000001000000000100000000010000000000000000010100000000000001000000000000000000010000000000000000000101
      0x28a02100488104411084030200803
      0x2000700050003000a0004000900060008000b0001
      0xffffffffffffffffffffff
      0xff00ff00ff00ff00ff00ff
      0x7ff
      0x101010101010101010101
      0xffffffffffffffffffffffffffffffff
      0x7fc
      0x101010101010101010100
      [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000] = true := by
  decide +kernel

theorem gate_K7_P23 :
    LaneFarkasVM.SegmentedPrimeGate false 7 23 11
      0x10001000000010001000000000000000100000000010000000000000000000100000100000001000000000000010000000000010000000100000000000100000001000000000100000000010000000000000000010100000000000001000000000000000000010000000000000000000101
      0x28a02100488104411084030200803
      0x2000700050003000a0004000900060008000b0001
      0xffffffffffffffffffffff
      0xff00ff00ff00ff00ff00ff
      0x7ff
      0x101010101010101010101
      0xffffffffffffffffffffffffffffffff
      0x7fc
      0x101010101010101010100
      [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000] :=
  ⟨hdr_P23,
   grp_P23_0 (.done)⟩

end LonelyRunner.LRC7

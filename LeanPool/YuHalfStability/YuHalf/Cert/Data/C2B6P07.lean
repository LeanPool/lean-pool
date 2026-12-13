/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B6Base

import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfileCache

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B6_sub_148 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_149 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_150 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_151 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285353198196611129859828088832, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_152 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423285353198196611129859828088832, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 1) (.lf 3)) (.lf 1)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.lf 1)))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_153 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_154 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.lf 1) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2)))))) (.lf 1)) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 1) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))))))) (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 1) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 1) (.spX (.lf 2) (.lf 2))))))) (.lf 1)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_155 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 2)) (.spY (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 1) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 2) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 2) (.lf 3)))))) (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))))) (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_156 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 2) (.lf 3)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3))))))) (.lf 1)) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2))) (.spX (.lf 3) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 2)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.lf 3) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 2)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 2) (.lf 2)))))))) (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 2)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3))))))) (.lf 1))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_157 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.lf 2)) (.spY (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_158 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.lf 3)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 2))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 2))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2))) (.spX (.lf 3) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 3)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 3))))))) (.spX (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.lf 2)) (.spY (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 3)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.lf 3) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 3)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_159 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_160 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423209796543396516421069866795008, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423209796543396516421069866795008, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3))))))) (.lf 1)) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.spY (.lf 1) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))))) (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.spY (.lf 1) (.lf 3)))))))) (.lf 1)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_161 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423209796543396516421069866795008, 0, true⟩ ⟨6277101735386680763835789423209796543396516421069866795008, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 2)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 3))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.spY (.lf 1) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 2)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_162 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423209796543396516421069866795008, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.spY (.lf 1) (.lf 3)))))))) (.lf 1)) (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 1)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 1))) (.spY (.spX (.spY (.lf 3) (.lf 1)) (.lf 1)) (.lf 1)))))) (.spY (.lf 0) (.spX (.spY (.lf 1) (.lf 1)) (.lf 1))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_163 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_164 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 3)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 2) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 3) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))))) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_165 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.spX (.lf 3) (.spY (.lf 2) (.lf 2))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_166 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_167 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3))))))))) (.lf 1)) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_168 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423211010304919409508761271795712, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_169 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423211010304919409508761271795712, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))))) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_170 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3))))))))) (.lf 1))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_171 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))) (.spX (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.lf 3)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 2)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 2)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 2) (.lf 2))) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2))))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

end YuHalf.Cert.Data

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B5Base

import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfileCache

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B5_sub_264 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_265 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_266 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.spY (.lf 0) (.spX (.lf 1) (.spY (.lf 0) (.spX (.lf 1) (.lf 1)))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_267 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423283835996292994770245571837952, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_268 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423283835996292994770245571837952, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.lf 1) (.spX (.lf 1) (.spY (.spX (.lf 1) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.lf 1) (.lf 1)) (.spX (.spY (.lf 1) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_269 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_270 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423284746317435164586014125588480, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_271 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423284746317435164586014125588480, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_272 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423284746317435164586014125588480, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_273 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423284746317435164586014125588480, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_274 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_275 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285353198196611129859828088832, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_276 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423285353198196611129859828088832, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

end YuHalf.Cert.Data

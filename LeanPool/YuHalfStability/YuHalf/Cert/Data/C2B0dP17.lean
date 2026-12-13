/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B0dBase

import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfileCache

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B0d_sub_433 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_434 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_435 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_436 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_437 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_438 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_439 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_440 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.spY (.lf 0) (.spX (.lf 1) (.spY (.lf 0) (.spX (.lf 1) (.lf 1)))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_441 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423283835996292994770245571837952, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_442 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423283835996292994770245571837952, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.lf 1) (.spX (.lf 1) (.spY (.spX (.lf 1) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.lf 1) (.lf 1)) (.spX (.spY (.lf 1) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_443 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_444 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423284746317435164586014125588480, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_445 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423284746317435164586014125588480, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_446 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_447 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_448 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285353198196611129859828088832, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_449 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423285353198196611129859828088832, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

end YuHalf.Cert.Data

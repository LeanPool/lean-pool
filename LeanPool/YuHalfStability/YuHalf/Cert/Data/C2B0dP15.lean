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

theorem c2_B0d_sub_388 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423222541039386893841829619302400, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_389 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423216472231772428403372594298880, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423220113516341107666446809300992, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 1)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.lf 1))) (.lf 1)))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_390 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423216472231772428403372594298880, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423220113516341107666446809300992, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 1)) (.lf 1)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 1)) (.lf 1))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.lf 1)) (.lf 1)) (.lf 1)))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.lf 1)) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 1))) (.lf 1)) (.lf 1)))) (.spX (.spY (.spY (.spX (.lf 3) (.lf 1)) (.lf 1)) (.lf 1)) (.lf 1))) (.spY (.lf 1) (.lf 1))) (.lf 1))) (.lf 1)) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_391 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423220113516341107666446809300992, 0, true⟩ ⟨6277101735386680763835789423222541039386893841829619302400, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_392 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423222541039386893841829619302400, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spX (.spX (.spY (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 2)) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_393 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3))))))))) (.lf 1))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_394 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spX (.spX (.spX (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 3))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spY (.lf 2) (.lf 2)) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_395 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423222541039386893841829619302400, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423237106177661610894126479310848, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_396 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423222541039386893841829619302400, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423237106177661610894126479310848, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))))) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_397 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423237106177661610894126479310848, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_398 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_399 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423237106177661610894126479310848, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423237106177661610894126479310848, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)) (.spX (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)) (.spX (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.lf 1)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))))))) (.lf 1)) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_400 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423232251131570038543360859308032, 0, true⟩ ⟨6277101735386680763835789423237106177661610894126479310848, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_401 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423232251131570038543360859308032, 0, true⟩ ⟨6277101735386680763835789423237106177661610894126479310848, 0, true⟩ ⟨6277101735386680763835789423237106177661610894126479310848, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.lf 3)) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.lf 3)) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.lf 1)) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))))) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_402 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423237106177661610894126479310848, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.lf 1)) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.lf 1)) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))))) (.lf 1))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_403 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spY (.spX (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.lf 3)) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_404 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spX (.spX (.spX (.spX (.spY (.lf 2) (.spX (.lf 3) (.lf 3))) (.spY (.lf 2) (.lf 3))) (.spY (.lf 3) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 3))))) (.spY (.spX (.spY (.lf 2) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.spX (.spX (.spX (.spY (.lf 2) (.lf 3)) (.spY (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.spX (.spX (.spY (.lf 2) (.lf 3)) (.spY (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spX (.spY (.lf 2) (.lf 3)) (.lf 3)) (.spY (.lf 2) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 2) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))))) (.spY (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.spX (.lf 3) (.lf 3))))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_405 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spY (.spX (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_406 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423237106177661610894126479310848, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_407 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423237106177661610894126479310848, 0, true⟩ ⟨6277101735386680763835789423241961223753183244892099313664, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423256526362027900297188959322112, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_408 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423241961223753183244892099313664, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423251671315936327946423339319296, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spX (.spY (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.lf 1)) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.lf 1)) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0d_sub_409 :
    evalC2Tree region4BB0dLeaf ⟨6277101735386680763835789423241961223753183244892099313664, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423251671315936327946423339319296, 0, true⟩ ⟨6277101735386680763835789423256526362027900297188959322112, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544487, 0, true⟩ ⟨6277101735386680763835789423207690184551109723765312576082, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0dLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

end YuHalf.Cert.Data

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B0aBase

import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfileCache

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B0a_sub_357 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423256526362027900297188959322112, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.lf 1)) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))))) (.lf 1))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_358 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423256526362027900297188959322112, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_359 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423256526362027900297188959322112, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_360 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423256526362027900297188959322112, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_361 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_362 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_363 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423271091500302617349485819330560, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_364 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423271091500302617349485819330560, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.lf 1) (.spY (.lf 1) (.spY (.lf 1) (.spX (.lf 1) (.spY (.spX (.lf 1) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))))) (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_365 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_366 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spX (.lf 1) (.lf 1)) (.spX (.spY (.spY (.spX (.lf 1) (.spY (.lf 1) (.spX (.lf 1) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.lf 1) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.lf 1) (.spX (.lf 1) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_367 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_368 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_369 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423279587830962868963325654335488, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_370 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423279587830962868963325654335488, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_371 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_372 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_373 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_374 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_375 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_376 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_377 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_378 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_379 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_380 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.spY (.lf 0) (.spX (.lf 1) (.spY (.lf 0) (.spX (.lf 1) (.lf 1)))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0a_sub_381 :
    evalC2Tree region4BB0aLeaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423283835996292994770245571837952, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207667208383980587107410448336, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0aLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

end YuHalf.Cert.Data

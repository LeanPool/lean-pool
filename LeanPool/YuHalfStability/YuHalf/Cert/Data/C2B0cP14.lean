/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B0cBase

import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfileCache

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B0c_sub_382 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 2)) (.spY (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2)))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_383 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 2)) (.spY (.spX (.lf 2) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 3))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 2) (.lf 2)))))) (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_384 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 3))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 2)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_385 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_386 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3)))))))) (.lf 1)) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_387 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))))) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_388 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3))))))))) (.lf 1))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_389 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spX (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 2)) (.spY (.spY (.lf 2) (.lf 2)) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.lf 2)) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spY (.spX (.lf 2) (.lf 2)) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 2) (.lf 3)) (.lf 2)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_390 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_391 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423212224066442302596452676796416, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_392 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423212224066442302596452676796416, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))))) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_393 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423211617185680856052606974296064, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_394 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 3) (.lf 2)))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_395 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_396 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.spY (.lf 1) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3)))))))))) (.lf 1)) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_397 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423213437827965195684144081797120, 0, true⟩ ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_398 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423213437827965195684144081797120, 0, true⟩ ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423214651589488088771835486797824, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_399 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423213437827965195684144081797120, 0, true⟩ ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423214651589488088771835486797824, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_400 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3)))))))))) (.lf 1))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_401 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_402 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423214651589488088771835486797824, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423216472231772428403372594298880, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_403 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423214651589488088771835486797824, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423215865351010981859526891798528, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))))))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_404 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423214651589488088771835486797824, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423215865351010981859526891798528, 0, true⟩ ⟨6277101735386680763835789423216472231772428403372594298880, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_405 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423214044708726642227989784297472, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423216472231772428403372594298880, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B0c_sub_406 :
    evalC2Tree region4BB0cLeaf ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423215258470249535315681189298176, 0, true⟩ ⟨6277101735386680763835789423207670377510481157680914190092, 0, true⟩ ⟨6277101735386680763835789423207678300326732584114673544489, 0, true⟩
      (.lf 0) = true := by
  unfold region4BB0cLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

end YuHalf.Cert.Data

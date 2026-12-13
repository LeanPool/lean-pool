/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B12Base

import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfileCache

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B12_sub_85 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286354793238161850131072155648, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423211409946781154434415329464549, 0, true⟩ ⟨6277101735386680763835789423211459464382725849626325429518, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_86 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286278026448616321178478313472, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423211459464382725849626325429518, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.lf 3))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_87 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423286278026448616321178478313472, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423211409946781154434415329464549, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spZ (.spY (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_88 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423286508326817252908036259840000, 0, true⟩ ⟨6277101735386680763835789423211409946781154434415329464549, 0, true⟩ ⟨6277101735386680763835789423211459464382725849626325429518, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_89 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286508326817252908036259840000, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211409946781154434415329464549, 0, true⟩ ⟨6277101735386680763835789423211459464382725849626325429518, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.lf 3) (.lf 3)))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_90 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423286508326817252908036259840000, 0, true⟩ ⟨6277101735386680763835789423211459464382725849626325429518, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_91 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286508326817252908036259840000, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211459464382725849626325429518, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_92 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211409946781154434415329464549, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_93 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423286278026448616321178478313472, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spZ (.spZ (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spZ (.spY (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spY (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_94 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spX (.spZ (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spX (.lf 3) (.lf 3)) (.lf 3))))) (.spY (.spX (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spX (.spZ (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.lf 3)))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_95 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211409946781154434415329464549, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spZ (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.lf 3))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spY (.spX (.spZ (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 3) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spZ (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_96 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211409946781154434415329464549, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spZ (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_97 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_98 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_99 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_100 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_101 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_102 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_103 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_104 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_105 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_106 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285353198196611129859828088832, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_107 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423285353198196611129859828088832, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 1) (.lf 3)) (.lf 1)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.lf 1)))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_108 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_109 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.lf 1) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2)))))) (.lf 1)) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 1) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))))))) (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 1) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 1) (.spX (.lf 2) (.lf 2))))))) (.lf 1)))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_110 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 1) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 2) (.lf 3)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 1) (.spX (.lf 2) (.lf 3)))))) (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))))) (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2))))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_111 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423209189662635069877224164294656, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 3)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 1) (.spX (.lf 2) (.lf 3)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 2) (.lf 3)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3))))))) (.lf 1)) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 2))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 2))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 2)) (.spY (.spX (.lf 2) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))))))) (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 2)) (.spY (.spX (.lf 2) (.lf 3)) (.lf 3)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 3))) (.spY (.lf 1) (.spX (.lf 3) (.lf 3))))))) (.lf 1))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

end YuHalf.Cert.Data

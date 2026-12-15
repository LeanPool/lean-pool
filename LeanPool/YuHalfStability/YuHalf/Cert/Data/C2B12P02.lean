/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B12Base

import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4aProfileCache
import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfileCache

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B12_sub_38 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_39 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_40 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))))) (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))))) (.spX (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))) (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_41 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_42 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spX (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))) (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) (.spX (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_43 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_44 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spZ (.lf 0) (.lf 0)) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0)) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.spZ (.spY (.lf 0) (.lf 0)) (.lf 0)) (.lf 0)) (.spZ (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_45 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spY (.spZ (.spX (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spZ (.spX (.spY (.spY (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.lf 0)) (.spY (.spY (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spZ (.spX (.spY (.spY (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.lf 0)) (.spY (.spY (.spZ (.spX (.lf 0) (.lf 0)) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spZ (.spX (.spY (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spY (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_46 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spY (.spZ (.spX (.spY (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spY (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)))) (.spY (.spZ (.spX (.spY (.spZ (.spY (.spX (.lf 0) (.spY (.lf 0) (.lf 0))) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spY (.spZ (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 0))))) (.spX (.spY (.spZ (.spX (.spY (.spZ (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spY (.spZ (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)))) (.spY (.spZ (.spX (.spY (.spZ (.spY (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spY (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_47 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423249137407418415683673155174400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spY (.spZ (.spX (.spY (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spY (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)))) (.spY (.spZ (.spX (.spY (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spY (.spZ (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 0))))) (.spX (.spY (.spZ (.spX (.spY (.spY (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)))) (.spY (.spZ (.spX (.spY (.spY (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.lf 0)) (.spY (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_48 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423249137407418415683673155174400, 0, true⟩ ⟨6277101735386680763835789423250994317477343754085503860736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spY (.spZ (.spX (.spY (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spZ (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.spZ (.lf 0) (.lf 0)) (.lf 0)) (.spY (.spZ (.lf 0) (.lf 0)) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_49 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423250994317477343754085503860736, 0, true⟩ ⟨6277101735386680763835789423254708137595199894910201233408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_50 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423254708137595199894910201233408, 0, true⟩ ⟨6277101735386680763835789423262135777830912176559595978752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_51 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423262135777830912176559595978752, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_52 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423284418698538049021507780214784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_53 :
    evalC2Tree region4AB12Leaf ⟨6277101735386680763835789423284418698538049021507780214784, 0, true⟩ ⟨6277101735386680763835789423285734009829789738049860534272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spX (.lf 0) (.lf 0)) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) = true := by
  unfold region4AB12Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B12_sub_54 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spX (.spZ (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.lf 2)) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.lf 2))) (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 1) (.lf 2))) (.lf 2)) (.spY (.lf 1) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2))))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 2) (.lf 2)))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_55 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423266932795483143025124830085120, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spY (.lf 2) (.spY (.lf 2) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_56 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423266932795483143025124830085120, 0, true⟩ ⟨6277101735386680763835789423276758944544970731056841883648, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spY (.lf 2) (.lf 2)) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_57 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423276758944544970731056841883648, 0, true⟩ ⟨6277101735386680763835789423281672019075884584022847782912, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_58 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423281672019075884584022847782912, 0, true⟩ ⟨6277101735386680763835789423284128556341341510505850732544, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spY (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.spY (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_59 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423284128556341341510505850732544, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spY (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_60 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394488, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_61 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211409946781154434415329464549, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B12_sub_62 :
    evalC2Tree region4BB12Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534610, 0, true⟩ ⟨6277101735386680763835789423211409946781154434415329464549, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.lf 3) (.lf 3))) = true := by
  unfold region4BB12Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

end YuHalf.Cert.Data

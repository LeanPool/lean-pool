/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B2bBase

import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4aProfileCache
import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfileCache

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B2b_sub_239 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) (.spX (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_240 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spX (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_241 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spY (.spX (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spY (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_242 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spY (.spX (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spY (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_243 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_244 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spY (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_245 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_246 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))))) (.spY (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_247 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spX (.spX (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) (.spX (.spY (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))))) (.spX (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_248 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spX (.spX (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.spY (.lf 0) (.lf 0)) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))))) (.spX (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_249 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spX (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_250 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spX (.spX (.spX (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.spX (.lf 0) (.spY (.lf 0) (.lf 0))) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.lf 0)) (.spX (.lf 0) (.lf 0))))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_251 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423262135777830912176559595978752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spY (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.spX (.lf 0) (.lf 0)) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spY (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_252 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423262135777830912176559595978752, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_253 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423284418698538049021507780214784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_254 :
    evalC2Tree region4AB2bLeaf ⟨6277101735386680763835789423284418698538049021507780214784, 0, true⟩ ⟨6277101735386680763835789423285734009829789738049860534272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spX (.lf 0) (.lf 0)) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) = true := by
  unfold region4AB2bLeaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B2b_sub_255 :
    evalC2Tree region4BB2bLeaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spX (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2)) (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 1) (.lf 2))) (.lf 2)) (.spY (.lf 1) (.spX (.lf 2) (.spY (.lf 1) (.lf 2))))) (.spX (.lf 2) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))))) (.spX (.lf 2) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))))) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) = true := by
  unfold region4BB2bLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B2b_sub_256 :
    evalC2Tree region4BB2bLeaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spY (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spY (.spY (.lf 2) (.spY (.lf 2) (.lf 2))) (.spY (.spY (.lf 2) (.spY (.lf 2) (.lf 2))) (.spY (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spY (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.spX (.spY (.lf 2) (.lf 2)) (.lf 3)))) (.spY (.spY (.spX (.spY (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spY (.lf 2) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.lf 3))) (.spY (.spX (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3)))))))))))) = true := by
  unfold region4BB2bLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B2b_sub_257 :
    evalC2Tree region4BB2bLeaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spX (.spX (.spY (.spX (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))))) (.spY (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB2bLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B2b_sub_258 :
    evalC2Tree region4BB2bLeaf ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB2bLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B2b_sub_259 :
    evalC2Tree region4BB2bLeaf ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB2bLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B2b_sub_260 :
    evalC2Tree region4BB2bLeaf ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423207840718059886826006740309585, 0, true⟩ ⟨6277101735386680763835789423207943714671155369645611916723, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB2bLeaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

end YuHalf.Cert.Data

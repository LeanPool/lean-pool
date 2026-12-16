/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B6Base

import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4aProfileCache
import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfileCache

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B6_sub_77 :
    evalC2Tree region4AB6Leaf ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spX (.spX (.spX (.spX (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) (.spX (.spX (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spX (.lf 0) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0)))) (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spX (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.spY (.lf 0) (.lf 0)))) (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.lf 0))))) (.spX (.spY (.lf 0) (.spX (.spY (.lf 0) (.lf 0)) (.spY (.lf 0) (.spX (.lf 0) (.lf 0))))) (.spY (.spX (.lf 0) (.lf 0)) (.spX (.spY (.lf 0) (.spX (.lf 0) (.lf 0))) (.spY (.lf 0) (.spX (.lf 0) (.lf 0)))))))))) = true := by
  unfold region4AB6Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B6_sub_78 :
    evalC2Tree region4AB6Leaf ⟨6277101735386680763835789423276991058302336739858385469440, 0, true⟩ ⟨6277101735386680763835789423284418698538049021507780214784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0))) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))))) = true := by
  unfold region4AB6Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B6_sub_79 :
    evalC2Tree region4AB6Leaf ⟨6277101735386680763835789423284418698538049021507780214784, 0, true⟩ ⟨6277101735386680763835789423285734009829789738049860534272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spX (.lf 0) (.lf 0)) (.spX (.spX (.lf 0) (.lf 0)) (.spX (.lf 0) (.lf 0)))) = true := by
  unfold region4AB6Leaf
  rw [checkReg4aLeaf_eq_cached region4aProfiles region4aProfiles_checked]
  decide +kernel

theorem c2_B6_sub_80 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.spY (.spY (.spY (.spY (.spY (.spX (.spZ (.spZ (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2)) (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2))) (.spZ (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2)) (.spY (.spX (.lf 2) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.lf 2)))) (.spY (.spX (.spY (.spX (.lf 2) (.spY (.lf 1) (.lf 2))) (.lf 2)) (.spY (.lf 1) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2))))) (.spX (.spX (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2))))) (.spZ (.spX (.lf 2) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spX (.lf 2) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))))) (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)))) (.spY (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_81 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423266932795483143025124830085120, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.spY (.lf 2) (.lf 2)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_82 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423266932795483143025124830085120, 0, true⟩ ⟨6277101735386680763835789423276758944544970731056841883648, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.lf 2) (.lf 2)) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_83 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423276758944544970731056841883648, 0, true⟩ ⟨6277101735386680763835789423281672019075884584022847782912, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.lf 2) (.spY (.lf 2) (.lf 2))) (.spY (.spY (.lf 2) (.lf 2)) (.spY (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_84 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423281672019075884584022847782912, 0, true⟩ ⟨6277101735386680763835789423284128556341341510505850732544, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spY (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.spZ (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2)))) (.spY (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_85 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423284128556341341510505850732544, 0, true⟩ ⟨6277101735386680763835789423284742690657705742126601469952, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_86 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423284742690657705742126601469952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_87 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423284742690657705742126601469952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_88 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_89 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_90 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spZ (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_91 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_92 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_93 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_94 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285817425711343147462915260416, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spZ (.spZ (.spY (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.lf 3) (.lf 3)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_95 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_96 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩
      (.spZ (.spZ (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_97 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285356824974069973747352207360, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_98 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423285663892132252089557727576064, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423209013294865097938203124760051, 0, true⟩ ⟨6277101735386680763835789423209250979352640731215905391903, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spZ (.lf 3) (.lf 3))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3))))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_99 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423286047726079979734320696786944, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_100 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286047726079979734320696786944, 0, true⟩ ⟨6277101735386680763835789423286124492869525263273290629120, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_101 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423286124492869525263273290629120, 0, true⟩ ⟨6277101735386680763835789423208835031499440843443539286162, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.lf 2) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spZ (.lf 3) (.lf 3)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B6_sub_102 :
    evalC2Tree region4BB6Leaf ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423285970959290434205368102944768, 0, true⟩ ⟨6277101735386680763835789423286124492869525263273290629120, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128199, 0, true⟩ ⟨6277101735386680763835789423208894452621326541696734444125, 0, true⟩
      (.spZ (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB6Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

end YuHalf.Cert.Data

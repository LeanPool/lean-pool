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

theorem c2_B5_sub_128 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208577539971269484346360268324, 0, true⟩ ⟨6277101735386680763835789423208676575174412314768352198262, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.lf 2) (.lf 2))) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.spY (.lf 3) (.lf 3))))) (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.spY (.lf 3) (.lf 3))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_129 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423286278026448616321178478313472, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423208676575174412314768352198262, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_130 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208676575174412314768352198262, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_131 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423286278026448616321178478313472, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208577539971269484346360268324, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spZ (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_132 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208478504768126653924368338386, 0, true⟩
      (.spY (.spX (.spZ (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spX (.spZ (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.lf 3) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spZ (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spZ (.lf 3) (.lf 3)) (.lf 3))) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spY (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_133 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423208478504768126653924368338386, 0, true⟩ ⟨6277101735386680763835789423208577539971269484346360268324, 0, true⟩
      (.spY (.spX (.spX (.spY (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spZ (.lf 3) (.lf 3))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spX (.spZ (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_134 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208577539971269484346360268324, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_135 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286352979849432428187310096384, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208478504768126653924368338386, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spZ (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spZ (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3))))) (.spY (.spX (.spX (.spY (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spZ (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spX (.spZ (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.lf 3)))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_136 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423286352979849432428187310096384, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208428987166555238713372373417, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spX (.spY (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spZ (.lf 3) (.lf 3))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spX (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spY (.spX (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.lf 3)) (.spX (.spX (.spY (.spX (.spZ (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spZ (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_137 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423286352979849432428187310096384, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208428987166555238713372373417, 0, true⟩ ⟨6277101735386680763835789423208478504768126653924368338386, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_138 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423210403424157962964915569295360, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423286352979849432428187310096384, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208478504768126653924368338386, 0, true⟩
      (.spY (.spX (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_139 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208478504768126653924368338386, 0, true⟩ ⟨6277101735386680763835789423208577539971269484346360268324, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spY (.spX (.spX (.spY (.spX (.spZ (.lf 3) (.lf 3)) (.lf 3)) (.spZ (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spZ (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_140 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208577539971269484346360268324, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.lf 3)))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_141 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423208577539971269484346360268324, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.spX (.spZ (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spZ (.spX (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))) (.spX (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_142 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208577539971269484346360268324, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spY (.spX (.spX (.spZ (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.spZ (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))))) (.spY (.spX (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.lf 3)) (.spX (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.spY (.spX (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.lf 3)) (.spX (.spZ (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.lf 3) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))))) (.spY (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_143 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_144 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_145 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_146 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 2) (.lf 3)))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_147 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_148 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_149 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_150 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_151 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285353198196611129859828088832, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_152 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423285353198196611129859828088832, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.lf 1) (.spX (.spY (.lf 3) (.lf 3)) (.lf 1)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 1) (.lf 3)) (.lf 1)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.lf 1)))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 1) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_153 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B5_sub_154 :
    evalC2Tree region4BB5Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208582781873623333378461794304, 0, true⟩ ⟨6277101735386680763835789423208379469564983823502376408448, 0, true⟩ ⟨6277101735386680763835789423208775610377555145190344128201, 0, true⟩
      (.spX (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2))) (.spX (.lf 2) (.lf 2))) (.spY (.lf 1) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2)))))) (.lf 1)) (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.spX (.spY (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 1) (.lf 2))) (.spX (.lf 2) (.spY (.lf 2) (.lf 2)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 1) (.spX (.lf 2) (.lf 2)))))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.spX (.lf 2) (.spY (.lf 2) (.lf 2))) (.spX (.lf 2) (.lf 2))))))) (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 1) (.spX (.lf 2) (.lf 2)))) (.spX (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2)))) (.spY (.lf 1) (.spX (.spY (.spX (.lf 2) (.lf 2)) (.lf 2)) (.spY (.lf 1) (.spX (.lf 2) (.lf 2))))))) (.lf 1)))) = true := by
  unfold region4BB5Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

end YuHalf.Cert.Data

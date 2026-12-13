/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B11Base

import LeanPool.YuHalfStability.YuHalf.Cert.Data.Reg4bProfileCache

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B11_sub_164 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286508326817252908036259840000, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211192069334240207486947218685, 0, true⟩ ⟨6277101735386680763835789423211231683415497339655743990661, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_165 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211152455252983075318150446710, 0, true⟩ ⟨6277101735386680763835789423211231683415497339655743990661, 0, true⟩
      (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_166 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286278026448616321178478313472, 0, true⟩ ⟨6277101735386680763835789423286354793238161850131072155648, 0, true⟩ ⟨6277101735386680763835789423211231683415497339655743990661, 0, true⟩ ⟨6277101735386680763835789423211271297496754471824540762636, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3)))) (.lf 3)) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_167 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286354793238161850131072155648, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423211231683415497339655743990661, 0, true⟩ ⟨6277101735386680763835789423211271297496754471824540762636, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.lf 3)) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_168 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286278026448616321178478313472, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423211271297496754471824540762636, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.spX (.lf 2) (.lf 2)) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3))) (.spY (.lf 2) (.spX (.lf 2) (.lf 2)))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.lf 2) (.lf 2)) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.lf 2)) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.lf 3))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_169 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423286278026448616321178478313472, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423211231683415497339655743990661, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_170 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423286508326817252908036259840000, 0, true⟩ ⟨6277101735386680763835789423211231683415497339655743990661, 0, true⟩ ⟨6277101735386680763835789423211271297496754471824540762636, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_171 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286508326817252908036259840000, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211231683415497339655743990661, 0, true⟩ ⟨6277101735386680763835789423211271297496754471824540762636, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_172 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423286508326817252908036259840000, 0, true⟩ ⟨6277101735386680763835789423211271297496754471824540762636, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.lf 3)) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_173 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423286508326817252908036259840000, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211271297496754471824540762636, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3))) (.spY (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)) (.spX (.spZ (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3))) (.spY (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)) (.spX (.spZ (.spY (.lf 2) (.lf 2)) (.spY (.lf 2) (.lf 2))) (.lf 3)))) (.lf 3)))) (.spY (.lf 3) (.lf 3))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_174 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207743787354810780731215708160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423286431560027707379083665997824, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211231683415497339655743990661, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_175 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423286278026448616321178478313472, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211152455252983075318150446710, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spZ (.spZ (.spY (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spY (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spZ (.spY (.spY (.lf 3) (.lf 3)) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_176 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423210993998927954546642963358809, 0, true⟩ ⟨6277101735386680763835789423211152455252983075318150446710, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spX (.spZ (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spX (.lf 3) (.lf 3)) (.lf 3))))) (.spY (.spX (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.lf 3) (.lf 3)) (.spY (.lf 3) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spX (.spZ (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_177 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286352979849432428187310096384, 0, true⟩ ⟨6277101735386680763835789423210993998927954546642963358809, 0, true⟩ ⟨6277101735386680763835789423211073227090468810980556902759, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spZ (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.spX (.spZ (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spZ (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.spX (.spX (.spY (.lf 3) (.spZ (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spZ (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_178 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423286352979849432428187310096384, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423210993998927954546642963358809, 0, true⟩ ⟨6277101735386680763835789423211073227090468810980556902759, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spZ (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.lf 3))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))))) (.spY (.spX (.spY (.spX (.spZ (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_179 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211073227090468810980556902759, 0, true⟩ ⟨6277101735386680763835789423211152455252983075318150446710, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spY (.spX (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spZ (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spZ (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spZ (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spZ (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_180 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423210993998927954546642963358809, 0, true⟩ ⟨6277101735386680763835789423211152455252983075318150446710, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_181 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423211152455252983075318150446710, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spX (.spZ (.spY (.spX (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spX (.spZ (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spY (.lf 3) (.spX (.lf 3) (.lf 3)))))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_182 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211152455252983075318150446710, 0, true⟩ ⟨6277101735386680763835789423211231683415497339655743990661, 0, true⟩
      (.spY (.spX (.spZ (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)))) (.spX (.spZ (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.spX (.lf 3) (.lf 3))) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_183 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211231683415497339655743990661, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spY (.spX (.spY (.spX (.spZ (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spZ (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.spZ (.spY (.spX (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)))) (.spZ (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.lf 3))))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_184 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423212830947203749140298379296768, 0, true⟩ ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423286120866092066419385766510592, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423211152455252983075318150446710, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spX (.spX (.lf 3) (.lf 3)) (.lf 3)))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_185 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423217685993295321491063999299584, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423210993998927954546642963358809, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.lf 3)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3))))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_186 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423210993998927954546642963358809, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spY (.spX (.spX (.spY (.lf 3) (.lf 3)) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.lf 3) (.lf 3)))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_187 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423210993998927954546642963358809, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_188 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423266236454211044998720199327744, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423210993998927954546642963358809, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_189 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423210993998927954546642963358809, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_190 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423210993998927954546642963358809, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

theorem c2_B11_sub_191 :
    evalC2Tree region4BB11Leaf ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423286585093606798436988853682176, 0, true⟩ ⟨6277101735386680763835789423210993998927954546642963358809, 0, true⟩ ⟨6277101735386680763835789423211310911578011603993337534612, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  unfold region4BB11Leaf
  rw [checkReg4bLeaf_eq_cached]
  decide +kernel

end YuHalf.Cert.Data

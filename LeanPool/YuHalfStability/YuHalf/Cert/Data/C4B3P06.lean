/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B3Base
public import LeanPool.YuHalfStability.YuHalf.Cert.Check4Fast
import LeanPool.YuHalfStability.YuHalf.Cert.Data.Check4LineProfile.Strip01

@[expose] public section

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B3_sub_129_p0 :
    evalC4Tree check4B3Segment2Strip1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.lf 1444883781 1541643326) (.lf 1710396613 1844204459)) (.spT (.lf 1441796423 1474021765) (.lf 1716571330 1758058748))) = true :=
  (evalC4Tree_of_line_cache p_fn4_B3_s2_1 lineProfileStrip01
    lineProfileStrip01_checked _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_129_p1 :
    evalC4Tree check4B3Segment2Strip1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1966839921 2134135813) (.spC (.lf 2201230170 2405213232) (.lf 2201230170 2405213232))) (.spT (.lf 1976167808 2029389470) (.lf 2220367153 2281797196))) = true :=
  (evalC4Tree_of_line_cache p_fn4_B3_s2_1 lineProfileStrip01
    lineProfileStrip01_checked _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_129 :
    evalC4Tree check4B3Segment2Strip1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1444883781 1541643326) (.lf 1710396613 1844204459)) (.spT (.lf 1441796423 1474021765) (.lf 1716571330 1758058748))) (.spC (.spT (.lf 1966839921 2134135813) (.spC (.lf 2201230170 2405213232) (.lf 2201230170 2405213232))) (.spT (.lf 1976167808 2029389470) (.lf 2220367153 2281797196)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B3_sub_129_p0 c4_B3_sub_129_p1)

end YuHalf.Cert.Data

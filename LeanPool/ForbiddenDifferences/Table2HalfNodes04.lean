/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import LeanPool.ForbiddenDifferences.NatCertificate
public import LeanPool.ForbiddenDifferences.TableCertDefs

import LeanPool.ForbiddenDifferences.Table2HalfNodeDefs

import LeanPool.ForbiddenDifferences.Table2HalfCerts33
import LeanPool.ForbiddenDifferences.Table2HalfCerts34
import LeanPool.ForbiddenDifferences.Table2HalfCerts35
import LeanPool.ForbiddenDifferences.Table2HalfCerts36
import LeanPool.ForbiddenDifferences.Table2HalfNodes03

/-!
# Halved Shifted-Prime Branch-and-Bound Tree Nodes (Part 4)

Combines verified certificate chunks via `exists_checkPm1Half_branch`.
-/

public section

namespace ForbiddenDifferences

/-- Combined branch-and-bound certificate node `Table2Half_250_node_83`. -/
theorem Table2Half_250_node_83 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679eeb95b768edfa5fbcb365e6979f279b1b3cd7e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 162)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_167 Table2Half_250_node_82

/-- Combined branch-and-bound certificate node `Table2Half_250_node_84`. -/
theorem Table2Half_250_node_84 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679eebb5b768edfa5fbcb365e6979f279b1b3cd7e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 193)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_166 Table2Half_250_node_83

/-- Combined branch-and-bound certificate node `Table2Half_250_node_85`. -/
theorem Table2Half_250_node_85 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679eebb5b769edfa5fbcb365e6979f279b1b3cd7e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 172)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_165 Table2Half_250_node_84

/-- Combined branch-and-bound certificate node `Table2Half_250_node_86`. -/
theorem Table2Half_250_node_86 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679eebb5b769edfa5fbcb36de6979f279b1b3cd7e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 127)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_164 Table2Half_250_node_85

/-- Combined branch-and-bound certificate node `Table2Half_250_node_87`. -/
theorem Table2Half_250_node_87 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679eebb5b769edfa5fbcb36de6979f279b5b3cd7e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 82)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_163 Table2Half_250_node_86

/-- Combined branch-and-bound certificate node `Table2Half_250_node_88`. -/
theorem Table2Half_250_node_88 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679eebb5b769edfa5fbcb36de697df279b5b3cd7e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 106)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_162 Table2Half_250_node_87

end ForbiddenDifferences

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

import LeanPool.ForbiddenDifferences.Table2HalfCerts01
import LeanPool.ForbiddenDifferences.Table2HalfCerts02
import LeanPool.ForbiddenDifferences.Table2HalfCerts03
import LeanPool.ForbiddenDifferences.Table2HalfCerts04
import LeanPool.ForbiddenDifferences.Table2HalfCerts05
import LeanPool.ForbiddenDifferences.Table2HalfCerts06
import LeanPool.ForbiddenDifferences.Table2HalfCerts07
import LeanPool.ForbiddenDifferences.Table2HalfCerts08
import LeanPool.ForbiddenDifferences.Table2HalfCerts09
import LeanPool.ForbiddenDifferences.Table2HalfCerts10
import LeanPool.ForbiddenDifferences.Table2HalfCerts11
import LeanPool.ForbiddenDifferences.Table2HalfCerts12
import LeanPool.ForbiddenDifferences.Table2HalfCerts13
import LeanPool.ForbiddenDifferences.Table2HalfCerts14
import LeanPool.ForbiddenDifferences.Table2HalfCerts16
import LeanPool.ForbiddenDifferences.Table2HalfCerts17
import LeanPool.ForbiddenDifferences.Table2HalfCerts18
import LeanPool.ForbiddenDifferences.Table2HalfCerts31
import LeanPool.ForbiddenDifferences.Table2HalfCerts32
import LeanPool.ForbiddenDifferences.Table2HalfCerts33

/-!
# Halved Shifted-Prime Branch-and-Bound Tree Nodes (Part 1)

Combines verified certificate chunks via `exists_checkPm1Half_branch`.
-/

public section

namespace ForbiddenDifferences

/-- Combined branch-and-bound certificate node `Table2Half_149_node_0`. -/
theorem Table2Half_149_node_0 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x19cb36de617d7258b1b1cd5a92e5651b4a3490 10 c = true :=
  exists_checkPm1Half_branch (v := 100)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_15 Table2Half_149_chunk_16

/-- Combined branch-and-bound certificate node `Table2Half_149_node_1`. -/
theorem Table2Half_149_node_1 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x19cb36de617d7278b1b1cd5a92e5651b4a3490 10 c = true :=
  exists_checkPm1Half_branch (v := 93)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_14 Table2Half_149_node_0

/-- Combined branch-and-bound certificate node `Table2Half_149_node_2`. -/
theorem Table2Half_149_node_2 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x19cb36de617d7278b1b1cd5a92e5651b4b3490 10 c = true :=
  exists_checkPm1Half_branch (v := 16)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_13 Table2Half_149_node_1

/-- Combined branch-and-bound certificate node `Table2Half_149_node_3`. -/
theorem Table2Half_149_node_3 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x1bcb36de617d7278b1b1cd5a92e5651b4b3490 10 c = true :=
  exists_checkPm1Half_branch (v := 145)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_12 Table2Half_149_node_2

/-- Combined branch-and-bound certificate node `Table2Half_149_node_4`. -/
theorem Table2Half_149_node_4 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x1bcb36de617d7279b1b1cd5a92e5651b4b3490 10 c = true :=
  exists_checkPm1Half_branch (v := 88)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_11 Table2Half_149_node_3

/-- Combined branch-and-bound certificate node `Table2Half_149_node_5`. -/
theorem Table2Half_149_node_5 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x1bcb36de617d7279b1b1cd7a92e5651b4b3490 10 c = true :=
  exists_checkPm1Half_branch (v := 61)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_10 Table2Half_149_node_4

/-- Combined branch-and-bound certificate node `Table2Half_149_node_6`. -/
theorem Table2Half_149_node_6 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x1bcb36de617d7279b1b1cd7a92e5659b4b3490 10 c = true :=
  exists_checkPm1Half_branch (v := 31)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_9 Table2Half_149_node_5

/-- Combined branch-and-bound certificate node `Table2Half_149_node_7`. -/
theorem Table2Half_149_node_7 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x1bcb36de617d7279b1b3cd7a92e5659b4b3490 10 c = true :=
  exists_checkPm1Half_branch (v := 73)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_8 Table2Half_149_node_6

/-- Combined branch-and-bound certificate node `Table2Half_149_node_8`. -/
theorem Table2Half_149_node_8 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x1bcb36de617d7279b1b3cd7a92ed659b4b3490 10 c = true :=
  exists_checkPm1Half_branch (v := 43)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_7 Table2Half_149_node_7

/-- Combined branch-and-bound certificate node `Table2Half_149_node_9`. -/
theorem Table2Half_149_node_9 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x1bcb36de697d7279b1b3cd7a92ed659b4b3490 10 c = true :=
  exists_checkPm1Half_branch (v := 115)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_6 Table2Half_149_node_8

/-- Combined branch-and-bound certificate node `Table2Half_149_node_10`. -/
theorem Table2Half_149_node_10 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x1bcb36de697df279b1b3cd7a92ed659b4b3490 10 c = true :=
  exists_checkPm1Half_branch (v := 103)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_5 Table2Half_149_node_9

/-- Combined branch-and-bound certificate node `Table2Half_149_node_11`. -/
theorem Table2Half_149_node_11 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x1bcb36de697df279b5b3cd7a92ed659b4b3490 10 c = true :=
  exists_checkPm1Half_branch (v := 82)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_4 Table2Half_149_node_10

/-- Combined branch-and-bound certificate node `Table2Half_149_node_12`. -/
theorem Table2Half_149_node_12 :
    ∃ c : NatCert, checkNatCert 149 pm1HalfDiffs250 pm1HalfMask250
      0x1bcb36de697df279b5b3cd7e92ed659b4b3490 10 c = true :=
  exists_checkPm1Half_branch (v := 58)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_149_chunk_3 Table2Half_149_node_11

/-- Combined branch-and-bound certificate node `Table2Half_244_node_0`. -/
theorem Table2Half_244_node_0 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6152e045948a1534086d685314a0294006d0050000144168025200b411400 10 c = true :=
  exists_checkPm1Half_branch (v := 190)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_20 Table2Half_244_chunk_21

/-- Combined branch-and-bound certificate node `Table2Half_244_node_1`. -/
theorem Table2Half_244_node_1 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6152e045948a1534086d68531ca0294006d0050000144168025200b411400 10 c = true :=
  exists_checkPm1Half_branch (v := 143)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_19 Table2Half_244_node_0

/-- Combined branch-and-bound certificate node `Table2Half_244_node_2`. -/
theorem Table2Half_244_node_2 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6152e045968a1534086d68531ca0294006d0050000144168025200b411400 10 c = true :=
  exists_checkPm1Half_branch (v := 205)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_18 Table2Half_244_node_1

/-- Combined branch-and-bound certificate node `Table2Half_244_node_3`. -/
theorem Table2Half_244_node_3 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6152e045968a1534086d68531ca0294006d2050000144168025200b411400 10 c = true :=
  exists_checkPm1Half_branch (v := 101)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_17 Table2Half_244_node_2

/-- Combined branch-and-bound certificate node `Table2Half_244_node_4`. -/
theorem Table2Half_244_node_4 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x459288451c8a2524414da01b1022408404040609081053a02e50409483010 10 c = true :=
  exists_checkPm1Half_branch (v := 149)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_26 Table2Half_244_chunk_27

/-- Combined branch-and-bound certificate node `Table2Half_244_node_5`. -/
theorem Table2Half_244_node_5 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x459288471c8a2524414da01b1022408404040609081053a02e50409483010 10 c = true :=
  exists_checkPm1Half_branch (v := 213)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_25 Table2Half_244_node_4

/-- Combined branch-and-bound certificate node `Table2Half_244_node_6`. -/
theorem Table2Half_244_node_6 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x459288471c8a2524414da01b102240c404040609081053a02e50409483010 10 c = true :=
  exists_checkPm1Half_branch (v := 122)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_24 Table2Half_244_node_5

/-- Combined branch-and-bound certificate node `Table2Half_244_node_7`. -/
theorem Table2Half_244_node_7 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x459288471c8a2524414da01b182240c404040609081053a02e50409483010 10 c = true :=
  exists_checkPm1Half_branch (v := 143)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_23 Table2Half_244_node_6

/-- Combined branch-and-bound certificate node `Table2Half_244_node_8`. -/
theorem Table2Half_244_node_8 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x459288471c8a2524614da01b182240c404040609081053a02e50409483010 10 c = true :=
  exists_checkPm1Half_branch (v := 177)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_22 Table2Half_244_node_7

/-- Combined branch-and-bound certificate node `Table2Half_244_node_9`. -/
theorem Table2Half_244_node_9 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x43c281458c8a21b40169285a18a00002850d020b1014c3280ad040b0a1410 10 c = true :=
  exists_checkPm1Half_branch (v := 108)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_29 Table2Half_244_chunk_30

/-- Combined branch-and-bound certificate node `Table2Half_244_node_10`. -/
theorem Table2Half_244_node_10 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x43c281458c8a21b40169285a18a00082850d020b1014c3280ad040b0a1410 10 c = true :=
  exists_checkPm1Half_branch (v := 123)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_28 Table2Half_244_node_9

/-- Combined branch-and-bound certificate node `Table2Half_244_node_11`. -/
theorem Table2Half_244_node_11 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x45528065048b013400001805b00164029507011b181c552826d001b403000 10 c = true :=
  exists_checkPm1Half_branch (v := 64)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_35 Table2Half_244_chunk_36

/-- Combined branch-and-bound certificate node `Table2Half_244_node_12`. -/
theorem Table2Half_244_node_12 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x45528065048b013400001805b00164029507011b181c552826d001b403400 10 c = true :=
  exists_checkPm1Half_branch (v := 10)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_34 Table2Half_244_node_11

/-- Combined branch-and-bound certificate node `Table2Half_244_node_13`. -/
theorem Table2Half_244_node_13 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x45528065048b013400005805b00164029507011b181c552826d001b403400 10 c = true :=
  exists_checkPm1Half_branch (v := 162)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_33 Table2Half_244_node_12

/-- Combined branch-and-bound certificate node `Table2Half_244_node_14`. -/
theorem Table2Half_244_node_14 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x45528065048b013400005805b00164029507031b181c552826d001b403400 10 c = true :=
  exists_checkPm1Half_branch (v := 93)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_32 Table2Half_244_node_13

/-- Combined branch-and-bound certificate node `Table2Half_244_node_15`. -/
theorem Table2Half_244_node_15 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x45528065048b013400005805b00164829507031b181c552826d001b403400 10 c = true :=
  exists_checkPm1Half_branch (v := 123)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_31 Table2Half_244_node_14

/-- Combined branch-and-bound certificate node `Table2Half_244_node_16`. -/
theorem Table2Half_244_node_16 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5580a1610682000300a4280d901324e203070383011cd32026c0509403000 10 c = true :=
  exists_checkPm1Half_branch (v := 180)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_42 Table2Half_244_chunk_43

/-- Combined branch-and-bound certificate node `Table2Half_244_node_17`. -/
theorem Table2Half_244_node_17 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5580a1610682000300a4280d901324e20307038b011cd32026c0509403000 10 c = true :=
  exists_checkPm1Half_branch (v := 87)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_41 Table2Half_244_node_16

/-- Combined branch-and-bound certificate node `Table2Half_244_node_18`. -/
theorem Table2Half_244_node_18 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5580a1610682000300a4280d901324e20307038b011cd32026c0509413000 10 c = true :=
  exists_checkPm1Half_branch (v := 16)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_40 Table2Half_244_node_17

/-- Combined branch-and-bound certificate node `Table2Half_244_node_19`. -/
theorem Table2Half_244_node_19 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5580a1610682000320a4280d901324e20307038b011cd32026c0509413000 10 c = true :=
  exists_checkPm1Half_branch (v := 177)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_39 Table2Half_244_node_18

/-- Combined branch-and-bound certificate node `Table2Half_244_node_20`. -/
theorem Table2Half_244_node_20 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5580a1610682000320a4280d901324e20307038b011cd32026c0589413000 10 c = true :=
  exists_checkPm1Half_branch (v := 31)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_38 Table2Half_244_node_19

/-- Combined branch-and-bound certificate node `Table2Half_244_node_21`. -/
theorem Table2Half_244_node_21 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5192e1438e8385a50869b01728204040848002890918416006c2189091400 10 c = true :=
  exists_checkPm1Half_branch (v := 107)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_45 Table2Half_244_chunk_46

/-- Combined branch-and-bound certificate node `Table2Half_244_node_22`. -/
theorem Table2Half_244_node_22 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4102a845162201a3404da8030802000202102609091054a82242419023010 10 c = true :=
  exists_checkPm1Half_branch (v := 167)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_61 Table2Half_244_chunk_62

/-- Combined branch-and-bound certificate node `Table2Half_244_node_23`. -/
theorem Table2Half_244_node_23 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4102a845162201a3404da8030802000202102609091055a82242419023010 10 c = true :=
  exists_checkPm1Half_branch (v := 60)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_60 Table2Half_244_node_22

/-- Combined branch-and-bound certificate node `Table2Half_244_node_24`. -/
theorem Table2Half_244_node_24 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4102a845162201a3404da8130802000202102609091055a82242419023010 10 c = true :=
  exists_checkPm1Half_branch (v := 152)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_59 Table2Half_244_node_23

/-- Combined branch-and-bound certificate node `Table2Half_244_node_25`. -/
theorem Table2Half_244_node_25 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4102a845162201a3404da8130802000202102609091055a822424190a3010 10 c = true :=
  exists_checkPm1Half_branch (v := 19)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_58 Table2Half_244_node_24

/-- Combined branch-and-bound certificate node `Table2Half_244_node_26`. -/
theorem Table2Half_244_node_26 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4102ac45162201a3404da8130802000202102609091055a822424190a3010 10 c = true :=
  exists_checkPm1Half_branch (v := 222)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_57 Table2Half_244_node_25

/-- Combined branch-and-bound certificate node `Table2Half_244_node_27`. -/
theorem Table2Half_244_node_27 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4502ac45162201a3404da8130802000202102609091055a822424190a3010 10 c = true :=
  exists_checkPm1Half_branch (v := 238)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_56 Table2Half_244_node_26

/-- Combined branch-and-bound certificate node `Table2Half_244_node_28`. -/
theorem Table2Half_244_node_28 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4502ac47162201a3404da8130802000202102609091055a822424190a3010 10 c = true :=
  exists_checkPm1Half_branch (v := 213)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_55 Table2Half_244_node_27

/-- Combined branch-and-bound certificate node `Table2Half_244_node_29`. -/
theorem Table2Half_244_node_29 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4502ac47162201a7404da8130802000202102609091055a822424190a3010 10 c = true :=
  exists_checkPm1Half_branch (v := 182)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_54 Table2Half_244_node_28

/-- Combined branch-and-bound certificate node `Table2Half_244_node_30`. -/
theorem Table2Half_244_node_30 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4502ac47162201a7404da8130822000202102609091055a822424190a3010 10 c = true :=
  exists_checkPm1Half_branch (v := 137)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_53 Table2Half_244_node_29

/-- Combined branch-and-bound certificate node `Table2Half_244_node_31`. -/
theorem Table2Half_244_node_31 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4502ac47162201a7404da8130822000203102609091055a822424190a3010 10 c = true :=
  exists_checkPm1Half_branch (v := 108)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_52 Table2Half_244_node_30

/-- Combined branch-and-bound certificate node `Table2Half_244_node_32`. -/
theorem Table2Half_244_node_32 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4502ac47162211a7404da8130822000203102609091055a822424190a3010 10 c = true :=
  exists_checkPm1Half_branch (v := 192)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_51 Table2Half_244_node_31

/-- Combined branch-and-bound certificate node `Table2Half_244_node_33`. -/
theorem Table2Half_244_node_33 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4502ac4716a211a7404da8130822000203102609091055a822424190a3010 10 c = true :=
  exists_checkPm1Half_branch (v := 203)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_50 Table2Half_244_node_32

/-- Combined branch-and-bound certificate node `Table2Half_244_node_34`. -/
theorem Table2Half_244_node_34 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x4502ac4716a211a7404da8130822000203142609091055a822424190a3010 10 c = true :=
  exists_checkPm1Half_branch (v := 102)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_49 Table2Half_244_node_33

/-- Combined branch-and-bound certificate node `Table2Half_244_node_35`. -/
theorem Table2Half_244_node_35 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x431284610020910360889804988324061112221909304568064441b023410 10 c = true :=
  exists_checkPm1Half_branch (v := 147)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_67 Table2Half_244_chunk_68

/-- Combined branch-and-bound certificate node `Table2Half_244_node_36`. -/
theorem Table2Half_244_node_36 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x431284610020910360889804988324061116221909304568064441b023410 10 c = true :=
  exists_checkPm1Half_branch (v := 102)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_66 Table2Half_244_node_35

/-- Combined branch-and-bound certificate node `Table2Half_244_node_37`. -/
theorem Table2Half_244_node_37 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x43128461002091036088980498832406111622190930456806c441b023410 10 c = true :=
  exists_checkPm1Half_branch (v := 43)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_65 Table2Half_244_node_36

/-- Combined branch-and-bound certificate node `Table2Half_244_node_38`. -/
theorem Table2Half_244_node_38 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x43128461002091036088980498832486111622190930456806c441b023410 10 c = true :=
  exists_checkPm1Half_branch (v := 123)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_64 Table2Half_244_node_37

/-- Combined branch-and-bound certificate node `Table2Half_244_node_39`. -/
theorem Table2Half_244_node_39 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6300e5458cab012740eda01a0c3024c0149201821b0854a00c84180001080 10 c = true :=
  exists_checkPm1Half_branch (v := 196)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_71 Table2Half_244_chunk_72

/-- Combined branch-and-bound certificate node `Table2Half_244_node_40`. -/
theorem Table2Half_244_node_40 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5780a94104c281240080204c101324061106068b031c41292640499021080 10 c = true :=
  exists_checkPm1Half_branch (v := 57)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_80 Table2Half_244_chunk_81

/-- Combined branch-and-bound certificate node `Table2Half_244_node_41`. -/
theorem Table2Half_244_node_41 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5780a94104c281240080284c101324061106068b031c41292640499021080 10 c = true :=
  exists_checkPm1Half_branch (v := 159)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_79 Table2Half_244_node_40

/-- Combined branch-and-bound certificate node `Table2Half_244_node_42`. -/
theorem Table2Half_244_node_42 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5780a94104c281240080284c101324061186068b031c41292640499021080 10 c = true :=
  exists_checkPm1Half_branch (v := 107)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_78 Table2Half_244_node_41

/-- Combined branch-and-bound certificate node `Table2Half_244_node_43`. -/
theorem Table2Half_244_node_43 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5780a94104c281240080284c901324061186068b031c41292640499021080 10 c = true :=
  exists_checkPm1Half_branch (v := 147)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_77 Table2Half_244_node_42

/-- Combined branch-and-bound certificate node `Table2Half_244_node_44`. -/
theorem Table2Half_244_node_44 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x5780a94104c281240080284c901324061186068b031c41292640499031080 10 c = true :=
  exists_checkPm1Half_branch (v := 16)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_76 Table2Half_244_node_43

/-- Combined branch-and-bound certificate node `Table2Half_244_node_45`. -/
theorem Table2Half_244_node_45 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x6140c8631c8381240869a05688a2444615920391122c04c00040409401010 10 c = true :=
  exists_checkPm1Half_branch (v := 107)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_83 Table2Half_244_chunk_84

/-- Combined branch-and-bound certificate node `Table2Half_244_node_46`. -/
theorem Table2Half_244_node_46 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2240890204889122008922440892244011122489120440812040113020490 11 c = true :=
  exists_checkPm1Half_branch (v := 122)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_160 Table2Half_244_chunk_161

/-- Combined branch-and-bound certificate node `Table2Half_244_node_47`. -/
theorem Table2Half_244_node_47 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2240890204889122008922440892244011122489120440812044113020490 11 c = true :=
  exists_checkPm1Half_branch (v := 38)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_159 Table2Half_244_node_46

/-- Combined branch-and-bound certificate node `Table2Half_244_node_48`. -/
theorem Table2Half_244_node_48 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2240890204889122008922440892244011122489120444812044113020490 11 c = true :=
  exists_checkPm1Half_branch (v := 62)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_158 Table2Half_244_node_47

/-- Combined branch-and-bound certificate node `Table2Half_244_node_49`. -/
theorem Table2Half_244_node_49 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2240890204889122008922440892244011122489120444812244113020490 11 c = true :=
  exists_checkPm1Half_branch (v := 45)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_157 Table2Half_244_node_48

/-- Combined branch-and-bound certificate node `Table2Half_244_node_50`. -/
theorem Table2Half_244_node_50 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x2240890304889122008922440892244011122489120444812244113020490 11 c = true :=
  exists_checkPm1Half_branch (v := 212)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_156 Table2Half_244_node_49

/-- Combined branch-and-bound certificate node `Table2Half_244_node_51`. -/
theorem Table2Half_244_node_51 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3240890304889122008922440892244011122489120444812244113020490 11 c = true :=
  exists_checkPm1Half_branch (v := 240)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_155 Table2Half_244_node_50

/-- Combined branch-and-bound certificate node `Table2Half_244_node_52`. -/
theorem Table2Half_244_node_52 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3240890304c89122008922440892244011122489120444812244113020490 11 c = true :=
  exists_checkPm1Half_branch (v := 202)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_154 Table2Half_244_node_51

/-- Combined branch-and-bound certificate node `Table2Half_244_node_53`. -/
theorem Table2Half_244_node_53 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3240890304c89122008922440893244011122489120444812244113020490 11 c = true :=
  exists_checkPm1Half_branch (v := 132)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_153 Table2Half_244_node_52

/-- Combined branch-and-bound certificate node `Table2Half_244_node_54`. -/
theorem Table2Half_244_node_54 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3240890304c89122008932440893244011122489120444812244113020490 11 c = true :=
  exists_checkPm1Half_branch (v := 160)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_152 Table2Half_244_node_53

/-- Combined branch-and-bound certificate node `Table2Half_244_node_55`. -/
theorem Table2Half_244_node_55 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3240890304c89122008932440893244011122489122444812244113020490 11 c = true :=
  exists_checkPm1Half_branch (v := 73)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_151 Table2Half_244_node_54

/-- Combined branch-and-bound certificate node `Table2Half_244_node_56`. -/
theorem Table2Half_244_node_56 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3240890304c89122008932440893244011122489122444812244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 31)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_150 Table2Half_244_node_55

/-- Combined branch-and-bound certificate node `Table2Half_244_node_57`. -/
theorem Table2Half_244_node_57 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3340890304c89122008932440893244011122489122444812244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 236)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_149 Table2Half_244_node_56

/-- Combined branch-and-bound certificate node `Table2Half_244_node_58`. -/
theorem Table2Half_244_node_58 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3340890304c89122008932460893244011122489122444812244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 149)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_148 Table2Half_244_node_57

/-- Combined branch-and-bound certificate node `Table2Half_244_node_59`. -/
theorem Table2Half_244_node_59 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3340c90304c89122008932460893244011122489122444812244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 226)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_147 Table2Half_244_node_58

/-- Combined branch-and-bound certificate node `Table2Half_244_node_60`. -/
theorem Table2Half_244_node_60 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3340c90304c89122008932460893244411122489122444812244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 118)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_146 Table2Half_244_node_59

/-- Combined branch-and-bound certificate node `Table2Half_244_node_61`. -/
theorem Table2Half_244_node_61 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3340c90304c89122008932460893244411122489132444812244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 76)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_145 Table2Half_244_node_60

/-- Combined branch-and-bound certificate node `Table2Half_244_node_62`. -/
theorem Table2Half_244_node_62 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3340c90304c8912200c932460893244411122489132444812244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 170)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_144 Table2Half_244_node_61

/-- Combined branch-and-bound certificate node `Table2Half_244_node_63`. -/
theorem Table2Half_244_node_63 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3340c90304c8912200c932460893244411122489132444892244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 55)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_143 Table2Half_244_node_62

/-- Combined branch-and-bound certificate node `Table2Half_244_node_64`. -/
theorem Table2Half_244_node_64 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x3340c90304c8912600c932460893244411122489132444892244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 182)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_142 Table2Half_244_node_63

/-- Combined branch-and-bound certificate node `Table2Half_244_node_65`. -/
theorem Table2Half_244_node_65 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7340c90304c8912600c932460893244411122489132444892244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 242)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_141 Table2Half_244_node_64

/-- Combined branch-and-bound certificate node `Table2Half_244_node_66`. -/
theorem Table2Half_244_node_66 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7340c90304c8912600c932460c93244411122489132444892244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 142)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_140 Table2Half_244_node_65

end ForbiddenDifferences

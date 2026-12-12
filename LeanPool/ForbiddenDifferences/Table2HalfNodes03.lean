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

import LeanPool.ForbiddenDifferences.Table2HalfCerts36
import LeanPool.ForbiddenDifferences.Table2HalfCerts37
import LeanPool.ForbiddenDifferences.Table2HalfCerts38
import LeanPool.ForbiddenDifferences.Table2HalfCerts39
import LeanPool.ForbiddenDifferences.Table2HalfCerts40
import LeanPool.ForbiddenDifferences.Table2HalfCerts41
import LeanPool.ForbiddenDifferences.Table2HalfCerts42
import LeanPool.ForbiddenDifferences.Table2HalfCerts43
import LeanPool.ForbiddenDifferences.Table2HalfCerts44
import LeanPool.ForbiddenDifferences.Table2HalfCerts45
import LeanPool.ForbiddenDifferences.Table2HalfCerts46
import LeanPool.ForbiddenDifferences.Table2HalfCerts47
import LeanPool.ForbiddenDifferences.Table2HalfCerts48
import LeanPool.ForbiddenDifferences.Table2HalfCerts49
import LeanPool.ForbiddenDifferences.Table2HalfCerts50
import LeanPool.ForbiddenDifferences.Table2HalfCerts51
import LeanPool.ForbiddenDifferences.Table2HalfNodes02

/-!
# Halved Shifted-Prime Branch-and-Bound Tree Nodes (Part 3)

Combines verified certificate chunks via `exists_checkPm1Half_branch`.
-/

public section

namespace ForbiddenDifferences

/-- Combined branch-and-bound certificate node `Table2Half_250_node_3`. -/
theorem Table2Half_250_node_3 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112340c00304ca113600c932420cb20444901124891324c1092244093001490 12 c = true :=
  exists_checkPm1Half_branch (v := 137)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_247 Table2Half_250_node_2

/-- Combined branch-and-bound certificate node `Table2Half_250_node_4`. -/
theorem Table2Half_250_node_4 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112340c00304ca113600c932420cb20444901124891324c1092244493001490 12 c = true :=
  exists_checkPm1Half_branch (v := 34)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_246 Table2Half_250_node_3

/-- Combined branch-and-bound certificate node `Table2Half_250_node_5`. -/
theorem Table2Half_250_node_5 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112340c00304ca913600c932420cb20444901124891324c1092244493001490 12 c = true :=
  exists_checkPm1Half_branch (v := 195)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_245 Table2Half_250_node_4

/-- Combined branch-and-bound certificate node `Table2Half_250_node_6`. -/
theorem Table2Half_250_node_6 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112340c00304ca913600c932420cb20444901124891324c1892244493001490 12 c = true :=
  exists_checkPm1Half_branch (v := 59)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_244 Table2Half_250_node_5

/-- Combined branch-and-bound certificate node `Table2Half_250_node_7`. -/
theorem Table2Half_250_node_7 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112340c00304ca913600c932420cb22444901124891324c1892244493001490 12 c = true :=
  exists_checkPm1Half_branch (v := 129)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_243 Table2Half_250_node_6

/-- Combined branch-and-bound certificate node `Table2Half_250_node_8`. -/
theorem Table2Half_250_node_8 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112340c00304ca913600c932420cb22444901124891324c189224449b001490 12 c = true :=
  exists_checkPm1Half_branch (v := 27)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_242 Table2Half_250_node_7

/-- Combined branch-and-bound certificate node `Table2Half_250_node_9`. -/
theorem Table2Half_250_node_9 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112342c00304ca913600c932420cb22444901124891324c189224449b001490 12 c = true :=
  exists_checkPm1Half_branch (v := 229)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_241 Table2Half_250_node_8

/-- Combined branch-and-bound certificate node `Table2Half_250_node_10`. -/
theorem Table2Half_250_node_10 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112342c40304ca913600c932420cb22444901124891324c189224449b001490 12 c = true :=
  exists_checkPm1Half_branch (v := 222)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_240 Table2Half_250_node_9

/-- Combined branch-and-bound certificate node `Table2Half_250_node_11`. -/
theorem Table2Half_250_node_11 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112342c40304ca913600c932420cb22444901124891324c189224449b021490 12 c = true :=
  exists_checkPm1Half_branch (v := 17)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_239 Table2Half_250_node_10

/-- Combined branch-and-bound certificate node `Table2Half_250_node_12`. -/
theorem Table2Half_250_node_12 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112342c40304ca913620c932420cb22444901124891324c189224449b021490 12 c = true :=
  exists_checkPm1Half_branch (v := 177)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_238 Table2Half_250_node_11

/-- Combined branch-and-bound certificate node `Table2Half_250_node_13`. -/
theorem Table2Half_250_node_13 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112342c40304ca913620c932420cb22444901324891324c189224449b021490 12 c = true :=
  exists_checkPm1Half_branch (v := 101)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_237 Table2Half_250_node_12

/-- Combined branch-and-bound certificate node `Table2Half_250_node_14`. -/
theorem Table2Half_250_node_14 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112342c40304ca913620c932460cb22444901324891324c189224449b021490 12 c = true :=
  exists_checkPm1Half_branch (v := 150)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_236 Table2Half_250_node_13

/-- Combined branch-and-bound certificate node `Table2Half_250_node_15`. -/
theorem Table2Half_250_node_15 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x192342c40304ca913620c932460cb22444901324891324c189224449b021490 12 c = true :=
  exists_checkPm1Half_branch (v := 247)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_235 Table2Half_250_node_14

/-- Combined branch-and-bound certificate node `Table2Half_250_node_16`. -/
theorem Table2Half_250_node_16 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x192342c40304ca913620c932460cb22444901324891324c589224449b021490 12 c = true :=
  exists_checkPm1Half_branch (v := 62)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_234 Table2Half_250_node_15

/-- Combined branch-and-bound certificate node `Table2Half_250_node_17`. -/
theorem Table2Half_250_node_17 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x193342c40304ca913620c932460cb22444901324891324c589224449b021490 12 c = true :=
  exists_checkPm1Half_branch (v := 240)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_233 Table2Half_250_node_16

/-- Combined branch-and-bound certificate node `Table2Half_250_node_18`. -/
theorem Table2Half_250_node_18 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x193342cc0304ca913620c932460cb22444901324891324c589224449b021490 12 c = true :=
  exists_checkPm1Half_branch (v := 223)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_232 Table2Half_250_node_17

/-- Combined branch-and-bound certificate node `Table2Half_250_node_19`. -/
theorem Table2Half_250_node_19 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x193342cc0304ca913620c932460cb32444901324891324c589224449b021490 12 c = true :=
  exists_checkPm1Half_branch (v := 132)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_231 Table2Half_250_node_18

/-- Combined branch-and-bound certificate node `Table2Half_250_node_20`. -/
theorem Table2Half_250_node_20 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x193342cc0304ca913620c932460cb32444901324891324c589224449b421490 12 c = true :=
  exists_checkPm1Half_branch (v := 22)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_230 Table2Half_250_node_19

/-- Combined branch-and-bound certificate node `Table2Half_250_node_21`. -/
theorem Table2Half_250_node_21 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x197342cc0304ca913620c932460cb32444901324891324c589224449b421490 12 c = true :=
  exists_checkPm1Half_branch (v := 242)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_229 Table2Half_250_node_20

/-- Combined branch-and-bound certificate node `Table2Half_250_node_22`. -/
theorem Table2Half_250_node_22 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x197342cd0304ca913620c932460cb32444901324891324c589224449b421490 12 c = true :=
  exists_checkPm1Half_branch (v := 220)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_228 Table2Half_250_node_21

/-- Combined branch-and-bound certificate node `Table2Half_250_node_23`. -/
theorem Table2Half_250_node_23 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x197342cd0304ca913620c932460cb32444901324891324c589224459b421490 12 c = true :=
  exists_checkPm1Half_branch (v := 32)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_227 Table2Half_250_node_22

/-- Combined branch-and-bound certificate node `Table2Half_250_node_24`. -/
theorem Table2Half_250_node_24 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x197342cd0304ca913620c932460cb32444901324891334c589224459b421490 12 c = true :=
  exists_checkPm1Half_branch (v := 72)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_226 Table2Half_250_node_23

/-- Combined branch-and-bound certificate node `Table2Half_250_node_25`. -/
theorem Table2Half_250_node_25 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x197342cd0304ca913620c932460cb32444941324891334c589224459b421490 12 c = true :=
  exists_checkPm1Half_branch (v := 110)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_225 Table2Half_250_node_24

/-- Combined branch-and-bound certificate node `Table2Half_250_node_26`. -/
theorem Table2Half_250_node_26 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x197342cd0304ca913620c932460cb32444941324891b34c589224459b421490 12 c = true :=
  exists_checkPm1Half_branch (v := 79)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_224 Table2Half_250_node_25

/-- Combined branch-and-bound certificate node `Table2Half_250_node_27`. -/
theorem Table2Half_250_node_27 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x197342cd0304ca913620c932460cb32444941324891b34c589224459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 13)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_223 Table2Half_250_node_26

/-- Combined branch-and-bound certificate node `Table2Half_250_node_28`. -/
theorem Table2Half_250_node_28 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd0304ca913620c932460cb32444941324891b34c589224459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 246)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_222 Table2Half_250_node_27

/-- Combined branch-and-bound certificate node `Table2Half_250_node_29`. -/
theorem Table2Half_250_node_29 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd0304ca913620c932560cb32444941324891b34c589224459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 152)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_221 Table2Half_250_node_28

/-- Combined branch-and-bound certificate node `Table2Half_250_node_30`. -/
theorem Table2Half_250_node_30 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd0304ca913620c932560cb32444941324891b34c589225459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 40)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_220 Table2Half_250_node_29

/-- Combined branch-and-bound certificate node `Table2Half_250_node_31`. -/
theorem Table2Half_250_node_31 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd0304ea913620c932560cb32444941324891b34c589225459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 201)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_219 Table2Half_250_node_30

/-- Combined branch-and-bound certificate node `Table2Half_250_node_32`. -/
theorem Table2Half_250_node_32 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd4304ea913620c932560cb32444941324891b34c589225459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 218)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_218 Table2Half_250_node_31

/-- Combined branch-and-bound certificate node `Table2Half_250_node_33`. -/
theorem Table2Half_250_node_33 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd4304ea913620c932560cb32444951324891b34c589225459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 108)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_217 Table2Half_250_node_32

/-- Combined branch-and-bound certificate node `Table2Half_250_node_34`. -/
theorem Table2Half_250_node_34 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd4704ea913620c932560cb32444951324891b34c589225459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 214)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_216 Table2Half_250_node_33

/-- Combined branch-and-bound certificate node `Table2Half_250_node_35`. -/
theorem Table2Half_250_node_35 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd4704ea913620c932560cb32444951325891b34c589225459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 92)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_215 Table2Half_250_node_34

/-- Combined branch-and-bound certificate node `Table2Half_250_node_36`. -/
theorem Table2Half_250_node_36 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd4704ea913620e932560cb32444951325891b34c589225459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 169)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_214 Table2Half_250_node_35

/-- Combined branch-and-bound certificate node `Table2Half_250_node_37`. -/
theorem Table2Half_250_node_37 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd4704ea913620e932560cb32544951325891b34c589225459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 124)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_213 Table2Half_250_node_36

/-- Combined branch-and-bound certificate node `Table2Half_250_node_38`. -/
theorem Table2Half_250_node_38 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd4704ea913620e9b2560cb32544951325891b34c589225459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 163)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_212 Table2Half_250_node_37

/-- Combined branch-and-bound certificate node `Table2Half_250_node_39`. -/
theorem Table2Half_250_node_39 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd4704ea913620e9b2560cb32546951325891b34c589225459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 117)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_211 Table2Half_250_node_38

/-- Combined branch-and-bound certificate node `Table2Half_250_node_40`. -/
theorem Table2Half_250_node_40 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd4704ea913620e9b2560cb32546951327891b34c589225459b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 93)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_210 Table2Half_250_node_39

/-- Combined branch-and-bound certificate node `Table2Half_250_node_41`. -/
theorem Table2Half_250_node_41 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342cd4704ea913620e9b2560cb32546951327891b34c589225659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 37)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_209 Table2Half_250_node_40

/-- Combined branch-and-bound certificate node `Table2Half_250_node_42`. -/
theorem Table2Half_250_node_42 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4704ea913620e9b2560cb32546951327891b34c589225659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 225)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_208 Table2Half_250_node_41

/-- Combined branch-and-bound certificate node `Table2Half_250_node_43`. -/
theorem Table2Half_250_node_43 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4704ea913720e9b2560cb32546951327891b34c589225659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 180)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_207 Table2Half_250_node_42

/-- Combined branch-and-bound certificate node `Table2Half_250_node_44`. -/
theorem Table2Half_250_node_44 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4704ea913720e9b2560cb32546951327891b34c5892a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 47)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_206 Table2Half_250_node_43

/-- Combined branch-and-bound certificate node `Table2Half_250_node_45`. -/
theorem Table2Half_250_node_45 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4704ea913720e9ba560cb32546951327891b34c5892a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 159)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_205 Table2Half_250_node_44

/-- Combined branch-and-bound certificate node `Table2Half_250_node_46`. -/
theorem Table2Half_250_node_46 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4704ea913720e9ba560cb32546951327891b34c5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 57)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_204 Table2Half_250_node_45

/-- Combined branch-and-bound certificate node `Table2Half_250_node_47`. -/
theorem Table2Half_250_node_47 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4704eb913720e9ba560cb32546951327891b34c5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 196)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_203 Table2Half_250_node_46

/-- Combined branch-and-bound certificate node `Table2Half_250_node_48`. -/
theorem Table2Half_250_node_48 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4714eb913720e9ba560cb32546951327891b34c5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 208)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_202 Table2Half_250_node_47

/-- Combined branch-and-bound certificate node `Table2Half_250_node_49`. -/
theorem Table2Half_250_node_49 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4714eb913720e9ba561cb32546951327891b34c5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 144)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_201 Table2Half_250_node_48

/-- Combined branch-and-bound certificate node `Table2Half_250_node_50`. -/
theorem Table2Half_250_node_50 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4714eb913720e9ba561cb32546951327891b34d5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 64)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_200 Table2Half_250_node_49

/-- Combined branch-and-bound certificate node `Table2Half_250_node_51`. -/
theorem Table2Half_250_node_51 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4714eb913720e9ba561cb32546971327891b34d5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 109)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_199 Table2Half_250_node_50

/-- Combined branch-and-bound certificate node `Table2Half_250_node_52`. -/
theorem Table2Half_250_node_52 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4714eb913728e9ba561cb32546971327891b34d5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 175)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_198 Table2Half_250_node_51

/-- Combined branch-and-bound certificate node `Table2Half_250_node_53`. -/
theorem Table2Half_250_node_53 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4714eb913728e9ba561cb32546971727891b34d5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 102)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_197 Table2Half_250_node_52

/-- Combined branch-and-bound certificate node `Table2Half_250_node_54`. -/
theorem Table2Half_250_node_54 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d7342ed4714eb913728e9ba561cb32546971727891b3cd5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 71)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_196 Table2Half_250_node_53

/-- Combined branch-and-bound certificate node `Table2Half_250_node_55`. -/
theorem Table2Half_250_node_55 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed4714eb913728e9ba561cb32546971727891b3cd5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 235)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_195 Table2Half_250_node_54

/-- Combined branch-and-bound certificate node `Table2Half_250_node_56`. -/
theorem Table2Half_250_node_56 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed4714eb913728e9ba569cb32546971727891b3cd5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 147)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_194 Table2Half_250_node_55

/-- Combined branch-and-bound certificate node `Table2Half_250_node_57`. -/
theorem Table2Half_250_node_57 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed4714eb913728e9ba569cb36546971727891b3cd5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 130)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_193 Table2Half_250_node_56

/-- Combined branch-and-bound certificate node `Table2Half_250_node_58`. -/
theorem Table2Half_250_node_58 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed4714eb91b728e9ba569cb36546971727891b3cd5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 187)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_192 Table2Half_250_node_57

/-- Combined branch-and-bound certificate node `Table2Half_250_node_59`. -/
theorem Table2Half_250_node_59 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed4714eb91b728e9ba569cb365469717278b1b3cd5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 85)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_191 Table2Half_250_node_58

/-- Combined branch-and-bound certificate node `Table2Half_250_node_60`. -/
theorem Table2Half_250_node_60 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed4714eb91b728e9ba569cb365469797278b1b3cd5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 107)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_190 Table2Half_250_node_59

/-- Combined branch-and-bound certificate node `Table2Half_250_node_61`. -/
theorem Table2Half_250_node_61 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed4714eb91b728e9ba569cb365469797279b1b3cd5a92a5659b423490 12 c = true :=
  exists_checkPm1Half_branch (v := 88)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_189 Table2Half_250_node_60

/-- Combined branch-and-bound certificate node `Table2Half_250_node_62`. -/
theorem Table2Half_250_node_62 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed4714eb91b728e9ba569cb365469797279b1b3cd5a92a5659b433490 12 c = true :=
  exists_checkPm1Half_branch (v := 16)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_188 Table2Half_250_node_61

/-- Combined branch-and-bound certificate node `Table2Half_250_node_63`. -/
theorem Table2Half_250_node_63 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed6714eb91b728e9ba569cb365469797279b1b3cd5a92a5659b433490 12 c = true :=
  exists_checkPm1Half_branch (v := 217)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_187 Table2Half_250_node_62

/-- Combined branch-and-bound certificate node `Table2Half_250_node_64`. -/
theorem Table2Half_250_node_64 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed6714eb91b728e9ba569cb365469797279b1b3cd5a92ad659b433490 12 c = true :=
  exists_checkPm1Half_branch (v := 43)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_186 Table2Half_250_node_63

/-- Combined branch-and-bound certificate node `Table2Half_250_node_65`. -/
theorem Table2Half_250_node_65 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed6714eb91b728e9ba5e9cb365469797279b1b3cd5a92ad659b433490 12 c = true :=
  exists_checkPm1Half_branch (v := 151)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_185 Table2Half_250_node_64

/-- Combined branch-and-bound certificate node `Table2Half_250_node_66`. -/
theorem Table2Half_250_node_66 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed6794eb91b728e9ba5e9cb365469797279b1b3cd5a92ad659b433490 12 c = true :=
  exists_checkPm1Half_branch (v := 211)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_184 Table2Half_250_node_65

/-- Combined branch-and-bound certificate node `Table2Half_250_node_67`. -/
theorem Table2Half_250_node_67 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed679ceb91b728e9ba5e9cb365469797279b1b3cd5a92ad659b433490 12 c = true :=
  exists_checkPm1Half_branch (v := 207)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_183 Table2Half_250_node_66

/-- Combined branch-and-bound certificate node `Table2Half_250_node_68`. -/
theorem Table2Half_250_node_68 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed679ceb91b728e9ba5e9cb365c69797279b1b3cd5a92ad659b433490 12 c = true :=
  exists_checkPm1Half_branch (v := 123)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_182 Table2Half_250_node_67

/-- Combined branch-and-bound certificate node `Table2Half_250_node_69`. -/
theorem Table2Half_250_node_69 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed679ceb91b728e9ba5e9cb365c69797279b1b3cd5a92ad659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 19)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_181 Table2Half_250_node_68

/-- Combined branch-and-bound certificate node `Table2Half_250_node_70`. -/
theorem Table2Half_250_node_70 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed679ceb91b768e9ba5e9cb365c69797279b1b3cd5a92ad659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 178)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_180 Table2Half_250_node_69

/-- Combined branch-and-bound certificate node `Table2Half_250_node_71`. -/
theorem Table2Half_250_node_71 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed679ceb91b768e9ba5e9cb365c69797279b1b3cd5a92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 46)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_179 Table2Half_250_node_70

/-- Combined branch-and-bound certificate node `Table2Half_250_node_72`. -/
theorem Table2Half_250_node_72 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d73c2ed679ceb91b768e9ba5e9cb365c69797279b1b3cd5e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 58)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_178 Table2Half_250_node_71

/-- Combined branch-and-bound certificate node `Table2Half_250_node_73`. -/
theorem Table2Half_250_node_73 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77c2ed679ceb91b768e9ba5e9cb365c69797279b1b3cd5e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 238)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_177 Table2Half_250_node_72

/-- Combined branch-and-bound certificate node `Table2Half_250_node_74`. -/
theorem Table2Half_250_node_74 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77c2ed679ceb91b768edba5e9cb365c69797279b1b3cd5e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 166)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_176 Table2Half_250_node_73

/-- Combined branch-and-bound certificate node `Table2Half_250_node_75`. -/
theorem Table2Half_250_node_75 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77c2ed679ceb91b768edba5e9cb365e69797279b1b3cd5e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 121)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_175 Table2Half_250_node_74

/-- Combined branch-and-bound certificate node `Table2Half_250_node_76`. -/
theorem Table2Half_250_node_76 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679ceb91b768edba5e9cb365e69797279b1b3cd5e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 232)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_174 Table2Half_250_node_75

/-- Combined branch-and-bound certificate node `Table2Half_250_node_77`. -/
theorem Table2Half_250_node_77 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679eeb91b768edba5e9cb365e69797279b1b3cd5e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 205)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_173 Table2Half_250_node_76

/-- Combined branch-and-bound certificate node `Table2Half_250_node_78`. -/
theorem Table2Half_250_node_78 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679eeb91b768edba5ebcb365e69797279b1b3cd5e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 145)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_172 Table2Half_250_node_77

/-- Combined branch-and-bound certificate node `Table2Half_250_node_79`. -/
theorem Table2Half_250_node_79 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679eeb91b768edba5fbcb365e69797279b1b3cd5e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 148)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_171 Table2Half_250_node_78

/-- Combined branch-and-bound certificate node `Table2Half_250_node_80`. -/
theorem Table2Half_250_node_80 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679eeb91b768edba5fbcb365e6979f279b1b3cd5e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 103)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_170 Table2Half_250_node_79

/-- Combined branch-and-bound certificate node `Table2Half_250_node_81`. -/
theorem Table2Half_250_node_81 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679eeb95b768edba5fbcb365e6979f279b1b3cd5e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 190)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_169 Table2Half_250_node_80

/-- Combined branch-and-bound certificate node `Table2Half_250_node_82`. -/
theorem Table2Half_250_node_82 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x1d77d2ed679eeb95b768edba5fbcb365e6979f279b1b3cd7e92ed659b4b3490 12 c = true :=
  exists_checkPm1Half_branch (v := 61)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_168 Table2Half_250_node_81

end ForbiddenDifferences

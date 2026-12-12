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

import LeanPool.ForbiddenDifferences.Table2HalfCerts06
import LeanPool.ForbiddenDifferences.Table2HalfCerts08
import LeanPool.ForbiddenDifferences.Table2HalfCerts09
import LeanPool.ForbiddenDifferences.Table2HalfCerts10
import LeanPool.ForbiddenDifferences.Table2HalfCerts12
import LeanPool.ForbiddenDifferences.Table2HalfCerts13
import LeanPool.ForbiddenDifferences.Table2HalfCerts14
import LeanPool.ForbiddenDifferences.Table2HalfCerts15
import LeanPool.ForbiddenDifferences.Table2HalfCerts16
import LeanPool.ForbiddenDifferences.Table2HalfCerts17
import LeanPool.ForbiddenDifferences.Table2HalfCerts18
import LeanPool.ForbiddenDifferences.Table2HalfCerts19
import LeanPool.ForbiddenDifferences.Table2HalfCerts20
import LeanPool.ForbiddenDifferences.Table2HalfCerts21
import LeanPool.ForbiddenDifferences.Table2HalfCerts22
import LeanPool.ForbiddenDifferences.Table2HalfCerts23
import LeanPool.ForbiddenDifferences.Table2HalfCerts24
import LeanPool.ForbiddenDifferences.Table2HalfCerts25
import LeanPool.ForbiddenDifferences.Table2HalfCerts26
import LeanPool.ForbiddenDifferences.Table2HalfCerts27
import LeanPool.ForbiddenDifferences.Table2HalfCerts28
import LeanPool.ForbiddenDifferences.Table2HalfCerts29
import LeanPool.ForbiddenDifferences.Table2HalfCerts30
import LeanPool.ForbiddenDifferences.Table2HalfCerts31
import LeanPool.ForbiddenDifferences.Table2HalfCerts51
import LeanPool.ForbiddenDifferences.Table2HalfCerts52
import LeanPool.ForbiddenDifferences.Table2HalfNodes01

/-!
# Halved Shifted-Prime Branch-and-Bound Tree Nodes (Part 2)

Combines verified certificate chunks via `exists_checkPm1Half_branch`.
-/

public section

namespace ForbiddenDifferences

/-- Combined branch-and-bound certificate node `Table2Half_244_node_67`. -/
theorem Table2Half_244_node_67 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7340c90304c8912600c932460c93244411122489132445892244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 60)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_139 Table2Half_244_node_66

/-- Combined branch-and-bound certificate node `Table2Half_244_node_68`. -/
theorem Table2Half_244_node_68 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7340c90304c8913600c932460c93244411122489132445892244193020490 11 c = true :=
  exists_checkPm1Half_branch (v := 184)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_138 Table2Half_244_node_67

/-- Combined branch-and-bound certificate node `Table2Half_244_node_69`. -/
theorem Table2Half_244_node_69 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7340c90304c8913600c932460c93244411122489132445892244593020490 11 c = true :=
  exists_checkPm1Half_branch (v := 34)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_137 Table2Half_244_node_68

/-- Combined branch-and-bound certificate node `Table2Half_244_node_70`. -/
theorem Table2Half_244_node_70 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342c90304c8913600c932460c93244411122489132445892244593020490 11 c = true :=
  exists_checkPm1Half_branch (v := 229)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_136 Table2Half_244_node_69

/-- Combined branch-and-bound certificate node `Table2Half_244_node_71`. -/
theorem Table2Half_244_node_71 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342c90304c8913620c932460c93244411122489132445892244593020490 11 c = true :=
  exists_checkPm1Half_branch (v := 177)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_135 Table2Half_244_node_70

/-- Combined branch-and-bound certificate node `Table2Half_244_node_72`. -/
theorem Table2Half_244_node_72 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd0304c8913620c932460c93244411122489132445892244593020490 11 c = true :=
  exists_checkPm1Half_branch (v := 222)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_134 Table2Half_244_node_71

/-- Combined branch-and-bound certificate node `Table2Half_244_node_73`. -/
theorem Table2Half_244_node_73 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd0304c8913620c932460c93244411132489132445892244593020490 11 c = true :=
  exists_checkPm1Half_branch (v := 100)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_133 Table2Half_244_node_72

/-- Combined branch-and-bound certificate node `Table2Half_244_node_74`. -/
theorem Table2Half_244_node_74 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd0304c8913620c932460c9324441113248913244589224459b020490 11 c = true :=
  exists_checkPm1Half_branch (v := 27)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_132 Table2Half_244_node_73

/-- Combined branch-and-bound certificate node `Table2Half_244_node_75`. -/
theorem Table2Half_244_node_75 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd0304c8913620c932460c9324441113248913344589224459b020490 11 c = true :=
  exists_checkPm1Half_branch (v := 72)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_131 Table2Half_244_node_74

/-- Combined branch-and-bound certificate node `Table2Half_244_node_76`. -/
theorem Table2Half_244_node_76 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd0304c8913620c932460c9324441113248913344589224459b021490 11 c = true :=
  exists_checkPm1Half_branch (v := 12)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_130 Table2Half_244_node_75

/-- Combined branch-and-bound certificate node `Table2Half_244_node_77`. -/
theorem Table2Half_244_node_77 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd0304ca913620c932460c9324441113248913344589224459b021490 11 c = true :=
  exists_checkPm1Half_branch (v := 197)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_129 Table2Half_244_node_76

/-- Combined branch-and-bound certificate node `Table2Half_244_node_78`. -/
theorem Table2Half_244_node_78 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd0304ca913620c9b2460c9324441113248913344589224459b021490 11 c = true :=
  exists_checkPm1Half_branch (v := 163)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_128 Table2Half_244_node_77

/-- Combined branch-and-bound certificate node `Table2Half_244_node_79`. -/
theorem Table2Half_244_node_79 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd0304ca913620c9b2460c932444111324891b344589224459b021490 11 c = true :=
  exists_checkPm1Half_branch (v := 79)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_127 Table2Half_244_node_78

/-- Combined branch-and-bound certificate node `Table2Half_244_node_80`. -/
theorem Table2Half_244_node_80 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd0304ca913620c9b2460c932444111324891b34c589224459b021490 11 c = true :=
  exists_checkPm1Half_branch (v := 67)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_126 Table2Half_244_node_79

/-- Combined branch-and-bound certificate node `Table2Half_244_node_81`. -/
theorem Table2Half_244_node_81 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd0304ca913620c9b2460c932444151324891b34c589224459b021490 11 c = true :=
  exists_checkPm1Half_branch (v := 110)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_125 Table2Half_244_node_80

/-- Combined branch-and-bound certificate node `Table2Half_244_node_82`. -/
theorem Table2Half_244_node_82 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd0304ca913620c9b2460c932444151324891b34c589224459b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 13)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_124 Table2Half_244_node_81

/-- Combined branch-and-bound certificate node `Table2Half_244_node_83`. -/
theorem Table2Half_244_node_83 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4304ca913620c9b2460c932444151324891b34c589224459b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 218)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_123 Table2Half_244_node_82

/-- Combined branch-and-bound certificate node `Table2Half_244_node_84`. -/
theorem Table2Half_244_node_84 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4304ca913620c9b2460c932444151324891b34c589225459b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 40)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_122 Table2Half_244_node_83

/-- Combined branch-and-bound certificate node `Table2Half_244_node_85`. -/
theorem Table2Half_244_node_85 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4304ea913620c9b2460c932444151324891b34c589225459b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 201)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_121 Table2Half_244_node_84

/-- Combined branch-and-bound certificate node `Table2Half_244_node_86`. -/
theorem Table2Half_244_node_86 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4304ea913620c9b2560c932444151324891b34c589225459b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 152)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_120 Table2Half_244_node_85

/-- Combined branch-and-bound certificate node `Table2Half_244_node_87`. -/
theorem Table2Half_244_node_87 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4304ea913620c9b2560cb32444151324891b34c589225459b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 137)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_119 Table2Half_244_node_86

/-- Combined branch-and-bound certificate node `Table2Half_244_node_88`. -/
theorem Table2Half_244_node_88 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4304ea913620c9b2560cb32444151325891b34c589225459b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 92)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_118 Table2Half_244_node_87

/-- Combined branch-and-bound certificate node `Table2Half_244_node_89`. -/
theorem Table2Half_244_node_89 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704ea913620c9b2560cb32444151325891b34c589225459b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 214)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_117 Table2Half_244_node_88

/-- Combined branch-and-bound certificate node `Table2Half_244_node_90`. -/
theorem Table2Half_244_node_90 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704ea913620e9b2560cb32444151325891b34c589225459b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 169)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_116 Table2Half_244_node_89

/-- Combined branch-and-bound certificate node `Table2Half_244_node_91`. -/
theorem Table2Half_244_node_91 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704ea913620e9b2560cb32444151325891b34c589225659b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 37)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_115 Table2Half_244_node_90

/-- Combined branch-and-bound certificate node `Table2Half_244_node_92`. -/
theorem Table2Half_244_node_92 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704ea913620e9b2560cb32544151325891b34c589225659b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 124)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_114 Table2Half_244_node_91

/-- Combined branch-and-bound certificate node `Table2Half_244_node_93`. -/
theorem Table2Half_244_node_93 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704ea913620e9b2560cb32546151325891b34c589225659b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 117)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_113 Table2Half_244_node_92

/-- Combined branch-and-bound certificate node `Table2Half_244_node_94`. -/
theorem Table2Half_244_node_94 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913620e9b2560cb32546151325891b34c589225659b023490 11 c = true :=
  exists_checkPm1Half_branch (v := 196)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_112 Table2Half_244_node_93

/-- Combined branch-and-bound certificate node `Table2Half_244_node_95`. -/
theorem Table2Half_244_node_95 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913620e9b2560cb32546151325891b34c589225659b033490 11 c = true :=
  exists_checkPm1Half_branch (v := 16)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_111 Table2Half_244_node_94

/-- Combined branch-and-bound certificate node `Table2Half_244_node_96`. -/
theorem Table2Half_244_node_96 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913720e9b2560cb32546151325891b34c589225659b033490 11 c = true :=
  exists_checkPm1Half_branch (v := 180)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_110 Table2Half_244_node_95

/-- Combined branch-and-bound certificate node `Table2Half_244_node_97`. -/
theorem Table2Half_244_node_97 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913720e9b2560cb32546171325891b34c589225659b033490 11 c = true :=
  exists_checkPm1Half_branch (v := 109)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_109 Table2Half_244_node_96

/-- Combined branch-and-bound certificate node `Table2Half_244_node_98`. -/
theorem Table2Half_244_node_98 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913720e9b2560cb32546171327891b34c589225659b033490 11 c = true :=
  exists_checkPm1Half_branch (v := 93)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_108 Table2Half_244_node_97

/-- Combined branch-and-bound certificate node `Table2Half_244_node_99`. -/
theorem Table2Half_244_node_99 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913720e9b2560cb32546171327891b34c5a9225659b033490 11 c = true :=
  exists_checkPm1Half_branch (v := 57)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_107 Table2Half_244_node_98

/-- Combined branch-and-bound certificate node `Table2Half_244_node_100`. -/
theorem Table2Half_244_node_100 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913720e9b2560cb32546171327891b34c5a92a5659b033490 11 c = true :=
  exists_checkPm1Half_branch (v := 47)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_106 Table2Half_244_node_99

/-- Combined branch-and-bound certificate node `Table2Half_244_node_101`. -/
theorem Table2Half_244_node_101 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913720e9b2560cb32546171327891b34c5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 22)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_105 Table2Half_244_node_100

/-- Combined branch-and-bound certificate node `Table2Half_244_node_102`. -/
theorem Table2Half_244_node_102 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913720e9ba560cb32546171327891b34c5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 159)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_104 Table2Half_244_node_101

/-- Combined branch-and-bound certificate node `Table2Half_244_node_103`. -/
theorem Table2Half_244_node_103 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913728e9ba560cb32546171327891b34c5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 175)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_103 Table2Half_244_node_102

/-- Combined branch-and-bound certificate node `Table2Half_244_node_104`. -/
theorem Table2Half_244_node_104 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913728e9ba560cb36546171327891b34c5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 130)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_102 Table2Half_244_node_103

/-- Combined branch-and-bound certificate node `Table2Half_244_node_105`. -/
theorem Table2Half_244_node_105 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913728e9ba560cb36546971327891b34c5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 115)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_101 Table2Half_244_node_104

/-- Combined branch-and-bound certificate node `Table2Half_244_node_106`. -/
theorem Table2Half_244_node_106 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913728e9ba560cb36546971327991b34c5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 88)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_100 Table2Half_244_node_105

/-- Combined branch-and-bound certificate node `Table2Half_244_node_107`. -/
theorem Table2Half_244_node_107 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342cd4704eb913728e9ba560cb36546971327991b3cc5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 71)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_99 Table2Half_244_node_106

/-- Combined branch-and-bound certificate node `Table2Half_244_node_108`. -/
theorem Table2Half_244_node_108 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342ed4704eb913728e9ba560cb36546971327991b3cc5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 225)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_98 Table2Half_244_node_107

/-- Combined branch-and-bound certificate node `Table2Half_244_node_109`. -/
theorem Table2Half_244_node_109 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342ed4704eb913728e9ba560cb36546971327991b3cd5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 64)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_97 Table2Half_244_node_108

/-- Combined branch-and-bound certificate node `Table2Half_244_node_110`. -/
theorem Table2Half_244_node_110 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342ed4714eb913728e9ba560cb36546971327991b3cd5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 208)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_96 Table2Half_244_node_109

/-- Combined branch-and-bound certificate node `Table2Half_244_node_111`. -/
theorem Table2Half_244_node_111 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342ed4714eb913728e9ba560cb36546979327991b3cd5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 107)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_95 Table2Half_244_node_110

/-- Combined branch-and-bound certificate node `Table2Half_244_node_112`. -/
theorem Table2Half_244_node_112 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x7342ed4714eb913728e9ba568cb36546979327991b3cd5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 147)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_94 Table2Half_244_node_111

/-- Combined branch-and-bound certificate node `Table2Half_244_node_113`. -/
theorem Table2Half_244_node_113 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x73c2ed4714eb913728e9ba568cb36546979327991b3cd5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 235)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_93 Table2Half_244_node_112

/-- Combined branch-and-bound certificate node `Table2Half_244_node_114`. -/
theorem Table2Half_244_node_114 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x73c2ed4714eb913728e9ba568cb36546979727991b3cd5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 102)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_92 Table2Half_244_node_113

/-- Combined branch-and-bound certificate node `Table2Half_244_node_115`. -/
theorem Table2Half_244_node_115 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x73c2ed6714eb913728e9ba568cb36546979727991b3cd5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 217)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_91 Table2Half_244_node_114

/-- Combined branch-and-bound certificate node `Table2Half_244_node_116`. -/
theorem Table2Half_244_node_116 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x73c2ed6714eb913728e9ba569cb36546979727991b3cd5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 144)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_90 Table2Half_244_node_115

/-- Combined branch-and-bound certificate node `Table2Half_244_node_117`. -/
theorem Table2Half_244_node_117 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x73c2ed6794eb913728e9ba569cb36546979727991b3cd5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 211)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_89 Table2Half_244_node_116

/-- Combined branch-and-bound certificate node `Table2Half_244_node_118`. -/
theorem Table2Half_244_node_118 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x73c2ed6794eb913728e9ba5e9cb36546979727991b3cd5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 151)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_88 Table2Half_244_node_117

/-- Combined branch-and-bound certificate node `Table2Half_244_node_119`. -/
theorem Table2Half_244_node_119 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x73c2ed6794eb913728e9ba5e9cb365469797279b1b3cd5a92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 85)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_87 Table2Half_244_node_118

/-- Combined branch-and-bound certificate node `Table2Half_244_node_120`. -/
theorem Table2Half_244_node_120 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x73c2ed6794eb913728e9ba5e9cb365469797279b1b3cd5e92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 58)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_86 Table2Half_244_node_119

/-- Combined branch-and-bound certificate node `Table2Half_244_node_121`. -/
theorem Table2Half_244_node_121 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x73c2ed679ceb913728e9ba5e9cb365469797279b1b3cd5e92a5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 207)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_85 Table2Half_244_node_120

/-- Combined branch-and-bound certificate node `Table2Half_244_node_122`. -/
theorem Table2Half_244_node_122 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x73c2ed679ceb913728e9ba5e9cb365469797279b1b3cd5e92e5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 46)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_node_45 Table2Half_244_node_121

/-- Combined branch-and-bound certificate node `Table2Half_244_node_123`. -/
theorem Table2Half_244_node_123 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77c2ed679ceb913728e9ba5e9cb365469797279b1b3cd5e92e5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 238)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_82 Table2Half_244_node_122

/-- Combined branch-and-bound certificate node `Table2Half_244_node_124`. -/
theorem Table2Half_244_node_124 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77c2ed679ceb913768e9ba5e9cb365469797279b1b3cd5e92e5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 178)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_node_44 Table2Half_244_node_123

/-- Combined branch-and-bound certificate node `Table2Half_244_node_125`. -/
theorem Table2Half_244_node_125 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77c2ed679ceb913768edba5e9cb365469797279b1b3cd5e92e5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 166)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_75 Table2Half_244_node_124

/-- Combined branch-and-bound certificate node `Table2Half_244_node_126`. -/
theorem Table2Half_244_node_126 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77c2ed679ceb913768edba5e9cb365c69797279b1b3cd5e92e5659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 123)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_74 Table2Half_244_node_125

/-- Combined branch-and-bound certificate node `Table2Half_244_node_127`. -/
theorem Table2Half_244_node_127 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77c2ed679ceb913768edba5e9cb365c69797279b1b3cd5e92ed659b433490 11 c = true :=
  exists_checkPm1Half_branch (v := 43)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_73 Table2Half_244_node_126

/-- Combined branch-and-bound certificate node `Table2Half_244_node_128`. -/
theorem Table2Half_244_node_128 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77c2ed679ceb913768edba5e9cb365c69797279b1b3cd5e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 19)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_node_39 Table2Half_244_node_127

/-- Combined branch-and-bound certificate node `Table2Half_244_node_129`. -/
theorem Table2Half_244_node_129 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77c2ed679ceb91b768edba5e9cb365c69797279b1b3cd5e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 187)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_70 Table2Half_244_node_128

/-- Combined branch-and-bound certificate node `Table2Half_244_node_130`. -/
theorem Table2Half_244_node_130 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679ceb91b768edba5e9cb365c69797279b1b3cd5e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 232)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_69 Table2Half_244_node_129

/-- Combined branch-and-bound certificate node `Table2Half_244_node_131`. -/
theorem Table2Half_244_node_131 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eeb91b768edba5e9cb365c69797279b1b3cd5e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 205)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_node_38 Table2Half_244_node_130

/-- Combined branch-and-bound certificate node `Table2Half_244_node_132`. -/
theorem Table2Half_244_node_132 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eeb91b768edba5f9cb365c69797279b1b3cd5e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 148)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_63 Table2Half_244_node_131

/-- Combined branch-and-bound certificate node `Table2Half_244_node_133`. -/
theorem Table2Half_244_node_133 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eeb91b768edba5f9cb365e69797279b1b3cd5e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 121)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_node_34 Table2Half_244_node_132

/-- Combined branch-and-bound certificate node `Table2Half_244_node_134`. -/
theorem Table2Half_244_node_134 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eeb91b768edba5fbcb365e69797279b1b3cd5e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 145)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_48 Table2Half_244_node_133

/-- Combined branch-and-bound certificate node `Table2Half_244_node_135`. -/
theorem Table2Half_244_node_135 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eeb95b768edba5fbcb365e69797279b1b3cd5e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 190)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_47 Table2Half_244_node_134

/-- Combined branch-and-bound certificate node `Table2Half_244_node_136`. -/
theorem Table2Half_244_node_136 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eeb95b768edba5fbcb365e6979f279b1b3cd5e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 103)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_node_21 Table2Half_244_node_135

/-- Combined branch-and-bound certificate node `Table2Half_244_node_137`. -/
theorem Table2Half_244_node_137 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eeb95b768edba5fbcb365e6979f279b1b3cd7e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 61)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_44 Table2Half_244_node_136

/-- Combined branch-and-bound certificate node `Table2Half_244_node_138`. -/
theorem Table2Half_244_node_138 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eebb5b768edba5fbcb365e6979f279b1b3cd7e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 193)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_node_20 Table2Half_244_node_137

/-- Combined branch-and-bound certificate node `Table2Half_244_node_139`. -/
theorem Table2Half_244_node_139 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eebb5b768edfa5fbcb365e6979f279b1b3cd7e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 162)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_chunk_37 Table2Half_244_node_138

/-- Combined branch-and-bound certificate node `Table2Half_244_node_140`. -/
theorem Table2Half_244_node_140 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eebb5b769edfa5fbcb365e6979f279b1b3cd7e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 172)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_node_15 Table2Half_244_node_139

/-- Combined branch-and-bound certificate node `Table2Half_244_node_141`. -/
theorem Table2Half_244_node_141 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eebb5b769edfa5fbcb36de6979f279b1b3cd7e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 127)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_node_10 Table2Half_244_node_140

/-- Combined branch-and-bound certificate node `Table2Half_244_node_142`. -/
theorem Table2Half_244_node_142 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eebb5b769edfa5fbcb36de697df279b1b3cd7e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 106)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_node_8 Table2Half_244_node_141

/-- Combined branch-and-bound certificate node `Table2Half_244_node_143`. -/
theorem Table2Half_244_node_143 :
    ∃ c : NatCert, checkNatCert 244 pm1HalfDiffs250 pm1HalfMask250
      0x77d2ed679eebb5b769edfa5fbcb36de697df279b5b3cd7e92ed659b4b3490 11 c = true :=
  exists_checkPm1Half_branch (v := 82)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_244_node_3 Table2Half_244_node_142

/-- Combined branch-and-bound certificate node `Table2Half_250_node_0`. -/
theorem Table2Half_250_node_0 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112340c00304ca113600c932400c920440901124891324c1092244093001490 12 c = true :=
  exists_checkPm1Half_branch (v := 226)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_250 Table2Half_250_chunk_251

/-- Combined branch-and-bound certificate node `Table2Half_250_node_1`. -/
theorem Table2Half_250_node_1 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112340c00304ca113600c932420c920440901124891324c1092244093001490 12 c = true :=
  exists_checkPm1Half_branch (v := 149)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_249 Table2Half_250_node_0

/-- Combined branch-and-bound certificate node `Table2Half_250_node_2`. -/
theorem Table2Half_250_node_2 :
    ∃ c : NatCert, checkNatCert 250 pm1HalfDiffs250 pm1HalfMask250
      0x112340c00304ca113600c932420c920444901124891324c1092244093001490 12 c = true :=
  exists_checkPm1Half_branch (v := 118)
    (by decide) (by decide) (by decide) (by decide)
    Table2Half_250_chunk_248 Table2Half_250_node_1

end ForbiddenDifferences

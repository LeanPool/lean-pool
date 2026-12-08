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

public import LeanPool.ForbiddenDifferences.Defs

import LeanPool.ForbiddenDifferences.NatCertificate
import LeanPool.ForbiddenDifferences.TableCertDefs
import LeanPool.ForbiddenDifferences.Table2Certs01
import LeanPool.ForbiddenDifferences.Table2Certs02
import LeanPool.ForbiddenDifferences.Table2Certs03
import LeanPool.ForbiddenDifferences.Table2Certs04
import LeanPool.ForbiddenDifferences.Table2Certs05
import LeanPool.ForbiddenDifferences.Table2Certs06
import LeanPool.ForbiddenDifferences.Table2Certs07
import LeanPool.ForbiddenDifferences.Table2Certs08
import LeanPool.ForbiddenDifferences.Table2Certs09
import LeanPool.ForbiddenDifferences.Table2Certs10
import LeanPool.ForbiddenDifferences.Table2Certs11
import LeanPool.ForbiddenDifferences.Table2Certs12
import LeanPool.ForbiddenDifferences.Table2Certs13
import LeanPool.ForbiddenDifferences.Table2Certs14
import LeanPool.ForbiddenDifferences.Table2Certs15
import LeanPool.ForbiddenDifferences.Table2Certs16
import LeanPool.ForbiddenDifferences.Table2Certs17
import LeanPool.ForbiddenDifferences.Table2Certs18
import LeanPool.ForbiddenDifferences.Table2Certs19
import LeanPool.ForbiddenDifferences.Table2Certs20
import LeanPool.ForbiddenDifferences.Table2Certs21
import LeanPool.ForbiddenDifferences.Table2Certs22
import LeanPool.ForbiddenDifferences.Table2Certs23
import LeanPool.ForbiddenDifferences.Table2Certs24
import LeanPool.ForbiddenDifferences.Table2Certs25
import LeanPool.ForbiddenDifferences.Table2Certs26
import LeanPool.ForbiddenDifferences.Table2Certs27

/-!
# Kernel-Verified Upper Bounds for `Table2`

Combines verified certificate chunks to establish exact upper bounds.
-/

public section

namespace ForbiddenDifferences

/-- Kernel-verified upper bound at `N = 8`. -/
theorem forbidDiffMax_primeSubOne_8_le :
    forbidDiffMax (shiftSet primeSet (-1)) 8 ≤ 2 :=
  forbidDiffMax_pm1_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table2_8_chunk_0

/-- Kernel-verified upper bound at `N = 32`. -/
theorem forbidDiffMax_primeSubOne_32_le :
    forbidDiffMax (shiftSet primeSet (-1)) 32 ≤ 4 :=
  forbidDiffMax_pm1_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table2_32_chunk_1

/-- Kernel-verified upper bound at `N = 48`. -/
theorem forbidDiffMax_primeSubOne_48_le :
    forbidDiffMax (shiftSet primeSet (-1)) 48 ≤ 6 :=
  forbidDiffMax_pm1_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table2_48_chunk_2

private theorem Table2_104_node_26 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xacd6899cb169cd326d8d3a69a8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 17) (m1 := 0xacd6899cb169cd326585104108)
    (m2 := 0xacd6899c9161cd126585104108) (m3 := 0xa45401949161cd126585104108)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_27 Table2_104_chunk_28

private theorem Table2_104_node_27 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaed6899cb169cd326d8d3a69a8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 97) (m1 := 0x56091cb169cd326d8d3a69a8)
    (m2 := 0x560914914945126d8d3a69a8) (m3 := 0x560914914945124d053269a8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_26 Table2_104_node_26

private theorem Table2_104_node_28 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaed6999cb169cd326d8d3a69a8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 84) (m1 := 0xae928098a169cd326d8d3a69a8)
    (m2 := 0xae928098a1288c222c8d3a69a8) (m3 := 0xae928098a1288c222c883a29a8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_25 Table2_104_node_27

private theorem Table2_104_node_29 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaed6999cb169cd32ed8d3a69a8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 39) (m1 := 0xaed6999cb169451005851a69a8)
    (m2 := 0xaed699149149451005851861a0) (m3 := 0xa4d699149149451005851861a0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_24 Table2_104_node_28

private theorem Table2_104_node_30 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaed6999cb1e9cd32ed8d3a69a8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 63) (m1 := 0xaed699149001c512ed8d3a69a8)
    (m2 := 0x26d699149001c510e5851861a8) (m3 := 0x26d699149001c510e585186180)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_23 Table2_104_node_29

private theorem Table2_104_node_31 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6999cb1e9cd32ed8d3a69a8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 93) (m1 := 0x24041194b1e9cd32ed8d3a69a8)
    (m2 := 0x240411943169c530ed8d3a69a8) (m3 := 0x240411943169c530e5851a6188)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_22 Table2_104_node_30

private theorem Table2_104_node_32 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6999eb1e9cd32ed8d3a69a8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 73) (m1 := 0xaef4911011494d32ed8d3a69a8)
    (m2 := 0xe74911011494512cd051a69a8) (m3 := 0xe74911011494512cd051a4920)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_21 Table2_104_node_31

private theorem Table2_104_node_33 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6d99eb1e9cd32ed8d3a69a8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 86) (m1 := 0xaae2088aa1e9cd32ed8d3a69a8)
    (m2 := 0xaae2088aa0e8c922e98d3a69a8) (m3 := 0xaae2088aa0e8c922e9892a28a8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_20 Table2_104_node_32

private theorem Table2_104_node_34 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6d99eb1e9cd32ed8d3a6ba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 9) (m1 := 0xaef6d99eb1e9cd32ed85124000)
    (m2 := 0xaef6d99eb1c945124d05124000) (m3 := 0xacf6591691c945124d05124000)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_19 Table2_104_node_33

private theorem Table2_104_node_35 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6db9eb1e9cd32ed8d3a6ba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 81) (m1 := 0xa4d650161169cd32ed8d3a6ba8)
    (m2 := 0x24d650161161c510658d3a6ba8) (m3 := 0x24d650161161c510658d1a61a0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_18 Table2_104_node_34

private theorem Table2_104_node_36 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6db9eb1e9cd3aed8d3a6ba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 43) (m1 := 0xaef6db9eb1c14d004d053a6ba8)
    (m2 := 0xae74d31c31c14d004d051a4b20) (m3 := 0xe74d31c31c14d004d051a4b20)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_17 Table2_104_node_35

private theorem Table2_104_node_37 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6db9eb1e9cd3aedad3a6ba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 29) (m1 := 0xaef6db9eb1e9cd1865053043a8)
    (m2 := 0xaef6d99611e1c5186505304328) (m3 := 0x8674599611e1c5186505304328)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_16 Table2_104_node_36

private theorem Table2_104_node_38 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6db9eb1e9cf3aedad3a6ba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 49) (m1 := 0xaef6db9eb1c140124d2d3a6ba8)
    (m2 := 0x8e74db1e31c140124d25124920) (m3 := 0x8e74db1e31c140124d25124920)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_15 Table2_104_node_37

private theorem Table2_104_node_39 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6db9eb1e9cf3aedad3aeba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 15) (m1 := 0xaef6db9eb1e9cf3aed25100180)
    (m2 := 0xaef6db9eb1c94712cd25100180) (m3 := 0x2cd65994b1c94712cd25100180)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_14 Table2_104_node_38

private theorem Table2_104_node_40 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6db9eb1e9cf3aedadbaeba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 23) (m1 := 0xaef6db9eb1e9cf38658410c308)
    (m2 := 0xaef6db969161c718658410c308) (m3 := 0x8e54d1969161c718658410c308)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_13 Table2_104_node_39

private theorem Table2_104_node_41 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6db9eb1ebcf3aedadbaeba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 57) (m1 := 0xaef6db94914047186dadbaeba8)
    (m2 := 0x24d65b14914047186585986388) (m3 := 0x24d65b14914047186585986388)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_12 Table2_104_node_40

private theorem Table2_104_node_42 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6db9eb3ebcf3aedadbaeba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 65) (m1 := 0xaef6d19610434d3aedadbaeba8)
    (m2 := 0x8e56519610434d32c58d32cba8) (m3 := 0x8e56519610434d32c58d32cb08)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_11 Table2_104_node_41

private theorem Table2_104_node_43 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6db9ebbebcf3aedadbaeba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 67) (m1 := 0xaef6d31c0149453aedadbaeba8)
    (m2 := 0x2c74d31c0149451a4d259a6ba8) (m3 := 0x2c74d31c0149451a4d259a6928)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_10 Table2_104_node_42

private theorem Table2_104_node_44 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6db9ebbebef3aedadbaeba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 53) (m1 := 0xaef6db9e19610530c5adbaeba8)
    (m2 := 0xa654d19619610530c52d38c328) (m3 := 0xa654d19619610530c52d38c328)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_9 Table2_104_node_43

private theorem Table2_104_node_45 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6fb9ebbebef3aedadbaeba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 85) (m1 := 0xc74011493ebef3aedadbaeba8)
    (m2 := 0xc74011493696d126dadbaeba8) (m3 := 0xc74011493696d126da5b24b20)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_8 Table2_104_node_44

private theorem Table2_104_node_46 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6fb9ebbebef3aedafbaeba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 25) (m1 := 0xaef6fb9ebbebef30c500124928)
    (m2 := 0xaef6fb9e31cb4f30c500124920) (m3 := 0x2c76d39e31cb4f30c500124920)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_7 Table2_104_node_45

private theorem Table2_104_node_47 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6fbbebbebef3aedafbaeba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 77) (m1 := 0xae54710431c3ef3aedafbaeba8)
    (m2 := 0xa654710431c36d38c52dbaeba8) (m3 := 0xa654710431c36d38c52db0e308)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_6 Table2_104_node_46

private theorem Table2_104_node_48 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6fbbebbebef3aefafbaeba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 33) (m1 := 0xaef6fbbebbebe5124007186ba8)
    (m2 := 0xaef6db349b4b65124007186380) (m3 := 0x26d6db349b4b65124007186380)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_5 Table2_104_node_47

private theorem Table2_104_node_49 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaef6fbbebbebefbaefafbaeba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 47) (m1 := 0xaef6fbbeb961c410c70fbaeba8)
    (m2 := 0xa6d473969961c410c70db0e308) (m3 := 0xa6d473969961c410c70db0e308)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_4 Table2_104_node_48

private theorem Table2_104_node_50 :
    ∃ c : NatCert, checkNatCert 104 pm1Diffs135 pm1Mask135
      0xaefefbbebbebefbaefafbaeba8 9 c = true :=
  exists_checkNatCert_pm1_branch (v := 91) (m1 := 0xc405934bbebefbaefafbaeba8)
    (m2 := 0xc4059349b4b659a6fafbaeba8) (m3 := 0xc4059349b4b659a6d2d92c9a0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_104_chunk_3 Table2_104_node_49

/-- Kernel-verified upper bound at `N = 104`. -/
theorem forbidDiffMax_primeSubOne_104_le :
    forbidDiffMax (shiftSet primeSet (-1)) 104 ≤ 10 :=
  forbidDiffMax_pm1_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table2_104_node_50

private theorem Table2_132_node_3 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0x9b75ce1a65c510431c36d38c72db0e308 10 c = true :=
  exists_checkNatCert_pm1_branch (v := 56) (m1 := 0x9b75ce1a65c510021802928872db0e308)
    (m2 := 0x9b75ce1a24c0100218029288329a0a308) (m3 := 0x8b348e1a24c0100218029288329a0a308)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_30 Table2_132_chunk_31

private theorem Table2_132_node_40 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb25869a4d459969b4945b2ce8592cba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 45) (m1 := 0xbb25869a4d459969b494500448592cba8)
    (m2 := 0xbb25869a4d45994934945004485104980) (m3 := 0xb32506924d45994934945004485104980)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_66 Table2_132_chunk_67

private theorem Table2_132_node_41 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb25869acd459969b4945b2ce8592cba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 99) (m1 := 0xbb25049005451969b4945b2ce8592cba8)
    (m2 := 0x9305049005451961b414532ce8592cba8) (m3 := 0x9305049005451961b4145304c8590c3a8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_65 Table2_132_node_40

private theorem Table2_132_node_42 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb25869acf459969b4945b2ce8592cba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 93) (m1 := 0xbb25849240451969b4945b2ce8592cba8)
    (m2 := 0x9b050492404519619494530ce8592cba8) (m3 := 0x9b050492404519619494530c485124388)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_64 Table2_132_node_41

private theorem Table2_132_node_43 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb25869acf45b969b4945b2ce8592cba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 81) (m1 := 0xbb25869a4d45016194945b2ce8592cba8)
    (m2 := 0xb30584924d4501619414590468592cba8) (m3 := 0xb30584924d450161941459046851241a0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_63 Table2_132_node_42

private theorem Table2_132_node_44 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbb25869aef45b969b4945b2ce8592cba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 97) (m1 := 0xbb25041005459169b4945b2ce8592cba8)
    (m2 := 0xb1250410054591693494592ce8592cba8) (m3 := 0xb12504100545916934945924e059249a8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_62 Table2_132_node_43

private theorem Table2_132_node_45 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbba5869aef45b969b4945b2ce8592cba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 123) (m1 := 0x9005861aef45b969b4945b2ce8592cba8)
    (m2 := 0x90058618e5451961b4945b2ce8592cba8) (m3 := 0x90058618e54519619494590c68592cba8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_61 Table2_132_node_44

private theorem Table2_132_node_46 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbba5869aef45b969b4945b2ce8592eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 13) (m1 := 0xbba5869aef45b969b4945b2ce05100120)
    (m2 := 0xbba5869aef45b96994145b0c605100120) (m3 := 0xbba58698e745314194145b0c605100120)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_60 Table2_132_node_45

private theorem Table2_132_node_47 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbba5c69aef45b969b4945b2ce8592eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 114) (m1 := 0xbaa0028aaf45b969b4945b2ce8592eba8)
    (m2 := 0xbaa0028aae40b928b0945b2ce8592eba8) (m3 := 0xbaa0028aae40b928b0804a2ce8192eba8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_59 Table2_132_node_46

private theorem Table2_132_node_48 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbba5c69aef45b969b4945b2cf8592eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 32) (m1 := 0xbba5c69aef45b969b4940a2880182aba8)
    (m2 := 0xbba5c69aef44b928b0900a2880182aba8) (m3 := 0xbba5828aae04b928b0900a2880182aba8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_58 Table2_132_node_47

private theorem Table2_132_node_49 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbe5c69aef45b969b4945b2cf8592eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 122) (m1 := 0xaa00c28aef45b969b4945b2cf8592eba8)
    (m2 := 0xaa00c28aea41a869b4945b2cf8592eba8) (m3 := 0xaa00c28aea41a869a0841a2cb8592eba8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_57 Table2_132_node_48

private theorem Table2_132_node_50 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbe5c69aef45b969b4b45b2cf8592eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 57) (m1 := 0xbbe5c69aef45b94934045104f8592eba8)
    (m2 := 0xbbe5c4924d45b14934045104785906388) (m3 := 0x936544924d45b14934045104785906388)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_56 Table2_132_node_49

private theorem Table2_132_node_51 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbe5c69aef4db969b4b45b2cf8592eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 87) (m1 := 0xbbe5c6924d411961b4b45b2cf8592eba8)
    (m2 := 0x936544924d4119619414510c78592eba8) (m3 := 0x936544924d4119619414510c785906988)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_55 Table2_132_node_50

private theorem Table2_132_node_52 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbe5c69aef4db969b4b45b2cf8792eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 25) (m1 := 0xbbe5c69aef4db969b4b45b0c700124928)
    (m2 := 0xbbe5c69aef4db96114b4530c700124920) (m3 := 0xbbe5c612c74d396114b4530c700124920)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_54 Table2_132_node_51

private theorem Table2_132_node_53 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbf5c69aef4db969b4b45b2cf8792eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 120) (m1 := 0xba80828aef4db969b4b45b2cf8792eba8)
    (m2 := 0xba80828aae0ca928b4b45b2cf8792eba8) (m3 := 0xba80828aae0ca928b0b00b28e8792eba8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_53 Table2_132_node_52

private theorem Table2_132_node_54 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbf5e69aef4db969b4b45b2cf8792eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 113) (m1 := 0x19750410c74db969b4b45b2cf8792eba8)
    (m2 := 0x19750410c74d394134b45b2cf8792eba8) (m3 := 0x19750410c74d394134b4530c70592eba8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_52 Table2_132_node_53

private theorem Table2_132_node_55 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbf5e69aef4db969b4b47b2cf8792eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 49) (m1 := 0xbbf5e69aef4db96914340124d0792eba8)
    (m2 := 0xbbf5e698e74db16114340124d0792c920) (m3 := 0x33d56418e74db16114340124d0792c920)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_51 Table2_132_node_54

private theorem Table2_132_node_56 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbf5e69aef6db969b4b47b2cf8792eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 89) (m1 := 0xbbf5e61865053141b4b47b2cf8792eba8)
    (m2 := 0x19f5e618650531413434532cf8792eba8) (m3 := 0x19f5e618650531413434532cf0710e328)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_50 Table2_132_node_55

private theorem Table2_132_node_57 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbf5e69aef6db96bb4b47b2cf8792eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 69) (m1 := 0xbbf5e69aef65914014147b2cf8792eba8)
    (m2 := 0xbbd5649a4f65914014147304d8710eba8) (m3 := 0x93d5649a4f65914014147304d8710e1a0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_49 Table2_132_node_56

private theorem Table2_132_node_58 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbf5e69aef6db96bb4b47b2cfa792eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 29) (m1 := 0xbbf5e69aef6db96bb4b4710450510c3a8)
    (m2 := 0xbbf5e69aef6d99619414710450510c328) (m3 := 0xbbf5e618674599619414710450510c328)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_48 Table2_132_node_57

private theorem Table2_132_node_59 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbf5e69aef6db9ebb4b47b2cfa792eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 75) (m1 := 0xbbf5e69aed65900194147b2cfa792eba8)
    (m2 := 0xb3d56692cd6590019414712458712eba8) (m3 := 0xb3d56692cd65900194147124587106980)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_47 Table2_132_node_58

private theorem Table2_132_node_60 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbf5e69aef6db9ebb4b47b2efa792eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 37) (m1 := 0xbbf5e69aef6db9ebb4b4530052592eba8)
    (m2 := 0xbbf5e69aef4d31cb14345300525926928) (m3 := 0xb9f56412c74d31cb14345300525926928)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_46 Table2_132_node_59

private theorem Table2_132_node_61 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbf5e69aef6db9ebbcb47b2efa792eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 63) (m1 := 0xbbf5e69aef6d91490014712efa792eba8)
    (m2 := 0xbbf564926d6d91490014710e5a710e3a8) (m3 := 0x9b5564926d6d91490014710e5a710e380)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_45 Table2_132_node_60

private theorem Table2_132_node_62 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbf5e69aef6db9ebbcbc7b2efa792eba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 55) (m1 := 0xbbf5e69aef6db9c31c005924fa792eba8)
    (m2 := 0xbbf5e618c76d39c31c005924da59249a0) (m3 := 0xb1d54618c76d39c31c005924da59249a0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_44 Table2_132_node_61

private theorem Table2_132_node_63 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbf5e69aef6db9ebbcbc7b2efa79aeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 19) (m1 := 0xbbf5e69aef6db9ebbcbc7b2c705004920)
    (m2 := 0xbbf5e69aef6db9e39c34530c705004920) (m3 := 0xbbf5e618cf4db1e39c34530c705004920)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_43 Table2_132_node_62

private theorem Table2_132_node_64 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbfde69aef6db9ebbcbc7b2efa79aeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 119) (m1 := 0x19414410ef6db9ebbcbc7b2efa79aeba8)
    (m2 := 0x19414410cf4d31cb3cbc7b2efa79aeba8) (m3 := 0x19414410cf4d31cb3c3c530cf279aeba8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_42 Table2_132_node_63

private theorem Table2_132_node_65 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbfde69aef6db9ebbcbc7baefa79aeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 43) (m1 := 0xbbfde69aef6db9ebbc345004d259aeba8)
    (m2 := 0xbbfde69ae74d31c39c345004d259a4b20) (m3 := 0x39dd4490e74d31c39c345004d259a4b20)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_41 Table2_132_node_64

private theorem Table2_132_node_66 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbfde69aef6db9ebbcbc7baefaf9aeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 27) (m1 := 0xbbfde69aef6db9ebbcbc7924d011861a8)
    (m2 := 0xbbfde69aef6db1c934945924d01186188) (m3 := 0xbbfd649a4d65b1c934945924d01186188)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_40 Table2_132_node_65

private theorem Table2_132_node_67 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbfde69aefedb9ebbcbc7baefaf9aeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 91) (m1 := 0xbbfde410c405914bbcbc7baefaf9aeba8)
    (m2 := 0x33d5c410c4059149b4b459a6faf9aeba8) (m3 := 0x33d5c410c4059149b4b459a6d2d92c9a0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_39 Table2_132_node_66

private theorem Table2_132_node_68 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbfdee9aefedb9ebbcbc7baefaf9aeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 111) (m1 := 0x935d401865edb9ebbcbc7baefaf9aeba8)
    (m2 := 0x935d401865cd19619c3c7baefaf9aeba8) (m3 := 0x935d401865cd19619c3c7986d8f1aeba8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_38 Table2_132_node_67

private theorem Table2_132_node_69 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbfdeebaefedb9ebbcbc7baefaf9aeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 105) (m1 := 0xbb5d640065c5b9ebbcbc7baefaf9aeba8)
    (m2 := 0xb35d640065c53969943c7baefaf9aeba8) (m3 := 0xb35d640065c53969943c71a65a718eba8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_37 Table2_132_node_68

private theorem Table2_132_node_70 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbffeebaefedb9ebbcbc7baefaf9aeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 117) (m1 := 0x935046186fedb9ebbcbc7baefaf9aeba8)
    (m2 := 0x9350461867c599639cbc7baefaf9aeba8) (m3 := 0x9350461867c599639c1c71a678f9aeba8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_36 Table2_132_node_69

private theorem Table2_132_node_71 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbffeebaefedb9ebbcbcfbaefaf9aeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 51) (m1 := 0xbbffeebaefedb9e9349411865af9aeba8)
    (m2 := 0xbbffeeb2cd6591c93494118658f1a6188) (m3 := 0x9b5de4b2cd6591c93494118658f1a6188)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_35 Table2_132_node_70

private theorem Table2_132_node_72 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbffeebaefedb9ebbebcfbaefaf9aeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 61) (m1 := 0xbbffeebaefedb1c31014592efaf9aeba8)
    (m2 := 0xbbffce30cf4d31c310145926d2d9269a8) (m3 := 0x33d7ce30cf4d31c310145926d2d9269a0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_34 Table2_132_node_71

private theorem Table2_132_node_73 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbffeebaefedb9ebbebcfbaefafbaeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 21) (m1 := 0xbbffeebaefedb9ebbebcfba4d25006180)
    (m2 := 0xbbffeebaefedb9cb349c5b24d25006180) (m3 := 0xbbffecb26d6591cb349c5b24d25006180)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_33 Table2_132_node_72

private theorem Table2_132_node_74 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbffeebaefedb9ebbebefbaefafbaeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 53) (m1 := 0xbbffeebaefedb9e19610530c7afbaeba8)
    (m2 := 0xbbffee9a65cd19619610530c72d38c328) (m3 := 0x3977c69a65cd19619610530c72d38c328)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_32 Table2_132_node_73

private theorem Table2_132_node_75 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbffeebaefedbbebbebefbaefafbaeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 77) (m1 := 0xbbffeebae5c510431c3efbaefafbaeba8)
    (m2 := 0x9b75ce1a65c510431c36d38c72dbaeba8) (m3 := 0x9b75ce1a65c510431c36d38c72db0e308)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_node_3 Table2_132_node_74

private theorem Table2_132_node_76 :
    ∃ c : NatCert, checkNatCert 132 pm1Diffs135 pm1Mask135
      0xbbffeebaefefbbebbebefbaefafbaeba8 11 c = true :=
  exists_checkNatCert_pm1_branch (v := 85) (m1 := 0xbbffeeb0c74013493ebefbaefafbaeba8)
    (m2 := 0x31df4e30c74013493696d926dafbaeba8) (m3 := 0x31df4e30c74013493696d926da5b24b20)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Table2_132_chunk_29 Table2_132_node_75

/-- Kernel-verified upper bound at `N = 132`. -/
theorem forbidDiffMax_primeSubOne_132_le :
    forbidDiffMax (shiftSet primeSet (-1)) 132 ≤ 12 :=
  forbidDiffMax_pm1_le_succ_of_exists_checkNatCert (by decide) (by decide)
    Table2_132_node_76

end ForbiddenDifferences

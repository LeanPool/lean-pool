/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate22Delta720BInitial00
public import LeanPool.Freely290.GeneratedCandidate22Delta720BInitial01
public import LeanPool.Freely290.GeneratedCandidate22Delta720BInitial02

/-! # Candidate 22 delta 720 buniversal

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private theorem candidate22Delta720BBlockCasesLeftLeft (b : Fin 88) (r : Fin 32)
    (hr : 32 * (Fin.castAdd 178 (Fin.castAdd 89 b)).val + r.val ≤ 11340) :
    Represents candidate22Delta720BMatrix.toQuadraticForm'
      (32 * (Fin.castAdd 178 (Fin.castAdd 89 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta720BBlock000_represents r hr
  · exact candidate22Delta720BBlock001_represents r hr
  · exact candidate22Delta720BBlock002_represents r hr
  · exact candidate22Delta720BBlock003_represents r hr
  · exact candidate22Delta720BBlock004_represents r hr
  · exact candidate22Delta720BBlock005_represents r hr
  · exact candidate22Delta720BBlock006_represents r hr
  · exact candidate22Delta720BBlock007_represents r hr
  · exact candidate22Delta720BBlock008_represents r hr
  · exact candidate22Delta720BBlock009_represents r hr
  · exact candidate22Delta720BBlock010_represents r hr
  · exact candidate22Delta720BBlock011_represents r hr
  · exact candidate22Delta720BBlock012_represents r hr
  · exact candidate22Delta720BBlock013_represents r hr
  · exact candidate22Delta720BBlock014_represents r hr
  · exact candidate22Delta720BBlock015_represents r hr
  · exact candidate22Delta720BBlock016_represents r hr
  · exact candidate22Delta720BBlock017_represents r hr
  · exact candidate22Delta720BBlock018_represents r hr
  · exact candidate22Delta720BBlock019_represents r hr
  · exact candidate22Delta720BBlock020_represents r hr
  · exact candidate22Delta720BBlock021_represents r hr
  · exact candidate22Delta720BBlock022_represents r hr
  · exact candidate22Delta720BBlock023_represents r hr
  · exact candidate22Delta720BBlock024_represents r hr
  · exact candidate22Delta720BBlock025_represents r hr
  · exact candidate22Delta720BBlock026_represents r hr
  · exact candidate22Delta720BBlock027_represents r hr
  · exact candidate22Delta720BBlock028_represents r hr
  · exact candidate22Delta720BBlock029_represents r hr
  · exact candidate22Delta720BBlock030_represents r hr
  · exact candidate22Delta720BBlock031_represents r hr
  · exact candidate22Delta720BBlock032_represents r hr
  · exact candidate22Delta720BBlock033_represents r hr
  · exact candidate22Delta720BBlock034_represents r hr
  · exact candidate22Delta720BBlock035_represents r hr
  · exact candidate22Delta720BBlock036_represents r hr
  · exact candidate22Delta720BBlock037_represents r hr
  · exact candidate22Delta720BBlock038_represents r hr
  · exact candidate22Delta720BBlock039_represents r hr
  · exact candidate22Delta720BBlock040_represents r hr
  · exact candidate22Delta720BBlock041_represents r hr
  · exact candidate22Delta720BBlock042_represents r hr
  · exact candidate22Delta720BBlock043_represents r hr
  · exact candidate22Delta720BBlock044_represents r hr
  · exact candidate22Delta720BBlock045_represents r hr
  · exact candidate22Delta720BBlock046_represents r hr
  · exact candidate22Delta720BBlock047_represents r hr
  · exact candidate22Delta720BBlock048_represents r hr
  · exact candidate22Delta720BBlock049_represents r hr
  · exact candidate22Delta720BBlock050_represents r hr
  · exact candidate22Delta720BBlock051_represents r hr
  · exact candidate22Delta720BBlock052_represents r hr
  · exact candidate22Delta720BBlock053_represents r hr
  · exact candidate22Delta720BBlock054_represents r hr
  · exact candidate22Delta720BBlock055_represents r hr
  · exact candidate22Delta720BBlock056_represents r hr
  · exact candidate22Delta720BBlock057_represents r hr
  · exact candidate22Delta720BBlock058_represents r hr
  · exact candidate22Delta720BBlock059_represents r hr
  · exact candidate22Delta720BBlock060_represents r hr
  · exact candidate22Delta720BBlock061_represents r hr
  · exact candidate22Delta720BBlock062_represents r hr
  · exact candidate22Delta720BBlock063_represents r hr
  · exact candidate22Delta720BBlock064_represents r hr
  · exact candidate22Delta720BBlock065_represents r hr
  · exact candidate22Delta720BBlock066_represents r hr
  · exact candidate22Delta720BBlock067_represents r hr
  · exact candidate22Delta720BBlock068_represents r hr
  · exact candidate22Delta720BBlock069_represents r hr
  · exact candidate22Delta720BBlock070_represents r hr
  · exact candidate22Delta720BBlock071_represents r hr
  · exact candidate22Delta720BBlock072_represents r hr
  · exact candidate22Delta720BBlock073_represents r hr
  · exact candidate22Delta720BBlock074_represents r hr
  · exact candidate22Delta720BBlock075_represents r hr
  · exact candidate22Delta720BBlock076_represents r hr
  · exact candidate22Delta720BBlock077_represents r hr
  · exact candidate22Delta720BBlock078_represents r hr
  · exact candidate22Delta720BBlock079_represents r hr
  · exact candidate22Delta720BBlock080_represents r hr
  · exact candidate22Delta720BBlock081_represents r hr
  · exact candidate22Delta720BBlock082_represents r hr
  · exact candidate22Delta720BBlock083_represents r hr
  · exact candidate22Delta720BBlock084_represents r hr
  · exact candidate22Delta720BBlock085_represents r hr
  · exact candidate22Delta720BBlock086_represents r hr
  · exact candidate22Delta720BBlock087_represents r hr

private theorem candidate22Delta720BBlockCasesLeftRight (b : Fin 89) (r : Fin 32)
    (hr : 32 * (Fin.castAdd 178 (Fin.natAdd 88 b)).val + r.val ≤ 11340) :
    Represents candidate22Delta720BMatrix.toQuadraticForm'
      (32 * (Fin.castAdd 178 (Fin.natAdd 88 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta720BBlock088_represents r hr
  · exact candidate22Delta720BBlock089_represents r hr
  · exact candidate22Delta720BBlock090_represents r hr
  · exact candidate22Delta720BBlock091_represents r hr
  · exact candidate22Delta720BBlock092_represents r hr
  · exact candidate22Delta720BBlock093_represents r hr
  · exact candidate22Delta720BBlock094_represents r hr
  · exact candidate22Delta720BBlock095_represents r hr
  · exact candidate22Delta720BBlock096_represents r hr
  · exact candidate22Delta720BBlock097_represents r hr
  · exact candidate22Delta720BBlock098_represents r hr
  · exact candidate22Delta720BBlock099_represents r hr
  · exact candidate22Delta720BBlock100_represents r hr
  · exact candidate22Delta720BBlock101_represents r hr
  · exact candidate22Delta720BBlock102_represents r hr
  · exact candidate22Delta720BBlock103_represents r hr
  · exact candidate22Delta720BBlock104_represents r hr
  · exact candidate22Delta720BBlock105_represents r hr
  · exact candidate22Delta720BBlock106_represents r hr
  · exact candidate22Delta720BBlock107_represents r hr
  · exact candidate22Delta720BBlock108_represents r hr
  · exact candidate22Delta720BBlock109_represents r hr
  · exact candidate22Delta720BBlock110_represents r hr
  · exact candidate22Delta720BBlock111_represents r hr
  · exact candidate22Delta720BBlock112_represents r hr
  · exact candidate22Delta720BBlock113_represents r hr
  · exact candidate22Delta720BBlock114_represents r hr
  · exact candidate22Delta720BBlock115_represents r hr
  · exact candidate22Delta720BBlock116_represents r hr
  · exact candidate22Delta720BBlock117_represents r hr
  · exact candidate22Delta720BBlock118_represents r hr
  · exact candidate22Delta720BBlock119_represents r hr
  · exact candidate22Delta720BBlock120_represents r hr
  · exact candidate22Delta720BBlock121_represents r hr
  · exact candidate22Delta720BBlock122_represents r hr
  · exact candidate22Delta720BBlock123_represents r hr
  · exact candidate22Delta720BBlock124_represents r hr
  · exact candidate22Delta720BBlock125_represents r hr
  · exact candidate22Delta720BBlock126_represents r hr
  · exact candidate22Delta720BBlock127_represents r hr
  · exact candidate22Delta720BBlock128_represents r hr
  · exact candidate22Delta720BBlock129_represents r hr
  · exact candidate22Delta720BBlock130_represents r hr
  · exact candidate22Delta720BBlock131_represents r hr
  · exact candidate22Delta720BBlock132_represents r hr
  · exact candidate22Delta720BBlock133_represents r hr
  · exact candidate22Delta720BBlock134_represents r hr
  · exact candidate22Delta720BBlock135_represents r hr
  · exact candidate22Delta720BBlock136_represents r hr
  · exact candidate22Delta720BBlock137_represents r hr
  · exact candidate22Delta720BBlock138_represents r hr
  · exact candidate22Delta720BBlock139_represents r hr
  · exact candidate22Delta720BBlock140_represents r hr
  · exact candidate22Delta720BBlock141_represents r hr
  · exact candidate22Delta720BBlock142_represents r hr
  · exact candidate22Delta720BBlock143_represents r hr
  · exact candidate22Delta720BBlock144_represents r hr
  · exact candidate22Delta720BBlock145_represents r hr
  · exact candidate22Delta720BBlock146_represents r hr
  · exact candidate22Delta720BBlock147_represents r hr
  · exact candidate22Delta720BBlock148_represents r hr
  · exact candidate22Delta720BBlock149_represents r hr
  · exact candidate22Delta720BBlock150_represents r hr
  · exact candidate22Delta720BBlock151_represents r hr
  · exact candidate22Delta720BBlock152_represents r hr
  · exact candidate22Delta720BBlock153_represents r hr
  · exact candidate22Delta720BBlock154_represents r hr
  · exact candidate22Delta720BBlock155_represents r hr
  · exact candidate22Delta720BBlock156_represents r hr
  · exact candidate22Delta720BBlock157_represents r hr
  · exact candidate22Delta720BBlock158_represents r hr
  · exact candidate22Delta720BBlock159_represents r hr
  · exact candidate22Delta720BBlock160_represents r hr
  · exact candidate22Delta720BBlock161_represents r hr
  · exact candidate22Delta720BBlock162_represents r hr
  · exact candidate22Delta720BBlock163_represents r hr
  · exact candidate22Delta720BBlock164_represents r hr
  · exact candidate22Delta720BBlock165_represents r hr
  · exact candidate22Delta720BBlock166_represents r hr
  · exact candidate22Delta720BBlock167_represents r hr
  · exact candidate22Delta720BBlock168_represents r hr
  · exact candidate22Delta720BBlock169_represents r hr
  · exact candidate22Delta720BBlock170_represents r hr
  · exact candidate22Delta720BBlock171_represents r hr
  · exact candidate22Delta720BBlock172_represents r hr
  · exact candidate22Delta720BBlock173_represents r hr
  · exact candidate22Delta720BBlock174_represents r hr
  · exact candidate22Delta720BBlock175_represents r hr
  · exact candidate22Delta720BBlock176_represents r hr

private theorem candidate22Delta720BBlockCasesLeft (b : Fin 177) (r : Fin 32)
    (hr : 32 * (Fin.castAdd 178 b).val + r.val ≤ 11340) :
    Represents candidate22Delta720BMatrix.toQuadraticForm'
      (32 * (Fin.castAdd 178 b).val + r.val) := by
  revert r
  refine Fin.addCases (m := 88) (n := 89) ?_ ?_ b
  · exact candidate22Delta720BBlockCasesLeftLeft
  · exact candidate22Delta720BBlockCasesLeftRight

private theorem candidate22Delta720BBlockCasesRightLeft (b : Fin 89) (r : Fin 32)
    (hr : 32 * (Fin.natAdd 177 (Fin.castAdd 89 b)).val + r.val ≤ 11340) :
    Represents candidate22Delta720BMatrix.toQuadraticForm'
      (32 * (Fin.natAdd 177 (Fin.castAdd 89 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta720BBlock177_represents r hr
  · exact candidate22Delta720BBlock178_represents r hr
  · exact candidate22Delta720BBlock179_represents r hr
  · exact candidate22Delta720BBlock180_represents r hr
  · exact candidate22Delta720BBlock181_represents r hr
  · exact candidate22Delta720BBlock182_represents r hr
  · exact candidate22Delta720BBlock183_represents r hr
  · exact candidate22Delta720BBlock184_represents r hr
  · exact candidate22Delta720BBlock185_represents r hr
  · exact candidate22Delta720BBlock186_represents r hr
  · exact candidate22Delta720BBlock187_represents r hr
  · exact candidate22Delta720BBlock188_represents r hr
  · exact candidate22Delta720BBlock189_represents r hr
  · exact candidate22Delta720BBlock190_represents r hr
  · exact candidate22Delta720BBlock191_represents r hr
  · exact candidate22Delta720BBlock192_represents r hr
  · exact candidate22Delta720BBlock193_represents r hr
  · exact candidate22Delta720BBlock194_represents r hr
  · exact candidate22Delta720BBlock195_represents r hr
  · exact candidate22Delta720BBlock196_represents r hr
  · exact candidate22Delta720BBlock197_represents r hr
  · exact candidate22Delta720BBlock198_represents r hr
  · exact candidate22Delta720BBlock199_represents r hr
  · exact candidate22Delta720BBlock200_represents r hr
  · exact candidate22Delta720BBlock201_represents r hr
  · exact candidate22Delta720BBlock202_represents r hr
  · exact candidate22Delta720BBlock203_represents r hr
  · exact candidate22Delta720BBlock204_represents r hr
  · exact candidate22Delta720BBlock205_represents r hr
  · exact candidate22Delta720BBlock206_represents r hr
  · exact candidate22Delta720BBlock207_represents r hr
  · exact candidate22Delta720BBlock208_represents r hr
  · exact candidate22Delta720BBlock209_represents r hr
  · exact candidate22Delta720BBlock210_represents r hr
  · exact candidate22Delta720BBlock211_represents r hr
  · exact candidate22Delta720BBlock212_represents r hr
  · exact candidate22Delta720BBlock213_represents r hr
  · exact candidate22Delta720BBlock214_represents r hr
  · exact candidate22Delta720BBlock215_represents r hr
  · exact candidate22Delta720BBlock216_represents r hr
  · exact candidate22Delta720BBlock217_represents r hr
  · exact candidate22Delta720BBlock218_represents r hr
  · exact candidate22Delta720BBlock219_represents r hr
  · exact candidate22Delta720BBlock220_represents r hr
  · exact candidate22Delta720BBlock221_represents r hr
  · exact candidate22Delta720BBlock222_represents r hr
  · exact candidate22Delta720BBlock223_represents r hr
  · exact candidate22Delta720BBlock224_represents r hr
  · exact candidate22Delta720BBlock225_represents r hr
  · exact candidate22Delta720BBlock226_represents r hr
  · exact candidate22Delta720BBlock227_represents r hr
  · exact candidate22Delta720BBlock228_represents r hr
  · exact candidate22Delta720BBlock229_represents r hr
  · exact candidate22Delta720BBlock230_represents r hr
  · exact candidate22Delta720BBlock231_represents r hr
  · exact candidate22Delta720BBlock232_represents r hr
  · exact candidate22Delta720BBlock233_represents r hr
  · exact candidate22Delta720BBlock234_represents r hr
  · exact candidate22Delta720BBlock235_represents r hr
  · exact candidate22Delta720BBlock236_represents r hr
  · exact candidate22Delta720BBlock237_represents r hr
  · exact candidate22Delta720BBlock238_represents r hr
  · exact candidate22Delta720BBlock239_represents r hr
  · exact candidate22Delta720BBlock240_represents r hr
  · exact candidate22Delta720BBlock241_represents r hr
  · exact candidate22Delta720BBlock242_represents r hr
  · exact candidate22Delta720BBlock243_represents r hr
  · exact candidate22Delta720BBlock244_represents r hr
  · exact candidate22Delta720BBlock245_represents r hr
  · exact candidate22Delta720BBlock246_represents r hr
  · exact candidate22Delta720BBlock247_represents r hr
  · exact candidate22Delta720BBlock248_represents r hr
  · exact candidate22Delta720BBlock249_represents r hr
  · exact candidate22Delta720BBlock250_represents r hr
  · exact candidate22Delta720BBlock251_represents r hr
  · exact candidate22Delta720BBlock252_represents r hr
  · exact candidate22Delta720BBlock253_represents r hr
  · exact candidate22Delta720BBlock254_represents r hr
  · exact candidate22Delta720BBlock255_represents r hr
  · exact candidate22Delta720BBlock256_represents r hr
  · exact candidate22Delta720BBlock257_represents r hr
  · exact candidate22Delta720BBlock258_represents r hr
  · exact candidate22Delta720BBlock259_represents r hr
  · exact candidate22Delta720BBlock260_represents r hr
  · exact candidate22Delta720BBlock261_represents r hr
  · exact candidate22Delta720BBlock262_represents r hr
  · exact candidate22Delta720BBlock263_represents r hr
  · exact candidate22Delta720BBlock264_represents r hr
  · exact candidate22Delta720BBlock265_represents r hr

private theorem candidate22Delta720BBlockCasesRightRight (b : Fin 89) (r : Fin 32)
    (hr : 32 * (Fin.natAdd 177 (Fin.natAdd 89 b)).val + r.val ≤ 11340) :
    Represents candidate22Delta720BMatrix.toQuadraticForm'
      (32 * (Fin.natAdd 177 (Fin.natAdd 89 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta720BBlock266_represents r hr
  · exact candidate22Delta720BBlock267_represents r hr
  · exact candidate22Delta720BBlock268_represents r hr
  · exact candidate22Delta720BBlock269_represents r hr
  · exact candidate22Delta720BBlock270_represents r hr
  · exact candidate22Delta720BBlock271_represents r hr
  · exact candidate22Delta720BBlock272_represents r hr
  · exact candidate22Delta720BBlock273_represents r hr
  · exact candidate22Delta720BBlock274_represents r hr
  · exact candidate22Delta720BBlock275_represents r hr
  · exact candidate22Delta720BBlock276_represents r hr
  · exact candidate22Delta720BBlock277_represents r hr
  · exact candidate22Delta720BBlock278_represents r hr
  · exact candidate22Delta720BBlock279_represents r hr
  · exact candidate22Delta720BBlock280_represents r hr
  · exact candidate22Delta720BBlock281_represents r hr
  · exact candidate22Delta720BBlock282_represents r hr
  · exact candidate22Delta720BBlock283_represents r hr
  · exact candidate22Delta720BBlock284_represents r hr
  · exact candidate22Delta720BBlock285_represents r hr
  · exact candidate22Delta720BBlock286_represents r hr
  · exact candidate22Delta720BBlock287_represents r hr
  · exact candidate22Delta720BBlock288_represents r hr
  · exact candidate22Delta720BBlock289_represents r hr
  · exact candidate22Delta720BBlock290_represents r hr
  · exact candidate22Delta720BBlock291_represents r hr
  · exact candidate22Delta720BBlock292_represents r hr
  · exact candidate22Delta720BBlock293_represents r hr
  · exact candidate22Delta720BBlock294_represents r hr
  · exact candidate22Delta720BBlock295_represents r hr
  · exact candidate22Delta720BBlock296_represents r hr
  · exact candidate22Delta720BBlock297_represents r hr
  · exact candidate22Delta720BBlock298_represents r hr
  · exact candidate22Delta720BBlock299_represents r hr
  · exact candidate22Delta720BBlock300_represents r hr
  · exact candidate22Delta720BBlock301_represents r hr
  · exact candidate22Delta720BBlock302_represents r hr
  · exact candidate22Delta720BBlock303_represents r hr
  · exact candidate22Delta720BBlock304_represents r hr
  · exact candidate22Delta720BBlock305_represents r hr
  · exact candidate22Delta720BBlock306_represents r hr
  · exact candidate22Delta720BBlock307_represents r hr
  · exact candidate22Delta720BBlock308_represents r hr
  · exact candidate22Delta720BBlock309_represents r hr
  · exact candidate22Delta720BBlock310_represents r hr
  · exact candidate22Delta720BBlock311_represents r hr
  · exact candidate22Delta720BBlock312_represents r hr
  · exact candidate22Delta720BBlock313_represents r hr
  · exact candidate22Delta720BBlock314_represents r hr
  · exact candidate22Delta720BBlock315_represents r hr
  · exact candidate22Delta720BBlock316_represents r hr
  · exact candidate22Delta720BBlock317_represents r hr
  · exact candidate22Delta720BBlock318_represents r hr
  · exact candidate22Delta720BBlock319_represents r hr
  · exact candidate22Delta720BBlock320_represents r hr
  · exact candidate22Delta720BBlock321_represents r hr
  · exact candidate22Delta720BBlock322_represents r hr
  · exact candidate22Delta720BBlock323_represents r hr
  · exact candidate22Delta720BBlock324_represents r hr
  · exact candidate22Delta720BBlock325_represents r hr
  · exact candidate22Delta720BBlock326_represents r hr
  · exact candidate22Delta720BBlock327_represents r hr
  · exact candidate22Delta720BBlock328_represents r hr
  · exact candidate22Delta720BBlock329_represents r hr
  · exact candidate22Delta720BBlock330_represents r hr
  · exact candidate22Delta720BBlock331_represents r hr
  · exact candidate22Delta720BBlock332_represents r hr
  · exact candidate22Delta720BBlock333_represents r hr
  · exact candidate22Delta720BBlock334_represents r hr
  · exact candidate22Delta720BBlock335_represents r hr
  · exact candidate22Delta720BBlock336_represents r hr
  · exact candidate22Delta720BBlock337_represents r hr
  · exact candidate22Delta720BBlock338_represents r hr
  · exact candidate22Delta720BBlock339_represents r hr
  · exact candidate22Delta720BBlock340_represents r hr
  · exact candidate22Delta720BBlock341_represents r hr
  · exact candidate22Delta720BBlock342_represents r hr
  · exact candidate22Delta720BBlock343_represents r hr
  · exact candidate22Delta720BBlock344_represents r hr
  · exact candidate22Delta720BBlock345_represents r hr
  · exact candidate22Delta720BBlock346_represents r hr
  · exact candidate22Delta720BBlock347_represents r hr
  · exact candidate22Delta720BBlock348_represents r hr
  · exact candidate22Delta720BBlock349_represents r hr
  · exact candidate22Delta720BBlock350_represents r hr
  · exact candidate22Delta720BBlock351_represents r hr
  · exact candidate22Delta720BBlock352_represents r hr
  · exact candidate22Delta720BBlock353_represents r hr
  · exact candidate22Delta720BBlock354_represents r hr

private theorem candidate22Delta720BBlockCasesRight (b : Fin 178) (r : Fin 32)
    (hr : 32 * (Fin.natAdd 177 b).val + r.val ≤ 11340) :
    Represents candidate22Delta720BMatrix.toQuadraticForm'
      (32 * (Fin.natAdd 177 b).val + r.val) := by
  revert r
  refine Fin.addCases (m := 89) (n := 89) ?_ ?_ b
  · exact candidate22Delta720BBlockCasesRightLeft
  · exact candidate22Delta720BBlockCasesRightRight

theorem candidate22Delta720B_all_blocks (b : Fin 355) (r : Fin 32)
    (hr : 32 * b.val + r.val ≤ 11340) :
    Represents candidate22Delta720BMatrix.toQuadraticForm' (32 * b.val + r.val) := by
  revert r
  refine Fin.addCases (m := 177) (n := 178) ?_ ?_ b
  · exact candidate22Delta720BBlockCasesLeft
  · exact candidate22Delta720BBlockCasesRight

theorem candidate22Delta720B_represents_initial {n : ℕ} (hn : n ≤ 11340) :
    Represents candidate22Delta720BMatrix.toQuadraticForm' n := by
  let b : Fin 355 := ⟨n / 32, by omega⟩
  let r : Fin 32 := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
  have he : 32 * b.val + r.val = n := by dsimp [b, r]; omega
  simpa only [he] using candidate22Delta720B_all_blocks b r (by omega)

theorem candidate22Delta720B_universal : Universal candidate22Delta720BMatrix.toQuadraticForm' := by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  by_cases hbound : n ≤ 11340
  · exact candidate22Delta720B_represents_initial hbound
  · exact candidate22Delta720B_represents_squarefree_tail hs (by omega)

end Freely290

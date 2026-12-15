/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate22Delta720Initial00
public import LeanPool.Freely290.GeneratedCandidate22Delta720Initial01
public import LeanPool.Freely290.GeneratedCandidate22Delta720Initial02

/-! # Candidate 22 delta 720 universal

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private theorem candidate22Delta720BlockCasesLeftLeft (b : Fin 88) (r : Fin 32)
    (hr : 32 * (Fin.castAdd 178 (Fin.castAdd 89 b)).val + r.val ≤ 11340) :
    Represents candidate22Delta720Matrix.toQuadraticForm'
      (32 * (Fin.castAdd 178 (Fin.castAdd 89 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta720Block000_represents r hr
  · exact candidate22Delta720Block001_represents r hr
  · exact candidate22Delta720Block002_represents r hr
  · exact candidate22Delta720Block003_represents r hr
  · exact candidate22Delta720Block004_represents r hr
  · exact candidate22Delta720Block005_represents r hr
  · exact candidate22Delta720Block006_represents r hr
  · exact candidate22Delta720Block007_represents r hr
  · exact candidate22Delta720Block008_represents r hr
  · exact candidate22Delta720Block009_represents r hr
  · exact candidate22Delta720Block010_represents r hr
  · exact candidate22Delta720Block011_represents r hr
  · exact candidate22Delta720Block012_represents r hr
  · exact candidate22Delta720Block013_represents r hr
  · exact candidate22Delta720Block014_represents r hr
  · exact candidate22Delta720Block015_represents r hr
  · exact candidate22Delta720Block016_represents r hr
  · exact candidate22Delta720Block017_represents r hr
  · exact candidate22Delta720Block018_represents r hr
  · exact candidate22Delta720Block019_represents r hr
  · exact candidate22Delta720Block020_represents r hr
  · exact candidate22Delta720Block021_represents r hr
  · exact candidate22Delta720Block022_represents r hr
  · exact candidate22Delta720Block023_represents r hr
  · exact candidate22Delta720Block024_represents r hr
  · exact candidate22Delta720Block025_represents r hr
  · exact candidate22Delta720Block026_represents r hr
  · exact candidate22Delta720Block027_represents r hr
  · exact candidate22Delta720Block028_represents r hr
  · exact candidate22Delta720Block029_represents r hr
  · exact candidate22Delta720Block030_represents r hr
  · exact candidate22Delta720Block031_represents r hr
  · exact candidate22Delta720Block032_represents r hr
  · exact candidate22Delta720Block033_represents r hr
  · exact candidate22Delta720Block034_represents r hr
  · exact candidate22Delta720Block035_represents r hr
  · exact candidate22Delta720Block036_represents r hr
  · exact candidate22Delta720Block037_represents r hr
  · exact candidate22Delta720Block038_represents r hr
  · exact candidate22Delta720Block039_represents r hr
  · exact candidate22Delta720Block040_represents r hr
  · exact candidate22Delta720Block041_represents r hr
  · exact candidate22Delta720Block042_represents r hr
  · exact candidate22Delta720Block043_represents r hr
  · exact candidate22Delta720Block044_represents r hr
  · exact candidate22Delta720Block045_represents r hr
  · exact candidate22Delta720Block046_represents r hr
  · exact candidate22Delta720Block047_represents r hr
  · exact candidate22Delta720Block048_represents r hr
  · exact candidate22Delta720Block049_represents r hr
  · exact candidate22Delta720Block050_represents r hr
  · exact candidate22Delta720Block051_represents r hr
  · exact candidate22Delta720Block052_represents r hr
  · exact candidate22Delta720Block053_represents r hr
  · exact candidate22Delta720Block054_represents r hr
  · exact candidate22Delta720Block055_represents r hr
  · exact candidate22Delta720Block056_represents r hr
  · exact candidate22Delta720Block057_represents r hr
  · exact candidate22Delta720Block058_represents r hr
  · exact candidate22Delta720Block059_represents r hr
  · exact candidate22Delta720Block060_represents r hr
  · exact candidate22Delta720Block061_represents r hr
  · exact candidate22Delta720Block062_represents r hr
  · exact candidate22Delta720Block063_represents r hr
  · exact candidate22Delta720Block064_represents r hr
  · exact candidate22Delta720Block065_represents r hr
  · exact candidate22Delta720Block066_represents r hr
  · exact candidate22Delta720Block067_represents r hr
  · exact candidate22Delta720Block068_represents r hr
  · exact candidate22Delta720Block069_represents r hr
  · exact candidate22Delta720Block070_represents r hr
  · exact candidate22Delta720Block071_represents r hr
  · exact candidate22Delta720Block072_represents r hr
  · exact candidate22Delta720Block073_represents r hr
  · exact candidate22Delta720Block074_represents r hr
  · exact candidate22Delta720Block075_represents r hr
  · exact candidate22Delta720Block076_represents r hr
  · exact candidate22Delta720Block077_represents r hr
  · exact candidate22Delta720Block078_represents r hr
  · exact candidate22Delta720Block079_represents r hr
  · exact candidate22Delta720Block080_represents r hr
  · exact candidate22Delta720Block081_represents r hr
  · exact candidate22Delta720Block082_represents r hr
  · exact candidate22Delta720Block083_represents r hr
  · exact candidate22Delta720Block084_represents r hr
  · exact candidate22Delta720Block085_represents r hr
  · exact candidate22Delta720Block086_represents r hr
  · exact candidate22Delta720Block087_represents r hr

private theorem candidate22Delta720BlockCasesLeftRight (b : Fin 89) (r : Fin 32)
    (hr : 32 * (Fin.castAdd 178 (Fin.natAdd 88 b)).val + r.val ≤ 11340) :
    Represents candidate22Delta720Matrix.toQuadraticForm'
      (32 * (Fin.castAdd 178 (Fin.natAdd 88 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta720Block088_represents r hr
  · exact candidate22Delta720Block089_represents r hr
  · exact candidate22Delta720Block090_represents r hr
  · exact candidate22Delta720Block091_represents r hr
  · exact candidate22Delta720Block092_represents r hr
  · exact candidate22Delta720Block093_represents r hr
  · exact candidate22Delta720Block094_represents r hr
  · exact candidate22Delta720Block095_represents r hr
  · exact candidate22Delta720Block096_represents r hr
  · exact candidate22Delta720Block097_represents r hr
  · exact candidate22Delta720Block098_represents r hr
  · exact candidate22Delta720Block099_represents r hr
  · exact candidate22Delta720Block100_represents r hr
  · exact candidate22Delta720Block101_represents r hr
  · exact candidate22Delta720Block102_represents r hr
  · exact candidate22Delta720Block103_represents r hr
  · exact candidate22Delta720Block104_represents r hr
  · exact candidate22Delta720Block105_represents r hr
  · exact candidate22Delta720Block106_represents r hr
  · exact candidate22Delta720Block107_represents r hr
  · exact candidate22Delta720Block108_represents r hr
  · exact candidate22Delta720Block109_represents r hr
  · exact candidate22Delta720Block110_represents r hr
  · exact candidate22Delta720Block111_represents r hr
  · exact candidate22Delta720Block112_represents r hr
  · exact candidate22Delta720Block113_represents r hr
  · exact candidate22Delta720Block114_represents r hr
  · exact candidate22Delta720Block115_represents r hr
  · exact candidate22Delta720Block116_represents r hr
  · exact candidate22Delta720Block117_represents r hr
  · exact candidate22Delta720Block118_represents r hr
  · exact candidate22Delta720Block119_represents r hr
  · exact candidate22Delta720Block120_represents r hr
  · exact candidate22Delta720Block121_represents r hr
  · exact candidate22Delta720Block122_represents r hr
  · exact candidate22Delta720Block123_represents r hr
  · exact candidate22Delta720Block124_represents r hr
  · exact candidate22Delta720Block125_represents r hr
  · exact candidate22Delta720Block126_represents r hr
  · exact candidate22Delta720Block127_represents r hr
  · exact candidate22Delta720Block128_represents r hr
  · exact candidate22Delta720Block129_represents r hr
  · exact candidate22Delta720Block130_represents r hr
  · exact candidate22Delta720Block131_represents r hr
  · exact candidate22Delta720Block132_represents r hr
  · exact candidate22Delta720Block133_represents r hr
  · exact candidate22Delta720Block134_represents r hr
  · exact candidate22Delta720Block135_represents r hr
  · exact candidate22Delta720Block136_represents r hr
  · exact candidate22Delta720Block137_represents r hr
  · exact candidate22Delta720Block138_represents r hr
  · exact candidate22Delta720Block139_represents r hr
  · exact candidate22Delta720Block140_represents r hr
  · exact candidate22Delta720Block141_represents r hr
  · exact candidate22Delta720Block142_represents r hr
  · exact candidate22Delta720Block143_represents r hr
  · exact candidate22Delta720Block144_represents r hr
  · exact candidate22Delta720Block145_represents r hr
  · exact candidate22Delta720Block146_represents r hr
  · exact candidate22Delta720Block147_represents r hr
  · exact candidate22Delta720Block148_represents r hr
  · exact candidate22Delta720Block149_represents r hr
  · exact candidate22Delta720Block150_represents r hr
  · exact candidate22Delta720Block151_represents r hr
  · exact candidate22Delta720Block152_represents r hr
  · exact candidate22Delta720Block153_represents r hr
  · exact candidate22Delta720Block154_represents r hr
  · exact candidate22Delta720Block155_represents r hr
  · exact candidate22Delta720Block156_represents r hr
  · exact candidate22Delta720Block157_represents r hr
  · exact candidate22Delta720Block158_represents r hr
  · exact candidate22Delta720Block159_represents r hr
  · exact candidate22Delta720Block160_represents r hr
  · exact candidate22Delta720Block161_represents r hr
  · exact candidate22Delta720Block162_represents r hr
  · exact candidate22Delta720Block163_represents r hr
  · exact candidate22Delta720Block164_represents r hr
  · exact candidate22Delta720Block165_represents r hr
  · exact candidate22Delta720Block166_represents r hr
  · exact candidate22Delta720Block167_represents r hr
  · exact candidate22Delta720Block168_represents r hr
  · exact candidate22Delta720Block169_represents r hr
  · exact candidate22Delta720Block170_represents r hr
  · exact candidate22Delta720Block171_represents r hr
  · exact candidate22Delta720Block172_represents r hr
  · exact candidate22Delta720Block173_represents r hr
  · exact candidate22Delta720Block174_represents r hr
  · exact candidate22Delta720Block175_represents r hr
  · exact candidate22Delta720Block176_represents r hr

private theorem candidate22Delta720BlockCasesLeft (b : Fin 177) (r : Fin 32)
    (hr : 32 * (Fin.castAdd 178 b).val + r.val ≤ 11340) :
    Represents candidate22Delta720Matrix.toQuadraticForm'
      (32 * (Fin.castAdd 178 b).val + r.val) := by
  revert r
  refine Fin.addCases (m := 88) (n := 89) ?_ ?_ b
  · exact candidate22Delta720BlockCasesLeftLeft
  · exact candidate22Delta720BlockCasesLeftRight

private theorem candidate22Delta720BlockCasesRightLeft (b : Fin 89) (r : Fin 32)
    (hr : 32 * (Fin.natAdd 177 (Fin.castAdd 89 b)).val + r.val ≤ 11340) :
    Represents candidate22Delta720Matrix.toQuadraticForm'
      (32 * (Fin.natAdd 177 (Fin.castAdd 89 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta720Block177_represents r hr
  · exact candidate22Delta720Block178_represents r hr
  · exact candidate22Delta720Block179_represents r hr
  · exact candidate22Delta720Block180_represents r hr
  · exact candidate22Delta720Block181_represents r hr
  · exact candidate22Delta720Block182_represents r hr
  · exact candidate22Delta720Block183_represents r hr
  · exact candidate22Delta720Block184_represents r hr
  · exact candidate22Delta720Block185_represents r hr
  · exact candidate22Delta720Block186_represents r hr
  · exact candidate22Delta720Block187_represents r hr
  · exact candidate22Delta720Block188_represents r hr
  · exact candidate22Delta720Block189_represents r hr
  · exact candidate22Delta720Block190_represents r hr
  · exact candidate22Delta720Block191_represents r hr
  · exact candidate22Delta720Block192_represents r hr
  · exact candidate22Delta720Block193_represents r hr
  · exact candidate22Delta720Block194_represents r hr
  · exact candidate22Delta720Block195_represents r hr
  · exact candidate22Delta720Block196_represents r hr
  · exact candidate22Delta720Block197_represents r hr
  · exact candidate22Delta720Block198_represents r hr
  · exact candidate22Delta720Block199_represents r hr
  · exact candidate22Delta720Block200_represents r hr
  · exact candidate22Delta720Block201_represents r hr
  · exact candidate22Delta720Block202_represents r hr
  · exact candidate22Delta720Block203_represents r hr
  · exact candidate22Delta720Block204_represents r hr
  · exact candidate22Delta720Block205_represents r hr
  · exact candidate22Delta720Block206_represents r hr
  · exact candidate22Delta720Block207_represents r hr
  · exact candidate22Delta720Block208_represents r hr
  · exact candidate22Delta720Block209_represents r hr
  · exact candidate22Delta720Block210_represents r hr
  · exact candidate22Delta720Block211_represents r hr
  · exact candidate22Delta720Block212_represents r hr
  · exact candidate22Delta720Block213_represents r hr
  · exact candidate22Delta720Block214_represents r hr
  · exact candidate22Delta720Block215_represents r hr
  · exact candidate22Delta720Block216_represents r hr
  · exact candidate22Delta720Block217_represents r hr
  · exact candidate22Delta720Block218_represents r hr
  · exact candidate22Delta720Block219_represents r hr
  · exact candidate22Delta720Block220_represents r hr
  · exact candidate22Delta720Block221_represents r hr
  · exact candidate22Delta720Block222_represents r hr
  · exact candidate22Delta720Block223_represents r hr
  · exact candidate22Delta720Block224_represents r hr
  · exact candidate22Delta720Block225_represents r hr
  · exact candidate22Delta720Block226_represents r hr
  · exact candidate22Delta720Block227_represents r hr
  · exact candidate22Delta720Block228_represents r hr
  · exact candidate22Delta720Block229_represents r hr
  · exact candidate22Delta720Block230_represents r hr
  · exact candidate22Delta720Block231_represents r hr
  · exact candidate22Delta720Block232_represents r hr
  · exact candidate22Delta720Block233_represents r hr
  · exact candidate22Delta720Block234_represents r hr
  · exact candidate22Delta720Block235_represents r hr
  · exact candidate22Delta720Block236_represents r hr
  · exact candidate22Delta720Block237_represents r hr
  · exact candidate22Delta720Block238_represents r hr
  · exact candidate22Delta720Block239_represents r hr
  · exact candidate22Delta720Block240_represents r hr
  · exact candidate22Delta720Block241_represents r hr
  · exact candidate22Delta720Block242_represents r hr
  · exact candidate22Delta720Block243_represents r hr
  · exact candidate22Delta720Block244_represents r hr
  · exact candidate22Delta720Block245_represents r hr
  · exact candidate22Delta720Block246_represents r hr
  · exact candidate22Delta720Block247_represents r hr
  · exact candidate22Delta720Block248_represents r hr
  · exact candidate22Delta720Block249_represents r hr
  · exact candidate22Delta720Block250_represents r hr
  · exact candidate22Delta720Block251_represents r hr
  · exact candidate22Delta720Block252_represents r hr
  · exact candidate22Delta720Block253_represents r hr
  · exact candidate22Delta720Block254_represents r hr
  · exact candidate22Delta720Block255_represents r hr
  · exact candidate22Delta720Block256_represents r hr
  · exact candidate22Delta720Block257_represents r hr
  · exact candidate22Delta720Block258_represents r hr
  · exact candidate22Delta720Block259_represents r hr
  · exact candidate22Delta720Block260_represents r hr
  · exact candidate22Delta720Block261_represents r hr
  · exact candidate22Delta720Block262_represents r hr
  · exact candidate22Delta720Block263_represents r hr
  · exact candidate22Delta720Block264_represents r hr
  · exact candidate22Delta720Block265_represents r hr

private theorem candidate22Delta720BlockCasesRightRight (b : Fin 89) (r : Fin 32)
    (hr : 32 * (Fin.natAdd 177 (Fin.natAdd 89 b)).val + r.val ≤ 11340) :
    Represents candidate22Delta720Matrix.toQuadraticForm'
      (32 * (Fin.natAdd 177 (Fin.natAdd 89 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta720Block266_represents r hr
  · exact candidate22Delta720Block267_represents r hr
  · exact candidate22Delta720Block268_represents r hr
  · exact candidate22Delta720Block269_represents r hr
  · exact candidate22Delta720Block270_represents r hr
  · exact candidate22Delta720Block271_represents r hr
  · exact candidate22Delta720Block272_represents r hr
  · exact candidate22Delta720Block273_represents r hr
  · exact candidate22Delta720Block274_represents r hr
  · exact candidate22Delta720Block275_represents r hr
  · exact candidate22Delta720Block276_represents r hr
  · exact candidate22Delta720Block277_represents r hr
  · exact candidate22Delta720Block278_represents r hr
  · exact candidate22Delta720Block279_represents r hr
  · exact candidate22Delta720Block280_represents r hr
  · exact candidate22Delta720Block281_represents r hr
  · exact candidate22Delta720Block282_represents r hr
  · exact candidate22Delta720Block283_represents r hr
  · exact candidate22Delta720Block284_represents r hr
  · exact candidate22Delta720Block285_represents r hr
  · exact candidate22Delta720Block286_represents r hr
  · exact candidate22Delta720Block287_represents r hr
  · exact candidate22Delta720Block288_represents r hr
  · exact candidate22Delta720Block289_represents r hr
  · exact candidate22Delta720Block290_represents r hr
  · exact candidate22Delta720Block291_represents r hr
  · exact candidate22Delta720Block292_represents r hr
  · exact candidate22Delta720Block293_represents r hr
  · exact candidate22Delta720Block294_represents r hr
  · exact candidate22Delta720Block295_represents r hr
  · exact candidate22Delta720Block296_represents r hr
  · exact candidate22Delta720Block297_represents r hr
  · exact candidate22Delta720Block298_represents r hr
  · exact candidate22Delta720Block299_represents r hr
  · exact candidate22Delta720Block300_represents r hr
  · exact candidate22Delta720Block301_represents r hr
  · exact candidate22Delta720Block302_represents r hr
  · exact candidate22Delta720Block303_represents r hr
  · exact candidate22Delta720Block304_represents r hr
  · exact candidate22Delta720Block305_represents r hr
  · exact candidate22Delta720Block306_represents r hr
  · exact candidate22Delta720Block307_represents r hr
  · exact candidate22Delta720Block308_represents r hr
  · exact candidate22Delta720Block309_represents r hr
  · exact candidate22Delta720Block310_represents r hr
  · exact candidate22Delta720Block311_represents r hr
  · exact candidate22Delta720Block312_represents r hr
  · exact candidate22Delta720Block313_represents r hr
  · exact candidate22Delta720Block314_represents r hr
  · exact candidate22Delta720Block315_represents r hr
  · exact candidate22Delta720Block316_represents r hr
  · exact candidate22Delta720Block317_represents r hr
  · exact candidate22Delta720Block318_represents r hr
  · exact candidate22Delta720Block319_represents r hr
  · exact candidate22Delta720Block320_represents r hr
  · exact candidate22Delta720Block321_represents r hr
  · exact candidate22Delta720Block322_represents r hr
  · exact candidate22Delta720Block323_represents r hr
  · exact candidate22Delta720Block324_represents r hr
  · exact candidate22Delta720Block325_represents r hr
  · exact candidate22Delta720Block326_represents r hr
  · exact candidate22Delta720Block327_represents r hr
  · exact candidate22Delta720Block328_represents r hr
  · exact candidate22Delta720Block329_represents r hr
  · exact candidate22Delta720Block330_represents r hr
  · exact candidate22Delta720Block331_represents r hr
  · exact candidate22Delta720Block332_represents r hr
  · exact candidate22Delta720Block333_represents r hr
  · exact candidate22Delta720Block334_represents r hr
  · exact candidate22Delta720Block335_represents r hr
  · exact candidate22Delta720Block336_represents r hr
  · exact candidate22Delta720Block337_represents r hr
  · exact candidate22Delta720Block338_represents r hr
  · exact candidate22Delta720Block339_represents r hr
  · exact candidate22Delta720Block340_represents r hr
  · exact candidate22Delta720Block341_represents r hr
  · exact candidate22Delta720Block342_represents r hr
  · exact candidate22Delta720Block343_represents r hr
  · exact candidate22Delta720Block344_represents r hr
  · exact candidate22Delta720Block345_represents r hr
  · exact candidate22Delta720Block346_represents r hr
  · exact candidate22Delta720Block347_represents r hr
  · exact candidate22Delta720Block348_represents r hr
  · exact candidate22Delta720Block349_represents r hr
  · exact candidate22Delta720Block350_represents r hr
  · exact candidate22Delta720Block351_represents r hr
  · exact candidate22Delta720Block352_represents r hr
  · exact candidate22Delta720Block353_represents r hr
  · exact candidate22Delta720Block354_represents r hr

private theorem candidate22Delta720BlockCasesRight (b : Fin 178) (r : Fin 32)
    (hr : 32 * (Fin.natAdd 177 b).val + r.val ≤ 11340) :
    Represents candidate22Delta720Matrix.toQuadraticForm'
      (32 * (Fin.natAdd 177 b).val + r.val) := by
  revert r
  refine Fin.addCases (m := 89) (n := 89) ?_ ?_ b
  · exact candidate22Delta720BlockCasesRightLeft
  · exact candidate22Delta720BlockCasesRightRight

theorem candidate22Delta720_all_blocks (b : Fin 355) (r : Fin 32)
    (hr : 32 * b.val + r.val ≤ 11340) :
    Represents candidate22Delta720Matrix.toQuadraticForm' (32 * b.val + r.val) := by
  revert r
  refine Fin.addCases (m := 177) (n := 178) ?_ ?_ b
  · exact candidate22Delta720BlockCasesLeft
  · exact candidate22Delta720BlockCasesRight

theorem candidate22Delta720_represents_initial {n : ℕ} (hn : n ≤ 11340) :
    Represents candidate22Delta720Matrix.toQuadraticForm' n := by
  let b : Fin 355 := ⟨n / 32, by omega⟩
  let r : Fin 32 := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
  have he : 32 * b.val + r.val = n := by dsimp [b, r]; omega
  simpa only [he] using candidate22Delta720_all_blocks b r (by omega)

theorem candidate22Delta720_universal : Universal candidate22Delta720Matrix.toQuadraticForm' := by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  by_cases hbound : n ≤ 11340
  · exact candidate22Delta720_represents_initial hbound
  · exact candidate22Delta720_represents_squarefree_tail hs (by omega)

end Freely290

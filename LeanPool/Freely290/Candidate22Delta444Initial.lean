/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate22Delta444Initial00
public import LeanPool.Freely290.GeneratedCandidate22Delta444Initial01
public import LeanPool.Freely290.GeneratedCandidate22Delta444Initial02

/-! # Candidate 22 delta 444 initial

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private theorem candidate22Delta444BlockCasesLeftLeft (b : Fin 86) (r : Fin 32)
    (hr : 32 * (Fin.castAdd 174 (Fin.castAdd 87 b)).val + r.val ≤ 11100) :
    Represents candidate22Delta444Matrix.toQuadraticForm'
      (32 * (Fin.castAdd 174 (Fin.castAdd 87 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta444Block000_represents r hr
  · exact candidate22Delta444Block001_represents r hr
  · exact candidate22Delta444Block002_represents r hr
  · exact candidate22Delta444Block003_represents r hr
  · exact candidate22Delta444Block004_represents r hr
  · exact candidate22Delta444Block005_represents r hr
  · exact candidate22Delta444Block006_represents r hr
  · exact candidate22Delta444Block007_represents r hr
  · exact candidate22Delta444Block008_represents r hr
  · exact candidate22Delta444Block009_represents r hr
  · exact candidate22Delta444Block010_represents r hr
  · exact candidate22Delta444Block011_represents r hr
  · exact candidate22Delta444Block012_represents r hr
  · exact candidate22Delta444Block013_represents r hr
  · exact candidate22Delta444Block014_represents r hr
  · exact candidate22Delta444Block015_represents r hr
  · exact candidate22Delta444Block016_represents r hr
  · exact candidate22Delta444Block017_represents r hr
  · exact candidate22Delta444Block018_represents r hr
  · exact candidate22Delta444Block019_represents r hr
  · exact candidate22Delta444Block020_represents r hr
  · exact candidate22Delta444Block021_represents r hr
  · exact candidate22Delta444Block022_represents r hr
  · exact candidate22Delta444Block023_represents r hr
  · exact candidate22Delta444Block024_represents r hr
  · exact candidate22Delta444Block025_represents r hr
  · exact candidate22Delta444Block026_represents r hr
  · exact candidate22Delta444Block027_represents r hr
  · exact candidate22Delta444Block028_represents r hr
  · exact candidate22Delta444Block029_represents r hr
  · exact candidate22Delta444Block030_represents r hr
  · exact candidate22Delta444Block031_represents r hr
  · exact candidate22Delta444Block032_represents r hr
  · exact candidate22Delta444Block033_represents r hr
  · exact candidate22Delta444Block034_represents r hr
  · exact candidate22Delta444Block035_represents r hr
  · exact candidate22Delta444Block036_represents r hr
  · exact candidate22Delta444Block037_represents r hr
  · exact candidate22Delta444Block038_represents r hr
  · exact candidate22Delta444Block039_represents r hr
  · exact candidate22Delta444Block040_represents r hr
  · exact candidate22Delta444Block041_represents r hr
  · exact candidate22Delta444Block042_represents r hr
  · exact candidate22Delta444Block043_represents r hr
  · exact candidate22Delta444Block044_represents r hr
  · exact candidate22Delta444Block045_represents r hr
  · exact candidate22Delta444Block046_represents r hr
  · exact candidate22Delta444Block047_represents r hr
  · exact candidate22Delta444Block048_represents r hr
  · exact candidate22Delta444Block049_represents r hr
  · exact candidate22Delta444Block050_represents r hr
  · exact candidate22Delta444Block051_represents r hr
  · exact candidate22Delta444Block052_represents r hr
  · exact candidate22Delta444Block053_represents r hr
  · exact candidate22Delta444Block054_represents r hr
  · exact candidate22Delta444Block055_represents r hr
  · exact candidate22Delta444Block056_represents r hr
  · exact candidate22Delta444Block057_represents r hr
  · exact candidate22Delta444Block058_represents r hr
  · exact candidate22Delta444Block059_represents r hr
  · exact candidate22Delta444Block060_represents r hr
  · exact candidate22Delta444Block061_represents r hr
  · exact candidate22Delta444Block062_represents r hr
  · exact candidate22Delta444Block063_represents r hr
  · exact candidate22Delta444Block064_represents r hr
  · exact candidate22Delta444Block065_represents r hr
  · exact candidate22Delta444Block066_represents r hr
  · exact candidate22Delta444Block067_represents r hr
  · exact candidate22Delta444Block068_represents r hr
  · exact candidate22Delta444Block069_represents r hr
  · exact candidate22Delta444Block070_represents r hr
  · exact candidate22Delta444Block071_represents r hr
  · exact candidate22Delta444Block072_represents r hr
  · exact candidate22Delta444Block073_represents r hr
  · exact candidate22Delta444Block074_represents r hr
  · exact candidate22Delta444Block075_represents r hr
  · exact candidate22Delta444Block076_represents r hr
  · exact candidate22Delta444Block077_represents r hr
  · exact candidate22Delta444Block078_represents r hr
  · exact candidate22Delta444Block079_represents r hr
  · exact candidate22Delta444Block080_represents r hr
  · exact candidate22Delta444Block081_represents r hr
  · exact candidate22Delta444Block082_represents r hr
  · exact candidate22Delta444Block083_represents r hr
  · exact candidate22Delta444Block084_represents r hr
  · exact candidate22Delta444Block085_represents r hr

private theorem candidate22Delta444BlockCasesLeftRight (b : Fin 87) (r : Fin 32)
    (hr : 32 * (Fin.castAdd 174 (Fin.natAdd 86 b)).val + r.val ≤ 11100) :
    Represents candidate22Delta444Matrix.toQuadraticForm'
      (32 * (Fin.castAdd 174 (Fin.natAdd 86 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta444Block086_represents r hr
  · exact candidate22Delta444Block087_represents r hr
  · exact candidate22Delta444Block088_represents r hr
  · exact candidate22Delta444Block089_represents r hr
  · exact candidate22Delta444Block090_represents r hr
  · exact candidate22Delta444Block091_represents r hr
  · exact candidate22Delta444Block092_represents r hr
  · exact candidate22Delta444Block093_represents r hr
  · exact candidate22Delta444Block094_represents r hr
  · exact candidate22Delta444Block095_represents r hr
  · exact candidate22Delta444Block096_represents r hr
  · exact candidate22Delta444Block097_represents r hr
  · exact candidate22Delta444Block098_represents r hr
  · exact candidate22Delta444Block099_represents r hr
  · exact candidate22Delta444Block100_represents r hr
  · exact candidate22Delta444Block101_represents r hr
  · exact candidate22Delta444Block102_represents r hr
  · exact candidate22Delta444Block103_represents r hr
  · exact candidate22Delta444Block104_represents r hr
  · exact candidate22Delta444Block105_represents r hr
  · exact candidate22Delta444Block106_represents r hr
  · exact candidate22Delta444Block107_represents r hr
  · exact candidate22Delta444Block108_represents r hr
  · exact candidate22Delta444Block109_represents r hr
  · exact candidate22Delta444Block110_represents r hr
  · exact candidate22Delta444Block111_represents r hr
  · exact candidate22Delta444Block112_represents r hr
  · exact candidate22Delta444Block113_represents r hr
  · exact candidate22Delta444Block114_represents r hr
  · exact candidate22Delta444Block115_represents r hr
  · exact candidate22Delta444Block116_represents r hr
  · exact candidate22Delta444Block117_represents r hr
  · exact candidate22Delta444Block118_represents r hr
  · exact candidate22Delta444Block119_represents r hr
  · exact candidate22Delta444Block120_represents r hr
  · exact candidate22Delta444Block121_represents r hr
  · exact candidate22Delta444Block122_represents r hr
  · exact candidate22Delta444Block123_represents r hr
  · exact candidate22Delta444Block124_represents r hr
  · exact candidate22Delta444Block125_represents r hr
  · exact candidate22Delta444Block126_represents r hr
  · exact candidate22Delta444Block127_represents r hr
  · exact candidate22Delta444Block128_represents r hr
  · exact candidate22Delta444Block129_represents r hr
  · exact candidate22Delta444Block130_represents r hr
  · exact candidate22Delta444Block131_represents r hr
  · exact candidate22Delta444Block132_represents r hr
  · exact candidate22Delta444Block133_represents r hr
  · exact candidate22Delta444Block134_represents r hr
  · exact candidate22Delta444Block135_represents r hr
  · exact candidate22Delta444Block136_represents r hr
  · exact candidate22Delta444Block137_represents r hr
  · exact candidate22Delta444Block138_represents r hr
  · exact candidate22Delta444Block139_represents r hr
  · exact candidate22Delta444Block140_represents r hr
  · exact candidate22Delta444Block141_represents r hr
  · exact candidate22Delta444Block142_represents r hr
  · exact candidate22Delta444Block143_represents r hr
  · exact candidate22Delta444Block144_represents r hr
  · exact candidate22Delta444Block145_represents r hr
  · exact candidate22Delta444Block146_represents r hr
  · exact candidate22Delta444Block147_represents r hr
  · exact candidate22Delta444Block148_represents r hr
  · exact candidate22Delta444Block149_represents r hr
  · exact candidate22Delta444Block150_represents r hr
  · exact candidate22Delta444Block151_represents r hr
  · exact candidate22Delta444Block152_represents r hr
  · exact candidate22Delta444Block153_represents r hr
  · exact candidate22Delta444Block154_represents r hr
  · exact candidate22Delta444Block155_represents r hr
  · exact candidate22Delta444Block156_represents r hr
  · exact candidate22Delta444Block157_represents r hr
  · exact candidate22Delta444Block158_represents r hr
  · exact candidate22Delta444Block159_represents r hr
  · exact candidate22Delta444Block160_represents r hr
  · exact candidate22Delta444Block161_represents r hr
  · exact candidate22Delta444Block162_represents r hr
  · exact candidate22Delta444Block163_represents r hr
  · exact candidate22Delta444Block164_represents r hr
  · exact candidate22Delta444Block165_represents r hr
  · exact candidate22Delta444Block166_represents r hr
  · exact candidate22Delta444Block167_represents r hr
  · exact candidate22Delta444Block168_represents r hr
  · exact candidate22Delta444Block169_represents r hr
  · exact candidate22Delta444Block170_represents r hr
  · exact candidate22Delta444Block171_represents r hr
  · exact candidate22Delta444Block172_represents r hr

private theorem candidate22Delta444BlockCasesLeft (b : Fin 173) (r : Fin 32)
    (hr : 32 * (Fin.castAdd 174 b).val + r.val ≤ 11100) :
    Represents candidate22Delta444Matrix.toQuadraticForm'
      (32 * (Fin.castAdd 174 b).val + r.val) := by
  revert r
  refine Fin.addCases (m := 86) (n := 87) ?_ ?_ b
  · exact candidate22Delta444BlockCasesLeftLeft
  · exact candidate22Delta444BlockCasesLeftRight

private theorem candidate22Delta444BlockCasesRightLeft (b : Fin 87) (r : Fin 32)
    (hr : 32 * (Fin.natAdd 173 (Fin.castAdd 87 b)).val + r.val ≤ 11100) :
    Represents candidate22Delta444Matrix.toQuadraticForm'
      (32 * (Fin.natAdd 173 (Fin.castAdd 87 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta444Block173_represents r hr
  · exact candidate22Delta444Block174_represents r hr
  · exact candidate22Delta444Block175_represents r hr
  · exact candidate22Delta444Block176_represents r hr
  · exact candidate22Delta444Block177_represents r hr
  · exact candidate22Delta444Block178_represents r hr
  · exact candidate22Delta444Block179_represents r hr
  · exact candidate22Delta444Block180_represents r hr
  · exact candidate22Delta444Block181_represents r hr
  · exact candidate22Delta444Block182_represents r hr
  · exact candidate22Delta444Block183_represents r hr
  · exact candidate22Delta444Block184_represents r hr
  · exact candidate22Delta444Block185_represents r hr
  · exact candidate22Delta444Block186_represents r hr
  · exact candidate22Delta444Block187_represents r hr
  · exact candidate22Delta444Block188_represents r hr
  · exact candidate22Delta444Block189_represents r hr
  · exact candidate22Delta444Block190_represents r hr
  · exact candidate22Delta444Block191_represents r hr
  · exact candidate22Delta444Block192_represents r hr
  · exact candidate22Delta444Block193_represents r hr
  · exact candidate22Delta444Block194_represents r hr
  · exact candidate22Delta444Block195_represents r hr
  · exact candidate22Delta444Block196_represents r hr
  · exact candidate22Delta444Block197_represents r hr
  · exact candidate22Delta444Block198_represents r hr
  · exact candidate22Delta444Block199_represents r hr
  · exact candidate22Delta444Block200_represents r hr
  · exact candidate22Delta444Block201_represents r hr
  · exact candidate22Delta444Block202_represents r hr
  · exact candidate22Delta444Block203_represents r hr
  · exact candidate22Delta444Block204_represents r hr
  · exact candidate22Delta444Block205_represents r hr
  · exact candidate22Delta444Block206_represents r hr
  · exact candidate22Delta444Block207_represents r hr
  · exact candidate22Delta444Block208_represents r hr
  · exact candidate22Delta444Block209_represents r hr
  · exact candidate22Delta444Block210_represents r hr
  · exact candidate22Delta444Block211_represents r hr
  · exact candidate22Delta444Block212_represents r hr
  · exact candidate22Delta444Block213_represents r hr
  · exact candidate22Delta444Block214_represents r hr
  · exact candidate22Delta444Block215_represents r hr
  · exact candidate22Delta444Block216_represents r hr
  · exact candidate22Delta444Block217_represents r hr
  · exact candidate22Delta444Block218_represents r hr
  · exact candidate22Delta444Block219_represents r hr
  · exact candidate22Delta444Block220_represents r hr
  · exact candidate22Delta444Block221_represents r hr
  · exact candidate22Delta444Block222_represents r hr
  · exact candidate22Delta444Block223_represents r hr
  · exact candidate22Delta444Block224_represents r hr
  · exact candidate22Delta444Block225_represents r hr
  · exact candidate22Delta444Block226_represents r hr
  · exact candidate22Delta444Block227_represents r hr
  · exact candidate22Delta444Block228_represents r hr
  · exact candidate22Delta444Block229_represents r hr
  · exact candidate22Delta444Block230_represents r hr
  · exact candidate22Delta444Block231_represents r hr
  · exact candidate22Delta444Block232_represents r hr
  · exact candidate22Delta444Block233_represents r hr
  · exact candidate22Delta444Block234_represents r hr
  · exact candidate22Delta444Block235_represents r hr
  · exact candidate22Delta444Block236_represents r hr
  · exact candidate22Delta444Block237_represents r hr
  · exact candidate22Delta444Block238_represents r hr
  · exact candidate22Delta444Block239_represents r hr
  · exact candidate22Delta444Block240_represents r hr
  · exact candidate22Delta444Block241_represents r hr
  · exact candidate22Delta444Block242_represents r hr
  · exact candidate22Delta444Block243_represents r hr
  · exact candidate22Delta444Block244_represents r hr
  · exact candidate22Delta444Block245_represents r hr
  · exact candidate22Delta444Block246_represents r hr
  · exact candidate22Delta444Block247_represents r hr
  · exact candidate22Delta444Block248_represents r hr
  · exact candidate22Delta444Block249_represents r hr
  · exact candidate22Delta444Block250_represents r hr
  · exact candidate22Delta444Block251_represents r hr
  · exact candidate22Delta444Block252_represents r hr
  · exact candidate22Delta444Block253_represents r hr
  · exact candidate22Delta444Block254_represents r hr
  · exact candidate22Delta444Block255_represents r hr
  · exact candidate22Delta444Block256_represents r hr
  · exact candidate22Delta444Block257_represents r hr
  · exact candidate22Delta444Block258_represents r hr
  · exact candidate22Delta444Block259_represents r hr

private theorem candidate22Delta444BlockCasesRightRight (b : Fin 87) (r : Fin 32)
    (hr : 32 * (Fin.natAdd 173 (Fin.natAdd 87 b)).val + r.val ≤ 11100) :
    Represents candidate22Delta444Matrix.toQuadraticForm'
      (32 * (Fin.natAdd 173 (Fin.natAdd 87 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta444Block260_represents r hr
  · exact candidate22Delta444Block261_represents r hr
  · exact candidate22Delta444Block262_represents r hr
  · exact candidate22Delta444Block263_represents r hr
  · exact candidate22Delta444Block264_represents r hr
  · exact candidate22Delta444Block265_represents r hr
  · exact candidate22Delta444Block266_represents r hr
  · exact candidate22Delta444Block267_represents r hr
  · exact candidate22Delta444Block268_represents r hr
  · exact candidate22Delta444Block269_represents r hr
  · exact candidate22Delta444Block270_represents r hr
  · exact candidate22Delta444Block271_represents r hr
  · exact candidate22Delta444Block272_represents r hr
  · exact candidate22Delta444Block273_represents r hr
  · exact candidate22Delta444Block274_represents r hr
  · exact candidate22Delta444Block275_represents r hr
  · exact candidate22Delta444Block276_represents r hr
  · exact candidate22Delta444Block277_represents r hr
  · exact candidate22Delta444Block278_represents r hr
  · exact candidate22Delta444Block279_represents r hr
  · exact candidate22Delta444Block280_represents r hr
  · exact candidate22Delta444Block281_represents r hr
  · exact candidate22Delta444Block282_represents r hr
  · exact candidate22Delta444Block283_represents r hr
  · exact candidate22Delta444Block284_represents r hr
  · exact candidate22Delta444Block285_represents r hr
  · exact candidate22Delta444Block286_represents r hr
  · exact candidate22Delta444Block287_represents r hr
  · exact candidate22Delta444Block288_represents r hr
  · exact candidate22Delta444Block289_represents r hr
  · exact candidate22Delta444Block290_represents r hr
  · exact candidate22Delta444Block291_represents r hr
  · exact candidate22Delta444Block292_represents r hr
  · exact candidate22Delta444Block293_represents r hr
  · exact candidate22Delta444Block294_represents r hr
  · exact candidate22Delta444Block295_represents r hr
  · exact candidate22Delta444Block296_represents r hr
  · exact candidate22Delta444Block297_represents r hr
  · exact candidate22Delta444Block298_represents r hr
  · exact candidate22Delta444Block299_represents r hr
  · exact candidate22Delta444Block300_represents r hr
  · exact candidate22Delta444Block301_represents r hr
  · exact candidate22Delta444Block302_represents r hr
  · exact candidate22Delta444Block303_represents r hr
  · exact candidate22Delta444Block304_represents r hr
  · exact candidate22Delta444Block305_represents r hr
  · exact candidate22Delta444Block306_represents r hr
  · exact candidate22Delta444Block307_represents r hr
  · exact candidate22Delta444Block308_represents r hr
  · exact candidate22Delta444Block309_represents r hr
  · exact candidate22Delta444Block310_represents r hr
  · exact candidate22Delta444Block311_represents r hr
  · exact candidate22Delta444Block312_represents r hr
  · exact candidate22Delta444Block313_represents r hr
  · exact candidate22Delta444Block314_represents r hr
  · exact candidate22Delta444Block315_represents r hr
  · exact candidate22Delta444Block316_represents r hr
  · exact candidate22Delta444Block317_represents r hr
  · exact candidate22Delta444Block318_represents r hr
  · exact candidate22Delta444Block319_represents r hr
  · exact candidate22Delta444Block320_represents r hr
  · exact candidate22Delta444Block321_represents r hr
  · exact candidate22Delta444Block322_represents r hr
  · exact candidate22Delta444Block323_represents r hr
  · exact candidate22Delta444Block324_represents r hr
  · exact candidate22Delta444Block325_represents r hr
  · exact candidate22Delta444Block326_represents r hr
  · exact candidate22Delta444Block327_represents r hr
  · exact candidate22Delta444Block328_represents r hr
  · exact candidate22Delta444Block329_represents r hr
  · exact candidate22Delta444Block330_represents r hr
  · exact candidate22Delta444Block331_represents r hr
  · exact candidate22Delta444Block332_represents r hr
  · exact candidate22Delta444Block333_represents r hr
  · exact candidate22Delta444Block334_represents r hr
  · exact candidate22Delta444Block335_represents r hr
  · exact candidate22Delta444Block336_represents r hr
  · exact candidate22Delta444Block337_represents r hr
  · exact candidate22Delta444Block338_represents r hr
  · exact candidate22Delta444Block339_represents r hr
  · exact candidate22Delta444Block340_represents r hr
  · exact candidate22Delta444Block341_represents r hr
  · exact candidate22Delta444Block342_represents r hr
  · exact candidate22Delta444Block343_represents r hr
  · exact candidate22Delta444Block344_represents r hr
  · exact candidate22Delta444Block345_represents r hr
  · exact candidate22Delta444Block346_represents r hr

private theorem candidate22Delta444BlockCasesRight (b : Fin 174) (r : Fin 32)
    (hr : 32 * (Fin.natAdd 173 b).val + r.val ≤ 11100) :
    Represents candidate22Delta444Matrix.toQuadraticForm'
      (32 * (Fin.natAdd 173 b).val + r.val) := by
  revert r
  refine Fin.addCases (m := 87) (n := 87) ?_ ?_ b
  · exact candidate22Delta444BlockCasesRightLeft
  · exact candidate22Delta444BlockCasesRightRight

theorem candidate22Delta444_all_blocks (b : Fin 347) (r : Fin 32)
    (hr : 32 * b.val + r.val ≤ 11100) :
    Represents candidate22Delta444Matrix.toQuadraticForm' (32 * b.val + r.val) := by
  revert r
  refine Fin.addCases (m := 173) (n := 174) ?_ ?_ b
  · exact candidate22Delta444BlockCasesLeft
  · exact candidate22Delta444BlockCasesRight

theorem candidate22Delta444_represents_initial {n : ℕ} (hn : n ≤ 11100) :
    Represents candidate22Delta444Matrix.toQuadraticForm' n := by
  let b : Fin 347 := ⟨n / 32, by omega⟩
  let r : Fin 32 := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
  have he : 32 * b.val + r.val = n := by dsimp [b, r]; omega
  simpa only [he] using candidate22Delta444_all_blocks b r (by omega)

end Freely290

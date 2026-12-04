/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.GeneratedCandidate22Delta348Initial00
public import LeanPool.Freely290.GeneratedCandidate22Delta348Initial01
public import LeanPool.Freely290.GeneratedCandidate22Delta348Initial02
public import LeanPool.Freely290.GeneratedCandidate22Delta348Initial03

/-! # Candidate 22 delta 348 initial

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private theorem candidate22Delta348BlockCasesLeftLeft (b : Fin 98) (r : Fin 32)
    (hr : 32 * (Fin.castAdd 196 (Fin.castAdd 98 b)).val + r.val ≤ 12528) :
    Represents candidate22Delta348Matrix.toQuadraticForm'
      (32 * (Fin.castAdd 196 (Fin.castAdd 98 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta348Block000_represents r hr
  · exact candidate22Delta348Block001_represents r hr
  · exact candidate22Delta348Block002_represents r hr
  · exact candidate22Delta348Block003_represents r hr
  · exact candidate22Delta348Block004_represents r hr
  · exact candidate22Delta348Block005_represents r hr
  · exact candidate22Delta348Block006_represents r hr
  · exact candidate22Delta348Block007_represents r hr
  · exact candidate22Delta348Block008_represents r hr
  · exact candidate22Delta348Block009_represents r hr
  · exact candidate22Delta348Block010_represents r hr
  · exact candidate22Delta348Block011_represents r hr
  · exact candidate22Delta348Block012_represents r hr
  · exact candidate22Delta348Block013_represents r hr
  · exact candidate22Delta348Block014_represents r hr
  · exact candidate22Delta348Block015_represents r hr
  · exact candidate22Delta348Block016_represents r hr
  · exact candidate22Delta348Block017_represents r hr
  · exact candidate22Delta348Block018_represents r hr
  · exact candidate22Delta348Block019_represents r hr
  · exact candidate22Delta348Block020_represents r hr
  · exact candidate22Delta348Block021_represents r hr
  · exact candidate22Delta348Block022_represents r hr
  · exact candidate22Delta348Block023_represents r hr
  · exact candidate22Delta348Block024_represents r hr
  · exact candidate22Delta348Block025_represents r hr
  · exact candidate22Delta348Block026_represents r hr
  · exact candidate22Delta348Block027_represents r hr
  · exact candidate22Delta348Block028_represents r hr
  · exact candidate22Delta348Block029_represents r hr
  · exact candidate22Delta348Block030_represents r hr
  · exact candidate22Delta348Block031_represents r hr
  · exact candidate22Delta348Block032_represents r hr
  · exact candidate22Delta348Block033_represents r hr
  · exact candidate22Delta348Block034_represents r hr
  · exact candidate22Delta348Block035_represents r hr
  · exact candidate22Delta348Block036_represents r hr
  · exact candidate22Delta348Block037_represents r hr
  · exact candidate22Delta348Block038_represents r hr
  · exact candidate22Delta348Block039_represents r hr
  · exact candidate22Delta348Block040_represents r hr
  · exact candidate22Delta348Block041_represents r hr
  · exact candidate22Delta348Block042_represents r hr
  · exact candidate22Delta348Block043_represents r hr
  · exact candidate22Delta348Block044_represents r hr
  · exact candidate22Delta348Block045_represents r hr
  · exact candidate22Delta348Block046_represents r hr
  · exact candidate22Delta348Block047_represents r hr
  · exact candidate22Delta348Block048_represents r hr
  · exact candidate22Delta348Block049_represents r hr
  · exact candidate22Delta348Block050_represents r hr
  · exact candidate22Delta348Block051_represents r hr
  · exact candidate22Delta348Block052_represents r hr
  · exact candidate22Delta348Block053_represents r hr
  · exact candidate22Delta348Block054_represents r hr
  · exact candidate22Delta348Block055_represents r hr
  · exact candidate22Delta348Block056_represents r hr
  · exact candidate22Delta348Block057_represents r hr
  · exact candidate22Delta348Block058_represents r hr
  · exact candidate22Delta348Block059_represents r hr
  · exact candidate22Delta348Block060_represents r hr
  · exact candidate22Delta348Block061_represents r hr
  · exact candidate22Delta348Block062_represents r hr
  · exact candidate22Delta348Block063_represents r hr
  · exact candidate22Delta348Block064_represents r hr
  · exact candidate22Delta348Block065_represents r hr
  · exact candidate22Delta348Block066_represents r hr
  · exact candidate22Delta348Block067_represents r hr
  · exact candidate22Delta348Block068_represents r hr
  · exact candidate22Delta348Block069_represents r hr
  · exact candidate22Delta348Block070_represents r hr
  · exact candidate22Delta348Block071_represents r hr
  · exact candidate22Delta348Block072_represents r hr
  · exact candidate22Delta348Block073_represents r hr
  · exact candidate22Delta348Block074_represents r hr
  · exact candidate22Delta348Block075_represents r hr
  · exact candidate22Delta348Block076_represents r hr
  · exact candidate22Delta348Block077_represents r hr
  · exact candidate22Delta348Block078_represents r hr
  · exact candidate22Delta348Block079_represents r hr
  · exact candidate22Delta348Block080_represents r hr
  · exact candidate22Delta348Block081_represents r hr
  · exact candidate22Delta348Block082_represents r hr
  · exact candidate22Delta348Block083_represents r hr
  · exact candidate22Delta348Block084_represents r hr
  · exact candidate22Delta348Block085_represents r hr
  · exact candidate22Delta348Block086_represents r hr
  · exact candidate22Delta348Block087_represents r hr
  · exact candidate22Delta348Block088_represents r hr
  · exact candidate22Delta348Block089_represents r hr
  · exact candidate22Delta348Block090_represents r hr
  · exact candidate22Delta348Block091_represents r hr
  · exact candidate22Delta348Block092_represents r hr
  · exact candidate22Delta348Block093_represents r hr
  · exact candidate22Delta348Block094_represents r hr
  · exact candidate22Delta348Block095_represents r hr
  · exact candidate22Delta348Block096_represents r hr
  · exact candidate22Delta348Block097_represents r hr

private theorem candidate22Delta348BlockCasesLeftRight (b : Fin 98) (r : Fin 32)
    (hr : 32 * (Fin.castAdd 196 (Fin.natAdd 98 b)).val + r.val ≤ 12528) :
    Represents candidate22Delta348Matrix.toQuadraticForm'
      (32 * (Fin.castAdd 196 (Fin.natAdd 98 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta348Block098_represents r hr
  · exact candidate22Delta348Block099_represents r hr
  · exact candidate22Delta348Block100_represents r hr
  · exact candidate22Delta348Block101_represents r hr
  · exact candidate22Delta348Block102_represents r hr
  · exact candidate22Delta348Block103_represents r hr
  · exact candidate22Delta348Block104_represents r hr
  · exact candidate22Delta348Block105_represents r hr
  · exact candidate22Delta348Block106_represents r hr
  · exact candidate22Delta348Block107_represents r hr
  · exact candidate22Delta348Block108_represents r hr
  · exact candidate22Delta348Block109_represents r hr
  · exact candidate22Delta348Block110_represents r hr
  · exact candidate22Delta348Block111_represents r hr
  · exact candidate22Delta348Block112_represents r hr
  · exact candidate22Delta348Block113_represents r hr
  · exact candidate22Delta348Block114_represents r hr
  · exact candidate22Delta348Block115_represents r hr
  · exact candidate22Delta348Block116_represents r hr
  · exact candidate22Delta348Block117_represents r hr
  · exact candidate22Delta348Block118_represents r hr
  · exact candidate22Delta348Block119_represents r hr
  · exact candidate22Delta348Block120_represents r hr
  · exact candidate22Delta348Block121_represents r hr
  · exact candidate22Delta348Block122_represents r hr
  · exact candidate22Delta348Block123_represents r hr
  · exact candidate22Delta348Block124_represents r hr
  · exact candidate22Delta348Block125_represents r hr
  · exact candidate22Delta348Block126_represents r hr
  · exact candidate22Delta348Block127_represents r hr
  · exact candidate22Delta348Block128_represents r hr
  · exact candidate22Delta348Block129_represents r hr
  · exact candidate22Delta348Block130_represents r hr
  · exact candidate22Delta348Block131_represents r hr
  · exact candidate22Delta348Block132_represents r hr
  · exact candidate22Delta348Block133_represents r hr
  · exact candidate22Delta348Block134_represents r hr
  · exact candidate22Delta348Block135_represents r hr
  · exact candidate22Delta348Block136_represents r hr
  · exact candidate22Delta348Block137_represents r hr
  · exact candidate22Delta348Block138_represents r hr
  · exact candidate22Delta348Block139_represents r hr
  · exact candidate22Delta348Block140_represents r hr
  · exact candidate22Delta348Block141_represents r hr
  · exact candidate22Delta348Block142_represents r hr
  · exact candidate22Delta348Block143_represents r hr
  · exact candidate22Delta348Block144_represents r hr
  · exact candidate22Delta348Block145_represents r hr
  · exact candidate22Delta348Block146_represents r hr
  · exact candidate22Delta348Block147_represents r hr
  · exact candidate22Delta348Block148_represents r hr
  · exact candidate22Delta348Block149_represents r hr
  · exact candidate22Delta348Block150_represents r hr
  · exact candidate22Delta348Block151_represents r hr
  · exact candidate22Delta348Block152_represents r hr
  · exact candidate22Delta348Block153_represents r hr
  · exact candidate22Delta348Block154_represents r hr
  · exact candidate22Delta348Block155_represents r hr
  · exact candidate22Delta348Block156_represents r hr
  · exact candidate22Delta348Block157_represents r hr
  · exact candidate22Delta348Block158_represents r hr
  · exact candidate22Delta348Block159_represents r hr
  · exact candidate22Delta348Block160_represents r hr
  · exact candidate22Delta348Block161_represents r hr
  · exact candidate22Delta348Block162_represents r hr
  · exact candidate22Delta348Block163_represents r hr
  · exact candidate22Delta348Block164_represents r hr
  · exact candidate22Delta348Block165_represents r hr
  · exact candidate22Delta348Block166_represents r hr
  · exact candidate22Delta348Block167_represents r hr
  · exact candidate22Delta348Block168_represents r hr
  · exact candidate22Delta348Block169_represents r hr
  · exact candidate22Delta348Block170_represents r hr
  · exact candidate22Delta348Block171_represents r hr
  · exact candidate22Delta348Block172_represents r hr
  · exact candidate22Delta348Block173_represents r hr
  · exact candidate22Delta348Block174_represents r hr
  · exact candidate22Delta348Block175_represents r hr
  · exact candidate22Delta348Block176_represents r hr
  · exact candidate22Delta348Block177_represents r hr
  · exact candidate22Delta348Block178_represents r hr
  · exact candidate22Delta348Block179_represents r hr
  · exact candidate22Delta348Block180_represents r hr
  · exact candidate22Delta348Block181_represents r hr
  · exact candidate22Delta348Block182_represents r hr
  · exact candidate22Delta348Block183_represents r hr
  · exact candidate22Delta348Block184_represents r hr
  · exact candidate22Delta348Block185_represents r hr
  · exact candidate22Delta348Block186_represents r hr
  · exact candidate22Delta348Block187_represents r hr
  · exact candidate22Delta348Block188_represents r hr
  · exact candidate22Delta348Block189_represents r hr
  · exact candidate22Delta348Block190_represents r hr
  · exact candidate22Delta348Block191_represents r hr
  · exact candidate22Delta348Block192_represents r hr
  · exact candidate22Delta348Block193_represents r hr
  · exact candidate22Delta348Block194_represents r hr
  · exact candidate22Delta348Block195_represents r hr

private theorem candidate22Delta348BlockCasesLeft (b : Fin 196) (r : Fin 32)
    (hr : 32 * (Fin.castAdd 196 b).val + r.val ≤ 12528) :
    Represents candidate22Delta348Matrix.toQuadraticForm'
      (32 * (Fin.castAdd 196 b).val + r.val) := by
  revert r
  refine Fin.addCases (m := 98) (n := 98) ?_ ?_ b
  · exact candidate22Delta348BlockCasesLeftLeft
  · exact candidate22Delta348BlockCasesLeftRight

private theorem candidate22Delta348BlockCasesRightLeft (b : Fin 98) (r : Fin 32)
    (hr : 32 * (Fin.natAdd 196 (Fin.castAdd 98 b)).val + r.val ≤ 12528) :
    Represents candidate22Delta348Matrix.toQuadraticForm'
      (32 * (Fin.natAdd 196 (Fin.castAdd 98 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta348Block196_represents r hr
  · exact candidate22Delta348Block197_represents r hr
  · exact candidate22Delta348Block198_represents r hr
  · exact candidate22Delta348Block199_represents r hr
  · exact candidate22Delta348Block200_represents r hr
  · exact candidate22Delta348Block201_represents r hr
  · exact candidate22Delta348Block202_represents r hr
  · exact candidate22Delta348Block203_represents r hr
  · exact candidate22Delta348Block204_represents r hr
  · exact candidate22Delta348Block205_represents r hr
  · exact candidate22Delta348Block206_represents r hr
  · exact candidate22Delta348Block207_represents r hr
  · exact candidate22Delta348Block208_represents r hr
  · exact candidate22Delta348Block209_represents r hr
  · exact candidate22Delta348Block210_represents r hr
  · exact candidate22Delta348Block211_represents r hr
  · exact candidate22Delta348Block212_represents r hr
  · exact candidate22Delta348Block213_represents r hr
  · exact candidate22Delta348Block214_represents r hr
  · exact candidate22Delta348Block215_represents r hr
  · exact candidate22Delta348Block216_represents r hr
  · exact candidate22Delta348Block217_represents r hr
  · exact candidate22Delta348Block218_represents r hr
  · exact candidate22Delta348Block219_represents r hr
  · exact candidate22Delta348Block220_represents r hr
  · exact candidate22Delta348Block221_represents r hr
  · exact candidate22Delta348Block222_represents r hr
  · exact candidate22Delta348Block223_represents r hr
  · exact candidate22Delta348Block224_represents r hr
  · exact candidate22Delta348Block225_represents r hr
  · exact candidate22Delta348Block226_represents r hr
  · exact candidate22Delta348Block227_represents r hr
  · exact candidate22Delta348Block228_represents r hr
  · exact candidate22Delta348Block229_represents r hr
  · exact candidate22Delta348Block230_represents r hr
  · exact candidate22Delta348Block231_represents r hr
  · exact candidate22Delta348Block232_represents r hr
  · exact candidate22Delta348Block233_represents r hr
  · exact candidate22Delta348Block234_represents r hr
  · exact candidate22Delta348Block235_represents r hr
  · exact candidate22Delta348Block236_represents r hr
  · exact candidate22Delta348Block237_represents r hr
  · exact candidate22Delta348Block238_represents r hr
  · exact candidate22Delta348Block239_represents r hr
  · exact candidate22Delta348Block240_represents r hr
  · exact candidate22Delta348Block241_represents r hr
  · exact candidate22Delta348Block242_represents r hr
  · exact candidate22Delta348Block243_represents r hr
  · exact candidate22Delta348Block244_represents r hr
  · exact candidate22Delta348Block245_represents r hr
  · exact candidate22Delta348Block246_represents r hr
  · exact candidate22Delta348Block247_represents r hr
  · exact candidate22Delta348Block248_represents r hr
  · exact candidate22Delta348Block249_represents r hr
  · exact candidate22Delta348Block250_represents r hr
  · exact candidate22Delta348Block251_represents r hr
  · exact candidate22Delta348Block252_represents r hr
  · exact candidate22Delta348Block253_represents r hr
  · exact candidate22Delta348Block254_represents r hr
  · exact candidate22Delta348Block255_represents r hr
  · exact candidate22Delta348Block256_represents r hr
  · exact candidate22Delta348Block257_represents r hr
  · exact candidate22Delta348Block258_represents r hr
  · exact candidate22Delta348Block259_represents r hr
  · exact candidate22Delta348Block260_represents r hr
  · exact candidate22Delta348Block261_represents r hr
  · exact candidate22Delta348Block262_represents r hr
  · exact candidate22Delta348Block263_represents r hr
  · exact candidate22Delta348Block264_represents r hr
  · exact candidate22Delta348Block265_represents r hr
  · exact candidate22Delta348Block266_represents r hr
  · exact candidate22Delta348Block267_represents r hr
  · exact candidate22Delta348Block268_represents r hr
  · exact candidate22Delta348Block269_represents r hr
  · exact candidate22Delta348Block270_represents r hr
  · exact candidate22Delta348Block271_represents r hr
  · exact candidate22Delta348Block272_represents r hr
  · exact candidate22Delta348Block273_represents r hr
  · exact candidate22Delta348Block274_represents r hr
  · exact candidate22Delta348Block275_represents r hr
  · exact candidate22Delta348Block276_represents r hr
  · exact candidate22Delta348Block277_represents r hr
  · exact candidate22Delta348Block278_represents r hr
  · exact candidate22Delta348Block279_represents r hr
  · exact candidate22Delta348Block280_represents r hr
  · exact candidate22Delta348Block281_represents r hr
  · exact candidate22Delta348Block282_represents r hr
  · exact candidate22Delta348Block283_represents r hr
  · exact candidate22Delta348Block284_represents r hr
  · exact candidate22Delta348Block285_represents r hr
  · exact candidate22Delta348Block286_represents r hr
  · exact candidate22Delta348Block287_represents r hr
  · exact candidate22Delta348Block288_represents r hr
  · exact candidate22Delta348Block289_represents r hr
  · exact candidate22Delta348Block290_represents r hr
  · exact candidate22Delta348Block291_represents r hr
  · exact candidate22Delta348Block292_represents r hr
  · exact candidate22Delta348Block293_represents r hr

private theorem candidate22Delta348BlockCasesRightRight (b : Fin 98) (r : Fin 32)
    (hr : 32 * (Fin.natAdd 196 (Fin.natAdd 98 b)).val + r.val ≤ 12528) :
    Represents candidate22Delta348Matrix.toQuadraticForm'
      (32 * (Fin.natAdd 196 (Fin.natAdd 98 b)).val + r.val) := by
  fin_cases b
  · exact candidate22Delta348Block294_represents r hr
  · exact candidate22Delta348Block295_represents r hr
  · exact candidate22Delta348Block296_represents r hr
  · exact candidate22Delta348Block297_represents r hr
  · exact candidate22Delta348Block298_represents r hr
  · exact candidate22Delta348Block299_represents r hr
  · exact candidate22Delta348Block300_represents r hr
  · exact candidate22Delta348Block301_represents r hr
  · exact candidate22Delta348Block302_represents r hr
  · exact candidate22Delta348Block303_represents r hr
  · exact candidate22Delta348Block304_represents r hr
  · exact candidate22Delta348Block305_represents r hr
  · exact candidate22Delta348Block306_represents r hr
  · exact candidate22Delta348Block307_represents r hr
  · exact candidate22Delta348Block308_represents r hr
  · exact candidate22Delta348Block309_represents r hr
  · exact candidate22Delta348Block310_represents r hr
  · exact candidate22Delta348Block311_represents r hr
  · exact candidate22Delta348Block312_represents r hr
  · exact candidate22Delta348Block313_represents r hr
  · exact candidate22Delta348Block314_represents r hr
  · exact candidate22Delta348Block315_represents r hr
  · exact candidate22Delta348Block316_represents r hr
  · exact candidate22Delta348Block317_represents r hr
  · exact candidate22Delta348Block318_represents r hr
  · exact candidate22Delta348Block319_represents r hr
  · exact candidate22Delta348Block320_represents r hr
  · exact candidate22Delta348Block321_represents r hr
  · exact candidate22Delta348Block322_represents r hr
  · exact candidate22Delta348Block323_represents r hr
  · exact candidate22Delta348Block324_represents r hr
  · exact candidate22Delta348Block325_represents r hr
  · exact candidate22Delta348Block326_represents r hr
  · exact candidate22Delta348Block327_represents r hr
  · exact candidate22Delta348Block328_represents r hr
  · exact candidate22Delta348Block329_represents r hr
  · exact candidate22Delta348Block330_represents r hr
  · exact candidate22Delta348Block331_represents r hr
  · exact candidate22Delta348Block332_represents r hr
  · exact candidate22Delta348Block333_represents r hr
  · exact candidate22Delta348Block334_represents r hr
  · exact candidate22Delta348Block335_represents r hr
  · exact candidate22Delta348Block336_represents r hr
  · exact candidate22Delta348Block337_represents r hr
  · exact candidate22Delta348Block338_represents r hr
  · exact candidate22Delta348Block339_represents r hr
  · exact candidate22Delta348Block340_represents r hr
  · exact candidate22Delta348Block341_represents r hr
  · exact candidate22Delta348Block342_represents r hr
  · exact candidate22Delta348Block343_represents r hr
  · exact candidate22Delta348Block344_represents r hr
  · exact candidate22Delta348Block345_represents r hr
  · exact candidate22Delta348Block346_represents r hr
  · exact candidate22Delta348Block347_represents r hr
  · exact candidate22Delta348Block348_represents r hr
  · exact candidate22Delta348Block349_represents r hr
  · exact candidate22Delta348Block350_represents r hr
  · exact candidate22Delta348Block351_represents r hr
  · exact candidate22Delta348Block352_represents r hr
  · exact candidate22Delta348Block353_represents r hr
  · exact candidate22Delta348Block354_represents r hr
  · exact candidate22Delta348Block355_represents r hr
  · exact candidate22Delta348Block356_represents r hr
  · exact candidate22Delta348Block357_represents r hr
  · exact candidate22Delta348Block358_represents r hr
  · exact candidate22Delta348Block359_represents r hr
  · exact candidate22Delta348Block360_represents r hr
  · exact candidate22Delta348Block361_represents r hr
  · exact candidate22Delta348Block362_represents r hr
  · exact candidate22Delta348Block363_represents r hr
  · exact candidate22Delta348Block364_represents r hr
  · exact candidate22Delta348Block365_represents r hr
  · exact candidate22Delta348Block366_represents r hr
  · exact candidate22Delta348Block367_represents r hr
  · exact candidate22Delta348Block368_represents r hr
  · exact candidate22Delta348Block369_represents r hr
  · exact candidate22Delta348Block370_represents r hr
  · exact candidate22Delta348Block371_represents r hr
  · exact candidate22Delta348Block372_represents r hr
  · exact candidate22Delta348Block373_represents r hr
  · exact candidate22Delta348Block374_represents r hr
  · exact candidate22Delta348Block375_represents r hr
  · exact candidate22Delta348Block376_represents r hr
  · exact candidate22Delta348Block377_represents r hr
  · exact candidate22Delta348Block378_represents r hr
  · exact candidate22Delta348Block379_represents r hr
  · exact candidate22Delta348Block380_represents r hr
  · exact candidate22Delta348Block381_represents r hr
  · exact candidate22Delta348Block382_represents r hr
  · exact candidate22Delta348Block383_represents r hr
  · exact candidate22Delta348Block384_represents r hr
  · exact candidate22Delta348Block385_represents r hr
  · exact candidate22Delta348Block386_represents r hr
  · exact candidate22Delta348Block387_represents r hr
  · exact candidate22Delta348Block388_represents r hr
  · exact candidate22Delta348Block389_represents r hr
  · exact candidate22Delta348Block390_represents r hr
  · exact candidate22Delta348Block391_represents r hr

private theorem candidate22Delta348BlockCasesRight (b : Fin 196) (r : Fin 32)
    (hr : 32 * (Fin.natAdd 196 b).val + r.val ≤ 12528) :
    Represents candidate22Delta348Matrix.toQuadraticForm'
      (32 * (Fin.natAdd 196 b).val + r.val) := by
  revert r
  refine Fin.addCases (m := 98) (n := 98) ?_ ?_ b
  · exact candidate22Delta348BlockCasesRightLeft
  · exact candidate22Delta348BlockCasesRightRight

theorem candidate22Delta348_all_blocks (b : Fin 392) (r : Fin 32)
    (hr : 32 * b.val + r.val ≤ 12528) :
    Represents candidate22Delta348Matrix.toQuadraticForm' (32 * b.val + r.val) := by
  revert r
  refine Fin.addCases (m := 196) (n := 196) ?_ ?_ b
  · exact candidate22Delta348BlockCasesLeft
  · exact candidate22Delta348BlockCasesRight

theorem candidate22Delta348_represents_initial {n : ℕ} (hn : n ≤ 12528) :
    Represents candidate22Delta348Matrix.toQuadraticForm' n := by
  let b : Fin 392 := ⟨n / 32, by omega⟩
  let r : Fin 32 := ⟨n % 32, Nat.mod_lt _ (by decide)⟩
  have he : 32 * b.val + r.val = n := by dsimp [b, r]; omega
  simpa only [he] using candidate22Delta348_all_blocks b r (by omega)

end Freely290

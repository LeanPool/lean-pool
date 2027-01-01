/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x11 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x11f0` for the tripleq17x11face0 case. -/
noncomputable def q17x11f0_part_0000 : Tree := (.leaf [o17x6056, o17x5136, o17x6057])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0001 : Tree := (.leaf [o17x6056,o17x6058,o17x5136,o17x5126])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0002 : Tree := (.leaf [o17x6056,o17x6058,o17x6059])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0003 : Tree := (.leaf [o17x5136,o17x5125,o17x5126])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0004 : Tree := (.split [o17x5225, o17x6052, o17x6053,
    o17x5382, o17x5135, o17x6054, o17x6055, o17x5138] q17x11f0_part_0000 q17x11f0_part_0001
    q17x11f0_part_0002 q17x11f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0005 : Tree := (.leaf [o17x6062, o17x5131,
   o17x6063, o17x5473, o17x6054, o17x6055, o17x5137, o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0006 : Tree := (.leaf [o17x5142,o17x6064,o17x5128,o17x6065])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0007 : Tree := (.leaf [o17x5225,o17x5473])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0008 : Tree := (.leaf [o17x5128,o17x6063])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0009 : Tree := (.split [o17x6052, o17x5382, o17x6058,
    o17x5125, o17x6060, o17x6061] q17x11f0_part_0005 q17x11f0_part_0006 q17x11f0_part_0007
    q17x11f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0010 : Tree := (.leaf [o17x6066, o17x5131])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0011 : Tree := (.leaf [o17x6066,o17x6060])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0012 : Tree := (.leaf [o17x6066])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0013 : Tree := (.leaf
    [o17x5131,o17x6052,o17x6060,o17x5137,o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0014 : Tree := (.split [o17x5225, o17x5382, o17x5135,
    o17x6058, o17x5144, o17x5473, o17x6054, o17x6061] q17x11f0_part_0010 q17x11f0_part_0011
    q17x11f0_part_0012 q17x11f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0015 : Tree := (.leaf [o17x5165, o17x6062])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0016 : Tree := (.leaf [o17x5165,o17x6061])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0017 : Tree := (.leaf
    [o17x6062,o17x5382,o17x6054,o17x6055,o17x6061])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0018 : Tree := (.leaf [o17x5165])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0019 : Tree := (.split [o17x6052, o17x6053, o17x5135,
    o17x5125, o17x6067, o17x6063, o17x6060, o17x5137] q17x11f0_part_0015 q17x11f0_part_0016
    q17x11f0_part_0017 q17x11f0_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0020 : Tree := (.split [o17x5355, o17x6032, o17x6033,
    o17x5102, o17x5103, o17x6034, o17x6035,
    o17x5104, o17x6036, o17x6037, o17x5106, o17x6038, o17x5107, o17x5108, o17x6039, o17x6040,
    o17x5109, o17x6041, o17x5110, o17x5111, o17x6042, o17x5145, o17x6043, o17x6044, o17x5161,
    o17x5115, o17x5116, o17x5117, o17x6045, o17x6046, o17x6047, o17x5118, o17x6048, o17x5181,
    o17x6049, o17x6050, o17x5448, o17x6051, o17x5122] q17x11f0_part_0004 q17x11f0_part_0009
    q17x11f0_part_0014 q17x11f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0021 : Tree := (.leaf [o17x6074, o17x5159, o17x5503,
    o17x6075, o17x5486, o17x6076])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0022 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0023 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0024 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0025 : Tree := (.split [o17x5103, o17x6035, o17x5104,
    o17x6037, o17x5106, o17x6071, o17x5128, o17x5151,
   o17x6065, o17x5111, o17x6042, o17x6044, o17x5161, o17x6072, o17x5502, o17x5113, o17x6073,
   o17x6050, o17x5122] q17x11f0_part_0021 q17x11f0_part_0022 q17x11f0_part_0023 q17x11f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0026 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0027 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0028 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0029 : Tree := (.split [o17x5142, o17x6064, o17x6033,
    o17x5102, o17x5169, o17x6068, o17x6038, o17x5107,
   o17x5143, o17x6041, o17x5144, o17x6069, o17x6070, o17x5145, o17x5146, o17x5181, o17x6051]
    q17x11f0_part_0025 q17x11f0_part_0026 q17x11f0_part_0027 q17x11f0_part_0028)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0030 : Tree := (.leaf [o17x5355, o17x6054, o17x5448])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0031 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0032 : Tree := (.leaf
    [o17x6084,o17x6069,o17x5146,o17x6054,o17x6085,o17x5260])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0033 : Tree := (.leaf [o17x5355,o17x5159,o17x6060,o17x5448])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0034 : Tree := (.split [o17x6032, o17x6066, o17x6036,
    o17x6062, o17x5376, o17x6037, o17x5107, o17x6056,
   o17x6083, o17x6041, o17x5111, o17x5328] q17x11f0_part_0030 q17x11f0_part_0031 q17x11f0_part_0032
    q17x11f0_part_0033)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0035 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0036 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0037 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0038 : Tree := (.split [o17x5385, o17x6035, o17x5104,
    o17x5106, o17x6078, o17x6065, o17x5382, o17x6038,
   o17x6039, o17x6058, o17x6040, o17x5144, o17x6042, o17x6079, o17x6044, o17x5161, o17x6072,
   o17x5502, o17x5503, o17x5113, o17x5407, o17x5115, o17x6080, o17x6046, o17x6081, o17x5486,
   o17x5359, o17x5473, o17x6082, o17x6050, o17x5126, o17x6051, o17x5469, o17x5122, o17x6061]
    q17x11f0_part_0034 q17x11f0_part_0035 q17x11f0_part_0036 q17x11f0_part_0037)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0039 : Tree := (.leaf [o17x6032, o17x6049, o17x5137])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0040 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0041 : Tree := (.leaf [o17x6032,o17x6074,o17x6049,o17x6061])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0042 : Tree := (.leaf
    [o17x5166,o17x6069,o17x5146,o17x6093,o17x6094,o17x5137])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0043 : Tree := (.split [o17x5355, o17x5165, o17x6036,
    o17x5131, o17x6091, o17x5106, o17x6038, o17x5135,
   o17x5136, o17x5145, o17x6044, o17x6092] q17x11f0_part_0039 q17x11f0_part_0040 q17x11f0_part_0041
    q17x11f0_part_0042)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0044 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0045 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0046 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0047 : Tree := (.split [o17x6086, o17x6035, o17x5104,
    o17x6037, o17x5158, o17x5128, o17x6052, o17x5107,
   o17x5108, o17x5109, o17x5125, o17x6041, o17x5111, o17x6042, o17x6067, o17x5161, o17x6072,
   o17x5113, o17x6073, o17x6075, o17x5116, o17x6087, o17x6045, o17x6088, o17x5405, o17x6089,
   o17x6063, o17x6076, o17x5181, o17x6090, o17x6050, o17x6060, o17x5157, o17x5122, o17x6059]
    q17x11f0_part_0043 q17x11f0_part_0044 q17x11f0_part_0045 q17x11f0_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0048 : Tree := (.split [o17x6008, o17x5082, o17x5083,
    o17x5084, o17x6009, o17x6010, o17x6011,
    o17x5085, o17x5086, o17x6012, o17x5087, o17x5088, o17x6013, o17x6014, o17x6015, o17x5089,
    o17x5090, o17x6016, o17x6017, o17x6018, o17x5091, o17x6019, o17x6020, o17x6021, o17x5092,
    o17x5093, o17x5094, o17x6022, o17x5095, o17x6023, o17x5402, o17x6024, o17x6025, o17x5096,
    o17x5097, o17x6026, o17x6027, o17x5099, o17x6028, o17x6029, o17x5100, o17x5101, o17x6030,
    o17x6031] q17x11f0_part_0020 q17x11f0_part_0029 q17x11f0_part_0038 q17x11f0_part_0047)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0049 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0050 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0051 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0052 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0053 : Tree := (.split [o17x5201, o17x6095, o17x5153,
    o17x6096, o17x6097, o17x5431, o17x6098, o17x6099,
   o17x6100, o17x5435, o17x5505, o17x6038, o17x6101, o17x6102, o17x5107, o17x5144, o17x5206,
   o17x6067, o17x6103, o17x5307, o17x6093, o17x6104, o17x6105, o17x5091, o17x6106, o17x5416,
   o17x6085, o17x6107, o17x6023, o17x6108, o17x5492] q17x11f0_part_0049 q17x11f0_part_0050
    q17x11f0_part_0051 q17x11f0_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0054 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0055 : Tree := (.leaf [o17x6077])
/-- Generated certificate helper. -/
noncomputable def q17x11f0_part_0056 : Tree := (.split [] q17x11f0_part_0048
    q17x11f0_part_0053 q17x11f0_part_0054 q17x11f0_part_0055)

/-- Generated certificate tree. -/
noncomputable def q17x11f0 : Tree := q17x11f0_part_0056
theorem okq17x11f0 : (covered 17 dirs17 (5, 3, 3) (1, 0, 0) (0, 1, 1) q17x11f0 |||
  (sunMask% [
      "1z64/90400000000080000002z42/4z63/8z51/2z113/2z104/8z42/1z21/11800000000800000",
      "002z311/4z24/8z47/4z586/824009z15/240004z110/4z38/cz109/21z45/4z210/48z14/1z11",
      "52/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples

/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x5f0` for the tripleq23x5face0 case. -/
noncomputable def q23x5f0_part_0000 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0001 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0002 : Tree := (.leaf [o23x3049])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0003 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0004 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0005 : Tree := (.split [o23x3035, o23x4997, o23x3875,
    o23x4998] q23x5f0_part_0001 q23x5f0_part_0002 q23x5f0_part_0003 q23x5f0_part_0004)
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0006 : Tree := (.leaf [o23x3049, o23x4999, o23x3051,
    o23x5000, o23x3064, o23x5001, o23x3069, o23x5002,
   o23x3071, o23x5003, o23x3713, o23x5004])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0007 : Tree := (.leaf
    [o23x4997,o23x5005,o23x3037,o23x3064,o23x5006,o23x3069,o23x3152])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0008 : Tree := (.leaf
    [o23x3035,o23x3049,o23x4999,o23x5007,o23x3822,o23x5003,o23x5008])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0009 : Tree := (.split [o23x4988, o23x3001, o23x4989,
   o23x3005, o23x4990, o23x4991, o23x3007, o23x3008, o23x3154, o23x4992, o23x4993, o23x3024,
   o23x4994, o23x3179, o23x4995, o23x4996] q23x5f0_part_0005 q23x5f0_part_0006 q23x5f0_part_0007
    q23x5f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0010 : Tree := (.leaf [o23x5004])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0011 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0012 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0013 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0014 : Tree := (.split [o23x4988, o23x3001, o23x3049,
    o23x3051,
   o23x5000] q23x5f0_part_0010 q23x5f0_part_0011 q23x5f0_part_0012 q23x5f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0015 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0016 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0017 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0018 : Tree := (.split [o23x3103, o23x5009, o23x4999,
    o23x3064, o23x4990, o23x4991, o23x3104, o23x5010,
   o23x3007, o23x3008, o23x5011, o23x3067, o23x3012, o23x3708, o23x5012, o23x3015, o23x5013,
   o23x3226, o23x5014, o23x5015, o23x5001, o23x3069, o23x5016, o23x3091, o23x5003, o23x3713,
   o23x5017, o23x3115, o23x5018, o23x3748] q23x5f0_part_0014 q23x5f0_part_0015 q23x5f0_part_0016
    q23x5f0_part_0017)
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0019 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0020 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0021 : Tree := (.split [o23x4967, o23x2950, o23x2951,
    o23x4968, o23x4969, o23x2953, o23x2955, o23x2957,
   o23x2959, o23x4970, o23x4971, o23x4972, o23x4973, o23x2964, o23x2968, o23x4974, o23x2971,
   o23x2973, o23x4975, o23x4976, o23x4977, o23x3908, o23x3921, o23x2982, o23x2984, o23x4978,
   o23x4979, o23x2989, o23x4980, o23x4981, o23x4982, o23x4983, o23x2991, o23x4984, o23x4985,
   o23x2996, o23x2997, o23x4986, o23x4987, o23x2999] q23x5f0_part_0009 q23x5f0_part_0018
    q23x5f0_part_0019 q23x5f0_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0022 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0023 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0024 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0025 : Tree := (.leaf [o23x4966])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0026 : Tree := (.split [o23x4997, o23x4967, o23x3163,
    o23x3084, o23x3003, o23x3164, o23x5012, o23x3015,
   o23x5019, o23x5020, o23x5021, o23x5022, o23x5023, o23x5024, o23x2968, o23x5025, o23x3834,
   o23x5026, o23x5027, o23x2971, o23x2973, o23x3174, o23x3177, o23x5028, o23x3179, o23x3626,
   o23x3152, o23x5029, o23x5030, o23x3182, o23x3185, o23x5031, o23x5032, o23x5033, o23x3034,
   o23x3682, o23x4998] q23x5f0_part_0022 q23x5f0_part_0023 q23x5f0_part_0024 q23x5f0_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0027 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0028 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0029 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0030 : Tree := (.leaf [o23x2949])
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0031 : Tree := (.split [o23x3035, o23x2950, o23x5034,
    o23x5035, o23x5036, o23x5037, o23x3052, o23x3275,
   o23x5038, o23x3277, o23x5013, o23x3226, o23x3278, o23x3081, o23x3537, o23x4974, o23x3044,
   o23x5039, o23x4975, o23x4976, o23x3266, o23x5040, o23x5041, o23x5042, o23x4995, o23x5008,
   o23x5043, o23x5044, o23x5045, o23x5046, o23x3290, o23x2993, o23x5047, o23x5048, o23x5049,
   o23x5050, o23x3292] q23x5f0_part_0027 q23x5f0_part_0028 q23x5f0_part_0029 q23x5f0_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x5f0_part_0032 : Tree := (.split [] q23x5f0_part_0000 q23x5f0_part_0021
    q23x5f0_part_0026 q23x5f0_part_0031)

/-- Generated certificate tree. -/
noncomputable def q23x5f0 : Tree := q23x5f0_part_0032
theorem okq23x5f0 : (covered 23 dirs23 (2, 5, 5) (1, 0, 0) (0, 1, 1) q23x5f0 ||| 0x0) =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples

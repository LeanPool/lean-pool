/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x5f0` for the tripleq17x5face0 case. -/
noncomputable def q17x5f0_part_0000 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0001 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0002 : Tree := (.leaf [o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0003 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0004 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0005 : Tree := (.split [o17x2396, o17x3873, o17x3874,
    o17x2399] q17x5f0_part_0001 q17x5f0_part_0002 q17x5f0_part_0003 q17x5f0_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0006 : Tree := (.leaf
    [o17x2412,o17x3875,o17x3876,o17x2440,o17x2425,o17x3877,o17x3878,o17x2431])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0007 : Tree := (.leaf
    [o17x3873,o17x3879,o17x3880,o17x3881,o17x3875])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0008 : Tree := (.leaf
    [o17x2396,o17x2412,o17x2581,o17x2583,o17x3875])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0009 : Tree := (.split [o17x3869, o17x2377, o17x3870,
    o17x3871, o17x2381, o17x2387, o17x2388,
   o17x3872] q17x5f0_part_0005 q17x5f0_part_0006 q17x5f0_part_0007 q17x5f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0010 : Tree := (.leaf [o17x3869, o17x2377, o17x2412,
    o17x3892])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0011 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0012 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0013 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0014 : Tree := (.split [o17x2456, o17x3882, o17x3883,
    o17x2434, o17x3871, o17x2381, o17x3875, o17x3884,
   o17x2440, o17x2426, o17x3885, o17x2462, o17x2463, o17x3886, o17x3887, o17x3888, o17x3889,
   o17x3877, o17x2466, o17x2504, o17x2431, o17x2556, o17x3890, o17x3891, o17x2467] q17x5f0_part_0010
    q17x5f0_part_0011 q17x5f0_part_0012 q17x5f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0015 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0016 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0017 : Tree := (.split [o17x3850, o17x2342, o17x2343,
    o17x3851, o17x2346, o17x3852, o17x3853, o17x2546,
   o17x3854, o17x2350, o17x2351, o17x2352, o17x3855, o17x3856, o17x3857, o17x3858, o17x3859,
   o17x2353, o17x2354, o17x3860, o17x2355, o17x2356, o17x3861, o17x2360, o17x2363, o17x2364,
   o17x3862, o17x3863, o17x3864, o17x3865, o17x2372, o17x2373, o17x2540, o17x3866, o17x3867,
   o17x3868] q17x5f0_part_0009 q17x5f0_part_0014 q17x5f0_part_0015 q17x5f0_part_0016)
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0018 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0019 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0020 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0021 : Tree := (.leaf [o17x3849])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0022 : Tree := (.split [o17x3873, o17x3850, o17x2488,
    o17x2401, o17x2379, o17x3880, o17x3893, o17x3881,
   o17x3894, o17x3895, o17x3896, o17x3897, o17x3884, o17x2491, o17x2405, o17x3898, o17x3899,
   o17x3900, o17x2387, o17x3901, o17x3902, o17x2363, o17x2408, o17x3865, o17x2443, o17x2411,
   o17x2510, o17x2511] q17x5f0_part_0018 q17x5f0_part_0019 q17x5f0_part_0020 q17x5f0_part_0021)
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0023 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0024 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0025 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0026 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0027 : Tree := (.split [o17x2396, o17x2342, o17x3903,
    o17x3904, o17x3870, o17x2581, o17x2582, o17x2583,
   o17x2403, o17x2584, o17x2573, o17x3905, o17x3906, o17x2404, o17x2426, o17x2587, o17x2588,
   o17x2428, o17x3907, o17x2496, o17x2451, o17x3862, o17x3908, o17x2373, o17x3909, o17x3910,
   o17x3911, o17x3912] q17x5f0_part_0023 q17x5f0_part_0024 q17x5f0_part_0025 q17x5f0_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x5f0_part_0028 : Tree := (.split [] q17x5f0_part_0000 q17x5f0_part_0017
    q17x5f0_part_0022 q17x5f0_part_0027)

/-- Generated certificate tree. -/
noncomputable def q17x5f0 : Tree := q17x5f0_part_0028
theorem okq17x5f0 : (covered 17 dirs17 (2, 5, 5) (1, 0, 0) (0, 1, 1) q17x5f0 ||| 0x0) =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples

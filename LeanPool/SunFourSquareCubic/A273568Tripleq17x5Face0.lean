/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x5f0` for the tripleq17x5face0 case. -/
noncomputable def q17x5f0 : Tree := (.split [] (.leaf [o17_3849])
 (.split [o17_3850, o17_2342, o17_2343, o17_3851, o17_2346, o17_3852, o17_3853, o17_2546,
   o17_3854, o17_2350, o17_2351, o17_2352, o17_3855, o17_3856, o17_3857, o17_3858, o17_3859,
   o17_2353, o17_2354, o17_3860, o17_2355, o17_2356, o17_3861, o17_2360, o17_2363, o17_2364,
   o17_3862, o17_3863, o17_3864, o17_3865, o17_2372, o17_2373, o17_2540, o17_3866, o17_3867,
   o17_3868] (.split [o17_3869, o17_2377, o17_3870, o17_3871, o17_2381, o17_2387, o17_2388,
   o17_3872] (.split [o17_2396, o17_3873, o17_3874, o17_2399] (.leaf [o17_3849])
 (.leaf [o17_2412])
 (.leaf [o17_3849])
 (.leaf [o17_2341]))
 (.leaf [o17_2412,o17_3875,o17_3876,o17_2440,o17_2425,o17_3877,o17_3878,o17_2431])
 (.leaf [o17_3873,o17_3879,o17_3880,o17_3881,o17_3875])
 (.leaf [o17_2396,o17_2412,o17_2581,o17_2583,o17_3875]))
 (.split [o17_2456, o17_3882, o17_3883, o17_2434, o17_3871, o17_2381, o17_3875, o17_3884,
   o17_2440, o17_2426, o17_3885, o17_2462, o17_2463, o17_3886, o17_3887, o17_3888, o17_3889,
   o17_3877, o17_2466, o17_2504, o17_2431, o17_2556, o17_3890, o17_3891, o17_2467] (.leaf
   [o17_3869, o17_2377, o17_2412, o17_3892])
 (.leaf [o17_3849])
 (.leaf [o17_3849])
 (.leaf [o17_2341]))
 (.leaf [o17_3849])
 (.leaf [o17_2341]))
 (.split [o17_3873, o17_3850, o17_2488, o17_2401, o17_2379, o17_3880, o17_3893, o17_3881,
   o17_3894, o17_3895, o17_3896, o17_3897, o17_3884, o17_2491, o17_2405, o17_3898, o17_3899,
   o17_3900, o17_2387, o17_3901, o17_3902, o17_2363, o17_2408, o17_3865, o17_2443, o17_2411,
   o17_2510, o17_2511] (.leaf [o17_3849])
 (.leaf [o17_3849])
 (.leaf [o17_3849])
 (.leaf [o17_3849]))
 (.split [o17_2396, o17_2342, o17_3903, o17_3904, o17_3870, o17_2581, o17_2582, o17_2583,
   o17_2403, o17_2584, o17_2573, o17_3905, o17_3906, o17_2404, o17_2426, o17_2587, o17_2588,
   o17_2428, o17_3907, o17_2496, o17_2451, o17_3862, o17_3908, o17_2373, o17_3909, o17_3910,
   o17_3911, o17_3912] (.leaf [o17_2341])
 (.leaf [o17_2341])
 (.leaf [o17_2341])
 (.leaf [o17_2341])))
theorem okq17x5f0 : (covered 17 dirs17 (2, 5, 5) (1, 0, 0) (0, 1, 1) q17x5f0 ||| 0x0) =
  (sunMask% [
      "3g3442/"])
  := by decide +kernel

end Sun273568.Triples

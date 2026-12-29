/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x5f0` for the tripleq19x5face0 case. -/
noncomputable def q19x5f0 : Tree := (.split [] (.leaf [o19_4232])
 (.split [o19_4233, o19_2563, o19_2564, o19_4234, o19_2566, o19_4235, o19_4236, o19_2571,
   o19_4237, o19_4238, o19_4239, o19_4240, o19_2573, o19_4241, o19_4242, o19_2575, o19_2578,
   o19_2580, o19_4243, o19_4244, o19_2583, o19_2584, o19_4245, o19_4246, o19_2585, o19_4247,
   o19_4248, o19_2590, o19_4249, o19_2594, o19_2781, o19_4250, o19_4251, o19_4252, o19_2600]
   (.split [o19_4253, o19_2601, o19_4254, o19_2604, o19_2607, o19_4255, o19_4256, o19_3214,
   o19_2614, o19_2615, o19_4257, o19_4258, o19_2619] (.split [o19_2621, o19_4259] (.leaf
   [o19_4232])
 (.leaf [o19_2627])
 (.leaf [o19_4232])
 (.leaf [o19_2562]))
 (.split [o19_2627,o19_4260,o19_3098,o19_2640,o19_4261] (.leaf [o19_2621,o19_4259])
 (.leaf [o19_2621,o19_4259])
 (.leaf [o19_4259,o19_4262])
 (.leaf [o19_2621,o19_2713]))
 (.split [o19_4259,o19_4263,o19_4262,o19_2625] (.leaf [o19_2624])
 (.leaf [o19_4232])
 (.leaf [o19_4232])
 (.leaf [o19_2621]))
 (.split [o19_2621,o19_2627,o19_2713,o19_4264] (.leaf [o19_2624])
 (.leaf [o19_2562])
 (.leaf [o19_4259])
 (.leaf [o19_2562])))
 (.split [o19_2660, o19_4265, o19_2740, o19_4266, o19_4267, o19_4268, o19_4269, o19_4270,
   o19_3331, o19_2663, o19_2664, o19_4271, o19_4272, o19_2699, o19_4273, o19_2666, o19_2667,
   o19_4274, o19_4275, o19_2671, o19_4258, o19_2619, o19_4276, o19_2677, o19_4277] (.split
   [o19_4253, o19_2601, o19_2627, o19_2646, o19_4278, o19_4279] (.leaf [])
 (.leaf [o19_4232])
 (.leaf [o19_4232])
 (.leaf [o19_2562]))
 (.leaf [o19_4232])
 (.leaf [o19_4232])
 (.leaf [o19_2562]))
 (.leaf [o19_4232])
 (.leaf [o19_2562]))
 (.split [o19_4259, o19_4233, o19_2697, o19_2623, o19_2662, o19_4262, o19_2649, o19_4280,
   o19_4281, o19_4282, o19_2607, o19_4283, o19_4284, o19_4243, o19_2583, o19_3091, o19_4285,
   o19_4286, o19_2625, o19_4247, o19_2702, o19_3039, o19_4258, o19_2620, o19_4287, o19_2708,
   o19_2709, o19_4288] (.leaf [o19_4232])
 (.leaf [o19_4232])
 (.leaf [o19_4232])
 (.leaf [o19_4232]))
 (.split [o19_2621, o19_2563, o19_4289, o19_4290, o19_4267, o19_4291, o19_2713, o19_2771,
   o19_2773, o19_2774, o19_4255, o19_2776, o19_2720, o19_4243, o19_4292, o19_2583, o19_3341,
   o19_4264, o19_4293, o19_2590, o19_4294, o19_4295, o19_2619, o19_4296, o19_2783, o19_4297,
   o19_4298, o19_2787] (.leaf [o19_2562])
 (.leaf [o19_2562])
 (.leaf [o19_2562])
 (.leaf [o19_2562])))
theorem okq19x5f0 : (covered 19 dirs19 (2, 5, 5) (1, 0, 0) (0, 1, 1) q19x5f0 |||
  (sunMask% [
      "4z699/8z1421/1z1467/"]))
  =
  (sunMask% [
      "g4275/"])
  := by decide +kernel

end Sun273568.Triples

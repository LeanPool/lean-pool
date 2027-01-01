/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x5f0` for the tripleq19x5face0 case. -/
noncomputable def q19x5f0_part_0000 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0001 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0002 : Tree := (.leaf [o19x2627])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0003 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0004 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0005 : Tree := (.split [o19x2621, o19x4259] q19x5f0_part_0001
    q19x5f0_part_0002 q19x5f0_part_0003 q19x5f0_part_0004)
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0006 : Tree := (.leaf [o19x2621,o19x4259])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0007 : Tree := (.leaf [o19x2621,o19x4259])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0008 : Tree := (.leaf [o19x4259,o19x4262])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0009 : Tree := (.leaf [o19x2621,o19x2713])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0010 : Tree := (.split
    [o19x2627,o19x4260,o19x3098,o19x2640,o19x4261] q19x5f0_part_0006 q19x5f0_part_0007
    q19x5f0_part_0008 q19x5f0_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0011 : Tree := (.leaf [o19x2624])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0012 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0013 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0014 : Tree := (.leaf [o19x2621])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0015 : Tree := (.split [o19x4259,o19x4263,o19x4262,o19x2625]
    q19x5f0_part_0011 q19x5f0_part_0012 q19x5f0_part_0013 q19x5f0_part_0014)
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0016 : Tree := (.leaf [o19x2624])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0017 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0018 : Tree := (.leaf [o19x4259])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0019 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0020 : Tree := (.split [o19x2621,o19x2627,o19x2713,o19x4264]
    q19x5f0_part_0016 q19x5f0_part_0017 q19x5f0_part_0018 q19x5f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0021 : Tree := (.split [o19x4253, o19x2601, o19x4254,
    o19x2604, o19x2607, o19x4255, o19x4256, o19x3214,
   o19x2614, o19x2615, o19x4257, o19x4258, o19x2619] q19x5f0_part_0005 q19x5f0_part_0010
    q19x5f0_part_0015 q19x5f0_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0023 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0024 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0025 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0026 : Tree := (.split [o19x4253, o19x2601, o19x2627,
    o19x2646, o19x4278, o19x4279] q19x5f0_part_0022 q19x5f0_part_0023 q19x5f0_part_0024
    q19x5f0_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0027 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0028 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0029 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0030 : Tree := (.split [o19x2660, o19x4265, o19x2740,
    o19x4266, o19x4267, o19x4268, o19x4269, o19x4270,
   o19x3331, o19x2663, o19x2664, o19x4271, o19x4272, o19x2699, o19x4273, o19x2666, o19x2667,
   o19x4274, o19x4275, o19x2671, o19x4258, o19x2619, o19x4276, o19x2677, o19x4277] q19x5f0_part_0026
    q19x5f0_part_0027 q19x5f0_part_0028 q19x5f0_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0031 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0032 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0033 : Tree := (.split [o19x4233, o19x2563, o19x2564,
    o19x4234, o19x2566, o19x4235, o19x4236, o19x2571,
   o19x4237, o19x4238, o19x4239, o19x4240, o19x2573, o19x4241, o19x4242, o19x2575, o19x2578,
   o19x2580, o19x4243, o19x4244, o19x2583, o19x2584, o19x4245, o19x4246, o19x2585, o19x4247,
   o19x4248, o19x2590, o19x4249, o19x2594, o19x2781, o19x4250, o19x4251, o19x4252, o19x2600]
    q19x5f0_part_0021 q19x5f0_part_0030 q19x5f0_part_0031 q19x5f0_part_0032)
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0034 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0035 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0036 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0037 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0038 : Tree := (.split [o19x4259, o19x4233, o19x2697,
    o19x2623, o19x2662, o19x4262, o19x2649, o19x4280,
   o19x4281, o19x4282, o19x2607, o19x4283, o19x4284, o19x4243, o19x2583, o19x3091, o19x4285,
   o19x4286, o19x2625, o19x4247, o19x2702, o19x3039, o19x4258, o19x2620, o19x4287, o19x2708,
   o19x2709, o19x4288] q19x5f0_part_0034 q19x5f0_part_0035 q19x5f0_part_0036 q19x5f0_part_0037)
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0039 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0040 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0041 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0042 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0043 : Tree := (.split [o19x2621, o19x2563, o19x4289,
    o19x4290, o19x4267, o19x4291, o19x2713, o19x2771,
   o19x2773, o19x2774, o19x4255, o19x2776, o19x2720, o19x4243, o19x4292, o19x2583, o19x3341,
   o19x4264, o19x4293, o19x2590, o19x4294, o19x4295, o19x2619, o19x4296, o19x2783, o19x4297,
   o19x4298, o19x2787] q19x5f0_part_0039 q19x5f0_part_0040 q19x5f0_part_0041 q19x5f0_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x5f0_part_0044 : Tree := (.split [] q19x5f0_part_0000 q19x5f0_part_0033
    q19x5f0_part_0038 q19x5f0_part_0043)

/-- Generated certificate tree. -/
noncomputable def q19x5f0 : Tree := q19x5f0_part_0044
theorem okq19x5f0 : (covered 19 dirs19 (2, 5, 5) (1, 0, 0) (0, 1, 1) q19x5f0 |||
  (sunMask% [
      "4z699/8z1421/1z1467/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples

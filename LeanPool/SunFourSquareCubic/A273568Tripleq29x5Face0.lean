/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x5f0` for the tripleq29x5face0 case. -/
noncomputable def q29x5f0_part_0000 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0001 : Tree := (.leaf [o29x3811, o29x6243, o29x6244,
    o29x3816, o29x3969])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0002 : Tree := (.leaf [o29x3811,o29x6243])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0003 : Tree := (.leaf [o29x3811,o29x6243])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0004 : Tree := (.leaf [o29x6243,o29x3918])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0005 : Tree := (.leaf [o29x3811,o29x6248])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0006 : Tree := (.split
    [o29x3828,o29x3813,o29x6245,o29x6246,o29x6247,o29x3921] q29x5f0_part_0002 q29x5f0_part_0003
    q29x5f0_part_0004 q29x5f0_part_0005)
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0007 : Tree := (.leaf [o29x3921])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0008 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0009 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0010 : Tree := (.leaf [o29x3811])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0011 : Tree := (.split
    [o29x6243,o29x6249,o29x6245,o29x3918,o29x6250] q29x5f0_part_0007 q29x5f0_part_0008
    q29x5f0_part_0009 q29x5f0_part_0010)
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0012 : Tree := (.leaf [o29x6247])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0013 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0014 : Tree := (.leaf [o29x6243])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0015 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0016 : Tree := (.split
    [o29x3811,o29x3828,o29x3813,o29x6248,o29x3881] q29x5f0_part_0012 q29x5f0_part_0013
    q29x5f0_part_0014 q29x5f0_part_0015)
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0017 : Tree := (.split [o29x6231, o29x3760, o29x3761,
    o29x6232, o29x6233, o29x3766, o29x3767,
   o29x6234, o29x6235, o29x6236, o29x3769, o29x3770, o29x6237, o29x3773, o29x3784, o29x6238,
   o29x3785, o29x3920, o29x3786, o29x3787, o29x6239, o29x6240, o29x3800, o29x6241, o29x6242,
   o29x3808] q29x5f0_part_0001 q29x5f0_part_0006 q29x5f0_part_0011 q29x5f0_part_0016)
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0018 : Tree := (.leaf [o29x6231, o29x3760, o29x3846])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0019 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0020 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0021 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0022 : Tree := (.split [o29x3887, o29x6251, o29x3829,
    o29x6252, o29x6253, o29x3830, o29x6254, o29x3853,
   o29x6235, o29x3889, o29x6255, o29x6236, o29x3769, o29x6256, o29x3844, o29x3770, o29x6257,
   o29x3836, o29x3771, o29x6258, o29x6259, o29x4547, o29x3893, o29x6260, o29x6261, o29x3939,
   o29x6262, o29x4732, o29x3895, o29x6263, o29x6264, o29x3847, o29x6265, o29x3902, o29x3903,
   o29x6266, o29x3906, o29x6267, o29x6268, o29x6269, o29x6270, o29x4557, o29x3810, o29x3908]
    q29x5f0_part_0018 q29x5f0_part_0019 q29x5f0_part_0020 q29x5f0_part_0021)
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0023 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0024 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0025 : Tree := (.split [o29x6201, o29x3709, o29x3710,
    o29x6202, o29x3712, o29x6203, o29x6204, o29x3713,
   o29x6205, o29x6206, o29x6207, o29x6208, o29x4639, o29x3717, o29x3718, o29x6209, o29x6210,
   o29x3719, o29x6211, o29x6212, o29x3726, o29x3729, o29x3730, o29x6213, o29x6214, o29x6215,
   o29x3732, o29x3734, o29x3738, o29x6216, o29x6217, o29x6218, o29x6219, o29x3973, o29x3742,
   o29x6220, o29x4072, o29x3747, o29x3748, o29x6221, o29x6222, o29x6223, o29x3751, o29x3752,
   o29x3753, o29x6224, o29x6225, o29x6226, o29x6227, o29x6228, o29x6229, o29x3756, o29x6230,
   o29x3759] q29x5f0_part_0017 q29x5f0_part_0022 q29x5f0_part_0023 q29x5f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0026 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0027 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0028 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0029 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0030 : Tree := (.split [o29x6243, o29x6201, o29x3950,
    o29x3829, o29x6232, o29x4435, o29x3766, o29x6203,
   o29x3815, o29x6258, o29x3818, o29x3943, o29x6237, o29x6271, o29x6272, o29x6273, o29x6247,
   o29x6274, o29x6240, o29x3729, o29x3958, o29x3960, o29x3962, o29x3963, o29x3896, o29x3734,
   o29x6275, o29x3969, o29x6276, o29x6277, o29x6278, o29x6216, o29x6279, o29x6217, o29x6218,
   o29x6280, o29x6281, o29x3973, o29x3742, o29x6282, o29x4485, o29x3751, o29x3929, o29x6242]
    q29x5f0_part_0026 q29x5f0_part_0027 q29x5f0_part_0028 q29x5f0_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0031 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0032 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0033 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0034 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0035 : Tree := (.split [o29x3811, o29x3709, o29x6283,
    o29x6252, o29x3761, o29x6233, o29x3712, o29x6284,
   o29x6285, o29x3771, o29x6286, o29x6287, o29x3773, o29x3723, o29x3783, o29x3886, o29x3920,
   o29x6212, o29x3787, o29x3921, o29x6288, o29x6289, o29x6290, o29x6291, o29x6214, o29x6292,
   o29x6293, o29x4439, o29x6294, o29x4069, o29x4071, o29x4072, o29x3747, o29x3748, o29x4638,
   o29x4073, o29x4076, o29x6295, o29x4077, o29x6222, o29x6223, o29x6224, o29x6296, o29x3808]
    q29x5f0_part_0031 q29x5f0_part_0032 q29x5f0_part_0033 q29x5f0_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x5f0_part_0036 : Tree := (.split [] q29x5f0_part_0000 q29x5f0_part_0025
    q29x5f0_part_0030 q29x5f0_part_0035)

/-- Generated certificate tree. -/
noncomputable def q29x5f0 : Tree := q29x5f0_part_0036
theorem okq29x5f0 : (covered 29 dirs29 (2, 5, 5) (1, 0, 0) (0, 1, 1) q29x5f0 ||| 0x0) =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples

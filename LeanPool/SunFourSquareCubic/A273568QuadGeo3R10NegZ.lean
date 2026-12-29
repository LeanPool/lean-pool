/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R10Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R10.NegZ
/-- Packed bitset 0 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask0 : Nat := sunMask% [
  "beeeaf1607a4f4f68cffffff5f57ddff26a21c06809df7f1ffffff1517f3f486a0ffffff140680g12/7f46",
  "90b59f99f48f99g108/9d8aff11f3f1f192f4ffffff5fd7ffffa2f2518fff91d3ffffffff1f93f1ffa2f2f",
  "fffff37fff2fffffff3aaf231c2f49f83f8f182f198abcf1023a0g20/2290103290b333bbffffff1133f3f",
  "0b380ffffff143280ffffffff2b80306291f02fc8f1b391baffaf98ffa8f03facffffff5f7ff5ff3fa0503",
  "fa09f3fb1ffffff99bff9f2bfa0g19/8bfa8337fb3ff3fa9f0bff1d88aaf5003f2f02fe4ffffff5fd7f5ff",
  "0fa05002a0d99bb9ffffff5113f1f2a2a0ffffff7622a2ffffffff0aa07153b1f3f3a8ff86b1f88a8f3043",
  "a2ff8a8cffffff7f57dfff2aa2ffffffb733b3ffffffb99bf9f08294ffffff342280fffffff00a80305e90",
  "f003cffff3b3ffafaf3337b7f266a6ffffff7f77ffff26a67226a7g12/3337f7f2a6a6g20/2eafffffffbf",
  "37bfffa6bfffffff1023a4f02a94ffffff5f77f5ff6ee511228f99bbb9g13/6e7c4ffffffbeafaefffffff",
  "13b9130f290913399f2a3b3fcca9f1503bff4039fffffffdf57dfff9b9f55c6df9f1fffffffff9d9bfff4d",
  "fdffffffffc8a9g13/3662bfd41f9ffc8a9f9f8a9f1c07a0fc038fffffff5f5fd5ff828214f281g12/3ff3",
  "f3f48280ffffff5647c5fffffff50a803f42f09f8f88f68299ffffff1f03f8f002f4g14/0af21202f0g12/",
  "1113f1f4c6fcffffff7c46fffffffff40bf07042f0b222faff82f199fb9f10f3a0fff395ffffff5ff7f5ff",
  "f280f0ff80b3f3b3ffffff11fbf1f0f2a2ffffff36f2f2fffffffffa88ffffff92ff88f0f2b1b88a8f9203",
  "b4f00284g14/0280920688999bbg14/282a0ffffff9402f0fffffff00a80b04ffff466fcf0a2919a9a8g27",
  "/029f9e8f8f9313ffffffff1313fff2c28fffffff56028ffffffff21b8f32429ffffffff282bfb8aafffff",
  "ffff02f84ffffffff77d5ff2290b33391b9fbb9ffffffb173f1f0a3a0ffffff342281fffffff02a80fffff",
  "ff0228ff1bb9198aabf3013f0f00fbfffffff5f5ff5ff02b05022f09113b1ffffff1153fff2a6f2g24/317",
  "3b1930fbaf4c6f598ceff9f57f1f666bg15/4690915ff1bb77f3ffffff9357f1f8c6d8fffffff6f690ffff",
  "fff8ce98f046909f4698f0c6919faa8f1f33f1fff285ffffffdfffdfff228f1f22809ff3f1ffffff1f33f1",
  "ffa280ffffff3f22afffffffff2e903f7391ffffffffa291dccecf5ffff5f557d5g15/6c65456e4d5d7f5f",
  "fffffddfffdf4c6c4ffffff5656c4fffffff44fc4744fd4f446ccf4cef5fdceef5547e4f54fe4ffffff5f5",
  "7f5ff46e4fffffffddffdffffff5f57fdf5c6ecffffff7766f6fffffff54ee47766f7f546eff5c6f5dfcfc",
  "f5f4fefffcfc4g14/4fc4ffcfcffffff5ffffff5f5ff5ffcfc4ffffffdfcfccffffffff4fc47f6ff6df4fc",
  "cffcfd5b89a8f988ba8f00284ffffff7f57ddfff280f00280f1f3bfffffff1f13f1f0828fffffff9c8afcf",
  "ffffff80a8ff373b3900289f082f19f8a8f1113a0f98a8cffffff5f57d5ff22a29102809113f9g13/3a2a2",
  "ffffff3722a2fffffff11a80fff29095028affc291fafaff54c7f4f4f2f4g15/2f41082f49193f7ffffff9",
  "193f5f0e2f4ffffff5482f4fffffff0faf438c2f4d2a2fcf082f5ffca9fff43f0fff294ffffffffdfddfff",
  "290ff42b0ff53b3ffffffff53f1ffc290ffffffff4290ffffffff4a90ffe2b2ffca99fff2b3bf8fff100fa",
  "0f11f95ffffff5f7ff5ff0f80100f80991fbfffffff111ff1f0af80ffffff9cff88fffffff11f91304f9f9",
  "01faff08f9f998a8f1003a2f00284ffffff5f7fd5ff57d51102809113f1ffffff1f13f1ff8280ffffff141",
  "282fffffff00a8f7f62f2901288f5d7d5g108/baaeaffffffff02f8dffffffdfdfddff1791ffffff9117b1",
  "ffffff911ff1f4c6c4ffffff940680fffffff11f91314690f446ccf4c6d5"]

/-- Packed bitset 1 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask1 : Nat := sunMask% [
  "beaeaf1407a0f4f684ffffff5f57d5ff26a214068095f7f1ffffff1517f1f48680ffffff140680g12/3f46",
  "90951799f48f91g108/998aff11f3f1f192f4ffffff5fd7ffffa2f2118fff9193ffffffff1f93f1ffa2f2f",
  "fffff37fff2fffffff3aaf231c2f09f83f8f182f198ab8f1023a0g20/2290103290b333b3ffffff1133f1f",
  "0b380ffffff143280ffffffff2b80306291f02f88f1b391baffaf98ffa8f03fa4ffffff5f7ff5ff3fa0103",
  "fa09f3fb1ffffff99bff9f0bfa0g19/8bfa8337fb3ff3fa9f0bfb1d88aaf5003f0f00fa4ffffff5f57f5ff",
  "0fa05002a0d99bb9ffffff5113f1f082a0ffffff7622a2ffffffff0aa07153b1d0f3a8ff82b1b88a8f3003",
  "a0ff8a8cffffff7f57dfff22a2ffffffb333b3ffffffb99bf9f08290ffffff340280fffffff00a80305290",
  "b0038ffff3b3bfafaf3337b7f226a6ffffff7f77f7ff26a63226a7g12/3337f7f2a6a6g20/2eafffffffbf",
  "37bfffa6b7ffffff1023a0f02294ffffff5f77d5ff66c510228f99bbb9g13/4e7c4ffffffbeafaafffffff",
  "13b9130f290913399f2a3b3fc8a9f1403bff4039fffffff5f57dfff9b9f5446df9f1fffffffff9d9bfff4d",
  "fdffffffffc8a9g13/3662bf941f9ffc8a9f9f8a9f1403a0f4038fffffff5f57d5ff028014f281g12/3ff3",
  "f3f48280ffffff5447c5fffffff40a803f42f09f8f88f48291ffffff1f03f0f002f4g14/02f01002f0g12/",
  "1113f1f4c6f4ffffff5446fffffffff00bf03042f0b222faff82f199fb9f10f3a0fff395ffffff5ff7d5ff",
  "f280f0ff80b3f3b3ffffff11f3f1f0f280ffffff36f2f2fffffffffa88ffffff90ff88f0f291988a8f9003",
  "b0f00284g14/0280900280999bbg14/08280ffffff9402f0fffffff00a80b04ffff446fcf082919a9a8g27",
  "/029f9a8f8f9313bfffffff1313fff2828fffffff16028ffffffff21b8f32429ffffffff2829fb8aafffff",
  "ffff02f84ffffffff77d5ff2290313391b9fbb9ffffff3133f1f0a380ffffff342281fffffff02a80fffff",
  "ff0228ff1b391988abf1013f0f00fbfffffff5f5ff5ff02b01002f09113b1ffffff1113fff2a2b2g24/315",
  "3b1900fb8f4c6f598ceff9f57f1f266bg15/46909157f1b377b3ffffff9157f1f0c690fffffff4f690ffff",
  "fff8ce98b046909f4698f0c6919faa8f1f33f1fff285ffffffdfffddff228f1f22809ff3f1ffffff1f33f1",
  "ffa280ffffff3f22afffffffff2a903f7391ffffffffa291dccecf5ffff5f557d5g15/6c45456c4d557f5f",
  "fffffddfffdf4c6c4ffffff5456c4fffffff44fc4744fd4f446ccf4c6d5ddceef5547e4f54fe4ffffff5f5",
  "7f5ff46e4ffffffdddffdffffff5f57f5f5c6e4ffffff7766f6fffffff54ee47766f7f546eff5c6f5dfcfc",
  "f5f4fefff4fc4g14/4fc4ffcfcfdffff5ffffff5f5ff5ffcfc4ffffffdfcfccffffffff4fc47f6ff6df4fc",
  "cffcfd5989a8f988ba8f00284ffffff5f57d5fff280f00280f1f3bfffffff1f13f1f0828fffffff9c8af8f",
  "ffffff00a8ff373b3900289f082f19f8a8f1113a0f98a8cffffff5f57d5ff22a21102809113b1g13/3a2a2",
  "ffffff3722a2fffffff11a80fff290910288ff8291fafaff54c7f4f0f2f4g15/2f41082f49193f5ffffff1",
  "193f5f082f4ffffff1482f4fffffff0faf430c2f49082fcf082f5ffca9fff43f0fff294ffffffffdfddfff",
  "290ff4290ff53b1ffffffff53f1ffc290ffffffff4290ffffffff4a90ff62b2ffca99fff2b39f8fff100fa",
  "0f11f95ffffff5f5fd5ff0f80100f80911fbfffffff111ff1f08f80ffffff9cff88fffffff11f91304f9f9",
  "01f8ff08f9f988a8f1003a0f00284ffffff5f5fd5ff57d51002809113f1ffffff1f13f1ff8280ffffff141",
  "280fffffff00a8f3f62f2901288f5d7d5g108/baaeaffffffff00f85ffffffdfdfddff1791ffffff9117b1",
  "ffffff1117f1f4c6c4ffffff140680fffffff11f91304690d446ccf4c6d5"]

/-- Packed bitset 2 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask2 : Nat := sunMask% [
  "ffffefffeg17/7g11/6g22/7eg29/eg10/7g329/bffbfffffffff7g11/7g11/3fffff7g16/7g36/bfffffb",
  "ffffbffffff6ffeff7ffeg20/3ffbg19/bfffag23/efffffffbfffbffbg335/7fffff6g23/efffff7g29/a",
  "fbg27/bfbg15/6g11/7g35/effeffffff7f6feg26/7g12/efffffeg21/7feffeg19/7effeffffff7feg10/",
  "7effeffeg11/bfffbbffbg56/bffbbg22/bfffffffbfffbbfbffffffffefffffffff7g70/3bfag19/bbbfa",
  "g31/bfag35/bfbffffffff3bfbfffeg11/bfffbfbg11/6ffeg20/7g26/affffffff2fag11/aeffffffffbf",
  "bfffbfbg12/eg29/ag19/bfffag35/bf7g112/bfbfeg33/3ffeg20/bffaffffff7f3fag12/eg22/effffff",
  "fff7g28/7g17/7eg13/efffffffffefeeg13/7g15/efffffeg47/effffff7g144/bffffffffeeg49/3g26/",
  "bffffffffbfffbf3ffffbfbfefffffeefffffeg18/bf3ffbff7g16/3bffeffffffffbfeffffffff3bfffff",
  "ffffbfbffbg67/3g10/7fbg28/3g15/eg29/bg23/ag23/eg11/bg14/7fffff7g21/7fefffff7g16/7eg22/",
  "7ffffffeg10/7g220/bfbg11/7g50/effffffffbg11/bg21/"]

/-- Packed bitset 3 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask3 : Nat := sunMask% [
  "ffffeg56/7g41/7g329/bg614/bg107/eg26/7g76/7g12/7fffeg18/bg63/bg23/bfffffffbfffbbg10/eg",
  "80/7ffeg19/bfffeg31/bg71/bg64/ag23/eg59/bg19/bfffag35/bg114/bfffeg67/7fffag35/eg38/7g1",
  "7/7g14/eg11/eeg13/7g69/effffff7g144/bffffffffeg50/3g35/bfffbfbg14/eg30/bg23/eg35/bg67/",
  "3g10/7g30/3g148/7g24/7g327/eg42/"]

/-- Packed bitset 4 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask4 : Nat := sunMask% [
  "ffffefffeg29/6g53/eg10/7g354/7g551/eg35/eg59/7g76/7g89/7g22/bfffbg59/bbg22/bg23/eg80/7",
  "ffeg19/bfffeg31/bg48/7g22/bg37/7g26/ag22/bg17/bg42/ag174/bg37/7g112/7g42/effeg13/7g69/",
  "eg151/bffffffffeg92/3ffffbg35/bffffbg23/eg114/7g30/3g45/bg23/ag23/eg407/eg42/"]

/-- Packed bitset 5 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask5 : Nat := sunMask% [
  "ffffeg98/7g329/bg749/7g45/eg43/7fffeg18/bbg63/bg30/bg15/eg80/7ffeg23/eg31/bg71/bg64/ag",
  "53/eg29/bg23/ag37/7g116/eg36/eg23/ag161/eg53/eg151/bg117/eg29/bg23/eg145/7g15/eg29/bg2",
  "3/eg78/7g352/eg42/"]

/-- Packed bitset 6 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask6 : Nat := sunMask% [
  "ffffefffeg53/eg40/7g329/bg12/7g29/7g53/bfffffbffffbffffff7ffffffffeg47/ag23/efffffffbf",
  "ffbffbg341/6g29/7g29/ag29/bg17/7g11/7g47/6g28/7g89/7g18/bfffbg64/bg30/bffffbfbffffffff",
  "eg83/eg19/bbffeg80/bg22/bfbg11/6ffeg47/affffffff2feg11/eeffffffffbfffffbg68/ag35/bf7g1",
  "14/bg59/bg11/3feg35/efffffffff7g47/eg13/efffffffffefeeg13/7g221/bffffffffeg90/bf3ffffb",
  "g64/eg19/3g10/bg85/bg28/3g69/ag23/eg11/bg14/7fffff7g70/7ffffffeg296/effffffffbg11/bg21",
  "/"]

/-- Packed bitset 7 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask7 : Nat := sunMask% [
  "ffffafffeffff5fffdffffffff5g11/0ff3g50/cf9bffdfddf5ff99g108/bfbfffdfffffffdfffffffffdg",
  "11/df8fffdfdg27/bg13/bfffbfdg19/cf576fe7g24/1f3fd3g44/afafbfffffffefccfbff99ffffbfffff",
  "ffff7ffdffffffff7g13/a3fffff7g43/bffbbfffffdfffffbfbffff555ff7ff7ff5ffffff5fdfffffffff",
  "df1ff3fddffdg38/bffff9fff9fffffdfffffffb9ffff77ff7ffdffdffffff7f5g16/77g27/373fb7g20/d",
  "fffffffbg218/dff9ff55ffff54g21/5fcfdg33/8f9g13/bfeg10/dff9fffffff7ddff5fd4fffffffff5f5",
  "ff7g10/c7g30/574fd5ffffffffefeeffdffdffcfcdf7g10/7fdffffddg23/9ff3g31/ddg16/ddff9g11/1",
  "9bff9fddffedfffff5ffffff5ffff7g17/7g29/eg10/ag11/ccf1fff1fdffcfdffffdfffff4g18/dfffcfd",
  "dg41/bffaefffffffdfffcfdffd5bbffeg31/bfffaff77g27/777fbffffffffbffbffbffbffffffff3ffbf",
  "b9bg10/56ff4ffffffff7ff7ffffffbf3fb3g43/bffbffffffffdfffff9ffbddbffff77fff7f7g10/7ffff",
  "7ffffffdfffffdffffdg53/efffff59dg34/9f5ff3ff7ff7g38/efbeffefbbg10/9bbfffbg33/2fag45/af",
  "bfffffbg13/dddfdffffffff77ff7g23/eg44/effefdffdffdeffcf7fffffddfefd5fff5ffeff4g11/7g13",
  "/ddg28/7eff6ffffffffefefffefffffefeg116/b9fffffdfedf57ff5ffffffff7g16/5g29/dfffcg13/bf",
  "fbbfddffdf1fff1bfffdffffffffdfffcffffffdg11/9fffd2d5g41/bffffffffddg11/3ffffff55fffff5",
  "g22/9fdfffdfdg27/5f9g10/bffffb9g11/1ffffffffdfff4ff5fffff5ffffffffdg13/b3ff7ff7g44/efb",
  "affcffdffffb3ffdfff777ffff55fffffffffdg11/7feffffdg28/ddg18/effffddg272/7g37/bg12/efff",
  "f7fff7"]

/-- Packed bitset 8 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask8 : Nat := sunMask% [
  "ffffefffeg29/6g53/eg235/efff7feg27/3g47/bfag45/7g89/7g29/7g431/eg53/eg41/7g47/6g39/7g3",
  "1/bffbg66/bfffbfffffeg77/ag23/eg103/bfffeg31/bfffefff7g63/bfbg103/bfffffff7g139/7fffff",
  "7g212/eg44/effeg22/eg83/eg137/eg138/eg72/7g65/7fbg41/6g31/bbff7g495/"]

/-- Packed bitset 9 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask9 : Nat := sunMask% [
  "ffffefffeg29/2g53/eg13/d9g146/ag73/cfff6feg27/bg47/afafffffffffefcg33/7g89/7g29/7fffff",
  "fffdg53/dg14/7g17/7g17/7g27/3f3fbg29/bg253/7feg51/bfeg26/dg28/cg33/6ffdg20/efcdg12/7g1",
  "00/9ffffffdffffdg88/ddfffff9ffffefdffffdg24/dfffdg60/dg42/bfffffff7g89/7g80/dffffff7g2",
  "9/dfffffdffffdg60/dg35/9f7fffff7g43/bfffffbg11/dbg108/dg85/eg25/efdffffdg74/efefffeg13",
  "3/edg14/7g50/dg29/dg36/dg77/5g29/bg35/5g43/6g35/7g485/efffffffff"]

/-- Packed bitset 10 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask10 : Nat := sunMask% [
  "ffffefffeffff7g78/eg10/7g114/bg83/bg238/bffffff7g436/76g77/eg21/7fffffff6g11/7g47/6g28",
  "/7g10/7g101/bg102/bffffffffeg12/eg70/eeg18/bbffeg39/7g40/bg22/bfbg10/76ffeffffffff7g82",
  "/bffff7ffffff7g138/7g41/eg142/77g71/effeg13/7g21/eg208/eg92/7ffffbg84/bg28/7ffffff7g60",
  "/bg28/3g12/6g35/7g69/7f7ffff77g77/eg339/"]

/-- Packed bitset 11 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask11 : Nat := sunMask% [
  "ffffefffeg29/ag53/eg13/bg147/ag33/bg39/ef7f6feg25/bfbg49/afffffffffefeeg46/bbg74/7g77/",
  "bg359/eg23/eg53/eg21/7fffffff6fffffffff7g47/7f6g11/efeeffffffffefeg13/7g100/bg101/efff",
  "ffbffffeg12/eg70/aeg11/eg10/eg31/bfffbg47/bg17/bg15/6ffeg96/7g17/7g313/7g26/eg44/effeg",
  "32/effeg56/effeffffffffefffffeg133/eg66/eg47/eg18/bffffag65/bffffff7g65/7g43/6g35/7g47",
  "/efffffeg431/efffffffff"]

/-- Packed bitset 12 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask12 : Nat := sunMask% [
  "ffffefffffeg13/7g72/7fffff7g112/bg41/bg65/bfffeg60/eg10/eg12/eg13/7ffffbbg11/bg71/bg17",
  "/7fffffbffeffffffefbffeeg47/ag10/eg12/afffffffbg122/effffffffbffeg38/bg40/bg251/7g60/7",
  "g17/7g69/eg19/7fffefffffff3g10/bbg22/7g30/bfffbfffffbg23/bffffffb3fffff7ffffffffefffff",
  "fffbffeg68/7g11/7g11/bffeg37/bg33/effffffffbg22/bg41/bffffbg41/bg13/7g28/7g71/b3fffff7",
  "g116/eg54/bfffffag10/eg12/eg142/eg86/7g112/bbffffffffeefbg94/bfffefffffeefbffeg25/bfff",
  "fbg17/ag10/effffffff3fffaffffffb7g27/eg37/bfffffffffeg31/7fffff7g15/efffffeg29/bg11/bf",
  "ffffag23/ag29/eg43/bfffbfffffag31/bfffff7g220/bg41/bg16/bfffffeg42/"]

/-- Packed bitset 13 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask13 : Nat := sunMask% [
  "ffffeg98/7g329/bg326/eg422/7g89/7g22/bbg22/7g40/bg58/eg68/7g11/7g11/bffeg103/bg131/7g7",
  "1/bg123/eg227/eg200/bg117/eg193/7fffff7g15/efffffeg187/bfffff7g328/"]

/-- Packed bitset 14 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask14 : Nat := sunMask% [
  "ffffeg98/7g112/bg216/bg117/efffffeg47/ag23/efffffffbg214/bg330/7g89/7g22/bg64/bg30/bg1",
  "5/eg11/eg80/7g11/bffeg71/effffffffbg22/bg203/bffffff7g116/eg60/ag10/eg12/eg343/bffffff",
  "ffeeg96/bg64/eg19/bg10/bg108/7fffff7g15/eg485/eg42/"]

/-- Packed bitset 15 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask15 : Nat := sunMask% [
  "g10/eg86/7fffff7g328/bbg101/7g15/efbffeeg71/bfffffffbg122/eg422/7g101/3g10/bg23/7g30/b",
  "g41/3fffff7g17/bffeg80/7g11/bffeg37/bg154/bg42/7g71/bbg122/eg227/eg199/bbg11/bg98/efff",
  "ffeeffffeg188/7g21/efffffeg71/bg29/eg354/bg65/"]

/-- Packed bitset 16 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask16 : Nat := sunMask% [
  "g103/7g224/eg71/eg32/bg83/bg17/7g15/effffeeg47/bg10/eg20/bg122/eg512/7g46/7g71/b3fffff",
  "7g20/eg80/7g11/bffeg71/effffffffbg154/7g71/bbg122/eg71/eg365/eeg181/bg119/7fffff7g15/e",
  "fffffeg101/eg91/7g328/"]

/-- Packed bitset 17 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask17 : Nat := sunMask% [
  "ffeeeff6effff6g18/bg29/aeg10/afeg15/e6ffffbffff7bg111/bfaafff7fffff7f6fefffffffff7ffff",
  "b3fffffffff3f3g16/aafag11/afffffffbaafefff7ffffaffaf3b3fbbeabeg38/373g16/bg11/3aeeffff",
  "ffffabeeff66ffff2feefbfbfffaffefffffffff7g17/bg11/7g17/bffag19/abfeeff7fffffffebf3bffb",
  "fbbffff77g18/7ffffbg10/bfbfbg15/bfbg11/bffffffffbbfffffffffbf3fbffb7g116/777ffff666eg1",
  "5/bg29/aeg22/aeefffffffbf37ffffb7g113/eff77fffff6g61/eg17/6fffeg12/eeff7e6fefff7ffffff",
  "fff7f7g35/eefeffffffff6fefffffffffeeeeff66feffefeff7f7ffffffff7g25/bg71/bbfbbfffff77ff",
  "fffff7ffffffff7ff7g15/3f7fbg17/afffffffffefafffffffffefeffffffbafffaf3fffbfefeeff6ffff",
  "fff6eeg15/bfffffffffbfbg17/afeg21/aeefefffffef6fef3f3fbfbbeeg28/7fffffffff77g29/beefff",
  "fffffbfffffe7efffffffff7bfffbaaefffffffff66ffeffffffff7fffffb7fffffffffbfffbg14/affeff",
  "ffffff6eebfffffffaaeeefffffffeaeeffbffffbaffff76g16/7g38/efbg27/7ffbffffbf7f7fffffeg29",
  "/7g29/eg23/efffff7fffffefeffffffffaaff7f7g23/b3g11/3fbg15/afaffffffff2aefffffffffeefef",
  "f77g11/7ffffffeffffffff77g47/eg13/eefffffffeefeefefffefe6feef7g11/77ffff77g11/77g46/7g",
  "18/7g20/7f7fffffeffeg44/effeffffffffefeeg31/efeefffefefff66efffffff7f77g15/7f7g16/eg11",
  "/eefeffffffffeeg10/66effff7ffbffaff77fffffffeffffffff7ffffffff3fffffffff3fffbg15/afeff",
  "fffffffbfbfffffffbfffefff7ffbff2fafff3fbfafag29/3g29/bg10/aafffffffffafafffee6fffaa2ff",
  "f3b3ffffeaffff6ffffff6g28/73fbg14/eag22/eaffffe6feffeafbfffbfbffefff766ffff77g47/eg28/",
  "e6ffffe7g268/b77fbg14/eefeffffffff6eeafffffffbg17/7f7ff"]

/-- Packed bitset 18 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask18 : Nat := sunMask% [
  "ffffefffeffff7g48/eg40/7g112/bfbg29/bg29/ag23/ag17/bfffffffeg57/bg11/3fefffffffffbfeeg",
  "19/bg12/7g17/bg11/7g59/bffffbffffff7g23/bg32/bg38/bg119/7fffff6feg15/bg29/bg41/bg225/7",
  "f7fffff7g11/7g47/6g28/7g10/7g101/bfffff7g58/bg46/eg11/eeg47/eg22/eeg19/bffeg71/effffff",
  "ffbg22/bfbg10/76ffeffffffff7g35/affeffffffff6feg37/7g96/7g114/bg71/2fefffffffffeg25/ef",
  "fffffff77g47/eg13/efffffffffefeeg13/7g230/eg97/bg64/eg19/bg96/bg28/7g12/6g35/7g17/eg29",
  "/eg21/7f7ffff7g48/eg29/eg296/eg42/"]

/-- Packed bitset 19 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask19 : Nat := sunMask% [
  "ffefefffeffff7g60/eg17/eg10/7g114/eg109/eg69/7ffeg10/eeffefffffefeeg20/7g29/7g502/7fff",
  "ff7g100/7f6feg13/7g49/6fefffffffffefeeffffffffefeff7g10/7g125/7g52/eg11/eg11/ef3ffffff",
  "ffeg12/eg70/eeg11/eg10/eg38/7g41/bg17/7g118/77g16/7g78/7g224/effffffff77g61/efffffffff",
  "efeeg13/7g11/77fffff7g59/7g149/efefff7fffffffff7g18/7g54/eg52/7g41/bg107/bg17/3g114/ef",
  "ff777ffff7g354/7g40/bg17/7ffff"]

/-- Packed bitset 20 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask20 : Nat := sunMask% [
  "ffffffffeffff7g60/eg28/7g114/bg59/bg35/ag11/bfeg57/bg11/3feg12/eg19/bg12/7g17/bg11/7g5",
  "8/7g36/bg64/bffffffbg124/7g384/eg11/effeffeg147/7g71/bbfffff7g20/eeg85/7fffffbffeg71/e",
  "ffffffffbg24/bg10/77g11/7g71/bg33/7g71/bffffff7g114/ag29/bg32/bffffffffafefffffffffeff",
  "eg139/7g108/effeg56/efeg39/efefff7fefffffffff7g59/eg11/7g94/bfffeg92/bg23/affff7g204/e",
  "fffff7g269/7g31/ebg30/"]

/-- Packed bitset 21 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask21 : Nat := sunMask% [
  "fffffff6effff6g60/efeg15/eg125/eg14/eg59/ag20/affffbffffffffeg83/eeffefffffefeg21/7g29",
  "/7g160/bg124/777ffffeg208/77g107/eefeg63/efefffffffffefeeffeffeg18/7g125/7g18/7g33/eg1",
  "1/effffffbbg14/eff7ffffffffeeg85/bfffbg43/7g41/bg136/77g16/7g71/bg125/7f7g65/2feffffff",
  "fffeffeg22/effffffff77g61/effffffffeefeefefffeffefeg21/7g11/7g47/7g39/7f7fffffeg94/eff",
  "efffefefff6fefffffffff7g47/eg23/efeg92/bg21/bg74/ag10/affffffeffffbaffffbg118/767ffff7",
  "g77/eeg275/7g32/bfffffffbg22/"]

/-- Packed bitset 22 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask22 : Nat := sunMask% [
  "6664cc66222a02f004133111f3fff1ffffff022404ffffff23a800472f02ffffff93f11116a1005ffff59a",
  "a8fc222022ffffff02f010ceecff66e7ff6676ffdffdfffffdffffffff4e64ff46e4ff77f7ff4e6fffffff",
  "ffc664ff5664ff6f76ffdffdff6666ffceecff46f4ffcfecfccffcf88faafcdffdffbbf9f9ffffffcbacfd",
  "cfa8f88fa8f88fefffffffff8be9f8bfaafaeffdfdbbfaffabb8f9dbeffcabfafaf66d4c56286012280493",
  "3b1133f9f1ffffff13bf15562a20fff8009eaf98fffffff22a00362af2dffcf49aaf8cffffff9ae98cffff",
  "fff6766fffffffff755ff33f1ff3g11/2f40ff2303ffab08g14/bb91ff674ffff77fffab88ff3313ffafb9",
  "ff2f81ff7f77fff3fb9ff335df33319f3fbf9fffffff33f1ffbb339f3b319ffff19fffffff33319f73f19f",
  "f77fdfffb9df3331ffbffddf3fb994664dcf7313113311513b93133f9f1ffffff8aac8c42202016a0009ea",
  "f88ffffff9220013620804f74f4ffffffa22f008af98c02f110ffffff4774644e6446577575g12/466444f",
  "f646f46e46c476f64ffffffc66444ffffff4f76f4feeeee67644fcfeccc47f45446effec6fef646fcf65f7",
  "ff777fff7ffffff466cffceecfec6fcf6466ff6ffffffc67df676ecfecffefedeecfe6fecfefffdffc6fef",
  "646744c462220022006133119fbf9f9ffffff022f04ffffff02a020cfaf88ffffffa2222f1e20004f74f4f",
  "fffff2222f28ae88c02f01046644c46242002200413313133f9f1ffffff422f044f202842a00f066f10fff",
  "fff9331133e21004f74f6deeccc22204fceeccc22f2b2466c4c4668200f6845177f1137f9f1ffffff166c8",
  "44ee8a00fe8800f6f40ffffff876c0f1668084f7eff9ee88c266880ffffff4ff8d157f55dc6e4f402af141",
  "bb11133f9f5ffffff02aff4ffffff22a01006ef10g12/16a0124ff4f49fa8dcffffff8aea9c03f01047f46",
  "c47b824033004373733g12/5774444b3028ffffff073f00ffffff8bb888ffffff4f74f49bb88cffffff9bf",
  "88c47f454fffffff773333f733733733333fbfbffffffbfffbf77f33333f333377ff3ffffffb3f3b3fffff",
  "f7f77f7fbfbbf337f3fbbffbff3f3336676ffffffff0226f41335f133fdf1ffffff1335f54224f002e4f00",
  "6fff0ffffff82f4f01664f0fff4f59aaefc22f4f08aecfc9bfffd57f57d57f1f113f1b59ff9b933fbf3fff",
  "fff13f5ff53f13113f13b17ff79ffffff9bf9b9f7f1f17ff5f59bfbbd33f1359ff9fd33f13147f44cfffff",
  "f07f014f3f11133fbf3ffffff13f59543f0a00bf32007ff02ffffff8bf888g12/9bf88d23f2238bf8fc0ff",
  "010ceeede462062022206133113bbfffbffffff02240642212202f002062fc6ffffffca30021f2002ff74f",
  "69aa8ae222022fae8ff66f67fceecffffffff7666f6577df7fffdfdffffff4664f4ffffff46e4f4cfeffcf",
  "fffffcf75f57666f74f74f4deecfc66f4f4ffffff46f4f4c6645cc62f309a2014d73119b3f9f1ffffff822",
  "454caa030f2a01086af10ffffff9a3810962030df75f59aa89cb22010ffffffc6f454d7f55d46302f8aa98",
  "c33f11133fbf3ffffff02240442202022a20006af01ffffff82f00f162f00cffcfc9bb99d2220048ae88d0",
  "2f030c66f4fcfefec476f455f7f5577fff7ffffff466fff46ff6446ef44466f44fffffff66f44566f445ff",
  "ff5deffcc6f6f66feefcc46ff56e76cfcffffff83a0f49335f1b3f9f1ffffff83f4f4e320f08ba8f88faff",
  "8ffffff8720f8g12/9ba8fcffffffafeafe9bf4f0ffffff46f02893f335133991fffdf5fffffffbac8ccf2",
  "1300aa080466ff4ffffff8220041620004ff4f49aaf8c6220818ae88c82f010g109/664ceff6666f77557f",
  "77557fffdfffffffff6e66ef6f466feeccef66f46fffffff664f6f66c46ff74f6fffddff66c46feeccffff",
  "456g108/46654ecea9ac56e5c413391533fff5ffffff4e6544522124f2a1040e2f04ffffff8aa98cf63104",
  "4f7ff4baa98c322145ffffff22f11cffffff7666f33672f7f373f3f3fbf3ffffff726ff7ff62f276f2f2be",
  "effaffffffbeebfa7f73fbfffffffafbfeffffffbfebfe72f2f6"]

/-- Packed bitset 23 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask23 : Nat := sunMask% [
  "46644c66222202f004133111f3fff1ffffff022404ffffff02a000062f00ffffff93f1111621005ffff59a",
  "a8fc222000ffffff02f010ceecff6667ff6676ffdffdfffffdffffffff4664ff4664ff77f7ff466fffffff",
  "ffc664ff5664ff6f76ffdffdff6666ffceecff46f4ffcfecfccff8f88fa8fcdffdfdbbf9f9ffffff8bacfd",
  "cfa8f88fa8f88fafffffffff8ba9f8bfaafacffdfd9bf8ffabb8f98beffcabfafaf66d4c56282012280413",
  "391133f9f1ffffff133f15522820fff8009eaf98fffffff22800362af25f7cf49aaf8cffffff9ae98cffff",
  "fff6766fffffffff755ff33f1ff3g11/2f40ff2303ff2b00g14/3311ff674ffff77fffab88ff3311ffaf99",
  "ff2f01ff7f77ff73f39ff331df33319f3fbf9fffffff33f1df33339f3b319ffff19fffffff33319f73f19f",
  "f77fdffbb9df3331ffbfb9df3f31946645cf7313113311513311133f9f1ffffff8aac8c42202002a0008ea",
  "f88ffffff8220011620004f74f4ffffff222f008af98c02f110ffffff467464466444577555g12/466444f",
  "f646f46e444466f44ffffffc66444ffffff4f74f4feeeee66644fcfeccc46f454466ffe46fcf646fcf65f7",
  "ff777fff7ffffff466cffceecfe46fcf6466ff6ffffffc67df6566cf6cffcfedeecfe6f6cf6dffdff46fcf",
  "646644c462020022004133111fbf9f9ffffff022f04ffffff02a0008faf88ffffffa2222f1620004f74f4f",
  "fffff2222f28ae88c02f01046644c46202002200413311133f9f1ffffff022f044f202002a00f062f10fff",
  "fff9331111621004f74f4deeccc22200fceeccc22f232466c4c4668200f6805177f1137f9f1ffffff066c0",
  "44668200fe8000f6f00ffffff86680f1668004f7cff9ee88c266800ffffff0ff81157f55d46e47402af141",
  "3b11133f9f1ffffff02aff4ffffff02a01006af10g12/16a0104ff4f49fa89cffffff8ae89c02f01047744",
  "c473020033004333333g12/477444433020ffffff073f00ffffff8bb888ffffff4f74f49bb88cffffff8bf",
  "88c47f454fffffff773333f733733733333fbf3ffffffbbffbf73f33333f333377ff3ffffffb3f333fffff",
  "f7f77f7bbfbbf337f3fbbfbbff3f3336666ffffffff0224f41335f133fdf1ffffff1335f54224f002a4f00",
  "6fff0ffffff82f4f01624f0fff4f59aacfc22f4f08aecfc9bfdf957f57d57f1f113f1359ff9b933fbf3fff",
  "fff13f5ff53f13113f13117ff31ffffff9bf9b9f7f1f15ff5f59bf9bd33f1319ff9bd13f13147f44cfffff",
  "f03f014f3f11133fbf3ffffff13f51543f02003f10007ff00ffffff8bf888g12/9bf88d23f2238bf8fc0ff",
  "010ceecde462022022006133113bbfffbffffff02240642212202f002062f02ffffff8230021f2002ff74f",
  "69aa88e222002fae8ff66f67fceecffffffff6666f65775f5fffdfdffffff4664f4ffffff46e4f4cfeffcf",
  "fffffcf75f57666f74f74f4deecfc66f4f4ffffff46f4f4c6645cc62f30822014933111b3f9f1ffffff822",
  "414c22030f2a010862f10ffffff823010962010df75f59aa89ca22010ffffffc6f45457755d46302f8aa98",
  "c13f11133fbf3ffffff02240442202002a000062f01ffffff82f00f162f00cffcfc9bb99d2220008ae88d0",
  "2f010466f4fcfefec466f45577f5577fff7ffffff466fff46ff6446ef44466f44fffffff66f44566f445f7",
  "ff5deffcc6f6f66feefcc46ff54c764fcffffff8320f49331f1b3f9f1ffffff83f4f4c320f08ba8f88faff",
  "8ffffff8320f0g12/9ba8fcffffffabeafe83f0f0ffffff46f02013f115133111fffdf5fffffffaac8c4f2",
  "13002a000466ff4ffffff8220001620004ff4f49aaf8c2220018ae88c02f010g109/6644eff6666f77557f",
  "77557fffdfffffffff66666f6f466feeccef66f46fffffff664f6f66446ff74f6fffddff66446feeccffff",
  "456g108/46654ccea9ac46654413311533fff5ffffff466544422124f2a104062f04ffffff8aa98cf63104",
  "4f7ff49aa98c222105ffffff02f114ffffff7662f33272f7f373f3f3fbf3ffffff326ff7ff62f232f2f2be",
  "effaffffffbaebfa3f73f3fffffffafbfeffffffbfebfe32f2f2"]

/-- Packed bitset 24 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask24 : Nat := sunMask% [
  "ffefcdffeafffffdfdg11/bffffffff6d85ffffffffeab3g20/e985g14/68b3g10/99g108/dfedffdffcfb",
  "dffefffffdg14/dfacffdfefffbfaafbg18/bffag14/bffdfbfffffffffbfbfffdcd5f6ce7g24/1fbfd5g2",
  "6/7fe73fbaf7ffffffffbf8fffffffffefcdg20/7g77/3g23/7ff9ff7ffdffffddfffffbffffffff3fdfff",
  "bff9fffffbg34/ddffffdfffffddffffdfdffdddff79g11/dfd3ff9f7g14/3fff3fb3f7g18/3fb7b7g12/b",
  "f3fd5fffdfdffff95g108/dfffffdffef75g11/7g11/dfedffffeffffffff7g17/7g20/ecg17/dffffffff",
  "5f6g21/5fafffffffff3fa2g16/76g20/bf22fffffcg122/7f79f55f7ff5dffffd3ff9f3g17/b7ffbf3g18",
  "/5ffdg13/dff7ff7g11/1ffffffdffefddffffdfffffffffdg23/bbbg21/bg12/dg10/eddffff99dffffdd",
  "ffdfddffdf5g18/dfffd5fffffbg40/bg10/dddfffdd5fffffffffbg14/3ffbffffffffbg11/3ff3g17/7g",
  "22/7g12/3g14/5f6ff5dffffdfffff3ffffff1fbff5df2ff13feffbg17/79feffdg17/9fffffdfffffdfff",
  "dfd5ff9f35ffff7dffdfd3ffbf7ffffff1ffdffdfffb93ffbfbg35/dbff9b5fffdfffff9b9dffdffffffff",
  "dffdfdffffffbffbf3ffffff9fff95dfffe1fff3b7g34/8dbff6b3fffffffff191g108/dg11/7ffff7dg17",
  "/dffffdffffffffeff7g17/7g14/effdfffff5g14/edfddffff5df6cf5dffdfdg18/dfaff9g21/effbfa2b",
  "7ffffffffbfbdbf22b9g122/efffffefed7f7ff5ffffdd7g21/e57ffff7g14/7feg27/efcdfffffffffdfd",
  "fffffffffcf5fffffffff9ffffffffdff4f5ffffffbffafbg15/7g19/dfffffffffefffff7f3ffffff5ffc",
  "ffdffffffffddg16/c8fffbfbf3fbabg15/7fef5ff88g11/afff3f9ffffccffffddg462/bg17/37ffef7g4",
  "4/effffffff7"]

/-- Packed bitset 25 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask25 : Nat := sunMask% [
  "ffffefffeg29/ef8dg32/efadg14/6fbg11/99g146/afffffeg67/dd5f7ff7g26/bfddg58/dg99/3g23/7f",
  "f9g26/bffffffffdg53/dg14/7g15/7g19/7g27/3fbfb7g14/3fd5g10/b5g108/dg10/7g24/dfefffffeg9",
  "9/dfeg51/bfag129/7f7g15/7ffff7g77/bffffffdffffdg88/ddfffff9g36/dfffdg60/dffffd5g36/bg1",
  "00/7ffffff9fbffddf7ff5g47/9g11/dffffff7ffff7ffffffdffffd7ffff7ffffffdfffffdffffdg60/dg",
  "35/9ffffddffff5g40/bfffffb3g10/97g108/dg35/dffffdg44/effffffff5g17/ddffff5ffffffdffffd",
  "g20/eg29/eff7g14/effdg130/edg10/ddg22/e7g52/cg43/dffffdg65/7ffffff5g65/5g565/effffffff",
  "f"]

/-- Packed bitset 26 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask26 : Nat := sunMask% [
  "ffefefffeefffffdfdg20/6da5ffffffffefbbg20/edbdg14/6cb3g10/bbg111/dfffffcfbfffefffffdg1",
  "6/edffffeffffffbfbg21/ag17/dg17/dffff7dg28/bff5g26/7ff7g14/bg35/7g77/3g23/7ffbff7g23/3",
  "g14/bg149/dg11/dg117/ef7g26/efffffeg26/7g21/cg17/dg34/ag11/abg16/76g20/bf2g129/7f7ff77",
  "f7g38/bg18/7ffdg31/bfffffffffefdfffffdg33/bbg22/bg30/bdg15/dfdg83/dfffdf5g24/7g26/bg17",
  "/7g35/3g14/7feg23/bfffffefffffeg60/dff7g32/dfffffffdg41/dfffdf5fffdfffffdfffffdg13/dg2",
  "8/e5g41/dbff6b3fffffffff1bg159/eg35/effdfffff5g14/edfffffff5ff6cfdfffdg22/eg24/eg19/db",
  "f22b9g122/efffffefed7f7ffdffffff7g43/7feg27/efedg45/dg29/7g19/dg15/7f7ffffff7ffcg29/da",
  "g31/7ffdbg11/bfffffbffffdeffffdg542/"]

/-- Packed bitset 27 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask27 : Nat := sunMask% [
  "ffefefffeefffffffdg20/ef9dg32/ef8dg14/6ef7g10/bbg110/efffdffffffffeg20/dfefffdfeg27/bg",
  "32/bffffffcd5f6ee7g24/9fbfddg46/bfffffffffefcdg20/7g77/7g23/7ff9fffffdg29/dg53/dg228/d",
  "ffeg14/7g11/dfefffffeg77/eg21/dfeg53/e6g128/7f7bfdff7ff5dg73/7g14/1ffffffdffefdfffffdg",
  "57/bg24/dfffffb9ffffffdg10/5g18/dfffdg60/dffffd5g36/bg68/7g16/eff5dg10/7ffffff9fbffddf",
  "eff5g47/dg11/dffffff7ffbf3ffffffdfffff7g11/9fffffdffffdg47/5g11/ddg35/9ffffddffffdg40/",
  "bffff7f7fffffffff797g108/dg16/7dg17/dffffdg53/7g14/effddffff5ff6ff5dg25/eg29/e6f7g14/6",
  "6g130/effdff7ff5g80/effdg11/dg11/dg18/dffffdg63/7f3ffffff5ffeg62/5g514/7g50/effffffff7"]

/-- Packed bitset 28 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask28 : Nat := sunMask% [
  "ffefcfffeefffffdfdg20/ed9dffffffffefb3g20/edf5g14/6cb3g10/bbg108/dfedffdffcfbdffeg22/e",
  "dffdfeffffffbfbg18/bffag14/bffdg11/bfbffffffff7dg28/bfddg26/7ff7g16/9g11/dg21/7g77/3g2",
  "6/9g10/dg15/bfdffffffdfffffbg34/dfffffdfffffddffffdg226/eg28/edffffeffffffff7g38/eg18/",
  "dg34/efffffffff3fa3g17/6g20/bfa2fffffeg122/7f7ff7df7g12/9g20/7ffff3g21/dg31/bffffffdff",
  "efddffffdg33/bbg22/bg24/dfffffbddg11/dffdfdg22/ddg58/ddfffdf5g24/3g23/3ff7g17/7g35/7g1",
  "6/eg27/dfefff7feg23/eg39/5ffff7dfffffdffdffbg17/dffffd3g44/dbdg10/bddffdg38/dfffeffff3",
  "b7g35/dfff6b3fffffffff19g109/dg17/dg34/7g35/dfffff5g14/edffdffff5ff6cfdfffdg25/dg41/db",
  "f22b9g128/effdff7ffdffffff7g43/7g29/effdg45/dg29/7g19/dg17/7ffffff5g15/dg17/9fffffff3f",
  "ffbg17/ef5fffbg11/bfffff9fffffcfffffdg481/7g59/"]

/-- Packed bitset 29 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask29 : Nat := sunMask% [
  "ffefefffeafbfff9fdg20/6de5ffffffffe8f3g38/e9fbfffffffffefbg108/efffffeffff9ffaffdg20/e",
  "fffefafffafaffbg20/afffffffffbfffffafbffffffffdeffffbffffffff7dfb3f3fffbfffbbg14/bfb7f",
  "fffb3g20/7ff73fbff7fffdffbfbg35/7g35/bg29/7g11/3g123/eg10/9g28/adefffe9fffff9g22/ag13/",
  "effff9fffffdaffff9g110/effffffef7fffeg22/edffffeffffffdf7g14/7ff7fffeg16/ecg14/eff5eg2",
  "2/dg10/6fbdffffff3ff8b9g14/76eg19/bfeff3fffcedg117/dff7f7ff73f7fffbfffbbfffdg18/b33fff",
  "b3g14/7dff7fffffff7fffffffbg13/7ffffbffffffeffefdaffffdbffbbg25/aff8bdg18/7ff3bf6ffffd",
  "g12/effeff2ff2bg13/3ffdfdbfffbbg17/dfffffbg23/dfffffffffdfdg15/dfd7ffdfdfffffffffbf33f",
  "7ffffffbff7g17/7ffffb3ffbf7g15/7f7g33/3fbg12/7fefffffffff7g17/6fefffffeg23/eg15/eg20/5",
  "ff7ffdf5bffffdbffdbdg15/7ff7fffb53ffdg17/dfdfff7ff7ffdfdbffffdbffdb5fffdfdfffdbdeffdef",
  "ffffffbffcfdg28/afffffb9g15/cg14/bffffdaff6b3ffffffaff0bg109/eg11/7ffeg23/dg11/dfdg24/",
  "6f75fdfffffdeg14/effffe5ffeffff5bf28fdfff9b9g14/25f5efffb1ffb9b1g17/5g17/dbf20b9g18/7f",
  "faefafaffffffbfb7g13/67efffffa32faabbg18/7fbfbfeffeffbfbfbfaf22b7efeeefffffffefffffeff",
  "ffd7f7ffdfffffd7g23/7ffff7g14/7fff7g17/effff7fffffd6g17/eg26/5fffffffdeffdfdg35/dfffff",
  "feffffffff7ffffffff6fffefbfffffffffbg17/afffffbfafffbg18/73fffafffffffbfffbfefffffefff",
  "efeg341/7feg23/6fefff7fffffeg19/efffffff7f7fffffefeg13/eg17/bg35/7ffeg20/7g29/7fffff"]

/-- Packed bitset 30 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask30 : Nat := sunMask% [
  "ffefefffeafffffdfdg20/6de5ffffffffedfbg38/e9fbg11/bg119/bg26/efffffeffffffffbg30/bffff",
  "fbfbg14/bffffffff7ffbg10/bbg14/bff7ffffbbg20/7ff7g14/bg35/7g77/3g134/dg28/adg11/dg22/a",
  "g18/dfffffdfffffdg117/ef7g26/efffffeffffffdg16/7ff7g20/ecg52/6fffffffffbff9g16/76g20/b",
  "feffffffcg124/7ff77f7fffbffffbg23/bfffffbg18/7g34/bffffffeffefdfffffdbffbg29/9bdg42/ef",
  "feffffffbg16/dfdg53/dg29/dfffdfdg48/bffbg53/3g16/eg29/efffffeg63/7ffdffffffffbffdbdg22",
  "/bdbffdg19/dg12/bffffdbffdbdfffdfdfffdbfffffeg10/dfdg28/effffffdg30/bffffdaff6b3ffffff",
  "fff1g125/eg37/dg35/dg20/efffeffff5ff6cfdfff9b9g15/5f5effff9ffb9f9g36/bf22b9g131/d7f7ff",
  "dfffffdg44/7g21/eg10/dg18/eg26/dffffffffeffdfdg35/dffffffeffffffff7ffffffff7g15/bg17/a",
  "fffffbfbfffbg19/7fffafffffffbfffbg11/eg343/7feg29/7g25/eg15/efeg91/7g35/"]

/-- Packed bitset 31 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask31 : Nat := sunMask% [
  "ffeffffffefffffdfdg20/6g11/effbg38/eg14/bg119/dffaffdg20/efffffeg39/bfffffbfbg23/7fff3",
  "f3fffffffbbg14/bff7ffffb3g20/7ff7bfbg11/bg35/7g77/3g134/dg28/adfffffbfffff9g22/ag18/9f",
  "ffffdbffff9g110/effffffeg28/efffffeg30/eg16/eg18/7g23/dg10/6fffffffffbg19/77g20/bfeff3",
  "fffcg124/7fff3f7fffbfffbbfffdg24/bbg14/7g48/efdfffffdg34/bdg29/dg15/effffffbg16/dfdg23",
  "/dg29/dg11/dg17/dfffdfdg12/3f7g27/7ffffbbg56/3fbg14/eg29/efffffeg60/7g17/dbdg22/bg24/d",
  "g17/dffffbdfffffdffffbdffffefffffffbffffdg28/ag37/bffffdafffb3ffffffbff1g122/7ffeg37/d",
  "g29/dfffffdg20/e7ffeffffdbf6cfdg20/6ff7effff1fffff9g35/dbf6fb9g134/7ffdfffffdg44/7g21/",
  "effff7fffffdg18/eg26/dg49/dffffffeffffffff7ffffffffeg15/bg17/afffffbfafffbg18/7bfffaff",
  "fffffbfffbfefffffefffeg343/7feg29/7g25/efffffff7fffffffefeg31/bg95/"]

/-- Packed bitset 32 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask32 : Nat := sunMask% [
  "ffefefffeefffffdfdg20/6fe7ffffffffebf3g38/e9fbg11/bg114/efffffffag23/efffefefffeg35/bg",
  "32/dffbfbfffbfffbbg14/bfffffffbbg24/bfbfffffffffbg37/7g77/3g134/dg28/adfffffbfffffbg36",
  "/effffdfffffdfffff9g110/effffffeg28/edffffeffffffff7g14/7g23/eg18/dg23/dg10/6fffffffff",
  "3ffbg16/77g20/bfeffffffeg122/7f7ff73f7fffbfffbbfffdg18/bf7fffb3g60/effefdfffffdbffbbg2",
  "8/bbg22/bg20/effefffffbbg16/dfdffffbbg17/dfffffbg53/dfffffdg12/3f7ffffffbg26/3ffbg53/b",
  "g113/dff7ffff7ffffffbffdbdg15/7ffffffbf3g35/bffffdbffdbdg10/bdfffdffffffffbffdfdg28/af",
  "ffffbg31/bffffdaff7b3fffffffff3bg121/7ffeg73/dg20/edffeffff5bf2cfdfff9b9g14/affdeffff1",
  "g41/dbf23b9g126/effffdff7ffffffffdg29/7g14/7g21/eg10/dg18/eg26/5ffffffffeg40/dffffffeg",
  "17/efffffbfffffffffbg17/afffffbfafffbg23/afffffffbfffbfefffffffffeg451/bg35/7g59/"]

/-- Packed bitset 33 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask33 : Nat := sunMask% [
  "ffefffffeefffffdg22/6g11/ecg40/eg129/efffffffag23/efffefafffefeg23/efffffffffbg35/bfbf",
  "ffbfffbg15/bfffffffbg25/bfbg11/bg35/7g65/7g11/3g163/bg49/eg11/ag115/effffffeg28/efffff",
  "effffffdg40/eg18/7g23/dg10/6g12/cg16/77g20/bfeffffffcg128/3f7fffbfffbg45/7g11/7fffffff",
  "bg28/eg12/bg28/cg24/bg43/7ffdg65/dg17/dfffffdg14/3f7g90/bg113/7g17/dbg16/7ffffffbffffd",
  "g29/dg12/bg11/bfffffefffffffbffcg30/ag22/dg14/bfffffafffbfffffffaff1bg121/7ffeg23/dg11",
  "/dg58/e7ffffffffbf6cg22/6fffefffbffffdg38/bf6fbg22/effefag23/efefffffbfefeeg26/effeffb",
  "fbfffefefffefefeg21/7g53/7g21/eg11/eg17/eg26/5g56/eg17/eg15/bg17/afffffbfeg23/bfffafff",
  "ffffbfffbfefffffefffefeg341/7feg23/efefff7fffffeg19/efffffff7f7fffffefeg31/bg95/"]

/-- Packed bitset 34 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask34 : Nat := sunMask% [
  "feeeeff66efff6f5cffff3bff3g12/ed9ffffffff3efbg14/bfbbff6ef8g15/65fffffffff3f3bffffefff",
  "7fffff776ffdffffffffdg10/edffd7e5fff7g17/76efff76cg11/dfff767ffffeeffd7f7ffdfedffdffcf",
  "fdfeeffffffffbbf9g10/edffdfeaffbfag15/bbfbfbbfaffbfffffffbfafffffffffbefffbbfbfffeefef",
  "feeeefdfecfdg18/bfff9dfeebabffffbg14/bfefbbefafffffffffeff8dffffffbfef8dfffffffeffefff",
  "ffffff7ffff3ffbff3g14/bffa3fbffaffbg14/bffbg20/77ffffaffbff7g20/ddfff3dffffbfbg10/dffb",
  "bfb9fbffbg14/333bbf73fbbfffffffffb9df7f7dffbffddfffb9g115/577ce75e64c757f5g17/dddff64e",
  "f76eg16/e66e7g18/7765cfffeecdg12/defeff5efff75fffff7ffff7ffffffffedffdeedg21/e7ffffeg1",
  "6/7fefffffffffdffff7fffccf56ffefffffff17f19ffff9g12/dfffffff36g16/b6f2ag19/76f7ffbefac",
  "g121/5f7df55f7dd537ff9ff7f9f3g15/9bb3fffbg13/b77fbfd7fddg10/dddf77fddffffff5fffd5dffdd",
  "fd6fefdd6ffddffffff77g10/bffffdffffffbfffbg19/9efafbfffffffff8ddffffffbafadd13fbb9dfff",
  "efd7fdf7dff5c5b7f7bg17/dddbf9e9g18/bbfbag16/bag11/cdd7f7f5fffffff77fffffffff3ff7bf33g1",
  "4/bff7ffbf3bg16/b3f7bg14/bffbf77g14/bg115/57fff757fff79ff9bfbbfbg11/dffd3f1b133g16/bbf",
  "fbbg19/7f5f5bffbff33f3b1dffccg31/bffd9ddbfaafffffbg32/bf98ff7f7f7bbfafddff7d5fefefff76",
  "ff7feefcffbfd9g15/ef9ff227f3f2ffbg14/b3ea3ff2ea3fffffffaacbff665e7ffeefff7f7ffdefcffff",
  "ffff7676f7d7fdfffffdg11/dfdfffffff6g22/766ef7fffffffeecfd7ff5f5ffffff57f7fffeecfffffff",
  "ffe6ff5d7f1bfb3fff3ffffffffeffdfaa4f1g18/bbfbf3b628b1fffffffaa8bdfff5f5g12/dfffff567ff",
  "fdeefed33ffbf33fff3g13/2ffa132afbg14/2ffaf362fa1fffffffbbfbdffffffbaefaf13ffb1deffcfdf",
  "efeddf6fc5ffffdff7g41/66fe7deefedfffffffefffdffffeffeefcdf7ffd7fffdffffffffdff5f59bfff",
  "ffffbg11/dfdfbfff9bbg16/bff3fbg13/bf9fdffffffbffbffbffff3g18/9bf99g15/adbfdf21bf3aafbg",
  "14/a2faf56f88ffffffffaffbf7e65dffaea8f93f39g110/eefffff6ffff7g24/effff6fffffeg17/66fff",
  "feeg16/77ffffeg232/7efff7g13/bfffbg14/6ef376g16/befffb7f7ffbfffffffbg10/bffffff7fff7"]

/-- Packed bitset 35 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask35 : Nat := sunMask% [
  "ffeeefffeeg64/efag15/67g12/bg111/eg12/eg22/efffffeeg26/bg32/bffffffefffeeeg25/bg35/bff",
  "ag12/bfffffffffefeg21/7g25/bfff7g47/7g348/eg14/7g13/efffffeg66/eg89/7g128/7g110/eg14/7",
  "g50/eg30/bbffffeg41/eg41/ag16/7g42/bg47/bg17/bg115/7g104/eg41/eg47/7g11/7g124/7g95/eeg",
  "10/6g29/eeg28/eeg10/effffff7g130/efffff7g83/eg116/bg72/7ffbg23/efffffbg112/efffff7g29/",
  "eg35/eg17/7g275/7eg62/"]

/-- Packed bitset 36 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask36 : Nat := sunMask% [
  "ffefefffeefffffdg22/efbfffffffffeg23/efdg15/6dg12/bg109/dfefffdfffffdfeg23/efffdfefffb",
  "fag21/bg37/efefffeeefdfecg24/dg31/bffag12/9fffffffbfff8g21/7g29/3g47/7g37/dg17/dfffffb",
  "g22/7g18/9ffff7dfffffdffffb9g226/eg28/edffffedg46/eg18/ddg17/dffffdg12/dfffffff3g20/7g",
  "23/7ffffffdg121/7f7fffff7fffffffdffffdg17/bbf3g26/ddg11/dg17/dfffffffdffeffdg11/7g23/b",
  "g26/ag20/bffedfffffffdg11/dg27/dg47/bg43/7g44/7g20/7g131/5fffffdfffffdffdg24/bf3g44/dg",
  "12/bfdffdg38/dffaag41/8ffff7ffbffffffff7dg17/efffffdg17/dfff7g23/7feg37/dg17/dg71/7g19",
  "/edg10/6ffffffdg16/eg33/bfbabg16/5g122/dfffffdfefffdf7g53/7fffdfeg23/eg21/dffdg23/dfff",
  "fffffbg20/7g26/bg33/dg17/bfff7fbfbg19/7fef7fffag11/bf7f7fffffff8fffffdg541/"]

/-- Packed bitset 37 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask37 : Nat := sunMask% [
  "ffefefffeffff7g59/7efag15/eg13/bffffffff7fffff77g28/7g29/76g17/6fffffeg11/eg11/eg83/ef",
  "fffbfffffeefeg41/bg26/eg11/effbfffffffffefeffffffffeffefffffffff7g29/7fbg50/effbg50/bf",
  "fbg50/bffffffffbg115/777fffffffff77g24/7g53/efeg122/7g82/7fffffbg125/7f7fffff7fff7g27/",
  "bg26/7g58/7g48/eg22/bag17/7g11/7g95/77fffffffff7g24/7ffbg38/bffbg17/bg115/77g88/bg99/e",
  "g27/6fffffffeg26/3g30/2faffffffffbg35/7fffff7g65/eeg35/7g99/7f7fffffefef7g27/bg27/2faf",
  "ffffffffbfbfffffffffefefffffbffeffefffefefff6feg56/eeg10/eg12/efeg92/bg107/bffff7fefff",
  "fbeffffbg114/efffff6ffff7g59/eg18/7ffffeg270/7g29/7g33/"]

/-- Packed bitset 38 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask38 : Nat := sunMask% [
  "ffefefffeefff7g59/7eg143/eg11/efffffffffbbg18/eg27/bfag22/beffffbfffffeefeffeeeeg32/ef",
  "bag22/effbefafffffffffeg10/bfefaffffffffeg12/7g29/3g47/7ffffag37/bg15/bffbg20/777ffffb",
  "fbg16/7fffbfffffffbbg224/efeg33/eeg23/7ffffeg18/eg22/7g13/bfffffbg65/7g134/7f7g31/bg21",
  "/7g46/efefff7g10/7g47/bg23/bag53/bfbg41/bbg26/77g15/bbg17/7ffbg20/7f7g15/bffbf7g15/bg1",
  "15/77g104/eg38/bfaag38/bfbaffff7ffbbfffffff7fffefffff76ffffeffeffbg23/23g23/7fefffafaf",
  "fffffffabffffe6feg25/77g76/7ff7ffffffff7g19/7ffffffbg21/bf7g26/bfbbbg16/7g123/effffffe",
  "fffff6g52/7ffffffeg10/eg11/eeg36/bg41/7g15/bfbffffffffbfffffbg49/eg25/ef77ffeg11/bf7fe",
  "fffffefag116/eefffff6g34/6g23/77ffffeeg17/7ffffeg232/7eg64/7g23/bg11/"]

/-- Packed bitset 39 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask39 : Nat := sunMask% [
  "efefefefeeef7ffdg22/6f7fffffff6fecg18/7g31/6fff7g109/efefffefffffbfafffffffffbg13/efff",
  "efafffafag21/bfag23/eg11/efefffefefffffffbffbbffffbg12/bffffbag22/eefbfebfffffeg14/bff",
  "fag21/7dg23/5ffff33ffffb7g17/dg10/77ffffbfffff3g42/bg10/bfbffff3bffff7g16/77ffffbfbfff",
  "7fffffffbfffffbg10/bbfefeffffffdffffffffbfffbfbff9g10/adafefafefffadg17/dg11/dg10/bfff",
  "affdag124/eg28/edffffedg22/7g49/7g10/dfffff9g10/7f3fffffff3ff5g20/bffbg14/bffffffffdg1",
  "28/3f6fffbfffbg23/bf3g19/7f7fffffffff7fffbfefbg25/efecffafafffbffdbg25/aff4g20/bfabbf7",
  "g17/afeeg20/3fbdffbfffbg15/757fff313g22/dg10/75ffbg11/bffdfffff77g13/3f7ffffffbff3ffbg",
  "17/3ff3ff7g17/7g20/bfffffbffffffffbg116/7g11/bffdbfbg14/7fffff73f7ff5g23/dfffffdffbfff",
  "ffbfffbffffdffffff3feffdefffffffaffcffffffffbffbg14/eff2ag22/dg14/bfffafbfff3fbfffffef",
  "f77fffefffff6f6fffbfffffffbg15/6f2fff2g23/7f6fffafafff7fffffafffff7f7g11/7feg11/7feeg1",
  "1/dg10/75g11/5g28/7fffffffff7g11/6fffffefedffffffffbf2cfffff9bg15/afffeff4bg21/7cffbfb",
  "8bfff75ffffffffbfff3g19/effeffefafffbfffbfbg13/efefffaeafafaeg20/bfbfbffffeffbfbfbfbfb",
  "fbfefeeefafffffefefffefefffef6g23/6fffffffffefeg17/7fffffeg23/efffefffffefefffffffffaf",
  "edffffffffbffbg11/5ffffffffafedg34/efffffffffafffffbg17/bfffffbfffbg17/afffff3fag21/ef",
  "bfffef7fffffbfffbf7fffffafffafefffbg328/dffffffef7fedg22/65efffffffffe5g17/defffffef7f",
  "7fffffefef7g11/eg11/7ffeff3f7g12/bg10/6fffffffff7ffeg23/bg20/bfffff7fffff"]

/-- Packed bitset 40 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask40 : Nat := sunMask% [
  "ffefefffeefffffdg22/6g11/edg178/ag23/efffffefffbfag21/bfag35/efefffefefffffffbffbbg17/",
  "bffffbag25/bffbfffffeg14/bfffag21/7g29/3fffffbg29/7g11/3g53/bfbffff3bg21/77g10/7ffffff",
  "fbfffffbg10/bg227/eg28/edffffedg22/7g66/dg20/3ff5g38/bg137/3f7fffbfffbg23/bf3g19/7g11/",
  "7g36/effbg35/bff5g23/bff7g17/bffeg20/bffdffbfffbg58/dg38/3f7ffffffbff7g23/3ff7g17/7g26",
  "/bffffffffbg116/7g11/bffdbg16/7ffffffbf7ff5g23/dfffffdg12/bg16/deg40/aag47/bg10/7g40/7",
  "g29/7feg49/7ffeg23/dg11/5g28/7fffffffff7g19/edffffffffbf2ffffff9bg15/ag41/75ffffffffbf",
  "ffbg123/efffffefffff7g53/7fffffeg23/eg21/bffdg23/5ffffffffbffdg44/bfffffbg17/bffffffff",
  "fbg17/afffffbfbg21/efffffef7fffffffffbf7fffffffffag451/bg95/"]

/-- Packed bitset 41 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask41 : Nat := sunMask% [
  "efefefefeeef7ffdg22/ef7fffffff6fecg50/6g113/efffffefffffffag23/efffefafffefeg21/bfeg51",
  "/bfffbg17/bfffffbg25/bg74/5g29/dg11/7g10/bg53/bfbfffffbg22/7ffffbfbg17/bg10/bffeg21/bg",
  "17/bg184/eg28/edffffeg90/dg20/7ffdg38/bffffffffdg128/3fffffbfffbg25/7g21/7g17/bg25/eff",
  "effafffffbfffbg25/effcg24/bf7g17/effeg20/3ffdffbg62/dg17/dg20/3g35/7g188/dg17/7ffffff7",
  "ffffdg23/dfffffdg26/effdefffffffbffcg30/ag22/dg20/bfff3fffffffeff7g12/eg59/6g49/7ffeg2",
  "3/dg11/dg58/edffffffffbfecg22/efffefffbg43/bfff3g22/effefafffbg19/efefffffbfefeeg20/bf",
  "bfbffffeffffbfffbfbfffefefefffffffeg101/eg17/eg26/5ffffffffeffdg44/efffffbg27/bg17/aff",
  "fffffeg23/bfffef7fffffffffbfffffffefffeg334/dffffffff7feg23/e7efffffffffeg18/defffffef",
  "7fffffffeg30/effbg35/7g59/"]

/-- Packed bitset 42 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask42 : Nat := sunMask% [
  "ffefffffeefffffdg22/efffffffff7feg51/7g115/efffffffffbfafffffffffbg13/efffffafffbfag21",
  "/bfag23/eg11/efefffefeg10/bg23/bag22/effbffbg20/bfffbg51/b7ffffbg18/dg65/bg41/7ffffbg3",
  "0/bg227/eg28/edffffedg72/7g10/dfffff9g12/7fffffff3g179/3g33/bf3g21/7g45/ecffbfag33/bg2",
  "3/bfeg21/bfeg21/bffdg23/5fffff1g23/dg26/bg23/3g11/3g197/7g14/dg17/7fffff77f7g63/efffff",
  "ffbffeffffffffbffbg17/aag41/afffff7fbffffffff7g10/ef6g27/efffffag25/6fffafafffffffffbf",
  "ffffff7g25/7g77/7g11/7fffffffedffffffffbfaffffff9g16/affffff4bg22/cffbfb8bg17/7g22/eff",
  "ffafffffffffbg19/beafbfag21/bfbfbfffffffffbg11/efeg15/efffffeg23/eg35/eg23/eg33/bffbg1",
  "1/dffffffffbg47/bfffffbg45/eg35/eg13/7fffffffffeg445/7ffeffbg83/bg11/"]

/-- Packed bitset 43 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask43 : Nat := sunMask% [
  "ffeg12/dg22/efffffffff7fecg50/7g115/eg11/ag23/efffffafffffeg21/bfeg23/eg11/efeg16/bg23",
  "/bag25/bfebfffffeg70/b7g35/7g10/bg53/bg35/bg30/bg102/eg153/edffffedg89/dg12/7fffffff7f",
  "f7g23/bg14/bffffffffdg128/3feg33/7g21/7g17/bg28/dffffag36/4g22/efbf7g41/bfbdg28/b3g35/",
  "dg17/dfffff7g14/bg11/7g20/7fffff7g185/dg24/7ffff5g29/dg30/efffffffbffeg29/aag41/afbfff",
  "3g10/7ffffefffffff7g27/efffffeg29/eg19/7g25/7g26/7g11/5g38/7g11/7fffffffedffffffffbfeg",
  "23/effffff4bg43/bfff3g27/ag23/efefffafbfffeeg20/bfbfbfffffffffbfffbfffffffefeg154/5g10",
  "/edg34/eg15/bg551/7fffff3g25/eg36/bg32/"]

/-- Packed bitset 44 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask44 : Nat := sunMask% [
  "1b3f1912af084e6f4c466f6f02aff9022f08ffffff9f7f19aaaf882f2f2897bf198aafc8ff6f7e8ffff88a",
  "aff926ff1c032f081bbf1f0b2f1a23af1a4f6f5e477f5f032ffb032f1affffff9f7f1b23af3b676f7e17bf",
  "1bf3ef1aff6ffe8f3ffa8bafff277f1e032f1a5bbf1baa2ffa93bff9ee6ffcf66fff822ff9823ff8ffffff",
  "9f7ff9a22ff8a22fff9fbff9aaaff8ff6ffc8f3ff9fffffff77ffd8f2ff89bfff9aa2f2ag18/a22ffba22f",
  "2fffffffff7f3fa62f2aa22f2ab7bf3ba3af6affefffeffffeaaeffba66faeffffffbbbf3b0a2f0a02af28",
  "4f6f4c4e6f4f026ff9022f88ffffffff7f192aaf4823ff381fbf1902af0cff7ffd8f3ff88aaffdffffff03",
  "3f0f1bbf19ffffff02bffc4eff6c4fff6fa6fffd22bf6cffffffbfff3dafbfac22bffc17bf7d02bf2cffff",
  "7d8fbffc8afffd36ff3cf3bf2c1bbf3dffff393fff1b7fff5d7fff5f3ffff93fff9bffffffbffff9ffff19",
  "3fff393fff193fff1fffff5dbffffbbffffbbfff9d3fff19ffffff6f6f6e77ff7f6efffeffffffeeefff66",
  "6ffeg12/666f6e666f6ef7ff7feeeffeff6f7eef7ffeffffff766f6fffefeeffffff2a2ffa02efff4f6ffe",
  "4e6fff62fffb426ff8ffffff9ffff9aafff8222ff817bff902aff8ff7ffdcf7ffc8fbff9266ffc476ffc1f",
  "bff9faff1c0aff9affffff4fff5f0efff90aff19g12/2aff1a2affff5fff190aff18ffff5c8ffff8fafff9",
  "2fff3e0bff595bff598eafb88eaf9cceffdcffffff8ebff9g16/99aeafd8beafb8bfffbb8eaf9affefdc8f",
  "bff88eaffbaeef9cffffffdfffd9ffffff13bf19ffffff577f7f57fffddfffddg12/3b3f19333f3f17bf5d",
  "13bf1fff7f5d9fbff9ffffff77ff1d133f19ffffff2aff2g11/7fffffff6fffff37ff3fffffffbfffbf22f",
  "ffe22ff2e37ff7f22ff2effff7eaffffeaafffffeffff23fffe3bff3ffaff0822ff2a4fff4c46ff4f9afff",
  "f02ff08g12/affff822ffa857ff5d02ff0cffff5caffffaffffffa6ff0ff3ff2a5bff19fa2f0affaf284e6",
  "f4c466f4fffffff466f4cffffff9f7ff9ffffff362f6817bf3902af08ff6fdcff7ff8caaff9a67f0c03fff",
  "81fbf192a2f2af3bffb6e6f6ef66f6f222fff2a6f2affffffbfff3bf22f2a222f6a37ff3f62af2affffffb",
  "f3ffbaaaffb26ff2e232f2a3bff3bfa2f1902bf194f6fdd4f6f5f022ffb022f59g12/2f2f59322f3937bf3",
  "b22af99ff6f7fcf7ffdffffff266f1d832f591bbff9ee6f5ce6ef5fffffffe66fdff6ffffee6f7cg10/5de",
  "fff5dff7ffdf7ff5ffeff5fff6f5cef7ffceeefffef7fddffef5dffff5dff6f6e4fef6c4f6f7e4f6fffff6",
  "fff4f6f6dffffffdf7f7d6f6fec6f6f6c5fff7d6fef6cff6f7efffffcffeffdg12/5fff7d0a2f08ffffff5",
  "e6fdcf66f5fffffff022f08ffffff9f7f19aaaf88aaafa817bf1b02af09ff6f5c8fbff88aaff9f66f0d432",
  "f485fff5fffffffd7ff5fdf7f5fd7ff5fd77fffdfff5fffffffdf7f5ff77f7fff7f7ff7ff5fdfffffff7ff",
  "fff7fffdfffffffff5fffffffdfffff0e2f080faff84e6f4c466f4f06aff9062f0cg10/392f2f0f262f681",
  "7bf1907af1cff6f7e8f3ff88eaff9ffffff072f081fbf19aa2f4f82af0ace7f4effffffe23ffbca2f0ag18",
  "/ef6f6ef7bf1b8aaf0affef5e8f3ffbeaaffbf77f1fdf3f1b9bbf1b4a2f884aaf4a4e6f4f4e6f4ffa2ff9g",
  "12/df7f196a2f087a2f287fff3b4aaf08ff6f5cff3ff8faaffbffffff4b3f4f5bbf99g24/0f2ff9466f5df",
  "fffffdfff5d222f19222f3b37bf3b82af19ff6f5d8f3ff98aaff9266f1df32f19fffffd0a2f081aaf0ccee",
  "f4cf66f4f82aff9036f08ffffff9f7f19226f08222f2817bf198eaf88ff6f5c8ffffc8aaff9666f0c9baf8",
  "85fff7d6e7fee56effc4ffffcfe6f4fffffff57ff5dffffffff7f5d6e6f4c666f6f57ff5d46ef5cff6f5cd",
  "f7fffffffff666fff476f4c5fff5d0aff88f2ff88ceffcc47ff4f46ffff02ff09ffffffbfff3b22ff0832f",
  "f2817ff191bff19ffff5cfffff88affff77ff1f47fffc5bff192a2f0f22af2f6e6f4ff66fef22afff226f8",
  "fffffffff7f1ff33f0f236f2f37bf1f62af0fff6f5faf3fffafafff266f0f232f0fffffff0aff08ffffff7",
  "fff5dffffff02fff942ff08ffffff9fff19aaff88aaffe817ff1902ff18ffff5cfffff88afffbf6ff0cfff",
  "fff1bff19"]

/-- Packed bitset 45 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask45 : Nat := sunMask% [
  "1b3f1902af084e6f4c466f4f022ff9022f08ffffff9f7f19aaaf882f2f2817bf198aaf88ff6f7e8ffff88a",
  "aff926ff1c032f081bbf1f0b2f1a03af1a4f6f5e477f5f032ffb032f1affffff9f7f1b232f3b676f7e17bf",
  "1bf3af1aff6ffe8f3ffa8bafff277f1e032f1a1bbf1baa2ffa93bff9ce6ffcf66fff822ff9823ff8ffffff",
  "9f7ff9a22ff8a22fff9fbff982aff8ff6ffc8f3ff9fffffff77ffd8f2ff89bfff9aa2f2ag18/a22ffba22f",
  "2fffffffff7f3fa22f2aa22f2ab7bf3ba3af2affefffeffffeaaaffba66f2effffffbbbf3b0a2f0802af08",
  "4f6f4c466f4f022ff9022f08ffffffff7f19222f0823ff381fbf1902af08ff7ffd8f3ff88aaff9ffffff03",
  "3f0f1bbf19ffffff02bffc4eff6c4fff6f02fffd02bf2cffffff9fff3dafbfac22bffc17bf3d02bf2cffff",
  "7d8fbffc8abffd36ff3cf3bf2c1bbf3dffff193fff197fff5d7fff5f3ffff93fff19ffffffbffff9ffff19",
  "3fff393fff193fff1fffff5dbffff9bffffbbfff9d3fff19ffffff6f6f6e77ff7f6efffeffffffeeefff66",
  "6ffeg12/666f6e666f6e77ff7feeeffeff6f7eef7ffeffffff766f6fffefeeffffff2a2ffa02afff4f6ffc",
  "466fff22fffb022ff8ffffff9ffff9aafff8222ff817bff902aff8ff7ffdcf7ffc8fbff9266ffc476ffc1f",
  "bff9faff180aff18ffffff4fff5f0afff90aff19g12/2aff182affff1fff190aff18ffff5c8ffff8fafff9",
  "2fff3e0bff191bff198eaf988eaf98ceffdcffffff8ebff9g16/99aeaf98aeafb8bfffbb8eaf98ffefdc8f",
  "bff88eaff9aeef9cffffff9fff99ffffff13bf19ffffff577f5f57fffddfffddg12/333f19333f3f17bf19",
  "13bf1fff7f5d9f3ff9ffffff377f1d133f19ffffff2aff2fffffff7fff7fffffff6fffff33ff3fffffffbf",
  "ff3f22fffe22ff2e37ff3f22ff2effff7eaffffeaafffffeffff23fffe3bff3ffaff0822ff2a4fff4c46ff",
  "4f8affff02ff08g12/2ffff822ff2857ff5d02ff08ffff5caffffaffffff26ff0ff3ff2a1bff19fa2f08ff",
  "af084e6f4c466f4fffffff466f4cffffff9f7ff9ffffff222f2817bf1902af08ff6f5cff3ff88aaff9267f",
  "0c03fff81fbf192a2f2af3bffb6e6f6e666f6f222fff222f2affffffbfff3bf22f2a222f2a37ff3b22af2a",
  "ffffffbf3ffbaaaffb26ff2e232f2a3bbf3bfa2f1902bf194f6f5d4f6f5f022ff9022f19g12/2f2f19222f",
  "3937bf3b02af19ff6f7fcf7ffdffffff266f1d032f191bbff9ee6f5ce6ef5fffffffe66f5ff6ffffe66f5c",
  "ffffffff7f5defff5dff7ffdf7ff5ff6ff5fff6f5cef7ffceeeffdef7f5dff6f5dffff5dff6f6e4fef6c4f",
  "6f7c4f6fffff6ffd4f6f6dffffffdf7f7d6f6f6c6f6f6c5fff7d4fef6cff6f7efffffcffeffdg12/5fff7d",
  "0a2f08ffffff4e6f5cf66f5fffffff022f08ffffff9f7f19aaaf88aaafa817bf1902af09ff6f5c8f3ff88a",
  "aff9f66f0d032f085fff5fffffffd7ff5fdf7f5fd7ff5fd77fffdfff5fffffffdf7f5ff77f5fff7f7fd7ff",
  "5fdfffffff7f7fff7fffdffffff7ff5fffffffdfffff0e2f0807aff84e6f4c466f4f062ff9062f08g10/19",
  "2f2f0f262f2817bf1907af18ff6f7e8f3ff88eaff9ffffff072f081fbf198a2f0f82af0ace7f4effffffa2",
  "3ffb822f0ag18/ef6f6ef7bf1b82af0aff6f5e8f3ffb8aaffbf77f1f9f3f1b9bbf1b4a2f084aaf084e6f4f",
  "4e6f4ffa2ff9g12/df7f196a2f086a2f287fbf3b4aaf08ff6f5cff3ff8faaff9ffffff4b3f0f5bbf19g24/",
  "0f2ff9466f5dffffffdf7f5d222f19222f3b37bf3b02af19ff6f5d8f3ff98aaff9266f1df32f19fffffd0a",
  "2f0802af084e6f4cf66f4f022ff9032f08ffffff9f7f19222f08222f2817bf198aaf88ff6f5c8ffff88aaf",
  "f9266f0c9baf885fff5d6e7f6e46effc4ffffcf66f4fffffff57ff5dffffffdf7f5d666f4c666f6f57ff5d",
  "46ef5cff6f5cdf7ffdffffff666fff476f4c5fff5d0aff08f2ff08ceffcc47ff4f46ffff02ff09ffffffbf",
  "ff3b22ff0832ff2817ff1913ff19ffff5cfffff88affff37ff1f47fffc1bff192a2f0f22af2f6e6f4ff66f",
  "4f222fff222f0fffffffbf7f1ff33f0f232f2f37bf1f22af0fff6f5faf3fffafafff266f0f232f0fffffff",
  "0aff08ffffff5fff5dffffff02fff902ff08ffffff9fff19aaff88aaffa817ff1902ff18ffff5cfffff88a",
  "fff9f6ff0cffffff1bff19"]

/-- Packed bitset 46 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask46 : Nat := sunMask% [
  "fffffffeffeg13/7g29/7g35/7fffff77g21/efffffeg13/3g28/3g17/bffffabbffff7ffffeg12/bbg11/",
  "efffeg24/bffffbffffffbaffffbffffbg12/bffffbg24/bfffeg55/bg23/bg23/bafffffeg23/7g22/bbf",
  "fff3g23/bbg11/3g17/efffefeffeeg13/bffeg20/afffeg37/bg122/effffffffeg44/eg211/3effff7g1",
  "7/bg17/7g18/eg87/eg66/7fffff7g22/bffffff7fffff73g10/bg30/7g22/baffffbg23/bbg29/effffff",
  "ffeg38/ag27/bfffffffefffff7g11/affeg26/7g10/bg11/3fffefbg24/bfffffefffffbg34/7g22/bg12",
  "/3g22/bbffffbg19/eg22/7g29/bbfffb7g29/7effffbbg122/eg78/eg348/baffeffeffeefeffeg14/bg2",
  "6/eeg18/bffffbg28/effeffeefeffeg30/bffffff7effff7ffffbg17/afbfffbffffff7g42/7g22/befff",
  "b3ffffbg17/bbbfffb7ffffff7g21/efffffeg29/bg11/afffffbg17/efffffbfffffeg23/eg42/7g35/7f",
  "ffff7g227/bfffeg19/7g29/bfffea7g22/abg23/"]

/-- Packed bitset 47 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask47 : Nat := sunMask% [
  "g97/7g135/eg90/bg107/bbg53/bg63/effffeeg37/bg41/bg647/3g10/bg54/bg68/eg80/7g11/bg40/bg",
  "112/bg84/7g71/bbg550/bbg14/eg61/bg39/eeg35/bg157/7g27/eg29/bg384/bg23/7g83/"]

/-- Packed bitset 48 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask48 : Nat := sunMask% [
  "g10/eg86/7g135/eg94/eg104/bg53/bg29/bg33/eg43/bg41/bg122/eg524/3g65/bg68/eg80/7g11/bff",
  "eg37/bg42/bg69/bg41/bg42/7g71/bbg122/eg431/eg11/eg138/bg17/bg19/bfffbg115/7g21/efffffe",
  "g29/bg17/bg23/bg29/eg420/"]

/-- Packed bitset 49 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask49 : Nat := sunMask% [
  "g24/7g71/77g21/efffffeg198/bg107/bbg53/bg41/3g21/eg43/bg454/bg17/7g216/bg10/bg54/bg149",
  "/7g11/bg56/eg38/bg34/7g22/bg724/eg41/eg96/bg17/bg107/bg24/7ffffff7g208/7fffff7g227/bg2",
  "3/7g33/eg49/"]

/-- Packed bitset 50 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask50 : Nat := sunMask% [
  "g54/7g41/77g27/eg77/eg29/eg24/bffffbffffffbfffffbffffbg46/eg218/eg47/ag41/bg122/eg265/",
  "beffff7g35/7g18/eg87/eg109/7g64/bag59/eg89/7g11/bffeg37/bg11/3fffeg32/eg40/7g22/bg12/3",
  "g267/eg431/effffffffeffeg41/eg56/efffeg48/7ffffbg30/7g71/3ffffbg24/7ffffff7g21/efffffe",
  "g144/7g35/7fffff7g251/7g29/bfffef7g47/"]

/-- Packed bitset 51 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask51 : Nat := sunMask% [
  "fbg10/7eef7f7fef6g19/bg11/3fafefbfbf7fffffffffeg19/7f33af6fffbf7g15/7f7ef77fffb3fffbg1",
  "2/bfff7bfffffff76fffbfff7fffffffff6ffeffffffffafffff7f7eb33f7fffbf7ffbag11/effef77fffb",
  "33g15/bf7ffbfffffff76fffbfbffbffffffff6ffeg14/7fffff2ffffffffbfeefeg55/bg30/eefeg15/af",
  "ffffffff7f6ffe7f6fffbffffbg24/bfffff3fbffbg20/afffffffff3f3fffffbffbg22/7ff7g29/7bffff",
  "fff7g29/7ff3bf7fffbf7g111/efefffffff7eg50/7g33/efeg126/effffff7fff7ffffffbg24/beffff7f",
  "ff7g12/eg11/b7fff7e3fff7fffff7bfefffffeeg15/bfbffbg17/bffffffbebfffbffffbg11/effffffff",
  "affbffeffeg30/777f7g31/373fff7fff7fffffffff7g15/7fff7f333f7g23/7fffffff7g17/bg11/b6fff",
  "f7fff7g12/eg18/33ffffffff7ffffffffeffeefffffff6ff6g41/7g26/eff6ff7ffffffff7bfabfeg13/7",
  "77f7g19/bf7ffbffffff3f2fef7fff7fffffffffeffeg11/bfe7f6effffffffbf7bfbbfffffffff7f7f7ff",
  "77f7f333g15/bffffbffffffb73fff3fff7g21/bffbg16/7bfaaffffeffff7fefff7fef7f33bffbg24/36a",
  "fff7fff7fffffffffeg19/7fb3ff7fffbffbg77/eg28/7fffefefffeffeff6f7f7f6g33/7f6fefffff7fff",
  "ffffff6ffeg28/7g123/7f7ff7fffff77g17/7f7fffffffff7fffffff7fffffffff7g19/7g15/afeffffff",
  "e7f6fff7f7f6g23/7bffffff3f2fef7fff7fffffffff6ffeg11/bffffff7f6f6fffff7bfebfefffefeeff7",
  "f6efffffff77g29/6fefffbf7fffffffffeg11/affbffffffff3f7fffbf7bfefffffeffff7ffffffefffff",
  "ffffbg17/bfffffffeffff7ffffbg11/eg11/bffffff7g10/bg54/36afff3ffffbffffffffeg11/effb7fe",
  "ffffbag118/efffffeeffe7ffffefe6g23/7f7fffffff766fff7g29/7e6fff7f7f7fffff7g218/ag10/7ff",
  "f7fffffffbbfffbg12/bfff7bffffffbeffef7fff7g12/eg11/bffff6eg10/7f"]

/-- Packed bitset 52 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask52 : Nat := sunMask% [
  "g97/7g24/7g40/77g40/7g11/bbg14/effffffff7g15/bffffbfffffff77fffbfbffbg26/7fffff2g13/eg",
  "117/6ffeg36/bfffff3fbffbg20/bg77/bg40/bffffffbg115/effffffffeg256/bfffff7g54/eeg77/bff",
  "fffeg69/37bfff7g29/7fffffb3bg33/7g29/b6g40/b3g17/eg83/efffff7g11/bbfeg37/bg11/3fbg34/e",
  "g18/bg11/7fffffffff7f7g15/bffffbffffffff7fff3g25/bg22/eg12/efffffffff7g35/7g35/bbg122/",
  "eg323/efffffffffeg39/7fffff7g48/effefffefeeff7feeffffffff7g29/7g41/7g16/eg39/bg17/bg96",
  "/b6bfff3g29/7ffffffbag125/effeg32/7fffffffff7f7g33/7f6fffff7g267/bg11/bfffff7g47/"]

/-- Packed bitset 53 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask53 : Nat := sunMask% [
  "g13/eg28/bg53/bfbfffffbg17/7g77/7fffff7g23/eg11/7g15/bffffbg50/2g10/eefeg87/eg29/7g71/",
  "ag118/bffffffbg124/eg292/7fffffbg18/eeg77/afffffeffeg102/7g41/7g71/bbg160/bg61/bg329/e",
  "fffffeg221/7g11/7g95/eg32/bg50/6feffffffbfeffefffefefff7fefffffffff7g71/7g116/bg90/7fe",
  "ffffbag118/efffffeeg82/e6fffff7g333/"]

/-- Packed bitset 54 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask54 : Nat := sunMask% [
  "g16/7g37/7g42/7ffffffff7g17/7g43/bfff7g29/7eg10/7g43/bffffbg12/bg51/eg89/eg67/bfffff3f",
  "fffbg139/bg122/eg265/beffff7fff7g29/7fffff7fffff7ffffffffeg87/eg66/77g41/7g26/7g37/b7f",
  "fffffff7g50/eg56/7g41/7ffaffeg37/bg11/3fffeg32/effeg73/bg101/bfffff7fff7g31/bbff7g119/",
  "eg11/7g47/7g167/7g47/7g47/eg49/bfffef7fff7g41/7ffeffefffffeeffff6g41/efffff7g35/7fffff",
  "7ffeg53/efffffffffbg97/7ffff3ffffbg24/7ffffffbg129/eg42/7g35/7fffffffff7g224/ag14/7g29",
  "/7fffffffbeffef7g33/eg11/7f"]

/-- Packed bitset 55 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask55 : Nat := sunMask% [
  "g13/eefffffeg21/bg11/3g41/7g25/7ffff7ffffb3fffbg17/bffffffff7fffbg33/7ffbff7fffff7g15/",
  "efffffffffb37g15/bffffbffffffff6fffbg37/6g129/7f6fffff6fffbg35/7g35/3g108/bg216/eg139/",
  "7g31/bfffff7g35/3fff7fffff7ffffffffeeg15/bffffbg17/bffffffbfffffbffffbg26/effeg31/77f7",
  "g31/3f7g39/3f7f7g122/efffefffffffeffeg83/7g43/bffffbffffff3g52/bg24/bg29/bfffffbg107/7",
  "g39/7g113/7fffffffffeffeff7g41/6feg47/7g123/7g11/7g19/7fffffffff7g37/7g24/e7f6fffff7f6",
  "g31/3fefeg37/7f6f7fffff7bffffffffefefff7fefffffffff7g29/6feg39/7f7fffff7g20/eg35/eg51/",
  "bg56/efff3g29/7feffffbeg125/effeffffffffeg33/7f7fff7g29/7f6fffff7f7g235/7g11/bffffbg24",
  "/beffff7g34/eg12/"]

/-- Packed bitset 56 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask56 : Nat := sunMask% [
  "g119/affff7fffffff9ffffbg16/5g43/bfff5effffdfffff7fbffffafffffdg12/9ffffbg24/bfffffbff",
  "ffbg12/bffffbg24/bfff7g59/7g25/beffeg13/9ffffbfffffag12/bg22/9g11/eg18/dffffcg12/1g18/",
  "ag16/bg17/bg12/afffedffffdg24/bffffdg124/6eg58/7g18/eg53/bg65/dg17/cfbfffbg17/bg24/3af",
  "fff5fff79g12/bffff9g10/7e1fffffffff7fdffffcfeg16/dg66/effdcg19/bfff9g42/77g27/bg10/dd7",
  "7ffdfffffffbg15/7g37/b2fffebfff7g50/affeg44/2ffefffff5g29/4ff7ffffffff7fffff4ffffffffe",
  "g40/36ffefbg29/beffcff7g26/7fffffff3g22/bg12/3fff7g13/bg11/7g171/7g17/5g29/dg17/6eg10/",
  "7g29/7g17/7g18/eg148/7g29/5g17/5g29/7g125/6ffffffbfeff6g12/bg28/eefffffbg17/bg22/7fdff",
  "ffdg23/bg24/7bffff7g22/9g53/bg16/5dffffffb7ffff3fff7bg12/bffff9ffffff3ffffff7g10/dfffc",
  "cfffffdfeg10/dg40/dg17/eg12/dfffdg12/eg41/dffffff7fffffdfff7g13/dg11/7fffff5g16/efbfff",
  "8feg33/bfffffff2fffe7ffffdg17/cffffff7fffff77g118/bfffceg10/7fffffff3g21/5fffffffbffff",
  "fffffdg26/eg14/7f"]

/-- Packed bitset 57 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask57 : Nat := sunMask% [
  "g119/eg17/bg132/bfffffbffffbg12/bffffbg28/7g59/7g67/bg71/3g18/eg47/afffeg220/7g205/3ef",
  "fff7fff7g13/bg17/7fffffffff7g92/eg140/7g37/baffffbfff7g50/eg56/7g32/7ffffffff7fffff7g4",
  "9/bfffefbg71/3g35/bg17/bg11/7g171/7g17/7g126/eg148/7g47/7g164/eff6g41/eeg23/bg22/7g30/",
  "bg24/7bffff7g22/bg53/bg24/bfffff3ffffbg24/7ffffff7g172/7fffffffff7g25/7fffff7g251/3g21",
  "/7fffffffbg53/"]

/-- Packed bitset 58 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask58 : Nat := sunMask% [
  "g124/7g12/bg64/7eg36/bg29/bfffffbffffbg17/bg118/eg37/bg22/bg35/eg12/3g18/eg16/bg17/bg1",
  "2/ag164/7g240/bg24/beffff7fff7bg12/bg17/7fffffffff7ffffffffeg87/eg66/77g27/bg12/77g26/",
  "7g37/b2ffffffff7g50/effeg44/affffffff7g41/7fffff7g49/bfffeg32/effeg29/7fffffff3g22/bg1",
  "2/3fff7g197/7g17/7g59/7g47/7g167/7g47/7g164/eff6g41/eg24/bg22/7g30/bg24/7bg81/bg25/7ff",
  "ff3ffffbg17/bg13/7g172/7fffffffff7g25/7fffff7g22/eg35/bg12/7g29/7fffff77g134/7fffffff3",
  "g21/7fffffffbg51/7f"]

/-- Packed bitset 59 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask59 : Nat := sunMask% [
  "g119/ag101/eg18/bg29/bfffffbffffbg17/bg118/eg13/dg77/dg17/dg18/ag16/bg17/bg12/afffeg35",
  "/dg125/eg217/bfffbg42/3affff5ffff9g12/bffffdg10/7e5fffffffff7ffffffdfeg83/efffdg23/dg4",
  "3/7g39/dg28/7g37/b2fffeffff7g50/ag47/2ffefffff5g32/7ffffffff7fffff5g49/beffeg35/eg29/7",
  "fffffff3g35/bg17/bg11/7g171/7g17/5g48/eg77/eg178/5g17/5g162/bfeffeg41/eefffffbg17/bg24",
  "/dffffdg48/7bg106/b7ffff3ffffbg12/bffffdg13/7g172/7fffffffff7g13/dg17/5g22/8feg41/2fff",
  "e7ffffdg17/cffffff7fffff77g123/eg18/3g21/7fffffffbg51/7f"]

/-- Packed bitset 60 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask60 : Nat := sunMask% [
  "g119/ag34/5g47/5eg17/efffffdg12/bg29/bfffffbffffbg17/bg118/eg13/dg46/dg30/dg36/ag16/bg",
  "17/bg12/bfffeg161/eg77/eg119/dg17/cg48/beffff5fff7g13/bffffdg10/7eg10/7ffffffdfeg83/ef",
  "fddg23/dg42/77g38/ddg66/b3ffffffff7g50/ag47/affeg47/7fffff5ffffffffeg40/beffeg35/eg37/",
  "3g22/bg12/bg201/7g17/5g29/dg18/eg256/5g17/5g162/bfeg51/bg42/dffffdg48/7bg99/dfffffff7f",
  "fff3fff7g13/bffffdg179/dffffff7fffffffff7g13/dg36/bfff8g43/2fffeg23/cffffff7g129/deg18",
  "/3g21/5fffffffbg36/eg14/7f"]

/-- Packed bitset 61 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask61 : Nat := sunMask% [
  "g122/6g11/7ffbff6f7bffffffff7fbbg16/3g29/7effff3affffbfeffffeffffffefefffffefffa36ffff",
  "ffffag18/e7efffbfffffefeffeg26/6ffafbfffbfffffbg19/eeffbaaefag31/effffeg18/eeffeefffff",
  "ffbfffbff7f6bffffff6fffffffff6f2f6fffef6feg11/bbffffffafffff7fff7f6fef6g25/2f7fffffff3",
  "fffffffeeg16/aeffffaafffeffffffbg11/aag10/effffeg19/efffffbfffeg28/7g41/7fffff7g37/7f7",
  "f6eg20/eg41/effeg26/eg11/7fffffefffff7fffff6ffffffffbg35/bffeg26/eff6ffffffffbfffffeee",
  "fffeg10/7f3fffffbfff3g19/aeffff7fff3feffffeg18/efff7e2fff7fffff7ffffffaeeeg15/bffffbg1",
  "6/bbg10/bfbfffbbffeffeg23/eg11/bg20/7f7g31/33ff3fffffff7fff7g25/377f3bffffff7fff7g19/6",
  "fffffb7ff3g19/b3ff7f77ff7fefffeeg43/effeg11/eg32/affafffff7fffffeg26/bffffffff7fff7f6e",
  "ffefee6eg17/6ef6effffffff7ffbffffff36ef6fffffffefef6eg18/eeffeeg11/bg12/7f7fffff7f7f3f",
  "ffffbfff3g19/3fff7f3fff3g55/7f7fffff7fffff7fffff7f7g25/7fff7f7g33/7g27/6ffff7ffffef6ff",
  "eg10/7g14/7ff7fffff7g19/efffffffefffffff7fff7f6effeffeff6g11/7fffffef6g11/7fffffffffef",
  "6fffff7f7fef6eg34/7g123/7g11/7g17/7f7g11/7fffff7g29/7g13/7f7f6fefffffee7fffff7f6f2efff",
  "fbg23/aeff6fffffffeg29/6f7f7fffff3fffffefffefeeff7fefffffffff7ffffe6faag20/efefffffbbf",
  "fefeeg26/7fbbffffbb7f7fffffffff7fffffff7fffff7ffbg24/7bg40/7f7ffffffffbg31/77f7g20/7ff",
  "3f37ff3bg31/37f3bg114/7f7g41/7fffffffff7fff7f7fff7g31/7f7f7fffffff6ffffafffffeg12/eeff",
  "ffe2g23/2g10/7g23/7fffff77fffffbfffbg108/effffaffffff7g11/23fffbf2fffag18/aaffff3ffffb",
  "g29/eg12/"]

/-- Packed bitset 62 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask62 : Nat := sunMask% [
  "g137/bg34/7g29/7eg36/bg35/bg138/effeg37/bg22/bg12/7g35/3g35/bg17/bg12/bg297/bg65/eg34/",
  "7g31/beffff7fff7g29/7e3fffffffff7ffffffffeg16/bffffbg65/eg66/73g40/77g64/b3ffffffff7g5",
  "0/eg14/eg41/7g41/7g55/3g77/bg35/bg107/7fff7g107/7g107/7g41/7g155/7g17/7g65/6f3g29/bg41",
  "/7fffffffff7g11/eeffffeg41/eg78/bg25/bg40/7g66/7ffff3ffffbg31/7g172/7fffffffff7g31/7g2",
  "2/eg43/2g34/7fffff77g142/3g29/baffff7g47/"]

/-- Packed bitset 63 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask63 : Nat := sunMask% [
  "g134/7g67/7fffff7g19/efefffffffffa37g33/bg37/6g139/6fag29/efffff7fffffffefeg25/2f7ffff",
  "fff7g25/bg17/bg11/bbg41/bg186/eg29/eg17/efffff7fffff6g47/eg29/6g31/7g37/7g33/7f3fff7ff",
  "fff7fffffffeeeg51/bfffffffeg59/7f7g31/7bg14/7g25/3f7f7g62/bg59/effeg11/eg32/ag14/eg35/",
  "7g55/3g15/7g61/bg35/bg107/7g39/7g32/7g80/7fffffffffefffff7g41/efefffffffffef6g35/7g123",
  "/7g31/7g67/efffffef7fffff7f6f2g71/7f7f7fffff7g164/bg112/3g36/bg172/7fffff7g35/7fff7g62",
  "/eg34/7fffff7g131/7g11/ag29/aaffff7g47/"]

/-- Packed bitset 64 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask64 : Nat := sunMask% [
  "g142/7g59/7eg17/eg18/bg10/eg24/bg52/bg23/bbbg39/eg19/effeg35/7fbg22/bg18/7fff7g25/3fff",
  "ffffff7ffffffffeg16/bfffffbafffeffffffbg12/bg35/eg38/7g41/7g43/7fff6g132/bg65/eg17/eg1",
  "6/7g11/7g20/effff7fff7g29/7e3fffffffff7ffffffbfeg52/bg101/77g10/7fff7g25/77g44/7g20/3f",
  "fffffff7fffffeeg43/eg14/eg32/affeg11/eg35/7fffff6efffffffeg17/6ff6eg18/36ffeg11/7g23/e",
  "eg34/7fbfffffbfff7g25/bg190/eg28/7g41/7fffff6eg28/6g11/7g17/7f7g39/7g155/7g17/7g47/eg1",
  "7/ef3fffffbg65/7fffffffff7g36/bg29/bg42/7g28/bg24/7bg83/7g23/7ffff3fff7g32/7g118/7g53/",
  "7fffffffff7g31/7g11/7g10/eg19/3g23/ag10/7g23/7fffff77g123/eg18/3ffffff7fffeg18/bbg52/"]

/-- Packed bitset 65 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask65 : Nat := sunMask% [
  "g142/7g59/7fffffbfffffbg13/eg11/ag35/bg72/effffbeffag68/bg16/efffffffff6f2fffffeg15/bg",
  "23/eg25/2fffffffff3g25/bfffffbg11/bg12/bg74/7g307/eeg14/7f3fffffbfff7g20/effff7g33/7f2",
  "fffffffff7fffffffeeg38/bg11/bfbg69/7g31/7fff7g11/7g25/7g45/3g20/bg14/eg44/effeg11/eg32",
  "/affbg11/eg35/7g13/7g18/7ff7g19/3fff7g11/7g61/bfffffbfffbg25/bg81/7g25/7g72/7g44/7g35/",
  "7g35/eg23/eg203/7g11/7g55/efffffeeffffffff6feeg70/7fffffffff3g164/bg83/7g28/7g209/7fff",
  "7f7g35/7g36/efffff7g23/eg34/7fffff7g131/7g11/23g28/bbffff3g47/"]

/-- Packed bitset 66 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask66 : Nat := sunMask% [
  "eeeeef66666fe6666f6f666fffffffe6666fffffff666f6fefeeff6fe66f66666ffe666feeefefffffffff",
  "e66fffffff6e666f6e666feeeeefa2222fe6666fe2e2efa26eafa6222fffffffa223afa222ffee666fa262",
  "2ff666ffaeaaafffffffffa62fb2222faa222faa222fefefef332fafabafbfffffff232fafafafafffffff",
  "332f2f2f2fff6f6f6f272f2fff6f6fabag11/af2fabafaf2b2f2f3b3f3ffeeeefbaeaaffffffffaeaeffae",
  "ag14/baebafbafag15/efeffbaeaag10/aafffffffbaefaffaeaaffeeeefffffffff676fff666ff222aff6",
  "66fffffffff2f22ffaaafffefeeff22f2ffeeeeg15/aa2ff2222ffa222ffe666fffffff33f3ffffffff737",
  "fff3f33ff3733ffffffff333fffb33bff3bb7ff3333fff777ffbbbbg10/b3ff3377ff3b37ff3b3bffeeeff",
  "f22232f2f372f626f6f2223af26a72fffffffa2272ff623ff3ea76f22232ff6676fafabafffffffffaf3fa",
  "aabaf6e776f2a632ffeeeef33226f3f262f72736f322aaf76222fffffff36222f3222ff3a36afbaaaaff66",
  "6efbeeaag13/3f222f3a222g13/ae223f3f373f6e627f2e22bf6f667fffffff2e233faeafff6eff7faeaab",
  "ffe66ffaebfbfffffffffbf7f2ea23f6e223fae227fffffff3ff33fffffff7ff37f3ff3bfbffbbg13/3ff3",
  "ff3ff73f3ff33ffff77fbffbbg11/3f3ff33f3fff3f7ff77fffffffaaaaafaaaeafeaeaefaaaaafafaaaff",
  "fffffaaafafaaaaffaaaeafaafaafffeeefeefeefffffffffefefaaafafffffffaaaaaffeeeef3a2f2f322",
  "62f72626ff222af36a22fffffff32f32f3222ff3a262ff6766ff7666fbbaeefffffffffa22ffaaaaf3f322",
  "fff766feeeeef22a62fa2a66f6aef6f26a6af26a62fffffff23a62f2fb6ffaaa6ff22a62ff6ee6fafaeaff",
  "fffffffae2fffffff2aaf6fffffffefefef62f3ff73373fe2636fe263af6723ffffffff62232feaafffeaa",
  "faf62233fff676ffeabag19/6a27ff6a2f2fffffff33333f33f77ff3737f33b3bff7333fffffff37f33fff",
  "33ff3f373f77777ff7777fbbbfbfffffffffb33f33f33f3b333fbfbbbfeeeeeffbbbfffeeeefefefefafaa",
  "afaeaabfffffffaaaaffaaaaffafeeafaafaaffeeeefaaafafffffffffaaeg13/aaaabfffffff67f66feff",
  "66f6ff76feefeef66ff6fffffff66f66f67f6ff6ef66f66f76ffeffefeefeeg10/effffffff7ff77f6ef66",
  "feeefefffffff2fff2f626f6f222faf263f2fffffffaaafaf337fff3b3f3f33bf3ffe6f6fbbbg13/af333f",
  "3f3aaf6f6e6f6feeefef22276fa2372f72636fffffff262f2fffffff222f3f22f3ff2a272f2a332fff6f6f",
  "aaabafffffffffb32f22272fffffff2b232fefeeefa2232f33b73f726a6fb222af27222ffffffff2232faa",
  "eaffaaaeaf22362ff7777faaaaefffffffffb22f23622ffa222f2a2a2feeeeffffffff222f3f6262ef2226",
  "ffaffaafffffff22f22f2222ff2aa66ff2222ff666efaabaafffffffffafaf2af22fffffff2af22ffeefef",
  "262aaf262f2f666f6f262ag14/662aaf262affffffff262e2ff77f7faeaaafffffffffbb2f37ffff6e6e6f",
  "2efa2feeeeffa2227faf263fffffffa222bfee223g13/e222ffaa263fa2f23ff6667faaaabg10/23fa2223",
  "ffa223ffb223feeffffabf33faaf73feaf3ffaef3bfafff3g13/aafbffaaf7ffaaf33ffef77fabfbbg10/3",
  "3fffffffaff33faaf73g13/23662f63626fffffff27222fffffff7f222f2322ff6f666f23262ff76f6faba",
  "aefffffffffafaf63222fabaaaf2b222feeeeef6e766f67666f666f6f66e6ef67f66fffffff66666f6666f",
  "fefeeef66666ff66e6feeg12/e66f66666f6e666f6f6e6feeeeef2f662f266e6f66666f2666af26673ffff",
  "fffa6f62f26f6ff3e7f2f2667fff6666faeeeafffffffffe6af26663f2e762f7f773feeeeff23afffffb7f",
  "f62e2ff2aa2ff37f3ffffffff22a2ff2fa2ff6fe6ff22a2fff6e6ffaaaag10/afff22a2ff2bb2ff2aa2fff",
  "eeeffff22fff226fff2fefffaaafff722g10/2fffff22fffe66fff222fff666fffaag11/a2fff226fffa22",
  "fffa22ffffffff22f2ff226fff6262ffaefaffa66ag14/a26aff2a66ff2262fffeeeffaaeag10/e2ffabea",
  "ff3b73ff6fffff"]

/-- Packed bitset 67 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask67 : Nat := sunMask% [
  "eeeeef66666f66666f6f666fffffff66666fffffff666f6fefeeff6f666f66666ff6666feeefefffffffff",
  "e66fffffff6e666f6e666feeeeefa2222fe6666fe2626fa222afa6222fffffffa2232fa222ffee666fa222",
  "2ff666ffaaaaafffffffffa62fb2222faa222faa222fefefef332f2fabafbfffffff232fafafafafffffff",
  "332f2f2f2fff6f6f6f232f2ff76f6fabag11/af2fabafaf2b2f2f3b3f3ffeeeefbaeaaffffffffaeaefbae",
  "ag14/baebafbafag15/efeffbaeaag10/aafffffffbaefafbaeaaffeeeefffffffff276fff666ff222aff6",
  "66fffffffff2f22ffaaafffefeeff22f2ffeeeeg15/a22ff2222ffa222ffe666fffffff33f3ffffffff737",
  "fff3f33ff3733ffffffff333fff3333ff3b37ff3333fff777ffbbbbg10/b3ff3337ff3b37ff3b33ffeeeff",
  "f22232f2f372f626f6f2223af26232fffffff22232ff223ff3a276f22232ff6676fafabafffffffffaf3fa",
  "aabaf6e776f2a232ffeeeef33226f3f262f72736f3222af36222fffffff32222f3222ff3a362fbaaaaff66",
  "66fbaaaag13/3f222f3a222g13/2e223f3f373f6e627f2e22bf6f667fffffff2e233faeafff6eff7faeaab",
  "ffe667faebfbfffffffffbf7f2e223f2e223f2e227fffffff3ff33fffffff7ff37f3ff3bfbffbbg13/3ff3",
  "ff3ff73f3ff33ffff77fbffbbg11/3f3ff33f3fff3f7ff77fffffffaaaaafaaaeafeaeaefaaaaafafaaaff",
  "fffffaaafafaaaaffaaaeafaafaafffeeefeefeefffffffffefefaaafafffffffaaaaaffeeeef322f2f322",
  "62f72626ff222af36222fffffff32f32f3222ff3a262f76766ff7666fbbaeefffffffffa22fbaaaaf3b322",
  "f7f766feeeeef22a62f22a66f62ef6f22a6af26a62fffffff23a62f2fb6ff2aa6ff22a62ff6e66fafaeaff",
  "fffffffa62fffffff2aaf6fffffffefefef62f3ff73373f62636f6223af6723ffffffff62232feaafffeaa",
  "faf62233fff676ffaabag19/6a27ff6a2f2fffffff33333f33f77f73737f3333bf37333fffffff33f33fff",
  "33ff3f373f77777ff7777fbbbfbfffffffffb33f33f33f3b333fbfbbbfeeeeeffbbbfffeeeefefefefafaa",
  "afaeaabfffffffaaaaffaaaaffafaeafaafaaffeeeefaaafafffffffffaaeg13/aaaabfffffff67f66f6ff",
  "66f6ff76feefeef66ff6fffffff66f66f67f6ff6ef66f66f76ffeffefeefeeg10/6ffffffff7ff77f6ef66",
  "feeefefffffff2fff2f626f6f222faf263f2fffffffaaafaf333fff3b3f3f333f3ff66f6fbbbg13/af333f",
  "3f3a2f6f6e6f6feeefef22236f22372f72636fffffff262f2fffffff222f3f22f3ff2a272f22332fff676f",
  "aaabafffffffffb32f22272fffffff2b232fefeeef22232f33373f72626f3222af27222ffffffff2232faa",
  "aaffaaaeaf22322ff7777faaaaefffffffffb22f23222ffa222f2a222feeeeffffffff222f3f62626f2222",
  "ffaffaafffffff22f22f2222ff2a266ff2222ff6666faabaafffffffffafaf22f22fffffff2af22ffeefef",
  "262a2f262f2f666f6f262ag14/262a2f262affffffff262a2ff77f7faeaaafffffffffbb2f37ffff6e6e6f",
  "2efa2feeeeffa2227faf263fffffffa222bfa6223g13/a222ffaa263fa2f23ff6667faaaabg10/23fa2223",
  "ffa223ffb223feeffffabf33faaf73feaf37faaf3bfaff33g13/aafbffaaf7ffaaf33ffef77fabfbbg10/3",
  "3fffffffaff33faaf73g13/23262f63626fffffff27222fffffff3f222f2322ff6f666f23262ff76f6faba",
  "aefffffffffafaf23222fabaaaf2b222feeeeef66766f67666f666f6f6666ef67f66fffffff66666f6666f",
  "fefeeef66666ff6666feeg12/e66f66666f6e666f6f666feeeeef2f662f26666f66666f2666af26673ffff",
  "fff26f62f26f6ff3e7f2f2667fff6666faeeeafffffffffe62f26663f2e762f3f773feeeeff23afffffb7f",
  "f62e2ff22a2ff37f3ffffffff22a2ff2fa2ff6fe6ff22a2fff6e6ffaaaag10/afff22a2ff2bb2ff2aa2fff",
  "eeeffff22fff226fff2f2fffaaafff722g10/2fffff22fffe66fff222fff666fffaag11/a2fff226fffa22",
  "fffa22ffffffff22f2ff226fff6262ffaafaff2662g14/2262ff2a66ff2262fffeeeffaaeag10/e2ffabea",
  "ff3b73ff6fffff"]

/-- Packed bitset 68 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask68 : Nat := sunMask% [
  "feefeffffffffe6fefff6f6g37/7f7fffff6f6g31/7fff7fffffefffffffff7feff3efefb37fbg13/b3afa",
  "g13/bf7ffff76g17/bfffff6f6fbb2f6fbbbf3fffefef7f7fefffefffffffff3f3g15/b32g15/3f3fffff7",
  "f7g26/b2f6f7bff7ffeeg16/bfffffbg17/aefag41/afffffffbfefafffffffffefefffffffff6fefff6f6",
  "g23/3g15/3fffffefeg15/afafff7f7g11/7ffffffff7g11/77fffff3g16/bbg17/7ffff77g28/b3fffffb",
  "g117/777f6f7f7ffff77f7g45/efeg21/6f6f7e6f6g14/effff7fffffff6fff7f7g15/beag15/bfbfffff6",
  "g21/7eefffffffffbfbfffffffff7fff7g11/7fbfffbg31/3g29/7fffff3fff7f7fff7ffffffffeefeffff",
  "ffffaefefbbbfbg13/baafag13/bfffffffefeg15/efefffefefffffffbbffbfffffffff7f7f7f7ffff37f",
  "7g19/bbffbg15/7ffff77f7g25/3f3f3fffff7ffeeg10/eefffffffff77g16/b3bfbg39/afbfffffff3aag",
  "31/6g20/bff6g23/eg26/bfffffbff7ffffffff77f7g31/b7ff3g13/7f7ffff7ff7g15/bfbfffff7ffffff",
  "fbfbfbg115/77g52/7g35/7fff7f7fff7fffffeg11/eg25/bbffag13/bfffffffff6g17/afffff7fbbffff",
  "ffff7fffefff776f6fffffeff37f6g19/b32g15/3fffffff6f6g21/efefffffff3bbf3fffefffffffff7ff",
  "ffff27fffb37g33/3f7g29/6ffffb6fff3bg18/7ffffbffff3b3g15/bbff3g15/bg23/bfbf7fff7g19/767",
  "ffffeefeff67f6f373g16/6ffag20/77f7g15/bfbfffffff7f6f6f3fff3ffeffffffef7fff6g10/77g41/6",
  "f7g26/e6f7fffff7ffeg11/efffffag83/bg23/befeg21/ag15/3fbg23/afbf7feffffbafaffbbf3g110/e",
  "efff7f6f6f7fefeffe6fff77g20/6g13/7f7ffff76g21/7e6ffffe7f6fffff7ffeefffffeg10/eefffbfbg",
  "15/baag23/eg17/affffeefffbbbg28/bfffffbbg17/3g17/3fffff7g17/bfffff7ffffb3g15/76ffff7e6",
  "fffffffffbg35/3f7fffffeg23/efff3f7fffffffff"]

/-- Packed bitset 69 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask69 : Nat := sunMask% [
  "g22/6g83/7g15/7ffff7efffbg17/b3g42/bfffff6fffbb6ffffbffffffefefffffffffefffffffffbfbg1",
  "5/bbg54/efeffbfffffeeg40/bffbg41/ag23/efffffffff7fffff7f6g23/3g39/bfag17/7ffffffff7g12",
  "/7g22/bg53/bffffffbg117/777f7f7g85/efeg121/7fff7g11/7g73/bfff7g123/7f7f7f7fffff7f7g23/",
  "bg85/77g17/3ffbg49/bag32/6g80/bff7fffffffff7f7g31/b7ff3g41/bfffff7g11/bg115/77g92/7g11",
  "/eg83/eg17/7fffffff7f6g34/7g62/7fffefffffffff7ffffff77g101/7fffffffffbb3g15/bbff7g39/b",
  "fbfffff7g19/7f7fffffefffff7f6g23/bg39/bfbfffffffff6f6fffff3ffeffffffefffff7g10/77g71/6",
  "fffffff7g14/efffffeg83/bg24/efeg65/bf7feffffbefag116/eefffff6f7ffffffffeg26/7g45/6ffff",
  "e7f7fffff7g241/bg83/"]

/-- Packed bitset 70 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask70 : Nat := sunMask% [
  "g20/6g101/7g28/7eg22/76g23/6fffffeg19/efffefffffffffbfbg15/bfag52/befeffbg23/bg23/eefe",
  "g49/bfefbg21/7g31/7g39/bfefff7f7g20/7g11/77fffff3g16/bbg22/77g28/bg137/77f7g47/eg21/6f",
  "6g20/eg18/7g16/eeg23/7g23/eg25/7g11/7g73/bg131/7f7fffff7f7g23/bg21/7f7g61/77g60/bfffff",
  "ffffbaeg31/7g20/bff6g23/eg26/bfffffbg12/7f7g31/b7ff3g20/7ff7g17/bfffff7g127/77g146/eg2",
  "3/eg17/efffff7g20/76fffffffeffbg23/33g23/7f6g21/efeffffffffbg16/7ffffff77g81/7g19/7fff",
  "ffffffbbg16/bbff3g47/7g20/effffffefeffeffffbfbg16/effag39/bfbfffffffffefefbg13/efffff6",
  "g10/77g41/eg28/eeg112/bg24/eg23/eg45/7fefffffefeg123/6f6fffffffff6g25/eg20/76g23/7g237",
  "/7effff7f7g53/eg27/bg11/"]

/-- Packed bitset 71 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask71 : Nat := sunMask% [
  "g13/e6fffff6g47/6g33/7g21/efffffefbf7g15/bfbfbg21/6g17/bfffff6f6fbf2feffbbf3g15/efffff",
  "ffffbf3g15/bfbg25/7g27/2f6ffbff7g123/6fefff6f6g23/3g39/ag19/7ffffffff7g36/bg53/bfffffb",
  "g209/efeg27/6g23/bg23/6g23/eg11/bfffffffff7g15/7g73/3fff7f7fff7ffffffffeffeg35/bg21/ef",
  "eg15/efffffefeg25/7f7ffff77f7g19/bfffbg23/7g25/3f3f3g32/7g20/bg83/eg47/eg32/bff7g11/7g",
  "31/bg27/7g23/7fffffffbg119/77g92/7g77/eg35/7fffffff7fef7g57/7f6g31/7fff7g123/7ffffffff",
  "fbbg16/bfff3g39/bfffffff7g19/7fffffffefffff7f6f3f7g69/7f6f6fbfff3g441/ef7fffffffff6g47",
  "/6g23/6fffffff7fffff7g134/bbg17/3g23/7g29/3g21/7g11/bg83/"]

/-- Packed bitset 72 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask72 : Nat := sunMask% [
  "g14/6fffff6g47/6g58/bffffff7g17/afeg21/6g23/7f7fff6ffffbbfffffffff7f7fefffefffffffffbf",
  "3g15/bf2g23/7f7g27/6f6f7g24/bg134/3g41/ag26/7g11/77g23/bg53/7fffffbg130/77g73/7g20/eg1",
  "8/7g17/ag23/7g35/bfffffffff7fff7g13/bg71/3fff7g127/7f7g27/bfffbg23/7g27/7f3g32/7g152/e",
  "g32/bg12/7f7g31/bg27/7g23/7fffffffbfbg117/77g88/7fff7g49/bfffbg23/7g17/bfffff7fbg17/77",
  "6f6g33/6g23/6f6g49/7ffffff37fffbg67/7fffff6fff3bg18/7fffffffff3bg16/bfff3g39/bfff7fff7",
  "g27/efffffffffbfbg61/bfffffffffefefbg132/bg107/bg68/bg135/ef6fffffffff6ffff7g42/6g23/7",
  "fffffff6g15/eg17/bg17/ag41/ag46/bbg41/7g45/76ffff7g11/bg71/3g11/"]

/-- Packed bitset 73 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask73 : Nat := sunMask% [
  "ffffffefeefff7f7ffff66g46/66g32/ef6eg21/ag22/e223eg20/666ffbeaeg14/b33f3faaeeffaae2fff",
  "fffff7fffffbfafffffffffbf3fbg15/2fff6feg17/6f6fbfeg22/befaf3g13/eefffffffffbeafffffbg1",
  "5/eefeg20/efeffbeeaag10/affffffffbaffbffffeg16/7ffffffeg24/3ffefeg15/efeeg15/baaff33f3",
  "ffffbffff7efffffffff7g11/37g22/33ffff7g17/777ffffbg16/3fffffbffffff3bg129/777g21/6666f",
  "fee6g15/ef7eg21/7f7g20/efeg16/bg16/ea7g23/7fffebg11/bfffffbffffefefffeb6g12/7g10/3ffff",
  "fbg20/7ff7g20/bffbg14/bfffffbg131/3f6fffffefffffffbg17/bf7feg17/7f7g15/efbfffffbfffffb",
  "fff7fffffffffeeeeffe3aefffaeg27/eg19/efefffeeag10/eeg32/b37g27/b333g50/bfffffb3fffffff",
  "ff7fff7f3ff7fff377ff3bb7bg14/7f73ffff7g15/7f77fffbfbfffffffffb7bfbbffbffbffbfffbg117/7",
  "7g35/7f77f77f7g68/3g11/3bffbg14/bffbff7g22/bg15/bf33ff3fbbffff7g11/e67f7febbffffag24/2",
  "f3f77g18/6f6fffafag14/33fffffffff6b6fffffffffe6ffff33f7fff37bffbbfbg15/afbffeg23/bg14/",
  "3ff3f7fffffffff2a7ag14/3b2fffff73ff3bf7g14/eaf63f7g19/66ffbebabfffffffffafff3fff3g19/e",
  "efeffefaffffeffffbfbg15/eeeeefeeeeg20/beafafffffffffbfffbffffffeeeefaefeffffffffefefff",
  "af6g10/b7g21/e7eg16/76fffbfeg15/bffffffbeg28/bf7ffbff3bg19/eeg17/ef77fffffbg10/3ffffff",
  "ffaffbbfbag16/77f7fff77g23/77g178/6f7ff7ffffff67ffff77bg14/6f7ag20/66ffffeefeg11/bfff7",
  "f3g10/7ffffffff77eg17/bbg22/e6g15/7f7fffeaag10/afff73fffffbfbg21/7a6fff6feffffbbg22/e6",
  "g15/666fffeag11/aaffffbg10/eaaffffffff66feff237ffff26affbffbg20/efeeg15/eeefffffbg11/b",
  "ffbbffffbbfbffffffff"]

/-- Packed bitset 74 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask74 : Nat := sunMask% [
  "g13/7g137/7g47/7g28/bfafffffffffbg19/afffffeg21/bfeg22/befefbg13/eg10/bg23/eefeg25/bee",
  "fag19/bfffbg53/7g41/efffff7g32/7g23/bbffff7g24/bg16/7fffffbg233/eg35/eeg28/eg44/7g37/7",
  "g47/bg131/3feg13/bg17/bf7g21/7g15/efbg26/eeffff7ag59/eg76/bg53/bg20/7f3g11/3bg17/7ff7g",
  "23/7g151/77g40/77g70/bg11/bbg17/bffbg25/bg15/bff7ff7fbbg17/6ff7ffffffffag24/affff7g20/",
  "6fffafag26/bg16/37fffff3ffffbg65/7g11/3bg16/bfag28/affbg25/bebfbg17/7g20/effffffaffffe",
  "ffffbg18/effeffeeg21/beafafffffffffbg10/eefeg15/efffffeg59/eg57/bg24/eg46/bfffffbbg228",
  "/ef7g32/6ffeg183/affffeg53/ebg11/ag27/76ffff3g83/bg11/"]

/-- Packed bitset 75 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask75 : Nat := sunMask% [
  "g228/bfafffffffffbg19/afffffeg21/bfeg27/bg26/bfffffbg16/efeg27/ebg83/eg35/eg64/bg29/bg",
  "293/eg73/7g37/7ff7g23/bg14/bg247/ag59/efbg45/b7g29/3g86/bg236/7fffff7g68/bg11/bg21/bg2",
  "5/bg21/3g23/7fffbg29/ag29/ag17/bg27/3ff7g29/bg41/bff3g11/3ffbg14/bfeg30/6bg25/bffabg13",
  "/bfff3g27/ag29/efffffeeg22/afafffffffffbg35/eg35/eg23/eg120/bg466/a6g34/e6g22/ag11/aaf",
  "fffbg12/bffffffff7fffff3g14/bg22/eeg23/bg11/bg20/"]

/-- Packed bitset 76 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask76 : Nat := sunMask% [
  "g13/7ffffff6g47/6g33/ef6g22/bg24/afeg21/6g22/77f7fffeffffbefffffffff7fffffbfafffffffff",
  "bf3fbg15/2fff6feg17/7f7g27/efaf7g13/eg10/bg134/3g23/eg17/afffff7g20/7g11/77g23/bg23/7g",
  "22/7g12/7g161/eg64/eg36/ag59/bg13/7g85/bg240/3ag53/efeg17/eg32/bbg31/7g56/bbg49/bg57/b",
  "g117/77g40/7g71/bg11/bbg20/bg41/bff7ff7fbg18/efffffbbffffbg24/ag58/befffffffffe6ffff33",
  "fffff37fffbbg22/eg43/7fffffffff2a7g15/3b3fffff7fff3bg20/3f7g41/7fff7g19/efffffefag11/b",
  "g21/efeg35/bg11/efefeeg160/eg47/effffffeg228/ef7ff7ffffff6fffff7fbg17/bg21/6g23/7g23/e",
  "g17/bg59/ag40/7ffffffbg41/6g45/66ffff237fffffffffbg43/eg27/bg11/"]

/-- Packed bitset 77 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask77 : Nat := sunMask% [
  "g68/eg33/efeg47/bg29/bg16/7g11/bg10/7fffffbfafffffffffbfffbg15/bfff7feg17/ef6g31/3g24/",
  "bg53/eeg79/7g47/7g57/bg29/bg16/7g276/ag41/bg17/bg13/7g326/3afffffeg47/efefffffbg44/bbg",
  "89/bg226/7g125/bg20/bg41/bff7ff7g26/bbffffbg26/bg27/afag26/beg10/7ffff33g76/7g11/2bg17",
  "/beg10/bg20/bg21/efffffffbg17/7g25/efag35/eg23/efafffffffffbg33/bfeg35/eg17/efffffeg61",
  "/bg47/bg267/eg47/eg45/77g42/eg39/77g84/efffffag29/afffffffff77ffff3ffffffbeg29/eg17/eg",
  "39/"]

/-- Packed bitset 78 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask78 : Nat := sunMask% [
  "g12/ee6fefff6feg19/efefeg21/6feg25/6f6feffe6g17/efefffffffff6g17/2fafffffffff6f7ffffff",
  "fffeg23/6f6fff2fffff2fffffffff776fefefefffffffff2f2g27/6f6f6f37bfffff6f6g19/efffefff2f",
  "2ffbg26/effeeg76/beg17/6fefff6f6fff2g19/2g11/efffffffffefeg23/efff7fffff6g10/7g11/77ff",
  "fbg17/bfbfffffffff3bbfff77g28/7f7fffbf3fffff3g13/6g11/6fffbg17/bf6fffffffffbf6g11/eg23",
  "/efffff6g26/77f7fffeg65/ef6fffefeg14/e6fffff7fffff6ffffe6g17/2g17/bfffff6g22/eefffff6f",
  "ffff2fffffffff7g15/7f3g33/3f7g33/7f3fff3g13/eeffeg11/eg19/bfafafffffffbbbfbfbbffffffef",
  "eg19/eeefeffffffffag16/7f7ffff77f7g19/bfffbfffffff7bbf3ff7ffffffff7g25/3f3f3fff7g16/ef",
  "feffffffff6g20/affffffffbfffff7ffffffffeg44/eg12/efefffeg17/ag10/aafbffbffffffefeg27/a",
  "ffffaag11/7f7f7g33/3fffffff3f3f7f77ffffff7f7g23/7g26/eefffffefefefeg15/efeg58/eeffffff",
  "fff77g14/7g31/7fffff77g34/7fff7g32/3g16/bfbfbg13/b3bfffffff7g23/7fbfbg15/7fff6g35/7fff",
  "ffff7fff6g11/6g44/77f7f7ffffff77f7fb27g27/aaffbf33bg29/7f7fff3ffffa3g15/7ffffff77fff3g",
  "17/bfff3fffffff7fff7ff3bg40/bg10/ef7fefee6fffff7f6fee6g41/7f7g27/6f6g61/bfbfffbg37/bff",
  "fffbfffffffffeg18/eg70/eg55/7fffffffff7f7fff73g34/bg125/7fef6f7fffffff6fffffeg19/affff",
  "fff3f7f3f3fffffff6f7g21/6fff3fff2fff7g10/7eg10/7efffeeag15/efafffffffffefeg33/7fffff7f",
  "bg28/7fffffbbg29/7ffff7ffffff7g29/3ffffb7fffffffff66ffff6eg10/aeg28/aaffff3g35/3g11/"]

/-- Packed bitset 79 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask79 : Nat := sunMask% [
  "g12/ee6fefff6feg45/6feg63/6g19/bg11/7g35/7fff6g16/7ffefefefffffffffaf6g31/7fbfffffffff",
  "7g27/6f2ffbg29/eeg97/efffff6fffeg19/bg11/efffffffffefeg61/bg17/bg11/bbg186/eg71/efeg14",
  "/eg12/6ffffeg42/6g22/eeg21/7g15/7fbg35/7g35/3fff7g13/eg39/bfffffffbfffbfbfffffffeg23/e",
  "g27/7f7ffff77f7g19/bfffbfffffff7bff3g11/7g25/3f7f3g32/eg29/bg14/eg44/eg14/eg32/affbg11",
  "/eg47/7f7g41/3fff7f7fffffff7f7g151/7g15/7g31/7fffff7g39/7g32/7g44/7g23/7g23/eg47/eg11/",
  "eg157/7g11/3g17/bfff3fffffff7fff7g44/bg10/efffffeeefffff7f6feeeg41/7g29/6f6g121/eg18/e",
  "g70/eg65/7fffff7g161/7fef6f7fffffff6fffffeg27/7fff7f7g31/6fff7fff6g14/7g11/7ffffeg29/e",
  "g35/7fffff7g36/bg94/6eg10/aeg28/aaffff3g47/"]

/-- Packed bitset 80 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask80 : Nat := sunMask% [
  "g12/ef6fffff6g47/6g34/eeg29/6g17/afefffffffff7f7fffffffffeg23/7f7fff2fffffafffffffff77",
  "7fffffefffffffff2f2g29/7f7f3fbfffff6f6g27/2f2g32/eg78/eg19/eg29/bg23/eg44/7g11/77g21/b",
  "fbfffffffff3bbg33/7fffffbf3fffffbg130/77fffffeg67/7g20/eg17/e6g17/ag17/bfffff6g35/afff",
  "ffffff7g51/3f7g35/3fff7g239/effffffff6g20/bffffffffbg14/eg63/eg17/ag10/bbfbg44/bag13/7",
  "f7g33/3g11/7f7fffffffff7g151/77g46/7g41/7fff7g32/3g16/bfffbg13/bfffffffff7g23/7fbg81/e",
  "g61/bag28/bfffffbg42/ag16/7fffffff7fff3g17/bfff3fffffff7fff7fffbg51/efffffef6fffff7fff",
  "ee6g71/ef6g121/eg18/eg70/eg55/7fffffffff7f7fff7g35/bg127/ef7f7fffffff6fffffeg27/7fff7f",
  "7fffffff6g23/7fff7fff6g15/eg15/efag15/efag53/bg34/bbg29/7g11/7g29/bg15/66ffff6g11/aeg2",
  "8/bbffff3g35/3g11/"]

/-- Packed bitset 81 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask81 : Nat := sunMask% [
  "g134/7g17/7fbg11/7g39/7g15/77ffefeg13/7g27/7fff7f3fffffff7f6g27/7fag32/eg77/bg20/effff",
  "f6fff7g19/bg11/eg11/eg79/bg11/bbg62/7g11/7g104/77f7g92/effffff7fffff7ffffeg42/7g22/eff",
  "ffff7g15/7g15/7g37/7g33/7f3g17/eeg38/bffffffffbffbfbg180/eg29/bg14/eg44/eg47/affbg59/7",
  "f7g41/3fff7f7fffffff7f7g59/eg91/7g15/7g37/7g72/3g20/bg13/bfffffffff7g23/7fbg21/eg47/eg",
  "169/7ffffff77g21/bfff3fffffff7fff7g44/bg10/efffffee7fffff7feffeg42/7g31/eg277/7fffff7g",
  "161/7fff7g43/7fff7f7g35/7g18/7g17/eg28/eg35/7fffff7g36/bg88/77ffff6eg40/aaffff3g35/3g1",
  "1/"]

/-- Packed bitset 82 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask82 : Nat := sunMask% [
  "g20/6eg39/77fffff6eg32/ee6eg27/7feeg15/2beffffeffff7f7fff6g11/aaag14/77g10/baaffffffff",
  "7fffffbfafbfffffffafffag19/7fefffffff7fb7afffffef6fbg23/afaf3f3fbg11/eg16/efbg45/eefag",
  "28/bg23/eg24/3ffffeg17/eeg44/7g11/77g23/bfffff7fff3bbg11/7fffffbg15/777fffbfbfff7f7g11",
  "/6f7fffffefffeffffffbag15/2f6fff6fffffbf7fff6g37/6g26/77fff33ffag19/7f6eff3b3fbfbafeff",
  "ffffffbeefag17/7fbfbf3g14/efeg15/efebg15/afbg14/ebfffffefffffbg23/af7fffbeffffffff7fff",
  "7g47/3f7ffbffffffffbffbbg19/3fff3g236/3aeefffeg23/afaffffffffbbffff3aeffffeeefffeebg44",
  "/b3fbfff7ffffafbg16/7fffffeffffbbfbffffbffffff7g27/affffa2g49/bg11/bg17/bg145/77ff7g37",
  "/7fffff7g41/7fff7g19/bfffbfffffffb3g20/bg13/b3ffffffff7fbg18/7ff7fbg17/eeffffabffag29/",
  "bfffffffbbffffbefbffffffffbfffag25/eg11/e6ffff33bffff77effb2fag16/bffffffeffbfffff373g",
  "10/ebag22/bfff2a3ag14/abbfbfff7fff2bg16/efff2f7f7fffffff7ffa3bffffffffbfbfag13/7fff7ff",
  "fffff6eg10/efffffefafefffefffeefeg22/eeg22/eeag21/efefeefeg14/bfbg39/bbbg15/bfbbg22/bg",
  "34/efbbg34/bffffff7ffffbg20/efff3g231/ef7f3f7fffff6g37/3f3f6fffff6fffbeefag15/7f7f3fff",
  "2g13/67eg15/eg19/aaffffeeg22/bbg14/77ffff6g30/7fefffbfag22/7fffff7ffffffaffff6effffag2",
  "3/afffff6effffffff66fefff36fffff6effaefeg26/3b7fff3f6effffeeffffeag20/3g11/"]

/-- Packed bitset 83 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask83 : Nat := sunMask% [
  "g20/6g47/6g34/e6g47/afeg45/7g11/efffffffff7fffffbfafbfffffffag23/7feg17/ef6g27/ef3f3g3",
  "0/eg128/3g23/eg44/7g36/bg45/77g10/7f7g130/77g27/7f6g43/7fffff7g32/eg18/ag23/eg35/bg13/",
  "7g85/3fff7g236/3ffeg53/eg50/bbfbg86/abg49/bg175/77g40/7g47/7fff7g32/bg20/bg23/7g20/7ff",
  "7g25/eg102/7ffff33fffff77fffbag76/3a7g15/bbbfbfffffff3g21/3f7f7g39/7fff7g25/efafefffff",
  "ffeeg72/efeg140/eg44/7g25/efff7g233/7fffffffff6g47/6g23/7g39/eg19/bg82/7fffffbg24/7g17",
  "/6g35/6fffffffff77fffff3g10/aeg70/3g11/"]

/-- Packed bitset 84 in the quad geo3r10neg z certificate. -/
noncomputable def certificateQuadGeo3R10NegZMask84 : Nat := sunMask% [
  "g20/eg47/eg33/efeg47/bg29/bg16/7g11/bg10/7fffffbfafbfffffffbfffbg19/7feg17/ef6g31/3fbg",
  "76/eeg79/3g105/bg29/bg15/7g11/7g137/bbffbg21/eg25/bg75/ag23/efffffbg29/bg13/7g326/3afe",
  "fffeg47/efefffffbg44/bbfbffffffffbg77/bbg49/bg29/bg146/7g116/bffffffffbg20/bg73/ebffag",
  "29/bg29/eg25/eg17/3g11/bg77/2g17/abffbfffffff3bg20/2f7g27/ag13/7fff7g25/efafeg33/eg23/",
  "efag43/bg123/bg409/77g36/bfffffeg23/bg15/77g41/bg42/efffffag29/efffffffff77g12/efffbg4",
  "3/eg39/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R10NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R10NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R10NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R10NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R10NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R10NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R10NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R10NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R10NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R10NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R10NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R10NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R10NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R10NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R10NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R10NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R10NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R10NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R10NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R10NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R10NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R10NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R10NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R10NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R10NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R10NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R10NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R10NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R10NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R10NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R10NegZMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R10NegZMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R10NegZMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R10NegZMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R10NegZMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R10NegZMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R10NegZMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R10NegZMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R10NegZMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R10NegZMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R10NegZMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R10NegZMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R10NegZMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R10NegZMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R10NegZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R10NegZMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R10NegZMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R10NegZMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R10NegZMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R10NegZMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R10NegZMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R10NegZMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R10NegZMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R10NegZMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R10NegZMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R10NegZMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R10NegZMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R10NegZMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R10NegZMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R10NegZMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R10NegZMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R10NegZMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R10NegZMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R10NegZMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R10NegZMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R10NegZMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R10NegZMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R10NegZMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R10NegZMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R10NegZMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R10NegZMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R10NegZMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R10NegZMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R10NegZMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R10NegZMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R10NegZMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R10NegZMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R10NegZMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R10NegZMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R10NegZMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R10NegZMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R10NegZMask81
private noncomputable def m79 : Nat := (sunMask% ["g3240/"])
private noncomputable def m80 : Nat := certificateQuadGeo3R10NegZMask82
private noncomputable def m81 : Nat := certificateQuadGeo3R10NegZMask83
private noncomputable def m82 : Nat := certificateQuadGeo3R10NegZMask84
private noncomputable def m83 : Nat := (sunMask% ["g3240/"])
private noncomputable def m84 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [28273, 79167, 47078, 92301, 217011, 38691, 39155, 8145, 25457, 140, 39170, 27313, 141165,
    109765, 45709, 25794, 277969, 277654, 74586, 203176, 168026, 8370, 95481, 8394, 76715, 25481,
    70131, 203218, 59160, 36381, 8464, 59179, 240403, 224071, 31882, 33273, 28508, 36546, 249739,
    269029, 8810, 74724, 70246, 277987, 108736, 163143, 211152, 198559, 108764, 171830, 118547,
    39432, 288305, 245806, 20811, 79829, 1333, 27589, 208097, 36492, 122320, 203341, 9546, 145385,
    102356, 9097, 32768, 142844, 85336, 1433, 91340, 76972, 100731, 94601, 173770, 59682, 59572,
    154805, 184478, 39559, 110189, 59904, 21029, 39645, 135318, 196329, 145321, 21442, 122289,
    145438, 221559, 136584, 180759, 9868, 178974, 243903, 145695, 143037, 271057, 59886, 228244,
    60203, 120320, 276699, 75886, 1170, 168036, 180359, 171855, 60187, 71046, 103086, 8951, 70823,
    240113, 70604, 36735, 102847, 91358, 151229, 145078, 77829, 28784, 52429, 38867, 120461,
    150990, 266627, 240196, 141300, 301025, 269258, 274193, 124033, 21870, 137083, 216323, 50947,
    116868, 40510, 247993, 48836, 172313, 180443, 240253, 70641, 83406, 175222, 75169, 84921,
    3201, 40460, 198896, 102782, 86173, 156871, 131183, 110451, 138272, 204976, 204992, 157900,
    277426, 75289, 93590, 154884, 141373, 1792, 36214, 196413, 2148, 146855, 189207, 156746,
    30096, 243988, 151492, 119106, 61483, 217514, 179073, 167187, 232113, 157866, 100329, 79402,
    47679, 169055, 101721, 184076, 37331, 45905, 123967, 36903, 116202, 224449, 95341, 136769,
    222421, 100790, 11979, 86422, 124903, 212148, 240282, 175351, 211406, 182332, 284811, 124795,
    32557, 246134, 12588, 136365, 139025, 112477, 256293, 147686, 22207, 173791, 60715, 104618,
    3260, 104188, 291299, 77910, 206025, 40025, 93571, 77452, 118580, 83497, 53278, 33797, 237518,
    11065, 120092, 241262, 152002, 33350, 152068, 166538, 237524, 48829, 111251, 185091, 46096,
    62032, 124262, 120709, 131606, 23338, 138575, 108638, 23408, 172065, 181534, 185874, 245451,
    131653, 32954, 230705, 253537, 235066, 11471, 158369, 299017, 224669, 286374, 96531, 244767,
    105226, 13353, 13374, 163706, 152310, 13947, 103452, 21987, 117358, 295219, 138993, 232517,
    111132, 4388, 229462, 12481, 37658, 242081, 143096, 130006, 63933, 253564, 244033, 79714,
    155326, 128476, 152544, 86687, 156523, 249831, 188381, 254096, 184613, 87362, 34410, 46262,
    172165, 77900, 11698, 10334, 171983, 163496, 247968, 96307, 146967, 172357, 179248, 62116,
    235043, 54816, 117002, 212609, 119195, 265396, 41299, 72067, 242151, 41728, 248711, 55095,
    23463, 167326, 40269, 229417, 55286, 62370, 259084, 4089, 199281, 30518, 123652, 4221, 236184,
    199313, 205821, 78226, 111807, 32990, 37665, 138790, 172623, 152571, 96787, 253829, 93516,
    163775, 116728, 174005, 13615, 122213, 55543, 146562, 132028, 37179, 100626, 154960, 86048,
    228420, 278032, 3788, 37036, 211391, 2654, 2664, 131861, 138940, 2677, 87030, 81038, 152270,
    243927, 145023, 51026, 83789, 185421, 83293, 223468, 63536, 4416, 141673, 12793, 41807, 83908,
    63035, 252551, 158865, 103556, 124992, 23752, 319347, 191507, 199976, 175888, 244074, 219766,
    269454, 184643, 214724, 327170, 307714, 182387, 159216, 159266, 290847, 64627, 176091, 327186,
    290541, 191598, 284305, 293107, 147759, 263900, 179404, 319490, 103659, 176128, 159396,
    159496, 314313, 321229, 269100, 207496, 296519, 106067, 98344, 257076, 318156, 314396, 42241,
    137511, 148021, 289944, 196505, 166966, 310214, 274548, 290930, 327836]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [301931, 193994, 184666, 316914, 148296, 159828, 15039, 109394, 301764, 296153, 112736, 198183,
    242644, 225922, 310494, 223744, 222256, 323948, 254655, 252656, 125695, 15570, 242750, 283698,
    281868, 196605, 125712, 139906, 180714, 42842, 236516, 222777, 269728, 269759, 43029, 81489,
    233430, 250481, 196959, 258952, 130920, 295639, 43494, 51519, 177154, 37981, 28055, 300865,
    126125, 153165, 274979, 295334, 322028, 220517, 321600, 311078, 201278, 286174, 226334,
    250740, 16129, 135802, 325893, 291335, 292159, 261323, 324304, 177312, 295365, 160716, 266121,
    201476, 278504, 177366, 78673, 136146, 31199, 279439, 56933, 133864, 272919, 269936, 288631,
    250972, 215385, 31254, 284466, 174494, 252239, 134091, 275221, 265906, 270162, 229026, 252330,
    275275, 161408, 7393, 7443, 137883, 205604, 317697, 233966, 243151, 280286, 305097, 189589,
    223277, 189609, 75734, 24684, 236028, 313805, 285671, 264757, 223885, 301085, 210244, 90075,
    223320, 171076, 187887, 90162, 142116, 281218, 90194, 57858, 281437, 278771, 277467, 306507,
    156055, 156066, 270516, 321898, 74116, 308385, 171228, 92970, 316022, 262730, 162063, 171296,
    79543, 303530, 18148, 213261, 313148, 171380, 38433, 320670, 221174, 318705, 270641, 24835,
    311240, 323703, 327567, 227503, 318511, 134969, 69211, 297485, 178280, 45111, 234542, 324351,
    268119, 287489, 302937, 183344, 234639, 127792, 90879, 326040, 315655, 69480, 285806, 99916,
    45458, 183461, 293916, 183473, 35059, 211039, 288228, 135267, 178851, 269009, 303496]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [35092, 69872, 20114, 25292, 8121, 8097, 58958, 51563, 66, 69938, 118152, 154042, 8206, 82236,
    27271, 69953, 35587, 168002, 92365, 91123, 51667, 70027, 25425, 118522, 212484, 20364, 192620,
    109776, 31765, 33519, 150845, 76679, 280364, 288396, 454, 211142, 245078, 192658, 20424,
    50740, 248224, 28568, 59033, 79675, 32723, 70449, 104136, 115984, 79300, 185692, 49540, 20500,
    110331, 204585, 214120, 91163, 217464, 47355, 9558, 59809, 1111, 25941, 29428, 93043, 244784,
    70684, 283221, 166601, 157606, 168054, 269120, 218648, 256864, 20941, 30118, 3574, 121685,
    9183, 279991, 29144, 3271, 123888, 243948, 2410, 84960, 74600, 736, 32762, 1020, 35623,
    198681, 287527, 33771, 26433, 137212, 63047, 291324, 163392, 10159, 29040, 257682, 4926,
    37601, 184206, 11479, 30573, 137351, 63490, 54155, 22116, 94435, 521, 26036, 178978, 74800,
    70869, 45943, 21165, 1199, 151206, 52764, 100618, 29104, 52656, 74745, 76848, 891, 9477,
    198791, 124146, 219321, 85681, 144091, 171966, 145764, 53471, 26215, 110956, 71956, 11295,
    100387, 208083, 184457, 181897, 30272, 111473, 228974, 93464, 137320, 103203, 54907, 4879,
    3724, 228976, 224644, 266712, 22734, 61739, 77340, 111825, 34356, 111854, 311393, 235554,
    94396, 269432, 223932, 166851, 34521, 316551, 148015, 242523, 324904, 304460, 251113, 307623,
    44293, 7708, 136513, 234116, 69373, 245349, 245613, 135141, 82163, 304210, 127916, 162846]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [51551, 20193, 74709, 231896, 70119, 188996, 261484, 58939, 95149, 9835, 85491, 59066, 224116,
    33323, 138215, 1131, 31793, 52779, 28955, 52147, 52286, 46023, 281627, 276510, 271506, 228340,
    102963, 11603, 132228, 175885, 161158, 301181, 162791]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [35104, 58939, 20193, 145123, 20174, 27426, 39191, 261484, 120314, 70119, 21371, 145640, 81915,
    9397, 757, 9835, 59066, 91172, 198525, 1520, 203394, 33323, 85491, 258744, 29608, 12560,
    31793, 53130, 52779, 28955, 52147, 228871, 271506, 284268, 13489, 104857, 11603, 30790, 34511,
    250114, 282255, 210803, 323435]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [51551, 84740, 20265, 20193, 35565, 91150, 203167, 84754, 58939, 95149, 59657, 188996, 198660,
    9397, 33321, 258742, 20388, 138217, 184086, 224116, 31793, 118200, 259502, 274243, 53504,
    276510, 157001, 22764, 47682, 261251, 71657, 132228]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [25236, 84740, 20265, 27426, 198525, 261484, 203167, 224195, 70119, 9397, 92327, 8449, 31793,
    52779, 26970, 33424, 70986, 203394, 175189, 198958, 23256, 13444, 208211, 147161, 179156,
    100987, 104857, 157001, 22764, 55704, 103609, 34511, 254382, 177421, 174545, 162791]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [69872, 25272, 8119, 8097, 25292, 58958, 66, 82236, 118152, 154042, 58997, 145123, 206552,
    25425, 91123, 184035, 211142, 92365, 27271, 31689, 168002, 8451, 198525, 91163, 8288, 70119,
    59259, 20628, 454, 180604, 244784, 214120, 29095, 47283, 27426, 8316, 118522, 79300, 33519,
    145640, 245078, 261484, 20668, 144390, 52022, 198681, 26036, 145607, 266589, 32762, 1131,
    35623, 217464, 21371, 27676, 93043, 28579, 39667, 1060, 21165, 79675, 736, 33289, 52363,
    29428, 116367, 757, 9558, 129317, 83006, 27477, 9793, 110330, 59052, 178978, 28877, 9397,
    224195, 75130, 279991, 205986, 20941, 51195, 25889, 2218, 10159, 80398, 1020, 47397, 53124,
    116793, 52764, 29104, 52779, 145658, 157606, 203394, 221540, 204585, 256864, 228871, 258744,
    244590, 86218, 11116, 11769, 129960, 290789, 3574, 26215, 110956, 55809, 172336, 86405,
    236603, 4926, 137359, 11603, 39546, 988, 100618, 313930, 975, 131351, 155095, 91392, 85681,
    3267, 285288, 21585, 216305, 54271, 228891, 61906, 207091, 266287, 122486, 152127, 194254,
    271267, 35323, 208083, 23256, 123979, 156964, 181897, 129974, 123128, 105014, 103203, 92876,
    136125, 32083, 40298, 131936, 72882, 147161, 232505, 34336, 223089, 157001, 292568, 105423,
    12720, 93776, 208354, 213376, 22116, 12924, 119072, 129185, 94435, 52656, 279483, 36704,
    35185, 131151, 109561, 33771, 219321, 178998, 91232, 171966, 11648, 145764, 257667, 40054,
    193462, 245104, 83529, 63047, 77231, 53471, 51483, 10539, 208172, 11295, 265558, 116527,
    214311, 29325, 199526, 169060, 222739, 111007, 71545, 111487, 228974, 129987, 137320, 2510,
    54907, 224622, 224644, 22695, 123244, 13489, 136342, 175719, 26928, 111823, 77340, 13519,
    147653, 175793, 13537, 147227, 147318, 182229, 147367, 132033, 122052, 132139, 278200, 132147,
    320744, 87408, 269432, 218777, 30790, 166851, 34511, 34521, 311716, 98374, 324904, 186628,
    279569, 34612, 37953, 119315, 240849, 43471, 311813, 192232, 39054, 317202, 264417, 265745,
    113392, 250628, 6871, 253784, 94049, 226411, 160722, 78658, 283827, 126480, 195348, 281020,
    190152, 216681, 277080, 130202, 187519, 7666, 290460, 290594, 308003, 282255, 155997, 227199,
    277960, 215716, 202232, 33146, 324002, 202309, 90468, 18215, 69363, 245349, 302537, 273761,
    135141, 74312, 19401, 253360, 288927, 234690, 323435, 100102]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [35092, 41, 20114, 8206, 58939, 35587, 69938, 32234, 59544, 69953, 20174, 109776, 212484, 28568,
    9835, 243948, 70027, 20553, 224034, 91172, 50740, 104157, 198711, 25941, 20364, 1151, 9735,
    52147, 52286, 46014, 29040, 521, 50027, 1199, 151206, 142223, 168732, 157689, 151153, 100387,
    102085, 93642, 192841, 104857, 216524, 147903, 136731, 288150, 210803]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [41, 69918, 20114, 58939, 228167, 75778, 59025, 32234, 129813, 20174, 32333, 91172, 104157, 393,
    521, 115833, 28568, 21230, 120426, 231897, 70277, 142804, 287527, 20553, 31741, 224034, 74708,
    29082, 59809, 93386, 224151, 217667, 198711, 25941, 70656, 1151, 28620, 28918, 52286, 243948,
    109922, 47203, 8981, 154820, 52823, 180795, 46014, 310462, 11084, 53440, 54608, 163548,
    116964, 62486, 26886, 216524, 147903, 239592, 317890, 200821, 141961, 264268, 267308, 272867,
    197322, 288459, 292963, 247185, 315001, 136718, 134693, 288150, 222145, 210803]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [35092, 25236, 20114, 84740, 8206, 35587, 69938, 51563, 59544, 248224, 203167, 50740, 28568,
    32234, 70027, 76679, 33424, 31741, 25941, 151007, 20364, 20500, 1151, 70847, 287527, 46014,
    30573, 109776, 59066, 521, 393, 175189, 29144, 157689, 29040, 230911, 36916, 129935, 184206,
    179156, 100987, 104857, 103609, 277873, 174545]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [35092, 41, 20114, 8206, 228167, 69938, 35515, 32234, 20174, 342, 109776, 115833, 39381, 243948,
    70449, 70656, 1151, 70847, 287527, 118600, 231897, 521, 21230, 224151, 20843, 79956, 218549,
    123669, 35908, 31741, 20400, 74708, 91172, 20364, 93386, 142223, 168381, 53440, 147550, 36916,
    26886, 5038, 177448, 315001, 136718, 136731]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [35092, 51551, 69872, 20124, 84740, 25292, 25236, 118152, 8206, 58958, 118931, 69938, 20265,
    82236, 165411, 70027, 91150, 66, 203167, 33424, 31765, 150845, 288396, 192658, 76679, 28486,
    159, 35587, 39370, 248224, 59033, 109776, 59657, 32723, 25425, 35565, 20500, 212484, 59259,
    70109, 118522, 151007, 217490, 29095, 283229, 168732, 118600, 70274, 138217, 166601, 70986,
    154351, 279991, 71093, 45943, 145413, 21420, 1619, 70478, 60129, 118200, 171966, 274243,
    84960, 3574, 22764, 63490, 20388, 521, 74800, 39535, 1020, 1051, 121685, 31793, 70917, 84874,
    988, 85455, 91475, 76946, 52656, 74745, 287527, 198791, 35185, 9265, 228871, 231281, 87198,
    91232, 302944, 3267, 291324, 53471, 53524, 30118, 156765, 77242, 146190, 208083, 166720,
    129935, 11939, 29711, 213579, 166736, 199553, 228974, 163635, 2589, 224644, 4926, 143075,
    30573, 221778, 34356, 48181, 12691, 112028, 119294, 71657, 261714, 103609, 87547, 87793,
    318848, 113854, 134018, 170842, 136513, 297332, 161799, 44709, 190276, 19401, 204052, 162791,
    323716]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [20193, 8097, 154042, 70294, 51563, 168002, 25855, 245078, 9397, 188996, 84754, 214120, 95149,
    25669, 1107, 198660, 9920, 29144, 69953, 26310, 91163, 104136, 740, 32762, 26036, 178978,
    25941, 59935, 224274, 53504, 21919, 10539, 3865, 111825, 147653, 166851, 304460, 234116,
    284083, 47051]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [8097, 154042, 51563, 168002, 245078, 28568, 9397, 214120, 79675, 27426, 91163, 1111, 29144,
    100665, 111825, 92327, 79194, 104136, 736, 32762, 178978, 184086, 25941, 29428, 52779, 102744,
    1661, 10539, 199499, 86880, 245132, 3865, 157001, 12542, 147653, 26970, 166851, 304460,
    234116, 174545, 213912]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [51623, 25855, 31656, 52105, 184035, 51563, 26310, 70173, 188998, 95149, 144165, 69953, 25669,
    198660, 1661, 9924, 104136, 76092, 39546, 9196, 181867, 151892, 224274, 83033, 27814, 21919,
    80636, 199499, 214316, 3865, 294216, 174559, 284083, 47051]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [8097, 70294, 154042, 35885, 168002, 25855, 245078, 120426, 47117, 79194, 1107, 1661, 151030,
    9920, 92327, 26310, 91163, 25609, 26038, 178978, 198716, 59935, 189014, 27542, 10022, 224274,
    83033, 194254, 100665, 245132, 3865, 147653, 166851, 304460, 174545]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [35092, 25236, 20114, 84740, 8097, 69938, 58958, 66, 82184, 118152, 192620, 20265, 8206, 168002,
    76675, 184035, 203167, 92327, 8288, 31741, 27426, 39191, 8449, 79194, 118522, 198525, 240094,
    206987, 47277, 454, 8546, 31765, 8864, 115959, 184916, 52124, 70363, 245078, 261484, 109776,
    70449, 118600, 79315, 1099, 45792, 1111, 52779, 131075, 205903, 91163, 120426, 70315, 145607,
    1619, 52363, 45943, 168732, 26038, 100403, 35623, 168336, 25753, 76946, 118966, 20941, 175189,
    79300, 168837, 151318, 102744, 287527, 203394, 102385, 975, 118317, 109561, 271204, 91232,
    198958, 259298, 63047, 3576, 10754, 214120, 521, 178978, 74800, 96184, 27676, 70440, 29104,
    70478, 228871, 231281, 131151, 157689, 219321, 102853, 142529, 263183, 53471, 271267, 118288,
    61536, 208083, 23256, 100665, 199253, 117186, 108950, 189063, 224811, 4139, 107691, 105264,
    131936, 269070, 186086, 132097, 26970, 292568, 105393, 12691, 12720, 1060, 203368, 203493,
    28877, 21097, 151839, 157754, 40141, 194254, 118998, 10159, 29040, 77537, 60646, 146228,
    124088, 175303, 53093, 173884, 156964, 172336, 129935, 30272, 11392, 97050, 86880, 136125,
    237794, 63224, 105198, 86602, 217963, 236798, 185806, 124766, 40737, 248833, 235082, 107890,
    108975, 142922, 208578, 204903, 81076, 147161, 179156, 100987, 157001, 143075, 22764, 111825,
    13986, 13537, 34356, 93776, 208362, 147318, 263232, 55704, 71657, 4760, 278200, 300467,
    286413, 103609, 105624, 87547, 129495, 87807, 94794, 166851, 34507, 280577, 147783, 274542,
    164344, 225803, 159889, 321571, 190152, 304460, 113854, 289472, 270265, 300932, 293556, 68019,
    68093, 263538, 127030, 17584, 174545, 155997, 190276, 193146, 193804, 258638, 44913, 206946,
    305911, 318776, 118892, 107015, 288927]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [69872, 25292, 35587, 145123, 154042, 70027, 248224, 25425, 20364, 33519, 59544, 59657, 82236,
    33424, 28568, 92365, 212484, 59259, 50740, 29428, 59033, 70119, 29095, 25941, 109962, 224195,
    258742, 32723, 20500, 244784, 31793, 100618, 166601, 70986, 168054, 9558, 9733, 180795,
    150999, 84960, 70274, 988, 110390, 52656, 288246, 29144, 9477, 35185, 75978, 155095, 33771,
    91392, 87198, 171966, 3267, 53524, 123888, 10539, 26215, 4926, 13444, 2882, 152485, 77340,
    13519, 30573, 105423, 119072, 129185, 311716, 324904, 235867, 290460, 277206, 277873, 69363,
    19401, 107300]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [69872, 25272, 25292, 20179, 145123, 228167, 27271, 154042, 32234, 25359, 25425, 206552, 59259,
    29095, 8119, 82236, 59544, 92365, 80398, 29428, 342, 224151, 9558, 91396, 70656, 988, 28579,
    142656, 171966, 55809, 26886, 21230, 33289, 25976, 145658, 79951, 35185, 33771, 129960, 53440,
    10539, 26215, 129974, 103203, 163652, 2589, 30411, 4926, 40298, 123669, 72882, 5038, 237706,
    13519, 169477, 182229, 119072, 132139, 320744, 242285, 87408, 324377, 34513, 225534, 311716,
    132657, 324904, 277206, 136718, 202908, 19401, 234690, 221489, 325057]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [69872, 25292, 76650, 74701, 154042, 35565, 91150, 70109, 59544, 59657, 82236, 33424, 26310,
    20424, 8740, 35885, 28486, 212484, 47117, 59259, 1051, 50740, 29095, 29428, 70986, 9733,
    224195, 59033, 70274, 20502, 145372, 145635, 91475, 1661, 189014, 9441, 150999, 172142, 83033,
    123888, 240949, 59999, 60008, 198716, 109962, 1131, 988, 116074, 52656, 166601, 168054, 10022,
    288246, 9477, 35185, 9265, 249269, 100458, 3267, 224274, 100497, 53440, 53524, 259137, 84960,
    91567, 26215, 2589, 3865, 4926, 39013, 22695, 13444, 11479, 2882, 2900, 30573, 63490, 14853,
    324904, 290924, 235867, 290460, 277208, 313619, 136513, 74265]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [69872, 25272, 20179, 228167, 91150, 154042, 248638, 25359, 206552, 8119, 47117, 193243, 92365,
    82236, 29428, 145372, 292, 26310, 228179, 59052, 102607, 173684, 142656, 91396, 70274, 60008,
    198716, 109962, 85592, 76764, 116249, 189014, 79951, 151030, 35185, 83033, 53440, 240949,
    59999, 21230, 1131, 70656, 93043, 102822, 151780, 137141, 60354, 198791, 9265, 33771, 48748,
    26215, 163652, 3865, 123669, 5038, 152485, 175719, 2900, 13519, 158104, 72234, 242285, 87408,
    242296, 214693, 132657, 324904, 290924, 322062, 194704, 225823, 266519, 277206, 221489,
    107300]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [25272, 8119, 69918, 94130, 58958, 25359, 141165, 104, 33419, 228167, 92365, 184035, 234891,
    49442, 266589, 206552, 35908, 292, 8288, 79194, 31741, 8392, 150786, 26310, 184940, 59052,
    31689, 8316, 32724, 32762, 47598, 120426, 231897, 342, 8427, 75850, 521, 116013, 28508, 29082,
    118538, 59227, 217464, 70449, 150831, 59535, 80376, 82836, 25933, 454, 247941, 74788, 8810,
    142804, 568, 245806, 185654, 168704, 145422, 53124, 116793, 95696, 245076, 129813, 288305,
    47403, 85338, 249179, 166088, 25956, 118547, 130476, 173678, 35623, 21230, 198559, 171830,
    115959, 48553, 27676, 1131, 28579, 116365, 122334, 52290, 110142, 116159, 52363, 1433, 52660,
    102744, 137787, 48731, 93386, 1111, 217667, 184478, 154795, 1060, 28877, 59872, 36533, 228871,
    29104, 100361, 60187, 118317, 39657, 70656, 70847, 143037, 102385, 25886, 1099, 180795,
    101682, 271057, 173684, 93341, 218540, 975, 224195, 36704, 59854, 27394, 70823, 287527,
    185692, 35185, 224151, 154364, 52779, 102753, 157552, 22961, 76169, 151888, 124048, 204157,
    263183, 208172, 184076, 221740, 147018, 230914, 266627, 84923, 271206, 274193, 178998, 102782,
    104188, 172244, 63047, 129960, 61408, 10497, 157809, 54545, 75394, 232113, 180443, 219455,
    86300, 240243, 274126, 199015, 173791, 91396, 189887, 3201, 216305, 2041, 61254, 11044, 11724,
    95522, 40521, 129851, 188318, 122423, 27814, 260777, 194254, 100527, 10643, 10217, 26674,
    107593, 172313, 253479, 169055, 196356, 23303, 102888, 95498, 23346, 29684, 55895, 245451,
    224622, 167303, 122626, 158604, 35353, 117279, 55607, 46262, 61174, 77392, 280412, 35694,
    259298, 29180, 116380, 54271, 51195, 25889, 154884, 86218, 122486, 173929, 152154, 54582,
    38992, 169296, 45905, 173884, 10754, 96933, 94583, 54701, 138602, 163613, 11418, 117086,
    41282, 72746, 163652, 3686, 3751, 158330, 185918, 199253, 147564, 143161, 96535, 236082, 4020,
    62421, 111659, 96629, 4240, 77703, 152421, 182332, 136342, 37077, 91707, 292568, 22041, 5062,
    111996, 63591, 55534, 111230, 190635, 63662, 91747, 54144, 23710, 124177, 204992, 77452,
    180269, 122066, 207091, 85818, 168946, 245104, 61018, 92591, 248792, 11769, 163496, 116423,
    208083, 22466, 230267, 185398, 216416, 122550, 86405, 86422, 157985, 135452, 2567, 54960,
    2654, 2677, 263469, 146320, 302784, 105198, 290747, 280393, 118772, 147109, 235082, 26856,
    141417, 36014, 131936, 26886, 13479, 62591, 131977, 175557, 147161, 117358, 34336, 23604,
    229458, 111769, 163717, 37658, 157001, 172587, 284811, 158788, 260533, 124966, 12588, 46447,
    228446, 62812, 168873, 154753, 12718, 87359, 93776, 103045, 29946, 12776, 26273, 102177,
    112039, 55658, 117449, 122052, 129185, 259507, 110580, 121424, 166174, 11116, 124262, 119159,
    103410, 47510, 62405, 239503, 78223, 62563, 77694, 236166, 193350, 5038, 77340, 111825, 37665,
    136355, 266292, 246158, 62817, 249939, 151756, 102172, 76050, 145888, 83296, 208362, 12750,
    147318, 21641, 2974, 218267, 72379, 135495, 139092, 261704, 291417, 165895, 132147, 292895,
    319762, 287464, 302994, 87408, 231539, 216470, 139195, 290361, 221809, 219766, 105624, 200058,
    284301, 261783, 324377, 105811, 208827, 87763, 301681, 159254, 34507, 14451, 327186, 42068,
    290541, 5310, 246436, 219911, 14603, 176110, 319490, 280581, 302301, 261891, 329332, 249534,
    132534, 310927, 167484, 166917, 190034, 321229, 109199, 42167, 132657, 104307, 268231, 318173,
    42261, 186453, 232920, 188607, 166277, 274542, 273557]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [276414, 84230, 228451, 264167, 191817, 24001, 301236, 148248, 148268, 233069, 209208, 169993,
    143286, 91926, 284357, 65829, 142425, 144775, 139706, 249236, 157099, 103717, 191910, 106490,
    170154, 284761, 302811, 320080, 279569, 250308, 24225, 31075, 160271, 310480, 259741, 88315,
    273589, 186725, 304631, 37946, 242764, 128511, 92909, 141945, 141961, 325352, 324483, 160408,
    66494, 310292, 122254, 209481, 56490, 181288, 236333, 264268, 289312, 137641, 128543, 6387,
    43236, 261292, 320514, 204397, 200943, 66587, 324926, 66646, 113163, 244646, 244145, 216653,
    209576, 191115, 276907, 238371, 193306, 311024, 327111, 165596, 238505, 160770, 257150,
    160822, 286327, 267308, 324554, 117620, 144150, 155813, 113542, 250937, 149153, 195348,
    272929, 301361, 190152, 135923, 305524, 76435, 165997, 300898, 284466, 89241, 279163, 89278,
    217388, 323059, 315001, 89372, 188690, 325341, 295421, 44019, 7407, 114197, 185005, 187522,
    286176, 244191, 324660, 187591, 7586, 309177, 280286, 114531, 277206, 68093, 320636, 165657,
    201806, 322138, 7752, 223885, 154284, 277261, 157298, 268583, 17584, 134602, 90075, 327090,
    90105, 297355, 171076, 177846, 255673, 190276, 134693, 79783, 277964, 266032, 195888, 141065,
    117851, 120167, 268964, 177979, 321898, 68531, 82398, 288491, 273263, 243484, 297394, 216773,
    278870, 289673, 38409, 227301, 90457, 306513, 115175, 188024, 239761, 306530, 278933, 296802,
    165144, 106795, 297819, 264880, 205749, 239042, 165234, 202522, 189106, 271886, 215941,
    267792, 34917, 99347, 289755, 128847, 190390, 171570, 173429, 294416, 128862, 313174, 285068,
    202604, 44902, 45027, 313466, 221273, 69163, 263402, 306171, 46865, 216809, 290262, 196103,
    328954, 230658, 107035, 115410, 27191, 216117, 99669, 108458, 227695, 216135, 99715, 99742,
    245349, 222145, 267889, 107108, 217908, 308479, 107156, 49376, 245779, 244559, 316370, 301541,
    268251, 271190, 306194, 178654, 178665, 255955, 150406, 267934, 244750, 288179, 46965, 92224,
    234719, 188239, 25120, 153849, 166436, 221489, 107300, 325057, 39135, 275704, 320227, 69671,
    228947, 91086, 216235, 290507, 128215, 273472, 302732, 298370]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 8097, 75778, 49818, 25425, 32234, 217011, 39159, 8145, 28273, 27271, 20174, 32288, 129787,
    25457, 198479, 59020, 25369, 168002, 272318, 161, 277969, 145123, 109765, 27426, 277654,
    91163, 36381, 91172, 79315, 20628, 85129, 224071, 20400, 70277, 95806, 33273, 26036, 198525,
    8620, 102330, 59160, 203218, 20668, 80384, 91340, 192620, 52022, 47277, 988, 9097, 1151,
    198021, 269029, 75065, 154820, 9558, 141293, 32333, 36391, 20843, 27589, 36492, 308135,
    207955, 8451, 47198, 26346, 151229, 21559, 279483, 79951, 52170, 52181, 185062, 8682, 59486,
    178978, 59647, 108764, 33309, 36521, 208097, 1333, 28620, 228244, 180759, 150990, 206722,
    151125, 33289, 50027, 93043, 48059, 198681, 21157, 145695, 9900, 70641, 157900, 277426, 61906,
    53414, 82435, 232111, 223510, 175291, 23256, 199526, 144116, 123206, 206987, 198780, 52764,
    154805, 80221, 171966, 302945, 285292, 208029, 23006, 310462, 77073, 237518, 156744, 163377,
    110823, 247993, 10159, 10167, 102784, 10263, 172336, 111007, 136125, 131653, 4926, 55095,
    155018, 124920, 23463, 229417, 111612, 83194, 108975, 179301, 279467, 4221, 4294, 13489,
    223091, 83908, 9947, 245996, 70757, 29428, 75075, 178944, 131351, 109561, 1919, 168381, 60818,
    142527, 77431, 91232, 11648, 21585, 197554, 246228, 271516, 241947, 26215, 48836, 166559,
    154107, 71956, 100329, 35323, 23206, 37331, 123979, 205957, 181897, 11868, 231442, 222421,
    214311, 29325, 71999, 23338, 172065, 97097, 117002, 163864, 129987, 119195, 242151, 29821,
    165869, 172545, 53949, 93739, 199274, 179292, 109466, 263695, 13353, 179316, 40298, 13947,
    294584, 72882, 146387, 96592, 229609, 242075, 79908, 299862, 13519, 13616, 208381, 169158,
    152693, 37760, 41140, 199439, 124116, 37179, 166851, 186378, 132585, 321517, 296519, 225556,
    225584, 42241, 289944, 280697, 166966, 164344, 14904, 112736, 223234, 167557, 189405, 242736,
    37953, 230549, 240849, 186928, 285488, 197804, 206257, 318522, 288857, 275170, 293459, 275196,
    312315, 283827, 292963, 197335, 166001, 113920, 113970, 113986, 187453, 314965, 220738,
    326738, 275275, 258280, 122876, 130202, 257257, 134239, 44111, 164865, 300009, 7644, 315559,
    114561, 24684, 290594, 227199, 277467, 215716, 157365, 318997, 114947, 17808, 267689, 324002,
    316018, 303381, 90378, 202378, 18139, 313140, 38433, 318705, 251427, 107015, 288150, 302937,
    216190, 135141]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [69872, 47078, 58939, 31882, 154042, 35515, 58997, 140, 79167, 95481, 25594, 20525, 393, 79675,
    33519, 145640, 47283, 59259, 52896, 32415, 31755, 39667, 59839, 28882, 180359, 129317, 146855,
    95542, 137320, 41728, 22695, 87180, 20553, 59066, 736, 109922, 96240, 8951, 38867, 52350,
    21281, 205986, 79956, 151241, 83529, 138327, 206042, 151492, 27839, 163548, 120709, 131606,
    116964, 169060, 105014, 54816, 291663, 290724, 228974, 265396, 123652, 123669, 104947, 139072,
    55664, 186628, 317890, 170310, 78497, 75677, 135537, 125729, 177366, 136146, 269936, 265876,
    119942, 57858, 262682, 323435]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [49903, 8131, 51614, 228199, 20525, 51715, 154042, 48375, 25594, 25790, 203195, 92528, 25794,
    190698, 74620, 20247, 39473, 266, 32435, 47283, 20553, 32415, 21442, 196965, 150932, 70342,
    70785, 102822, 198808, 85584, 30262, 276538, 31755, 102345, 393, 59839, 145640, 28882, 165782,
    189014, 178974, 180374, 249269, 199167, 305207, 105001, 105014, 169367, 158369, 208306, 59066,
    96240, 30013, 39761, 11674, 118339, 10387, 207386, 83529, 206042, 123915, 37257, 27839,
    146264, 289885, 163548, 216403, 116964, 104966, 169060, 208469, 2713, 11471, 30503, 23506,
    13338, 55382, 111639, 194322, 22695, 123652, 22747, 146680, 203476, 73204, 73232, 186279,
    286600, 5495, 56174, 56185, 265734, 119942, 307744, 57515, 275306, 183051, 262682, 309718,
    171428, 115282]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47078, 38691, 69938, 8206, 168026, 79167, 140, 154042, 35515, 31882, 58997, 74620, 95481,
    47283, 70406, 79675, 145640, 196965, 216323, 59259, 102822, 91358, 180359, 165782, 131075,
    21442, 180374, 79956, 146855, 41728, 286374, 736, 39381, 198711, 8951, 38867, 25753, 151780,
    110189, 135318, 178974, 157689, 249269, 100626, 93571, 83529, 151492, 218549, 123915, 27839,
    77537, 123967, 147550, 120709, 169060, 105014, 97109, 214230, 265396, 23481, 11471, 158369,
    199289, 123652, 72837, 123669, 164183, 46531, 290930, 186628, 309525, 56174, 88213, 135537,
    125712, 314809, 177366, 136150, 269936, 281020, 265876, 275306, 289648, 213267, 106759,
    270641, 279388, 323435]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [69938, 203195, 228199, 154042, 77119, 25594, 35515, 25790, 92528, 190698, 150912, 25794, 70406,
    74620, 20553, 39473, 47283, 36128, 107459, 102345, 32415, 131075, 21442, 36341, 31755, 32363,
    198808, 25753, 85584, 28882, 165782, 228268, 30262, 169367, 39381, 109922, 59839, 110002,
    102822, 8951, 189014, 180374, 79956, 11674, 199167, 110665, 305207, 224572, 142725, 208306,
    146680, 203476, 196965, 96240, 9546, 198711, 82925, 30013, 1684, 151780, 249269, 179021,
    118339, 26539, 3363, 110648, 206042, 116909, 151492, 123915, 37257, 123623, 146264, 147550,
    116964, 104966, 78004, 55874, 105001, 208469, 214230, 189816, 11471, 23506, 55382, 29892,
    72837, 123669, 23584, 138442, 237706, 259646, 94395, 77795, 139072, 185989, 73204, 73232,
    5495, 290930, 56174, 262115, 125713, 259821, 328075, 265734, 177366, 136150, 137857, 57858,
    295132, 262682, 171428, 323435]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 8097, 49903, 75778, 39159, 8131, 49816, 32234, 27267, 129787, 20174, 25457, 20193, 198479,
    272310, 25790, 203195, 27426, 161, 77119, 32435, 145123, 142, 48375, 228199, 85129, 142205,
    95806, 25594, 79224, 224071, 45739, 26036, 51884, 107459, 211142, 480, 20553, 92469, 190698,
    136957, 35215, 102345, 203218, 154820, 25794, 36341, 80384, 85545, 70277, 198428, 102330,
    47277, 198525, 8620, 151125, 1151, 31942, 204098, 70406, 8451, 198611, 36413, 85584, 129317,
    32415, 31755, 32333, 36431, 9208, 92528, 33309, 59486, 59839, 141253, 244795, 141225, 165782,
    36128, 108764, 206987, 218178, 136584, 196965, 47198, 178978, 116232, 30013, 26346, 198808,
    38883, 28882, 228268, 180759, 79951, 185062, 150986, 8682, 33289, 79213, 102822, 20843, 9166,
    28919, 51468, 38731, 80221, 25539, 36521, 198711, 47421, 54244, 156817, 189014, 294286,
    180374, 131287, 305207, 156744, 110861, 175291, 224572, 40269, 276538, 204317, 199313, 39592,
    96240, 82925, 145385, 50899, 48059, 203356, 85372, 151229, 26364, 21559, 28620, 9900, 131351,
    108898, 61897, 190608, 151862, 171887, 285292, 21585, 10930, 11674, 144628, 206722, 199167,
    146142, 37257, 271516, 120527, 163516, 23256, 30262, 129969, 104966, 26768, 172065, 105001,
    169367, 124920, 63855, 23506, 13921, 138442, 13489, 103009, 102116, 223091, 280271, 77774,
    169158, 152692, 224680, 271924, 9947, 245996, 50027, 70757, 29430, 25684, 198681, 21165,
    59647, 103077, 178944, 96216, 204440, 83429, 151385, 168381, 60818, 146725, 141478, 91232,
    171966, 302945, 46023, 39992, 221709, 252209, 129884, 23008, 155176, 310462, 118339, 265508,
    206042, 110665, 123915, 119124, 54538, 154107, 71956, 131467, 47679, 10263, 146264, 289885,
    96328, 38840, 94670, 222421, 122587, 96984, 13088, 163569, 208469, 124901, 75490, 217545,
    112251, 54913, 165869, 105131, 55249, 30502, 179292, 103434, 13353, 37590, 179316, 199119,
    40298, 2834, 96592, 40304, 23584, 63906, 120773, 105326, 304319, 22747, 29933, 158452, 108068,
    94395, 292843, 63968, 180312, 37830, 146680, 79745, 27005, 122663, 203476, 124116, 73204,
    186279, 276661, 166851, 191608, 238033, 235150, 317056, 319504, 296519, 289944, 280697,
    214934, 235903, 91960, 148474, 174232, 164486, 108383, 56174, 88294, 186928, 328075, 193032,
    43427, 206257, 265734, 324634, 318522, 244661, 325388, 187453, 161290, 119942, 283047, 258280,
    122876, 226854, 137736, 134239, 39057, 134680, 308352, 227217, 180732, 319947, 215716, 204043,
    325291, 303381, 294792, 238973, 321140, 212265, 212945, 119667, 313414, 282273, 213261, 18165,
    171428, 24839, 217648, 121296, 18953, 265045, 202803, 216190, 268136, 69652, 100028, 35080,
    211057, 102313, 203089, 271048]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [25425, 28273, 168002, 277969, 51614, 27290, 36381, 203144, 59160, 91172, 279483, 192620, 59066,
    33273, 39473, 47328, 47283, 26107, 82970, 109765, 269029, 28569, 100423, 308135, 97402,
    198780, 154805, 9097, 52304, 52181, 141495, 155018, 4221, 208306, 91163, 121685, 145640, 8981,
    52764, 102578, 39761, 70641, 142527, 11648, 158147, 1791, 237518, 10387, 123623, 247993,
    102784, 166559, 100329, 35323, 23206, 163548, 231442, 105014, 129987, 163618, 55006, 251922,
    186062, 172545, 2713, 229417, 80912, 13338, 179301, 204332, 152411, 13616, 104947, 141439,
    37780, 12945, 166966, 14904, 148486, 167557, 189405, 285488, 166001, 326738, 275275, 130202,
    307994, 211613, 183051, 114561, 24684, 277467, 157365, 318997, 295132, 142791, 18148, 309718,
    18809, 115282, 19987, 240556]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [25425, 51785, 32739, 51614, 76666, 192621, 51592, 70090, 118150, 27288, 203144, 59066, 91172,
    229179, 118249, 20699, 82970, 239370, 355, 100423, 95203, 35649, 95875, 52014, 207949, 235685,
    198638, 109996, 102578, 52304, 277491, 9265, 70641, 141495, 211343, 136307, 121479, 217711,
    155018, 175499, 194322, 4221, 37780, 27553, 145640, 198780, 8981, 1585, 38744, 131055, 155152,
    53176, 158147, 1791, 223916, 237518, 157791, 53463, 38991, 123623, 102784, 35323, 11295,
    154388, 55874, 94226, 112208, 163618, 55006, 251922, 34248, 186062, 172545, 216445, 2713,
    13338, 179297, 29892, 204332, 152411, 208306, 13616, 104947, 141439, 280722, 197249, 189405,
    56520, 137895, 6452, 308856, 123311, 326738, 130202, 24684, 318997, 295132, 142791, 258535,
    31433, 18809, 115282, 221407, 129076, 19987, 240556]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [25425, 28273, 25369, 277969, 8145, 20179, 51592, 118150, 228179, 59020, 27288, 59160, 36381,
    91172, 75065, 192620, 39473, 109765, 82752, 51966, 32363, 52408, 308135, 9265, 131484, 95875,
    207949, 269029, 47720, 277491, 9874, 141495, 211343, 4221, 208306, 12945, 20400, 91163, 28569,
    145695, 102578, 52304, 70641, 142527, 11648, 223916, 237518, 157791, 53463, 154718, 281361,
    123623, 102784, 166559, 35323, 23206, 154388, 130421, 231442, 55874, 199526, 112192, 214230,
    242151, 172545, 55095, 189816, 142725, 229409, 175499, 179297, 29892, 123669, 241268, 167557,
    189405, 285488, 267408, 166001, 123311, 326738, 130202, 114561, 24684, 277467, 157365, 318997,
    295132, 18809]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 48296, 76666, 32739, 20179, 51592, 70090, 51614, 27288, 203144, 51754, 228179, 91174,
    244562, 52014, 118150, 94498, 52408, 239370, 9265, 121444, 121479, 35649, 49904, 95875,
    207949, 102607, 47720, 109996, 118249, 120637, 102578, 9874, 141495, 175499, 70330, 269029,
    28569, 27553, 76764, 207156, 219311, 145736, 155152, 211343, 38991, 281361, 154388, 34248,
    172547, 63224, 189816, 216445, 166224, 103330, 242168, 229409, 80912, 13338, 179297, 29892,
    204332, 61810, 242389, 310176, 56520, 67818, 130202, 313075, 127188, 258535, 281238, 18809,
    221407, 302513, 295887, 129076]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [8097, 49818, 69938, 75782, 8145, 217011, 39159, 20179, 28273, 35515, 168002, 51790, 8206,
    59020, 74620, 32688, 109765, 118152, 27426, 192620, 25539, 91122, 277654, 20811, 25369,
    240403, 228179, 224071, 91163, 32684, 26038, 118600, 8546, 79300, 39285, 36381, 198525, 51966,
    203218, 82752, 196965, 52022, 1151, 25794, 33309, 32363, 206987, 59160, 240094, 151125,
    168837, 26080, 25753, 85584, 39381, 20668, 269029, 283149, 180759, 214120, 77363, 145385,
    198780, 8951, 38883, 76946, 76764, 48073, 229246, 228244, 261503, 9265, 29428, 208097, 75065,
    102822, 36650, 165782, 308135, 9983, 131075, 102627, 8449, 178978, 1484, 20843, 151229, 60203,
    142656, 276699, 38731, 151030, 23256, 9546, 70757, 109962, 70641, 77989, 120461, 156744,
    261593, 32768, 102356, 30013, 110002, 168336, 154805, 145695, 110189, 79951, 9900, 150990,
    23006, 261056, 163377, 247993, 77537, 146264, 93739, 189063, 199289, 294584, 199313, 156805,
    92706, 1684, 151780, 77843, 179021, 91232, 285288, 10334, 93590, 11065, 223510, 110665,
    120678, 146855, 157791, 53440, 53463, 110519, 151492, 218549, 281361, 179073, 110956, 154107,
    37331, 71972, 224548, 147550, 63740, 172336, 224572, 111007, 136125, 242151, 204830, 3788,
    248305, 229417, 286374, 55220, 4070, 13353, 179297, 54065, 279467, 208578, 13947, 40304,
    107727, 124795, 132097, 62711, 147189, 155318, 121810, 158736, 248411, 77731, 22847, 146680,
    52408, 1333, 198681, 52429, 35292, 157689, 301025, 166614, 77431, 143777, 138534, 197554,
    118339, 266287, 95736, 189207, 230450, 123915, 48836, 243958, 47679, 23206, 101721, 278030,
    130421, 231442, 23338, 36953, 55874, 172065, 224590, 117002, 214230, 62217, 37023, 63224,
    131861, 124337, 189816, 299021, 142725, 80912, 185806, 175499, 204868, 179292, 55382, 62436,
    224811, 259607, 29892, 152287, 179316, 123669, 116659, 96592, 232468, 302869, 50288, 23584,
    299862, 237706, 175719, 12515, 242081, 26970, 11524, 105393, 12720, 93807, 147346, 241268,
    259646, 208381, 12851, 37830, 12900, 5104, 14045, 185989, 124116, 248879, 296500, 73204,
    184643, 166851, 147739, 64926, 322843, 304528, 299067, 51097, 207496, 42241, 299323, 289944,
    280697, 290930, 164344, 186512, 276611, 196545, 200650, 159889, 244932, 170347, 167557,
    189405, 303132, 215098, 283698, 262115, 125712, 314809, 291043, 238263, 281484, 24301, 205458,
    235413, 293329, 206257, 247037, 16314, 170666, 113533, 78673, 136150, 137857, 260024, 266519,
    209869, 113920, 140693, 299982, 283047, 275260, 326738, 258280, 272044, 187557, 275375,
    161631, 57704, 114561, 24684, 134482, 263538, 312018, 263613, 277467, 7949, 234247, 156055,
    121229, 289652, 303530, 258638, 94105, 45067, 279388, 107015, 202908, 90879, 297958, 150369,
    35041, 101565, 127976, 207655, 310433, 323435, 120238, 35080, 178888, 271040]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [35092, 43, 79167, 20114, 25425, 32234, 47078, 154042, 27271, 32288, 25457, 145123, 140, 161,
    198479, 277969, 95481, 31882, 70406, 79315, 47277, 80398, 102330, 150912, 9558, 109776,
    213065, 8620, 180359, 240113, 141293, 20941, 216323, 36391, 116232, 988, 9097, 205895, 52170,
    52181, 178974, 23463, 4221, 33289, 93043, 91340, 21157, 36492, 154820, 249269, 1754, 171966,
    100626, 26215, 120105, 205957, 265396, 236603, 30411, 11471, 158369, 40298, 123652, 72837,
    72882, 13519, 164183, 94794, 34513, 264117, 166966, 324904, 130202, 290594, 215716, 135141]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [43, 21, 27271, 25425, 129787, 25457, 32288, 161, 277969, 77119, 70406, 79315, 140, 198479,
    94172, 45739, 32398, 20174, 218650, 8281, 102345, 95806, 313, 198021, 9558, 218097, 102330,
    32333, 70277, 988, 198808, 47198, 8620, 150912, 203356, 28620, 60228, 165472, 63869, 203195,
    92401, 59831, 116232, 93043, 154820, 36128, 185062, 191221, 223916, 211343, 156935, 29538,
    85825, 305207, 55095, 4221, 138442, 232343, 8682, 82925, 21371, 26364, 36492, 100618, 28882,
    178944, 80221, 96216, 171966, 302945, 157900, 277426, 310462, 77073, 206042, 232020, 94512,
    116909, 123623, 26215, 166559, 163516, 35323, 96328, 265396, 75490, 216445, 23463, 22599,
    199274, 263695, 48992, 40298, 2834, 242075, 79908, 105326, 232183, 37760, 77795, 199439,
    164183, 73232, 239590, 328075, 177366, 275170, 187453, 130202, 17220, 215716, 216190, 299238,
    315692]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [35092, 69872, 79167, 21, 47078, 32288, 27313, 25236, 25481, 36546, 277969, 248638, 184916,
    203167, 66, 92327, 95481, 31882, 8281, 109776, 140, 70315, 150912, 100731, 116232, 93043,
    145346, 85485, 185630, 45941, 1619, 108764, 198716, 141230, 36492, 116249, 178974, 175189,
    276362, 216323, 85825, 229519, 47756, 4221, 240949, 188381, 45792, 142844, 59831, 21650,
    145372, 8980, 84874, 102847, 9099, 75886, 104618, 124033, 131183, 224272, 48748, 184549,
    263767, 120105, 96328, 265396, 116623, 116637, 131653, 30411, 3869, 55095, 103452, 205821,
    12481, 22764, 63933, 249831, 151296, 12691, 22049, 103509, 184613, 263236, 218573, 164183,
    94794, 5556, 68019, 302656, 173247, 216190, 253360, 285806, 74408, 47005, 69844]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [35092, 21, 47078, 25425, 129787, 27267, 25471, 25236, 198479, 20522, 92327, 8281, 77119,
    248638, 48415, 184916, 94172, 45739, 70406, 173470, 95806, 212485, 8852, 116232, 33458, 94498,
    218097, 8620, 102330, 145346, 185630, 222184, 305207, 102345, 47198, 8682, 213356, 203356,
    178974, 96216, 49904, 25557, 82925, 45941, 59647, 9099, 120637, 52147, 124033, 241391, 96328,
    249831, 142844, 59831, 145372, 8980, 52511, 26364, 1678, 28882, 205895, 165472, 185062,
    276362, 86173, 242000, 302945, 94512, 123623, 120105, 55809, 116623, 116637, 2582, 105110,
    216445, 207143, 22599, 11470, 197637, 168502, 138440, 169428, 260510, 105345, 185520, 12691,
    263236, 22858, 29933, 119079, 164183, 34521, 291845, 5556, 139515, 268850, 106214, 187445,
    119942, 284506, 17220, 173247, 228729, 308352, 24835, 322330, 216190, 129076, 299238, 306684]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 43, 49903, 8131, 49816, 8097, 27267, 20179, 20174, 25471, 129787, 198479, 51592, 76666,
    109765, 92988, 161, 203195, 211142, 77119, 94172, 47166, 118152, 8281, 49904, 48375, 95806,
    212485, 45743, 51754, 142205, 32684, 107459, 70277, 51966, 38766, 8610, 228179, 207949, 70406,
    32333, 102345, 218097, 25539, 244562, 79224, 204098, 196965, 8682, 290296, 47720, 8980,
    150907, 47198, 269029, 94498, 808, 206987, 151125, 1311, 129604, 9265, 75065, 203356, 85584,
    36128, 142656, 150986, 116220, 59831, 141253, 47421, 85372, 76946, 76764, 120637, 100442,
    222693, 294286, 100303, 178978, 82925, 244795, 30013, 198808, 20843, 59647, 38883, 1585,
    21559, 9099, 28882, 165782, 84880, 257659, 85563, 185062, 131287, 77991, 305207, 173939,
    120527, 110861, 241391, 131484, 96328, 3788, 103330, 204317, 52408, 116232, 54246, 21165,
    26364, 240189, 9900, 61897, 302945, 94512, 122498, 156744, 146142, 54538, 123623, 240995,
    53611, 116623, 22599, 229409, 111061, 2815, 241974, 179297, 208578, 138442, 107727, 29933,
    169158, 152692, 146680, 142840, 245988, 145372, 145385, 102356, 102822, 1645, 218178, 151780,
    28620, 110189, 207156, 35292, 96216, 269258, 124208, 199033, 86181, 129884, 144628, 123449,
    223916, 211343, 118339, 265508, 206042, 146857, 189207, 53440, 232020, 118279, 123915, 104583,
    281361, 163516, 10263, 146264, 261593, 265396, 75490, 217545, 112251, 184521, 62209, 54913,
    63224, 189816, 216445, 54006, 93711, 80912, 30502, 175499, 138676, 168502, 4089, 204880,
    29892, 179316, 4175, 104807, 48992, 279467, 2834, 123669, 116659, 96592, 23584, 2854, 130814,
    105326, 104855, 237706, 304319, 26265, 105448, 180312, 37760, 271924, 27005, 83079, 119079,
    73204, 164183, 240621, 235150, 291845, 186359, 214846, 317056, 64926, 322843, 108150, 299292,
    239590, 237332, 299338, 268850, 289936, 106214, 23916, 174168, 164486, 24301, 235413, 324050,
    328075, 324634, 260677, 263420, 140693, 38206, 119942, 284506, 122876, 272044, 275375, 217827,
    7644, 7692, 17157, 17220, 134482, 134680, 308352, 266024, 227217, 127188, 120158, 294730,
    281238, 31533, 58475, 24839, 251583, 202803, 107015, 178430, 216190, 218468, 295887, 129076,
    299238, 211878, 69652, 100028, 35080, 203089, 271048]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [217011, 25425, 69938, 8145, 39159, 142, 224071, 313, 203218, 92528, 218650, 277654, 8451,
    198525, 80221, 59020, 51658, 26038, 39473, 32363, 26080, 25753, 63869, 27426, 95875, 1151,
    93043, 1333, 198681, 100618, 175291, 23256, 169367, 185806, 199289, 8546, 92401, 96240, 29430,
    21371, 110002, 103077, 180759, 178944, 70641, 171966, 171887, 310462, 53463, 151492, 243958,
    77537, 242151, 204830, 179292, 263695, 40298, 40304, 22747, 147346, 232183, 241268, 12793,
    259646, 122663, 208862, 166851, 42241, 280697, 206257, 326738, 258280, 24684, 270421, 57858,
    277467, 215716, 204043, 325291, 34929, 285977, 227706, 268175, 315692]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [27245, 272310, 142, 145123, 48296, 25594, 51658, 198611, 313, 32435, 35215, 129317, 277654,
    203218, 92528, 218650, 20522, 70330, 198525, 91174, 47277, 118249, 80221, 27426, 8451, 70090,
    9208, 79213, 1151, 102578, 131085, 51468, 239370, 141495, 169367, 105110, 234980, 63855,
    199313, 45755, 28569, 110275, 92401, 96240, 29430, 21371, 144449, 222672, 103077, 141225,
    156817, 180759, 151792, 60818, 145736, 171966, 155152, 46023, 79882, 206722, 199167, 34043,
    175291, 23256, 104682, 100863, 34248, 166224, 242168, 55249, 179292, 217194, 40298, 13489,
    102116, 22747, 61810, 224970, 112707, 122663, 124116, 231024, 311423, 242389, 310176, 91960,
    148474, 108383, 56520, 285531, 298181, 206257, 67818, 119417, 226854, 313075, 215716, 204043,
    258535, 325291, 18809, 268175]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [217011, 27245, 69938, 8145, 51790, 8202, 8358, 28273, 48415, 51658, 8852, 277654, 79664, 35649,
    198525, 131085, 32363, 85158, 60061, 27426, 20522, 8451, 1151, 1484, 45979, 180759, 29132,
    124033, 234980, 55313, 214373, 199289, 232343, 110275, 32768, 144449, 110002, 1333, 103077,
    151229, 26080, 205895, 33588, 131811, 85790, 74939, 53463, 218549, 77537, 208260, 175291,
    23256, 242151, 204830, 105110, 207143, 166224, 11470, 79997, 185806, 217194, 122146, 175719,
    41872, 5556, 42241, 303879, 290930, 67818, 258280, 277243, 276574, 315692, 128184, 45647]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [217011, 27245, 8145, 35861, 142, 28308, 48296, 145123, 334, 35548, 51658, 35215, 8852, 313,
    32435, 92542, 129317, 277654, 79664, 20522, 70330, 35649, 85156, 45979, 131085, 70090, 198648,
    118249, 60061, 239370, 30021, 124033, 199595, 234980, 206418, 55313, 179292, 214373, 199289,
    110275, 96240, 29430, 116774, 103077, 26080, 141225, 25859, 33588, 141495, 145736, 131811,
    310462, 85790, 77275, 10673, 77537, 108850, 100863, 3632, 204830, 34248, 166224, 242168,
    217194, 156978, 2926, 232343, 41872, 242391, 310176, 235175, 5556, 98367, 56520, 313528,
    67818, 277243, 313075, 171126, 325291, 18860, 34929, 99516, 315692, 211888, 128184, 45647]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [69872, 25236, 69918, 94130, 20124, 192620, 74701, 27317, 8211, 32288, 168002, 184035, 49450,
    266589, 28486, 47598, 203167, 79194, 95481, 318, 109776, 26310, 92327, 27426, 20628, 47117,
    74620, 76675, 33424, 118532, 28508, 49935, 82741, 76715, 150907, 237453, 428, 8449, 203218,
    8546, 51883, 35208, 248638, 150845, 154515, 8629, 269025, 193243, 25851, 93015, 8814, 288614,
    59463, 184409, 39404, 120314, 231930, 143464, 74726, 59489, 70246, 263655, 82838, 59179,
    59272, 39432, 70315, 45961, 217490, 110002, 192717, 76946, 28877, 52660, 1661, 211909, 38907,
    36492, 45792, 1051, 48553, 168837, 21650, 203493, 1619, 192780, 196911, 92432, 28784, 189014,
    228871, 150990, 231281, 60008, 103086, 38867, 219274, 221559, 9441, 10022, 9265, 168336,
    145681, 70478, 283149, 60354, 9493, 59999, 21267, 116249, 180359, 145078, 240113, 235877,
    70608, 9477, 142844, 9546, 145372, 240800, 92410, 45943, 39559, 228315, 1647, 25753, 85592,
    32815, 70986, 120320, 151030, 71199, 116220, 198716, 102822, 84874, 53124, 36650, 9099, 26080,
    21410, 28698, 93386, 138217, 95278, 83406, 82479, 4820, 131183, 83033, 124596, 136671, 191069,
    156765, 47446, 40125, 40141, 259137, 145635, 74745, 172142, 124578, 109561, 94196, 72502,
    175203, 60932, 91232, 86163, 100626, 39933, 94616, 53463, 223377, 96307, 91567, 172315,
    240228, 26697, 71472, 11296, 199240, 83170, 63216, 241268, 12793, 96855, 91728, 36826, 135491,
    55726, 71657, 22138, 37179, 109962, 151952, 141375, 83497, 29185, 135392, 11743, 71272,
    118691, 165516, 216394, 30116, 77242, 246350, 120510, 146943, 96156, 154107, 107591, 188326,
    166185, 243958, 10754, 232373, 118717, 54720, 138602, 62109, 214226, 189258, 109599, 54864,
    144512, 86510, 55937, 55023, 265412, 86565, 263796, 248711, 50998, 72919, 222373, 194370,
    207461, 253456, 76050, 174742, 147338, 158479, 218573, 252520, 147699, 108646, 71611, 55607,
    224680, 41151, 73084, 260743, 239470, 13719, 55704, 77363, 1170, 101746, 61195, 60762, 102041,
    21772, 77442, 239398, 110572, 221725, 131821, 11029, 166174, 172231, 40090, 122444, 111271,
    102784, 10749, 155004, 116956, 224449, 95341, 136783, 163569, 29684, 268349, 191455, 166736,
    158525, 55917, 230957, 11438, 157985, 136819, 117041, 206096, 167305, 41665, 242056, 237640,
    30393, 3865, 158783, 111659, 13444, 107959, 77694, 158665, 191413, 249935, 152485, 240949,
    22764, 63933, 80013, 120588, 158115, 86687, 120788, 11524, 197679, 145888, 77731, 22858,
    122640, 26269, 246333, 207203, 111996, 32430, 180312, 271925, 2978, 119294, 138894, 62994,
    83366, 26296, 222726, 157900, 10334, 254046, 122066, 121424, 129716, 95736, 206413, 163377,
    53063, 263188, 169055, 63740, 13042, 280478, 29711, 219640, 100846, 144209, 118765, 62209,
    277345, 103243, 136256, 39013, 208578, 11479, 111664, 199321, 83789, 109002, 97430, 218705,
    244826, 82047, 30573, 112424, 32557, 13986, 71163, 138790, 172623, 80791, 82522, 147297,
    12691, 12722, 41072, 208354, 122213, 95378, 30603, 13693, 54221, 158887, 257012, 14095,
    132147, 289889, 231840, 225134, 302994, 273492, 242296, 231539, 129647, 141773, 314630,
    290576, 125118, 105679, 92882, 296500, 30808, 325551, 289136, 132300, 261831, 310043, 87793,
    299292, 317097, 304555, 256883, 194605, 182477, 256717, 218844, 65271, 102227, 291462, 301699,
    14853, 5728, 274548, 290924, 257957, 196545, 309510, 98679, 155500, 42537, 154236, 233117,
    15078, 109276, 51273, 174168, 159915, 250215, 259351, 133044]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [207222, 308681, 133079, 139716, 15294, 81437, 302811, 300417, 106556, 249661, 24207, 274178,
    244932, 259699, 242627, 56223, 31075, 229718, 88284, 160312, 125695, 73595, 209404, 191016,
    285456, 15603, 242750, 272697, 220238, 300722, 311005, 194896, 181278, 267174, 284645, 324777,
    314845, 321920, 144832, 6332, 297085, 238543, 308216, 226456, 149092, 285585, 78658, 170693,
    117699, 293448, 149173, 187269, 293490, 133864, 140623, 73771, 269995, 327047, 182780, 113854,
    290002, 236411, 170964, 67694, 57060, 329126, 301181, 284495, 67729, 279157, 299982, 305601,
    95051, 226783, 319180, 16772, 226803, 216979, 79521, 134188, 283046, 292268, 119430, 187484,
    308302, 184725, 278729, 293556, 277206, 313619, 204406, 260187, 153457, 161641, 320325,
    253437, 205743, 279860, 258420, 24706, 84638, 270374, 134573, 164952, 266178, 301413, 263134,
    177857, 90159, 189643, 252337, 177882, 44709, 215670, 90194, 142152, 281427, 324583, 79783,
    266206, 76587, 294400, 268951, 326424, 260983, 260392, 31384, 117876, 251466, 68816, 328855,
    196013, 34906, 239032, 212850, 18507, 267790, 295518, 178191, 262930, 127543, 329325, 188083,
    190390, 300190, 259037, 305898, 294416, 162457, 312081, 115368, 79076, 178408, 101463, 252636,
    19255, 319395, 162699, 292486, 299635, 39111, 210804, 311587, 298843, 150351, 272206, 309042,
    150386, 46941, 227906, 244750, 270944, 127921, 306588, 127976, 153865, 251794, 227985, 101630,
    128038, 47005, 312159, 45498, 163018, 213341, 253818, 322287, 171770, 276348, 115739, 271048]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [35092, 51551, 39155, 217011, 84740, 79167, 47078, 58958, 25425, 66, 35565, 8145, 25481, 92301,
    118152, 25794, 203176, 140, 76650, 277969, 118931, 91150, 20265, 212484, 69938, 31656, 184916,
    32264, 168647, 39370, 192658, 168026, 70109, 59657, 118522, 8464, 79829, 59160, 8206, 36429,
    32723, 20502, 25609, 521, 59280, 36381, 49540, 70173, 104136, 118600, 108764, 276699, 70274,
    374, 198648, 60465, 39848, 283229, 74873, 82427, 156433, 39535, 100731, 47434, 48470, 234909,
    116068, 39607, 154805, 25976, 100618, 39517, 166601, 60129, 287527, 168732, 9920, 198791,
    75169, 216290, 302944, 224274, 30096, 53524, 47657, 206777, 271445, 51210, 253829, 116728,
    203341, 85336, 70869, 27394, 145413, 131134, 91358, 91475, 76972, 9196, 75978, 236103, 40460,
    185764, 60563, 145764, 175417, 104188, 100497, 120461, 110711, 241916, 84960, 3574, 85924,
    155270, 152201, 166720, 222421, 96390, 11979, 141404, 103182, 136992, 205075, 112192, 30308,
    204846, 208540, 72234, 79714, 155326, 34356, 136365, 48181, 232287, 169470, 169653, 93516,
    51046, 77774, 63589, 55581, 72379, 41156, 186155, 23754, 181040, 232599, 269454, 87547,
    225315, 159156, 182387, 290847, 148238, 184870, 159889, 136513, 223885, 294216, 297332,
    161845, 174559, 142116, 190276, 303368, 19884, 288236, 271774, 135267, 150628, 323716]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [25292, 154027, 74586, 35129, 165411, 8121, 39178, 115886, 163169, 82236, 249739, 25457, 52105,
    51623, 59033, 198660, 246134, 35654, 32768, 70917, 173770, 151206, 45979, 181867, 96350,
    102924, 202131]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [25292, 28273, 74586, 165411, 39170, 45709, 277654, 82236, 115886, 35885, 249739, 231879, 59033,
    120426, 8425, 240189, 136584, 155159, 246134, 159, 184930, 32768, 173770, 27542, 181865,
    174890, 37331, 245132, 63490, 12588, 83904, 318848]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [25292, 74519, 74586, 35129, 165411, 8121, 231879, 115886, 163169, 25358, 47096, 59033, 120426,
    20388, 240189, 198660, 70216, 35654, 52853, 96052, 28578, 27542, 194159, 222393, 271244,
    85675, 120527, 102924, 62784, 208396, 37799, 13772, 303430]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [28273, 74519, 47096, 8121, 231879, 8490, 35885, 29097, 20388, 120426, 240189, 155159, 115833,
    163128, 52603, 94601, 173770, 9021, 139061, 32768, 123143, 52853, 8980, 123104, 45979, 145619,
    27542, 102626, 137169, 194159, 138534, 138343, 145817, 10455, 120527, 102924, 224595, 111530,
    4577, 320246, 121122, 303359, 163035]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [35092, 79167, 8119, 47078, 217011, 84740, 25359, 28273, 8145, 35565, 66, 58958, 118152, 76650,
    109765, 25794, 231879, 141165, 184061, 277969, 69938, 91150, 198525, 70109, 20265, 52065,
    104430, 184916, 59657, 185654, 8206, 277654, 120426, 70274, 35885, 8288, 70449, 228179, 8490,
    521, 118600, 36546, 39535, 154805, 70501, 102627, 374, 100731, 52853, 175189, 39848, 52429,
    123104, 31882, 32768, 102847, 60129, 59872, 168732, 142656, 178974, 173770, 76972, 9021,
    39517, 102385, 218735, 229119, 53524, 138343, 152094, 96184, 203341, 145385, 91358, 25976,
    29118, 287527, 276699, 175222, 194159, 138534, 224274, 229519, 30096, 243988, 199063, 37331,
    265396, 86585, 62477, 62505, 204903, 103452, 217715, 33926, 2900, 48181, 22847, 72379, 85336,
    102356, 92706, 8951, 240189, 27542, 71750, 104188, 189207, 48748, 120461, 145817, 152068,
    214082, 54526, 3576, 116271, 29040, 157858, 77537, 79400, 101721, 197092, 288704, 129919,
    95247, 208455, 294570, 11979, 97050, 117002, 245132, 30316, 41282, 94247, 3788, 211391,
    131861, 111530, 244598, 123669, 205821, 13498, 179156, 72234, 79714, 155326, 223428, 158814,
    152604, 105393, 147318, 138448, 259646, 86774, 55571, 194394, 103543, 23754, 242285, 214693,
    269454, 87547, 94794, 207496, 250104, 5556, 250115, 42241, 5640, 65356, 143930, 166277,
    274542, 290930, 327836, 184666, 109394, 159889, 217766, 264629, 189589, 44374, 264757, 263613,
    174545, 155997, 210543, 326788, 326805, 264935, 213852, 99742, 193187, 188896, 135267, 156323,
    163035, 323716, 192593]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [39155, 92301, 31656, 140, 192658, 212484, 181792, 168026, 245078, 184930, 249739, 33519,
    173471, 70131, 32264, 59033, 31741, 70173, 8370, 50740, 108764, 20502, 100403, 47434, 288246,
    104136, 25609, 31793, 100618, 103117, 20941, 9920, 198791, 240196, 141300, 302944, 174890,
    206777, 84960, 155270, 105264, 12481, 91163, 59160, 36381, 8425, 70869, 94601, 145413, 59572,
    91475, 204131, 283229, 9733, 181865, 283525, 216323, 53440, 240282, 49022, 22695, 152327,
    213733, 83293, 169653, 253829, 93516, 116728, 51085, 290847, 166966, 148238, 225803, 134018,
    130208, 142116, 134721, 19884, 326830, 293971, 288236, 271774]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [8097, 39155, 92301, 25272, 31648, 140, 228167, 20179, 230861, 168026, 249739, 184930, 8864,
    261484, 173471, 107443, 292, 31741, 20522, 1111, 108764, 59160, 36381, 454, 203348, 102744,
    173684, 288246, 240196, 141300, 263183, 53440, 105264, 12481, 8425, 32762, 52363, 52408, 8980,
    59572, 52779, 151780, 75886, 74761, 259298, 46023, 100497, 100329, 147018, 124337, 240282,
    13947, 147161, 213733, 182332, 83293, 13537, 93516, 37812, 30627, 34507, 132671, 209024,
    326291, 322062, 317819, 266519]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [51551, 92301, 140, 31656, 192658, 74519, 168026, 249739, 49950, 70257, 212484, 107443, 70173,
    173471, 35908, 33273, 223961, 59280, 198648, 47403, 234909, 59160, 36381, 25609, 29097, 31793,
    20979, 74873, 9920, 156433, 271453, 85924, 228199, 104136, 74800, 94508, 8980, 145413, 59572,
    145619, 204131, 100618, 283229, 96027, 137169, 216290, 166154, 131278, 167285, 10455, 206777,
    84960, 23134, 123623, 240994, 121471, 120527, 29643, 199216, 100329, 23377, 230839, 93462,
    86477, 258867, 297987, 93516, 116728, 49099, 30627, 186155, 290847, 164402, 326291, 121122,
    142116, 303359, 216748, 303368, 167789, 183174, 68813, 103964, 68956, 299246, 19884, 189710,
    288236, 198396, 45548, 271774]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [35104, 207104, 31648, 32304, 74519, 49950, 69984, 39361, 20522, 104433, 8864, 32739, 107443,
    35908, 292, 217464, 79664, 70173, 168804, 288246, 8281, 59280, 47403, 249179, 35185, 228199,
    203348, 20979, 237027, 32799, 145627, 163283, 276356, 167285, 26573, 123895, 121471, 119036,
    147527, 31741, 91163, 104136, 94508, 39668, 52408, 1286, 8980, 91475, 145346, 9920, 141296,
    72475, 166154, 131278, 181997, 129961, 53440, 61330, 10455, 257580, 40521, 151481, 281361,
    240994, 85924, 48023, 93630, 111399, 23377, 111007, 71550, 112210, 230839, 72809, 83688,
    124337, 105264, 49022, 152327, 147161, 138440, 213733, 211966, 121808, 49099, 30627, 106214,
    326291, 266519, 121122, 228729, 303368, 141080, 312788, 68956, 314134, 99671, 123040, 297524,
    299246, 189710, 288236, 45548, 271774, 306684, 45643]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [51551, 79167, 8121, 47078, 217011, 84740, 92301, 198460, 74519, 25425, 31656, 47096, 35565,
    8145, 277969, 69938, 25481, 76650, 51571, 91150, 8267, 192658, 28375, 20265, 59158, 70274,
    102344, 184916, 115833, 120426, 107443, 51913, 59657, 52065, 118522, 70257, 165449, 70109,
    115857, 168026, 25660, 20668, 168673, 36366, 36431, 374, 118547, 52105, 20379, 49498, 245,
    144390, 8490, 224115, 52603, 39848, 39517, 70173, 104136, 29097, 59280, 123143, 230680, 52853,
    229210, 9568, 223961, 198648, 100731, 116317, 1443, 168819, 9390, 277682, 110167, 188970,
    102626, 8980, 9196, 165692, 168787, 33263, 60255, 36614, 168732, 74873, 156433, 237577,
    263721, 96350, 155159, 40054, 131633, 97259, 72379, 224060, 39535, 59572, 145466, 240189,
    28578, 100618, 60129, 75169, 216290, 131278, 145764, 1774, 110559, 124250, 172207, 53279,
    36214, 241916, 271244, 110747, 121463, 109575, 85924, 112117, 102924, 30316, 224595, 278141,
    184626, 51046, 138448, 49099, 111203, 4577, 218261, 74800, 36566, 224140, 94508, 96184, 85338,
    52409, 48470, 145413, 987, 52652, 91358, 25976, 145619, 116365, 122334, 76972, 10000, 27542,
    10287, 236103, 84850, 194159, 104188, 93571, 2071, 60977, 180269, 266287, 29222, 242142,
    71283, 48748, 120461, 222385, 152037, 110711, 30096, 40496, 214082, 10455, 206777, 271453,
    29589, 3555, 54526, 240994, 79400, 61145, 85965, 269041, 218228, 208176, 11379, 199553, 71550,
    63142, 230837, 192841, 41282, 75494, 61616, 63175, 72129, 224926, 208396, 72332, 130881,
    55581, 152680, 37799, 46503, 103543, 13768, 186155, 23754, 232599, 325154, 97999, 98147,
    320246, 197755, 250307, 250363, 56357, 226121, 306957, 302091, 136146, 271629, 319166, 304461,
    17410, 121122, 294216, 297332, 303368, 167789, 272090, 68956, 213842, 19884, 150617, 288236,
    45548, 135267, 323716]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [35092, 58958, 25794, 118152, 163169, 8206, 35885, 39370, 70216, 36381, 32723, 95819, 108764,
    25358, 31882, 20388, 36735, 228272, 223679, 62784, 66, 51804, 27379, 20502, 25609, 231196,
    47397, 70869, 10054, 154805, 166601, 9368, 276699, 3267, 51210, 61135, 184345, 100329, 23254,
    261530, 11979, 224590, 30332, 224494, 248745, 48181, 77774, 41156, 181040, 225315, 225751,
    277642, 142116, 68813]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [35092, 118152, 25794, 163169, 8206, 231879, 35885, 152544, 25359, 228179, 31882, 47403, 70869,
    96027, 184345, 66, 20502, 25609, 20443, 32768, 198700, 101682, 234909, 48521, 154805, 29118,
    276699, 96283, 138534, 138343, 145817, 152094, 29643, 199216, 100329, 261530, 274122, 11979,
    116994, 79714, 48181, 13616, 77774, 63589, 108068, 208672, 181040, 225315, 262365, 142116,
    303359, 234373, 68813, 312070, 163035]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [25358, 32723, 25785, 240921, 8202, 95819, 35885, 51804, 70216, 163169, 31688, 27379, 31882,
    60337, 8349, 28427, 228179, 20388, 20443, 47397, 101682, 9368, 77388, 199471, 61135, 184345,
    66, 150803, 33273, 20502, 25609, 231196, 59564, 60465, 198700, 234909, 154805, 166192, 138343,
    145817, 51210, 79379, 29643, 199216, 23254, 93621, 86451, 229366, 37439, 185925, 224494,
    248745, 208236, 108068, 181040, 225751, 119306, 56838, 277642, 262365, 121194, 142116]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [74547, 25359, 25785, 104447, 8202, 28427, 70406, 95819, 35885, 27379, 163169, 47397, 313933,
    163283, 228179, 20443, 101682, 28723, 70783, 9368, 77388, 276699, 166154, 199471, 61135,
    184345, 105108, 39200, 25609, 231196, 198700, 85511, 48521, 214155, 96027, 143056, 138343,
    145817, 154698, 79379, 29643, 199216, 216416, 163422, 63759, 136799, 86451, 224494, 208236,
    13616, 63589, 108068, 208672, 225751, 159779, 66127, 56838, 277642, 278581, 260493, 303359,
    234373, 163035]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [35092, 47078, 35104, 198460, 25359, 8145, 35565, 74519, 28273, 129786, 31648, 118152, 76650,
    70109, 28391, 8267, 231879, 277969, 20379, 8202, 69984, 39200, 102344, 20443, 35908, 70257,
    51913, 20522, 228179, 47602, 217464, 59514, 45722, 271489, 49498, 107443, 224060, 374, 184916,
    120426, 8490, 51946, 33519, 70053, 8724, 104433, 35885, 25660, 104136, 223961, 79664, 103090,
    60337, 32768, 52853, 39848, 71008, 39535, 198648, 131134, 279483, 1286, 35232, 163283, 9920,
    228199, 70173, 59280, 100731, 28723, 224115, 32799, 29118, 39517, 59872, 70578, 119787,
    276699, 21575, 96027, 94508, 47403, 60127, 1451, 116365, 9196, 313933, 27542, 188970, 166154,
    4796, 1774, 138343, 123895, 10455, 4856, 85924, 249411, 36566, 198700, 39668, 48510, 9059,
    48470, 8980, 20979, 91358, 237027, 48521, 25976, 145627, 240189, 253535, 151780, 102385,
    276356, 165823, 163478, 131278, 172161, 29468, 173742, 104188, 129961, 229519, 199063, 271453,
    54467, 122423, 121471, 35701, 241391, 199216, 157858, 172325, 152201, 48023, 182034, 63142,
    93462, 265396, 54908, 3793, 124098, 97259, 49022, 132086, 240448, 129741, 229621, 199360,
    211966, 223428, 138448, 175605, 103539, 4760, 85338, 144449, 59686, 217203, 145466, 987,
    203360, 91475, 80847, 194159, 242000, 48748, 145817, 214082, 154698, 244450, 61487, 152094,
    26626, 240994, 10647, 75394, 29643, 154078, 119036, 147535, 288704, 61145, 261530, 163524,
    252257, 95247, 216416, 55875, 111399, 23377, 141404, 71550, 30316, 224595, 230837, 41282,
    61616, 204830, 63802, 105108, 72809, 86551, 86585, 278141, 37493, 72129, 32082, 62477, 13498,
    61721, 2882, 124782, 12439, 237773, 91685, 242090, 86618, 79714, 61768, 105393, 147318,
    208236, 13616, 4463, 32110, 4546, 55581, 37799, 41594, 30627, 61851, 11641, 221806, 236631,
    244078, 82059, 109618, 290827, 299323, 232959, 200582, 287669, 101178, 197755, 209283, 299205,
    301361, 266468, 262417, 267432, 285620, 260493, 231642, 197520, 182895, 309669, 243254,
    121122, 294216, 263613, 114812, 303359, 216748, 303368, 234373, 18433, 68956, 99320, 314134,
    202557, 326805, 227697, 230191, 196207, 123040, 270912, 299246, 153919, 285898, 150617,
    288236, 198396, 45548, 271774, 156323, 163035, 319703, 192593]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [51551, 8121, 217011, 207104, 79167, 84740, 25481, 52065, 192658, 91150, 292, 36366, 168026,
    49950, 70274, 20265, 8288, 59657, 173770, 69938, 36546, 31793, 9568, 74873, 156433, 145764,
    72379, 31882, 29097, 74800, 59572, 100618, 236060, 168732, 206602, 216290, 71283, 120461,
    222385, 30096, 40496, 206777, 110747, 79379, 77537, 230475, 11979, 48187, 194394, 152680,
    4577, 186155, 23754, 290847, 312070, 19884, 323716]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [21, 8119, 207104, 84740, 32304, 204098, 292, 52065, 279, 8288, 49950, 8281, 39361, 32739,
    237467, 39890, 20265, 28838, 198525, 70449, 454, 59657, 8864, 249179, 35185, 69938, 36546,
    52652, 3181, 116271, 37331, 72379, 166088, 92706, 70709, 1684, 154805, 288246, 157689, 120461,
    30096, 48624, 151481, 79379, 29631, 77537, 191263, 40804, 51014, 147161, 138440, 224877,
    179156, 158814, 62948, 235088, 225313, 106214, 166277, 200701, 274665, 228729, 156036, 299565,
    312070, 99742, 323716, 306684, 319984]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [51551, 217011, 84740, 279, 25481, 52065, 192658, 91150, 36366, 168026, 32739, 47096, 836, 9568,
    20265, 27379, 59657, 9368, 59784, 51897, 36546, 231196, 85511, 230680, 70709, 107555, 181976,
    60563, 145764, 86451, 199595, 72379, 29097, 60016, 166502, 92807, 70783, 52603, 100618, 76972,
    236060, 166612, 237577, 206602, 216290, 198896, 71283, 120461, 40496, 206777, 110747, 231278,
    123922, 79379, 54575, 61135, 241618, 77537, 10783, 230475, 85965, 163422, 53745, 94697,
    156491, 184626, 73043, 235088, 152680, 4577, 63717, 186155, 23754, 87450, 225751, 159779,
    109236, 236511, 251089, 76494, 119612, 299565, 127626, 19884, 323716]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [51551, 21, 207104, 32304, 204098, 292, 8288, 70414, 49950, 36366, 35845, 39361, 27379, 32739,
    39890, 94373, 129305, 29097, 258822, 93320, 35185, 249179, 231940, 237577, 198896, 235088,
    4591, 279, 92313, 245978, 230680, 70709, 93341, 3181, 71283, 48624, 79379, 54575, 29631,
    77537, 146228, 199595, 63171, 94697, 96468, 156491, 62948, 152680, 29995, 225313, 109236,
    200701, 82717, 299471, 161500, 44754, 295498, 292550, 306684, 319984]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [35092, 21, 28273, 25236, 129786, 228167, 51584, 109765, 92988, 184061, 277654, 292, 8281, 8288,
    115833, 20522, 212485, 49950, 47117, 228179, 204098, 510, 45739, 198525, 217464, 141207,
    51913, 145141, 32762, 454, 8546, 129305, 248634, 8864, 39361, 79664, 189190, 207949, 240106,
    8852, 280364, 48415, 28594, 165782, 230401, 48073, 100442, 85338, 102822, 76946, 76764, 9397,
    9329, 59872, 94508, 77363, 93386, 47403, 207722, 52429, 28629, 129604, 93341, 142840, 39890,
    92706, 145346, 70578, 961, 204585, 142656, 194204, 116365, 29118, 1227, 256864, 276699, 60292,
    76786, 35185, 102627, 203348, 240800, 70608, 9877, 102753, 39535, 60008, 203341, 213356,
    205895, 151030, 9477, 261503, 9265, 123104, 48553, 39668, 249179, 109962, 102356, 8980, 1684,
    198716, 39850, 151318, 240189, 9099, 53124, 85584, 145659, 80561, 10810, 124033, 4822, 157791,
    22378, 116868, 138343, 243988, 121471, 122444, 199216, 120294, 52779, 52660, 151780, 110189,
    35292, 143600, 157689, 214270, 253946, 60773, 60798, 151839, 72502, 198896, 242106, 194159,
    242000, 77989, 53440, 229519, 10455, 40521, 199063, 47446, 61487, 212570, 156945, 281361,
    116271, 23134, 22411, 29631, 123164, 224255, 172313, 41258, 240228, 241408, 26689, 77537,
    171897, 37331, 288704, 207156, 208117, 189207, 144983, 61408, 48624, 181680, 151481, 4856,
    10647, 26674, 157858, 166185, 10673, 146967, 104665, 146264, 265396, 94247, 63175, 249411,
    124337, 147046, 147560, 117213, 183734, 41431, 102441, 276774, 54094, 244598, 224825, 208578,
    37631, 131977, 138440, 2854, 13498, 194367, 179053, 252741, 151713, 111884, 156805, 143515,
    151296, 105393, 245491, 22049, 254096, 208354, 103036, 4416, 231350, 180312, 208254, 75350,
    100863, 112251, 63764, 109548, 204846, 3793, 96468, 72110, 197950, 191354, 105131, 207143,
    11470, 158369, 299021, 86983, 141589, 55155, 93711, 111582, 229409, 93739, 80970, 248372,
    111061, 62357, 214362, 55313, 33901, 218008, 55990, 78139, 224791, 4958, 254074, 241974,
    168502, 4089, 199289, 12373, 156978, 40835, 135461, 124490, 11479, 111664, 131957, 50288,
    147161, 5024, 138997, 97430, 282781, 129741, 107727, 237706, 12542, 260510, 32999, 27904,
    37685, 197602, 63534, 151756, 292568, 111957, 121808, 145888, 146554, 22847, 105391, 12691,
    103045, 54102, 12780, 232343, 146680, 30646, 269258, 261515, 198996, 189933, 237524, 39006,
    63156, 82631, 204830, 158769, 124369, 32082, 224772, 40653, 55220, 203600, 103438, 123669,
    158412, 72919, 46393, 102135, 30573, 284811, 152544, 41489, 48187, 194370, 82522, 112563,
    139050, 263236, 207740, 199768, 83364, 137388, 175952, 316809, 30843, 244837, 274357, 307714,
    159233, 263870, 155392, 316779, 78386, 108659, 281722, 244099, 225444, 64926, 322843, 304528,
    105948, 197131, 275895, 320004, 147857, 322917, 326930, 269100, 207496, 179477, 241045,
    299303, 145103, 5556, 239590, 250115, 157052, 299323, 137490, 200401, 205283, 290689, 220093,
    237332, 65198, 5709, 314018, 106214, 193386, 200454, 176410, 132729, 169846, 309478, 297920,
    172736, 184666, 174074, 276431, 292609, 24001, 309977, 24031, 148268, 159797, 284869, 42539,
    244624, 285390, 200582, 292649, 197755, 326291, 322062, 169993, 174168, 258858, 233172,
    249244, 272615, 322803, 42651, 250281, 133106, 174232, 15327, 299205, 136173, 283393, 140693,
    134136, 134155, 284506, 75723, 57177, 326962, 205554, 226888, 57416, 322652, 228704, 325170,
    114199, 7417, 187522, 114208, 244191, 140816, 135692, 114275, 218018, 255173, 243118, 140834]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [281057, 217821, 114416, 262520, 277160, 57704, 316954, 283501, 122898, 84564, 155872, 7644,
    289570, 44372, 75735, 190938, 7734, 321082, 17286, 326989, 244517, 121122, 179856, 247357,
    68301, 288369, 265193, 268583, 17584, 296794, 228729, 263613, 227166, 81674, 280214, 46747,
    134693, 281427, 171138, 328149, 78822, 260983, 197431, 327019, 294730, 195989, 127442, 188074,
    18450, 324029, 262886, 314134, 162410, 326805, 264935, 127589, 284541, 193146, 24839, 285068,
    44973, 120203, 115262, 291369, 94105, 255837, 234432, 18860, 247675, 150140, 318568, 196824,
    263402, 46867, 99554, 312081, 328954, 253108, 108458, 281457, 101510, 196152, 119734, 279044,
    299635, 115531, 123040, 216190, 298843, 309042, 150394, 247805, 171612, 270944, 107254,
    166436, 227985, 310433, 129076, 275704, 189710, 156323, 315692, 150652, 45562, 211082, 178864,
    183583, 156385, 268042, 271033, 69837, 19956, 192593, 306684, 271048, 45643, 178909, 273472]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [69872, 217011, 8119, 8097, 47078, 31648, 69938, 25359, 118152, 8206, 20265, 168002, 141165,
    32304, 192620, 20179, 27426, 29082, 8449, 104433, 92327, 109840, 48327, 269029, 26310, 70449,
    33458, 150845, 184035, 74726, 184916, 74701, 31741, 521, 93268, 79194, 118538, 8490, 120426,
    287527, 32768, 9021, 283149, 35908, 217667, 1060, 1170, 116793, 38867, 85485, 178974, 150990,
    374, 178978, 245996, 91358, 1647, 116249, 253535, 33999, 39836, 96184, 144449, 1286, 8951,
    32799, 26080, 28877, 102385, 173684, 10022, 276362, 96027, 145372, 166088, 52511, 168336,
    25976, 1619, 102744, 147440, 263183, 137083, 163377, 184549, 10754, 54908, 105110, 105264,
    199321, 71199, 21230, 52408, 145385, 30013, 28723, 45941, 70823, 93085, 46262, 84923, 166614,
    60940, 53463, 145817, 23206, 101721, 71972, 147018, 41282, 75494, 116623, 313497, 3686, 3788,
    37453, 53890, 186086, 163719, 132097, 163747, 158726, 26976, 147318, 22858, 138448, 168837,
    184478, 70757, 154805, 156819, 301025, 271204, 223405, 224272, 214082, 32846, 53555, 102784,
    75394, 241391, 173884, 261593, 54866, 144512, 3869, 63224, 2677, 230719, 136256, 39013,
    236166, 111769, 12515, 124795, 158788, 263698, 79714, 122200, 83296, 294136, 147346, 241268,
    218573, 141681, 13693, 185989, 135495, 83979, 73204, 301681, 208895, 34507, 14472, 209024,
    65356, 125321, 125335, 159606, 166277, 274542, 273557, 191789, 290930, 42384, 233117, 89219,
    299982, 89281, 258280, 68019, 277206, 230041, 90105, 308366, 117876, 312788, 267790, 326788,
    213831, 107015, 19162, 307659, 227717, 99742, 81804, 307420, 107108, 202908, 115559, 272202,
    150369, 127976, 150561, 297524, 47005, 293969]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [79167, 25272, 49816, 58958, 66, 27317, 277969, 59227, 8145, 59052, 32288, 203218, 36546,
    249739, 318, 109776, 130476, 8392, 237453, 70315, 1111, 1051, 100731, 102847, 143037, 74761,
    36492, 60129, 83033, 136671, 224548, 11296, 224151, 92410, 21650, 84874, 103086, 224195,
    175189, 228871, 91567, 22466, 131861, 131936, 13947, 244826, 144562, 266589, 59999, 45792,
    25753, 185630, 36704, 179071, 91232, 102782, 86173, 259298, 131183, 100626, 46023, 104188,
    120461, 29010, 247968, 208083, 23256, 240243, 136819, 189258, 30393, 86585, 240282, 205821,
    240949, 182332, 175719, 22764, 37665, 63933, 175807, 151769, 77731, 103509, 147338, 37812,
    37830, 72379, 87793, 94794, 176366, 14853, 315001, 326738, 234034, 101304, 68820, 74408,
    299246]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [25272, 49816, 92365, 207104, 51658, 58958, 184940, 51754, 8145, 8358, 59052, 224110, 8392,
    109776, 59227, 102345, 85188, 145422, 77127, 206552, 35649, 25557, 75850, 32684, 130476,
    143037, 240195, 224548, 70414, 1006, 1111, 26364, 75075, 145627, 120637, 52147, 228871, 77843,
    102782, 305207, 151277, 169296, 22466, 10796, 131861, 131936, 13479, 224877, 182332, 266589,
    150786, 151125, 224151, 52363, 25753, 224195, 35694, 179071, 91232, 86173, 259298, 29010,
    10217, 208083, 196356, 13947, 63418, 266673, 124966, 102172, 157012, 29933, 29946, 112039,
    72379, 119079, 41872, 164183, 132683, 42261, 186453, 139515, 315001, 119942, 327090, 171152,
    68956, 322330, 207655, 19743, 123408, 299238]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [25272, 33424, 207104, 35565, 27317, 35845, 28486, 32288, 28838, 424, 36546, 263655, 224052,
    318, 35649, 203218, 28391, 237453, 102345, 279, 32739, 256037, 76092, 1051, 100731, 70709,
    237027, 77127, 60354, 74761, 109776, 36492, 60129, 165474, 188970, 231281, 91567, 11296,
    266589, 70173, 21335, 45792, 92410, 21650, 54246, 95278, 145627, 47730, 311446, 228871, 35680,
    55023, 224877, 59179, 59999, 198700, 9324, 20979, 84874, 987, 45979, 25753, 120637, 120320,
    124578, 91232, 86173, 100626, 184504, 29010, 180284, 119036, 191263, 93462, 277345, 86585,
    147590, 40804, 62505, 5017, 63418, 51014, 205821, 119934, 222373, 244826, 266673, 152485,
    242090, 151769, 77731, 147338, 2978, 72379, 87793, 290831, 42261, 125385, 329126, 217783,
    149465, 189643, 177882, 90553, 68820, 299565, 68956, 259037, 216147, 75751, 128038, 299246]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [25272, 49816, 207104, 33424, 51658, 51754, 47166, 334, 35845, 28838, 465, 130476, 318, 28391,
    224060, 203218, 102345, 256037, 85188, 77127, 279, 92313, 237453, 75850, 32739, 20443, 1051,
    35649, 987, 165474, 188970, 91567, 266589, 25557, 9324, 1311, 20979, 82241, 237027, 75075,
    145627, 46216, 120637, 311446, 240195, 102782, 169296, 258866, 55023, 3808, 224877, 265569,
    76092, 21335, 151127, 198700, 47224, 145422, 21394, 94196, 35694, 83454, 259298, 184504,
    180284, 277345, 86585, 40804, 62505, 5017, 63418, 79914, 266673, 263212, 305085, 151769,
    147338, 164183, 87793, 186453, 15078, 217783, 307162, 315001, 119942, 299464, 303536, 114812,
    44638, 327090, 270672, 68956, 267854, 108423, 167956, 320714, 173448, 123408, 299246, 163093]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [25272, 8119, 8097, 69938, 25359, 141165, 118152, 207104, 48296, 92365, 49816, 47166, 20179,
    51658, 211142, 334, 76666, 224052, 8358, 51754, 26310, 95806, 35908, 49904, 116013, 75850,
    92313, 102345, 25557, 206987, 29082, 130476, 109840, 245806, 269029, 74788, 222327, 59535,
    173470, 115959, 231196, 85188, 245982, 145422, 94172, 70449, 521, 1319, 1210, 70406, 118538,
    35649, 230866, 178978, 21404, 253535, 217581, 143037, 213102, 198648, 47224, 76127, 52511,
    46216, 77127, 185630, 131085, 39836, 60279, 70823, 85372, 75075, 145627, 808, 71105, 222693,
    221522, 180795, 276362, 48731, 224151, 198692, 52408, 145372, 116793, 82241, 45979, 120637,
    70847, 122036, 188970, 118207, 96025, 240195, 77414, 190622, 76092, 1006, 217667, 28672,
    145385, 35623, 144449, 30013, 52882, 218205, 1311, 91396, 94196, 84935, 302945, 151277,
    219436, 240995, 75394, 163516, 61579, 55809, 96328, 37453, 83742, 62436, 154173, 249831,
    110275, 21335, 151127, 82958, 26346, 38883, 48521, 28579, 30021, 9900, 52218, 165815, 301025,
    84923, 100466, 179071, 190584, 116453, 54538, 180284, 241391, 172321, 169296, 173884, 10754,
    224548, 10796, 261593, 240243, 54908, 258866, 71552, 224622, 41665, 3686, 197637, 51383,
    237753, 39013, 225039, 63418, 224877, 37658, 246129, 260533, 147189, 146471, 174959, 157012,
    12718, 138449, 112004, 184478, 244795, 1585, 28882, 271204, 96216, 190716, 60940, 102782,
    156746, 71920, 10217, 23206, 22466, 86300, 196356, 184521, 105110, 2677, 189816, 12260,
    158604, 105198, 55278, 62389, 217194, 204880, 158646, 142922, 122131, 279467, 116659, 236166,
    218705, 23604, 301847, 266673, 229458, 111769, 120773, 78226, 105326, 163719, 143076, 124795,
    137351, 175384, 263212, 175807, 62711, 46447, 73002, 122200, 158726, 12750, 37097, 294136,
    29946, 265569, 141681, 96872, 83887, 152692, 120845, 72379, 119079, 41872, 164183, 301681,
    5310, 329332, 319805, 317056, 289161, 194578, 290368, 214902, 186453, 125335, 188607, 108262,
    125350, 164366, 42499, 316828, 182574, 143286, 200701, 88050, 284761, 164486, 98899, 299982,
    286869, 67818, 307160, 315001, 119942, 75708, 299464, 307710, 49697, 311857, 149228, 275375,
    187591, 252980, 234034, 134416, 277206, 277243, 313075, 263385, 114812, 327090, 90105, 7886,
    277964, 31384, 281238, 104415, 68956, 202604, 118876, 249488, 291257, 230156, 306171, 234542,
    123007, 107015, 167956, 107108, 202908, 239250, 109332, 150369, 196252, 312114, 19743, 295887,
    123408, 95622, 299238, 35080, 118109, 163093, 128184, 100172]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [69872, 27245, 217011, 8202, 28391, 58958, 20582, 27267, 184940, 8682, 206552, 25539, 213520,
    342, 306334, 9835, 31741, 59052, 120426, 228871, 150990, 79194, 150786, 1645, 287527, 60750,
    8451, 8490, 32684, 110002, 1060, 45941, 32799, 26080, 168336, 28877, 52147, 33999, 224195,
    93085, 236576, 3788, 2834, 132097, 59227, 465, 32768, 1111, 245996, 116232, 26364, 9021,
    29132, 172137, 35694, 166614, 141471, 53555, 184549, 101721, 71972, 144512, 237651, 193350,
    158788, 11524, 305085, 91720, 185520, 2926, 112039, 135495, 104307, 299338, 303879, 205528,
    258280, 276574, 263354, 171126, 58475, 325057]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [43, 27245, 217011, 74547, 25471, 58958, 35548, 35174, 100217, 27267, 28308, 8682, 206552,
    70277, 244562, 154322, 342, 25539, 32333, 217567, 198479, 79194, 150786, 59052, 21694, 231940,
    228871, 150986, 35861, 31741, 287527, 239370, 184035, 120426, 70330, 28508, 465, 32684, 70090,
    103077, 224195, 39657, 60750, 3632, 163653, 199595, 3788, 143161, 150831, 110300, 52363,
    96240, 116232, 1645, 118249, 141225, 33588, 185058, 185747, 83454, 244804, 236576, 40175,
    169365, 237651, 242168, 280393, 35353, 2834, 112039, 242391, 186357, 235175, 281174, 7784,
    57858, 171126, 328681, 24827, 58475, 289732]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [69872, 31648, 8202, 33424, 35174, 28391, 35845, 130961, 279, 100217, 76693, 256037, 35861,
    20443, 92327, 93268, 28838, 465, 59438, 38867, 1647, 150990, 120426, 32739, 253519, 71199,
    20979, 48572, 35232, 10022, 70630, 31741, 1051, 9324, 1165, 1170, 987, 26080, 116253, 9021,
    231940, 300555, 166614, 2819, 8490, 32768, 70757, 52921, 45941, 26364, 32799, 283149, 141471,
    83454, 147440, 244804, 50987, 305205, 53555, 228320, 102784, 101721, 144512, 277345, 3788,
    112424, 218573, 132690, 15078, 258280, 226835, 7784, 230041, 303536, 308366, 99742, 320714]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [69872, 27245, 74547, 8202, 33424, 28308, 28391, 35174, 20582, 115995, 27267, 130961, 100217,
    50759, 129595, 342, 45774, 198479, 306334, 256037, 253519, 9835, 79194, 154322, 59438, 26056,
    20979, 48572, 239370, 60750, 35861, 32684, 70090, 110300, 987, 103077, 38867, 837, 52147,
    231940, 168381, 300555, 163653, 2819, 242181, 205818, 91720, 465, 8490, 32739, 20443, 9324,
    47421, 52921, 141236, 26364, 32799, 218178, 60156, 25886, 10022, 31958, 29132, 185747, 60762,
    141471, 154849, 244804, 40175, 53555, 2834, 96592, 4218, 152464, 154135, 211966, 145919,
    208351, 185977, 2926, 112039, 73338, 189348, 258280, 226834, 130215, 68048, 255341, 7784,
    263354, 312812, 58475, 289732, 325071]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [69872, 8119, 47078, 31648, 74519, 25359, 74701, 207104, 118152, 8206, 168002, 33424, 51656,
    277969, 32304, 69984, 28391, 266589, 35845, 92327, 27424, 25809, 104433, 32288, 224060, 279,
    92313, 28838, 26310, 223961, 32739, 51946, 70246, 48327, 102345, 35908, 256037, 203218,
    150845, 269025, 59272, 184916, 36341, 20443, 237453, 59179, 374, 118538, 8490, 9021, 217577,
    82910, 206362, 70173, 74829, 1451, 70630, 32768, 20979, 70709, 77127, 757, 906, 21504, 318,
    28723, 59699, 38867, 35232, 59958, 150990, 120426, 245978, 1051, 52853, 1060, 1170, 987,
    91358, 25976, 145627, 116253, 253535, 165474, 27542, 10022, 168804, 21575, 96025, 131278,
    198700, 92410, 21265, 32799, 120637, 1619, 188970, 124578, 83109, 214082, 206516, 91567,
    10754, 54908, 258866, 3808, 138448, 70414, 76092, 144449, 30013, 1284, 237027, 26080, 168336,
    45979, 124201, 156871, 120692, 152094, 79379, 217277, 116595, 54866, 105108, 41389, 136256,
    39013, 63418, 224877, 244826, 152485, 242090, 61768, 97583, 211929, 223428, 158726, 218573,
    36826, 230680, 59686, 45941, 1647, 48572, 156819, 231940, 165823, 94196, 72475, 166154, 60940,
    124048, 94616, 145817, 75385, 71876, 180284, 102784, 75394, 35701, 241391, 54575, 33728,
    107593, 241618, 101721, 172325, 119036, 191263, 41282, 144512, 277345, 63802, 86547, 86565,
    86585, 237794, 147590, 40804, 40853, 5017, 79914, 81056, 104831, 51026, 249935, 240588,
    152464, 266673, 81147, 112424, 124795, 40998, 147338, 158479, 208236, 141681, 55571, 97697,
    138850, 37799, 41151, 54221, 135495, 325551, 225313, 232718, 87793, 317097, 109197, 65356,
    274542, 125385, 148153, 101178, 15078, 200701, 207222, 170103, 217783, 134188, 122875, 187631,
    241490, 149465, 244501, 230041, 177793, 114812, 44754, 294400, 156036, 195888, 295498, 68956,
    267790, 267792, 329325, 190678, 259037, 108423, 324419, 227678, 320174, 81804, 99779, 320714,
    310417, 188896, 328805, 47005, 299246, 163035, 45595, 171770, 118136]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [35104, 35565, 27317, 20265, 69938, 192620, 70257, 74726, 20179, 79194, 130961, 59514, 109776,
    8449, 217667, 428, 263655, 36492, 70986, 231281, 100731, 48510, 3181, 11296, 31741, 45792,
    245996, 52409, 46216, 120320, 39725, 166614, 86173, 242056, 55023, 152327, 222373, 240448,
    229621, 71199, 21650, 145466, 36650, 235877, 93085, 276362, 9920, 181997, 54467, 240994,
    147018, 63224, 105264, 51014, 82047, 111769, 163719, 175384, 79714, 122200, 246024, 241268,
    96855, 4463, 2978, 264090, 191781, 299982, 263355, 312788, 18433, 99320, 319395, 99742, 39111,
    210788, 292988, 128038, 303496]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [49816, 35174, 69938, 20265, 39170, 198498, 334, 465, 47166, 20179, 79194, 130961, 74726, 31741,
    217667, 93268, 74654, 231196, 85188, 35649, 70449, 39836, 245996, 54246, 116793, 75075, 46216,
    173684, 240195, 193843, 163719, 5091, 29082, 71199, 178978, 96240, 1521, 228230, 141236,
    82241, 21394, 790, 93085, 276362, 223405, 173884, 3686, 206582, 274225, 308153, 111769,
    120773, 175384, 263212, 246158, 122200, 269327, 141704, 301681, 314346, 191781, 164486,
    299982, 299464, 218506, 312788, 99320, 267854, 49304, 107015, 227717, 99742]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [69894, 35104, 35565, 35174, 198460, 356, 70257, 27317, 93320, 20628, 79194, 130961, 36366,
    59514, 120314, 74726, 263655, 70986, 192620, 20379, 45722, 39200, 100731, 52409, 48510, 790,
    235877, 39725, 3181, 86173, 171887, 242056, 55023, 104136, 71199, 60016, 96240, 21650, 217203,
    145466, 21394, 36650, 91475, 93085, 9920, 129961, 71283, 48023, 3613, 199595, 221631, 265412,
    63216, 105264, 222373, 240448, 229621, 146437, 263212, 79714, 4463, 32430, 2978, 287669,
    299982, 161899, 216748, 136196, 312812, 18433, 99320, 183236, 49304, 319395, 39111, 292988,
    128038, 271774]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [8081]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [203125, 8119, 35174, 35861, 25359, 74519, 49816, 207104, 118150, 39170, 8202, 48296, 20179,
    47166, 342, 33424, 32304, 51656, 334, 35845, 28391, 69984, 32288, 100217, 279, 51754, 130961,
    35908, 51946, 59209, 32739, 102345, 28838, 92313, 29082, 256037, 465, 20443, 59438, 374,
    245806, 104433, 25809, 59272, 100287, 35649, 85188, 74788, 129595, 115959, 28723, 231196,
    245978, 1170, 8490, 59314, 253519, 228315, 145627, 104477, 150990, 228230, 20979, 1451, 9021,
    1210, 188948, 217581, 10022, 35623, 74821, 48572, 77127, 253535, 31958, 213102, 243902, 70414,
    269029, 60464, 47720, 1284, 85372, 46216, 116253, 82929, 59958, 96025, 74654, 198648, 1051,
    48060, 141236, 987, 52511, 60156, 283148, 122036, 145438, 231940, 80552, 276362, 244804,
    217667, 60127, 1165, 1311, 38867, 82241, 21394, 45979, 156819, 790, 906, 222693, 9864, 188970,
    3138, 144305, 302945, 129838, 172244, 63040, 206516, 152094, 224332, 54908, 129404, 81056,
    61768, 155385, 110275, 244795, 1521, 218205, 75075, 28579, 131085, 240195, 94196, 21708,
    141471, 1737, 102782, 32523, 219436, 180284, 180773, 3686, 3808, 212181, 83742, 87037, 30513,
    4218, 206582, 63418, 117333, 213724, 111187, 242090, 175384, 40999, 311392, 166137, 122200,
    158726, 174028, 21335, 151127, 32770, 52379, 30013, 59686, 59699, 52882, 52921, 82958, 45941,
    28882, 60762, 300555, 143131, 216880, 228320, 11229, 102784, 35701, 241391, 104233, 241618,
    169053, 101721, 173884, 196356, 41282, 224622, 62217, 277345, 3760, 63802, 194259, 55079,
    37502, 317467, 4929, 241965, 105198, 48966, 48981, 236150, 191389, 121521, 158646, 237753,
    142922, 40793, 274225, 51026, 152464, 266673, 111165, 111769, 120773, 78226, 143076, 112424,
    263212, 266292, 154135, 46447, 97583, 246158, 26976, 12750, 185977, 37097, 216918, 208228,
    141681, 62924, 55552, 32430, 97697, 206693, 269327, 112004, 232557, 41151, 141704, 219795,
    286582, 301681, 285358, 329332, 319805, 176128, 289161, 196491, 194578, 293192, 314346,
    148129, 191781, 73338, 65586, 254492, 220154, 101178, 15078, 200701, 302337, 164486, 67759,
    134170, 299449, 122875, 299464, 226834, 307710, 296323, 231257, 114348, 187541, 256202,
    261446, 275375, 201701, 281174, 68048, 277243, 7784, 90035, 174497, 229140, 311207, 114812,
    277964, 328681, 294400, 195888, 218506, 270672, 312812, 267786, 103971, 108423, 287489,
    320174, 267889, 239250, 320714, 189693, 102290, 150561, 123408, 192546, 328805, 239267,
    299238, 211012, 163035, 108542, 163093, 118136]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [69872, 31648, 25272, 8097, 69938, 28308, 130476, 266589, 92327, 203218, 93268, 237453, 1006,
    318, 26310, 32350, 173470, 70630, 45774, 185688, 39836, 31741, 118538, 223961, 75850, 145422,
    223428, 138448, 178978, 48731, 217979, 118249, 36735, 165823, 48748, 53055, 75394, 10754,
    144512, 2677, 39013, 122131, 79914, 299862, 225057, 81147, 211929, 77736, 119079, 87793,
    132690, 209068, 65356, 299982, 234034, 107015, 99742, 202908]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [69872, 74547, 27245, 25272, 8097, 141167, 28308, 69938, 59235, 115995, 20582, 76693, 45755,
    306334, 145422, 154322, 79232, 198790, 77414, 95806, 118538, 45774, 70090, 173470, 178978,
    9516, 221522, 239370, 41659, 163653, 91720, 198479, 51820, 75850, 47421, 837, 118207, 91396,
    168381, 10217, 75394, 184521, 41665, 2677, 23604, 49029, 2926, 119079, 209068, 188607, 114070,
    234034]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [8081]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [8081]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,7,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,5,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,7,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,5,-8) (1,1,0) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,3,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,3,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,1,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,3,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,1,-8) (1,1,0) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,1,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,7,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,5,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,7,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,5,-8) (1,1,0) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,3,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,3,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,1,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,3,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,1,-8) (1,1,0) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,1,-4) (1,1,0) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-1,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-3,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-1,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-3,-8) (1,1,0) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-1,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-5,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-7,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-5,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-7,-8) (1,1,0) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-3,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-1,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-3,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-1,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-3,-8) (1,1,0) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-1,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-5,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-7,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-5,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-7,-8) (1,1,0) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-3,-4) (1,1,0) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,7,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,5,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,7,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,5,-8) (1,1,0) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,3,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,3,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,1,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,3,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,1,-8) (1,1,0) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,1,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,7,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,5,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,7,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,5,-8) (1,1,0) R10.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,3,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,3,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,1,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,3,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,1,-8) (1,1,0) R10.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,1,-4) (1,1,0) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-1,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-3,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-1,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-3,-8) (1,1,0) R10.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-1,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-5,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-7,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-5,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-7,-8) (1,1,0) R10.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-3,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,-1,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,-3,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,-1,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,-3,-8) (1,1,0) R10.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-1,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,-5,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (5,2,5) (-5,-7,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,-5,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (5,2,5) (-7,-7,-8) (1,1,0) R10.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-3,-4) (1,1,0) R10.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-1,-2) (1,1,0) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (5,2,5) (0,0,-1) (1,1,0) R10.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (5,2,5) (0,0,-1) (1,1,0) R10.union 0 :=
  done0

end Sun273568.Quad.Geo3.R10.NegZ

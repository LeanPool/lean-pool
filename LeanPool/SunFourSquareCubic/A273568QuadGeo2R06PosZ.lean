/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R06Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R06.PosZ
/-- Packed bitset 0 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask0 : Nat := sunMask% [
  "66323g14/ca89cff8f9c262336ffffffcc8f9cg12/2f6f3e8e0816g12/ae223f5511150480b6fffffff632",
  "2f24000fffffff84400ffff00faebabfffffffcc8f8faefaaf44200f2f6f2f8f000g13/04050f15f11f9d9",
  "99f0f60ff7f7f773d9f1fffffff1f1f1dff1f153fbf37ffffffdd9f9dffffff3d3f1d3f7f7f9f1f15g18/1",
  "d1f553fbf373f7f15f73a2625098fffffff250a0eff08c4272ab6ffffffed9f8cafafae25280c2f6f2ea70",
  "81g13/25080f3f9d152589052f6804febbeeaf88cfffffff8cc8ceff88ceg12/cccfcfffffff8cf8cfafef",
  "eeg18/cef8cfbfbbff8c88ce8fffcea6f226e4c44fffffff84000cff2f26a622f6fffffffc8ffcaefaae84",
  "f24cef6f2e860f04g12/85010f9551158484048ff88cb63fff2f104fffffff2ff36fff114g14/d9fcfaeba",
  "ffffffff6f7f6fa6304g13/2c104f35117facf8cf2f704ff63236f48f5ffffffff4011cff889cff223efff",
  "ffffc8f9cfffafef4201cff6f3eg19/4025ffddfdff48014ff6014ffffffaf988fffffff8fc88cff888caf",
  "affeg18/efaeaeafefae8f888cg12/8faf8f9f9d9d8f898c9ff99d2e32266d446fffffff0c144cff2a262e",
  "2236ffffffcd8f8caeaafefc640c2f6faece888cg12/0c080f1d11150c8004ffe024bffbbfbff99fffffff",
  "fdf9bdfff9bfbfffbfffffffdfffddbffbbf9df99dbfffbf9ff99dg12/9df99fddfd9ffffbffdfff9f6676",
  "6626422fffffff0e08afff00a4262236ffffffeeffacaeafae0620fcafefee862024g12/46002ff711f597",
  "91350f6f6437f3b766676fffffff26222eff2227f62236ffffffeeafaeffffff2f2f2e2f6f2ee62226g13/",
  "622af373b3726a2af6f6666f632f6g13/5113dfff824fe66fffffffffddfbdfeeaaef4a02cff6f6ff62134",
  "g13/4002ffd99bdf484a4ff6466f67666g13/446fcff4444f6ff7ffffffffcdfccfeefeef7666fffff7g20",
  "/5444ffffffffeef66ff64456f37a7ff079fffffff4f058dff0585ef37b7ffffffcf8f8defafbf4ff58d6f",
  "6fafff4585g12/cf878f5f95954f85874f6d8537333724f0ffffffff04040cff911f262236ffffffcc8f8d",
  "beaafe84200c6f6f6e860084g12/0400ff15111f04c844ffffffbfbbbffd999fffffff15111fff3337bfbf",
  "bg11/bfbfbbbfffffff3g29/151115ffffff3f73376676f624f0ffffffff0550fcff51f4263ff6ffffffce",
  "fffcaebafe8cb8feff7ffe8610f4g12/04f0fff773f74cdff40f70f4g217/63226g12/2fa22eff22263773",
  "37ffffffeeafaeaeaaae26222e2fef2ea6f226g12/66766f37fb3726a2262f6326eff6767f444fffffff6f",
  "44fdff6f66ffeefeffffffffefccefeeee6ff44cffffffef4444g12/7f55fffff777ffffff6f64f4ffbbbf",
  "ec8a8fffffffcf8a8cffceecefaabeg12/eeeafeccaa8cffffbfcefecg13/cc8a8fdd9f9dcc9aacffea8c"]

/-- Packed bitset 1 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask1 : Nat := sunMask% [
  "66323g14/ca89cff8f9c262336ffffffcc8f9cg12/2f6f3e860816g12/26223f5511150480b6fffffff632",
  "2f24000fffffff04400ffff00faebabfffffffcc8f8faefaaf44200f2f6f2f8f000g13/04050f15f11f9d9",
  "99f0f60ff7f7f773d1f1fffffff1f1f1dff1f153f3f37ffffffdd9f9dffffff3d3f1d3f7f7f9f1f15g18/1",
  "d1f553fbf373f7f15f73a2625098fffffff250a0eff08c4272ab6ffffffed9f8cafafae25280c2f6f2ea70",
  "81g13/25080f3f1d152589052f6804febbeeaf88cfffffff8cc8ceff88ceg12/cccfcfffffff8cf8cfafef",
  "eeg18/cef8cfbfbbff8c88ce8fffcea6f226e4444fffffff84000cff2f26a622f6fffffffc8ffcaefaae84",
  "f24cef6f2e860f04g12/85010f9551158484048ff88c363fff2f104fffffff2ff36fff114g14/d9fcfaeba",
  "ffffffff6f7f6fa6304g13/24104f35117facf8cf2f704ff63236f40f5ffffffff4011cff889cff223efff",
  "ffffc8f9cfffafef4201cff6f3eg19/4025ffddfdff48014ff6014ffffffaf988fffffff8fc88cff888caf",
  "affeg18/efaeaeafefae8f888cg12/8faf8f9f9d9d8f898c9ff99d2e32266d446fffffff0c144cff2a262e",
  "2236ffffffcd8f8caeaafefc640c2f6faece888cg12/0c080f1d11150c8004ff6024bffbbfbff99fffffff",
  "fdf9bdfff9bfbfffbfffffffdfffddbffbbf9df99dbfffbf9ff99dg12/9df99fddfd9ffffbffdfff9f6676",
  "6626422fffffff0608afff00a4262236ffffffeeffacaeafae0620fcafefee862024g12/46002ff711f517",
  "91350f6f6437f3b766676fffffff26222eff2227f62236ffffffeeafaeffffff2f2f2e2f6f2ee62226g13/",
  "622af373b3726a2af6f6666f632f6g13/5113dfff824f666fffffffffddfbdfeeaaef4202cff6f6ff62134",
  "g13/4002ffd99bdf484a4ff6466f67666g13/446fcff4444f6ff7ffffffffcdfccfeefeef7666fffff7g20",
  "/5444ffffffff6ef66ff64456f37a7ff079fffffff4f058dff05856f37b7ffffffcf8f8defafbf4ff58d6f",
  "6fafff4585g12/4f078f5f15954f85874f6d8537333724f0ffffffff04040cff111f262236ffffffcc8f8d",
  "beaafe04200c6f6f6e860084g12/0400ff15111f04c844ffffffbfbbbffd999fffffff15111fff3337bfbf",
  "bg11/bfbfbbbfffffff3g29/151115ffffff3f73376676f624f0ffffffff0550fcff51f4263ff6ffffffce",
  "fffcaebafe8cb8feff7ffe8610f4g12/04f0fff773f744dff40f70f4g217/63226g12/2f222eff22263773",
  "37ffffffeeafaeaeaaae26222e2f6f2ea6f226g12/66766f37fb3726a2262f63266f76767f444fffffff6f",
  "44fdff6f66ffeefeffffffffefccefeeee6ff44cffffffef4444g12/7f55fffff777ffffff6f64f4ffbbbf",
  "ec8a8fffffffcf8a8cffceecefaabeg12/eeeafeccaa8cffffbfcefecg13/cc8a8fdd9f9dcc9aacffea8c"]

/-- Packed bitset 2 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask2 : Nat := sunMask% [
  "g22/9g12/7g10/bg17/3ffffddg21/d5f7ffffbg13/7g21/7fffbg13/bfffffffffbfff7fff3g19/7fbg11",
  "/bfbg119/bf7g39/bfffffff7ffdfd7fff3ffffddg13/7ffffffffdfdffff9d7ffdg62/bg23/dffdffffff",
  "ffdfdddg121/3fdg55/7g19/3fdfffffdfffffffff3ffdffffffbfffbg11/bf9fffbfbfffb7g12/bffffff",
  "fffbffdg26/b7g10/bfbg13/bfbg19/bg27/bfffffffffdffdfdg30/9fffffbfffffffd7g10/9dffffbfff",
  "ffb7g23/7ff3fffffdffdg26/dffdg29/dg32/dffdffffffffdg23/dffdffffffffdg11/3g47/5ffdfdfff",
  "ffffff5fdg12/df9dffffdfffdfbdbf1g141/37fff7g30/7ffffff7g14/bg18/7g25/dfffff7g75/dg11/7",
  "g11/dffffbffffff7g53/7fffff7ffffbdfffffdffffffbg15/ddbfffffbfffbg36/ddg21/ddg14/bfffbg",
  "21/b7b7g16/bg13/3g32/5f7ffffff3ff7ffffffff7ff7ffffffffdffdfffff7f7g24/dffdffffffffdff5",
  "f5g12/dffdfffff7f7dfdffd7ff7g334/dg11/ddffffff7g28/dg13/7g14/d5fffff777fffffffffdfffff",
  "fbfff9g13/bg31/dfbffdffffbg25/dffffddfdffdffffff"]

/-- Packed bitset 3 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask3 : Nat := sunMask% [
  "g35/7g33/dg22/d5f7g18/7g53/7fff3g21/bg186/dfdfffffffffdg23/dfdffffbffffdg89/dg10/ddg12",
  "2/3g57/7g19/bg17/bg13/bg23/b7g12/bfffffffffbffdg26/bg11/bfbg13/bfbg57/dffdfdg30/dg37/b",
  "g27/3g161/bg50/dg26/df9dg10/bdff1g146/7g30/7g21/bg18/7g287/dg22/ddg74/7g32/7f7ffffff7f",
  "f7g11/7g44/dffdffffffffdff7fdg12/dffdfffff7ffffdfff7ff7g334/dg62/7g14/ddfffff7f7ffffff",
  "fffdg10/bg47/bfffffffbg25/dffffdg12/"]

/-- Packed bitset 4 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask4 : Nat := sunMask% [
  "g35/7g33/dg22/d5f7g297/dg23/dfdffffdffffdg89/dg134/3g95/bg13/bg23/b7g12/bfffffffffbg29",
  "/b7g10/bfbg13/bfbg57/dffdfdg45/7g22/bg24/7ffffffffdffdg29/dg122/bg47/7g32/dffffdffffff",
  "dff1g146/7g37/7g14/bg18/7g143/7g64/bdfffffdg71/dg22/ddg107/5f7ffffff7ff7ffffffff7ff7g5",
  "6/dff5f5g15/dfffff7f7ffdfff7ff7g334/dg62/7g14/d5fffff777fffffffffdg10/9g86/dg12/"]

/-- Packed bitset 5 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask5 : Nat := sunMask% [
  "g35/7g10/bg17/bffffddg21/ddffffffbg35/7g31/7fff3g19/7fbg11/bfbg121/7g47/7ffdg11/dg23/d",
  "ffffffff7ffdg62/bg23/dffdg10/dddg121/3fdg55/7g19/3fffffffdfffffffff3g13/bg23/bg13/bg12",
  "/dg26/bg11/bfbg13/bfbg19/bg37/dffdfdg44/dg17/bfffffbg27/3g104/dg35/dg20/3g50/dfdg11/dg",
  "12/df9dg11/dbf1g141/3g35/7g21/bg50/7g75/dg138/bfffbg36/ddg22/dg42/b7g30/3g101/dffdffff",
  "ffffdffdfdg15/dg10/dffd7g337/dg62/7g14/ddg17/dg66/bg25/dg17/"]

/-- Packed bitset 6 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask6 : Nat := sunMask% [
  "g35/7g33/dg22/ddf7g18/7g213/bg52/dg11/dg23/dfdffffdffffdg89/dg10/dddg121/3fdg83/dfffff",
  "ffff3g13/bg11/bf9fffffffffbg23/bffdg26/bg11/bfbg13/bfbg57/dffdfdg68/bg33/dg62/dg35/dg3",
  "5/dg20/3g47/dffdfdg39/dbf1g199/bg44/dg81/dg114/bg15/ddg47/dg23/dg109/7ffffff7g11/7g11/",
  "dffdg32/dffdffffffffdffdfdg15/dg10/dfff7g337/dg11/ddg35/dg13/7g14/ddfffffff7fffffffffd",
  "ffffffbg85/dffffdg12/"]

/-- Packed bitset 7 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask7 : Nat := sunMask% [
  "eg19/effcffffff6feff7ffffffcffffcg38/efff5fd5f5ffe7f6g15/77fffffffbfffbfffffffag13/bfa",
  "fffffffffb73g28/7g14/aff7g114/bg42/dg10/3g28/dfffffdfdffff95fffdffffbfffbfafffffffffbf",
  "cfceg20/cfeg40/dffffffffdf8fcedg113/bfffff2g39/eg53/efafffffffffbfff9g11/bd9fffffffffb",
  "g11/9f9dffffffffb7g28/97ffffdg12/5f7ffffffaf9g21/eg23/efefeeg26/bfffffffffdf9fbdffffff",
  "bfbfbf7fff7fffffffbffdddffffffffbff7ffffffdf9ffdg42/5fdd755ffdf5g27/dg71/dg20/2fcf3g10",
  "/dafffffff2ffffeg18/3fbg39/df953d1g115/bffeg14/bfbfffffffffeg13/bg51/efeefffff6ffffeg1",
  "5/cffcg20/dfcfffffffffe7eg39/efe6fffdffffbfeffff7ffffffffefafffffffffefbg11/afefffffff",
  "6ff7eg27/affffff7ff7fa7ff6fffffffbfbg13/dfddceg18/cfdfbfffffffeg31/ddffdfddg24/bg21/bg",
  "13/bg45/d5f7ffffff7ff7f7ffffff6ff7ffffffffcfddffffffff6ffffeffffffcffffeffffffeffffeg2",
  "7/dfffff7f75fdff44ff5fcg218/bfaeg12/afafaeffffff3ffff7ffffffefafaeffffffffaf2eg30/7fff",
  "f7ffafaebffff7effffe7fc77fffffffefcdfdg11/effffffffefecffffff6ff76eg26/d5fffff777fffff",
  "f7ffdf4ffbfbfef8fbfffffffcfdfddg62/8ffffffffdg11/d"]

/-- Packed bitset 8 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask8 : Nat := sunMask% [
  "g35/7g11/dg44/d5f5g21/7g47/7g47/7g197/dfffffdfdfffffffffdffffffffbfbg78/dg134/3g95/bff",
  "fffffffbfffbg23/bg13/bdffffffffbg29/97ffffdg21/bfbg77/bg11/9fbfffffffbfffbfffff7g21/bf",
  "f7ffffffdg56/dg122/bfdfbg43/3fbg41/9dff1g326/dg100/bfff7g47/dg44/dffdffdg24/bg35/bg45/",
  "d5f7ffffff7g11/7ff7g32/dg44/dfffff7f7ffdfff7ff7g334/df7g36/dffffff7g31/d5fffff777fffff",
  "ffffdfdffffbfff9fbg96/d"]

/-- Packed bitset 9 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask9 : Nat := sunMask% [
  "g47/eg44/d5f7g117/7g197/dfffffdg11/dffffbg95/bfeg231/dg23/bg11/9g41/97ffffdg14/7g86/bg",
  "11/bfbg231/dfbg87/dg119/bg97/effffffeffffeg100/dg197/dfffffdg106/d5f7g11/7g87/dfffff7f",
  "7ffdffffff7g220/bfeg30/7g62/bfbg15/dg38/eg38/d5ffffff77fffffffffdf6g108/"]

/-- Packed bitset 10 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask10 : Nat := sunMask% [
  "g92/ddf7g22/7g209/bg82/dfffffdfdffff9ffffdffffffffbfbg78/dffffffffdfdfdg121/3g95/bffff",
  "fffffbfff9g11/bf9fffffffffbg23/bg29/9fffffdg21/bfbg77/bg21/bg20/ddfffffffffbg63/dffdg1",
  "22/3fff3g11/bg31/3fbg39/dffdbf1g244/dg81/dg114/bg13/dfddg68/dffdg24/bg82/df7ffffff7g11",
  "/7g11/dg76/7dfdfff7g337/df7fffffffffddg32/7g31/ddffffff77fffffffffdfdffffbfffffbg84/dg",
  "12/"]

/-- Packed bitset 11 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask11 : Nat := sunMask% [
  "g92/d5f7g69/7g47/7g197/dfffffdfdfffffffffdffffbfffffbg13/dg21/dg42/dg244/9g11/bd9fffff",
  "ffffbg11/dffdfffffffff7g28/97ffffdg12/5f7ffffffff9g77/bg11/bfbfffffffffbg19/dg21/dg181",
  "/bg10/dbg33/bg41/bg119/bg17/bfbg108/dg33/7g107/7g35/7g35/ddg64/dfffffdg107/5f7g105/7f7",
  "fffffffff7fdg218/bg19/bg12/7g62/bfbg15/dg12/dg25/dg38/d5ffffff77fffffffffdf5g108/"]

/-- Packed bitset 12 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask12 : Nat := sunMask% [
  "fffbg24/9fff7ff7g26/7fbfff5f1g15/7fffff59bffffbbg27/7ffffffd7g33/7f7fff7d5g13/7f7fdg10",
  "/ddf7f7dg20/dfffbdffffbffffff7g18/bffffdbfffffffffbg19/9fffffffffbfbffffffffbbf3ffbfff",
  "fffff7ffbbffffbfffffbg20/7ffbffbfff3fbffb3g13/bfffff3ffffffffbff3ffbfffffbffbfbbffffff",
  "ffdfdfffffdfdg31/bg23/dff9dfffffffdfdddfffffffbffbg16/bbbfff3f37g18/bfffbffffbffff7f3f",
  "bf3f37g15/bffbf7b3g19/3f3g17/5f7g21/bg13/7fff7f7g13/3fffffff9f7fffffff3f7g11/bg11/3bbf",
  "ffb99dff3g24/9fdg26/3bg10/bffdff79g118/7fffffffff5f5fffff7ff7ff7ff7g26/7fffdfdg15/5fff",
  "ff5f5fffffdg30/bfdfffbg29/dfdfffffffffbfdg21/dfffffbg14/3f7g39/bfffbfdffdfdffffffff3f7",
  "dg12/df9dffff3dffdffdbf1f7g114/bg16/7ffdffff35g29/dff7f7fff3f3dg14/1g14/dff7g26/dff5dd",
  "7g56/5fdg16/dg10/7g11/7g41/7g49/bffffbffffffff5f1ffffff93fff3bf7g14/bg15/df1f95g18/dfb",
  "dbfffffddffffffbffbfffffbg11/bbfff7b37g30/bg29/5ffb3g19/7ffbffffffff5f5bffff5bfdg20/bf",
  "ffdffbffff7fffdf1ffdg20/7bffdfdffd5f7g335/7g11/5fffff7f77g27/dfdffffffff5d57g14/ddffff",
  "ff7g10/dfffffbbffffbg12/bg10/bg30/bfdg23/dfffffdffbbfffffff"]

/-- Packed bitset 13 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask13 : Nat := sunMask% [
  "fffbg31/7g28/bfffdfdg21/d9bg41/7g35/7fffff7g13/7g134/bff7ffbg11/bfffffbfffffbg23/bg11/",
  "bg20/7ffffffffbff7g65/bg23/dff9ffffffffdffddg121/3g57/7fffff7g21/dfffffffff3g13/bg11/b",
  "bbffffffdffbg26/dg26/bbg10/bffffffbg239/bfffffbg29/dg11/bg23/dfffffbg14/3g50/dfdffffff",
  "ffbf7dg12/df9dffffffffdffdbf1g116/bg24/3g35/7fffbf3g15/bg50/7g56/dg18/dg114/bg15/bffff",
  "ffb3fffbbg34/9f9g21/bdbg13/bffbg23/b37g30/bg29/5ffb3g67/dg11/dffffdg24/dfdffd5g400/7g1",
  "4/ddg17/dfffffbbffffbg12/bg10/bg30/bg25/dfffffdg11/"]

/-- Packed bitset 14 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask14 : Nat := sunMask% [
  "g35/7g28/bfffdfdg21/ddffffffbg35/7g35/7fffff7g149/bf7g47/7fffffffff3fffff7g19/7g11/7g1",
  "1/bfbg51/bg23/dffdffffffffdfdddg121/3g57/7fffff7g13/3fffffffdfffffffff3g13/bg11/bfbfff",
  "ffbfffbg26/dg26/bg195/dfdg15/dg80/dg35/dg20/3g47/dffdfdg10/7g13/df9dffffbfffdffdbf1g14",
  "1/bg35/7g66/dfffff7g56/dg18/dg114/bg13/df9fffffff3fffbg33/dfffdg19/dfbdg14/bg59/bg33/7",
  "g19/7g11/dg35/dg11/dffffdg24/dfdffd5g349/dfffffff7g28/dg12/77g14/ddffffff7g10/dffffffb",
  "g17/bg41/bg25/dg17/"]

/-- Packed bitset 15 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask15 : Nat := sunMask% [
  "fffbg24/9fff7ff7g26/7fbfff5f1g15/7fffff59bg33/7fffffff7g33/7f7fff7f5g15/7fdg11/df7f7g1",
  "14/bffbg20/bg29/bg11/bg14/bfffff7g11/7ffffffffbg24/dg31/bg23/dff9dfffffffdffddfffffffb",
  "ffbg16/bfffff3f37g18/bfffbffffbffff7f3fbf3f3g16/bffbffb3g19/bfbg17/5f7g35/7fffff7g21/d",
  "f7fffffff3f7g11/bg11/3bbfffffffff3g26/dg26/3bg10/bffdfffbg239/bg35/dg41/bg14/bg52/dfff",
  "fffff3f7g13/df9dffffffffdffdbf1f7g114/bg24/bg33/7f7fff3f3g15/3g50/7g140/7g49/bffffbfff",
  "fffff7f3fffffff7fff3g35/1f9g29/ddffffffbffbg17/bbg37/bg29/7ffb3g34/bg28/bffffffbffff7g",
  "29/7bffffdffdff7g353/7f7g39/5f5g16/dffffff7g10/dfffffbbffffbg12/bg41/bg34/bbfffffff"]

/-- Packed bitset 16 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask16 : Nat := sunMask% [
  "g28/bffffff7g34/1g22/dffffffbg34/d7g39/7d5g13/7fffdg10/ddf7f7g21/dg16/7g23/dg30/bg11/b",
  "g11/3g59/bg17/bfffff7g11/7g11/bfbfffffffffdg65/dffddfffffffdffddfffffffbg19/bfffff7f7g",
  "37/bf3f7g19/bf7f7g19/7f7g17/5g43/7g31/7g13/bg11/bg11/3g24/dfdg26/3g17/7dg241/dg33/dfdg",
  "11/dg21/dg20/7f7g45/dffdfdffffffff3f7g13/df9dg11/dbf5f7g134/dffffbdg29/dffffffff3ffdg1",
  "4/5g14/dff7g119/7g127/7g41/95g36/bg89/7fff7g33/dffffffffdg38/5ffdg20/7fffffdffdff7g353",
  "/7f7g28/dfdffffffff5d57g22/7g10/dg98/dfffbfffffff"]

/-- Packed bitset 17 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask17 : Nat := sunMask% [
  "g28/bfff7f37g32/5d57g19/55d55ffffbg13/777f7fffffffdffdffffff7g26/77fffffffffdf5d5g13/d",
  "ddddg13/df7dg116/3f3fbfffffffbfffffff7ff73f3g21/7g15/7g13/3f7f7f7fbf77ffffff3f7fb7ffff",
  "ffbfbfffffffffddddg65/ddfbfbg129/3f7g59/7d7g13/3ffd7fbdfdffffffff3fff7fffffffffbg10/d9",
  "dffffffbfff3f3g21/3g28/d1f7fffdfdfffffffff7df7ffffffbfbfffffffff9fddfdffffbg27/bffffff",
  "fffdffdg14/9fbfffbfbfffffbfbfffffffbfffff7f7g10/dfdffff7f37bf3f37g20/7fffffffffdfdddg1",
  "3/1dfd5f1d1d57ffffbfffff37g10/bffffffffdfdffffffbfffffbg35/ddg13/dfffffdfddg11/dffffff",
  "f377f3g10/dffff7fb73f3f37g18/373g10/77f77g12/571d7g11/bf1fff75ffffff77ff7fffffffffbfff",
  "ffff37ffbff7g18/7fbg28/7bg11/bfbf7fff77g19/dbffdffffbg26/7bg10/77ffdg19/d9ffdffbfbfff7",
  "ff7g19/ddffdff7ff7g75/dddffffffff7g17/7g63/7g11/7g11/7g11/dffffdffff3f7fff37g19/7g10/d",
  "7fddg13/5ffdg30/bfffffffffddffffffffbg59/5d5d55g18/77g10/dddffffffff7g36/dfdff7g12/55f",
  "ffff7fff7ffffff5ffffdg234/bfbfffffff773fff37g18/77bg10/7ff77g12/77ff7f37fff7ffbfbf3fff",
  "37ffffffff7f7fffffffffddffffff77g24/7g13/7d55g12/7fddffffff77ffffff7f7df5g10/bg23/bg31",
  "/dfffdg13/ddffdfddffddffffbfffff9f"]

/-- Packed bitset 18 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask18 : Nat := sunMask% [
  "g68/dfdg21/ddg42/7g41/7g215/7g43/bfbfffffffffdfdg66/dg134/3g62/d7g16/dfffffdffffffff3g",
  "13/bg11/bfffffffbfffbg23/bg29/bg18/dffffffffbfbg57/dffdg16/bg49/77fffff7g30/dfdfdg19/7",
  "fdg108/dg20/3fff3g17/bg25/3fbg13/7g29/bf1ffffdg128/bfffffffbg102/dg81/dg128/dfffffffff",
  "bg37/dffddg47/bg83/7g19/7g11/dfdffffffff7g36/dffff7g30/5ffffdg334/7fffffffffdfffffff7g",
  "25/7g14/df7g14/ddffffff7fffffff7ffdfdg10/bg55/dfffdg37/"]

/-- Packed bitset 19 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask19 : Nat := sunMask% [
  "g92/ddf7g354/dfdg66/dg230/7g91/dfffffdg12/dg131/dg107/dg71/dg35/dffffffff7g23/7g289/df",
  "fdg81/dg104/7g23/dffffdg63/dg113/df7g32/dg86/dg246/7ffff7g92/ddg32/7g31/ddffffff77ffff",
  "ff7ffdfdg108/"]

/-- Packed bitset 20 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask20 : Nat := sunMask% [
  "g70/7g20/dg44/7g26/7g14/7g14/dfddg215/7fffff7g31/ddg67/ddg133/7g84/dg10/7fff7g20/dg65/",
  "dg19/dg116/7g21/77g54/ddff5f7ddg13/7g20/dg65/dfffffdfdg12/dfffffff7fff7g44/7g11/7ff7g1",
  "3/dfddg147/dfffdg306/7g21/7g38/7g130/7dff7g33/dg421/7fffffffffdfffffff77g40/77g22/7g10",
  "/dfdg91/dg16/"]

/-- Packed bitset 21 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask21 : Nat := sunMask% [
  "g91/dff7g34/dg33/77g285/ddfdg65/ddg229/7fff7g20/dg36/7g28/d7g18/dg20/dffdfdg211/dfdg63",
  "/dfffffdfdg12/dg55/77g29/77f7g234/7g19/ddg84/dddg90/7g11/7g23/dg179/7dff7g32/ddg64/dg2",
  "92/77g46/7fff7g21/ddg32/7g32/dffffff7fffffff7ffdf5g85/dffdg19/"]

/-- Packed bitset 22 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask22 : Nat := sunMask% [
  "7ff666fefeeefefeeeg16/efffdcccfeffeeffffff54f444g13/cg11/cdccd545444g12/18f0ffdcdcccbe",
  "bafa123008ffffff337f22fff4469898c8ffffff103100g13/9bf99921020ffffff54f44410121310f0f0g",
  "108/18f0ff9999fdbabafe32b2feffffffb33fffff14f5989ffcffffff5030f5g14/bffd9210f4f010fddf",
  "dcfd311ff710f0ffffffff9f988cbabaaa98b888ffffffbbbfaaff9888dcdccdfffffff8b88ag13/8bf8b9",
  "a988ff89c89dcdecf98988a99f99dg108/3bfa22fffeeebbbafb333a2ag14/3bb3fbbaeafffffff33a22g1",
  "6/efb3fb3fff3a2b777f66333aa633fa22fdf111fb99dffbbbbbf9311fffffffff3f3bff9f99ffbbfbffff",
  "fff971f1g19/b1111f911f9ffdddffffffffdf5f5ffffff9f98fcbfbaab1f308affffff7f7fe7ff128fbff",
  "9f9ffffff5f74c4g16/999f14c8ff91997f76e61f11a21ff08099fd99dcdceffffffff8bf88ffffffbbbfa",
  "affd8889f98c8ffffff98b888g13/8bf899b9888f99999dcdecc98f8aa9ff8a8fffd60f9ddacfbffeaf175",
  "2ffffffff37f22ff5520fbddecfffffff17520g13/9ffa9ff5521f15729f55566f1d522f3fd22ffffff9f9",
  "99dbfbfbbdff999ffffff3f3f37ff11119fffdfffffff1f39f1g16/dfffffffff5119ffffffbf9f9b5ff11",
  "179f191b8988cbabafa3f3109ffffff733f22ff9a88b898c8ffffff303114g13/8bfa9b33222ff108b7454",
  "4430100230f200faf226g13/bbbaag14/3222fabffafffffff23223g13/abfabf23222f6766ff67766f236",
  "22f2ff2a98f88199999dbabfaa9030f8ffffffbb3fafff10a09898c8ffffffb0f2a0g13/abfbb921088f01",
  "f99df54f4d654c691f080fef66ffefeeffefeef76766ffffffff77f7ffff6effeffefffffff7f76eg14/ef",
  "feff6766ff7ff6f77f76ffffeff76f66f18f0009ff88cbafaaf11f008ffffff33ff22fff00fbafaeefffff",
  "f12f001g13/8ff89f2f000f0f0f954f44f76f66610f500ffffff99f8ccg18/333f62ff3f62989cc8ffffff",
  "3f326ag13/8bfc9b29240ffffff5554441090e2baf8c858f620df9a8cfabfaa583208ffffff7b3f26ff123",
  "0d89ae8ffffff58ba00g13/8bf89daf240f81209fc574658560258f2007cff46fddfddffffff7c7f4cffff",
  "ff777f66ff5f44fcdfcefffffff47f44g13/cffddf65f44fc5f4d745f54fcdfceffffff1bf1139a988fbab",
  "aaf12381fffffff3f3ff2ff9f889a98f8ffffff123000g13/bbf89921f00f2322f56544512110252f400fa",
  "f232bfbebeffffff32f23fffffff33ff33ffb232g12/32b233g13/abfbbfffffff2bf3ffefefe32b232b3f",
  "23f1fff529f98ccffbaff1f3048ffffff3f3f62ff3262ffb8c8ffffff1f3440g14/bfc9ffffffff10497ff",
  "f771f10421ff850f8f0149efffcbafafeg12/7fff36fff414g13/8fc9g14/9ff9d9af01cf8f01d5cf4d43a",
  "f23f38f014"]

/-- Packed bitset 23 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask23 : Nat := sunMask% [
  "7ff666fefeeefefeeeg16/efffdcccfeffeeffffff547444g13/cg11/cdccd545444g12/18f0ffdcdcccbe",
  "bafa123008ffffff337f22fff4469898c8ffffff103100g13/9bf99921020ffffff54f44410121310f0f0g",
  "108/18f0ff9999fdbabafe3232feffffff333fffff14f5989ffcffffff5030f5g14/bffd9210f4f010fddf",
  "dcfd311ff710f0ffffffff9f988cbabaaa98b888ffffffbbbfaaff9888dcdccdfffffff8b88ag13/8bf8b9",
  "a988ff89c89dcdecf98988a99f99dg108/3bfa22fffeeebbbafb333a2ag14/3b33fbbaeafffffff33a22g1",
  "6/efb3fb3fff3a2b777f66333aa633fa22fdf111fb99dffbbbbbf9311fffffffff3f3bff9f99ffbbfbffff",
  "fff971f1g19/b1111f911f9ffdddffffffffdf5f5ffffff9f98fcbfbaab1f308affffff7f7fe7ff128fbff",
  "9f9ffffff5f74c4g16/999f14c8ff11997f76e61f11a21ff08099fd99dcdceffffffff8bf88ffffffbbbfa",
  "affd8889f98c8ffffff98b888g13/8bf899b9888f99999dcdecc98f8aa9ff8a8fff560f9ddacfbffeaf175",
  "2ffffffff37f22ff5520fbddecfffffff17520g13/9ffa9ff5521f15729f55566f15522f3f522ffffff9f9",
  "99dbfbfbbdff999ffffff3f3f37ff11119fffdfffffff1f31f1g16/dfffffffff5119ffffffbf9f9b5ff11",
  "179f111b8988cbabafa3f3109ffffff733f22ff9a88b898c8ffffff303114g13/8bfa9b33222ff100b7454",
  "4430100230f200faf226g13/bbbaag14/3222fabffafffffff23223g13/abfabf23222f6766ff67766f236",
  "22f2ff2a98f08199999dbabfaa9030f8ffffffb33fafff10a09898c8ffffffb0f2a0g13/abfbb921088f01",
  "f99df54f4d654c691f080fef66ffefeeffefeef76766fffffff777f7fff766ffeffefffffff7f766g14/ef",
  "feff6766ff77f6f77f76ffffeff76f66f18f0009ff88cbafaaf11f008ffffff33ff22fff00fbafaeefffff",
  "f12f001g13/8ff89f2f000f0f0f954f44f76f66610f500ffffff99f8ccg18/333f62ff3f62989cc8ffffff",
  "3f326ag13/8bfc9b21240ffffff5554441010e2baf8c858f620df9a8cfabfaa583208ffffff7b3f26ff123",
  "0d89ae8ffffff583200g13/8bf89daf240f81209fc574658560258f2007cff46fddfddffffff747f4cffff",
  "ff777f66ff5f44fcdfcefffffff47f44g13/cffddf65f44f45f4d745f54fcdfceffffff1bf1139a988fbab",
  "aaf12301fffffff3f3ff2ff9f889a98f8ffffff123000g13/bbf89921f00f2322f56544512110252f400fa",
  "f232bfbebeffffff32f23fffffff33ff33ffb232g12/32b233g13/abfbbfffffff2bf3ffefefe32b23233f",
  "23f1fff529f98ccffbaff1f3048ffffff3f3f62ff3262ffb8c8ffffff1f3440g14/bfc9ffffffff10497ff",
  "f771f10421ff050f8f0149efffcbafafeg12/7fff36fff414g13/8fc9g14/9ff9d9af01cf8f01d5cf4543a",
  "f23f38f014"]

/-- Packed bitset 24 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask24 : Nat := sunMask% [
  "ffffeg29/eg12/eg37/dddffffd5f7g22/eefffffffbg11/3ffe7g19/7b737g31/7f7f7fffffffff7f7g10",
  "9/9fdg15/bbg10/3bg10/9bg10/3f7f7g25/135ffffddfff51ff7fff7g10/bfaeffffffffbf8afffffffbb",
  "faafffffffcdg10/abfaag25/edffffddfffffbfaag115/bffe2ffffeeg43/37f77g26/7fffff7g14/2fdf",
  "dd3fbbg10/9bd9fffffffff3fbbffffffffbg10/b77f3g25/d17ffffdddg10/5f7ffffffffbffeg22/eg12",
  "/bg10/eeg26/9g11/bfbbg117/dffffffbefffffff9fdbg11/bafffffffbfffefffffffbfffag25/9fffff",
  "ffdfffdfdfafffffag10/bg10/dbbg10/37g20/3ff3g27/7g10/9fbbfffffffdffdffeffeeg19/77ff6fff",
  "fffffdffefffffffe777g32/557d7f557fffffffffafff6g13/bbfbbg19/bg53/77fe6fffffef8ffc3g13/",
  "cfffeg19/8bg12/7ag26/4g11/775c6g63/7g35/7g17/ddg16/dceg10/aefffffffag11/effeg26/afdg17",
  "/dfffffffffbg23/33g10/9dffbffffffff3ffbg31/555f7ff9dfbfffffbg10/eg11/cfffffffff7g54/7f",
  "fff77ffff5f6ffff7g219/efffafffffeg22/b3g19/ebf33g25/7g11/7bf32fff7fffffff6ffffeg10/dfe",
  "ffffffff7f66g11/efffffffff76eg26/d5fffffff7fffffffffdf6f8fffffeg26/bg50/ag14/bfffffff"]

/-- Packed bitset 25 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask25 : Nat := sunMask% [
  "g86/dfffffd5f7g105/7g11/7g197/dffffddfffffff7fff7g12/beg32/dg55/eeg227/7g26/bg53/97fff",
  "fdfdg10/5f7g11/eg74/bg13/bg233/bg76/7g228/eefffffeffffe7g95/7g201/dg52/bg59/d5f7g99/7f",
  "ffff7g11/7g229/eg88/beg11/7g29/6g11/eg38/dffffffff7fffffffffdf6g108/"]

/-- Packed bitset 26 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask26 : Nat := sunMask% [
  "ffffeg29/eg50/dffffffd5f7g43/7g59/7f7g11/7g111/dfdg27/7g53/dfdffffddfffffff7fff7g222/e",
  "6ffffeg75/7g25/d7g13/dg12/7g53/77ffffdddg10/5f7g301/dg15/eg93/7g24/dffeffeg20/7g12/dff",
  "eg51/7fffffffffefffeg94/e6fffffefeffe7g13/cfffeg61/4g13/7f6g117/dg17/dg65/dg52/7g11/dg",
  "47/55f7g99/7ffff77g11/7g219/efffeg99/7fffffffeffffeg12/effffffff7feg12/eg47/7fffffffff",
  "df6fcg83/eg22/"]

/-- Packed bitset 27 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask27 : Nat := sunMask% [
  "g92/d5g71/77g34/7g11/7g196/7dffffddg25/eg32/dg13/eg41/eeg227/7g26/7g24/7g28/57ffffdfdg",
  "10/5f7g11/eg46/eeg177/dg71/dg35/dg34/7g62/eg23/7g22/7g54/6g94/eefffffeffffeg18/eg33/7e",
  "g42/eg135/dg65/dg112/d5f7g99/7ffff77g11/7g223/efffffeg23/7g22/7g46/7fffffff6g15/dg10/7",
  "ff7g11/efffffffff76eg26/d5fffffff7fffffffffdf6g108/"]

/-- Packed bitset 28 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask28 : Nat := sunMask% [
  "ffffeg80/dffffffd7g24/eg44/7f7f7g31/7f7g123/dg53/7g29/dffffffdffff7fff7g226/efffffeg81",
  "/7g19/d7g13/dg37/7f7g26/77ffffdfdg10/7f7g380/7g30/7g27/eg39/efffffffff77g38/7f7fffffff",
  "ffefffeg101/efcffcg14/cfffeg34/eg26/4g11/7f7eg119/dg195/d7f7g22/eg76/7ffff77ffffff6fff",
  "f7g219/efffeg91/7ff77fff7fffffff6ffffeg12/eg23/eg10/6eg35/7g11/6fcg83/eg22/"]

/-- Packed bitset 29 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask29 : Nat := sunMask% [
  "fffffffeffeg23/efffddeeg31/cg11/cfdffffd5g24/eg29/effffffefffffffff7e7g21/77g10/7f7g12",
  "1/dfdg15/7f7g16/ddg15/7f7g21/755fffdfdffffddfff77ff7f7f7g223/6ffffeffffffff77ffeg34/eg",
  "17/eg14/77ffff77ff7g11/7g15/7g18/dg16/7f7g20/dffffff7ffffdddg10/5f7g38/dfcffffdg30/dff",
  "fdffffffdg19/eg111/dg37/efffdg11/7g29/7fffffdfffff7fefffdg40/dg17/7g30/7g23/df7feg13/d",
  "g19/efffdfefffffffff7f6g13/cfffff7f7g15/7f7fffffffffefffeg17/eg16/eg38/777fff6g23/cg17",
  "/577g58/75fff4fffffffff7f7f7eef7f7f6g19/7f7g35/7g21/7fffff7fffff7f7g15/dg21/eg10/effff",
  "fdffffffeg25/dffcg23/eefdfffeg34/efffffffffdg13/6g17/cffff77fffffffffd5f7ffffeffffffff",
  "dffffffffeffffffffd77g12/eg38/dffcffff77ffdf7ffff77ffff7f6ffdg293/eg23/7f777f7f7ffffff",
  "feffffefffffffff7ffeg10/efffffeefffdfeg10/6eg40/eefffdfefcfff7g70/dffffffffcf7fffffff7",
  "fffffffcfff7"]

/-- Packed bitset 30 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask30 : Nat := sunMask% [
  "g85/dfdffffd5g95/7g11/7f7g121/dfdg75/755fffdfdffffddfffffff7fff7g223/6g86/7g20/7g74/df",
  "fffff7ffffdddg10/5f7g45/dg34/dffffffdg19/eg153/dg41/7g11/7feg117/dg17/dg25/eg31/7f7g17",
  "/7fffffffffefffeg73/777g27/eg17/dg65/4fffffffff7fff7fffff7g262/dg36/7g10/d5f7g93/7ffff",
  "f7ffff77ffffff7g328/7fffffffeg17/eg10/eg10/dfeg52/eefffdfefcg83/eg22/"]

/-- Packed bitset 31 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask31 : Nat := sunMask% [
  "g73/dg11/dfdffffddg95/7g11/7f7g123/dg15/7f7g57/77dfffdfdfffffdfffffff7f7f7g223/eg17/eg",
  "52/eg14/77g20/7g74/dffffff7ffffddg11/7f7g45/dg30/dg10/dg19/eg371/eg25/cg35/efffeg73/77",
  "7fff7g23/eg19/7g63/4g13/7fef7f7f6g109/dg71/dffcg30/eg44/dg36/7g10/d5f7g32/77g59/7fffff",
  "7ffff77ffffffeg322/7f7fff7fffffffeg14/7ffeg10/eg10/dfeg52/eefffffefcg74/dffffffffeg17/",
  "effff"]

/-- Packed bitset 32 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask32 : Nat := sunMask% [
  "g85/dffffffdg25/eg46/7f7g21/7g11/7g123/dg17/7f7g33/7f7g21/777fffdg15/7fff7g228/eg80/77",
  "g20/7g15/7g35/7f7g20/dffffff7ffffdg12/7f7g107/eg272/7g30/7g67/eg31/7g29/efffeg73/777g2",
  "7/cg17/777g63/4g13/7eg28/7g35/7g35/7g15/dg150/dg36/7g10/d7f7g22/eg10/7g59/7fffff7ffff7",
  "7ffffff7g322/777fff7fffffffeg14/7ffeg23/eg10/6eg40/eefffffefcfff7g79/cfffffffff7g12/"]

/-- Packed bitset 33 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask33 : Nat := sunMask% [
  "g38/dfeg32/cg74/effffffeg33/77g10/7g141/7f7g57/777fffdg12/7ff7fff7g294/eg14/7g21/7g74/",
  "dffffff7g17/7f7g40/cg35/dg30/eg254/dg48/7g25/7g35/efffffeg25/cg35/efffeg34/eg38/777g27",
  "/cg18/77g58/7ffff4g13/7eff7f7f6g21/7g71/7g54/dg32/dffcg23/eefdfffeg34/efffffffffdg31/e",
  "ffff77g10/7f7ffffeffffffffdg17/df7g59/7fffdf7fffff7g303/eg25/777f7f7fffffffeg14/7g13/e",
  "g12/eg52/eefffffefcfff7g70/dffffffffcfffffffff7fffffffcffff"]

/-- Packed bitset 34 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask34 : Nat := sunMask% [
  "ffffeg38/eg13/7f7g30/755755g13/dg16/dg21/cffddfcffffffff77g21/d7f77g20/5f7g110/ddg36/d",
  "g15/77fff7g19/7dff7f57fffdfdfffffffff55g22/ddfffeg14/dfdffcdfcffffffffefffeg18/dfdfdff",
  "cdfcfdcdfffffffeeddffdg113/eg41/eg32/7ff7fffff6f777f7fffffef77ff7fffffddg13/dg18/dfdg1",
  "6/7f7g20/575dfd57fdffdfdffffffffdf7f7g18/dffffeg16/eg13/7f7ffeg18/df7ffdffdffd7f7ff6ff",
  "ffeeffffffddffdg14/dfffeg14/dfcfffdffeg11/eg25/ddfdg11/eedffffefffffdg35/dg43/dfffffdg",
  "54/dffdg12/7f7ff7g26/777g20/dfffdfeg15/dg14/dfcdfedfccffffff7ff7g21/7f777ffdfcf74d754f",
  "fffef74f75ffefffeg17/eg16/eg14/677f7g19/7f7fffffffffefffeffffeef6fffedcffcdg12/dcfffcg",
  "14/dfedfcdfccfffffffff7g20/dfdfddf45fdg11/efd5f7d4ffffeg35/efffffefffffff7ff7g22/7f7ff",
  "fff7f7ff77fffffff7fffffddffddg12/dffffdg16/dg14/7f7g21/7f755f7f7fdg12/77f777g40/efffdf",
  "cdg32/d755ffffff5f5755ffffeffffffffcffecg13/dg18/dffdfcfffcfffffffeg26/dffcdfedfddfdef",
  "ffffffcffddg217/efffeg48/77f7f7g31/efffefffffffff77ffffffeg17/cg16/efffffccffffff7ff7f",
  "6g26/d7fdffff77ffffff7fffd4fcfffdg75/7ddfcffdf7ef7fffffffffcf7df"]

/-- Packed bitset 35 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask35 : Nat := sunMask% [
  "g92/d7g69/77g48/7g169/7g26/7g64/ddg298/dg37/7f7g25/d77ffffdfdg10/7f7g301/dg78/7ff7g27/",
  "7g77/7g177/dg23/dg13/7g107/7g35/7g214/d7f7g391/7fff7g45/7g89/7fffffff7g11/7g85/dg22/"]

/-- Packed bitset 36 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask36 : Nat := sunMask% [
  "ffffeg89/dg53/eg14/7g23/7f77g134/dg36/dg16/7fff7g19/7dffff57g241/eg74/7ff7g29/dg14/dg2",
  "0/dg18/7g20/d7fffd77ffffffdg10/7f7g40/eg18/eg320/7g30/7g58/dfdfffdg34/7ff77fffffffdfff",
  "7g13/efffeg73/7f7g25/efcffcg14/cfffeg16/eg41/dff47g13/eg100/7g54/dg41/dg107/77ffffffff",
  "f7f7g94/dg242/efffeg49/7fff7g45/7fffffffeg17/eg16/effffffeg11/eg27/7g19/efcg79/7dffcff",
  "fffff7g11/7ff"]

/-- Packed bitset 37 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask37 : Nat := sunMask% [
  "g90/7dffdg68/7g214/7ffff7g42/7g23/ddg65/dffdg229/7fff7g20/dg37/7f7g25/d57ffffffdg10/7g",
  "88/dg214/dfffffdg70/7ffff7g26/777g182/777g68/ddg82/dfffddg54/7ff7g30/7f7ff7ffffffff7g2",
  "3/dffffdg33/7g140/7fffdg391/77f7g47/77g24/dg30/7g32/7g14/7ffffdg85/dffdg19/"]

/-- Packed bitset 38 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask38 : Nat := sunMask% [
  "g90/7dffdg14/dg38/dg37/dg196/7g354/7g21/dg33/dfdg18/7g20/dfdfff77ffffffdg67/7f7g376/dg",
  "36/dfdg47/df7dfff7ffffff77ff5g110/dffdg13/dg59/dfffdg20/7f7f7g54/7g33/7f7ff7ffffffff7g",
  "23/dg21/dg41/dg19/7ff77g83/dfffffff7g111/dg11/dg271/77g49/77g55/7g32/7g14/7ffffffdg83/",
  "dffdf7g17/"]

/-- Packed bitset 39 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask39 : Nat := sunMask% [
  "fffefffefeg28/decdg15/eeg14/eg17/5fecg16/effffffeffffffeg21/6cfffdefcfffffff5fff4g19/7",
  "5f64fffffff7f7eeff7f7g116/dfeg13/ef7feg16/7ef5g13/5fef5g17/df77ff4f5fffdfffefdf77ff7g2",
  "25/efffffeeg34/eg12/eg17/eff7g11/7fffff7feeg12/dg14/77g16/dfddg17/5g20/d755fff7ffffffd",
  "g10/7f7fffffffffeg10/7g17/5fcg15/7ffdg16/ddff7fccfffffdffffffff7ffffffff4g113/dg53/dg1",
  "7/dg68/d775g14/7g30/7g18/75fffffdg32/dffdffdffdfffffff5fff5g17/df7fff7fffffff5fff5ffff",
  "f7f5g113/cfffdfffffffeffeff777g58/7fdcf4fffdfff7fcf7f7eff7f7f6g20/77g17/eg16/7eg22/7eg",
  "11/7fffffeg47/7dg18/dg16/ddfff75dfdf7fdfffffffff77ffdff7dfffffffffeg30/6fffdffdg28/edf",
  "fff45fffffffff6e5fffeeffffffdfcfefffffeeffffffffdfeg17/efffffefffffffffdfeeg14/effcffe",
  "fecffcfefffcfffffffefffeg23/e7g19/efffdg10/77feg14/effffffffeffefffff6ffffffffeg14/efe",
  "fffeffeffffeg16/dfccg15/eeeg16/cdfedfccfffffffefecdfffffffffefffefefefffeg30/77g13/7ff",
  "f7g13/eg23/7f777f7f67ffffffeg14/76g16/766efffffcfffffffffeecg27/6fdffffffff7ffefffefcf",
  "cfffcg11/eg22/d5g34/dfffffddfcfffdffffd6fffffffcffff"]

/-- Packed bitset 40 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask40 : Nat := sunMask% [
  "fffffffeg65/eg20/dg23/eg29/cffffffefffffff7fff6g19/7ff7ffffffff7f7feg121/dg17/7g35/7g2",
  "3/77ffff5g11/77ff7g232/eg47/eg17/eg14/7g37/7g18/dg18/7g20/dfdffff7ffffffdg10/7f7g40/eg",
  "35/dg285/dg17/7g30/7g19/7g79/7fff7g19/7g113/cg17/777g60/dff4fffffffffef7f7eff7f7f6g21/",
  "7g71/7g54/dg35/dfffffdg69/dg31/efffff77fffffffff7f7ffffeffffffffdffffffffeffffffffdg56",
  "/cfffffdffdfffffdg233/efffeg67/eg23/7f777f7f7fffffffeg14/7g19/effffffeg10/eeg47/efcg74",
  "/dfffffdffcfffffffff7fffffffcffff"]

/-- Packed bitset 41 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask41 : Nat := sunMask% [
  "fffffffefeg28/decg32/eg17/5fecg23/eg28/ecffffefeg11/eg22/66fffffffff7eeg139/7g59/77fff",
  "f5g11/77ff7g225/efffffeeg34/eg12/eg17/eg14/7fffff7g90/dffffff7g17/7f7fffffffffeg30/cg3",
  "5/dfffffceg23/eg254/dg48/7g19/7g217/cg18/77g58/7fdef4g11/7f7eff7f7f6g21/7g17/eg17/eg23",
  "/eg11/7fffffeg48/dg35/dfffffdg20/dg13/eg34/dg31/efffff77fffffffff6e7g13/dfefffffeg11/e",
  "g17/efffffeg11/eg23/efffdfffffdfffffffeg297/eg23/7f77ff7f6fffffffeg14/7g17/7ffffffffef",
  "ffffffffeeeg27/eg13/efffefefcg74/dfffffdffcfffffffff7g12/"]

/-- Packed bitset 42 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask42 : Nat := sunMask% [
  "fffffffeg83/dffdg53/dg39/5f6g171/7g20/7g20/7ff5fffffdfffffdff7ff7g319/7ffeg27/77g18/dd",
  "g38/d755fff7ffffffdg33/7g17/7feg15/7g23/7ffcfffffdffffffff7ffffffff5g113/dg427/dfffdg1",
  "3/777g60/dcf5fffdfffffffff7eff7f7f6g20/77g34/7g23/7g12/7g53/7dg40/75dfdfffdfffffffff77",
  "ffdff7g41/efffdg37/4g10/7ffffffeffffffffcg77/efffffdfffffdg11/eg24/7g23/dg10/7g29/efff",
  "ffeg23/eg32/ddg17/eg19/effdcfffffffeffddg13/efffeg49/7g41/7f77ff7f77ffffffeg14/77g25/c",
  "g11/eg27/7fdg17/cfdfffdg35/5g40/dffdg22/"]

/-- Packed bitset 43 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask43 : Nat := sunMask% [
  "fffffffefeg47/eeg14/eg17/dfecg16/effffffeg29/dffffffcfffffffdfffcg22/64g14/7f7g132/eff",
  "feg35/eg19/dg11/dfffefdff7ff7g225/efffffeeg47/eg17/eg22/eeg47/ddg40/55fff7ffffffdg10/7",
  "g11/eg30/eg35/ddffffccg23/cg185/dg68/dg286/eg18/7g61/dcf4fffdfffffff7f7eff7f7f6g21/7g3",
  "5/eg41/eg48/dg18/dg16/ddffff5dfdfffdg10/7fffff7dfffffffffeg30/6fffdffdg28/edffff45ffff",
  "fffff6e5g11/dfefffffffeg11/eg17/eg41/efffdfffffdg11/eg119/efefffeffeffffeg16/dfccg17/e",
  "g16/cdfeffccfffffffefecg10/eg11/eg30/7g32/eg23/7f77ff7f67ffffffeg14/7g26/cfffffffffeec",
  "g27/eg10/7ffefffefcfefffeg34/d5g34/dfffffdffcfffdffffd7g12/"]

/-- Packed bitset 44 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask44 : Nat := sunMask% [
  "7ef6f65cf544ffffffdcfcccdcfcceg22/ccg12/7ef77effffff5cf6445cf4467df7555df54c5ff4747676",
  "66ffffff7ff676dcdccd5f5464ffffff74d4c4ffffff747c45555d75ffffff76777ffc5f54545fc455d557",
  "74544cd5d55d5ff4547ff7f6fff5f4dff5f4dffffc5ff5f4fffffffff7f6ffffff7ff5f55ff5f4ffffff7f",
  "f7fffffff45ff5f45ff5f67ffdff5ffffd5ff5f4fff6667f7666fffffffffeef7f7677ffffff7ff666ffff",
  "fffffeef7ff666g11/effffee7f7667ffff667f7666ffffff7ff6fff6fee6d47ce6fdfccffcfccdd4ffc4f",
  "ffffff4fcc4ffffffff7cc4d57ce4fffffff67ff7f4ffd4d47cd4d47cc6f47ce4d7fcccffffff777e6f555",
  "c4f7ffe6fdddfcf777e6fffffff55ff5fffffff755d4f555c6fffffff777f7fff7f6f555c4f555ddf7f7e6",
  "f7ffe6f5ffc5fffffff767f66ffff66ffffee767ff7fffffff7ff76ffffff767f76ffffeefffffff67f76f",
  "67f6676ff66feffeff67f6777ff6e7fff76f67666f4f44cfff444fcfeccg13/4f446fffffff4f446f574f4",
  "fffffffe7776f4ff44f4744ff47466fcfc44f5fffefff45fffffff555c645ff564dffcfc575464ffffff55",
  "d46cffffff755464577c64fffffff7ff76f55f6555546455546e75567455dffcfffffffefefe545f547dfc",
  "54dcdcdc545454ffffffd4f4f4fffffff4545f55557dg13/45f5454d45454545674555455d45cfff554f6f",
  "766f4ff44fdf5c4fcfdccf4f544fffffffff544fffffff4f54ffdfdfdfffffff6ff76f6ff46f4f54ff4f54",
  "6f4fd4ffff54cfff554767e665454e6fff467ffffff545466ffffff54d6f6ffffff745467f55466ffffff7",
  "67776f45f665f5466545466ffffff55f57f5fffff7f77f75f54f45ff4f7dffcfc5f54f4ffffff5fd4f4fff",
  "fff7ff6f4g12/7f77f6ff5ff4ffffff5f54ff7f54f45ffcff5ff4f4ff776edcdf645df755ddffddfc5664f",
  "fffffdfd644g12/5d5665ffffff7e77fefefff45ed6445e56467c56445dd7cc5ff6547f776efc554f7dff4",
  "4fcddce74554cffffff74d544ffffff755d447557f4fffffff67776ffffff74fd4cffffff745d447dd54c7",
  "ff5557676f6f456f45df4f6fefefe5454fcffffff54d4ffffffff745ff455f4f4g13/55fff545ffc5456ff",
  "74f6f455d4fcffffff767e66745444fdfcccfcdccf7c5464ffffff74d4c5ffffff7f54467d5466ffffff76",
  "7776fffffff67666ffdfce74f44475d64c7ff454767666545444ffffffdffccc545f64ffffffdcfcfcffff",
  "ff767666fddcecffffff76f77ff47ff454544454f4ff74544455d55dfffffff67666f45644fdf654fcdeec",
  "f65664fffffff4d645fffffff67666f5f664fffffff67ff6f45fd4ff5644fcdecef45644fffffffff65g21",
  "7/76766effffff5dfc6cdcfced7c746cffffff54dc6cffffff7c746f5d556cffffff767f7ef55f6c5f5f6c",
  "54546efcdcec55d46d5ff47cffffee5f55545ff444dfdccc5f5f44ffffff5ff644ffffff7f76f6ff5464ff",
  "ffffff7776ff5fc45f54445ff7577f7f66dfdffc5ff4f4ffffffdddcccfdfcccddfcceddddccffffffdddc",
  "ccfffffffdddccdfdeecg11/efddfddddddfdfffffffddcccdddcccffffff"]

/-- Packed bitset 45 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask45 : Nat := sunMask% [
  "7ef6f65cf544ffffffdcfcccdcfcceg22/ccg12/7ef77effffff5cf6445cf4467df7555df54c5ff4747676",
  "66ffffff7ff676dcdccd5f5464ffffff74d4c4ffffff747c45555d75ffffff76777ffc5f54545fc455d557",
  "74544c55d55d5ff4547ff7f6fff5f45ff5f4dffffc5ff5f4ffffff7ff7f6ffffff7ff5f55ff5f4ffffff7f",
  "f7fffffff45ff5f45ff5f67ffdff5ffffd5ff5f4fff6667f7666fffffffffeef7f7677ffffff7ff666ffff",
  "fffffeef7ff666g11/effffee7f76677fff667f7666ffffff7ff6fff6fee6d47ce6fdfccffcfccdd4ffc4f",
  "ffffff4fcc4ffffffff7cc4d57ce4fffffff67ff7f4ffd4d47cd4d47cc6f47ce4d7fcccffffff777e6f555",
  "c4f7ffe6fdddfcf777e6fffffff55ff5fffffff755d4f555c6fffffff777f7fff7f6f555c4f555ddf7f7e6",
  "f7ffe6f5ffc5fffffff767f66ffff66ffffee767ff7ffffff77ff76ffffff767f76ffffeeffffff767f76f",
  "67f6676ff66feffeff67f6777ff6e7fff76f67666f4f44cfff444fcfeccg13/4f446fffffff4f446f574f4",
  "fffffffe7776f4ff44f4744ff47466fcfc44f5fffefff45fffffff555c645ff564dffcfc575464ffffff55",
  "d46cffffff755464577c64ffffff77ff76f55f6555546455546e75567455dffcfffffffefefe545f547dfc",
  "54dcdcdc545454ffffff54f4f4fffffff4545f55557dg13/45f5454d45454545674555455d45cfff554f6f",
  "766f4ff44fdf5c4fcfdccf4f544fffffffff544fffffff4f54ffdfdfdfffffff6ff76f6ff46f4f54ff4f54",
  "6f4fd4ffff54cfff554767e665454e6fff467ffffff545466ffffff54d6f6ffffff745467f55466ffffff7",
  "67776f45f665f5466545466ffffff55f57f5fffff7f77f75f54f45ff4f7dffcfc5f54f4ffffff5fd4f4fff",
  "fff7ff6f4g12/7f77f6ff5ff4ffffff5f54ff7f54f45ffcff5ff4f47f776e5cdf645df755ddffddfc5664f",
  "fffff5fd644g12/5d5665ffffff7e77fefefff45ed6445e56467c56445dd7cc5ff6547f776ef4554f7dff4",
  "4fcddce74554cffffff74d544ffffff755d447557f4fffffff67776ffffff74fd4cffffff745d447dd54c7",
  "ff5557676f6f456f45df4f6fefefe5454fcffffff54d4ffffffff745ff455f4f4g13/55fff545ffc5456ff",
  "74f6f455d4fcffffff767e66745444fdfcccfcdccf745464ffffff74d4c5ffffff7f54467d5466ffffff76",
  "7776fffffff67666ffdfce74f44475d64c7ff454767666545444ffffffdffccc545f64ffffffdcfcfcffff",
  "ff767666fddcecffffff76f77ff47ff454544454f4ff74544455d55dfffffff67666f45644fdf654fcdeec",
  "f65664fffffff4d645fffffff67666f5f664fffffff67ff6f45fd4ff5644fcdecef45644fffffffff65g21",
  "7/76766effffff5dfc6cdcfced7c746cffffff54dc6cffffff7c746f5d556cffffff767f7ef55f6c5f5f6c",
  "54546efcdcec55d46d5ff47cffffee5f55545ff444dfdccc5f5f44ffffff5ff644ffffff7f76f6ff5464ff",
  "ffff7f7776ff5fc45f54445ff7577f7f66dfdffc5ff4f4ffffffdddcccfdfcccddfcceddddccffffffdddc",
  "ccfffffffdddccdfdeecg11/efddfddddddfdfffffffddcccdddcccffffff"]

/-- Packed bitset 46 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask46 : Nat := sunMask% [
  "g27/ddg41/7g17/777dff5fddfdg32/7f5d7g20/57f7dg13/77f7ffdff5fffffff77g11/ddddd5ffdg26/7",
  "g28/57ffffdg17/5g12/7fffffdffffdg12/7f7g81/7g11/7g33/dg44/dffddg18/dffdddg12/7fff7g13/",
  "7f7f7g28/dg10/7f7fffff7fffffff7fffff7fff7fffffffdffddfffffff777g17/7g23/7g16/7ff7ff77f",
  "7g14/7ff7g11/7ffffffff7g45/7fdfdfdg16/dffffffff77ff7ffffdffdffffffffdg245/7g23/7ffdfdf",
  "dg10/7fffff7g14/dff5g11/5fffffff7f7g17/ddg22/5f7g15/7f77g14/7f7fffffffdffdff5g139/df7d",
  "g25/dfffdffffffff7g17/7f7ffffffffdfffdffff7fffffffff7g40/77ff7g14/7ff7g19/77g22/77g40/",
  "7g23/77g11/7ffff7g22/77g16/7fff7g23/7g14/7fff7g19/dfddffdffddg12/777f7g62/57ff5g12/75f",
  "f5g20/7g41/77ff7fdg12/7g22/77g255/7fff7g20/dffff7dfdfffffffff7ff7ff5ff7fffffff77ff7ffd",
  "fdffdffdff5fff7g27/7f7g28/dfdffffffff7f7fff7fdg12/7ff7f7fffdffdfffdg51/dg41/dffdffdg10",
  "/"]

/-- Packed bitset 47 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask47 : Nat := sunMask% [
  "g28/dg41/7g65/7g23/7g15/7f7fffff7g23/df7g58/7fffffdg17/5g120/7g11/7g33/dg47/dg19/dffdd",
  "g33/7f7g39/7f7fffff7g17/7g174/7fffdfdg321/dfdg46/dg69/7f7g25/dffdff5g142/dg29/dfffffff",
  "f7g32/dffff7g54/7g128/7g61/7g71/ddg96/7fff7g63/7ff7g38/7g365/7f7g30/dffffffff7f7fff7fd",
  "g15/7f7fffdffdfffdg110/"]

/-- Packed bitset 48 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask48 : Nat := sunMask% [
  "g70/7g20/dffdffdfdg36/7g20/7g18/7f7g13/7g12/dfddf7g119/7g83/7g11/7g33/dg67/dfffdg13/7f",
  "ff7g15/7f7g39/7f7g13/7fffff7fff7g19/7f7g17/7g23/7g16/7g23/7ff7g11/7g56/dfdfdg26/7g292/",
  "dfdfdg31/dffdg11/dfffffff7f7g17/ddg40/7f77g27/dff5g142/dg25/dfffdffffffff7g17/7g10/dff",
  "fdffff7g117/7g77/7g49/7g38/7fff7g25/dffddg96/7dff5g62/77ffffdg12/7g22/77g365/7f7g28/df",
  "dffffffff7f7g23/7g10/dg96/dg13/"]

/-- Packed bitset 49 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask49 : Nat := sunMask% [
  "g70/7g19/7dff5fddg34/7f7f7g20/5g18/7f7fffff7g20/dffddg30/7g29/7g35/7g119/7g33/dg47/dg2",
  "2/dddg30/7f7f7g39/7f7fffff7g13/7fff7g176/dfdfdg37/dg281/dfdfdg10/7fffff7g14/dff5g11/5g",
  "27/ddg22/5g17/7f7g25/dffdg142/df7dg25/dfffdffffffff7g28/dfffdg77/7g110/7g16/7g83/7fff7",
  "g19/dfdfffdfffdg96/7dff5g62/77ffffdg35/77g365/7f7g28/dfdffffffff7f7fff7fdg15/7f7fffdff",
  "dfffdg96/dg13/"]

/-- Packed bitset 50 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask50 : Nat := sunMask% [
  "g70/7g19/7dff5fddfdg32/7f7f7g20/5g47/ddddg31/7g29/7g35/7g23/7g95/7g33/dg71/ddg12/7fff7",
  "g13/7f7f7g28/dg10/7f7g19/7fff7fffffffdffddfffffff7f7g17/7g23/7g16/7g23/7ff7g11/7g56/df",
  "dfdg292/7g26/dfdg33/dff5g11/5g27/ddg22/dg48/dg142/df7dg25/dfffdffffffff7g28/dfffdg77/7",
  "g44/7g127/7g42/7g28/ddg12/7f7f7g79/75ff5g62/77ffffdg35/77g259/7g26/dfdfffffffff7ff7g22",
  "/dfffffdffffff7g27/7f7g28/dfdffffffff7f7g34/dg51/dg41/dffdffdg10/"]

/-- Packed bitset 51 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask51 : Nat := sunMask% [
  "ffffff7fff7g59/7fffffffddffddffffff7dff5g12/7g18/dddg27/75fdfff77g10/77f7fffffffdddfdf",
  "f5dd5g17/7g115/7fff7g43/7ffff7g28/777fff7fffffff7g13/7g10/dfffdg26/7ffff77g22/dfdddf57",
  "ddff77g21/7f7f7fffffffdfdg29/ddffff7g11/7f7fffffffdfdddfff7ddf7f7f7fffffff5ffd5fffffff",
  "7f7g39/777g16/7g23/7ff7fffffff7fff7g11/7ffffffffdg29/dfdffff7ff7ffffffff7f77g10/dffd7d",
  "f7fffd5g10/ddg115/7f7g40/55dfff77g28/55d57755d5g10/d57g19/dfffdg27/dg33/dfdfffdfddg10/",
  "dddffffff7f7g39/755dfff77ff7fffffff77f77ffffffdfddfff55d7g25/7g11/dffffdg47/7g14/dg15/",
  "5ffdf5g19/dfffdg32/7ff7ffffffff7g22/ddg14/5g67/7fff7g35/7ffffffff7g39/7f7fff7g31/7fff7",
  "g68/dfffffff7fffffff7g20/dg25/7f7f7g12/dg43/7ff7fffffffdffdddfdfdff755d5g32/ddg46/7fff",
  "7g11/dfdfffff7g255/dg30/7f7g10/7ff7fffffffffdffdf75d7fffdfffffffff7fff7dg10/7fffffffff",
  "dffdg26/7ffffffff7ffffffff7f77ffffffffddddffff57g12/7ffdf5g18/dg30/dg28/ddfffdfffffffd",
  "ffdg13/"]

/-- Packed bitset 52 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask52 : Nat := sunMask% [
  "g70/7g20/dff5g32/dg29/5fdg16/7f7g151/7g81/7fffff7fffffff7g24/dg94/7fff7fffffffdfdg30/d",
  "g16/7f7g19/7f7f7fffffffdffddfffffff7f7g41/7g16/7g23/7ff7g11/7g20/dg31/dg34/7fffffffdg1",
  "0/dg237/dfffdg27/dg39/dfddg11/dfffffff7f7g41/5g17/7f77g14/7f7g146/dfffdg44/7g155/7g41/",
  "7g35/7fff7g68/dg15/7g130/7dff5g32/ddg70/7g360/dg47/7f7g34/dg51/dg41/dffdg13/"]

/-- Packed bitset 53 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask53 : Nat := sunMask% [
  "g90/7dff5g31/dg251/7g47/7g24/dg65/dffdg37/dfdg35/7g30/ddfff7f7fffffffdffddg92/7ff7ffff",
  "fff7fff7g20/dg65/d7fffffffdg10/dg166/7g28/d5dffff7g14/7g19/dg71/dfdg99/dddg38/dffffdg6",
  "2/dg15/dffffdg107/7g107/7g54/7g35/7g215/755f5g32/ddg64/dg292/7g47/7fff7g21/dg81/7ffdf5",
  "g91/dffdg13/"]

/-- Packed bitset 54 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask54 : Nat := sunMask% [
  "g70/7g19/7dff5g31/dfdg28/7g172/7fff7g83/7fffffff7g24/dfffdg90/7fff7fffffffdfdg47/7f7g2",
  "3/7fffffff5ffd5fffffff7f7g41/7g16/7g23/7ff7g11/7g20/dg48/7ff7g271/dg71/dfddg11/dg236/d",
  "fffdg44/7g110/7g44/7g41/7fff7g35/7g131/7f7g81/75ff5g32/ddg50/7g19/7g286/7g12/7ff7g31/7",
  "fff7g21/dg47/7f7g34/dg93/dffdg13/"]

/-- Packed bitset 55 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask55 : Nat := sunMask% [
  "g70/7g19/7dff5g31/dfdg27/7g221/7ffff7g67/dfffdg32/7g35/7g33/dfdg29/dfffff7g11/7f7g21/7",
  "f7fffffff5ffd5g49/7f7g16/7g26/7g11/7g20/dg29/dffffff7ff7ffffffff7f77g22/7g10/ddg236/dg",
  "71/dfdg11/dfdg126/dffffdg47/7g30/5ffdf5g23/dg44/7g23/dg14/5g67/7fff7g35/7g48/7f7fff7g1",
  "12/7fffffff7g107/7ff7g19/7d5d5g32/ddg326/dg30/7f7g10/7ff7g21/dfffffffff7fff7dg20/dffdg",
  "26/7g17/7f7g31/7ffdfdg18/dg72/dffdg13/"]

/-- Packed bitset 56 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask56 : Nat := sunMask% [
  "7ffff7fcfdf4g17/eg22/cdg16/7g19/7dff5fddfddg10/eg20/7f5c76g18/77ffc5fffd7ffffffff77f7g",
  "19/775d5fffddddg118/7ffffe6eg12/7f7f77g22/efffffeg33/7e7g20/efceg14/effdg23/edfdfdg18/",
  "dg14/dfffffffeddfffffffffefff7fe6g11/efff7e7g21/7fdffdfdeffffffff77f7fffff6g39/7fe6g13",
  "/7g22/7f7ff7ffffeefffffff7fff7ff7f6eg13/77f7ffffffeffffffff7ef7fcfcfcfffffffefffeg29/7",
  "fdfdfcffffffff7ff7g19/dfcg234/7efdff64g10/efffff76g22/effdfdfdg11/7ffff4g14/dff5ffffdd",
  "cg14/5ceg15/7f7g23/efffff6fffffffff7f7fffdg24/dg118/7ffeg19/e5f75g28/7fffffffff7g28/df",
  "fdcg11/eg13/effef76fffeg24/7ffffeg11/7g18/7g10/effffffff7ffff55ffdg36/767ffffffffeg14/",
  "5g15/76fffffffffeg10/77ffdcfcg14/df74g20/dfffffff7eg11/7g21/cffffdefcg10/77f77f77g12/7",
  "77f75g18/77fff7fdg11/7fffffffffdg12/755f5g20/5ff55fffffffeffeffefeg21/67ff7fdff6cg31/4",
  "7e5g342/effdddcg10/eeff5f7g28/d7dffffffff7f7fff5fdg15/7g25/eeg10/eefffffeg19/dffcfffff",
  "eeg31/dffdffdffdfffffff"]

/-- Packed bitset 57 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask57 : Nat := sunMask% [
  "g52/dg17/7g19/7dff5fdg35/7f5f7g20/7ffddg13/77f7g20/7ff5fffdfddg250/dg24/dg22/dg14/dfff",
  "fffffddg32/7f7g23/dffffdg10/7f7fffff7g192/7fdfdfdg292/7g28/dg18/5g17/5g81/7f7g28/dg142",
  "/df7dg38/7g28/dfffdg31/7g45/7g110/7g16/7g45/5g41/7g21/dfffffffdg30/777f75g47/dg12/77ff",
  "7g62/77ff7fdg35/77g365/5f7g28/dfdffffffff7f7fff7fdg15/7g67/dg41/dfffffdfffffff"]

/-- Packed bitset 58 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask58 : Nat := sunMask% [
  "g70/7g19/7dff5fddfdg32/7f7f7g19/77g48/dddg209/7g41/dg47/dg23/ddg32/7f7g28/dg10/7f7ffff",
  "f7g194/dfdfdg33/dg258/7g28/dg18/7g17/5g255/5f75g38/7g28/dfffdg77/7g84/77g24/7g15/7g45/",
  "7g42/7g21/dfffffffdg83/dg12/75ff5g63/7ffffdg35/77g365/5f7g28/dfdffffffff7f7fff7fdg125/",
  "dfffffdfffffff"]

/-- Packed bitset 59 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask59 : Nat := sunMask% [
  "g11/7g54/7ff77fffffffddffddffffff7df7557ff77g22/7ffdfdfff7f777g19/7g29/dfdfdfffffff7f5",
  "55ffff77g125/7g13/7f7777g62/7777g23/7fffffffdfffddfffdg21/7fffff7g14/7ffffffddffddffff",
  "ffff7ff7g22/7fffffffdfdfffff7f7g21/5fffff7g11/7f7fffffffdffddfffffffff7f7g21/7ffffffff",
  "7ffffff777ff7g18/7f7g16/7fff7g19/7ff77ffff7g56/df7ffff77f7ffffffff7777g19/dff75g20/7f7",
  "7fffff7fffffff75f7dg19/55ffff77ff7fffffff7ff7ffffffffddffdfffffff55f75g133/df7f5fdffff",
  "f7f55g20/5f7g39/5fd7g37/dfddg22/dg27/dfddg34/7ff7fff5f7dffffddf5df5g21/7g16/77f7g20/55",
  "f5g22/77fffff5fffffdff5f75g36/7f77ffffffffdfffdfffffff7f57557g35/77g45/7g18/7ffff77g19",
  "/7ffffdf5g10/5dfdg18/7d5fff7ff7g20/dddffdfffffffdf7fdfff7g21/dg14/7g22/7fffffff7ffffff",
  "f7fff7g19/dfdddf7f77g15/7fffffffffdfffff7f7f7g37/77f7ffffffffdffddfffffff755d5f77f77g1",
  "7/77fdf7f5fddffff7f7f7g25/7f7f7fffffff7fff7g20/d755g245/dfffffd7f777g25/7f77ffffffff77",
  "7f7fffffffffdffdffffffffdfff7fff7g22/5f7ffdffd7f5f57g29/7ffffffff777fffffffffddddfffff",
  "fff7g28/dfffddfffffdfdfddg48/dfdg10/ddfdg13/"]

/-- Packed bitset 60 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask60 : Nat := sunMask% [
  "g70/7g19/7dff5g31/dfdg27/7g177/7g83/7g32/dfffdg94/7fffffffdfdg47/7f7g45/7g39/7f7g16/7g",
  "23/7ff7g62/dg18/7ff7g19/dg245/dfffffdg71/5fd7g136/dffdffffdg47/7g53/dfffffdg44/7g110/7",
  "g18/7g25/7g39/7f7fff7g124/7g44/7g58/7g22/755d5g23/7ffdfffdfddg320/dfffffdg43/77f7g21/d",
  "g35/dffdg44/7f7g50/dfffdg73/dffdg13/"]

/-- Packed bitset 61 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask61 : Nat := sunMask% [
  "g70/7g19/7dff55g32/dg27/7g29/dfdg262/dfffdg26/7fffff7g14/7fffffffdffddg11/7g168/7f7g16",
  "/7g26/7g62/dffffff7ff7ffffffff7f77g23/dg61/d5fffff7g10/7g11/ddffdfffffffd7ff5g133/dfff",
  "5fdg29/dg43/dg92/dfdg44/7dg52/7g53/5fffffdg44/7fffffffffdg11/7f5ff5g83/7g84/7f7fff7g66",
  "/dg45/7fffffff7fff7g103/7g10/dffddfffffff7d5d5g32/ddg320/dfffffdg30/7f7g10/77f7fffffff",
  "ffdffdffffffffdg30/dffffdffdg56/ddddg37/dfffdg60/dg15/dg13/"]

/-- Packed bitset 62 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask62 : Nat := sunMask% [
  "g90/7df7557ff77g22/7ffffdfff7ff77g19/7g29/dfdg18/77g139/7f7f77g62/7f77g31/dfffddfffdg4",
  "9/ddffddg149/7ffffff77fff7g18/7f7g16/7fff7g22/7fffff7g56/df7ffff77g10/777g20/dfffdg29/",
  "7g31/d5ffff77g10/7ff7ffffffffddffdfffffffdff75g133/df7f5fdfffff7f5g23/7g41/dg38/dfdg53",
  "/dg44/7dfffffdf5df5g21/7g16/77f7g20/55f5g29/5fffffdff5ff5g36/7f7fffffffffdfffdfffffff7",
  "f5fd5g36/77g45/7g18/7fffff7g26/5g10/7g21/7f7ffffff7g35/7fdfff7g21/dg14/7g30/7fffffff7f",
  "ff7g27/77g98/ddddg32/ddg73/ddg282/7f77ffffffff777f7g29/7g22/5fffffffd7fff7g52/dddfffff",
  "fff7g28/dfffdffffffdfdfdg49/dfdg11/dfdg13/"]

/-- Packed bitset 63 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask63 : Nat := sunMask% [
  "1511159d999d9d999d7f33b73733ffffffff151f95g13/7333f1f1ffd151115ffffff9dfddfffffff1d111",
  "555755715f1ff1d11159d9b9dfd91157d91951d5137ffffff3d1195ffffff7f333f3ff337ffffff9f999df",
  "fffff9d9dddfd115f1d111f5d3917ffbf37g108/1f19159f999d9f999d5f199f1f5917ffffff9f1995ffff",
  "ff7f195f3f3bb71f1f75ff1915ffffff9f9ffdfff95f1f1915ffffff3fbb37ffffff9db99d3df19d753595",
  "153397ffffff3d319dffffff75339f3773bf5f3f95f53f95ffffff9dbfddf531df3f33b755719715b195g1",
  "08/773337ffffff7f3737f73bb7773337ffffff773737ffffff7f333f77b33f7f7f777777f7ffffffffbff",
  "fffffff7f3337773337fffffff51555ffbfbffd99fdff1195f5191ffffffff51f15fffffff5111ff73337f",
  "f1f35f51115ffffffff9dddf511fffd9f9df73ff7f5dd5f371f97ffbd9dffffff755995f71917ffffff3f1",
  "995ffffff755d5f777f7fbf1fffb51917ffffffbdbdfdf5195f3d1915753d37b59915f511f5fdddfdfd19f",
  "ffffffff511f7fffffff511f5fffffff5d1fff733ffff1ff5g13/d9dfdf511fffd11f5f5f3fff5f1f51f19",
  "f59d99fd1d1ff55511ff15f1f7ffffff1531f5ffffff7591ffbfbbff5ffff5153ff5g18/1d19ff5531f715",
  "f9f53ff515fdbd9d5d17155d1df51d1517ffffff1d3515ffffff7d1f1f3fb737ffffff1d371fffffff9f9d",
  "ddfd555f1d17157d3517ffffff151f55bfbbff1ff1555575d51711ffffffff151155ffffff7d135f373377",
  "1f1f55151157g14/155f1d1555553157159155551395ffffff5d1195d5139d553197ffffffd51195ffffff",
  "f5159ff733ff5f5f95551195ffffffdf9fdfffffff5d19d5553ff755b1951591b59d9b9d1dd1955f919515",
  "99f7ffffff159195ffffffffd19fffffff1f9f95f59195ffffff9d9dddf5g10/55f5df1591951f1f1f9f9d",
  "9f1ff51f7f77ffff151fffffff1f151fffffff7f153f3f373f9f9f1f1ff51fffffff9f9fdfff155f1ff71f",
  "ff351f1f951fffffff9d999d1d531d5557d51d1137fffffff51195fffffffd99df3773373f1f55151f35ff",
  "ffff9dfdddf5115f1d311557755755d55735151fbd99ffff3f3g19/37b33g13/37333fffffff35191fffff",
  "ffbdbddff511df7d5d5f75351f35911ffd999dff999ffffbbffd999ffd999ffffffffdd9ddg15/bbfffbfb",
  "ffdd99dffffffffbffffdf9fffd999dffffffff9f9fff15fffd9dfffd55fff515ffff9dfffffffff515fff",
  "ffffff715fff73fffff1ffff515fffffffffdfdfff515fffdf7fff57ffff595ff55f315ddfb9d5df71555f",
  "39555ff5fffffffddfb9dfffffffdfb9f77ff37ffff9d55f315ffffffddffddf5f35ffdfb9dfdfb9f55f77",
  "51793bd9f9bbfff133d5713bd1f133fffffff171f3fffffff7ff33f3f733f1f1f7f17137dffffff9fdffdf",
  "fffff1f13bdd7333f17933d1f311f9f999d1f911f5f11fd1f911g21/111f3f3b3f1f1f1f1ff11dffffffbf",
  "9dddfff15f3f131f5fbfff1f919d9d9f9dffffff9d9fddffbfbfdf9fdfffffff9ddffdffffffff9f9fffbf",
  "bf9f9f9d9d9f9fffffff9f9fddfd9fdf9fdf9dddbf9fbfffbf"]

/-- Packed bitset 64 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask64 : Nat := sunMask% [
  "1511159d999d9d999d7f33b73733ffffffff151f95g13/7333f1f1ffd151115ffffff9dfddfffffff1d111",
  "555755715f1ff1d11159d9b9dfd91157d91951d5137ffffff3d1195ffffff7f333f3ff337ffffff9f999df",
  "fffff9d9dddfd115f1d111f5d3917ffbf37g108/1f19159f999d9f999d5f199f1f5917ffffff1f1995ffff",
  "ff7f195f3f3bb71f1f75ff1915ffffff9f9ffdfff95f1f1915ffffff3fbb37ffffff9db99d3df19d753595",
  "153397ffffff35319dffffff75339f3773bf5f3f95f53f95ffffff9dbfddf531df3f33b755719715b195g1",
  "08/773337ffffff7f3737773bb7773337ffffff773737ffffff77333f77b33f7f7f777777f7ffffffffbff",
  "fffffff7f3337773337fffffff51555ffbfbffd99fdff1195f5191ffffffff51f15fffffff5111ff73337f",
  "f1f35f51115ffffffff9dddf511fffd9f9df73ff7f5dd5f371f97ffbd9dffffff755995f71917ffffff3f1",
  "995ffffff755d5f777f7f3f1fff351917ffffffbdbdfdf5195f3d1915753d37359915f511f5fdddfdfd19f",
  "ffffffff511f7fffffff511f5fffffff5d1fff733ffff1ff5g13/d9dfdf511fffd11f5f5f3fff5f1f51f19",
  "f59d99fd1d1ff55511ff15f1f7ffffff1531f5ffffff7591ffbfbbff5ffff5153ff5g18/1d19ff5531f715",
  "f9f53ff515fdbd9d5d17155d1df51d1517ffffff1d3515ffffff7d1f1f3fb737ffffff1d371fffffff9f9d",
  "ddfd555f1d17157d3517ffffff151f55bfbbff1ff1555575d51711ffffffff151155ffffff75135f373377",
  "1f1f55151157g14/155f1d1555553157159155551395ffffff5d119555139d553197ffffff551195ffffff",
  "f5159f7733ff5f5f95551195ffffffdf9fdfffffff5d19d5553ff755b1951591b59d9b9d1dd1955f919515",
  "99f7ffffff159195ffffffffd19fffffff1f9f95f59195ffffff9d9dddf5g10/55f5df1591951f1f1f9f9d",
  "9f1ff51f7f77ffff151fffffff1f151fffffff7f153f3f373f1f9f1f1ff51fffffff9f9fdfff155f1ff71f",
  "ff351f1f951fffffff9d999d1d531d5557d5151137fffffff51195fffffffd99df3773373f1f55151f35ff",
  "ffff9dfdddf5115f1d311557755755d55735151fbd99ffff3f3g19/37b33g13/37333fffffff35191fffff",
  "ffbdbddff511df7d5d5f75351f35911ffd999dff999ffffbbffd999ffd999ffffffffdd9ddg15/bbfffbfb",
  "ffdd99dffffffffbffffdf9fffd999dffffffff9f9fff15fffd9dfffd55fff515ffff9dfffffffff515fff",
  "ffffff715fff73fffff1ffff515fffffffffdfdfff515fffdf7fff57ffff595ff55f315ddfb9d5df71555f",
  "39555ff5fffffffddfb9dfffffffdfb9f77ff37ffff9d55f315ffffffddffddf5f35ffdfb9dfdfb9f55f77",
  "51793bd9f9bbfff133d5713bd1f133fffffff171f3fffffff7ff33f3f733f1f1f7f17137dffffff9fdffdf",
  "fffff1f13bd57333f17933d1f311f9f999d1f911f5f11fd1f911g21/111f3f3b3f1f1f1f1ff11dffffffbf",
  "9dddfff15f3f131f5fbfff1f919d9d9f9dffffff9d9fddffbfbfdf9fdfffffff9ddffdffffffff9f9fffbf",
  "bf9f9f9d9d9f9fffffff9f9fddfd9fdf9fdf9dddbf9fbfffbf"]

/-- Packed bitset 65 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask65 : Nat := sunMask% [
  "fdffddg50/7g10/7777fffffffdfffdfffffff5df755ffffff7ff7g17/7ffffdg57/dg27/7g163/7ffff7f",
  "fffffff7fffffffffdfdfffffffffdg11/7g24/dfffdg32/7g11/7ff7ffffffdfffdffd7fdffffff7fffff",
  "fdff7d5g120/7g42/7g10/777g21/7fff7g17/dg12/dffdg35/7ff7ffffffff7777ffffffffdfddfd57g16",
  "/df5g21/dffdg30/7f7g26/dff5fff7ffff7g13/dg53/77g23/dffff557g19/7fffffdfffffffdfffdfdg7",
  "1/dg15/dg78/dfdfffffdg22/dfffdffffff5ff7f5dffffdg62/d75f5df755ffffff5fd755g109/dfffdff",
  "ffff5df7f5dfdffdg43/7f7f7ffffffdfdfddg18/5ff7d5g15/7g38/7f7g29/777f7ff77fffffff7ff7g14",
  "/5df7ffdffffdg30/77fff7ffffff77ff77ffffffdfffddffffdg13/5ff757fdffdg61/777f7g11/dfffdf",
  "ff7dff5g14/dffdg14/ddg64/dfffffdffdfffffffffdfdg110/dffddfffffffff7f7fffffdg31/7fff7ff",
  "fffff7f777g10/ddf5f75ffdffddfffffffff77dfffffdg11/ddffffdg30/7f7fffffffff7f777g19/dfff",
  "fdffffff5ff77dffffdfffffff7ff7ffffdffdg30/7g15/7fffffffffdfddfff77ffff75fffffff7fd7fdf",
  "dfffdffffffddfffdg60/dffffffdffdfdfffdg13/"]

/-- Packed bitset 66 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask66 : Nat := sunMask% [
  "g90/5dff55g282/7ffff7g42/7g24/dg65/dffdg217/7fff7g72/7g25/d57g106/dg76/77g28/77g20/7g1",
  "9/dg71/dg102/dg44/dg62/dffffffffdffffff7ff7f5g210/7ff7f7g54/7g35/7ff7g69/7g142/7dff5g3",
  "2/dg65/dg153/dg31/7fff7g25/7f77fffffddfffffffff77g55/7g47/7fff7g55/7g32/7ffffff7ffffff",
  "f7ffffdg85/dffdfdfffdg13/"]

/-- Packed bitset 67 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask67 : Nat := sunMask% [
  "g90/7dff5g28/7g62/dg191/7ffff7g30/dg245/7g77/7fff7g72/7g22/ddfff7g74/7f7g26/dg137/dg11",
  "/dg73/dg15/dg325/dfffdg11/5g62/dfddg22/ddg15/7g38/7f7g31/7f7ff77g25/5ff7g38/7g27/ddg10",
  "6/dfffffff7fff5g14/dg83/dffffffffdg11/dg110/dffdg10/7g39/7fff7g22/ddf7f77ffdffddg66/7g",
  "68/7g38/7g32/7ffffff7g12/dfdfffdg11/dg60/dfffffffffdfdfffdg13/"]

/-- Packed bitset 68 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask68 : Nat := sunMask% [
  "g78/dfffdfffffff7df755g32/dg57/dg191/7ffff7g67/dfffdg32/7g21/dfffdffd7fdffffff7g175/7g",
  "34/7fff7g30/dg38/7ff7g22/ddfd77g76/7g26/dff5ffffffff7g67/77g23/dffff557g33/dfffdfdg166",
  "/dfdfffffdg399/7g31/77ff7ff7g27/dg41/7fff7g130/dfffffff7dff5g32/ddg212/7fffffdg31/7fff",
  "7g22/ddf5f75fffffddg35/dg30/7f7g38/dg24/7fffffffdffdg30/7g25/dfddfff77fffffdg26/dfffdg",
  "60/dfffffffffdfffffdg13/"]

/-- Packed bitset 69 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask69 : Nat := sunMask% [
  "fdfffdg84/5dff5g283/7ffff7g20/dfffffffffdg36/dg58/dfffdffdffdg217/7fff7g72/7g22/ddfff7",
  "g74/7f7g26/dg137/dg11/dfdg71/dg96/dg405/7g33/7f7ff77g25/dg42/7fff7g130/dfffffff7dff5g1",
  "4/dffdg80/dffffffffdg122/dffdg50/7fff7g22/ddf5f75fffffdg67/7f7g105/7g25/dffdg25/dfffdg",
  "11/dg60/dfffffffffdfdfffdg13/"]

/-- Packed bitset 70 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask70 : Nat := sunMask% [
  "ddffddg54/5f5ffdg24/5dff5g13/ddg14/dg20/dffdg37/dfdfffffffff7ff77f7f7f7g115/dg11/dfdff",
  "d7g64/dffffffdffffdg24/7fffff7df7g15/dffdg19/5fffdg13/dfffdff5ffdf7ff7fff7f7ffddffdg12",
  "1/7g77/7fff7f7g31/77g18/ddg22/7dg16/ddfff7ffffffddff7ff7ffdg21/7f7g17/7fd7g41/dffffdff",
  "fffff7f7fffffffddg108/dffffdffffffdg47/dffffdg24/dg16/dfffffdffffffdfdffdg62/dffdfffff",
  "fdffffdg229/dfffdg10/d5g21/7f7g38/dfddf5g11/7f7ffffffddg16/df7f77g18/dg23/dg17/dfffff5",
  "f7fff5g25/5f7fddg19/df7d5g18/7fff5g13/dfffddf5f7ffffffff7f7777ddg43/77g41/dfffffff7dff",
  "5f77f7ffffdfdffdfffdg79/dfffffdg30/5ffffd7g16/dg24/5g28/dfffff77g10/dffdg16/7g15/dffdd",
  "g22/dg17/ddf7f77ffdffdffffffffdg44/7g19/7f7f7g32/7777fffffffdg13/dfff7f77g42/7g23/7fff",
  "ff7f7fffffdfdffdddfffdg11/dg23/dg18/dfffddg12/dfffdfffffdfdfffdg13/"]

/-- Packed bitset 71 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask71 : Nat := sunMask% [
  "g90/7dff5g53/dg37/dfdg15/7f7f7g127/dffffd7g64/dffffffdffffdg322/7g33/77g18/ddg40/ddfff",
  "7ffffffdg31/7f7g17/7g44/dffffdfffffff7f7ffffffffdg113/dg101/dg325/dfffdg33/7f7g38/dfdd",
  "f5g13/7g26/7f77g66/7f7fff7g25/dg27/dg41/ddfdg10/7ff77ffdg86/dfffffff7fff7f7ff7ffffffff",
  "fdg83/dfffffdg125/dffdg35/ddg40/ddfffffffdffdffffffffdg44/7g56/7ff7g25/7f77g85/dfdfffd",
  "g11/dg23/dg36/dfffffffffdfdfffdg13/"]

/-- Packed bitset 72 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask72 : Nat := sunMask% [
  "g91/dffdg53/dg57/7f7g129/dffdg77/dg356/7g19/ddg22/7dg16/ddfff7ffffffddff7ff7g26/7g17/7",
  "g44/dffffdfffffffff7g182/dg56/dg391/ddf5g11/7f7g28/77g66/7g35/dg23/dg23/dg17/ddfdg14/7",
  "g47/7g41/dg110/dfffffdg30/dfffff7g41/5g85/ddg22/dg17/ddg10/dg53/7g23/7g32/7f77g21/dfff",
  "ff77g194/"]

/-- Packed bitset 73 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask73 : Nat := sunMask% [
  "fdffddg84/5dff5g53/dg39/dg17/7f7g127/dffffd7g71/dffffdg30/7ff7g18/dg37/dfffdfffffdffff",
  "7fffff7g128/7g77/7fff7f7g31/77g18/ddg40/ddfff7g38/7f7g17/7fd7g41/dg12/7f7g122/dg182/dg",
  "260/7g21/7f7g57/7g26/7ff7g18/dg47/5f7fff5g25/5g24/dffddg54/7ff777g88/dfffffff7dff5f77f",
  "7fffffffffdg83/dg41/dg17/dg53/dg17/dffdg16/7g15/dffddg40/ddf7f77ffdffdg53/7g57/7f7g25/",
  "7f77g87/dfffdg11/dg23/dg36/dfffffffffdfdfffdg13/"]

/-- Packed bitset 74 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask74 : Nat := sunMask% [
  "g90/7dff5g91/dfdfffffffff7ff7ff7f7g129/dffffd7g71/dffffdg322/7g33/77g18/ddg22/7dg16/dd",
  "fff7ffffffddff7ff7g24/7f7g17/7fd7g41/dg12/7f7g182/dg24/dg97/dg260/5g21/7f7g40/ddg13/7f",
  "7g26/7f77g42/dg17/dfffff5f7fff5g25/5g24/dffddg22/dg17/ddg12/7f7f7g89/dfffffff7dff5f77g",
  "95/dg41/dg17/dg53/dg53/dffddg22/dg17/ddfffffffdffdg53/7g23/7g33/777g25/7f77g74/7g119/"]

/-- Packed bitset 75 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask75 : Nat := sunMask% [
  "fffffdg31/dffddg13/7g11/7f77fffffffddfdffffffff5df755ddfddg22/dffffdg19/dfffffff7g29/d",
  "fdfffffffff7f777fdffddg117/dfdg13/dfddg14/dfddffffffff7f5dff7ffff7g18/dfdg11/5d57g31/d",
  "fdfdg13/dfdddffffffff7fffff7g11/7ff7ffffffddffddg11/7fdffdg152/77f77ffffff7f7ffff7g11/",
  "7fff7g18/7fff77g32/dg16/ddf55ffffffffd5ffff7ff7ffffffff7777fffffffffdddg11/dg14/dfdg33",
  "/5fd5ffffffff5fffff7g10/7ff7ffffffffdfdfdfffffffd5d55fdg12/dffdfffffffffdg21/757f5ffff",
  "ffffd5fff77g23/ddfdffffffff55f5g17/dffffff7dfff5fdfdg16/77f5ffffff7ff5g14/777ff7g18/7f",
  "7dfffffdg44/ddg42/dg10/ddffffdg120/dfddffffff5ffff5dfdffdg12/df7fd5ffffffffdg15/7f7ff7",
  "ffffffdfffdfffffff5f5fd5g29/7g19/7f7f7g25/7f7f7g48/5ffdg20/dff55fffffff7f5dff7g35/5ff7",
  "dg26/dg23/dfdddfffffffffdfff7fff7fffffff7ff77g19/df555fffddfffffffffdg63/777f7ffffffff",
  "dfddfffffff7d5d5ffdfddg11/dg32/dddddg50/ddddg124/dg12/5fffffdg16/ddg13/7fff7fffffff7f7",
  "7g11/ddg10/ddg14/dg14/dfffffdg13/7ff7g13/7f7fffffffff777f7fffffffffdg11/dffdg24/7ffdff",
  "ffddfdg56/ddddffffff7f5fdg18/dfffffffdfffdg18/dddffdffffffffdg27/dfdfffffffffdfdfdffff",
  "fdfffffff"]

/-- Packed bitset 76 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask76 : Nat := sunMask% [
  "g67/7f77fffffffdg11/7df755g32/dg27/7g29/dfdg189/7ffff7g67/dfffdg26/7fffff7g11/7ff7ffff",
  "ffdfffddg11/7g168/7f7g16/7g26/7g64/7ffff7ff7ffffffff7777g86/5fffff7g10/7g15/dfffffffd5",
  "ff5g62/dffff7g24/dg40/dfffdfdg168/dg147/7ffff5fffffdg42/7f7ff7ffffffdg11/7f5ffdg79/7ff",
  "f7g48/7g35/7f5fff7g38/7g27/dg45/7fffffff7fff7g118/dfffffff7d5f5g354/dfffffdg30/7f7ffff",
  "fffff7f7f7fffffffffdg11/dg27/7fffffffdffdg56/dfddffffffff7g28/dfffdg60/dg15/dg13/"]

/-- Packed bitset 77 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask77 : Nat := sunMask% [
  "fffffdg72/dg11/5df755g92/dg139/dg43/7f7fff7ffff7g98/7fffff7g21/dfffddg11/7g168/7f7g39/",
  "7fff7g69/7ff7g22/ddg74/7fffff7g26/dg75/7fff77g23/dg32/dfffffffdfffdfdg168/dg10/dg388/7",
  "fffff7g35/5ff7dg26/dg41/7fff7g130/dfffffff7dff5g17/dg89/dg125/dg50/7fff7g22/ddg78/7f7g",
  "63/7g67/dffdffffff7g22/dfffffffdfffdg60/dg11/dfffdg13/"]

/-- Packed bitset 78 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask78 : Nat := sunMask% [
  "g90/7ff777g32/dg19/dfffffff7g29/dfdg18/ddg169/7ffff7g32/7f7g32/dfdfdg54/ddffddg16/dg15",
  "2/7ff77ffffff7f7g16/7fff7g22/77g49/dffdg10/5ffff7g11/777g24/dg50/5ff5ffffffff5fffff7g1",
  "0/7ff7ffffffffdfffdfffffffd5f75g27/dg21/757f5ffffffffdffff7g24/ddfdffffffff55f5g25/dff",
  "fdfffdg19/dfffffffff5g40/7dfffffdg44/ddg42/dg10/dfffffdg130/7ffff5dffffdg26/dg15/7f7ff",
  "7ffffffdfffdfffffff7f5fdg50/7fff7g29/7g51/dg20/dff5ffffffff7f5dff7g38/7g27/dg23/dfddg1",
  "0/dfffffff7fffffff7fff7g27/ddg97/7d5d5ffdfddg44/ddfddg50/dfddg265/7ff7g13/7f7fffffffff",
  "777f7g49/7ffdfffffdfdg57/dddffffff7f7g28/dfffdg18/dddg11/dg27/dfdg13/dfffffdfffffff"]

/-- Packed bitset 79 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask79 : Nat := sunMask% [
  "dfdfddffdfdfdddfff7g17/dd5fddg20/7g15/dg11/5dff55g14/33f7ffdfdffffff7ffbfdg15/1fd7g38/",
  "dg12/3ffff3bf7g114/5f5f5fffffff9fdffd7f3f9g13/bffbg14/bfffbg31/1ffb5dg230/bfbfffffff7f",
  "ff3fffbfbg15/bg17/bfbg31/7fff7f7fff7fffffffff3777ffbg11/77dg17/d5g14/bfbfffff75g16/ddg",
  "11/dg20/bffdg10/dg13/bf5fd5g41/dg12/7f3f7g115/5f7ff5fffffd9dfffdffbg44/5g24/9dffffffbg",
  "17/bg10/dbg15/9dbg15/bfffbg21/dg10/dffffffbg228/3b5g10/bfffff9g17/ddg23/7g16/ddg15/7ff",
  "ffffff7f1f9fffbfdfffffbf7f77g16/9fdg17/bfffff1g15/dfffffffff7fff5fff377g16/bffdd5f3fff",
  "f7dg14/d93d5g36/dfffddffffffddf755ff7777ffffff3f17fffddfffff7f3g21/bg43/dfffffff7dff5f",
  "77f77fffffffffbb9fffffdfffffbfffffbg14/ddfddg51/bddg120/dffb9ffffbffffff7d7ff7bg16/bdd",
  "g16/bfffff9g13/dfffddg24/bff3bfffffffff7fbf7ff7g14/bfff7g23/7g25/7fffffff7b7fffffff3f3",
  "3ffffdbfdffdfff7f37g32/bfbg23/dffdffffff7ff3g16/9fbdfffffffddffdffbfbg13/dg25/bf9dg12/",
  "dfdfffffffffdfffddffbfffffffff"]

/-- Packed bitset 80 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask80 : Nat := sunMask% [
  "g62/7g27/5dff5g53/dg39/dg12/7ffff7g134/d7g71/dffffdg322/7fffff7g27/77g18/d5g22/7dg16/d",
  "dg62/5fd5g41/dg12/7f7g129/ddg51/dg25/dg96/dg372/7g18/dg23/dg29/5g25/ddg23/dffddg57/777",
  "g88/dfffffff7dff5f77f7g102/dg142/7g18/ddg22/dg17/ddg64/7g23/7g33/7f7g25/7f77g71/7g122/"]

/-- Packed bitset 81 in the quad geo2r06pos z certificate. -/
noncomputable def certificateQuadGeo2R06PosZMask81 : Nat := sunMask% [
  "g36/dd5fddg20/7g27/ddffdg51/5g41/dg12/7ffff7g129/dfdffd7g71/dffffdg244/7g77/7fffff7g27",
  "/77g18/d5g22/7dg16/ddg11/dg50/7fd7g41/dg12/7f7g182/dg24/dg53/dg43/dg325/ddg15/7g29/7g1",
  "8/dg23/5g29/5g25/df7f7g20/dffd5g36/dfffddffffffdfff5fff7f77g22/7g65/dfffffff7dff5ff7g2",
  "42/7ffff7g18/ddg22/dg17/ddg38/7g25/7g23/7g25/7fffffff7f7g21/dfff7f77g194/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R06PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R06PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R06PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R06PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R06PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R06PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R06PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R06PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R06PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R06PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R06PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R06PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R06PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R06PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R06PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R06PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R06PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R06PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R06PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R06PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R06PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R06PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R06PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R06PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R06PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R06PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R06PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R06PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R06PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R06PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R06PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R06PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R06PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R06PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R06PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R06PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R06PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R06PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R06PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R06PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R06PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R06PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R06PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R06PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R06PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R06PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R06PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R06PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R06PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R06PosZMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R06PosZMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R06PosZMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R06PosZMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R06PosZMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R06PosZMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R06PosZMask55
private noncomputable def m54 : Nat := certificateQuadGeo2R06PosZMask56
private noncomputable def m55 : Nat := certificateQuadGeo2R06PosZMask57
private noncomputable def m56 : Nat := certificateQuadGeo2R06PosZMask58
private noncomputable def m57 : Nat := (sunMask% ["g2592/"])
private noncomputable def m58 : Nat := (sunMask% ["g2592/"])
private noncomputable def m59 : Nat := certificateQuadGeo2R06PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo2R06PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo2R06PosZMask61
private noncomputable def m62 : Nat := (sunMask% ["g2592/"])
private noncomputable def m63 : Nat := certificateQuadGeo2R06PosZMask62
private noncomputable def m64 : Nat := certificateQuadGeo2R06PosZMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo2R06PosZMask64
private noncomputable def m65 : Nat := certificateQuadGeo2R06PosZMask65
private noncomputable def m66 : Nat := certificateQuadGeo2R06PosZMask66
private noncomputable def m67 : Nat := certificateQuadGeo2R06PosZMask67
private noncomputable def m68 : Nat := certificateQuadGeo2R06PosZMask68
private noncomputable def m69 : Nat := certificateQuadGeo2R06PosZMask69
private noncomputable def m70 : Nat := certificateQuadGeo2R06PosZMask70
private noncomputable def m71 : Nat := certificateQuadGeo2R06PosZMask71
private noncomputable def m72 : Nat := certificateQuadGeo2R06PosZMask72
private noncomputable def m73 : Nat := certificateQuadGeo2R06PosZMask73
private noncomputable def m74 : Nat := certificateQuadGeo2R06PosZMask74
private noncomputable def m75 : Nat := certificateQuadGeo2R06PosZMask75
private noncomputable def m76 : Nat := certificateQuadGeo2R06PosZMask76
private noncomputable def m77 : Nat := certificateQuadGeo2R06PosZMask77
private noncomputable def m78 : Nat := certificateQuadGeo2R06PosZMask78
private noncomputable def m79 : Nat := (sunMask% ["g2592/"])
private noncomputable def m80 : Nat := certificateQuadGeo2R06PosZMask79
private noncomputable def m81 : Nat := certificateQuadGeo2R06PosZMask80
private noncomputable def m82 : Nat := certificateQuadGeo2R06PosZMask81
private noncomputable def m83 : Nat := (sunMask% ["g2592/"])
private noncomputable def m84 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [24996, 27929, 22219, 50277, 39787, 30848, 16866, 41982, 39825, 68967, 22486, 64949, 167131,
    44180, 95809, 405, 28449, 59436, 17115, 146624, 78308, 76894, 6938, 221313, 188724, 44278,
    6974, 158473, 22496, 63970, 120543, 7014, 68987, 64055, 17083, 50476, 16946, 398, 59278,
    17238, 63815, 40984, 127413, 40864, 72913, 78751, 183216, 65848, 127166, 29492, 42345, 38547,
    31997, 141238, 95912, 84368, 183704, 239197, 129356, 28616, 45011, 127426, 31976, 59545,
    38707, 70736, 141818, 1382, 18190, 40324, 86349, 198726, 22776, 38901, 184434, 68461, 69009,
    45269, 183738, 188745, 18158, 155764, 43527, 25351, 25872, 18094, 115045, 146917, 97517,
    60205, 120775, 45193, 96412, 50986, 126824, 117572, 101623, 18350, 27974, 69084, 193043,
    147546, 91848, 78894, 164234, 97867, 128761, 42382, 60087, 22994, 18141, 798, 197567, 98947,
    32251, 168966, 51916, 192472, 150026, 1516, 168018, 134644, 96243, 198072, 45617, 77204,
    118710, 213207, 121221, 127482, 102292, 138118, 170356, 40685, 198331, 40628, 121123, 151975,
    79579, 112468, 71408, 155486, 134233, 45335, 164416, 163373, 115200, 66102, 18558, 71200,
    107758, 46621, 125607, 158986, 218378, 77233, 84849, 38687, 179454, 215957, 134557, 147753,
    142384, 117875, 43669, 66978, 46301, 10392, 122042, 106445, 88003, 211325, 90922, 129532,
    212309, 140416, 24632, 61015, 142123, 52487, 23375, 175772, 26135, 87826, 159594, 73858,
    68641, 178370, 115720, 101230, 92431, 108993, 52869, 90978, 73998, 214443, 42733, 53021,
    98220, 68671, 130236, 54046, 19413, 197599, 67065, 47638, 121678, 53441, 80068, 211336, 32759,
    31595, 69253, 1692, 182245, 183678, 98296, 80929, 167963, 47377, 69511, 174698, 206868, 78099,
    98788, 79829, 80980, 190207, 35431, 35797, 71273, 47033, 20182, 35521, 167376, 54472, 96810,
    3383, 115430, 52966, 190316, 39115, 67024, 71595, 35565, 3980, 61917, 39167, 43750, 71325,
    114197, 122075, 24772, 152084, 65264, 256342, 114229, 121611, 32711, 138261, 3571, 64594,
    4102, 147850, 9612, 10822, 46511, 154676, 174652, 212325, 73400, 90932, 175138, 198892,
    192533, 25868, 61758, 42266, 53781, 31016, 157336, 3443, 66530, 87948, 69333, 90051, 128858,
    74078, 250775, 88235, 47205, 38861, 10788, 88322, 185442, 170838, 225737, 257482, 130489,
    65617, 30282, 12465, 82864, 200276, 200294, 229247, 203641, 151352, 223612, 195718, 36159,
    4553, 4572, 199128, 160544, 261240, 177168, 185678, 251165, 171088, 36328, 128076, 247835,
    167446, 217637, 237628, 83176, 150129, 55520, 190705, 219506, 62435, 55579, 227619, 244284,
    254980, 169199, 5070, 139052, 116450, 143236, 207791, 236442, 71995, 108285, 160814, 176540,
    75093, 5120, 237754, 55836, 229337, 62632, 139249, 222941, 212549, 110703, 48286, 5353, 68713,
    156911, 177473, 227767, 197141, 143805, 237154, 251028, 126222, 204701, 227144, 251545, 99968,
    117022, 171735, 75571, 219820, 197951, 177784, 230845, 264698, 14904, 264183, 56949, 56963,
    250249, 166183, 148654, 98496, 15047, 149655, 246745, 208165, 132337, 132354, 215389, 39491,
    236951, 226875, 98562, 242555, 68517, 228014, 161623, 206668, 238558, 211905, 218450, 94771,
    144490, 191458, 15342, 63253, 98639, 128322, 249766, 6484, 154040, 219997, 216831, 163883,
    154094, 139798, 197471, 226072, 156146, 154181, 119131, 166552, 33922, 78492, 77802, 233179,
    140963, 166617, 232655, 189039, 174228, 188239, 106322, 178962, 105361, 239833, 198160,
    148925, 58088, 166736, 264714, 39627, 49963, 146240]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [67853, 89221, 95519, 261098, 133690, 40374, 89321, 239789, 196736, 182169, 168341, 162011,
    58483, 105607, 149062, 16513, 146399, 205487, 89444, 238277, 95690, 167666, 38415, 89596,
    226285, 16774, 134019, 151514]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [31756, 39, 28371, 23966, 118211, 97476, 62, 69, 141088, 31762, 91488, 6885, 25161, 107137,
    77914, 163974, 59226, 68327, 44301, 39801, 44323, 158454, 17131, 29382, 229, 167159, 59398,
    25182, 84405, 146648, 17091, 7298, 7717, 29420, 78549, 198061, 22434, 78727, 7105, 95980,
    29442, 44598, 22655, 31341, 23189, 168817, 155681, 29599, 173949, 19575, 60295, 98998, 175824,
    868, 8419, 184684, 63846, 22821, 1156, 120788, 96124, 60305, 137773, 188292, 44725, 174406,
    18496, 141860, 41120, 45094, 66652, 118756, 60148, 227424, 65160, 38566, 40453, 7982, 86076,
    108589, 91732, 187339, 120687, 73064, 174430, 60430, 9097, 217088, 225144, 61503, 172923,
    196920, 108097, 9257, 188831, 47538, 41469, 47595, 19356, 33848, 115577, 217106, 122063,
    145723, 44050, 86467, 911, 78811, 59684, 7678, 1360, 22863, 25718, 51418, 189855, 1555, 2822,
    2947, 122287, 214389, 194066, 51745, 8894, 23357, 78936, 121335, 121360, 84693, 79966, 134345,
    19928, 77252, 167970, 96297, 175614, 129968, 26622, 221363, 35378, 73630, 46968, 32578,
    201750, 147949, 179521, 34863, 121977, 147413, 114333, 136129, 115589, 47156, 195057, 53947,
    225290, 107820, 105976, 91007, 35092, 108119, 91016, 200210, 173006, 72551, 54069, 92954,
    52349, 18835, 39252, 102662, 13623, 157101, 253430, 108627, 56047, 196000, 106170, 263018,
    56069, 158775, 14210, 251676, 166080, 236344, 94675, 128317, 238811, 216202, 49659, 97351,
    241126, 166710, 148951, 124333, 239769, 197733, 244835, 38395, 263379]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [77903, 23971, 187316, 149825, 50487, 193202, 44492, 22610, 174279, 7045, 76857, 27939, 22355,
    22843, 63936, 43440, 91638, 34225, 167745, 60142, 68353, 251778, 127112, 81327, 95875, 120759,
    141753, 168811, 746, 91769, 149974, 73746, 46437, 154658, 92252, 164606, 86528, 115502,
    134385, 11841, 170616, 82032, 71351, 155746, 103895, 193915, 21193, 204665, 251312, 154897,
    199763]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [77903, 23971, 22285, 135854, 187316, 225229, 126799, 44492, 76857, 27939, 22355, 68817, 22610,
    22843, 9109, 31302, 7045, 95961, 242809, 95875, 34536, 120759, 168811, 167745, 60142, 73746,
    92252, 86528, 47447, 11286, 200973, 69601, 141988, 170616, 218387, 93463, 155746, 217872,
    245592]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [167116, 77903, 187316, 50378, 34004, 44492, 86141, 68817, 169966, 70576, 127112, 193202, 25530,
    95961, 34536, 91767, 149974, 142137, 251778, 17180, 91638, 168811, 168431, 746, 198268,
    164606, 26087, 39045, 141988, 145680, 82032, 71351, 247127, 158765, 211462, 21193, 186314,
    251312, 154897, 199763, 255627, 141181, 105795]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [167116, 22285, 23971, 225229, 126799, 44492, 25020, 169966, 68817, 70576, 76857, 27939, 193202,
    22610, 7045, 24036, 95961, 22843, 34540, 162316, 187873, 127112, 120759, 50882, 18074, 746,
    60142, 149974, 43965, 115498, 141988, 242809, 145680, 170616, 247127, 155746, 211462, 21193,
    204665, 250100, 166203, 188500, 199763, 64878, 39736]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 67952, 23971, 118211, 28371, 22285, 16859, 23966, 69, 39801, 97476, 25161, 225229, 135854,
    91488, 44301, 6885, 163974, 40500, 28439, 70576, 68327, 229, 178302, 29382, 17135, 59398,
    124868, 7045, 22610, 168817, 22821, 34118, 198061, 7298, 168880, 513, 97850, 22655, 261,
    68817, 60053, 23189, 189095, 29420, 34540, 164169, 173949, 108809, 911, 24565, 72967, 120687,
    8211, 50452, 95961, 86224, 118756, 29595, 18498, 19777, 38566, 96045, 31341, 125164, 18390,
    41345, 25718, 60148, 121719, 200883, 51961, 149297, 73746, 217088, 160346, 61708, 242809,
    229034, 54307, 127192, 43441, 45094, 66045, 108589, 66652, 136076, 60142, 174416, 147522,
    60347, 160324, 237589, 1555, 225144, 61503, 146549, 136082, 65119, 129446, 43965, 78936, 9257,
    227424, 73388, 52621, 26618, 114521, 179756, 11841, 47538, 47595, 217106, 105976, 3469, 71615,
    108121, 187873, 122063, 92954, 145723, 115668, 93463, 120878, 51418, 189855, 73064, 1798,
    60776, 162316, 122287, 121335, 92252, 188831, 121360, 142157, 242764, 96297, 221373, 77359,
    35781, 11228, 93241, 92753, 105959, 19335, 11275, 179521, 41286, 200973, 185382, 53875,
    173099, 195057, 53947, 225290, 170616, 82032, 218387, 52349, 34929, 39252, 127001, 39279,
    216851, 194826, 54731, 198986, 74558, 12423, 242013, 260173, 149479, 221561, 157725, 130827,
    150121, 138923, 223848, 251929, 152770, 160778, 106110, 246586, 13623, 30342, 143414, 256856,
    21053, 110957, 217872, 166080, 230035, 216151, 135546, 128317, 253775, 155609, 191735, 264040,
    254205, 237186, 203400, 215498, 49659, 97351, 16045, 83849, 166710, 124333, 147401, 244835,
    84097]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [31756, 77903, 48, 77914, 22434, 19575, 25182, 126799, 76857, 34015, 44492, 167159, 78000, 7105,
    60430, 59226, 107663, 140296, 9109, 86528, 65160, 86467, 87665, 22863, 180205, 167745, 188292,
    129837, 1944, 2955, 164691, 214389, 145546, 30044, 47447, 73630, 119748, 11286, 92437, 115577,
    147413, 136129, 35092, 148008, 130243, 102662, 198416, 236344, 140118, 241126, 148951, 197733,
    245592, 196759]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [167727, 77903, 6807, 59114, 70294, 59201, 24001, 76857, 65811, 127112, 169966, 7711, 107663,
    70567, 70929, 31925, 6926, 34015, 50860, 145461, 9109, 47447, 98350, 146649, 18027, 164187,
    68087, 87665, 167745, 188292, 183200, 25506, 8205, 60430, 2947, 45521, 9832, 54383, 102445,
    119748, 20193, 185548, 243878, 186137, 158793, 116816, 43842, 243103, 241126]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [31756, 25020, 167116, 62, 76857, 19575, 126799, 25182, 169966, 77914, 127112, 59226, 167159,
    95980, 78000, 60305, 17689, 141860, 78549, 17091, 7105, 1156, 91732, 167745, 188292, 60430,
    196920, 141988, 65160, 87665, 22863, 187686, 2148, 2947, 214389, 45521, 129968, 107820, 72551,
    54069, 26976, 130243, 102662, 211358, 253430, 211462, 14210, 105349, 196755]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [31756, 167727, 50290, 126895, 77914, 65811, 59226, 169966, 7711, 127112, 107663, 167854, 17303,
    180205, 91732, 17689, 126799, 193205, 1260, 140296, 167745, 19199, 34015, 68087, 183200,
    25506, 198268, 108535, 129837, 214389, 121021, 99454, 45521, 9832, 129968, 47447, 102445,
    20193, 107820, 107343, 40142, 93304, 211358, 131123, 14210, 221826, 243103, 148951]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [31756, 39, 167116, 25020, 62, 22334, 69, 91488, 126799, 101924, 63984, 70576, 188241, 59226,
    77914, 59398, 44301, 127112, 158454, 363, 50378, 163997, 229, 167159, 17180, 44323, 169966,
    68817, 68306, 86141, 173949, 182974, 72741, 7105, 72450, 7717, 170152, 1156, 198061, 33705,
    238660, 868, 96124, 29420, 24171, 22909, 198268, 193202, 60295, 658, 8414, 120687, 25182,
    84405, 63846, 17689, 175824, 31848, 17091, 25530, 200691, 120788, 45094, 168431, 180205,
    187339, 25736, 178385, 18211, 38566, 41120, 86076, 78811, 50882, 174406, 196920, 241189,
    145680, 66261, 65160, 51099, 40453, 18254, 34540, 141753, 60258, 65967, 18074, 34383, 60148,
    174430, 217088, 214389, 182382, 106034, 140446, 188831, 192513, 216073, 53713, 109135, 92776,
    79071, 82005, 141988, 107820, 11351, 61792, 200210, 53115, 54069, 88267, 18835, 203194,
    206010, 45083, 7744, 192262, 18329, 125164, 81450, 22863, 91732, 746, 70878, 51556, 141860,
    72495, 60930, 194066, 172923, 99372, 164460, 78936, 18604, 79966, 134345, 109097, 19928,
    96301, 129968, 26622, 194599, 221373, 3102, 35378, 26195, 32578, 47595, 34863, 66956, 92437,
    53824, 174713, 121977, 114333, 115589, 130318, 54486, 147706, 211230, 155900, 43726, 196983,
    35092, 164839, 190154, 11721, 2635, 102662, 157101, 108268, 160165, 204524, 253451, 158765,
    263018, 211462, 21193, 216452, 37085, 161267, 186314, 220459, 250100, 253232, 171846, 216815,
    188500, 48971, 166254, 49065, 132416, 117333, 144400, 183661, 94792, 123872, 124085, 57558,
    210571, 33175, 199763, 64878, 15704, 154301, 255627, 245501, 49659, 263504, 215706, 31638,
    206804, 249848, 141181, 39736, 149203]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [23966, 118211, 22308, 24010, 97476, 68327, 22655, 34004, 184684, 29382, 39801, 34168, 163974,
    188292, 149974, 142137, 108097, 25161, 22821, 18028, 108809, 118275, 59684, 23189, 66652,
    155681, 118756, 51543, 225144, 201156, 7678, 1360, 91680, 120878, 51418, 91767, 9097, 130259,
    180867, 138347, 9257, 84693, 184761, 167968, 47368, 175600, 19356, 39045, 136129, 47156,
    169534, 54498, 53999, 218645, 11980, 71341, 251778, 71351, 251676]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [23966, 28371, 118211, 141088, 97476, 107139, 68327, 39801, 29382, 184684, 163974, 19575, 7473,
    34263, 66652, 25161, 78549, 22821, 34118, 60305, 188292, 118756, 96445, 201156, 145723, 96045,
    59684, 1360, 23189, 59535, 51418, 73746, 159010, 225144, 9257, 109058, 61517, 84693, 167970,
    175614, 64482, 47538, 41469, 19356, 217106, 53999, 218645, 29880, 72551, 187873, 251676,
    166080, 83664, 244835]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [24010, 97476, 22308, 65816, 30915, 127123, 34004, 212791, 96208, 7473, 29382, 78727, 40542,
    261, 108809, 108097, 218645, 18028, 118275, 188655, 68003, 7327, 188292, 216267, 51543,
    180867, 138093, 96445, 17715, 91638, 125070, 91680, 66652, 155681, 101635, 125284, 179716,
    106630, 184761, 125661, 167968, 47368, 175600, 19356, 29843, 39045, 41503, 26225, 32619,
    152158, 107327, 61777, 231785, 82434, 11980, 194778, 72551, 125844, 251778, 42855, 196213,
    251676, 98874, 229675, 235376, 57101, 15298, 263701, 254087, 70224, 226198]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [28371, 22285, 24010, 163974, 107663, 127123, 212791, 39801, 418, 43430, 96208, 7473, 7327,
    34263, 28032, 108809, 7711, 216267, 64106, 17248, 22821, 34118, 155681, 192239, 118756, 96445,
    64482, 26698, 82434, 22655, 40542, 17715, 118275, 7678, 59535, 159010, 19095, 53496, 180867,
    112878, 138093, 9257, 184761, 184798, 47368, 175600, 69312, 20163, 26225, 195567, 61777,
    11980, 202386, 36873, 5488, 238624, 251676, 263701, 129188, 239088, 15778, 21828, 174960,
    226198]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [31756, 28371, 167116, 118211, 97476, 25020, 50290, 91488, 22285, 135854, 141088, 163974,
    101924, 77914, 107139, 39801, 418, 59226, 70576, 126799, 163997, 127112, 107663, 169966,
    34263, 59535, 7711, 29420, 25182, 68817, 658, 22655, 38526, 40542, 60169, 108809, 38566,
    17715, 96045, 7105, 25530, 95961, 65944, 120687, 50452, 868, 33679, 40465, 18498, 25361, 7473,
    180205, 17689, 24171, 198268, 9257, 61517, 65160, 50882, 187339, 118756, 156440, 174430, 7927,
    208777, 159010, 61050, 11056, 11351, 34118, 78803, 59684, 189855, 141860, 65119, 78936,
    121360, 201164, 53768, 145680, 194114, 229034, 187873, 221390, 206010, 127192, 26976, 192262,
    1336, 125164, 214389, 99372, 34992, 96445, 84563, 129968, 26618, 138440, 221373, 11228, 11890,
    185382, 102874, 141988, 217116, 43969, 195567, 169904, 35092, 3528, 82473, 31061, 182468,
    24764, 203740, 65286, 151264, 91313, 148008, 62065, 39252, 29760, 211358, 106110, 143278,
    139095, 103796, 197045, 155746, 263018, 200392, 211504, 43061, 37085, 56520, 249573, 229648,
    250096, 161518, 246731, 14950, 15252, 123890, 124085, 263701, 43895, 210569, 191735, 64878,
    189463, 140057, 215498, 105349, 187623, 218181, 21828, 31638, 178155, 21934, 203077, 244835,
    247321, 210717]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39, 23966, 62, 225229, 69, 229, 68327, 50378, 6885, 44301, 22610, 25161, 68306, 198061, 78000,
    63984, 17135, 168817, 29382, 167159, 173949, 7327, 200673, 175824, 60148, 7045, 59398, 17091,
    95980, 65967, 162316, 61503, 84693, 1156, 60053, 23189, 66652, 51418, 746, 225144, 136082,
    45521, 134345, 142157, 78073, 194599, 53713, 92753, 79071, 107820, 242809, 54069, 145723,
    102662, 157101, 159946, 104528, 94792, 221937, 161776, 49659, 57940]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [70280, 67952, 39, 23966, 225229, 23971, 65811, 25161, 44301, 78000, 68327, 229, 198061, 17303,
    22610, 168817, 69, 29382, 212789, 45611, 45295, 124868, 17135, 23189, 129837, 162316, 99454,
    227424, 145723, 65001, 31341, 91732, 60148, 73064, 45521, 142157, 173099, 107820, 54307,
    13623, 197119, 110957, 49659, 147401, 84097]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [70280, 23966, 50325, 62, 6824, 69, 50378, 68306, 68434, 127133, 198061, 78000, 212791, 22334,
    22610, 45611, 41120, 65967, 7327, 175824, 22909, 17180, 63846, 17091, 200691, 1156, 203141,
    200673, 175817, 60148, 134124, 188831, 43430, 45083, 120788, 65331, 746, 216267, 25736,
    155681, 147522, 40550, 18604, 23381, 134345, 26071, 194599, 31312, 26698, 20163, 107820,
    61777, 53115, 168377, 36873, 199763, 15704, 255627, 15778, 161776, 49659, 149102, 39736]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [70280, 67952, 65811, 6824, 23971, 225229, 50378, 17303, 198061, 168880, 45611, 29382, 68087,
    45295, 124868, 65001, 22610, 31341, 175824, 52151, 34015, 43430, 212789, 68812, 23189, 65331,
    7327, 22909, 162316, 99454, 107820, 127338, 50555, 60295, 746, 216267, 201283, 134124, 40550,
    60401, 129837, 23381, 26071, 19285, 119225, 194599, 3098, 20163, 185339, 61777, 2479, 41513,
    109162, 213604, 168377, 197119, 83968]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [67952, 22285, 39793, 23971, 118211, 97476, 59114, 179078, 64949, 44144, 6885, 44175, 95809,
    22798, 65811, 76865, 44211, 127112, 7045, 63970, 70576, 29382, 124868, 261, 67974, 168880,
    25182, 225229, 167188, 17303, 6938, 38531, 178302, 34015, 40984, 38547, 167146, 22726, 76902,
    169966, 107663, 68817, 50476, 50452, 23189, 40324, 68087, 1260, 18390, 7405, 25216, 17083,
    30937, 137708, 72772, 34302, 22632, 101964, 59545, 22923, 86060, 157036, 239197, 127402,
    18027, 996, 50882, 78894, 183216, 34118, 18409, 167854, 100380, 69009, 7450, 85673, 38901,
    41345, 66045, 34502, 151007, 128784, 203967, 211170, 60740, 17689, 44689, 114913, 198278,
    108809, 1336, 120717, 178351, 8159, 113026, 8412, 174416, 78638, 45174, 80754, 154616, 29595,
    50860, 1382, 189789, 25506, 69187, 1030, 33679, 134070, 208777, 97530, 129883, 97987, 2215,
    71408, 18498, 34713, 129856, 127806, 204003, 142104, 112878, 136082, 174652, 107744, 180952,
    160346, 19199, 206501, 169484, 42635, 99454, 227424, 45521, 1798, 119999, 1529, 134646, 1540,
    73746, 18997, 203858, 195205, 8806, 141905, 216055, 213216, 113323, 175587, 65119, 102292,
    121360, 52526, 46708, 240297, 183567, 40068, 125661, 51606, 140466, 112492, 84937, 134557,
    147753, 215860, 179521, 47595, 98362, 10281, 109451, 121593, 149265, 176776, 91428, 227407,
    189907, 121820, 179975, 151599, 61400, 213090, 9832, 119225, 80937, 81207, 47377, 137622,
    138440, 92647, 3098, 159594, 35781, 35466, 178370, 11228, 19335, 41286, 31729, 109370, 195542,
    52885, 130323, 195583, 187398, 102574, 60597, 210812, 260800, 52371, 91313, 32719, 129805,
    2689, 60776, 65206, 129630, 81198, 9368, 61614, 192407, 96297, 170500, 221363, 74227, 26153,
    159816, 109249, 32281, 11056, 117851, 134561, 47521, 92751, 141344, 47559, 102445, 98350,
    200973, 30098, 96796, 109391, 175316, 74309, 217116, 42725, 68883, 169904, 19413, 43839,
    125746, 122075, 31057, 164890, 195074, 151262, 9582, 241528, 3571, 11728, 122211, 38878,
    62065, 10788, 26976, 32767, 42199, 192472, 231296, 73400, 66826, 46763, 84715, 73553, 101206,
    46984, 20193, 42482, 136940, 158940, 87948, 99633, 10336, 87953, 93308, 229034, 54129, 82473,
    65264, 42543, 109526, 47250, 216851, 213299, 243654, 234881, 115887, 243287, 213338, 229841,
    246390, 217522, 190394, 54731, 198986, 243224, 85189, 152230, 74558, 103289, 12423, 236616,
    62284, 248155, 263935, 35932, 251874, 199030, 220381, 244527, 238913, 214491, 200276, 109818,
    188047, 229247, 130613, 39341, 147041, 193834, 160531, 171055, 145819, 235753, 142947, 160135,
    248777, 250508, 241552, 91166, 141462, 13159, 237242, 202252, 148339, 85329, 116450, 152855,
    261297, 185961, 27314, 140692, 237133, 13801, 201182, 188971, 241581, 145921, 213619, 75099,
    110515, 228914, 213656, 182605, 190951, 116666, 131319, 203575, 242720, 222933, 5242, 21012,
    93732, 179596, 244953, 195997, 99826, 160932, 75219, 263235, 251036, 236074, 229991, 62650,
    169746, 37182, 251545, 56520, 244354, 244683, 212597, 226711, 238638, 233551, 5607, 69969,
    249584, 153428, 14601, 245377, 177710, 117091, 132024, 247996, 113288, 236114, 202597, 14981,
    98496, 70020, 6076, 245144, 112749, 15047, 173390, 229358, 144356, 111500, 219895, 223224,
    238445, 168790, 75796, 146140, 37546, 63146, 221826, 104829, 6414, 106269, 128384, 37720,
    223275, 212054, 107911, 231573, 238012, 210571, 212106, 186773, 97268, 29331, 243103, 135610,
    76089, 206961, 83638, 166544, 49602, 196532]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [186856, 140961, 263605, 83788, 155069, 105369, 97351, 261041, 241005, 124333, 16230, 16261,
    124391, 146279, 38016, 261098, 97800, 146322, 83960, 39654, 245849, 254147, 251716, 237055,
    222326, 147401, 226285, 95788]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [167727, 24996, 22219, 39787, 16859, 27929, 28371, 70294, 24001, 50285, 30848, 44301, 158473,
    163974, 101924, 25161, 39825, 135854, 22655, 31200, 78308, 17135, 59201, 7014, 68327, 76894,
    167822, 28449, 146624, 31914, 60053, 43441, 18190, 141689, 127386, 188724, 137717, 77922,
    28439, 221313, 127413, 72913, 168817, 158904, 7711, 125164, 51245, 146649, 60205, 115175,
    29639, 184667, 65025, 194719, 40864, 96045, 86224, 193043, 118756, 9109, 127482, 118297,
    95961, 40542, 34540, 120878, 45269, 127166, 183200, 168018, 61503, 146549, 43965, 45931,
    150036, 218378, 142157, 175138, 53704, 203740, 137947, 22821, 7214, 207078, 51418, 117572,
    188745, 73064, 90728, 69129, 121719, 1820, 52430, 51961, 151975, 150026, 149297, 129837,
    77204, 162316, 99427, 228176, 138545, 146699, 9849, 73388, 98298, 138149, 52621, 192567,
    164754, 46183, 150058, 130037, 53768, 66477, 117875, 105976, 194114, 108121, 165059, 129728,
    82543, 25718, 136076, 7927, 147522, 112468, 108535, 1944, 113375, 1692, 18558, 78936, 246327,
    219202, 82164, 29836, 82265, 134539, 68641, 10127, 152061, 183013, 115720, 164798, 47033,
    101230, 92403, 43669, 92431, 53875, 159621, 173099, 93283, 242809, 39113, 61917, 3528, 87975,
    106453, 61223, 164653, 151264, 88235, 241551, 255449, 183826, 246407, 251917, 238540, 108323,
    159266, 27374, 21053, 110703, 186137, 5353, 158793, 104012, 153199, 175194, 169989, 199403,
    204701, 257181, 230707, 211705, 144269, 197951, 132191, 156505, 80553, 218450, 94771, 43842,
    249766, 233676, 250851, 202658, 182810, 70125, 155097, 148892, 89086, 83849, 16335, 31638,
    38034, 258062, 220196, 231675, 89396]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [39, 6807, 77903, 16866, 23966, 229, 69, 6989, 167131, 59436, 17238, 189095, 63815, 126895,
    70929, 31925, 31302, 64055, 91852, 167745, 19777, 54383, 20182, 173949, 78751, 38707, 18211,
    118421, 206409, 164234, 60148, 44752, 145461, 121221, 46006, 152011, 47447, 71273, 53781,
    53824, 98220, 194826, 36878, 227767, 132126, 75592, 254205, 177972, 16045]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [70280, 6807, 22372, 50290, 98122, 65951, 44278, 135863, 6989, 64055, 7384, 29375, 7332, 17189,
    46006, 418, 63815, 154588, 43652, 19777, 68812, 118421, 44923, 120823, 44752, 145461, 60173,
    19602, 187905, 92252, 9257, 19275, 152011, 52624, 54383, 141334, 106417, 20254, 53824, 11333,
    42689, 74029, 175896, 77420, 93038, 82075, 27020, 12532, 198398, 36878, 197119, 161004,
    244625, 176031]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [70280, 39, 77914, 70567, 50290, 167131, 418, 17238, 189095, 59436, 63815, 198726, 120543,
    97517, 146784, 60169, 135863, 135889, 65848, 154588, 145461, 213207, 64055, 78751, 73016,
    164234, 60148, 187905, 9657, 118710, 121221, 9257, 188831, 101655, 115512, 198892, 192582,
    54383, 71273, 53781, 98220, 54004, 257482, 197119, 227767, 258506, 260998, 231659]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [70280, 6824, 33528, 22374, 6989, 65951, 135863, 44278, 17238, 50290, 59436, 418, 29375, 18200,
    7332, 66133, 97517, 155792, 7089, 17189, 24107, 101968, 44752, 145461, 146784, 89804, 46006,
    25680, 68812, 118421, 120823, 134174, 187905, 121221, 151984, 152011, 115512, 134385, 129951,
    54004, 152084, 93038, 82075, 184513, 176027, 76078, 258506, 83774, 260998]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [70280, 167727, 16859, 70294, 39787, 30848, 22374, 24001, 31188, 38490, 101924, 39825, 44301,
    72629, 50290, 135854, 418, 17135, 25161, 50285, 31243, 150462, 68323, 76894, 59201, 29375,
    167822, 44278, 7121, 173948, 24107, 126801, 127386, 158904, 7089, 141689, 98122, 124847,
    17189, 18200, 140270, 163930, 28439, 118297, 60053, 72913, 193047, 128773, 146649, 65951,
    1215, 17808, 210072, 24251, 84436, 33662, 17342, 101968, 43441, 66133, 45256, 65040, 134097,
    17902, 44752, 30953, 127476, 155792, 28068, 7214, 86224, 183200, 90728, 77204, 7745, 40542,
    68812, 68424, 31494, 29639, 117574, 136076, 231859, 146784, 69129, 121719, 1820, 89804,
    170419, 29157, 108535, 129837, 77085, 150036, 46006, 98298, 46183, 150058, 117875, 73929,
    168060, 99608, 74029, 222682, 165059, 50875, 34560, 41238, 19588, 115175, 44923, 120823,
    120878, 7927, 147522, 187905, 40010, 229705, 197765, 73302, 112468, 113375, 162316, 19025,
    112390, 24605, 146699, 169502, 246327, 152011, 73388, 219202, 115512, 134385, 129951, 52623,
    54348, 52624, 77270, 46154, 77303, 82265, 164754, 30058, 89980, 141334, 10138, 201751, 216905,
    43669, 34862, 120093, 159621, 23505, 234656, 11333, 42689, 10249, 93283, 109148, 42704, 39115,
    54004, 194118, 61917, 185190, 216314, 254779, 151264, 93038, 205579, 27020, 209619, 198946,
    255449, 108323, 27374, 36878, 110703, 242349, 5353, 197119, 244625, 202451, 199403, 70523,
    148799, 258506, 83774, 239812, 161858, 58071, 214139, 202834, 58145, 16335, 224265, 261432,
    89396]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [6807, 22219, 27929, 163974, 25104, 158473, 135863, 7384, 41995, 6989, 102075, 31914, 127413,
    86035, 19777, 6926, 28449, 96045, 142157, 118267, 98163, 60015, 125164, 207078, 145461, 1944,
    43652, 218378, 25680, 29836, 134539, 54383, 47033, 20254, 74277, 82543, 161004, 156666,
    220196]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [6807, 22219, 25104, 136245, 135898, 81343, 7384, 31914, 175871, 28449, 41995, 6989, 102075,
    86035, 22532, 22820, 50542, 31781, 207078, 145461, 101077, 119066, 59436, 327, 118267, 98163,
    7229, 60015, 231726, 233213, 98754, 41386, 1944, 185286, 43652, 218378, 51889, 82164, 29836,
    130037, 101238, 54069, 121647, 155925, 257963, 213917, 105181, 156666, 214175, 33443, 87572]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [33528, 27929, 22219, 158473, 135863, 7384, 6824, 17238, 127413, 78308, 41995, 6989, 135898,
    31914, 28449, 180704, 96045, 86035, 125164, 78936, 138149, 59436, 141818, 60015, 91666,
    207078, 231726, 98754, 51961, 138132, 142157, 25680, 29836, 101234, 157600, 262003, 261440,
    43014, 257963, 184044, 213917, 76078, 105181, 156666, 249391]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [33528, 6807, 25104, 38498, 64048, 7384, 64009, 127413, 17238, 59436, 78308, 135898, 96045,
    8434, 125164, 231726, 233215, 108877, 119066, 68792, 50542, 98163, 73016, 98754, 187767,
    185286, 138132, 25680, 82164, 216289, 42287, 121647, 155925, 257963, 143875, 227065, 252091,
    213917, 76078, 224249, 249391, 128530, 87572]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [70280, 16859, 33528, 39787, 30848, 6824, 77914, 101924, 27929, 163974, 31188, 135854, 91488,
    50290, 72635, 50285, 59226, 418, 135863, 78308, 59436, 65001, 63815, 17238, 17511, 90879,
    189095, 158904, 44278, 127413, 164042, 28439, 44422, 38566, 180205, 45611, 95961, 40542,
    60205, 17189, 19580, 96045, 8434, 29639, 40864, 17808, 60087, 7877, 127482, 212789, 164133,
    73016, 73091, 97517, 60169, 134457, 129837, 68812, 141818, 86224, 29692, 117574, 189855,
    18141, 231859, 190034, 173754, 187439, 98788, 18190, 50875, 34560, 7927, 151975, 112468,
    162316, 155792, 138132, 175138, 138149, 26618, 179756, 40120, 203740, 152084, 54178, 71334,
    44830, 34540, 96412, 187905, 129496, 84548, 2857, 73515, 9861, 25680, 98296, 80919, 217426,
    242764, 52624, 206868, 115720, 164798, 81930, 39113, 130236, 54004, 194114, 114229, 151264,
    77420, 86020, 138257, 38861, 2568, 41584, 39252, 185086, 127192, 69253, 259344, 233002,
    157604, 150084, 247763, 138742, 109758, 251745, 243889, 62445, 204319, 106110, 113520, 131105,
    233363, 193510, 159266, 231469, 231807, 184513, 153199, 43014, 21279, 199403, 227165, 107465,
    37297, 146737, 242116, 149721, 238561, 221088, 156666, 202834, 87228, 31638, 260998, 182111,
    95558, 252321, 89596]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [31756, 24996, 167727, 70294, 158473, 22219, 167131, 44301, 25161, 7332, 17135, 59201, 141689,
    120543, 31914, 60053, 24001, 76894, 25361, 17715, 73239, 68327, 146624, 72913, 77204, 118710,
    78936, 9257, 165059, 163997, 118297, 136076, 183200, 146784, 121221, 115512, 53875, 242809,
    137947, 108323, 169989, 204701, 155097, 148951, 16335]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [167727, 70294, 22374, 158473, 24001, 59201, 17135, 38498, 39825, 25161, 31914, 44301, 159754,
    7332, 141689, 63876, 68327, 60053, 76894, 29375, 146649, 150983, 183200, 84436, 17701, 28449,
    167822, 24107, 18200, 22759, 121719, 19025, 78936, 101968, 72913, 168817, 147522, 98754,
    90728, 1820, 150026, 121221, 24605, 142157, 115512, 134385, 115397, 183013, 47111, 242809,
    3967, 159101, 165059, 93038, 115964, 119428, 108323, 212756, 193168, 244325, 95170, 224265]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [31756, 24996, 167131, 25020, 22219, 158473, 38498, 120543, 141689, 188724, 17715, 76894, 78751,
    73239, 163997, 146624, 31914, 118297, 84436, 10879, 72414, 64055, 25361, 65160, 50555, 72913,
    150983, 8345, 118710, 78936, 115512, 29202, 1215, 65331, 216267, 102206, 51400, 201283, 98754,
    60401, 9257, 23381, 26071, 19285, 114413, 87826, 20163, 185339, 61777, 53021, 2479, 3967,
    127986, 213604, 105389, 148951, 83968]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [31756, 70294, 22561, 22374, 25020, 24001, 38498, 159754, 7274, 173673, 7332, 141689, 25375,
    22342, 31914, 17715, 28068, 22759, 150983, 84436, 8345, 68792, 24107, 17342, 101968, 100171,
    545, 183200, 51400, 17701, 34429, 108535, 72414, 118275, 50555, 65040, 51418, 102206, 201283,
    25628, 98754, 128773, 60401, 91880, 24605, 19285, 115512, 85715, 46196, 213170, 185339, 2479,
    3967, 108323, 212756, 234508, 257963, 224090, 143875, 184044, 258518, 241133, 105389]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [70280, 167727, 33528, 6824, 22374, 22342, 24001, 101924, 135863, 91488, 63876, 78308, 80677,
    418, 50298, 167822, 25161, 59436, 150462, 67987, 38498, 65001, 59201, 29375, 68792, 31243,
    17238, 127413, 159754, 64009, 146649, 137670, 189745, 17189, 126801, 44618, 51084, 101968,
    637, 17424, 141689, 17808, 45256, 158904, 73016, 73091, 8345, 135898, 1215, 164042, 126822,
    29639, 44278, 7121, 17342, 8172, 84436, 97517, 24107, 100171, 8434, 7214, 65040, 170101,
    25628, 231859, 60169, 187767, 28068, 164187, 40542, 68424, 141818, 50875, 17902, 89804,
    200705, 138132, 7745, 96195, 68812, 18897, 17974, 7229, 125160, 1146, 91666, 22759, 117574,
    183200, 102151, 187905, 41094, 218602, 119542, 108535, 150036, 66404, 187439, 25680, 9873,
    115512, 134385, 85715, 46154, 61661, 115397, 74268, 96343, 47111, 30133, 224403, 73634,
    254779, 54178, 40452, 118275, 44830, 34536, 7997, 120823, 89682, 98754, 146784, 38922, 180775,
    40010, 129496, 170419, 198552, 91880, 162316, 64221, 112390, 24605, 155792, 208784, 87766,
    176838, 19304, 69295, 73599, 52624, 87830, 30058, 214827, 10138, 226632, 119748, 106417,
    117875, 201751, 120093, 41309, 23505, 130302, 168070, 10249, 147958, 101826, 109148, 39113,
    54004, 194118, 3967, 61913, 155869, 140514, 10579, 93038, 115964, 157556, 78233, 157600,
    136675, 116052, 193127, 256382, 261440, 154822, 177075, 259773, 264724, 252417, 194852,
    243889, 110222, 62435, 122671, 106110, 255010, 174736, 47852, 108323, 222884, 234508, 43014,
    257963, 206105, 245945, 143875, 227065, 184044, 139371, 213917, 76078, 149721, 148816, 240936,
    144945, 202834, 224249, 83859, 224265, 16456, 128530, 231755]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [70294, 16859, 39787, 31188, 30848, 72635, 17135, 50285, 76894, 210072, 135854, 65951, 164133,
    90879, 90728, 44301, 7089, 18190, 43441, 66133, 86224, 44752, 2857, 40112, 165059, 95961,
    72913, 34560, 19588, 17511, 147522, 1820, 134457, 25994, 129837, 19025, 218378, 173754, 98298,
    60551, 207105, 178444, 138149, 129951, 84730, 150058, 73929, 99608, 185190, 216314, 43140,
    199403, 261432, 89396]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [70294, 39787, 59184, 30848, 66, 28439, 17135, 64048, 210072, 76894, 50285, 156364, 135854,
    231726, 44752, 108877, 29157, 44301, 45083, 38712, 43441, 60205, 72913, 34560, 86224, 90728,
    128773, 1820, 223599, 40112, 41238, 19588, 25718, 60068, 233215, 147522, 118459, 145619,
    129837, 19025, 2141, 77085, 179515, 92378, 60551, 207105, 84888, 99608, 234656, 11333, 216289,
    159030, 218412, 185188, 216308, 221385, 119066, 121647, 261432]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [16859, 27929, 66, 135854, 63815, 173675, 25375, 50285, 59226, 72414, 81460, 164133, 90879,
    150983, 468, 60205, 189095, 51346, 201283, 27956, 18190, 43441, 86224, 8135, 128773, 2857,
    82202, 213170, 84730, 28439, 45083, 45611, 38566, 41238, 17511, 168966, 118459, 25964, 115353,
    129837, 2141, 106646, 173754, 8959, 19285, 80919, 84888, 138500, 185339, 10229, 218412,
    185188, 251745, 152608, 152692, 140644, 113520, 110382, 224090, 176100, 241133, 261898,
    149060, 261432]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [66, 30848, 59184, 167132, 299, 173675, 64048, 25375, 81460, 164133, 76894, 124847, 38566,
    221313, 60205, 29157, 207105, 45083, 38712, 41003, 18055, 150983, 201283, 44752, 118459,
    115353, 2857, 223599, 45611, 50542, 164198, 60068, 90728, 128773, 117675, 157232, 223824,
    164366, 134233, 2141, 19285, 200935, 150358, 232898, 129951, 84888, 82202, 174541, 81947,
    99608, 35507, 10229, 120103, 216289, 218412, 185188, 216308, 137920, 119066, 255945, 242826,
    261650, 82947, 236516, 251745, 254799, 99780, 110382, 172399, 228785, 261432]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [70280, 22285, 25020, 6824, 59114, 179078, 39787, 30850, 50325, 167131, 163974, 146624, 124868,
    163997, 67974, 158465, 17248, 146648, 7130, 28032, 168881, 170027, 167150, 40984, 127338,
    59241, 17180, 25361, 212791, 68817, 50466, 40864, 363, 43430, 81378, 134144, 164042, 179138,
    141807, 158906, 126803, 72813, 84368, 200639, 189753, 7327, 50920, 124972, 86349, 65967,
    108809, 17715, 18329, 164133, 96208, 233157, 25298, 34502, 43940, 17947, 96107, 151808, 72913,
    120717, 1146, 51076, 189855, 17689, 201283, 7762, 43482, 51346, 51145, 120662, 31946, 60225,
    117572, 24171, 216267, 134124, 25530, 184692, 68839, 50555, 175824, 155681, 40550, 95961,
    78894, 17934, 7744, 41120, 71054, 18239, 60295, 22863, 65160, 192262, 1173, 45075, 24288,
    167938, 170475, 220547, 43617, 187817, 35249, 115200, 120411, 121267, 99454, 18604, 23381,
    203988, 155796, 68495, 8959, 19264, 87730, 115295, 150026, 71408, 168451, 2033, 73181, 162945,
    174659, 176666, 215957, 172835, 79626, 197553, 51916, 40628, 41092, 51960, 149991, 1516,
    114455, 77085, 184750, 26071, 19285, 212327, 185019, 233935, 60551, 19952, 167998, 20018,
    113226, 175129, 81846, 216073, 46891, 3161, 52709, 117873, 40090, 92780, 92461, 81945, 3791,
    26210, 3383, 176887, 207429, 244600, 213188, 19456, 243721, 157388, 93362, 99519, 9042, 42195,
    229698, 51951, 86290, 134644, 73389, 119225, 98296, 151163, 220618, 96485, 9390, 192513,
    77968, 33776, 194599, 87826, 61661, 11094, 136887, 35781, 77384, 74246, 119561, 147787, 69312,
    32578, 74264, 242796, 20192, 185339, 66948, 233242, 54486, 32619, 74308, 154779, 87931,
    125721, 99633, 61777, 168729, 84743, 11389, 142186, 130236, 209876, 88179, 221390, 190276,
    234102, 112428, 65286, 107383, 88003, 169101, 251778, 176917, 77993, 9602, 32392, 120895,
    18973, 117835, 149394, 115382, 46196, 106712, 64482, 82358, 174713, 29843, 162363, 52899,
    10281, 68893, 26280, 145518, 194114, 173166, 88139, 53115, 41513, 96910, 164852, 121611,
    121101, 93015, 11653, 113056, 88267, 11728, 147988, 3639, 157401, 2661, 77473, 92559, 31593,
    20508, 30263, 12169, 115862, 119235, 258092, 181037, 229840, 78439, 205819, 218715, 260880,
    176968, 54739, 241988, 217540, 195675, 220366, 264743, 264755, 145759, 198124, 74640, 260474,
    199016, 242671, 242405, 142545, 148070, 256382, 106848, 109783, 155963, 203228, 4419, 160513,
    213482, 4489, 4514, 55172, 231199, 165311, 264415, 242056, 215121, 138871, 128126, 222516,
    179816, 140684, 260012, 189295, 193510, 245320, 55775, 213604, 137087, 257843, 152956, 75117,
    159266, 197045, 80158, 131363, 216410, 160171, 193863, 204524, 213695, 72001, 253865, 13895,
    108627, 239364, 168377, 36873, 212549, 93776, 156855, 160932, 56110, 153125, 240560, 197119,
    156911, 264783, 158775, 232492, 23707, 43110, 261518, 37043, 122962, 30384, 143893, 135375,
    131553, 37085, 209968, 241917, 203108, 143995, 163632, 123136, 191148, 232215, 186301, 250607,
    123219, 139429, 198684, 230036, 224836, 211666, 202512, 76078, 15679, 261563, 76089, 64878,
    15704, 85396, 111770, 199796, 15778, 180460, 258506, 214037, 140057, 78492, 230244, 199846,
    148877, 218152, 240936, 144947, 263638, 159702, 101553, 41828, 214139, 174928, 235783, 224249,
    252228, 58116, 87228, 97378, 128497, 238189, 145070, 163910, 105505, 112005, 16282, 58274,
    199961, 174960, 182111, 258753, 208586, 235809, 208635, 263148, 16499, 182169, 38204, 149060,
    38236, 128556, 244115, 187131, 231664, 140165, 22022, 233908]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [264785, 222061, 101603, 141181, 90595, 76755, 84200, 50181, 162200, 39767, 124740, 84305,
    87363, 59057]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [31756, 167116, 24996, 22219, 24010, 50285, 101924, 22334, 22308, 91488, 50304, 69, 77914,
    127123, 50378, 70576, 6932, 86141, 158454, 22496, 44278, 198726, 168942, 44434, 76904, 59226,
    22776, 64055, 187732, 63846, 38566, 640, 107663, 17036, 17083, 7473, 147522, 38707, 50537,
    141753, 118699, 174430, 69211, 169966, 200691, 234474, 168431, 184563, 17238, 398, 59278,
    78751, 183216, 60258, 34248, 33662, 7833, 170190, 225634, 120788, 157036, 193047, 91767,
    198072, 115193, 45335, 70878, 241189, 34784, 134345, 40324, 68409, 28616, 31987, 64274,
    127166, 91732, 69084, 746, 77204, 118710, 51543, 158986, 137487, 184798, 134361, 47340,
    174698, 134557, 107820, 53180, 128858, 40453, 31495, 27974, 174406, 134303, 221347, 51556,
    184761, 46723, 9348, 26117, 46772, 182309, 32260, 68391, 78956, 175600, 98316, 98790, 189243,
    25868, 82325, 142384, 211294, 212527, 47033, 53781, 41503, 26225, 82005, 3904, 35565, 82434,
    11980, 197599, 229116, 121563, 23538, 210812, 19478, 93430, 148008, 127516, 62107, 82618,
    71995, 47884, 5120, 237754, 103866, 42855, 233511, 99968, 196213, 166036, 199763, 160180,
    255627, 245491, 33344, 231270, 187623, 215706, 70224, 95519, 98897, 208592, 226198, 259901,
    249850, 95626, 168337, 214230, 209124, 22072, 235266, 84097, 167666, 133921, 38415]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [39, 62, 65816, 149839, 29133, 78308, 198061, 188241, 405, 22486, 30915, 78727, 28056, 64987,
    7105, 23165, 96124, 60087, 25736, 31848, 60500, 213148, 63815, 40542, 22909, 101623, 200171,
    81536, 155147, 96445, 81903, 39045, 73998, 3980, 10392, 122042, 258347, 49659]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [27929, 62, 28899, 203141, 78308, 405, 28056, 22486, 22405, 188724, 78287, 66261, 40542, 182974,
    198331, 64987, 86151, 127413, 7105, 18190, 237570, 25736, 31848, 63815, 59398, 105811, 34118,
    60205, 70736, 17990, 60087, 22909, 247731, 188831, 213148, 96445, 31312, 52782, 20163, 73998,
    87948, 3980, 10392, 122042, 24772, 207838, 48286, 238624, 49659, 203077]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [48, 65816, 63731, 29133, 28899, 65787, 22405, 29136, 64987, 78727, 28056, 86151, 66261, 33574,
    45611, 101968, 25736, 60500, 33596, 105811, 17990, 25235, 200171, 81536, 18620, 172944, 52782,
    81903, 3980, 102574, 11688, 12078, 258347, 27321, 48286, 13994, 264815, 203077, 63664]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [27929, 63731, 173673, 28899, 203141, 28056, 22405, 78287, 87396, 101968, 8240, 164509, 64987,
    105811, 18190, 40542, 51443, 175871, 247731, 63815, 45611, 34118, 136730, 17990, 81536, 31312,
    52782, 73998, 3980, 96880, 102574, 11688, 12078, 174721, 207838, 263304, 238624, 264815,
    173488, 181973, 218214]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [31756, 167116, 23971, 22219, 27929, 50285, 101924, 50290, 22561, 135854, 91488, 22334, 77914,
    50378, 225221, 97482, 78287, 127133, 28899, 78308, 44278, 418, 68306, 59226, 203141, 70576,
    22776, 17036, 38566, 64055, 107663, 63815, 17083, 78751, 40542, 190038, 28056, 96045, 59278,
    65944, 136730, 65331, 174416, 40465, 175871, 169966, 105811, 44830, 45011, 60258, 50882,
    69084, 193047, 113588, 18141, 51443, 7927, 60169, 208777, 157414, 213207, 17238, 45611, 77204,
    118710, 99396, 121360, 38687, 151984, 137487, 71334, 60205, 17990, 120775, 180205, 127482,
    51838, 9348, 201164, 198888, 221373, 96547, 3098, 31312, 142384, 212527, 20163, 195567, 53021,
    53033, 68671, 39113, 3980, 82473, 113244, 107104, 19478, 151264, 38861, 211325, 127516, 39252,
    208833, 206010, 207817, 190942, 103796, 158710, 261597, 233424, 255734, 93895, 264822, 126235,
    64802, 194637, 98702, 241741, 140922, 173488, 166617, 105349, 187623, 218214, 95519, 226196,
    259608, 179022, 124576, 210717]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [24996, 24010, 50304, 62, 69, 6938, 158454, 198726, 86141, 76904, 168942, 188724, 31997, 198331,
    7105, 200691, 28616, 70736, 147522, 158986, 61517, 107820, 63846, 64274, 127166, 34248, 60087,
    746, 25736, 22909, 141860, 184761, 184798, 32260, 129968, 11056, 134557, 98788, 92753, 53781,
    35521, 35565, 24772, 128850, 12078, 148008, 160814, 259030, 199763, 98897, 168337, 203077,
    214230, 209124, 22072]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [24996, 39801, 67952, 65811, 173673, 6938, 84402, 68087, 63970, 29382, 198726, 188725, 68812,
    147546, 45295, 173948, 34015, 31467, 40324, 40452, 52151, 158986, 98788, 65001, 72414, 29202,
    183216, 60087, 746, 33679, 141860, 102292, 227424, 8915, 136317, 129968, 138440, 11056,
    134557, 53781, 54004, 3528, 47218, 116450, 240269, 21012, 259030, 56016, 110703, 186136,
    261098, 161945]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [63731, 24996, 24010, 173673, 158454, 69, 6932, 44434, 86141, 64987, 198726, 168942, 164509,
    200701, 28616, 127166, 8040, 107820, 184563, 72414, 187732, 87396, 76904, 63846, 101968,
    64274, 34248, 746, 141860, 184761, 184798, 32260, 129968, 138440, 10138, 53781, 39140, 35565,
    23538, 159157, 47218, 12078, 259030, 103866, 248192, 70224, 168337, 214230, 209124, 22072]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [63731, 24996, 24010, 65811, 173673, 17345, 31467, 150983, 84436, 65001, 173948, 78325, 60062,
    188801, 227424, 164509, 72414, 101968, 126843, 140381, 138440, 53780, 157079, 159157, 142032,
    47218, 118916, 161945, 209120, 22072, 208666]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [24992, 22219, 63731, 50277, 22235, 167116, 24010, 22334, 48, 22308, 69, 50378, 97482, 28463,
    77906, 127133, 65787, 84, 6999, 6932, 44434, 86141, 25071, 64987, 76904, 33596, 87396, 90879,
    184268, 81649, 134087, 81405, 25274, 72390, 50612, 198726, 33574, 200701, 1384, 68792, 17972,
    118699, 22776, 169966, 28056, 50537, 63902, 234474, 34248, 184416, 168431, 29965, 105811,
    18007, 151007, 174416, 89725, 69211, 101616, 1577, 108880, 63846, 17990, 41345, 721, 146917,
    128784, 158927, 8040, 119870, 169561, 92325, 225651, 18190, 31495, 29635, 174406, 108926,
    66317, 32207, 70878, 81536, 184798, 134361, 47340, 175600, 2424, 128858, 17083, 34118, 64274,
    125070, 125160, 157213, 746, 44772, 18470, 155448, 28744, 255998, 119999, 168019, 69429,
    51722, 51543, 34734, 46437, 39016, 60500, 184761, 23090, 192385, 164712, 92640, 170679, 3271,
    26225, 39140, 197599, 102574, 234676, 51099, 68409, 208777, 244154, 79895, 151137, 31684,
    164299, 149301, 158543, 241189, 80022, 32260, 68391, 198888, 73574, 23485, 54352, 98316,
    26622, 53658, 138440, 32298, 84942, 189243, 31312, 3753, 82325, 52782, 47545, 142384, 115720,
    20249, 41503, 130304, 113874, 82005, 142207, 3980, 69371, 96880, 82060, 23538, 61246, 67065,
    122154, 11688, 12078, 148008, 39252, 82618, 108216, 246390, 234899, 74568, 130489, 64635,
    229880, 177075, 83000, 185664, 13102, 241025, 221591, 47884, 228371, 222920, 259657, 207838,
    13994, 211440, 234217, 257539, 115021, 167569, 238624, 166036, 30664, 218110, 166570, 57770,
    87147, 173488, 57965, 181973, 196606, 187621, 58370, 208592, 226196, 168337, 209124, 259144,
    87386]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [31756, 101924, 65816, 91488, 29133, 59226, 78727, 134345, 107663, 86151, 59278, 60258, 157036,
    198072, 158504, 18620, 64055, 17036, 31987, 17906, 33662, 7833, 115193, 225634, 42725, 29136,
    34004, 28616, 168942, 91732, 69084, 91767, 77204, 34713, 137487, 81903, 53781, 107820, 226457,
    71995, 174721, 237754, 110961, 233511, 95519, 95626, 84097]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [31756, 101924, 65816, 91488, 29133, 28899, 38566, 59226, 7473, 173673, 78287, 134345, 107663,
    86147, 59278, 157036, 198072, 164509, 63815, 64055, 17036, 31987, 60258, 17906, 33662, 115193,
    247731, 174698, 107820, 22496, 28616, 141753, 69084, 77204, 118710, 134303, 34713, 137487,
    98348, 107104, 71995, 174721, 237754, 233511, 218214, 95519, 259901, 63607]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [6797]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [6797]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [31756, 22219, 63731, 24010, 22235, 27929, 22561, 101924, 91488, 50290, 135854, 173673, 97482,
    127133, 28899, 78287, 172727, 137414, 418, 68306, 17345, 63902, 169340, 203141, 59226, 25071,
    31467, 107663, 40225, 72414, 63815, 85828, 17036, 28056, 105811, 101616, 174416, 40465,
    175871, 126843, 7888, 68792, 1215, 60062, 136730, 60258, 34346, 174406, 241191, 164509, 78325,
    44830, 84502, 64274, 18115, 113588, 18141, 170204, 208777, 118710, 8752, 247731, 19095, 42579,
    46029, 184761, 184798, 17729, 17990, 76914, 51443, 51543, 164416, 19115, 9245, 46723, 174698,
    138170, 98316, 26239, 250918, 62106, 76904, 95980, 51099, 168822, 18054, 137822, 84563, 80919,
    87783, 32260, 20100, 26622, 138440, 159816, 113397, 66441, 189243, 31312, 146955, 10138,
    142384, 2424, 53780, 147792, 3319, 130304, 146997, 195567, 53033, 24713, 3980, 26291, 96880,
    229116, 125778, 102574, 113244, 23538, 159157, 236667, 151264, 195371, 226482, 38861, 142032,
    12078, 39252, 74989, 110368, 110389, 222501, 257795, 220760, 253057, 118916, 14021, 227360,
    14107, 5469, 247516, 64802, 236896, 242595, 156181, 95223, 197330, 173488, 57965, 187621,
    41814, 83848, 105389, 148951, 203338, 239769, 232189, 226196, 226220, 251365, 161947, 168337,
    209120]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [23971, 24992, 167116, 22334, 50378, 77914, 22798, 38566, 70576, 6932, 200701, 44278, 198726,
    22776, 86141, 87396, 65944, 64987, 40542, 60169, 77204, 39016, 81536, 19478, 17238, 169966,
    1384, 34248, 141860, 170308, 198801, 137487, 149419, 39140, 206010, 234217, 220130, 218214,
    95519]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [23971, 167116, 65811, 77914, 118211, 70576, 65001, 38566, 65944, 40542, 86055, 150983, 22776,
    17238, 77204, 227424, 169966, 60205, 167326, 207067, 69084, 84436, 154616, 77047, 102292,
    173948, 23189, 7997, 118440, 7927, 60169, 188801, 141856, 26476, 89907, 224403, 147812, 82473,
    173275, 225073, 194637, 72097, 149721, 218214, 166825, 154468]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [6797]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [65811, 118211, 77942, 65001, 38566, 63968, 6932, 44844, 127413, 40542, 86055, 30971, 173948,
    79715, 167326, 44955, 150983, 24265, 84436, 184717, 66729, 2882, 44352, 380, 207067, 118440,
    7927, 77047, 61773, 18200, 188654, 23189, 32207, 51722, 45334, 141860, 26476, 102292, 155147,
    89907, 170759, 69371, 224411, 147812, 19562, 148008, 145919, 173275, 211440, 72097, 213917,
    189447, 149721, 198312, 252258, 259456, 150889]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [31756, 27929, 25020, 6824, 16866, 41982, 118211, 97482, 135854, 22561, 65811, 124868, 146624,
    65001, 6974, 225221, 468, 173948, 84402, 27956, 188725, 28899, 16950, 59373, 29202, 50476,
    68792, 212789, 40986, 127413, 25375, 67987, 72414, 50452, 118314, 100756, 658, 31818, 63959,
    72772, 17527, 29410, 28089, 7723, 50920, 72749, 150983, 124972, 22759, 18409, 45611, 60205,
    7997, 81460, 7473, 60225, 18115, 73123, 113588, 102170, 125024, 18158, 60258, 45193, 23189,
    216267, 170144, 7927, 97517, 100146, 164266, 51400, 170126, 59933, 64106, 201283, 174416,
    233157, 73091, 7938, 24288, 8434, 18239, 65331, 102206, 84436, 128773, 96045, 1382, 8102,
    28068, 40452, 68839, 70326, 1215, 120823, 68812, 44830, 17729, 184692, 118283, 46410, 42579,
    32411, 60401, 91880, 118710, 8752, 19095, 141856, 77047, 164692, 60469, 164509, 174659,
    155147, 46708, 170405, 2091, 141905, 120411, 175922, 45735, 174010, 136082, 19803, 102292,
    52533, 174261, 156617, 9097, 1606, 213216, 142104, 2213, 118322, 182368, 45871, 43964, 180952,
    217359, 96547, 61661, 201761, 92685, 74268, 96690, 47589, 3319, 29853, 182329, 109391, 127887,
    106074, 176737, 66227, 99647, 61777, 2479, 53999, 3479, 69348, 11453, 195426, 121542, 93322,
    19454, 147988, 62060, 24480, 142055, 62106, 88040, 39325, 217370, 46507, 19738, 23354, 71255,
    107744, 19285, 140381, 212325, 92397, 52575, 198825, 138440, 149394, 20144, 35358, 216073,
    3098, 138500, 69565, 146963, 52782, 68641, 10111, 11884, 10138, 226624, 20163, 125688, 92780,
    53780, 35507, 35520, 130302, 26802, 201347, 53955, 66514, 218625, 19379, 217116, 53021,
    105977, 30133, 85012, 20310, 3967, 142228, 109451, 54541, 35649, 119066, 234121, 151964,
    241530, 71334, 195371, 61248, 185086, 35736, 165102, 96399, 150519, 170441, 19942, 167961,
    176860, 114413, 85715, 52651, 32486, 26618, 179206, 61150, 84730, 178460, 31312, 81947,
    147806, 41309, 146571, 197619, 46301, 142186, 90083, 224403, 19456, 24772, 159157, 18817,
    127151, 176301, 52381, 100551, 188864, 122219, 208833, 29897, 96927, 119940, 67309, 140644,
    74970, 110389, 163301, 139095, 98402, 249928, 257795, 114008, 241581, 219659, 116592, 213656,
    231469, 213118, 230745, 5212, 55902, 160171, 204524, 211406, 193877, 108340, 165743, 108627,
    159920, 119616, 158765, 56110, 255734, 197101, 200392, 227696, 14021, 158058, 255394, 157137,
    110789, 103991, 211462, 234508, 43014, 143805, 161011, 224090, 159296, 232514, 209968, 14210,
    165873, 5512, 227065, 252043, 247516, 143995, 126235, 191157, 236863, 256032, 32924, 250593,
    111077, 94107, 238624, 5560, 153352, 161299, 244539, 191216, 139429, 230036, 72097, 202526,
    21497, 261719, 260284, 112914, 80524, 264836, 259566, 239268, 171846, 241317, 132257, 5943,
    257999, 224923, 219848, 177845, 49027, 211815, 144384, 98578, 248906, 248925, 148764, 261175,
    239559, 243758, 118991, 254440, 126317, 99145, 244715, 123816, 63203, 199622, 132608, 255611,
    208303, 186571, 113568, 261732, 217996, 63252, 191475, 191507, 123919, 221285, 124166, 95039,
    148799, 33223, 100291, 191784, 85396, 149721, 252407, 156181, 133185, 189572, 220570, 214014,
    161755, 146758, 238561, 215498, 33337, 172310, 146215, 240936, 233039, 199899, 144947, 226178,
    263293, 220533, 261041, 241133, 100143, 105389, 126544, 214139, 23860, 148951, 223732, 124369,
    146240, 197407, 163910, 124391, 223408, 263740, 83968, 263167, 206199, 248043, 218252, 21934,
    145192, 166855, 206248, 226264, 231664, 22020]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [158346, 209120, 150904, 264785, 65760, 150889, 76755, 192164, 85636, 90635, 50183, 163097,
    38479, 67944]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [70280, 33528, 22219, 23971, 22285, 39801, 91488, 77914, 50325, 163974, 101924, 22342, 50290,
    38498, 158465, 30850, 172727, 173673, 170027, 70576, 25182, 59226, 159754, 418, 545, 78308,
    100380, 17208, 40542, 63815, 34015, 107663, 38547, 38566, 68087, 61054, 33596, 95961, 76902,
    19580, 50555, 76914, 7877, 117572, 174279, 17238, 31467, 22923, 192262, 141818, 1146, 180205,
    189855, 18141, 154616, 29599, 208777, 126843, 151808, 19199, 51838, 169966, 17715, 112468,
    2148, 216055, 156791, 99454, 227424, 91344, 221390, 108809, 137822, 178351, 60169, 157414,
    18498, 119225, 80919, 81207, 107309, 221373, 159816, 87826, 46891, 46196, 215860, 185339,
    54439, 26240, 40120, 39113, 93308, 82473, 54178, 113944, 151264, 121593, 11653, 38861, 86120,
    39252, 43886, 20484, 152855, 13678, 110368, 32806, 32828, 118916, 206066, 182605, 231807,
    184513, 183398, 136169, 99956, 107465, 63439, 261422, 221088, 162630, 146233, 144990, 67780,
    145070, 238221, 220249, 90595, 41946]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [67952, 50285, 24996, 167131, 63970, 127133, 7130, 78751, 76894, 6938, 167854, 168881, 65160,
    80754, 73239, 64055, 146648, 105811, 7744, 183216, 203858, 10879, 11056, 163997, 43430,
    127338, 40324, 60087, 98754, 33679, 117627, 71408, 77204, 45369, 155796, 242764, 129968,
    98788, 147753, 20193, 130236, 54004, 112538, 116450, 247869, 205705, 97351, 16044, 214158,
    196660, 166736, 261098]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [67956, 66, 28884, 22374, 24001, 63970, 150462, 167854, 64009, 59276, 156710, 168880, 30937,
    204003, 17189, 100171, 996, 86060, 51418, 134457, 203858, 115512, 17342, 34346, 18390, 7420,
    25628, 98754, 33679, 8345, 2141, 106646, 155792, 26153, 11056, 98788, 147753, 183013, 20193,
    74309, 10320, 54004, 250918, 77420, 11728, 47258, 62581, 145925, 257963, 165900, 37297,
    221086, 224832, 214158, 39654]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [22235, 67952, 66, 167131, 127133, 7429, 105811, 7327, 175824, 163997, 146648, 40225, 168822,
    77204, 187817, 42645, 43430, 1156, 51443, 130015, 20192, 168729, 130236, 112538, 147812,
    77473, 247869, 165900, 239426, 224836, 173488]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [22235, 67956, 66, 127133, 150462, 24001, 63968, 17018, 64009, 7155, 167854, 156710, 187817,
    100169, 86060, 18390, 80780, 115512, 17264, 347, 43430, 17342, 59276, 28544, 1156, 34346,
    7420, 98754, 2141, 106646, 155792, 26153, 84912, 32578, 20193, 10320, 130236, 54004, 112538,
    250918, 19562, 77473, 99780, 145925, 165900, 221086, 224836, 37890, 214158, 22180]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [70280, 33528, 67956, 23971, 66, 39801, 91488, 22342, 59184, 101924, 28884, 24001, 50298,
    173675, 38498, 63968, 78308, 64009, 150462, 167188, 25182, 167854, 156710, 17018, 59276, 418,
    100380, 17264, 34015, 17342, 40542, 87636, 63815, 38547, 17208, 164133, 51418, 18027, 91645,
    7229, 120603, 117574, 162931, 17238, 100171, 7506, 187767, 22726, 169966, 347, 76902, 40324,
    68087, 1146, 7420, 184246, 107197, 98998, 19082, 65040, 31976, 233215, 29599, 200705, 92132,
    24605, 169484, 87766, 183567, 40669, 183216, 30939, 86060, 64125, 34346, 18390, 154616, 98754,
    146784, 203858, 156791, 106646, 99454, 227424, 223599, 115512, 147753, 115624, 61869, 125746,
    80808, 47258, 7745, 7983, 78638, 17902, 2141, 23323, 86423, 208784, 47323, 9873, 9396, 84888,
    82202, 26153, 92647, 11070, 89907, 114545, 46984, 46998, 215860, 20193, 200973, 54439, 10229,
    120103, 3424, 26817, 26240, 10320, 183345, 31048, 185188, 97695, 106008, 54094, 112410, 93363,
    113944, 77420, 64579, 11688, 19562, 211336, 43886, 62581, 255010, 99780, 152855, 110382,
    64740, 47842, 116562, 206585, 145925, 5092, 195134, 231807, 257963, 245947, 143875, 244656,
    229991, 245349, 62650, 169989, 165900, 94058, 221086, 224832, 49602, 196532, 172399, 37890,
    224296, 254147, 259456, 228785, 251716, 175695]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [22285, 22374, 170027, 545, 70576, 76865, 33596, 22798, 167201, 172727, 168880, 38566, 18897,
    137670, 204003, 7155, 17189, 68817, 68383, 34118, 64138, 8172, 25628, 167822, 107663, 31467,
    18190, 108809, 996, 137822, 33679, 8345, 108535, 2857, 77064, 151883, 73400, 140466, 112492,
    159816, 46196, 74246, 185339, 195542, 11728, 108323, 37297, 41814, 16230, 149060]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [167727, 22374, 167132, 136247, 6841, 70576, 141689, 80677, 76865, 22798, 299, 33596, 124847,
    7155, 17189, 17961, 45256, 8172, 25628, 33679, 113200, 77064, 107663, 38566, 8159, 8345,
    66084, 2857, 121267, 78707, 140466, 112492, 159816, 86743, 195542, 216289, 108323, 252243]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [22285, 22235, 127133, 170027, 545, 33596, 167201, 172727, 28544, 1156, 192244, 187817, 7155,
    31467, 34118, 38566, 174279, 126843, 151883, 107663, 18190, 17715, 137822, 76914, 66084,
    159820, 164932, 46196, 74246, 195542, 229116, 250918, 47638, 13678, 118916, 99271, 119089,
    41814, 248069, 149060, 254172]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [22372, 167132, 22235, 6841, 170027, 63923, 167201, 452, 33596, 7155, 124847, 68383, 18897,
    163678, 1156, 17715, 25628, 113200, 28056, 31467, 137822, 167227, 66084, 2920, 78707, 159820,
    74246, 174036, 86743, 229116, 250918, 47638, 99271, 37297, 104164, 233810, 16230, 133693,
    252243]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [70280, 23971, 22235, 66, 63731, 22285, 50325, 101924, 91488, 77914, 163974, 127133, 30850,
    173673, 172727, 170027, 78287, 78206, 59226, 159754, 50904, 545, 7429, 170038, 418, 6999,
    105811, 63815, 78325, 44352, 107663, 43430, 17208, 33596, 31467, 8148, 7877, 117572, 69172,
    51443, 174279, 17180, 64274, 60295, 168822, 76914, 1146, 17902, 200719, 187817, 40225, 167326,
    192262, 34346, 118440, 18141, 96107, 208781, 151808, 66729, 2141, 106646, 99454, 203988,
    170475, 8959, 151883, 136730, 137822, 1173, 126843, 1577, 23323, 91443, 223599, 40068, 10231,
    31048, 120114, 125746, 93362, 12078, 59276, 96195, 18200, 60062, 17990, 188654, 73515, 80919,
    200109, 107309, 159820, 235547, 164932, 46196, 89907, 130019, 52812, 215860, 32578, 20192,
    3791, 82356, 52849, 168068, 172991, 195567, 10320, 130236, 194118, 3980, 119920, 249005,
    41521, 107370, 88179, 250918, 147812, 82473, 151264, 122154, 11688, 47638, 19562, 86120,
    39252, 92515, 77473, 110368, 261672, 247859, 264849, 145925, 118916, 75145, 231793, 21052,
    207838, 168377, 242349, 188121, 197119, 143682, 14107, 204639, 131553, 224650, 224836, 242595,
    154329, 173488, 105205, 255812, 128497, 166825, 235809, 226196, 200652, 208635, 182113,
    154468, 84200, 41946]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [22219, 33528, 167131, 50290, 39787, 78308, 163997, 40542, 19580, 38566, 28623, 100380, 7327,
    169966, 77204, 227424, 17238, 108809, 84502, 531, 69084, 175828, 154616, 71408, 68495, 146648,
    72913, 18329, 180205, 189855, 170204, 155796, 159000, 42645, 189243, 38861, 142032, 88267,
    74989, 13678, 37085, 236896, 148805, 145123, 220249, 140165]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [22219, 67956, 33528, 22342, 38498, 50298, 22486, 40542, 63968, 78308, 100169, 25182, 167854,
    100380, 64009, 28544, 19580, 7155, 38566, 180205, 45644, 66084, 227424, 43886, 17238, 169966,
    78892, 7420, 184981, 156791, 155792, 102304, 84912, 109427, 54178, 152855, 13678, 114778,
    205677]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [167131, 39787, 50430, 163997, 40542, 63968, 6932, 91832, 68817, 38566, 28623, 175843, 146648,
    79715, 84502, 44955, 7327, 24265, 175828, 184717, 46029, 187418, 167784, 85828, 531, 189855,
    170204, 68495, 99561, 95980, 72913, 18054, 71408, 121267, 155796, 159000, 183566, 235506,
    9319, 190163, 77295, 189243, 23538, 77420, 142032, 88267, 141530, 239740, 175167, 21193,
    37085, 241917, 166036, 95092, 145123, 201519, 140165]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [6793]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [67956, 23971, 22235, 39793, 63731, 33528, 66, 22342, 22372, 59184, 24001, 38498, 30850, 7047,
    50298, 173673, 63923, 29344, 25071, 63968, 64009, 17018, 6999, 7155, 59276, 28056, 28544,
    34263, 72680, 108773, 50607, 44585, 155326, 17538, 163678, 167854, 40912, 100169, 78892,
    17180, 18240, 100380, 120595, 33596, 17238, 91645, 7420, 7506, 170038, 167300, 187767, 105945,
    31467, 100415, 101689, 117572, 8148, 162931, 43527, 9245, 121428, 17342, 137822, 45269, 28197,
    114913, 155764, 247463, 80780, 141361, 46459, 9782, 180493, 34118, 7983, 17902, 120683, 66084,
    106646, 189942, 87766, 18649, 9319, 52812, 115624, 61869, 185188, 47250, 38547, 18190, 34540,
    164198, 34346, 51360, 8377, 98754, 45644, 113200, 2141, 178330, 9198, 38796, 147724, 160347,
    125607, 41398, 208806, 223599, 96449, 235506, 51889, 84912, 92647, 46927, 108975, 10229,
    81989, 125740, 197588, 47638, 79840, 96195, 64125, 18141, 200705, 183042, 146549, 188675,
    34677, 168991, 121888, 32471, 9873, 190163, 159820, 11031, 197608, 164932, 46196, 89907,
    150061, 74246, 114545, 134765, 11228, 215860, 11293, 168068, 120103, 52938, 10320, 90046,
    130236, 39122, 194118, 31048, 156804, 93308, 192462, 97695, 163789, 106438, 71298, 229116,
    125778, 250918, 112402, 151264, 77420, 53340, 19562, 102966, 129805, 110368, 64740, 13754,
    145925, 118916, 119089, 75145, 120230, 231793, 168572, 131542, 123043, 143938, 235650, 116970,
    166012, 224836, 117187, 199564, 48971, 226844, 168788, 181771, 15342, 209052, 106269, 219974,
    137269, 218991, 95092, 87563, 205677, 76252, 205963, 33405, 41814, 233810, 224296, 259456,
    149060, 174345, 202997]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [70280, 91488, 167132, 101924, 6841, 170027, 40542, 418, 164133, 127133, 172727, 24605, 63815,
    76902, 68379, 31976, 187817, 169484, 34015, 107663, 17208, 30939, 1146, 98998, 84394, 151883,
    40669, 115512, 125746, 167188, 86060, 7229, 154616, 156791, 99454, 227424, 86423, 40685,
    20184, 20484, 152855, 13678, 206585, 161295, 49602, 248069, 254147, 175695]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [70280, 91488, 167132, 101924, 6841, 418, 124847, 24605, 63815, 76902, 68383, 1146, 31976, 2920,
    169484, 34764, 34015, 17208, 30939, 107197, 98998, 84394, 19082, 40669, 80929, 64048, 452,
    86060, 156710, 233215, 154616, 146784, 156791, 227424, 40685, 115512, 86743, 20193, 113485,
    152855, 116562, 169989, 49602, 248069, 254147, 162165, 175695]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [6793]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [6793]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,7,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,5,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,7,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,5,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,3,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,3,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,1,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,3,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,1,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,1,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,7,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,5,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,7,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,5,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,3,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,3,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,1,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,3,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,1,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,1,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,-1,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,-3,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,-1,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,-3,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,-1,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,-5,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,-7,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,-5,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,-7,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,-3,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,-1,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,-3,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,-1,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,-3,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,-1,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,-5,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,-7,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,-5,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,-7,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,-3,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,-1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,7,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,5,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,7,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,5,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,3,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,3,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,1,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,3,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,1,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,1,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (3,0,1) (-5,7,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (3,0,1) (-5,5,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (3,0,1) (-7,7,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (3,0,1) (-7,5,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,3,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (3,0,1) (-5,3,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (3,0,1) (-5,1,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (3,0,1) (-7,3,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (3,0,1) (-7,1,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,1,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,-1,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,-3,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,-1,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,-3,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,-1,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,-5,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,-7,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,-5,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,-7,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,-3,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (3,0,1) (-5,-1,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (3,0,1) (-5,-3,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (3,0,1) (-7,-1,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (3,0,1) (-7,-3,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,-1,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (3,0,1) (-5,-5,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (3,0,1) (-5,-7,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (3,0,1) (-7,-5,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (3,0,1) (-7,-7,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,-3,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,-1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (3,0,1) (0,0,1) (1,1,0) R06.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (3,0,1) (0,0,1) (1,1,0) R06.union 0 :=
  done0

end Sun273568.Quad.Geo2.R06.PosZ

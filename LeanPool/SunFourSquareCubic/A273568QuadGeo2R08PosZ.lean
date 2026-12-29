/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R08Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R08.PosZ
/-- Packed bitset 0 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask0 : Nat := sunMask% [
  "cc54f7dfb99f9880f188f40f8bf1f1ffffffaaf2e3ffffff8c2211g12/991f11fffffffc4f459911198800",
  "4d9d1119fffffff93f1fdff55ff9b1fff9ff1fdff5g20/9d33fff9b99fffffff9bbf9ff93f1ff97f1fb933",
  "1fddf55fdf311fffffffa8100f98840f9888ff8af00f8bf1ffffffffaaa2ffffffff9d33ff88000fffffff",
  "888f8ff80f0fa8ff0f99111ff8040f9d11ffffffff8a1043ffffff9aa8ff9bf1918bfdf9fffffffb3373ff",
  "ffff9f33118a0f05g13/a0f05aa0f019b11ffaa22fb9f9119ffffffaa3223f800ffbaa2f389f2138bf1f7f",
  "fffffee66f7ffffffccf657ca000bffffff8f0f03f8ff27a80f039b1113ffffff9d3113g114/8c10139a8f",
  "ffbaa2f388f4158ff1f3ffffffee6677ffffff8c2a11g12/8c0f11fa0f15a80f15991f11aa223b9d1f3g22",
  "3/cc5447de444fdec5f5fffffffff5f5ffffffee6677ffffffcceeddcc44f5ffffffdd5f55ffffffec4ff5",
  "dd555dcccdcddd5555ffffffb81f43988d8ffffffff8f401dffdf5fffffffe6667ffffff9c3611d80c1fff",
  "ffff980f01f90f05ff5f55991511ba262b9d151ffffffff93553991f5f99d9f199f151dbf5g20/9d3b5ff9",
  "1551g13/91f5fb91f51991353dd755dbff155ffffff98510398450f98c1f1b8f1819bf1f5ffffffba6373f",
  "fffff9c6313ff4545ffffffd84f21fcff45b84f05g12/9f5111g12/dc4eff9d91f1aaf2f38bf1f1fffffff",
  "a32f3ffffff8c22f188f0f1ffffff880ff1f94ff5aabff3f911f18a00ff9d13f1fffffffcf4c7fff44ffdf",
  "6f5fcf445fffdfdfffffffff667fffffffcf6d5fcf647fffffffeff67fdff45fcff45fdf55ffcf4cdfdf57",
  "ffffffffa5fe398c9bf98c1f18afbefcbf1f1ffffffaf7f63fffffffc6331ccc5e5fffffff84f25f95f35a",
  "84fa1ffffff8841299d5f71ffffffccf64798f20f9ff2f988f209g12/aaf263ffffffcff219ccf655fffff",
  "f88ff89ffff05afff0199f3118ff2f99df313ffffffef76f79a00ff9aa8f9fffff38bf1ffffffffaa26f3f",
  "fffff8e22f5aa02f1ffffff9b1ff1fb1ff5be0ff1bbdff98a02f99f15f1ffffff8f108f9f119fddd1f588f",
  "085abf1ffffffffaaffe7ffffff8cf29d8c1085ffffff8c0f85f80f85ffffffd9519f88008dbf33b7fffff",
  "faf32279ff50f9f80f18ff001cff5f7ffffffaf2263ffffff8f32118f2401ffffffaf2f2bff4f45efcf45d",
  "f1111cf82099f1191ffffff8f104f9f115f9f91f58ff045g12/bff263g24/9fff61ff1fc5afff439f11518",
  "f90499f1151ffffff8a100399000ff880f188f0418bf1f1ffffffaa326g13/880001ffffff880f21f80f0d",
  "f82f81995111f8888b9d551fffffffc81027f9113fd881f1c8f0f1fbf1f1ffffffef22ebffffffcc2273d9",
  "1531ffffffc80f23f84f27e80f61d91131fc446ddf1131fffffffc1203ffffffb882f188f0019ff1f1ffff",
  "ffaa2263ffffff8c221f991111ffffff880f25f8ff15aaaf23991911880009g12/"]

/-- Packed bitset 1 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask1 : Nat := sunMask% [
  "cc54f7dfb99f9880f188f40f8bf1f1ffffffaaf263ffffff8c2211g12/991f11fffffffc4f459911198800",
  "4d9d1119fffffff93f1fdff55ff9b1fff9ff1fdff5g20/9d33fff9b99fffffff9b3f1ff93f1ff97f1fb933",
  "1fddf55fdf311fffffffa8100f98040f9880ff8af00f8bf1ffffffffaa22ffffffff9d33ff88000fffffff",
  "888f8ff80f0fa8ff0f99111ff8040f9d11ffffffff8a1043ffffff9aa0ff9bf1118bfdf9fffffffb3373ff",
  "ffff9f33118a0f05g13/a0f05aa0f019b11ffaa22fb9f1119ffffffaa3223f800ffbaa2f389f2138bf1f7f",
  "fffffee66f7ffffffccf657ca000bffffff8f0f03f8ff27a80f039b1113ffffff9d3113g114/8c10139a8f",
  "ffbaa2f388f4158ff1f3ffffffee6677ffffff8c2211g12/8c0f11fa0f15a80f15991f11aa223b9d1f3g22",
  "3/cc5447de444fdec5f5fffffffff5f5ffffffee6677ffffffcceeddcc44f5ffffffdd5f55ffffffec4ff5",
  "dd555dcccdcddd5555ffffffb81f43988d8ffffffff8f401dff5f5fffffffe6667ffffff9c3611d8041fff",
  "ffff980f01f90f05ff5f55991511ba262b9d151ffffffff93553991f5f99d1f199f151dbf5g20/9d335ff9",
  "1551g13/91f5fb91f51991353dd755dbff155ffffff98510398450f98c1f1b8f1019bf1f5ffffffba6373f",
  "fffff9c6313ff4545ffffffd84f21fcff45b84f05g12/9f5111g12/dc46ff9d91f1aaf2f38bf1f1fffffff",
  "a32f3ffffff8c22f188f0f1ffffff880ff1f94ff5aa3ff3f911f18a00ff9d13f1fffffffcf447fff44ffdf",
  "6f5fcf445fffdfdfffffffff667fffffffcf655fcf647fffffffeff67fdff45fcff45fdf55ffcf44dfdf57",
  "ffffffffa5f6398c9bf98c1f18afbefcbf1f1ffffffaf7f63fffffffc6331cc4565fffffff84f25f95f35a",
  "84f21ffffff8841299d5f71ffffffccf64798f20f9ff2f188f201g12/aaf263ffffffcff211ccf655fffff",
  "f88ff89ffff05afff0199f3118ff2f99df313ffffffef76f79a00ff9aa8f9fffff38bf1ffffffffaa26f3f",
  "fffff8e22f5aa02f1ffffff9b1ff1fb1ff5be0ff1bbdff98a02f99f15f1ffffff8f10879f119fddd1f588f",
  "085abf1ffffffffaaffe7ffffff8cf29d8c1085ffffff8c0f85f80f85ffffffd9519f88008dbf33b7fffff",
  "faf32279ff50f9f80f18ff001cff5f7ffffffaf2263ffffff8f32118f2401ffffffaf2f2bff4f45ef4f45d",
  "f1111cf02099f1111ffffff8f104f9f115f9f91f58ff045g12/bff263g24/9fff61ff1f45afff439f11518",
  "f10499f1151ffffff8a100399000ff880f188f0418bf1f1ffffffaa326g13/880001ffffff880f21f80f0d",
  "f82f01995111f8888b9d551fffffffc81027f9113fd881f1c8f0f1fbf1f1ffffffef2263ffffffcc2273d9",
  "1531ffffffc80f23f84f27e80f61d91131fc446ddf1131fffffffc1203ffffffb882f188f0019ff1f1ffff",
  "ffaa2263ffffff8c221f991111ffffff880f25f8ff15aa2f23991111880009g12/"]

/-- Packed bitset 2 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask2 : Nat := sunMask% [
  "ffddffffbdfffe8cfbdefeffabfffbffffffbbg10/ceaebg13/bbffbffffffffedfff9f9fbbg33/7fffdff",
  "ffdff7g21/dg17/bfffff97fbff97g27/eff5cg10/cfffff5cg16/effffffffdffffffff6efffffffefffe",
  "g23/cg27/aefffff7f7g14/3ff7ffffffff3ff3ff9ff7g14/0ff5ff0ff9bf9fffff2ffbg12/effeg10/eef",
  "fddffdfdg12/efeg16/edffffffffeffffffcffffeccfffdfddg128/dffddg10/7f7dff7f5fff7f7ffffff",
  "ff7ff7ffffffdd7fdg18/7ff7fd5fd7ff5dd7ff5ff7g233/7ffffff7fffee7g40/e6f7g11/7fffffffefff",
  "fff77fffeefeg18/bf8edfffffffffcf4f5g26/7ef3ffccfffffffffafffffbfff7ffffffdd55f9fe7ffbg",
  "123/59bfcfdfffef7f3fcf5f5fbf7f7g11/7fffffffcfff3g13/affb3fcffd7feg42/bff3fefff7g13/ag1",
  "0/ee6ffffffffbffffffeafff3fb7ff7eabff3fffffbfeg132/effffeffffffffeffbg12/7g17/efefffff",
  "fffaffafffffffbbg153/bfffffffbg41/bfff3g11/bg26/b6ffffbdffffd5f5fcf4ffbbg11/ag35/d9ff5",
  "fffffffdf5fffceffdg14/76g10/ecffdff4dg13/bffeffffffffdf7f9ffffc9fffffffafffbfffffdfefe",
  "fffff7fffffefdg22/5fffff7f7dff5dg16/ef7g28/e7ff5g11/5dfdffffcdg20/a6ffff84f9dcfdeddff7",
  "f1ffffffff3eg27/effe7ff0ffdffffffdfffbg21/beafffbfffffbffbfff6f7fff7f7ffffffff7g10/e2e",
  "ffffb7b3fffffffeffb3faffaffafffbfffffffe7feg27/aff1ffffff9ff7f1ffffffbb3ff7g14/b7b3fff",
  "fffbfffbff9ffd5ffffff9d3ff1g18/"]

/-- Packed bitset 3 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask3 : Nat := sunMask% [
  "fffdffffbdffff8fffffffffag11/bg11/cfaeg28/dfff9fdg45/dff7g21/dg17/bffffffffbg31/efffcg",
  "10/dfffff7eg16/effffffffdffffffff6efffffffeg27/cg28/efffff7g317/7fffff7fffff7g20/ddffd",
  "g21/7fdffd7fffddffffff7g240/7ffffe7g40/e6g28/77fffeefeg20/8edg41/effffecfffffffffag16/",
  "dd5ffffeg127/5dffdfdg15/bf7g21/dg17/bffffffffdg269/effbg12/7g17/efeg19/bg204/bg43/6fff",
  "ffdffffd5fffff6ffbbg48/9g10/df7fffceg36/eg26/dfff9ffffeffffffffafffffffffdfeg15/dg22/5",
  "fffff7g23/eg34/5g11/dg29/aeffff8cffffffeg15/beg27/effffff8g13/bg27/bfffffbffffff6g34/b",
  "7bg17/affbg14/eg37/dg13/7g45/ddg22/"]

/-- Packed bitset 4 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask4 : Nat := sunMask% [
  "ffddffffbg16/bfffbfffffffbg13/ebg27/dg51/dg86/dcg17/eg34/eefffffffeg27/eg51/bg11/bffff",
  "f9g17/8fffff8ff9ffffffffeffbg15/eg35/eg16/efffffffffeg11/eeeg214/dfffdfdfffdg290/eg34/",
  "eefeg18/bfafdg11/eg29/efbfffcfffffffffbg19/dfdg129/dfbfcfdfffffffffcfffffbg23/efffbg13",
  "/bfffbfffffffeg47/eg17/ag10/eeeffffffffbffffffeeg10/eebffbfffffffeg132/eg13/effbg30/ef",
  "effffffffag173/bg101/cfeffbbg11/ag36/9g10/dfdfffceffdg30/dffeg14/bffeg12/bffffefffffff",
  "feg11/efeg11/efdg22/dffffffffdg55/dg12/dfdg134/bg41/bfffffbffbfffffffefffbfffffffag11/",
  "eg40/dffff9fffffffbbg46/dfffdg18/"]

/-- Packed bitset 5 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask5 : Nat := sunMask% [
  "ffddffffbfffff9fffdfffffag11/bg11/cffeg28/dg51/dff7g46/7g36/5cg17/eg16/eg17/6eg11/eg23",
  "/cg27/bffffff7f7g26/7ff7ff9g17/0fffff0ffdffffffffaffbg243/7f7dff7f5fff7f7ffffffff7ff7f",
  "fffffdd7fdg18/7ff7ffffd7ff5fdfffdg236/7ffffff7fffff7g40/e6g13/7g15/7fffeefeg20/8fdg11/",
  "6f5g27/ef3fffcfffffffffag17/df5f9g129/5dffcfdfffffffffcf7f5fbf7f7g11/7fffffffcfff3g13/",
  "affbbfffffffeg252/eg13/effbg12/7g28/effefffffffbg154/bg104/d5f5fcf6ffbbg48/9g10/df5fff",
  "ceffdg15/eg17/7g14/bffeffffffffdfff9fffffbfffffffafffbfffffffeg15/dg22/5fffff7f7dg22/7",
  "g28/e7ff5g12/dfdffffcdg20/a6ffff97fddcffeddff7f1ffffffff3eg34/0g13/bg21/bfffffbfffffbf",
  "fbfffff7g25/e2fffffbg10/efff3g19/eg30/bffdffffffdffffdfffffffb3g17/bg28/dfffdg18/"]

/-- Packed bitset 6 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask6 : Nat := sunMask% [
  "dffdfffffdfffacfff8bffffabg10/bbg10/eeeeg14/bbdg10/ecfff9fdg25/bffffffff9f5fff9ffffdff",
  "7g21/d77g15/bffbff9ff3fffffffff773g23/4ffafffffdfcfffbf5cffbg11/afeg11/7fffff6efffffff",
  "f8ffeg20/cff4g16/4fbfffffffffcffbff7f3g24/df77f5ffdg20/5bf5ff59f5fffff7ffbg12/bff62bff",
  "ffffffe6f3bbf6b3bbf7f7fffffffe7ef7fffffffff677ffe62fffffffbf7f27faff27ba6ff7fff7g143/7",
  "f7dff7f5dff7f7ffffffff7ff7ffffffdd7f5g14/d7f77ffff55fd7ff5ddfffdff7f7g232/77ffff77ffec",
  "7f7g36/efc6g10/7f77ffffffef6fffff557ffeefcg13/bfffdff8edaffffffff9fca3dffff5fffffffffe",
  "f7ffffffdf7e93fffebfffffffba7fabf9ff95ffffffdd5df9feg20/5fffff7fffffff9fffdg27/7f5g25/",
  "bf5fffff7f7fff7g15/dff55ffdf5ffffffffb9f591bbf7f7ffffffbffff3fffffffdfff3g13/9dfbdfdff",
  "55fddffdg136/dfffff7g18/dg19/cffd5ffff7ffffffffeff77g16/7ffcfffdg16/ebf8efbff8cff1ebff",
  "efebg12/7ff3g12/efcfeg19/aceffdfffffffe7f2g121/eff6fffef4fffafff9ffffffeff7ffffffffaaf",
  "ff3ffffffdffff5eg16/1ffffffbefff7fffffdg18/bff6fffff5ffffd5f5bdf4f5bbf7g38/bd5ffffffff",
  "5fffffffdf5fffc6ffdg12/affeffffffbg10/49fcff7ffffffffbffeg11/79fcfffbfffffffafffffffff",
  "dfeffffffffdffffff9g128/decafffd5ffcdfdc9dff7f1ffffffeefeg14/efcf2ffffffffcdf65g12/ddd",
  "f31g143/dffffffdffffdfffffffefeg14/dfdd7ffffffffd5f7dfcff5dffffffdd5f7dfdffddg12/"]

/-- Packed bitset 7 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask7 : Nat := sunMask% [
  "fffdfffffdffffcfffffffffag11/bg11/efeeg28/dg31/bg10/7ffffffffdg24/dg17/bfffff9ffbg35/c",
  "ffbfffffffdfffff7effbg11/bg19/7effffffffbffeg20/dffcg28/efffff7g26/dg62/7g17/7fffff7g2",
  "9/7g22/7g150/7fffff7fffff7g10/7fffffffffdd7fdg23/dffd7g11/7g240/7ffffe7g40/e7g33/eefeg",
  "21/eg30/eg10/7ebfffffbffffffffaffbffbffbg14/eg127/5dffdf5g39/dg17/bffbffdffdffdg266/ef",
  "fbg12/7g17/efeg19/bfeg172/bg73/6fffffdffffd5fffff6fffbg65/ceg36/eg30/9fdfffbfffffffaff",
  "fffffffdfeg15/dg129/eeffffddffffffeg16/eg27/effeg169/dg29/dfddg15/dffdg14/dffdg13/"]

/-- Packed bitset 8 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask8 : Nat := sunMask% [
  "fffdfffffdffffdffffbffffabg10/bbg10/efeg15/bbg12/dg139/effbfffffdfdfffbffeg14/bg20/eff",
  "ffffffbg26/eg16/7fbg42/dffff5g24/bffff7g11/bg12/bfffbbg18/bbf7f7g21/7f7ffffbg12/7fffff",
  "fbf7ff7g153/7f7dff7f7ffffffff7g11/7fdg27/7ff7ffffffff7g234/7fffff7ffffcff7g38/cg14/7g3",
  "6/bfffffffeg10/bffb3fffff5g18/df7f93ffffbffffffffafffbg40/dg47/dg55/dffddffdf5g13/7g12",
  "/bg12/dfff3g13/bg11/ddg139/dg44/dffddg41/dg16/ebfdfffff9cff5fbffeffbg12/7g17/cfeg19/bd",
  "eg13/ag124/7fffff7fffbfffbffffffeff7ffffffffaag15/7eg16/7fffffffefff7g33/5ffffdg10/bf7",
  "g64/eg37/bfcff7g23/79fcfffbg19/eg15/9g128/defefffddffffffebg12/eg30/eg165/dffffffdffff",
  "dg24/dfddg36/ddg12/"]

/-- Packed bitset 9 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask9 : Nat := sunMask% [
  "fffdfffffffffecfffffffffabg10/bbg10/eeeeg14/bbg11/edg31/bg44/dg17/bg44/cffbg14/effbg11",
  "/bfeg17/6effffffffbg23/dffcg28/efffff7f7g26/77f7ffdg23/5ff5ffffffff7ffbg245/7fff7f7dff",
  "7f7ffffffff7ff7ffffffdd7fdg15/7ff7fffffffd7ff5ffffffff7g240/7fffeeg41/e6g10/7ff7g19/ee",
  "feg20/8edg11/ef7g15/ef7ffffffff7e93fffebffffffffa7fbg20/eg131/dfdg11/7f7fbf7f7g11/7fff",
  "ffffdfff3g13/bffbg266/effffffffeffbg12/7g39/aeg11/e7feg138/9g53/3g45/dffffddf5fff6ffbb",
  "g65/ceffdg12/effeg17/7fffff7ffffffffbg14/79fdfffbg19/eg15/dg129/eeg12/efdffff9ffffffff",
  "feg193/dffffffdffffdg38/7g39/"]

/-- Packed bitset 10 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask10 : Nat := sunMask% [
  "fffdfffffdfffadfffffffffabg10/bbg10/eeeg15/bfdg11/cg139/6ffbfffffffdffffffeffbg11/bg13",
  "/7fffff7effffffffbg26/7g34/7f7g24/df77f7ffdg21/bf5ff5ffffffff7ffbg15/76g22/7g28/e77fff",
  "ffffff7f6fffffffff7g152/7fff7f7dff7f7ffffffff7g11/7f5g27/7ff5ffffffff7f7g232/77ffff77f",
  "fecff7g36/efc7g10/7f77ffffffef6g35/efag11/e7g24/df7f93ffffbffffffffa7fag20/eg124/dff55",
  "ffff5g13/7g12/bg16/3g13/bdffdffffffffdffdg244/effbffbffaffffffffeffbg52/aeeg10/eff7g12",
  "4/7fffff5fffbfff9fffffffff7ffffffffbbg33/1g11/7g38/ddf5fffff7fbf7g40/dg22/eeffdg12/eg2",
  "3/dff7ffffffffbg14/79fcfffbg19/eg15/dg130/dbg18/bg38/dffdg161/dffffffdffffdg24/dfdd7ff",
  "fffffff5f7dg22/ddg12/"]

/-- Packed bitset 11 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask11 : Nat := sunMask% [
  "cedcfffffffffbddffffffffbbfffbffffffabfeefffffffeefebbg12/bbg11/ecfcffffdfffecfcg17/9g",
  "19/dg41/bg15/dg13/dffd9fffffffeddccffccfffffffffdeffeg13/eeeeg14/cfcccfffffffeeffcg20/",
  "cffefddfdg23/dffdfffffeffffdg24/cfcfedg14/cfeffffffdfffdffffeffffffdddg24/ddfeffdg29/c",
  "fedffffffffefffdfffffffeccfdg13/ddfddg128/bfffbdffffdbffffbg40/dfffdffff9dffdf9ffbdfff",
  "ffbg228/effeeffeeeg26/eeeeffffffffefeeffefeeg20/eeeg10/eefeg14/affebfafdg11/efdg27/ebb",
  "dffc9ffffffffaff8fffffefffffddfbfdf9fffffb9ffd9g122/8cdfffbfdf9fcfffdfbg23/eeffbffefed",
  "fffffffaffebffffeffeffeg15/ddddg13/efefffffffffeffffbbg11/afeffffffffeeeefffffefffffff",
  "feag10/aag11/eg131/aeffffbfffffeffeffbg10/bg12/effbg14/effafffffffbbg11/eefefbg12/cfec",
  "ff8fefffffff9fcfeedg15/eg11/efbffffddg10/8fffffefffffddf9ffb9g25/bddfffbfffbg74/dg29/d",
  "dfdfcfeedbbg28/dfdd8fffffffbeff8fffcfeffffffff9fdbffcefcdbg11/effebfffffffffddffdffeeg",
  "13/bffeffffffffeffebfdfecdfffffffafffbfffcfefefcfcfffffffffcfcg13/dffdffffddg26/bfffeg",
  "25/bfffebffdfefffffeffffdfdffdfc99fddfdffffffcaddafffffffffdfffdcffefdbg11/bfeeg33/cg1",
  "0/9ffbffccfefddffbffffffff8dg10/9fffbfcfffdfffff9ffffffffeg10/eeffbffdff9fffffffafffbf",
  "fcg10/9fff9fcdfffffdg10/cdffbg11/9ffffffdffff9fffffffbg10/eeeefffffffbg18/eeeffff9fff9",
  "g18/"]

/-- Packed bitset 12 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask12 : Nat := sunMask% [
  "ffdg22/bfffbfffffffbg11/efeg15/bg11/edg51/dg41/bg45/cg17/eg16/eg17/eeg11/eg61/effffdg2",
  "6/dffdg14/cg17/eg33/ddg36/edffffffffeg11/eccg209/dffffddffdfffffdg238/eg34/eg16/eg22/e",
  "eg10/eefeg18/bfbfdg11/efdg27/ebbfffcbffffffffbffag18/dg133/dfdfffffffffcfffdfbg23/efff",
  "bg13/bfffbfffffffeg47/effffbbg11/ag10/eeeg15/ebg23/eg143/effeffbg23/effbg14/effag56/ef",
  "feg30/bg16/bg44/bg119/cfeffbbg48/dg10/dfdg38/dffeg14/bffeg12/bffffeffffffffafffbffffff",
  "fefeg11/efdg83/efffdg12/dfdfffffdg122/dg16/cfffdfffffdg19/eeffffffffbfffffffafffbg19/c",
  "g45/9fffffffbg41/efffffdfffdg18/"]

/-- Packed bitset 13 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask13 : Nat := sunMask% [
  "cfdcg20/bbfffbffffffbbg10/eefeg14/bbg11/edg138/dcffeg11/effeg14/efeg17/eeffffffffeffcg",
  "20/cffeg67/dfdg17/dffffffffdg42/ddfeffdg29/efefffffffffefffdfffffffeccg153/dffffdg46/d",
  "ffffffffdfffdfdfffdg273/eg16/eeg21/eeg10/eefeg18/bfafdg11/efdg27/ebbdffcbffffffffaff8f",
  "ffffeffffffffbfdf9fffffbg127/cfdfffffffffcfffdfbg23/efffbg13/afffbfffffffeg252/eg13/ef",
  "fbg26/bg14/effefffffffbbg143/bfdg117/cfefdbbg40/bfffffffdg10/9fdfffceffdg12/effeg32/bf",
  "feg12/bfdfffdfffffffafffbfffffffeg15/dg22/dg60/efffdfeg10/dfdffffcdg12/cffdag13/dcffef",
  "dg14/eg34/cg10/dffbg151/dffffdfffffffbg41/eeffffdfffdg18/"]

/-- Packed bitset 14 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask14 : Nat := sunMask% [
  "feg35/bfeeffffffffefeg15/bg11/ecfcffffffffecfcg37/dg41/bg15/dg26/dffcg14/effeg16/eg17/",
  "eefffffffefffcg61/eg31/dffdg14/cfeg15/eg71/efffffffffeg11/edefdg203/dfffdffffbg15/bg23",
  "2/eg31/effeffffffffefeeffffeg21/eeeg10/eefeg14/bfffffbfdg43/bfffdbffffffffbffag11/ddg1",
  "39/9g11/eg29/efffbfffffdfffffffafffbfffffffeg47/eg17/ag10/eeeefffffeffffffffebg10/bbg1",
  "1/eg131/bg11/eg29/effbg17/ag38/cffdffdg11/effeg30/bfffffdg16/efffffddg31/bfdg82/dg34/e",
  "feeg43/beffcfffcfeg53/eg13/bg11/efffbg13/afffbfffffffefcfcfffffffffcfcg49/bfffeg25/bff",
  "febg10/efffffffffdff9g12/dag17/effffdg12/bfeg51/ddg16/8g17/efffffffffdg19/eeffbffdff9f",
  "ffffffafffbffeg16/cdg16/cg27/dfffffffbg11/eeeg27/eg28/"]

/-- Packed bitset 15 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask15 : Nat := sunMask% [
  "feg23/bfffbg19/efeg15/bg11/ecfcffffdfffeefcg79/bg29/dffdbffffffffdffcffddg10/effeg16/e",
  "g17/ceg11/cg23/effffdg26/dg35/efdg69/ddg34/efefffffffffefffdfffffffecefdg13/ddfddg133/",
  "dffffdbffffbg40/dffffffffbfffffbfffdfffffbg236/eeg26/eeeeg14/efeeg20/eeeg10/eefeg14/af",
  "febfbg44/bbffffbffffffffaffag14/bfffbffffffbg126/dcg10/cfffdfbg23/eeffbg13/afffbffffff",
  "feffeg15/dfddg229/beg10/effeffbg23/effbg17/eg20/eefefbg12/cffcff9fefffffffffefeeg16/eg",
  "11/efbffffdg23/ddf9ffbg26/bddg117/cfeefbbg30/dd8fffffffbeff8g20/cefcdg12/eg17/dfffeg13",
  "/bffeffffffffeffebfffffdfffffffafffbfffffffefffeg11/cg13/dg35/bfffeg25/bfffebg10/effff",
  "dfdffffd99fdfffffffffceg17/cffffdbg11/bfeg45/9fffffeefffddg142/dffffdfffffffbg40/eeeff",
  "ff9fffdg18/"]

/-- Packed bitset 16 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask16 : Nat := sunMask% [
  "cc56f7fffbffd8c8f1ffffffabf3fbffffffbbfbffffffff8c6af3g12/9b5ff3fffffffc4ff59951ffa86f",
  "fdddfffdffffffff7f3g10/bg34/7bfffff9g26/bf7b3fffffffdffdfffffffff9f20ff9fcfffff8fffeff",
  "4ffbf3fffffffffaf2fffffffffdf3fffff40ffffffffbff9g20/9ff5ffdfdg20/defcffdff5f7g15/7fff",
  "fffffdf77f7cf5g22/e5ff7dfdfffee77ffffdg16/decffffeeffddf65fcff7ffffffffee6g15/efe77g11",
  "/5fffffffec4fdfdfdd5fffffffdd755g127/bbfafbddfcdd8ffbfbffffffeffeffffffff8dff9g13/8fff",
  "9bfffffff9ff9d9bff99abfbfbg228/df7757ffddffdecdf5g18/ee76f7g12/cf44g10/7f57ffffffee6ff",
  "7df555feeeddddf5555fffffffaff63f9fdg11/565g13/ef7f7ffffffdcf713ffff3fffffffdaff0g11/55",
  "99f511bbf77bddf55g115/d95313fdcdfffffffffcf5f59bf3f5ffffffbaf3f7ffffffdc63f3g12/da5ffb",
  "ffffffbc4f0dg12/dfd555g223/a7feffbefffbafffffeffeffbg24/6f3g14/e7f6fffffffaa7fafffffff",
  "aa6f7fff7f7g14/dffff9ffff9fff6eg13/bffff7ffffffcffed9eff6g20/afff9599f793eff7ffddf7f7f",
  "fffffff77fffbc8ff9aeff9g18/ee6g15/af62ffffffff9f5ff3fffffffe6ff7bbdff9aa6ff9g24/dfddf5",
  "dcf4f5abf7g20/8cf2fd8fd1ffffffffaedff7g13/df5ffa8e3fdfffff7ffffffeff2ffffffff9ff8fffff",
  "54fdff7ffffffffaff2ffffffffcff21f8fff0fffffffafff2fffffffefff6fdff13feff35ffff7fffffff",
  "fcff3ffffd9ffbffbf7dff555g12/bff3f7g24/9fff63ffffffafff6fdf555dbff159dff555ffffffdff31",
  "3g12/ddfddddbf3f1fffffffb73g14/df7d5g21/7f9f9d73f1fbfbfbdd755g128/8effdffffffdff3fdfff",
  "ffffb6affffffffcceaffdf53ffffffffdb5g10/eefffdd7ffdg18/"]

/-- Packed bitset 17 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask17 : Nat := sunMask% [
  "fffefffffffffaccfbfffffffbfffbfffffffbg11/efeg15/bdg10/edffffbg26/bg83/3g22/70ffbg11/e",
  "ffeffbg11/afeg17/6effffffffbff9g20/dff5g28/cfffff7f7g26/77f7dfdg23/5ff7g38/eeffddf6ffd",
  "ff7ffffffffef7g15/efe77g11/5fffffffec4ffffffdg146/dffffdg24/ddffdg17/dffffffffdfffdfff",
  "ffdg237/77ffffffffeeg24/ef7g12/efe6g10/7f77ffffffee6ffffff77ffeeg19/7ff9fdg11/7e7g13/e",
  "fff7fffffffdf713ffff3ffffffffaff0g14/9f5f1g133/dfdfffffffffdf7f5fbf7f7g11/7fffffffd7ff",
  "3g13/b7ffbg259/beffffaffffffffeffbg41/effefffffffaag11/eff7g128/bfdfffbfffbg53/3g50/dd",
  "f5fcf6fdbbg40/bfdg16/df5fffceffdg12/eff6g11/cfffff7fffff7ffffffffbffeffffffffdff79fdff",
  "fdfffffffafffbfffffffeffffffffdbfffffdg121/dff73bg12/ddfffddff7f1ffffffff7g46/dfff1g14",
  "0/effdffffffdff7fdfffffffb6g15/dfd7g10/5g10/eeffffdfffdg18/"]

/-- Packed bitset 18 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask18 : Nat := sunMask% [
  "cff6fffffffffadcffffffffabg22/ae6g15/bfdg10/e4g31/3g45/7g61/0ffbfefffffcfffeffcffbg11/",
  "bg13/7fffff4affffffffbff9g23/5g28/efffff5f7g24/df77f7ff5g23/5ff7ffffffff7g23/eg12/6dfd",
  "ff7g10/6g18/77g11/5fffffffff7g157/dddg23/dfffdg17/dg11/ddg243/77ffffdfffecff5g18/ee7eg",
  "14/ef54g10/7f57ffffffef6g31/ebg16/eg14/eg10/deff9bffffbffffffffaff8g24/bg129/dg11/5f59",
  "bf7f5ffffffbg13/7ff3g13/b5ffbffffffff5f5dg244/effbefffbaffffffffeffbg52/aeffaffffffffe",
  "6f7g128/bfdff9bfff9g53/3g11/7g11/9g24/dfddf5fefff5bbf7g20/8efeffdfd5fffffffffedg22/eef",
  "fdg12/eg11/dffcfffff5dfdff7ffffffffbffeg11/79fcfffbg19/eg15/dg121/dff7fbg15/ddddff7f1g",
  "203/dffffffdffffdffffffffeeffffffffcfeeffdf5g11/5g10/eeg27/"]

/-- Packed bitset 19 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask19 : Nat := sunMask% [
  "fefeg21/bfffbg19/eeeg15/bg11/eeg136/bfeaffbg11/effeffbg32/effffffffbffbg20/bg70/eg74/e",
  "ffeg29/eg23/eeeg164/bg49/bfffffbffbbfbfffbg265/efeg14/eg23/eeeg10/eeg16/affebfbg41/eff",
  "bbffffbffffffffaffag14/bfffbfbg132/eg10/eg29/eeffbg13/afffbfffffffeg251/beg10/effeffbg",
  "26/bg17/efffffffaag11/aeg36/eg29/efbg34/bbg25/bg63/bg55/efeffabg22/effeffeg11/aeg23/ae",
  "g15/effeg32/bffeg11/ebg13/afffbfffffffefffffffffbg55/bg29/bfffebg23/bg37/bg11/bg53/bg1",
  "61/bg10/efeeg27/eeg27/"]

/-- Packed bitset 20 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask20 : Nat := sunMask% [
  "fffefffffbg15/bfffbg19/eebfbg25/eeg10/aeg72/bg53/aaffbg11/effeffbfbfffffffffag20/effff",
  "ffffbffbg20/bg95/eg10/eg41/eg215/effbfbfffffffffeffffffffag17/bffffbg18/abfffbg265/efe",
  "g14/eg23/efeg31/ebg31/eg11/effffffffbffffffffaffag19/bbfffbg144/bffbffffffffbbg15/bg13",
  "/bfffbg256/effbeg13/effbg52/aaffaffffffffaeg36/eg29/eg122/bffffbg18/affffbg36/bbg22/bf",
  "fbg14/bg24/bg16/effag18/eg13/affeg11/affafffefffffffafffafffffffefffefffffffeg17/eg35/",
  "bg29/bfffebffffffafffeg50/bfffbfffffffbg205/bfffffffffbeeffffffffeeeafffffbg21/eeg27/"]

/-- Packed bitset 21 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask21 : Nat := sunMask% [
  "a6f0f0fbd9fdb258f8aa48f0aac9f8ffffffe2f4ffffffffa662faffcfffef5ff4be4ff0ffffffe64ff4ff",
  "ffffa268f0f645f4ee6ff726f80f33d91ff3684f33595faac89g20/668ff22680fff5f0ffa4f0fffffff22",
  "6f2ffffffff268ff76cc4f664c4ff6f50ffad88cf2484cf24108fac898fffffff3d5fffffffff640f2f240",
  "0fff5f11fb5f13fffffffaef88fffffff36802f64464f74444f6f464f2f02432786f325024aadfbfffffff",
  "eaf4ffffffff7754f722502f2f5f20g12/325f20ffffff227020fedcec67f46566f000a2c004ffffff2240",
  "00aaf89cffffffe244ffffffff2f40f222401f2f7f002f4f28ffffff224f80ffffff2fe22276f545664445",
  "f6f454f2f014g13/ec89g20/654f6f2501fff5f34facf1ffffffff64f9ffffffff26016f64454f64454fff",
  "fff3fc80432f848664444aac898fffffff644ffffffff2e48f222400f2f5f4faacf8affffff225f80fffff",
  "f226000ffffff6646446ff4c423d08433c8d86745c4fbe8b8ffffffef44ffffffff2744f22340ff2fdf812",
  "b4f90ffffff23cf80ffffff3f7191f744c46744c437fbf1ffffff3248f82240ffafc8fcffffffe244fffff",
  "fff7644f6aac8ff6f5ff1aacffeffffff224ff0ffffffa2f0f0764cf46f44f426f50126c40536cc49ff551",
  "1aeccd9ffffffe654ffffffff2644f32e442f3f5f1f2e5f01ffffff274f81g13/64445ffffff26f6e3afcf",
  "b53f4cc93355b3facf9dffffffe344ffffffff2644f3a2febf6f5fc52a4fa1ffffff2f5f81ffffff226481",
  "764fd5fffffffff11f3fd13f3f597f3fd91fffd99fffffffff77ffffffff7f59ff3f511f7f5f1f3f5f1fff",
  "ffffbfdf9fffffff3f713f7ff5df7ff55fb7f11133d115337b7b3351f1bbd9d9ffffffff55ffffffffb755",
  "f3g12/3b5ff1ffffff775f55ffffff337733775555777555g108/66ff546fc55c76fe5c6f4554g12/e7f5f",
  "fffffff6646f766445f6fff546e4f54g18/77755dfe545f66cc5426f7222ecf1436494c27f340bfd999fff",
  "ffff757g14/2f410f6f5f00ff5f55ffffff264f00ffffffaee98876f544664544f7f55f6fff4c76fcfc6ff",
  "66eg13/7f5ffffffff6ff4fe6fff4f6fff4c6fff4dffffffe6ff6effffff77f55ff7f44c6efc4cf7f66e33",
  "d1f5324848ffffffaac8bfffffffe244ffffffff2640f222f10fffffff3f5f11ffffff664f44ffffff2270",
  "10766444666444ffffffa2c014f64c4ca25f00efccdcffffffe267ffffffffa6f2fae6446faf5f00aa4f00",
  "g18/aae8f8f66446e6f4f426f1022af00476fcfc22f000aaf8faffffffe2f4ffffffff26f2f2a2f00f2fff",
  "002aff0fffffff22ff22ffffff2ff10076f4f466f444g108/2ff0f0aac88c33d95fa3e000bbd9f9ffffffe",
  "2d4ffffffffaec8fa62c84f2fdf8f2acf00fffffff2cf00g12/76c44ce6c444g108/a6fff232c044324a48",
  "ffffffbbd9d9fffffff2c4ffffffffaec8fa22514faf5f402a5f40ffffff324f40ffffffaae8c876ffc466",
  "4f44"]

/-- Packed bitset 22 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask22 : Nat := sunMask% [
  "a6f0f0fbd9fdb258f8a248f0aac9f8ffffffe2f4ffffffffa662faff4fffef5ff4be4ff0ffffffe64ff4ff",
  "ffffa268f0f645f4e66ff726f80f33d91ff3684f33595faac89g20/668ff22680fff5f0ffa4f0fffffff22",
  "6f2ffffffff268ff764c4f664c4ff6f50ffad88cf2484cf24108fac898fffffff355fffffffff640f2f240",
  "0fff5f11fb5f13fffffffaef88fffffff36802f64464f74444f6f464f2f02432786f325024aadfbfffffff",
  "e2f4ffffffff7754f722502f2f5f20g12/325f20ffffff227020fedcec67f46566f00022c004ffffff2240",
  "00aaf89cffffffe244ffffffff2f40f222401f2f7f002f4f28ffffff224f80ffffff2f622276f545664445",
  "f6f454f2f014g13/ec89g20/654f6f2501fff5f34fa4f1ffffffff64f9ffffffff26016f64454f64454fff",
  "fff3fc80432f848664444aac898fffffff644ffffffff2648f222400f2f5f4faacf8affffff225f80fffff",
  "f226000ffffff66464467f4c423d0843348d86745c4fbe8b8ffffffef44ffffffff2744f22340ff2f5f812",
  "b4f90ffffff234f80ffffff3f71917744c46744c437fbf1ffffff3248f82240ffafc8fcffffffe244fffff",
  "fff7644f6aac8ff6f5ff1aacffeffffff224ff0ffffff22f0f0764cf46f44f426f50126c405364c49ff551",
  "1aeccd9ffffffe654ffffffff2644f326442f3f5f1f2e5f01ffffff274f81g13/64445ffffff26f6e32fcf",
  "b53f4cc93355b3facf9dffffffe344ffffffff2644f322febf6f5fc52a4fa1ffffff2f5f81ffffff226481",
  "764fd5fffffffff11f3fd13f3f597f3f591fffd99fffffffff77ffffffff7f59ff3f511f7f5f1f3f5f1fff",
  "ffffbfdf9fffffff3f713f7ff5df7ff55f37f11133d115337b7b3351f1bbd9d9ffffffff55ffffffff3755",
  "f3g12/3b5ff1ffffff775f55ffffff337733775555777555g108/66ff546fc55c76fe5c6f4554g12/e7f5f",
  "fffffff6646f766445f6fff546e4f54g18/77755d76545f66cc5426f72226cf1436494c27f340bfd999fff",
  "ffff757g14/2f410f6f5f00ff5f55ffffff264f00ffffffaee98876f54466454477f55f6fff4c76fcfc6ff",
  "66eg13/7f5ffffffff6ff4fe67ff4f6fff4c6fff4dffffff66ff6effffff77f55f77f44c66fc4cf7f66e33",
  "d1f5324848ffffffaac8bfffffffe244ffffffff2640f222f10fffffff3f5f11ffffff664f44ffffff2270",
  "10766444666444ffffffa2c014f64c4ca25f00efccdcffffffe267ffffffffa6f2fae6446faf5f00aa4f00",
  "g18/aae8f8f66446e6f4f426f10222f00476fcfc22f000aaf8faffffffe2f4ffffffff26f2f222f00f2fff",
  "002aff0fffffff22ff22ffffff2ff10076f4f466f444g108/2ff0f0aac88c33d95f23e000bbd9f9ffffffe",
  "2d4ffffffffaec8fa62c84f2fdf8f2acf00fffffff2cf00g12/76c44c66c444g108/26fff232c044324a48",
  "ffffffbbd9d9fffffff244ffffffffaec8fa22514f2f5f402a5f40ffffff324f40ffffffaae8c876ffc466",
  "4f44"]

/-- Packed bitset 23 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask23 : Nat := sunMask% [
  "bff1fffbf9fff75ffffbffffaacg10/bfdffffffffaf6g15/bedg11/4g23/7g115/effafbfffffd6ff3ffe",
  "ffefbfffffffff3fdg17/16fffff7ffbg11/ag14/6g10/7fffff5fffef9g26/eefdg10/55f77e51ffff5g1",
  "5/7efff5ffffff3f7ff9ffffff7ff5ff7ff3abg13/bff83bbfbfffffffff74dg11/5f773673g19/3f5f97g",
  "18/774fc7g127/7f7d7bffbfffffffff77g11/7fffffffff3f7f5g13/7f7fd5ffffff7f7f7fffffff777fd",
  "5g216/7ff5fff7f55f7fcg10/ecfffffffffeeddg14/6e456f7f5f5f7f7ff7ffffff6f7fe7g24/2fffebff",
  "efbffffffffbffb3ffcffdffffffebg10/2f4ff3ebffbfffffff3a7ffbg18/bfff8dg16/dfffff7f3f5f7f",
  "ffffdg15/7g39/bfdfdfffffff3f7g13/dffffddffffddffffffffbf9f3g24/bfddf3g13/bfff9ffffffff",
  "dfddffffffbfff3bfffffffff5d5g112/dfffff5fffff5dg37/6ff7ffffffffefff5g23/dg10/dd2ff7abf",
  "eff7ff7cb6dfffbefffdbfffffffff75g15/6fc3af6f5f6g13/aeefadffffffbg11/7767f5g10/ef7ffdfd",
  "g19/7fdffffffff6ff5ff6fffff6fffcg13/efffeg22/dcdfff7fff7f7ffbbfbfbffffffeeg10/eag10/af",
  "fff3e2g10/bffff3ffffffeefff7g19/6fff7ffffffffe1fff75dfdfffff7g27/3fffecdffff5ffffe5ff5",
  "g20/effdfffffff6fff5afffffffff1ffffdfffff9bfaffbffffffffeg11/7ff3ffeff53g19/2fffbfffff",
  "ff3fff1g128/ee98fffd9dffff98bbfdbfdffffffeeddg10/c9fbeec9efafdf8faedff9fffffffedf8dg21",
  "/dg122/77ff5dffffffffdffdfffffff7ddg10/ddfff75dffff5f5f7f5ffdffffff7fdfddg10/ddffffff7",
  "77fff"]

/-- Packed bitset 24 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask24 : Nat := sunMask% [
  "fffdfffffdffffdffffbffffaag11/bfdffffffffefeg15/bfdg11/dg150/d6ff3ffeg14/3fdg18/efffff",
  "fffbg26/6g16/5g32/effdg13/7g41/bg12/7fffbbg19/bg25/7f7ffefbg19/bg156/7f7f7g13/77g11/7g",
  "41/7f7g229/7ff5fff7f77f7fcg10/eg30/dfffffffff7ffff7ffffffeg29/7fffffffefbg11/b3fffffdf",
  "fffffeg11/6f5ff3efffbfffffff7efffbg22/ag23/7f7f7f7g75/7g18/dfffffdg13/3g26/dff3g26/dg1",
  "45/7fffff7g96/bfefffff7cf6dffffeg15/5g15/efcfeg19/afeg138/7fffff7fffbfffbffffffeeg10/e",
  "ag15/7eg16/7ffffffeeg36/edfff75g52/edg23/eg15/efffffffffbg11/bfeg23/7ff7ffefffbg19/eg1",
  "5/bg128/eefefffddffffffeg13/eeddg27/edffdffffffffdg151/7dg11/dfffffff7ddg16/ddg10/dffd",
  "g23/dg12/"]

/-- Packed bitset 25 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask25 : Nat := sunMask% [
  "g24/eg207/6ff7ffeg34/bffffff7ffbg11/ag14/7g16/7fffff9g26/eg14/5f7fff9g32/3ffffbg15/bfb",
  "g21/bg23/7f7ffffbg19/bfffbg152/7f7f7g13/7g22/7fff7g25/7fff7g229/7ff5fffff57f7g47/7fff7",
  "f7g11/efffeg47/bbfffffdffffffeg21/bffffffffefffbg147/dg17/dfbg27/dfbg36/bfffbbg233/bff",
  "fffffffbedffffeffffbg32/efffeg13/afffefffffffbg27/ef7g24/7g13/dffffffff6fffeg13/eg32/7",
  "fffff7fffbfbfbfffffffeg11/ag15/3g17/7g49/7g37/bfffffdg50/efffffffff3g10/dbfeg11/eg14/7",
  "fffffdbg19/efffbfffffff7fff3g130/dg11/dg17/dg17/dg13/dg156/77ff7dg11/dfffffffffdg11/df",
  "ffffdffffff7f7ffffdg23/dg12/"]

/-- Packed bitset 26 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask26 : Nat := sunMask% [
  "fff5fffffdg14/eeg13/dffffffffef6g17/dg11/4g142/bfffffffd6ff3ffeffeg11/7fdg27/bg26/7g49",
  "/effdg10/57f7ffdg26/7ffffffbf7ffbg15/7eg33/eg41/7ff7g151/7f7d7g13/77g11/7g29/7fd5fffff",
  "fff7f7g232/5fff7f55fffcg10/eg30/dg11/7ff7ffffffef7ff7g24/efffefffffbg25/eg11/affffffff",
  "fbfffffffbafffbg18/bfffdg124/ddffffddffffffffbfdf3g24/bfdff3g13/bfff9ffffffffdfddg244/",
  "abfffffff7cf6dffffeg33/dfbg19/afffadffffffbg128/7fffff7ffbbfffbffffffeeg10/eag10/affff",
  "7g17/3fffffffefff7g37/7ddfdfffff7g32/ddfffffffffe5ff5g20/effdg12/efffffffff9ffffdfffff",
  "dbfeg11/eg14/7ffffffbg19/eg15/dg130/d9g10/ddbg15/dg31/dg10/9dg148/5dg11/dfffffff7ddg10",
  "/dfffffddg10/5ffdg22/ddg12/"]

/-- Packed bitset 27 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask27 : Nat := sunMask% [
  "g50/6g29/cg142/bfbfffffd6ff7ffeffeg13/dg17/dfffffffffbg26/7g16/7g32/eeg12/57f7fff9g32/",
  "3f7ffbg15/bfbg21/bfffffffff76g19/bg194/77g11/7g32/dg240/7ff7ffffffff7fcg11/dfffffffffe",
  "fddg16/ddg20/efffeg54/dffffffeg11/bfffffffffbfffffffbag22/bfffbdg123/dg17/9fbg24/bffff",
  "bg26/dffdffffffbfffbbg228/2ff7fbffffffffcb6dfffbefffdbg28/dbg20/afffedffffffbg27/ef7g6",
  "5/eg38/7ffbbfbfbffffffeeg10/eag10/bffff3g12/bffff7ffffffeeg42/ddfdfffff7g27/bffffddg10",
  "/5ff5g20/effdg12/efffffffff3g10/9bfeffbffffffffeg21/bg19/eg11/7fff3g349/77ff7dffffffff",
  "dffdfffffff7ddg10/dfffffddffffffff7f5ffdffffffffdffdg11/dg12/"]

/-- Packed bitset 28 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask28 : Nat := sunMask% [
  "g36/eg13/eg17/efffffffffefcg144/9fdf7ff6dfff36ffefbg23/3fbf7f17fffff7ffbfffbfffffffaff",
  "eg11/7bg11/dfff7fefff9feg12/ag11/eeg12/55f73ff1ff7f5ff6g24/3f7ffbffffff7ff5fffff9fag21",
  "/bfcfffffff74dg10/61f23777bfff7ff0g12/bfdfbg20/7ffeffff5g22/dbg22/ddfff7f57ffffff5g14/",
  "dfbfffffffff7f3fffffffff77f5g20/cdeeeedffcfffffff64dg10/4ffaffffff6f5f7g14/effeg19/764",
  "ffcfffffefffbaebffbf8ffcdeefffffdffffffffddg10/effeffd9ffafffafafefffffffffbfcfeffffff",
  "fbfffbdg24/bbfff9ffefffag25/cffebfdfffefdffdabcffeffffffabcfffffffffbg13/efff3ff7ffffe",
  "56f3fcg11/dfffffffffefddffffffffbfcdff3f55ff3fdf7fbg11/afcfeg30/bg16/bbfffffdffffffeg1",
  "1/bfffffffffbfffffffeeg10/afffag136/dfffffffdffffffffd9fbg24/bffdfbg12/bg13/dfffffffff",
  "bfffbbfffffffffdfdg216/2ff7fbffefffffcbfdfff3f3g30/3f51ffefdg15/ag11/bfeffdffffff7765f",
  "5g12/7g24/7fdg11/dff7fffff6fffed6ffffdffffffeg32/7fefff7f7b3fbeaffffffeeg10/eaefffffff",
  "ffbfe3f2b7fbffffffffbffff7ffffffeeffeg20/6efe6g14/cffcffdff6ffdffcg21/bfaffddffff5ff0f",
  "f6ff0g20/eff8fffffffefff6fffffffbf53ff7fffffff9bffffbg23/3fffff53g20/bffbg11/3g128/bfb",
  "g11/7fbbffbfffffffff7g13/bfb77ff7f3fffff3bfff3fffffffbg23/7f7f7g115/7f77f77ff7dfffffff",
  "fdffdffffffffddg10/ddfff75dffff5f7d7f5ffdffffffffdg14/dffffff775ffd"]

/-- Packed bitset 29 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask29 : Nat := sunMask% [
  "g78/eg150/7ff6ffffbg35/bffffff7ffbg11/ag14/7g16/7fffff9g26/eeg13/5f7fff9fffffff6g24/3f",
  "fffbffffff7ffdfffffbfag21/bfeg21/3f2ffffbffffff2g12/bg27/effff5g23/bg23/dg13/5g41/7g29",
  "/dfffffff7g64/77fffffffffeg15/deeg29/efff9ffffffafeg27/bg121/7ff7fffff57f7g23/effdg24/",
  "7g13/eg51/bbfffffdffffffeg21/bffffffffeg151/dg17/9fbg27/dfbg36/bfffbbfffffffffdfdg216/",
  "2ff7fbfffffffffbfffff3fbg54/ag11/bg11/77fff5g12/7g24/7fdg24/eg13/eg32/7fefff7fff3fbfaf",
  "ffffffeg11/ag15/2g17/7g31/6fff7g51/bfffffdg57/bff3ff7fffffff9bffffbg23/7fffffdbg20/bg1",
  "4/3g349/77ff7g22/dg11/dfffffdffffff7d7ffffdg23/dffffff77ffff"]

/-- Packed bitset 30 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask30 : Nat := sunMask% [
  "g50/eg174/bfff7ff6fffffeffefbg29/dfffffffffbg11/affeg11/7g49/eeg12/55f73ff9fffffff6g24",
  "/3f7ffbffffff7ff5fffff9fag21/bfcfffffff74dg10/7df6377fbffffff0g40/effff5g22/dg23/ddfff",
  "7fffffffff5g14/dfbfffffffff7f3fffffffff77g25/eeffffcfffffff77g11/7ffeg48/7f7ffffffffef",
  "ffffebffff8fffffeg26/effeffdg21/bfcfffffffffbg125/3ff7fffff57f3fcg11/dfffffffffefddg14",
  "/3f5dffffffffbg11/afefeg30/bg23/dffffffeg21/bffffffffeg10/bfffbg136/dfffffffdfffffffff",
  "9fbg27/dg28/dfffffffffbfffbbfffffffffdg218/2ff7g10/cbfffff3g34/59g20/ag23/7f65g39/7fdg",
  "25/dg47/efff7f7f3fbfffffffffeg11/ag15/6f7g15/7g50/dffdfffff6g29/effddfffffff0ff7ff0g20",
  "/effag21/53g10/9bffffbg30/bg23/bg11/3g349/77ff7dffffffffdffdffffffffddg10/ddfff75dffff",
  "fffd7f5ffdffffffffdg21/7f7fff"]

/-- Packed bitset 31 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask31 : Nat := sunMask% [
  "g36/eg195/effffbfffefbg27/7fbfffffffffbfffbfffffffbg14/7bg36/ag11/eeg16/3ffbfffffff6g2",
  "4/3f7ffbffffff7ff7g113/7g51/7fffffffff7g38/77g26/effffefffffff76g63/7f7ffffffffeg11/ef",
  "feffeg42/ag11/bfefffffffffbg29/bbfffbffefffag29/bg11/bbeffeffffffbbg10/bg17/3ff7ffffe7",
  "ffbfeg21/eg17/3g11/bg11/efeg32/bg16/bbg12/eg21/bg19/ag160/bg66/bfffbbg228/aff7ffffefff",
  "ffebfffff3g35/bg20/eg25/77g39/7g75/efff7f7fffbefffffffeg11/efeg32/7g53/efffff6fffffeg3",
  "5/2ff6ff2g20/effbg21/73g10/bbg35/bg20/bg14/bg130/bg13/bfffbg38/bbfffbfffffffbg202/7f7g",
  "33/7f7fff"]

/-- Packed bitset 32 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask32 : Nat := sunMask% [
  "eff2f3fffdfdfffffffaf8f9bbfff9g18/a66ffbg12/bfdff9fffffff6cff5ffffffaa6ff9ffffffee6ff7",
  "7g12/36b7ffbf9fffedg22/66ffffff9bffffffffa5f6g20/bfdff77ddff66cd6ffffffffbf8fff3f84ff2",
  "ff0ffaf8fffffffff7fdfffffffff6f2fffff51ffffffffbff9ffffffffaff8ffffffffbfc5ffffdfff7f4",
  "cg13/3278fff2f4f7g12/eafdfffffffff757f73751g20/badff7ffffff2a7cfbffdfff7ff5fffffffff7c",
  "c4ffffffff7f75deffcfdffffffe74cg14/77777g11/6dg18/efeeff77f55d764cfdfff6f7f3fcg15/edcg",
  "21/edefff7555ffffffffaff9ffffffff6cf9ffffffffe645ff7555ff77555g12/33fafbf7fcf5effaf9ff",
  "fffff77cffffffff2f7ffbg12/bffffbffffffe7fff5g18/777ffdg216/7ff7f367cc4537ccf9ffffffaed",
  "cffffffffe65cg14/3f55ffffffff3e7f01ffffffa7eff5g13/75557ffffffeffffbafffbdffffc9g18/eg",
  "11/aeffffbfffbfffffffaaffadffffffbfff9dffffffaaffd9ffffddg117/7f7f7dd5dfffffff3f1f1bbd",
  "9fdg18/b757f3g12/bbdff9ffffffffdf5dffffffbb777bf75555f7f555g216/6ff7ffafcf9f37cd4fffff",
  "cfbfddg28/559fffffffff5f5fffffffa7ff0fffffffeeeddf77f55f66454g11/cdfffefdfff6g29/eg45/",
  "7f7fffefecdfffeff33d9f532caf9ffffffeefeffffffffeaecffffffff2742f3g12/3f5ff1ffffffe6cff",
  "5ffffff2a7ff9777fff66f4f5g13/7ddfdf3fff5fffdg20/b7f3fff7d5ffffffffbfdff5g18/bbfdfdffff",
  "f7f7fff76ff3ff6ff80f7ffcfffff10faff8ffffffffeffcg11/2ffbfff1g19/efff6fffffff6fff5f7ff7",
  "g116/7ff3fbg13/bfddbbbfff9fffffff3fdg11/bfb77f95fffffff3bff71g10/5g13/77f55df7f757g120",
  "/72ff6ffffffffbfbfffffffff2eeffffffffeeeaff77737fffffff6f7f6ffffffff2ef6fffffffeaeefff",
  "fffffe66f6f"]

/-- Packed bitset 33 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask33 : Nat := sunMask% [
  "eff7g44/e66g17/dg11/cg11/6g130/bfffffffd6ff3ffeffefbfffffffff7fdfffffffff7f3fffff57fff",
  "fffffbg26/7g25/b2fbfff7f5f7g12/eefdfffffffff757f7bf5g21/bffff7ffffffbf7ffbg19/7edg27/7",
  "4dg16/777g170/3fbfbf7fff5fffbfbfffffff77g11/7g15/bffffbg11/5g243/7g10/cffdfffffffeg10/",
  "e65dg16/55g10/7f55ffffffefeff5g24/effffbffffbg25/eg11/aeffffffffbfffffffbaffag19/bfffd",
  "9g123/7fffffddffffffffbf1f5bbfbfdg18/bf5ff3g13/bfff9ffffffffdf5dg248/efbfb7ef6fffffefb",
  "g33/bg19/afff2fffffffffeg25/cffffffdg97/3f9ffbafff9g18/eag10/aff3f7g12/bffff1fffffffef",
  "ff7g37/7ddfdfffff5g27/bffffd5g10/dff5g23/dg12/effbffffff0ffffdfffff1afeg11/eg14/3ffbff",
  "f3g19/efff6g11/5g126/bg15/ddffffff9fffffff7fdg17/97g12/dg10/5g146/7ff7g20/7g18/7f7ffff",
  "fffff7f7g11/7g25/"]

/-- Packed bitset 34 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask34 : Nat := sunMask% [
  "eff7g44/efeg29/cg142/bf9fff7fd6ff7ff7ffefbg11/dg11/3fffffdfffffffffbg11/affeg11/7g10/7",
  "eg37/eeg12/57f73f79g21/efff7ffffff3f7ffbffffff7ff5fffffffff7edcg18/dfffffff74dg14/777g",
  "45/7f4g130/7fdf7effff9fffffff77dg10/7ffbg12/bffffbg11/5g18/7f7g219/7ff7ffffffff7fcffdf",
  "fffffffdfffffffffefddg14/7f5dg20/efeffdg24/effffbg30/eg11/afffffffffbfffffffaag10/bfff",
  "bfffffffbfffdg130/ddffffffffbf9fbffdbg20/bffffbg12/bbfff9ffffffffdfddffffffbffffbfffff",
  "ffffddg217/6ff7ffffffdf7fcd4fffffcfbfdg29/ddbg19/afff0g19/6f45g12/eg95/cg10/bffbffbfff",
  "fffffeg11/efefffffffffafe3f3g12/bffff7ffffffeffff7g18/eg19/ddfdf7fff7g27/3ffffddg10/df",
  "f5g36/effffffffd0g10/9bfaffbffffffffeg17/bfffbg19/efff6fffffff7fff5g140/bfddbfbfffdfff",
  "ffff7fdg11/bfb77f9ffffffff3bfff1g10/5g22/7g122/77ff7g38/77fffffffff7f7g13/7g21/7fff"]

/-- Packed bitset 35 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask35 : Nat := sunMask% [
  "g79/eeg10/aeg30/bg41/bg57/bfafffffafffaffbffafbg30/bffffffffbffbffffffffaffaffffffffbg",
  "29/efeg20/eeg41/eg10/eg41/eg11/efeg76/bg17/eg41/affbffffffffeefbg37/bbfafbfffeffeffbfb",
  "fffffffffeg26/bffffbg266/efffffffffeeg11/efeg38/efeg27/effffbffffbg25/eg21/bfffffffaaf",
  "fag19/affffbg139/bffffbffbg39/bfffbg260/efbfbfffffffffefbg53/afffafffffffeeeg36/eg89/e",
  "fffffbffbfeefbg18/efeg27/bffffbg18/affffbg78/bg24/bg16/effffffffaag11/bfag11/effeg14/b",
  "fffbg19/efffefffffffeg162/bg191/ag13/bfffffffffbeeg39/eefffffffffeaeg15/"]

/-- Packed bitset 36 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask36 : Nat := sunMask% [
  "eg79/eg41/ebg41/bg46/efeffffffffbfbfffffbeffffffffefbg39/bg11/affeg23/eg14/bfbfffbg16/",
  "eag16/bffbg20/bag10/affffbg36/eg11/eg53/eg42/eg53/eefbfffffffffeg28/bfbfbffffffeg41/bf",
  "fffbg257/bffffffbfeffbg36/bg11/bg11/afeg27/effffbg10/eg19/eg17/bfffbfffffffaag14/bffff",
  "fffaffffbg139/bffffbffbg38/bbfffbg18/bffffbg228/efffffafefbfbfefefffffeg55/afffaffffff",
  "feg11/efeg117/bffbffbffbfbg18/efeg27/bffffbffffffeg48/bg88/efffffeffbag11/bg13/eg17/bf",
  "ffbg19/efffefffffffeg144/bg17/bg19/bffffffffbbfffbg182/eg27/eg23/efefffffffffefefef"]

/-- Packed bitset 37 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask37 : Nat := sunMask% [
  "eff7f7g42/efeg44/7g12/2ffbff3ffb3fffebffff7f7ffffbg22/6fff3f7bbfffffbfff7f7g11/2g19/6f",
  "6feffffffffbfbeffbfbeff7f37bfefbg23/7f7f7fbbfffffb3fbff33fffffffaffeg11/33g31/7f727g12",
  "/eeg12/77f73f7bbfffffb3g12/beff2fffffff3f7f3bfeffff6ff7efffffffa3f7a7g12/effbbfffffffe",
  "7g15/737ffbffffff3g24/3fffb377ffef6fffeffff7f7f7f7g15/effbg35/b7ffffbffffffffeefbfffff",
  "ffff6f37f677f7ff77ffffffff3feff7bbfbfbffefffeg12/76g11/6g15/bbfffbg30/6f6fffffffff2fff",
  "f7bfeffbff6ff7fffffbffffffff6fffffffff6fefff3f7ffffffff3g12/afefffffffff3ffff7fffff76f",
  "6fffbffbffffffffbbfbfbfffbffaffbffffffffeeg16/bg11/aag10/abg10/bg17/2ff7f3ffffffbfeffb",
  "ff7fbbg12/eg11/ef67ff3f7fffffffbfbfffbfffffffafefbg15/7777ffffffaffffbffffffbfffefffff",
  "fffeg10/eg11/efffffbfffbfffffffeeg10/bfffafffffffbfffbbfeg118/bffbfbfbfbbffbfbfbfbfbfb",
  "bbfbfbg36/bbfffbg18/bfffbbg228/aff7ffafefbfffebeff7f36g33/7bffffffbfff7f7fffffffafff2f",
  "ffffffffeffff6f76fef67g12/6g26/7g32/7ffffffffeg17/7f76g13/b3f3f7bbebefffffffeafbbfffff",
  "ffeeefffffffffeff7f7g12/bfff33ffffffeeg10/bfff33fffffffff7g21/37fb3g13/b7g12/7fff7ffff",
  "ffffb3ff7g26/bff777ffff7ff3ffff37bf337fffffff3f333bbfbfbg24/b7ffbg19/bbff3fffffff3fffb",
  "f77f7g135/3f7fbg13/7g16/77fbffffffff3bff73fffffffbff7g13/77f77g152/eefffffffffefeffff7",
  "7ffffffff76f7ff7g10/7fffffffffefffffffff6f7fef"]

/-- Packed bitset 38 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask38 : Nat := sunMask% [
  "eff7g219/bfbffffffeff7ff7ffefbg39/bg11/affeg11/7g49/eeg16/3f7bfffffff7g13/eg10/3f7ffbf",
  "fffff6ff7fffffffff3f7ag16/bfffffffff7g16/37ffbffffff3g36/7fffeffff7g60/b7g16/bffffffff",
  "f7f3fffffffff77g26/eg12/77g27/bffffbg30/7f7g219/3ff7ffffffffbfeg21/eg17/3f7fffffffffbg",
  "11/afeg32/bg10/eg19/eg21/bfffffffeeg10/bfffbg154/bfbfffbg38/bffffbg18/bfffbbg228/aff7f",
  "fffefffffebeff7f3eg33/7bffffffbg13/afff2fffffffffefffffffffef67g117/3f3f7bbfbffffffffe",
  "eg10/eeeg27/bffff7ffffffeeg47/7fff7g41/7ff7g39/bffffffff73g10/bbfbffbg26/bfffbg19/bfff",
  "3fffffff3fffbg140/bfffbg13/7g16/77fbffffffff3bfff3fffffffbff7g188/77fffffffff7f7g13/7g",
  "19/7f7fff"]

/-- Packed bitset 39 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask39 : Nat := sunMask% [
  "eg121/eg39/bfffbg23/eg41/effffbfffefbg27/7fbfffffffffbfffbfffffffaffeg11/7bg48/eeg16/3",
  "ffbfffffff7g36/7ff7g175/7g16/bfffffffff7g11/77g26/eg13/6g27/bg35/7f7g14/7bffffbffeg17/",
  "7g15/3f7g21/afefffffffff3g29/bbfffbffffffag11/eeg16/bg23/ebg10/bg17/7ff7ffffffffbfeg21",
  "/eg17/3f7fffffffffbg11/efeg39/bfffeg19/eg17/bfffbg19/bfffag143/bg12/bfffbg38/bffffbg18",
  "/bfffbbg228/eff7ffffefffffebeffff3eg33/7bg20/efffag21/7g40/7g41/eg39/7bffbffffffffeg11",
  "/efeg27/bffff7ffffffeg49/7ff7g13/b7g26/3g29/bg22/3g10/bbffffbg30/bg23/bg154/7fbg30/77g",
  "10/3bfff3fffffffbg201/77f7ff7g32/7fff"]

/-- Packed bitset 40 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask40 : Nat := sunMask% [
  "eff7f7g102/6ffbff3fff3fffebffffff7ffffbg26/bffbbfffffffff7f7g31/6fffeffffffffbfffffbfb",
  "efffff7ffefbg27/7ffbffffffffbffbffffffffaffeg11/3g34/727g12/eeg16/3ffbbg19/beff2ffffff",
  "f3f7f3bg18/b3g16/effbffffffffe7g16/3g35/bffffb77ffff6g12/7g17/effbg41/bffffffffeefbfff",
  "ffffff6f7ff6fff7ff77g26/eg12/77g27/bbfffbg30/6f7g219/7ffff3ffffffbfeffbg18/eg17/3f7fff",
  "ffffffbfffbfffffffafeg17/7f77ffffffeffffbffffffbfffeg19/eg17/bfffbg23/bfffffffbfffbbfe",
  "g121/bfbg13/bfbfbbbfbfbg36/bbfffbg18/bfffbbg228/efffffafefbfffefefffffeg55/afffag14/ef",
  "fffefeg82/eg17/7f7eg13/bfffffbffbg20/efeg27/bfff33ffffffeg11/bfff3bfffffffff7g21/bfff7",
  "g31/7g52/7ffff77fff3g10/3bffffbg26/bfffbg23/3g11/bffff7g135/bfffbg30/77g10/3bff7bfffff",
  "ffbff7g13/77f77g152/eeg16/77fffffffffeg15/7fffffffffefffffffffef7fff"]

/-- Packed bitset 41 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask41 : Nat := sunMask% [
  "eff7g91/7g12/7fffff3fff7fffefffff7g33/bfffbfffffbfff7f7g50/bffeffffffffeg32/bffffffffb",
  "ff33fffffffaffeg11/33g66/bffbbfffffb3g12/beff3g31/a7g16/effbfffffffff7g16/bg35/7ffff7g",
  "37/effbg41/bffffffffeefbfffffffff6ff7g18/3fffffbffbfbffffffeg13/7g27/bg47/2fffffbfeffb",
  "ff6ff7g14/7g15/bg10/bg12/afefffffffff3ffff7g24/bbfbfbfffbffag29/bg11/eeg10/ebg10/bg17/",
  "6g11/bfefffff7g33/bg11/bg11/afeg27/eg11/bfffeg37/bg27/ag143/bffbfbfbfffffbfbfbg38/bbff",
  "fbg18/bfffbbg228/eff7ffefffffffeffffff7eg45/7f7fffffffefffag62/7g32/7ffffffffeg34/bfff",
  "ffbffbffffffffeffbbg37/bfff33ffffffeg11/bfff33g32/7ff7g13/bg26/b3g29/bg18/7fff3g10/bbf",
  "fffbg26/bfffbg20/bff3g156/bg42/7bff7bfffffffbg201/7eg15/7fffffffffeg15/"]

/-- Packed bitset 42 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask42 : Nat := sunMask% [
  "fafaa9fbd8f9g13/efccdfee889ffc889fffccdfeeabbffc889ffefaffaeafbfffffffaca8dfaf9fffecf8",
  "ffedfddfac899ffffff99e8f9ffffff98ec9dfffffffdfe89f8ef8f9ffa8bfeeeff9de889ffffffbaebabf",
  "fffff9aef8fdaf9c9ffffffdefdcd98f89999fa8f89d8f9ffffffaaffafcefccdffd8898fd8898ff889aff",
  "fbbcfdccdffffafaafaafffffff88da8dffffffabffafcfdccd88fc99cffecdffdffdffffffcfcdcdcfefc",
  "fffccfddfdddffffecdffffffcfcfedefefefefeeefffffffcffecdffffffefcfcfcfdeddg12/ddddfdfff",
  "fffcccccdcdeccdfdddddffffffcffccdeeeeffefefefefefefeeeeefffffffcceecdfffdcdcccfffddddd",
  "ddeccddaafafba9caf9ffffff88cefdddfffdfcdaf9f8caf98ffafdaeeafb8fcaf9afefffaaeafbffffffc",
  "8cbffcafbf9ffffffccfefdf8caf989fa8g13/89ef8defeeefffe8f9abfaab8ffa89efeeff8df889afefaf",
  "efeeefffffff89ea8dcbf98999ef8fffffffcfe89998ff899ffff9fffffff8ef8dddefcffcef8f98ff899f",
  "ff89beefbb9dff89bfefafbeefabffffff9fefcddfff999fef8fddffcdfceffdfafeabg15/eaffefeeffef",
  "aabfffaabfffaabfffebbfffaafffffaffafaabfffffffafafffaffabfeffaffefeeffafabb89fadd89e8f",
  "9g12/ccecdffffffff8c899cffcffffffff8dc89bbfffbfaaeabbffffffaaeabfcaf9bf88cf9fcddcdd8ac",
  "899aaffab89f9f9ffffff8ffdfdfdffcdfcf98988fb89fff989fefbbbcdf999afffafaafbaffffffffcffc",
  "dcbf9d9c9ff9fcffdcffff999ffffddffddfdffffffdfdfdddffddfffffffdffddddffdg10/dddg19/dfdf",
  "dddffddddfffdfffffffdfdddfffffffa9caf9ffffffa8cecdeceefdfccbc9a8cad9affac9eeeafbafcbd9",
  "ffffffeaeaebffffffacfacdeafbc9a8cfcfecdecda8cad988ff8f89caf9ffffffa8ce9dfceecfffca898c",
  "fa898fffc9aeeabbfdca99afffbfaaeaebffffff88daadcfff8988cf8fdddfdf88ea99a9ff8989fff9ffff",
  "ff89ff8dcdffcdfdff89c9ff8b8fff89afffbfadff89afffafefffefffffffabffafcbff8fafffafcdffed",
  "89ffd988fa89f9c8f9ffffff88cc8dccfcdffcc889ffffff8ff88baeeabbffffffbfffbfafeaafffffff88",
  "da8fcaf989f8cf8fdddfdd88c899f8fa89f9d9f9fffffffcdc8dfffffffcd88dfcd889fff889fefafbfddc",
  "8dg19/9db9dfaf98ffffffffcdecdf8df99f8fb8989ccf9ffffffaaeeaffffffffcc889ffffff8ff889afe",
  "abbaffaabffefafaaeaebffffff88ca8deaf98988cf8fecdccdg24/88cf8dfceccffcf88dffffff8ff88da",
  "feabf8dc88fefefafaaeaafffffff99db9dffffffc8ef8fccdccdaaeabf88faf9g12/88cd8dffeccdfffff",
  "faaeafb8ff889aefabb8dc889afffafaaefabffffffc8ca8dfbfbbbcccfcfccdfcf99d99fccfecd89c8f9f",
  "fffff88cc8dfffffffce8899af8898ffc89ffffff8dcc89afefafabffabffffffaeeaafcaf989a8cfcfccd",
  "eef88cad9ccfeeg13/88ccadccecedfccaa988c8a9bffaefaeeabbcdccedafefag13/9fcaafcaf9f988cff",
  "fcfdced88c8b98cfff98fcff9ffffff8ecffdfceffdfeeffb8ccff98ffff9aeefff9ddff9afefffaeeffbg",
  "12/defff99ccfffccdfff8ccff988fff989faf9ffffffafeefdcceefdfceafb9bfbf98ffaf9aeeafb8deaf",
  "9afffffbffbfbffffffaeeaffcafbf9ffffffcffefd88fafd"]

/-- Packed bitset 43 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask43 : Nat := sunMask% [
  "fafaa9fbd8f9g13/efccdfee889ffc889fffccdfeeabbffc889ffefaffaeafbfffffffaca8dfaf9fffacf8",
  "ffedfddfac899ffffff99e8f9ffffff98ec9dfffffffdfa89b8ef8f9ffa8bfeeeff9de889ffffffbaebabf",
  "fffff9aef8fdaf9c9ffffffdefdcd98f89999fa8f89d8f9ffffffaaffafcefccdffd8898fd8898ff889aff",
  "fbbcfdccdffffafaafaafffffff88da8dffffffabffafcfdccd88fc99cffecdffdffdffffffcfcdcdcfefc",
  "fffccfddfdddffffecdffffffcfcfedefefefefeeefffffffcffecdffffffefcfcfcfdeddg12/ddddfdfff",
  "fffcccccdcdeccdfdddddffffffcffccdeeeeffefefefefefefeeeeefffffffcceecdfffdcdcccfffddddd",
  "ddeccddaafafba9caf9ffffff88cefdddfffdfcdaf9f8caf98ffafdaeeafb8fcaf9afefffaaeafbffffff8",
  "8cbffcafbf9ffffffccfefdf8caf989fa8g13/89ef8defeeefffe8f9abfaab8ffa89efeeff8df889afefaf",
  "efeeefffffff89ea8dcbf98999ef8fffffff8fe89998ff899ffff9fffffff8ef8dddefcffcef8f98ff899f",
  "ff89beefbb9dff89bfefafbaefabffffff9fefcddfff999fef8fddffcdfceffdfafaabg15/eaffefeeffef",
  "aabfffaabfffaabfffebbfffaafffffaffafaabfffffffafafffaffabfaffaffefeeffafabb89fadd89e8f",
  "9g12/ccecdffffffff8c899cffcffffffff8dc89bbfffbfaaeabbffffffaaeabfcaf9bf88cf9fcddcdd8ac",
  "899aaffab89f9f9ffffff8ffdfdfdffcdfcf98988fb89fff989fefbbb8df999afffafaafbaffffffffcffc",
  "dcbf9d989ff9fcffdcffff999ffffddffddfdffffffdfdfdddffddfffffffdffddddffdg10/dddg19/dfdf",
  "dddffddddfffdfffffffdfdddfffffffa9caf9ffffffa8cecdeceefdfccbc9a8cad9affac9aeeafbafcbd9",
  "ffffffaaeaebffffffa8facdeafbc9a8cfcfecdecda8cad988ff8f89caf9ffffffa8ce9dfceecfffca8988",
  "fa898fffc9aeeabbfdca99afffbfaaeaebffffff88daadcfff8988cf8fdddfdf88ea99a9ff8989fff9ffff",
  "ff89ff8dcdffcdfdff8989ff8b8fff89afffbfadff89afffafefffefffffffabffafcbff8fafffafcdffed",
  "89ffd988fa89f9c8f9ffffff88cc8dccfcdffcc889ffffff8ff88baeeabbffffffbfffbfafeaafffffff88",
  "da8fcaf989f8cf8fdddfdd88c899f8fa89f9d9f9fffffff8dc8dfffffffcd88df8d889fff889fefafbfddc",
  "8dg19/9db9dfaf98ffffffffcdecdf8df99f8fb8989c8f9ffffffaaeeaffffffffcc889ffffff8ff889afe",
  "abbaffaabbfefafaaeaebffffff88ca8deaf98988cf8fecdccdg24/88cf8dfceccffcf88dffffff8ff88da",
  "feabf8dc88fafefafaaeaafffffff99db9dffffff88ef8fccdccdaaeabf88faf9g12/88cd8dffeccdfffff",
  "faaeafb8ff889aefabb8dc889afffafaaefabffffff88ca8dfbfbbbcccfcfccdfcf99d99fccfecd89c8f9f",
  "fffff88cc8dfffffffce8899af8898ffc89ffffff8dcc89afefafabffabffffffaaeaafcaf989a8cfcfccd",
  "eef88cad9ccfeeg13/88ccadccecedfccaa988c8a9bffaefaeeabbcdccedafefag13/9fcaafcaf9f988cff",
  "fcfdced88c8b98cfff98fcff9ffffff8ecffdfceffdfeeffb8ccff98ffff9aeefff9ddff9afefffaeeffbg",
  "12/defff99ccfffccdfff8ccff988fff989faf9ffffffafeefdcceefdfceafb9bfbf98ffaf9aeeafb8deaf",
  "9afffffbffbfbffffffaaeaffcafbf9ffffffcffefd88fafd"]

/-- Packed bitset 44 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask44 : Nat := sunMask% [
  "feg26/efffffffffeeeffffffffefeg12/effafffbfffffffacfcdfffffffecfcfffffffffeg12/dfdg28/",
  "bg25/bg11/bfffdg13/dffdddffffbfddffcfddg11/effeg13/effeg14/effeefffffffefffefffffffecd",
  "fcg11/efffdg33/efffcg25/efefedefffeg25/efefffffffddg60/efefffffffffeg11/edefdg13/ddddd",
  "ffeeeg110/cdffcg19/efffefffffffabfeafffffffefefffffffffbfffafffffeffffffffbefafffffffb",
  "9efcfffffffffefffddffff9ffff9g12/ddg10/bbg10/bfffffbffffbbg19/efffffffffbfefffddffffff",
  "eg226/bg50/bfffffbffaffaffffffffeffeffffffffbg130/b9dff9fffffffefeffeffffdffffffeeeeff",
  "ffffffefeffbffcff9fffffffaffebffffffacffcdffffffffcfdfffdfddfaeeffffffffbffffdfffffffe",
  "fefffdffcg11/efffffffeeeefffdfeddafffffebg10/aaffedffffffa9ffdffffffffaeeg117/bg11/efe",
  "eg26/efebfffffffbfffffafffafffffffeeffeffffffffaefeg14/cffcff9fff9fffffffefeeg16/eafff",
  "fffffefefbfdffcdg22/9dg16/dffaffbfffffff99ddg44/bfffbg31/bddfdg32/effeg25/affeffafffef",
  "ffffefbaffeg20/aefeffffffffaeeffcg21/efffffdfffffffag11/afffbfbfffdfafffafafffbfffffff",
  "efcfcfffffffefcfcg11/bfcg35/bfffeg13/bfcdc9efffefbfffebffffffbfefefffffffafcfcfdfdffff",
  "fffffcg23/cg13/eeffffffffafeeffefecffag31/cfffdfddffffeefffcffffffdffbfffffffefffffdff",
  "fdffffffffeg10/efffffddff9fffffffefffbg19/cdfffffdfffffffffd8g22/dffffdg18/eeeeffedeef",
  "dg18/eeg23/bfeff"]

/-- Packed bitset 45 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask45 : Nat := sunMask% [
  "feg26/eg10/eeffffffffefeg15/bg11/ecfcffffffffecfcg53/bg25/bg15/dg13/dffddffffffffdffcf",
  "dg12/effeg16/eg26/efffeg61/efffcg27/effdg32/efffffffddg62/efffffffffeg11/eg17/dfddg224",
  "/dfffffdffffdg12/ddg54/eg15/ddg233/bg59/bffag11/eg140/9dffbfffffffeg17/eg15/bfffff9fff",
  "ffffafffbfffffffeg18/dffdg17/dfffffffefffffdg22/eeeefffffefdffffffebg10/abfffdfffffffb",
  "g131/bg11/eg29/effbg13/afffag20/affeg14/dffcffdfffdfffffffeffeg17/ag12/bfffffdg22/ddg3",
  "0/dbddg82/dg34/effeg43/beffeg73/bg11/efffbg13/afffbfffffffefcfcfffffffffcfcg49/bg19/ef",
  "f9ffffffbfffebffffffffefefffffffffefffdfdfffffffffdg23/dg14/eg52/dfffdfdg10/dfffffffff",
  "bfffffffefffffdfffdffffffffeg10/effffffdff9fffffffefffbg19/cdfffffdg10/cg27/dg19/eeeg2",
  "7/eg28/"]

/-- Packed bitset 46 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask46 : Nat := sunMask% [
  "feg36/efeffffffffefeg15/bfffbfffffffecfcdfffffffecfcg53/bg55/dffdfffffffffdffcfddg11/e",
  "ffeg13/effeg14/efffefffffffefffeg23/efffdg33/eg29/efffeg41/dg61/eg11/eg11/efefdg14/ddd",
  "dg115/ddffdg31/bbffbg38/bg11/9ffdg344/bg50/bffffffffaffag11/effffffffbg143/eg17/eeg11/",
  "effbfffffdfffffffafffbfffffffeffeg15/dfddg12/bg12/efffffdg22/eefeg14/ebg10/aag11/bg131",
  "/bg11/effeg29/bg17/eg20/aefeg14/cffcff9g11/efeg17/eag10/efbffffddg22/ddg16/dg13/dbddg8",
  "2/dg34/effeg25/effeffefffefffffffbeffeg20/aefeg13/cg21/eg13/bg15/bfffffdfffffffafffbff",
  "fffffefcfcfffffffffcfcg13/cg35/bfffeg15/ddc9ffffffbfffebffffffffefefffffffffcfcfdfdfff",
  "ffffffcg23/cg14/effffffffeg43/cfffdffdg117/dg22/dffffdg18/eeeeffeffffdg18/eeg28/"]

/-- Packed bitset 47 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask47 : Nat := sunMask% [
  "feg47/efeg15/eg11/ecfcdfffffffecfcfffffffffeg81/bg20/dddffffffddffdfddg11/effeg35/efff",
  "ffffefffeg11/dg53/eg29/edg40/ddg62/efffffffffeg11/eg20/dffffeg111/ddffcg65/eg20/dffcg1",
  "3/dfffffdffffdg68/eg11/efffddg233/bg50/bfffffbg17/eg140/bfffbfffffffefeg31/bffdff9ffff",
  "fffafffbfffffffeg12/dg21/bffffdfffffffefefffdg22/eefeffffffffafffffeg11/affffdfffffffd",
  "g131/bg11/efeg27/efebfffffffbfffffafffag38/dfffffdfffdfffffffefeg27/efefbfffffdg23/dg1",
  "9/ag10/d9dg82/ddg34/eg28/effeg14/bg36/aeg55/bfffffdfffffbfafffbfffffffefcfcfffffffffcf",
  "cg69/eff9ffffffbfffebffffffbfefefffffffffefefdg11/dg23/dg31/eg39/dffdffffeffffdfffffff",
  "ffbfffffffefffffdfffdg19/effffffdff9fffffffefffbg19/cdg123/"]

/-- Packed bitset 48 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask48 : Nat := sunMask% [
  "feg26/eg20/efeg15/ag11/acfcdfffffffecfcfffffffffeg12/dg30/bg37/bg20/dfdffffbfddffdfddg",
  "11/effeg31/efffefffffffefffefffffffecdfcg53/eg29/eg41/dg61/efeg21/efefdg15/dddfffeeg11",
  "0/cdffcg19/efffefffffffbbffbfffffffeg11/bfffffffffeg19/b9ffcg344/bg50/bfffffbg26/bg131",
  "/bg11/effffeffffdg18/efeffbffcff9fffffffafffbffffffacffcdffffffffcfdfffdfdffbeffffffff",
  "fbg12/efefffdffeg19/eefeffffffdfafffffeg11/aeffefffffffbdffdg128/bg11/efeeg28/ebffffff",
  "fbfffffefffeg38/dffcffdg11/efeg27/efefbffffcdg22/ddg19/effbfffffff9fdg45/bfffbg31/bfdf",
  "dg32/eg28/effeffag11/bg24/aeg51/bg15/bfbfffdfafffbfafffbfffffffefcfcfffffffefcfcg49/bg",
  "17/bfcdfbffffffbfffebffffffbfefffffffffbfefefdfdfffffffffcg23/eg23/efefffefedffeg35/df",
  "ddffffeg111/ddg22/dffffdg18/eeeeffefeffdg43/bffff"]

/-- Packed bitset 49 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask49 : Nat := sunMask% [
  "fefefffffag15/eg12/effbfffffffefag15/bfffbfffffffaeffffbfbfffeeg10/aeefbffffffbffbg12/",
  "bg15/efbfbffbfbffeffffffbfbg27/bfbg12/bfffbbfbfaafebg10/eaffeffefeffffffffeffbbbfffbfb",
  "fffffbefffefffffffeaffafffffffeaffag20/bg22/efffefefffeg25/efffeg19/efffefffffffeg35/e",
  "ffeffeffeg14/eg11/eg23/efeg10/eg12/eeffeafffbg12/abg17/aeffbafffffaeeffbfffffbffffffba",
  "g10/eaeffffffffbg13/aeffbfbfaag13/bbffafeffeefffffffabfabbfffbfbefefffaffbabg10/eg14/b",
  "ffbbbbeg11/eg115/eg17/effffeeg10/abbfffbfbffffbbg13/bffabfffffffbg28/effeffefeeg14/eef",
  "efffffffffeeeg14/eg11/eg11/eeefffffffffeeefffffffffeeffffeaffababfbg26/eefffffffbfbfef",
  "bbbfffbbfffffffaaffag19/ebg130/ebeaffffffffaafeffeffeffffffffaaeafbaffbfbefeefbg12/eaf",
  "ffbffffffaeffefffffffefefffffffffaafafbffffffag11/aefefffefeefffffffaefabfafffffaefabf",
  "fffbbfffffffeeg10/aeffefffffbfafefffffffffaeeabg109/eafeeffbefffffffffeefeeg19/affffff",
  "ffebg13/efffefffffffaaffaffffffffaefffffffffbbfffffefeabg15/ebg26/efefbffffeg23/bfffff",
  "bg14/effbbfffbffbg35/efffffafeafbaffbffffffffaffffbffffffffeffffffbfbafeg33/aaffeffefe",
  "eg19/affabfafffafffffffaeffaffffffffbffbfffffffeaeg15/effag14/afffaffffeefffffffaffag1",
  "1/abfafffefffffffafffafffffffefffeffffbbg19/eeffffabebffffffffag17/bafbfbag11/ag11/bbf",
  "febffffffaeefeffffbfbg12/efebfbg37/bfbbfbffbffbffbbbg24/bfffbffbfbfbbbg10/bbfbbbg117/a",
  "g14/eg12/bfbfbffffffeeeaffeffbfbg18/eeeffffbfffbg12/ebfbff"]

/-- Packed bitset 50 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask50 : Nat := sunMask% [
  "feg47/efeg15/bfffbfffffffaeg10/eeg127/ag14/effeg35/effffffffeffag91/eg35/eg71/eg23/efe",
  "g27/eg36/eefffffffffeeeg15/bag10/eeeg51/eg11/effeffffffffeg36/bfffbbbg341/affeffbg41/e",
  "ffbfffffbffffffffaffag20/bg143/eg16/bag12/effbg13/afffbffffffbeffeg64/effffffffeefeg14",
  "/eg11/eeg10/efeg130/beg10/effeg29/bg17/efffffffaaffaffffffffaeg36/eg29/efbg28/bfffffbg",
  "73/bg11/bffffbg18/bg36/effeg25/affebfafffafffffffbeffag20/aeg15/eg21/eg13/affeg11/ebfb",
  "g11/afffbfffffffefffefffffbg19/eg35/bg17/bg11/bfffebffffffbfefeffffffbg55/bg10/bg42/bg",
  "172/eeeeffeg23/eeg28/"]

/-- Packed bitset 51 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask51 : Nat := sunMask% [
  "fffffffffeg57/bg11/aeg10/eg25/bg47/bg29/bg21/bfaaffbg11/ag19/bg18/effffffffbffbfffffff",
  "faffag79/eg35/eg41/eg83/ebg64/bag10/eeeg46/bffffeg60/bfffbg288/eg23/efeg31/ebfbg50/bff",
  "fffffbaffag164/bg16/bbfbg27/bfffbg253/bfffffbeg10/effeg55/aaffaffffffffag37/eg60/bffff",
  "fbg85/affffbg17/bbg71/bfffbfffffffbfffbg20/bg16/effag18/ag13/bffbg14/bg11/afffafffffff",
  "efffeffffbbg55/bbg28/bbffebffffffaefffffffffbg55/bfbg47/bfbg150/eg12/bfbg14/eg53/"]

/-- Packed bitset 52 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask52 : Nat := sunMask% [
  "feg39/bfffffffefag15/bg11/ag11/eg11/aeffbffffffbffbg30/bffffbg11/bg44/bfffbg20/effeg16",
  "/bbbfffbfbffffffefffefffffffeeffafffffffeeffag53/eg29/eg103/eg23/efeg10/eg12/eefffag35",
  "/bfffbg17/bfffffffeg10/eaeg31/eg19/efffefffffffbbfbbbfffbfbefffffefffeg11/eg19/bbg341/",
  "affaffbg41/effffffffbg32/bg131/bfbfffffffffefeffeg11/bbfbfbfffbfbefeefbg13/afffbffffff",
  "aeffeg19/abfaffffffffbg14/effffffeg11/bfffffffeffabffffbbfffffffeg11/afffefffffffag11/",
  "afeabg116/bg11/efeeg28/ebg13/efffefffffffbg30/effag16/eg27/efefbffffeg23/bg20/effbbfff",
  "fffbg41/efffffaffbffffffffaffffbg18/ag65/bffbffbg11/bg24/bg16/eg35/bg15/bfbg11/afffbff",
  "fffffefffeg61/bffbfbg12/bg11/bffffbffffffbfeg66/bg200/eg23/eeeaffeffbfbg42/ebfbff"]

/-- Packed bitset 53 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask53 : Nat := sunMask% [
  "fefffffffeg57/bg11/aeg10/eg11/bfffbffffffbffbg12/bg34/bg44/bfffbffffffffbg11/affeg16/b",
  "bbg16/effffffffbffaffffffffaffag79/eg35/eg41/effeg26/eg36/eg16/eafffbg13/bg17/bfffbg17",
  "/bfffffffeg10/eeeg22/bfffffbfag15/bffffeffeffffffffbbfbfbg17/bg183/eg12/bbg25/bffbffff",
  "ffffbg137/affffbbfbg47/bbg271/eg20/eeg10/bbg17/bfffffffeg11/efffeg22/bbg110/bfffffbg13",
  "/eeg55/bbffbffffffffag17/efefbg15/eg36/eg23/bg23/bffffbffbg59/affffbg18/bg36/bg71/bg16",
  "/effag18/bffffeefffffffbffbg14/bg11/afffafffffffefffeg79/ag11/bbfffbffffffbeeg64/bfbg5",
  "0/bg149/eg29/effffbg43/bfbff"]

/-- Packed bitset 54 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask54 : Nat := sunMask% [
  "fffffffbg17/efdeg12/bfffffffefeffffffc9fffffffafbfffffffffacfcdfffffffecfcfffffffffefd",
  "dfffffff9f9fdg25/bffbg18/dg18/bbg19/ddd99fd9dffffff9dfff9ffffffefffefcfffedffffffbffbb",
  "bffffffbfffffefffefffffffafffafffffff8cdfcdg15/eed9cfe9dg11/dg10/efdfffeg29/edg34/dfdf",
  "feddg12/ddddfdg36/effeffefefffefeg15/cfefdffffffffeffffffdddfffccddg144/bbfbbbffffffeg",
  "11/bffffffffeeg19/b9ffcfffffffcffdg333/bg28/bbffbffffffffeffffffffbfbfffbg26/bffffffff",
  "eg18/dg12/dffdg50/dfdfdg11/dfffffffdfddfffffffffbfbfbffffffeefeefeffffdffffffbbfbfbfff",
  "fffefeafbefcfd9fffffffaffebffffffacffcdffffffffdfcffddecfabeeffffffff9fdffdffffffeefef",
  "ffcffefffffffbg21/ddafffffeffaffffffff8cdfedffffffbddfdg19/99fff9g12/ddfffdfffffffbfff",
  "bffffffbfffffbffffbbg17/bg11/bfffffddffff9dfffdfffffff9fdf9ffffffeefeefecfdg20/aefefbf",
  "fffffbfffffaffeafffffffbg36/9fdf9fffffffefeg27/efafbffddfdg19/9dffdg19/8dffdffffff9fdg",
  "39/efffffafffbfffffffaffeefffffff9fdfcfffffffafdfcfffdg27/eefffffeg22/afeeffafffffefef",
  "ffbbfbg21/aefffffffffaeeeg31/dg11/bg16/d9ffffbfafffbbffffffcfcfcdffffffefcfcfffdffffff",
  "f9g37/bffbfbg12/bfcdf9ffffffbffffbffffffbfefffffffffbfefffdfdg27/efffffcg14/bffffffffe",
  "fffffefedffefeg27/afffffdfddffcfcdg128/effeffeeg22/eeeaffefefffeffffffffbffffffffeeg22",
  "/eafeff"]

/-- Packed bitset 55 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask55 : Nat := sunMask% [
  "g27/dg21/efeg15/eg11/ecfcdfffffffecfcfffffffffefdg12/dg66/bg20/dddfffddffffffffdg14/eg",
  "35/efffffffefffefffffffcedfcg20/dg32/eg29/edg34/dfffffddg62/eg21/cg12/efffffffdffffccg",
  "180/eg20/dffcg344/bg50/bfffffbg158/bfffbfffffffefeg28/effbffeffbfffffffaffebfffffffeff",
  "eg11/efffffffffeeffffffffbffffdfffffffffefffdg34/afffffeg11/affffdfffffffdg22/99fff9g1",
  "2/ddg33/bbg17/bg17/ddfffffdg23/efeg27/efeg18/ag44/dfdfdfffffffefeg27/efefbfffdfdg23/dg",
  "19/8g10/dfdg49/bg33/dfdg32/eg28/afeeffffffffefffffbbg35/eeeg60/dfffffbfafffbfffffffcfc",
  "fcfffffffffcfcg11/9g57/cdf9ffffffbg11/bfeg11/eg71/eg39/dffdffffcdg218/"]

/-- Packed bitset 56 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask56 : Nat := sunMask% [
  "g28/eg20/efeg15/ag11/ag11/effeg91/bg27/bg12/bg10/eg43/efffafffffffeeffeg53/eg157/eg12/",
  "eg172/eg21/eg23/eg344/bg41/eg41/bg131/bfffbfffffffefeffeg23/effffbg13/afffbffffffaeffe",
  "g11/effffffffbg10/bg12/efeffffffeg37/eg11/aeffefffffffbg132/bg11/efeg27/efeg18/eg48/bf",
  "ffffffefeg27/efefbg60/bg59/bg23/bg36/eg28/affeg14/bg24/ag82/afffbfffffffefffeg91/bffff",
  "bffffffbg11/bg41/eg23/eg41/bg146/effeg23/eefeg51/bffff"]

/-- Packed bitset 57 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask57 : Nat := sunMask% [
  "g27/dg21/efeg15/eg11/effcdfffffffeffeg11/dg10/dfdg87/dddfffddg25/dffffdg18/bg17/bfffbf",
  "ffffff9fffddg17/dg34/eg65/dffffeddg12/dfddg68/cg12/eg12/dcg180/eg23/eg456/dg12/dffdg50",
  "/dg25/ddg13/bfffffffefeffeg23/effffbg13/affebffffffaeffeg11/effffefffffeffffffffbg14/e",
  "fffdg34/bfffffeffeffffffffaffffdfffffffdg22/9ffff9g12/ddg34/bg17/bg17/ddfffffdg13/dfdf",
  "ffffffefefffdfdg21/efeg17/eeg46/dfdfffffffefeg27/efefbg25/bfffdg19/ddfffffffff9fdg69/9",
  "fffdg11/dg32/eg28/effeg51/efeg31/dg36/affffbffffffcffffdg90/bg11/bg353/"]

/-- Packed bitset 58 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask58 : Nat := sunMask% [
  "g49/efeg15/eg11/eg11/effeg91/bg47/efffefefffeg37/efffafffffffefffeg20/eg32/eg127/effeg",
  "26/eg12/eg172/eg21/eg19/bbffefffffffeg378/eg184/eefeefeg23/effeg15/eg10/eeffeg19/eg23/",
  "effeffffffeg37/eg11/afffefffffffbg65/bg29/bg11/bg36/efeeffeg23/efefbg16/eg56/efeg27/ef",
  "afbg102/eg17/afffefffffffbfffefffffffafffeg61/bg18/bg106/affffbffffffeg95/bffffbffffff",
  "bg269/eeg22/eefag50/eeffff"]

/-- Packed bitset 59 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask59 : Nat := sunMask% [
  "fffffffbg17/efeeffffbbbfffffbfffefffefabg14/ag11/ag11/effaffffffffafbbbfffffffffbg24/b",
  "fffffbffffbg11/bg20/bg23/bffbbg19/efffefeffeeffffafbfffbbbfffafbefffbg13/efffafffffffe",
  "effeg20/eg22/efffffefffeg16/eg20/efffeg23/eg40/eeg16/effeefeg39/eg34/eefeg11/afffbfbfb",
  "fffeffbefafbfffbfbfffffffeg10/eag52/effeeffffbfbbbfbbbfffafbeffeffffffbbg10/eg19/bfffa",
  "fffffffefffbbg129/efffefefffffabbffffbbfffafffffefffffbg21/bg11/eg130/bbfbg23/bffbbfbf",
  "ffffffffefbfffffbbg46/bg128/eefeefeffeffffffeg10/effeffeg14/eeg10/eeffeg19/eg11/bg11/e",
  "ffefffffeeffffaafbffbbfffffffeffabffffbbfffffffag11/afffefffffffbfffbfffffffaffbbfffff",
  "fffbg27/bfbfffbfffffbg11/bg19/bg27/bfffffffbfbffffffffeffeefeefefffffeeg10/afffefabbg1",
  "2/efffefffffffbbg22/bbfbfbfffffffffbfffffffffefeg11/eg11/bfbfefafbg53/bffffffbg26/aabf",
  "ffffffffeffaffabbbffbbbffffffafffebffffffbg11/afffag46/bg11/bfffffbfffffbfffffffffbg23",
  "/bg44/eg10/bfffffag12/bfffffffafffafffffffefffeg43/effeg11/abbbbfbfbfffeffffffffbfffbf",
  "ffffffbbffbbffffffbeg10/eeg256/eefefffffffbfffffffffeffaefaffbffbfbg18/bg23/abffff"]

/-- Packed bitset 60 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask60 : Nat := sunMask% [
  "g35/bfffffbfffffffefeg15/ag11/ag11/eg15/bg34/bfffffbffffbg56/bfffbg19/efffefeg10/bfffb",
  "bbfffbfbg18/efffafffffffeeffeg53/eg170/eg53/bfffbffffffbefffbg13/eg10/eag52/efffefffff",
  "ffbbfbbbfffbfbeg21/eg36/bg360/bg12/eg184/eefeffefffffffffeg13/effeg15/eg10/eeffeg43/ef",
  "feffffffefffffafffffbg25/eg11/afffefffffffbg11/bffbbg127/effeefeeffffffffeg14/efeg14/e",
  "fffefffffffbg50/eg27/efefbg53/bg48/eg17/ag23/bg108/bg82/ag11/eg64/bbffbfbg24/bffffbfff",
  "fffbg269/eg23/eefag51/bffff"]

/-- Packed bitset 61 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask61 : Nat := sunMask% [
  "g41/bfffffffefabg26/eg11/eg13/bfbg45/bg11/bg44/bg27/effffeg12/bbg28/affffffffeffeg278/",
  "bfffbffffffbefffbfffffbfffffffeg10/eag52/effeffffffffbbfbfbfffbfbeffefffffffbg47/bg133",
  "/efeg12/bbfffbg33/bg11/eg160/bffbfffffffffefbfffffbbg176/efeffeffeg20/effeg14/eeg10/ee",
  "ffeg53/effffeffbg11/effabffffbbfffffffeg11/afffefffffffbg11/bffbg131/eeffefefffffeg95/",
  "eg11/eg19/bg87/eg14/affabbg12/afffeg19/bg68/bg15/bg68/eg10/bfffffbg20/afffafffffffefff",
  "eg79/bg11/bbfffbffffffbg269/eefeg20/eefag51/bffff"]

/-- Packed bitset 62 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask62 : Nat := sunMask% [
  "g45/efffefeg27/eg11/effeg58/bg32/bg51/efffffeg16/bfbg22/ag11/eg53/eg16/eg24/eg82/effef",
  "feg39/eg37/eg23/efffefeg15/eg10/eeg73/efbeffeg18/eg19/bg390/eg184/eefeefeg23/effeg15/e",
  "g106/bg23/bfffbg60/bg81/eeffeg19/eg24/eg58/eg27/efafbg99/eg20/bfffeg19/bfffag80/bg106/",
  "ag11/eg95/bffffbffffffbg269/eeg22/aefag26/bg29/"]

/-- Packed bitset 63 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask63 : Nat := sunMask% [
  "g45/eg21/eg11/eg11/effeg58/bg11/bg72/effffeg12/bffffag24/bffffffffeffeg43/efffffeg20/e",
  "g188/eeg25/efffefeg15/eg10/eeg64/bbfbg203/eg17/eg45/eg161/bfbfffffffffefbfffffbbg301/b",
  "g20/bbg31/bfffbg139/effeefeffeg17/eg81/efeg27/efag101/effbffaffbffbbfffffffbg11/bg11/b",
  "fffag64/bg15/bg79/bfffffag20/ag11/eg83/bg11/bbffbfffffffbg269/eefeg20/eefag56/"]

/-- Packed bitset 64 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask64 : Nat := sunMask% [
  "6263f32f6e2ffaeaebfaeaaffffffff2622fffffff3f6223ffffffaafbabffffff227a23ffffabaaeabbff",
  "ffff22ff233b7337ab662f6f66f72f6a2fbfeaff7f73273f6227ff622fffffff3f7227ffffff3f7327ffff",
  "ff6f7e67g12/2f6f67ffffff3f7b37aff62fffffff226affbaeaef726223aaeafbf2622fff733bg12/2277",
  "23ffffff237a23faffafaaefab66f66733ff3333ff37efeeeg14/afaeb72f223fffffff2722f3ff33b3f72",
  "2fffffff227f23ffffff667e67fbffabaafaabaafaeb23ff2b337337g12/33fbbfbaeaeb7373b32262a3fe",
  "fabf3373bb3f6aa3ffffff2273a3fffffff6faa3faffabffffff2262e322fff3f373b7a366ff6262f3337b",
  "3fffffff726323a6622ff2632fffffff3f622bffffff227323ffffffbafaabfaffabeaefaf226a732aff33",
  "33fbb7a3662f626aff226fffbaeafb726afbe66efff26aff337bfb3feafbfffffffa7bfbffffffbafafbfa",
  "fffffeeeff227afffffffff37bffa36efff26ff3326fffbafffb766ff7326ff3f26fff3f7ffbbfeffbffff",
  "ffb27ff3g13/afffbbaeffb326ff336fff333fff7b76fff626af322ff2fbaeaeb7f6a63326a2ff26f3f3ff",
  "b3bff6a23ffffff2a7b63ffffff227aa7faffefaaeabb226a6b22ff2377ff77f36f2f6a6af3ffffffbbeaf",
  "bfa6e732a6a73fa6a3f3b7bfb3f6e33ffffff2a7b33ffffff3a7a3fffffffabeabb2a6a732aff333b7b37a",
  "b6e3f6f62f3226a2fbaeaebg13/2e22f33f37f3f6223ffffff227323ffffff22fa27feffeffafaab226263",
  "2fff23777f77a3662f626fff6a6f2ffaffef7a6f2f63ef2ff26f2f737f3f7f6f2fffffff627f2fffffffea",
  "ffaffaffaffbffbf626f7ffaffaf737fbfe3ff2f6262fb627a7fffffff72e2632f6263f3f3ff33f37bg24/",
  "aafaebfeffefaaeaeba2626322ff63737377a3f6efffffffafebafffebeffffaafffeaafffeaafbffbbfbf",
  "eaag10/bafffffffaffaffffffafafeaafafeaefbfffafbffbbfafefafff77f7ff7f7g10/777f7777ff7f7",
  "fff7f77g14/77f77fffffff77f77g13/7f777f7ff7ffffffff7777f6266ffaaefafbfeeef73666f226e2ff",
  "f662f7f7f3f3f662ffffffff277ffffffff3f7f3ffaffafaafeafff666f63ff6ff3f73fe3667f6662fbfff",
  "fffbffbfb76622b2fff2bf6ea2fffffff7f6b2fffffff26736bffffffa6ff2bffffffaeeeab26626ffffff",
  "fb7773fa7663fef62f7af6aafbfeaebff6223ff6223ff733fbf733fbf622bg18/af7a23ffffabafeafbaf6",
  "263bfff23bf7f77aff6ffff7ff7f37b3ffffffff37fb3f7f777ff7b3ff3ff3bff73f3fffffff37733fffff",
  "ff37b3ffbffbbfbfbbbfffffffbff33f37b77ffffff6262f766fa2ffaefeff37337f26227f2622fb3733ff",
  "f6227ffffffaaffafffffff227a27ffffafaafaaf22636feaffaff37337ffffff6a6af3aaeaffbaeafbf26",
  "af32f6af3f27aff777fff3f6af7ffffff227bf3ffffff23fef3fafffbaaeafb2f6af3ffffff337bffa36ef",
  "f7777f7ffffffbbfbfbfbffbbfffffff3733f73733b7f7777ffffff337333ffffff337b3bfbffbbbbfbbbb",
  "7737333fff3777777ff773ff66fff266f2fbeefeb766f2f266f2ff66f2f77ff3b3fff2bffffff2f7f2bfff",
  "ffff67f3bfeffabbeefab3f7ffbf6ff2b777f3ff76f6fffffff62fa2ffbfbfb72622feaeaaff26a2ffbfbb",
  "bff62fbffffff627f2bffffff627a2bfaffabfbfbbbf3626b66ff2bffffffe3662f"]

/-- Packed bitset 65 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask65 : Nat := sunMask% [
  "6263f32f6e2ffaeaebfaeaaffffffff2622fffffff3f6223ffffffaafbabffffff227a23ffffabaaeabbff",
  "ffff22ff23337337a3662f6f66f72f6a2fbfeaff7f73273f6227ff622fffffff3f7227ffffff3f7327ffff",
  "ff6f7e67g12/2f6f67ffffff3f7b37aff62fffffff226affbaeaef726223aaeafbf2622fff733bg12/2277",
  "23ffffff237a23faffafaaefab66f66733ff3333ff37efeeeg14/afaeb727223fffffff2722f3ff33b3f72",
  "2fffffff227f23ffffff667e67fbffabaafaabaafaeb23ff2b337337g12/337bbfbaeaeb7373b32262a3fe",
  "fabf3373bb3f6aa3ffffff2273a3fffffff6faa3faffabffffff2262e322fff3f373b7a366ff6262f3337b",
  "3fffffff72632326622ff2632fffffff3f622bffffff227323ffffffbafaabfaffabeaefaf226a7322ff33",
  "33fbb7a3662f626aff226fffbaeafb726afb666efff26aff337bfb3feafbfffffff27bfbffffffbafafbfa",
  "fffffeeeff227afffffffff37bffa36efff26ff3326fffbafffb766ff7326ff3f26fff3f7ffbbfeffbffff",
  "ff327ff3g13/afffbbaeffb326ff336fff333fff7b76fff626af322ff2fbaeaeb7f6a63326a2ff26f3f3ff",
  "b3bff6a23ffffff227b63ffffff227aa7faffefaaeabb226a6b22ff2377ff77f36f2f6a6af3ffffffbbeaf",
  "bfa6e732a6a73fa6a3f3b7bfb3f6e33ffffff2a7b33ffffff3a7a3fffffffabeabb2a6a732aff333b7b37a",
  "b6e3f6f62f3226a2fbaeaebg13/2e22f33f37f3f6223ffffff227323ffffff22fa27feffeffafaab226263",
  "2fff23777f77a3662f626fff626f2ffaffef726f2f63ef2ff26f2f737f3f7f6f2fffffff627f2fffffffea",
  "ffaffaffaffbffbf626f7ffaffaf737fbfe3ff2f6262fb627a7fffffff7262632f6263f3f3ff33f37bg24/",
  "aafaebfeffefaaeaeb22626322ff63737377a3f6efffffffafebafffebeffffaafffeaafffeaafbffbbfbf",
  "eaag10/bafffffffaffaffffffafafeaafafeaefbfffafbffbbfafefafff77f7ff7f7ffffffff7f777f777",
  "7ff7f7fff7f77g14/77f77fffffff77f77g13/7f777f7ff7ffffffff7777f6266ffaaefafbfeeef73666f2",
  "26e2fff662f7f7f3f3f662ffffffff277ffffffff3f7f3ffaffafaafeafff666f63ff6ff3f73fe3667f666",
  "2fbffffffbffbfb76622b27ff2bf6ea2fffffff7f6b2fffffff26736bffffff26ff2bffffffaeeeab26626",
  "fffffff37773fa7663fef62f7af6aafbfeaebff6223ff6223ff733fbf733fbf622bg18/af7a23ffffabafe",
  "afbaf6263bfff23bf7f77aff6ffff7ff7f37b3ffffffff37fb3f7f777ff7b3ff3ff3bff73f3fffffff3773",
  "3fffffff37b3ffbffbbfbfbbbfffffff3ff33f37b77ffffff6262f766fa2ffaefeff37337f26227f2622f3",
  "3733fff6227ffffffaaffafffffff227a27ffffafaafaaf22636feaffaff37337ffffff626af3aaeaffbae",
  "afb726af32f6af3f27aff777fff3f6af7ffffff227bf3ffffff23fef3fafffbaaeafb2f6af3ffffff337bf",
  "fa36eff7777f7ffffffbbfbfbfbffbbfffffff3733f73733b7f7777ffffff337333ffffff337b3bfbffbbb",
  "bfbbb37737333fff3777777ff773ff66fff266f2fbeefeb766f2f266f2ff66f2f77ff3b3fff2bffffff2f7",
  "f2bfffffff67f3bfeffabbeefab377ffbf6ff2b777f3ff76f6fffffff62fa2ffbfbfb72622feaeaaff26a2",
  "ffbfbbbff62fbffffff627f2bffffff627a2bfaffabfbfbbbf3626b66ff2bffffffe3662f"]

/-- Packed bitset 66 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask66 : Nat := sunMask% [
  "fefffffffefffaeafbfafefffffffffbg39/bfffffffaeg10/afffbffffffffeeffffffffbfebafbfebfff",
  "fffbg34/beg11/eg13/bfefeg17/effffffffbfafffffaeffaffbffafag11/bbg14/affaffffffffbffbff",
  "ffffffaffag22/eeg14/afaeffaffag13/bffbbg13/aaffbfffffffefffefffffffbaffafffffffabfffbg",
  "25/eeeefffffffeffeeffefeg33/effeg13/eeeeefeeg10/efeeffeafefbbbg11/affffaeeefffag23/ag1",
  "0/baffbbffffffeeefbffbeefbg14/eefffffaffffffffbbfafbfbeeffefeefffffffffbg28/bbfffbg12/",
  "ebfeg14/efeg112/ag10/bafaeffffeefbafaeffaffffbffbbg13/bafbffffffffbaffbfffffffbbffffba",
  "faebfafffbg10/efebfafbfffffffbebfbffffffaaeafbfaeefffbfbg14/aafbffffffffbaffbfffffffab",
  "efffaaeafffbfffbg12/effffbabfbbffffbeg14/ag22/bbfbbfffffffaaffaffffffffbffbfeeffffafff",
  "fbg121/bfbfbfbfbfffffffffbffffbffbfbffffffbbfbg26/bbfffbfffffffbffffbbffffbbfffbg22/bf",
  "ffefefffffffffeaefffeefffffbbg17/bfffffffeg11/efefag133/eafeffabefafbfeeeffffeefbbffff",
  "ffeeg44/aaffafffffffebg17/efeg13/bffeeffffffebfeeeg24/eg26/eefeg15/eefffffaffbffbffbff",
  "ag10/effbffffffbg29/affffbffffffefefffafebfbbffffbffffffeffeg21/bffbg14/bffbg14/bffbff",
  "ffffffbffbg20/bg16/ebffffeffaafffeffffbffbffbeeefffeeffbffbg14/abffbfffffffabffaffffff",
  "fabffafeg29/abefffbaeffbffefffafeffbfag22/eag10/abfffbffffffaeffffafeffbg14/eg22/bg11/",
  "bfffffbfbg15/bfbfffffffffbfffbg15/bfbbg131/effaaffbfffbfaeeafeaeaefffeefffbfbbg13/eeff",
  "ag23/bffffffbeefffbffffffefefef"]

/-- Packed bitset 67 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask67 : Nat := sunMask% [
  "g79/aeg10/eg12/eg60/bg12/eg35/effffffffbfafffffffffefffffefeg30/affffffffbffbffffffffa",
  "ffag22/eeg20/effeg56/effefffffffeg41/effeg76/eeg26/eeg40/bag10/eeefbg21/eg22/bffffeffe",
  "fffffffffbg310/eefeg26/eg23/efeg27/effffbeg47/bfffbfffffffaaffag19/ag144/bg47/bfffbg25",
  "2/efffffffefbg11/eg55/aeffag28/eg17/eg83/efffffbg62/affffbffffffeg11/bg36/bg71/bg16/ef",
  "ffffeffaag11/bffffeg26/ag11/afffafffffffefffeg31/ebg58/bbfffbffffffaeg65/bg215/bg16/eg",
  "47/efefff"]

/-- Packed bitset 68 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask68 : Nat := sunMask% [
  "g19/eg59/eeg10/eg30/ebg41/bg12/eg35/effffffffbfffffffbeffefffffafbg30/bffffffffbffbfff",
  "fffffaffeg23/eg14/afbeffaffag31/bfffbg19/beffafffffffaffffbg25/eg10/eg65/eg24/bg11/eff",
  "fffeg41/effbbfffffffeefbg21/eg15/bbfbfbfbg46/bbg160/bbfbg11/bg38/bbg11/bg11/bfffbg26/e",
  "ffbffffffaeg28/bg11/beffbfffffffafeg27/effffbg10/eg37/bfffbfffffffaaffag11/bfffffffaff",
  "ffbg444/efffffafffbfbfffefffffeg55/afffafffffffeg131/bfffffbffbg50/affffbffffffefeffff",
  "fffffbffffbg31/bg71/bg26/ag11/bg31/bfffbg19/bfffag32/bffffbbfffbffffffbffffbg36/bbfffb",
  "ffffffaeg47/bg47/bfffbg157/bg11/bfbfffffffffbg52/eeg10/efefff"]

/-- Packed bitset 69 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask69 : Nat := sunMask% [
  "fefffffffeg69/aeg10/eg22/bfebg12/bg34/bg12/eg17/eg26/bfafffffffffefffffefeg11/bbg17/ef",
  "fffffffbffbffffffffaffag79/eg35/eg41/effeg63/eg35/ag46/befffbffffffeeeg46/beg16/bg46/e",
  "ffeg129/bg20/effffeeg10/bbg26/bffbffffffffbfffffffeeg127/efffffeg50/bbfffffffeeffeg19/",
  "ag259/efeg10/bg26/eg11/efffeg133/eefeffag14/eeg86/efeg17/eg36/eg26/effeg22/bffbg59/aff",
  "ffbffffffefffffefefffbg36/bg71/bg16/eg21/bfffeeeg25/afffbfffffffafffafffffffefffag31/a",
  "beg11/efffefeg27/eg11/bbfffbffffffbfffffeg42/bg17/bfbg50/bg131/effag10/efffeeeefffffff",
  "ffbfbg14/eg53/"]

/-- Packed bitset 70 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask70 : Nat := sunMask% [
  "feg11/bfffffafeg57/aeg10/ag22/bfffafbfebffffffbg34/bg12/eg13/bfefeg26/bffffffffeffefff",
  "ffeg41/bffbffffffffaffeg38/efefffeg59/eg10/eg44/eg99/efffffeeeg39/efffbfffffffeeg39/bb",
  "fafbfbeeg15/bg46/ebfeg129/eg11/bfaeffffeefffffeg11/bg16/bfffffffffaffbffffffffbfffffaf",
  "aebfag16/effefffffffffbebfbffffffeeeeffffeefffbg16/bffbffffffffbaffbfffffffafefffeafag",
  "20/eg14/beg37/bffbbffffffffeg11/bffbg457/efffffafffafbfffffffffeg67/eg18/efeg17/efffff",
  "feffffeg51/effeg25/bfffffbffag10/eg39/ag11/efffffafeffbbg39/bg17/bg86/bffbfffeeefffeeg",
  "20/bfffbfffffffbbffafffffffbbffag31/ag13/efffefeg39/abfffbffffffbg48/bg47/bfffbg15/bfb",
  "bg135/bffbfffffbffbfeeeeefffeefffbffbg41/bfffffffeeg16/"]

/-- Packed bitset 71 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask71 : Nat := sunMask% [
  "66f7f7g13/effeg67/7eff77g12/6f6fff3fff3fbfebff7f7f3ffffbag25/bffbbfffffffff7f6g13/afff",
  "eg11/7g14/3fffffaffeffeff7ffag14/7g17/bffffffffbff33faffaffaffefffffeffbff33g25/afbfff",
  "affbg31/bfffbg17/bfaeffbfaffbfbafffbbg19/3fffffafbfbfbf3fbfffbfbfffffff3g35/ag13/bfbff",
  "fff3f7f7f7g13/3g11/e6733feffbg38/effbbfbffbffeefbffffffffaff33f7fff7g12/27ffffbbfbfb7b",
  "7bfbg13/77g27/bbg16/effbg22/eff73fffffbfffff7f6ff7fffffbffffff7f7g15/bg23/bfefffffffff",
  "3ffff7fffff7fffffffe7fffffffffbbfbfb7f7b7fffffbfffffff7fff3g13/bffbffffffffaa7fbffafff",
  "febffffaffbfb6aff7g13/6e6ff7fffffffbeffbff6ff3bbfbfbfffffffb7g15/bffbffffffff3a7f3ffff",
  "fffafefbfaffbfbffff73ff7f77ffffffeg11/bffbeg37/bffbbfffffffbbffbffefffffaffafffffffaff",
  "fbbg444/eg21/eg43/bfffbfffffefafffafffffffeg19/77g24/eg38/eff7ffffffffeffffffffeffffff",
  "ff7777g13/bfffffbffbg11/bbbg10/bg25/af7f33ffffbfafeffffffffbbfff33g31/b7fbbg13/bff3g32",
  "/bffbg14/bfffbff7f7fffffff77ffff77ff3ffffffffbfbbffbfbg26/bfffbfffffff3bff37fffffffbff",
  "bg11/bffffff7g133/bfffbg42/7bff7bfffffffbffffbffbfbffffff77f777fffffff66fff77fffffefff",
  "ffeefffeeg10/77g33/bfeg15/bfefffb77g16/73ff3ffbfffbffffffeafbaffffffffbffbg25/efffabfe",
  "ffafffffbffffffb6eff3bg12/"]

/-- Packed bitset 72 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask72 : Nat := sunMask% [
  "e7f7f7g89/7g12/6fffff3fff3fffebffff7f7ffffbag25/bffbg10/7f7g29/7g14/3ffffffffefffff7ff",
  "eg32/bffffffffbff33fffffffaffeg11/33g25/bfbfffbffbg31/bfffbg19/beffbfffffffafffbbg19/3",
  "fffffbg13/bfffffffff3g57/3f7f7g15/3g12/6737feffbg41/bbfffffffeefbg11/33f7fff7g12/7ffff",
  "fbbfbfbfb7g16/77g27/bbg149/eg10/bbfbg20/7g17/bg11/aag10/ebg10/eg31/effbff7fffbffffbg24",
  "/bg11/bfffbfffffffafeg17/7f77ffffffeg15/eg37/bfffbg23/bfffffffafffbbg444/eg21/eg47/bff",
  "fffffafffafffffffeg45/eg68/7f7g14/bfffffbffbg12/bbg36/bf7f33ffffffefefffffffffbfff33g3",
  "1/bffbg14/bg62/7fffffff77ffff7fff3ffffffffbffbffbfbg26/bfffbg20/bffbg11/bffffff7g133/b",
  "g47/bff7bfffffffbg16/7ff777g120/77ff7g13/eeffeg37/eg23/6fff7g13/"]

/-- Packed bitset 73 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask73 : Nat := sunMask% [
  "e7f7f7g89/7g12/7f7fff7fff3fffefffff7fffffffag25/bfffbfffffffff7f7g50/bffeffffffffeg41/",
  "bff33fffffffaffeg11/33g66/bfffbg19/beffbg32/7g19/bfffffffff7g57/7f7fff7g26/6ffbfeg44/b",
  "bfffffffeefbg12/bf7fff7g12/3fffffbffbfbg20/7g27/bg43/efff7fffffbfffffff6ff7fffffbfffff",
  "f7f7g15/bg23/bfefffffffff3ffff7fffff7ffffffff7fffffffffbbfbfbff7bg14/7g17/bg11/ea7ffff",
  "fffffebg10/eg17/6feff7ffffffffefffff6fffbg29/bg11/bg11/afeg17/7ff7ffffffeg11/bfffeg37/",
  "bg24/affafffffffafffbg445/eg69/bfffffffefffag53/eg41/7ffffffffeg17/7f77g13/bfffffbffbg",
  "11/bbg11/bg25/bfff33ffffffeg11/bfff33g32/7ffbg13/bff3g54/bff7f7ffffffff7ffff7fff3g16/b",
  "g26/bfffbg20/bffbg156/bg43/bg11/bg17/7f7f7fffffff77ffff7g28/77g33/bg24/77g118/"]

/-- Packed bitset 74 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask74 : Nat := sunMask% [
  "f6fff7g13/effeg68/eff77g12/7fffff7fff3fbfebffff7f3g31/bffbg10/7f7g13/bfffeg35/effeff7f",
  "feg41/bff33faffeffaffeffffffffbff33g25/bfbfffag34/bg24/eg10/affffbg19/3fffffbfffbfbf7f",
  "bg13/bg35/bg15/bfffffff7f7f7g25/ee7f3feg41/efffbfffffffeefbffffffffeffbbf7fff7g12/77ff",
  "ffbbfbfbfb7ffbg13/77g45/eg132/eg10/bbfbffffff7g13/7fffbg13/bffbffffffffbaffbffafffffbg",
  "10/7eff7g13/eg12/beffbff6ff3g13/b7g15/bg11/3a7f3fffffffafefffeffffbffff73ffff77ffffffe",
  "g14/beg37/bffbbg14/efffffbffbg457/eg21/eg53/eg13/eg20/7g24/eg38/eg20/efffffffff77g14/b",
  "fffffbffbg24/bg25/af7f33ffffffag10/bbfff33g34/bg17/bg59/7fffffff77ffff77ff7ffffffffbff",
  "bg31/bfffbfffffff3bff37fffffffbffbg152/bfffbg43/bff7bg15/bfbfffffffff777g120/73ff3ffbg",
  "10/eeffeffffffffbffbg32/effffffffbfffffff6eff3g13/"]

/-- Packed bitset 75 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask75 : Nat := sunMask% [
  "67fff7g84/7ffff7g12/7f7fff7fffffbfebffff7g33/bffbg10/7g15/ag39/efffff7g44/bff33ffffeff",
  "affeg11/33g25/bfbg38/bg24/effffaffffbg25/7g15/bg13/7g51/bfffffff7f7g28/6ffbg43/effbbff",
  "fffffeefbg11/bbf7g120/efff7fffffbfffffff6ff7g12/7f7g15/bg23/bfefffffffff3ffff7g13/e7ff",
  "fffffffbbfbg20/7g17/bffbfffffffffa7ffffafffffbg10/7g17/efeg11/efffff6ff7g30/bffbffffff",
  "ffbg11/afeg14/7g12/eg11/bffbeg37/bffbg15/efffffaffag457/eg21/eg47/bfffffeg98/eg30/777g",
  "13/bfffffbffbg50/bf7f33ffffffbg10/bbfff33g32/7fbg17/bg57/7f7fffffff77ffff77ff7g11/bg31",
  "/bfffbg11/7ffffffffbffbg156/bg43/bg11/bfffffffffbfffffffff7fffffffff77ffff7g63/bg23/b7",
  "7g16/77ff3g71/bfffffff7fff3g13/"]

/-- Packed bitset 76 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask76 : Nat := sunMask% [
  "feg11/aeaeffeeeeg10/bg10/eaag20/eg11/aefbffffffffaffag16/effffffffbfeag16/eeg11/bfffff",
  "fffbffbg28/eg43/effffefffffaffffffbg26/bffbffffffffaffag40/efffffeg11/eg11/eg32/eg11/e",
  "g144/effefeeeefffffbg10/eaeffffffffbfbffffffffbeg10/eeefefffffffbbg28/bafafffeeeg11/bf",
  "fbbfbffffeg22/eg16/eag131/eg11/bfaeffffeeffefeeg10/bbffffaaffffffffbfbfffffffffaffbfff",
  "fffffafffffafeeffeffeg26/bfbg17/bfffbfbffffffbfffffffbbfbbfffffffbbffbfffffffbbfffffbg",
  "22/effeffffffffbfeaeg16/affbbfbfffffbbffffffffbfbbfffffffeeg11/bffbfeeeeg20/eg19/efffe",
  "fefffffeg11/eg21/eg19/eg144/bfffffeffffefeffffaffbffbffffeaeg10/bffffffffeg23/bg125/ee",
  "feffffffffbffefffffeefeefeg17/eg41/eg23/eg17/effffffeffffeg12/eg20/eg17/efeeg19/eg11/b",
  "ffaefffffffffeffffffbffbffbbfffeeeg19/ag11/afffffafeeefbfffag46/bfffbffbg14/bg23/bffbg",
  "11/bg26/bffefffffffffeeefffeafffbfbbfffeafffffffffbffbfffffffbbffbffffffffbffafbg35/be",
  "eaffffeeffefeefffffbg11/affffffffbbfbffffffffabg10/bg41/bbfbg17/bfffffbbg49/bg138/bfbf",
  "fffefefeeeeefffeafffbfbbfffeeg36/bffbefeffeffag13/"]

/-- Packed bitset 77 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask77 : Nat := sunMask% [
  "g13/aeaeg28/bg33/affbffffffffeg30/eg30/bg11/bg77/efffffeffffffbg26/bffbffffffffaffag40",
  "/eg62/eg156/eg47/eg10/eeeg39/bbfag20/bbfbg44/eg144/bfaeffffeeffeg14/bffffbg21/affbffff",
  "ffffbfffffefefffeg29/bfbg21/bfbg14/bffbffffffffbbffbfffffffbbg64/bffbfffffbg11/bbg291/",
  "efeffffeffbffbg26/eg23/bg137/bffefffffeeffefeg101/eg11/eg51/eg34/bffaefffffffffeg39/bg",
  "19/eeffbg151/efeg10/bg18/bfffffffbfffbg11/ag37/beefffffefffefeg39/abg10/bg258/bfbffffe",
  "fffeeeeffffeefffbfbg46/eg21/"]

/-- Packed bitset 78 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask78 : Nat := sunMask% [
  "g13/bg65/ag11/eg28/bfebg41/bg28/eg88/bg11/ag118/eg150/eeeg16/eg22/eg11/eeg39/bbfag21/b",
  "g46/eg159/eg11/bfffffaffffffffbfbfffffffffaffbffffffffbfffffefeeffeg29/bfbg21/bfffffff",
  "fbfffffffbbfbffffffffbbffbfffffffbg41/bffbg20/bbffffffffbffffffffbfbbffffffffeg11/bffb",
  "g469/bg12/eg110/effffeg12/eg38/effeg31/bffbg10/eg17/eg21/ag11/afffffffefffbg57/bg93/ee",
  "efffeefffbffffffeg10/bffbfffffffbbffbffffffffbffag37/beefffffffffefeg39/abg10/bg119/bg",
  "138/bg10/eeeeefffeefffbffbg41/bfffeg21/"]

/-- Packed bitset 79 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask79 : Nat := sunMask% [
  "g13/efafffefeeg10/bg33/eg11/eg11/effag25/bffag38/bffbg77/efffffag33/bg11/ag43/eg62/eg1",
  "56/eg47/eg10/eeffeg37/bbfag20/bbfbg197/eeffeg65/effeg154/bfffbfbg15/bfbbg298/bfffffbg5",
  "0/bg137/bffefffffeefeffeg101/eg11/eg107/bg32/bg11/bg11/bfffbg46/bfffbg17/bg80/effffaff",
  "fffbg18/bfffffffbfffbg11/eg37/bffbg17/bg20/bbg10/bbg10/bg269/eefeg80/"]

/-- Packed bitset 80 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask80 : Nat := sunMask% [
  "g33/bg45/effbffffffffeffag25/bfeag41/bg117/bg11/ag106/eg204/eg11/eeg39/bafag20/bbg29/e",
  "g227/eg11/effeg26/bfbg21/bg16/bbfbbg19/bg62/bffbg20/bbg23/bg57/eg411/bg128/eg33/eg52/b",
  "ffbg17/bg32/bg23/bfffbg46/bffffffbg41/bg57/eeffffffbg17/bg11/bg11/ag37/bffbg17/bg23/bf",
  "fffffffbbg10/bg42/bfbg17/bg56/bg138/bfbg16/ebg48/bffffffffeg16/"]

/-- Packed bitset 81 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask81 : Nat := sunMask% [
  "f6fff7fffffffbfffffaffeg44/6ff37fffffffafbbffffffffaff37fffff7ffffff6f67ffffffffbfeaff",
  "ff77f7g30/bffbffffffff6f7ff7g12/2f7ff7g38/6f7fffeg11/7g28/37f33ffffeffaefefffff6ffbff3",
  "3fffff7g19/afbfbfag16/bg17/bbg17/bfffbeefeffbafbfbaffffbg25/bfffffbf7fbfffefffffffff3g",
  "17/bg17/bfffbfffffff3f7f3fafffff7f7f7g25/e67f3feeeg39/efffbfffffffeeg10/efffbf7fff7g18",
  "/bbfafbfbfffbg12/bbg17/bfbffffffffbbfffffbfffffffeffabfbg129/67ff7g14/7f7ffeg10/3fffbg",
  "13/bbfbffffffff327fb7fafffffbfaffffffff7eff77g12/efeefffffffffbeafbfb6f73eeeefffffffff",
  "b7g15/bbfbbfffffff3a7f3fffffffafefbfeafbfbffff377ffb37ffffff6f67ffffffffbaebg20/3bf7g1",
  "4/bbfbbffffffffefffffefffffafbag25/666g10/efffffeefffefefffffffff777g28/efffffeg10/767",
  "ffffeffff77g228/7g34/7f7g27/7ff77g13/7f7f7ffff7g13/eg11/bfffffffffefeeffeg44/effeg13/e",
  "fffffffffbfffffff6f76g16/7fffefffeg37/eeg16/66776fffffffff777fffffffeg11/bffbffff6f3ff",
  "fefffffffffbff7bg25/af7f33ffffffaffeffff7f7bbfff33g14/7g17/7fbg14/7ffbg17/bg35/7ff77b7",
  "fffffff766g10/efffffbffbffeeeeffffffff37fbg14/bffbfffffff327f37fffffffaffaf367b6ffffff",
  "fff7bbg115/7777f7fffffffbfbfffbfffbg43/3ff7bfbfffbffffffff7373bffffffff777g127/bg10/ee",
  "eeeg44/efffffffbbff3f7ff6eff3g13/"]

/-- Packed bitset 82 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask82 : Nat := sunMask% [
  "feg77/eg11/eg18/efffffffffbfebg38/bffbg117/bffbffffffffaffeg38/afbg38/bg24/eg10/ag30/b",
  "g23/bg53/eg83/eg11/eeg10/eg28/bbfbg21/bg19/bg26/eg132/eg38/bg13/bffbffffffffbaffbfffff",
  "fffbg11/eg16/efeg10/beg22/bg16/bffbffffffffbaffbfffffffafefffefffffffffbg13/eg11/bffbg",
  "38/bffbg24/bg457/eg11/bg77/eg84/eg20/eg31/bffbg24/bg25/ag11/ag11/bfffbg53/bg69/eg55/bf",
  "ffffffbbffbffffffffbffag200/bg22/bg138/bg68/bg11/bg13/"]

/-- Packed bitset 83 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask83 : Nat := sunMask% [
  "f7fff7g16/eg71/77g12/7f77ffffffffbfebffff77g32/bffbg10/7g15/2g45/7g44/3ff33ffffeffaffe",
  "fffff6fffff33g25/afbfbg36/bg18/bffffeeffffbffbfbg41/bg63/7f3fffffff7f7g28/67f3g43/efff",
  "bfffffffeg15/bg229/e7g33/7g20/bfffffffffa7ffffafffffbg10/7g17/efeg11/effbffeffbg30/bff",
  "bffffffffbfffbfffffffafefbffffbfbffffbg25/bffbg38/bffbg24/ag25/666g17/eg15/77g29/effff",
  "feg10/7g11/77g334/eg21/eg53/eg33/7g64/eg19/77fffffffff777g19/bffbg23/7g26/bf7f33ffffff",
  "bfffffffff7bbfff33g32/7fbg17/bg53/7fff7f7fffffff7g21/bg35/bfffffffb3ff37fffffffbffbf7g",
  "154/bg43/3g19/3f3bffffffff7g198/bfffffff7fff3g13/"]

/-- Packed bitset 84 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask84 : Nat := sunMask% [
  "g13/bg53/effbffffffffaffbffffffffaffbg25/bfeag38/bffbg117/bg11/aeg40/eg64/eg204/eg11/e",
  "eg39/bbfag20/bbg46/bbg170/bg14/bfbfffffffffaffbffffffffbg11/eg29/bfbg21/bg16/bbfbbffff",
  "fffbbffbfffffffbffffffbg34/bfebg20/bg17/bffbbg23/bg38/eg53/eg23/eg352/bg162/eg52/bffbg",
  "50/bg11/bg11/bfffbg53/bg104/bffbg14/bffbffffffffbffbffffffffbffafbg144/bfbg51/bg22/bg1",
  "38/bg68/bffbffffeeffbg13/"]

/-- Packed bitset 85 in the quad geo2r08pos z certificate. -/
noncomputable def certificateQuadGeo2R08PosZMask85 : Nat := sunMask% [
  "f6fff7g61/6ff7g23/7g15/77ffffffffbfebg38/bffbffffffffef7g15/7ffff7g56/7g28/37g10/aeg40",
  "/bfbg38/bg29/bffbg195/eg11/eg245/eg34/7g20/bfffffffffa7ffffefffffbfbffffffff7g19/eg10/",
  "beg22/bg16/bffbffffffffbaffbfffffffafefbffffbffffffbffffbg10/77ffffffffbffbg20/7ff7g14",
  "/bffbg23/bbg26/66g33/77g29/efffffeg10/7g11/77g228/7g34/7f7g27/7g19/7f7g128/77g83/77fff",
  "ffffff777g19/bffbg23/7g26/bf7f3fffffffbfffffffff7fbfffbg53/bg53/7fff7b7g20/eg23/77g28/",
  "67f7ffffffffeffeg15/7g118/7f7f7g61/3g19/3f7bg207/bg11/bg13/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R08PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R08PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R08PosZMask2
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R08PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R08PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo2R08PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo2R08PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo2R08PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo2R08PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo2R08PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo2R08PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo2R08PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo2R08PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo2R08PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo2R08PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo2R08PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo2R08PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo2R08PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo2R08PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo2R08PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo2R08PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo2R08PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo2R08PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R08PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R08PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R08PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R08PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R08PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R08PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R08PosZMask29
private noncomputable def m30 : Nat := (sunMask% ["g2592/"])
private noncomputable def m31 : Nat := certificateQuadGeo2R08PosZMask30
private noncomputable def m32 : Nat := certificateQuadGeo2R08PosZMask31
private noncomputable def m33 : Nat := certificateQuadGeo2R08PosZMask32
private noncomputable def m34 : Nat := certificateQuadGeo2R08PosZMask33
private noncomputable def m35 : Nat := certificateQuadGeo2R08PosZMask34
private noncomputable def m36 : Nat := certificateQuadGeo2R08PosZMask35
private noncomputable def m37 : Nat := certificateQuadGeo2R08PosZMask36
private noncomputable def m38 : Nat := certificateQuadGeo2R08PosZMask37
private noncomputable def m39 : Nat := certificateQuadGeo2R08PosZMask38
private noncomputable def m40 : Nat := certificateQuadGeo2R08PosZMask39
private noncomputable def m41 : Nat := certificateQuadGeo2R08PosZMask40
private noncomputable def m42 : Nat := certificateQuadGeo2R08PosZMask41
private noncomputable def m43 : Nat := certificateQuadGeo2R08PosZMask42
private noncomputable def m43c0 : Nat := certificateQuadGeo2R08PosZMask43
private noncomputable def m44 : Nat := certificateQuadGeo2R08PosZMask44
private noncomputable def m45 : Nat := certificateQuadGeo2R08PosZMask45
private noncomputable def m46 : Nat := certificateQuadGeo2R08PosZMask46
private noncomputable def m47 : Nat := certificateQuadGeo2R08PosZMask47
private noncomputable def m48 : Nat := certificateQuadGeo2R08PosZMask48
private noncomputable def m49 : Nat := certificateQuadGeo2R08PosZMask49
private noncomputable def m50 : Nat := certificateQuadGeo2R08PosZMask50
private noncomputable def m51 : Nat := certificateQuadGeo2R08PosZMask51
private noncomputable def m52 : Nat := certificateQuadGeo2R08PosZMask52
private noncomputable def m53 : Nat := certificateQuadGeo2R08PosZMask53
private noncomputable def m54 : Nat := certificateQuadGeo2R08PosZMask54
private noncomputable def m55 : Nat := certificateQuadGeo2R08PosZMask55
private noncomputable def m56 : Nat := certificateQuadGeo2R08PosZMask56
private noncomputable def m57 : Nat := certificateQuadGeo2R08PosZMask57
private noncomputable def m58 : Nat := certificateQuadGeo2R08PosZMask58
private noncomputable def m59 : Nat := certificateQuadGeo2R08PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo2R08PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo2R08PosZMask61
private noncomputable def m62 : Nat := certificateQuadGeo2R08PosZMask62
private noncomputable def m63 : Nat := certificateQuadGeo2R08PosZMask63
private noncomputable def m64 : Nat := certificateQuadGeo2R08PosZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo2R08PosZMask65
private noncomputable def m65 : Nat := certificateQuadGeo2R08PosZMask66
private noncomputable def m66 : Nat := certificateQuadGeo2R08PosZMask67
private noncomputable def m67 : Nat := certificateQuadGeo2R08PosZMask68
private noncomputable def m68 : Nat := certificateQuadGeo2R08PosZMask69
private noncomputable def m69 : Nat := certificateQuadGeo2R08PosZMask70
private noncomputable def m70 : Nat := certificateQuadGeo2R08PosZMask71
private noncomputable def m71 : Nat := certificateQuadGeo2R08PosZMask72
private noncomputable def m72 : Nat := certificateQuadGeo2R08PosZMask73
private noncomputable def m73 : Nat := certificateQuadGeo2R08PosZMask74
private noncomputable def m74 : Nat := certificateQuadGeo2R08PosZMask75
private noncomputable def m75 : Nat := certificateQuadGeo2R08PosZMask76
private noncomputable def m76 : Nat := certificateQuadGeo2R08PosZMask77
private noncomputable def m77 : Nat := certificateQuadGeo2R08PosZMask78
private noncomputable def m78 : Nat := certificateQuadGeo2R08PosZMask79
private noncomputable def m79 : Nat := certificateQuadGeo2R08PosZMask80
private noncomputable def m80 : Nat := certificateQuadGeo2R08PosZMask81
private noncomputable def m81 : Nat := certificateQuadGeo2R08PosZMask82
private noncomputable def m82 : Nat := certificateQuadGeo2R08PosZMask83
private noncomputable def m83 : Nat := certificateQuadGeo2R08PosZMask84
private noncomputable def m84 : Nat := certificateQuadGeo2R08PosZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [22232, 22275, 25014, 6830, 22326, 22387, 118209, 64941, 63745, 197485, 102059, 31260, 28409,
    68979, 63986, 217304, 172733, 16918, 67972, 31216, 441, 22662, 44276, 167144, 38539, 193,
    120333, 29571, 107649, 120504, 120523, 95943, 63813, 28054, 59272, 65946, 18217, 65852, 72921,
    136734, 17353, 59848, 70645, 17494, 63897, 7600, 193598, 120827, 100413, 78188, 17360, 1191,
    29494, 64084, 69004, 72687, 137723, 84326, 95892, 26383, 18319, 72443, 245553, 227112, 41223,
    25904, 29905, 29196, 71048, 22837, 108859, 65335, 113048, 51420, 51465, 125019, 84422, 31513,
    29486, 60085, 34443, 25728, 71066, 44712, 114917, 120699, 989, 69066, 22977, 91757, 51248,
    146913, 90693, 168925, 24534, 65884, 120728, 26430, 60866, 45666, 107765, 192276, 155442,
    157234, 216110, 92027, 52467, 69440, 101989, 99415, 98179, 71199, 146555, 66787, 73785,
    214382, 73795, 19169, 160336, 35000, 106727, 163693, 19651, 160007, 102464, 102485, 180242,
    119860, 84556, 173719, 156773, 113894, 28134, 61476, 2996, 150559, 66189, 158998, 212482,
    54431, 66995, 39067, 10267, 9533, 183579, 26282, 91005, 102906, 120909, 18963, 26405, 180856,
    149989, 99394, 160361, 26492, 26021, 51799, 8884, 99440, 64450, 51832, 149858, 52549, 25796,
    46731, 8984, 92382, 107292, 79984, 26125, 66851, 172942, 78944, 185362, 81066, 32502, 26633,
    84949, 53727, 117857, 102796, 114527, 71496, 26714, 68655, 93239, 32588, 160437, 147945,
    145570, 141947, 66197, 53945, 201346, 211218, 32314, 141996, 234529, 61813, 190334, 190125,
    85742, 113466, 113475, 73651, 35582, 18742, 158598, 79498, 12057, 118340, 64604, 54572,
    206014, 129799, 216859, 69165, 51680, 66758, 66364, 79588, 51848, 160412, 134339, 162765,
    25690, 99562, 113644, 155347, 84707, 194738, 54353, 205565, 79731, 114572, 2369, 81917, 11327,
    157077, 201917, 152092, 243723, 31084, 113670, 65280, 52369, 26314, 53337, 38853, 67084,
    10718, 251788, 39262, 77465, 26970, 108082, 147840, 88036, 39315, 125419, 88306, 69263,
    180551, 84578, 42735, 52341, 201787, 164888, 109494, 64563, 19527, 145700, 138593, 71690,
    81113, 42143, 242007, 155509, 88479, 177038, 116182, 82878, 160512, 150606, 156000, 163474,
    109958, 67206, 155529, 4721, 12885, 247815, 235332, 83086, 69829, 160688, 122642, 204317,
    143069, 88733, 143122, 27219, 222861, 180596, 140658, 74981, 221632, 139056, 261256, 157091,
    47793, 173259, 93508, 118052, 81084, 160810, 75121, 225894, 238931, 139226, 159291, 214679,
    153014, 216087, 165735, 169948, 160901, 160915, 179330, 160934, 160986, 191055, 156895,
    234177, 56181, 180372, 196085, 21185, 104042, 116785, 245959, 157157, 93992, 257746, 161069,
    161082, 153254, 68728, 204691, 72049, 161157, 139342, 21454, 14368, 141565, 166023, 161196,
    161215, 231822, 161225, 238628, 5592, 24902, 249127, 119286, 56622, 72096, 224834, 161376,
    161418, 99134, 227320, 263206, 202534, 48753, 81306, 147374, 68767, 48777, 104386, 194175,
    14804, 75514, 94366, 104451, 226768, 94404, 240163, 166113, 189160, 98077, 14961, 98521,
    70030, 72178, 161520, 224915, 41684, 111492, 247419, 148721, 191394, 255159, 260967, 171955,
    174183, 161573, 112792, 27586, 49138, 161584, 27606, 119166, 111532, 250171, 211886, 163963,
    161637, 228077, 94849, 57346, 33106, 70067, 153948, 219960, 243982, 124075, 39521, 156130,
    146184, 113699, 154080, 212957, 154133, 27658, 179634, 263457, 263479, 43352, 255202, 139970,
    161737, 218477, 33263, 95150, 168241, 29114, 156179, 251073]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [160182, 49505, 76169, 161759, 64892, 135643, 205269, 15870, 221263, 57880, 178049, 263611,
    135704, 226152, 226188, 161850, 156552, 33393, 238171, 156656, 41852, 158277, 231623, 258191,
    49982, 161878, 161897, 128523, 161925, 209528, 264149, 91247, 58308, 182097, 163604, 256306,
    161968, 162003]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [63760, 33945, 28373, 33545, 25037, 63801, 50326, 28417, 134052, 59376, 168354, 28497, 16974,
    65797, 167176, 70580, 59254, 7079, 41987, 29390, 59140, 6940, 7004, 135885, 67999, 155307,
    44327, 64053, 196868, 25056, 355, 173947, 44204, 7090, 28457, 137412, 50454, 59244, 60028,
    66131, 42074, 72861, 127353, 64070, 42403, 44367, 25369, 1256, 164189, 41008, 223582, 188779,
    164052, 34001, 72753, 22927, 50992, 108795, 22879, 28088, 60215, 40996, 175807, 44316, 59292,
    107178, 44786, 32022, 198276, 120834, 66003, 68084, 50559, 17734, 27972, 91704, 34069, 69025,
    50755, 214734, 65057, 160016, 65861, 91734, 69098, 167220, 78770, 194715, 60128, 63840, 44831,
    38590, 173988, 22956, 108778, 45143, 34185, 134173, 117560, 51347, 24136, 169394, 198193,
    40469, 68367, 50495, 25878, 964, 141745, 1352, 25712, 31446, 28718, 59929, 8479, 2788, 1538,
    134301, 51725, 156793, 26478, 92033, 66831, 193698, 96845, 66127, 105985, 50969, 167259,
    66277, 60256, 25920, 1390, 65963, 89693, 43918, 51269, 136066, 218671, 86353, 8699, 86308,
    71147, 190024, 71163, 218685, 195211, 155383, 91989, 216059, 121277, 108597, 60956, 137864,
    46013, 66393, 24661, 182397, 40665, 163765, 19278, 51896, 176402, 23466, 68389, 9912, 10956,
    46828, 233060, 137630, 26614, 69539, 61158, 86757, 66574, 182292, 66246, 3982, 200251, 87466,
    183586, 53317, 41592, 195444, 60189, 38564, 65923, 23197, 59593, 34259, 65198, 60227, 60791,
    164369, 108876, 60373, 180119, 64352, 190002, 209249, 28736, 164430, 71174, 101055, 51552,
    19101, 52030, 98254, 52070, 52089, 114467, 106675, 19853, 189995, 229803, 107306, 211252,
    81801, 20159, 10047, 66473, 136654, 81261, 66931, 53838, 3842, 71536, 35544, 26806, 52915,
    164821, 53019, 52316, 28997, 66579, 103055, 4004, 121550, 198919, 74049, 198836, 71226,
    102601, 203170, 106810, 127954, 68192, 53435, 47662, 11785, 67114, 158610, 125975, 195768,
    185649, 155179, 36185, 72570, 71900, 90279, 36438, 20752, 148265, 85806, 152892, 236016,
    48086, 157117, 199357, 14012, 165746, 113748, 224633, 162831, 72609, 217169, 155568, 111183,
    222237, 221748, 135465, 48851, 254418, 68525, 68942, 57136, 211911, 107561, 75856, 156094,
    100106, 247281, 67676, 257734, 49231, 105069, 213931, 57695, 205971, 67732, 111735, 95175,
    254098, 144805, 148824, 226109, 163898, 49829, 95308, 154407, 111932, 49953, 27830, 166884]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [6786]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [20, 22305, 59392, 22350, 50341, 42334, 65781, 27947, 70664, 59466, 63882, 70639, 50364, 25168,
    22930, 60334, 22851, 208754, 197518, 50845, 119360, 163657, 59971, 192263, 102180, 174436,
    40895, 51450, 168406, 44740, 65905, 74320, 68185, 66502, 140241, 44948, 33768, 25208, 189757,
    91624, 73525, 65232, 64432, 61032, 32223, 23382, 40571, 8615, 51859, 73980, 195063, 87944,
    53001, 53040, 229288, 92944, 114253, 210993, 29749, 209654, 177155, 67418, 111359, 114905,
    239474, 57321, 70681, 76460, 58159, 206190]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [7, 50287, 56, 65781, 126865, 70664, 22490, 27947, 7111, 7153, 68316, 59177, 150449, 31471,
    91539, 64006, 225217, 97892, 40878, 59971, 34541, 22851, 72460, 207076, 17914, 155766, 7122,
    24509, 28608, 86482, 18009, 70962, 119360, 217400, 1010, 44948, 50880, 60334, 189757, 96066,
    34130, 108826, 91624, 66098, 192347, 31699, 212321, 29794, 81216, 117832, 127490, 74298,
    77416, 182555, 152549, 130880, 36391, 13224, 158676, 100585, 111359, 263324, 224980]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22350, 16984, 150449, 65781, 59177, 50341, 70664, 225217, 7153, 68316, 189694, 97892, 59466,
    40878, 31471, 70639, 91539, 65372, 59343, 78665, 17043, 30933, 7168, 28608, 33768, 18009,
    22851, 72460, 68341, 113032, 155766, 140241, 34591, 102180, 86482, 201681, 91624, 44740,
    24617, 164540, 64432, 223597, 217400, 77416, 1010, 22930, 44948, 7477, 120808, 25208, 189757,
    96066, 108826, 108922, 149340, 23382, 40571, 170376, 51859, 42665, 212321, 164756, 146569,
    52909, 74320, 141281, 152441, 152549, 163854, 100585, 149609, 57321, 240064]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [63760, 100715, 22350, 33545, 30873, 28373, 39781, 41987, 42334, 65797, 59254, 28497, 6996,
    155307, 42005, 25168, 189694, 17043, 70664, 64053, 196868, 59140, 67995, 63882, 25056, 25192,
    7079, 44316, 137412, 34001, 355, 70639, 76908, 72861, 33598, 59343, 78665, 25369, 1256, 60028,
    192263, 127353, 42403, 173988, 108795, 119817, 69025, 194715, 72654, 189757, 97844, 28088,
    72745, 50755, 164189, 22956, 33768, 65861, 72963, 59901, 102153, 22927, 23172, 40996, 17734,
    208754, 22879, 65057, 28108, 78774, 65372, 76931, 50495, 964, 66277, 45143, 91704, 34185,
    180193, 169394, 102180, 160016, 41008, 22851, 7557, 158488, 43918, 214734, 25878, 86033,
    44831, 50559, 201681, 28013, 51269, 69098, 69171, 60165, 2788, 60189, 60215, 65923, 22930,
    167259, 174436, 65955, 34069, 44506, 24136, 162933, 18275, 44740, 65905, 33665, 1416, 86353,
    51978, 86308, 76950, 1538, 61402, 175289, 1633, 9721, 216059, 99437, 64432, 23382, 119740,
    130001, 61158, 53879, 146569, 96845, 66502, 192634, 141281, 31589, 38564, 72753, 141745,
    23197, 8699, 71163, 52444, 162314, 71174, 77065, 92033, 52070, 52089, 60956, 65232, 71210,
    73226, 19853, 39906, 223597, 73360, 40665, 96187, 19980, 46828, 78105, 214407, 170674, 147689,
    66944, 159631, 195063, 26806, 74320, 213294, 53019, 229288, 19475, 102601, 203170, 77009,
    157227, 60373, 218360, 28752, 19033, 157289, 164430, 146817, 2973, 98254, 164540, 149340,
    163731, 52115, 61032, 42665, 212321, 149373, 138418, 53657, 164756, 117853, 54406, 106692,
    159584, 81261, 66941, 53838, 28980, 67023, 195540, 35544, 86757, 39133, 61881, 32322, 157376,
    87466, 183587, 68192, 115447, 53435, 136370, 32362, 47662, 77455, 35726, 265459, 185649,
    155171, 236742, 71900, 141460, 130917, 184210, 83448, 85806, 246527, 116371, 13735, 176014,
    202378, 139251, 48086, 70832, 157117, 56079, 67368, 199357, 143719, 48339, 30353, 262448,
    242484, 162527, 107440, 116932, 72609, 217169, 262474, 237935, 67483, 217901, 94179, 111183,
    256664, 80395, 62873, 80545, 57321, 201111, 216817, 257734, 6529, 105069, 238610, 57695,
    111735, 255247, 240064, 70548, 89019, 163055, 181959, 162851, 87204, 163063, 49829, 154407,
    148982, 176184, 238231]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20, 63740, 33945, 22305, 28417, 50341, 50326, 167176, 163657, 28457, 63801, 25037, 44327,
    50713, 59392, 59466, 66131, 164052, 70580, 120834, 70735, 51029, 59376, 212797, 59292, 1010,
    42074, 81396, 198193, 88227, 50364, 59663, 188779, 31446, 51233, 51347, 24245, 60128, 134301,
    51725, 108597, 195444, 44948, 60256, 1352, 76918, 89693, 223582, 34259, 65198, 28718, 65900,
    51450, 40471, 73313, 101055, 121277, 52030, 73525, 69475, 10047, 73980, 3842, 87930, 68185,
    164821, 3982, 121550, 92944, 53317, 41592, 67114, 195768, 209654, 177155, 90279, 20752,
    219553, 165746, 221748, 49231, 187011, 76460, 58159, 27830, 163590]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [63740, 27931, 16849, 33945, 22305, 50326, 68781, 16928, 176253, 59155, 50341, 27947, 50713,
    59392, 66141, 60313, 7433, 50384, 167812, 59663, 72812, 79709, 50604, 59189, 50364, 212797,
    19570, 1004, 68000, 70735, 51029, 68133, 71260, 88227, 70744, 76918, 50741, 51233, 24245,
    65198, 34381, 28718, 78761, 52316, 81335, 17579, 59985, 25552, 129259, 18009, 179937, 51347,
    207076, 51450, 164337, 52016, 192347, 163106, 71452, 168038, 160085, 213149, 78071, 119915,
    52909, 99637, 52978, 92944, 62052, 127981, 164910, 67114, 108221, 90279, 194893, 20752,
    194958, 230800, 56163, 221748, 62839, 137201, 15398, 132827, 49231, 95428, 76460, 58159,
    235803, 253659, 163590]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [63740, 27931, 33945, 22305, 28417, 6940, 50326, 50341, 63801, 167176, 28457, 25037, 70580,
    44327, 50454, 66131, 7433, 86162, 42074, 175807, 70735, 59376, 50364, 64070, 34591, 60256,
    1352, 120808, 18009, 188779, 198207, 195211, 68367, 114467, 59292, 7168, 17579, 38590, 78624,
    34259, 31446, 51233, 65198, 8233, 91989, 121277, 108597, 52316, 53317, 195444, 89693, 107178,
    51347, 28718, 60128, 40469, 41200, 180119, 52030, 229803, 23466, 20159, 10047, 9499, 73980,
    52909, 164821, 3982, 121550, 92944, 41592, 29027, 93045, 102991, 195768, 152441, 265564,
    90279, 20752, 219553, 165746, 100585, 221748, 49231, 67732, 148824, 105148, 187011, 27830]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [63740, 27931, 79449, 16849, 28417, 22305, 63801, 24092, 167176, 25037, 68781, 176253, 28457,
    50364, 68046, 50454, 19570, 34591, 59663, 7437, 70735, 212797, 59985, 60256, 1352, 42074,
    59155, 17579, 66131, 27972, 78624, 86482, 90875, 207342, 34259, 31446, 34381, 40469, 18456,
    121550, 81335, 84620, 76918, 25920, 18009, 179092, 41200, 119201, 180119, 183261, 52016,
    192347, 23466, 120072, 119915, 173103, 52909, 99637, 92944, 74047, 88227, 127981, 152345,
    194893, 162438, 13226, 194958, 198679, 221748, 37706, 49231, 76460, 58159, 163590]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 30875, 28373, 25037, 63801, 28417, 22482, 59376, 70580, 16984, 29390, 65781, 59140, 168354,
    167176, 31301, 59254, 44327, 155307, 28457, 16974, 225217, 25056, 65797, 137412, 140241,
    184567, 67999, 105814, 72861, 150449, 72460, 119817, 7157, 68316, 40878, 31471, 86162, 188779,
    108795, 91539, 97892, 66131, 184436, 28090, 59177, 63840, 18024, 18009, 44520, 107178, 34185,
    22851, 42074, 200852, 50454, 30933, 22927, 96066, 59292, 17952, 38711, 64070, 7168, 86341,
    91704, 34267, 78770, 28943, 65923, 102180, 1256, 31814, 44506, 117560, 44786, 91734, 17914,
    22829, 17734, 175853, 50880, 201681, 31446, 155766, 60128, 8479, 81516, 195211, 68367, 66277,
    34591, 141745, 27972, 108778, 120808, 89693, 18415, 81143, 108826, 51269, 60227, 102162,
    169394, 156793, 182372, 25369, 40532, 25878, 28608, 7477, 1352, 86482, 25460, 86353, 157227,
    1523, 187709, 9171, 52070, 26536, 178461, 10047, 41450, 96845, 99651, 99673, 78869, 35639,
    87466, 102593, 183586, 108166, 195444, 18198, 38564, 8256, 68084, 167259, 19589, 25920, 65963,
    193041, 2712, 60791, 180119, 64352, 190002, 209249, 71147, 218685, 206420, 19037, 34717,
    71174, 101055, 51552, 19101, 121277, 52030, 176830, 107231, 88059, 102518, 201160, 23466,
    107306, 68389, 11039, 214407, 97637, 54406, 30053, 193698, 190203, 246363, 66473, 35473,
    28244, 92413, 74011, 52909, 26806, 152067, 92873, 43973, 92926, 98803, 109434, 217400, 103041,
    103068, 87985, 204061, 30202, 74049, 39231, 77416, 106810, 239724, 10657, 41573, 41592, 40593,
    113963, 93045, 54857, 265156, 109740, 265323, 208873, 256176, 125975, 185649, 55231, 72570,
    157681, 152549, 36438, 20752, 130939, 36580, 219553, 116371, 27274, 217754, 74974, 71993,
    176536, 257798, 93583, 158676, 206090, 236016, 153046, 157117, 48266, 163854, 100585, 211448,
    147122, 224633, 162831, 153238, 253085, 72609, 217169, 14387, 62768, 111183, 14632, 149621,
    94421, 111359, 111580, 41740, 172033, 126439, 100106, 6596]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [63760, 56, 50287, 25107, 126865, 79686, 6996, 135885, 64053, 41987, 25125, 7111, 59244, 355,
    72753, 50326, 44204, 28497, 17043, 42227, 42403, 43918, 65198, 7122, 124840, 44367, 7090,
    120834, 189757, 65057, 34001, 102083, 66003, 24509, 38590, 22956, 125166, 7257, 41008, 25712,
    34069, 86286, 8699, 86308, 45318, 190062, 99482, 140498, 28997, 182292, 7079, 7964, 24315,
    44831, 7623, 34541, 50559, 7675, 50992, 70962, 91624, 168407, 218671, 103027, 164369, 28736,
    163708, 155383, 216059, 113359, 3036, 71452, 9912, 211252, 26614, 69539, 35363, 217442,
    102831, 81261, 185158, 127490, 66579, 115780, 74666, 181104, 254632, 90279, 36372, 36391,
    195986, 93772, 165746, 212443, 135465, 67676, 105069]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [63760, 33545, 100715, 50287, 22350, 64053, 41987, 6996, 70639, 28497, 355, 17043, 164189,
    72753, 65198, 44204, 7090, 42403, 113032, 44316, 120834, 65057, 134173, 28013, 194715, 2788,
    190062, 189694, 34001, 22956, 160016, 50992, 25712, 43918, 65861, 24136, 8699, 86308, 1538,
    115197, 155383, 146569, 53317, 78665, 44831, 41008, 28718, 218671, 77009, 164369, 218360,
    216059, 2973, 24617, 71210, 211252, 81261, 163389, 185347, 115780, 53435, 102991, 141281,
    152441, 36185, 90279, 250804, 148265, 83402, 131294, 93772, 163356, 105069]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [63760, 63739, 50287, 22310, 25107, 135, 135885, 25125, 7111, 42227, 25168, 167826, 22725,
    189757, 7122, 70962, 65861, 124840, 102083, 120834, 7964, 28634, 34510, 226478, 22589, 7090,
    24509, 23173, 59636, 25712, 194039, 60125, 86286, 2728, 164369, 190062, 155383, 140498, 7623,
    34541, 84620, 7675, 7257, 50992, 184670, 168407, 237458, 52406, 108876, 28736, 219127, 175288,
    1993, 115197, 113359, 3036, 211252, 10982, 217442, 10053, 26744, 81261, 185158, 127490,
    163389, 23132, 170699, 115780, 30224, 181104, 109947, 260823, 254632, 110099, 126103, 36372,
    36391, 264128, 13488, 226543, 93927, 214555]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [100715, 50287, 22350, 27931, 22677, 25125, 167826, 17043, 7109, 207342, 70639, 189694, 25168,
    107679, 42403, 43918, 234472, 28634, 22956, 41008, 34510, 194039, 7873, 69098, 226478, 34001,
    50551, 7257, 28013, 184670, 113032, 86308, 1538, 189934, 175063, 25839, 24315, 84620, 7675,
    160016, 25712, 91626, 168407, 206494, 237458, 28738, 200082, 99338, 163708, 115197, 24617,
    71210, 108612, 25814, 26614, 120072, 81261, 30179, 23132, 170699, 30224, 24479, 102991, 68687,
    152441, 157748, 153062, 177428, 27388, 226543, 251302, 212443, 151637, 104358, 197943, 68496,
    258627]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [100715, 27931, 22350, 30873, 25037, 63801, 28417, 120488, 70580, 24092, 44327, 44248, 31301,
    167176, 140241, 17043, 67999, 155307, 25056, 78665, 40878, 189694, 355, 64053, 70639, 50454,
    34001, 64070, 72861, 44316, 33768, 31471, 22851, 7168, 28634, 60256, 7433, 169332, 22763,
    70915, 68046, 50495, 1256, 41008, 18009, 42074, 207342, 44520, 25878, 50559, 22956, 27972,
    78624, 188779, 184436, 7323, 69098, 155766, 38711, 65923, 18415, 214734, 50988, 128798, 7477,
    50880, 90875, 50896, 43918, 107178, 34259, 72986, 65372, 175026, 102180, 86343, 7557, 201681,
    31446, 7873, 24136, 69171, 8233, 40469, 34510, 28013, 8358, 1538, 115197, 189934, 156793,
    22930, 34591, 84620, 1352, 86482, 117560, 108826, 113032, 73296, 86308, 42441, 200082, 1633,
    176830, 38794, 40665, 224439, 120072, 61154, 28244, 81261, 214594, 146569, 52909, 26806,
    107079, 28943, 38564, 160016, 193041, 86353, 41200, 2788, 134654, 19033, 190046, 158531,
    19101, 52030, 35323, 38976, 24617, 114467, 46013, 128931, 40070, 102518, 98777, 23466, 46828,
    20118, 66473, 81895, 20234, 99578, 3345, 195540, 149436, 86757, 196968, 34871, 142333, 103070,
    204061, 244592, 77416, 41573, 62052, 53435, 47662, 23197, 25920, 25460, 65955, 119201, 180119,
    71147, 9687, 163708, 34717, 121277, 192347, 147743, 71210, 97572, 127581, 155145, 32475,
    80943, 26101, 101665, 82203, 10047, 234087, 66941, 66944, 109010, 53019, 156805, 121550,
    185347, 32322, 122080, 35639, 203170, 42099, 10657, 68192, 41592, 77455, 93045, 102991,
    141281, 201806, 208873, 125975, 152441, 88561, 265564, 83098, 152549, 157748, 162438, 237234,
    36580, 151565, 83402, 143214, 230487, 176015, 261620, 79271, 47979, 103815, 139255, 27388,
    171464, 157117, 100585, 113748, 162527, 162827, 263130, 247949, 212443, 217169, 14479, 251314,
    239266, 168221, 222272, 163356, 225246, 41740, 172033, 239677, 49231, 76042, 139847, 186757,
    27666, 220085, 213931, 111735, 240064, 148824, 220566, 63516, 57839, 220509, 27784, 163076,
    232663, 21791, 162694, 203662, 49967, 221959, 58250, 148982, 187025]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [63760, 39781, 28373, 33545, 59376, 28497, 28457, 7109, 196868, 41987, 225217, 86162, 59140,
    7079, 63882, 6996, 17734, 59254, 150449, 137412, 68316, 34185, 127345, 59292, 42403, 102153,
    66131, 72460, 78770, 65797, 25168, 173988, 91704, 119817, 25369, 72753, 108795, 44506, 69025,
    72745, 50755, 65057, 51269, 44786, 65900, 190062, 102601, 44831, 120808, 68341, 91734, 194715,
    198207, 8699, 195211, 155383, 2973, 52070, 52500, 54406, 164189, 22927, 141745, 89693, 60227,
    60128, 77009, 164369, 190002, 218360, 91989, 71174, 101055, 216059, 154626, 61032, 19853,
    212321, 19980, 107306, 211252, 20159, 164756, 67023, 9499, 71536, 96845, 98803, 3982, 217400,
    163379, 74049, 87466, 115782, 29027, 195444, 195768, 36185, 236742, 90279, 169618, 36438,
    13226, 148265, 219553, 116371, 13474, 202378, 93772, 116932, 72609, 111183, 234244, 111359,
    67732, 255247, 105148, 163055, 162851, 163065, 49829, 154407, 240993, 27812]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [63740, 63760, 28373, 39781, 79449, 33545, 78304, 28457, 28497, 59140, 59343, 86162, 63882,
    7079, 59254, 34185, 6996, 119817, 127353, 102153, 25168, 59155, 19570, 66131, 17579, 173988,
    72963, 42334, 65797, 25369, 72753, 22927, 44506, 65057, 18275, 142311, 119915, 176253, 81335,
    44831, 164129, 76918, 147491, 189757, 65861, 69025, 72745, 194715, 44740, 198207, 18456,
    40027, 8699, 73313, 52014, 183261, 52089, 52500, 66502, 54280, 164189, 141745, 179092, 33665,
    52406, 60808, 157289, 122279, 2973, 23044, 19853, 84701, 105849, 42665, 19980, 67023, 233246,
    73984, 229288, 159163, 87466, 102601, 88227, 115447, 126991, 136370, 246338, 197032, 182554,
    194893, 141460, 13226, 148265, 246527, 116371, 202378, 70832, 199357, 143719, 67483, 57321,
    37706, 255247, 162851, 27812, 176184]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [30847, 15, 28373, 50279, 59140, 28457, 41987, 7109, 59254, 225217, 105815, 184567, 59292,
    72753, 175853, 89693, 86162, 81407, 44506, 65057, 182372, 25369, 91704, 147491, 28090, 81516,
    52070, 87466, 30224, 108166, 164129, 25712, 154595, 120942, 1523, 154626, 26536, 108612,
    107306, 54406, 35473, 96845, 98803, 109435, 107831, 74049, 23132, 159163, 107116, 99721,
    115447, 126991, 140582, 142626, 219553, 116371, 13474, 234244, 151637, 104358, 163949, 111359,
    111576, 27694]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [30847, 7, 50279, 63740, 6913, 63882, 7109, 6996, 561, 105815, 65797, 17185, 141812, 78281,
    19570, 96004, 175853, 86162, 81407, 108612, 31413, 41109, 44467, 164189, 59972, 19589, 147491,
    40027, 164337, 147568, 38801, 142036, 173988, 164129, 25447, 25712, 59724, 102162, 151146,
    28738, 34661, 154626, 25679, 167990, 151231, 9499, 245080, 73984, 9507, 96845, 74049, 99721,
    88227, 126991, 188891, 71824, 142626, 262878, 36216, 148240, 141460, 148265, 209160, 246527,
    13474, 193404, 111359, 221780, 151678, 37706, 175412, 191588, 27694]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [63740, 27931, 25014, 6830, 100715, 39781, 22350, 79449, 42309, 30873, 64963, 6877, 120488,
    63882, 38539, 189694, 176253, 78281, 44316, 16916, 31230, 6960, 25168, 16956, 31413, 68979,
    63813, 33995, 78665, 42044, 17043, 70639, 107649, 33598, 76908, 164189, 19570, 1256, 23197,
    76918, 7437, 31836, 179092, 561, 214734, 170045, 1286, 18009, 22851, 227112, 156580, 18319,
    184263, 155720, 515, 43918, 25230, 72688, 28560, 18887, 1191, 77123, 78188, 100725, 28943,
    173988, 84805, 42024, 86033, 70332, 78339, 50559, 59772, 51123, 28013, 44894, 147528, 65325,
    24534, 70339, 28108, 146913, 25620, 76931, 33665, 23234, 119682, 81481, 42089, 41077, 188756,
    114917, 59905, 8233, 29486, 66076, 207352, 164337, 97574, 73226, 84842, 79871, 223873, 114340,
    26407, 40027, 2763, 60373, 149291, 121805, 149299, 76950, 81743, 84556, 168020, 179722,
    147722, 45936, 168038, 128931, 96187, 41200, 180119, 64393, 26478, 192347, 52089, 38801,
    23044, 147743, 35000, 207402, 9776, 81601, 24431, 198366, 97950, 51616, 60569, 176850, 78051,
    77305, 107058, 157450, 142311, 54451, 119915, 152067, 73296, 157231, 73313, 157420, 157434,
    118708, 1633, 189930, 26492, 23315, 52016, 71185, 24617, 170443, 45857, 164540, 129613, 91354,
    8984, 25688, 66838, 61573, 64465, 185362, 10982, 26633, 78853, 61665, 115399, 120072, 35783,
    66471, 73900, 134594, 10136, 152063, 157322, 216909, 10161, 3329, 26771, 109010, 147962,
    87930, 93293, 26825, 43700, 118728, 54502, 35870, 190125, 30146, 113466, 101739, 106004,
    35126, 157472, 182461, 164888, 54182, 152120, 88227, 67071, 226459, 10718, 53435, 26326,
    47662, 122242, 114312, 102334, 163708, 2800, 157289, 24603, 24216, 45833, 138564, 89897,
    130001, 26728, 69221, 47065, 197991, 158571, 158584, 141986, 61762, 90059, 61881, 156805,
    69642, 10443, 198760, 82465, 18742, 195076, 243723, 157376, 87466, 176482, 10573, 151270,
    119064, 91319, 26314, 42099, 185076, 164910, 101864, 26984, 39315, 108221, 88306, 31589,
    107258, 156767, 80935, 82257, 32322, 78869, 11645, 122163, 64604, 77455, 188891, 35726, 85872,
    181022, 154790, 71736, 115828, 91059, 103187, 103206, 77497, 257665, 197632, 54811, 77557,
    155509, 152345, 77612, 148106, 82878, 12525, 4404, 4427, 181120, 190539, 90239, 157663, 82975,
    85290, 165285, 199120, 155171, 12794, 182554, 69756, 36177, 157676, 262878, 91094, 214978,
    36245, 90334, 152482, 160624, 157702, 247815, 83098, 254935, 194893, 120155, 142916, 195099,
    157740, 13045, 157754, 141460, 151388, 157770, 83247, 130917, 79194, 110193, 148265, 122674,
    151706, 83402, 83450, 157797, 55628, 13448, 150315, 157827, 110326, 160785, 178652, 249905,
    74992, 139093, 13735, 27328, 118052, 202378, 213627, 118067, 222865, 233397, 182615, 157878,
    79548, 79308, 260242, 216408, 157900, 139251, 77708, 157923, 259653, 155748, 257325, 101326,
    157974, 196039, 160984, 156895, 234177, 169715, 158070, 217255, 157197, 158089, 237298,
    158117, 191101, 37047, 158149, 131563, 157157, 244670, 113560, 62862, 236560, 219798, 194175,
    217917, 137201, 75525, 233559, 249646, 188150, 27527, 14961, 80559, 70022, 177844, 221780,
    104630, 166334, 39514, 206747, 37706, 234432, 262265, 70154, 191617, 191636, 43897, 260873,
    63417, 226081, 213909, 147234, 251073, 101551, 148837, 158186, 63516, 220126, 148853, 236990,
    91202, 176159, 220499, 133371, 202795, 230977, 39567, 235791, 137384, 232663, 41842, 158277,
    231623, 146254, 23882, 58176, 253969, 215684]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [58250, 166817, 224267, 218884, 33484, 39650, 176184, 161968, 38149, 84000, 187059, 247726,
    79436, 149056, 140164, 158326, 209130, 234606, 146431, 158358, 162114, 91300, 147403, 160222,
    76722, 158381, 89516, 196769, 85605, 241156, 87590, 158409, 114150, 59037, 151094, 159992,
    238327, 90655]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [63764, 22387, 22326, 68781, 64941, 16849, 118209, 27947, 59254, 65797, 59301, 42334, 25056,
    59155, 44257, 44276, 22662, 120523, 50364, 34001, 50384, 16928, 355, 63986, 6996, 59343,
    72652, 217304, 78192, 67995, 64053, 95943, 59272, 127353, 28054, 120333, 7079, 212797, 65852,
    91704, 44831, 72861, 25904, 129259, 65861, 25283, 129309, 72963, 25190, 72812, 173963, 189757,
    72745, 77920, 18217, 22956, 33768, 69025, 65065, 34381, 194715, 45015, 18032, 68000, 1182,
    28647, 44506, 34443, 24136, 44712, 59893, 40302, 81335, 7793, 44960, 59663, 60028, 210797,
    72954, 60165, 102180, 160016, 120827, 25460, 17494, 201681, 84326, 72732, 60750, 192263,
    22837, 65343, 7557, 180193, 51465, 172785, 175026, 7899, 64432, 72761, 17579, 28634, 59999,
    84595, 25552, 22763, 208754, 179937, 60085, 108837, 768, 65372, 8091, 69201, 60345, 2788,
    60414, 45772, 34661, 214382, 65232, 163106, 71210, 19853, 175762, 38675, 141389, 52549, 2414,
    173103, 52909, 213294, 68185, 157077, 30168, 35621, 52369, 43858, 60181, 40528, 72921, 7221,
    126910, 18456, 163693, 86308, 1538, 45666, 175289, 9146, 115197, 113332, 51545, 52467, 163731,
    52115, 78938, 61032, 213149, 197454, 151733, 119219, 46828, 118511, 117853, 46922, 81261,
    226628, 159631, 28980, 233246, 195063, 66502, 99672, 229288, 65594, 127981, 43883, 51638,
    8699, 60808, 180856, 71163, 52444, 2973, 45797, 19169, 51795, 71452, 160260, 84701, 160085,
    40070, 162765, 42665, 205565, 53657, 87854, 78105, 174544, 178372, 147689, 119750, 93257,
    3345, 73980, 73984, 29271, 74320, 107801, 99637, 39133, 159834, 92944, 159604, 73659, 74047,
    109494, 19527, 158598, 121618, 28602, 71690, 3659, 108082, 88036, 242005, 71900, 261949,
    160563, 159637, 251662, 160133, 71962, 217673, 42845, 246527, 100334, 103791, 81084, 186007,
    36751, 181531, 262319, 70832, 199313, 177423, 204535, 262448, 242484, 206295, 162527, 43763,
    256664, 151646, 112699, 247419, 114885, 15398, 57356, 132827, 201111, 154080, 76042, 263457,
    111735, 240064, 70548, 158222, 263611, 87204, 95273, 159065, 159727, 76460, 58159, 89173,
    235803, 91247, 256306, 237334, 159394, 228839, 251387, 154483, 149127, 159737, 95668, 50133,
    67925, 16784]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [22232, 22275, 28373, 6861, 59189, 22574, 33545, 59140, 441, 155307, 168385, 41987, 79709,
    167812, 66141, 60313, 17357, 196868, 59392, 45143, 134088, 28088, 50713, 22305, 70664, 25369,
    65946, 70744, 40996, 70721, 29697, 68135, 51944, 216859, 1004, 136734, 229761, 164165, 65142,
    8417, 102153, 91414, 51229, 119896, 50495, 60213, 65923, 42403, 174436, 100413, 34069, 60128,
    64107, 126834, 19651, 51978, 218360, 216110, 77065, 146817, 107765, 25796, 87802, 212321,
    164756, 146569, 66995, 159103, 244592, 113670, 102601, 119026, 53337, 90287, 12885, 122631,
    85806, 116371, 194958, 56079, 67368, 230800, 56163, 48339, 62847, 48777, 223300, 95428,
    253659, 163590, 58784]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [44096, 22232, 6861, 59189, 33957, 168385, 22574, 24092, 16909, 7053, 63801, 25037, 31247,
    79709, 167812, 22418, 60315, 72864, 78304, 38602, 29697, 68135, 31892, 65016, 25369, 44906,
    86482, 44576, 78901, 216859, 70664, 45143, 207342, 151795, 207076, 164165, 8417, 64107, 86425,
    235513, 184817, 30224, 79712, 136734, 84620, 1140, 81449, 90875, 7862, 7887, 65142, 91784,
    91414, 126834, 209249, 184955, 26021, 155145, 180823, 25798, 167990, 159814, 164756, 3143,
    74298, 35544, 234849, 96845, 201346, 182476, 119026, 84785, 122631, 194958, 56071, 67368,
    192891, 48382, 62847, 166302, 97195, 215820, 212037, 223300, 50010, 58784]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [22232, 22275, 197485, 28373, 33957, 59189, 25037, 24092, 167176, 33545, 63801, 441, 7053,
    70664, 8358, 40878, 65946, 45143, 25447, 17357, 68135, 25369, 60213, 84620, 1140, 86482,
    155307, 65923, 27972, 60315, 78624, 42074, 90875, 207342, 34259, 31446, 7873, 102153, 60956,
    167990, 50495, 136734, 1352, 100413, 72900, 7600, 19651, 2996, 150559, 19717, 105849, 25796,
    212321, 164756, 102796, 53879, 146569, 66995, 96866, 102601, 115447, 216859, 122631, 143122,
    194958, 56071, 67368, 48777, 98077, 27666, 27694, 163590, 150911, 58784]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [22232, 22275, 6861, 59189, 33957, 63976, 22574, 168385, 25037, 24092, 7053, 63801, 78304,
    31247, 40878, 60315, 17357, 86482, 84634, 107031, 68135, 70664, 31892, 80718, 17788, 84620,
    25447, 1140, 100413, 151795, 78903, 23275, 84851, 101079, 65016, 96004, 7622, 65923, 27972,
    90875, 207342, 168925, 164165, 65142, 155145, 129537, 184817, 119896, 30224, 84785, 81449,
    195314, 207076, 7873, 64107, 91414, 78915, 2996, 150559, 25798, 167990, 159814, 164756, 3143,
    146569, 35544, 146851, 234849, 96866, 209879, 182476, 35639, 134625, 152107, 122631, 192891,
    48382, 43072, 158968, 216460, 62847, 209480, 168221, 215820, 212037, 223300, 182893, 50010,
    58784]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [63764, 6861, 16849, 68781, 63801, 25037, 22574, 33957, 43402, 31892, 40848, 59301, 30886,
    65793, 24092, 78304, 42334, 59343, 27947, 76886, 16928, 63976, 40281, 25064, 359, 59155,
    31247, 34001, 50384, 6996, 67995, 146643, 28168, 78554, 7053, 78196, 40878, 59368, 91704,
    60315, 86482, 72861, 127353, 80718, 129259, 85831, 212797, 65852, 18217, 25460, 72864, 151795,
    7862, 64053, 60181, 45015, 81492, 72812, 28647, 25283, 59999, 68000, 107031, 217304, 65016,
    195314, 18080, 176638, 40970, 78736, 51483, 38602, 65343, 78624, 1182, 60028, 173963, 17494,
    65861, 179937, 59893, 102180, 69025, 207076, 72963, 25232, 175026, 146798, 40298, 17332, 7622,
    192263, 81650, 59663, 33768, 25904, 210797, 72954, 7873, 78901, 59724, 187689, 64107, 65372,
    101079, 81335, 60750, 44960, 84620, 7221, 120868, 207342, 51149, 91414, 120951, 71210, 64432,
    86425, 158998, 137485, 235513, 151733, 129639, 53637, 3194, 68185, 66535, 25901, 7793, 84595,
    1140, 81449, 22763, 78886, 72900, 84326, 172785, 73066, 18456, 60425, 158524, 206445, 32081,
    115197, 100977, 145497, 46444, 164694, 34661, 9207, 47283, 79948, 65232, 163731, 52115, 52169,
    84851, 38675, 155145, 45551, 129537, 184817, 46102, 114494, 65456, 159814, 11147, 2414, 3345,
    96866, 35850, 54038, 194126, 183360, 97681, 229288, 129704, 91468, 182476, 30224, 79075, 3658,
    108082, 84785, 40528, 72761, 17579, 72921, 90875, 42189, 65142, 233163, 51638, 126910, 163693,
    1883, 23275, 175289, 98195, 78915, 136111, 38788, 92186, 73525, 150559, 164548, 19169, 142136,
    65445, 180823, 208788, 8953, 197454, 40070, 25798, 119219, 119896, 61585, 167990, 61104,
    46839, 73835, 3143, 66902, 114525, 147689, 119758, 93259, 233246, 73980, 164980, 74298,
    234849, 71579, 53026, 209879, 173197, 187888, 54122, 159604, 73659, 99741, 158598, 119026,
    3551, 41573, 232866, 65594, 127981, 74176, 96946, 79094, 234889, 85156, 245197, 85199, 4171,
    88442, 244253, 251662, 122631, 217673, 4870, 230468, 110290, 13576, 204389, 201376, 243512,
    199313, 177423, 75221, 186248, 48382, 204535, 93859, 56266, 159951, 162527, 225339, 43076,
    221698, 223017, 216460, 136449, 256664, 111234, 62847, 118154, 247411, 114885, 215820, 226863,
    161581, 15398, 212957, 223300, 105086, 57664, 158167, 213997, 158222, 137364, 95273, 159065,
    214200, 50010, 95592, 232004, 156265, 228839, 58784, 50133, 67925]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [44096, 59189, 167812, 22326, 59254, 168385, 63921, 41987, 50364, 22418, 63986, 95943, 70664,
    44276, 28634, 120827, 141206, 72793, 44506, 25414, 45444, 16909, 64267, 44831, 25552, 160016,
    7591, 718, 108837, 768, 126834, 28980, 213294, 96845, 41109, 79712, 45132, 22956, 72745,
    30908, 86308, 209249, 2788, 60414, 176695, 52444, 155371, 174607, 125251, 46749, 73404, 46828,
    185300, 164756, 159631, 35544, 180993, 73465, 73717, 70797, 12394, 146471, 42845, 75014,
    56071, 67368, 251501, 166302, 97195, 28338]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [6794]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22326, 40764, 158453, 63921, 70317, 168385, 50364, 158469, 64981, 159752, 22662, 41040, 22418,
    50454, 105815, 95943, 7819, 24136, 120333, 7079, 120523, 96004, 86052, 31985, 22956, 120827,
    100413, 112945, 44616, 50988, 128798, 41109, 160016, 25447, 42074, 7557, 768, 30908, 120909,
    180856, 2788, 51545, 77324, 148012, 79712, 28634, 44906, 17788, 45132, 164129, 27994, 72745,
    72994, 60808, 60414, 155371, 121244, 125251, 2973, 189938, 146569, 28980, 52909, 99637, 92944,
    35621, 222365, 42845, 242484, 168221, 70129, 159366, 182893]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [30847, 39799, 22380, 63921, 158437, 50364, 22794, 41987, 17199, 64981, 159752, 158453, 70317,
    105815, 7819, 86142, 158469, 50454, 41040, 64267, 125161, 120827, 44616, 128798, 60128, 84386,
    84410, 86052, 25385, 100413, 42074, 137738, 45444, 77324, 79712, 44906, 141812, 141206, 90890,
    27994, 72745, 72994, 30908, 51931, 19651, 52522, 3842, 227274, 99637, 10308, 35082, 90092,
    148012, 146471, 90416, 260920, 27587, 70129, 246831, 191604, 27676, 168256, 182893]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22387, 22275, 22326, 64941, 63801, 25037, 33957, 31260, 78304, 167176, 31247, 70700, 6913,
    24092, 41109, 120523, 359, 59155, 6996, 50454, 120333, 22662, 67995, 34001, 95943, 64053,
    40878, 80718, 127353, 217304, 22956, 105815, 120827, 96004, 22930, 1140, 17357, 50896, 65955,
    72827, 8358, 81335, 65852, 86482, 25460, 100413, 31446, 17564, 60750, 27972, 65343, 78624,
    33768, 151795, 150979, 7440, 128798, 175026, 18031, 17579, 86343, 17494, 113032, 155766,
    141812, 164129, 90875, 195314, 34259, 84326, 169332, 43810, 69098, 24136, 160016, 18415, 7557,
    207342, 201681, 7873, 168925, 65372, 40469, 7899, 51465, 18150, 68046, 71210, 149862, 137485,
    40665, 28634, 84620, 1352, 25447, 42074, 50988, 59724, 72994, 1398, 28738, 115197, 65232,
    8884, 127581, 46634, 52549, 26671, 102796, 2410, 118512, 147689, 20234, 146569, 233246, 52909,
    126991, 41223, 40528, 102180, 29589, 18420, 222531, 120909, 23275, 60425, 164430, 92027, 2996,
    34661, 107750, 64432, 61046, 84701, 8953, 32475, 25798, 81775, 118476, 98777, 20118, 147929,
    114525, 86751, 47074, 214594, 3345, 245080, 73984, 86757, 183342, 96866, 142333, 103070,
    229288, 244592, 73651, 74049, 158598, 62052, 148012, 72921, 41008, 22763, 72900, 19651,
    160007, 1538, 42441, 26416, 158531, 121277, 47283, 25679, 150559, 19717, 51848, 155145, 40681,
    119219, 167990, 54353, 120011, 3143, 151231, 226628, 93257, 32314, 224161, 42735, 11413,
    82435, 159604, 155221, 182476, 35621, 35639, 19527, 134625, 71690, 65594, 102991, 213076,
    125419, 106858, 192740, 152441, 122631, 207249, 13226, 83313, 148303, 184210, 141672, 127030,
    88837, 209160, 159241, 100334, 140658, 234975, 152917, 79271, 159289, 156832, 27388, 75223,
    163534, 36982, 191055, 240583, 93859, 242484, 162527, 122974, 216460, 93992, 209480, 104386,
    264934, 168221, 226863, 240685, 148773, 243609, 33106, 259238, 156128, 70129, 156154, 27694,
    33200, 57664, 111735, 158163, 111785, 15810, 159347, 57839, 156223, 263615, 95273, 27784,
    37884, 182893, 95503, 38160, 237335, 87578, 129223, 158867, 67925]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22232, 63764, 16849, 118209, 197485, 68781, 70580, 59301, 7053, 16928, 7079, 84634, 63986,
    59343, 42334, 210797, 25056, 72861, 129309, 34381, 44276, 155307, 65946, 60315, 65923, 25904,
    194715, 59254, 65797, 212797, 60181, 45015, 208754, 59893, 8091, 54431, 66995, 441, 50495,
    192263, 136734, 7477, 189757, 65861, 25483, 69025, 72745, 72963, 768, 78903, 163693, 184480,
    98179, 60956, 26021, 163731, 219094, 105849, 213294, 53148, 18217, 7221, 7600, 60085, 102464,
    19033, 175289, 183261, 2973, 149340, 100798, 162765, 246335, 42665, 46828, 195540, 26806,
    29271, 99672, 74047, 32186, 28602, 107079, 127981, 108082, 77475, 216859, 143122, 42845,
    81084, 181531, 160944, 206295, 48777, 27586, 49132, 132827, 201111, 154080, 212957, 27666,
    87204, 159065, 159727, 256306, 154483]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [63764, 118209, 16849, 68781, 59301, 31892, 7053, 17185, 50384, 27947, 158469, 84634, 16928,
    59343, 63986, 25056, 1182, 42334, 158453, 78192, 210797, 72853, 159752, 65016, 129259, 34381,
    60315, 44616, 40298, 44276, 65793, 25904, 60028, 129309, 212797, 60181, 208754, 173963,
    189757, 65861, 25283, 59893, 172785, 91784, 40970, 46086, 127981, 192263, 17788, 112945,
    72963, 78903, 146798, 126910, 184480, 163731, 84851, 45551, 42665, 87854, 18217, 45015, 7221,
    81449, 207076, 233163, 9674, 52444, 175289, 45797, 92186, 65445, 71452, 38675, 180823, 197454,
    129537, 25851, 46171, 77324, 159814, 164980, 146851, 29271, 68185, 99637, 53026, 99672,
    209879, 187888, 92944, 30224, 152107, 41573, 46366, 108082, 146471, 4656, 186007, 181531,
    262317, 199313, 177423, 160944, 68709, 206295, 43072, 158968, 151646, 62847, 62970, 215820,
    161581, 212010, 132827, 212037, 212957, 27666, 105086, 203048, 256306, 228839, 50133, 16784]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 30847, 39807, 22232, 31301, 63986, 17185, 25056, 70645, 31471, 65793, 7109, 50880, 172733,
    65946, 7168, 30969, 84634, 44583, 147568, 193, 140241, 68075, 64256, 18217, 1361, 25483,
    102485, 98179, 108612, 107765, 147808, 34591, 7477, 25904, 120868, 25306, 117560, 86353, 9674,
    9687, 38794, 34674, 234087, 127643, 195540, 149436, 146851, 68185, 121550, 64563, 107079,
    41573, 85133, 216859, 146471, 156000, 39398, 36216, 148240, 160144, 162438, 143122, 263206,
    193404, 233610, 233620, 41740, 212010, 201111, 175412, 154080, 212957]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [7, 30839, 16849, 39807, 16928, 7053, 27947, 17185, 42334, 158469, 31471, 351, 65016, 60181,
    30969, 81449, 84634, 208754, 44583, 59893, 41088, 212797, 60028, 72802, 25483, 126910, 189592,
    136366, 195444, 108082, 7477, 120868, 120747, 9674, 84540, 147568, 192374, 46619, 25851,
    149411, 87854, 147765, 68185, 53026, 74047, 107079, 88287, 39240, 41573, 85133, 77475, 20488,
    152297, 146471, 236737, 4656, 163630, 162438, 79532, 265118, 233610, 212010, 132827, 212037]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [30839, 64931, 16849, 63801, 25037, 33957, 22794, 31892, 78304, 40764, 76886, 16928, 63921,
    43402, 24092, 6913, 42334, 31247, 59155, 7053, 30886, 158469, 6996, 65793, 78192, 41109, 351,
    359, 31470, 127353, 158453, 44616, 129309, 64981, 159752, 50454, 105815, 84634, 151795, 25283,
    7819, 41040, 60315, 72802, 7440, 70317, 17332, 38716, 100413, 195314, 210797, 17564, 120827,
    86482, 18096, 40878, 31985, 45015, 27994, 65016, 23156, 18031, 80718, 96004, 60028, 18401,
    90875, 40298, 41223, 17579, 65852, 160016, 179150, 208754, 59724, 146798, 40970, 84386, 43449,
    141812, 30969, 1182, 7557, 207342, 128798, 207076, 120951, 189592, 84851, 101079, 7793, 17788,
    81650, 7221, 25447, 78624, 86343, 81449, 90687, 25306, 72954, 72994, 172785, 233163, 41088,
    137485, 212797, 60750, 38560, 86052, 84620, 164129, 41008, 42074, 126910, 84540, 34661, 51795,
    46619, 40649, 32171, 178427, 19981, 3122, 3143, 106713, 68185, 136366, 30224, 138593, 127973,
    3658, 108082, 102991, 113620, 78736, 95982, 40532, 84595, 1361, 22755, 72900, 29589, 1398,
    24412, 136111, 47283, 92186, 73525, 150559, 164548, 52169, 69456, 84701, 155145, 180823,
    208788, 8953, 197454, 40681, 25798, 179878, 9857, 101101, 25851, 20120, 46837, 77324, 149410,
    147929, 10005, 87854, 73841, 118511, 35377, 3194, 147765, 114525, 69571, 47555, 118512, 11273,
    146569, 46259, 233246, 10267, 183342, 92903, 114595, 53026, 96866, 40124, 142199, 97681,
    155221, 190133, 74049, 182476, 134625, 53299, 216322, 41573, 148012, 157511, 52392, 96946,
    74593, 130497, 146471, 4588, 90400, 79532, 138959, 88837, 209160, 110290, 150661, 111234,
    41645, 177832, 260832, 260947, 114885, 226863, 240685, 101892, 114967, 173442, 94882, 132827,
    212037, 70129, 248643, 223300, 105086, 33200, 95100, 158857, 205246, 158167, 213997, 57754,
    133303, 168256, 137364, 150238, 178114, 95273, 159366, 76466, 182893, 58278, 83964, 208638,
    254157, 228839, 176212, 50133, 95707, 67925]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [63764, 68781, 22387, 39799, 22326, 34001, 27947, 25056, 95943, 59301, 67995, 120523, 60181,
    18217, 65142, 28168, 78554, 129259, 50988, 217304, 38602, 72963, 51465, 187689, 59893, 64432,
    46086, 22662, 64053, 102180, 33768, 120868, 81492, 84326, 69025, 65372, 65232, 163731, 71210,
    40665, 45551, 52909, 84785, 120333, 192263, 25460, 91414, 120909, 1538, 45797, 9207, 65445,
    71452, 38675, 42665, 46169, 120011, 147689, 187888, 73651, 35621, 35639, 46352, 217673,
    141672, 62847, 168221, 161581, 33106, 212957, 156160, 105302, 203048]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [63764, 22380, 39799, 187323, 158437, 17070, 40281, 25056, 34001, 27947, 273, 17199, 59368,
    67995, 60181, 22574, 59301, 28168, 120523, 170059, 129259, 84326, 65142, 78554, 84410, 85831,
    78732, 38602, 72745, 59893, 64053, 70715, 51483, 7622, 25385, 34534, 33768, 120868, 25460,
    34333, 179937, 19618, 125270, 65232, 163731, 61070, 46086, 61585, 65456, 243802, 59343, 29171,
    101944, 38591, 192263, 41235, 65343, 125161, 81492, 137738, 719, 30908, 137959, 218360, 8744,
    32459, 9207, 38788, 65445, 51848, 38675, 45551, 73835, 26186, 11147, 86091, 96647, 248446,
    147689, 227274, 194126, 187888, 91468, 46352, 244253, 217673, 13576, 62847, 261340, 183938,
    106980, 246831, 246832, 203048, 239834, 50010, 158867]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [22387, 39807, 22326, 22275, 22465, 273, 44410, 120523, 17185, 31446, 95943, 44276, 22662,
    51335, 129259, 84326, 7516, 22930, 33768, 25460, 155791, 18150, 175026, 40469, 34806, 64053,
    65343, 34333, 50988, 51465, 8214, 134447, 65232, 71210, 149862, 69623, 29171, 41235, 102180,
    1352, 120868, 719, 30898, 120909, 147568, 1538, 2246, 38794, 40042, 52178, 46634, 51848,
    40665, 102796, 147689, 164638, 194126, 53239, 35639, 118843, 19539, 39240, 195444, 53479,
    152276, 12431, 236737, 163630, 140603, 168221, 156128, 166535, 137310, 58014, 27784, 148896,
    158867]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [63764, 22227, 39807, 59198, 23999, 187323, 40281, 277, 17199, 170059, 44276, 44410, 385, 72745,
    84410, 137738, 69025, 78732, 70715, 101944, 38602, 22930, 18150, 34806, 313, 78554, 25385,
    25392, 18033, 120868, 117545, 155791, 125270, 189868, 65445, 45551, 46086, 243802, 38591,
    41235, 1352, 125161, 81492, 34333, 719, 8214, 137959, 8744, 38788, 142136, 100798, 40042,
    19837, 19852, 77103, 40665, 46169, 26186, 68876, 92721, 248446, 147689, 227274, 85742, 187888,
    19539, 39240, 195444, 46352, 48735, 261340, 106980, 252755, 244100, 248027, 246831, 246832,
    216719, 256532, 166535, 85951, 59043]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [7, 27931, 50279, 64941, 30875, 50327, 68965, 22490, 120488, 135, 38539, 59500, 17413, 167176,
    31301, 44327, 65797, 29369, 167165, 150449, 22432, 25168, 50376, 6960, 16956, 140241, 7157,
    44391, 105815, 7109, 97892, 25190, 41040, 40229, 25369, 28054, 40878, 126811, 207342, 7291,
    44257, 90687, 98938, 201681, 25483, 151795, 227112, 106614, 164040, 29186, 40931, 179179,
    50896, 44583, 22962, 102180, 19589, 84620, 25520, 17651, 120747, 34591, 65335, 18009, 86162,
    34510, 489, 98159, 98973, 86341, 25920, 86482, 25460, 25712, 24563, 194039, 125003, 128798,
    60227, 102162, 76908, 107679, 25878, 175853, 50880, 25306, 80766, 38564, 7168, 69066, 7477,
    193041, 24163, 184670, 17880, 78770, 28943, 30933, 18913, 34319, 175838, 51335, 64256, 72443,
    22956, 18415, 25728, 105835, 64070, 40532, 28634, 29486, 24136, 24315, 51457, 60417, 34717,
    115197, 113846, 151833, 151926, 184919, 23280, 206420, 190046, 73492, 101055, 182372, 108612,
    19773, 65325, 164264, 84801, 25754, 34620, 151900, 225671, 86353, 81516, 157234, 220856, 2769,
    99338, 218685, 99359, 184973, 52016, 213230, 98179, 19681, 38794, 154626, 26538, 25679, 31713,
    29785, 2712, 193604, 160007, 147568, 151595, 19664, 173719, 197975, 98224, 64406, 35300,
    125124, 98039, 52750, 35473, 81261, 106422, 10233, 20390, 82465, 244592, 108678, 30224,
    256350, 77416, 64591, 96381, 142036, 113963, 112445, 85133, 112449, 9610, 108220, 184836,
    114312, 155442, 152138, 25839, 155351, 26101, 102518, 46158, 106777, 187794, 78988, 107062,
    80972, 197816, 224439, 84732, 41450, 138196, 107786, 152041, 146971, 81895, 3785, 24675,
    30080, 66995, 9499, 30106, 26771, 119915, 9507, 152065, 10298, 98803, 99673, 201917, 4004,
    175899, 11506, 107366, 229106, 88189, 30179, 30202, 23132, 35657, 24479, 102949, 122123,
    73685, 53299, 10652, 151546, 39240, 128824, 29027, 122238, 26970, 195444, 35247, 176925,
    164910, 99772, 89816, 51709, 107231, 25814, 79973, 107292, 98777, 66838, 23466, 86661, 82203,
    81066, 20118, 10982, 160437, 92425, 197991, 42688, 52909, 211218, 69625, 164638, 52978,
    190334, 35868, 122321, 159103, 185191, 82036, 32649, 107352, 102572, 71633, 151583, 74049,
    152092, 35621, 53292, 106810, 96385, 122242, 88306, 130505, 193801, 265508, 134996, 220682,
    145768, 199028, 155515, 88479, 116168, 118605, 235902, 192712, 152396, 145805, 12725, 193832,
    125975, 88535, 152441, 152458, 88561, 4587, 265564, 67206, 194347, 257687, 36266, 152499,
    265581, 259798, 90368, 242931, 198371, 126061, 126072, 152549, 157748, 122609, 55474, 152604,
    207249, 264258, 245290, 74839, 217673, 165527, 236805, 152716, 36580, 127030, 152746, 110270,
    152757, 83416, 255966, 131069, 222861, 86997, 110348, 152847, 116481, 211370, 71993, 181393,
    141490, 116539, 260233, 229174, 139163, 75051, 110486, 171394, 103791, 247137, 165672, 47911,
    152972, 93583, 75121, 249062, 36725, 153046, 265008, 262038, 242478, 255070, 177428, 153103,
    13897, 27388, 240548, 116731, 68286, 242343, 257148, 103941, 114032, 103989, 14057, 211448,
    226543, 122983, 110942, 204658, 207991, 228481, 153254, 169782, 78470, 200423, 153338, 246631,
    261154, 107693, 223100, 153354, 258520, 5592, 69983, 265032, 139431, 67507, 236900, 14571,
    106476, 111197, 147370, 64822, 155188, 249164, 75474, 229091, 247981, 144267, 153461, 75540,
    153484, 153520, 14895, 163949, 118155, 5840, 5870, 239266, 153567, 253758, 153621, 153635,
    114879, 117250, 43224, 129147, 263268]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [191409, 151664, 40336, 153833, 126427, 41740, 15377, 172033, 153919, 104916, 113816, 153935,
    65727, 175412, 154032, 15474, 226970, 154080, 154096, 154118, 212957, 139847, 21700, 154147]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [25016, 6830, 63739, 28373, 24014, 22310, 136254, 118209, 63801, 102059, 22326, 31260, 28417,
    28457, 168354, 70580, 193, 188286, 64981, 63840, 22677, 22589, 25107, 225598, 120523, 25037,
    120504, 22531, 22662, 188779, 16916, 167826, 107178, 158462, 16974, 441, 65853, 70653, 59848,
    31216, 25125, 72919, 29909, 155722, 141745, 64084, 155766, 7675, 7321, 234472, 34267, 67999,
    31471, 7257, 89693, 17753, 78339, 60125, 51193, 168407, 22725, 7752, 38711, 18217, 120827,
    91704, 117560, 22977, 189188, 91816, 91757, 184567, 107649, 7623, 27972, 42074, 108826,
    172776, 23217, 200852, 19033, 59448, 18198, 18024, 22927, 28608, 60256, 31446, 237458, 42441,
    226478, 19101, 192347, 175063, 150559, 11538, 50454, 31985, 1191, 60085, 168925, 65035, 8647,
    51638, 120942, 209249, 28736, 73752, 156732, 51552, 26492, 102396, 35000, 106735, 188855,
    197611, 53727, 28244, 32668, 73651, 66597, 12057, 176683, 41573, 81113, 54572, 93045, 77465,
    93460, 7733, 28568, 18032, 45038, 1352, 1256, 100413, 176621, 102464, 119201, 180119, 102485,
    68469, 3004, 92152, 26496, 121006, 146555, 2274, 107765, 92587, 60549, 68389, 172942, 102751,
    64488, 10047, 26186, 10053, 2369, 11181, 66473, 187844, 32588, 93257, 47065, 67023, 3345,
    245080, 90995, 190125, 217402, 103041, 151245, 11478, 226617, 201787, 213198, 18742, 170699,
    12029, 31084, 35639, 112424, 64563, 53337, 3575, 113488, 40593, 54303, 53449, 212941, 109187,
    160076, 54826, 54857, 116116, 103417, 208873, 256176, 109947, 185649, 72570, 157681, 254632,
    155529, 27201, 177250, 36300, 165396, 148233, 126103, 36372, 36438, 265371, 30291, 27219,
    103660, 23665, 209160, 264398, 55610, 180596, 244066, 140658, 114736, 118071, 206090, 153062,
    100585, 131515, 116785, 251302, 161069, 143985, 32921, 233547, 177534, 62768, 81306, 104358,
    183945, 111359, 235067, 153818, 107909, 124075, 6596, 27644, 94981]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [29123, 22232, 22275, 59220, 135885, 59140, 7038, 59292, 65923, 29571, 7122, 155306, 102083,
    42227, 193565, 124840, 24509, 34541, 66141, 17734, 70962, 63813, 50495, 100373, 28090, 65884,
    64296, 113048, 3036, 140498, 120333, 22829, 65946, 7964, 33686, 65963, 50994, 31814, 91734,
    60128, 19651, 195211, 71174, 9171, 113359, 71199, 66189, 107306, 2346, 101194, 102831, 26744,
    92413, 71529, 74011, 92926, 99637, 172984, 32630, 164888, 243723, 108166, 138593, 67114,
    160123, 260823, 110043, 247815, 185717, 222740, 36391, 264510, 36555, 116369, 13488, 188958,
    263755, 114031, 171527, 110863, 147122, 241909, 68728, 214555, 107471, 99134, 57356, 243982]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [22232, 22275, 100715, 22387, 59254, 59142, 44276, 217304, 59292, 65923, 147491, 29571, 81407,
    44506, 155306, 65946, 28090, 8479, 195211, 29469, 120333, 50495, 66131, 31814, 65884, 7873,
    69098, 113048, 32403, 24617, 63813, 65963, 28005, 60128, 19651, 1512, 71174, 71199, 24412,
    73785, 71210, 120072, 127879, 74011, 92873, 11470, 164888, 142242, 243723, 122080, 11690,
    108166, 138593, 64604, 129799, 242007, 140582, 160123, 110043, 247815, 217737, 116371, 147122,
    68728, 99134, 57346, 243982]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [22218, 6832, 135887, 59142, 29150, 6986, 27988, 7038, 28496, 65833, 29571, 7122, 59292, 64059,
    120834, 25390, 70962, 193565, 50990, 8288, 7052, 155306, 42227, 24509, 81407, 100373, 28090,
    64296, 51920, 32403, 120333, 22613, 59783, 96214, 34175, 28005, 38667, 45640, 198872, 3036,
    136121, 52967, 126968, 102639, 7964, 173976, 33686, 50994, 84829, 28024, 738, 28203, 77014,
    23276, 8730, 195211, 2808, 157268, 71174, 9171, 210733, 113359, 24412, 98300, 114402, 2346,
    101194, 26744, 32630, 11470, 126926, 164888, 11690, 67114, 106873, 110043, 222740, 264510,
    36555, 217737, 55633, 114031, 237298, 110863, 241909, 107457, 166038, 57356, 105040, 154189]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [22387, 23999, 100715, 44276, 27988, 64059, 29171, 59783, 120834, 173976, 25390, 81407, 155107,
    155306, 17199, 34175, 28090, 50990, 28024, 8288, 8479, 29469, 84829, 65884, 28005, 7873,
    69098, 154595, 41088, 120909, 45640, 32403, 24617, 136121, 52967, 67114, 22819, 7964, 45015,
    1061, 50994, 31814, 742, 103014, 77014, 9674, 1512, 8730, 221359, 210733, 24412, 98300, 11135,
    120072, 92922, 11470, 126926, 142242, 122080, 11690, 140582, 155941, 12981, 36555, 217737,
    171366, 241909, 166038, 193406, 233559, 57346, 243982, 105040, 139944]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30847, 6830, 22275, 63801, 22387, 31260, 100715, 24092, 63986, 28409, 16916, 59214, 31216,
    65974, 68075, 120523, 22662, 120333, 78665, 31471, 81407, 7557, 44276, 17185, 147491, 90875,
    155766, 230377, 441, 29171, 34220, 29469, 34259, 155791, 8288, 31446, 51139, 91757, 72986,
    18150, 50454, 117560, 108826, 154595, 150559, 22930, 50559, 27972, 1061, 81498, 41008, 43810,
    135960, 154665, 70639, 60750, 28568, 26383, 1784, 120763, 69017, 31353, 23199, 42074, 51638,
    206494, 180119, 164337, 61378, 68469, 29980, 24412, 1746, 34674, 23356, 102275, 107765, 7964,
    95892, 1191, 72919, 1256, 120909, 79786, 24617, 30059, 234087, 127879, 154773, 96845, 155862,
    11538, 113942, 41573, 127518, 126991, 54574, 112579, 109532, 147840, 101944, 1352, 28005,
    19651, 229704, 102464, 69422, 2996, 192347, 19909, 167955, 134381, 68389, 66851, 172942,
    82160, 73850, 120072, 10047, 136120, 52754, 11171, 70411, 66473, 28244, 93257, 66941, 145570,
    146569, 52848, 3345, 92830, 73984, 147962, 224161, 66554, 68891, 190125, 109435, 11470,
    217402, 87985, 52341, 126926, 11561, 54149, 142242, 18742, 122080, 12019, 64563, 99721, 53337,
    53382, 113488, 62052, 39262, 93045, 84768, 65631, 140582, 155941, 155957, 147027, 142626,
    55178, 155972, 213598, 12816, 165396, 148233, 160144, 237234, 64689, 204317, 141672, 143122,
    27219, 209160, 143173, 23685, 71974, 258980, 5066, 228512, 104358, 14724, 117124, 48827,
    243152, 228603, 111359, 148566, 213806, 104554, 148668, 260843, 98521, 80596, 166235, 178918,
    220770, 221780, 23818, 57346, 212050, 231581, 136500, 6596, 43352, 139944]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [28373, 22232, 25014, 24014, 28417, 22326, 188779, 41109, 28457, 70653, 107178, 90693, 25121,
    29571, 120504, 17043, 141263, 22977, 34001, 65923, 22763, 89693, 64084, 65884, 66076, 59931,
    167826, 65852, 8316, 193, 217304, 184567, 59448, 63813, 50495, 18319, 60256, 60003, 7257,
    72687, 50988, 113032, 237458, 73795, 79515, 95943, 65946, 18217, 22927, 7623, 164129, 160016,
    120827, 22851, 245561, 120942, 28738, 66171, 84556, 145538, 52070, 156767, 2274, 71210,
    103070, 243723, 112424, 12057, 3575, 64604, 40593, 77465, 138515, 54857, 242007, 254632,
    36372, 30291, 103660, 55610, 180596, 70030, 225246, 111576, 206747, 189419]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [39807, 22232, 22350, 25014, 23999, 63882, 6913, 22326, 41109, 176253, 188779, 134183, 7715,
    38508, 7259, 70653, 34001, 17043, 65852, 22763, 22977, 44316, 141812, 84634, 22851, 64084,
    141263, 66076, 41088, 8706, 73795, 63813, 44467, 19570, 80718, 8436, 18319, 96004, 193598,
    120827, 113032, 114917, 40027, 41200, 237458, 1538, 71210, 217304, 167826, 160016, 1286,
    50994, 146913, 120728, 151146, 28738, 35000, 11135, 151231, 81909, 127643, 149470, 147808,
    182461, 12057, 10718, 108082, 242007, 146471, 39396, 36214, 141460, 13331, 83450, 88837,
    193406, 80559, 70030, 148773, 163356, 225246, 206747, 189419, 201111, 127277, 191588]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [23999, 63739, 24014, 22326, 28417, 6913, 44430, 25107, 25121, 188779, 38508, 78321, 25390,
    70653, 120504, 25539, 8316, 64230, 64059, 7733, 89693, 155107, 114917, 125582, 8531, 22589,
    22725, 28024, 65035, 41088, 8479, 170232, 2274, 59448, 167826, 22531, 7752, 120834, 7257,
    64084, 8134, 84518, 50988, 22977, 1405, 237458, 8851, 193, 22927, 7623, 120827, 119201, 9674,
    28736, 102485, 8730, 8556, 23371, 187432, 10053, 187844, 47065, 28980, 118558, 20314, 213198,
    190130, 12057, 176683, 138525, 109187, 54857, 12981, 23665, 143218, 216574, 193406, 245770,
    94445, 235067, 15142, 75822, 124075, 94981, 111683]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [39807, 25014, 23999, 158437, 126865, 24014, 63882, 31209, 6913, 31247, 188779, 41109, 25390,
    7715, 38508, 7259, 59931, 64230, 34003, 78321, 17043, 2293, 64059, 141812, 59814, 22991,
    41088, 8479, 8706, 2274, 167826, 64031, 212797, 7752, 96004, 120827, 50994, 65035, 40027,
    237458, 209249, 217366, 45773, 8851, 23371, 38870, 59448, 22748, 22927, 18319, 7623, 164129,
    160016, 1361, 9674, 150016, 28738, 8730, 187837, 175593, 151231, 127643, 3822, 149470, 147808,
    39396, 36214, 79178, 148265, 13331, 36621, 30291, 107697, 216574, 62862, 193406, 257200,
    132462, 148773, 206747]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [25016, 6828, 169378, 63739, 24014, 22310, 118209, 22387, 100715, 102059, 22326, 23999, 28417,
    16916, 22677, 25107, 188286, 193, 108753, 120504, 120523, 7752, 70700, 64059, 17199, 59783,
    22662, 22531, 65853, 31814, 70653, 16974, 167826, 29150, 7733, 81407, 519, 441, 173976, 27988,
    34175, 50654, 102096, 155324, 120834, 18333, 155766, 328, 25390, 7257, 7321, 155107, 184567,
    22725, 7673, 234476, 34267, 28481, 8134, 28024, 22819, 172776, 8316, 1581, 24412, 155306,
    59448, 18198, 18024, 22927, 7623, 45015, 84829, 84518, 50990, 22977, 23217, 200852, 91757,
    168407, 8296, 103014, 28736, 25987, 22748, 7964, 17788, 23199, 120827, 28005, 44786, 51193,
    18146, 114917, 8479, 77014, 237458, 42455, 155388, 32403, 170232, 2274, 11538, 1061, 117560,
    108826, 742, 162933, 65035, 117667, 79620, 120909, 31563, 38667, 9674, 45640, 2800, 8531,
    60977, 197611, 109104, 61665, 234087, 47065, 125709, 9487, 118558, 52967, 66554, 90995,
    164993, 32668, 190130, 142242, 99721, 122129, 176683, 102639, 93460, 45038, 1448, 81703,
    102464, 119201, 155472, 64228, 53515, 26496, 25690, 98300, 93183, 81211, 167955, 9386, 68389,
    172942, 188855, 115388, 61695, 193255, 64488, 26186, 136121, 172956, 187844, 216909, 28980,
    3345, 127879, 245080, 154773, 96845, 92922, 142178, 11443, 217402, 151245, 11478, 126926,
    213198, 254770, 170699, 12029, 157378, 250772, 66597, 118843, 11690, 3575, 53382, 113488,
    74130, 42528, 39262, 93045, 44066, 4125, 109187, 248696, 54849, 109715, 4368, 130656, 142708,
    254632, 27189, 222365, 12981, 20677, 36372, 13263, 118612, 143122, 209160, 116464, 106924,
    245326, 118071, 56081, 191015, 177486, 21153, 239245, 131515, 116785, 14202, 14222, 241909,
    211580, 202510, 177534, 166038, 193406, 146612, 245770, 233559, 111359, 236260, 30582, 15142,
    15203, 208308, 202625, 6596, 105040, 27644, 223284, 139944]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [22222, 6832, 225598, 120541, 135887, 25037, 6884, 17097, 28373, 28457, 168354, 31260, 158462,
    70580, 6986, 67999, 31471, 59292, 91704, 64296, 7052, 29571, 64084, 189188, 31216, 72919,
    155722, 188779, 100373, 107192, 91816, 19033, 22613, 42227, 176621, 25331, 51638, 209249,
    3036, 28496, 59142, 28608, 18032, 141745, 100413, 28203, 23276, 102485, 73771, 157268, 221359,
    51552, 192347, 92101, 114402, 26671, 2346, 101194, 26744, 66473, 93259, 67023, 32630, 126968,
    73651, 12043, 53323, 3659, 32396, 162995, 222740, 36438, 55633, 108262, 116633, 157146,
    104332, 256513, 154189]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [30847, 22222, 6800, 59108, 22275, 225598, 28373, 28457, 17097, 63801, 31260, 188779, 200669,
    64084, 230377, 31216, 31471, 154595, 28496, 50454, 101944, 27972, 41088, 209249, 67999, 29171,
    73252, 51638, 102485, 210733, 187837, 192347, 24617, 120072, 26744, 66473, 67023, 53337,
    138628, 165396, 69866, 57346]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [6800, 22222, 59108, 6832, 225598, 17116, 180715, 56, 120541, 6884, 464, 17097, 28373, 28457,
    91534, 158462, 6870, 6986, 38508, 64084, 63911, 22646, 29571, 188779, 100373, 7052, 17168,
    31471, 22613, 50610, 117573, 176621, 25331, 212343, 9114, 170443, 52681, 32396, 28496, 59142,
    28559, 42227, 28608, 68011, 100413, 60085, 187331, 91816, 73252, 23276, 73771, 1593, 24617,
    92101, 3036, 26671, 101194, 26744, 66473, 67023, 12037, 3659, 162995, 222740, 36438, 55633,
    108262, 13857, 231969, 104332]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [30847, 22222, 6800, 59108, 16826, 22275, 6870, 6913, 31216, 17097, 56, 31260, 31209, 200669,
    464, 78321, 230377, 7052, 41088, 23276, 31471, 101944, 65940, 68011, 154595, 73252, 79786,
    113359, 24617, 120072, 170598, 250916, 10453, 140399, 138628, 244417]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [30847, 59108, 169378, 63739, 56, 24014, 22275, 31260, 28417, 33957, 23999, 22387, 31209, 59214,
    100715, 16916, 44430, 31216, 6913, 25107, 193, 59272, 328, 78321, 25230, 200669, 31814, 38518,
    120523, 17185, 29469, 230377, 59448, 64059, 29150, 7733, 25390, 17788, 31471, 212797, 2675,
    8134, 65035, 8316, 66267, 120834, 173976, 59814, 155791, 28738, 154665, 2274, 60750, 65940,
    7964, 96004, 45015, 72919, 23199, 120827, 7259, 81498, 154595, 8479, 8851, 106669, 29171,
    101944, 7623, 41148, 1061, 22991, 135960, 103014, 41088, 120909, 201146, 9674, 187837, 79786,
    113359, 24617, 24412, 45857, 142364, 1746, 182283, 154758, 230392, 54574, 73252, 194663,
    219138, 154682, 8575, 134373, 172942, 149377, 109244, 3130, 64488, 120072, 151027, 234087,
    10053, 170523, 172956, 187844, 47549, 157322, 93257, 3822, 127879, 96819, 170598, 154773,
    96845, 118558, 126926, 213198, 12029, 99721, 54551, 250772, 12064, 42528, 38870, 39262,
    138525, 140399, 4125, 138628, 254293, 130766, 234958, 165396, 12981, 224202, 79178, 13263,
    110218, 118612, 221135, 30291, 143122, 27219, 209160, 143173, 218435, 193406, 245770, 104358,
    257459, 243152, 229652, 225096, 14941, 148620, 247411, 132462, 153695, 202625, 153851, 57554,
    94981, 247207, 169293]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [6800, 22326, 65974, 16826, 141774, 70653, 162744, 63801, 158437, 78665, 464, 68075, 120504,
    7752, 18333, 170232, 27972, 90875, 34267, 155107, 114917, 155766, 22725, 919, 28481, 718,
    28024, 91757, 18150, 51759, 50454, 22930, 1191, 31353, 38909, 1361, 117560, 108826, 72986,
    102464, 45773, 192347, 60977, 9386, 109104, 52754, 66473, 47065, 28980, 3345, 32668, 190130,
    64563, 212811, 237234, 64689, 13331, 23665, 141696, 166235, 30582, 15142, 57346, 214356, 6596,
    111683]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [65974, 16826, 230, 141774, 98116, 41109, 188779, 63801, 22380, 158437, 68075, 173988, 17043,
    7752, 141812, 155766, 2293, 34003, 1361, 179111, 34259, 41039, 64031, 59972, 24502, 34534,
    112343, 90875, 108826, 72986, 40027, 1883, 28568, 22930, 31353, 160016, 18150, 121739, 19651,
    150016, 45773, 192347, 136084, 9378, 82160, 11861, 52754, 66473, 20165, 52848, 96802, 53926,
    250916, 24486, 248758, 155972, 237234, 64703, 13331, 122816, 107697, 111359, 213806, 212983,
    220770, 15142, 104662, 214356, 6596]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [6828, 22222, 6800, 6870, 16826, 185, 22326, 70653, 179031, 158437, 17043, 173988, 17295, 464,
    17097, 28481, 68843, 117591, 155107, 170232, 22725, 919, 59693, 1361, 41039, 117764, 120504,
    18333, 31353, 7673, 91757, 168407, 18146, 114917, 9648, 192347, 60977, 9386, 28980, 250916,
    190130, 254770, 10453, 10511, 157376, 74130, 212811, 248696, 195746, 55158, 237234, 64703,
    30582, 208239, 72306]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [6828, 22227, 16864, 70, 16826, 185, 22380, 179031, 17295, 41109, 464, 17043, 28481, 221,
    179150, 173988, 1361, 117591, 155766, 2293, 34003, 24502, 24159, 41039, 18987, 38666, 30124,
    454, 22930, 34534, 18333, 69017, 31353, 919, 168407, 18150, 40027, 45773, 19711, 60977,
    136121, 11861, 52754, 250916, 254770, 109496, 10570, 24486, 114677, 155972, 155162, 20778,
    220770, 15142, 104662, 72306, 6674]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [30847, 22275, 39807, 64931, 30873, 22575, 44161, 22794, 31260, 23999, 68979, 97624, 24092,
    6913, 108753, 31247, 65793, 29369, 167165, 158453, 98116, 44276, 67972, 38508, 167144, 64031,
    64977, 41109, 17185, 31471, 97892, 72654, 41040, 78321, 212797, 50454, 33598, 7715, 31446,
    203123, 42005, 7557, 147491, 31374, 188779, 78188, 81143, 91570, 668, 42026, 102107, 147507,
    169332, 81407, 247338, 1352, 160016, 1361, 8436, 105835, 154595, 50559, 25447, 84634, 100413,
    18150, 29469, 87417, 112343, 120868, 41008, 18401, 42074, 72900, 25306, 155791, 65035, 155766,
    8323, 233163, 59272, 60750, 51335, 141812, 30969, 102162, 147542, 40532, 96004, 119682,
    164129, 24188, 8214, 73099, 29589, 40298, 41223, 31985, 1061, 84438, 60247, 59972, 107679,
    33768, 77123, 86343, 17651, 25620, 80718, 38560, 22930, 24534, 65372, 29171, 28005, 46005,
    174478, 40061, 121422, 40665, 40681, 41088, 8521, 147568, 38783, 109556, 61046, 69456, 180823,
    173760, 7772, 31513, 29909, 40630, 147621, 40027, 81573, 9674, 28738, 84530, 9687, 38943,
    1704, 108952, 195378, 34661, 8556, 2293, 179722, 189592, 52169, 52178, 121383, 23433, 25796,
    66656, 78352, 187837, 66768, 24412, 147743, 108612, 52483, 138372, 24431, 35012, 147615,
    179246, 11055, 147765, 66454, 147689, 92446, 26237, 147808, 11561, 121559, 90793, 60693,
    99721, 53299, 53336, 241522, 38853, 40174, 3630, 62052, 148012, 38870, 195444, 60912, 66364,
    147722, 19981, 25851, 30035, 61104, 89897, 26671, 80972, 197816, 3130, 84960, 64492, 238685,
    147779, 52754, 86751, 42683, 53844, 3325, 127643, 66995, 141947, 96802, 119915, 146851, 52946,
    10261, 183342, 224161, 158575, 69623, 20290, 165053, 200214, 107352, 102910, 92986, 185218,
    60588, 23132, 114440, 113670, 35657, 176482, 18791, 30224, 65574, 152107, 216322, 118843,
    195369, 226494, 11690, 35210, 39240, 113963, 112579, 74161, 93441, 53479, 176925, 99080,
    66809, 30988, 25814, 87802, 25837, 66838, 82160, 9949, 175615, 78071, 32504, 10997, 78988,
    19341, 10161, 146569, 147412, 11327, 147962, 118728, 39089, 92903, 164638, 96866, 190334,
    142333, 85742, 30146, 103070, 82435, 70417, 26314, 79498, 107381, 155877, 28263, 47640, 41573,
    66632, 141281, 26984, 96946, 152297, 176999, 185556, 219288, 148016, 190422, 138628, 158611,
    82838, 159191, 106858, 249889, 147031, 122427, 254293, 162384, 155162, 155996, 148163, 251428,
    39396, 24841, 119262, 91090, 221555, 39421, 225867, 148176, 148202, 4808, 210001, 250500,
    148240, 246439, 141460, 207716, 165438, 55474, 79178, 171259, 20784, 148265, 148303, 13331,
    36621, 20807, 88837, 209160, 143173, 156391, 64716, 70496, 14627, 131890, 131907, 148495,
    209480, 62862, 14724, 154891, 179790, 144281, 235627, 48827, 243152, 149629, 112685, 148544,
    150770, 148566, 148585, 148620, 27527, 14963, 148640, 148668, 247592, 21532, 43185, 104617,
    220770, 168221, 21551, 226863, 98572, 148773, 144561, 239750, 104866, 225246, 211974, 263948,
    211081, 262265, 144641, 247173, 156428, 196377, 156128, 70129, 226970, 31151, 154991, 49249,
    105069, 6722, 30634, 265384, 220085, 33204, 139944, 95100, 258541, 15665, 166535, 218086,
    85439, 105178, 205262, 148853, 133303, 238584, 85441, 105268, 89070, 150238, 186966, 27784,
    148896, 166679, 100141, 148934, 245825, 133512, 215664, 37971, 252454, 239775, 68580, 259079,
    209272, 85986, 223749, 237022, 31676, 238231, 39669, 38122, 148995, 226253, 58430, 206211,
    201923, 149013]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [149034, 254157, 149055, 79436, 58568, 149100, 128546, 21981, 154464, 133835, 264799, 106364,
    238279, 126680, 133875, 160222, 149157, 140223, 145390, 89626, 16735, 162255, 16738, 222126]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [7, 25014, 27931, 25037, 100715, 120488, 22387, 167176, 63882, 6877, 31216, 230, 16916, 141774,
    44467, 17043, 189694, 120333, 78665, 105815, 201681, 44583, 25168, 7109, 25483, 34259, 65085,
    128798, 176253, 24315, 197576, 489, 90875, 194039, 836, 207342, 42089, 34510, 43810, 59931,
    40878, 120747, 59724, 72994, 180119, 28634, 18913, 65335, 78624, 25460, 50994, 72986, 41389,
    29980, 95943, 59788, 18887, 95900, 25878, 72919, 38909, 164221, 60003, 86482, 135960, 150289,
    2712, 229704, 151146, 201146, 164337, 71099, 2246, 98254, 150559, 151210, 107765, 28560,
    101944, 18319, 65852, 23199, 129554, 120909, 24617, 35379, 151231, 176895, 68185, 53953,
    74049, 195076, 74072, 122123, 113942, 152118, 107079, 3594, 11726, 127518, 7964, 84620, 51457,
    41200, 19651, 192347, 194758, 23356, 23044, 79634, 26101, 167955, 77314, 149411, 77334, 26633,
    82257, 10005, 97634, 3143, 102796, 114525, 151027, 150379, 107786, 52268, 118512, 157322,
    93257, 66941, 195540, 53926, 52909, 86757, 146996, 211218, 26257, 68891, 82036, 101739, 62009,
    97681, 35126, 149470, 244592, 121572, 134625, 151270, 127924, 47169, 96381, 29734, 10718,
    41610, 85133, 188891, 213076, 9595, 108221, 134996, 91075, 265155, 145768, 249874, 146471,
    235902, 261110, 12525, 151312, 251534, 151331, 152458, 156000, 142740, 90368, 244256, 163630,
    198371, 210912, 150137, 90400, 151388, 152716, 83450, 255522, 5066, 208100, 202599, 265118,
    114875, 49025, 171889, 257200, 144386, 233610, 15222, 163356, 41740, 15377, 206747, 37706,
    68528, 21630, 106273, 212050, 250269, 21664, 191588, 43897, 216741, 156154]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [50279, 63740, 22326, 6830, 135, 63986, 31301, 22350, 140241, 441, 151795, 126811, 141263,
    50376, 34323, 569, 64053, 120523, 1256, 65955, 41077, 217304, 50880, 120827, 86162, 134183,
    72688, 120728, 2763, 182372, 195402, 68075, 107649, 25520, 64070, 65946, 7168, 1191, 1286,
    22851, 146913, 50988, 1538, 2996, 98179, 40042, 71210, 44316, 44410, 193598, 102180, 81498,
    66076, 114917, 84556, 38794, 34674, 102807, 234087, 47057, 9507, 182461, 18742, 87466, 12057,
    142036, 53382, 242007, 82870, 88561, 36214, 160144, 141672, 127030, 27219, 246527, 62547,
    128681, 193406, 111359, 80559, 151664, 126427, 172033, 57346, 154080]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [16849, 63740, 6830, 70, 33957, 22350, 151795, 140241, 7053, 195314, 569, 59905, 277, 33995,
    42044, 120523, 134183, 41077, 64053, 17579, 81449, 65955, 72688, 120732, 51139, 207352, 44410,
    1256, 51160, 31413, 44316, 81335, 107649, 22748, 351, 1191, 120763, 1140, 34333, 184263,
    50988, 113032, 2763, 40042, 141107, 70639, 164189, 19570, 38591, 45015, 102180, 7477, 120827,
    22851, 100733, 19610, 126910, 38666, 180551, 1538, 38794, 192374, 35000, 9219, 20118, 182461,
    122079, 190133, 164888, 24795, 10573, 35740, 39315, 82878, 79532, 127030, 27219, 62547,
    261340, 41645, 80559, 128712, 132747, 234432, 94930, 246832]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [50279, 6830, 135, 158437, 126865, 70, 40509, 63986, 31301, 44327, 151795, 140241, 24502,
    126811, 50376, 34323, 51139, 117694, 64059, 120523, 40229, 2769, 34003, 50880, 51198, 41079,
    38666, 120951, 182372, 195402, 44391, 44410, 25369, 40460, 7168, 81498, 22851, 24563, 1417,
    9054, 121739, 179971, 98179, 73525, 40042, 256350, 59448, 22748, 38591, 45015, 1191, 102180,
    19589, 7477, 29785, 79581, 38794, 136084, 154626, 168994, 234087, 170598, 9507, 142036, 53382,
    248758, 155972, 88561, 171110, 12853, 36214, 67206, 27219, 193406, 151664, 153833, 126427,
    132747, 15474, 212957]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [135, 22227, 70, 22350, 33957, 31301, 38518, 187323, 277, 151795, 50376, 40229, 24502, 569,
    42044, 128635, 51160, 117694, 34003, 174481, 81449, 146913, 107595, 151126, 164315, 313, 385,
    24563, 248508, 38666, 84668, 120951, 182372, 44410, 22748, 63947, 38602, 40460, 34333, 72688,
    113032, 194734, 192238, 41077, 121739, 176825, 40042, 31413, 38591, 45015, 22851, 220856,
    179971, 38788, 38801, 154626, 19717, 168994, 9378, 3200, 92721, 81917, 74320, 3894, 11356,
    82451, 182461, 24793, 99531, 40602, 24486, 116089, 82851, 223902, 171110, 36214, 137026,
    83307, 194929, 122758, 157827, 41645, 238485, 214650, 264097]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [6828, 25014, 22227, 16849, 70, 59198, 149830, 39781, 25037, 64963, 22350, 120488, 33957, 7053,
    43402, 78304, 31413, 6950, 7153, 17332, 22465, 313, 187323, 149846, 17043, 63801, 42044,
    63947, 189694, 151795, 31216, 44410, 195314, 30886, 176253, 150454, 1257, 569, 31836, 16916,
    277, 23199, 84805, 68994, 7221, 72688, 128798, 41235, 90875, 150989, 7516, 359, 105815, 96061,
    81449, 34333, 719, 59821, 117545, 108859, 385, 18031, 164189, 40460, 60028, 22851, 42089,
    59724, 41077, 79756, 68624, 63813, 351, 38591, 78624, 86482, 18096, 72994, 29509, 24348,
    84701, 22748, 38716, 95982, 86052, 45015, 1140, 207342, 134447, 19651, 180119, 40042, 127581,
    34806, 8953, 3594, 40878, 30933, 18319, 24563, 8233, 33665, 206280, 81735, 84556, 98254,
    147887, 38788, 73525, 192374, 218380, 208788, 9308, 8984, 115399, 118512, 82051, 41551, 82451,
    182461, 74049, 10573, 134625, 11645, 152120, 82528, 151288, 53435, 82625, 95900, 174481,
    23172, 24118, 65852, 84620, 18009, 34393, 150289, 1860, 18492, 41208, 38666, 149878, 149299,
    164337, 38801, 150559, 19717, 23044, 46837, 77307, 77314, 26633, 207417, 142174, 3143, 84732,
    217442, 3200, 114525, 150377, 69221, 92721, 10136, 66941, 81917, 149436, 86757, 29271, 82403,
    53985, 97681, 28583, 35126, 122079, 190133, 90777, 65527, 60605, 121572, 99531, 122163, 82573,
    10718, 19539, 24486, 188891, 35740, 101864, 102991, 9593, 108221, 74669, 146471, 82851,
    214978, 163630, 90400, 65640, 194929, 148354, 157827, 169185, 150661, 111234, 261340, 217917,
    151656, 262410, 104421, 256946, 225096, 41645, 150756, 178909, 114885, 252755, 240685, 101892,
    250611, 41740, 238485, 206747, 128712, 252806, 132747, 234432, 94930, 153962, 250269, 21664,
    246832, 216719, 105086, 137310, 214019, 148837, 135647, 58014, 178114, 182893, 58250, 145220,
    58534, 105603, 176212, 158377, 76757, 162205]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [63740, 27931, 22387, 100715, 42334, 16942, 44316, 25168, 65016, 17579, 25483, 33995, 208754,
    44583, 59154, 19570, 72802, 120951, 84851, 78665, 81335, 489, 60315, 179150, 207352, 175026,
    40469, 59772, 120909, 220555, 107649, 22755, 207076, 51457, 2712, 26407, 121805, 1538, 192347,
    180956, 197454, 101101, 77334, 102796, 46259, 176895, 229106, 164888, 78869, 136366, 67071,
    41610, 64604, 213076, 39315, 83450, 110326, 194175, 151059, 265118, 80559, 150835, 132827,
    40733, 57754, 158358, 89516]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [6843, 63740, 27931, 416, 40281, 16928, 39894, 65016, 17579, 84410, 33995, 59154, 70715, 170059,
    59881, 78732, 25385, 125161, 60313, 1182, 137738, 81335, 107649, 72802, 22769, 207352, 32012,
    59772, 8744, 243802, 78665, 43449, 101944, 19570, 38894, 81498, 22763, 179150, 207076, 146798,
    137959, 26407, 64393, 192347, 84851, 197454, 32171, 179878, 87788, 212321, 129934, 193234,
    120034, 68876, 96647, 11273, 46259, 3869, 53026, 78869, 136366, 119026, 64604, 39315, 83448,
    110326, 48735, 239041, 194175, 151059, 150835, 244100, 132821, 246831, 196400, 249238, 169283,
    15663, 57754, 105159, 156243, 209815, 91286, 158358, 150881, 89516, 210711, 59043]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [100715, 135, 22387, 25168, 96064, 34003, 38602, 1791, 24315, 24502, 41148, 44583, 107595,
    59154, 7111, 72802, 156359, 836, 113030, 248508, 120951, 489, 120747, 51457, 207352, 953,
    175026, 40469, 120909, 24617, 182372, 39020, 220555, 81199, 52269, 119026, 43451, 101944,
    22927, 18913, 81498, 179150, 98766, 149945, 2712, 64430, 45806, 154626, 168994, 180956, 47319,
    179874, 77334, 102796, 102807, 217112, 229106, 29734, 41610, 213076, 42143, 36214, 20740,
    152716, 83450, 110326, 265118, 171889, 40733, 264097, 169283, 209102, 259470, 150881]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [23970, 29124, 40279, 16942, 454, 76850, 96064, 59300, 39894, 253, 84410, 33995, 65016, 34003,
    38602, 24502, 137738, 836, 113030, 59881, 28456, 59154, 170059, 25385, 72802, 44583, 22769,
    32012, 31700, 220555, 78665, 31905, 1791, 81470, 156359, 51457, 8744, 2275, 39020, 45580,
    81199, 52269, 127703, 23596, 101944, 41148, 38894, 81498, 723, 953, 248508, 98762, 137959,
    149945, 2712, 45806, 114472, 168994, 79596, 84851, 197454, 149888, 32171, 129934, 77334,
    193234, 120034, 68876, 217112, 41514, 229106, 119026, 29734, 64604, 20740, 85337, 83448,
    148461, 151059, 75973, 40733, 196400, 249238, 169283, 29114, 105159, 209815, 259470, 150881,
    210709]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [7, 16864, 16826, 22227, 22380, 70, 27931, 120488, 33957, 28417, 135, 100715, 40509, 230, 22387,
    31216, 38518, 16916, 31301, 187323, 31413, 76908, 81324, 40229, 29494, 179150, 120569, 44430,
    17043, 7109, 489, 65085, 34003, 454, 22748, 174481, 24502, 120808, 25369, 105815, 44939,
    24563, 51160, 192238, 38602, 18899, 41148, 194039, 51198, 41389, 38666, 38794, 101944, 19568,
    25878, 22927, 7168, 72919, 23199, 50994, 22851, 34323, 120747, 121739, 34697, 120951, 7964,
    24315, 173976, 38591, 18913, 41079, 137959, 129554, 29785, 2712, 120909, 180792, 201146,
    149989, 64430, 29980, 24617, 182372, 154626, 1746, 179262, 154723, 30124, 152118, 207095,
    231298, 77162, 19136, 19711, 102796, 84732, 41442, 3200, 150057, 174040, 185315, 151231,
    70411, 92721, 66941, 145570, 3822, 32603, 176895, 170598, 68185, 3894, 53953, 10360, 122021,
    62001, 35126, 250916, 150585, 86775, 24793, 256350, 151270, 250772, 29734, 24486, 42528,
    40815, 85133, 9593, 160076, 150080, 134996, 116168, 260201, 213527, 248758, 155179, 36214,
    88651, 137026, 163630, 13263, 110218, 194933, 36553, 150163, 24869, 5840, 150214, 104662,
    191409, 212775, 153856, 41740, 15377, 206747, 132747, 37706, 21659, 139746, 264097, 21664,
    15474, 57554, 247207]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [141774, 169378, 59214, 65974, 22432, 140241, 151795, 56, 25037, 126865, 44467, 25904, 120523,
    40460, 50880, 128798, 2769, 64059, 19589, 90875, 7551, 117591, 44391, 64256, 25390, 98159,
    125166, 34259, 43810, 72994, 98179, 106675, 95900, 28634, 102180, 164221, 34510, 1417, 19651,
    150016, 192347, 8851, 136084, 114525, 107786, 96625, 185329, 92830, 30106, 146996, 20314,
    82036, 213198, 12064, 27103, 146471, 261110, 234958, 223902, 152458, 12853, 90400, 122816,
    257200, 132462, 126427, 214356, 216743, 156154]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [77892, 22350, 141774, 169378, 65974, 569, 39884, 25037, 126865, 120333, 28036, 44467, 42044,
    40460, 7993, 84668, 78624, 90875, 34259, 146913, 128798, 107595, 385, 38735, 149221, 42089,
    34510, 168406, 248508, 197767, 40878, 18319, 28634, 69017, 19589, 164221, 43810, 59724, 72994,
    1417, 19651, 85685, 23044, 113908, 114525, 107786, 81917, 86757, 74320, 20306, 40787, 151288,
    40602, 188891, 151331, 223902, 149966, 264532, 90400, 83307, 83450, 122816, 126427, 238485,
    216741, 156154]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [25016, 63739, 59108, 24014, 169378, 221, 56, 179031, 17295, 140241, 28036, 120523, 149221, 185,
    31814, 19589, 25904, 128798, 41039, 2769, 64059, 25390, 137831, 117591, 2274, 1763, 230392,
    29150, 28634, 38909, 164221, 38735, 125166, 7993, 719, 34510, 1417, 194663, 85685, 98179,
    107786, 96625, 52269, 213198, 12064, 18842, 77458, 35724, 234958, 223902, 152458, 222778,
    20778, 117250, 257200, 94625, 6674]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [25016, 23974, 77892, 28414, 169378, 221, 22350, 569, 17295, 126865, 120523, 25904, 179031,
    28036, 24109, 149221, 18227, 107595, 41039, 84668, 385, 34569, 19589, 38735, 117591, 102528,
    42044, 41245, 164221, 7993, 719, 42089, 146913, 34506, 19651, 85685, 121012, 74320, 20314,
    18714, 40787, 12064, 43559, 129761, 18842, 40602, 88036, 231079, 149966, 222778, 5788, 237950,
    37514, 216743, 156154]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [6828, 25016, 16826, 22227, 70, 59198, 39781, 100715, 22387, 64963, 22350, 135, 33957, 31216,
    22465, 187323, 6950, 31413, 17413, 42044, 17043, 40460, 44248, 34003, 7111, 1791, 189694,
    63947, 1257, 179150, 569, 30886, 44410, 454, 174481, 44583, 137727, 176253, 41148, 40932,
    72392, 39990, 96064, 156359, 38602, 7993, 128798, 81324, 24502, 34333, 150989, 107595, 385,
    351, 41245, 90867, 149221, 7516, 192238, 248508, 43451, 51160, 24348, 2712, 9241, 59154,
    22748, 38716, 95982, 22927, 38591, 45015, 719, 42089, 18096, 844, 113030, 194734, 953, 41077,
    29509, 64430, 38788, 109067, 59448, 101944, 72919, 120808, 22851, 59821, 146913, 34506, 51457,
    40970, 38666, 84668, 45806, 120951, 40042, 45544, 23087, 220555, 3594, 18913, 24563, 59724,
    72994, 98766, 69201, 85685, 164315, 101643, 118320, 41251, 24617, 154626, 2275, 39020, 79588,
    79634, 81199, 9973, 77307, 84949, 113908, 151231, 81917, 72519, 88105, 3894, 82051, 82451,
    11589, 127703, 82528, 151288, 41610, 40602, 85133, 24118, 9027, 117680, 1860, 2268, 155823,
    19717, 23044, 51604, 179874, 149402, 77314, 175131, 207417, 142174, 11111, 61144, 84732,
    217442, 41439, 3200, 174040, 52269, 147945, 149436, 176895, 86757, 74320, 68185, 53953,
    141986, 217112, 68891, 20306, 68659, 197783, 97681, 35126, 41551, 229106, 30179, 149470,
    122079, 18714, 121572, 150585, 134625, 85754, 151270, 250772, 99531, 29734, 19539, 18842,
    24486, 42528, 88042, 9593, 82625, 42143, 146471, 36048, 223902, 149966, 69771, 36214, 263344,
    137026, 90400, 65640, 20740, 143024, 152716, 24869, 131008, 149536, 206993, 261340, 149609,
    5788, 41637, 233051, 48996, 150820, 153856, 41740, 37706, 154017, 264097, 246832, 247207,
    30649, 67701, 214019, 148837, 258510, 57794, 135647, 232991, 259941, 16262, 218200, 112068,
    218246, 58534, 259470, 39702, 150881, 112232]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [7, 23974, 77892, 16864, 27931, 149846, 16849, 7053, 24109, 25037, 120488, 151795, 120569,
    72688, 65085, 16916, 105815, 120747, 59300, 40878, 7964, 78624, 182372, 73525, 359, 24315,
    29785, 149945, 120909, 19651, 98254, 19136, 38801, 102796, 68876, 114525, 29271, 108221,
    83450, 5840, 123922, 21664]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [23974, 29124, 149846, 17305, 40279, 63801, 39824, 24109, 16849, 43402, 7053, 120488, 150454,
    78304, 76850, 359, 65016, 105815, 60028, 32012, 28456, 33995, 72688, 68624, 16916, 23199,
    68994, 151795, 22769, 79756, 7836, 84701, 31905, 170059, 115147, 34393, 8744, 98254, 73525,
    59300, 16942, 86052, 23172, 7221, 18009, 723, 19651, 180257, 38801, 114472, 26563, 208788,
    47319, 149888, 129934, 193234, 224439, 120034, 68876, 114525, 66931, 29271, 41514, 183587,
    151960, 23596, 53435, 39971, 84787, 85304, 152565, 85337, 41723, 75973, 196400, 105086, 49677,
    112002, 16462]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [7, 23974, 77892, 16864, 169378, 27931, 28414, 31301, 16916, 24109, 22380, 120488, 40509,
    120569, 28036, 40229, 65085, 28456, 182372, 114472, 105815, 19568, 7964, 40995, 120747,
    137959, 129554, 120909, 19136, 102796, 3822, 86775, 12064, 129761, 126117, 5840]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [77892, 23974, 16864, 29124, 149846, 44216, 24035, 22380, 17305, 39824, 28036, 24109, 16849,
    7053, 134198, 150454, 28414, 76850, 50376, 72688, 6911, 28446, 33995, 151795, 22769, 28456,
    68788, 31905, 105815, 40922, 115147, 174417, 34393, 18963, 19778, 24655, 42397, 151960, 59300,
    16942, 87399, 170059, 86052, 40995, 18009, 79756, 231867, 33665, 120909, 180257, 8744, 19136,
    114472, 26563, 19821, 224439, 120034, 68876, 114525, 29271, 183587, 39969, 85304, 41723,
    75973, 196400, 105086, 16462, 21957, 38373]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (4,0,4) (7,7,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (4,0,4) (7,5,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (4,0,4) (5,7,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (4,0,4) (5,5,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,3,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (4,0,4) (7,3,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (4,0,4) (7,1,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (4,0,4) (5,3,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (4,0,4) (5,1,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,1,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,7,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,5,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,7,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,5,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,3,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,3,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,1,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,3,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,1,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,1,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (4,0,4) (7,-1,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (4,0,4) (7,-3,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (4,0,4) (5,-1,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (4,0,4) (5,-3,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,-1,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (4,0,4) (7,-5,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (4,0,4) (7,-7,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (4,0,4) (5,-5,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (4,0,4) (5,-7,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,-3,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,-1,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,-3,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-1,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-3,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-1,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,-5,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (4,0,4) (3,-7,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-5,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-7,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-3,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,-1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,7,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,5,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,7,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,5,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,3,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,3,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,1,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,3,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,1,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,1,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,7,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,5,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,7,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,5,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,3,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,3,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,1,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,3,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,1,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,1,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-1,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-3,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,-1,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,-3,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-1,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-5,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-7,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,-5,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,-7,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-3,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,-1,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,-3,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,-1,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,-3,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,-1,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,-5,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (4,0,4) (-5,-7,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,-5,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (4,0,4) (-7,-7,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (4,0,4) (-3,-3,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,-1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (4,0,4) (0,0,1) (1,1,0) R08.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (4,0,4) (0,0,1) (1,1,0) R08.union 0 :=
  done0

end Sun273568.Quad.Geo2.R08.PosZ

/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R02Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R02.NegY
/-- Packed bitset 0 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask0 : Nat := sunMask% [
  "40ff5011fff1fff05f21f0ffbdf9df99f9fbf9f155fffffffbf1d110f050ffffffa3ff7610f85f00f05010",
  "ff5ff9f8d800f252f4f051fffffff2f27299ff9b99fb9b9ff99fb9fdffddfddfb9f9fbf9f99bfffffffff9",
  "9b99f99bffffffbbfbbfb9fb9b99f99b99ff9ff9f99b99fb9b9df99b9ff99bfdf99b10ff1011f1114ff65f",
  "91f1ff99fb9ff3f3f3fff111f5f555ffff5500f011ffffffe3f23688f89844f47480ff9ff3f01000f21004",
  "f090cff454f0f010f8ff10f9f111ffff1ff9f0fffff99ff9f1f3fff111fffddffbf111f8f030fffffffbfb",
  "37f9ff11fff810f9ff5ff9f010f8f610fcf010fffcdcf8f0140fff1f11f91f0ff81f40f8ff99f99f99f9ff",
  "f9f99f75fd5ff3fb1f11fd1ffffffffbff3f22fa3f00f81f88ffbff1f91f00fa1f04f81f2ffe3ff1f91g10",
  "/ddf4ff45f47f6fffffddf77f7fffff55f77f5fff7f55fd7f55ffffffff7f67ffefcdf46f4df6fff7ff7f4",
  "df56f65fdffddf4fff5ff7f45f64ff5655f557g12/ddfddf55fdf7fdfddf75f557f7f55744f476ffffffef",
  "ff76ccffde44f45646ff7ff7f67644ff564ff45e6ff777f4f45682ff5111f1511ff25fffffffddfdfff5f1",
  "f3f9f159fffffff3f15100ff50g12/00fc51ffffff00ff5ffff05004f25004f0500fff50fff05811ff1919",
  "f1111ff11f55f5ffffffff33f3f7f9f13975f555fbfbbb1ff135ffffffb3f3371ff9f113f1111fff1ff1f1",
  "11g12/5ff111f3f119f2ff32fff733fff63ff3f6fffbffbff3f7f3fbf733f7f777fbffbg14/3f636f6fe32",
  "f3ff32f2ff3ffffebaf2f632f6f632fffffff2ff3288ff9899f99f8ff89ff8f8ffffffffddfdfff9f999fd",
  "fdfdfbf9998af898ffffffabfabe88ff9faafabaaaffbff9f8988cfbf98cf8988ff898ffffff44ff5411f1",
  "190ff11f00f1ff99f99f11f1f3f9fb19f5fd5df3f11142f110ffffffa3f33644fd5402f1f1f0fffff5ff54",
  "00ff102ff1100fff1ff0fd1042fff411f3f10ff0ff00f0ff99f9ff11f1f7fff1f175f5f5f3fff380f0f8ff",
  "ffffebfafe00fcff20f1f020fffff9f8f800f2f4a6f2f22ff0f2f0f0f000ff10d5f5551ff11f99f9ffbbfb",
  "ff13f1f3fbff1175f555fbf999c4f555g12/00ff9064f5d444ff5ff3f7f2ffffff15f1318ff110f0f11090",
  "ff909ff9119ff01f80f0ffffffff91f1f3f9f591f5fd55f3f11980f810ffffffabff3690f81080f018f4ff",
  "fff1f0f095f3f196f0f0aff2f2fff81045ff7519f1110ff01f01f8ff9ff9bf19f9f3f9f15175f555f3f199",
  "01f010ffffffabfabe89fc9801f03067ff7ff3f23255f67c0ff0101ff115f1ff100fffff1ff19f4ff45f8f",
  "f8fffffddf1ff1fffff11f7fff5ffff11f0ff21fffffffbff33f0ff81f2ff21f2fff3ffff11f8ffa9f0ff0",
  "1f2ff01ffff47ff8ffb8ffffff8ff8bf88f8ff9df9bf99fdfbf9f9b9fdfdfffbf9b988f8b9fffffffffafe",
  "c8f8bca8f8b888ffbff9f9b988fbb8aefabafff8b8f8f8bc0dff18ffffff0ff01f09f4ff99ff9f5dfff7ff",
  "ffff7ff555fbf111f9f010ffffffabf23f19f9f109f014fffffffff01089fa980ff0100ff01fffffff00ff",
  "ff11f1ff8ff8ff40f0ff99f9ff99f9ffffffff7ffdfffff1ff00g10/a3f2ff00fcff00f4ff0ffffff1f0ff",
  "04f2ff55f1ff0ff0fff0f0ffffffffb1ff118ff01fffffff99ff9f91f1f3fdf555f5f55dffff13b3f337ff",
  "ffffe3f236a3fe3aa2ffb291ff9ff1f111c4f6f484f0908ff211f0f01862fff211f1ff0ff4fff8f8ffffff",
  "ff15f1f3fffffffff5f5f3f1f108f8f0ffffffa3faf744f8f402f0f00ffffff3f0ff00f2f08cf8f88ff0f0",
  "faf8f8g120/11ff9f33f33ffff15f13f1ffdffddf55f5fff9ff1ff5f55ff3f11f13f11fffffffb3f33f11f",
  "99f11f13f91ff1ff1f11f19f39f5ff55fdff55ff9f11f00ffff33f37f8ff01f40f0ffffffff11f1fff9f35",
  "f7ff55ff3f33f48f83g13/15f9ff2ff01f04ff5ff1f11f00f23f04f01ffff41ff4ff1f44fff511f9515ff4",
  "5f20ffff99f9bg10/151fffffff3f59100f010g12/11f91144f4d411ff1fffffff08f29024f0f01ff010f0",
  "ff1f32ff3211f1519ff21f10g10/33f3f3fff5d577f77fffffff10fff4ffffffbbff36f8f99836f23298ff",
  "9ffff01f10f61194f138fff010fff0108aff98b9fd9f8ff89f89f9ff99f9bf99f9fff9f999fffffffbf999",
  "8ff998ffffffabfabe8af898aafabaaaffbffff89888fa989cfafc8ff898g13/1f1f1fff1fff1f1fffff99",
  "ff1f1f7fbff33f5f555f7f55df5f95ffffffff3f33ffbfbbbf1f11ffffffff1f113f3ff33f5f911fff391f",
  "9ff1904ff1511f3551ff11f45f5fffbf99ffffffffdf55575fd57f3f115g12/e3f33620f91411f11500ff1",
  "ff9f13420f31444f3140ff974f4f554"]

/-- Packed bitset 1 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask1 : Nat := sunMask% [
  "ff5011fff1fff05f01f0ff99f9df99f9fbf9f151fffffff3f15110f050ffffffa3ff7610f85f00f05010ff",
  "5ff9f8d800f250f4f051fffffff2f27299ff9b99f99b9ff99f99f9ffddfddf99f9fbf9f99bfffffffbf99b",
  "99f99bffffffbbfbbf99f99b99f99b99ff9ff9f99b99fb9b9df99b9ff99bf9f99b00ff1011f1114ff45f11",
  "f1ff99f99ff3f3f3fff111f5f555ffff5500f011ffffffa3f23688f89844f45400ff1ff1f01000f21004f0",
  "104ff454f0f010f8ff10f9f111ffff1ff9f0fffff99ff9f1f3fff111fffdddfbf111f8f010fffffffbf337",
  "f9ff11fff010f9ff1ff9f010f8f210fcf010fffcdcf8f0100fff1f11f91f0ff81f00f8ff99f99f99f9fff9",
  "f91f75fd5ff3f91f11f91fffffffb3ff3f22fa3f00f81f88ff9ff1f91f00fa1f04f81f2ffa3ff1f91g10/d",
  "df4ff45f47f4fffffddf77f7fffff55f77f5fff7f55f57f55ffffffff7f67ffefcdf46f45f6fff7ff7f45f",
  "56f65fdffddf4fff5ff7f45f44ff5655f557g12/ddfddf55f5f7fdf55f75f557f7f55744f456ffffffe7ff",
  "76ccffde44f45644ff5ff7f67644ff564ff4566ff777f4f45600ff5111f1511ff05fffffffddfddff1f1f3",
  "f9f151fffffff3f15100ff50g12/00f851ffffff00ff5ffff05000f25004f0500fff50fff05011ff1111f1",
  "111ff11f55f5ffffffff33f3f3f9f11175f555fbfbbb1ff111ffffffb3f3371ff9f111f1111fff1ff1f111",
  "g12/1ff111f1f111f2ff32fff733fff63ff3f6fffbffbff3f7f3fbf733f7f777fbffbbg13/3f636f2fe32f",
  "3ff32f2ff3ffbfebaf2f632f6f632fffffff2ff3288ff9899f99f8ff89ff8f8ffffffffddfdfff9f999fdf",
  "dddfbf99988f898ffffffabfabe88ff9faafabaaaffbff9f89888fbf98cf8988ff898ffffff44ff5411f11",
  "10ff11f00f1ff99f99f11f1f3f9f111f5f555f3f11100f110ffffffa3f33644fd5400f1f1f0fffff5ff540",
  "0ff100ff1100fff1ff0f11000fff011f1f10ff0ff00f0ff99f9ff11f1f3fff1f175f5f5f3fff300f0f0fff",
  "fffabfafe00f8ff00f1f000fffff9f8f800f2f026f2f20ff0f0f0f0f000ff1055f5551ff11f99f9ffbbfbb",
  "f11f1f3f9ff1175f555fbf99944f555g12/00ff1044f55444ff5ff3f3f2ffffff15f1110ff110f0f11080f",
  "f109ff1119ff01f80f0ffffffff91f1f3f9f111f5f555f3f11180f010ffffffa3ff3690f81080f010f4fff",
  "ff1f0f091f3f194f0f0aff2f2fff01045ff5511f1110ff01f01f0ff9ff99f11f1f3f9f11175f555f3f1110",
  "1f010ffffffabfabe89f89801f01067ff7ff3f23255f6540ff0101ff111f1ff100fffff1ff11f4ff45f8ff",
  "8fffffddf1ff1fffff11f7fff5ffff11f0ff01fffffffbff33f0ff81f0ff01f2fff3ffff11f8ffa9f0ff01",
  "f0ff01ffff45ff8ffb8ffffff8ff8bf88f8ff99f9bf99f9fbf9f9b9fdfdfdfbf9b988f8b9fffffffffafe8",
  "8f8b888f8b888ffbff9f9b988fbb8aefabafff8b8f8f8b809ff10ffffff0ff01f09f0ff99ff9f5dfff7fff",
  "fff7df555fbf111f9f010ffffffabf23719f9f109f010fffffffff01089fa980df0100ff01fffffff00fff",
  "f11f1ff8ff8ff00f0ff99f9ff99f9ffffffff7ff5fffff1ff00g10/a3f2ff00f8ff00f0ff0ffffff1f0ff0",
  "0f2ff15f1ff0ff0fff0f0ffffffff91ff118ff01fffffff99ff9f91f1f3fdf555f5f555ffff11b3f333fff",
  "fffa3f236a3fa32a2ff3291ff1ff1f111c4f6f484f0108ff011f0f01022fff211f1ff0ff0fff8f8fffffff",
  "f11f1f3fffffffff5f5f3f1f100f0f0ffffffa3f2f700f8f000f0f00ffffff1f0ff00f2f08cf8f80ff0f0f",
  "8f8f8g120/11ff1f33f33ffff11f11f1ffddfddf55f5fff9ff1ff5f55ff3f11f11f11fffffffb3f33f11f9",
  "1f11f11f11ff1ff1f11f11f31f5ff55f5ff55ff1f11f00ffff33f33f0ff01f00f0ffffffff11f1fff9f11f",
  "7ff55ff3f33f00f01g13/11f9ff0ff01f00ff1ff1f11f00f21f04f01ffff01ff0ff1f44fff511f1115ff45",
  "f00ffff99f99g10/111fffffff3f11100f010g12/11f91144f45411ff1fffffff00f21004f0f01ff010f0f",
  "f1f32ff3211f1111ff01f10g10/33f3f3fff55577f777ffffff10fff0ffffffb3ff36f8f99832f23298ff9",
  "ffff01f10f21114f110fff010fff01088ff9899f99f8ff89f89f9ff99f99f99f9fbf9f999fffffffbf9998",
  "ff998ffffffabfabe88f898aafabaaaffbffff89888fa989cf8f88ff898g13/1f1f1fff1fff1f1fffff99f",
  "f1f1f3fbff33f5f555f7f555f1f11ffffffff3f33ffbfbbbf1f11ffffffff1f111f3ff33f5f111fff111f1",
  "ff1100ff1511f1151ff11f45f5fff9f99ffffffffdf55575f555f3f115g12/a3f33600f91411f11500ff1f",
  "f1f11400f31404f1140ff114f4f554"]

/-- Packed bitset 2 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask2 : Nat := sunMask% [
  "g15/7g23/7g30/7fffff7fffff7effff7ffffffeffff7ffff77g12/eg244/7g11/7g22/7g12/7g23/7ffff",
  "f7fffff7ffff67fffff7ffff77g17/7g11/7g53/7fffff7ffffe7g11/7fffff7fffff7fffff7g197/7g17/",
  "7ffff67fffff7ffff77ffff77g108/eg207/efeg29/eg77/efffffffffeg23/efeg76/7ffffffeffffffff",
  "f77effff7g29/7g12/eg59/eg23/eg35/eg135/7g36/7ffffffeg10/7eg10/7g22/7g18/7g11/7g52/efef",
  "ffffffffe7effff7fffff7efffffeffff7g12/eg255/7g29/7g35/e7g10/67g10/77ffff77g88/eg23/7g3",
  "90/7g16/7g18/7g16/77g11/7g22/7g59/7g36/7fffff7ffff7g11/7ffffff7g22/77g22/7g71/77g220/e",
  "g41/7g17/7g77/7g128/"]

/-- Packed bitset 3 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask3 : Nat := sunMask% [
  "g70/7fffff7ffffffeg21/77g358/7g90/7g17/7g11/7fffff7g197/7g23/7g11/7fffff7g108/eg207/eg",
  "31/eg87/eg23/efeg76/7ffffffefffffffff77effff7g29/7g72/eg23/eg215/eg10/7eg33/7g83/eg31/",
  "eg303/7g47/e7g16/77g539/7g16/77g34/7g59/7g59/7ffffff7g119/7g220/eg266/"]

/-- Packed bitset 4 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask4 : Nat := sunMask% [
  "g70/7fffff7ffffffeffff7g16/77g292/7g53/6g11/7g18/7g65/7g23/7fffff7g11/7g197/7g17/7ffff",
  "e7fffff7fffff7fffff7g108/eg207/eg31/eg77/efffffffffeg102/7g18/effff7g29/7g72/eg23/eg21",
  "5/eg10/7eg33/7g83/eg371/eg11/6g18/7g88/eg23/7g426/7g16/77g34/7g59/7g42/7g16/7ffffff7g4",
  "6/7g72/7g220/eg266/"]

/-- Packed bitset 5 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask5 : Nat := sunMask% [
  "g15/7g60/7fffff7eg315/7g53/6g354/7ffffe7fffff7g11/7g108/eg207/efeg29/eg77/efffffffffeg",
  "102/7ffffffeg11/effff7g102/eg23/eg171/7g36/7ffffffeg11/eg117/eg25/efffffeg273/7g66/7g1",
  "1/7g16/7g504/7g35/7g16/7g12/7g82/7g36/7fffff7g23/7g46/7g71/77g220/eg41/7g17/7g77/7g128",
  "/"]

/-- Packed bitset 6 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask6 : Nat := sunMask% [
  "g70/7fffff7fffff7g707/7g23/7g17/7g108/eg430/7ffffffeg10/7effff7g102/eg23/eg208/7ffffff",
  "eg10/7eg10/7g132/efffffeg352/7g17/7g503/7g35/7g17/7g11/7g119/7g29/7g23/7g95/7g487/"]

/-- Packed bitset 7 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask7 : Nat := sunMask% [
  "ffffdg10/6fffff6ffffffdg41/7ffffe7ffff77fffff7g160/dddfffeg12/dg16/dg13/dffffffeffefef",
  "ffefefffdffffffdfffffdceffffcfffffffffefcg16/dg17/dffff7fffff7dg10/7fffff6g24/dg10/6dg",
  "29/5fffffdfffffffeffeffffffdg25/7fffdg11/7ffffeff7fff5fefffffffff5f7fff7g10/e7g16/ddfe",
  "fffffeffefffffddg10/ddg40/ddfeffffffffcdg29/5fffffdg16/ddffffdffffffff7g23/efff7g13/6f",
  "ff7ffff67f6fff7g11/7g16/ddd7ffe7g10/dg11/dfdg10/7f6fffdcg15/e7g11/dfffff5d6ffffcg10/7c",
  "g141/6fffff7g11/7fffff7g29/efefffffeg15/efefffffeg22/dcffffdfeg20/dfffffdfdfffdfdg10/d",
  "cffffffeffeg31/dg11/eg10/7eg15/7g18/7fffff7ffff77ffffffeg11/effff7ffff7g18/7eg23/eg36/",
  "7ffffdg11/cg24/6g10/c6g16/eg130/dcffffddg28/ddffff5dffff7fffffdcg35/dfffffdg11/eg21/67",
  "g22/ddffff57g10/6dg10/eg11/77fffff7ffff67fffff7g10/d7g16/dffeffefffffcg11/dg77/eg132/d",
  "dffffffeff6g12/dg28/6fdfffffffff77g10/55g10/45deffffdfffffffffc7g19/effeg26/7g11/6g20/",
  "eff7ff7ff6g11/eg34/dfff7g23/5fdfff7g11/7g35/5fffffffdg11/dg261/77ffff5fffffddffff5ffff",
  "ff7ffff55g10/7g20/7ff77fffff5ffff77f7g15/7g22/67ffff4g17/7ff7ff55fffffff7ffeg23/57f7ff",
  "f5ffff7g18/7g46/77g35/7f7ff7g30/7g11/7fffffdg29/dfffff7g23/7g11/7g11/5g30/cfffddfeffef",
  "feffdfffffdg11/dddg12/efffdcg15/eg17/edfeffffcg29/dg16/dg11/7g11/7g17/7g23/5g18/dg10/d",
  "g13/effdg17/ddffffddg19/eg21/dffffdg26/"]

/-- Packed bitset 8 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask8 : Nat := sunMask% [
  "g76/7g11/7g310/7g53/6g30/7g89/7fffff7g227/7ffffe7fffff7g71/7g41/7ffffffeg239/eg77/efff",
  "ffffffeg102/7g18/effff7g23/7g78/eg239/eg129/eg18/7g328/7g35/6g551/7g119/7g42/7ffff7g65",
  "/7g36/7g137/7g118/eg78/7g187/"]

/-- Packed bitset 9 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask9 : Nat := sunMask% [
  "g15/6fffff6g48/7ffffe7g11/7g166/eg50/effefeg23/eg63/7g11/7fffff7g35/6g44/eg56/eg206/7g",
  "23/efff7g17/7ffff67fffff7g35/7g35/7f6g39/7f6ffffeg153/6g23/7g31/eg29/eg84/effeg55/eg15",
  "/7g29/77g23/7g23/7eg114/6g278/e7g52/eg18/7g286/6g41/7g35/67g160/7g23/7fffff7g11/7g35/7",
  "g282/7ffff7g23/7g11/7g35/7ff7g111/7g70/7g36/7g47/7g89/7g30/efffffffffeffeg35/eg20/eg17",
  "/effeffffeg70/7g17/7g23/7g43/eg47/eg53/"]

/-- Packed bitset 10 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask10 : Nat := sunMask% [
  "g15/eg59/e7g178/eg53/efeg39/efeg39/7fffff7g11/7fffff6g35/6g270/7g83/7ffff67fffff7g11/7",
  "g22/e7g35/7ffffffeg15/e7g24/eg10/7eg141/eg23/7g31/eg21/efefffffeg87/eg54/7eg45/77g18/e",
  "ffff7g23/7g264/eg46/7ffffffeg53/eg21/e7g28/7g11/6g11/eg11/77fffff7ffff77fffff7g11/7g26",
  "2/eg41/6g11/7g11/77g10/67g16/e7g503/7g16/7g11/7g35/77g10/7g18/7g89/7fffff7g70/7g36/7ff",
  "ff7g30/7g89/7g11/7g30/efffffffffeg43/eg15/eg17/efffffffeg70/7g187/"]

/-- Packed bitset 11 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask11 : Nat := sunMask% [
  "g15/7g60/7fffff7g316/7g53/6g354/7ffff67fffff7g11/7g22/eg85/eg153/6g23/7g29/efeg29/eg23",
  "/eg53/efffffffffeg55/eg46/7ffffffeg11/effff7g23/7g24/eg53/eg232/7ffffffeg76/7g52/eg12/",
  "7fffff7fffff7g280/6g53/7g12/7g10/67g17/7g22/eg480/7g16/7g11/7g36/7g82/7g36/7fffff7g23/",
  "7g46/7g36/7g35/7g89/7g11/7g30/efffffffffeg77/efffffffeg258/"]

/-- Packed bitset 12 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask12 : Nat := sunMask% [
  "fcffdcg10/dffffffffdffdffffffffdf755fffffffff7f7fff6fdg13/6fe5ff4fe57fffffffffefef4ffd",
  "ffcfefffffffff6ff77fdffdffdffdg20/dfffffdffdg35/dg11/dffffffffdffdffdg11/dffdffefffeff",
  "ffdfefffdffffffffdffdg11/ddfdg15/dffffffeffefeeefedcfffffffeffdfffffffecffdfeefefefffe",
  "dcfefefffcfff4fdffdfffff5g11/dffdf7f7fff755ffffdffff777fff6fdg16/55g10/5ffff676fdff5ff",
  "cfffefffedcfcf655efffdf75ffff6g12/dffdffdg11/dffdff7ffff7g17/66fffff6ffffeeg10/75ffdff",
  "eg11/5g125/7ff5f7ff75g14/dffdf75g10/7df7g20/efffffefffdfffffff67ff7ff7f67f65ff5fefffff",
  "7ff77fffffffe6fff77g18/dfffff5fff7fdfffdfffffff7fff76ffff4g12/66fefdffffff66fffffffef7",
  "6cfffffcfefe7ffff4fffffdf5ff7d7df77f7fff7g22/77g38/7fff7fffffff7f777g17/df7f77dfffffef",
  "ff7g29/7fffff7f7g21/6f6fffef6fffffff6fffffffefefefffffefefffffffff6fff7ecffdcffffdfeg1",
  "8/dfffffdfffdfdfffdffffffeffffcffffffeffefefffffffefffeg13/dffffeffefeffffdcfffffff6ff",
  "76f7ff7fffff7g29/7ff7f777fffff6g11/efeff77f6fff7fffffff7ff76ffff7g14/7ff7766fff475g17/",
  "dffff75fff7fffff57dfffdf7fff7effffcffffffefffff66fffff4fff66g10/e64ffffeefffe7ffffff4f",
  "ffdg124/dcffff5g20/5ffffffffd5fdff55f7ff7feffffcffffffeffff6fffffffcfffeg13/5fffffefff",
  "efffff6ffff55f5fff5g10/5g14/dfff7fdf7f5fdf755f7f7fffff6fcg15/efcfffe76f7ff7ff7f676f5ff",
  "7g10/777f5ff55g241/dffddffffff6fff7ffffffffdffdf7dfff7g15/77ffffffcfffffffff7ff7ffff5f",
  "dff56fffffffff777edffffefffff7ff7ffffffff66ffff77f7ffeg29/7ffffffff7ff6g11/efffff66fef",
  "ffffeffeffffff7ffff77g17/6f6fffffffff5ff7fffff5g14/5fff7fdff55fdff7dffff77fffff7ffffff",
  "f7fff7f7ff7ffffffff7ffdffffffff7fffffdffffffff55f5ff5dfffff7g25/5f7f7fffffffff7f5fffff",
  "ffffefffffffff7fef7fffef7f6fef7fffffffff6fff4fffffcfefffff6fdfefeg123/5fffff7f77fffff5",
  "g11/dffdf7fffdff5ffdf75g20/7f7fff7ffdff5ff7ff7ff5ff7f77ffdg22/e4fffff7ff7fefff5g14/5ff",
  "fffdffdffff75fffffffeffeg15/7fffffffe5fe6ff5ff7f77fecff7ffffefffff65fffffff7dfff57dff5",
  "f7fff5g22/777fffffff7fff7fffffdg12/77ff55ffffd7ffffdfffffff7dg10/7fff55f7ff5fffffff75f",
  "f5fffffdg13/77ffffffffd57fff7fffffff7ffff5g13/effddffff77g10/7ffcfffffcfffffffffdfffff",
  "feffffcffffdfefffdffffffffdfffffdffffffffddg12/effffdffffffeffeffeefedcfefefefffffffff",
  "efeecffdffcfefefffedcg13/dg20/dff5fff7ffff77fffffff7f77g14/7f7fffffffff5g17/7ff7ffdfff",
  "fffffddfdff5dfdffddfdffffffffdg20/dffddfdffdg24/effffdcfdfffffeffdffffffefcffdg12/efef",
  "fdd"]

/-- Packed bitset 13 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask13 : Nat := sunMask% [
  "fdffddg19/dffdffffffffdff5g18/dg13/7ff7ff7ff7g12/ef7g17/eg140/dg11/dg11/dg18/dg11/eg13",
  "/eg27/dg16/dfffffdg11/dg11/dfffffdg53/dg14/effffffffdffdg65/7fffff7fffffeg11/7g17/dg21",
  "2/7ff7ff7ff7ff7g11/7ffffffff7g47/7g23/7g237/eg23/eg19/efffffffffeffffdg26/dfffffdfffdg",
  "11/eg37/dg15/dg10/7eg40/7fffff7ffffffeg11/effff7g44/7fffeg19/dfffffdg11/dfffdf7fffffff",
  "ffeg13/7fffffdg15/efdg17/cfffdg130/dg29/dffdff5df7ff7ffffffcg11/efffffffdg17/5g27/dg10",
  "/dg14/dg14/7dg11/cg22/7ff7ff7ff7ff7ef5ff7g14/dffddg244/dg23/dg53/5g11/7g98/7g17/7g35/d",
  "ffffffff7g14/dg14/7fffff7g14/7g17/7g11/7g15/dfdfffdg31/dg15/dg19/7g11/7g17/dg143/5g14/",
  "5g20/dff5ffdff5g26/7ffffffff7fffff7ffffffffdg23/5g14/5g14/dfffffdffffffff7g26/7fffffff",
  "f5ff6ff7ffffffffdg14/7g14/dffffffff5g23/7ffffffff7g23/7ff7fffffdg14/dg14/7dffffdffffff",
  "ffdffdfffffdg23/dfffff7g35/7g14/dg27/effffdfffffdg80/dffdg50/dg35/7g11/5g17/7g17/dfffd",
  "fdffdffdg29/dffdffdg41/eg11/dffdg14/effdf"]

/-- Packed bitset 14 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask14 : Nat := sunMask% [
  "g39/7g11/7g21/6fefff7ff7g10/efef7g17/eg134/dfffffdg11/dg30/dfffffffffefefefefefffffffe",
  "ffdg24/dfefffffdfffffdffdfffffdg11/dffdf7fffff7dfffffdg10/6g35/6fffdg13/effffffdfffffd",
  "f7dffff6g12/dffdffdg41/6fffff7ffffeeg10/75g17/dg128/5f7fff5g14/dffdffdg10/7dg22/eg17/7",
  "7ff7ff7f67f65ff7g10/77ffffffff7ffff7g18/dfffffdfffffffffdfffffff7ffff6ffffcg13/6feg17/",
  "eff6g16/cfffffdg129/7g29/7g31/eg21/efeg25/dffddffffdfeg18/dfffffffffdfdfffdffffffeffff",
  "dffffffeffeg27/dg26/7eg10/7g29/7ffff77ffffffeg11/efeff7g23/7g20/7ffff7g18/dfffffdg10/7",
  "ffffff7g23/6fffffdffff6g11/65g17/cg128/ddffff5g29/ddffff5df7ff7ffffffdg19/dg17/5g20/df",
  "f5g14/5g14/dg11/df7g11/6g24/7ff7ff7ff7f67ff5ff7g10/77ffdffdg245/dfffffffeg15/dg40/7g12",
  "/5g10/77feg14/7g135/5g23/dfffffdfffffdg23/7g17/7g11/7g263/5fffff7f77fffff5g11/dffdf7g1",
  "1/75g32/dff7fffffdff7f77ffdg32/7fefff7g23/dffff75fffffffeffeg24/5fefffdffff77g152/5ff5",
  "fffffdg23/dfffff7g26/effffffff7g11/7g30/cffffdfefffdffffffffdg28/effffdg13/efeg17/effe",
  "dg50/dg22/77g14/7g11/7g17/7ff7g17/ddfdffdffdffffffffdg20/dffdffdffdg38/effdffffffffdg1",
  "7/effff"]

/-- Packed bitset 15 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask15 : Nat := sunMask% [
  "g40/77g11/7g19/7g21/ef7g17/7ff7ffdffdffdffdg20/dg65/dffdg14/dffdg17/dffffffffdffdg14/d",
  "g15/dg17/cg35/dfffffffdfffffdg23/dfff7fffff7g11/7fffffdg17/5g17/7fdg15/dfdffffefffdf75",
  "ffff6g15/dffdg11/dffdff7g22/67g10/eg11/75g17/5g125/7ff7f7fff7g19/7g35/efffffeg23/67ff7",
  "fffffff7fff7fffffffe7ffff7g24/5fff7g13/7fff76ffff4g12/67g10/6g10/76dg10/7ffffcg10/7f7d",
  "ffff7fff7g23/7g53/77g22/7g72/6g13/7g29/7g14/dg48/eg11/eg49/7ff7g11/7g29/7ffffff7fffff6",
  "g16/77g22/7g14/7ff7g245/dfffff5g20/dfffffffff7fdff55f7fffffffffdg11/7g25/5g15/7ffff5ff",
  "5g14/5g24/7fdff55g11/cg17/cfffffff7ff7ff7ff76f5ff7g11/77f5ff5g242/dffdfffffff6fff7g11/",
  "df7dfff7g23/cg34/77edg10/7g138/7ff7fffff5g14/5g11/dg23/7g17/7g11/7g14/7ff5ff5g32/7fff7",
  "g31/7fff7fffff7g163/5fffff7ff7fffff5g11/dg11/7fffff5g26/7ffdg14/7ff7g25/e5fffff7ff7fef",
  "ff7g14/5g14/5fffffffeg18/7g10/effffff7ff7ffdg14/7g133/75ff5fffffdg13/77g10/7fff7ffffff",
  "f7g21/dg53/dfefffdg14/dg22/eg17/efffdcg18/edffdg50/7fff7fffff7g25/7g29/7g23/dffdffdfff",
  "fffffdg26/dg32/dg20/dffdg19/"]

/-- Packed bitset 16 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask16 : Nat := sunMask% [
  "g40/7g12/7g19/7g209/dg32/ddg29/effffddg41/7g17/7fffffdg17/5g17/7g17/dfffffdffffdffdg38",
  "/dff7g23/7g23/7g17/dg154/7g35/eg17/77ff7ff7ff7ff7ff7fefffff7fff7ffffffff7g29/5fff7g13/",
  "7ffff6ffff4g12/77fffdffffff7g10/7g12/7ffffcfffffdg205/7g44/dfeg34/dffffffeffffeffffffe",
  "g16/eg18/effffeffffdg11/7g11/7g29/7ffffff7fffffeg11/effff77g16/76ffff7g20/7g28/77fff7g",
  "13/7fff7g19/7g34/7g135/dfffffdg20/7g11/dff55f7ffffeffffcffffffeffff6g25/5fffffffffefff",
  "ff6ffffdg17/dg18/7g10/55g11/cg17/dfffffeffff7fffff76ffff7g11/77ffffddg241/dffdfffffff6",
  "fff7g13/7dg40/7ffffffdffdg11/7ffdffffefffff7g138/dffffffff5g14/5g11/dff7dg19/7g17/7g11",
  "/7fffffdffffffffddfdffddg31/7fff7g11/5g19/7fff7fffff7g19/dg143/5g14/5g23/7ffdffdg26/7f",
  "fdffffffff7ff7g32/5g14/5g14/5g14/7fffffffeg27/dfe7ff7ff7ff7ffdg14/5g134/dffdfffffdg14/",
  "7g14/7g29/dg26/dg167/7fff7g61/7g21/dfdffdffdffffffffdg26/dg32/ddfdg15/efdffdg17/dd"]

/-- Packed bitset 17 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask17 : Nat := sunMask% [
  "ffffffdbffffffffdg23/5ffffffffbfffbfffff9fffffffbfffff7ff5ff3ff7bfffffffbfffbg10/dbfff",
  "ffffbfffbg121/3ff7g20/bg14/dff7fffdg11/9ffffffe7fffeffffddfffffde6fffff3ff7ff6ff7aeeff",
  "faffff5dfbfffbfbg29/bg17/bg53/eg11/ag14/bfffffdg23/9fffffdg26/7fffff6ffbffeg11/7ffbffe",
  "ff9g11/9g152/7g14/7fffffffeg11/eg12/7ff7fe7ff7ff7ff7ff7ff7fefffffffff7ffffffff7g29/7g1",
  "7/7ffffeg18/7g27/eg142/7g11/7g26/7ff7g29/7ff7ff7ff7g11/eff7ffeg17/bffbfdbff9fffff9g23/",
  "dffffffdfbffdbcffffaffffffebg11/affbag13/effffcfff9adfff99g10/dfffffdfffff9g20/bff9fff",
  "ff5dfbff5bcffff8fffffffbfffeffff7ffag14/7effff99efff9adfff1fffff98f3g22/dbffffd7g11/7f",
  "ffdf3fffbeffffaffffffebfffff7fffffefffcg13/affffeefffafffffbfffff8g130/dfffff1g13/d3ff",
  "fbfbff9ff7ff5df3ff5fcffff8ffffffeffffefffffff2ff18g13/7fffffefffag22/bfffff9g29/7dffff",
  "dbcffffdg16/ddffff38ffff7fffff7effff7cdfff9bffff3fffff98g124/bg11/bg14/bfffbffffbfffff",
  "fffbfffbcffff9g11/efffffdffffbaeeg11/affbaeefffaffffbdffffbcffff1g11/3fffffffdfffffdg1",
  "5/5fffff5g13/eg15/5g11/7fffffffcfffdfdfff1g61/eg12/7fffff7fffff6g11/7g35/bg23/3fffbfff",
  "ffff7fffffffffbg13/3g17/7g11/7fffddffffbdffffdfffffdf3g29/7fffbg11/df7fffbfffffaffffff",
  "f3g11/2fff8fffffff3fffffafff8fefffafffffffag125/7ff9ffbffbfffff5fffffffdg15/5fffffdffb",
  "ff5g19/d7ffdff3ff3ff7ff7ffffffffbffffdg18/7g14/1g13/d7g14/7fffffffcg17/dfffffffff1ff7f",
  "f7ffffffff6ffbg11/1fffff9fffffffdfffffffff5fffffffdg15/5g11/dfeffffeg12/dfff5dffffdcg1",
  "3/efffcffffffdfff5dfeffdfffffffdfffdfffffdg14/3fffbffffdg13/dffffdfffffffbffffffffdff6",
  "ff7bg13/affd9defffbffff5dffffd9fffffffbffdfffffdg23/dffffffffbffdbcg17/dfffddfaffbag11",
  "/afaff98defffeg43/7fffffbfffffffffdg31/3g11/bfffff3fffbfffffbfffffbfffffdffff1ffbffdff",
  "fff1g23/5g11/dg14/bg14/1feeff7fffff7ffaff1feeffbffffffffeffdf"]

/-- Packed bitset 18 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask18 : Nat := sunMask% [
  "g76/7ffbfffbfffffffbfffbg19/bfffbg241/bg101/eg11/ag14/bg62/7g11/eg20/bg11/bg233/7g56/7",
  "g51/eg217/7g41/bffbffbffbg68/afffbg22/bg89/7ffeg15/eg16/7ffffffef3g23/bg23/7g23/7g182/",
  "bg18/bg13/7ff7g18/efffffff2ff3ag19/eg99/ag11/efffffeg17/ag244/3g11/bg77/7g17/7g80/7fff",
  "ffeg11/7g35/bg27/bg31/7g17/7g113/bfffbg31/bg125/7g14/7g35/7g20/7g47/7g80/3ff7g26/7ffff",
  "fbg17/7g95/7g134/bg87/efffffefeg95/3g11/bfffffffffbg22/7ffbg77/effffffff7ffffffffeg11/",
  "effff"]

/-- Packed bitset 19 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask19 : Nat := sunMask% [
  "g40/7g35/7ff7ff7g380/eg11/eg77/7fffff6fffffeg242/7ff7ff7fffff7g11/7ffffffff7g47/7g23/7",
  "g251/7g93/eg19/eg86/7fffff7ffffffeg11/effff7ffeg32/7ffffffff7g47/7fffffffffeg13/7fffff",
  "efffeg19/eg182/7ff7ff7ffffffeg11/efffffffefffeg19/eg62/7g35/7effff7fffff7eg346/7g11/7g",
  "98/7fffff6g11/7g95/7g17/7g35/7g65/7g11/7g161/7g14/7g23/7g32/7ffffffff7fffff7g32/7g14/7",
  "g29/7g35/7ff7ff7g23/7g23/7g23/7g71/7g222/efffffffeg95/7g125/eg17/eg11/effff"]

/-- Packed bitset 20 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask20 : Nat := sunMask% [
  "g241/7g41/7fffdg19/7fffffffffdfffffff7fffff7g21/dg172/dg50/7g20/dg152/7g34/eg17/e7g11/",
  "7ff7g11/7ffffffff7g29/7g17/7g320/dg36/dg18/eg35/effffeffffddg52/7g47/7eg16/7ffffffff7g",
  "29/7g17/7g200/dg20/7g11/7ff5df7g16/effffeg25/7fffffffffeg28/dg30/dg29/dfffffeg10/7efff",
  "f7g17/ddg244/dg11/7g65/dg11/7fffffffeg168/7g35/7g17/7g11/7g15/dfffffdg47/dg35/cg157/7g",
  "14/5g29/dg29/dffffffff7g35/7g14/5g14/7g14/7g35/dff7g11/7g14/5fffffdg17/7g95/7g38/7g44/",
  "dg23/dg12/dfffffdg151/7g65/7g21/dffff5g11/5g77/7fffff5g17/df"]

/-- Packed bitset 21 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask21 : Nat := sunMask% [
  "g16/dg36/bg13/bffffffffdffbg11/bfffbg10/dbfffffffbfffbg121/3g41/7fffdg19/7g17/7fffff7f",
  "ffffffffbfffffbfffffdfbfffbfbg113/ag14/bg35/dg35/bg14/7ffbfffffbg11/9g152/7g14/7g50/7f",
  "f7g11/7ffffffff7g29/7g17/7g51/eg142/7g11/7g29/7g50/efffffeg17/bffbffbff9g36/dg49/effff",
  "ffffbaffffddg10/dg11/9g29/5dfffffbg13/bg11/ag14/7fffff99ffffdeffff5fffff98f3g23/bfffff",
  "7g17/7fffbg13/bg29/bfffffffffbg142/dg20/3fffbfffffff7ff5df7g21/eg25/7fffffefffag22/bff",
  "fff9g30/dfffffbg22/dffffffcg11/efffffcffffbg11/98g124/bg11/bg65/bffeg11/effbffeg14/bff",
  "fff3g11/bg29/7g47/7g17/7g248/bg45/dg19/bg11/bfffdg17/dfffffbfffffffbg125/7ff9ffbffbfff",
  "ff5g29/dg29/dffffffff7g11/bg23/7g14/1g14/7g50/9ff7g11/6ffbg11/5fffff9g17/5g65/dg18/cg1",
  "0/5dfeffdg272/7g15/dg31/bg11/bfffff3fffbfffffbg11/dffff7ffbffffffff1g50/bg14/9ffefffff",
  "fff7ffbff1ffeg11/effdf"]

/-- Packed bitset 22 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask22 : Nat := sunMask% [
  "64ecf6ffffffecd4f6fffffffddddfffd577f4c676fcfc47f7f7776dc64e64ef5e64c446e4f44e75d55ff6",
  "c44666e6e664dc66ffffff67e66f64eec7eeffcffdffdfecdfdfffffffeccfcffdfffffccfcfecdfcfffff",
  "ffedcfcfecefdfecffcffccfdfffffffeecfcfecefdfecdfeffffffffdcfffeccfdfefeeeefdfdddg12/ec",
  "cedffdfffdffffffffdcceffffffeddeccecefccecccdcecccccfdddfffecccceeefccecdcecffffffedcc",
  "ececcccd65ecfc75f5f57dd4dcffffffefcccff5d5f5f5c4c46fd4c4f7f7f767c6c4edefccedcccdf7d5d5",
  "75dddf67c4f465e6c665dce5ffffffe5f4e475f4c5eceec47df5d56ed4f5ffffffecfccffdd5fdf4cfec6c",
  "d4c4f7f7f7edeecc64efc46cc4c4e4c4f475d5df77d5d564e6c475dff5ffffff65c4e475d5d5ffffff75f5",
  "5f6ff67ffffffffdcccffdd57ff4c44f7cd44ff7f77f6fc64f75ff5ff6c44fe4c44f7fd55feec44f66e74f",
  "66feffffffff65fc6fe4d44f65ec5c77fd5d6fd65cffffffedccdff7f77ff7e66f6dd4fcffffff65cf4f6f",
  "ef4c75d44ee5cf4dffffff67f46c65e64c65df6dffffff77d57f65c45d66fe66fffddd6cdc56ffffffedfc",
  "cff5ddf5f4cc44fffffff7ff7765cf546fef4475ff5fe4ec4c75dd5f6fcc446ffef46cdcf4ffffff67fc64",
  "eecccd6ffd4675f7576cd556fffffffddddffffdfff6f766g12/65d74664ff4664dd46ffffff7fd5ffffff",
  "ff7ff747f4ddf6ffffff65d56664f547fceccc7ff7f77fd4fcfffffffccceff5d5f5f4dcc47cf4c4f7f7f7",
  "77c6c474efd474ccc6ffffff77f7ff76ccc474e6c47cfcecfffffffdccec74ccc5ececccfffdddecdffcff",
  "ffffefcccffdddfdffffffecfcccffffffedcffcecefdcecccccececcdfddddfeeccccedeecffdddfdffff",
  "ffedececefcfcffeef66fffffffff676g19/efeeefef66efff777f7ff66f6eff6feeeeef6f667ffff7ff6e",
  "666fffffff6fe76g13/6e66764eff67ffff7ecdffeffffffeccffff5dff7f6fff6fffffff7fff7edcffe65",
  "efff77dff7e4fff675dfff66cff67ceff664dff6ffffff65dff664cff775fdfd75f5d57dd5ddfffffffddf",
  "dff5d5f5f5d5ddfdddfff7f7f775d7d575ffd575d5d5f7f7f775d5df77f5d57ff7d575ddf5g13/ddfddf4f",
  "c4475fd556cd454ffffffefdfcffdd575f4dc446cd444fff77765d64c64ff4464d44fe4d444fdddff66d4f",
  "474f6c46fdc64ffffff65d464e4df45f4fc5ff5f5ffffd45ffffffffcccdfffddfff6c45ffcd45ffffffff",
  "5c65ff4ef5ff4c45ffcc47fffd57ff6e67ff4e65ff4dc7ffffffff5c47ff4d45g122/4ec64f5f555fcd454",
  "fffffffcfcfff5d575f4c444ffd444f7f777f5d755fcefccf4c444ffd444f5d55ff6d654ffe644f4df64ff",
  "fffff7f464f5cc4564ec4475f5556cd45ffffffffddfdff5d575f4c44ffedcdcfff77f65c66464ef4564e5",
  "45e4f44575d55ffff4447ce644ecfcecffffff65c46f6ff645g120/64ec4f75f77f7cd55fffffffeccccff",
  "5df7ff4c44f6cdffffff77f65c64f74ff4f64f54ffcc44fffffff66c44f64e64f64dcffffffff65cf7f64d",
  "44f6fffc5ffffff6cdfdffffffffcdfcff7dff5ffdfc57fdfd7ffffffeddffd64ffc564fff5e4dfdf77fff",
  "f6edfc56fffc56cffe5ffffff65dfe564dfcfffff55fff555ffd555ffffffffdddfffd575ffddddffd5f5f",
  "fff77ffd755ffff55ffd555ffd555ffd55fffd555fff755ffdffdffffffffd775ffffff75fd5775f5577df",
  "557fffffffdfddff5f577f5f557fdf557ffffff7df75775ff57fffffff5f5577ff55ffffdff75f75775fdf",
  "7ffffff77f57775f55764ec4f75fd556cdc5fffffffecccdff5fd75f4fc446edc46ffffffedcecef4ef456",
  "4fc4cf4cd44f5dd5f6fcc4466ee54fcddecffffff65cc6ffffffff5ec4575f7f56dd454ffffffedcecff5f",
  "57df7e66eeff444f7fff7edc6446fef446dc4f4e5f44475d7dfffffff65e64475dd75ffffff77c46467cf6",
  "f65ec4675f557ecdcdefffffffcddfff5d57ff4c4466cd446f7f7f775c64664ef46ffffffecddcef7f77fe",
  "eeccf64f666f4dcf6ffffff75c46effffff6ffcf475f555ecd454ffffffefdcfff5d775f6ff66fffffff7f",
  "f7765d6f464ff4475d555e6d45477d75f6ff4456cf64f6cfc64ffffff65d46465d44f66fc4ffffffd6ef45",
  "4ffffffeefccff7f775f6f446fffffffff77767ff4466ff4466f444eeffcc77fd5ff6f4646ef74466fc64f",
  "fffff67f47466f44777ff7f75f55ffcf57ffffffffeefeff5d57ff4c54f6cd54ff7f77f6dc74f64ef4f64c",
  "54fe4c74fffffff66c54f6ff74f64dd6fffffff65c56f64c5ff"]

/-- Packed bitset 23 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask23 : Nat := sunMask% [
  "64ecf6ffffff6cd4f6fffffffddddfffd577f4c456fcd447f7f77765c64664ef5664c446e4f44675d55ff6",
  "c44666e66664dc66ffffff67e66f64c447ecffcffdffdfecdfdfffffffeccfcffdfffffccfcfecdfcfffff",
  "ffedcfcfecefdfecffcffccfdfffffffeecfcfecefdfecdfefffffffedcfffeccfdfeeeeeefdfdddg12/ec",
  "ccdffddffdffffffffdcccffffffeddeccecefccecccdcecccccfddddfeeccccecefccecdcecffffffedcc",
  "ececcccd65ecf475f5f56dd4d4ffffffefcccff5d5f5f5c4c46fd4c4f7f7f765c6c4edefccedcccdf5d5d5",
  "75d5df67c4f465e6c465dce5ffffff65f4e465f4c564ecc475f5d56cd4f5ffffffecfccff5d5f5f4cfc46c",
  "d4c4f7f7f7edcecc64efc464c4c4e4c4f475d5df77d5d564e6c475dff5ffffff65c4e475d5d5ffffff75f5",
  "5f6ef67ffffffffccccff5d57ff4c44f6cd44ff7f77f6fc64f75ff5ff4c44fe4c44f7fd55f66c44f64e74f",
  "66feffffffff65f46f64d44f65ec5c75f55d6fd45cffffffedccdff7f77ff7e66f6dd4fcffffff65cf4f6f",
  "ef4c65d44ce5cf4dffffff67f44c65e64c65df6dffffff75d57d65c45d66fe66fffddd6cdc54ffffffecfc",
  "cff5dd75f4cc44fffffff7ff7765cf546fef4475ff5fe4cc4475dd5f6fcc446ffef464dcf4ffffff65fc64",
  "eccccd6ffd4675f5576cd556fffffffddddffdddfff6f766g12/65d74664ff4664d546ffffff7fd5ffffff",
  "ff6ff747f4ddf6ffffff65d56664f547fceccc7ff7f77fd4d4fffffffccccff5d5f5f4d4c47cf4c4f7f7f7",
  "75c6c474efd474c4c4ffffff77f7ff76c4c474e6c474fce4fffffffdccec74c4c5ececccfffdddecdffcff",
  "ffffefcccffdddfdffffffecfcccffffffedcffcecefdceccccceccccdfddddfeecccceceecffdddfdffff",
  "ffedccecefcfcff6ef66fffffffff676g19/efeeefef666f7f777f7ff66f6eff6feeeeef6f667fff77ff6e",
  "666fffffff6fe76g13/6e66764eff675fff7ecdffeffffffeccffff5dff7f4fff6fffffff7fff7edcffe64",
  "efff75dff7e4fff675dfff66cff664eff664dff6ffffff65dff664cff775fdf575f5d57dd5d5fffffffddd",
  "dff5d5f5f5d5d5fdddfff7f7f775d7d575ffd575d5d5f7f7f775d5df77f5d57ff7d575ddf5g13/ddddd64f",
  "c4475f5556cd454ffffffefdfcff5d575f4d4446cd444f7f77765d64464ff4464d44fe4d444fdddff66d4f",
  "464f6446fdc64ffffff65d46464df45f4fc5ff5f5ffffd45ffffffffcccdfffddfff4c45ffcd45ffffffff",
  "5c65ff4ef5ff4c45ff4c45fffd55ff6e67ff4e65ff4dc7ffffffff5c47ff4d45g122/4ec44f5f555fcd454",
  "fffffffcfcfff5d575f4c444ffd444f7f777f5d755fcefccf4c444ffd444f5d55ff6d454ffe644f4df64ff",
  "fffff5f464f4c44564ec4475f5556cd45ffffffffddddff5d575f4c44fecdcdcf7f77765c64464ef4564c5",
  "45e4f44575d55ffff44464e644ecfcecffffff65c46f6ff445g120/64ec4f75f55f6cd55fffffffeccccff",
  "5df7ff4c44f6cdffffff77f65c64f64ff4f64f54ff4c44fffffff66c44f64e64f64dcffffffff65cf7f64d",
  "44f6fffc5ffffff6cdfdffffffffcdfcff5dff5ffdfc57fdfd5ffffffeddffd64ffc564fff5e4dfdf77fff",
  "f66dfc56fffc564dfe5ffffff65dfe564dfcffffd55fff555ffd555ffffffffdddfffd575ffddddffd5f5f",
  "ff777ffd755ffff55ffd555ffd555ffd55fffd555fff755ffddfdffffffffd575ffffff75fd5775f5577df",
  "557fffffffdfddff5f577f5f557fdf557ffffff75f75775ff57fffffff5f5577ff55ffffddf75f75775fdf",
  "7ffffff75f57775f55764ec4f75fd556cdc5fffffffecccdff5dd75f4fc446cdc44ffffffedceccf4ef456",
  "4fc44f4cd44f5dd5f6fcc4464ee54ecddecffffff65cc6ffffffff5ec4575f5f56dd454ffffffedcccff5d",
  "575f7e6666ff444f7fff765c6446fef4465c4f4e5f44475d55fffffff65e64475dd75ffffff65c46465cf4",
  "f64ec4675f557ecdcdefffffffcddfff5d577f4c4466cd446f7f77765c64664ef46ffffffecddcef7f77fe",
  "ecccf64f646f4dcf6ffffff65c466ffffff6ffcf475f5556cd454ffffffefdcfff5d575f6ff66fffffff7f",
  "f7765d6f464ff4475d555e4d45475d55f6ff44564f64f64fc64ffffff65d46465d44f66fc4ffffdfd6ef45",
  "4ffffffeefccff7f575f6f444fffffffff77767ff4466ff4466f444eeffcc77f55ff6f44466f74466fc64f",
  "fffff67f47466f44577ff7f75f55ffcf55ffffffffeefeff5d57ff4c54f6cd54ff7f77f65c74f64ef4f64c",
  "54fe4c54fffffff66c54f6ff74f64dd6fffffff65c56f64c5ff"]

/-- Packed bitset 24 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask24 : Nat := sunMask% [
  "fffffefffffffff6f6g10/dg28/edff6ff5ff7f777f6f67g14/7f7f7f6g17/6fef7g130/dg13/effedg16/",
  "dg12/dffeffdeeffefefffffffffdfffefcdfefffdcfffffdfffffffffcfcfefefff7fffff7f7fffff6dg1",
  "1/dg10/7ffffffdffff7fffff6dfffffdffffffff7fffff7fffff7f7fffffffff7g17/7f6ffffffdf7fffd",
  "g13/eefeg29/edfe6g16/77ffffffffdf77ffdf77g13/efff7g13/ddfffff7g10/cdg10/5ff7fff5ff7f77",
  "feffedf77ff5g16/ddffef6ff66f77f66g14/7ff6f67g11/dg13/efffdg31/efffdg25/efffdfeg24/7fff",
  "7fffffffffc56fffffffffdg11/dfdfffffff7ff7767ffdfeffffeffff7ff6feg11/cdf6ffef46ffff4g10",
  "/74fffeffffffde7ff7dffffff6fffffffffddg10/7f7g18/7ffffefffffeg18/7ff7f7g19/7f7fffffffe",
  "7ff7f7fff6feg23/7g12/77f7fff6fffef7fff6g18/76f6f6fefffeg15/effffffddfffddg34/dfdg12/ef",
  "ffdfeffefffeg27/dg22/77fffffffff777g28/7ffff777f7g17/6f777g19/6ff77g13/7ff77f7ffff7g18",
  "/eg23/7g10/6g12/6ffff7ffffff6fffffeffff66g17/6fffff7fffdf7f5dffff5fdg10/dg10/5fdffffff",
  "f7f7ff77f7df7ffff7fffffff7f7f777f5dff7f7df7ff7f77g24/7ffd4ffff57fffff6g23/5ffff55ffff7",
  "7ffffdff7ff56f7fffff7ff76fffffff7fffff7ffd5fffff4g19/7fffffff5fffff45g10/eg11/5fffff5f",
  "ffffffff7f6dff7ff5ffffefffffefffff77ffff7fff7f67ff7ff7g10/c7ff7ff7g246/dfffffffff4g23/",
  "5g17/6fffffff7fff777fffffffff57ffff4fffff674fffffcfffffffffc7ffff7g123/7ffff77fffffff5",
  "fffffffffefcg11/5g14/77f7ffffffffeff7fffff6fffffffff6f4ff77f7ff66g17/6f6fffffffdg89/df",
  "ffffdg11/dg10/57ffffd7fffdd7fffffffffdg17/dg11/7fffffff7fffff7g15/7dfffffdg17/77ffffff",
  "f7ffff77f77ffff557g10/dg12/7fff5f7g10/df7ffff7g12/7ff77ffffdff7ff7577g15/77fff777ffff7",
  "f7fff77ffff7fffffffeg16/7ffff77ffffffefffffffff77g11/7ffff7fffffff7ffff7g30/7ff7f7g27/",
  "7g20/7fff77fffff7fff7777ff7g30/77ffff7fffff5f77f55fffffdg22/5fffff57fffffff77ffffeeffd",
  "ffffffffefffffff77fffffff66f77ffeg13/dg13/cfffddffffcdcffffffeffcg26/effeffefffdefffff",
  "ffefeg14/eefedfeefffcfffffffffcfcg23/4ffffffefffdg12/7g10/7f67ffff6fff5ef7ff7ffffffe77",
  "g10/6fff5feffffcg11/4ffff77g15/dfffffffffeg13/dfffffddg17/dfeg18/efddg26/effff"]

/-- Packed bitset 25 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask25 : Nat := sunMask% [
  "g15/6g12/dg41/7ffffe7g191/dg16/dg12/dfffffffeffefefffffffffdffffffdfffffdcfffffdffffff",
  "fffcfcg15/7ffffffdg11/dg10/7g11/7fffff6g66/df7g51/dg70/dg17/ddg10/dg41/dg66/dg67/eg39/",
  "5efffffffffdg24/7f6fffdg29/dffffffd6ffffcg11/cg131/efff7fffff6feg53/eg23/efffffeg22/dd",
  "g39/dfdg18/effeg31/dg22/7g46/77g23/7g23/7g25/7g89/eg28/dfff5fffff5fdg21/5fdg39/dg14/7g",
  "27/dcg11/eg23/dffff5dg10/dg70/5fffffedg22/5fffff5g11/6g17/eg18/7fffff7g10/cg253/dfffff",
  "ffff4g41/6g11/77g10/dg12/7dfffffdfffffffffcg372/5g10/ddg28/dg42/dfffffdg31/7ff7fffff5d",
  "g11/dg16/5g12/dg37/7g29/7fffffffff7g29/7g79/7g32/7g36/7g168/cfffffffffcdcfffffffffdg26",
  "/effeg17/eg18/dfeffffcfffffffffcfcg23/dg10/dg23/7g17/7g23/5g18/dg21/dg29/ddg19/eg21/dg",
  "31/"]

/-- Packed bitset 26 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask26 : Nat := sunMask% [
  "g15/6g41/eg11/77ffff67g190/edg29/dfffffdffffefefffffffffdfffffdffffffddg15/cfcg15/7fff",
  "ffeg12/dg10/7g11/7ffffffdfffffdg22/7g36/df7g17/eg33/dfeg17/7g50/dg17/cg11/5ffffff5ffff",
  "77g11/5g16/ddffff7g56/efffdg61/efffdg41/7g10/dg11/dfdg10/7f6g32/dff6ffffd6g16/cg10/deg",
  "11/efffffffffddg31/7ffffefffffeg18/7g34/efff7fffff6feg47/efffffeg52/ddg39/dfdg16/dg235",
  "/eg35/eg28/dfff5fffff5fdg21/5g11/7fffff7ff7g14/7g14/7fffff7g27/ddg35/dg16/dfffff5g11/7",
  "g17/ddg33/5fffffedg10/eg11/5g17/6ffffffdg10/eg11/7ffffff7fffff7g10/cg253/dfffffffff5g2",
  "3/5g17/6g11/7g11/5g13/dg15/eg134/7g47/7g35/7fffff6g147/7g10/dg29/dg41/7g38/7ff7fffff7g",
  "12/dg16/5g12/df7g17/7ff7fffffdffffffff7g29/7fffffffff7g29/7g17/7g17/7fffffff7g35/7g32/",
  "7g20/7g14/7ff7g166/dfffffffffcdcfffffffffcg29/efffffffefffffffffeg18/dg16/cfcg23/dffff",
  "ffefffdg23/7f6fffff6fff5fffff7g19/6fff5feg16/dg21/dg29/ddg17/dfeg20/dg32/"]

/-- Packed bitset 27 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask27 : Nat := sunMask% [
  "g15/6f7g39/eg15/7f6g19/7f6g17/efeg149/edg29/dg10/efefffffffffdfffefcffffffddfffffdffff",
  "fffffcfcfefefff7fffff7f7fffff6dg11/dg10/7ffffffdg10/6dg14/7fffff7fffff7f7fffffffff7g17",
  "/7f7ffffffdf7g17/eg33/dg19/77g16/77g17/7g31/eg11/7ffffff7ff7f77ffffeg27/efffffeff7ff6g",
  "17/6f67g25/efffdg92/7fff7g10/7g10/dg11/dfdg10/776g18/6g21/56ffff5g11/cg10/defff7ffffff",
  "f6fffffffffddg12/7g53/7g19/7f7fffffffefff7f7fff6feg23/7g25/7fff6g25/efffeg15/effffffdd",
  "fffdg35/dfdg25/eg27/dg91/eg167/7fffdf7f5fffff5fdg21/5fffffffff7f7fffff7g15/7fff7ffffff",
  "f7fffffffff77g24/7ffd5g11/7g23/5g16/dg14/7ff77g17/5g33/5fffffedg10/eg11/5g17/6g17/eg11",
  "/7ffffff7ff7ff7g10/cfff7ff7g246/dfffffffff4g23/5g17/6g11/7f7fffffffff5fffffcfffffff5ff",
  "fffcfffffffffefffff7g123/7ffff77fffffff5g23/7g14/7ff7g17/6fffffffff6f6ffffffff66g17/6f",
  "6g126/77fffff7fffdf7fffffffffdg17/dg25/7g15/7g33/7ffff7ff7fffff777g10/dg12/7fff5f7g10/",
  "dg19/7fff7ffffdffffffff7g20/777ffff7f7g17/eg21/7fffffffeg27/7g282/dfffffffffdfcffffffe",
  "ffcg26/eg18/eg17/effffeefffcfffffffffcfcg23/5g10/dg12/7g10/7f7g12/7ff7fffffff77g14/5g4",
  "0/dg29/ddg40/dg32/"]

/-- Packed bitset 28 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask28 : Nat := sunMask% [
  "fffffefffffffff6feg10/dg28/edg16/e7g16/7g156/dg17/dg16/dg12/dg10/efefffffffffdffffffdf",
  "ffffdcfffffdfffffffffcfcg15/7ffffffdg11/dg10/7ffffffdg10/6dg65/df7g51/dg19/7g17/7g153/",
  "dg17/dg67/eg38/e7g10/dg11/dfdg10/7f6g20/eg12/dffffefc6ffffcg10/7cg10/df7ff7dg28/7g53/7",
  "g31/efff7fffff6feg53/eg21/efefffffeg22/ddffffdg34/dfdg21/eg31/dg22/7g10/77g29/7ffff77g",
  "23/7g23/7g25/7g89/6g28/dfff5dffff5fdg21/5fdg15/7dg29/dfffffff7g27/ddffff5g30/dffff5dff",
  "ff7fffffdg17/7g18/dfffffdg27/5fffff65g22/5fffff5g11/6g11/efffffefffff77g10/67fffff7g10",
  "/c7g252/dfffffffff4g41/6g11/7g11/5g11/6fcfffffcfffffffffcg143/dg23/dg204/5g10/ddg10/dg",
  "17/dg42/dfffffdg17/7g13/7ff77ffff55g11/dg16/5g12/dg19/7ff77g13/7g29/7fff7fffff7g29/7ff",
  "fffffeg27/7g43/7g32/7g36/7f7g33/7g13/7fff5fffffdg29/7fffffff7g27/7g11/7g30/dfffddffffc",
  "dcfffffffffdg26/eg20/eg17/effeffffcfffffffffcfcg23/dg10/dg23/7g17/7g23/5g18/dg21/dg29/",
  "ddg41/dg31/"]

/-- Packed bitset 29 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask29 : Nat := sunMask% [
  "f7fff7fffffffff6f7g19/6f7g11/777fffefffefffff7f777f7f6fffffffffefefffffff7f6fff7ffffff",
  "f7fe7ffefeg127/effffdg16/edg28/edfffffdg12/efffdfffffcffffffddfffffdfffffffffcfcfffeff",
  "f7fffcf7fff7fffffcg10/dffffffff7fff6ffffd5f7fff7ffffdfffffdfffffddf7fffff7ffdff7g11/7f",
  "ff5g11/cg10/d57fffdffffffdg19/7ffff7fffd7g10/dff7ffffffffdfffffff77fffff7g10/77fff5g17",
  "/7fffffffffdfffffeg11/cfffffffffef5ffffff5ff7f77ffffedff7ffdg16/ddffef6fffeff7ff6g11/7",
  "fc7ffefefffffffcffffdg13/efffdg18/dffffffefffffefffffffffdg23/dffffffdg19/7fff6g10/7ff",
  "fffffeffdfffffffff7fdf4g10/776g12/7ff5ff7g13/dff6ffff56ffff5g10/74g10/deg11/6fffffffff",
  "ddg12/6g12/7ff7ff77fffffffddg19/7ffff7fffff7g15/7fffffffefff7f7fff6feg19/efff4fffffdff",
  "f7fffff7dffefffffffff6g22/d5fefffcg15/effffffddfffddg16/ddg16/dddg16/dffffdfdfefefffff",
  "ffffeffffffffdffffffdg91/eg167/7fffdf7f5dffff5fdg10/dffffffff7f5fffffffff7f7fffff7df7g",
  "12/7f7f7fffffff7fdff7ffff777g23/7fff5f7fdfffffdf7g19/7fdf5g11/7ffffdff7ffdff7fddff7fff",
  "7g16/d5fffff7fffffff7fff5g15/5fffffedg10/cdffffffff7f5g17/6ffffffdg10/6g11/7fffffffff7",
  "g11/7fcg129/7ff7ff7f7fffef67g20/6f7g35/6ffffff7ffff7ffffff7ff7g11/7fe7fffff7ffffffefff",
  "ffffff6g23/7g17/6g11/7f7fffffffff7fffff6fffffff7fffffefffffffffefffff6f7g121/7ffff77ff",
  "fffef7g11/cg11/7g14/7ff7g17/6fffffffff6f6ff7effff66g26/ddg40/dg24/dg22/dg18/dg10/77fff",
  "ffffff5f7fffffffffdg11/dfffff5g11/77g10/5f7g15/7g24/77fffffff7ffdf7ff57ffff777g10/dg10",
  "/5f7fff5f7fffffffff75f77g25/dffffffff77g11/7ff77fff777ffff7f7g17/eg16/dffff7fffffffeg1",
  "1/effffcg10/7fffffff7ffffdfffffdg24/77f7f7fff7g21/7f7feg15/7ff6fffffeffff6fff7f777g10/",
  "7ffff7g13/7g11/7ff76g10/dg10/dfffffffff7ffff7fff7ffffff77ff7ffeeffdffffffffefffef7f77g",
  "26/7fd7eg11/5fffffffef574g34/77fff6g11/575fef7ffffff7ffffffffeff7ffefffcfffffffffc74ff",
  "f67ff7g15/5ffffffefffdffffffff7fff7g10/776fffdf6fffdff7ff57g18/6fff5feffffdg11/5g21/dg",
  "29/ddg14/effdffffddg14/efdffffffdg20/effff"]

/-- Packed bitset 30 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask30 : Nat := sunMask% [
  "f7g13/6g41/eg17/6g21/6g13/efffefeg149/edg29/dfffffdg16/dfffffdffffffddg15/cfcfffefff7f",
  "ffff7g20/dg29/dfffffdfffffdffffffff7ffdff7g11/7g26/df7g51/dg11/dfffffff7g50/dg17/cg11/",
  "5ffffff5ff7f77ffffefff7ffdg16/ddffff7fffeff7ff6g46/efffdg25/efffffefffffffffdg23/dg26/",
  "7fffeg10/7fffffffeffdg11/dfdg10/7f6g15/5g16/dff6ffffd6g16/cg10/deg11/efffffffffddg61/7",
  "g34/efffffffff6feg23/dfffffdfffffffff7fffefffffffffeg23/dfeg19/effffffddfffdg18/dg16/d",
  "fdg16/dg10/eg18/dg266/7fffdf7f5fffff5fdg21/5fffffffff7f7fffff7ff7g14/7fffffffff7ffff7f",
  "ffff7g24/7fffdg35/dg16/dff7ffdff7ffdg23/ddg33/5fffffedg10/eg11/5g17/6ffffffdg22/7g23/c",
  "g263/7g23/7g17/6g11/7g11/7fffff7g23/efffff7g123/7ffff77g46/7g30/7ffff7fffff66g27/dg40/",
  "dg24/dg22/dg18/dg10/7g22/dg17/dg41/7g33/7fffffff5fffff7g12/dg16/5g11/7dg28/dfffffffff7",
  "g19/7ffffff7f7g17/eg21/7fffffffeg11/effffeg10/7fffffff7g35/7ff7g50/7g14/7ff7g11/7g154/",
  "dfffffffffdfcg39/eg11/dfdg19/efffffeg13/cfcfffffff7g15/dffffffefffdg23/7f6fffff6fffdff",
  "fff5g19/6fff5feg16/dg21/dg29/ddg17/dffffddg16/dffffffdg25/"]

/-- Packed bitset 31 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask31 : Nat := sunMask% [
  "fffff7fffffffff7g21/7f7g17/efffffffff7f7f7fff7fffffffffefefffffffffeg13/efffefeg127/eg",
  "21/eg29/eg29/cfffffffdg15/cfcfffefffffffff7g71/7g17/7g28/7g71/7g17/7g22/7fffffffffdg17",
  "/eg11/dfffffffff7f7fffffefff7g23/efefffffffff6g76/efffffeg64/6g21/dg11/df4g11/76g32/df",
  "ffffffd6g16/cg23/efffffffffdg97/eg11/eg43/eg33/dg29/dfffdg17/dg47/efffffffffeg279/df7f",
  "5fffff5fdg19/7f5fffffffff7f7fffff7ff7g14/7f7fffffff7fdg37/5fffffffffdf7g19/7fdf5g11/7f",
  "ffffff7fffff7fdfffffff7g17/dg33/5fffffeg11/cfffffffff7f5g17/6g17/7g35/cg135/7f7fffff7g",
  "21/7f7g57/7g269/7g77/6g10/e6g27/dg65/dg41/dg11/7g11/7g53/7g57/5fffff7f7g69/dfffffffff7",
  "g19/7g43/dg12/eg16/cg23/dg30/77fff7g25/7fffeg18/6fffffeffff6g173/5fffffffff5f4g35/7fff",
  "6g11/5f5fff7g35/cfcfff7g19/5g23/7g11/76fffff6g10/7g41/dg75/dg17/dg32/"]

/-- Packed bitset 32 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask32 : Nat := sunMask% [
  "fffff7fffffffff7g23/7g11/7f7fffefffefffff7f7f7fff7fffffffffefefffffffffeg11/7fefffefeg",
  "127/eg21/eg29/eg29/cfffffffdg15/cfcfffefffffffdf7fffffffffcg23/6fffffdf7fff7g17/dfffff",
  "ff7g17/7fffdg11/cg12/7g71/7g17/7ffffdg17/7fffffffffdfffffeg11/eg11/dfffffffff7f7fffffe",
  "fff7g23/efefffefffff6g11/7fcfffefefffffffcg41/dffffffefffffeg40/dg23/6g21/dg11/df4g11/",
  "7g41/dfffffdg11/4g33/dg29/7g59/7fffffffefffff7fffffeg29/dg13/eg33/dfffffcg23/dg41/dg53",
  "/dg265/7f5fffff7g23/5fffffffff7f7fffff7ff7g14/7fffffffff7fdg37/5f7fffffffff7g23/5g19/7",
  "fffff7g27/dg13/7fff7g15/5fffffeg11/cg11/5g17/6g17/7g35/cg141/efeg95/eg65/eg13/7g15/eg1",
  "3/efffffffffefffffef7g127/7g67/efffffffff7feffffffffe7g27/dg65/dg41/dg21/7f7fffffffffd",
  "g11/dfffffdg11/7g11/5f7g57/5fffff7f7g21/5f7fffdg11/7g29/dfffffffff7g15/7fff7g56/eg16/e",
  "g54/77fff7g29/eg18/6g64/eg21/dg32/eeg49/dg13/5g11/4g35/7fffeg11/df5g29/cfffffffffcf4ff",
  "feg19/5g23/7g11/76fffff6g10/7g18/eg10/dg63/dg15/efffffffdg15/efdg27/effff"]

/-- Packed bitset 33 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask33 : Nat := sunMask% [
  "f7fff7fffffffff6g23/7g11/777fffeg17/6g19/7feg11/7fe7ffefeg127/effffdg16/edg29/dg18/eff",
  "fdfffffcfffffffdg15/cfcfffefff7fffff7g20/dg17/dg11/dg20/7fffff7g11/7g26/df7fffdg35/dg3",
  "1/7g17/7g38/eg11/eg18/7ff7f77ffffeg27/efffffefffff6g11/7ff7ffefeg12/dg17/dg25/eg66/7ff",
  "f6g10/7g10/dg11/df4g10/776g35/effff56ffff5g10/74g23/6fffffffffddg66/7g21/7fffffffefff7",
  "fffff6feg23/4fffffdfffffffff7dg38/efffcg15/effffffddfffddg16/ddg16/dfdg27/eg25/dg259/7",
  "fffff7f5dffff5g12/dg10/5fffffffff7f7fffff7dg16/7f7fffffff7fffffffff77g24/7fff5g11/7g23",
  "/5g16/dffffffff7fffffffff7g17/5fffff7fffffff7fff7g15/5fffffedg10/eg11/5g17/6g17/6g11/7",
  "fffffffff7g11/7fcg263/7g23/7g17/6g11/7f7fffffffff7fffff6fffffff7fffffefffffffffefffff7",
  "g123/7ffff77fffffff7g23/7g14/7ff7g17/6fffffffff6f6ffffffffe6g26/ddg40/dg66/dg11/7fffff",
  "ffffdf7fffffffffdg11/dfffffdg11/7g11/7f7g15/7g24/77fffffff7ffff7ff57ffff777g10/dg12/7f",
  "ff5f7fffffffff7dg28/dffffffff77g14/7ffff77fffffff7g39/7fffffffeg11/effffeg10/7g282/5ff",
  "fffffffd74g34/77g17/7g10/7g18/cfffffffffc74fffe7ff7g15/5g10/dg12/7g10/776g12/7g22/efff",
  "ffeffffdg63/ddg38/efdg27/effff"]

/-- Packed bitset 34 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask34 : Nat := sunMask% [
  "effff7g27/7fffff7f7fefff7f7f7f7fffeffeeffffe7f6fff7f6g14/eefefffffefffffffff7feffeefef",
  "feg11/eeg10/eg17/eeg22/effffffeg22/eg18/eg31/eg29/eg13/efefdfffffdfffefcfcfefffdg15/cf",
  "cfefcfffffffdf7fffffffffcg23/6fffffcf7fff7fffff7g13/7fffff7fffff7fff5g11/7fffffff7fff4",
  "fffff5fffffffff5ff7ffff5fffffffffdfffff7ffffffff7ff5f5fff7f7g12/7g11/7ffdff7ffdf5fffff",
  "f7ffff7g17/5fffffffff5ff6g14/cfffff7fffffdff7efcfff7f7ffeffeg17/cfffffffffeffffeeffff6",
  "ffefffffffff7fcffeefeffeffffcg18/eg17/effffcffffffefffffeg28/cg24/effffdeffff6ffffff7g",
  "11/effdfff7fffffffdf4g11/76ffff7ffffff77fffff7fffff7ffff7ffff5effffd6ffdfffffffff7fdf4",
  "effdfdfffffff7f7ffeg14/dg26/eg26/5g27/7fff6eff5fffffffcfff7fffffffeg23/4fef4fcg13/eg19",
  "/7fffffefefffffffffcfefffffffffcfefffcfdfffffdg37/efffdg13/eg11/eg11/efffdg103/eg11/ef",
  "eg11/eg147/7f5g21/7fffffff5fffffffff7f7ff7ff7f7g13/7f7ffffffff77fdg37/5f7fffffffff7g23",
  "/5g31/7g21/dfffff7fffffff7fff5g13/7f5g17/cg11/5g17/6fffefffff7f6fffef4fffffffff6g13/cg",
  "11/cfffef4g149/eg47/eg11/efffffeg17/eg13/7g51/ef7g11/7g15/ef6fffefffffffefffffffffefff",
  "ffef7g127/7f7fffeg25/5fffeg13/7g17/4fffffffff6feffeefeffeg18/ef4ffeffffdffffffeeg40/ef",
  "ffffeeg11/eg16/efffffeg16/deefffffffffdfff7fffffff5fffffffffdfffff7fffffdfdg11/7fff7f7",
  "fffffffff7f7fff5g13/5g23/5g15/5fffffff7g21/5f7fff5f7ffffff7ff7f7g36/7ffff7g12/7ff5f7ff",
  "fffff7ffff6g11/eg16/5eefff7ffffffeffffffeffff6ffffef6fffff7ffff7ffff6effffdg13/7g22/6f",
  "fff4ffffffeg16/eeffffcg12/eg17/7g16/dg29/6ffffffeefffefffffffffdfff7f7fffffff76ef4fff7",
  "fff77ff6ffeeg11/efdfff7f7fffefcg21/7fcffffffffeffff5fffdffeffff4g36/6ffff7efffff7ffff7",
  "fffdff7g11/effeff6ffcf6fffffffffcfc6ffcffeg11/effff5ffffffeffcfffff7fffff5f7g11/76ffff",
  "7effffff7f7f7feffff7ffdfff6fdffefffff6ffcf7g12/eefcg33/7f7g11/7fff7f7fffffffffeg11/eg1",
  "1/6g23/7fffffef7ff"]

/-- Packed bitset 35 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask35 : Nat := sunMask% [
  "fffff7g33/7f7fefffffff7f7fffefffeg11/7f6g33/7fefffeg16/eeg52/effffffeg41/eg31/eg43/eff",
  "fffffffdfffffcfffffffdg15/cfcfffefffffffdf7fffffffffdg23/6fffffcf7fff7g19/7fffff7fffff",
  "7g15/7g11/cg84/7fffff7g11/7g32/7ff6g14/eg21/7f7ffeffeg27/effffeeffff6g12/7feffeefeg26/",
  "eg29/efffffeg64/6g18/eg16/4g11/76g12/7fffff7g10/7fffffeffffd6g16/4g13/7f7g17/dg53/7g35",
  "/7fffffffefff7fffffffeg23/4fefffcg13/eg39/eg15/efffffffdg37/efffdg25/eg11/eg107/eg173/",
  "7f5g29/5fffffffff7f7ff7ff7g15/7f7ffffffff77fdg37/5f7fffffffff7g23/5g31/7g21/dg13/7fff7",
  "g15/5g17/eg11/5g17/6g17/6g35/cg305/eg13/7g15/eg13/efffffffffefffffef7g127/7g31/5fffeg1",
  "3/7g17/6fffffffff6feffffffffeg18/ef6fffffffdg107/dg23/7fffffffffdg11/dg17/7g11/7f7g41/",
  "7g15/5fffffff7g21/5f7fffdg50/7g20/7f7g12/eg11/eg16/7g12/eg11/effffeg12/7fffffeg154/6ff",
  "ffffeefffefffffffffdg13/7fefffffffff77ff7ffeeg11/efffff7f7g27/7fdg13/5g11/cg53/7g29/ef",
  "ffffffffcfcfffeg19/5g23/7g11/77g12/7g113/eg23/eg29/effff"]

/-- Packed bitset 36 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask36 : Nat := sunMask% [
  "fffff7g37/efffffff7f7fffefffefffffffefff7f7g23/efffffffff7fefffefeffeg11/eeg52/effffff",
  "eg103/eg29/cfdg21/cfcfffefffffffdg11/dg23/6fffffcf7g23/7fffff7g29/7fff4g135/dff6g14/eg",
  "11/dfffffffff7f7fffffeg17/eg14/eeffff6ffefffffffff7fcfffefefffffffeg36/effffcg12/eg64/",
  "6g35/4g11/7g35/5g23/4g13/7f7g107/7g19/eg29/dg13/eg39/eg11/eg11/dg37/efffdg25/eg119/eg1",
  "73/7f5g29/5fffffffff7f7fffff7g15/7f7fffffffff7fdg39/7fffffffff7g23/5g31/7g35/7fff5g15/",
  "5g17/eg11/5g17/6g17/6g23/cg11/cg239/eg255/7g31/dg35/efffffffff7feffffffffeg28/dg107/dg",
  "11/dg11/5g21/dg13/7fff7g31/5g39/dfffffff7g21/df7fffdg50/7g22/7g12/eg53/effffeg17/eeg70",
  "/eeffffeg30/7g46/eg36/eeg16/eeg11/eg13/dg23/dg13/7g11/4g81/cfefffffffffcfcfffeffeg11/e",
  "ffff5g23/7g11/7ffffffeg29/efffffeg72/7g11/eg23/6g23/7fffffef7ff"]

/-- Packed bitset 37 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask37 : Nat := sunMask% [
  "effff7g37/efffff7f7f7fffeffeefffffffefff7f7g14/eefffffffefffffffff7fefffeffffeg11/eeg5",
  "2/effffffeg22/eg80/eg29/eg23/cfcfffcg19/cg23/7fffffcf7g23/7fffff7g21/7fffffff7fff4g135",
  "/dg17/eg11/dfffffcfff7f7g23/cg14/eeffff6ffefffffffff7fcfffefffffffffeg41/cg113/5g11/7g",
  "35/7g23/4fffffdfffffff7f7g99/7fff7fff7g49/dg71/dg43/efffdg25/eg119/eg173/7f5g21/7fffff",
  "ff5fffffffff7f7g21/7f7ffffffff77g41/7g33/dg31/7g35/7fffdg13/7f5g29/5g17/6fffefffffffef",
  "ffef4g23/cg11/cfffef4g149/eg83/eg255/7f7g29/dg17/7g17/6fffffffff7feffffffffeg20/4g14/e",
  "eg46/eeg11/eg16/efffffeg16/dfeg21/5g35/7fff7g17/5g13/7g23/7g15/dg29/df7fffdg50/7ffff7g",
  "15/df7g41/7g125/eg77/effffffeefffeg25/efeg11/effeg12/efdg35/cg25/6g57/dg23/ef6ffffffff",
  "fcfcfffcg19/5g23/7g11/7g31/7g10/7ffff7g49/7g17/7g11/eg11/eg11/6g34/"]

/-- Packed bitset 38 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask38 : Nat := sunMask% [
  "fffff7g37/efffffff7f7fffefffeg11/7f6g15/efffffffefffffffff7fefffeffffeg11/eg53/effffff",
  "eg22/eg80/eg23/dfffffeg23/cfcfffcfffffffdf7fffffffffdg23/6fffffcf7g23/7fffff7fffff7g23",
  "/7fff4fffff7g129/dff6g14/eg11/dfffefcfff7f7fffffeg32/efffff6ffefffffffff7fcfffeffffeg5",
  "9/eg64/6g35/5g11/7fffff7g53/4fffffdfffffff7f7g71/5g27/7fff7fff7fffffffcfff7fffffffeg23",
  "/6fefffcg69/cg195/eg173/7f5g21/7fffffff5fffffffff7f7g21/7f7ffffffff77g41/7fffffffff7g2",
  "3/5g31/7g35/7fff7g13/7f5g29/5g17/6fffefffff7f6fffef4fffffffff6g13/cg11/cfffef4g489/7g3",
  "1/5g17/7g17/6fffffffff7feffffffffeg20/4g14/eg47/eeg28/efffffeg18/efffffffffdfff7ffffff",
  "f5g39/7f7fffffffff7f7fff5g37/5g15/dfffffff7g23/7fffdg13/7g36/7g20/df7fffffff7ffff7g30/",
  "eg17/effff7ffffff7fffff7g29/7g135/6ffffffeffffeg13/7fffffffff7fefdg11/7ffeeg11/efdfff7",
  "f7g27/7fdg17/dffeffff6g41/7eg10/7fffdg14/effeffeffeg11/cfcfffcg19/5g21/7f7g11/7g13/7f7",
  "ffffffff7ffdfff7g10/7g20/dg63/eg23/eg29/effff"]

/-- Packed bitset 39 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask39 : Nat := sunMask% [
  "f6fff6fffffffefef6g15/7f7fef776feffeffff7f7fffeeeg13/7f6g15/6f6f6f6ffeffffffff7f66ff6f",
  "ff7eeffdffdffdfeeg11/dffcffdfffffcffcfffffcg11/dfffffffefffeffeg17/dfffffcffeg14/cffdf",
  "fffffffdfddg14/dfedffdfffdg22/ddfffffffffefefefcdcfffdfffefcfcfffffcg13/dfcecfcfcdd75f",
  "ffd75f5fffffcddffffffeffccff5f5f5fff4c4fffcccf7fff76ff6ccfffffffffeeff7ffd577ffff77f5f",
  "dfffef665ffeffffffffdfcecf5f5d5ecffdf7dffdf6eg10/edffcffdffffffffef7cffcff7ffffffffdff",
  "fffff6fffefe6ffff75g11/4ffff75g14/eff5ffdfffffff77f77f6ffe7g10/eeg10/77f7fff7ff7f77fef",
  "f66ffffffff7f6eg13/eefffff6f7ff66g11/7ff6ff6f66fffffdffffddg13/edffdg14/dfdg23/effefff",
  "dg16/effedffeg10/dfffffeffe6fff6fffffffeg10/edfdfff5fdf5fcfdfcfffffff7fff76ffff4g12/e6",
  "g10/7ffffdfffff46cg11/7fff4fffdfdefff5e75f75f6cfd56fffffffdfddffffdfffef766g36/7ff5g11",
  "/7f7g13/5f566f6f5fffefffefff7fffffefeg21/ef6fef6fefffffffff7f7g11/6g13/6fefefffffffeg1",
  "9/efffcffdcfffddffefffefffffffffccffdfffdfffffffcfcfcg11/cfffffffffefefeffddfdfdffffff",
  "fefffffffdg11/dfdeffffffffefffefffffffffefeg19/efefefefeeeg10/eefffffffffeeffeg43/eeg1",
  "21/75fffdf5f5dffdfdddfffffffdffdff5fff5fff5ddfffffff7f7f7fff7d5g13/7fff7ffffff77f5ffff",
  "f7f77g18/dffddf5ffd5ffff5ffdfff5g13/dfffdffffd5ffff55g10/5dg13/7ff55g17/5g13/7fff7fdff",
  "55f5fffffdf5fffffc5g16/dfffff47ffdfddg10/65ffffffff7f6fffff47ffffffff7fefff7f6fff5ff7g",
  "10/47ff5ff5g245/ddffffff6ffc7g11/dg22/77ffff664ffffff7ff7f7fff4557ff55ffffcfcfff6f4eff",
  "feg10/46ffff64dg126/75ff7ffffd5g14/5fffffcf4cffcg10/7ff75fffffff67f7fffff65ffffffff6f6",
  "ffffffff64g11/5ff7ff4f44f6g11/6cg14/eff7fffdffffff7fffdfffffffeffffdffffff67ffffefffdf",
  "77ffff6ffffdfffffd6effeg14/effdfffffdffff75ffffd57fffffffffddffff5f7fffddffff5f7ffffff",
  "fff777fffffffff7f7fff5d7fffffffff7g23/777ffffff75fff777f57fffff77fffffffffddffdf5f7fdf",
  "757fff557g10/57g18/7ff57ffffdfff5f7ff7dg13/dfffff55764ff7f75ff7f6cfcffffffffedfffff5fd",
  "fffcfcef7ffc6fffffffeffeefffffff6ffeeff7fd7ff5ff7f6ffffff7fffffeffeffffffff5fceg133/75",
  "f55fecfddefffffffffdfff7f7fffcf5467cf566ffffff7ff7f6g13/efddefff77g26/7f56effffffeffff",
  "dfffddfeefcdcg13/dfffdfefffeg12/effffdg12/eefcfcffffffeffefffefeffecg11/dfcfcg21/df5ff",
  "fffffffddff7f7f5ffff77fffffffff7777fff7ffffffff7f7ffffffff77fddff7f5fdfff7f577ff7g16/d",
  "dffffffffdfdfffcfdg12/effdfdfffcfdcffcfdcg11/cg11/eg14/eg11/cffeffffffffdfdeffefdff"]

/-- Packed bitset 40 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask40 : Nat := sunMask% [
  "fffffeg11/6g21/7f7fffffffff7f7fffefeg13/7feg15/7f7fff6g17/6fff7g130/dg17/dg29/ddffffff",
  "fffefefefefefffffffefffffffffdg15/cfcfefeg11/7ffffffdg11/dg10/7ffffffdg10/6dg34/eg17/e",
  "fffff7ffffffdf7fffdg17/dg29/dg14/6g17/7ffff77g17/7g128/dfffffdg17/dg67/eg24/7g25/dg11/",
  "dfdfffffff7fff76ffffcg13/6g10/7g10/d6g16/4g12/7ff7fffffdf7g21/7f7g51/7g21/7f7fffffffef",
  "ff7fffffffeg23/7g55/eg26/ddffffdg36/dg11/dfffffffffeg123/eg167/7fffdf7f5dffffdfdg21/5d",
  "dg16/d5g13/7fff7ffffff77g38/ddffff5ffffff7g22/d5ffff55g10/ddg13/7ff77g17/dg17/7fffffff",
  "7fffffff5fffffd5g22/5g17/6dg10/efffffefffffffff7fffff7f6fff7ff7g10/67ff7ff7g245/ddffff",
  "fffffdg12/dg28/6f4fffffffff7f7g21/6fdg15/4g135/7fffffffdg23/dg27/7g17/7g11/7g17/7g245/",
  "7ffff77f77fffff77g10/dg11/d7fff7f7g10/d7g31/7f7ff7g20/777ffffff7fff7feg33/7fffffffeg29",
  "/7g161/77f75fefffdg22/5dffff77fffffff7g18/eg37/5g13/dfffddfeffddcg36/effffdg13/efeg17/",
  "effeeg13/cfcg21/df5fffffffffddg12/7fffffffff77f7g12/7f7g23/7g41/dg23/ddfffffdg38/eg29/",
  "effff"]

/-- Packed bitset 41 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask41 : Nat := sunMask% [
  "f7fff7g11/7g21/7f7fffffffff7f7fffeeg14/7f6g17/7f7ffffeg10/66ffeg134/dg16/edg29/dg10/ef",
  "efefefefffdfffefcfffffffdg15/cfcfefefff7fffff7ffffffffdg11/cg17/dff7ffffffffcg11/eff7f",
  "ffff7fffff7g14/eg11/eff7ffffffffdf7fffdg35/dg11/dg19/7g17/7g35/6g14/eg14/7fff7ff7f77fe",
  "ffeeg26/efffffef7ff6g15/6ff6f66g11/dg13/efffdg92/7fff6g21/dg11/dfcg11/76g18/6g10/7g10/",
  "56g16/4g10/defff7dffffff6fffffffffddg10/7f6g39/7g11/7f7g21/7fffffffefff7fffffffeg23/6f",
  "ff7g11/7g59/effffffddfffddg16/ddg16/dfdg25/eg104/eg14/eg167/7fffff7f5dg17/dg10/5ffffff",
  "fff7f7fffff7dg14/7fff7ffffff77fffffff7f77g24/7ffd5ffff5ffffff7g23/5fffff5g10/dg14/7ff7",
  "7g17/5g17/7g15/5ffffffdg22/5g17/6dg10/efffffeg17/6ffffff7g10/47ff7ff7g246/dg51/6g11/7f",
  "7fffffffff5fffffcfffff6f5g15/6fffff7g128/77g31/5g14/7ff7g17/6fffffffff6f6ffffffff6g18/",
  "6f6eg47/dg48/dg34/7ffffff7fffffffffdg11/dg17/7g11/7f7g15/7g23/777fffffff7ffff7ff57ffff",
  "f77g10/dg12/7fff5f7g10/dg28/dffffffff7g20/777ffffff7fff7feg11/eg21/7fffffffeg21/7fffff",
  "7f7g27/eg139/efffdg25/7ff5ffffffff7g18/efffffff77g28/5g13/dfffdffeffffcg36/eg38/effeg1",
  "4/cfcg23/5g10/dg12/7g10/777g12/7g10/77g68/eg41/eg14/eg26/effeffff"]

/-- Packed bitset 42 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask42 : Nat := sunMask% [
  "f6fffeg35/6feffeffff7f7fffeeg14/7f6g15/efffeffffeffffffff7f6fffefff7eeffdfffffdfeg15/c",
  "g17/eg11/dg14/eg26/eg14/eg14/dg16/edg29/dg16/ddffffffffefefeg21/cecfefcddf7fffdf7fdfff",
  "fffddfffffffffddffffdfffffdf4fffcdef7fff7ffffddg13/7ffdffffffff7g25/efcfffdd5g244/dfff",
  "ffdg17/dg47/dg43/e6fffeg35/cg11/76ffff5g13/6g10/7g10/e6g12/7fff4fffffdfffffff7f77fffff",
  "7g10/dg11/7f7g79/efffefff7fffffffeg23/6fef6feg11/7g27/efeg27/effffffdfffffdg17/dg92/ef",
  "ffeg35/eg16/eg14/eg44/eg121/77fffff7f5dg17/dff7fffffff5fffffffff7f7ffffffdg25/77g44/5f",
  "fffff5g23/5fffff5g10/5dg13/7ff7g32/7fff7ffff55fffffffff5ffffff5g16/dfffff5g17/65ffffff",
  "ff7f6fffff47ffffffff7fefffffeffffff7g10/4ffffff5g245/ddg10/7g11/dg29/65g11/7ffff5g35/e",
  "fffff4g128/7ffffffffdg26/eg10/7fffdg16/edffffffff7feffffffff6g18/efccfeg11/eg15/eg17/d",
  "fffffffeg21/dg19/eg18/effdg10/77fffff77fffffffffdfffff5fffffdg17/777fffffffff7fffff5g3",
  "5/7f7fffffff7fffffff57fffff77g10/dffffdfffff7fffff5d7g10/57g36/7g20/77777fffff7ff7f7g1",
  "8/7g14/6g11/efffffff7ffffff7ff7g32/7g137/7f7ffeffffefffffffffdfff7f7fffffff77ef5ffffff",
  "ff7ff7g15/efdg33/7f5feg15/dffeffffcg36/effffdg15/dg17/effeg14/cfcg23/5fffffffffddg12/7",
  "g11/77fff7ffffffff7f7g15/7g10/7fff7g16/ddg29/eg56/eg14/eg19/"]

/-- Packed bitset 43 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask43 : Nat := sunMask% [
  "f6fffeg11/7g19/efff6fffffffff7f7g19/7feg17/6f6g15/67ff6fff7eeffdffdffdfeg12/dffdffffff",
  "ffcffdg32/eg41/dffdffffffffdfddg14/dffdg30/dg13/efefefffffffeg25/cfcfefefffffffdfffdff",
  "ffffddfffffffffddffff5f7fff4d4fffedefffff7fff7fdg17/7g15/ef6g15/efcfff5d5g244/dffffddg",
  "14/dffdg40/effeg23/eg20/effe6fffeg19/dfffffffff7fcfffcg11/76ffff4g13/6g10/7g10/76g16/4",
  "fffffdfffffffdf77f7fff7g22/7g53/7f7g15/dfffff5fffffffefff7fffffffeg23/6fef6feg11/7g64/",
  "dfffffdg58/eg41/dfffffffffefffeg31/efffefefffeg11/eg13/eg166/75fffdfdf5dffffffdg13/7ff",
  "f7fff5ddg17/5g55/dffddffffddffff5ffffff5g22/d5ffff55g11/dg13/7ff77g17/7g17/7ffff55f5ff",
  "fffdf5ffffff5g16/dfffff4fffdffdg10/6g17/efffffffff7fffffff6ffffff7g10/77ff5ff5g245/ddf",
  "fffff6fff7g11/dg22/7fffffffcfffffffff7f7g21/7f7eg14/5g135/7ff7fffff5g14/7fffffcfedffcg",
  "10/7g20/efffffffff7g10/6g15/7ff4fc5f6g11/7g18/7g22/eg11/e7ffffeg11/6g11/6g18/eg124/75f",
  "ffff7f77fffff77fffffffffddffff5f7fdffdffff757g11/7g33/7ff7g20/777e5fffff7ff7feg12/dfff",
  "ff7fdfffcfefffffe7fffffffeffeg15/7ff7fffffffeg26/cg135/5f7ffeg18/7f7fffcf7ff7ef7ffffff",
  "ff7ff7g15/eg37/7g17/ddfefffdcg23/eg12/effffdg12/eefffeg15/effeg14/cfcg23/5fffffffffddf",
  "fffff7fffff7fffffffff7f77g12/7f7g23/7f77fff7g16/ddg38/efffffeg41/eg34/"]

/-- Packed bitset 44 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask44 : Nat := sunMask% [
  "66f766g10/6766f6f6e6f66777f777f7ff7f7ef66666f6f6f7f666eefffefeffee67f7f666f66ff7f6f6ee",
  "fffe6ff66feefeee67f6e676f667cefddeccfccecfffceccfcceccfedecefddefdfddffefeeefefefeddfd",
  "dfddffffeefeeeeeffffccfdcffefefeffffffcfffcfffffffcefccefcfccfc4fdf5f5f55dcfff44c4f444",
  "c4f444c6f556f5f55dffffffe6f6f6c5f444ccffece6f667c4f456cff44ff6f6f6g12/e6f666e4fcc4d4f4",
  "45f5f5f5f4f4fcffff54f4f474f4f45dfef5f4f5f55dfcf4d4f6f6f7f7f555fcfffff6f676f4f456f4f4df",
  "f7f7f7fefefefff4fff4f455f4f6d4f5f555g120/66f7ff64f4ff4fffff44f6ffeff4ff4ef5fff5f5ff5cf",
  "4ff67f6ffcff4ffddffff66feff45f4ffccfefffeffffeffeff4ff6ff44f6ff44f4ff54ffff46f54455f55",
  "dcffffc54f454c4f44446f574ffffffddfccc6ffff7c5f44cccffecffffff44f6d644f44g13/4ff44f44f4",
  "5455f5d576f66f44ffc4ccffccffffc5ccffccc4ffc44ffff5f5ffddffffff6efff6d5ffc4ccffed67ffef",
  "feffd764ffcf76fff6eefffe4fffdf55ffd544ffc454fff557f57555f57d5fff7f5df775d5f57577f777fd",
  "f57d5df57577f7ffddfdfdddfffd77f777ffffff5df57g19/55f57555f5f55df775ccfdfc44f4fd6ffff64",
  "5f4f5c4fcf4cefffcf5f5fd5cf4f4ffffffd5fdf5ddfffd66f6f6ccfcfe46f4ff76f6f6ffffff4fffff44f",
  "4f444f4f654f4fd54f54654f44f7fff667cf446dcf44657f556f7f7ff5cff66ffffffd5f4f6dcfffe76f66",
  "676f67654f54ffef6f6fefefe5ff4ffd4fc4655f4cffffffffcfdccfffdfcfffffdfcffccfcfdccfefddcf",
  "dfdfdfcfdcdfefffefdfdccfcffecfeffeffcfffefcfdfffffffffefffefffdcffcfdccfffdccfcfdcdg12",
  "0/45f5c64df4cedfffdf55f4c6cff4c647fff6f7f5df7df4cff7f6fec5fcc6cdffeeg13/5f4cf77f6f6fff",
  "fff4ff4cf45fce647f4c655f6c7f7fff7d5ff5ddfff55f5ff55fffffff7ff55f5ff5dddff55f7fff7f5ff5",
  "5ddfffdf7ff77d5ff5fd5ff5g13/dfff5fd5ff5dd5ffd5d5ff5544ff4454f4fc4fff4444ff44ffffff66f5",
  "54f5f5dd5cf444ffffffc5f644dcffee66f66644f45fffffff76f6f7fefefe6ff66f44f4444ff4c474f445",
  "ccfdccffffffcfffccccfcfcccfccceffddcfdfdddfefccceefefecdfcecccfffeffffffcdfcdeecfccffe",
  "feffeefefecffccfccfccccffcdcfefeeg121/44f5444cf4cc4fff4544f44fd5f55d6ef55ff5f55dfcf4f4",
  "fffff6c5f464ccffec66f66644f456c4f44fffffffeeffffcff4ff6ff66e44f4c654f4c755f5ff55f5ff7f",
  "ffff55f5ffd5f5ff57f5fff5f5ff7ff5ff77f7ffd5f5ffddg10/57f5ff75f5g14/dffdff55f5ff77f7ff55",
  "f5ffffffff66f66e4fff4644f646dcfece46f7fef5f7df5cf7467ffff7cdf756cfffeeffffff44f656f4ff",
  "4ff6f6f6eefefe4ff6cf74f6464ff6d654f64f66f76effffff4fff4e44f54ffff74f46f55cf5f55d7cf5ce",
  "e6f7fecdfdfcccfffc66f76e44fd5e66ff6f76fffeeefffe6ff7ff54f54f44f5cc56ff5d44f56444f46cff",
  "ff6455f575c4f66446f574f5f57dffffff66f6f6c5f674ccffec66f66755f5f7cefcef76f6f6eefeff4ff4",
  "ff44f46c44f4e45ff46f44f54646f44e6ffff644fff6c4f4464ef5f6f5f55f5ef5466ef6f6c5f446ccffee",
  "66f66e44ff5effffff76f6f6eefefe4ff4cf4cf46666f6eef4f44775fd4455fc4c5fffff54fc44d4fcc476",
  "fd5df5fd5f5cfc4576fef6ddfcccdcffec7ffe6ff5fd5f54fe4ffefefefffefe5ffc4f54fe4455fdd5g126",
  "/54f5f444f6fccffff466fff6cff4f546f5fcf5f5fd5cf4f5ffffffcff4f4ccfffcffffffccfdfff4f4g14",
  "/cffcffccfcfc44f4f454fff5ffffff4ff45ccfff44fcf6c4ddf5554ef5f4fff57ffdfff56ef6f7ddf5f5c",
  "cfffc6ef6664cf4566cf64fffffffeefeff6ff64f4cf64f4ef4c47ef44555f55555f5fdffff55d7f555ddf",
  "5555ff557fff77ffdff55fff7f7d5f55fddfffd77f7f755f55757f55f77fff7ffffff7ff77f55f75555f5d",
  "555f557e4f544cff64cffffffc4f444c4f445c6f554f5f55dfffffff6f6ffcff444ccffeee6f666ccfcdfc",
  "6f4fff6f6f6eefefeeff44fc4f44cccfccdd4f445"]

/-- Packed bitset 45 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask45 : Nat := sunMask% [
  "66f766g10/6766f6f6e6f66777f777f7ff7f7ef66666f6f6f7f666eefffefeffee67f77666f66ff7f6f6ee",
  "fffe6ff66feefeee67f6e676f667ccfddeccfccecfffceccfcceccfcdecefddefdfddffefeeefefefeddfd",
  "dfddffffeefeeeeeffffccfdcffefefeffffffcfffcfffffffccfccefcfccfc4f5f5f5f55dcfff44c4f444",
  "c4f444c6f556f5f55dffffffe6f6f6c5f444ccffece6f667c4f456cff44ff6f6f6g12/e6f666c4f4c4d4f4",
  "45f5f5f5f4f4fcffff54f4f474f4f455f6f5f4f5f55dfcf454f6f6f7f5f555fcfffff6f676f4f456f4f45f",
  "f7f7f7fefefefff4fff4f455f4f6d4f5f555g120/66f7ff44f4ff4fffff44f4ffcff4ff46f5fff5f5ff5cf",
  "4ff67f6ffcff4ffddffff66f6ff45f4ffccfcfffeffffeffeff4ff6ff44f6ff44f4ff54ffff44f54455f55",
  "dcffffc54f454c4f44446f574ffffffddfccc6ffff7c5f444ccffecffffff44f45644f44g13/4ff44f44f4",
  "5455f5d576f66744ffc4ccffccffffc5ccffccc4ffc44ffff5f5ffddffffff66fff6d5ffc4ccffed67ffef",
  "f4ffd744ffcf76fff6eefffe4fffdf55ffd544ffc454fff555f57555f57d5fff7f55f575d5f57577f777f5",
  "f57d5df57577f7ffddfdfdddfffd77f777ffffff55f57g19/55f57555f5f555f775ccfdfc44f4fd6ffff64",
  "5f4f5c4f4f4cefffcf5f5fd5cf4f4ffffffd5f5f5ddfffd66f6f6ccfcfe44f4ff76f6f6ffffff4fffff44f",
  "4f444f4f654f4f554f54654f44f7fff6654f446d4f44657f556f7f7ff5cff66ffffffd5f4f6dcfffe76f66",
  "676f67654f54f76f6f6fefefe5ff4ff54f44655f4cffffffffcfdccfffdfcfffffdfcfdccfcfdccfefddcf",
  "dfdfdfcfdcdfefffefdfdccfcffecfeffeffcfffefcfdfffffffffefffefffdcffcfdccfffdccfcfdcdg12",
  "0/45f5c645f4cedfffdf55f4c6cff4c647fff6f5f5df5df4cff7f6f6c5f4c6cdffeeg13/5f4cf77f6f6fff",
  "fff4ff4cf45f4e645f4c655f6c7f7fff7d5ff5ddfff55d5ff55fffffff7ff55f5ff5dddff55f7fff7f5ff5",
  "5ddfffdf7ff77d5ff57d5ff5g13/dfff5fd5ff55d5ffd5d5ff5544ff4454f4fc4fff4444ff44ffffff46f5",
  "54f5f55d5cf444ffffffc5f444dcffee66f66644f45fffffff76f6f7fefefe6ff66f44f4444ff4c454f445",
  "ccfdccffffffcfffccccfcfcccfccccffddcfdfddddcfccceefefecdfcecccfffeffffffcdfcdeccfccffe",
  "feffeefefecffccfccfccccffcdcfefeeg121/44f54444f44c4fff4544f44fd5f55546f55ff5f55dfcf4f4",
  "fffff6c5f464ccffec66f66644f45644f44fffffffeeffff4ff4ff6ff66644f4c654f44755f5ff55f5ff5f",
  "ffff55f5ffd5f5ff57f5fff5f5ff5df5ff77f7ffd5f5ffddg10/55f5ff55f5g14/dffdff55f5ff77f7ff55",
  "f5ffffffff66f66e4fff4644f646dcfece46f7f6f5f75f5cf7467ffff7c5f756cfffeeffffff44f656f4ff",
  "4ff6f6f6eefefe4ff64f54f6464ff6d654f64766f76effffff4fff4e44f54ffff54f46f55cf5f55d5cf54e",
  "66f7fecdfdfcccfffc66f76e44f55e66ff6f76fffeeefffe6ff7ff54f54f44f5cc54ff5d44f56444f46cff",
  "ff6455f575c4f46446f574f5f57dffffff66f6f6c5f474ccffec66f66755f577ccfcef76f6f6eefeff4ff4",
  "ff44f46444f4e45ff46f44f54644f44e6ffff644fff6c4f44646f5f6f5f55f5cf54666f6f6c5f446ccffee",
  "66f66644ff56ffffff76f6f6eefefe4ff44f44f46666f6e6f4f44755fd4455fc4c5fffff54fc44d4fc4456",
  "fd55f5fd5f5cfc4576fef6ddfcccdcffec7ffe6ff5fd5f54fc4ffefefefffefe5ffc4f54fe4455fdd5g126",
  "/54f5f444f4fc4ffff466fff6cff4f546f5f4f5f5fd5cf4f5ffffffcff4f4ccfffcffffffccfdfff4f4g14",
  "/cffcffccfcfc44f4f454fff5ffffff4ff45c4fff44fcf444ddf5554ef5f4fdf57ffdfff56ef6f7ddf5f5c",
  "cfffc6ef6664cf4564cf44fffffffeefeff4ff64f4cf64f4cf4c45cf44555f55555f5fdffff5555f555d5f",
  "55557f557fff77ffdff557ff7f7d5f55fddfffd77f7f755f55755f55f77f7f7ffffff7ff77f55f75555f5d",
  "555f557c4f544cff44cffffffc4f444c4f445c6f554f5f55dfffffff6f6ffcff444ccffeee6f666ccfcdfc",
  "4f4fff6f6f6eefefecff44fc4f444ccfccdd4f445"]

/-- Packed bitset 46 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask46 : Nat := sunMask% [
  "66fffeg10/e7g19/7ff7f7ef66666f6f6ffffffeefffeffffff67f7feg12/eefffeffffefeefefe77f6fff",
  "6ff67eeffdefdffdfefffeefffffffdffdeeefffffdffdffffeeefffffffffddffdfffffffefeeeg26/cg1",
  "4/cfddff4fffdf5ff5fffff55fffffffdffccfffffff5ff5g17/45fdfffdf7fff7f4fff6fffffffefffeg1",
  "3/efffef4ffc4f4ffc5fffdfdfff5ffffff55fffffffffcddfff5f5fff55dfffcdcfffef7fff75dfffffff",
  "ffefeffff56fffffffff7fffffefeg15/6dcfff555g240/eefdg20/edffffeefdg26/eg11/effeg20/effc",
  "ffedfefffdfdfffefeffe6fffeg18/effffcfffff5fdg11/efff7fffff4ecfffdfffffffefff7ffffff76f",
  "ffeefffff7ffffffdfffd76fff4fffffdfffdfdfdf77f7fff7ffffffffdfdfd7ff777fdf77d7df575fffff",
  "ffffdfdfdfffdg42/7df5fdffff75fefffef7f7fffffff6fffffffffefeg13/ef6feg11/7fffffffff7f6f",
  "efefefffffff6f6feg13/efefef7f7f7f6feff7ffddefff75f7fff76fffffffffccf7ff777ffffff7fff66",
  "fffffffff4f6fffffe7ff6f6g15/6feffffff7ffdfffffceefff4cffffffffefffeg22/eeg13/effeffeff",
  "feffffeeffffeefffffffefffeg13/efffeg10/eeg10/eg121/65fddefdf5dfffffdfffffffeffccf67fff",
  "ff7f5df7df4ffffffffeffcc7edffeeg30/effccffffeeef7f5d7fdfedg11/5ffffffdg16/7df5ffddfdff",
  "55g10/5dfffffdfffff7f5ff5g23/5ffffffdf7fff5ffff55f4fffef5f5ffffff4cg13/6f57dfff5fdfcf5",
  "4cfffffffff74cfdfffff7f7fefdf75ffffffff6f7fffefffefff76ffdfdfdfff5ccf4f54dg240/7ffdddf",
  "fffdf6fff65fffffffffddd6ff77g18/6eff564efffedffffff7ff577g12/efffffeffdffffffff7ff5eeg",
  "136/7fefff6g13/6eg10/7eg10/efff7fefffeffffffffefefffffffffefeffffffff6ffeg15/efe6f6fff",
  "feffffff6fffcg11/ef66fdfdf7ffff7dfddfeffffeeffdfeecfffcf7fffe64fddeffffff76fffeeffffe6",
  "ffffffefdeffffffff6ffdg121/64fdfff7f77ffffff6ffffffeffdde6ef5f7f5f75f7ef556eefffeefff5",
  "6effffe6ff7fe64ffdg13/eefffe6ff5ffeffdfefffffff6f77775ffdff5ff5f7g12/dffdf76fd7ffdfddf",
  "7cfc4f76fffffffccffcffef7ffefff5fd5ffffffffefefffffeff7ffcfffefeeff5fddg128/4fdfff5f7f",
  "feg11/effcff66f7fff5f5ff7ef4ffffffffeff4ffeeg11/cfdg26/ecfcff76f4fffcg13/ddfffffddg15/",
  "dfdfffdg17/dfdg13/dfddg23/dffdfffffffdddffffff7ffddg11/d5fffffffffddd7fff77fff77g10/7f",
  "7fff5ffffffff77f7f77ff577fffffff7g10/7fff7ffffffdfffffffffddff7fffffff7g18/eff6f777f7f",
  "77ffffffff6ffffffff66fffffff7f7f6feg11/6f7fffffffefff76ffeffeefeffeff7f7f7"]

/-- Packed bitset 47 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask47 : Nat := sunMask% [
  "67g15/7g22/7g10/7f7g23/eg17/effffefffffff77fffff7ffffefffdffdffdfeg24/dffdfffffeg25/eg",
  "27/eg14/dffdg17/ddg22/dg36/eg34/ecffffdg10/dfffffffdg15/5f7fff5fdfffefefffff7fff7fdg33",
  "/efeg17/cfff5g314/eg23/eg20/effe7g33/7fdg15/7fffff4g24/7g11/7g11/77fffcg13/dffff7fff7g",
  "20/dff7dg17/dg49/dfffdffff7g10/7g35/6g39/7g29/7feff7fffffffff5f7ffff6g12/7ffff7ffffff7",
  "fff76g11/6ffffff7ffef6g40/eg53/eg11/eeg17/eg40/eg121/65fffffdf5dfffffdg22/5dffdfefffff",
  "fffeffec7g55/dffdg11/5ffffffdg22/ddfdff55g10/5dg11/7ffffdg32/7fff7ffff5ff5fffffdf5ffff",
  "ff5g16/dfffff5fffdf74g10/74g26/7g14/6g11/eff5f75g241/7fffdfffffdf6fff75g12/6g23/efffec",
  "g15/dg20/eg11/7fffeeg136/7fefff7g13/6g11/7g15/7g16/eg20/6g20/e7f6g11/7g29/7g11/eg12/7f",
  "fffeffdg20/6g143/65fffff7f77g16/dff6ff7f7fdff5ffff756ffffffefff56g35/eeg20/77ff5fffffd",
  "ffdg14/dfffffffdfffdffdffdfe4g10/ecg16/ddg16/eg15/5g137/5f7ffeg17/6ff7fffdf7ff7ff6g11/",
  "eg199/5fffffffffdff7ffff7ffff7g12/7g12/77f7g15/7g10/7fff7g16/dg60/eeg11/eg23/effffeg11",
  "/efffffff"]

/-- Packed bitset 48 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask48 : Nat := sunMask% [
  "66fffeg34/7ffefffffff7f7ffffffeefffefffffff7f7g14/eefffeg13/7fffffefff7eeffdffdffdfeg1",
  "2/dffdg11/dg17/dffdg11/eg26/eg14/dg14/dg17/dg29/dg26/efffeg23/cfeffcdfffffffffdffffffd",
  "dfffffffffcdffffdf5fffddffffcdeg10/ddfffffffffeffffffdg16/efeg17/cfffff7g240/eg59/eg38",
  "/dg17/eg37/5g17/7fffff4fffffdg18/7g11/7g16/4fffffdfffffffdf7ff7g12/dfdg14/7ff7f7g13/dg",
  "47/dfffffffff7fefffef7f7fffffffeg25/efffeg37/efefeg27/eff7fffdeffff5f7ffff6g10/cg13/7f",
  "ff76g11/6fffffeg23/eg31/efffeg53/effffeefffffffeg44/eg121/77fffffff5dg16/ddff7fffffff5",
  "dg17/dffdg53/dg14/5ffffffdg17/dffffdffffff5g10/5dfffffdfffffff7ff5g23/7ffffffff7fff7ff",
  "ff55fffffff5f5ffffff5g16/5fffff5g17/7fffdfffff7f7fffdf77ffffffff6fffffefffffff76g14/cf",
  "54g493/eg29/7eg20/eg10/eg11/effffffff6g18/efeef6g11/6g15/eff7g10/7fffdg13/eefffdf7ffff",
  "ffffdg13/efffff6g18/effdg121/e5ffffffff7g17/dffffdf7fdff5ffffdd6g10/56effffeg30/eg21/7",
  "777fffff7ff7f7g18/7g10/7efe6g10/eeffeffef7ffffff7ff7g10/efffffeg15/7g131/4fffff5f7ffeg",
  "14/dfff7f7fffdffff7ef4g11/6ffeg12/cfdg33/6g19/dg25/dg23/dg15/dg37/dg23/5g21/77g12/7g12",
  "/77f7ffffff7ffffffff7g10/7fff7g16/ddg29/eg44/eg11/eg14/eg19/"]

/-- Packed bitset 49 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask49 : Nat := sunMask% [
  "eg44/effeg11/effffeg24/effffeg161/dg11/cg35/dg47/cg23/5g11/dfffff7fff5fffffffdg23/eg41",
  "/cg246/eg74/eg41/eg31/eg23/7g11/dg18/7g11/7g16/cg33/dfdg83/dg15/7g65/eg11/eg29/eff7g11",
  "/7ffff6g24/7ffff6g17/efffffeg101/eg11/eg29/eg144/6ffffffff5g17/cg11/5fffff6g14/effffeg",
  "47/7g23/dg29/5g17/dg47/7g15/5g29/5g59/7g17/5g494/eg62/eg11/effffffffeg20/eg14/6g17/7g1",
  "1/7fffffeffffeg17/eg18/effffe6g143/eg29/7g11/7ffff6effffeffffffeffffeeg29/eg68/eg41/ef",
  "ffffeg155/7ffeg14/eff7ffffffff7ff7ff6g14/eg47/7g20/dg103/dg23/dg21/7g35/dg41/dg11/7g85",
  "/eg24/"]

/-- Packed bitset 50 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask50 : Nat := sunMask% [
  "6g39/7ffff777eff6f6ffffffeffffeg29/efffffffffeg12/7fffffdfffffdg29/dg28/efeeg27/dg16/d",
  "dg17/ddg11/dg10/5g24/dfffff7g35/effffd4ffffdg18/dg11/dfff5f7fff5fdfffffffffeg19/eg21/e",
  "feg17/cg246/eg71/eg23/eg52/dg23/7ffffffeffffdg18/7g11/7g10/dfffffcg18/7fff7g13/7ffffff",
  "fff7dffff77g17/dg42/7ffffdffff7g10/7g59/7fffffeg29/eg14/7fffffffff5f7fff7eg12/7ffff7g1",
  "0/77g17/e7ffef6g33/cfeffffdg60/eg11/eg29/eg11/eg132/6fffdffff5dfffffdg22/5dffff7g14/ef",
  "fffeg39/efeffffd7ffffdg11/7ffffffdg23/dffff75g17/dfffff7g35/dfffff5ffff7g10/5ffffffdcg",
  "15/dfffff5fdfff77g29/dg18/efff7g13/efff7dg491/7fefff7g13/7g44/eg20/6g20/e7f6g11/6g17/7",
  "g17/effffeg17/eeffdg19/e6ffffffffdg134/6fffffffff7g16/dff7fffffffff5fffff57effffefffff",
  "feffffe6fffffefffdg18/eeffdfffffdg12/7g47/7g46/eg155/7g20/7ff7fffff7fffff7g59/eg134/7g",
  "26/dfdfffffffff77g25/7ff7g26/7g10/dfffffffffdg11/7g59/7f7g35/efffffffff7ff"]

/-- Packed bitset 51 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask51 : Nat := sunMask% [
  "66fff6g24/77fff7ffffff7ef6f7e6f7f7fffefeeefffffffffef7f7fff7f7ffffffffeefffefffeffeeff",
  "fe67fef67efff7eefffefdfdffeffffefffffffffefefffffffffdfffefeg15/dffffeffefefeg22/eg18/",
  "dfdfffeg27/eg19/efffefffeg23/dfffeg21/efffcfcfefcfff5fff7g11/4g17/7f7fffffffffcf7fffff",
  "ffff7fdfffffffffef7fffff7fffff7fff7g19/5fff4fffff7g120/66fffffffdg17/eff7ffffffdfdff7c",
  "fcff77f7fffff7fffdffffeffefffdfcg14/effeff6ff6ffe6ffff66fcfffeffffeg26/efeg13/dfffcfff",
  "ffffffefeeg12/cfeg23/dffeefffefdfdfdfefeg31/efffff5g17/6fffff6g29/7fffffeg11/5fffff4ff",
  "fff57ffff7f5f7g32/7dfff7g13/dg16/7ff5g26/75fdf77ff7f7fcfffefdfffffffffeg11/efffffdfdff",
  "fffcfffcg13/dg11/cg11/efffeg13/dfff5fdfffffcfffd74fff6f5ffff7ffff6g11/eg12/7cfff6g11/6",
  "fcg11/6ffff75fffffefffeg13/4fff6f5g11/efffeg23/eg19/efffefffffefeg11/eg17/efffeg11/eff",
  "fffffeg124/77fff7fff5g27/7f5fffffffff7f7fffffffffdg17/dffff77fff7g18/77fdf7fdfffff7fff",
  "ff7fffffffff5g17/df7fffffffff7g25/7g33/df7fff5fffff5fffffff5f5g29/5g17/6fffcfffffffeff",
  "f4f4fffffffff6feg11/6fff6fffffffcfffcf4ffeffffeffffffeg22/dfffffffffeffeffefefffefeeg1",
  "4/dfffffdffffffffeffefeeffcffeffdfceffcfcg373/7f7ffeg26/7fffcg13/7g15/5f6fffffffff6fef",
  "fffffffeg11/effefffcf6g14/effffeg19/dfffffdg15/eecfffffffffefcg16/eeffffeffffffcfffffd",
  "fffdfefffdfffffffff7fffffff5g17/dg15/7f7fff7f7g15/5g13/7g15/5fdfffff5ffffffe5fff6fffdg",
  "20/7ffff7fdfdff7ffdf66ffef6fffef6efffffeffefeg24/efffff6dfdf67ffffffdfcf777fff6f7ffff7",
  "g14/efe7ffffff7ffff7efef77ffff6fffefefeg11/7fffff7fffffffefffffefefffffffefffe77g131/6",
  "fff6f7f7ffeffff6g12/77fffff5ffff7cf4f7fffffffff6ffeg12/cfdfff7f7g20/edfdfe74fcff7cfff7",
  "fffffffffdfffffff7g12/7ffff5g12/effefffffff7eg14/dg14/effeff6ffeff6ffffffffcfc7ffdf577",
  "fffff7f5fffffff5g21/7g13/7g19/7f5ff7ff5ff77g10/7ff7ff7ff7f5fffffffffdfff6g25/efff7fff7",
  "f7g11/6f6fffffffffeg11/eg11/6fef6fffefefff6fff6fffefffeffffffff"]

/-- Packed bitset 52 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask52 : Nat := sunMask% [
  "66fffeg37/efffff7fffffffffeeeg11/7g16/eefffeg13/7fffffeg181/eg27/eg25/cfcfefcfff7fff7g",
  "11/dg19/7fffffffffcf7g23/7g11/7g23/7fff4fffff7g120/6g26/eg11/dfffffcfffff7fffff7ffffff",
  "ffeffefffffcg14/efffff6ff6g11/cg107/dg11/dfffffeg55/7fffff6g35/eg17/4fffff5g111/dg55/d",
  "g72/7ffff6ffffff7ffff6g29/eg11/6g29/eg31/eg71/eg166/77fff7fff5g27/7f5fffffffff7f7g32/7",
  "7g41/7fffffffffdg19/7g35/7g35/7fff7fffff5fffffff7f5g29/5g17/6fffefffffffefffef4fffffff",
  "ff6feg11/6g11/cfffef4g491/7g29/7fffeg13/7g17/6fffffffffefeffffffffeg18/ef6g14/eg47/eeg",
  "11/eg16/efffffeg18/eg13/7fffffff5g39/7f7g15/5g37/5ffffffe7fff6fffdg35/dfeg11/6eg35/eg2",
  "0/ef777fffff7ffff7g24/7fffffeg17/eg11/7g35/7g131/6fff6ffffffeffffeg13/7fffff7fffffefcg",
  "11/6ffeg12/efdg33/6fcg17/dfffffff7g41/7g15/dg14/effeff6ffeg11/cfcfffdf577g15/5g21/7g13",
  "/7g31/7g10/7g20/dg63/eg11/eg11/eg34/"]

/-- Packed bitset 53 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask53 : Nat := sunMask% [
  "eg30/7g11/efffff7g10/eeg11/7g16/eeg11/efffff7fffffeg181/eg49/efffcfcfffcfffffff7g11/cg",
  "19/7fffffffffcf7fffffffff7g13/7fffff7fffffffff7g19/7fff4g126/effffffffdg29/dfffefcfff7",
  "fffffff7ffffffffeffefffffcg14/effffffff6fffffffff7fcfffeg51/cg25/eg29/efffeg65/7fffff7",
  "g29/7g23/4fffff5g109/7fdf7fff7g49/dg59/5g11/dfffff6g37/efffeg11/7feg11/effff7ffffffeff",
  "feg103/eg171/7fff5g27/7f5fffffffff7f7g32/77g23/7fdf7g13/7fffffffffdg19/7g35/7g33/df7ff",
  "fdfffffdfffffff7f5g29/5g17/6fffefffffffefffef4g23/6fff6fffffffcfffef4g489/7f7g47/7g17/",
  "6fffffffff7feg29/6g14/eg47/eg29/eg22/dg15/7fffffff5g35/7fff7f7g15/5g31/dfffff7ffffffef",
  "fff6fffdg29/dfffffdfefffff7ffffffeg46/6fffffffffcf7fffffff7ffff7g24/7fffffeg17/eg11/7g",
  "29/efffef7g135/6ffffffeffffeg13/7fffff7fffffefcg11/6ffeg12/efdg33/7fcfffefff7fffffffff",
  "dfffffff7g41/7eg14/dg14/effefffffeg11/cfcfffdg19/5g21/7g13/7g21/5ff7ffffff7g13/7ffffff",
  "fdfffffffffdg51/7f7fffffffffeg11/eg11/6fff7fffffffff7fff7g16/"]

/-- Packed bitset 54 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask54 : Nat := sunMask% [
  "g60/eeg28/eeg11/eg11/eg153/eg83/cg23/4g19/7fffffffffdf7fffffffff7g11/ef7g15/7g23/4ffff",
  "f7g120/6ffffffffdg29/dfffffeg11/7ffffffffeffefffffcg14/effffffff6g49/eg29/eg13/efeg27/",
  "efffefffffdg35/eg23/7fffff6g29/7g17/5fffffcfffff5g227/5g11/d7ffffef7ffff7ffff6g11/eg17",
  "/eg11/6feg11/6g11/efffeg13/efffef7g71/eg11/eg17/eg23/eg124/7ffffffff5g29/5g44/7ffff7g1",
  "9/7g17/7fffffffffdg19/7g35/7g35/7fffdfffffdfffffff7f5g29/5g17/6fffefffffffefff6f4fffff",
  "ffff6feg11/6fff6g11/ef4ffeffffeg39/eg14/eg14/dg23/cg13/cg378/eg119/effffeg42/eg10/eg18",
  "/eg28/dfffffffff7fffffff5g35/7fff7f7g15/5g31/dfffff7ffffffeffffefffdg20/7ffffffffdffff",
  "fffe7ffff7fffffeeg46/6fffffffffef7fffffff7ffff7g24/7g10/7g12/eg11/7g29/efffff7g142/eg1",
  "7/77fffff7fffffffeg11/6g15/efdg33/7fffffeg13/dfffffff7g12/7g28/7eg14/dg37/cfffdfdfffff",
  "ff7f5fffffffdg21/7g33/7f5fffffffff7g13/7fffffffdfffffffffdg29/efffffffff7g11/7f7ffffff",
  "fffeg11/eg11/6fff7fffefffffffff6g16/"]

/-- Packed bitset 55 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask55 : Nat := sunMask% [
  "eg47/eg11/eg29/eg11/efffffeg160/eg23/eg53/efffffcg11/7g11/5g17/7g11/dg23/eg41/cfffff7g",
  "269/eg29/eg15/eg31/eg41/eg23/6fffff6g35/eg11/5fffffcfffff5g240/7ffff6ffffff7ffff6g11/e",
  "g12/7ffff6g11/6g29/eg17/eg17/eg23/eg23/efffffeg35/eg11/eg132/7ffff7fff5g29/5g73/7g23/d",
  "g29/7g65/7fffff5fffffffff5g29/5g17/7g17/7g23/7g17/5ffeffffeffffffeg32/effeffefeffffffe",
  "g14/dg20/effcffffffffeffffcg375/7ffeg44/7g17/eg11/effffffffeg11/effffffff6g14/eg47/eg1",
  "0/eg18/efffffeg22/dfffffffff7fffffff5g33/7f7fff7f7g15/5g29/dfdfffff5ffffffeffff6fffdg2",
  "0/7ffff7ffffff7ffff66ffef6fffff6efffffeffeg26/efffffeffdf67ffffffffef7g12/7g35/7g59/7g",
  "140/7ffeg17/7g11/7ff6g11/6g17/dg32/7g20/dfffffff7g12/7ffff7g23/7g36/7g16/dfffdfdg17/dg",
  "21/7g35/5g23/7fffffffdfffffffffdg37/7g53/efffffeg11/eg12/"]

/-- Packed bitset 56 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask56 : Nat := sunMask% [
  "g240/eg11/effffcg11/eg18/effffefffffeg53/cfffffdg17/cg17/7g11/dg11/7g11/eg17/7g23/cfff",
  "ff7g120/6ffffffffdg17/7g11/5ff7ff6ff7ffffffff6ffffffffeffefffffcg14/effeff7ff6ffffffff",
  "6g28/cg11/eg29/eg15/6g29/efdfffffdfff7g31/6g23/6fffff6g29/7fffffeg11/5fffffcfffff5g47/",
  "dg65/dfffffdeg11/6g29/7g65/eg16/eg11/eg11/6g17/6g11/6g11/eg17/eg17/eg17/eg11/dg11/efff",
  "ffffffdfffffffdfffffefffffeg35/eg11/efffffcfffdfdg120/7ffffffff5g17/7g11/5g65/df7fffff",
  "7fff7f7g17/dg17/7g11/5g65/5fffff5fffffffff5fffffffdg17/7fff5fffffff7fffffffff7f7g15/7g",
  "13/7fffffffff7g13/5ffffffeffffeffffffeg14/efeg15/efeeffefeffffffeg14/dg20/effcffffffff",
  "effffcg258/7g14/7ff7ffffffffdff7ff7ff7ff7g23/7g23/dfffffdff7g23/eg32/7f6fffffffff7f6g1",
  "5/eg11/ef6ffffffeg11/effffefff6g14/eg35/effffeg36/effffeeg22/dfffffffff7fffffffdg30/7f",
  "f7f7fff7f7g15/5g13/7fffffffff7fffffffd7ffff5ffffffeffffefffdg20/7ffffffffdff7ffff66ffe",
  "f6fffff6efffffeffeg26/effffffffcff7ffffffffef7g12/7g35/7g59/7g140/7g17/6ff7ffffffff5ff",
  "7ff6g11/6g17/dg32/7g20/dg38/eg11/eg29/efffff6g16/cfffffdfffffffff5fffffffdg21/7g17/7g1",
  "7/5g23/7fffffffdfffffffff5g11/7g17/efffffff7g15/6g19/efffeg13/6fffefeg11/eg12/"]

/-- Packed bitset 57 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask57 : Nat := sunMask% [
  "g257/cg11/eg23/eg59/cg23/cg17/7g11/dg23/eg41/cfffff7g257/eg11/eg45/eg29/efffffffdg35/e",
  "g23/7g53/5fffffcfffffdg47/dg65/dfffffdeg11/6g29/7g94/eg11/eg17/6g23/eg35/eg29/dg21/dff",
  "fffffdfffffeg41/eg11/efffffcfffdfdg120/7ffffffff5g17/7g11/5g65/df7fffff7g41/7g11/5g65/",
  "5fffff5fffffffff5g29/5g35/7g23/7g20/eg11/eg32/efeeffefeffffffeg14/dg20/effcg13/cg378/e",
  "g62/eg11/effffffffeg11/effffffff6g14/eg35/effffeg36/effffeeg22/dg120/effffffffdg20/7g1",
  "1/7ffff6effefeffffffefffffeffeg26/effffffffcff7ffffffffef7g249/7g17/7ff7g11/7ff7g29/dg",
  "32/7g20/dg86/7g16/dg45/7g35/5g23/7fffffffdfffffffffdg37/7g59/eg11/eg12/"]

/-- Packed bitset 58 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask58 : Nat := sunMask% [
  "g269/eg83/cg23/cg17/7g11/dg11/7g11/eg17/7g23/cfffff7g120/6ffffffffdg17/7g11/dff7g14/7f",
  "fffffffeffefffffcg14/effeg14/6g28/cg11/eg29/eg45/efffffffdg35/6g23/6fffff6g29/7fffffeg",
  "11/5fffffcfffff5g47/dg71/dg12/7g29/7g82/eg11/eg11/6g17/6g11/6g29/eg17/eg252/7ffffffff5",
  "g17/7g11/5g65/df7g141/5g29/5g17/7g17/7g23/7g20/effffeg42/effefeffffffeg14/dg23/cffffff",
  "ffeffffcg378/eg95/eg23/eg35/eg41/eg28/dfffffffff7fffffffdg30/7ff7f7fff7f7g15/5g23/7fff",
  "ffffd7ffff5ffffffeffffefffdg20/7ffffffffdff7ffff66ffef6fffff6efffffeffeg35/cff7g10/7g1",
  "2/7g95/7g140/7g17/7g29/6g17/dg53/dg38/eg11/eg52/cfffffdfffffffff5fffffffdg21/7g35/5g23",
  "/7fffffffdg39/efffffff7g15/7g37/6fffefeg11/eg12/"]

/-- Packed bitset 59 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask59 : Nat := sunMask% [
  "g240/eg11/effffeg30/eg64/cfffffdg17/cg29/dg23/eg41/cfffff7g257/cg87/efffffffdg59/7g41/",
  "eg11/5fffffcfffff5g47/dg71/dg12/7g29/7g82/eg11/eg29/6g23/eg35/eg51/dg209/5g17/7g11/5g6",
  "5/df7g11/7g129/5g29/5g35/7g44/effffeg42/effefeffffffeg14/dg23/dg13/cg258/7g14/7ff7ffff",
  "ffffdg11/7g47/dfffffdff7g23/eg62/eg11/eg20/eg23/eg35/eg41/eg28/dg120/effffefffdg20/7g1",
  "1/7ffff6effefeffffffefffffeffeg35/cff7g10/7g12/7g95/7g140/7g17/7g47/dg53/dg38/eg11/eg5",
  "2/cfffffdfffffffff7g29/7g35/5g31/dg39/efffffff7g15/7g23/eg17/efeg24/"]

/-- Packed bitset 60 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask60 : Nat := sunMask% [
  "g257/cg35/eg59/cg23/cg17/7g11/dg23/eg41/cg263/eg89/dg65/7g53/5fffffcg53/dg72/eg11/6g12",
  "4/eg29/6g23/eg35/eg29/dg21/dfffffffdg47/eg11/efffffcg135/5g17/7g11/5g65/df7g141/5fffff",
  "ffdg17/7fff5fffffff7g27/7g37/5ffffffeg46/eeffefeffffffeg14/dg23/dg13/cg378/eg34/6g27/e",
  "g32/eg23/eg35/effffeg36/effffeg144/eg29/7g16/6effefeffffffefffffeffeg35/cff7g260/7g17/",
  "6ff7g77/7g170/7g35/7g79/7g35/eg23/eg11/eg12/"]

/-- Packed bitset 61 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask61 : Nat := sunMask% [
  "g250/7fffff5cffffdffffffcg10/5g12/eg11/dg40/7fffffdcffffdg18/dfff7f5fffffdfff5f7fffdfd",
  "fffffffffeg19/efffcg17/efefff5g13/cg246/4g11/cffffefff5f5effffe5ff5g14/7g16/cg39/df7df",
  "fffdg22/ddffffffcffffeg10/dfffffff7ffff7ffffffcffffdg18/7fffffefffff5fffdffffff5cfffdc",
  "ffffffdfffffdffdg14/dffdfdg11/dg66/dffffdffffffcfffffcff5ff6fffff5ffdffcffcg11/5g20/df",
  "ffff7ff7ffcffcg29/cff5g11/5fff5fdff75f7fff7e7ffd57dff4fe5ff5d7g24/dffffe7ff6f6g33/cfef",
  "fffdg11/dg17/ddfffffdg11/dg11/eg11/cg29/efffdfffffffcffffdcfffddg121/efffdfcff5dfdfffd",
  "fdff5f7cff4g11/5dg19/cffffeg30/eff7fffffdf7dfffd7fff7dg11/7fffff7fffff77g10/77ffff7g30",
  "/7g34/7ffffff7ffff7fffff7ffff5ffffffddffff55fffffffff5d7fff5fdg34/dg22/7ffffff77fffff5",
  "fffddfcfffdfffffffeffffedffdfffffffcfffdg14/effefeffffffeffffeffffffdffddg31/dfffdcg12",
  "6/7fff5fffffdf7fff7f7ff55fffffff7ff55g30/dfffffffffdg36/dffff7g128/eff7ffeg16/e7ff7g26",
  "/effffeffffffeffeg20/6g11/effffffff6ff6g11/6fff5ffff55fffffff7ff55ffff55dffffffeffffeg",
  "15/7ffeffdg14/effffe6ff7fffffd7g11/5g121/6fffffefff7g12/7effcfe5ffdffffff5fffffffeffef",
  "effffffcffffe6ffeffdfffdg19/cffddffffc7g10/eg24/7g11/7fffff7g28/eg170/5fffffdff7ffffff",
  "ff7fffffdff6ff5ff7fffff7g20/dg11/dg35/7g135/7g11/7ffff77g11/7ffff77g28/7g36/7g22/7g17/",
  "7fffff7g31/efff7f6g23/eg11/eg12/"]

/-- Packed bitset 62 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask62 : Nat := sunMask% [
  "g269/cg35/dg46/dcffffdg18/dg11/dfffff7g35/eg23/eg17/dg246/eg11/effffeffffffeffffeg35/e",
  "g78/cffffeg23/7g11/dg18/7g11/5g10/7dffffcffffffdg107/dffffdffffffeg11/6g11/eg41/7fffff",
  "eg47/7fffffffff5f7fff7eg11/e5ffff7g29/e7ffff6g35/effffdg11/dg48/eg11/cg29/eg11/eg10/dg",
  "121/efffdg19/eg40/eg41/7ffffd7ffffdg11/7fffff7g17/7g36/7g34/7ffffff7ffff7g35/dg41/dg29",
  "/77fffff7ffffdg241/7fffdfffffdf7g17/7g221/eg17/7g34/effffffeg23/eg35/6fff5g13/7fff5g13",
  "/effffeg18/eg22/e6g21/dg121/7fffffffff7g19/7g22/eg11/e7fffffffffdg29/7g47/7g229/dg249/",
  "7g71/7g78/efffff7g35/eg12/"]

/-- Packed bitset 63 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask63 : Nat := sunMask% [
  "g257/cg11/cg23/eg11/dg47/cg23/dg11/dfffff7fffdg11/eg19/eg41/cg246/eg11/effffeg11/eg35/",
  "eg83/eg23/7ffffffeffffdg18/7fffffefffff7g10/5fffffcg15/dg17/dfdg83/dffffffeffffffff7ff",
  "6g14/eg47/eg29/eg31/efffffffff5feg41/eg33/dfeg41/dg23/eg11/cg29/eg11/efffffffffdg122/e",
  "ffffffff5g17/cg11/5g20/effffeg39/df7fffff7g119/7g15/5fffffffdg21/5g59/7g13/dfffdffeg11",
  "/eg16/cg18/effefeffffffeg14/dg37/cg375/7ffeg47/eg14/eg20/eg11/effffffff6g14/eg35/effff",
  "eg36/effffeeg143/6g29/7g17/effefeffffffeffffeeffeg26/effffffffcg11/eg269/eg251/7g89/7g",
  "17/7g37/efffffeg23/eg11/eg12/"]

/-- Packed bitset 64 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask64 : Nat := sunMask% [
  "g293/eg11/dg47/cg23/dg17/7fffdg11/eg19/eg41/cg246/6g11/effffeg47/eg102/7ffff7g11/dg18/",
  "7g22/5fffffcg119/dffffffeffffffff7ff6g92/cg31/efffffffff5g43/eg35/eg77/cg29/eg11/effff",
  "fcfffdg122/effffffff5g17/5g11/5g65/df7fffff7g41/7g77/7g15/5g29/5g73/7g18/effffeg30/eff",
  "efeg11/eg47/cg378/eg52/eg42/eg23/eg35/effffeg36/effffeg144/7g26/dff7g20/efeg11/eg33/df",
  "ffffcg11/eg521/7g89/7g17/7g37/eg41/eg12/"]

/-- Packed bitset 65 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask65 : Nat := sunMask% [
  "g305/dg47/cg41/7g59/eg17/dg246/6g11/cg11/eg40/eg78/cg23/7ffff7g11/dg30/dg10/7fffffcfff",
  "fffdfffffdg106/dffffffeg11/6g11/eg41/7g53/dfffffdg17/dfffffdffff7g35/6g35/eg77/cg41/ef",
  "ffffcg126/eg23/eg40/eg41/7fffff7g119/7g113/7fffff7ffffffdg71/dg40/dg378/eg52/eg66/6g35",
  "/effffeg36/effffeg144/7g29/5g22/eg11/e7g293/dg23/dg47/dg352/efffff7g35/eg12/"]

/-- Packed bitset 66 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask66 : Nat := sunMask% [
  "5f5f1fffffff7f1f9f5fbff5ff9ff95f9f13ff3f7b5f1f117fbff3ffffff5f1f11ff3fbfff1f59df9fd97f",
  "7f7fffbf73g10/9b5fff995f3f19ff5f8fef1f1fef1f0fdfbff1df9ff9cfbf8fef3f2edf9f13cf9ff2g12/",
  "cf7f86ef3f62df9fd9ef7f6fffffffff1f44dfff42dffff8df5f114f6f0f4f6fff6f2f0f5fbff1dffff9ff",
  "ffff6f2f2bdf3f31g12/4f2ff04f6fd7cfaf40cfafc86f6f6fff7f66ff2f00cffff27fff914f2f00ff4fff",
  "ff9fffff0fffffaff0ff9ff9ff8ff2ff2ffaff1ff1fffff2ffffffff0ff1ffffffff0ff0ffcff8ff6fffff",
  "2ff2ff0ff0fffff2fffff8ff0ff04f4f8f4f0f9f6f0fff4fffffdf9fffffffff6f2faf7f3fbf4fcfffffff",
  "ff4f0f8f4f2fff4f1fcfcf8fcf6f6fefff6fefff0faf4fffaf5fffef4f2f8f6f6fffff6fff6fffff6feff2",
  "fffffbffffff6f6ffa7f7ff36feff2ffffff6ffff2effffe6f6ff2efeffa6f7fffff7ff2fffff36ffff27f",
  "fff26f6ffe6fff6f7f7f7f6f6f6ffffff6ffffff6fff666f6f6effffff6feff6ffffff7fff66ef6fe6efef",
  "eeffefee6f6f6fff6f66ffff666fff667fffe66f6f66cf4fff4f4fffef4fff6ffff6dfdffd5fdff76f6ffe",
  "5f5ff55fcff7ffffff4f4ff4cffffe4f4ff4cfcffc6f6fffff6ff7fffff45ffff75ffffc4f4ff44f4f6f4f",
  "0fff6f2f2fcfaff4fffffb4f8faa6fff2a5f1f31ffafffffffff5f0f20cfafae6f2ff2cf8ff8ffffffff6f",
  "62fffff84fff225fffe44f0f206f6f6f6f6f7f6f6f6f7g11/efefef6f6f6fff7f7fefefffffffff7f7fff6",
  "fefefef6f6fefeg13/6fffefefefffff7g11/7f6f2f4f0f1f6fff2f5faff0df9ff9ffffff6f2f2e5fdf114",
  "ffff2ffffff4f0f004f6f86g12/6fff6fffff62ff4f004fff025fff88ffffff4fff0f5f2f1f7f0f0f6ffff",
  "3g12/ef2f2aff1f116f9ff2ffffff4f0f004f2f864f6f44ef8ff8g10/72ff0f014fff46dfff844f2f007f7",
  "fffff3fff7f3fff7fbff3ffbffb7fbff3fffffbffffff7fbff3ffffff7fbff37fbff7ff3ff3g20/bff37ff",
  "ff37ffff37f7ff76f4fcfffffffef8f8f7ffff9ff9ff9ffffff6f2faa7f1fb9g12/6f4fccffffff6f2ff0e",
  "f8fc86f6fefff2fe3ffffff6fffa27fff917f1f914f4f0f4f2f1f6f0f2f6feff0ffffff4f8f0a6f2f2aff1",
  "f114f8ff6ffffffefcf894f2f864f0f40g20/4f18ffff027fffa64f0f00cf4fffcf4f1fef0f8fcfaff0ffb",
  "ffbcf8f02ef6ffadf1f11fffff2ffffffdf0f00ffffffcf0f40dfafc8ef6f6fff2f66ffff00dfff37ffffa",
  "2cf0f004f4f4fff0f1f6f2f2f4ffff0ff9ff94fcf02efafaa5f1ff1cf8ffaffffff5f1ff35f3f9f5f1fd5c",
  "f8fc86fff6g13/4fff02ffff804f2f40ff6f0fff6f1fff7f0fffeg13/1fff6f2fff7f3fffeg11/7f0fff6f",
  "8fff6f6fffefefffff6fff7fefff6f0fffff4fffff8fff6f0f5f7f0f4f1f1f6f1f2f4fbff2ff9ffb4f9f42",
  "ffffff5f1f134f9ff2ffffff4f1ff24f7fc65f1ff2cf9fca6f7f6fff3fe2ff1f026fff625fff8f6f3f22g1",
  "22/cfff4f0f1fef6f2g13/5f8ff26f6f2a5f1f195f9ff3ffffff5f1f194f2f866f2fe2cf8fc8ff6f6fffff",
  "efff0f885fff935fff804fff104f4f0fffffff6f4f4fcfafffffffff6fff026f2f6a5f1f93cf8ffag12/4f",
  "2f866f0f40cf8fc8ef6f6fff2f62ff0ff0dfff8adfff8f4f2f40dfdfbf5f1f3f7f3f3f5fbff1dfdffdffff",
  "ff7f3f3b7f3f337fdff3ffffff5f1f31ff3fbf5ffff1ff9ff97f7f7fff3f7fff3fb3dfffbbffffff5f1f31",
  "6f6f8f4f0f1f6f1f4f5faff0df9ff9ffffffef2f2a5f9f11cfaffaffffffcf2f004f2f864f0f40cfcffcg1",
  "0/62ff0ff04fff02ffffff4f6f466f6fff4f6f1f6f3f0fffbff2ffffff4faf03efafaa5fbf136faff2ffff",
  "ffffaf8affffff5f2ffacfafca6f6f6fff2f62ff2f224fff025fff826f2f026f6f2f6f2f3f6f6f6f6faff2",
  "ffbfff6fff266f2f2a7f3f337fbff3ffffff6faf666f2fe66f2f62efafea6f6fffffaffafffff26ffff37f",
  "ffafefffba4f4fff4fcf5fef8fcf5fafffdf9fff4f8f4f6f6f6f7f3f7f4g11/4f0f4fffffff4f0f4fcf8fc",
  "fffef6fffffffff8fcf4fff4fffffcf4f0f4g121/4f4fff6f6fff6f2fff5feff4df9ff94fcff66f2ffafff",
  "fff4f8ff2ffffff4f4fff4f2ff66f2ff2cf9fff6fffffff2ff2ff2ff0cffff2dffffacf8ffaff4f0fff0ff",
  "fff0f0fffaff6fffff9ff8f0fff2f6affffffff8ff2ffffffff4f4cff3fb7ff0f40ff8fc8ff6f6fff2f63f",
  "f0f00ffff0affff89ff0f02"]

/-- Packed bitset 67 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask67 : Nat := sunMask% [
  "5f5f1fffffff7f1f1f5fbff1df9ff95f9f137f3f3b5f1f117fbff3ffffff5f1f11ff3fb7ff1f51df9fd97f",
  "7f7fff3f73g10/9b5fff915f3f11ff5f0fcf1f1fef1f0fdfbff1df9ff9cfbf8fef3f2adf1f13cf9ff2g12/",
  "cf3f86ef3f62df9fd9ef7f6fffffffff1f00dfff02dffff8df1f114f6f0f4f6fff6f2f0f5fbff1dffff9ff",
  "ffff6f2f2b5f3f31g12/4f2ff04f6fd74f2f40cfafc86f6f6fff7f66ff2f004ffff25fff914f2f00ff4fff",
  "ff9fffff0fffffaff0ff9ff9ff8ff2ff2ffaff1ff1fffff2ffffffff0ff1ffffffff0ff0ff8ff8ff6fffff",
  "2ff2ff0ff0fffff2fffff0ff0ff04f4f8f4f0f9f6f0fff4fffffdf9fffffffff6f2faf7f3fbf4f8fffffff",
  "ff4f0f8f4f2fff4f1fcfcf8fcf6f6fefff2fefff0faf4fffaf5fffaf4f2f8f6f6fffff6fff6fffff6feff2",
  "fffffbffffff6f6ffa7f7ff36feff2ffffff6ffff2effffe6f6ff2efeffa6f7fffff7ff2fffff36ffff27f",
  "fff26f6ff66fff6f7f7f7f6f6f6ffffff6ffffff6fff666f6f6effffff6feff6ffffff7fff666f6fe6efef",
  "eeffefee6f6f6fff6f66ffff666fff667fffe66f6f664f4fff4f4fff6f4fff6ffff6dfdffd5fdff76f6ffe",
  "5f5ff55fcff7ffffff4f4ff4cffffe4f4ff4cfcffc6f6fffff6ff7fffff45ffff75ffff44f4ff44f4f6f4f",
  "0fff6f2f2f4faff0ffbffb4f8f226fff2a5f1f31ffafffffffff5f0f20cfafae6f2ff2cf8ff8ffffffff2f",
  "62fffff84fff225fffe44f0f206f6f6f6f6f7f6f6f6f7g11/efefef6f6f6fff7f7fefefffffffff7f7fff6",
  "f6fef6f6f6fefeg13/6fffefef6fffff7g11/7f6f2f4f0f1f6fff2f5faff0df9ff9ffffff6f2f2a5f1f114",
  "ffff2ffffff4f0f004f2f86g12/6fff6fffff62ff0f004fff025fff80ffffff4fff0f5f2f1f7f0f0f6ffff",
  "3g12/6f2f2aff1f114f9ff2ffffff4f0f004f2f864f6f44cf8ff8g10/72ff0f014fff465fff804f2f007f7",
  "fffff3fff7f3fff7fbff3ffbffb7fbff3fffffbffffff7fbff3ffffff7f3ff37f3ff7ff3ff3g20/3ff37ff",
  "ff37ffff37f7ff76f4fcfffffffef8f8f7ffff1ff9ff9ffffff6f2faa7f1fb1g12/6f4fc4ffffff6f2ff0e",
  "f8fc86f6fefff2fe3ffffff6fffa27fff917f1f914f4f0f4f2f1f6f0f2f4faff0ffffff4f8f026f2f2aff1",
  "f114f8ff2ffffffcf8f894f2f864f0f40g20/0f10ffff027fffa24f0f00cf4fffcf0f1fef0f0fcfaff0ffb",
  "ffbcf8f02ef2ffadf1f11fffff2ffffffdf0f00ffffffcf0f40dfafc8ef6f6fff2f62ffff00dfff33ffffa",
  "2cf0f004f4f0fff0f1f6f2f2f4ffff0ff9ff94f8f02efafaa5f1ff1cf8ffaffffff5f1ff35f3f9f5f1f51c",
  "f8fc86fff6g13/4fff02ffff804f2f00ff6f0fff6f1fff7f0fffeg13/1fff6f2fff7f3fffeg11/7f0fff6f",
  "8fff6f6fffefefffff6fff7f6fff6f0fffff0fffff8fff6f0f5f5f0f4f1f1f6f1f2f4fbff2ff9ffb4f9f02",
  "ffffff5f1f134f9ff2ffffff4f1ff24f7fc65f1ff2cf9fca6f7f6fff3f62ff1f026fff225fff8f6f3f22g1",
  "22/4fff4f0f1f6f2f2g13/5f8ff26f2f2a5f1f115f9ff3ffffff5f1f114f2f866f2f62cf8fc8ff6f6fffff",
  "6fff0f005fff135fff804fff104f4f0fffffff6f4f4fcfafffffffff4fff026f2f2a5f1f13cf8ffag12/4f",
  "2f864f0f40cf8fc86f6f6fff2f62ff0ff0dfff8adfff8f4f2f00dfdfbf5f1f3f7f3f3f5fbff1dfdffdffff",
  "ff7f3f3b7f3f335f9ff3ffffff5f1f31ff3fbf5fff71df9ff97f7f7fff3f7fff3f33dfffbbffffff5f1f31",
  "4f4f0f4f0f1f6f1f0f5faff0df9ff9ffffff6f2f2a5f1f11cfaffaffffff4f2f004f2f864f0f40cfcffcg1",
  "0/62ff0ff04fff02ffffff4f6f464f6fff4f2f1f6f3f0fffbff2ffffff4faf03efafaa5f3f136faff2ffff",
  "ffffaf8affffff5f2ff2cfafca6f6f6fff2f62ff2f224fff025fff824f2f026f6f2f6f2f3f6f6f6f6faff2",
  "ffbffb6fff226f2f2a7f3f337fbff3ffffff6f2f226f2fa66f2f62efafea6f6f7fffaffafffff26ffff37f",
  "ffafefffba4f4fff4f0f5fef8fcf5fafffdf9fff4f8f4f6f6f6f7f3f7f4g11/4f0f4fffffff4f0f4fcf8fc",
  "fff6f6fffffffff8fcf4fff4fffffcf4f0f4g121/4f4fff6f2fff6f2fff5feff4df9ff94fcff66f2ffafff",
  "fff4f8ff2ffffff4f4fff4f2ff66f2ff2cf9fff6fffffff2ff2ff2ff04ffff2dffffacf8ffaff4f0fff0ff",
  "fff0f0fffaff2fffff9ff8f0fff2f2affffffff8ff2ffffffff4f44ff3fb7ff0f40ff8fc8ff6f6fff2f63f",
  "f0f00ffff02ffff89ff0f02"]

/-- Packed bitset 68 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask68 : Nat := sunMask% [
  "g16/dg12/bg23/bg22/dffffffdg11/bg10/dbffffddffffdbg10/9g19/dg15/b3effff2g12/cffffeg10/",
  "dg17/c6ffffcadffffeffff937fffff7g40/1g18/6ffff7ffffdfffffcf6g10/7fffff3fffffaffffd5fff",
  "fd3g29/bfffff3g11/bfffff2g29/cg11/6fffff4g11/dfffff6g10/bg35/bg53/bfffffbg11/9g121/7ff",
  "fff7g59/eg15/ef7g15/efffffef7fffefffffefffffffdg28/7g12/5g17/cffffedg10/cg11/7fffff4ff",
  "ffffdffffcfffff6ffffffdfffffffffbg18/bffffffdfffbbg35/dg11/bg10/bbdffffdg100/efffffeg2",
  "5/5fff9f7fffbg25/dfff994ffff2g12/cg27/e6g10/8adfffccffffff7fff9fffff9f7fff9g29/917ffff",
  "3g12/7ffff7g23/6ffff91ffffdedfffc6ffff827g28/bg18/7ffff3g53/b7ffff7g35/bg17/9g35/cg23/",
  "bfffff5fffff7g35/bg11/7effffeg12/effff6g35/afffff6ffffe6g16/9g18/7ffffffdfff91fffffag2",
  "2/dfffffeceg10/6ffffccffffbffffff7ffff92g124/bg11/9g29/bg35/eg17/8fffffcfffffefffff8f7",
  "fff9fffff9f7fffbg13/5g15/9f5g23/dfffffffffdg25/5fffdg133/dfffdg24/3ffffffdfffd9dffff3g",
  "17/7g34/dbdfffd5ffffdb7g29/7g11/dffff3dffffag12/5ffff7g11/cg17/4fffffag136/9fffffbffff",
  "fdg29/9fdg17/dfffffdfffdg29/9g19/dfffbfffff9g13/dg15/bfeffff6g18/dfffffffffceg10/e7fff",
  "fa6ffffffdfffc7ffff8fffffff7g23/7ffff7g12/7ffff7g17/6g10/eeg17/6g10/eg79/dfffdfffffeg1",
  "7/eg11/dfffffcg156/7g35/6g29/3fffffafffffefffffeg16/9g12/bg23/2g17/7ffffdfffffddg10/e3",
  "ffff81ffffaag10/8f"]

/-- Packed bitset 69 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask69 : Nat := sunMask% [
  "g16/dg36/bg22/dg18/bg10/dbg11/bg167/dg53/bfffffbfffffdfffffbg226/bg11/9g187/eg119/eg33",
  "9/ddg18/eg39/dffffffdg10/dg11/9g29/ddfffffbg46/99ffffdfffffdfffff9bg53/bg53/bg167/bg30",
  "/eg40/bg256/bg11/bg83/bg17/bfffff9g11/bg29/dg35/dg360/dg17/dfffffbg136/9g11/dg29/dg29/",
  "dg59/9g65/dg17/bg11/dfffff9g497/9g65/dg17/9fffffbg11/9f"]

/-- Packed bitset 70 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask70 : Nat := sunMask% [
  "g16/dg36/bg22/dg18/bg11/bfffffdg16/bg96/bg10/bg48/5g23/7g23/7g11/affffd5ffffdg36/3g17/",
  "3g41/7g17/dg312/eg88/7g59/7g17/cg256/9fffffbg29/ddfffffag12/eg39/baffffdcg16/bfffffbg3",
  "6/3g17/7g23/7ffffbffffffeg10/bg54/3g53/bfffff7g53/dg59/bfffff5g41/bg11/7fffffeg12/efff",
  "f6g35/afffff6g22/9g18/7g10/d5fffffag22/dg18/6ffffdfffffbffffff7ffff9g245/9g11/bg29/dg3",
  "5/dg192/3g10/ddg23/7g35/bffffd5ffffdg48/7fffffag17/7g172/9fffffbfffffdg29/dg29/dg59/9g",
  "65/dg17/bg11/dfffff9g197/dg35/dg162/7g71/bg28/9g59/dg23/9fffffbg11/df"]

/-- Packed bitset 71 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask71 : Nat := sunMask% [
  "g16/dg59/dg35/ddg16/dg19/dg16/7g52/dfffffffdffffeffffdg48/5g47/7g11/effffd5ffffdg36/7g",
  "17/6g41/6g17/dg246/7g125/dg28/7g36/dg22/7g12/dffffcg220/eg31/dfffdg35/ddeffffeg12/eg39",
  "/eeffffdg11/dfffffdfffffdg29/d5fffff7g17/7g23/7g11/effffc6ffffcg168/dg65/dg72/effff6g4",
  "1/effffeg361/7fffdfffffdf7g17/5g15/dg25/dg35/5g251/7g29/7g22/eg12/7ffff7g35/eg178/dg25",
  "/dfffdg49/dfffffffffdg55/dg39/dfffffdg197/dg35/dfffffdg156/7g35/6g41/eg22/dg36/6g17/7g",
  "22/e7ffffdfffffeeg10/cf"]

/-- Packed bitset 72 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask72 : Nat := sunMask% [
  "g16/dg59/dg35/ddffffdg48/7g119/5g36/eg10/7fffff7g10/d5ffffdg54/7g41/7fffff7g366/7g46/7",
  "g12/7g23/dg22/7g238/eg71/ddfffff7g40/eg11/cfffffddg10/dg11/dg29/d5fffff7g17/7g29/5ffff",
  "dfffffcfffffcg312/7g394/efffffefffffefffffdg41/dg25/dg35/7fffdg294/7g53/5g210/dg63/dg5",
  "5/dg39/dfffffdg49/7ffff7g17/7g29/7g10/eg119/dfffffeg156/7g35/7g29/7g34/dg77/efffffdfff",
  "ffeg11/cf"]

/-- Packed bitset 73 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask73 : Nat := sunMask% [
  "7fff7g35/7g12/7g41/7g12/7fffffffff7fffffcfefff5fefff6g13/efffffefff6effff77g23/6eg15/6",
  "g11/5g12/cffff5fffff5g11/cg12/dg10/6fffff75g23/7fffffeg10/6fffff77g11/effffd5ffffdg30/",
  "dfffff7fffffeg11/6g41/6g17/cg246/6fffff7g23/7g35/efffffeg11/7g17/efffff7g11/efffff6g22",
  "/dfffff76ffffeg11/7g30/6g10/7g12/7ffffcffffff7fff7f7fffff7fff7g13/7g11/7fff77g46/77g17",
  "/dffff7g121/7fff6f6fff5f6fffeg24/e7fff55g18/6ffff7g30/efffeeffffcfffffffefff4fffff5fff",
  "ff5g23/eeffff55effff6g12/efffffefffdeg16/76ffff5fefffeeg10/4g121/6fffcg11/dg25/7ffffdg",
  "58/eeffffd5ffffdfefffcf6fff5feg17/efffffffff6effff55fffffeg12/6ffff6ffffdeg22/5fffffee",
  "7ffff6ffff4g17/cg18/7fffffeffff55fffffeg22/deg10/6fffff66ffff5g11/e6ffff5g241/7fff5fff",
  "ffdf6fff6g13/6ffff7g10/dfeffff6g23/eg16/e7ffffffefffff7fffeg133/6fff7fefff6g13/7g11/7f",
  "ff7g19/7ffff7effffeg10/6g19/7fffe7ffff7f6g29/6ffff7ffffff7fffffeffffeg12/6ffff7effffef",
  "fffffeg155/6fffff6fff7f6fff5g19/efff7fffff5feg17/6fffffffffdg17/7fffffffeg15/7g17/4g23",
  "/efffff7g41/efffff6g11/efffffcfffff4g127/efff5fefffcg13/efffffefffefffff7g29/dg25/efff",
  "ffffffdfffffcg121/7g28/d7ffff77g16/7g12/7g28/7g28/5g11/4g12/dg10/6eg29/7ffffdeg10/7fff",
  "ff67ffff5fffffeeffffcfffff4f"]

/-- Packed bitset 74 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask74 : Nat := sunMask% [
  "g124/dfffffdg35/7g53/5g17/5fffff7g41/75g23/7g22/77g11/effffd5ffffdg36/7g17/7g41/7g17/d",
  "g252/7g23/7g35/eg17/7g23/7g17/7g28/7g59/7g12/7ffffcg12/7fffff7fff7g29/77g46/77g17/dfff",
  "f7g131/dfeg34/dg18/eg40/effffdfffffffefff7g11/7g29/7ffffff6g12/eg27/76ffff7g17/7g121/6",
  "g46/dg65/5g10/dfffffdg35/55g23/7ffffdg36/7ffff5g17/dg18/7g10/55fffffeg22/dg11/7fffff76",
  "ffff5g12/7ffff5g245/dfffffff6fff7g13/7g77/7g147/7g29/7g24/7g16/7g24/7ffff7g54/eg17/7g1",
  "84/5g29/dg29/dg59/5g29/7g47/7g17/dfffff5g137/dg59/dg35/dg162/7g88/5g11/5g54/7ffffdg11/",
  "7fffff77ffff5ffffffeg10/5f"]

/-- Packed bitset 75 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask75 : Nat := sunMask% [
  "7g39/7g12/7g41/7g12/7fffffffff7fffffdfffffdg61/eg27/dg17/dg17/dg29/75g23/7fffffeg17/7g",
  "11/effffd5ffffdg36/7g17/6g41/6g17/cg276/7g41/eg29/efffff7g46/7g17/7g30/7g10/7g12/7ffff",
  "cg18/7fff7g13/7g64/7g17/dffff7g131/dg96/effffdg53/7ffffff6g23/eg17/6ffff7ffffffeg10/7g",
  "121/6g41/7g87/dg35/55g23/7g41/7ffff5g17/dg18/7g10/55g47/effff7g12/6ffff5g245/dfffffdf6",
  "fff7g13/7g22/eg41/7ffffffefffff7g143/efff7g13/7g15/7g19/7fffffeffffeg40/7f6g41/7g10/eg",
  "12/6fffffeffffeg162/6g15/5g23/7fffff5g19/6fffffffffdg25/eg15/7g47/7g65/dg139/efffdg29/",
  "7g29/dg25/efffffffffdg157/7ffff7g17/7g12/7g57/dg11/dg59/dg23/dffffffeffffdfffffff"]

/-- Packed bitset 76 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask76 : Nat := sunMask% [
  "7g123/dfffffdg36/7g23/7eg27/dg12/cffffdg17/dg12/dg17/5g23/7g35/effffd5ffffdg30/dfffff7",
  "g17/6g41/eg17/dg246/6fffff7g23/7g41/eg35/7g11/efffff7g22/dg23/7g30/7g28/cg12/7fffff7g1",
  "7/7g16/7g65/dg126/7fffff7fffdf7g34/7g18/6ffff7g35/effffdg11/dfffffdg35/ddfffff6g41/eg1",
  "1/eg10/dg121/6fffdg107/d7ffffdfffffff7g40/7g18/7ffff7g41/7g101/eg17/eg246/7fffdfffffdf",
  "7g17/7g22/7g54/7g137/7fffffeg17/7g41/eg40/7ffffff6g29/7g17/effffeg12/6fffffeg167/7ffff",
  "f7g39/dg19/7fffffffffdg155/dg143/dg59/dg35/dfffffdg121/7g28/d7g35/7g57/dg66/7ffffdg23/",
  "dffffffeg10/df"]

/-- Packed bitset 77 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask77 : Nat := sunMask% [
  "g130/dg36/7g23/7eg27/dg12/effffdg30/dg17/5g23/7g23/7g11/effffd5ffffdg30/dfffff7g17/6g4",
  "1/6g17/dg252/7g23/7g41/eg35/7g17/7g22/dfffff7g77/cffffff7fffff7g23/7g16/7g47/7g17/dg13",
  "2/7fffdf6fffeg49/6ffff7g34/eeffffdg11/dfffffdg35/d5fffff6g41/7g11/eg10/cg168/dg65/5g72",
  "/effff6g34/effffff7ffffeg17/eg30/7g47/eg17/7g246/7fffdfffffdf6fffeg13/7g15/dfeg59/7fff",
  "eg133/7fffffefffeg13/7g35/7ffff7eg35/7fffe7ffffff6g29/7g17/effffeg12/6ffff7eg213/dg29/",
  "dg155/dfffffdg197/dg35/dfffffdg150/dfffff7g113/dg41/7ffffdg17/e7ffffdfffffeeg10/cf"]

/-- Packed bitset 78 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask78 : Nat := sunMask% [
  "7g15/dffffffdfffffd5fffd7g29/5g10/dg35/ddffffdfffffdfefffdg12/5ffffffdfffdg13/effffeg1",
  "7/7eg27/dg12/cffffdg24/5fffffdg35/4g41/6ffffd5ffffcg24/4fffffdfffff7g17/6g11/5g29/eg17",
  "/dg246/6g11/6g10/7ffffff7g34/6ffffffeg34/6g12/cfffff5g16/edffffdg18/7ffff7g18/dg40/cff",
  "ffff5fffff5g23/7g34/5g41/77ffffdffffffeg11/6fffeg31/eg17/7fffffefffeg43/7fffffcfffdf6f",
  "ffeffffff6g41/66ffff7g12/7g21/eeffffdg11/cfffffdfffffcffffff7g29/6g10/e4fffff7g35/6fff",
  "fc4ffffcg121/efffcg59/eeg41/7ffffd7ffffdfffffffefffffffffeffffff6g47/6g34/e7ffffe7ffff",
  "eg24/7g41/7g41/7fffff7ffffffdfffdg24/ddg41/dfffdg35/ddg126/5fffdf7fffdf7g17/7fffdg37/d",
  "g35/7fffdg133/6fffffefffeg13/7g35/6ffff6efffeg30/77fffe7ffffff6fffefffffff6fffcg13/7g1",
  "7/effffeg12/6ffffeefffeg29/eeg10/dg121/7fffff7fffff7g10/6g29/eg10/e67fffffdfffeg29/e6g",
  "10/efffffffdfffdg61/dg39/dfffffdg121/dg15/dfffffffdg47/dfffdg35/dg127/6g22/dfffffd7g17",
  "/eg17/6ffffeeg11/7g22/efffffeg10/cg24/dffffdg29/eefffff7g22/efffffdfffffeeg10/cf"]

/-- Packed bitset 79 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask79 : Nat := sunMask% [
  "g16/dg12/dg46/dg35/ddffffdfffffffefffdg23/dg36/7eg27/dg17/dg30/dg35/6g41/effffd5ffffdg",
  "30/dfffff7g17/6g11/7g29/eg17/dg246/6g29/7g41/eg47/dfffff5g17/dffffdg18/7g23/dg40/cffff",
  "ffdfffffdg106/dffffffeg47/eg17/7fffffeg53/cfffdf6fffeg48/76ffff7g34/eeffffdg11/cfffffd",
  "g42/7g10/eefffff7g35/eg10/cg186/eg47/7g12/efffffffffeg54/6g34/efffffefffffeg361/5fffdf",
  "ffffdg19/7g41/dg35/7fffdg133/6fffffefffeg13/7g35/6ffff6eg35/7fffe7ffffff6g29/7g17/efff",
  "feg12/6fffffeg173/7fffff7g53/7fffffdg53/dg65/dg39/dfffffdg145/dg47/dfffdg35/dg127/7g28",
  "/d7g35/7g57/eg24/dg34/eefffff7g22/efffffdfffffeeg10/cf"]

/-- Packed bitset 80 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask80 : Nat := sunMask% [
  "7g123/dfefffdg19/dfffdg36/7eg27/dg12/effffdg30/dg35/eg41/effffd5ffffdg30/dfffff7g17/6g",
  "41/eg17/dg246/6g64/effffffeg71/dffffdg23/7g59/cffffff5fffff5g23/7g77/7ffffdffffffeg11/",
  "6g53/7fffffeg47/7fffffcfffdf7g52/e6ffff7g35/effffdg11/dg48/6g11/efffff7g35/eg10/dg121/",
  "efffdg60/eg46/d7ffffdg72/7g41/7g119/7g246/7fffdfffffdf7g17/7g77/7fffdg133/6fffffeg17/7",
  "g41/eg35/7ffff7ffffff6g11/6g17/7g17/effffeg12/6fffffeg167/7fffff7g46/eg11/e7fffffdg53/",
  "dfffdg101/dg151/dg47/dg167/7g28/dg94/dg24/dffffdg30/efffff7g28/dffffffeg10/df"]

/-- Packed bitset 81 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask81 : Nat := sunMask% [
  "g126/eg16/7g47/7eg112/4g41/7fffff7g29/5g11/7g59/eg264/6g11/eg10/7g41/6g41/7g36/dg23/7f",
  "fff7g18/dg40/effffffdfffffdg58/dg54/eg11/6g53/7fffffeg53/cg16/7g41/6effff7g35/eg35/7g4",
  "1/4fffff7g35/6fffff6g126/eg64/eg41/7fffff7g77/6g168/dg71/dg167/7g29/7g215/efffffeg59/e",
  "g47/6g11/6g35/effffeg12/6fffffeg167/7g22/7g41/77fffffdg287/dg23/dg47/dg352/efffff7g35/",
  "eg12/"]

/-- Packed bitset 82 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask82 : Nat := sunMask% [
  "g126/efffdg12/5g10/dg36/7eg27/dg17/dg24/5fffffdg35/6g47/7ffffcg24/dfffffdfffff7g17/eg1",
  "1/7g29/eg264/6g11/6g52/effffffeg53/5g16/edffffdg18/7g23/dg40/effffffdfffffdg113/eg47/e",
  "g17/7fffffeg47/7fffffdfffdf7fffeffffff6g41/67ffff7g34/eeg16/efffffdfffffcffffff7g41/ef",
  "ffff7g35/effffe6ffffcg125/eg121/efffffffffeffffffeg47/6g34/efffffefffffeg361/5fffdffff",
  "fdg19/7g41/dg35/7g137/7fffffefffeg49/6ffffeg36/7fffe7ffffff6g29/7g17/effffeg12/6fffffe",
  "g34/eg138/7fffff7g53/7fffffdg53/dfffdg61/dg191/dg47/dfffdg163/6g70/eeg51/eg24/dg35/eg3",
  "4/dfffffeeg10/cf"]

/-- Packed bitset 83 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask83 : Nat := sunMask% [
  "g14/dfdffffffdffdffdg12/dfffddg28/dg35/ddffffdfffffffefffdg12/7g10/dg11/d7eg17/ef7fe7e",
  "g25/5fd7g14/dfdfffffffff6g14/5fffffdg17/5g14/7ff7ff6g17/efffff7fe7fffff7g10/d5ffffcg24",
  "/5ffdffdfffff7g26/7ff7g26/6ff7ff7ff7g11/dffdg131/7fff7g35/7g43/7g15/7g11/7fffffff7fff7",
  "f7g15/7g17/efeg21/eg35/7ffff7ffffffdfffffdf6fffff7g11/dffdg18/7g23/dg19/6g20/dffffffdf",
  "ffffcfeg11/efffffffffdg11/dfffffffeg55/efffffedffdfffffffeg43/eg17/7fffffeg21/eg31/5fe",
  "fdf7g10/7g22/dffffff7g11/7ffefeg23/efffdfdfffffefffffdg11/cfffffdfff5fdffffff7g22/d5ff",
  "fff7g16/e7g26/7ff7g10/c5ffffcg147/dg89/dfffffffffef7fffff7ffffffff7g29/7g12/ef7fe7g26/",
  "7fffffffefffffefffffeg251/dfff7fdfffeg13/dg27/7fffffefefffffeg15/7fffffffdfffffeg11/cf",
  "5fffdfff7fdfffdg11/dfff5fffdg11/df7g13/7fffffffffdg19/7g15/7fffdg247/7g13/7fffffefffff",
  "ffff7g11/dfffffefeg15/6ffff7eg28/7g144/7f7fff7f5g27/dg19/7fffff7fffdg25/7g27/dfffffff7",
  "fdg55/dg19/7g19/dfffffdfffffffff7fffff7ffffffff7g11/7g11/7fffff7g11/7ff7ff7g56/eg53/7f",
  "ffffffffdfffdg35/dg139/7f7ffffffffdfffffd7g35/6fffffeg25/7g25/efff6g20/dg23/7ffffffff7",
  "g23/efffff7fe7ff5fd7ffffefffffffffdfcf"]

/-- Packed bitset 84 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask84 : Nat := sunMask% [
  "g16/dg25/dfffddg28/dg41/dg48/7eg22/7eg28/7g65/5g47/7fffff7g11/7ffffdg36/7g59/7fffff7g2",
  "58/7g71/eg35/7g11/dg47/7g23/dg233/7g27/eg71/dffffff7g40/efffffdfffffeg17/dg11/dg29/d5f",
  "ffff7g17/7g29/7g10/e7ffffcg307/effff7g34/efffffeg263/dg59/eg23/dfffffeg11/cf5fffdg25/d",
  "g15/df7g23/dg287/7g29/7g11/dg23/7ffff7g29/7g210/dg63/dg101/dg36/7g11/7fffff7g17/7g502/",
  "efffffdfffffeg11/cf"]

/-- Packed bitset 85 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask85 : Nat := sunMask% [
  "g16/dg12/dg46/dg35/ddffffdg11/dg37/eg22/7eg27/dg17/dg30/dg35/7g29/7g16/d5ffffdg30/dfff",
  "ff7g29/7g29/7g17/dg246/7g29/7g41/eg47/dfffffdg41/7g23/dg47/dfffffdg106/dg72/7g27/eg31/",
  "dfffdg42/7g11/7g34/dfffffefffffdg11/dfffffdfffffdg36/7g17/7g40/c7ffffcg307/effff7g34/e",
  "fffffefffffeg251/dfffffdg59/eg23/dfffffeg11/cf5fffdfffffdg19/5g41/dg35/7fffdg247/7g29/",
  "7g17/eg17/6ffff7eg239/dg53/dg65/dg39/dfffffdg193/dg39/dg156/dg184/e7ffffdfffffeg11/cf"]

/-- Packed bitset 86 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask86 : Nat := sunMask% [
  "g16/dffffffdfffffdg46/dg41/dfffffffefffdg12/7g10/dg36/7eg27/dg42/5fffffdg35/7g47/7ffff",
  "cg24/5fffffdfffff7g29/7g294/7g29/7g41/eg47/dfffffdg41/7g71/dfffffcg99/efffffeg55/eg17/",
  "7fffffeg53/dfffdg12/7g29/7g11/7g34/dfffffeg17/efffffdfffffdffffff7g47/7g40/e7ffffcg247",
  "/eg59/effff7g34/efffffefffffeg251/dfffffdg17/dg41/eg23/dfffffeg11/df5fffdfffffdg19/5g4",
  "1/dg287/7g29/7g17/eg17/6ffff7eg173/7g65/dg53/dg65/dg45/dg193/dg190/dfffffd7g35/6fffffe",
  "g51/eg95/dfffffeg11/cf"]

/-- Packed bitset 87 in the quad geo6r02neg y certificate. -/
noncomputable def certificateQuadGeo6R02NegYMask87 : Nat := sunMask% [
  "g23/dffdffdg46/dg41/dg24/7g10/dg33/7ff7eg25/dfdg15/dfdg24/5fffffdg32/7fffff7g17/efffff",
  "7fe7g17/7ffffdg36/7g26/7g29/7ff7g236/7g15/7g11/7g13/7g15/7g19/eg21/eg47/dg47/7g43/eg27",
  "/dg19/eg85/efffffefffdg97/eg48/7g29/7g16/eg23/efffffdfffffeg27/5fdffffff7g47/7g40/e7ff",
  "ffcg147/dg89/dg17/7g51/ef7fe7g34/efffffeg263/dfffeg41/7fffffefefffffeg15/7fffffffdffff",
  "feg11/cg15/dg11/dfffdg41/dg19/7g267/7g19/efffffffff7g17/efeg15/6ffff7eg229/7fffffffffd",
  "g61/7g77/7g41/7ffffffff7g11/7g17/7g14/7ff7g311/dg42/efffffeg100/7ffffffff7g23/efffff7f",
  "f7ffdfdfffffefffffffffdfcf"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R02NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R02NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R02NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R02NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R02NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R02NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R02NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R02NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R02NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R02NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R02NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R02NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R02NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R02NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R02NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R02NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R02NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R02NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R02NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R02NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R02NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R02NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R02NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R02NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R02NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R02NegYMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R02NegYMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R02NegYMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R02NegYMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R02NegYMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R02NegYMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R02NegYMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R02NegYMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R02NegYMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R02NegYMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R02NegYMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R02NegYMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R02NegYMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R02NegYMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R02NegYMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R02NegYMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R02NegYMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R02NegYMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R02NegYMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R02NegYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R02NegYMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R02NegYMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R02NegYMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R02NegYMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R02NegYMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R02NegYMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R02NegYMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R02NegYMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R02NegYMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R02NegYMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R02NegYMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R02NegYMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R02NegYMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R02NegYMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R02NegYMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R02NegYMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R02NegYMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R02NegYMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R02NegYMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R02NegYMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R02NegYMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R02NegYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R02NegYMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R02NegYMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R02NegYMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R02NegYMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R02NegYMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R02NegYMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R02NegYMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R02NegYMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R02NegYMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R02NegYMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R02NegYMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R02NegYMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R02NegYMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R02NegYMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R02NegYMask81
private noncomputable def m79 : Nat := certificateQuadGeo6R02NegYMask82
private noncomputable def m80 : Nat := certificateQuadGeo6R02NegYMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R02NegYMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R02NegYMask85
private noncomputable def m83 : Nat := certificateQuadGeo6R02NegYMask86
private noncomputable def m84 : Nat := certificateQuadGeo6R02NegYMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [54772, 63089, 246884, 37269, 127062, 246899, 63149, 30944, 9154, 40789, 50705, 117, 80336,
    27552, 246917, 119840, 119860, 119887, 50798, 9247, 232092, 136157, 127233, 127268, 114050,
    251513, 158874, 54923, 242810, 100655, 29892, 49482, 75815, 28020, 91413, 98448, 103376,
    111874, 9407, 34832, 164300, 113820, 119979, 31326, 40956, 219456, 22826, 88426, 55027, 22624,
    50736, 55104, 164365, 242917, 9989, 314610, 51096, 154023, 76029, 181311, 86645, 127220,
    39136, 99623, 185212, 120458, 31357, 130385, 54638, 76632, 52961, 120358, 326494, 55561,
    100352, 85869, 36112, 77169, 1552, 34321, 230654, 50333, 49554, 41204, 23680, 10327, 200883,
    224310, 10256, 37605, 76231, 136922, 160537, 219666, 720, 248690, 130299, 28405, 120406,
    30187, 48330, 91766, 1061, 1177, 202552, 117878, 23131, 1297, 49874, 83382, 56681, 164730,
    10978, 56017, 143106, 10235, 111140, 11045, 112109, 91724, 51706, 219935, 84070, 275807,
    41443, 56286, 23773, 127631, 102608, 215487, 83504, 48535, 51232, 120961, 134186, 130454,
    2720, 1236, 207050, 311106, 137985, 326500, 101005, 3358, 242014, 38796, 23974, 2396, 191616,
    53316, 91034, 143281, 215671, 102876, 234978, 155187, 219778, 41472, 203677, 183588, 235758,
    163494, 147178, 222534, 165422, 258898, 211777, 2113, 215532, 38988, 247463, 215543, 326513,
    100024, 206354, 121521, 28269, 191607, 38996, 39337, 215367, 176497, 243365, 241620, 25436,
    152775, 283079, 15199, 276345, 103580, 58400, 3746, 83874, 271314, 258821, 51526, 3881,
    257916, 48581, 106325, 171547, 265781, 243719, 123106, 276428, 43653, 189956, 81557, 171713,
    276357, 132182, 153633, 276469, 88973, 24310, 219712, 185444, 34348, 114279, 101454, 1757,
    104605, 89969, 173360, 131891, 215618, 271107, 24382, 13004, 247312, 41584, 83788, 170657,
    12293, 166720, 42103, 267417, 249077, 2041, 201564, 102627, 266717, 202574, 39218, 65942,
    215698, 235695, 215717, 260809, 152118, 12370, 137740, 11752, 65481, 236235, 12389, 185567,
    54449, 81298, 122866, 240344, 105060, 220139, 269944, 25387, 122070, 156114, 114420, 276483,
    66769, 251072, 231768, 15349, 115201, 66125, 272923, 3631, 273004, 186255, 210202, 2817,
    102766, 118285, 88705, 122978, 101758, 256338, 38050, 216039, 58469, 267619, 87563, 166349,
    132467, 326535, 110213, 87339, 123081, 34022, 156398, 13836, 84333, 14946, 326557, 220337,
    77688, 123277, 236790, 43872, 135367, 3188, 53523, 57631, 65027, 159381, 51362, 2203, 184628,
    89480, 37355, 243130, 185884, 285170, 98675, 166084, 226350, 314743, 36210, 11997, 170760,
    260876, 263293, 230061, 14388, 247552, 197012, 223653, 250819, 42453, 251616, 57390, 145970,
    175731, 83891, 58854, 3813, 68581, 94200, 49709, 13560, 166819, 121669, 215869, 4609, 243658,
    114602, 102268, 260931, 32490, 118932, 41934, 106576, 85699, 67287, 247637, 93326, 115438,
    114841, 122702, 248791, 87351, 123237, 92454, 152283, 68311, 118413, 39673, 294748, 276442,
    24939, 118455, 4302, 64861, 225726, 160950, 236276, 80719, 115093, 39472, 132435, 39090,
    270137, 114854, 84371, 177487, 39759, 251178, 25016, 224493, 67522, 88578, 262738, 106910,
    326573, 192445, 159742, 139034, 148380, 326584, 326594, 69147, 69166, 106934, 216312, 235164,
    262602, 207705, 69627, 90529, 178045, 276606, 237413, 204127, 221872, 271423, 271427, 91215,
    171924, 298027, 70446, 118641, 326610, 311483, 273344, 174289, 272617, 157144, 162891, 113268,
    107670, 326637, 16987, 186688, 84626, 182245, 202858, 52885, 326642, 326670, 256537]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [70814, 117060, 94934, 70918, 283182, 123413, 296536, 29484, 190677, 302659, 254235, 326683,
    95239, 251333, 291742, 251354, 271570, 247979, 59546, 267072, 211203, 44970, 103212, 196643,
    182380, 71383, 140233, 45077, 309055, 251381, 311169, 326695, 314008, 280274, 233588, 249852,
    261674, 276790, 302740, 306025, 157587, 295597, 311195, 155436, 59990, 217299, 209669, 284920,
    30610, 276896, 95582, 162171, 326704, 326724, 26519, 168093, 280614, 168120, 26564, 72123,
    140635, 140672, 195823, 86142, 221701, 124262, 239224, 99320, 146252, 272560, 326745, 140739,
    280687, 158051, 45983, 168290, 168325, 245079, 277061, 326759, 289777, 304372, 60069, 277072,
    124361, 258070, 228685, 262464, 326772, 299465, 152425, 212845, 214265, 72574, 198825, 326786,
    245353, 326802, 233903, 158219, 277135, 179283, 262506, 187474, 140947, 248217, 124845,
    162483, 277145, 277155, 136412, 326820, 60633, 124975, 282470, 274015, 282018, 304546, 274676,
    250016, 239323, 8073, 326840, 96522, 237181, 277174, 150593, 277209, 224617, 277238, 326852,
    279476, 314786, 277257, 326874, 160348, 168595, 309281, 264390, 254881, 202340, 199210,
    168714, 265893, 125291, 187561, 125593, 125673, 73384, 146341, 168994, 277381, 73438, 218249,
    277392, 174900, 277439, 133149, 281565, 277475, 280971, 297454, 19976, 73528, 141700, 73539,
    26930, 237511, 277555, 261183, 180094, 262630, 90869, 26988, 292568, 47249, 277574, 326893,
    296094, 180147, 326898, 277615, 146362, 277635, 277649, 218625, 107787, 97487, 274863, 107818,
    248478, 261189, 40624, 274261, 86625, 141954, 239726, 326921, 326932, 141991, 79970, 277706,
    326946, 196011, 260345, 62351, 74144, 188125, 218796, 304753, 269617, 234446, 246316, 292743,
    99444, 292757, 326975, 20696, 326981, 246326, 142142, 142158, 74337, 327002, 288566, 196696,
    234595, 288608, 274368, 282367, 266578, 327019, 108520, 277721, 208859, 194782, 310961,
    119482, 239933, 142333, 214670, 255514, 172480, 327039, 194810, 235436, 62708, 327047, 229656,
    151429, 49320, 88826, 52454, 292974, 327064, 277817, 118828, 265108, 327072, 266803, 200752,
    327102, 88241, 308564, 327118, 47955, 277923, 327121, 191249, 27358, 27365, 327139, 278580,
    327155, 191279, 274469, 277980, 136121, 37153, 49869, 256145, 311533, 272250]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [37179, 88356, 35, 221771, 22297, 75485, 22344, 134801, 52706, 22542, 27451, 75494, 158858,
    22372, 82209, 27472, 126976, 91489, 89, 50978, 102349, 224032, 34202, 235476, 134868, 176294,
    83200, 48199, 214897, 50878, 185108, 111898, 64611, 314633, 55533, 102363, 23006, 389, 99560,
    86781, 91710, 55540, 137150, 33633, 75696, 164659, 10001, 1583, 112246, 104975, 23358, 241199,
    23610, 219530, 164610, 77247, 77975, 42264, 252751, 203331, 57928, 30466, 242783, 37843,
    83306, 134582, 38566, 28708, 136966, 101427, 103998, 251606, 75830, 64490, 134156, 76346,
    164711, 215103, 80612, 156033, 307464, 275333, 34363, 92589, 2253, 282939, 252347, 128149,
    11899, 236003, 121134, 226395, 43234, 243158, 48563, 133671, 56670, 57190, 104753, 209266,
    39008, 248972, 98926, 176886, 88502, 147935, 115231, 36043, 145021, 119181, 249487, 165621,
    138248, 243623, 232753, 93223, 156254, 138670, 261518, 122374, 90462, 184289, 69031, 257944,
    262362, 258983, 167052, 16101, 261004, 288493, 196018, 99891, 180636, 191536, 74420]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [257021, 22404, 100339, 169, 119914, 242962, 119940, 252542, 184141, 31689, 408, 24274, 57062,
    63937, 83731, 111580, 28747, 76647, 181694, 112566, 249299, 128316, 201665, 2865, 166790,
    52623, 97815, 313778]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [257021, 22404, 100339, 246959, 252542, 22868, 242962, 51297, 31689, 57062, 80930, 408, 63937,
    83731, 27868, 223591, 63994, 28747, 249299, 138497, 216148, 201665, 166790, 139104, 20572,
    197176]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [22423, 215107, 100339, 31031, 252542, 119914, 242962, 51297, 23710, 31689, 183326, 63937,
    22880, 83731, 223591, 63994, 28747, 86412, 80930, 112566, 166790, 180386, 197176]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [75379, 22423, 119940, 169, 27923, 38334, 252542, 99633, 242962, 51297, 83731, 27868, 155271,
    111580, 215107, 57338]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [88356, 35, 52905, 22295, 35271, 126976, 89, 27472, 40827, 22567, 9188, 54368, 52706, 75527,
    102363, 22542, 134801, 258492, 82209, 91489, 75764, 63240, 225992, 100779, 54571, 214849,
    22795, 54937, 27593, 408, 261602, 246959, 86781, 226073, 137229, 33633, 86274, 80301, 99560,
    131651, 232510, 22619, 100339, 137150, 98446, 252562, 64556, 63223, 242962, 50878, 22868,
    308621, 196727, 102513, 27628, 23006, 31170, 223591, 34830, 247020, 83344, 51297, 104975,
    28455, 55540, 82060, 242900, 24256, 64490, 241199, 76372, 28069, 55015, 63937, 23358, 164711,
    10854, 136911, 11114, 23710, 34363, 112246, 136967, 98525, 251606, 243062, 75830, 76042,
    76346, 144863, 23581, 77975, 92589, 65123, 112341, 152038, 243290, 249462, 247104, 261295,
    82409, 43123, 39295, 38843, 80930, 136716, 226395, 43234, 127534, 121221, 57928, 275845,
    144981, 147935, 115231, 14452, 232868, 147954, 133750, 145021, 30466, 232753, 156254, 313346,
    42598, 243905, 25990, 147759, 38566, 28708, 50934, 55915, 63914, 114341, 243014, 64185, 1628,
    102591, 159047, 164017, 155793, 77964, 93524, 2253, 42079, 314648, 78045, 82591, 146581,
    251535, 171138, 56777, 252989, 120641, 137453, 131730, 144909, 155750, 221969, 24014, 122855,
    11819, 11245, 37990, 121134, 11924, 243158, 57163, 243178, 12461, 202520, 236890, 56662,
    104753, 267440, 105972, 36235, 13362, 57315, 186026, 118202, 232711, 216148, 213800, 80735,
    147945, 138176, 36041, 3717, 113862, 36066, 93778, 122966, 131414, 112717, 232907, 215997,
    118301, 144540, 207463, 297645, 3843, 177490, 57469, 128465, 67955, 243638, 4629, 163637,
    111695, 258853, 231810, 24916, 81613, 93411, 42011, 58662, 25973, 247669, 260959, 162591,
    257944, 259016, 16013, 69723, 278778, 327181, 70576, 198763, 247800, 251284, 44886, 273527,
    283218, 71346, 123607, 211219, 146488, 17551, 279402, 279420, 249868, 272260, 193558, 311757,
    309121, 197176, 126330]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [37179, 221771, 257021, 22404, 27451, 75494, 158858, 75605, 31031, 185108, 48199, 75485, 63177,
    176294, 64611, 91407, 314633, 134868, 1583, 91710, 77247, 22372, 224032, 262536, 31689,
    156033, 282939, 42264, 128149, 203331, 133671, 57190, 249299, 138497, 39422, 143224, 201665,
    156225, 138248, 184289, 139104, 258983, 167052, 191550, 176148]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [37179, 22404, 37556, 75494, 75605, 83323, 80281, 83128, 185108, 22372, 63177, 215107, 314633,
    54784, 49463, 176290, 103433, 33844, 34746, 55613, 243030, 243219, 77247, 203331, 119281,
    159021, 1413, 10458, 76137, 1319, 11063, 282939, 128149, 81314, 77431, 136944, 235074, 39422,
    143224, 201665, 58834, 156225, 200381, 258837, 122374, 115573, 323265, 167052, 191550, 256219]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [37179, 221771, 27451, 83323, 31031, 185108, 9588, 215107, 103433, 111896, 64611, 37556, 11063,
    49463, 242820, 55613, 35960, 22372, 22880, 159021, 262536, 156033, 243219, 196998, 42264,
    128149, 136944, 235074, 4438, 156225, 138250, 94214, 139104, 167052, 325450, 261225]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [37179, 221771, 27451, 75485, 83200, 75494, 158858, 31031, 185108, 214897, 215107, 64611,
    176290, 111898, 314633, 134868, 1583, 77247, 136944, 49463, 22372, 242783, 10001, 22880,
    134156, 262536, 1319, 164610, 156033, 282939, 42264, 128149, 236003, 133669, 278022, 57190,
    222380, 248972, 166790, 138248, 261518, 122374, 122396, 184289, 258983, 167052, 191550,
    176148]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [88356, 40272, 52905, 27451, 126976, 22423, 49465, 22372, 63240, 91489, 102363, 40869, 54829,
    22814, 54571, 40827, 22542, 50902, 235476, 75566, 99560, 214897, 137150, 23006, 131590,
    225992, 55334, 86274, 22619, 22795, 33615, 261600, 185056, 27794, 31031, 9588, 242962, 63439,
    83200, 271096, 37202, 242900, 215107, 98446, 27628, 63223, 103965, 64611, 117853, 104920,
    251606, 164004, 29871, 104971, 164710, 223591, 35829, 137249, 250429, 55540, 37336, 164760,
    262536, 242820, 184584, 41091, 22880, 51154, 64490, 243047, 121431, 42264, 104882, 10001,
    38566, 41104, 164659, 101100, 120561, 127418, 49656, 76346, 247062, 215089, 104496, 209993,
    207091, 43123, 183606, 121519, 80930, 121108, 56623, 136716, 201642, 278022, 104753, 231236,
    51297, 50930, 55915, 28399, 103911, 63914, 222018, 63768, 30149, 155271, 144863, 64166, 82361,
    28767, 51336, 271274, 92034, 164017, 155793, 196998, 112341, 224334, 166047, 161612, 127765,
    77323, 131730, 261295, 86086, 86412, 317099, 236003, 133669, 243209, 222289, 56662, 175723,
    12547, 14257, 57315, 115227, 232868, 243591, 3717, 215997, 87532, 30466, 270213, 175809,
    113891, 114806, 89036, 123179, 211838, 242039, 225925, 263503, 285243, 25901, 113057, 28708,
    23375, 10222, 11143, 92589, 147060, 309691, 53282, 222340, 56705, 127727, 262140, 247118,
    171198, 82411, 184229, 195328, 81314, 127819, 262320, 121206, 236890, 36007, 166293, 138401,
    226742, 39008, 247548, 14400, 186026, 196829, 147899, 211029, 147595, 14452, 138176, 113862,
    93778, 138574, 122966, 131414, 112717, 243885, 2865, 211341, 84245, 138250, 41814, 128465,
    67955, 156254, 54160, 2953, 175677, 50008, 270336, 92444, 171682, 181811, 118426, 160656,
    278874, 275865, 161117, 325899, 162591, 296472, 317447, 300360, 81640, 16013, 317504, 261004,
    259094, 178272, 171917, 278092, 186514, 149311, 163775, 247770, 198763, 233458, 327186,
    128709, 251286, 186902, 102006, 327205, 123597, 123607, 270613, 209903, 258030, 157469,
    272555, 154825, 102041, 273706, 327219, 150205, 266518, 264288, 269424, 141858, 126101,
    327233, 129045, 199359, 73991, 180285, 107931, 269536, 33300, 180386, 197176, 327260, 321233,
    180636, 278358, 184125, 97959, 281370, 111016, 308548, 27317, 219295, 172676, 269840, 118845,
    256219, 63082, 221430]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [221771, 75379, 22295, 35271, 9188, 134801, 52706, 22567, 158858, 89, 27593, 144827, 82194,
    22931, 278677, 214879, 226073, 75494, 54833, 83092, 100339, 86781, 158926, 63344, 11026,
    33633, 237933, 75696, 81054, 1319, 166737, 232510, 83306, 1583, 112246, 10854, 23393, 247020,
    231422, 65775, 171118, 171138, 249462, 308638, 57190, 243405, 123148, 166582, 83535, 24256,
    129454, 98525, 75830, 134156, 28747, 37939, 89412, 54584, 275317, 314648, 146581, 137371,
    12286, 247098, 303264, 145389, 272899, 101583, 24014, 235765, 252347, 37990, 226395, 11924,
    243158, 57928, 25423, 144981, 222380, 13362, 105306, 248972, 260778, 147935, 40530, 147954,
    311086, 36041, 36066, 58356, 105453, 132524, 230721, 270311, 13858, 42914, 25835, 25845,
    13939, 257944, 258983, 259016, 327271, 217038, 144417, 71346, 95399, 124247, 174556, 213308,
    196018, 250664, 21000, 327286, 196110, 169623]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22295, 35271, 27499, 37556, 27472, 89, 22567, 9188, 134801, 257556, 9538, 27593, 214849,
    246959, 103433, 86781, 82194, 258492, 33633, 22931, 226073, 278677, 196727, 100339, 262,
    80301, 63344, 237933, 100779, 235952, 82060, 11063, 247020, 170344, 232510, 75696, 380,
    111896, 31170, 24256, 50878, 112246, 159021, 243062, 241197, 10854, 136911, 165138, 89623,
    34363, 247098, 120641, 128149, 38843, 226395, 11924, 145021, 156225, 243405, 51651, 164688,
    38589, 98525, 1027, 219578, 287246, 23581, 65123, 314648, 2333, 39295, 37990, 77429, 243158,
    243178, 127534, 318891, 144981, 189029, 13362, 176872, 232711, 36041, 3843, 232753, 82665,
    185383, 122648, 66339, 25835, 25845, 278862, 13939, 259016, 5698, 211599, 247800, 327299,
    71346, 123647, 87991, 172171, 298442, 124247, 288116, 150182, 308062, 325450, 218816, 269642,
    205448, 307113, 202095, 50121, 169623, 278512, 205587, 201270, 310494]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [75379, 27511, 66, 40268, 27499, 82066, 22686, 35271, 37556, 99633, 98421, 214879, 257556,
    235952, 158926, 54833, 262, 33633, 232511, 226073, 54891, 111527, 380, 112246, 164555, 127687,
    185166, 170344, 165469, 24270, 38589, 127404, 252657, 159021, 219578, 237735, 176527, 105800,
    51651, 234864, 164688, 53985, 38926, 243062, 1072, 81054, 28747, 170499, 219657, 127361,
    165138, 34363, 39168, 155577, 92709, 207233, 166737, 77429, 11924, 242296, 318891, 144981,
    176872, 191360, 40530, 184208, 112700, 105453, 123100, 177133, 123148, 122648, 221618, 105726,
    91182, 291141, 5698, 211599, 59331, 59524, 123647, 172171, 327323, 327332, 196329, 191083,
    110807, 196018, 218816, 250664, 269642, 269788, 327282, 74905, 278512, 176217, 29740, 205993]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [75379, 27511, 27499, 82066, 63111, 134801, 52706, 22686, 22415, 99633, 37556, 89, 27593,
    257556, 22704, 89204, 113791, 127034, 214879, 158858, 144827, 75696, 158926, 34787, 11026,
    54833, 38334, 170344, 300118, 54891, 50857, 258492, 232511, 111527, 380, 237733, 237933,
    80446, 127355, 38589, 1583, 32175, 231422, 57190, 318891, 27923, 234864, 164688, 10184, 53985,
    56158, 134156, 10458, 1072, 81054, 28747, 266926, 165138, 196192, 146581, 12286, 289148,
    166737, 235765, 121134, 48563, 186151, 240834, 40530, 226604, 105453, 123100, 185382, 123148,
    270311, 42898, 13858, 111617, 103000, 77901, 257944, 291147, 70576, 211599, 327299, 217038,
    144417, 79319, 174556, 327332, 327357, 196329, 193907, 191083, 188027, 213308, 196018, 250664,
    269642, 21000, 327282, 327362, 205993]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [75379, 102193, 50206, 22297, 261381, 126976, 27451, 89, 27593, 49465, 40869, 48199, 103806,
    235476, 158858, 22372, 99633, 127034, 83092, 40331, 389, 50902, 52706, 86771, 134801, 22423,
    75494, 221452, 144827, 31031, 54829, 75566, 22686, 158926, 54833, 50849, 75696, 83248, 214879,
    258492, 113791, 127152, 102349, 33615, 27923, 28101, 9969, 99560, 453, 76002, 33633, 55334,
    237909, 237933, 214897, 215107, 91876, 176320, 63223, 23006, 34787, 272806, 240812, 38334,
    232568, 35696, 63344, 83306, 24270, 10184, 251606, 164004, 41177, 164659, 1319, 236598,
    243045, 41091, 10001, 127355, 1583, 41104, 89535, 51297, 56158, 63768, 215089, 23473, 10222,
    262536, 166047, 327380, 138401, 222380, 34457, 129454, 50934, 63914, 22880, 120569, 155271,
    76346, 80792, 23255, 91906, 28747, 64166, 235670, 89412, 76647, 275317, 271274, 156033,
    276261, 209993, 34363, 207091, 53292, 65775, 120904, 137371, 261295, 252420, 42139, 173420,
    120864, 159108, 197851, 173448, 24018, 183606, 43235, 258563, 48563, 57190, 25423, 231751,
    275845, 80962, 135150, 234935, 147893, 211029, 223676, 40530, 144028, 147954, 243591, 226604,
    77647, 152234, 186290, 185382, 192025, 78642, 123148, 42898, 13858, 160656, 134582, 53985,
    136966, 28131, 103907, 23375, 134156, 37939, 64193, 104500, 54584, 80612, 155807, 77975,
    196998, 159085, 196192, 92072, 112341, 231422, 89504, 161612, 252989, 236858, 12286, 249462,
    207118, 145389, 101583, 166737, 43127, 290440, 29014, 261871, 202483, 236870, 219813, 188960,
    56480, 31905, 235765, 252347, 42264, 37990, 197735, 121206, 278022, 236890, 57926, 147505,
    176841, 39008, 176886, 207450, 196829, 147935, 232720, 58356, 105453, 112717, 81491, 270213,
    175809, 275311, 222063, 14908, 89036, 50008, 242039, 270311, 225925, 138751, 270333, 270336,
    101377, 111617, 323392, 190349, 166604, 300242, 13972, 103000, 133837, 272951, 57568, 176735,
    128675, 77124, 243943, 257944, 262362, 258983, 327271, 178313, 171917, 212256, 70379, 276291,
    70576, 217038, 327403, 140061, 254133, 327186, 128709, 144417, 327409, 71346, 270613, 157469,
    140784, 179144, 291997, 150318, 124439, 95987, 314992, 327434, 271846, 179262, 302898, 248195,
    327447, 204874, 259910, 179461, 141131, 252097, 252112, 204929, 81900, 282680, 275599, 189706,
    327466, 248405, 213182, 277504, 229208, 153677, 196018, 327483, 33390, 327499, 108257, 21000,
    180636, 191536, 327286, 188346, 196110, 111016, 327362, 202102, 327512]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [37179, 221771, 214824, 102363, 75485, 34202, 29956, 91482, 252542, 9102, 22344, 61, 222129,
    119940, 63861, 22439, 91364, 185108, 83535, 22647, 101427, 23314, 169, 22704, 98446, 271096,
    137150, 27868, 104975, 23610, 206334, 130349, 311086, 321721, 101392, 103998, 23358, 64030,
    28767, 75977, 65417, 28504, 200843, 78193, 232807, 25601, 43359, 57338, 2759, 209284, 156617,
    132524, 230721, 183678, 211412, 69031, 179225, 152437, 277119, 124945, 236657, 229492, 239829,
    234561, 102315, 99891, 169623, 279110]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [88356, 37179, 221771, 214824, 75485, 91482, 102363, 83535, 91489, 98446, 22344, 34202, 22814,
    271096, 137150, 242962, 112246, 101427, 104975, 86412, 101100, 103998, 23358, 223591, 75977,
    282939, 136716, 201642, 226395, 56662, 248972, 232868, 3717, 156617, 175677, 132524, 230721,
    170852, 69031, 180386, 102315, 169623]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [88356, 27511, 52905, 9102, 22415, 61, 22814, 54895, 164265, 54571, 102363, 63111, 54936, 31077,
    169, 22704, 235643, 38311, 185056, 98446, 89204, 32175, 37556, 257556, 29871, 242962, 223591,
    11143, 130349, 57315, 3717, 137150, 101392, 55983, 164710, 10458, 170382, 92589, 251535,
    225764, 83657, 53148, 56662, 111661, 15267, 248972, 147595, 232868, 113862, 93778, 131414,
    91182, 160003, 210339, 102006, 327205, 180386, 205443, 248556, 188401]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [221771, 22344, 63111, 9102, 61, 22415, 9139, 80256, 54895, 164265, 22439, 63861, 83535, 32175,
    22704, 235643, 31077, 169, 55983, 209123, 23314, 52955, 37556, 22853, 31060, 89204, 226089,
    3717, 80591, 286881, 65417, 121379, 130349, 190145, 321721, 101392, 10458, 1088, 219579,
    28753, 25137, 225085, 225764, 11630, 200317, 3475, 181426, 129586, 155590, 200843, 184229,
    28565, 15267, 25601, 113862, 93778, 230721, 327524, 91182, 16686, 275404, 291342, 135454,
    268171, 179225, 273878, 124945, 325432, 236657, 102315, 248556, 188401]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [88356, 52905, 29813, 35271, 27451, 37556, 49463, 22567, 30944, 50709, 80336, 40827, 63149,
    54571, 49480, 63240, 75815, 22624, 251, 104104, 219417, 232002, 91413, 251513, 40952, 22919,
    225992, 33633, 235952, 246959, 88426, 31418, 76089, 9471, 48312, 86274, 22619, 9423, 226073,
    80301, 120136, 663, 22965, 224026, 54360, 27794, 86798, 80366, 524, 63504, 137176, 83246,
    63543, 131651, 271096, 173120, 129425, 271068, 114050, 136615, 31170, 242962, 113830, 31508,
    40488, 215107, 100339, 55780, 170344, 263211, 184584, 164752, 136967, 222018, 127418, 234891,
    145696, 34830, 159021, 1236, 35829, 1177, 214891, 719, 843, 48328, 55358, 55476, 55540,
    164710, 137249, 243047, 287246, 224949, 127361, 112109, 33865, 112113, 219692, 50966, 56163,
    136911, 50410, 112246, 23921, 85546, 84058, 28708, 98525, 63768, 104971, 243062, 28753, 77163,
    10458, 104496, 48506, 215252, 65027, 111252, 164017, 155793, 1757, 34363, 147230, 89649, 2405,
    247098, 127765, 131909, 54449, 128149, 243209, 235670, 219578, 165173, 65123, 165231, 51736,
    309691, 41453, 144147, 77323, 260861, 247104, 144283, 65384, 82411, 43123, 85609, 247427,
    200201, 39295, 247461, 86404, 122866, 100024, 80930, 11899, 65564, 77429, 136716, 215367,
    101224, 121206, 12461, 104882, 236882, 65606, 76346, 247062, 226259, 247282, 54074, 185218,
    247312, 143175, 14204, 11625, 101206, 220117, 127819, 92243, 11924, 185950, 65579, 242296,
    175723, 247169, 25436, 144981, 36235, 305292, 35396, 106060, 163594, 130521, 176872, 4438,
    42453, 3638, 118216, 184208, 232868, 122966, 138197, 58400, 266816, 93812, 13564, 67992,
    267641, 122609, 78612, 275303, 175677, 222063, 177133, 13826, 177432, 327550, 67343, 118426,
    25901, 105800, 63930, 34374, 128133, 36007, 251769, 241620, 138401, 39359, 89675, 189054,
    186168, 112437, 58073, 226872, 186026, 197012, 207163, 118202, 102229, 232711, 198229, 216148,
    200255, 112686, 51973, 81439, 68516, 3685, 99680, 110136, 36066, 58356, 138574, 215997, 57420,
    131429, 3821, 57452, 41797, 41814, 42537, 42554, 313346, 68613, 111693, 49988, 220227, 279779,
    173878, 216068, 156295, 30493, 173580, 156330, 222493, 115343, 131863, 289165, 106416, 290952,
    114721, 166442, 200406, 147694, 12742, 192219, 25811, 183648, 90322, 94010, 123148, 42891,
    211838, 36469, 87654, 170892, 28659, 81002, 28675, 25835, 156488, 51641, 86453, 81012, 86476,
    177180, 58563, 14018, 303869, 293281, 165102, 77060, 24946, 48928, 4326, 112496, 198174,
    163565, 58094, 115093, 147899, 14452, 135222, 15390, 3738, 113862, 2817, 98979, 122333, 58877,
    219834, 128465, 3881, 175775, 67955, 271205, 59028, 121731, 129524, 112844, 276412, 48824,
    209363, 216206, 128513, 122454, 130100, 166431, 66219, 147423, 48836, 279846, 67171, 78606,
    266978, 320552, 122648, 67287, 170943, 115438, 114854, 221619, 68309, 225796, 115479, 181811,
    118413, 263503, 251103, 81613, 94070, 53250, 94082, 177479, 25016, 4302, 315136, 93449, 67522,
    327566, 291046, 327574, 303890, 156819, 162591, 250339, 148392, 326594, 69125, 327584, 276540,
    327608, 297824, 235164, 279872, 181948, 309579, 296936, 107029, 186325, 323413, 308681,
    279900, 34062, 272499, 190414, 251235, 279914, 263556, 307628, 241799, 99134, 94512, 272543,
    189247, 237378, 139387, 275171, 327630, 175880, 285581, 69723, 221886, 278051, 327640, 148683,
    16212, 279678, 70110, 294923, 216584, 206506, 52234, 249673, 244378, 276653, 280063, 297946,
    262400, 233343, 327663, 327671, 70194, 70221, 182099]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [149049, 79027, 167476, 327682, 327698, 280195, 113243, 272384, 291433, 301983, 272617, 280208,
    5698, 216936, 327720, 139864, 182218, 198763, 227933, 279162, 208268, 5875, 70683, 81776,
    52294, 70814, 123330, 190608, 293663, 284237, 193253, 212392, 293318, 268096, 251284, 123424,
    327738, 132699, 273473, 71202, 310929, 271570, 267072, 211203, 327205, 273523, 135460, 140247,
    84748, 249817, 123655, 258030, 71485, 71491, 222907, 327746, 140298, 123698, 327771, 220648,
    26373, 59820, 256642, 280357, 272262, 327784, 45439, 154807, 311195, 258056, 225314, 271770,
    264270, 71694, 268473, 225352, 157662, 280393, 174386, 54270, 208634, 223010, 30640, 307963,
    280502, 280528, 172060, 182419, 298344, 154825, 270040, 45736, 150042, 88653, 239131, 280597,
    157828, 327797, 168093, 45812, 140635, 272713, 244991, 193839, 302849, 193864, 280649, 221703,
    124247, 150171, 327323, 280662, 179106, 308062, 158024, 72399, 141858, 277686, 327233, 199266,
    327812, 97533, 327837, 73989, 180285, 141989, 246178, 213292, 246201, 269550, 151233, 33325,
    327843, 250654, 111766, 218744, 218753, 199429, 281196, 276073, 99452, 180499, 110837, 126261,
    199594, 281225, 281237, 311384, 279600, 261225, 208863, 126330, 327858, 210575, 301901, 47579,
    327877, 88826, 50121, 246633, 327282, 188346, 281370, 196090, 327893, 299306, 175209, 47837,
    281379, 278512, 281396, 199995, 200756, 200010, 241961, 200027, 80089, 240049, 169655, 176217,
    29740, 294724, 109188, 205587, 201270, 27328, 308596, 88839, 142862, 203197, 129283, 85234,
    50177, 318872, 327906, 281475, 221430]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [54774, 102202, 246884, 102363, 54784, 100655, 127062, 9154, 9188, 91489, 40789, 50801, 54368,
    83128, 27552, 119887, 22542, 100779, 82098, 63177, 258482, 232092, 34832, 27593, 80281, 22795,
    86781, 158874, 54956, 408, 137150, 54937, 76029, 50798, 103433, 154023, 9247, 214849, 232510,
    83323, 137229, 9538, 127220, 23006, 63345, 113820, 83527, 34225, 55015, 22931, 222164, 196727,
    55561, 27628, 55219, 55446, 34740, 100843, 22868, 209123, 64556, 214095, 41177, 119979, 64298,
    83382, 120256, 247020, 308621, 22880, 39136, 34267, 114341, 51154, 23716, 11063, 797, 219666,
    114112, 243078, 77169, 1552, 24274, 63914, 1027, 127687, 219707, 202552, 143106, 76632, 34476,
    122855, 57163, 243365, 83306, 82313, 51297, 50934, 55915, 103911, 101100, 37903, 127438,
    55613, 37605, 100913, 23050, 120424, 1061, 23710, 1297, 91807, 243219, 159381, 226237, 154066,
    11819, 57088, 105027, 207145, 191607, 215336, 39318, 243178, 147505, 11045, 85869, 91766,
    99623, 64490, 23860, 223591, 10854, 164730, 188688, 23264, 23393, 50420, 64068, 83344, 102591,
    159085, 37355, 2253, 196990, 137985, 112341, 117962, 152038, 23974, 98685, 146581, 23773,
    155750, 41660, 102868, 220096, 243513, 206354, 121108, 185331, 226395, 121221, 56662, 104753,
    191698, 267440, 80719, 115231, 200261, 106093, 52607, 216174, 210202, 3717, 131414, 112717,
    83874, 271314, 101744, 4629, 132467, 258853, 200883, 1444, 89561, 56681, 56017, 76137, 197793,
    64861, 77966, 160950, 243130, 80643, 11567, 224334, 12109, 38796, 241542, 275799, 251535,
    262140, 56310, 56777, 131815, 184229, 185559, 81298, 105060, 56623, 121171, 243158, 220139,
    92860, 58710, 189029, 103580, 13236, 138477, 197986, 122915, 24578, 66741, 13362, 57315,
    231768, 147935, 66125, 281807, 272923, 143224, 243563, 4518, 13418, 235090, 58276, 186255,
    4541, 248990, 36041, 114558, 232907, 58834, 83726, 144540, 207463, 38050, 166819, 138874,
    90262, 156225, 138250, 87563, 166863, 110213, 119250, 77619, 282508, 82665, 243719, 80979,
    185383, 226667, 311090, 165822, 243405, 114806, 132152, 247626, 191769, 89057, 173602, 211402,
    166569, 13939, 123277, 171703, 143435, 305268, 58619, 93411, 42011, 43751, 68471, 148380,
    207705, 16013, 5170, 221908, 263708, 178272, 167401, 186514, 298027, 167463, 44470, 193195,
    247800, 247814, 237810, 113296, 251321, 251354, 268195, 273498, 327934, 71383, 123607, 311169,
    71444, 261045, 271661, 324350, 59988, 282601, 327938, 218625, 196520, 327952, 205337, 327982,
    326946, 246245, 272096, 269598, 74144, 325450, 197176, 311870, 246373, 229556, 282367, 142305,
    21248, 113475, 194810, 151460, 225581, 151510, 327991, 277817, 310478, 188359, 286731, 277894,
    297357, 47955, 277923, 246842, 75294, 260687, 311533]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [35, 22295, 63089, 22344, 119860, 136157, 22404, 119934, 33555, 117, 134801, 129419, 75764,
    75605, 50736, 50878, 27472, 314610, 137266, 75741, 248690, 99560, 130031, 242821, 55027, 435,
    251606, 55800, 241199, 136922, 76838, 28069, 176304, 243030, 104280, 2366, 234897, 85618,
    57928, 106325, 119988, 242783, 164300, 1677, 155276, 28405, 91903, 120406, 10475, 55811,
    10229, 10047, 207050, 77975, 104605, 271107, 243290, 24382, 243302, 147092, 38996, 80735,
    209299, 201665, 251616, 147945, 267619, 115573, 59269, 247983, 311208, 217299, 311757, 229568,
    328005, 49320, 304904]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [35, 22295, 22344, 129419, 22809, 33555, 119934, 134801, 34755, 75605, 435, 168, 50878, 172724,
    262, 296674, 111266, 215181, 203597, 27472, 257556, 104138, 242821, 55027, 380, 1576, 34297,
    241044, 242783, 1677, 130299, 28424, 127448, 76838, 176304, 243030, 164555, 137266, 223544,
    104280, 176783, 176488, 114327, 85618, 243628, 38481, 155276, 91903, 120406, 1466, 55821,
    10047, 164801, 159401, 164861, 225056, 104605, 155703, 56731, 232974, 243302, 147092, 37990,
    76979, 184914, 11358, 129628, 222425, 303748, 201665, 147945, 258659, 235541, 36052, 58441,
    106298, 115573, 101838, 53000, 67479, 159660, 148464, 299671, 273548, 71504, 311208, 311757,
    229568, 27109, 52375, 49320, 304904]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [63089, 22344, 34755, 66, 136153, 119934, 27499, 33555, 75605, 226, 50736, 30017, 168, 40869,
    98448, 215181, 27472, 262, 435, 296674, 49656, 34297, 243030, 104138, 242821, 270113, 241044,
    257556, 55027, 380, 38926, 83732, 215142, 127448, 64166, 176304, 35847, 131372, 137266,
    159401, 176783, 176488, 99733, 48691, 38651, 11945, 85618, 222425, 216016, 29871, 51651, 1677,
    28399, 155276, 55749, 28405, 91903, 120406, 1466, 55811, 10047, 82229, 213734, 164801, 271107,
    243290, 24382, 243302, 15349, 303748, 92405, 235541, 49709, 106298, 175809, 67479, 156737,
    148464, 210956, 271423, 16228, 328029, 59269, 299671, 71504, 328043, 328062, 312727, 311208,
    107829, 251026, 269642, 281294, 27109, 301859, 202095, 327072, 225661, 169788, 102191]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [35, 22295, 63089, 119860, 136157, 117, 134801, 75764, 226, 261602, 50878, 50736, 64611, 27472,
    262, 104138, 314610, 215181, 99560, 219456, 248690, 242821, 164300, 55027, 49656, 136922,
    10235, 262536, 104605, 176488, 38651, 106325, 29871, 380, 1677, 28405, 91903, 120406, 55811,
    64166, 164555, 271111, 152894, 243290, 24382, 243302, 143281, 57054, 215543, 37990, 38996,
    222425, 15349, 303748, 147981, 240417, 58441, 67479, 148464, 271423, 107670, 247979, 157469,
    311208, 311757, 229568, 202095, 49320]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [54772, 102202, 246884, 54784, 66, 9154, 9188, 100666, 91489, 54368, 83128, 27552, 50801,
    119887, 262, 63177, 119934, 22542, 27593, 100777, 168, 82098, 80257, 258482, 34755, 119961,
    232092, 31060, 163384, 408, 54937, 54956, 242821, 9538, 63345, 83323, 83527, 172724, 181282,
    113820, 170191, 100758, 40869, 257556, 34225, 435, 27628, 154023, 55219, 34740, 296674,
    282399, 22868, 30017, 104138, 127220, 64298, 55446, 247002, 99928, 83382, 241044, 196727,
    214849, 55027, 120256, 120458, 34527, 223544, 214095, 10637, 55015, 22931, 219500, 1198,
    64228, 247020, 55511, 380, 37607, 219707, 203597, 176304, 52788, 243030, 131372, 10529, 34887,
    29871, 270113, 54395, 53985, 28148, 215181, 39136, 155276, 155293, 76838, 219666, 50420,
    225909, 164555, 261704, 11045, 82313, 164688, 1576, 1677, 114341, 215142, 27878, 34297, 10047,
    11063, 793, 122855, 50934, 37903, 34267, 1027, 127687, 100913, 28424, 127448, 119730, 111140,
    64068, 11819, 128160, 57938, 243365, 24274, 55915, 28399, 83732, 55976, 100855, 127438,
    222225, 98605, 23860, 1061, 131128, 1466, 202552, 55821, 170499, 76137, 188688, 76632, 23264,
    23393, 82229, 80604, 159085, 137993, 89498, 65706, 152038, 23974, 176783, 83796, 41660,
    176488, 99733, 240284, 236235, 247142, 57088, 56585, 243513, 105031, 121108, 215336, 185331,
    121181, 243158, 13125, 37363, 191698, 147505, 189029, 247208, 14367, 222425, 115231, 186251,
    303748, 52607, 210202, 57407, 83874, 156225, 328069, 215553, 4629, 265401, 155348, 28655,
    192063, 83306, 76760, 80559, 103911, 101100, 41373, 23050, 99623, 215153, 1452, 219933,
    102542, 56017, 102591, 238001, 65070, 164801, 243219, 219950, 311106, 159401, 272476, 302184,
    12109, 39168, 38796, 241542, 41584, 121266, 98685, 173382, 56310, 232974, 243302, 78081,
    131730, 247336, 234985, 220096, 48691, 24048, 184914, 129628, 226395, 85618, 215383, 56662,
    92860, 57969, 135110, 58710, 15192, 163143, 253182, 14273, 132371, 13179, 67659, 258754,
    122915, 58111, 247523, 92316, 237790, 24578, 156160, 77559, 147935, 281807, 243563, 161680,
    243568, 200261, 13418, 92369, 58276, 66865, 258659, 248990, 92405, 3717, 185763, 235541,
    36052, 113882, 77589, 232907, 58838, 232739, 144540, 119180, 271314, 24596, 58441, 32446,
    138874, 225133, 148058, 106298, 166863, 110213, 119250, 82665, 132140, 68255, 175809, 307506,
    311090, 165822, 99007, 247626, 105678, 38120, 211402, 67301, 156462, 101838, 143435, 93411,
    67479, 68471, 253475, 156737, 148464, 16013, 167075, 5170, 16051, 210956, 16151, 259152,
    90603, 16228, 220535, 186514, 298027, 328029, 44470, 149259, 70472, 154711, 244575, 244579,
    281548, 309857, 247814, 59269, 140073, 235233, 299671, 251321, 140135, 268195, 196643, 327934,
    311169, 95438, 328091, 204527, 328097, 312312, 261047, 328043, 324350, 312727, 59988, 149865,
    311208, 282601, 304713, 327983, 110807, 251026, 272096, 325450, 191177, 197176, 240718,
    246373, 328116, 274368, 250150, 27109, 311392, 225581, 328128, 173007, 300101, 142623, 328159,
    286731, 225661, 276140, 246767, 169788, 47955, 246842, 260687, 311533]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [22295, 22344, 102363, 22809, 75605, 100647, 86781, 129419, 76029, 48214, 40789, 33555, 117767,
    22795, 111266, 252454, 137150, 23004, 49656, 91807, 104280, 37343, 9247, 34840, 98446, 22696,
    103488, 76322, 35614, 91903, 51154, 137266, 41177, 155750, 57163, 101744, 90262, 153354,
    200883, 243078, 55613, 1042, 120424, 89561, 23710, 197793, 159381, 98768, 112341, 155703,
    224334, 56777, 215317, 120641, 206354, 56623, 197756, 121221, 14220, 13362, 147945, 131414,
    253204, 101337, 258853, 80979, 42899, 132152, 166569, 115573, 26155, 123543, 273548, 71383,
    59748, 271661, 283318, 108496, 113475, 248533, 30884, 118835]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [22261, 22809, 22344, 34174, 75571, 75605, 86781, 127315, 40886, 129419, 48214, 91358, 38371,
    108, 99536, 104147, 252454, 54867, 50768, 22696, 276158, 215066, 37343, 248693, 247547,
    119915, 9247, 23006, 63371, 103488, 185213, 91011, 76330, 35614, 51154, 55682, 100259, 57163,
    197756, 249304, 294985, 101744, 30012, 27936, 236699, 55613, 1042, 53029, 88681, 154088,
    98768, 98810, 101005, 121477, 201465, 42307, 127840, 132302, 14220, 241313, 31944, 132467,
    258853, 165684, 265431, 170484, 166569, 87351, 105818, 227371, 118611, 26155, 254029, 283318,
    157617, 97458, 108496, 30884]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22261, 75571, 76029, 40886, 48214, 172803, 29892, 223559, 54867, 38371, 9435, 120074, 22853,
    104147, 31116, 100709, 23436, 64612, 276158, 188663, 91807, 252454, 50768, 219458, 22795,
    27936, 215066, 10256, 37343, 248693, 247547, 119915, 51651, 185213, 91011, 35614, 64166,
    215196, 249304, 294985, 30012, 63371, 38589, 236699, 76330, 55749, 1042, 55682, 23951, 100259,
    98768, 98810, 155703, 224334, 101482, 101005, 121477, 11945, 127840, 132302, 53423, 200331,
    12520, 241313, 31944, 192157, 87548, 132501, 101350, 265431, 170484, 227371, 118611, 190525,
    254029, 157617, 97458, 328162, 248890]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [63089, 22344, 102363, 27499, 127062, 86781, 75585, 48214, 226, 76029, 34840, 281728, 23436,
    50768, 23006, 104205, 22795, 27936, 276158, 49656, 91807, 252454, 137229, 91624, 51651, 38926,
    22880, 51154, 55682, 64166, 88681, 215196, 155750, 121477, 249304, 216016, 132467, 9247,
    31221, 77169, 38589, 63914, 120424, 53029, 197793, 159381, 112341, 155703, 224334, 101005,
    262140, 56777, 11945, 165512, 127840, 80719, 31944, 131414, 101744, 132501, 80979, 132152,
    166569, 271419, 178868, 71383, 271661, 328062, 97458, 327938, 234380, 151460, 30884, 195147,
    118835]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22261, 54772, 102202, 75571, 66, 52734, 164273, 262, 80257, 31060, 27550, 119887, 214831,
    127058, 22853, 100777, 119961, 100666, 40886, 75566, 50815, 54956, 29892, 104147, 76029,
    113816, 83323, 29871, 34755, 22795, 154023, 276158, 183140, 31116, 34740, 163384, 242695,
    170191, 34225, 86825, 230850, 40869, 29915, 214849, 27936, 63345, 296674, 282399, 270113,
    22868, 215066, 219500, 302011, 164555, 223559, 55027, 380, 34527, 33547, 34887, 243030, 23436,
    248693, 257556, 51651, 11063, 176304, 215196, 41175, 49558, 50934, 55749, 203597, 10529,
    252454, 164688, 22880, 215181, 10256, 37607, 231682, 127448, 89915, 185213, 77169, 38589,
    53985, 38926, 28399, 28148, 34267, 1027, 215142, 219707, 1466, 55682, 170499, 64166, 111140,
    1198, 88681, 50420, 225909, 99733, 118071, 13125, 160578, 83306, 76760, 64284, 127404, 104940,
    83732, 127438, 120424, 223591, 34297, 119730, 76137, 188688, 261469, 190083, 36134, 137993,
    261803, 121266, 48691, 121477, 105031, 24500, 240344, 202590, 251751, 185331, 121181, 136253,
    159228, 249304, 258754, 101688, 222425, 290885, 294985, 154205, 260895, 216016, 67847, 265401,
    155348, 143435, 80559, 252657, 27878, 100913, 28424, 99623, 98605, 215153, 131128, 1452,
    55811, 112077, 53029, 55900, 23264, 89711, 238001, 164801, 219950, 89623, 160950, 119077,
    225056, 80643, 99977, 261406, 272476, 81136, 224334, 101482, 56257, 81154, 155577, 131730,
    247336, 83796, 220096, 165451, 56623, 143160, 11945, 137831, 220139, 127840, 278022, 53423,
    57969, 138042, 200331, 318891, 147505, 284333, 15192, 25479, 283035, 13179, 247210, 92975,
    247523, 31944, 232739, 128390, 87548, 159508, 128430, 156225, 132435, 24610, 225039, 225133,
    52832, 148058, 159567, 93945, 166863, 82665, 132501, 101358, 173285, 78627, 28655, 243395,
    220332, 247626, 38120, 171628, 105755, 177663, 106720, 43741, 82702, 220365, 216117, 53523,
    276469, 48997, 106862, 69204, 328187, 148464, 318553, 166993, 318926, 5170, 210956, 116174,
    318749, 314540, 271419, 298027, 208129, 328029, 300586, 70472, 313427, 160018, 281548, 182245,
    244604, 256541, 282581, 81805, 195696, 251321, 324910, 261045, 328043, 212542, 268368, 282601,
    234380, 300063, 328207, 327983, 110807, 272096, 324550, 328223, 262943, 142623, 327072,
    225661, 117590, 109175, 27317, 272762, 328228, 109307, 328251, 48045, 260687, 230605, 328269]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [27552, 54368, 50736, 27499, 54867, 172724, 54784, 22542, 83527, 83128, 9188, 242820, 9538,
    34840, 408, 102363, 226, 91489, 27628, 119934, 23006, 214980, 793, 83382, 64228, 120256,
    258482, 22740, 127220, 11045, 82313, 155276, 49656, 64068, 55915, 103911, 91807, 159381,
    236235, 122855, 83874, 215553, 40979, 101100, 39136, 100855, 114341, 23860, 10047, 265343,
    159085, 112341, 101005, 209164, 155750, 247142, 133686, 215383, 57938, 56662, 135110, 58710,
    80719, 87532, 138250, 328069, 4629, 110213, 311090, 165822, 211402, 67301, 173624, 192370,
    101838, 93411, 271263, 128668, 265451, 278113, 186514, 44470, 216854, 216896, 328274, 140135,
    107829, 173007, 47955, 256145]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [34178, 83075, 127135, 54368, 172803, 34174, 38371, 83527, 408, 30012, 172724, 9435, 54784,
    9188, 83128, 219438, 54829, 54867, 50768, 27628, 120074, 23708, 188663, 64612, 119934, 160468,
    793, 83382, 64228, 23454, 119915, 22740, 9536, 63371, 82313, 65706, 247547, 103911, 1134,
    30169, 63997, 188865, 12520, 201648, 300143, 114506, 83874, 4629, 311090, 219456, 40979,
    54395, 1011, 10121, 236699, 155276, 155293, 102542, 10047, 297606, 91805, 80604, 159380,
    265775, 159085, 170420, 215226, 98810, 41584, 101583, 122855, 207145, 57938, 243364, 135110,
    31921, 188735, 25668, 328069, 13578, 77629, 307506, 170484, 67301, 24887, 101838, 115694,
    265451, 107216, 167075, 193027, 186514, 44470, 216854, 328274, 262417, 328301, 301743, 193289,
    47955]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [34178, 83075, 127135, 9325, 50736, 172803, 34174, 54833, 172724, 9435, 214427, 219438, 54867,
    83128, 9536, 408, 38381, 86269, 54829, 55096, 188663, 28460, 211741, 119934, 9214, 22740,
    63363, 160468, 64228, 23454, 40788, 119915, 23708, 219456, 214980, 120245, 10121, 89566,
    63997, 104409, 117846, 265775, 11171, 135110, 247547, 219914, 50782, 1011, 1134, 236699,
    55606, 30169, 64195, 10285, 10047, 219657, 145520, 297606, 159380, 170420, 98810, 171080,
    131747, 40398, 77423, 57938, 243364, 201648, 247196, 31921, 3779, 87532, 25668, 13582, 170484,
    173940, 24887, 102781, 101838, 30551, 15617, 115694, 291141, 107218, 167075, 87810, 193027,
    44470, 216854, 153826, 291597, 328306, 264228, 281840, 271695, 239949, 242637]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [34178, 127135, 27499, 50736, 34174, 54833, 54867, 9435, 219438, 22814, 91489, 98448, 23006,
    160468, 102363, 63363, 318936, 188663, 28460, 22740, 111527, 27628, 793, 64228, 23454, 119069,
    54829, 9247, 214980, 127171, 11045, 49656, 219657, 50782, 219456, 41104, 103911, 114341,
    76231, 89566, 63997, 145520, 185166, 159085, 300143, 115253, 215555, 40979, 234864, 55915,
    55606, 64193, 219676, 88954, 170420, 114279, 137954, 133700, 101005, 271111, 91034, 131747,
    77423, 185572, 136594, 243364, 80719, 114420, 290992, 31921, 3779, 87532, 13511, 13578,
    110213, 66316, 242039, 67301, 115690, 291141, 257677, 265451, 186514, 253995, 328333, 251300,
    328306, 264228, 281840, 328348, 199359, 239949]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [54772, 63089, 102363, 27499, 66, 127062, 100655, 262, 75585, 50736, 91489, 168, 50815, 22814,
    158874, 40869, 136157, 34840, 242820, 22542, 119887, 100779, 63345, 226, 34755, 232092,
    214897, 75566, 257556, 22795, 98448, 76029, 154023, 131590, 23006, 211008, 9588, 27628,
    243005, 127233, 270113, 127171, 104205, 120256, 214980, 55446, 98446, 55027, 51154, 262536,
    243030, 83382, 55015, 53985, 52961, 164555, 153738, 380, 51651, 38926, 215181, 1027, 114341,
    55749, 49656, 136922, 64166, 793, 29871, 200883, 41104, 22880, 223591, 1466, 76632, 234864,
    39136, 37605, 64193, 1297, 99733, 57054, 164688, 77169, 38589, 55915, 103911, 83732, 64490,
    76231, 120424, 56681, 170499, 111140, 155481, 160950, 137993, 112341, 207057, 137674, 171080,
    262140, 176783, 236235, 105031, 35960, 220139, 278022, 56662, 186198, 186255, 83874, 11045,
    51297, 28399, 101100, 28405, 23860, 215153, 1452, 144863, 213734, 64861, 89623, 119077, 92589,
    80643, 99977, 224334, 101482, 101005, 13004, 41584, 2396, 155577, 56777, 91034, 12293, 225764,
    176488, 171198, 267417, 57088, 81298, 121181, 11945, 112391, 38876, 53423, 318891, 128266,
    222425, 85481, 210202, 3717, 131414, 112717, 54155, 166813, 216016, 67847, 38050, 166819,
    114602, 93945, 207476, 224983, 282504, 82665, 101358, 68255, 80979, 28636, 14909, 242039,
    173624, 192370, 123277, 84386, 132182, 152016, 56017, 190083, 114279, 117962, 39168, 152894,
    38796, 23974, 24382, 275807, 173382, 328363, 92709, 131815, 131730, 65481, 133669, 283035,
    103580, 80719, 14388, 231768, 281807, 134248, 279828, 92405, 93778, 87532, 271314, 101744,
    49709, 156225, 138250, 52846, 243658, 54160, 110213, 105517, 243719, 175809, 123106, 13851,
    114806, 50008, 220332, 67301, 93326, 66339, 106637, 87351, 195403, 271226, 68297, 171682,
    294748, 143435, 93411, 68471, 271263, 131874, 53523, 113057, 148380, 91182, 317447, 265451,
    148464, 318553, 267676, 156916, 159876, 271373, 236927, 156978, 272368, 116022, 16013, 16051,
    328376, 271423, 328388, 328404, 154607, 178272, 167401, 186514, 298027, 328029, 268009,
    328274, 211599, 26164, 162077, 328430, 256537, 59546, 273498, 238850, 6261, 327934, 71383,
    328447, 154774, 95424, 270613, 328091, 193411, 261045, 328043, 328062, 268357, 281840, 328348,
    328461, 282601, 272555, 95582, 162171, 275476, 172108, 281936, 172171, 327219, 124262, 328471,
    72351, 18159, 264288, 327938, 269450, 218625, 200617, 199307, 199359, 110807, 326946, 33300,
    62351, 325450, 197176, 223265, 297144, 328488, 269642, 328501, 288566, 282367, 183752, 281294,
    328514, 202095, 262943, 313699, 277817, 327072, 98031, 27317, 47955, 274469, 136121, 219366,
    328538, 256219, 196578, 311533, 63082, 272242]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [102202, 246884, 22372, 54784, 40268, 37269, 54368, 40789, 27472, 9188, 9154, 119860, 86781,
    27593, 9247, 258482, 117, 27552, 83323, 50798, 99560, 232510, 63439, 22931, 152876, 9614,
    100352, 113820, 137229, 111896, 219456, 34225, 9538, 64556, 196727, 64611, 214849, 34740,
    206984, 82313, 127687, 11063, 103965, 248690, 51096, 54638, 85869, 23716, 247020, 214095,
    122855, 38996, 219500, 314610, 127220, 120406, 10854, 143106, 219666, 154066, 51468, 191607,
    226395, 249304, 52607, 243405, 91624, 185212, 120561, 91766, 23375, 99623, 164730, 10235,
    188688, 102591, 196998, 37355, 11567, 12109, 166047, 152038, 247338, 143281, 102876, 206354,
    243158, 243178, 215383, 166293, 104753, 147505, 189029, 138477, 57315, 272923, 216174, 36041,
    175731, 144540, 240417, 132467, 166863, 119250, 185383, 311090, 275865, 161109, 207705,
    251321, 71444, 59988, 268454, 311757, 126162, 180386, 142305, 239949, 277923, 75292, 260687,
    256145, 328269]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [102202, 54784, 9154, 54368, 63179, 9188, 83128, 52734, 27593, 119961, 214831, 86781, 104138,
    31060, 83527, 27552, 258482, 9538, 54956, 113820, 276158, 50798, 9247, 408, 83323, 137229,
    33547, 232510, 34225, 82313, 1198, 34740, 22931, 30017, 196727, 296674, 282399, 28148, 215142,
    219707, 241044, 252454, 243365, 214849, 219500, 127687, 91766, 231682, 23716, 11063, 176304,
    215196, 214095, 27936, 83306, 76760, 100855, 1413, 127448, 76453, 131372, 247020, 164801,
    154066, 159085, 48691, 122855, 206354, 191607, 147505, 249304, 57315, 52607, 201341, 265401,
    91624, 127220, 50934, 76330, 99623, 119730, 164730, 55900, 82229, 50420, 64068, 197793,
    102591, 152038, 23773, 209164, 41660, 38651, 185331, 226395, 127840, 85618, 215383, 189029,
    115231, 248990, 235541, 58838, 144540, 132467, 166863, 119250, 311090, 165822, 243405, 82702,
    15720, 328547, 312005, 267823, 5170, 210956, 90603, 113296, 251321, 71504, 271661, 327983,
    272096, 328564, 246373, 27109, 142305, 151510, 269788, 225661, 169788, 277923, 260687, 118835,
    256145, 328269, 102191]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [102202, 22372, 34178, 40268, 63179, 52734, 75571, 230850, 22853, 214831, 54833, 9247, 83323,
    276158, 219456, 33547, 54956, 85434, 113816, 31116, 242695, 54829, 34225, 109601, 91688,
    250429, 28460, 64611, 223559, 64470, 29915, 282399, 170191, 11063, 215196, 241044, 196727,
    31031, 214849, 22740, 34740, 206984, 103965, 261803, 111527, 215066, 215142, 231682, 1312,
    185166, 121431, 54891, 50782, 27936, 219500, 91624, 24274, 127448, 219657, 76453, 219676,
    131372, 164801, 215241, 261406, 1832, 249304, 258754, 31944, 201341, 195467, 265401, 243405,
    25076, 50930, 130299, 31305, 120561, 99623, 119730, 112077, 10222, 55900, 82229, 196998,
    41511, 176753, 81154, 170657, 166720, 25315, 77423, 203879, 92975, 290992, 240835, 163331,
    101688, 93719, 211029, 13511, 159508, 24610, 110200, 225039, 210853, 93929, 166863, 119250,
    93234, 176688, 177663, 220365, 49955, 275865, 291141, 328187, 69350, 177849, 328576, 210956,
    198464, 263708, 275383, 90667, 328606, 316429, 128709, 190677, 291703, 189470, 307841, 71504,
    328614, 312732, 268454, 327983, 328634, 180540, 239949, 272579, 225661, 117590, 272762,
    260687, 328269, 275700]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [246884, 22372, 34178, 37269, 40268, 214831, 9188, 52734, 9247, 119860, 235476, 50798, 33547,
    275268, 27552, 232511, 181311, 54829, 219456, 113820, 85434, 152876, 100352, 117, 117853,
    111527, 111896, 54638, 11063, 64611, 29915, 22740, 206984, 30017, 127687, 219676, 103965,
    257847, 207091, 127220, 155271, 131764, 250429, 185166, 11027, 121431, 54891, 119979, 51096,
    91624, 314610, 64146, 28033, 31305, 91766, 215142, 241197, 10222, 143106, 10235, 219657,
    285133, 41511, 1832, 143281, 236003, 249304, 243405, 10001, 185212, 127404, 50930, 23375,
    1072, 202554, 88954, 196998, 166047, 131891, 53316, 170657, 166720, 215671, 102876, 207233,
    206354, 222291, 166293, 163331, 101688, 175731, 24610, 110200, 106275, 132467, 148058, 210853,
    93929, 265781, 92444, 176688, 185813, 49955, 39759, 275865, 161109, 291141, 15676, 227310,
    210956, 275383, 90667, 328606, 149311, 254034, 128709, 190677, 71444, 328614, 157587, 312732,
    311757, 278829, 328634, 277706, 180386, 250664, 239949, 328653, 225661, 117590, 269808]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [88356, 54774, 27499, 102363, 66, 34178, 40788, 54829, 54833, 127058, 40827, 75571, 164273,
    50736, 27695, 262, 219456, 82213, 34755, 75815, 257556, 22814, 232002, 52734, 214831, 9247,
    85434, 98446, 85826, 113816, 22740, 88430, 251513, 219417, 168, 54891, 22619, 31326, 22795,
    111874, 275268, 91594, 271096, 80358, 102389, 242951, 242972, 117807, 9688, 261766, 234821,
    31221, 160468, 219500, 214980, 75585, 243005, 196947, 109601, 55476, 190038, 28460, 164555,
    10997, 219676, 241044, 103965, 31508, 137281, 10633, 55365, 49558, 251590, 64195, 52961,
    91688, 153738, 224312, 104496, 219657, 234891, 215196, 230655, 155497, 164760, 28148, 83732,
    175465, 231682, 1466, 267340, 185166, 31305, 215142, 221777, 80815, 55726, 1179, 28753, 38589,
    127418, 55780, 37605, 76231, 76613, 120424, 53037, 55915, 130299, 1134, 80431, 56031, 50930,
    77169, 111252, 89480, 92641, 147230, 117947, 109931, 196259, 162393, 171080, 12989, 127713,
    267417, 57075, 197735, 53985, 38926, 127404, 92520, 28793, 196998, 190083, 11482, 36134,
    43092, 99977, 251127, 51401, 176753, 143175, 219773, 92709, 170657, 91034, 131909, 267360,
    53338, 114412, 172892, 243506, 24500, 100024, 278840, 118071, 24543, 278022, 104725, 175723,
    64146, 28131, 23353, 160950, 114279, 137954, 80643, 155690, 80849, 236575, 271111, 39168,
    220005, 144889, 166720, 207233, 101033, 40398, 77423, 39301, 105031, 65564, 127819, 129634,
    236251, 220175, 198176, 128266, 257868, 35396, 211029, 223653, 147595, 81437, 3677, 4568,
    92405, 106150, 138574, 211074, 224895, 3779, 115253, 37424, 106275, 267513, 42598, 266744,
    93234, 101358, 50008, 195403, 68297, 216106, 112957, 251103, 263022, 209831, 185813, 52152,
    30118, 128668, 213734, 11171, 165217, 41511, 101482, 225764, 83796, 183606, 11242, 247157,
    109861, 65606, 284525, 318891, 111661, 226986, 247196, 186168, 13223, 114420, 118177, 58090,
    163518, 58781, 101688, 78293, 14420, 93719, 235062, 66115, 118216, 51973, 191904, 215817,
    14579, 148268, 110115, 4589, 57347, 105439, 114558, 2817, 58381, 98979, 215987, 67794, 266949,
    256338, 58495, 58960, 58508, 49724, 93945, 257916, 68052, 316407, 221493, 201485, 220332,
    284875, 190333, 317298, 81002, 166532, 143420, 176688, 12838, 171682, 12873, 102781, 94070,
    24982, 90425, 185408, 25006, 14096, 93449, 131874, 276469, 176783, 144983, 284333, 78263,
    135009, 192250, 253182, 92936, 93694, 230063, 191386, 92342, 106105, 92357, 51961, 138176,
    42496, 267488, 87517, 13511, 267615, 216016, 106227, 128430, 267619, 87563, 210853, 94214,
    78627, 66316, 122648, 67287, 78666, 25862, 43741, 84394, 165098, 30551, 314891, 30564, 173316,
    26013, 297744, 275865, 328662, 148380, 253528, 91182, 291141, 319209, 119609, 207618, 328686,
    296841, 69204, 307608, 328694, 328708, 320615, 291178, 328730, 328747, 115847, 241082, 318531,
    81660, 15676, 177798, 318553, 267676, 296936, 235178, 4937, 267724, 241801, 328761, 213838,
    227289, 204040, 267824, 328772, 306292, 16097, 204141, 221886, 328785, 206494, 214126, 198494,
    192743, 216745, 16627, 320772, 328801, 208129, 328029, 267984, 242072, 111417, 268019, 326610,
    208197, 328606, 280230, 328828, 306507, 273427, 216969, 182245, 251248, 44705, 247814, 268070,
    175985, 227995, 186742, 123330, 316429, 94923, 81805, 295512, 268083, 295533, 268096, 146107,
    291597, 241586, 268124, 152366, 128750, 95235, 178821, 273523, 294236, 71383, 208432, 268256,
    6359, 268288, 222901, 328306, 328614, 228196, 249853, 208493, 328836, 264228, 328856]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [220652, 268357, 268368, 149760, 268400, 328878, 95531, 222982, 6898, 311741, 268419, 268447,
    155436, 284920, 268454, 270024, 95582, 95625, 328888, 172108, 18095, 140617, 204705, 150071,
    168154, 220879, 193864, 172171, 288104, 225496, 193900, 124260, 328909, 18159, 328923, 264288,
    72399, 306045, 328936, 289700, 328955, 245079, 217728, 268608, 7512, 304372, 268636, 179181,
    18349, 168420, 268665, 18357, 292050, 217823, 124437, 268709, 268729, 194010, 268739, 268761,
    268778, 301185, 277649, 269450, 269456, 234380, 20301, 269472, 264761, 62068, 20321, 218735,
    129031, 199330, 327983, 269536, 318430, 142046, 307008, 110820, 269593, 269621, 246288,
    321233, 328488, 33374, 269640, 203095, 180548, 328501, 274713, 328974, 97764, 205901, 237584,
    21088, 269669, 62581, 301873, 328985, 239949, 74509, 269750, 231646, 269788, 40204, 328994,
    74997, 208952, 293823, 202102, 225661, 276140, 117590, 27317, 329012, 294724, 272754, 274446,
    102160, 47921, 296385, 195116, 269808, 35259, 269869, 129266, 269890, 221749, 256097, 98320,
    318872, 49869]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [52905, 27451, 40268, 37269, 49463, 22372, 22423, 80336, 63149, 37556, 54571, 214696, 33547,
    100655, 50815, 158874, 27964, 40869, 48263, 232511, 63345, 31031, 111527, 98448, 86274, 23006,
    235952, 55027, 75672, 214897, 89218, 206984, 29871, 380, 37227, 270113, 127171, 271068,
    234864, 48328, 211008, 91624, 183178, 173243, 64611, 75566, 232092, 29915, 154019, 120136,
    170344, 37202, 185056, 10886, 250429, 51651, 84089, 120561, 241197, 83604, 302226, 285133,
    54638, 10001, 252657, 28033, 48456, 223591, 136922, 10222, 113830, 22880, 131764, 23255,
    164710, 23473, 170499, 109894, 133654, 99733, 127548, 225847, 164688, 41104, 55749, 28405,
    64490, 23873, 1072, 41257, 34929, 86984, 160550, 271274, 119077, 196990, 41500, 225056,
    226259, 89657, 53271, 1832, 299534, 85609, 136716, 82647, 253397, 166819, 243719, 28708,
    51297, 76360, 64166, 67611, 309691, 224334, 210097, 56731, 207230, 102876, 82411, 25315,
    11945, 220139, 133669, 39359, 176872, 191360, 222441, 184208, 15390, 3717, 87532, 261934,
    138248, 93929, 207476, 224983, 37446, 265780, 32490, 24788, 191769, 28659, 166519, 243742,
    123277, 25901, 261943, 53250, 220355, 57585, 135367, 53523, 49656, 215153, 247062, 215089,
    111140, 1312, 156033, 164017, 118018, 12293, 176488, 171198, 42232, 247461, 138401, 122035,
    250306, 92275, 183282, 106042, 226872, 258781, 14388, 14400, 207450, 147899, 197014, 243591,
    93778, 131414, 195467, 93812, 66906, 83891, 52029, 58941, 87285, 148058, 202543, 54160,
    261308, 3974, 83979, 123085, 275311, 175677, 13826, 156404, 13858, 270336, 32531, 171628,
    106637, 271226, 105726, 263503, 285243, 68830, 81557, 87673, 303869, 294748, 49955, 271263,
    48997, 161109, 156819, 276540, 69166, 106934, 100109, 163715, 265451, 52173, 181948, 328584,
    227226, 189247, 32708, 211500, 271395, 275383, 178272, 267952, 270419, 253995, 329030, 270009,
    328274, 26164, 128709, 235256, 264172, 241824, 102006, 308723, 44901, 154774, 270613, 326695,
    210024, 289508, 271664, 328348, 233727, 71635, 271717, 328461, 228258, 311757, 71694, 329042,
    329067, 275476, 271801, 239131, 172124, 79321, 326724, 317160, 220890, 107787, 329082, 191057,
    187935, 199266, 151156, 327837, 199359, 110807, 33300, 239754, 182785, 255307, 270860, 197176,
    326987, 250664, 288566, 188300, 180626, 199594, 151280, 310961, 209955, 202095, 246666,
    281396, 327072, 191238, 29740, 206718, 27358, 219366, 63082, 272250]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [27511, 35271, 63089, 164265, 117, 134115, 91489, 63111, 63240, 246959, 22686, 22542, 99633,
    30944, 98421, 119887, 38326, 131651, 50857, 119860, 152876, 127233, 131590, 117853, 91413,
    524, 76029, 35829, 303614, 91473, 136157, 226073, 137249, 181311, 243062, 249204, 183847,
    38876, 27552, 214879, 9423, 9471, 80301, 89352, 257847, 41128, 236007, 84058, 185212, 155271,
    23375, 31343, 10235, 10285, 262536, 185950, 104882, 25403, 162438, 114050, 184584, 11045,
    127565, 112246, 159021, 91766, 76346, 82361, 1297, 223559, 64786, 1757, 137993, 112341,
    101005, 2396, 261485, 143281, 137457, 166737, 65481, 121431, 222291, 80719, 240834, 231768,
    176907, 3738, 112700, 105453, 102766, 122333, 13560, 41797, 128465, 52846, 243658, 132467,
    42583, 282504, 200421, 123148, 67301, 118413, 236790, 133837, 177487, 113057, 327608, 177823,
    84422, 156916, 159876, 272368, 186452, 49143, 208268, 276726, 329099, 254034, 190677, 249798,
    327205, 283218, 289085, 157587, 329110, 45439, 217656, 327219, 191083, 180285, 111766, 199429,
    126330, 142319, 47552, 327047, 47837, 47955, 219300, 85229]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [35271, 34174, 63211, 91489, 134125, 104104, 63240, 30944, 50709, 246959, 31116, 91413, 131580,
    63363, 22853, 214849, 31170, 303614, 119887, 131651, 127448, 127361, 23454, 127233, 76029,
    137249, 64470, 524, 170191, 296427, 214095, 100339, 100777, 127135, 50782, 9423, 80301, 1452,
    196727, 38876, 33633, 22919, 9471, 104940, 1027, 243062, 76330, 82229, 197655, 76152, 131372,
    76065, 133700, 122955, 242039, 144828, 114050, 214427, 215066, 184584, 84058, 11045, 25076,
    112246, 159021, 10285, 23921, 1297, 243047, 30082, 164801, 114189, 261803, 120771, 86397,
    104882, 249304, 201341, 57452, 215555, 265401, 27936, 185213, 127565, 55606, 99623, 76346,
    136911, 111133, 235670, 55900, 104409, 88954, 89623, 112341, 200219, 117962, 101005, 247098,
    77323, 289149, 260861, 131747, 81280, 251751, 165528, 285150, 80719, 36235, 290992, 240835,
    31921, 31944, 132401, 210202, 3738, 122333, 128390, 260895, 13564, 156225, 41797, 225039,
    52846, 166863, 82665, 39069, 90322, 173940, 67301, 288977, 221619, 177663, 225189, 43014,
    177479, 69125, 327608, 235206, 272368, 177945, 139387, 329131, 329149, 90667, 298027, 272384,
    329156, 190677, 189470, 327205, 95424, 272262, 329171, 217656, 88007, 250654, 111766, 199429,
    180540, 219300, 275700]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [40, 22261, 9102, 35271, 34174, 134125, 83075, 9214, 98421, 27598, 22686, 31017, 22853, 246959,
    35499, 119883, 152876, 214849, 38326, 31116, 50709, 117853, 50782, 181311, 23454, 27552, 9664,
    215066, 144828, 63211, 164299, 41370, 76152, 257847, 85562, 248693, 314610, 185213, 89322,
    51169, 10285, 145520, 109657, 114189, 238160, 86397, 29045, 285150, 215555, 42583, 22919,
    120245, 127565, 35614, 127448, 31343, 1274, 133700, 101005, 120771, 131747, 152754, 316996,
    222291, 105986, 258743, 31921, 271169, 12581, 128390, 203348, 225039, 210219, 42554, 155348,
    43014, 202646, 329185, 233049, 327608, 115812, 276573, 329131, 309755, 44117, 116192, 160060,
    190723, 45367, 319769, 219300, 85229, 275700]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [40, 9102, 246890, 34174, 134115, 117, 164265, 9154, 98421, 63111, 22686, 63211, 99633, 119860,
    52768, 119887, 38334, 50709, 127233, 152876, 23454, 50857, 9634, 181377, 117853, 22853,
    181311, 27552, 27660, 136157, 9664, 91601, 249204, 257847, 41128, 185212, 41370, 109689,
    89352, 85562, 183847, 214879, 127565, 155271, 10235, 252578, 720, 166047, 195325, 29045,
    38701, 105453, 996, 91766, 31343, 1274, 10285, 55402, 64786, 196192, 92601, 133700, 2396,
    261485, 143281, 137457, 152754, 166737, 121445, 316996, 111605, 25403, 222291, 215738, 258743,
    31921, 12581, 153629, 112700, 253186, 238125, 203348, 215555, 210219, 42583, 236788, 133837,
    181642, 43083, 326573, 319181, 160060, 317617, 184027, 190677, 289085, 329110, 306993, 246260,
    21002, 319769, 47552, 327047, 219300, 85229, 231156, 293261]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [22261, 52905, 27451, 34174, 37556, 50709, 80336, 83075, 219438, 22565, 63149, 251, 50815,
    119961, 40869, 9214, 54571, 63240, 54956, 246959, 100666, 38381, 31116, 33547, 63211, 63363,
    214849, 104096, 22853, 119883, 86274, 9435, 31418, 55027, 235952, 28020, 27936, 50978, 154019,
    270113, 86825, 131651, 170191, 29915, 55223, 22868, 144828, 214427, 296427, 127135, 50782,
    76065, 23436, 23454, 719, 170344, 248693, 29871, 380, 36123, 287246, 303614, 215066, 55358,
    10529, 22919, 51651, 80744, 252657, 127448, 120245, 225847, 22880, 99623, 1444, 10285, 109894,
    164688, 185213, 55606, 63930, 76360, 23873, 55682, 31343, 37944, 111140, 145520, 82229,
    127361, 144470, 215609, 114189, 159380, 119077, 34363, 171102, 99733, 85609, 127500, 104882,
    161826, 77163, 25076, 51297, 104940, 98525, 104971, 1027, 164710, 1236, 89566, 111133, 51169,
    64187, 23921, 104409, 88954, 86984, 181479, 164801, 261469, 184146, 226257, 215282, 133700,
    170579, 41453, 14204, 281762, 165451, 121477, 190235, 240344, 121181, 143160, 11945, 127840,
    243364, 200331, 92975, 290870, 222425, 112457, 87532, 128390, 260895, 112767, 232758, 265401,
    123152, 173940, 28659, 84364, 192063, 243742, 24887, 219914, 48444, 28708, 127565, 260733,
    76330, 56163, 63997, 112077, 64166, 104571, 188688, 89711, 238160, 89623, 170420, 219753,
    225056, 261803, 200219, 89657, 56257, 65298, 262140, 183066, 247098, 247336, 120662, 289149,
    260861, 131747, 83657, 200201, 98699, 128133, 11284, 81280, 86404, 251751, 220139, 53423,
    138042, 247169, 159228, 105986, 249304, 290992, 240835, 31921, 210170, 31944, 163594, 300143,
    112649, 66906, 32385, 262555, 171354, 24610, 225039, 215869, 67992, 43548, 13578, 261308,
    83979, 132501, 39069, 175603, 215594, 275311, 90322, 93274, 36469, 87654, 191769, 288977,
    221619, 177663, 225189, 285243, 106720, 105800, 24153, 87673, 145737, 81613, 25937, 220365,
    43014, 48997, 291082, 15617, 115694, 329185, 203964, 327608, 329210, 257122, 210956, 183940,
    329131, 87810, 209444, 44117, 329149, 220486, 267949, 298027, 269999, 301983, 160018, 270458,
    17309, 140298, 123698, 329217, 282601, 71694, 298371, 272713, 285950, 212751, 88007, 327837,
    110807, 299112, 33300, 250654, 110880, 223484, 272163, 119482, 262939, 135935, 277905, 109175,
    29740, 142862, 201288, 219300, 231156, 275700]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [102202, 35271, 49463, 27598, 54867, 40268, 30944, 230850, 100777, 9325, 35499, 111527, 91489,
    9523, 91413, 88732, 31170, 98448, 83323, 48328, 23006, 127171, 146851, 232094, 114050, 34887,
    84058, 243062, 41257, 137249, 302226, 33633, 55096, 184584, 1184, 243047, 136594, 57452,
    234864, 80559, 112246, 49656, 117997, 1312, 32221, 309691, 1832, 101005, 136716, 236882,
    138401, 39359, 13564, 138250, 42537, 224983, 175677, 156404, 171628, 156488, 303869, 69125,
    265451, 285581, 178272, 272384, 81776, 328333, 328348, 199359, 182785, 111766, 281248, 281396]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [102202, 49463, 40886, 27598, 54867, 30944, 230850, 100777, 129932, 27661, 9325, 127035, 119915,
    242695, 302011, 91413, 34225, 88732, 31170, 54899, 83323, 38311, 48328, 119532, 232094,
    296674, 114050, 1400, 10121, 243062, 76137, 41257, 188663, 211741, 34887, 55096, 86798,
    127349, 1184, 251651, 64228, 258654, 130521, 256937, 76760, 80559, 112246, 136211, 48385,
    37903, 34267, 76346, 55811, 88681, 265343, 51336, 57860, 236882, 138401, 57969, 135110,
    284198, 283035, 92983, 226872, 138250, 68022, 170484, 43659, 171628, 32557, 303869, 326584,
    69125, 285581, 270384, 81776, 298124, 153826, 190608, 61997, 111766, 210575, 262527, 196132,
    278512, 281396]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [102202, 31017, 40886, 30944, 134125, 27598, 40268, 54867, 230850, 100777, 27661, 127035, 9325,
    35499, 129419, 98448, 9523, 54899, 232511, 129932, 152977, 34887, 83323, 38311, 206985, 48263,
    88732, 296674, 152876, 243062, 85562, 211741, 302226, 232094, 164299, 55096, 54532, 28379,
    131766, 1072, 1184, 251651, 41270, 188663, 265343, 136234, 234945, 86798, 234864, 2143, 51688,
    89322, 136211, 152016, 156548, 219957, 1832, 120766, 29045, 13100, 215744, 185952, 202675,
    138248, 106257, 42537, 224983, 32478, 68272, 170484, 275361, 32557, 202636, 24234, 93484,
    49010, 233049, 285581, 270384, 203476, 153826, 61997, 239635, 260258, 210575, 262527, 256126]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [40, 22372, 134125, 31017, 27598, 35499, 38326, 214696, 98448, 40268, 232511, 129932, 173243,
    27550, 83323, 127171, 48328, 164299, 54532, 48263, 88732, 55096, 28379, 85562, 232094, 152876,
    230824, 232543, 1636, 1072, 41257, 234864, 2143, 89322, 28033, 131764, 1274, 265343, 1832,
    101005, 29045, 136234, 316996, 13100, 258743, 215744, 185952, 226872, 138248, 106257, 68022,
    224983, 59092, 93484, 233049, 265451, 329246, 157231, 190608, 45367, 289508, 328348, 61997,
    187935, 199359, 182785, 47491, 209955, 27358]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [40, 22261, 52905, 27450, 34174, 40268, 214790, 134125, 80336, 144235, 83075, 9214, 50709,
    219438, 119883, 100666, 27660, 255, 119963, 27598, 214849, 38326, 35499, 104096, 232511,
    48263, 22853, 98448, 38381, 31116, 86274, 9435, 54956, 83323, 55096, 29915, 33547, 206985,
    55223, 152876, 9634, 27550, 144828, 214427, 230824, 232094, 173243, 23454, 127135, 104346,
    85562, 109657, 23436, 50782, 41270, 29867, 248693, 55381, 164299, 215066, 263209, 99937,
    54532, 252657, 99623, 720, 22919, 120245, 234864, 185213, 89322, 41104, 28379, 1072, 51169,
    10285, 114189, 77163, 159327, 1636, 36123, 225847, 28033, 1242, 1444, 89566, 31343, 64166,
    23283, 145520, 144470, 160550, 34363, 184146, 215282, 28879, 165445, 143160, 112203, 42379,
    11965, 252766, 215738, 306164, 290870, 234945, 177346, 128390, 260893, 224983, 41840, 166640,
    219914, 48444, 51651, 2143, 51688, 25076, 80761, 51297, 104953, 155293, 41370, 100913, 91045,
    131764, 37944, 1274, 152016, 170499, 64035, 219578, 104409, 265343, 238160, 23754, 89623,
    219957, 219753, 183029, 225056, 226257, 1832, 133700, 39162, 131152, 281762, 195325, 247098,
    297630, 131747, 176488, 41711, 200201, 29045, 136234, 11284, 81280, 240344, 215354, 175700,
    11945, 220139, 315121, 13100, 101241, 243364, 53423, 258743, 66661, 215744, 185952, 290992,
    89004, 31921, 93005, 12581, 106042, 226872, 112457, 112649, 32385, 238125, 202675, 138248,
    106257, 225025, 68022, 15545, 220365, 59092, 48997, 93484, 68908, 285271, 233049, 69276,
    287487, 183946, 329246, 270384, 269999, 291440, 107665, 45209, 26333, 210024, 45367, 289508,
    233727, 282601, 71694, 61997, 187935, 126129, 47491, 169522, 262527, 108617, 135935, 27358,
    219300, 175284, 275700]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [22372, 9102, 37269, 37556, 27552, 214696, 246959, 22686, 48330, 235952, 380, 117853, 50815,
    146683, 41257, 189922, 85609, 136716, 265401, 237938, 65178, 200219, 53271, 171102, 144330,
    56799, 99733, 138042, 105986, 67992, 132467, 14733, 161109, 115812, 227824, 167708, 329261,
    107787, 209955]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [37556, 34887, 48163, 63314, 127035, 235952, 246959, 100721, 9325, 129419, 380, 80437, 23921,
    189922, 324461, 265401, 50801, 136211, 76330, 188688, 243091, 156548, 238281, 200219, 171102,
    85609, 127840, 138042, 14227, 15192, 105996, 240835, 127857, 205708, 171354, 24234, 203964,
    87810, 16162, 239635, 119482, 131037, 256126]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [22372, 9102, 34887, 27552, 48163, 31570, 63314, 91410, 22515, 100721, 246959, 54859, 9325,
    235952, 120257, 80437, 54035, 136716, 265401, 171007, 64634, 63824, 76538, 156548, 237938,
    200219, 189922, 171102, 272899, 12540, 14227, 25448, 15192, 105996, 127857, 205708, 110029,
    132467, 14733, 32090, 24234, 203964, 16162, 271517, 123745, 131037, 229894]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [22372, 9102, 37269, 37556, 98421, 63111, 27552, 91410, 48163, 63314, 22515, 22686, 100721,
    209078, 48330, 380, 52782, 117853, 54859, 109689, 257847, 136716, 50801, 111266, 28365, 41257,
    76538, 237938, 102876, 42365, 12540, 14227, 138487, 132467, 191715, 14733, 32090, 24234,
    262738, 161109, 167708, 329261, 209955]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [40, 246890, 9102, 75403, 37269, 63111, 40268, 214790, 22372, 27598, 22686, 37556, 134125,
    27660, 9180, 33547, 35499, 164265, 209078, 63211, 50709, 9355, 48263, 86274, 158887, 38334,
    50857, 119883, 98421, 27552, 75566, 232094, 75672, 232511, 380, 75617, 89218, 99633, 98448,
    9664, 9634, 230824, 129892, 22853, 31031, 183242, 27896, 173094, 23454, 111266, 146683, 55402,
    117853, 181311, 215066, 48330, 720, 164299, 185056, 234864, 257847, 85562, 109657, 76538,
    89322, 136922, 235494, 196727, 91601, 54532, 225847, 104437, 127565, 109689, 996, 10001,
    120539, 41104, 28379, 48456, 41370, 131764, 1274, 55650, 41204, 10285, 23264, 23283, 114189,
    249448, 297630, 165347, 146965, 190103, 102876, 42583, 181642, 36123, 51297, 155271, 28405,
    35614, 215153, 31343, 215103, 23473, 237109, 34929, 160550, 219712, 219753, 183029, 237938,
    1832, 173723, 154274, 99733, 87070, 41711, 29045, 173782, 136234, 136716, 215738, 131414,
    203348, 191715, 37446, 87673, 220355, 224483, 115629, 30308, 120245, 164688, 252657, 101392,
    120561, 55606, 56163, 219933, 104571, 41257, 64786, 176439, 28814, 64858, 35724, 133700,
    207215, 128009, 137689, 152754, 127502, 57062, 316996, 247461, 226394, 235790, 101241, 197886,
    25403, 222291, 25432, 258743, 66661, 67665, 31921, 183282, 271169, 12581, 115129, 232630,
    226872, 106060, 163331, 4404, 3631, 243591, 148281, 256327, 102766, 143236, 232906, 253186,
    238125, 83891, 260893, 58941, 210219, 132467, 68022, 93929, 102268, 43553, 4791, 153642,
    163657, 262738, 285271, 161109, 111702, 69239, 115812, 69276, 265451, 192657, 44190, 227824,
    167708, 270009, 149383, 160060, 270458, 317617, 240584, 235260, 190723, 71075, 329261, 82864,
    186956, 182346, 270613, 45198, 326695, 270665, 123738, 289508, 295597, 233727, 270688, 311757,
    72401, 329267, 329293, 321572, 236435, 187935, 126129, 151156, 239726, 297501, 270860, 318078,
    118748, 20937, 21002, 329305, 319769, 209955, 47566, 270896, 202095, 129132, 329323, 318184,
    219300, 85229, 219366]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [75379, 27451, 49463, 61, 153141, 29915, 214879, 221463, 158874, 50815, 91624, 23930, 172808,
    214897, 28708, 40343, 136157, 37202, 33615, 145520, 209181, 1930, 166737, 226921, 185212,
    23255, 64174, 235670, 55901, 248717, 120287, 196192, 102606, 166047, 12301, 261485, 137457,
    176488, 65481, 215532, 242303, 207450, 147899, 32357, 105453, 202728, 294748, 57585, 48997,
    241693, 319181, 102006, 289735, 60099, 33300, 188300, 102315, 195148]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [22261, 52905, 27451, 9214, 83075, 34174, 172808, 54956, 144828, 50782, 158874, 80336, 50815,
    214849, 22919, 114106, 84089, 55381, 235952, 28708, 185213, 34321, 248693, 238160, 102606,
    253397, 166819, 83323, 80761, 37944, 145520, 28879, 176488, 85609, 200201, 211341, 128390,
    148058, 166863, 57585, 192509, 216277, 177784, 220586, 33300, 310985, 316032]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [22261, 52905, 27450, 9214, 91410, 83075, 222114, 54859, 221463, 172808, 34174, 144828, 164439,
    153141, 50782, 54956, 22515, 80336, 187, 214849, 55381, 49599, 215046, 23930, 34325, 83586,
    238160, 101319, 148058, 99937, 80761, 40453, 37944, 64035, 145520, 263209, 196192, 155718,
    166047, 28879, 98548, 91005, 1930, 176488, 65379, 109809, 29110, 306164, 138487, 185978,
    202728, 24189, 203720, 319181, 216277, 318270, 220586, 274544, 210024]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [75379, 22261, 27450, 91410, 153141, 119840, 37847, 214944, 221463, 61, 158874, 55381, 22515,
    54859, 172808, 146643, 91528, 40343, 37202, 33615, 145520, 34325, 203720, 52934, 75696,
    120582, 23375, 23255, 38752, 64035, 248717, 76828, 196192, 12301, 209181, 83657, 262212,
    188704, 109809, 242303, 25465, 138487, 202728, 113913, 24189, 241693, 319181, 216277, 274544,
    289735, 60099, 33300]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [75379, 40, 50206, 9102, 63111, 37556, 9154, 117, 54829, 54833, 82066, 22415, 63149, 119840,
    75566, 22686, 54895, 127268, 235663, 31055, 221452, 127034, 255, 22704, 27923, 158926, 214897,
    85826, 99633, 54936, 89204, 158874, 214879, 232511, 80257, 34840, 136157, 27552, 40331, 54923,
    29871, 48312, 113820, 50857, 226, 28101, 40956, 63726, 9657, 279726, 38334, 120026, 234821,
    236761, 153551, 109601, 104205, 37202, 86645, 63459, 453, 31424, 120005, 33615, 80449, 9969,
    181311, 83248, 224310, 41370, 100822, 237277, 164587, 38440, 64348, 120561, 35629, 40343,
    112017, 28747, 215089, 37939, 23473, 241044, 103965, 31510, 215107, 104437, 206940, 703,
    272806, 185212, 91766, 31343, 173072, 32175, 55983, 155271, 37607, 104496, 10001, 10184,
    175465, 136922, 266926, 41204, 91807, 120287, 28379, 164659, 55780, 131764, 23255, 164710,
    2146, 248717, 28753, 1586, 996, 155250, 252657, 28399, 103907, 101392, 222018, 152016, 53985,
    23375, 10458, 219935, 64174, 56017, 235670, 89535, 1072, 64786, 219755, 89482, 92601, 154231,
    127631, 92709, 51869, 121521, 11914, 250808, 25423, 92275, 58781, 207450, 147893, 93719, 4518,
    105339, 148268, 102766, 271186, 112717, 223455, 12692, 68755, 66280, 10986, 88954, 160550,
    271274, 82558, 196192, 137954, 210620, 251127, 117906, 185884, 173360, 173723, 166047, 100995,
    2396, 102860, 53316, 120942, 215326, 155746, 209181, 166737, 162518, 147126, 30404, 99733,
    76728, 215532, 57075, 147336, 121108, 76979, 109855, 133669, 235005, 236890, 53423, 13125,
    25432, 105978, 122070, 93694, 271169, 105257, 14400, 66783, 196829, 207163, 272915, 3631,
    128316, 92357, 93750, 243591, 113862, 93778, 105453, 2860, 148134, 78439, 136283, 4707,
    159271, 114678, 148150, 115361, 89811, 3010, 161805, 106469, 170468, 24737, 13972, 130128,
    15572, 67568, 106862, 56158, 34943, 165138, 28795, 117981, 98821, 12989, 39162, 236858, 35945,
    146965, 41633, 190103, 272899, 164919, 236581, 286881, 200317, 121379, 173420, 134186, 39239,
    29014, 219813, 162649, 51802, 12380, 131112, 86086, 183606, 184229, 136716, 201642, 205673,
    213786, 278022, 109861, 284333, 237120, 43359, 66115, 242143, 273004, 112700, 135283, 68772,
    131550, 110245, 207492, 253299, 303783, 257644, 111325, 4082, 302627, 232943, 127912, 166456,
    195379, 263420, 122545, 236788, 32090, 4765, 84394, 133837, 89886, 30551, 24946, 67494,
    224899, 251178, 30308, 88578, 43083, 86984, 210097, 89504, 131803, 290465, 166084, 83788,
    225764, 197908, 120996, 183588, 31905, 224416, 57025, 40390, 224435, 30453, 230870, 39337,
    122000, 11997, 222291, 203879, 144719, 147914, 92374, 122454, 14806, 166442, 105610, 118372,
    52086, 294866, 293986, 114764, 171713, 103000, 202744, 4847, 224493, 159655, 26013, 243943,
    94302, 329335, 319181, 154491, 161109, 291147, 162784, 207586, 100109, 252394, 328694, 329345,
    4851, 177823, 251895, 161942, 329368, 262787, 139284, 251234, 267275, 116408, 312126, 273109,
    273120, 192871, 116494, 329390, 5530, 171902, 116636, 227463, 5647, 107489, 313411, 280230,
    167743, 273398, 273417, 329393, 26164, 273427, 329416, 160060, 5864, 44746, 103921, 247825,
    5918, 311842, 254059, 99272, 189352, 94904, 329437, 59159, 123330, 329442, 217038, 268083,
    268096, 183398, 289380, 123464, 135454, 268171, 251333, 59524, 259432, 268251, 329467, 123607,
    270613, 329472, 329502, 302792, 123847, 167866, 329512, 157662, 273612, 273616, 306664,
    298283, 167929, 259563, 7240, 212642, 223038, 214545, 71989, 329521]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [26467, 45712, 133888, 289700, 60052, 7543, 245169, 329549, 261359, 84912, 153510, 262478,
    268729, 300199, 301185, 321572, 271846, 271865, 273878, 183438, 179262, 187455, 60429, 248195,
    233992, 60495, 320428, 60500, 104067, 273932, 187548, 158315, 248248, 204874, 259910, 179461,
    273961, 329566, 273993, 311837, 329568, 302974, 274032, 274061, 239323, 280740, 125336,
    218106, 274111, 298859, 292286, 213086, 218169, 239515, 239526, 329587, 150807, 329613,
    329622, 317859, 218198, 174854, 274127, 81964, 213113, 229144, 53788, 300042, 199243, 274224,
    299063, 191083, 187935, 329635, 20291, 329650, 107829, 141921, 199266, 328207, 235385, 107894,
    318014, 326932, 199386, 33300, 306993, 296168, 188125, 188173, 246302, 329664, 274294, 274313,
    237552, 328488, 250664, 205420, 203095, 241567, 21000, 180636, 274368, 329692, 40131, 301518,
    74704, 288839, 307191, 108875, 274405, 237071, 129203, 232357, 108934, 329702, 194869, 329716,
    75173, 98188, 202152, 33464, 85229, 142891, 248654, 278460, 136072, 329735, 98295, 85264,
    310510, 246879, 219366, 256219, 272250]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [54772, 40776, 63089, 61, 27451, 49465, 22853, 232092, 27660, 102349, 31031, 22372, 50705,
    158858, 48199, 37269, 50902, 22439, 75696, 103376, 127233, 34787, 164300, 119979, 22423, 9359,
    23006, 80336, 169, 226089, 164265, 219456, 75782, 52768, 229962, 99564, 127152, 31016, 158887,
    35499, 143059, 98467, 55027, 153559, 10720, 117853, 49554, 31060, 9913, 127572, 202554, 35696,
    248690, 355, 232568, 31357, 80446, 37336, 80962, 34457, 321721, 134156, 1177, 23456, 10886,
    64057, 230654, 176804, 138401, 147505, 234935, 223653, 56119, 77173, 63914, 63768, 48458,
    76231, 247062, 10222, 252578, 23131, 76647, 54004, 221463, 144691, 275317, 88973, 243218,
    196998, 34348, 65775, 12286, 170657, 83657, 102876, 232038, 83508, 105056, 92827, 131998,
    105961, 231751, 226788, 135150, 15267, 25601, 210187, 138560, 113913, 77796, 135367, 12955,
    77124, 54638, 1552, 234847, 130299, 55748, 1061, 64193, 143106, 10235, 82361, 170382, 111140,
    23393, 236598, 219712, 156033, 51362, 2203, 89723, 1832, 53282, 236841, 161612, 191616,
    329753, 12301, 166720, 11630, 43123, 252420, 92133, 65417, 215487, 11643, 121357, 219778,
    28942, 152100, 155590, 87229, 29053, 235765, 121519, 57148, 28565, 220139, 36006, 302607,
    198221, 251072, 197012, 209284, 94177, 226604, 78377, 90361, 68842, 78761, 15134, 127921,
    177487, 14096, 203715, 40573, 247666, 329765, 68912, 241693, 160741, 99105, 88593, 154464,
    326584, 91182, 257944, 227109, 84422, 274531, 177858, 78933, 163159, 115902, 17188, 329788,
    309448, 184027, 190677, 266196, 71278, 267072, 274819, 157469, 71485, 291997, 46133, 298556,
    150318, 124439, 72533, 304421, 326786, 194049, 327447, 236657, 277663, 269424, 107818, 141954,
    239726, 188027, 97561, 27367, 52511, 175388, 275056]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [22297, 82023, 246884, 52905, 261381, 246899, 22364, 230800, 9139, 27593, 89, 33633, 86771,
    126984, 129887, 31077, 120458, 22344, 114050, 83092, 91413, 235643, 85869, 275103, 176886,
    326500, 302554, 181426, 2113, 51916, 223676, 140061, 102006]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [246884, 52905, 261381, 22814, 246899, 98421, 232002, 54571, 33633, 102363, 89, 22826, 34178,
    203532, 27499, 91413, 98452, 185056, 114050, 50736, 49482, 75815, 380, 28405, 215153, 76632,
    237733, 152775, 111661, 184584, 51297, 326500, 207233, 249077, 56882, 2113, 80719, 252918,
    176886, 147595, 232720, 191360, 327524, 276291, 102006, 237181, 141991]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [88356, 40268, 22814, 22364, 9139, 98421, 27499, 102363, 242776, 380, 66, 127058, 40827, 49482,
    22613, 226012, 185056, 91, 98448, 89218, 23873, 246973, 55726, 51297, 28405, 165243, 318891,
    34178, 28365, 221777, 64365, 235494, 240200, 226298, 326500, 92734, 252727, 176527, 4404,
    223676, 191360, 106150, 131414, 81557, 87673, 226970, 294748, 49955, 165936, 247236, 32631,
    327526, 319185, 321671, 102006, 229305, 315946]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [88356, 82023, 40268, 9139, 22364, 230800, 134801, 226012, 214944, 258492, 219517, 127058,
    40827, 33633, 163423, 242776, 203532, 22583, 98452, 120458, 89218, 55334, 22613, 89, 130259,
    170260, 54396, 37874, 56201, 160537, 1479, 34178, 83306, 80409, 55726, 1088, 164556, 240200,
    251590, 165243, 215424, 92734, 65545, 53380, 252727, 152775, 161678, 25465, 89675, 4404,
    223676, 43366, 191360, 24977, 165936, 321671, 44705, 44845, 329800, 229305, 315946, 169877]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [54772, 88356, 52905, 63089, 27451, 40268, 49465, 27499, 98421, 22814, 22423, 164265, 232092,
    34178, 127233, 102363, 22372, 119979, 219456, 89218, 50736, 37269, 31031, 55027, 380, 23006,
    103376, 98446, 246973, 257556, 98448, 226012, 66, 243005, 91594, 185056, 28460, 75672, 86274,
    117853, 37227, 10886, 28708, 81054, 80446, 51297, 130299, 63914, 48456, 98533, 103473, 28033,
    80431, 23873, 1177, 202554, 56681, 101224, 54638, 38589, 321721, 64146, 55915, 22880, 31305,
    28405, 10222, 111140, 156024, 196998, 98795, 160617, 80849, 121431, 166293, 318891, 118177,
    211029, 223653, 138176, 3717, 138560, 210910, 283064, 127963, 40573, 12955, 164688, 41104,
    76231, 215153, 247062, 143106, 82361, 41257, 262536, 309691, 224326, 1832, 12286, 170657,
    143281, 171198, 102876, 42232, 77423, 80930, 220139, 121206, 25403, 186151, 111661, 226742,
    105961, 92936, 80719, 176527, 14388, 210187, 103615, 82647, 191360, 235793, 131414, 87673,
    303869, 15134, 294748, 148226, 49955, 82470, 135367, 131874, 128668, 262738, 275865, 291127,
    326584, 91182, 257946, 84422, 156916, 274531, 186339, 329823, 329832, 329030, 211599, 49143,
    79120, 90731, 276726, 184027, 190677, 102006, 274819, 141954, 239726, 142046, 270860, 276073,
    327002, 329848, 329859, 205891, 27358, 221377, 277989, 49449, 327910]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [246884, 61, 158858, 49482, 262, 55334, 54571, 80336, 27660, 31016, 9556, 91413, 248690, 22826,
    75696, 75782, 221463, 37336, 164300, 237733, 49554, 50705, 114050, 52768, 56662, 231768,
    113913, 113057, 99564, 184584, 41091, 34457, 134156, 223591, 252578, 76632, 720, 230654,
    88973, 219712, 11143, 12088, 83657, 43123, 42264, 57148, 258563, 48563, 104882, 25601, 235077,
    226604, 177341, 71383, 188027, 141991, 231357, 292751, 329876, 63082]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [246884, 29915, 40789, 262, 91489, 49482, 75815, 54571, 75585, 91413, 22619, 9556, 91624, 50705,
    75782, 168, 114050, 35829, 164555, 251513, 219500, 164760, 84058, 184876, 153738, 300118,
    49554, 231768, 92405, 53523, 113057, 184584, 1134, 251608, 221777, 76613, 223591, 252578,
    1297, 1312, 185166, 230654, 219712, 12088, 220005, 43123, 42264, 112409, 56662, 226986, 58094,
    128266, 176872, 105439, 68471, 162438, 211458, 156819, 327205, 71383, 329898, 296598, 180285,
    141991, 288566, 206718, 63082]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [40776, 246884, 61, 75571, 262, 22853, 9355, 80336, 27660, 52934, 52768, 50709, 22613, 221463,
    158887, 84089, 219500, 215142, 10285, 215186, 85562, 153732, 164760, 34457, 1134, 221777,
    76613, 223591, 1274, 53037, 55901, 252578, 720, 185166, 219712, 327380, 247118, 83657, 29053,
    121445, 128266, 4404, 92413, 105439, 211074, 202258, 241693, 319185, 220617, 71383, 74010,
    141991, 206718, 63082]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [40776, 61, 22853, 80336, 9359, 27660, 242776, 52934, 75782, 50705, 52768, 31016, 75696, 22613,
    257055, 211016, 221463, 37336, 164300, 170382, 49554, 355, 219500, 34457, 53037, 23930,
    252578, 88973, 113057, 1134, 221777, 134156, 76613, 170304, 104571, 1312, 54004, 64365,
    185166, 230654, 219712, 165243, 12088, 327380, 83657, 11630, 29053, 42264, 252727, 25601,
    4404, 92405, 106150, 105439, 211074, 113913, 34594, 241693, 32631, 327526, 319185, 321671,
    78933, 266417, 163159, 326642, 71383, 296598, 319080, 188027, 97561, 275056]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [54774, 88356, 40776, 40268, 61, 75403, 232094, 22853, 98421, 22814, 27660, 153141, 232485,
    50709, 34178, 27499, 22372, 127058, 102363, 158887, 242776, 219456, 75617, 75571, 380, 37269,
    9359, 37847, 22613, 66, 52934, 164265, 75672, 89218, 82213, 185056, 40827, 214944, 22515,
    31031, 257055, 261766, 219500, 117853, 49558, 75696, 64365, 221463, 98448, 720, 163423, 85562,
    80431, 247062, 215186, 185166, 80446, 34457, 28365, 55726, 221777, 1274, 55901, 252578,
    234895, 214016, 76538, 234921, 234864, 225847, 321721, 51297, 251608, 98591, 55606, 28405,
    215153, 82361, 237109, 53037, 23930, 41257, 76828, 1312, 153732, 219712, 196998, 165243,
    12301, 92734, 83657, 267417, 56808, 258743, 118177, 156137, 223676, 211074, 131874, 164688,
    38589, 41104, 64146, 127404, 130299, 1134, 22880, 31305, 48456, 64021, 76613, 104571, 23283,
    219731, 77236, 98795, 183029, 173355, 87183, 215424, 162393, 289148, 166720, 137457, 102876,
    147264, 29053, 121445, 136234, 53380, 242303, 236251, 24065, 29110, 175723, 318891, 25465,
    138474, 115129, 211029, 4404, 235077, 155957, 51961, 148281, 92413, 106150, 131414, 78377,
    77589, 87673, 202728, 113913, 49955, 128668, 276469, 262738, 34594, 241693, 32631, 139018,
    91182, 257946, 319185, 244042, 267676, 321671, 78933, 190414, 256523, 326642, 319218, 295512,
    71075, 274614, 186956, 292050, 329293, 104062, 191057, 180204, 315946, 239726, 74010, 142046,
    221749, 231156]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [27451, 22423, 49465, 50736, 119979, 40802, 35499, 75782, 28708, 31016, 103376, 10886, 23006,
    38941, 22364, 243005, 82334, 23873, 10223, 111140, 105439, 40573, 355, 51706, 63914, 30187,
    170382, 262536, 54012, 184886, 127607, 12088, 11630, 114368, 232694, 111661, 226921, 12955,
    326584, 216274, 227109, 156916, 274819, 229307, 275711, 275056]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [246890, 27451, 22423, 164273, 257556, 49465, 50736, 40802, 28708, 215142, 85434, 262, 119979,
    23873, 10222, 111140, 23264, 173094, 181642, 63914, 120424, 10285, 262536, 230655, 41543,
    155577, 215738, 111661, 66661, 226921, 105439, 58381, 303869, 94070, 143424, 57585, 12955,
    285271, 220617, 293261, 321778]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [9116, 246890, 214790, 164299, 22477, 91410, 35499, 9180, 22364, 129892, 215142, 55381, 50736,
    22625, 63211, 23873, 173094, 41711, 13223, 138487, 31921, 232630, 181642, 209078, 82334,
    120424, 38752, 10285, 23264, 230655, 28814, 109809, 166272, 232694, 220175, 215738, 111661,
    66661, 32148, 285271, 149383, 220617, 217823, 228678, 229307, 126129, 62068, 318184, 321778]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [22477, 214790, 22423, 22625, 49465, 119979, 35499, 40802, 22364, 163060, 38941, 164556, 209078,
    103376, 27758, 91668, 137269, 2287, 138487, 143424, 40573, 181642, 75585, 359, 82334, 51706,
    63914, 134156, 30187, 117878, 170382, 54012, 184886, 127607, 226298, 28814, 42079, 241649,
    41543, 11630, 234978, 114368, 114250, 242285, 109809, 166272, 202527, 232694, 66603, 66661,
    39468, 226921, 284583, 12954, 285271, 239052, 229307, 73929, 62157, 321778, 275711]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [88356, 82023, 40776, 40268, 61, 49465, 22364, 34178, 9139, 164265, 219450, 102349, 40802,
    232094, 27660, 37269, 232485, 50709, 48254, 40848, 153141, 98421, 22515, 9359, 230843, 127058,
    22625, 22423, 31016, 242776, 119979, 380, 66, 40827, 35499, 86269, 22613, 160904, 197261,
    184817, 158887, 103376, 163066, 226021, 183140, 185056, 224026, 214944, 52768, 22853, 169,
    75696, 219500, 98452, 88430, 75782, 89218, 127607, 117853, 49558, 27758, 9913, 163423, 85556,
    83363, 109565, 359, 221777, 41257, 76828, 64365, 219693, 185166, 129982, 80446, 34457, 56119,
    321721, 55748, 134156, 1274, 10223, 53037, 252578, 720, 164556, 230654, 226112, 183029, 12301,
    164688, 64146, 251608, 48456, 1177, 63970, 30187, 237109, 170382, 38941, 23930, 54012, 236598,
    127377, 214016, 184886, 184146, 215424, 12286, 92734, 83657, 92827, 114368, 43235, 232694,
    32325, 223676, 94177, 191360, 211074, 253267, 138270, 128513, 145583, 13744, 34872, 297672,
    12955, 55726, 64284, 25076, 51706, 63914, 127418, 28405, 143106, 82361, 117878, 55901, 86359,
    177195, 219731, 51362, 23757, 89723, 98795, 165243, 237938, 173355, 2291, 42079, 266408,
    65775, 154284, 102876, 11630, 234978, 87229, 29053, 232022, 42264, 316378, 42294, 33945,
    114250, 242285, 53380, 252727, 25403, 87470, 92834, 175723, 317117, 58729, 25465, 89675,
    163143, 176527, 25601, 4404, 39468, 78377, 177341, 177620, 121751, 177016, 78464, 209367,
    88548, 112850, 224217, 249326, 224383, 138974, 200790, 137882, 118137, 202728, 293281, 113913,
    226970, 68439, 276446, 102549, 77071, 77840, 165936, 40573, 247236, 321671, 78933, 321986,
    190414, 163735, 69559, 52234, 84516, 5575, 329919, 319218, 184027, 274819, 71485, 276913,
    324499, 274956, 182419, 317137, 17970, 60167, 174658, 229307, 107841, 73929, 315946, 97561,
    202396, 129167, 175388, 275711, 275056]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [54774, 230800, 22477, 27451, 143059, 91, 31031, 164300, 100667, 203532, 37874, 48199, 33633,
    64057, 22372, 127233, 224949, 23006, 247062, 214616, 275317, 196998, 102786, 131096, 166213,
    200857, 202598, 43366, 94065, 203715, 329800]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [54774, 75403, 27451, 54859, 31031, 164300, 27499, 37874, 80336, 48199, 127233, 22372, 219456,
    28365, 224949, 80409, 51297, 64021, 247062, 266023, 37336, 275317, 196998, 92761, 29110,
    118177, 252894, 43366, 92405, 49955, 17188, 239726]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [54774, 75403, 22477, 54859, 27499, 31031, 82101, 75571, 22372, 28365, 54993, 51297, 64021,
    247062, 77236, 196998, 102786, 2287, 166720, 166213, 166272, 29110, 118177, 138487, 252894,
    184933, 192170, 43366, 226921, 92413, 77589, 82736, 239052, 150260, 239726]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [230800, 75403, 22477, 54859, 82101, 100667, 170260, 48199, 206206, 23147, 28365, 224949,
    317419, 102786, 28484, 166942, 172808, 54993, 64021, 248903, 266023, 127462, 83577, 33683,
    175566, 214616, 275317, 238171, 89956, 2287, 207118, 166213, 200857, 166272, 202598, 138487,
    252894, 58171, 192170, 43366, 226921, 92413, 119775, 256362, 94065, 155986, 24189, 237206,
    139635, 217115, 239052, 329800, 150260, 36951, 277775]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (1,0,3) (0,-1,0) (1,0,1) R02.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (1,0,3) (0,-1,0) (1,0,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo6.R02.NegY

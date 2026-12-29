/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R07Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R07.NegZ
/-- Packed bitset 0 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask0 : Nat := sunMask% [
  "dddffffbffffdfffff999fbfffbfbf9b9fff9fffbfffffffdddffffd9fbfffffffdddg10/bffbfff9fbfdf",
  "ffffbbbfbff99fbfdddfffffffff5f7f7f555f7fffffff5d5f7fffffff575f7f5f5f7ff55f7f5f5f7f5f5f",
  "7fffffff77g16/777f7ffddffffd9f9ffbffbf7fffff191f1f777f7f3b3fbff9ff3f111f1f55ff5ff53f1f",
  "ff1f1f197f3f351f1f773f3fd99fff9bffdf333f3ff9ff9g110/d9f9ffbffbffffffff11f1ff33f3ff91f1",
  "ff9ff7ffffffff57f5ff59f1ff39f1ff57fbff51f1ff33f3ff99f9ffbffdff33f3ff99f9f9d9f9fffffff5",
  "d7f5f111f1ffffffffb3fff1dff3f113f1f575f5ff55fbf1f1f1f117f3g13/99df9f9fff9f3b3f3ff99f9f",
  "9d9f9fbbffbf5d7f5f333f3ff77f7ffb1f1f7bff3f55ff5f555f5ff5ff1f131f1f155f3f3f3f9f733f3f99",
  "bf9f9bff9f733f3fff9f9ffd9f9ffbffbfff7f5ff11f1ffffffffd5f5ff9ff3ff77ffff55f5ff51f1ff33f",
  "1ffffffff73f3ff33f3fffbfbffbff9ff33f3fff9f9fddff9fffffff5dff5f51ffff73ff3f59ff1f59ff3f",
  "51ff1ffffffff5ff1ffbffbf51ff3f75ff5fffff3fd9g10/73ffbff9ff9f9d9fbfffffff7d7fdf999f9ff3",
  "3fbf191f1f5dff7f191f5f555fdff73f3f575fdf155f3f353f5f733f3f9b9f9f9bffdfb73f3ffbbfbfffff",
  "ffbbffff5dffff11ffff33ffff1fffff19fffff1ffff55fffff5ffff53ffff13ffff35fffff3ffff9dffff",
  "9bffff3ffffff9g112/9d9f9fbbffbf5d7f5f199f5f3b3f3f191fff19ff3f199f1ffffffffd1f1f5b1f1f3",
  "b7f3ffd1f1f7b3f3fdddfdf9bffdfbbbfbffbbfbfbd9f9fbbffbf7d7fff351f3fffffffb91f1f39ff3f391",
  "f1ffffffff53f1ff39f1fb9dfbf3f1f1f733f3fb99f9fbbff9ff37ffff99f9g111/9fffffffbfffff5fff1",
  "f1fff3f3fff1f1fffff3fff1f1fff5f5fff1f1fff1f1fff5f3fff1f5fff3f3fffdfffffff9fff3fffffff9",
  "fff9f9ffbffbffffffff35f1ff33f3ff91ffffdff3ff11f1ffffffff59f1ff31f1ff1ff7ff55f5ff33f3ff",
  "9bf9ffffffff77f7ff99f9fdddfdfbbffff5d7f5f111f1f337fbf199f1f19ff3f555f5f755f5fffffff73b",
  "f3f11ff3f351f1fffffff999f9f9bff9ff33f3fffffff9d9fbfbbffff5f7f7f115f3f333f3f991f3ff9fff",
  "f111f3f555f7ff71fbfffffff115f3f751f3fffffffbbbfbf9fffbff33f3ff99fbf9d9f9fbbfffffdffdf9",
  "99f9f333f3f191f9f19ff3fffffff557f5ff51f3f131fff337f3ff73f3fffffffbd9f9fdfffdf333f3ffdd",
  "fdfdddfdfbbffbfffffff77ffffbbffbf19df5f19ff3ffddfbffffffff55f1ff35f1f115f3fbf5f1ffbffb",
  "f99df9f9bff9f337ffff9df9ffddf9fbbffbf5dffdff15f9f337fff3b7fbfffffff555fdfd55fdff55f9f1",
  "3ff9f555fffbddfff737fbf99df9f9bffbf337ffff9df9g111/9fdfbbffbf5d7f5f151f1f333f3f1f9f1f5",
  "dff7f333f3f57ff5ff55f5f133f9f99dfbf351f1f7b7f7fbbbfbf9bff9f777f7ff99fdfbf9fffbbg10/99b",
  "g10/99ffff9ffff9f9g11/bfffdfdfffd9dfffbf9fffffbfff999fff9bffffbbbffff99fff9d9fbfffffff",
  "5d7fff999fbf3b3f3f191f3f3bff7f195f3f5d5ffffd1f3fffffff195f3f3d1f3fffffff99bfff9bffbf7f",
  "7f7ffd9fbf9ddf9fbbffbf5d7f5f119f1fbbbfff191f1f19ff3f113f1f555f5ff5ff1f131f1f115f3f353f",
  "1ffbbfbf99df9fdfffdf333f3ff99f9f9fdf9fbfffbfdfffdf1f1f1fffffff1f1f3f1fff3f1fffffdf5f5f",
  "ff1f9f1f1f1f1f5fff3f1fffffffffdf9f9f9fff9f3f3fbfffdfdfffffffbbg16/333f3ff91f1f19ff3f91",
  "1f1f5d5f5ffd9f9f733f3f315f3f351f1f733f3ff99fff9bff9fb33f3ff99f9f9d9f9ffbffbf5d7f5f111f",
  "1f777f7fffffff99ff3f333f3f555f5ff73f3f373f3f175f3ffd9f9f73bf3f9f9f9fffffff333f3fff9f9f"]

/-- Packed bitset 1 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask1 : Nat := sunMask% [
  "g31/bbfffbg59/bbg10/dfdg11/7ffffdg12/dg15/dfdffffdffff7fffffff5g34/ddffffd9ffffbg10/bg",
  "18/9ffff5d5g10/d3g10/b7ffffdffff7fffffddbfffffffff3bfffff9g113/d9ffffbg11/dg11/d1ffff9",
  "g17/5fffff3bffff5fffffdg11/9bffffbfffff3fffff99fffdfdfffffffffddg22/7fffff5d7g10/d7fff",
  "7g23/ddg17/ddfffbfffffbg11/bg91/9g53/bffffbbg41/9ffffdg11/dfffff5g11/9fffff9fffff9g17/",
  "bfffffbfffff5g11/9g11/bfffffdffffbg11/7f7fffbg11/5f9fffffffff1f5fff7g11/7fffffff7fffbf",
  "ffff7fffff9fbfffffffffbg18/bfffffdffffbfffff3bffff1g12/9fffffdfffffdffff7bfffffbffffbf",
  "fffffbffffddfffffbffff3ffffff9g112/bfbfffffffff7f7fffffffff3fffff3f3fff3fffff3g13/3fff",
  "7fbfffff7fffff7g21/bfffffffbg358/d1ffffdffffff5g11/bffff7bffff5g11/77ffffdbg16/ddfffdd",
  "dg10/dffffbdfffffbffff999fffbbffffddfffffddg10/bbffff9ffffbdg10/9bbffffbfffffbg22/7f7f",
  "ff77fffffbfffffbg11/37fff77ffffffbg28/bbg10/3g23/dffffbdg16/19g10/ddg17/37fffff7ffffff",
  "fffbdbg10/3fffffddfffdddfffbbg16/bbfffff9dfff99fffffdg11/dfffffbg10/bffffffbffff99g18/",
  "dg327/bfdg15/bg12/bfffffbg30/dg22/bffffbbg28/bfffff3fffff7fffff3fffff7g53/7g35/bbffff3",
  "bbfff7fffff337fff77fffff7ffff33bfffffffff77fffffbffffbbg10/33fffffbbfffffdg47/dg17/dg1",
  "7/bg17/dfffffffffbbg23/95fff19ffff9f5g15/7ffffff97g10/37ffff9fffffbg11/9ffffdfdfffffff",
  "ffdd7g29/7fffdddg17/7g15/dg23/"]

/-- Packed bitset 2 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask2 : Nat := sunMask% [
  "g31/bbfffbg59/bbg125/bg35/dg23/bfffffdg23/bfffff9g114/bg29/3g22/7fffff7bffff7g29/7g12/",
  "dg41/7g59/dfffffffffbg11/bg150/bg47/dg11/dfffff5g11/9g11/dg29/5g11/bg11/bfffffdffffbg1",
  "1/7f7fffbg11/5f9fffffffff1f5g15/7g11/bg11/9fbfffffffffbg29/bfffffbfffff3g41/bg11/dg11/",
  "3g583/1ffffdffffff5g11/bffff7bffff7g18/bg141/7f7fff77fffffbfffffbg11/37fff7fffffffbg28",
  "/bbg10/3g46/1g30/37g15/bfbg21/ddg34/ddfffffdg11/dg28/dg349/dg28/bfffffbg30/dg27/bbg34/",
  "3fffff7fffff3fffff7g90/bffff3bbfffffffff33g11/7g16/77g10/bbg10/33fffffbbg89/bg27/bbg23",
  "/d5fff19ffff9f5g15/7g18/77g10/bg11/9g54/dg17/7g15/dg23/"]

/-- Packed bitset 3 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask3 : Nat := sunMask% [
  "g31/bbfffbg59/bbg120/bffffbg36/5g22/b7g17/bg10/bfffffbg144/7g22/7fffff7fffff7g29/7g10/",
  "dfdg41/7g10/dffff7g23/ddg17/ddfffbfffffbg103/9g58/bbg41/9ffffdg11/dfffff5g11/9fffffbff",
  "fff9g29/dg11/9g11/bfffffdffffbg11/7g17/5f9fffffffffdf5g15/7fffffff7fffbfffff7fffffffbf",
  "ffffffffbg35/bfffff3g53/dg11/3g583/1ffffdffffff5g16/7bffff5g12/7ffffdg142/7f7ffff7g11/",
  "bg11/37ffff7g35/bbg10/7g46/7g30/77g15/bfbg21/ddg34/ddfffffdg11/dg378/dg28/bfffffbg30/d",
  "g27/bbg34/3fffff7fffff7g101/7g12/7ffff77fffff7g40/77g124/bbg24/5fff19ffff9f7g15/7fffff",
  "ff7g10/77ffffdfffffbg11/9ffffdfdg41/7ffffddg17/7g39/"]

/-- Packed bitset 4 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask4 : Nat := sunMask% [
  "dg11/dfffffdg11/9f9fff9g13/dfffff9g29/bg11/bfffff9fffdg13/7fffdg13/5fffffffffdfdfffdf5",
  "ffffddfffffdfffdf5g34/ddffffdfffffbffff7fffffd9g17/9g10/ddg12/dfff3b7fffbdffff7fffffd9",
  "g10/7b7ffff9g131/5fffff7fffffd1ffffdg11/57ffff5fffff79ffff57ffffdbg11/bg10/77ffffddfff",
  "dg11/5dffffddg16/7g11/77fffff5ffff7g23/ddg17/dffffbfbfffbfffffff7ffffbg11/b3fff7bffffd",
  "5ffff5f5ffff5ffff3f9ffff5ffffbfbffff3ffff99bffffbffff7f3fffffdfffffbg11/7ffffdg23/77ff",
  "ff57ffff51ffff3bg16/b7g10/bfffff73g10/dg10/ddfffff5ffff7fffffd9ffff59ffffd1g40/d9g17/b",
  "g118/bbffff5dffff5fffff33ffff1fffff19fffff1ffffd5fffff5ffff73ffff53fffffdfffff3ffffddf",
  "ffffbffff7ffffff9g220/bfbfffbg11/7g11/bf9fff3fffffbf5g11/3fffffbfffffdfffffffff7f7fffb",
  "fbg11/7fffff9g155/dg11/9fffff9g11/bg35/bg16/7fffff7ffffff7ffffdfffff57g10/5bffff7bffff",
  "5fffffdfffff77g16/77ffffdbfffddg10/dd7fffd9g10/999ffffbffffd5fffff55g10/3bfff91ffffbdg",
  "10/9fbffffbfffff33g10/dbfffffffff7f7fff73g11/bfffff9fffff15ffff7ffffff9fffffffff71ffff",
  "ffbg10/bbg16/99fffbfbfffbg53/bfffffbfffffffbg11/bg11/bfffffffffddffffbbg10/77ffffbbfff",
  "f19dfff3bfffffddg10/5g10/b37fffbg11/bbg10/737ffff9g10/bfffff7g11/7fffff3f7g11/7g15/3g1",
  "9/7fffbg13/7g225/bfbg15/dbg11/b9ffffbg18/bfffffdfffdbdfffbfbfffffffff9fbffffbfffffbbff",
  "fffffffdg17/dfffff3fffff1f5fff7fffffbf7fffff7fffff7fffffffff9f7g29/7fffffffffbfffffbbf",
  "fff7f7fff73ffffbbffff3b3fff3bffffb3ffff777ffff7g23/bffffbbg10/73bffffbbfff9fffffbg11/d",
  "g11/9fffff9fffffbg13/bfffffffff9fffffbfbfffffffffdg13/bg15/bbg16/b3fffffb5fff19ffff99f",
  "fff5d5ffffdffff7fbfffb15fffffffff737ffff9bffffbg11/99fffdg11/7f7fff5g29/5d5fffff7fff7f",
  "ffff7f5g27/7f7fffffffff"]

/-- Packed bitset 5 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask5 : Nat := sunMask% [
  "g30/bfbfffbg71/dg13/7g33/dfdffffddg11/5g34/dg11/bg29/bg29/b7fffffffff7fffffdbg11/bg149",
  "/d1ffffdg11/dfffff5g11/57ffffdbg22/7fffffddfffdg35/7g18/dffff7g24/dg17/dffffbfbfffbg24",
  "/b3fffffffffd5g35/bg24/dfffffbg58/bbg46/dg11/dfffff7ffff7ffffff9fffffbg47/9g17/bg136/3",
  "fffff3g29/7g23/dg11/7g233/bg23/bfdfff7fffffbf7g23/dfffffffff7f7fffbg19/dg221/bg29/7fff",
  "fdffffff7g10/7bffff7bffff5g11/77g22/dg124/7f7g22/bfffff37ffff7g24/bg10/bg96/bg11/bg21/",
  "ddg22/bbfffff9ffffbbfffffddg10/dg11/bffffbg359/bg30/bdffffbg30/dg15/bg12/bg34/3fffff3f",
  "ffff7g101/7fffff7ffffff7ffff77fffff7g40/77g124/bbg17/bfffffb5fff19ffff9g12/dg11/97g10/",
  "37ffffdfffffbg11/9dfffdg47/dddg17/7g39/"]

/-- Packed bitset 6 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask6 : Nat := sunMask% [
  "dg11/dg17/9f9fffdg13/dfffff9g29/bg21/dg114/bg58/3bg16/dbg11/bg137/7fffff7ffffff5g22/7g",
  "11/7g29/7g10/dg35/7g23/7g23/dg59/7fffffd7ffffffdg16/7g11/7ffffdg11/7g54/7g11/79g22/bg1",
  "1/bfffff7g22/dffffff7ffff7ffffffbffff5g47/dbg137/bffffdg17/7g12/bfffff7fffff7ffff7bfff",
  "f73g11/bffffdg11/7ffffffbg226/bg23/bfdfff7fffffbf7g11/7g11/dfffffffff7f7fffbg19/dg238/",
  "7g24/7g10/7ffffffbffff7g11/77g23/bfffdg11/dg17/dg35/dg55/7g28/77ffff7g35/bg17/b9g63/bg",
  "25/bg21/dg18/7fffffbffff7bffff7fffffffdg10/7g11/3g29/bg40/bf7g11/7g15/bg19/7g275/dg35/",
  "dg39/dg23/7fffff1f5fff7fffffff7g11/7fffffffff9g185/dg29/dg47/bbg17/3fffffbdfffffffffbf",
  "ffffffdg15/b3dfffffffff73g11/bg11/b9fffdg49/dfffff7fff7fffff7fdg27/7g11/"]

/-- Packed bitset 7 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask7 : Nat := sunMask% [
  "dfabb81ff8701f40101f80103f00101ff0f11ffff0fff5f6ff44149f0f90ffffffff80307f44d41f00103f",
  "40101ff0107f4554ff8091dffdf85ff1315ff130dff1b0ffffff5ff131ffff72dff9bafff3305fffb47ff1",
  "35ffff327ff13ffffbba5ff1325ff1325ff134fff139ffffff9fd99d1ff9111ff1f13f51915ff5551f7f11",
  "ffffffff51193fdf91ff5115ff71317f51191f55115f55559ff31f7ff333fff999ffffff9fcf9a9f8f9a9f",
  "8fbaffcfdfffff9bdfcfde9fefdaffcf9affffffbf9f9fffcffeff8f9abf8f9a9fff9adfffdedf8f9affff",
  "9bffffff9f409cbf40189fc418bfc01c9ff0199f4f9a9f433afff0189fff98bf511fff40f8ff41189f411c",
  "9f4418fff27adf455cffe23fbfabba1f42f01f11111f80d0ff001f1fff313f2f32bf6332ff44541f1f903f",
  "0014ff20307f0010df46541f00101ff410ffffffff8f119fffb91fdf119f9f111fbf113f9f191fff113fbf",
  "339fff13ffdf115fffd53f9f1dffff317f9f11ff9f111f9f111fff937fff3bffffff9fa9bf1f501f1f00ff",
  "5fc55f3f005f1ff03f1f8f3fff411fff427f1f0f9f3f101fff0fff7f001f1f003fffffff1ff41f5f035fff",
  "f01fbfadbf5f415f1f059f1f811f3f493f3ff37f1f0f1f9f411fffc99f1f4f9fbf191fff013f7f233f1f11",
  "1f1f113f1ff11f5ff39ffff3bf9fabff9fd8ffbff8ff9f88ffffa8ff9ff8ff9f8fff9ff9ffffdaff9f8fff",
  "bf88ffffccffffaaff9fa8ffffc8ff9ffaffdf89ffff88ff9fa9b81f40f01f04101f8410ffffff1ff0951f",
  "0f1fff4132ff44561f0f943f1034fff2327f08509f88981f04103ff2b27f45f5ff889bffffffdfecfd9f88",
  "da9f88b8ffa998ffffff9fcf98bfc99affe8989faf9abf999dff8cb8ffccdc9f8898dfecfcffffffdf8998",
  "ff88999fb9b93f40111ff1115fff55fff4553ff0111f0f11fffffffff01f3f6fb33f1115ff00317ff2331f",
  "1f119f0011ffff555f0111ff901fbfabbf1f40319ffc991f81313f20119ff01f3fff11bf6b3ffff2f31f0f",
  "913f8015ff00357f00111f40111f00151ff0115f0311ff8019ffafb8ff6f32ff9fb8ffcf74ff0f71ffff71",
  "ff1f33ff4f76ff6f32ff8fb9ff0f34ff9fb8ff0f32ffffffff4ff0ffffffff2fb0ff9f31ffe9f81f40ff1f",
  "f0f01f80f43f84f05ff1f11f0ff09f41ffff4ff0ffffff3f10f4ff00f07f02f01f00f01f00f01ff2f05f01",
  "f0fffbf9ffffff9f51909f11f09f9390bf11949ff3919f1f92ff5192ff519f9fff92ff999cff1fb4ff11f0",
  "ff11909f11d09fff98df1f94ff91919fe9b89f405fbf22329f8010bf42159ff011ff0f10ffffffff62329f",
  "ff90ff0094ff0032ff8898dff4549f01109ff451df1111ff82119fa9b81f4018ff01181fc0183f00f81ff0",
  "1fff0f189f419affe63a3f2fba3f001dff00387f0018ff001cff001f9ff898ffffffff82199ffbb91f4211",
  "ff82199fc2113f02113ff2ff1f1f159ffb9fff42159f0f913ff237ff0231ff0235ffffffff02511fff115f",
  "0319ff82519fe9f81f4010ffffff1f8054bf9d993ff0553f2f729f5112ffffff1f0f913f0014ff2632ff00",
  "125f4c5fff44743ff0107f0110ff80119fabfa1fe0f45f64f49fe0f03f28f03ff2f31f2ff09f71f3ff71f9",
  "1ffff03f31f5fff0fffffff8ff31f99f20ff1ff4f0df33ffffaff39fa9b8bfeeba9f9db99f88d8bf9f989f",
  "f8999f8f989fff9ffff898bf9f98bf889cffffffffc89c9f889c9f8ff99ff898df89dcffccdg109/9fa9ba",
  "9f401fbf00189f8018ff455efff09f9f1f19df457effffff9f0f98bf005cfff0f8ff005affffff9f0038df",
  "f038df01f8ff81399fadb85f44f41f11f31f88187f575d9ff0115f4f549f4312ff4f1f1f0f903f0f14ff20",
  "307f00101f00f01f0f141ff1155f4111ff8051g108/bfafbaffffffff28981ff010bfa8ff3ff2331f2f11b",
  "f71f2ffe8983f2f903f2814ff3f317fee545ff4541f20101ff0115f2110ffb111ffffff9fd1511f91111f9",
  "f113f91113ff333ff9f119ff113ffd5911f9f99ffffffff93b1fff1191f9311ffffff1ff1117f9111ff911",
  "1dfa9bf5f501fff009f5f801f7f001fffffff5f0f1fffffffff553f5f1f9f7f101fff00bfffffffdf889f5",
  "f001fffff1f5f031fffc81f"]

/-- Packed bitset 8 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask8 : Nat := sunMask% [
  "9fa9b81ff0101f00101f80103f00101ff0f11ffff0fff5f6ff40101f0f90ffffffff00307f44541f00101f",
  "00101ff0105f4554ff8011dff9f85ff1315ff1305ff130ffffff5ff131ffff32dff9bafff1305fffb07ff1",
  "35ffff327ff13ffffbba5ff1325ff1325ff130fff131ffffff9fd9991ff1111fd1f13f51115ff5551f5f11",
  "ffffffff51111f5f91ff5115ff51317f51111f51115f55551ff11f7ff333fff999ffffff9fcf9a9f8f9a9f",
  "8f9affcfdfffff9bdfcfde9fcf9affcf9affffffbf9f9fffcffeff8f9a9f8f9a9fff9adfffdedf8f9affff",
  "9bffffff9f40189f40189fc018bf40189ff0199f4f189f411afff0189fff98bf511fff40f8ff41189f4118",
  "9f4018fff23adf455cffe23fbfabba1f40f01f11111f8010ff001f1fff113f2f32bf6332ff44541f1f903f",
  "0014ff00307f00105f44541f00101ff010ffffffff8f119fbfb91fdf111f9f111f9f113f9f111fff113fbf",
  "339fff13ffdf115fffd53f9f15ffff317f9f11ff9f111f9f111fff137fff33ffffff9fa9bf1f501f1f00ff",
  "5fc55f3f001f1ff01f1f0f1fff411fff401f1f0f9f3f101fff0fff7f001f1f001fffffff1ff01f5f011fff",
  "f01f9fa9bf1f411f1f011f1f811f3f011f3ff33f1f0f1f9f411fffc99f1f0f9f3f111fff013f7f233f1f11",
  "1f1f111f1ff11f5ff11ffff33f9fa9ff9fd8ff9ff8ff9f88ffff88ff9ff8ff9f8fff9ff9ffffd8ff9f8fff",
  "bf88ffffccffffaaff9f88ffff88ff9ff8ffdf89ffff88ff9fa9b81f40f01f00101f8010ffffff1ff0111f",
  "0f1fff4112ff44541f0f903f1014fff2327f00109f88981f00103ff2325f45f5ff889bffffffdfccfd9f88",
  "989f8898ff8998ffffff9f8f989fc99affc8989f8f98bf999dff88b8ffccdc9f8898dfccfcffffffdf8998",
  "ff88999fb9b91f40111ff1115fff557ff4551ff0111f0f11fffffffff01f3f2fb33f1115ff00317ff2331f",
  "1f111f0011ffff555f0111ff901fbfabbf1f40119ff8991f81113f00111ff01f1fff11bf633ffff2f31f0f",
  "913f0015ff00317f00111f00111f00111ff0115f0111ff8011ffafb8ff6f32ff9fb8ffcf74ff0f31ffff31",
  "ff1f31ff4f76ff6f32ff8fb9ff0f34ff9fb8ff0f32ffffffff0ff0ffffffff0f30ff9f31ffa9f81f40ff1f",
  "f0f01f80f03f00f01ff1f11f0ff09f41ffff4ff0ffffff3f10f4ff00f07f00f01f00f01f00f01ff0f05f01",
  "f0fff9f9ffffff9f51909f11f09f9190bf11909ff1919f1f90ff5192ff519f9fff90bf999cff1fb0ff11f0",
  "ff11909f11909fff90df1f90ff91919fa9b89f401fbf22329f8010bf00119ff011ff0f10ffffffff62329f",
  "ff90ff0014ff0032ff8898dff4549f01109ff011df1111ff80119fa9b81f4018ff01181f80183f00f81ff0",
  "1fff0f189f411aff623a3f2fba3f001dff00387f0018ff0018ff001f9ff898ffffffff80199fbbb91f4211",
  "ff02111f82113f02111ff2ff1f1f119ffb9fff42111f0f913ff237ff0231ff0211ffffffff02111fff115f",
  "0311ff82119fa9b81f4010ffffff1f8010bf99991ff0113f2f329f5112ffffff1f0f913f0014ff22327f00",
  "125f445fff44541ff0105f0110ff80119fa9f81f60f05f64f41fa0f03f20f03ff2f31f2ff09f71f3ff71f1",
  "1ffff03f31f5fff0fffffff8ff31f11f20ff1ff0f05f31ffffaff39fa9b8bfeaba9f99999f8898bf9f989f",
  "f8999f8f989fdf9bfff8989f9f98bf889cffffffff88989f88989f8ff99ff898df8998ffccdg109/9fa9b8",
  "9f401f9f00189f8018ff455cfff01f9f1f19df455effffff9f0f98bf001cfff0f8ff001affffff9f00189f",
  "f018df01f8ff81199fa9b85f44f41f11f11f80107f55551ff0115f4f549f4112ff4f1f1f0f903f0f14ff00",
  "307f00101f00f01f0f101ff1115f0111ff8011g108/bfafbaffffffff20101ff010bfa8ff3ff2331f2f119",
  "f71f2ffe8981f2f903f2014ff3f317f64545ff4541f20101ff0115f2110ffb111ffffff1fd1111f91111f9",
  "f113f91113ff333ff9f119ff113ffd1111f9f91ffffffff9131fff1111f9111ffffff1ff1115f9111ff911",
  "1dfa9bf5f501fff001f5f801f7f001fffffff5f0f1fffffffff511f5f1f9f7f101fff003fffffffdf889f5",
  "f001fffff1f5f011fff801f"]

/-- Packed bitset 9 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask9 : Nat := sunMask% [
  "dfbffdbffbf99ff9ff9ff9f9bffbff9ff9f9dffffdffffffffddfd9f9ff9g11/dfffffdfffffbfff9fd9ff",
  "9f9ffddfdffddfddffdfffff3f5dff9ffdff9fdg18/dffffffff3f9dffffffff1fffffffbg12/dffffffff",
  "dffdffdfdfff9ffffffffbfdfff9fffff1fffff7g29/bfdfffffdg15/7fffffdfffffdfffff7g125/bf73f",
  "fffffffdff5f9fff3ffdff1f9df5fff9f5ffffff1f99ffff9bfd1ffffdff9fffff9fff3ff9ffffdffffffd",
  "f55fdg17/7dfffffdffdf7g11/5fffff7ffffffffddfddfdff5ffddfffffffdg12/dffdg16/dffdffffff7",
  "fffffdg17/7fffff7fffffdfffffffdfff5fffff7fdg21/dg11/7g13/bfffffffff9f33ff5ff7ff7ff7ff1",
  "ff3ff7fffffffdfffff73ff5f1fff3f93g14/7f33ffffffff9fffff5f53g10/bdff7f57ffdfbdfffff1ff7",
  "ffbff7ff3ff5f5fffdf5fffffd9ffdffffffff9g20/dfb9g128/9fbff93f7fff9f3fff9ffff9ffffff1g13",
  "/7fffff7fff1f3ff57fbffffffffbfffffdffbffbdfffffbffffb7f7ff5ffbffbg216/bffbffbfdbf9ffff",
  "ff1ffff1ffffff9ff9ff7fffffbf7fffffffff3f5ff13ff3ffffdffdfffff97f73f39ff9fd9ff9ffff53f5",
  "ffddf9g111/9ffffdfffdff9ffdff9fdffffffdffdfddfdfffdfdg17/d9fffffffbfffffdfffbfbdffbfdf",
  "ffbffdfd9f9fffbg11/bfdffb1fffff7f1fff3f7fff7f1g15/bfffffff3ffb9fffffffdfffff9ffbff3fff",
  "dfdfffff9ffbff5ffb9fbdff9f9ff73ffffffff9ffbf9fff7f79ff1fffffffdffffffff77f7fffff1ffb1f",
  "ffffffbg12/bfbbffffffffdf33f1ffbff9bfb9f93ff3f9ffffff7ff7fd3ff3fb3ff1ffff5ffdff5ffffff",
  "7fbffffff3f9g14/9fffffffff9ffbff9f9ffffffff9bf9bffbfbfffffbffbbffbffbfbbffbfbbffbg17/b",
  "ffbfbffbbffbg22/bbffbffffbffbbfbffffffdff9f97f53f1ffffff7ff1f5fffffb7ff1f57f7ff7ff5fff",
  "ffffff5f5ff1g11/bffffff7f7g12/df9ff99f9ffffffbfbbfb3ff3f5ff7dffbff1f17fffff3ff3f7fffff",
  "dff7fffffffff3ffff13fbg17/33fbbfb9ffbffdf9ff33ffffbffbg216/bfb9fbbf53ffbfb9ff9ff1f9fff",
  "ffffff9ffdf5fffdf5fffffffff9f3ffbbfb3fffffff9fffffbffffff9fbffdfff9f9df11fdfff9f9dffff",
  "f7f5fffbfbfff1fffff7g17/bf7fffff5fff1f1g21/7f7fff9fbfff9fffffdf5fffff9g111/bffffbg12/5",
  "ffff1ffffff3ffff35f7ffdbf7fffffffff3f3ff13g10/9fffffdg11/d9ffffb7f3ffbfffffbffffffffd3",
  "f1ffffff5ffff57ff3f7fff3f3fffff5ffffffffd5f1dffff9ffffffffdff9fffff97fb3f3ffffffdffbf9",
  "7f91f1ff9df9dffdff7f57ffffffff5ff5ff7g11/df5g11/55ff7f7fff7ff7ffffdg27/5f57ffffddff"]

/-- Packed bitset 10 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask10 : Nat := sunMask% [
  "g30/dfffffdg13/dfffdfdg33/dg35/dg35/dg71/5fffff7g53/7fffffdfffffdfffff7g187/dg29/7g27/",
  "dg65/dg73/dfff5fffff7g23/dg11/7g55/dfffff7fffff5g23/7g17/7g33/7g29/dg29/dg149/dg11/dg2",
  "3/dg29/dg257/5g11/dfffff7fffffff7fffffffff7f7g11/dfffffffff7f7g17/7g351/dg107/7g19/dff",
  "fff5g189/7g17/7f7fffffdfffffffff5f5g81/7g13/7fffffffff7fffff7g19/7g17/7g269/dg81/dffff",
  "f7g19/7g189/5g11/7fffff5f7g15/7f7fff7g29/dfffff7f7g59/dfffdg13/dfffffffff7g67/dg11/5ff",
  "fff7g11/dg29/7fffffffff"]

/-- Packed bitset 11 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask11 : Nat := sunMask% [
  "g11/dg18/dffdffdg14/dfdfffffdg11/dfffffdg11/ddffdfdg11/dfffdfffffffdffffffdffdfdg30/dg",
  "29/dg20/dg10/dfffffffff5g37/dg21/7fffffdfffffdg146/5fdfffffffff7g10/7ffffff5fdfffffdff",
  "ffffffdffdfffffdfff7fffffffdffffffffdg27/dffdg29/dfdg17/dg12/dg77/5g29/dg44/7g22/dg11/",
  "5g23/7g17/dg12/dffffdg12/5ffffffff7ff7ffff5fffff7fffffddg32/dg136/dg12/dffffdffffffdg2",
  "8/dg24/dg257/7g11/dffdff7g17/7g23/7fffffdffffffffdg241/dg11/5g11/7g23/7g11/dg17/dg36/d",
  "ffffdg17/dg71/dfffffdffffff7ff7fdffffff7ff5g203/7f7fffffffff7ff7f7ff7ff7fffffffff7f7ff",
  "7g59/dfffffffffdffffffff7ffff7ffffffff7fffffffff7ffff5g33/dg238/dg12/dg11/dffffdfffffd",
  "g26/dg17/dfffdfdfffffffffdfdg84/dg149/5ffff5ffffff7ffff75f7g15/7f7ff7g11/dfffffdg11/dd",
  "g25/dg24/7g16/d5f7g14/dg12/7g23/dg23/5g28/75g56/"]

/-- Packed bitset 12 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask12 : Nat := sunMask% [
  "dfffffbfffffdg17/9fffffdg13/dfffbf9g33/9g13/dfffdg41/dg11/dg65/dg41/bfdg27/dfffffdffff",
  "f7g187/dg51/dg41/dg29/dg59/7fffffdg11/5fffffffdg21/dg11/7g23/dg17/dg13/dfffffffffdf9ff",
  "fffdg27/9fffffdg23/dg23/5g17/dg29/dg143/dg17/5g23/7fffff7g23/dg11/7g233/bg23/bfffff7ff",
  "fffbf7fffffffff3f7g11/dfffffffff7f7fffbfffffbg341/dg29/dg65/dg41/7fffffff5fffff7g15/7f",
  "dg41/9fffbg29/bg29/bg25/bg21/dg29/7fffff7f7fffffdfffffffff5f5g81/3g13/7fffffffff3fffff",
  "3g19/7fffffffffbg277/dg63/dg41/bf7fffff5fff9f1g33/9fffffdfffffffbg147/5f7g15/7f7fff7g2",
  "9/dfffff7g61/dfffdg13/dfffffffff7g25/9g53/5fff7f7fff7fffffffdg27/5g11/"]

/-- Packed bitset 13 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask13 : Nat := sunMask% [
  "g12/dffdg14/dffdffdg14/dg38/dffdfffffdg19/7fffffffffbg31/bdg29/dffffffffdfffffdfffffdg",
  "14/9g41/bfdg27/dfffffdfffff7g127/7g12/7g11/5fbg17/bfffffbfff5ffffdffffffffbg21/5g19/7d",
  "g10/7g11/7g18/dfdffffffdg20/dg35/dg17/7g23/5g29/dg11/7g23/9fbbfffff7ffffffff5fffff7fff",
  "ffffdfffffffff5f1fff7ff7g14/7f3fffffffff9fffff5ff3g16/5fffdfbdfffff3g11/3ff5f5g11/d9g1",
  "1/9g20/dfbg141/dg10/bffffff5g28/77g23/dg11/7ffff7fffffbg227/bg11/3ffffff9ff9ff7fffffbg",
  "11/3ffff37ffbg14/7fffff9fffffbff9fffff3f7g245/7g11/7g23/bg41/7ffffffdg20/bffffffff9g28",
  "/7fff1g32/dff3f7ffbfffbg29/3ff5ffff5fffff5g45/bg13/9ffbg14/bbfffffbfbfffffffffbg22/bg2",
  "9/bbg11/bffffffffdg20/bf7ffffff7ff1ff7f7ff7ffdfffffffff5f5ff3g18/7f7g12/dfffffdfffffff",
  "fbg10/7g18/3ffbf7ffffffff7fffffffff3ffff37g29/bffdfffffbffffbffbg224/5g12/3g11/9ffff5f",
  "ffff5g32/bg15/9fffff9fffffdfbdfffffff5fffffbg27/bf7fffff5fff9f1g21/7f7fffffbfffffffffd",
  "fffffffbg134/7g12/5f7fffff7fffffffff3f3ff37g29/dfffff7ffffbg14/dff3g11/7fffffffff3f3g1",
  "4/d5f7dffffbg20/bg15/7ff5f3ffddfbffffffff5g12/7g14/df5g11/55ffffffff7ff7ffffdg39/"]

/-- Packed bitset 14 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask14 : Nat := sunMask% [
  "g11/5df75f75ff7f5ffffff5ff5ff5g14/5f5dffff5fffffffffdf57f7ff55fffff7ff7f5dff5fd7f75f7f",
  "ffffdfffdfffffff5ffffffdffbfdg17/efffffefffbf6dg16/7g12/dffbf6fffffedffdfefffdg14/bfff",
  "f53ffff7g14/7ff7ffffffffdffdbfdg14/d7f5fffffdfff7ffff5bfffff7ffff7fffffdg12/bfbfffbg22",
  "/eg32/bfffbfbg14/effbg17/dfffffdcfffff7fdfffffffff5fffffffefffffefff4fcfffffcfffffffff",
  "effffdffdfff7ffffdffcffffffffd5fefffeffbfbbfefffff7bffff7bffff7ffffffbffff7fffffebffff",
  "efff7f7bfbg14/7ffbff7ffffffbfb2f6fff6feg17/dfffff7dffff5g12/5ffff7g11/7fffff57ffff7g11",
  "/dfffff5ffdfff5fdff7ffffff7g13/bfffff5fff9ffbffdff7g22/dfffffffffdf1g11/5fffffffffdf13",
  "ffffffff9fffffdf57ffffffffbfbdffff5fff9f15ff1ff3ffffffff3ff3ff5f5fffbf7fffffd9ffff5g11",
  "/7bffffffff5f55ff1f13ff9ff1g127/dff5fffdfdffddffffdffffff5ffff7g11/7ff5fffff1ff5g11/77",
  "f1fffdf9fffdf5ff5ffffff7f5ff7g17/d9f9ffe9ffffdg12/dfdffcbffffffffbfebfbffeffffffffdcfd",
  "ffffff9f99ffdffefcffffffdfd9feg125/5ffffff3ffff5fffffffff0ff7fffffbffffffff2f73fbff5ff",
  "fffffff8f5fffff55ff6ff1fbff5fff0ffffb3f7ffffffffbg11/bffefffffdg29/effbffdg14/bg14/cg1",
  "1/eg125/d9fdffd9ffffdffffff9fffffdfdffeffdfffffffff9ffffeg11/dffffffffdfffffdffcfffffd",
  "dffffeffffffdff9fdff7fffffffff9ff3ffffffff9g10/cffffffff73f6dffff4ffffffff79ffffbfffdf",
  "fdg14/df33f7fffffdbffdffffdfffffffff7ff7ffffffff3ff5ffff5fffff5g27/7f5fffff17ffff57ffb",
  "g20/bg10/b2fffffaffffffff7ff3ff7f7ff7ffffffff77f7ff3g17/3ff7ffffffff3af7ffffffffbbffff",
  "feffdffffcff7ff5ffffff5ffff5ffffff7fffff7f7ff7ff5ff6ffffff5f5ff7ffffffff7ff7ffffff5f5g",
  "14/cg12/bfbbfefffff7ffffffbffeffffffff3ffbf7ff7ff7bg11/3ffff6g33/efffffbg20/9f9dfd9ffa",
  "fdffffffdffcffdfdffebffffffffafebf9ffdg14/dffddfdeffdf9ffd9ff9fddf99g119/bffff5fffff54",
  "fcfff2g11/0ffff5ffdff5ffeffffffff5ffcfffffffff9fdff5g11/5ffcfff0fffff9fefffdfddfffffff",
  "dfffbf1fff3g23/bfffffff5fff1f1g15/7f1fff5f5fff1f9fffffffff5f5g135/5ffff5g11/75f7ff5ff7",
  "ffeffffff3f3g14/dfffffdffffffff7ff6dfffffdfbffefffffdffffffffdff5df99fd7ffff5fffffffff",
  "7f7ffdffdfffff7ffd5f55ffffdfffffffffbf7fffffddffbffffffffdffdfd7fb1f7fffdffdfffffff5g1",
  "2/6g16/5g11/5dg16/dcg10/deffff76ffffffff7f77ffffffff"]

/-- Packed bitset 15 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask15 : Nat := sunMask% [
  "g11/5g18/5ff5ff5g17/dffff5g11/dfffff55g10/ddff5fdg11/dfffdfffffff5ffffffdffffdg30/dg29",
  "/dg20/dg58/dg15/7fffffffdg254/7g65/7g15/7g19/dg24/5ffff7g11/7ffffff7ffff7g11/dfffff7ff",
  "dfffdg41/dg25/dfffffffffdf5g21/df5fffffffffdg20/dffff5g21/7ff7ff5f5fffff7g11/5g27/dfff",
  "ffdff5g127/dg12/dffffdffffffdg28/dg24/dffffdg267/dff7g17/7g23/7ff7ffdffffffffdg241/dg1",
  "1/dg47/dg17/dg26/7g32/dg65/dfffdffffdg21/7ff5g38/7fffffffdg143/7g27/7f7fffff7fffffffff",
  "7f7g81/7ffff7g18/7ffff7g305/dg47/dg17/dg54/5f5g21/5f5fffdg149/dffffdg11/75f7fffff7ffff",
  "fffff7f7g14/dfffffdg12/dg25/dg38/7g30/dg11/dffdg11/dg110/"]

/-- Packed bitset 16 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask16 : Nat := sunMask% [
  "g59/7g18/7g14/7g176/bg17/7g17/bg236/bg38/bg11/bg22/7ffffffbffbfffff7g44/7ffff7g11/7fff",
  "fff7ffff7g138/bg47/7ffbg44/7ff7fffffbfffff3g479/bffffffffbg11/3ffff7g33/bg476/bg59/bg1",
  "55/7g107/3ffff7fffff7bg11/3ffff7g90/bg47/bg158/bg59/bg56/bg11/3g17/7fffff7fffffbg166/7",
  "fffff7g101/7g180/"]

/-- Packed bitset 17 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask17 : Nat := sunMask% [
  "g12/dffdg14/5ff5ff5g14/5f7fffff7g11/7fffff75g11/dfffff7f77f7fffffffffdg50/dg16/7g24/df",
  "fdfffffdg40/7ff7ffffffffdfffbfdg23/dfffffffffbfffff7ffff7g227/eg29/7fffffeg11/7g23/7g4",
  "2/dg17/5ffff7g17/77ffff7g17/7ffdg15/7g13/bfffff7fff9ffbg28/dfffffffffdf1g11/7fffffffff",
  "df1fffffffff9fffffdf57ffffffffbfbfffff5fff9f9dfffffbffffffff3ff3ff5g13/d9g28/5fffbfbbf",
  "fbff9g134/dg17/dg25/bg23/bg39/9f9g38/ebfbffeffffffffdfffffffff9f9g17/d9g149/8ff7fffffb",
  "g11/3ffff7g33/8fffff3f7g252/9fffffdffffeg12/9ffffeg36/dg11/dff9g17/bffffffff9g10/eg12/",
  "dffff6ffffffff7g27/df33f7g128/bafffffeffffffff7fffff7f7ff7g14/3g20/7ffffffffbbg10/bbff",
  "fffeffdffffeg24/7fffff7f7fffffdfffffffff5f5ff7ffffffff7ff7ffffff5f5g14/eg12/bfbg18/eff",
  "ffffff3ffff7g18/3ffff6g33/eg233/bffff5ffffffdfffffbg11/9ffff5fffff5g48/9fffff9fffffdg1",
  "0/dfffbf9g27/bfffffff5fff1f1g21/5f5fffbfbfffffffff7f7g153/5f7fffff7fffffffff3f3g33/dff",
  "fffffbg17/dg24/7f7g14/d5f75g16/7ffffffdg11/dfffff7fb1f7fffdg10/5g12/eg16/5g11/5dg16/dg",
  "11/dg27/"]

/-- Packed bitset 18 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask18 : Nat := sunMask% [
  "g14/7g15/7fffff7g14/7fffffff7g11/7g12/7ff7f7ffffff7f77f7g77/7g17/7g35/7g20/7ff7g12/bg1",
  "7/7g16/7bfffff7ffff7g18/bfbg26/eg53/effbg119/bbffffffffbg17/bg11/bffffffff7ffbfbg20/7f",
  "fffffbfb7f7g48/7ffff7g18/7ffff7g17/7ffffff7fdff7ffffff7g13/bfffffdfffbg31/dg11/9g33/bg",
  "19/bfffffffffbg17/bffbg17/bffffdg27/bf9bffbffbg130/5fffffdg15/7g25/9g14/77g13/5ff7ffff",
  "ffff7ff7g18/bf9ffeg50/dg180/aff7fffffbffffffff6ff3ffff7g11/7g21/2fffff7f7g23/eg257/eg2",
  "78/bg15/7g19/77ffff3g20/7ffffffff7ff7ffffffffbffffffeg32/7fffff7f7fffff5g11/dg38/eg14/",
  "bg27/3ffff7ff7ff7bg11/3ffff6g33/eg26/bf9g27/bffffffffag34/9fffbffbffffbg125/5g24/affff",
  "5fffff5g41/5ffffff2g26/bf9g35/7fff3g29/3f9fffffffff7f7g171/3g169/5g29/5g29/dg17/77g20/"]

/-- Packed bitset 19 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask19 : Nat := sunMask% [
  "d5dd57991913d119f7f7995bffffff911933b1b913911953f11f1f919f17999d13ffffffdfdddfff7f7fff",
  "fffff1191bb1f91fb3bb3fd7ddf75ffdf7555dffffddff77fff7ff5df7557df7ffffffdddfff55dff775dd",
  "f7555fffffffff777ff7fffffff55dfffdfdff55ddffb79d575b1f1393fdd7f71d13f7ff77ffffff933d13",
  "931d5b131f131f9f1713fd331b5f33ff9d9bf77f7ffffffff31d1b93fdf3139d17d5dd5719191bf11917f7",
  "191377ff7711193399b99bb3bb73111f13f1bf17119d53d57f579d999f777f77fffffff1191b99f91311dd",
  "179599531b19f313195ff71953f3fb7315197311b953ffffff191fd3119f57ffffff151fd39d99db7fff77",
  "fffffff119dbf1f953159957dfdd5g14/77f7777ff77555df7557d5fff7f7fffffffd5df5755ddd7ffffff",
  "dfdddg14/55d5f55fdff55dd57bf99171f1b17f31d17ff3917fbfbbf111d371139179119573f1f571f9f17",
  "919d17f11b179f999f77ff77g12/99f99f1199179f999bffffffdfdddfff999bbbfbbbffffff9bbf9b9b99",
  "dbbbbffb9b9f9f9b9f9bffffffbfbbbbg13/b999fdffddf9b99bfd5f917195b1711df1ff759173ffb3791d",
  "9379bf99fffffff99df9f3fff3711df17ffffff9dd9ff7f7f77fffffff1591f99f99f11fd179f99131f191",
  "31ff997ff19133ffb331f19331fb9139f19533f1f133fbf771f9d131f1b379f99db7fff77ffffffff191b1",
  "ff9135ffd57dfdd575b991311191ff7591333ff333f3b33777f77f9d9db111f13f5ff57119f1311fb7f9d9",
  "99b777ff7fffffff5191b3ff91311995795f91f19f9fff1f91ff7f9bf77ff7fffffff1bf91fd5fd5f11ff1",
  "f11ff1f11fd1ff1fb3fddfddf77ff7ffffffff1f91f11f9fff1fd1g110/7dd577f5d57fffffff7fd77ffff",
  "ff77dd77777d57ff5d57777f7777df57f7df57ffdfdfffffff777f77ffffffff5d5f77ff5777dd57f59933",
  "f9f9f3f11b37f7397ff3fb33fffffff9bbbbf33b73ff1f33f19f37fffffff53b33fd99bbf77ff7fffffff1",
  "193bf1fb33ff993g110/5991fffffffff191ff73b1fffffffff1937f539ffff1953fffffff59f17f59d13f",
  "53b13fd999bff7f77fffffffd999bfffffff5991ff7ff77fffffff77f77f7ff77f7ff77f77f77f77f77ff7",
  "f77f77f77f7fff7f7ff77f77f77fffffff77ff7fffffff77f7ff7ff77ffffffffbb337b3f33733b37fffff",
  "ff3fb3f737b33733b73f37bf3733f337fbf377fbf33g12/777ff7g12/73fb3773bb37ffffff193f139fbbb",
  "fff3b5377ff77113b331f3b13913b531f3f17g12/513b139dbbdbg24/11bb5795d91b99f9fbfffffff759f",
  "3b3fbf311f9b311791399dffb115f1f11df1711df1f337b379fd99ff77f77fffffff15f1bffffff1ff9179",
  "5d913ffffff99999fff191773fb33131bb3f5391fb51d539f1ff31f9f57119d13911b93ddff9b7f7f77fff",
  "ffff1191b99f99b51991g217/bf99f3g13/71ffbfffffffb99fb333bfbffffff171ff3bbbfff5fdff7131b",
  "f39f9ffb777ff7ffffffff99fb13fff353b9f7dfffb31ffb33fffb3ffffb373ffb3b1fff371ffbbbfffb73",
  "5fff331fff379fffff9ffbb3ffffff7ffff7fffffffffb3b1fff37fffb37d5dd575d5d57555d57ffffff77",
  "ff77777f77557d57f7ff7755ff5755df57fdfddf5f7f57fdffdg19/55ff5777fff7d5bf13193fd3113f97f",
  "73f1373fff3f17f331f3f13913f53113f1311ff1711bf13953f139fbf9b777ff7fffffff13f1f91ff1391f",
  "ff7f5d9131979f3155917f75913b3fb37f159b3117b139f5957155f13d9df9f19fd13115b13fffffff77f7",
  "7fffffff15b1bd5ff5711d9ffdfddf7g14/ddffffffff5ddff7fffffffd7df75d5ff77fdfff5dddff7d5ff",
  "7dfddff7g13/dffffffdf75ffdff"]

/-- Packed bitset 20 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask20 : Nat := sunMask% [
  "d5dd579919139119f7f71913ffffff911933b13913911953f11f1f919f17919d13ffffffdfdddff77f77ff",
  "fffff1191bb1f917b3bb37d7ddf75ffdf7555df7ffddff77fff7ff5df7557df7ffffffdddfff55dff775dd",
  "f7555fffffffff777ff7fffffff55dfffdfdff55ddffb79d171b1f1313fd17f71d13f7ff77ffffff133d13",
  "931d53131f131f9f1713fd33131f33ff9d9bf77f77fffffff31d1b13fdf3139d17d5dd57191913f11917f7",
  "191377ff7711193399b99bb33b73111f13f1bf17119d53557f579d999f777f77fffffff1191b11f9131199",
  "179599531b19f313195ff71953f3fb73111973113953ffffff111f53119f57ffffff111f539d99db7fff77",
  "fffffff1195bf1f953119957dfdd5g14/77f7777ff77555df7557d5ff77f77ffffff55df5755dd57ffffff",
  "dfdddg14/55d5f55fdff55dd57bf99171f1b17f31917f73917bbfbbf1119371139179119573f1f571f9f17",
  "119d17f11b179f999f77ff77g12/99f99f1199179f999bffffffdfdddfff999bbbfbbbffffff9bbf9b9b99",
  "dbbbbffb9b9f9f9b9f9bffffffbfbbbbg13/b999fdffddf9b99bf95f917195b17115f17f759173ffb37115",
  "9379bf99fffffff99df9f3fff3711df17ffffff9dd9ff777f77fffffff1591f99f99f11f9179f99131f191",
  "31ff917ff19133ffb331f19331f39139f19533f1f133fbf771f9d131f1b379f99db7f7f77ffffffff191b1",
  "ff9135ffd57dfdd571b191311191ff7191333fb333f3b33777f77f999db111f13f5ff57119f1311fb7f9d9",
  "99b777f77fffffff1191b3ff91311995795f91f19f9fff1f91ff7f93f77ff7fffffff13f91fd5fd5f11ff1",
  "f11ff1f11fd1ff1fb3fddfddf77ff7ffffffff1f91f11f9fff1f91g110/7dd577f5d57fffffff7fd77ffff",
  "ff775d77777d57f75d57777f7777df57f7df57ffdfdfffffff777f77ffffffff5d5f77ff5777dd57f59933",
  "f9f9f3f11b37f7393ff3fb33fffffff9bbbbf33b73ff1f33f19f37fffffff13b33fd99bbf77f77fffffff1",
  "193bf1fb33ff9937g109/5991ffffffff71917f73b1fffffffff1937f539ffff1953fffffff59f17f59d13",
  "f53b13fd999bff7f77fffffffd999bfffffff59917f7ff77fffffff77f77f77f77f7ff77f77f77f77f77ff",
  "7f77f77f77f7fff7f7ff77f77f77fffffff77ff7fffffff77f7ff7ff77ffffffffbb337b3f33733b37ffff",
  "fff3fb3f733b33733b33f33b73733f337fbf377fbf33g12/777f77g12/73fb3773bb37ffffff193b139fbb",
  "bff73b1377ff77113b331f3b13913b531f3f17g12/113b139dbbdbg24/11bb5795d91399f9fbfffffff759",
  "f333fbf311f93311791399dffb115f1f11df1711df1f337b379fd99ff77f77fffffff15f1bffffff1ff917",
  "959913ffffff99999ff7191733fb33131b33f1391fb119531f1ff31f9f57119d13111b139dff9b777f77ff",
  "fffff1191b99f99b119917g216/bf99f3g13/71ff3fffffffb99fb333bf3ffffff131ff3bbbfff5fdff713",
  "1bf39f9ffb777ff7ffffffff99fb13fff313b9f79ffb331ffb33fffb3ffffb373ffb331fff371ffb33bffb",
  "731fff331fff379fffff1ffb33ffffff7ffff7fffffffffb3b1fff37fffb37d5dd575d5d57555d57ffffff",
  "77ff77777f77557d57f77f7755ff5755df57fdfddf5f7f57fdffdg19/55ff5777fff795bf13193f13113f1",
  "7f73f1333fff3f13f331f3f13913f53113f1311ff1711bf13113f139fbf9b777f77fffffff13f1f11ff131",
  "1bff7f5d9131979f3115917f7591333fb37f15933117b139f5957115f1399df9f11fd13115b13ffffff777",
  "f77fffffff15b1b55ff5711d9ffdfddf7g14/ddffffffff5d5ff7fffffffd7df75d5ff77fdfff5dddff7d5",
  "ff7dfddff7f7ff7ffffffff5ffffffdf75ffdf7"]

/-- Packed bitset 21 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask21 : Nat := sunMask% [
  "g31/bbbfbbffffbg49/bfbfbbbfbg21/d7ffffffdff7ffff7g20/dffffddff77fffff5f5fffffffff7ffff",
  "7fffffffffdg10/ddfffffffffbfffffffdf7f7fdg17/dffd7ffff3ffff7g12/bbfffffffdfff7g13/dfff",
  "3fff733fdffffffffbbfffbff7ff7fffbff7fffff3bbbfbbffbffbbfffb3b3ff3fffff77bbfffff7ffffff",
  "bff7f7ff7fffffffbfbfbbbfbfb7g12/bfbg11/9fffffbf3fff9fbfffdf3g11/bf7g11/7fffffffdffffff",
  "f7fffffff3fffff3fff7f7f9g46/7g10/5dff777g31/dffffffff7ddg23/3bg14/5ff9ffdg13/dg10/55bf",
  "f9ff9g20/bffbff1f9bg17/dffff9g41/bg12/bg17/9g10/bbg14/ddfffff75dff7ffbf7d9ddfffffdg21/",
  "7g10/ddf9ffff7ff7g13/bfbffd1fdffffffffbffffb5fffffffdfffffffff1ffffbfffffb9f5ffb3f1ffb",
  "g12/5f7fff9ffffb7g16/bbffffb7g14/bg11/9ffbfffffbffbg21/7fffff7g10/9ff9g15/7f9ffbffbff9",
  "ff9g237/7g16/7ffff7ff7ff777fff7f7fff7g18/777ff7g18/7g19/7ff7ff7ffffffff7g17/7ff5ff7g47",
  "/7ffdg131/3bg11/9fffffbffff5ff7fffffff7fff7f7bffff5fbfffdf9fbff7g22/7g18/7ff7f7fffffff",
  "ff7ff7ffffffff7fffff7f77ff7fffffff7g17/7fff7fffffff7fffff7fff7g18/7f7g10/bfbfffbfbfbff",
  "fbfbf37ffb773ffbg24/777g15/73fbg28/3g15/1fffff917g22/37g34/5bg22/7fdffffffff7fffffdffd",
  "f7fdffff75fffff5fffff7ffff77ffffdffdfff7fff7fffffff7g10/5ffdg29/bffffdg11/dfffffdffbff",
  "dg20/bg15/9fbffffffffd9g238/1g10/bfbff7ffbfbffffff371fffffffff7fffffdfdbfffffffb777ff7",
  "fffffffff9fbb3ffff57b9g23/bff3ffbfbffffff3ffffbfffff3fffff3g12/bg28/b7ffff7g18/dffdfff",
  "fffff7ffff77fffffdffdfff7fff77ffff7f5dff7g13/dg22/77fff7f7g15/bffffffffbffffbfffbf9fff",
  "bfffffbfbfffff9bffffdg11/dg23/bfffffffffbg12/bbfbfb7ffff7fffffffbfff7f959fb1ffbff9f5ff",
  "73f7ff3ffdfff7ffffffffbfffffffff77ff7fffffffbfffbffffff13d9g22/dg23/7ff7fd5ff7g14/7g33",
  "/dfffff"]

/-- Packed bitset 22 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask22 : Nat := sunMask% [
  "g31/bbfffbg59/bbg24/7g51/5f5g35/dg46/7g35/7g17/7g173/7g11/7g23/bfffff3g114/dg232/dg17/",
  "9g41/dg23/bfffffdg16/5fffffffdfffffffff5g11/9fffffffdg21/9fffff7g17/bg35/bg30/7g16/9g2",
  "3/bg349/7fffff7g83/dg172/7bffff7g54/7g34/7g47/7g35/bfffffbg11/bffff7g29/7f7g16/bg30/3g",
  "15/1ffffff3g23/37g69/7fffffdffffffdg11/5fffff7ffff7fffffdg379/5g10/bffff7g13/dffffffff",
  "f7fffffdfdg27/bbg46/3g29/bg84/7g11/7g41/7g30/bg93/bbg23/d5fff1fffffbfffff7g11/7g18/77g",
  "10/bg11/bg112/"]

/-- Packed bitset 23 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask23 : Nat := sunMask% [
  "g36/bg60/bg24/7g35/dffffddfff7fffff5f5fffffffff7g36/bg34/d7ffff7g18/bg11/7g17/3g125/bg",
  "47/7g11/7g23/bfffff3g54/7g11/dfff7g43/dg45/dg13/dg15/9g31/9g65/bg58/dg17/dg41/dg23/bff",
  "fffdg16/5g17/1g11/9f5fff7fdg15/5f7fff9fffff7g84/7fffff7g630/5g10/7fffff7bffff5g12/7g41",
  "/7g34/7g11/7g35/7g22/7f7g10/bg17/b7g99/5g30/37g35/bg33/7fffffdffffffdg11/5fffff7ffff77",
  "ffffdg390/bg18/dg15/dfdg28/bg34/3g11/3g29/bg29/7g23/dg11/7fffff7fffffdffffff7ffff7ffff",
  "ff5g40/77g124/bbg23/95fff1fffff9f5fff7fffffffdfff7g18/77g10/bg11/bg48/7ffffddg17/7g39/"]

/-- Packed bitset 24 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask24 : Nat := sunMask% [
  "g31/bbfffbg59/bbg23/d7fffffffff7g41/5f5fffffffff7g300/7g11/7g23/7fffff3g112/7fdg23/bg2",
  "1/dg13/dg10/55fffbg29/1f9g23/9g41/bg159/bfffffdfffffffdfffffffff5g11/9fffffffdg21/dfff",
  "ff7g17/bfffff7g60/7g390/7fffff7g257/bffff7fffffdffffff7g41/7g17/7g46/7g17/7g41/bg11/bf",
  "fff7g29/7f7g15/7bg30/7g15/9fffffd3g23/77g69/7g35/7fffffdg29/7g349/5g15/7g13/dg15/dfdg2",
  "7/bbffff5g41/3g114/7g11/5dg40/7g30/bg10/bg11/bfffffdfffffdg11/dg23/bg22/bg24/95fff1fff",
  "ffbfffff7fffffffdg45/7g107/dfffff"]

/-- Packed bitset 25 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask25 : Nat := sunMask% [
  "g36/bffffbg49/bfbfffbfbg21/d7ffffffdff7ffff7g20/dffffddff7ffffff5f5g24/dg146/7g11/bfff",
  "ffbbfffb3ffff3fffff77bg55/bg11/bfffffbf3fffbfbfffff3g11/bf7g11/7g29/3fff7g61/7fff7f7g4",
  "2/dg23/bbg14/7fffffdg13/dg10/55fff9ffdg23/bg28/9g72/9g26/ddfffffffdff7ffbf7ddg40/ddfdg",
  "26/d9g10/bffffbdfffffffdfffffffff9ffffbfffffb9fdffbbfdffbg23/bg23/bg15/bg11/9g33/7g43/",
  "bg260/7ffff7ff7ff7g11/7g284/bbg11/dg10/5ff7fffffff7fffff7fffff7fffffdfdfbg71/7fffff7f7",
  "fff7g37/7fffff7fff7g41/bfffffbfbfffbg48/7g31/bg15/5ffffff3g23/77g34/dbg24/dffffffff7g1",
  "7/7g17/7fffffdffdg59/bffffdg11/dfffffdg26/bg15/bg10/dg239/9g12/bff7g11/37dfffffffff7ff",
  "fffdfdffffffffbg15/9fff3ffffdg26/bff3ffbfbffffff3ffffbfffff3fffff3g47/7g49/7g11/5dg40/",
  "7g59/dfffffdg11/dg46/bffbfbg17/7f95ffb5fffffbf5ff73ffff3ffdfff7g30/bg12/dg56/7g48/dfff",
  "ff"]

/-- Packed bitset 26 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask26 : Nat := sunMask% [
  "dg11/db99ffff99ffffffffdfddg16/dfffbf9g34/bf9fffbf9ffffffffdffff77ffff7fdfdfffffdff7ff",
  "ff7fffdf7g12/ddffff5dfff77fffff5dg23/dfdffffffffddfdffffffff7ffff393fffff7fffff7g16/d7",
  "5fff177ff33fdff7f3ffff7b7ffffffffbg17/bf3fff3bfdg14/bf9g28/bbffff9ffffbffffffb9ffffddf",
  "ffffdg17/dffffd9fffbd9g10/3ffbfffffffff79dfff3fbf71519f3g12/5d5ff335g10/155fff9df9g21/",
  "1fff79d99ffdg18/7g11/5dff7ffffffff7fffffffffd5fff777g10/dffdg27/dddffbfffff3ffbffff1df",
  "fffbbfffffffff33fffffffffd5ffff3f5fffdf9g10/15fff9ff9g20/dff9ffffffff9ffffbffffffdfddf",
  "fff9dg20/9fdg11/9fffbbdfffffffffbffbfbg13/bf9ffdg12/dg10/d9dffff7d9ff7ffbffd5dg15/dddf",
  "ff7g17/ddf9g26/d9fdffbffffbbffbfb9ff9ffffdfffbffbfb9ff9fbffffff9fdfffbfdffbbfbffffffff",
  "fdfdfff9ff9fbg15/9ffdff9fbdffdfffffff7fffbf3f1fdfff7f9fff3fff3g13/9fffff5fff3f5fff7f1f",
  "ffff3g23/df9fbfff9f3f9f9g223/77ffff7fffffff7g12/ddg10/5fffffffff7fdff7f7ffffffdg24/dff",
  "f7fff7g236/9fffffbbg10/ddg10/dg10/d9g10/dfffffdf9fbg25/d9dfffffff7g23/7g19/77ff7f7fff7",
  "fffffff77g28/7fff7g18/7b3g10/3fffff7fff3fffffff37ffff77ff3ffffff7g35/77fff7g18/bfbbfff",
  "ffbff77fff733fbf3fffffff3g31/bfbg30/ddg17/7fdffbbfbfb11f9f3fffffffddfff1fffff95dff7fff",
  "fff337fff9ff9g15/9fffbffffffbffbfffffff3ffffffbf99fffff9fffffbf3bf1bf7ffffffbf5fffbf5f",
  "ffbf9ff7bfddffff7ffffffffbg15/9fbfff9fbff99g223/7g13/7dg11/ddg14/575fffffffff7fdfff575",
  "fffdg20/dff57fff7dffdffdffff33ffbf3fffbfffffbff3ffbfb1ffff7g17/39g11/9g28/b5ffff7fffbf",
  "fddffff7fffff555dffffffff77ffff777g10/7ffff5fffffd5dfffffffff7g29/55g10/ddfff7fffff7dd",
  "fffff7g11/77ff7ffffffd77fff757fff5dfff775ffffdd7fffdg18/dfffff7fff7ddfffffffff73ffbf31",
  "ffbfff7fdffb3fff7f159f3ffffff9fffff755ff7dddfff3ffdffff5g22/9fffbfffffff9d9ffdffff7g14",
  "/dfffffffff5ddg10/dffff7f7ff77fdfffffdfff7d5g32/7dfffff"]

/-- Packed bitset 27 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask27 : Nat := sunMask% [
  "g97/bg10/dg54/dffff7fffff5g36/dg46/d7ffff77g17/bg29/3g173/7g11/7g29/3g10/dg43/7g10/5ff",
  "ff7g42/ddg35/7fffffffffd5g12/dg15/dg96/bdg46/dg10/ddfffff7ffff7fffffddg40/dg30/bg161/7",
  "fffff7fffff7g294/dg11/7g11/dg11/dg322/dfffffdg29/dg53/7g47/7g22/7f7g28/37ffff7g47/7g11",
  "8/ddg17/7g10/7g12/dg11/5g11/7ffffdg67/7g11/7g23/7g287/dg17/dg11/dfffdfdg63/3fffff3g35/",
  "bg41/ddg10/ddg10/7fffff7g12/7ffff7ffffff5g40/77g124/bg18/bfffffb5fffffffff9g12/ddfff7f",
  "ffffff5g22/bg11/bdfffdg61/dfffff7g39/"]

/-- Packed bitset 28 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask28 : Nat := sunMask% [
  "dg11/dffdfffff9ffffffffdfddg16/dfffff9g51/dg14/dfffffdg11/dg14/dffffffdg10/dg26/dfffff",
  "ffffdfdg13/bd7g11/7g22/97fffbfffff7ffffff7b7ffffffffbg19/3fff3g123/bfffffffff7fdfff7fb",
  "fff51bg16/7ffbf5g11/55ffffdg23/7fffffdddffdg30/7g23/dffff7g42/ddg18/dg26/d5ffff7ffffff",
  "fdg10/5ffffdg47/dg43/9fffffdfffffffffbffbg15/bg17/dg10/ddfffff7f9ff7ffbg44/dff9g27/bg1",
  "17/7fffbfbf7g11/7fff7g13/dfffffffff3f5fff7f7fffff7g25/bfffffbf3fdfbg223/7g26/dg11/5g11",
  "/dff7ffffffffdg32/7g277/dg11/dfffffdf9fbg25/dfdfffffff7g23/7g37/7g29/7fff7g20/7g10/bg1",
  "7/77ffff7fffbg75/bff77fff7g13/7g31/bg32/dg18/7fdfffbfbfb73f9g10/dfffdffffff7fff7ffffff",
  "f37fffdff9g15/bg13/bfffffff3g15/9fffffbf3bf7fffffffffbf7g14/7bffdg29/dfffffbg256/ddg16",
  "/dg11/dfffffdg24/dg11/dffdg23/3ffbff1g35/9g38/bg14/d57fffffffff77ffff77g11/7g11/5g41/7",
  "g82/dg41/bffbfbdg12/3fff7f3dbffffffff9fffff75dff7fdg12/dg22/bg11/9dffffffff7g42/7f7g11",
  "/dfff7f7g32/7ffffff"]

/-- Packed bitset 29 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask29 : Nat := sunMask% [
  "g91/bfbfffbg23/dfdfffffdfffffff7g25/dfff7g33/dg165/bfffffffffbfffffffbg35/bfffbg15/bg1",
  "7/bf7fffbg19/bf7g11/7g29/3g65/5fff7f7g66/bbfffffffffbg11/7g12/dg10/5dg53/dfffff9g41/dg",
  "14/bg43/ddfffffddfffffbg75/9g24/dffffffffbg14/dfffffdffbg23/bg23/bg15/bfbf7fffff7fbg33",
  "/7fffff7g31/bg249/7g24/7g11/dff7ffffffffdg269/dfffffbbg10/ddg10/dg10/dg11/dfffffffffbg",
  "25/dbg100/7fff7g20/7g10/bg17/77ffff77ffbg43/7g53/3g85/dg100/ddg11/bf3ffdg11/5fffff5fff",
  "fffff7ffddg29/bfffffffbffdg239/dg11/ddg15/75g11/dfffffdg24/dfff7g19/bfbfffffffffbfffff",
  "bfbg23/3g47/7g49/7g11/5dg40/7g23/dg35/dg17/dg35/dg15/bg13/bfff7f9g21/7fdg35/bg11/bg57/",
  "7g54/"]

/-- Packed bitset 30 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask30 : Nat := sunMask% [
  "g91/bfbg27/dfdfffffdfffffff7g19/dfffffdfff7fffffffdg23/dfdfffffffffdg15/bf7fffff7g23/7",
  "fffffffffbfffffffbg35/3g23/dg29/bfffffffffbfffffffbfffffdg23/dfffff9fffffdg13/bg15/7fb",
  "fffffbg16/7ffbf7g11/77g28/3g41/dg23/dfff7f7g89/7g12/dg10/5dg30/dg22/dfffffdg23/dg17/dg",
  "28/bg30/dfffffddfffffbg21/ddg52/9g121/bfbfffffff7fbfff7fff3g23/3f5fff7g31/dfbfffffffff",
  "dg231/7fffffff7g12/dg11/7g11/dff7f7ffffffdg288/dg21/dg11/dfffffffffbg25/dg59/7fff7ffff",
  "fff77g53/7g10/bg17/77fffff7ff3g75/bfff7fff7fbfbfffffffff3g85/dfffffbfbfff9g101/bf3ffbb",
  "g10/5g14/7ffddg35/dffffdg238/7g12/ddg16/5g11/dfffffdg24/dfff7g19/bg17/bg93/77g10/7g17/",
  "7g11/5g41/5g29/7g23/77ffffdg11/7fffffd7g28/7fffffdg132/dg10/ddg17/7ff7ffffffffdffffd5g",
  "39/"]

/-- Packed bitset 31 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask31 : Nat := sunMask% [
  "g13/bfbg27/bfbfbg13/bfffbg25/bfbfffbfbg21/d5dfffffdg19/7fffffffddffff7dff7ffffffff5g11",
  "/7ff7fffffff55g137/7bfffffbfffffffff33bfffffffff3fbf3f73ff3f7fff7fbfffbf77g10/77ff7fff",
  "ffffb7bfffffbf3g15/bf7fffffffffbfffffbfbg11/3g11/bf7fff7fffffff7g15/7g13/7fff3g61/7fff",
  "7g32/5g11/dg11/7g11/b9fffffffff7fffffffff7fffff7g11/7fffffff57g30/bfffdbg17/dfffff9g22",
  "/bfbfbfbbffbffffffffdffbg55/9dfffffdffffffbg33/bg21/7fffffff37bfffbfbfff9g12/7ff7fffff",
  "fff9ffffffffbffffffffbff3ff5ff3ff1ff3fffff7g17/bfffff7ffffffff5ffffffffbg20/7fffff59g1",
  "0/7bg10/d9g16/dg17/7g18/bg232/7ff7g29/7ff7g14/7g19/77ff7ffffffff7g26/7ff5fffff3g17/bff",
  "ffffff7g32/7ff7ffffffffdg11/bg125/5fffffbbg11/dffffbfffff59f7fffffff5g11/7fffffffffbff",
  "7g11/dg10/dg18/7g16/7fffffffff7fffff7f77ff7g25/7fff7g13/7fff7g33/bfffbfbffffbffbfb7bfb",
  "ff3g29/7g16/bfbg28/3g10/5ffffffbffff37fffff3g16/77g34/dbg24/dg61/7g38/dg12/bffff9bffff",
  "bfffffddffff9g11/ddffffdg24/bg10/bg239/1g11/9bffffbg10/71g11/dfffffdffffffffbg14/dbfff",
  "3fffbffbg12/bf3fffbfffffbfffffbfbg11/bfffbf3fffff3g29/7g17/7g49/7fff7fffff7f5dff7fdfdg",
  "33/7fff7g19/dffffff7g11/7g11/7ffffdfffffdfffffdfffffd7g11/7g10/d7g10/dg12/7bf3fdd9ffff",
  "dbfffffffff15g11/79f7ff7ff3fffffff9fffbg25/15bg10/dg56/7fffffffdfffffdg40/"]

/-- Packed bitset 32 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask32 : Nat := sunMask% [
  "g13/bfbg75/bfbfffbfbg21/d5ffffffdg28/dg17/5g11/7g10/dg138/7ffffffbfffffffff33bffffffff",
  "fbfbfbf77ff3f7fff7fbfffff77g10/77ff7fffffffffbg23/bg11/bfffffbfbg11/7g11/bf7g11/7g15/7",
  "g13/7fff3g61/7fff7g44/dg23/b9fffffffff7fffffffff7fffff7g11/7fffffff57g30/bfffdbg17/dff",
  "fff9g22/bfbg76/dfffffdffffffbg55/7g15/bg28/dg17/bff3fffff3ff1ff3fffff7g17/bfffff7g17/b",
  "g27/9g23/bg53/bg265/7g17/7g19/77ff7g38/5fffff7g26/7g32/7ff7g146/7fffffbbg11/dffffbffff",
  "ff9f7fffffff5g11/7fffffffffbff7g41/7g26/7fffff7f77ff7g25/7fff7g17/7g33/bfffbfbffffffff",
  "fbfbfbff3g29/7g16/bg30/7g22/3ffffff7g16/77g60/dg61/7g38/dg18/bg16/dg17/dg24/bg250/1g12",
  "/bffffbg10/71g17/dffffffffbg19/bffffffbg12/bfbfffbg25/bfffbf3fffff3g47/7g49/7fff7fffff",
  "ff5dff7g37/7fff7g26/7g11/7g16/dfffffdg11/d7g11/7g10/dg27/bfffdg15/15g12/df7ff7ff3g107/",
  "7g54/"]

/-- Packed bitset 33 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask33 : Nat := sunMask% [
  "g13/bfbg75/bfbfffbfbg21/dfffffffdg37/7g31/dg138/7g16/bbg10/3fff3ff3ff3fffffffbfffff77g",
  "22/bg25/bg11/bfffffbfbg23/bf7g11/7g29/7fff3g61/7fff7g44/dg23/b9g25/7g19/57g30/bg22/dff",
  "fff9g100/9dfffffdffffffbg75/9g24/dffffffffbg17/bff9ffbg23/bg51/9g23/bg53/bg283/7g278/7",
  "fffffbbg11/dg11/9f7fffffff5g11/7fffffffffbg25/dg51/7g49/7fff7g37/bg11/bfffbff3g46/bg30",
  "/bg22/3g23/77g34/dg25/dg100/dg12/bfffffbg16/dg42/bg250/dg11/dg17/5g17/dg28/7g19/bfbfff",
  "bfffffbfffffbfbg15/bf3fffff3g47/7g49/7g11/5dg40/7g23/dg35/dg17/d7g34/dg165/7g54/"]

/-- Packed bitset 34 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask34 : Nat := sunMask% [
  "g13/bfbg27/bfbfbg13/bfffbg25/bfbfffbfbg22/5ffffffdg28/dg17/5g23/dg137/7g28/7fff7ff7ff7",
  "f7fff7fffffff77g48/bg11/bfffffbfbg23/bf7g11/7g29/7fffbg98/dg11/dg23/b9g45/57g30/bffffb",
  "g17/dfffffdg22/bg78/dfffffdffffffbg71/bg28/dg26/3ff1ff3fffff7g17/bg51/9g23/bg53/bg283/",
  "7g62/5fffff3g26/7g56/bg125/7fffffbbg11/dg11/9f7fffffff5g11/7fffffffffbg14/dg150/bfffbf",
  "bfffffffffbfbfbff3g46/bg53/3g23/7g35/dg25/dg430/1g12/bg16/1g17/dg23/dg11/bg12/bfbfffbf",
  "ffffbg23/bf3fffff3g47/7g49/7fff7fffffff5dff7g37/7g30/7g47/7g200/7g54/"]

/-- Packed bitset 35 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask35 : Nat := sunMask% [
  "g13/bg47/bfffbg25/bfffffbg25/dfffffdg37/7g170/7g28/7fff7ff7g16/77g50/7g17/bg25/7fff7ff",
  "fffff7g29/7g102/dg11/dg11/7g11/bdg45/57g35/bg17/dfffffdg22/bfffbfbbg71/dfffffdg95/7ff7",
  "ffffffff9ffffffffbg14/5ff3ff1ffffffff7g17/bg14/dg36/dg23/dg286/7ff7g32/7g14/7g278/7fff",
  "ffbg12/dg10/5df7fffffff5g11/7fffffffffbg14/dg10/dg143/bg12/7fffff3g46/bg41/dg11/3g23/7",
  "g35/dg25/dg100/dg35/9g11/ddg280/5g11/dg17/5g11/dfffffdg23/dg26/3g17/bg17/3g103/7g11/7g",
  "41/7g30/7g23/7g23/7g208/dfffffdg40/"]

/-- Packed bitset 36 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask36 : Nat := sunMask% [
  "ffffffff7b73f3bbg34/3f7fffff77fbff7g26/bbbfff7ff7fffbf7g14/dfdfffffdfffffff7g19/dfffff",
  "dfff7fffffffdg23/dfdfffffdg129/99dffff9ddbfffffff99dfffffffffbfffff99fdbfffffff9dfdffd",
  "ffdg20/99ffffbfdfffdffdg10/bf3fffbfffffbf3fffbg21/bfffbf7fff7fffffff7g29/3ff7fffff77g2",
  "2/77f7ff77fdg65/7fdg16/7bg10/b9dffffbfff99dfffffffff31fffffffdffffffff1dddff55fdg28/dd",
  "ff3bg17/dfffffdfdbg19/b9fdffbbffbffffffffdfdg12/bg13/b9fffffffdg15/7b7ff1df7fffdd57fff",
  "b77g19/9dfdffffffffddfdg26/bfbfffffddff1ff57ffffffff7f77ffffffff1f53ffff73g16/dfff1f53",
  "ffff77g32/9g13/57fffffffffbfbfffffff7f9d3f7ff73g15/9dffffffff5ff57f7g29/df9fffffddff5f",
  "f57fffffffffbfff5fbfff7g26/dffdffdff7g11/5g23/dg14/dg117/7f77fffffff7ff77g20/7f5ffffff",
  "fffdf57ffdf5fffdfdg29/dg237/9fffffbbdfffffffffddg10/99dffffffffdffdffffffffdffdffffffb",
  "g14/ddfffffffffddfdg45/7f7ffffffff7fff7ffff7g54/bg13/7ff7ffbg11/77fffff3f73g10/7g32/3g",
  "18/7ff7ffbbffffbbfff7ff77fbfbfffffffff33b7g56/7ff7g22/df7g28/5fffff5g47/77g14/99ffff99",
  "5ffffbf3ff9bg10/1d7fff1ffbffff57ffdd7g28/bfffffdg243/75g11/ddg16/5ff7ffffffffdfffffdg2",
  "3/ddg13/7fffffffffb7ffffbffffff7ffffb7g16/b7fffff7fffff7g34/bffffff7fffff7g26/7ff7g14/",
  "7g11/7ff7fffffffff7f5g26/7ff5g15/7ffffdfffff7fffff7g17/77ffffdg11/7ff7ff57f5g26/7ff5ff",
  "5g15/3f5fffff7ffd3f7fff7f9g14/dffdffd7fdffdfffffdfffffdg20/9ffffffffdg28/dfffffffffdg1",
  "3/dfffffff7fffffffdfdfffdg40/"]

/-- Packed bitset 37 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask37 : Nat := sunMask% [
  "g13/bfbg75/bfbg27/dfdfffffdg27/dfffffdfff7fffffffdg23/dfdg239/bg11/bfffffbg27/7fff7fff",
  "ffff7g29/3g126/7g11/bbfffffffffbg11/7g23/57g53/dfffffdg41/dg14/bg44/dfffffddfffffbg100",
  "/dffffffffbg20/9g41/9g24/bfbfffffffff9g23/9fffffffff7fff7g272/7ff7g32/7g11/dff7fffffff",
  "fdg269/dfffffbbg11/dg10/d9fffffffffdg21/bg14/dg10/dg143/bg11/77fffff3g46/3g30/bg22/3g8",
  "5/dg100/d9g11/bfbfffbg10/5dffff1ffffffff7ffddg29/bg250/dg11/dg17/5g11/dfffffdg23/ddg23",
  "/bfffffbg11/bg17/bg105/7g11/7g41/7g53/77g22/77g214/dg40/"]

/-- Packed bitset 38 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask38 : Nat := sunMask% [
  "g121/dfdfffffdfffffff7g19/dfffffdfff7fffffffdg23/dfdfffffdg247/7g29/bf7fff7fffffff7g29",
  "/3fffffffff7g23/7f7fff7fdg65/7g53/7dg16/5ddfff5dg30/dg22/dfffffdffbg20/dg17/dg14/bg44/",
  "dfffffddf7fffff7g20/dg56/7g20/dg29/dg41/dg26/bfffffff7fff7f7fff3g25/dg35/dg11/5fff7g13",
  "/7fffff7g29/dfffff7g11/5g23/dg132/7ff7g11/7g20/7g11/dff7ffffffffdg288/dg11/dfffffffffd",
  "g11/dg25/dfffffffffdg59/7fff7g73/7g17/77fffff3ff3g43/3g35/7fff7fbg11/3g85/dg85/7g29/3g",
  "14/5dg13/7ffddg35/dg243/75g11/ddg16/5ff7ffffffffdfffffdg23/ddg13/7g133/7g17/7g11/7g12/",
  "7g28/7g29/7fffff7g17/77g16/7fffff77g28/7fffff7g133/dfffffffffdg13/dfffffff7fffffffffdf",
  "ffdg40/"]

/-- Packed bitset 39 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask39 : Nat := sunMask% [
  "g121/dg35/dfffffdfff7fffffffdg23/dg243/7g43/7fff7fffffff7g29/7ff7g29/7g76/dg16/7g11/bd",
  "dffffffffbg11/7ffffffffdg14/57fdg28/ddffbbg17/dfffffdfdg20/bfffffbbg26/bg22/dg15/7ffff",
  "fdf7fffdfdg27/dfdg46/ddfffffdfffffffff7f77ffffffff9fdffffffbg20/9ffffffff7g32/9g13/dg2",
  "2/dg23/dg53/dg21/dg35/dffdff7g11/5g23/dg14/dg117/7f77g32/7g14/7g278/dfffffffdg10/dg10/",
  "ddfffffffffdg14/dffffffbg14/dg10/dffdg140/bg11/77fffff3f7g44/3g53/3g85/dg30/5g84/bg14/",
  "5dffff1ffffffff7ffddg35/dg244/5g11/dg17/5g11/dfffffdg23/dg25/7g41/7g98/7g11/7g14/dg26/",
  "7ffdg51/7g23/7f5g29/5g176/dfffffdg40/"]

/-- Packed bitset 40 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask40 : Nat := sunMask% [
  "g157/dfffffdfff7fffffffdg23/dg243/7g11/7g25/bfffff7fff7fffffff7g39/7g23/7f7fffffdg65/7",
  "g30/bg10/bbdfffffffff3bg16/9fdfff5g31/dg22/dfffffdffbg20/9ffffbg27/bg38/7fffffdfffffdg",
  "29/dg11/dg36/dfffffff7ffffffff7ff7ffffffff5ff7g26/dffffffff7g47/7g25/7g131/dfffff7g11/",
  "dg23/dg132/7ff7g11/7g20/7g14/7g297/dg11/dfffffffffdg11/dg25/dfffffffffdg48/7g74/bg31/7",
  "7fffff3g46/bg21/7g13/7g17/3g171/7g44/1dffff1ffffffff7ffddg280/5g12/dg16/dg11/dfffffdg2",
  "3/ddg13/7g133/7g17/7g53/7g35/7g17/77g22/7g29/7g149/dg13/dg15/dfffffdg40/"]

/-- Packed bitset 41 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask41 : Nat := sunMask% [
  "48f9f7131bf78000f7fe88fb0040f31911ff444effffffffa800f375d7f7ffffff00fff700f9f3410fff51",
  "13f78080ff64f4ff0900f37dfdff44cef7f44cf7feccff445cf7ffffff454cf75f4fff7d5dff544ff76fee",
  "f7644ff7ffffff446eff555ffff55df744fcf7cdccff7dfdf7115bf39159f7ff79f33159f3f959f7f77ff7",
  "5159ff3b59f3555ff711f9f3115ff3f1f9fbf1dfffffffff9159f731f9f311f9f3ffffffe88afa8888fefe",
  "8ffbc8c8fa88f8facccefeaaaaffaa88facccefe88c8fa88cffff8f8fa888aff9d9bff8888fec8fffa89c8",
  "fa1ff9f7200af68409f6f64cf7804af75919f366eff622aaff2808f2644ef60fccf2004ff301f8f2000bff",
  "111bf7a22aff20f8fa0908f20ff9f722faf3fffffffe08f38049f7080ff34f4cf78a8aff2808f35d5ff700",
  "ccfbffffff08f8fb000aff111ff7ffffff04fff3f32af3fefff676fef6d5d5fff6f6f755d4f65fd4f654dc",
  "f7d4d4ff7df5f75fd6f6f4d4fed4dff754fef6ffffff55dff7f6f6f654fcf6ffffff08f9fe0002ff8000f6",
  "f755fb0060f20810f266fef60400ff3af2f34e46f664cff6ffffff00f8f20802ffffffff8010f614f0f6ff",
  "fffff9f9ff5557f79d99fff711f311d1f33b33f3575df79931ffb999fbffffff9df9fbf37ff311f9f3f113",
  "ff1113f7b131f7ffffff1131f399f9ffffffff80f1f6f765f7f261f2dd75f7feeffe99f9ffa831f2c467f6",
  "b2e3f2906ff3ffffff8cabff9533f78223f682f1f289f1f248fff6400ff2c20ff6f60ff3f04ff2480ff244",
  "4ff6f88fff7f1ff3445ff640cff2626ff340fff2d99fff511ff7c00ff644fff2418ff219fdf71113f38010",
  "f6f680f340c0f60810f2444cf64cf4ff3800f26666f611d1f3204ff30ffcf21f93ff1553f7cc44f608f0f2",
  "1f15fb0ff9f60f02f38ffff6ff0ff3cff6f6ff02ff4f4df60f00ffffffff7f66f60fc8f20ffff30ffaf22f",
  "12ff9f9bffaf0ff60ff8f62f02f24cfdf60403f2fffffff70ff3ffffff0e00f2644cfe0c00ff6c00f25d5f",
  "f704c0f2064ff3fff9fb0402ffffffff8400f6f4f0f2ffffff4cfdf64446f6f444f6f644f744f4f66e76fe",
  "cccefe4444ffeeeefe5557f7ffffff44fff766fef64447fff557ffcf74f64ff4f65544f6g108/88f9fe88f",
  "afaf8fafefef8ff88f9fa8afcfaccfcfe88f8ffa8f8faccfefe99f9fb99fffba8f8fa88faffbbfbff8ff8f",
  "fcdfcfe8ff8ff5bf9f7ffffff8facfefea8ff0860f20820f2656cf61820ffffffff4466f60fe0f3056fff0",
  "0f8ff98aaff13b3f7a226f633f3f30520f2affff62226f2a227f6f666f72266f22ff6f2666ef66666ff2a2",
  "6f2e666f622eef2ffffff22feffaafeff3377f7a226feffffff2326f26afff67322f2e222f6feaafb6262f",
  "27b33f3666ff6e2f2ffefeffef666g15/2faf26222ff773bf7ffffffeafafa7f66f60af9f6fffffff200f6",
  "f708ff8240f22a00f2ffffff0200ff2f00f24646f6fffffff24ff38af8fa0612ff333bf78204f68af8faf3",
  "22f20cfbf60c03f6ffffffff80ff8c41f22ea2f24e4cf60c00ffffffff5ff6f61dd5fbfefffbffffff2c02",
  "ff1df3f78c00f78ffafa0d0ff288f9f62222f28000fff600f30040f2ffffff666ef6262fffb9f9fb4c47f6",
  "00e0f2ffffff00fbf60002ff1113f78490ff00f4f24544f6f8ffff200fff80fffff71fff444fff0c0fff4c",
  "4fff010fff6fffff444fff80cfff404fff08fffff00fffffffffa62fff04ffffa98ffffff9f6f35bf3f244",
  "fef640f3f242f2fac8faf64ef6f340fffef0f2fefefff2dff2f2dff3f2faf3f252ffff5ff7f240f6faf8fe",
  "f344f24ffdff0f0aff8f00ffff0fff1f51ff0f80ffcfccff1f11ff2f18ff4f46ffffffff0f4fffffffff0f",
  "03ff9f9fff8f10ff4ff4ff0f00ff4cfdfecdcefed4c4fff744ff46f4fe4c64fe544cfee667ff6cc4fe6666",
  "fe54c4fe444ffff4fcfef4c6ff7777ffcf4ffec4f6fe4f66ffeafbff8003f2fffffff603f38141ffffffff",
  "c44df6f001ffe801ffef67f780c1f2805ff380f9f2fffffff373f78001ff80f1f28101f2ffffff8022f291",
  "11f7f624f38040f2fa62f2f44cf60000ff7d55f74cf6f60ff0f2024ff3ffffff0202ff1113f78f0cf600f1",
  "f2f9c0f248f9ff4113f2c001f6f600f3ffffff4c44ffd55df7c8a8ff6800f24547f640c0f2755ff340f8f2",
  "400ffff333g14/6900f2"]

/-- Packed bitset 42 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask42 : Nat := sunMask% [
  "8f9f71113f38000f7fe88fb0040f31911ff444cf7ffffff2800f35557f7ffffff00fff300f9f3000fff111",
  "3f78000ff44f4f70100f35dfdff444ef7f44cf7feccff444cf7ffffff444cf74f4fff7d5df7444ff76feef",
  "7444ff7ffffff444eff555ffff55df744fcf7cdccff5dfdf7115bf39159f7ff59f31159f3f959f3f77ff71",
  "159ff3959f3555ff711f9f3115ff3f1f9f3f15fffffffff9159f711f9f311f9f3ffffff888afa8888fefe8",
  "ffb88c8fa88f8faccccfeaaaaffa888facccefe88c8fa88cffbf8f8fa888aff999bff8888fe88fffa8988f",
  "a1ff9f7000af28008f6f64cf70048f31919f3666ff6222aff2808f2444ef60fc8f2004ff300f8f2000bff1",
  "11bf7a22aff00f8f20108f20ff9f722faf3fffffff608f30048f3080ff34f4cf78888ff2808f3555ff700c",
  "8f3ffffff00f8f3000aff111bf7ffffff00fff3f32af37efff676f6f6d5d5f7f6f6f754d4f65fd4f654dcf",
  "754d4ff7df5f75fd6f6f4d4f654dff754fcf6ffffff55dff7f6f6f654f4f6ffffff08f9f60002ff8000f6f",
  "711f30040f20800f266fef60000ff2af2f34446f644cff6ffffff00f8f20002ffffffff8000f600f0f2fff",
  "ffff9f9f75557f79999fff711f31151f33b33f3555df71111ffb999fbffffff99f9fbf37ff311f9f3f113f",
  "f1113f79111f7ffffff1111f399f9f7ffffff80f1f6f665f7f061f2dd75f7feeffe99f9ffa821f2c467f6a",
  "2e3f2806ff3ffffff88abff9133f78021f680f1f281f1f248fff6400ff2c00ff6f60ff3f04ff2480ff2444",
  "ff6f88fff7f1ff3444ff640cff2626ff340fff2d99fff511ff7c00ff640fff2410ff219f9f71113f38000f",
  "6f600f30040f20800f2444cf644f4ff2800f26666f611d1f3004ff30ff8f21f13ff1113f7c444f600f0f21",
  "f11f30ff9f60f02f38ffff6ff0ff34ff4f6ff00ff4f4cf60f00ffffffff6f66f60fc0f20ffff30ff8f20f0",
  "2ff9f9bff8f0ff60ff0f20f00f24cfdf60402f2fffffff60ff3ffffff0c00f2444cf60400ff2c00f2555ff",
  "704c0f2044ff3fff9f30402ffffffff8400f6f4f0f2ffffff4cfdf64446f6f444f6f644f744f4f66e66f6c",
  "cccfe4444ffeeeefe5557f7ffffff44fff766fef64447fff557f7cf44f64ff4f64544f6g108/88f9fe88fa",
  "faf8f8fefef8ff88f8fa88f8faccfcfe88f8ffa8f8faccfefe99f9fb99fffb88f8fa88faff99fbff8ff8ff",
  "ccfcfe8ff8ff19f9f7ffffff8fa8fefea8ff0060f20820f2446cf60020ffffffff4466f60fe0f3006fff00",
  "f8ff88aaff1133f7a222f633f3f30120f22ffff62226f2a226f6f626f32266f22ff6f2666ef66666ff2a26",
  "f26666f622e6f2ffffff22feffaafeff3337f7a226f6ffffff2326f26afff66222f2e222f6feaafb6262f2",
  "7b33f3666ff662f2ffefeffef666g15/2faf26222ff7333f7ffffffeafafa6f66f60af9f6fffffff200f6f",
  "600ff0240f20a00f2ffffff0200ff2f00f24646f6fffffff24ff38af8fa0202ff3333f78200f68af8faf32",
  "2f20cf9f60c02f2fffffffe00ff0c40f22e22f24c4cf60c00ffffffff4ff6f61dd1f3fefff3ffffff0c02f",
  "f1df3f78c00f78ff8fa0d0ff208f9f62222f28000fff600f30040f2ffffff666ef6222fffb9f9fb4447f60",
  "0c0f2ffffff00f9f20002ff1113f78000ff00f0f24544f6f8ffff000fff80fffff71fff444fff080fff444",
  "fff000fff2fffff444fff00cfff004fff00fffff00fffffffffa22fff00ffff898ffffff9f6f353f3f240f",
  "6f640f3f240f2fac8faf64cf6f240fffaf0f2fefefff2cff2f24ff3f2f8f3f242ffff5ff7f240f6faf8faf",
  "340f24ffdff0f02ff8f00ffff0fff1f51ff0f00ffcfccff1f11ff2f00ff4f46ffffffff0f4fffffffff0f0",
  "3ff9f9fff8f00ff4ff4ff0f00ff4cfdfecccefec444fff644ff44f4fe4c44fe444cfe6667ff6c44fe6666f",
  "e44c4fe444ffff4fcfef446ff7777ffcf4ffe44f4fe4f44ffaafbff8003f2fffffff601f38041ffffffffc",
  "44df6f001ffa801ffef67f780c1f2804ff380f9f2fffffff333f78001ff80f1f28101f2ffffff0002f2911",
  "1f7f600f30040f2fa22f2f44cf60000ff7d55f744f6f60ff0f2004ff3ffffff0002ff1113f78f00f600f1f",
  "2f100f248f9ff4002f2c000f6f600f3ffffff4c44ff555df7c888ff6800f24447f640c0f2515ff340f8f24",
  "00fff7333g14/4100f2"]

/-- Packed bitset 43 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask43 : Nat := sunMask% [
  "dffff7bf5bf79519fffff9fbffffff9919fff5dg10/d5df3f5dff7g12/9ff9fbd1ffffd31bf7999bfff5fd",
  "ffb999fbg11/7fffdfffffdg17/df7dffffffdffffddfffffffff7g18/ddfffffdfdfffffdfffdfdffffff",
  "ff7f5ff3975ffffffff3g13/77ff7f37fffbf5ffbffdff7f7fff77b7g10/3g10/9bdfff73ffffbffffbg11",
  "/bfdfffffffffbg12/ddffffbbffffbffffbffffffb9ffffddfffffdffffb9ffffddfffffdffffd9ffff99",
  "fffbffffff3f7bffb73bfff7fdffffffff5b19fb77ffffb3ffff3f5ffb7fffff3fddff375fff9dfffb51fb",
  "ff131fffffffff71f9ffbfbffbfffff7fffff7fffffffffdf7fffffffd5ff77f7ff7ffffff7f7ff75dfff7",
  "75ddffffffffddfdffffffff555ff7g24/7fffffd5ddg20/55fdffd5ffff7ffdff5fdffff5ddfff5dfffdd",
  "g10/55g10/55fdfffffffffbffff7fffff959bg14/199bff77ffff95dfff3ffbff7fdfff75dfffffffff9d",
  "fbff19bbffffffff9b9fff55fbfffffffff9ffff7f7fffdddffff7f9fffffffffbfbff575dfffffffffddd",
  "fffffffffdfbg11/9ffff7bff515bfffbfbg122/ddfff77ffff3d7fffff7fff3ffffff59fff3fffffff9ff",
  "ff7ffff375fff771ffff73g11/9ffff51fff7ddffff7fffffd9fffb99ffffbffbffd5f9fffff9g14/d5fdf",
  "fddffffbdf9fff7ffffb1f9ffb1ffffdffdff9ffbff95fbffddfdfff9ffff9ffdg116/7f5ff7fffffff7ff",
  "f7ffffffdf5dff75ddffdd5fffffffff5ddff7f7fff7ffdfffffffff557fffffffffddfdfff5g235/bg11/",
  "dg11/dfffdfdfff9fffffff9fffdfffff9fdfff9fffffdf9fbf9fbfffbfffffffdfffdfdfffff9ffdffff7",
  "ffffffdffdfffffdffffffffddfdfff57df7g13/5fff7ffffffd57fffddfdg13/7fffffff7ffffddffffbf",
  "fff7bffffbb73g15/3ffff3777ff7f77fffbf7ff3ffffff33fff7ffffffbfffffbbffff337ff7bfbffffff",
  "fffbbbffbfbfff77f7ff3ffbbfffffbfbffffff7b3bf3777ff7f3g31/bfb733bfff73bfffffffffbfbffff",
  "ffffdg12/73bfff7f9ffffffff7b19f3ffffffd3dffffff9ff57dff7fffffff37fffdff9ff573bffffffff",
  "db9dffdbf9fffbbbfbbdfff73f7bf7fffffffff9ffffffff3fbbf7ff7df7bd7fffffffff7ffff73dfdg15/",
  "d3bffffffffbdfdfffffbffbdbffbg109/bffffbfffff9g17/9d9fffddffff9fdfffffffffdfdffff9ffff",
  "dfdfff9dfffff9bfffffffffbfbfffddffffbbbffffffff7ff5ff7f7fffff7fdg10/ddffff5ffff75g17/d",
  "ff7f7dg17/5ff7ffddfffffdfffffdffdfffff3f5bffffdbg14/1fdbffdfdfffbf7fffff5bffdfdfffffff",
  "ff9g11/5fffffffdfff9ffbff5fffffbffbg10/dfffd5dffff7fdffffffff7d7fff55fdfff77ffffdfdff7",
  "7g23/5ffff777fffffffffd7g18/7ff7g11/7g12/df7ffffd7ffffdfffffffff7fffff7fd7fffdg13/7ff7",
  "ddg10/ddg113/dffff7f5g12/dffffffff5d5dffdf5df7fdffff7d5df777fffff5ddf7755fffffffff557f",
  "ffff7g16/dfdff"]

/-- Packed bitset 44 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask44 : Nat := sunMask% [
  "dfffffbfffffdffdfffff9fbg14/dg11/dfffffdg15/dffdfffbg10/9bfbfffffdg19/7fffdfffffdg19/7",
  "g12/dg38/dg11/dg13/3d7fffffffff3g29/bffdff7f7ffff7b7g10/3g10/9ffffff3fffffffffbg11/bg2",
  "4/dfffffbbfffffffffbffffffbbffffdg12/bg16/dbfffffbfffbffffffbg12/7fdffffffffdffdg16/df",
  "fbg12/b75ffffffffbg19/7g31/df7g12/7f7ff7g12/dffff777ddg50/7ffffffffdg20/5fffffd7g10/5f",
  "dfffffdffff7ffffdg23/5ffdg20/d7g16/bffbff7ffffff7dfffffffff7fdfff77dfffffffffbffbff7bg",
  "10/9bffff57fbg20/dffffff7f9g14/5g26/bg11/9g140/dffff77fffffdg17/7g12/bg10/77fff773ffff",
  "73g11/bg16/7ffffffbfffbg239/7fffffffffdff7fdfffff5fffffffff7fdff7ffffffffdfffffffff7f7",
  "g12/dg305/9fbg27/9ffdffff7g24/dffdffff7g16/7fff7ffffffd77fffdffdg21/7g40/7fffffff7ffff",
  "77fffff7ffbffffff73g17/bg23/bbffbfffff7g15/bfbffffff7ffbff7f7ff7g33/bg32/dg20/dfffffff",
  "f7ff9g10/dfffffffffd7dff7fffffff37fffdff9g15/bfdffdbfdfffbbbfbffffff7ffff7fffffffff9ff",
  "ffffff3g11/bf7fffffffff7ffff73ffdg16/7fffffffffbffdfffffbffffbffbg249/dg28/dg30/dg11/d",
  "ffdfffff7g23/1ffbffdfffffff7fffff5fffdfdfffffffff9g29/dffffffffbg14/d7fffffffdffffffff",
  "7fffff5ffffff7g11/7g41/7g21/7g11/7g12/df7fffff7g14/7ffffffff7fffdg17/dg131/7g14/dg28/7",
  "fff7fffffffddff7f5g36/dff"]

/-- Packed bitset 45 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask45 : Nat := sunMask% [
  "g15/9fffffbfbfffffffff9g17/dg23/9fffbfffffbfbg11/dfffbbffbg41/7g51/dfffffdfffffdg25/7g",
  "14/7ff7ffffffff5fffffdff7g19/3g17/3g21/bg11/bg19/bfffffffffbg43/bfffffbfffbffffffff7ff",
  "ff77bg17/dg16/dg12/dffff5g16/bg11/7fdg31/7g14/7g11/7ff7fffff7fffdg11/dg45/7dg28/7g53/7",
  "g11/bg12/9bg17/bg10/dg11/dg18/bfffbbg18/bg16/7fffffdffffffbg11/bffff5g11/ddg11/bg11/9f",
  "fff7ffffbfbfffffbg145/bg19/bg35/bg23/bfffbg15/bg45/bf9g33/bg141/7fffffffffdg10/7g14/7g",
  "20/7g12/dg281/bg23/bg65/dg21/7fff7ffffffff7ffffffdg154/bbfffffffbfffffffffbffff7ff7g33",
  "/bg10/bg12/bg29/bg11/bg10/dg10/7dff7g20/bg16/bfbfffbbffbg44/7g14/7fffdg29/dg10/bffbg22",
  "4/5ffff7g19/dffff5ffff75g48/dfffffdfffffdg10/5fffffdg29/7fffff5fffffdg182/7g14/7fffff7",
  "g14/7g164/5g29/5g11/5dg11/dffff5g39/"]

/-- Packed bitset 46 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask46 : Nat := sunMask% [
  "g13/d9dg33/ddffffddg34/99ffffdfdg57/dfffffdg35/dfdfffffdfffdg15/bg11/bg19/bfffffffffbf",
  "ffffff7g35/3g21/bfdfffffffffbg19/bfffffffffbfffffffbfffffdg23/dfffff9fffff9g12/7fffff3",
  "g17/9g10/7ffffff5g16/75g28/1g33/7fffffffdg23/dfff7f7g89/5g12/dffff7ddfff5dg28/dfdg21/7",
  "dg16/b9g10/7dg11/dffff7dg28/b9ffff7g18/7fffffdg34/ddg176/bg11/7g19/9fffffffff3fdg35/dg",
  "11/9g47/dfffffdfffff7g11/5g23/dfdfffdg141/7ffffffffdg11/5g11/dff7f7ffffffdg28/7g259/dg",
  "21/dg11/dg95/7fff7g61/73g28/77fffff7ff3fffffff3g54/7g22/bbg10/3g96/9dg10/dg11/dff7g32/",
  "9dfffffdffffbg35/bg10/d7g14/7fffdg27/dfdg262/ddg28/dfffffdg23/ddg135/5g29/7g11/7g41/7g",
  "18/7g14/7g20/7ffffdfffffffff7fffffffdg156/7g22/ddg10/dffffff7ff7ffffffffddfffd5g39/"]

/-- Packed bitset 47 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask47 : Nat := sunMask% [
  "fffff7ffffffff7dg33/dfff7f7fff7g31/dfffff5g75/7g25/dfdfffffdg51/bg17/7g29/bfffff3g21/b",
  "g11/bg19/bfffffffffbfffffff9g35/9fffffbfffbffffffff7ffff73g17/9g10/7g24/5g28/1ffffffbf",
  "fffffff7g17/7fffffffdg27/7f5fdg57/7g29/5g17/5ffffffdg28/5fdfffffffffbg12/9g16/d9g10/dd",
  "g11/dffffdg29/b9ffffdg24/dg34/dg11/dg177/bg19/9fffffffffbg49/bfffbg43/dg17/dfdg27/dfdf",
  "ffdg126/7g14/7ffffffffddg10/5g11/dff7f7fff7ffdg24/dfff7g269/9g17/bg51/7g49/7fff7g59/bg",
  "31/77fffff7ff3fffffff3fff7g37/bbffbfbfff7ff7ffbffbffffffffbffffffffbg10/3g77/7g18/9g10",
  "/3dg10/7dff7g31/b9ffffbffffffbffbfdffffff7g23/bg11/7g14/7fdfdg27/dfdg123/bg29/ddg11/dg",
  "11/dffff9g51/7fffffff7g19/dg59/dfffffdg16/7g41/7g70/7g17/dg11/77g10/7g41/7g18/7g14/7g1",
  "9/d7ffffdfffffffff7g157/dffffff7g22/dfdfffffffffdfffffd7g10/5fdffff5g39/"]

/-- Packed bitset 48 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask48 : Nat := sunMask% [
  "g14/75f7fffffbfffffff9bdffff7g10/8f5f3fff7f7g11/7fdfdfffbfffff9f7f7ffbffffcf7fff9bffbf",
  "ffdg35/df7g23/7fffff7g13/dfffffffdfffefdfffdfdfffdfff7ffffffff5ff7fffff7fffffffdffffff",
  "7ff7f9fffffb7fffff7ff7fdfffffffff7fffffffbdg11/5ffffbfffffdg15/eg11/bfffffffbfffafffff",
  "efbfffffbfffafffffff9fffafffffffdg11/dfffffffffef9fffff9fffbffffffffdfffff9g16/b9g10/a",
  "bg34/bfffff99g10/afffffbfffffffff7g17/7fffffffddfffff5cfffefffffd7df7ff5ff7fdfdg11/dff",
  "ff5ffffd5ff7g23/7ffffffffdg17/dfffffdffffdfffffdfff7fffff7fdffffffdffffdg11/ddff7fffff",
  "ffdg11/8ffffff5ffffe17fffff7fffffffff99g10/c9g11/56g21/b1g11/9ffffcf7g16/dfffff9g16/bb",
  "ffffffdfffffffffdfdfffffffffdfdg11/dffffdffffbbffffffdg10/bg119/5ffffefff6fffffbffffff",
  "f89ffafffffff89ffffffffbfedffeg11/bfffffffb9fffff1ff7ff3ffffcg23/e9efefffffbfffffffa9c",
  "g15/efffefefefef9fdfbffdffbffffffff9ffffdffffffdcfef8fdffff9g119/5g14/3fffffffe9cfffff",
  "efffc1ffffc7cffff5ff7fefff3ff5ff7ffffffff1g11/1cfffcf7fffffffffcfffffffffefefdfeg13/ef",
  "efefffefefffffffefefeg31/dfffffffcfffffdg131/efefffeg11/efafffefef9fffffbfefffffffef9f",
  "ffbfffffbfdfffffbg25/efffbfff7g25/ebffefffffeg15/7f6fff7ffff7g16/bb7f7g14/bffbg109/aff",
  "f7ff7fffffbefffffefbfffffffbbffbff7ff7g14/76g21/bffffff3ff7fffffffafffffffefffefffefff",
  "ffffedff6g13/a9ffafffffffa9g10/edff6g20/9g11/9ffefafffffbbffbfcffffffdg12/eg10/befeff5",
  "cf6ff1g12/ef6fdfdg28/1cfffffffffddffbf8fdfeffffffff15fffff6f3g14/7ef6ff3ffff9fdffff57f",
  "6g13/dffffff7ffff917f7ff9dfff8f5fffffffff9ffffffdg22/ddfffffdfffff9g16/9g11/dfffffbdg1",
  "6/dfffff99ffffffdffff5ffffffcfffff6fffffffffbfcffff5ffffb7ffffef6fffefefffeg24/5ffffff",
  "cfffefdffffdcg10/5fffff1g17/9g17/7fffff5g23/5fffffdg24/dffffdffefefcfffff6fffffffffcfc",
  "ffff5cfeff7ffffff4fefe76feg35/efef7fffffefffbg21/7g19/8fffffcfffffffff7fbfffafffff3fdg",
  "11/bfff7fffffff8fffffffffbg109/cffffff5g12/6fffffffffcdcffff5dfffcfffffd75fffffffffcf4",
  "ffff5g11/5g23/dfff"]

/-- Packed bitset 49 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask49 : Nat := sunMask% [
  "g149/7g23/7fffff7g21/dfffffdfffffdg40/7ff7g37/bg17/bg33/bg19/bg53/bfffffbfffbffffffffd",
  "fffffdg64/bffffffdg59/7g11/7ff7ff7ff7g20/7fffff7ff7g104/dg22/bffffff7fffff17g28/dg11/5",
  "g22/b3g18/7g16/dfffff9g36/dg11/dg21/bbffffffdg130/5g14/bg19/bg12/dg14/bfffffffbbffffff",
  "ff7g32/bffffffffbg37/bfdffffdffbffffffffbg23/9g134/bfffffffffdg25/7fffff7g27/dfffff7g3",
  "03/bg29/bg57/7fff7ffff7g16/bb7f7g17/bg122/bffffffffbg14/7ff7g14/7g29/3g65/dg11/dg23/bg",
  "16/bfffffbbffbg38/7ff7ff7g14/7fffdg29/dg28/bffffffffbg62/bg137/5g24/dffff5g47/5ffffffd",
  "fffffdfffffdg10/5fffff9g35/7fffff5g23/7fffffdg130/bg41/bg17/bfffffffff3g13/bfff7ffffff",
  "fbfffffffffbg116/5g29/5g11/75g11/5ffffdg39/"]

/-- Packed bitset 50 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask50 : Nat := sunMask% [
  "g17/7g53/7g25/cg13/dg61/7fffff7g25/efdfffffdg19/7g20/7ff7g19/dg30/5g26/eg29/eg53/efbff",
  "fffbg150/7ffffeg42/7g64/dg65/cffffffdffffeg29/c9g11/dg35/dffffcg18/dfffff9g36/dg11/dg2",
  "2/bffffffdg130/5g34/9g27/bg14/5fffff7ffffdg23/ebffeg15/dg27/dfdfffffffbg23/efcfdg149/c",
  "fffffffffefffffffcfffffffffefff7fffff7g21/cfffcf7fffffffffcg11/efffeg33/eg41/efffffdg1",
  "33/eg23/eg17/eg265/eg12/beg70/7g10/efffffffefffeg11/efff6g26/9g10/edg38/efag11/eg31/ef",
  "fff7ff6ffbg14/eg32/7eg13/bg44/bg41/bffffffdfffdfdg124/5ffffffeg17/cffff5g12/eg34/5ffff",
  "ffcfffffdfffffcg16/9g35/7g35/dg172/8g27/bg25/8g119/cffffff5g24/cffff5g11/7dfffffffffcf",
  "4g44/"]

/-- Packed bitset 51 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask51 : Nat := sunMask% [
  "g97/dg103/dfffffdfffffdfffdg41/bg17/dg17/bg17/bg33/bfffffffbg11/bg17/9g35/9fffffbfffbg",
  "14/9g17/9g10/bbg34/bffffffdg10/bg132/dg17/dg10/dg17/dffffffdg28/dg11/bg12/9g16/ddg10/d",
  "9g11/dg23/bg11/dffffdg24/9g36/dfffffffffdg24/bffffffdg10/bg119/dg22/99g10/99g34/bbg16/",
  "dg71/dfdffffdg28/dffffffdg119/dg23/ddg10/dg23/dg23/ddfffdg269/9g17/9g47/bg84/bg17/bffb",
  "g122/bffffffffbffffffffbg89/dg16/b9g10/b9g11/dg23/bg11/dffffbffffffbffbfdffffffdg23/bg",
  "11/9g16/dfdg29/dg15/bg21/bg20/bg41/bg10/bg11/bg29/ddg11/9g16/9g17/bg17/dg18/dg24/dg52/",
  "dffffffdfffffdfffffdg16/bg17/bg83/dg22/dfdg17/dg99/dg53/dg119/dffffffdg22/dfdffffdffff",
  "dfffffffdfffffffffdfdffffdg39/"]

/-- Packed bitset 52 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask52 : Nat := sunMask% [
  "g31/dg65/cfffffdfffbg97/efdfffffffffdg29/dg11/dg17/dg30/dffffbfffffdg15/eg19/bffffffff",
  "feg19/dg33/ef9fffffbg35/b9g11/bg41/dg16/bg144/dg10/dg17/dg35/dg11/effffffdffffebg28/quadGeo3R07NegZ_c9",
  "g47/dffffeg24/9g16/bbg18/dg11/dg22/bffffffdg130/dffffefffeg13/b9g10/cg11/efffeg26/dg10",
  "/cg23/eg17/ebcg27/dfdg28/dffff8fdg147/efcg27/eg31/cfffdg365/efffffffffeg17/eg26/bg20/b",
  "g109/eg12/beg16/bg64/afffffffefffeg15/eg13/edg10/e9g10/efffeg32/dffefaffffffbffbfcffff",
  "ffdg24/efffffffeffdg14/efdfdg29/cfffffffffdg48/bg41/bg10/eg18/dg22/dffffffdfffff9g16/d",
  "g35/dg18/dg24/dg52/dffffffdfffffdfffffdg16/bg17/bg83/dffefefeg15/cfcffffdffefffffffffc",
  "fffefffeg35/efefffffffeg45/dg53/8g226/"]

/-- Packed bitset 53 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask53 : Nat := sunMask% [
  "g157/dfffffdfff7fffff7fdg23/dfdfffdfdg21/bg11/7fffffbg11/bfffffbg11/3g29/bfffff3fffff7",
  "g120/7ffff71fffff5ff7ffffffff9g10/3bffff91ffff5fff7ffdff7f55ffffbg23/1fffff99ff7g20/5f",
  "f7f77ffffdg65/5g23/7g18/ddfffffffff5fdfffdg11/5ddfff5dg28/dfdg21/39fffffdg10/99g10/59f",
  "fffbffffffdffff5dg10/bg17/b9ffff5g18/7fffffdfffffdg28/9dffbfffffffdfffbfffffffbg17/bg1",
  "1/1fff7g20/7ff7g35/7f7fff7g41/7g25/7g17/9g11/dg35/dg11/1g17/7g29/dfdfffdfffff7g11/5g23",
  "/dfdg58/ddg16/dg29/dffffffdffffdg11/7g11/5ff7ffffffffddg10/5dg10/dff7f7dff7ffdg23/ddff",
  "f7fdg237/bg19/dfffffffff9fdfffffffffdfffffffffbfdg25/dg58/7g10/7fff7fffff7g37/7g12/bff",
  "bf33g11/7g16/77fffff3ff3fffffff3fff3g25/bbg10/3bff7ffffffff3g11/bffff77ffffbbg10/3g63/",
  "7g14/9fffffdg11/9g11/9fffff9ffbffdff7g32/9g11/bff7ffffffff3g11/9fffff7fffffbg10/d1dg13",
  "/7fdddg165/bg17/d9g10/99g10/ddffff9ffffffdg52/7ffffff5g12/dg19/7ffffffffdff7ffdg23/ddf",
  "ffffdfffffff7g121/7ffffff5ffff7g17/77g10/7g41/5g18/7g14/7f77g16/55ffffdfffffffff7f7fff",
  "ff5g29/5ffffffdff7g131/bfffffffdg11/9fdfffbfff3f5fff7f1fdf7f5fffffbg34/"]

/-- Packed bitset 54 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask54 : Nat := sunMask% [
  "g157/dfffffdg35/dg29/bg29/bfffffbg11/bg29/bfffffbg167/bg47/bg41/dg65/dg71/dddfffddg28/",
  "dfdg22/dfffffdg10/b9g11/9ffffbffffffdfffffdg28/b9g29/dfffffdg28/9g11/dg29/bg11/dg167/d",
  "g35/dg11/dg53/dg17/dg23/dfdg154/dg11/dg11/dg11/dg288/dg21/dg11/dg25/dg133/bfbbg38/bfff",
  "ffffbg29/bbg46/bg11/bg192/9g23/9g16/dddg280/dg12/dg28/dfffffdg23/ddg279/dg17/dg29/dg14",
  "9/dg29/dfdfffdg40/"]

/-- Packed bitset 55 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask55 : Nat := sunMask% [
  "g157/dfffffdg35/dg47/bg17/bg11/bg29/bfffffbg132/9fffffdg11/9g11/bg23/dg28/9ffffffbg143",
  "/ddfffffffffdg17/dffffffdg28/dfdg22/9fffffdg10/ddg10/d9g11/dffffdg29/bdffffdg24/dfffff",
  "dg28/dg11/dg41/dg155/dg11/dg35/dg11/9g47/dfffffdg41/dfdg142/dg11/ddg10/dg23/dg23/ddfff",
  "ffdg279/dg174/bg35/bg14/bg25/bg11/bbg23/bg11/bg89/9fffffdg11/9g11/9g11/dg35/dg11/bg23/",
  "9g23/9g16/dfdg183/ddg11/9g16/9ffffffdg59/dg12/dg34/dg23/ddfffffdg267/dfffffdg47/dg149/",
  "dg11/dg17/dg46/"]

/-- Packed bitset 56 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask56 : Nat := sunMask% [
  "g157/dfffffdg35/dg29/bg47/bg29/bfffffbg167/bg23/bg65/dg109/dg27/dfdg35/dg21/b9fffffdg1",
  "0/b9g11/9ffffbg23/bg17/b9g29/dfffffdg352/dg41/dg481/dg11/dfffffffffdfffffffffbg27/dg13",
  "3/bg38/bg14/bg25/bbg35/bg215/dg23/ddg15/dddg280/dg12/dg28/dfffffdg23/ddg469/bfffffffdg",
  "13/dg15/9g46/"]

/-- Packed bitset 57 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask57 : Nat := sunMask% [
  "g277/bg29/bfffffbg132/dfffffdg11/dg22/dg47/bg144/ddg11/dfffdg11/ddg36/dg22/9fffffdg11/",
  "dg11/9ffffbffffffdg34/bdg29/dfffffdg40/dfffbg37/dg265/dfffdg41/dfdg58/ddg46/dffffffdff",
  "ffdg360/dg11/dfffffffffdfffffffffbg27/dg172/bg40/bg36/bg11/bg89/9fffffdg11/bg11/9fffff",
  "bfffffdg35/dg11/bg23/dg23/ddg15/dddg183/ddg11/9g16/9g66/dg41/dg29/dg275/dffffdg197/dg1",
  "3/dfffffffffdfffffdg46/"]

/-- Packed bitset 58 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask58 : Nat := sunMask% [
  "g157/dfdg39/dfdfffffdg39/9g11/dfffffbg11/dg29/9fffffbfffff9g143/b9g11/bfffffbg22/bg12/",
  "dg16/bbg125/ddg16/ddfffffffffdddfffdfdfffffffffdg35/dfdg22/9g16/ddg10/d9g11/dffffdg11/",
  "bg17/bdg29/ddg33/dfdfffffffffdfdg27/dfdfffffffffdg143/99g10/d9fffffbg35/9ffffbdg10/99g",
  "36/dg15/dfdfffffffffdfdfbg25/dddg10/dg47/ddg17/dg22/dfffffdffffffdffffdg35/ddg10/ddg15",
  "/dg30/ddfffdfdg257/dfffffffffdfdfffbg11/9fdfbg27/dfffffdg99/bg12/bffbg122/bg17/bg89/9g",
  "17/9g11/9g11/dg34/bdffffbffffffbffbg44/ddg15/dfdg88/bffffbg23/bg12/bg10/bg41/ddg11/9g1",
  "6/9g79/dg11/dfffffdg34/dfffffddfffffdg22/bg17/bg106/dg17/dg42/dg58/dfffffdg47/dg149/df",
  "dfffffffffdfffffdfdfffffffffdg46/"]

/-- Packed bitset 59 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask59 : Nat := sunMask% [
  "g157/dg107/bg47/bg150/9g11/bfffffbg52/bg126/ddg16/ddfffffffffdfffffdg11/dg35/dfdg22/9g",
  "16/ddg10/d9g16/dg30/dg29/dg46/dg31/dg153/99g10/d9fffffbg41/dg10/99g96/dg154/ddg10/dg47",
  "/ddg568/bg17/bg89/dg17/9g11/9g47/dffffbffffffbffbg44/dg16/dfdg88/bffffbg47/bg41/ddg11/",
  "9g16/9g293/dg60/dg58/dfffffdg47/dg149/dfdfffffffffdg17/dg46/"]

/-- Packed bitset 60 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask60 : Nat := sunMask% [
  "g207/dg105/bfffffbg143/b9g11/bfffffbg35/dg16/bg126/dg17/dg10/dg17/dg35/dg24/bg16/ddg10",
  "/d9g47/dg29/dg36/dg41/dg153/99g10/dffffffbg35/9fffffdg10/9g37/dg27/dfdfbg26/ddg77/dg28",
  "/dffffffdg40/ddg10/dg16/dg30/ddfffdg438/bffbg122/bg17/bg107/dg11/9g47/dffffbffffffbffb",
  "g44/dg16/dfdg88/bg41/bg10/bg41/dg12/9g16/9g132/dg35/bg17/bg106/dg60/dg58/dg53/dg226/"]

/-- Packed bitset 61 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask61 : Nat := sunMask% [
  "g247/bg59/bfffffbg221/bg126/ddg16/ddfffffffffddffffdg11/dg35/dfdg22/bg16/ddg10/d9g16/d",
  "g29/bdg29/dg88/dg144/bg11/dfffffbg41/dg11/9g52/dg41/dfdg106/dffffffdffffdg360/dg11/dg4",
  "7/dg262/bg89/9g29/9g11/dg35/dg11/bg47/ddg15/dfdg88/bffffbg47/bg41/dg12/9g16/9g138/dg21",
  "5/dg58/dfffffdg47/dg149/dfdfffffffffdg17/dg46/"]

/-- Packed bitset 62 in the quad geo3r07neg z certificate. -/
noncomputable def certificateQuadGeo3R07NegZMask62 : Nat := sunMask% [
  "g265/bg47/bfffffbg185/bg29/bg126/dg17/ddfffffffffddffffdg11/dg35/dfdg22/bg16/ddg11/9g2",
  "8/bg18/dg29/dg78/dg154/9g11/dfffffbg41/dg11/bg95/ddg77/dg35/dg365/dg29/dg29/dg244/bg17",
  "/bg89/bg29/9g47/dffffbffffffbg47/dg16/dfdg88/bffffbg23/bg23/bg41/dg12/9g185/bg17/bg167",
  "/dg58/dfffffdg47/dg226/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R07NegZMask0
private noncomputable def m2 : Nat := (sunMask% ["g3240/"])
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R07NegZMask1
private noncomputable def m5 : Nat := (sunMask% ["g3240/"])
private noncomputable def m6 : Nat := (sunMask% ["g3240/"])
private noncomputable def m7 : Nat := certificateQuadGeo3R07NegZMask2
private noncomputable def m8 : Nat := certificateQuadGeo3R07NegZMask3
private noncomputable def m9 : Nat := certificateQuadGeo3R07NegZMask4
private noncomputable def m10 : Nat := (sunMask% ["g3240/"])
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := certificateQuadGeo3R07NegZMask5
private noncomputable def m13 : Nat := certificateQuadGeo3R07NegZMask6
private noncomputable def m14 : Nat := certificateQuadGeo3R07NegZMask7
private noncomputable def m14c0 : Nat := certificateQuadGeo3R07NegZMask8
private noncomputable def m15 : Nat := (sunMask% ["g3240/"])
private noncomputable def m16 : Nat := (sunMask% ["g3240/"])
private noncomputable def m17 : Nat := certificateQuadGeo3R07NegZMask9
private noncomputable def m18 : Nat := certificateQuadGeo3R07NegZMask10
private noncomputable def m19 : Nat := certificateQuadGeo3R07NegZMask11
private noncomputable def m20 : Nat := certificateQuadGeo3R07NegZMask12
private noncomputable def m21 : Nat := certificateQuadGeo3R07NegZMask13
private noncomputable def m22 : Nat := certificateQuadGeo3R07NegZMask14
private noncomputable def m23 : Nat := certificateQuadGeo3R07NegZMask15
private noncomputable def m24 : Nat := certificateQuadGeo3R07NegZMask16
private noncomputable def m25 : Nat := certificateQuadGeo3R07NegZMask17
private noncomputable def m26 : Nat := certificateQuadGeo3R07NegZMask18
private noncomputable def m27 : Nat := certificateQuadGeo3R07NegZMask19
private noncomputable def m27c0 : Nat := certificateQuadGeo3R07NegZMask20
private noncomputable def m28 : Nat := certificateQuadGeo3R07NegZMask21
private noncomputable def m29 : Nat := certificateQuadGeo3R07NegZMask22
private noncomputable def m30 : Nat := certificateQuadGeo3R07NegZMask23
private noncomputable def m31 : Nat := certificateQuadGeo3R07NegZMask24
private noncomputable def m32 : Nat := certificateQuadGeo3R07NegZMask25
private noncomputable def m33 : Nat := certificateQuadGeo3R07NegZMask26
private noncomputable def m34 : Nat := certificateQuadGeo3R07NegZMask27
private noncomputable def m35 : Nat := certificateQuadGeo3R07NegZMask28
private noncomputable def m36 : Nat := certificateQuadGeo3R07NegZMask29
private noncomputable def m37 : Nat := certificateQuadGeo3R07NegZMask30
private noncomputable def m38 : Nat := certificateQuadGeo3R07NegZMask31
private noncomputable def m39 : Nat := certificateQuadGeo3R07NegZMask32
private noncomputable def m40 : Nat := certificateQuadGeo3R07NegZMask33
private noncomputable def m41 : Nat := certificateQuadGeo3R07NegZMask34
private noncomputable def m42 : Nat := certificateQuadGeo3R07NegZMask35
private noncomputable def m43 : Nat := certificateQuadGeo3R07NegZMask36
private noncomputable def m44 : Nat := certificateQuadGeo3R07NegZMask37
private noncomputable def m45 : Nat := certificateQuadGeo3R07NegZMask38
private noncomputable def m46 : Nat := certificateQuadGeo3R07NegZMask39
private noncomputable def m47 : Nat := certificateQuadGeo3R07NegZMask40
private noncomputable def m48 : Nat := certificateQuadGeo3R07NegZMask41
private noncomputable def m48c0 : Nat := certificateQuadGeo3R07NegZMask42
private noncomputable def m49 : Nat := certificateQuadGeo3R07NegZMask43
private noncomputable def m50 : Nat := certificateQuadGeo3R07NegZMask44
private noncomputable def m51 : Nat := certificateQuadGeo3R07NegZMask45
private noncomputable def m52 : Nat := certificateQuadGeo3R07NegZMask46
private noncomputable def m53 : Nat := certificateQuadGeo3R07NegZMask47
private noncomputable def m54 : Nat := certificateQuadGeo3R07NegZMask48
private noncomputable def m55 : Nat := certificateQuadGeo3R07NegZMask49
private noncomputable def m56 : Nat := certificateQuadGeo3R07NegZMask50
private noncomputable def m57 : Nat := certificateQuadGeo3R07NegZMask51
private noncomputable def m58 : Nat := certificateQuadGeo3R07NegZMask52
private noncomputable def m59 : Nat := certificateQuadGeo3R07NegZMask53
private noncomputable def m60 : Nat := certificateQuadGeo3R07NegZMask54
private noncomputable def m61 : Nat := certificateQuadGeo3R07NegZMask55
private noncomputable def m62 : Nat := certificateQuadGeo3R07NegZMask56
private noncomputable def m63 : Nat := certificateQuadGeo3R07NegZMask57
private noncomputable def m64 : Nat := certificateQuadGeo3R07NegZMask58
private noncomputable def m65 : Nat := certificateQuadGeo3R07NegZMask59
private noncomputable def m66 : Nat := certificateQuadGeo3R07NegZMask60
private noncomputable def m67 : Nat := certificateQuadGeo3R07NegZMask61
private noncomputable def m68 : Nat := certificateQuadGeo3R07NegZMask62

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [36319, 20, 69880, 35164, 115852, 35173, 51557, 58977, 25322, 173477, 123595, 48297, 168010,
    32669, 82238, 184037, 76640, 109767, 109792, 165417, 184928, 45723, 277973, 27444, 28351,
    51921, 25832, 104132, 25420, 33551, 70093, 79840, 8447, 32760, 192694, 157532, 724, 145227,
    171816, 226, 150873, 245796, 185648, 122026, 59445, 145208, 185040, 150835, 109856, 959,
    166062, 104174, 1062, 59610, 60402, 52558, 192774, 110226, 71033, 84904, 239363, 52721, 38924,
    93041, 91310, 163264, 29150, 39692, 39730, 74827, 75071, 70821, 82243, 79335, 45929, 27402,
    116313, 102407, 25958, 27691, 116795, 84845, 74810, 155083, 9692, 116346, 145398, 82953, 1474,
    52650, 85445, 48563, 50140, 52365, 151100, 244792, 52376, 145454, 211210, 1584, 1600, 151913,
    22327, 213108, 116841, 130509, 171981, 253669, 137304, 287096, 48744, 122392, 152070, 2373,
    36861, 276713, 130769, 223671, 95313, 122518, 26209, 180936, 75396, 100321, 208085, 116505,
    248695, 318440, 47218, 70793, 52419, 96068, 10937, 235718, 119847, 2043, 25903, 156726, 10367,
    253959, 22317, 110601, 53261, 85657, 193684, 204663, 157905, 191063, 232023, 61357, 61960,
    122089, 48774, 61446, 76036, 116459, 77253, 54490, 151498, 219365, 168977, 206084, 138245,
    166652, 168468, 252505, 111249, 123166, 219565, 22489, 154998, 128274, 105079, 232398, 278046,
    107654, 188491, 76300, 274237, 63454, 155295, 231354, 163790, 2990, 22114, 257190, 3033,
    63689, 79757, 168350, 213481, 193458, 2139, 137081, 110681, 61402, 53013, 47649, 204744,
    93134, 240150, 265392, 78039, 183726, 184600, 2547, 48912, 234983, 216900, 30405, 253551,
    237671, 39015, 13457, 72899, 22004, 211301, 208310, 237684, 91693, 143100, 130014, 32982,
    174938, 124803, 213607, 104876, 82328, 33003, 310598, 62772, 138786, 232303, 292562, 130031,
    112567, 5070, 55456, 12795, 62887, 276787, 62922, 94728, 22104, 86784, 217693, 55645, 72381,
    131537, 63713, 11646, 83378, 83061, 83643, 249378, 72102, 80709, 172107, 279505, 63238,
    131863, 138932, 228996, 248725, 77680, 82033, 108026, 4415, 151693, 211939, 128466, 151705,
    203646, 166135, 172594, 253393, 22048, 145934, 83312, 265289, 295237, 93510, 93812, 72330,
    197239, 62904, 124854, 4695, 305009, 176712, 186820, 262128, 209455, 287779, 276816, 246752,
    95753, 279132, 201150, 209610, 254749, 215268, 43490, 195110, 215293, 192270, 148589, 120928,
    177189, 212351, 206469, 256752, 160539, 203889, 279328, 148763, 262203, 160612, 220580,
    276934, 317943, 276949, 220663, 253324, 130454, 73676, 67202, 249256, 88853, 242948, 126396,
    174352, 38109, 197326, 38141, 160981, 140679, 263416, 277066, 217637, 67781, 67798, 211528,
    79773, 300322, 325005, 217000, 135674, 16879, 161465, 260615, 307976, 277132, 277180, 7654,
    277212, 277216, 206915, 134464, 295757, 24723, 204013, 221029, 17361, 221084, 265259, 251274,
    256389, 327380, 154278, 161749, 303259, 255487, 256415, 179877, 277270, 136635, 328119,
    261348, 90099, 281222, 329118, 218082, 57929, 76572, 273186, 149891, 255706, 17707, 136723,
    135756, 90281, 256825, 17930, 127261, 167795, 162240, 101341, 205753, 18483, 202501, 162331,
    241800, 165244, 167848, 231137, 252195, 218048, 196029, 171519, 165270, 165288, 259221,
    251542, 290114, 101425, 253110, 214011, 167931, 227633, 45266, 293854, 115469, 115490, 227745,
    167943, 284205, 127800, 192515, 248517, 150396, 173571, 46969, 251733, 273387, 292542, 192532,
    50728, 298530, 326449, 211071, 178818, 100121, 279093]
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [8082]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 30 m2 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [8082]
private theorem eq3 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [20095, 58975, 25433, 115793, 204104, 25545, 8252, 69980, 192631, 20187, 36450, 153968, 82737,
    144396, 20428, 27463, 184392, 35206, 236039, 224045, 8472, 348, 80366, 76702, 102336, 122011,
    70076, 198484, 695, 108561, 8909, 70244, 8823, 59533, 173463, 190985, 294978, 222365, 83021,
    70307, 76131, 120346, 157571, 109354, 27502, 52268, 118206, 39628, 241849, 110065, 21489,
    1419, 52705, 234905, 1185, 116078, 80459, 165477, 198793, 93276, 165495, 311442, 48725, 1388,
    208111, 48498, 151136, 116055, 96033, 52637, 103078, 52521, 79877, 147502, 143511, 192721,
    151046, 92815, 1343, 26088, 3108, 76954, 28873, 116363, 151786, 95222, 86196, 54344, 83046,
    50967, 301213, 144503, 80317, 119804, 167195, 155266, 240230, 254000, 214300, 147536, 63425,
    253385, 62659, 263812, 72997, 175732, 41783, 49064, 62836, 103501, 4420, 22066, 292840, 63979,
    30609, 73069, 158488, 56109, 4708, 1037, 60031, 154791, 145381, 93351, 118237, 36593, 27581,
    144183, 27597, 131120, 76030, 1889, 218179, 100616, 77131, 146009, 129886, 158180, 261582,
    216333, 144989, 246064, 61947, 77219, 61422, 246085, 172280, 2296, 74778, 2306, 237588,
    172011, 122379, 53579, 85897, 253978, 46068, 10609, 41234, 29602, 53620, 191233, 243966,
    241430, 169051, 147524, 196360, 129384, 266708, 72865, 61695, 13954, 61707, 4219, 40318,
    302871, 197118, 72913, 63912, 167352, 232525, 199665, 46435, 97557, 245051, 83862, 146532,
    145892, 61799, 156549, 103046, 184534, 100695, 13644, 147405, 120834, 146658, 232354, 73074,
    158847, 152751, 211413, 189416, 148550, 300837, 324352, 187096, 197160, 250742, 67193, 164714,
    196746, 113621, 239689, 273113, 285669, 279964, 161728, 195818, 49260, 161847, 260929, 17732,
    115022, 119610, 268659, 17885, 195908, 17907, 17939, 296453, 74267, 253151, 221426, 310550,
    244354, 150191, 45415, 244392, 313270, 251804, 128074, 69707, 211080, 25202, 234867]
private theorem eq4 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [8082]
private theorem eq5 : m4 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [8082]
private theorem eq6 : m4 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [48, 109778, 115907, 25461, 75033, 95473, 82778, 9050, 120322, 519, 399, 219250, 25452, 151182,
    244416, 26403, 241235, 110271, 50748, 49558, 27732, 33415, 59457, 21340, 224146, 52884, 52782,
    111920, 219702, 49460, 59516, 52675, 166500, 92456, 1568, 3315, 236572, 184502, 34029, 169547,
    86265, 54615, 77659, 4302, 72238, 12624, 96730, 169468, 41509, 95406, 12866, 146702, 13713,
    26290, 326245, 277782, 254960, 244733, 288726, 270388, 275485, 253059, 108713, 128942, 51393,
    74472]
private theorem eq7 : m4 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [48, 79198, 109778, 115907, 25461, 75033, 95473, 28428, 59115, 69994, 120322, 277664, 399,
    26403, 51594, 39442, 269031, 241235, 50748, 27732, 85397, 59516, 21340, 240179, 197077,
    136072, 91579, 63961, 252512, 33415, 183658, 59457, 224146, 92456, 123882, 53190, 3315,
    236562, 230460, 184502, 71317, 116876, 135968, 174916, 169547, 86265, 54615, 72238, 12624,
    219702, 169468, 41042, 95406, 316239, 6879, 213767, 133729, 270388, 275485, 134780, 108713,
    310406, 51393, 319962, 203060]
private theorem eq8 : m4 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R07.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo3R07NegZ_c9` for the quad geo3r07neg z case. -/
noncomputable def quadGeo3R07NegZ_c9 : List Nat :=
  [20095, 20223, 58975, 48, 25545, 51594, 192627, 36550, 69980, 211196, 184392, 348, 59115,
    224045, 198499, 8472, 8924, 190985, 93276, 70528, 35224, 8909, 8860, 269031, 219254, 222365,
    33481, 70244, 83021, 157571, 70307, 85397, 150976, 102637, 49948, 135779, 1448, 154634, 50839,
    118206, 241235, 39618, 122291, 48498, 92458, 151177, 116118, 156668, 216872, 21489, 311442,
    48725, 142842, 92815, 116078, 245992, 1419, 100347, 96033, 131120, 158159, 253385, 61799,
    4566, 9241, 35619, 1343, 144183, 76131, 107567, 197077, 158180, 146076, 179229, 40052, 136072,
    135949, 86196, 54344, 95643, 22356, 2306, 199191, 217516, 229544, 155266, 184167, 217295,
    278000, 266708, 61633, 63395, 50286, 279301, 206670, 72917, 96645, 167352, 2892, 235578,
    169116, 175732, 41481, 49064, 29916, 41042, 83862, 121834, 13733, 152751, 39527, 60031,
    109960, 79208, 93351, 102603, 165495, 217983, 203352, 116134, 100616, 77131, 291297, 77916,
    53190, 129941, 218211, 156889, 95222, 241248, 146830, 216882, 53442, 26552, 71317, 61422,
    116876, 135968, 174916, 80599, 122352, 51479, 46070, 198845, 34070, 173862, 181706, 82011,
    102804, 12372, 242178, 112384, 61695, 217719, 96625, 13487, 143648, 131983, 128451, 199665,
    283232, 263812, 46435, 156464, 169468, 245051, 254102, 163769, 100695, 12805, 49105, 34390,
    63601, 37754, 146600, 112001, 147405, 2948, 152704, 146658, 83902, 73074, 138871, 30644,
    158847, 4708, 135390, 233541, 328599, 220455, 167592, 277766, 277782, 133729, 277820, 67193,
    177337, 295164, 164714, 266148, 272850, 78748, 253429, 273113, 187713, 68245, 24744, 161728,
    277881, 270388, 36070, 187871, 313117, 328504, 184312, 239171, 99665, 212942, 221426, 108713,
    156649, 210937, 234713, 253231, 251776, 188243, 51393, 123581, 204094, 327926, 82722, 319962,
    19903, 19904, 156380, 203103, 234867, 212380]
private theorem eq9 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 1, -4) (1, 1, 0) quadGeo3R07NegZ_c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [8082]
private theorem eq10 : m9 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [8082]
private theorem eq11 : m9 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [79198, 8252, 204104, 69994, 115907, 109778, 25433, 76702, 153968, 120322, 144396, 236039,
    70076, 59533, 26403, 277664, 109354, 20187, 27463, 123836, 80366, 20428, 154791, 80291,
    165477, 277750, 122011, 52268, 173463, 142674, 52855, 36593, 145460, 1185, 240179, 80459,
    79877, 183658, 59516, 192721, 121691, 151136, 230682, 59725, 234905, 27597, 76760, 1369,
    110065, 214290, 182218, 62659, 97547, 49087, 143509, 103501, 56109, 151046, 9528, 208111,
    145529, 52705, 46205, 52521, 237037, 27732, 28873, 241849, 198793, 197562, 146009, 236562,
    216333, 50967, 184502, 48762, 172280, 237588, 120473, 26632, 10609, 191233, 10268, 146411,
    97426, 111185, 72238, 252745, 138801, 145892, 13644, 63979, 73069, 208631, 211413, 238390,
    148546, 209663, 156605, 213767, 277339, 239676, 113621, 68017, 288726, 290049, 263634, 293625,
    84670, 17732, 202236, 115022, 17907, 292404, 310550, 313270, 244742, 251804, 239277, 128074]
private theorem eq12 : m9 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [94128, 20160, 8252, 51713, 69994, 27307, 8366, 109778, 59138, 20249, 183658, 27463, 20187,
    59499, 59533, 150916, 123836, 142854, 28437, 93327, 70719, 204607, 288957, 151136, 145460,
    21509, 49466, 31707, 122011, 151046, 247965, 145529, 142674, 46205, 1184, 47237, 39724,
    206354, 198793, 122097, 118294, 49135, 178980, 116216, 9668, 121691, 30007, 230682, 21136,
    234905, 237037, 27732, 240179, 76760, 28873, 1369, 257669, 135355, 173831, 212103, 53314,
    254049, 310452, 129890, 236562, 173906, 54452, 199179, 129355, 120473, 10599, 55781, 242245,
    138738, 97426, 205117, 111150, 49087, 62835, 143509, 103501, 138801, 11579, 108070, 63983,
    208631, 177160, 43539, 113620, 126443, 68017, 187778, 263634, 190258, 17732, 292404, 196242,
    313292, 239277]
private theorem eq13 : m9 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [47, 228146, 217017, 20160, 58975, 109767, 234883, 51711, 45723, 204301, 277973, 204106, 20249,
    28839, 32877, 206325, 228187, 31753, 70154, 51898, 20714, 32441, 59138, 36373, 109880, 231901,
    48321, 217036, 109827, 51839, 91170, 20636, 8924, 59445, 135779, 142810, 235691, 70307, 36523,
    33481, 115985, 192694, 51991, 20617, 135301, 156681, 76781, 47192, 74722, 49802, 269031,
    52079, 277989, 222161, 1402, 79335, 50140, 70719, 145556, 31940, 28815, 33622, 60031, 116338,
    283218, 166605, 84782, 163229, 110230, 240494, 216257, 142842, 247965, 163309, 52308, 116118,
    109960, 75071, 21136, 241235, 145529, 70793, 145408, 1074, 48590, 49570, 204607, 50839, 26418,
    168442, 206354, 150976, 137053, 21099, 93351, 1448, 107474, 85520, 39724, 59829, 21234,
    102722, 203352, 211210, 145693, 39842, 52721, 204610, 151786, 107567, 116216, 84845, 120642,
    28744, 96244, 53180, 196401, 136620, 305201, 53461, 120054, 122408, 26206, 3460, 199179,
    122421, 163383, 40207, 10599, 172329, 116505, 278000, 146299, 257669, 278048, 147469, 11710,
    277436, 193448, 236115, 179229, 53314, 191433, 310452, 136072, 135949, 2139, 54344, 110866,
    129890, 2189, 95528, 26571, 41220, 212118, 53487, 156736, 116911, 138367, 77238, 278124,
    135968, 110900, 123923, 29014, 122352, 198101, 206090, 37259, 198845, 41234, 111249, 72670,
    40569, 61577, 278016, 214414, 278083, 23350, 91596, 111408, 229578, 214329, 11428, 36971,
    112322, 105147, 167335, 240258, 204309, 175329, 181028, 232445, 46156, 189961, 105228, 122139,
    108976, 152382, 143648, 194351, 186077, 144558, 108024, 236985, 1949, 101700, 1992, 216277,
    85706, 124018, 151883, 171952, 165832, 77916, 180261, 75281, 158159, 116839, 110621, 173906,
    77981, 11763, 26552, 2229, 26604, 35926, 118273, 182270, 86254, 154060, 184557, 22457, 189331,
    166187, 34066, 212138, 83553, 104968, 118730, 208438, 142705, 37360, 72020, 97083, 100844,
    30295, 86040, 111498, 278046, 236601, 72087, 249378, 30374, 182078, 172107, 3861, 119903,
    248709, 235058, 40257, 3897, 217183, 53982, 158596, 80926, 87278, 54061, 138672, 254078,
    237671, 61633, 142920, 123665, 117310, 242196, 96625, 138983, 138738, 72917, 285956, 63463,
    295229, 83807, 111179, 111753, 130524, 12805, 246321, 49105, 111992, 34390, 49135, 22112,
    30644, 4693, 30662, 258727, 46008, 94200, 218665, 151831, 93034, 72524, 39968, 155125, 154865,
    86179, 173831, 94485, 265546, 54360, 3388, 145793, 266609, 194252, 184336, 22571, 62112,
    208491, 212150, 117097, 136119, 231298, 2565, 35712, 277349, 219378, 83180, 211385, 101792,
    213597, 2666, 22609, 77304, 47795, 131720, 75549, 50286, 278102, 249797, 208320, 141637,
    185958, 118790, 4415, 158475, 122644, 239937, 252526, 97665, 163782, 147409, 2976, 91745,
    152704, 217683, 185207, 278165, 155383, 124571, 145956, 51333, 237570, 137189, 80417, 138532,
    212103, 252263, 33821, 23425, 229389, 239486, 77559, 13311, 147570, 39015, 239495, 40296,
    63446, 96645, 237686, 4469, 55528, 62922, 22921, 4617, 169181, 146678, 72377, 252553, 278202,
    272407, 132145, 14105, 208700, 240595, 241037, 208755, 73141, 327864, 14192, 14482, 132371,
    14540, 147733, 14595, 64781, 256551, 5435, 314493, 238107, 275889, 287587, 105999, 188583,
    266828, 65095, 182471, 232898, 147967, 220063, 106089, 238138, 166954, 293190, 315451, 23833,
    108221, 148056, 256099, 209062, 65201, 102237, 32615, 65386, 197717, 273553, 164350, 290958,
    320094, 56122, 190789, 186640, 160181, 209333, 31059, 317933, 205363, 139784]
private theorem eq14c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [186670, 181243, 179591, 242715, 225979, 34631, 142458, 180656, 198217, 122712, 112904, 246691,
    240692, 284395, 194859, 286132, 120874, 286696, 277377, 113015, 122246, 160441, 42907, 220321,
    244957, 164631, 278410, 250491, 246752, 324779, 186848, 278435, 192110, 250519, 143529,
    242874, 289326, 186903, 235820, 236338, 316172, 15686, 113110, 280823, 308777, 144849, 305259,
    286316, 317379, 327511, 313522, 192125, 328011, 6603, 324056, 276890, 326308, 328867, 50445,
    279706, 280922, 282741, 318520, 195015, 6766, 274895, 328599, 195110, 192270, 181310, 292051,
    212702, 292945, 329013, 126128, 201226, 273603, 294631, 278464, 278485, 43839, 6953, 6969,
    278506, 318529, 24534, 293416, 226491, 278543, 84471, 272850, 143385, 190894, 113620, 128616,
    217356, 89002, 38141, 113684, 56902, 136991, 73748, 278565, 321373, 306361, 180860, 255041,
    278585, 123281, 143411, 250962, 187329, 304750, 327043, 281542, 320590, 170802, 170823, 16550,
    195406, 73846, 233817, 164861, 113922, 312622, 57035, 238697, 84553, 277024, 290042, 327529,
    136701, 67721, 16708, 7185, 67781, 278630, 220746, 284508, 305587, 89346, 161358, 89416,
    295417, 278672, 161465, 228667, 263148, 212755, 295179, 16915, 57346, 272040, 44027, 122283,
    187502, 278713, 238853, 317835, 135688, 134233, 126788, 218026, 283913, 114312, 126820, 44156,
    324668, 153407, 149283, 303203, 307990, 57698, 179765, 17015, 142069, 275437, 114498, 34772,
    323122, 273042, 134383, 325274, 275993, 220846, 300023, 265494, 300950, 313646, 326383,
    136499, 165661, 281209, 258415, 295757, 230045, 243222, 187732, 24723, 291227, 161694, 122915,
    128758, 68245, 264726, 134701, 90233, 271650, 138117, 267726, 252057, 234283, 101213, 278837,
    165070, 171237, 253344, 103773, 189649, 78853, 321138, 18092, 115164, 278896, 18246, 106747,
    115204, 165177, 181564, 278956, 162244, 127368, 183185, 185284, 262844, 190339, 210537,
    315171, 312064, 184260, 310340, 175131, 215982, 183248, 264933, 212901, 162432, 279001,
    279023, 247610, 117941, 321709, 294120, 284974, 272129, 227547, 328322, 202727, 216058,
    178297, 210722, 168580, 285761, 252405, 214011, 212942, 24988, 279030, 82410, 210790, 216184,
    162753, 123581, 123094, 99994, 58698, 128124, 50728, 156308, 58789, 295591, 45574, 279093,
    58842, 79133, 178880, 249161, 20031, 100156]
private theorem eq14c450 : m14c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [8082]
private theorem eq15 : m14 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -1, -4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [8082]
private theorem eq16 : m14 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [20095, 36319, 48, 35164, 35173, 20223, 115852, 25322, 184039, 51594, 173479, 27307, 38710,
    82238, 107453, 272306, 51557, 224045, 28351, 49940, 74716, 79173, 59115, 20953, 25545, 198499,
    35545, 49466, 59253, 348, 28468, 45737, 115928, 95825, 51622, 154545, 32669, 184392, 51795,
    70089, 8909, 8785, 51713, 70244, 724, 150873, 166062, 245074, 109856, 150916, 216872, 142854,
    151185, 156668, 31830, 121637, 82682, 872, 151022, 70511, 60355, 178980, 100347, 217983,
    70821, 77131, 933, 123836, 9283, 9517, 71064, 46205, 48563, 21543, 25757, 1600, 154634,
    245992, 45929, 91310, 25958, 110043, 102637, 118294, 181899, 52376, 52397, 151150, 74851,
    1184, 27732, 168771, 135355, 191063, 274212, 80599, 146873, 185101, 157956, 30306, 166106,
    117219, 51387, 21652, 121691, 151100, 27402, 1257, 102603, 116078, 48523, 37186, 53190,
    129941, 22317, 218211, 85657, 40052, 193458, 55755, 36780, 242132, 169252, 71317, 61422,
    71424, 199191, 72628, 51479, 46070, 10705, 82011, 232128, 23277, 102804, 217155, 199780,
    95233, 93119, 95339, 172439, 185153, 304472, 71151, 124305, 62172, 147562, 167245, 41404,
    266708, 122160, 279301, 131953, 208310, 12795, 11579, 5078, 257190, 71647, 13733, 55739,
    77371, 116313, 30007, 92458, 102407, 52650, 52419, 244591, 93586, 254049, 85798, 241248,
    137304, 11130, 22356, 53442, 206409, 207847, 116876, 61446, 116459, 54452, 217249, 261091,
    219565, 37317, 173862, 181706, 146992, 217295, 82507, 55891, 111431, 111019, 118755, 303752,
    63813, 206158, 302798, 46364, 163708, 152264, 12348, 4189, 242178, 61695, 77680, 13487, 22716,
    184103, 21602, 55515, 13624, 93812, 86784, 208240, 3033, 55645, 46522, 321016, 278305, 88182,
    259707, 37907, 197582, 190822, 78499, 298156, 276835, 261288, 145070, 201011, 6646, 302389,
    177160, 177185, 167592, 148817, 73720, 160952, 155833, 160981, 187307, 16487, 241116, 236409,
    270064, 173200, 95002, 281046, 140657, 16663, 313020, 297236, 258328, 49699, 220797, 282161,
    44238, 213493, 89897, 245062, 134406, 68017, 167694, 221029, 319729, 17707, 141047, 277906,
    267693, 187941, 58033, 227259, 134793, 137110, 238954, 217856, 328574, 300109, 288300, 307356,
    213251, 278891, 211691, 308098, 294850, 162605, 210749, 239171, 115425, 135089, 178558, 51393,
    234799, 58805, 178818]
private theorem eq17 : m14 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -1, -4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [81873, 20, 69880, 58977, 76640, 8447, 123595, 47116, 51570, 27374, 80366, 223017, 27292, 32760,
    33551, 79840, 33248, 27444, 71075, 20742, 27463, 70528, 155083, 79208, 213642, 39692, 59610,
    196325, 34350, 182360, 47218, 163264, 27597, 145624, 85634, 206021, 23004, 232015, 223506,
    100321, 181959, 22489, 131531, 155295, 121834, 22104, 41581, 62962, 63689, 124833, 73074,
    212351, 206469, 56775, 84456, 279398, 127800, 292542, 100121, 156380, 203103]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -1, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [81873, 76640, 92363, 25266, 20187, 70195, 27250, 51570, 25659, 8447, 60394, 206554, 47116,
    32760, 85258, 240053, 27292, 33248, 59200, 27463, 27374, 154641, 27444, 31787, 168662, 71075,
    212502, 20236, 20742, 27581, 59610, 9773, 76796, 70631, 223506, 35128, 70528, 155083, 213642,
    9000, 145624, 168828, 294007, 122518, 137942, 276723, 34350, 182360, 74810, 123137, 116768,
    208111, 46185, 93364, 74827, 1544, 100417, 1474, 27597, 76030, 212517, 80213, 212309, 29174,
    231998, 304510, 85634, 175268, 122072, 23031, 146793, 131243, 146859, 22489, 86379, 100791,
    13105, 34132, 172472, 72713, 105135, 23469, 248829, 147066, 131892, 191365, 248836, 206378,
    131531, 147605, 180982, 155295, 46164, 56050, 197621, 41581, 62962, 63689, 88198, 136850,
    201074, 311030, 126031, 258948, 140289, 84456, 212356, 160943, 260000, 214064, 210495, 183989,
    74286, 279398, 128077, 81864]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -3, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [69880, 20, 69994, 8252, 226, 168010, 27250, 32760, 31707, 20187, 25420, 76640, 183658, 33551,
    49958, 75980, 28437, 118206, 47237, 109778, 70528, 222365, 288957, 27444, 1343, 38924, 8366,
    9668, 155083, 79208, 165495, 39692, 77219, 22104, 462, 48725, 120363, 47218, 230682, 50926,
    145460, 212517, 70962, 84904, 291297, 231998, 85634, 232015, 241894, 122097, 219365, 129355,
    100321, 12372, 242245, 180982, 155295, 49101, 121834, 108070, 30618, 93834, 63689, 152751,
    4708, 63713, 212351, 43539, 94936, 212356, 177405, 129661, 17928, 19285, 47011, 156380]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -1, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [81891, 69994, 27250, 20187, 8252, 193, 212483, 28376, 28361, 81917, 31787, 20277, 25420, 31707,
    32760, 79641, 143462, 35128, 35137, 59555, 240053, 20962, 28437, 47237, 107502, 76760, 212502,
    79279, 9975, 80245, 462, 20742, 45804, 9668, 9227, 50926, 46220, 9765, 165476, 76796, 70631,
    219107, 191365, 123765, 59816, 123137, 116768, 46185, 1544, 145460, 212517, 212309, 95222,
    50960, 224402, 276723, 2749, 131892, 248836, 229432, 34350, 121834, 56050, 1419, 35627, 52707,
    59694, 27597, 237037, 28871, 100616, 116363, 156839, 70962, 291297, 304510, 85634, 294005,
    2088, 276482, 23031, 137081, 120404, 122097, 40515, 2325, 94541, 219356, 32847, 261507,
    116265, 224379, 163550, 100791, 204769, 172472, 72713, 105135, 101808, 48642, 183738, 40711,
    4270, 147605, 180982, 49101, 108070, 55570, 30618, 232551, 158847, 228303, 317847, 186882,
    189418, 56775, 212356, 177405, 129657, 113753, 177427, 250989, 299962, 161577, 114383, 243127,
    222810, 265239, 187617, 327018, 278876, 183973, 214064, 223662, 197195, 227691, 69384, 128077,
    47011, 156380]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -3, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [20095, 20147, 69893, 25266, 27250, 20187, 48, 193, 20223, 79173, 28376, 272306, 35128, 25545,
    27307, 74716, 206554, 28468, 264, 115928, 59107, 75911, 95825, 118183, 79216, 45737, 32669,
    212483, 70118, 100215, 150911, 184392, 32760, 8752, 84763, 85258, 150873, 47273, 31787, 95843,
    79641, 100253, 181820, 51713, 168662, 123765, 9227, 261476, 150916, 60355, 240053, 20742,
    157610, 145581, 104528, 25757, 230405, 9773, 9975, 47237, 76796, 70631, 75901, 131127, 46220,
    22189, 76984, 191160, 212502, 33248, 214146, 121637, 28428, 151185, 165476, 142854, 80245,
    75981, 9283, 9517, 9668, 121691, 27732, 21543, 168771, 872, 933, 79652, 110115, 212309,
    245992, 92532, 30007, 46185, 46205, 137820, 1184, 48523, 212517, 154634, 102637, 59816, 21652,
    116768, 9963, 151150, 70962, 124071, 131419, 165512, 154722, 118294, 257623, 103167, 185153,
    147562, 48642, 131892, 191365, 168510, 13923, 240950, 11579, 197621, 60103, 123137, 151092,
    208111, 1268, 54252, 217983, 990, 27597, 116078, 28871, 156839, 83396, 146707, 10952, 110590,
    2088, 129872, 61281, 23010, 27781, 55755, 137304, 11124, 61941, 207847, 110695, 129155, 51477,
    116265, 180421, 22439, 172025, 107634, 248695, 232128, 146992, 185791, 23295, 94664, 13105,
    138606, 304472, 211249, 30306, 29335, 62172, 105135, 124926, 248829, 206158, 54004, 302798,
    51387, 26850, 163708, 121775, 26894, 62536, 279301, 147605, 138757, 119921, 12795, 259634,
    46164, 21633, 207020, 108070, 56050, 55623, 93834, 71647, 56073, 117445, 55739, 178980,
    224135, 77371, 1257, 1544, 21250, 116799, 175218, 75167, 198064, 60521, 155111, 83150, 151401,
    168899, 157719, 4784, 60909, 181940, 189734, 165740, 175410, 294007, 244591, 136227, 156727,
    158205, 122072, 23031, 85798, 260755, 120404, 280427, 61422, 30069, 116880, 94541, 54452,
    32847, 146873, 37291, 46070, 180274, 94647, 53082, 10651, 30214, 101727, 224379, 196358,
    224402, 36912, 219590, 31854, 95233, 163833, 172361, 13048, 95339, 29313, 172439, 214210,
    163581, 55901, 165761, 172472, 116551, 72713, 276723, 184964, 86453, 206378, 124446, 51000,
    141617, 77680, 146411, 96610, 51022, 79456, 180982, 83769, 21602, 34350, 111190, 100985,
    175717, 62851, 93812, 199760, 292847, 232549, 41792, 257190, 3033, 228303, 317847, 302989,
    311496, 139251, 281392, 104285, 229658, 317070, 237184, 240632, 327228, 278305, 34599, 164523,
    303089, 283284, 136850, 24262, 186727, 229764, 235329, 262106, 186890, 298156, 200907, 306040,
    213188, 137897, 201074, 126031, 189428, 310496, 15927, 140283, 140289, 167611, 140392, 16283,
    73720, 160923, 160943, 260000, 155833, 129657, 302450, 113753, 49699, 140824, 180876, 324322,
    265239, 264581, 89897, 264613, 121905, 304814, 68017, 311177, 179812, 167694, 177688, 221029,
    206293, 324581, 78802, 50637, 141047, 137110, 306405, 305790, 101270, 183973, 328336, 288300,
    213251, 214064, 278891, 262737, 252593, 291348, 281303, 234444, 276476, 239171, 267864,
    196158, 115425, 19345, 178558, 19830, 58805]
private theorem eq22 : m14 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -3, -4) (1, 1, 0) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [81873, 36319, 47079, 51570, 184039, 92363, 198471, 35164, 35173, 49466, 32252, 38710, 70195,
    107457, 25659, 198499, 47116, 20236, 8909, 71064, 60394, 35545, 59253, 45772, 59200, 154641,
    31830, 26140, 273758, 115852, 107453, 20448, 462, 194180, 27292, 93364, 74827, 9000, 1474,
    27581, 77131, 168818, 223506, 122518, 53061, 34132, 71209, 27402, 145613, 144451, 100417,
    76030, 104214, 110562, 144468, 131243, 120483, 110931, 173862, 217295, 166562, 230916, 86379,
    245445, 147066, 131531, 111767, 107715, 72330, 152635, 41581, 13733, 321016, 170241, 197582,
    210495, 99527, 308098, 279398, 135089]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -5, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [35095, 51548, 36319, 92292, 47079, 92363, 184039, 283509, 59200, 229181, 85247, 38710, 20448,
    207929, 47116, 138155, 166062, 27376, 27292, 198499, 273758, 20524, 59253, 244799, 93397,
    76030, 222689, 21084, 77267, 147066, 32252, 51557, 142195, 94170, 8523, 45772, 93364, 212094,
    74827, 240184, 168818, 110931, 122518, 96233, 75421, 32862, 316869, 129453, 261600, 13425,
    114267, 89882, 114893, 243462, 171421, 167895, 156395]
private theorem eq24 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -7, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [81891, 35164, 69994, 184039, 32252, 32236, 49466, 35545, 198471, 47116, 32270, 20277, 224045,
    51795, 229181, 51557, 107453, 121668, 31830, 32285, 82238, 462, 50926, 48567, 115852, 8909,
    25958, 145473, 184928, 45804, 20839, 168365, 222689, 123836, 240230, 52397, 59694, 145460,
    185101, 23279, 102804, 166562, 261600, 4270, 175710, 197238, 218987, 198708, 27402, 145613,
    35627, 92458, 92815, 39552, 107502, 76762, 116363, 52821, 151022, 110562, 144468, 172233,
    231457, 116459, 77267, 75398, 173862, 217295, 112159, 102941, 101808, 48928, 184103, 229460,
    41093, 72330, 63983, 152635, 237879, 233466, 177036, 277399, 293368, 16249, 92131, 212356,
    177405, 212794, 89882, 325293, 328574, 300109, 308098, 234512, 227691]
private theorem eq25 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -5, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [81891, 49889, 92292, 38700, 28283, 49466, 8157, 94355, 32252, 32236, 33455, 32270, 32700,
    51795, 20448, 229181, 35545, 427, 32285, 218103, 76703, 121987, 20735, 462, 85247, 198708,
    27292, 20524, 143023, 82804, 45804, 52397, 212094, 52836, 9180, 96233, 137965, 184928, 91166,
    244799, 52472, 20839, 168365, 222689, 123836, 62031, 27861, 4270, 111765, 21679, 145613,
    35619, 92815, 39552, 145460, 107502, 52745, 76762, 230701, 145705, 21731, 144468, 155195,
    131243, 231457, 188321, 217295, 23279, 147536, 112159, 71151, 204789, 316869, 48928, 129453,
    261600, 13425, 175710, 163713, 116704, 63582, 206466, 286792, 134280, 28193, 89886, 264645,
    17738, 325293, 171421, 196189]
private theorem eq26 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -7, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [36319, 74517, 81901, 203133, 58975, 35166, 20187, 48, 33415, 25322, 173477, 51594, 184392,
    79198, 109778, 59059, 224045, 184928, 76702, 144396, 115907, 8252, 69980, 69994, 31884, 8472,
    36450, 348, 234893, 51784, 20428, 59123, 70089, 51839, 32707, 217468, 59217, 115930, 100253,
    144406, 74722, 70244, 59516, 36406, 248234, 269031, 36417, 713, 277750, 51971, 59546, 52111,
    288311, 39351, 150862, 245796, 122011, 122026, 92456, 222683, 116078, 50140, 204141, 52145,
    157571, 52705, 145460, 39692, 60410, 163229, 39618, 80274, 241849, 80459, 118206, 93380,
    224146, 230682, 1369, 241235, 277664, 38926, 279475, 239363, 83021, 120363, 165495, 92494,
    60214, 145596, 79347, 150976, 9526, 96033, 168350, 76954, 109981, 85438, 181861, 151136,
    70685, 145398, 204610, 240179, 77131, 9306, 1419, 102407, 92815, 59725, 131120, 96068, 130385,
    123106, 237037, 168771, 52308, 47323, 234905, 52419, 52521, 27732, 36484, 1343, 85358, 26604,
    207401, 116313, 141270, 11673, 279502, 136072, 11067, 229503, 61947, 122496, 116911, 94550,
    29014, 301005, 22392, 152100, 168468, 95313, 121486, 75396, 166187, 10268, 33744, 147022,
    128274, 21360, 9692, 156726, 158159, 52961, 54308, 154907, 236562, 144989, 76254, 76036,
    189982, 223385, 223671, 37291, 253978, 26632, 91579, 219565, 241430, 100321, 55781, 184064,
    116278, 10739, 181706, 54667, 74810, 35627, 116363, 193686, 261582, 1814, 53001, 156736,
    223065, 46068, 184557, 123629, 60625, 131438, 196360, 169347, 2476, 54882, 271290, 13845,
    2648, 80709, 91669, 279513, 77559, 152380, 111753, 4415, 105313, 62659, 30563, 32982, 97594,
    49087, 120796, 27935, 63520, 29916, 143509, 86086, 96730, 246312, 206674, 116732, 129619,
    4566, 182349, 41793, 3035, 93834, 158847, 155066, 152751, 188424, 116134, 254042, 191433,
    232015, 120483, 116932, 71516, 234945, 143621, 54764, 235053, 86415, 111471, 129424, 254028,
    120725, 141565, 224633, 101792, 197944, 224645, 30438, 3880, 23475, 192895, 232421, 158596,
    63866, 103395, 111644, 179311, 75549, 242245, 50294, 97426, 301844, 167254, 260785, 122187,
    271911, 49064, 156521, 103501, 169468, 112567, 245051, 83862, 152619, 97636, 93510, 97652,
    100695, 232182, 63979, 56050, 2948, 2976, 217683, 146658, 46522, 203314, 40052, 219597, 95233,
    141516, 13052, 237082, 23374, 100657, 163842, 96413, 86894, 185882, 211254, 119881, 230835,
    111498, 97173, 103245, 12114, 216900, 40255, 124385, 21965, 167343, 93722, 221766, 2749,
    205092, 105212, 80948, 211266, 54079, 107916, 141603, 77304, 112384, 61695, 103444, 208214,
    197118, 236182, 223097, 124522, 91693, 158794, 72238, 72990, 12624, 263812, 266296, 105358,
    62752, 11550, 184534, 265289, 103520, 49101, 95386, 108070, 41542, 22066, 146614, 22104, 2972,
    73074, 138871, 121567, 306939, 299092, 56439, 174295, 303949, 287779, 246756, 324779, 267195,
    215115, 236338, 276835, 212329, 238323, 285527, 279674, 313816, 125987, 50445, 192130, 193298,
    142764, 189416, 130094, 233543, 148574, 15925, 238429, 238444, 275816, 254803, 277535, 238448,
    250608, 294631, 277536, 187196, 88711, 279750, 286263, 235631, 249034, 177314, 213767, 173073,
    313297, 16201, 246988, 302077, 277594, 247013, 164714, 6971, 278506, 266148, 233732, 149126,
    196746, 16383, 78687, 16441, 160981, 302450, 281015, 73743, 182673, 33108, 226632, 173166,
    209861, 126605, 270002, 170802, 323918, 226709, 235462, 173200, 241120, 243017, 260491,
    136701, 329124, 75715, 300322, 279786, 236742, 226784, 216987, 279798, 233925]
private theorem eq27c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [114131, 315528, 313601, 279824, 288328, 117751, 318310, 57497, 258328, 297261, 164904, 277166,
    257164, 234000, 319265, 134369, 245062, 230596, 320630, 308327, 302480, 273113, 130862,
    149498, 128741, 264778, 190258, 256858, 292343, 255487, 127080, 309208, 153556, 255587,
    161847, 279888, 134675, 215656, 319946, 44747, 215763, 260367, 17732, 202242, 218035, 149948,
    235945, 17907, 17928, 317789, 17939, 266068, 251382, 127282, 106613, 58099, 316020, 234313,
    324066, 128798, 326638, 253733, 115135, 300114, 329148, 115154, 278921, 328717, 106756,
    167746, 313653, 171434, 313162, 270676, 18430, 127422, 127426, 221213, 259199, 18447, 18483,
    322235, 271880, 312064, 282350, 295504, 162387, 106875, 18655, 162432, 259223, 251542, 300182,
    247590, 19028, 290114, 79581, 108713, 101526, 302931, 19285, 35477, 227728, 313752, 108485,
    319037, 325693, 234654, 273760, 288899, 19513, 296478, 99845, 150396, 251686, 310427, 244742,
    46969, 234713, 228787, 69571, 247836, 188243, 127984, 268222, 292528, 19788, 166450, 239277,
    128074, 25153, 327926, 153905, 162968, 231171, 315997, 326449, 183541, 156380, 203095, 180243,
    25227]
private theorem eq27c450 : m27c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1,
  0) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1, 0)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [20095, 207110, 35173, 80366, 45723, 123595, 76640, 168010, 93276, 91128, 58977, 165417, 95473,
    143023, 109792, 51622, 150911, 74610, 35137, 49466, 51747, 236039, 272306, 32760, 28351, 471,
    85312, 82778, 36633, 153968, 192668, 25420, 20868, 207697, 36550, 52131, 185040, 173463, 8447,
    59457, 150835, 118948, 52287, 720, 145227, 39442, 70307, 76131, 166062, 92817, 50748, 60319,
    226, 150873, 185648, 26403, 277500, 120322, 120346, 28815, 20953, 76030, 137935, 311442,
    52268, 79313, 192721, 36593, 59604, 84908, 20714, 151046, 52376, 76099, 118237, 145454,
    197456, 28641, 241248, 122379, 71666, 142674, 116338, 82953, 116795, 123882, 52721, 76004,
    151185, 85445, 128311, 253930, 2026, 3315, 145846, 206084, 30191, 54544, 108836, 214290,
    111141, 132066, 280261, 158488, 48725, 100407, 60031, 155083, 21234, 93041, 54252, 163264,
    74827, 26071, 218202, 1474, 82243, 3108, 1584, 21564, 28873, 100616, 52870, 110065, 154087,
    25903, 146009, 79877, 216333, 190587, 110681, 2306, 94541, 301213, 232035, 10609, 240230,
    86265, 91611, 55150, 80760, 237684, 232525, 104846, 152472, 112405, 130014, 199665, 63961,
    175751, 151750, 131994, 13644, 129465, 63625, 257190, 63689, 72381, 4708, 91310, 59694, 52855,
    144183, 82431, 1889, 1600, 235718, 151937, 158180, 85657, 204663, 137304, 287096, 145793,
    116459, 36861, 130769, 110797, 86254, 11221, 101770, 265376, 224254, 289020, 152174, 116509,
    318440, 102804, 265566, 104715, 112132, 214429, 138022, 218112, 163615, 112178, 111019,
    237088, 23425, 184964, 276748, 101808, 122467, 3897, 55240, 246119, 280391, 103439, 107892,
    96554, 246268, 204333, 117310, 50097, 13457, 72909, 236162, 97380, 249797, 167352, 253385,
    107993, 143100, 248335, 252745, 211939, 310598, 175732, 311403, 97557, 62836, 232303, 91706,
    146532, 76340, 145892, 61799, 172629, 185529, 96783, 138462, 197239, 62904, 62922, 208608,
    231354, 95406, 41557, 147405, 86784, 182360, 232362, 208631, 83902, 56109, 133410, 257097,
    328072, 56688, 298191, 148550, 300837, 50470, 254912, 66998, 88670, 201308, 156605, 133709,
    88838, 16236, 295042, 238484, 228602, 324820, 187267, 187311, 126519, 170797, 238666, 283844,
    252008, 309352, 282098, 226691, 161215, 236409, 297224, 314111, 89681, 185457, 157214, 303230,
    89777, 149509, 279964, 130865, 293625, 270388, 161790, 231662, 296792, 76572, 273186, 134733,
    136723, 135756, 240009, 306142, 255804, 115088, 304418, 101425, 49354, 310550, 282409, 19403,
    284235, 303449, 251670, 309048, 173571, 251804, 150569, 275700, 294306, 100042, 162991,
    271005, 256276, 100121]
private theorem eq28 : m27 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [20, 69880, 51557, 277973, 25382, 48297, 115793, 32669, 25832, 198486, 59533, 75843, 115878,
    294978, 82238, 47606, 33551, 25452, 35206, 102336, 48106, 25433, 237443, 166500, 75071, 71458,
    192631, 399, 39421, 52675, 59626, 21548, 110271, 165477, 198793, 141386, 163514, 1037, 213347,
    27402, 208111, 33240, 52601, 27597, 52637, 211210, 48563, 246064, 138245, 116264, 122526,
    41234, 123166, 86295, 129384, 77659, 72997, 97547, 41783, 96819, 169500, 5070, 292840, 81169,
    12866, 148600, 50495, 326245, 73658, 254960, 170616, 226502, 204013, 275485, 44823, 227745,
    127904]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20, 69880, 51557, 277973, 25545, 27444, 115793, 48297, 25832, 32669, 59533, 1062, 25433, 48044,
    82238, 47606, 102336, 33481, 48106, 115852, 75071, 33551, 45929, 27597, 110271, 198793,
    235039, 50286, 97547, 77371, 213347, 27402, 9241, 208111, 52637, 211210, 48563, 244416,
    165477, 246064, 230460, 174916, 61479, 138245, 122526, 123166, 129384, 274237, 205117, 5070,
    238390, 170616, 263634, 275499, 261245, 319962]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20, 69880, 51557, 69956, 25382, 39196, 115793, 185609, 49488, 48297, 48044, 59533, 75843,
    248630, 102336, 25433, 33551, 48106, 237443, 9087, 150916, 166500, 71458, 129784, 219211,
    52675, 27597, 59626, 110271, 165477, 180430, 163514, 47606, 59673, 39421, 77371, 1037, 39591,
    9514, 80260, 213347, 75071, 50917, 192715, 91341, 21548, 39827, 198793, 39760, 230422, 269358,
    198435, 116264, 86295, 146992, 129384, 62586, 165886, 154112, 41783, 104901, 169500, 12866,
    238390, 50495, 326245, 73658, 254960, 280026, 327117, 117626, 226502, 204013, 276581, 280201,
    171129, 44823]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 7, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [28283, 69956, 32669, 76738, 183658, 51704, 115852, 185609, 206325, 48044, 143462, 129784,
    20495, 75843, 184445, 237443, 33481, 49802, 151320, 181675, 59533, 116216, 235039, 107453,
    47606, 219211, 75035, 109827, 235695, 80262, 25958, 9975, 48106, 33551, 49958, 9087, 150916,
    1045, 21652, 91341, 110271, 94610, 87291, 146560, 208240, 59673, 77371, 52397, 9241, 205881,
    166500, 33240, 52601, 8955, 91483, 21548, 25747, 230420, 40028, 92575, 2138, 230460, 2231,
    174916, 219356, 61479, 123166, 101727, 138574, 111431, 179098, 111623, 56000, 266708, 138983,
    62586, 205117, 154112, 104901, 169500, 81169, 238390, 326245, 280026, 327117, 226502, 180346,
    283867, 220826, 164956, 275499, 280201, 280229, 301751, 234351, 287503, 227701, 127904,
    210882, 319962]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 5, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [20095, 25246, 115852, 35173, 28283, 32669, 45723, 183658, 228187, 8366, 226, 28361, 51622,
    51795, 74610, 28437, 48044, 36550, 206325, 272306, 49466, 35137, 219211, 28351, 109827, 25420,
    135779, 154545, 20495, 59115, 75911, 59138, 49802, 82238, 154525, 1600, 166062, 35545, 8785,
    235695, 280079, 27409, 216872, 70307, 116216, 181675, 45737, 49958, 33481, 77371, 107453,
    150873, 185648, 100347, 142674, 70154, 20953, 245992, 60031, 21652, 151320, 107567, 253930,
    9975, 311442, 235039, 151046, 48725, 52376, 205881, 30007, 116346, 25958, 116799, 85445,
    28873, 21509, 241248, 191063, 46205, 52650, 82243, 76760, 100616, 50839, 83503, 199465, 92575,
    122379, 240230, 173862, 154998, 63961, 129465, 192721, 52397, 244792, 151177, 25747, 52870,
    120642, 230420, 231984, 37186, 158180, 60599, 213481, 276482, 110681, 2231, 2325, 145846,
    36861, 301213, 219356, 61479, 130769, 173951, 204744, 123166, 116509, 102804, 71151, 184964,
    276748, 13359, 72913, 116680, 96645, 237684, 111134, 132066, 23601, 107993, 235578, 175732,
    175751, 111888, 172629, 254102, 61822, 208608, 163782, 147405, 86784, 63689, 55645, 4708,
    9241, 91310, 39842, 151937, 173831, 218211, 137304, 83046, 230460, 145807, 152070, 94541,
    217253, 168977, 155227, 36789, 47485, 82011, 274120, 95537, 62094, 218112, 304472, 163363,
    185175, 157956, 116992, 138635, 101808, 3897, 105228, 51387, 50097, 62586, 167352, 253385,
    205117, 82033, 199665, 72266, 40379, 295237, 76066, 12795, 62904, 62920, 63601, 208240, 63713,
    135390, 15686, 317157, 136399, 265713, 298191, 254763, 148636, 257519, 278464, 160565, 143339,
    256487, 82579, 133709, 280026, 295042, 265798, 317955, 279267, 84471, 212358, 195298, 195315,
    126519, 113801, 283850, 180346, 236409, 312622, 255135, 89495, 136185, 220826, 288471, 142054,
    142069, 34772, 187732, 263634, 270388, 179877, 296792, 275499, 280208, 261245, 141047, 227237,
    292376, 301751, 321138, 287503, 115518, 150337, 321197, 210882, 127923, 253231, 293888,
    178775, 51413, 47011, 298646, 247901, 319962, 100121, 228130]
private theorem eq33 : m27 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [69880, 20, 165417, 20223, 51557, 75035, 168010, 25832, 25545, 95473, 27444, 32760, 59533,
    185040, 51713, 153968, 8447, 76640, 236039, 462, 173463, 116118, 26403, 59457, 58977, 277973,
    82778, 120322, 471, 52131, 724, 52721, 93276, 50748, 211196, 145227, 39442, 150835, 76131,
    110065, 33551, 36593, 1062, 76030, 48563, 84908, 52268, 146009, 79877, 3315, 191233, 214290,
    50286, 97547, 138786, 48297, 93041, 48498, 76099, 163264, 74827, 52855, 75071, 82953, 211210,
    59604, 3108, 21564, 77916, 85657, 22327, 204663, 157905, 122089, 206084, 13457, 274237,
    252745, 156464, 310598, 232303, 41042, 146532, 61799, 145934, 5070, 13644, 208631, 83902,
    209663, 66998, 156605, 133729, 273186, 310550, 309048, 222919, 251804, 273379, 51393, 82722,
    162991]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [20223, 51557, 165417, 168010, 93276, 76640, 118943, 51713, 32760, 27444, 58977, 25545, 74716,
    25832, 277973, 462, 116118, 724, 143462, 76131, 121735, 120322, 142854, 1448, 52721, 137063,
    206354, 211196, 31707, 145227, 150916, 142842, 145529, 82953, 872, 84904, 33622, 39724,
    102637, 110621, 23197, 51896, 93041, 217983, 59610, 1502, 60236, 219254, 77916, 146009,
    204663, 130509, 53442, 26571, 122089, 122097, 206084, 224337, 193331, 276766, 138786, 37701,
    144710, 55739, 171816, 102603, 48498, 163264, 203352, 211210, 48523, 212519, 84845, 85399,
    28815, 36535, 118978, 85657, 173904, 54452, 77253, 189945, 101727, 163347, 278016, 185153,
    62172, 78131, 166784, 39015, 96625, 13457, 50286, 279301, 274237, 206670, 131983, 180982,
    208310, 156464, 310598, 62835, 232303, 138801, 112590, 61799, 145934, 4535, 101035, 232551,
    208631, 257089, 43178, 31110, 280832, 276890, 249023, 206469, 160539, 133729, 324930, 113620,
    177405, 187329, 236849, 273652, 135688, 126788, 303230, 213493, 17015, 294809, 18092, 310550,
    222919, 174693, 150446, 69599, 273379, 297530, 51393, 19904]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [204276, 69956, 45691, 207110, 168010, 76738, 75035, 93276, 36631, 185609, 236039, 136958,
    237443, 70183, 184445, 26403, 125, 118943, 150911, 173463, 76640, 489, 471, 143462, 91483,
    120322, 58977, 20646, 218103, 95473, 50748, 145227, 26071, 21564, 137063, 23197, 79313, 59673,
    154776, 74827, 82953, 82431, 70957, 76030, 128311, 84904, 28815, 206354, 232035, 30191,
    108836, 11891, 129784, 45796, 54254, 76099, 166506, 52855, 76131, 151185, 8955, 59604, 60236,
    197456, 28641, 40028, 146009, 54285, 175268, 79877, 204663, 3315, 190587, 122097, 54452,
    110797, 138244, 101727, 54615, 214429, 185844, 179098, 246268, 13457, 138983, 180982, 104846,
    62696, 252745, 310598, 311403, 232303, 193750, 76340, 190841, 50470, 209663, 66998, 321266,
    236849, 303230, 121170, 306142, 281252, 304418, 309048, 173571, 153859, 69599, 251804]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 3, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [204276, 8157, 20223, 45691, 207110, 168010, 75035, 91138, 76738, 185609, 236039, 51713, 136958,
    462, 74716, 82782, 184445, 253505, 120322, 118943, 20646, 143462, 137063, 125, 50748, 171816,
    59673, 218103, 21564, 100305, 198084, 154776, 217983, 50926, 70957, 128311, 212519, 60236,
    230823, 33622, 206354, 232035, 33959, 129784, 51896, 142842, 33294, 102603, 168272, 54254,
    76099, 52855, 151185, 8955, 48523, 253529, 197456, 204987, 40028, 85657, 175268, 116839,
    53442, 190587, 26571, 122097, 54452, 110797, 261507, 30191, 38823, 101727, 30251, 214429,
    179098, 78131, 138983, 191402, 180982, 62613, 40326, 248398, 224952, 37701, 41082, 51117,
    209663, 148763, 135688, 213493, 130726, 204522, 121170, 45225, 174693, 150446, 285848, 153859,
    69599, 251804]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 1, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [20095, 204276, 207110, 69956, 35173, 91128, 129784, 136958, 118943, 76738, 123595, 75818,
    183658, 39196, 51704, 74610, 471, 58977, 236039, 28351, 185609, 150911, 207697, 51747, 125,
    192668, 35137, 36631, 248630, 20868, 244414, 36550, 47606, 118948, 50748, 143462, 150835,
    75035, 20714, 237443, 107453, 49466, 95473, 39426, 49958, 70307, 20827, 219211, 93284, 184445,
    26379, 26403, 9910, 20541, 36522, 236052, 120346, 28815, 70957, 168137, 120322, 76030, 48106,
    79313, 59673, 9087, 80262, 49558, 192715, 26071, 128311, 91483, 110271, 197456, 28641, 77371,
    100735, 21652, 52601, 82953, 36593, 151185, 39605, 21548, 52870, 253930, 83503, 180430, 71458,
    241412, 111141, 132066, 192721, 151046, 48725, 9514, 198771, 71670, 142674, 74827, 145550,
    218202, 21381, 85389, 85445, 21564, 1600, 82857, 100616, 229260, 92841, 213481, 199465,
    191308, 79877, 204663, 241248, 151514, 232035, 122379, 30191, 10609, 108836, 154064, 163362,
    91611, 2811, 87291, 62412, 80760, 103439, 13359, 107892, 12390, 237545, 111134, 104846,
    152472, 154112, 310594, 175751, 45804, 100407, 76099, 163264, 59694, 52855, 1462, 91341,
    82417, 28873, 253533, 118981, 269358, 40028, 92575, 3315, 190587, 110681, 116425, 219356,
    3540, 138244, 101770, 241002, 224254, 101727, 116303, 128343, 86295, 318440, 146992, 219602,
    112132, 71534, 214429, 138574, 182279, 111427, 179098, 276748, 122467, 280391, 56000, 246268,
    204333, 117310, 96579, 50097, 72909, 236162, 138983, 62586, 191394, 167352, 237684, 253385,
    205117, 237558, 128451, 62696, 246289, 211939, 223459, 62836, 131994, 193750, 104901, 141971,
    56688, 186984, 323961, 238390, 50470, 316238, 254912, 220471, 201308, 326245, 73658, 280026,
    238666, 283867, 226691, 277038, 222813, 233996, 239756, 130865, 302663, 312757, 161790,
    231662, 164956, 114768, 243450, 306142, 304418, 227300, 251429, 49354, 180134, 256250, 107109,
    128903, 118046, 192515, 81835, 251670, 255939, 210882, 173571]
private theorem eq38 : m27 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [45723, 25382, 80366, 76640, 49488, 25420, 131058, 51622, 84908, 39827, 143023, 8424, 1045,
    39591, 116795, 145846, 76131, 59626, 311442, 271720, 289020, 232525, 52675, 21340, 52376,
    116338, 52884, 20983, 59604, 1568, 146009, 224538, 116841, 224299, 116264, 71453, 218112,
    163615, 237088, 224736, 152247, 96548, 129384, 165886, 107993, 112405, 13542, 175732, 232303,
    172629, 16024, 88838, 187311, 300347, 220826, 49867, 7771, 149509, 189138, 127923]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 7, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [8147, 28283, 25246, 45723, 25382, 80366, 8366, 76640, 45691, 115852, 109827, 59138, 206325,
    49802, 9975, 181675, 51622, 253505, 52376, 116799, 84904, 145846, 25420, 116216, 1045, 39842,
    311442, 94610, 20646, 1015, 54254, 116338, 217213, 20983, 76131, 25747, 204987, 146009,
    175268, 224538, 191063, 94541, 240230, 218112, 163615, 96548, 158669, 61725, 232303, 16024,
    220826, 149509, 270388, 296792, 212951]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 5, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [8147, 28283, 25246, 59073, 25433, 82238, 25382, 76640, 80366, 45691, 49488, 45756, 25839,
    223955, 253505, 28821, 145846, 71100, 59626, 136591, 241864, 33617, 232525, 240586, 169409,
    8424, 20646, 21340, 1015, 1045, 52376, 102662, 52884, 76131, 25747, 110111, 110449, 146009,
    224538, 224299, 119001, 163615, 237102, 224736, 96548, 107940, 165886, 158669, 225077, 66820,
    16024, 220826, 149509, 234297]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 7, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [32208, 8147, 28283, 25246, 32700, 82238, 91138, 115852, 59073, 45691, 45756, 59138, 25839,
    49502, 8366, 25420, 223955, 253505, 20953, 151177, 102662, 71100, 39842, 20983, 116799,
    207724, 181675, 146038, 54452, 33294, 54254, 25747, 28821, 110449, 244600, 158669, 169409,
    16024, 204522]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 5, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [204276, 84748, 25246, 207110, 69956, 115852, 45691, 28283, 136958, 82238, 123595, 129784,
    228187, 76738, 236039, 75035, 183658, 51795, 51622, 185609, 8366, 36550, 75911, 25420, 91138,
    36631, 125, 70183, 35137, 8507, 471, 489, 198028, 59138, 118943, 20646, 237443, 143462,
    253505, 219215, 59115, 50748, 25708, 218103, 184951, 107453, 95473, 74716, 49958, 85562,
    52459, 184445, 49466, 20541, 36522, 9087, 154776, 71100, 26071, 116799, 91483, 21548, 21564,
    224188, 51459, 36705, 311442, 20953, 59673, 192721, 59818, 228226, 70957, 181675, 60236,
    120322, 83503, 77371, 52397, 54254, 30007, 198771, 76099, 166506, 151177, 224125, 71670,
    25958, 39605, 8955, 25747, 197456, 9975, 110449, 92841, 146038, 232035, 240230, 23197, 61592,
    248703, 82011, 104676, 180982, 141645, 154112, 33294, 1015, 21652, 100347, 52601, 46205,
    59694, 52855, 217213, 39842, 59741, 82857, 118981, 40028, 54285, 175268, 158205, 72587,
    191063, 110681, 219356, 30191, 123166, 241630, 101727, 26718, 154998, 30251, 199860, 111511,
    278042, 2811, 13359, 107892, 284809, 112444, 63961, 175732, 33959, 208358, 52795, 45796, 1108,
    205881, 1139, 52472, 107502, 82431, 151185, 253529, 230420, 204987, 92575, 3315, 190587,
    94610, 26571, 136091, 122097, 2325, 94541, 54452, 72629, 110797, 138244, 268333, 116509,
    146992, 217295, 214429, 276723, 214228, 179098, 2489, 86467, 117072, 62226, 265414, 72102,
    124749, 166783, 37489, 236784, 105228, 119243, 26850, 142918, 156980, 138983, 191402, 103018,
    111134, 62613, 185958, 128451, 62696, 253747, 169409, 235578, 246289, 72266, 72276, 97600,
    143304, 233396, 181274, 170471, 15733, 126035, 50470, 209663, 275041, 321266, 283844, 312622,
    220826, 264565, 130726, 236442, 204522, 270388, 231662, 324003, 321138, 304418, 167816,
    294822, 68952, 189121, 127565, 18706, 45225, 290685, 180134, 256250, 239253, 243805, 297954,
    127897, 210882, 180185, 92232, 153859, 69599, 251804]
private theorem eq43 : m27 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 1, -4) (1, 1, 0) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [20095, 8147, 59073, 75818, 74610, 35173, 49502, 32700, 58977, 9803, 192668, 28351, 20495,
    206325, 70307, 142674, 47606, 79313, 20827, 248630, 128311, 9776, 109827, 80262, 100735,
    253930, 26379, 39196, 280079, 116216, 74827, 28873, 52870, 26403, 241248, 122379, 184964,
    61725, 49802, 151046, 52376, 116346, 82953, 218202, 76030, 1600, 100616, 218211, 213481,
    204663, 137304, 145846, 36861, 122467, 3897, 246268, 12390, 13452, 50097, 167352, 237684,
    111141, 104846, 248335, 193750, 56688, 326245, 256487, 236849, 233996, 149509, 296792, 114768,
    287503, 118046, 192515]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 3, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [20095, 32208, 51554, 8157, 198462, 49502, 206325, 51713, 462, 38863, 28468, 217983, 9776,
    70307, 100735, 128311, 212519, 206354, 241248, 145846, 207714, 28873, 62031, 184964, 280079,
    116216, 245992, 100616, 52870, 218211, 213481, 137304, 156941, 261507, 248597, 55858, 234974,
    240446, 208320, 167352, 13532, 224952, 138801, 13578, 256487, 185364, 187732, 296792, 118046]
private theorem eq45 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 1, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [51554, 32208, 8147, 75818, 198462, 70132, 74610, 70014, 25839, 49502, 32700, 39196, 28522,
    192668, 118948, 45756, 142674, 128311, 47606, 93284, 70307, 20868, 248630, 100735, 212519,
    128237, 253930, 231955, 26379, 26403, 102662, 74827, 207714, 79652, 91190, 213481, 241248,
    229314, 318440, 150835, 76030, 28873, 100616, 204663, 36861, 62031, 119034, 2497, 37019,
    62412, 12390, 50097, 167352, 237684, 111141, 104846, 62836, 193750, 56688, 326245, 277038,
    302663, 114768, 181423, 213512, 103972, 118046, 192515]
private theorem eq46 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 3, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [20095, 32208, 51554, 8157, 198462, 25784, 49502, 32700, 462, 79641, 47607, 20868, 45756, 38863,
    248630, 26379, 9776, 39196, 118948, 28468, 100735, 212519, 231955, 26403, 206354, 190757,
    116216, 74827, 207714, 128311, 246143, 150835, 70879, 102662, 48450, 261507, 46089, 62031,
    229314, 217984, 55858, 234960, 240446, 152352, 147605, 232518, 138801, 235820, 274818, 130456,
    277024, 296792, 114768, 19230, 118046, 245395, 150352, 150446]
private theorem eq47 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 1, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [20095, 81891, 20187, 32266, 125, 27307, 35545, 8252, 49466, 28437, 69994, 35128, 51795, 75911,
    228187, 203208, 217036, 79184, 143023, 51713, 184928, 8472, 108563, 59115, 144396, 51865,
    28468, 31707, 74716, 95129, 462, 70244, 59457, 47273, 150916, 95843, 8752, 47192, 306326,
    240053, 217104, 94144, 8785, 277750, 240080, 154502, 154575, 253505, 185041, 154525, 150871,
    49958, 70234, 143462, 245074, 288311, 59555, 122011, 59816, 77371, 107502, 52745, 116134,
    70821, 76762, 116363, 154816, 52365, 52397, 100347, 116346, 217983, 50926, 48523, 212519,
    168771, 240179, 39618, 116799, 9350, 181675, 45804, 151100, 121735, 9975, 80245, 47237, 1419,
    102603, 1139, 27691, 82906, 277480, 52254, 217142, 212309, 206354, 102720, 102407, 92815,
    70681, 168365, 80513, 933, 21569, 108786, 36669, 120363, 198708, 109960, 52707, 91337, 157610,
    39808, 70614, 26418, 151022, 142842, 245992, 145370, 151185, 84845, 230701, 21461, 116216,
    151150, 91310, 165476, 163323, 9692, 30007, 120642, 50839, 203252, 59694, 145613, 101700,
    1992, 280379, 235705, 141469, 60823, 173498, 232083, 60909, 218971, 240138, 2189, 2325,
    260668, 261091, 91520, 258735, 91385, 198064, 71744, 129342, 83150, 167289, 35308, 189883,
    172171, 92505, 194227, 104635, 304510, 244591, 11710, 276482, 279502, 33704, 23031, 11067,
    155195, 55755, 241894, 260755, 110866, 116839, 197001, 110621, 191063, 232022, 26571, 136091,
    122097, 94541, 223065, 231276, 11221, 118294, 257623, 154972, 53061, 53082, 123166, 131438,
    146214, 240230, 29056, 166187, 47485, 184078, 248703, 82011, 26718, 123968, 102804, 151292,
    112322, 217183, 2749, 78131, 51387, 254078, 35355, 211303, 147605, 237763, 236985, 237696,
    249429, 224935, 175738, 72266, 71161, 61822, 74986, 12795, 207213, 63601, 101035, 107753,
    131537, 236099, 163482, 185832, 91226, 77859, 85706, 60942, 124062, 175410, 205778, 166203,
    100641, 3293, 10981, 51185, 53190, 136227, 198046, 211324, 173831, 129872, 60599, 175268,
    146046, 158205, 265538, 131208, 136620, 11130, 173904, 22356, 54452, 163383, 173951, 261507,
    36789, 157662, 116265, 37291, 231006, 10599, 230350, 263765, 55781, 268333, 101727, 100393,
    116278, 196358, 100791, 172439, 304472, 169314, 100844, 193828, 240446, 299015, 144533, 49620,
    302798, 80948, 22609, 105228, 63894, 141603, 62511, 96625, 236160, 104254, 13487, 279301,
    138983, 111697, 208320, 2852, 253385, 40901, 191501, 12463, 83807, 111753, 284809, 23619,
    175805, 246289, 266754, 297725, 49087, 33023, 154182, 112513, 245499, 100695, 76066, 77349,
    197238, 108070, 41542, 199760, 208608, 63983, 232551, 49135, 3033, 175613, 62981, 72377,
    185987, 218987, 135390, 22218, 190706, 107627, 230422, 197077, 236125, 261580, 137304, 36780,
    287096, 11176, 51477, 3570, 10705, 163550, 13052, 231452, 104715, 163577, 204769, 185175,
    116551, 276723, 234974, 112206, 12079, 86453, 147562, 103382, 39015, 108866, 129398, 4270,
    278102, 147625, 156993, 13971, 263702, 63495, 82332, 166135, 152552, 97594, 111888, 37701,
    138801, 112590, 265289, 103520, 179196, 4510, 62920, 232535, 30618, 232580, 2976, 32587, 4708,
    21880, 62033, 86368, 95537, 166721, 280468, 237791, 129424, 62172, 240266, 55165, 83703,
    280480, 63326, 214369, 12358, 122160, 242245, 180982, 141645, 13532, 27935, 156549, 93812,
    11579, 158488, 257190, 311496, 312424, 286401, 97841, 237879, 257060, 139294, 139302, 256690,
    278220, 322827, 132403, 244863, 14595, 64731, 280585, 5368, 84095, 317070, 236662, 292903]
private theorem eq48c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [236466, 232789, 272489, 98309, 166899, 287587, 320000, 327786, 328787, 132618, 109155, 139450,
    256889, 278297, 194610, 209051, 232898, 256899, 305239, 152904, 5644, 310194, 256109, 236692,
    287627, 98501, 108251, 280713, 65386, 301927, 283614, 148214, 329158, 190077, 312502, 301254,
    24059, 321555, 233082, 209196, 237357, 282936, 79501, 81394, 65730, 179540, 204238, 154433,
    142404, 193888, 159917, 285399, 323757, 308653, 269590, 170094, 65948, 233198, 15246, 280752,
    91966, 5920, 160055, 233270, 231041, 280793, 125899, 240891, 235820, 280825, 15757, 264300,
    24291, 31110, 264315, 88617, 279674, 265447, 215178, 236729, 308813, 176962, 280867, 198246,
    318642, 280922, 304672, 142491, 66820, 272742, 209631, 129553, 277535, 140289, 194037, 142992,
    257519, 278464, 277536, 170512, 312581, 197160, 226313, 155676, 261116, 262242, 262296, 82579,
    260830, 235659, 173067, 213767, 43757, 43762, 153304, 262304, 324930, 160714, 43813, 320566,
    88869, 155767, 279254, 265798, 278506, 275915, 92131, 250880, 88908, 160837, 261410, 266148,
    280995, 233721, 76420, 279267, 212356, 213210, 190892, 113620, 113651, 252698, 305490, 129062,
    281011, 113753, 187307, 215336, 133898, 250962, 187375, 16542, 185557, 73857, 315497, 312622,
    181327, 84553, 277024, 252234, 257256, 57499, 293512, 140824, 220797, 134233, 134280, 243114,
    281071, 281084, 114383, 282161, 283495, 142054, 264581, 39066, 307265, 187617, 230592, 304814,
    68017, 281194, 253429, 24723, 204522, 188765, 223877, 89931, 24744, 285691, 153486, 89947,
    251275, 301075, 153514, 312022, 121922, 89968, 154274, 255451, 270388, 309208, 267556, 296792,
    328119, 34835, 264843, 46758, 319729, 321644, 149881, 177960, 149935, 57979, 17779, 277906,
    17839, 294722, 301751, 317789, 137110, 267726, 262683, 281254, 234313, 18014, 281270, 243462,
    18040, 103765, 68634, 171294, 189663, 99011, 328574, 213251, 262751, 288088, 273677, 165113,
    171421, 178049, 282305, 162206, 99389, 47927, 183285, 99430, 281301, 119681, 317345, 230636,
    197195, 320804, 127714, 275591, 168580, 107001, 311537, 265041, 311581, 212912, 79042, 178400,
    239171, 45225, 196158, 251599, 69384, 19285, 291778, 115478, 202894, 230217, 290685, 167954,
    202906, 107166, 322007, 156158, 193950, 243805, 249757, 303427, 323920, 156649, 303624,
    162812, 178663, 174676, 210882, 197914, 174693, 99904, 46971, 92232, 45453, 28241, 253231,
    69599, 297530, 295895, 171725, 315923, 45540, 154304, 45560, 297546, 163061, 211080, 178818,
    203095, 292544, 180251, 58840, 171768, 323712, 100156, 302726, 20066, 35834]
private theorem eq48c450 : m48c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1,
  0) c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1, 0)
  (c48c0 ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [36319, 27250, 203133, 8157, 35166, 20223, 48, 115852, 32669, 25545, 219215, 82238, 183658,
    109778, 224045, 51594, 184392, 59059, 25420, 8366, 59123, 272306, 70089, 28361, 47120, 35137,
    32707, 45737, 20495, 59138, 109827, 91138, 36417, 109948, 135779, 154545, 59516, 245798,
    277664, 70154, 213524, 269031, 107453, 95191, 51896, 280079, 122301, 142854, 166062, 33622,
    102637, 20953, 241235, 216872, 79347, 181861, 115928, 135301, 36523, 121691, 60214, 9905,
    311442, 150976, 33481, 48498, 25958, 204610, 27732, 872, 116118, 70307, 9668, 116313, 151177,
    1184, 151320, 288957, 235695, 60031, 21652, 145460, 116078, 257669, 32826, 93351, 205881,
    92458, 21136, 70962, 77916, 218211, 85657, 95222, 54344, 241248, 75398, 189945, 104676,
    213609, 63508, 47323, 1402, 27402, 1257, 9241, 46205, 39842, 237037, 1502, 151786, 107563,
    291297, 285290, 37186, 92841, 158180, 40052, 136072, 83511, 92758, 2231, 207847, 26596,
    219356, 219549, 146933, 163347, 116932, 128274, 12254, 276766, 219107, 179311, 61695, 77680,
    193506, 229460, 32982, 71572, 235561, 249899, 219524, 121834, 49107, 146600, 163782, 147405,
    55645, 158847, 188424, 55739, 35627, 141270, 135355, 158159, 212103, 54285, 138324, 242132,
    206047, 11763, 30069, 156736, 152051, 22392, 146992, 217295, 272397, 82507, 214210, 29710,
    142697, 163842, 185153, 163363, 143621, 111408, 111431, 97083, 29760, 296908, 138635, 63813,
    206134, 206158, 40711, 166784, 229432, 13359, 266708, 156980, 206175, 152339, 62586, 72917,
    191402, 50294, 116680, 237686, 152429, 205117, 144581, 151693, 174938, 169116, 156468, 62752,
    97579, 246144, 156521, 207469, 29916, 62835, 86086, 222984, 152594, 145934, 49101, 12805,
    72330, 4535, 37754, 4566, 51081, 22104, 5078, 144710, 2948, 2972, 169181, 118395, 236338,
    43178, 235404, 238323, 316205, 313536, 189418, 192222, 328599, 148589, 15953, 277399, 311057,
    160565, 308181, 277766, 258202, 88711, 235631, 187223, 258212, 160680, 313297, 292182, 164714,
    295042, 238486, 315310, 16249, 6971, 92156, 293416, 324558, 140540, 94936, 317955, 84471,
    16441, 273629, 177405, 209861, 236409, 281046, 258328, 260874, 135688, 303639, 126790, 233954,
    195625, 307990, 213493, 319265, 187778, 264778, 263634, 190258, 255487, 288379, 221107, 28237,
    261245, 90299, 17928, 18092, 300109, 252593, 278921, 234547, 227691, 212455, 35477, 150396,
    309093, 74400, 251776, 178775, 47011, 58805, 319962, 19904, 183506, 279093, 239338]
private theorem eq49 : m48 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [94128, 74517, 35173, 58975, 204301, 226, 168010, 118943, 51784, 91126, 277973, 20249, 28351,
    51711, 45723, 27444, 21099, 25322, 20277, 724, 129311, 118206, 51622, 151046, 142816, 79335,
    33551, 211196, 1343, 39605, 38924, 83021, 157571, 222365, 122026, 123137, 230682, 1448, 52721,
    28873, 28815, 116911, 109856, 224150, 52376, 59725, 50140, 21543, 25747, 1600, 93586, 53442,
    26552, 10495, 198845, 185101, 152174, 232128, 181899, 55891, 30306, 208310, 263812, 168880,
    22879, 91745, 31753, 9306, 39754, 155083, 96033, 234905, 70957, 36654, 100616, 52870, 77131,
    85399, 50176, 156726, 83503, 232015, 236562, 168977, 206090, 129355, 61577, 146250, 48031,
    38842, 54764, 224599, 119881, 23485, 276748, 3897, 111644, 26842, 117282, 108976, 50286, 4415,
    41481, 249839, 80032, 254102, 95386, 86784, 22112, 152751, 112052, 63713, 317157, 235833,
    276890, 50445, 314850, 311524, 318529, 275079, 275163, 187329, 185364, 306068, 303230, 222810,
    149575, 17732, 288300, 252628, 108713, 308480, 301529, 293904, 51393, 239277, 51413, 298646,
    315997]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [204276, 94128, 32236, 204301, 184039, 20160, 28397, 28351, 79641, 58975, 51711, 91126, 229181,
    20277, 45723, 93327, 129311, 26120, 9765, 109767, 51622, 193, 81917, 47607, 45691, 20346,
    95825, 8909, 138225, 212502, 32730, 32441, 79335, 50132, 277499, 83021, 80389, 52125, 123765,
    1448, 222689, 204607, 85399, 128245, 32877, 31753, 211196, 116768, 28871, 156839, 205995,
    157571, 26552, 62031, 185101, 55891, 4415, 263812, 168880, 249839, 33294, 27556, 92532, 1268,
    75071, 137820, 52721, 25757, 46220, 145556, 145693, 110185, 208019, 27781, 53461, 61422,
    231457, 145848, 198845, 61577, 232128, 181899, 30306, 105135, 124926, 48928, 129443, 26850,
    141617, 152352, 108976, 50286, 51018, 63446, 21602, 224952, 12742, 186882, 197801, 170823,
    222810, 212794, 291227, 256228, 288300, 214064, 252628, 162753, 301529, 293904]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [204276, 32208, 25246, 74517, 28283, 207110, 136958, 45691, 79641, 58975, 185609, 82782, 171816,
    229181, 51784, 28351, 20418, 59550, 51622, 76738, 47607, 115907, 123595, 118943, 39605,
    129784, 80389, 151046, 80274, 241849, 224070, 224125, 96033, 157571, 154675, 9215, 192735,
    9306, 198771, 59725, 50140, 60236, 197456, 83021, 100305, 199469, 92575, 156941, 62031,
    224952, 112567, 32730, 224150, 33294, 52376, 52472, 76099, 230682, 70957, 168350, 46220,
    76954, 204141, 100616, 36705, 204987, 83503, 154907, 53442, 122496, 10495, 232035, 248597,
    301005, 26632, 156968, 181899, 54764, 23475, 3897, 152352, 62613, 152481, 91693, 248398,
    103501, 33959, 41082, 254102, 208358, 313816, 94004, 201316, 133709, 185364, 149575, 161847,
    108713, 312124, 307452]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -1, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [204276, 32208, 25246, 74517, 28283, 28397, 136958, 45691, 79641, 212481, 82782, 229181, 51784,
    9037, 47607, 59250, 236919, 190757, 9765, 76738, 81917, 129311, 123595, 118943, 51728, 26120,
    128245, 70026, 115907, 32877, 118191, 224070, 20735, 96033, 21543, 80274, 36705, 224952,
    31753, 32730, 110290, 9215, 59725, 39605, 145649, 110185, 205995, 154675, 62031, 33455,
    224150, 33294, 9306, 198771, 46185, 217213, 47631, 46220, 76954, 145693, 204987, 83503, 27781,
    122072, 236562, 156941, 204164, 10495, 129146, 27854, 232128, 38836, 11953, 163417, 30306,
    22688, 152352, 108976, 36020, 83769, 232518, 62613, 152489, 130524, 235594, 33959, 12742,
    233466, 235833, 193407, 177247, 313484, 197812, 201316, 316673, 177668, 285084, 149555,
    102518, 252628, 312124, 156259]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -3, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [204276, 27250, 74538, 69893, 32208, 8157, 32236, 20223, 48, 25545, 84763, 219215, 32669,
    272306, 45691, 91138, 28397, 20346, 91126, 85092, 32877, 70026, 118148, 91166, 100215, 32730,
    95825, 118191, 184392, 32441, 427, 224045, 59138, 193, 121710, 33455, 20495, 47607, 51896,
    224070, 109827, 79641, 190757, 245798, 31753, 115928, 236919, 81917, 156681, 20735, 213524,
    115907, 229181, 20636, 45737, 277991, 110057, 26120, 9765, 235691, 100253, 76984, 191160,
    205995, 104528, 20277, 47120, 8602, 283218, 263664, 70154, 151177, 145581, 271071, 241881,
    872, 33198, 27732, 145649, 163299, 49570, 277499, 60103, 21136, 20839, 1184, 70962, 76796,
    224135, 123137, 9517, 121691, 1402, 116768, 52472, 46185, 75071, 47631, 145460, 46220, 151786,
    145693, 110185, 142697, 2760, 225074, 224952, 62835, 219520, 33294, 60031, 1515, 138216, 9668,
    93351, 48498, 1062, 21250, 39552, 25757, 198667, 156839, 60805, 93028, 146707, 288968, 10305,
    77916, 257669, 197043, 198435, 27781, 122072, 85798, 131419, 26206, 165512, 231457, 237605,
    62031, 23279, 29710, 111408, 107780, 102941, 105121, 131892, 145013, 259616, 22688, 141617,
    168188, 61695, 77680, 96610, 51018, 213742, 112402, 152498, 259691, 175744, 235561, 235594,
    154776, 21652, 39754, 27556, 35619, 1268, 54254, 39842, 137820, 32795, 83396, 175218, 124147,
    75167, 181993, 83452, 72524, 143781, 259304, 165740, 302955, 217236, 145750, 22270, 53180,
    147469, 156727, 124071, 54285, 218211, 61281, 53342, 11763, 204164, 77219, 207847, 145848,
    129146, 123923, 32847, 94647, 27861, 232128, 146992, 261520, 31854, 185406, 22545, 23383,
    185153, 37359, 12018, 96423, 97083, 135879, 30306, 29335, 242034, 124926, 23469, 48928, 26850,
    168510, 179311, 163949, 123651, 147127, 108976, 36020, 4277, 194351, 72917, 83769, 237686,
    21602, 186077, 175710, 232518, 152489, 130524, 91693, 111835, 30580, 156468, 105359, 97523,
    86676, 232281, 71572, 169458, 152619, 184612, 208755, 293141, 237198, 186420, 191681, 236261,
    327228, 302221, 98659, 302313, 252822, 91867, 42547, 242584, 194690, 209213, 301766, 236338,
    233466, 316205, 197801, 24349, 88626, 318520, 43485, 206466, 180512, 279328, 6839, 286792,
    278485, 311057, 160573, 177288, 279763, 160680, 196716, 164714, 327051, 255071, 236409,
    126678, 130724, 277216, 177668, 291227, 279964, 187778, 263634, 136520, 149601, 301399,
    288379, 255527, 34824, 243379, 221107, 306405, 90414, 215872, 328888, 18092, 288300, 214064,
    115204, 313166, 234450, 99556, 234512, 196189, 115425, 216184, 162753]
private theorem eq54 : m48 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [36319, 94128, 204301, 45723, 28839, 20160, 28351, 58975, 109948, 129311, 249, 212483, 198471,
    268, 70307, 70631, 109767, 135301, 52125, 51711, 92692, 82264, 116118, 212502, 115852, 107453,
    234883, 20953, 27536, 85399, 78194, 28361, 204607, 4415, 8366, 108893, 9963, 25958, 1448,
    27597, 52721, 204610, 28871, 123836, 208019, 92758, 156941, 53442, 146101, 35926, 198845,
    10651, 75398, 96233, 163514, 30214, 71955, 217295, 111330, 272397, 103167, 138606, 165761,
    12254, 229432, 266708, 4193, 77304, 50286, 119921, 111190, 315220, 168880, 249839, 189418,
    277399, 304750, 121128, 256228, 211668, 305790, 212942]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [20160, 28283, 45701, 204301, 92292, 70046, 92692, 184051, 58975, 94355, 32252, 51711, 79216,
    74568, 32700, 28839, 82264, 206554, 75901, 268, 39433, 20790, 123610, 234883, 222161, 52125,
    22189, 212502, 70631, 109767, 76703, 31787, 9037, 145311, 228171, 26016, 85222, 33525, 145358,
    150911, 212483, 115896, 178980, 52836, 203352, 1448, 9180, 208019, 119921, 240950, 4415,
    144690, 168880, 8366, 20524, 82804, 245976, 154791, 9963, 212094, 990, 198682, 27597, 28871,
    76965, 28744, 123836, 27536, 85399, 172135, 151831, 154865, 61237, 278048, 23010, 310452,
    156941, 61422, 151561, 10651, 172025, 163514, 30214, 71955, 107634, 217295, 23295, 11953,
    53939, 124931, 13923, 13425, 208582, 137965, 236182, 108014, 111190, 146489, 41481, 240595,
    264276, 43166, 245033, 264645, 121128, 306114, 305790, 278891, 234444, 121357]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [36319, 12, 184051, 92692, 253, 20198, 109948, 212481, 136958, 183658, 59059, 9037, 51711,
    51728, 52125, 39433, 115852, 204610, 85399, 129784, 28361, 82264, 135301, 110290, 180794,
    8366, 20868, 82782, 9215, 70957, 36705, 208019, 219362, 78194, 32707, 229187, 154791, 25958,
    116078, 39605, 83511, 156941, 138324, 206047, 61389, 146101, 151561, 12254, 166785, 229432,
    266708, 156980, 236182, 193506, 22735, 152429, 205117, 144581, 12632, 21625, 27941, 238323,
    189418, 212344, 50502, 15953, 193407, 277399, 16090, 292182, 285084, 264778, 161847]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -5, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [12, 28283, 69933, 115852, 92692, 184051, 92292, 20198, 249, 74568, 51711, 224048, 25718, 39433,
    32700, 8409, 20790, 122029, 212502, 234893, 51728, 222161, 31787, 82264, 223017, 52125,
    131127, 129784, 28361, 102558, 8379, 110290, 20882, 28406, 59059, 115896, 26016, 82804, 85222,
    33525, 25958, 1607, 75881, 281569, 53939, 119921, 111738, 27941, 8366, 59992, 108893, 154791,
    9963, 212080, 52836, 198682, 27597, 231972, 27536, 166636, 151831, 204968, 34007, 224422,
    138324, 206047, 61389, 61422, 146101, 3484, 151561, 13923, 4193, 77304, 22735, 179028, 108014,
    111190, 4415, 146489, 65461, 233036, 309890, 6382, 43166, 24367, 148700, 198259, 264432,
    16090, 88670, 271357, 126223, 292182, 245033, 285084, 114768, 149776]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -7, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [36319, 204276, 32208, 203133, 74517, 28283, 25246, 198462, 8157, 35166, 207110, 51554, 82238,
    115852, 173477, 219215, 45691, 25784, 35137, 20418, 136958, 70026, 25420, 91138, 237443,
    59123, 183658, 224045, 51784, 8366, 82782, 185609, 229181, 109778, 59138, 79641, 47607, 38863,
    51594, 47120, 107453, 76748, 190757, 74722, 59516, 118943, 123595, 59059, 33226, 20868, 59250,
    115907, 32707, 9087, 277664, 129784, 79347, 45737, 59550, 80274, 203239, 205995, 51728, 51896,
    118183, 20646, 36705, 288957, 311442, 95178, 115928, 36631, 224070, 110294, 9215, 48498,
    151177, 228226, 59725, 96033, 145460, 20953, 224125, 71100, 145398, 25958, 27732, 40018,
    224952, 154776, 9306, 1108, 60004, 21652, 198771, 166506, 92456, 46205, 204610, 52419, 237037,
    26088, 197456, 204987, 92841, 54285, 83503, 154907, 154675, 248597, 75398, 229314, 61592,
    217984, 128274, 172455, 152352, 191402, 185958, 117376, 229460, 91693, 112402, 112567, 132118,
    33959, 224150, 33294, 47323, 1128, 21368, 205881, 168272, 52472, 76099, 165495, 217213, 70957,
    8953, 46220, 76954, 109981, 92575, 136072, 156941, 204164, 123893, 219356, 110797, 219549,
    38976, 101770, 26632, 62031, 169029, 181706, 116932, 104676, 30269, 11953, 22545, 29760, 2760,
    217967, 166785, 229432, 179311, 266708, 156980, 232481, 72917, 50294, 237686, 232518, 236614,
    62613, 151672, 152481, 144581, 83264, 128451, 62696, 248398, 62752, 62827, 156521, 97600,
    109493, 83862, 249860, 238323, 313816, 177247, 308181, 187223, 201316, 288648, 234111, 238933,
    263634, 190258, 149652, 328778, 161772, 231662, 303395, 278921, 150396, 312124, 150446,
    234771, 307452]
private theorem eq59 : m48 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [12, 58975, 50748, 75035, 59673, 272306, 184392, 48, 204600, 51622, 36522, 245798, 60236,
    241849, 192735, 231955, 241235, 83021, 120322, 241248, 301005, 20735, 235691, 46185, 207714,
    116078, 52521, 85438, 212103, 218211, 53001, 10495, 143621, 23475, 206175, 111134, 301844,
    29916, 311057, 160565, 187732, 187778, 264778]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -1, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [12, 272306, 81917, 28397, 25718, 184392, 213524, 48, 118148, 20198, 20735, 229187, 39433,
    245798, 26120, 231955, 241235, 257669, 219362, 62835, 70154, 46185, 75071, 207714, 145848,
    129146, 4277, 144568, 122186, 97579, 71572, 29916, 235561, 235594, 103491, 274818, 235833,
    212344, 311057, 160573, 282733, 114563, 187778, 264778, 149555, 34824, 114768]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -3, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [12, 58975, 50748, 75035, 118948, 59673, 49502, 48, 28397, 25708, 25718, 204600, 32700, 8379,
    26379, 26403, 36522, 192735, 102662, 21548, 224188, 231955, 241235, 20735, 93353, 52855,
    52521, 9776, 241849, 85438, 83021, 120322, 53001, 23475, 2811, 111134, 246143, 122187, 174955,
    29916, 151750, 274818, 249034, 264778, 114768, 247415]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -1, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [12, 118948, 59673, 28397, 25708, 25718, 184392, 213524, 204600, 118148, 33525, 32700, 8379,
    77109, 223959, 20735, 39433, 245798, 26403, 20198, 192735, 102662, 231955, 257669, 131559,
    219362, 62835, 230682, 52521, 241849, 192798, 130559, 129146, 146154, 232174, 4277, 246143,
    97579, 151750, 152590, 274818, 235833, 192328, 78593, 187778, 149555, 34824, 247415]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -3, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [36319, 12, 204276, 32208, 27250, 28283, 92292, 51554, 207110, 25246, 118148, 198462, 8157,
    20198, 123595, 20223, 136958, 129784, 184051, 249, 51728, 115852, 184392, 183658, 32236,
    81917, 8366, 33525, 39433, 70026, 28397, 20735, 190757, 52125, 91138, 76748, 229195, 236919,
    25718, 213524, 115907, 45737, 33226, 118183, 59138, 79347, 8379, 115928, 20646, 224070, 82782,
    59059, 110290, 236549, 180794, 36705, 427, 40018, 20868, 70154, 32730, 59250, 9215, 1108,
    110057, 25958, 39552, 145460, 27732, 1607, 257669, 53342, 156941, 3484, 219362, 225074,
    246143, 224952, 62835, 33294, 60004, 154791, 1128, 205881, 168272, 151177, 46185, 217213,
    75071, 47631, 21136, 70957, 25757, 46220, 10901, 53180, 204987, 197043, 54285, 77219, 305201,
    61389, 239414, 146101, 145848, 129146, 151561, 31854, 29710, 2760, 229432, 147123, 4277,
    236182, 72917, 232518, 40885, 152489, 229460, 91693, 112402, 62696, 22768, 111835, 83814,
    104876, 156468, 235561, 235594, 27941, 152590, 169468, 274818, 235833, 259859, 189418, 212344,
    180512, 193407, 274100, 311057, 177247, 271357, 160573, 67024, 313484, 308181, 279763, 160680,
    234025, 320326, 285084, 187778, 149555, 149652, 243339, 328778, 288379, 34824, 234188]
private theorem eq64 : m48 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -3, -4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [20346, 48, 51784, 74517, 272306, 26016, 26120, 277664, 77109, 245798, 224125, 102558, 109778,
    59123, 231955, 80274, 122301, 8409, 52884, 77916, 92575, 27781, 123949, 123923, 179311,
    163949, 22688, 237686, 236338, 238323, 78593, 177668, 263634, 161847]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -5, -8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 30 m65 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [92692, 20346, 272306, 69933, 77109, 32441, 26120, 277664, 26016, 223017, 245798, 102558,
    213486, 119921, 8409, 85222, 77916, 27781, 122072, 281569, 123923, 163949, 22688, 225025,
    142310, 237686, 259691, 236338, 43166, 148700, 265758, 264432, 222827, 177668]
private theorem eq66 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -7, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [118948, 74517, 51784, 102383, 277664, 77109, 26016, 204600, 109778, 245798, 224125, 20418,
    59123, 185609, 223959, 145408, 120076, 231955, 92841, 213486, 97426, 8409, 59550, 9306, 52884,
    94467, 83503, 92575, 154907, 123949, 236562, 217967, 2811, 179311, 234998, 151750, 148700,
    264432, 78593, 302482, 263634]
private theorem eq67 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -5, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [20346, 118948, 74517, 69933, 51784, 272306, 471, 102383, 26016, 277664, 77109, 223017, 224125,
    102558, 109778, 85222, 231955, 213486, 97426, 8409, 223959, 59550, 9306, 52884, 39781, 77916,
    27781, 123949, 54416, 4860, 123923, 22688, 143169, 142310, 259691, 154762, 148700, 265758,
    264432, 143559, 78593, 302482]
private theorem eq68 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -7, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R07.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,3,-4) (1,1,0) R07.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,1,-4) (1,1,0) R07.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,7,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,5,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,7,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,5,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,3,-4) (1,1,0) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,3,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,1,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,3,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,1,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,1,-4) (1,1,0) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-1,-4) (1,1,0) R07.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-3,-4) (1,1,0) R07.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-1,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-3,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-1,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-3,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-1,-4) (1,1,0) R07.union m14 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-5,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-7,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-5,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-7,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-3,-4) (1,1,0) R07.union m14 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,7,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,5,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,7,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,5,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,3,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,3,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,1,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,3,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,1,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,1,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,7,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,5,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,7,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,5,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,3,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,3,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,1,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,3,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,1,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done43 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,1,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-1,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-3,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-1,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-3,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-1,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-5,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-7,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-5,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-7,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-3,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-1,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-3,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-1,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-3,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-1,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-5,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-7,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-5,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-7,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done64 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-3,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 17 29 dirs17 dirs29 (3,3,5) (0,0,-1) (1,1,0) R07.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 17 29 dirs17 dirs29 (3,3,5) (0,0,-1) (1,1,0) R07.union 0 :=
  done0

end Sun273568.Quad.Geo3.R07.NegZ

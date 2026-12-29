/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R07Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R07.NegZ
/-- Packed bitset 0 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask0 : Nat := sunMask% [
  "g121/3ff7ff33f3ffbbfbffbbfbffbffbff37f3ff73fbffb3f3ffffffffbbfbffffffff33f3ff3ff3fffff",
  "fff33f3ffbbfbffbbfbffb3f3ff37f3ffbbfbf15ff3fdf7f5f9b3f1f153f7fffffff5f7f1f373f3f19bf3f",
  "f77f7ff9ff9fddff9fffffff11bf1fffffdf313f3f113f9ffd7f5f593f1ff17f3f99bfffffffffbfff9fff",
  "ffffbfffbfbfffffffffdfffffdfbfffbfffffffbfffbfbfff9fbfffbfffff9fffffdfbfff9fbfff9fbfff",
  "bfbfff9fbfffbfffff9g122/1ff7ff13ffff91f1ff35f3ffffffff1ff1ff71f1ff93f3ff77f7ff99f9ffdd",
  "ffff11f5ff11f1ffddfdff33ffff31f9ff33f3ff99f1ff15f3g13/d57f5fb99f9f333f3f33bf3f515f1g13",
  "/777f7ff99f9f9dffbf311f9f151f1ffddfff131f5f111f9f333fff1f3fff115f3f999f9f11ff3f913f9f1",
  "bff1fffffff33ffbf595f1f371f7f19ff3f777f7f999f9f9ddf9f99df9f115f1fffffff111f1f311f9f3f1",
  "f1f9f9f9f115f3fffffffbbffbg13/999fbfb37fffd15f1fb71f1f993f3ff77f7f999f9f9ddf9f911f5ff1",
  "1f1ffdffdf991f1f91ff9fb13f1f999f1f915f3f999f9f11ffbfb13f9f191f9f111fbf333fbf515fbfb71f",
  "bf193fbf777fff999f9f9ddfbf9b9f9f1f1f9fffdfdf111fff91ffbfbf3fbf191f9fffffffbbbfbf11ffff",
  "91bfff199fff519ffff3bfff51dfffff9fff19bfff77ffffd99fff9ddfff55dfff1f9ffffddfff119fff11",
  "ffff399fff199fff99dfff9f9fffffffff99ff9f9d9f9fffffffbfbfbfd9ffdfbf9f9f99bfffffffff999f",
  "9f9dffbf99bf9ff9bf9ffddfdf999f9f999f9fb99f9fffffffb9dfffd99f9f9dffbf953f1f1d1f1fdd9fbf",
  "373f3f555f1f371f1f5d3f3f777f7f9ddfff9ddf9f551f1f3fff3ffdffdf555f5fffffff351f5fffffff15",
  "5f3f9d9f9f15ff3f913f3f191fff139f3fbbbfbf715f1f771f5f1b3f3f77ff7f999fff9fdf9g14/ddfdfd9",
  "9fbfffffff333f3fffffff115fffbbffffd5ffffb1ffff9fff9f91ff3fb3ff3fd1ffffb7ff1f99ff3ff7ff",
  "7fffffff9fff9f91ff1f91ff1ffdffdff1ff1f91ff9fb1ff1f99ff3ff7ff3f99g10/b37f3f591f1f95ff3f",
  "33ff3f515f1f371f1ff93f3fffffff9f9f9fbfffbf111f1f911f1fffffff511f9f111f9f711f1f591f1f11",
  "5fbf99bf9f55ffffdf7f5f195f1fb99fbfb33f3f515f1f77ff1f193f3ff77f7ffd9f9fdddfdf11ff1f5f1f",
  "1ffddfdf111f1f515f9ff11f1f3f3f3fffffff9f9fbf11ff3f917f1f195f1f337fff337f3f715f1f375f1f",
  "197f3f777f7f9fdf9f9ddfff115f1ffffffffddfdg13/315f1f19df9f91ff3f99df9fddffffd7ff5f5dff5",
  "f55ff7fffffff55ffff77ff5f5dg16/dfffdf55ff5f5fff5ffdffdfddffdf55ffdf77ff5ffdff5f55ff7fd",
  "dffdf7fff7fb3bf1fffffff313f3f33ff3f715f1f371f1g14/9bf9ffdff9ff19f3f3f5f1ffddfdf31ff1f7",
  "55fdf351f3fbb1f1f3f5f3ff9bf9f11ffffb9ff9f3fff9f15ffbf3bffbff1ff9f37fffff9ffbf7g11/ddff",
  "df11ff9ff1ffdffdffdf11ff9f55ffdf3fff9f1fff9fffffbf99ff9f51ff3f99bf9fffffff111f3f333f3f",
  "515f1f371f9fbb7f3f777f7f999f9fbddf9f131f1ffffffffddfdf1f1f1f333fff391f9f5ddf5f1f7f3f99",
  "9f9f3fff3fbf3f1f3f1f3f7f3f3f3fbf3f7f5fffbf9f9f3f3f3f7f7f7fbfff9fbfdf9f3f1f1fbf9f9fffff",
  "ffff1f1f7f1f9f3f3f3f3f3fdf3f5f3fffffff9fffbfffffff9bdfbf9f9fbfbbbfbfdbdfbfbf9fbf9bffbf",
  "ffffff9bbfbf9fdfbffb9fffdfdfffffdfff9b9fff9b9fbfbfbfbfdbffbf9bdfbf9b9fbf"]

/-- Packed bitset 1 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask1 : Nat := sunMask% [
  "g145/bg11/73ffffbg11/bg17/3g17/bbfffffbfffffbffff37g370/3fffffdg11/3g17/7g11/7fffff9ff",
  "fffdfffff7fffff1fffffdg11/3g17/1g130/75g22/7g12/7ffffdffffff7ffffdddfffddg10/7dg10/7ff",
  "ffff5ffffffdfffffdfff55g10/bg23/bg17/9dg10/9dffff9dffffdffffff5fffffdg11/7fffff5g10/d5",
  "ffff9fffff3bfffff9g11/bbfff3b7g15/ddg10/99bfffbfffffdfffffdg11/3g11/bf3fffbbbg15/75fff",
  "fb3g11/9fffffbffffffdfffffdfffb9ffff77ffffd9ffff9ddfffd7ffff1fdg16/dffff3ddfffbbdfff99",
  "ffff9fdg39/bf9ffff9g10/99ffffbdffffdffffff9bg11/dffff9g16/b9ffffdfbffffdffff95g11/dfff",
  "f3g11/7g11/77ffff9dffffbdfffff7ffff3ffffffdg16/7g11/15ffff9fffff3dg17/b9fffbbg12/bfff9",
  "g11/999fff9fdg16/ddfffffdfffffffff3f3fffffffff1dg11/dfffff1g17/bg11/7fffffdfffff7g17/7",
  "g23/1fffff5fffffbfffff7g46/3g17/bfffffbg11/bg23/7g11/7fffffbg125/3bg22/3f7fffffffff3ff",
  "fff99ffff7f7fffdfffff9dffffd7g28/357fffbbffff91g16/dg29/7ffffffdg28/5ffffffdg28/5dffff",
  "dfffff7g18/3ffff7bg29/bg11/7ffff7g23/77g162/5fff7f7fffffdffff71fffbbffff777ffff99fffbd",
  "dfffdf5g15/7fdffff33fff3d1fffffdfffff7fff9f9fff3g23/3g17/bfffff7f7fffffffffbfdfffff7ff",
  "fbfdg17/5fff3f7fffffffff3f7g63/bbbg27/bffffffbbfffbffffffbffffbbffffbfbfff"]

/-- Packed bitset 2 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask2 : Nat := sunMask% [
  "g158/7ffffbg29/3g18/bfffffbg382/3fffffdg11/7g59/dg11/7g148/77g22/7g17/dg48/7g71/dg35/d",
  "g11/7fffff5g29/dg12/bfff7g17/ddg22/dg35/bg18/7fffff3g11/bg82/bbg52/bfdffff9g22/dffffff",
  "9g17/bg149/dg40/dg36/ddfffffdg11/bg22/dfffff3g35/dg47/3g64/3g203/3g23/7f7fffffffff7fff",
  "fff9ffffff7g15/dg30/5g28/dg29/7ffffffdg35/dg40/7g18/3g77/7g162/dg11/dfffff5ffffbffff7f",
  "7g35/dffff33ffffdbg21/3g23/7g25/7g23/dg17/7fffff7g124/bg16/"]

/-- Packed bitset 3 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask3 : Nat := sunMask% [
  "g145/bg11/73ffffbg29/3g17/bbfffffbfffffbg376/3g17/7g17/7g11/7fffff9g17/5fffffdg160/77g",
  "22/7g12/7ffffdffffff7ffffffdg15/7g18/7g28/bg23/bg17/ddg22/dffffff7fffffdg11/7fffffdg22",
  "/bbfffff9g11/bbfffbbg16/ddg22/dfffffdg25/bg22/7ffffb3g11/bfffffbg29/bg16/bg29/bbg54/9f",
  "fff9g11/9g10/dffffff9bg16/9g24/bffffdffffb5g16/3g11/7g11/77fffffdg16/3ffffffdg34/dffff",
  "ffdg22/bbg16/dg12/99g22/ddfffffdg11/bg22/dfffff3g17/bg11/7fffffdfffff7g41/1fffff7g58/3",
  "g35/bg167/3g23/3f7fffffffff3ffffff9ffffff7g15/dg30/57fffbbg22/dg29/7ffffffdg76/7g18/3f",
  "ffffbg29/bg41/7g174/dfffff1fffffffff7f7fffff9g35/3fffffbg15/df9fff3g23/3g25/7g21/bfdg1",
  "7/5fffff7g76/bbg46/bg12/bfff"]

/-- Packed bitset 4 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask4 : Nat := sunMask% [
  "g127/73g16/bfffff7fffff73ffffbbg11/bg11/7ffff3g11/33ffffbbffffbbffffbbffff77fffffbg11/",
  "7g10/73g15/7fffffb9bg16/dg10/bfbfffffffff333fff73bffffd7fff79fffffdfffffdbg244/1g17/3g",
  "11/7fffff7g11/7fffffbfffffdg11/1fffffdfffff3fffffbg11/dfffff7g16/d57g10/3ffff33ffff7g1",
  "8/7g10/dg11/37bffffddfffb33fff711ffff73fff3fffff555ffffd9fff33ffff93bg15/33ffff7fffffb",
  "79fff9bffff77g10/dfdfffffdfff1fdfffffffff339fff339fffffbfff9f9fffd7dfffffffffbbg17/bbf",
  "ffb37ffff7fffff71fffd9bfffffffff999fffddffffdf5ffff11ffffdffffb95fff93fffff93fff9f9fff",
  "f55fffffffffb9ffffb9bg15/bbg12/dfff99g10/99bfffffffffdfffff9f9fffffdfffb9dfff99ffffffb",
  "fffdddg16/7fffff3g11/3fffff3g17/bg11/bg29/3fffffbg11/bg54/9fff9fbfffffffff9b9ffffdffff",
  "dffffff9bffffdg10/9dfffffdbg10/ddfffdd9ffffdffff957g11/bfff37g10/7fbfffddbfff777fff9df",
  "ffffdffffdfffff3g11/757g10/73fffffffff5f7fffddg125/7fffff1g11/bfffff3fffff7fffff7fffff",
  "9fffff7g23/3g11/1fffff5fffff5fffff9fffff7fffffdg28/3g11/3g17/bg17/bg17/7g11/7fffff7g11",
  "/75ffffdg12/bbfffb3fffff7ffff77fffff9bffff7fffffd9fffffffffdfffffff9fffffffff31ffff5g1",
  "1/bfbfffffffffdfdg10/57g10/77fff7f7fff77ffff775ffffdffff7f7fffffdffffddg16/ddg16/57fff",
  "7ddffff5fffffddffffdg17/7g16/77ffffddg28/7ffffffdfffffdffff5ffffff7fffffdffff55g10/7g1",
  "8/33fff73ffff77g23/9bg11/dfff7f5ffffddffff1fffffddfffff3ffffb1fffff5ffffdbffff3g17/7ff",
  "ffbbfffff7ffffb7g35/bg10/b3fffff7g10/bg17/7fffff9fbg11/7fff3f7fff7fffff7f1fffbfffff7f7",
  "fff9f9fffffdfffdf5g11/dfffffffff3f3fffffbfffdfdfff5f7fffffffff3fffffbf3g15/3fffff7g11/",
  "bfbfff7f7fffbfffffffdfffffffffbf9g15/7f1fffff3fffff3fff7g11/bg19/bg21/9g11/9bbfffdfdff",
  "fffdg15/bb9g15/dbffffdfdfffdf9fff"]

/-- Packed bitset 5 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask5 : Nat := sunMask% [
  "g151/7fffff73ffffbbg28/3g17/bffffffbffffbbg35/bg22/9bg16/dg12/bg10/bfffffbbg10/bg257/1",
  "g17/7g11/7fffff7g11/7fffffbfffffdg11/5g11/7fffffbg148/77ffffdg17/7g12/7ffffdffffff7g10",
  "/dfdfffffffff7fdg16/7dg27/bg23/bffffff7g10/ddg16/ddffffdffffff5fffffdfffffdfffff7fffff",
  "dffffbg18/9fffff9g34/d9g11/9bfffffffffdfffffdf9fffffdffff9g12/bg22/7fffff7g11/3g35/bg2",
  "9/3g17/bg54/9fffdfbg10/b9ffffdffffdffffff9bffffdg11/dfffffdbg17/9ffffdffffb5g16/3g11/7",
  "g11/77fffffdfffffdg10/3g12/5g28/dg132/3g23/7fffff7fffff9fffff7g23/bg11/5fffff5fffff7ff",
  "fffbg40/3g11/3g222/77fff7f7ffff7ffff7ffffffdffff7f7g10/dg35/57g57/7ffffffdg35/dfffffdg",
  "34/7g18/3g11/7g23/9g23/dfffff1g154/7g37/1fffffffff7f7fffff9fffffdfffff7g23/3fffffbg21/",
  "3g23/3g19/bfff7f7g23/9g17/1fffff3fffffbg15/bg54/bbg28/bg30/bfff"]

/-- Packed bitset 6 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask6 : Nat := sunMask% [
  "g260/bg51/bg11/bfbg274/7g53/bg17/3g17/bg34/d77g15/77g34/dg11/77g11/7ffffff5ffff77g17/d",
  "fff37ffff93bg16/7g10/bf9fffbg17/dfdfffffdfff5g17/33dfffffbfff9f9g15/bg18/bbfffff7g11/9",
  "fffdg12/bbfffdfffffdfdffff3g11/bffff93fffffb3fff9f9g22/bg34/dg12/bbfffffffffdfffffdg12",
  "/bg12/bfffdfdg16/7g17/3g35/bg29/7fffffbg11/bg54/bfffbfbg10/bbg16/bg24/bg17/bfffffffffb",
  "7g16/7g17/dg29/3g11/77g155/7g17/bfffff7g47/bg11/7fffff7fffff7fffffbg137/7g17/bbg23/bg1",
  "1/9g33/7g11/bfbg11/dg10/77g10/77fff7f7g71/7fff7g36/7g77/7g22/7g18/3g35/bg29/3g17/bg17/",
  "7g17/7g53/bg10/b3fffff7g10/bg17/7g19/7g17/9fffbg13/9fffffdfffff7g21/3f7fffffbfffdfdg15",
  "/3fffffff3g15/7g73/3fffff3g15/bg41/bg12/bbg27/bbg17/bg12/bfff"]

/-- Packed bitset 7 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask7 : Nat := sunMask% [
  "1f9ff51f4ff0ffffffbf0ff0ff8ff87fffff3f3ffa1f1ff81f0ff0ff0fff5g17/bffffcbfaffc9f4ff09ff",
  "fff3f0ff4ff4ff4ffcffe3fe23affefbf3f627fbfff3ffffaba7ff67g13/bfeafa3f6a7f7f6eg14/bffabe",
  "3f6236ffeaffbf63b33f7f377f6676fffbfb1f81105f4f553fa37f9f0ff0ff8998fff55fff73329f011f1f",
  "f350ffffff7f4fdg13/bff99c3f01141f49f0dfcddf1f1f145f4574ff8bdaff8430fffffffff27f9f2f1ff",
  "f88f87ff4ff7f77771f0110ffffff1f995f5f5dg17/c9c3f00143f7bf2bfaaba1f0f945fc47fff889a3f81",
  "f8bf2ff23f22ffdf4fffffaafa7ff4ff3f73f31f01f09f10f81f28ff5f4cg17/cfcbf11f53f48f0ffffff7",
  "f4ff47ff6f6ff8afa1f8818ffffff3f2a7f9fff18ff88987ffc5f3f3a7a1f09183f1c581f48ff7f6g23/19",
  "1d9fc8fabfffbf1f8f1c5f4c7cff889a1f88901f4f903f2a7fff2f32ff889a7ffc5g13/1f99513f2e7f5f4",
  "fdg13/bff8fcbf2b7e1f49f09f08f8ffffff5f4df4ff999b1f9d111f8f103fa67f9f8f10ff8d9a7ff45fbf",
  "b6323f9510ff95511f9d5fdfccdg13/bffc9d3faf5f3fccf09f84989f8f345fc475ffcf9f9fa214dfffdcb",
  "f267f9f0f14ff8c9efff45fbff236dff1149f80549f885fdf5fdg13/bffa9cff7115ffffff9f20949f0f34",
  "df4474ffffffff9090ff3f90ff32g10/babefff4ffff3fb2ff1391ff1fd0ff98dfff5cdg16/afcff30b4ff",
  "f8f0ff1290ff1f9fff54f4fffa9a1f80325f0f3fffffffdf0f30ff8ab8ffffffbfbaba1f113fffffffff09",
  "7f5f4cg14/bff8bc7f44f41f4df0df55ff9f8fbc5f457cff98babfffbf3f6f323f267fffffffffaebafff7",
  "7f7f3633g12/3f3eff7f6eg14/bffebe3f2636bffefaff26baffffff7f6676ffeefe1f81f21fff12ffffff",
  "9f8f50fff9d87ff55f3f33331f0f903f23721f097f5f5ddg19/3f11151f4df09f01901f0f165f4574ff899",
  "g121/1fa0f01f3f913f23ff9f6f90ffffdc7ff4ff3f32b23f21905ff4d45f6cdf5ffcdg13/bffdffff3195",
  "1f68f0ff2090ff2f947f6ff6ffb9fbg120/1f80f05faff4ffa27fbf8f98ff9b997ff6df3fba321fc1f01f8",
  "0501f885f5fccg14/bff89c3fa1145fcdfc9fff911f8f14ffccfdffc89adfccdf5fff5f7fe6ffdf5fffffe",
  "cff7ff55f7ff77f5f455f5f465fff6c5f7ffcdg17/df7f447f7f4cffdf44df5f4f5f5ff57ffffddf1f80f1",
  "3f2ff3bf33g10/88fc7ffcff3f7ff23f01f01f00f41f28ff5f4eg14/bff8fdbf12ff1f58f89f80ffff2ff4",
  "5f4cf4ff88fa3ff3321fff103ff37fffff31fff9987ff77f3ffbb21fff101ff1503ff95g22/9bcffff141f",
  "fdf0ffffff9fff9c7ff574fff99affffff1fff183ff67f9fff19ffff98fff45fbff63a1ffd581ff4581ffd",
  "dfdffcdg13/bffebe3fff1c5ffcffdff4dc1fff1c5ff47cffff9bffffff9f0f92bf22ffff0f13ff899f7ff",
  "45f3fbf3f1fc1f21f05521f085f5f4cdg13/bff89f3f02963f6af2dfecde1f0f16ffffffff8f9a3fe23f1f",
  "4f183f627f9f4f12ffffd87ff45f3ff2ba5f41103f62f21f5c5g25/3f4214ffffffbff2b21f7f945ff474f",
  "fc89a1f8038g12/9f8f54fff898ffffff3ff2321fc1119f80501f8a5f5fdcg14/bff89cbf899cffffff9f8",
  "09f9fff9d5fc474ffccde"]

/-- Packed bitset 8 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask8 : Nat := sunMask% [
  "1f9ff11f0ff0ffffff9f0ff0ff8ff87fffff3f3ff21f1ff01f0ff0ff0fff5g17/bffffcbfaffc1f4ff09ff",
  "fff3f0ff4ff4ff4ffcffe3fe232bfefbf3f627fbfff3ffffaba7ff67g13/bfeafa3f6a7f7f6eg14/bffabe",
  "3f6236bfeaffbf63b33f7f377f6676fffbfb1f81105f4f553f237f9f0ff0ff89987ff55fff33321f011f1f",
  "f350ffffff5f4fdg13/bff99c3f01141f49f0dfcddf1f1f145f4574ff8b9aff8030fffffffff27f9f2f1ff",
  "f88f87ff4ff7f77771f0110ffffff1f195f5f5dg17/89c3f00143f7bf2bfaaba1f0f145f447fff889a1f81",
  "f03f2ff23f22ffdf4fffffaafa7ff4ff3f33f31f01f01f10f01f28ff5f4cg17/8fc3f11f53f48f0ffffff7",
  "f4ff47ff6f6ff8afa1f8818ffffff3f2a7f9fff18ff88987ffc5f3f3a3a1f09181f18581f08ff7f6g23/19",
  "1d9fc8fabfffbb1f0f1c5f4c7cff889a1f88101f0f103f2a7fbf2f32ff889a7ffc5g13/1f19513f2a7f5f4",
  "fdg13/bff8fc3f2b361f49f09f08f0ffffff5f4d74ff999b1f95111f8f103fa67f9f8f10ff8d9a7ff45f3f",
  "b6321f9510ff95511f9d5f5fccdg13/bffc9d3faf1f3fccf09f84901f8f345fc475ff8f9f9fa214dfffdcb",
  "f227f9f0f14ff889efff45fbff2369ff1149f00549f085fdf5fdg13/bffa9cff3115ffffff9f20949f0f34",
  "df4474ffffffff9090ff3f90ff32g10/babafff4ffff3fb2ff1391ff1fd0ff18dfff5cdg16/afcff30b4ff",
  "f8f0ff1290ff1f9fff54f4fffa9a1f80321f0f3fffffff9f0f30ff8ab8ffffffbfbaba1f113fffffffff09",
  "7f5f4cg14/bff8bc7f44f41f49f0df55ff9f8fbc5f4574ff98babfffbf3f2f323f267fffffffffaeba7ff7",
  "7f3f3633g12/3f3e7f7f6eg14/bffebe3f2636bffefabf26b2ffffff7f6676ffeefe1f81f21fff12ffffff",
  "9f0f10fff9987ff55f3f33331f0f103f23721f097f5f5ddg19/3f11151f49f09f01901f0f165f4574ff899",
  "g121/1fa0f01f3f913f23ff9f2f90ffffdc7ff4ff3f32b21f21905ff4d45f6cdf5ffcdg13/bff9ffff3195",
  "1f68f0ff2090ff2f947f6ff6ffb9fbg120/1f80f01faff0ffa27f9f8f98ff9b997ff65f3fb2321f81f01f8",
  "0501f885f5fccg14/bff89c3fa1145fcdf49fff911f8f14ffccfdff889adfccdf5fff5f7f66ffdf5fffffe",
  "cff7ff55f7f777f5f455f5f465fff6c5f5ffcdg17/df7f447f7f4cffdf44df5f4f5f5ff57ffffddf1f80f1",
  "3f2ff33f33g10/88f87ff4ff3f3ff21f01f01f00f01f28ff5f4eg14/bff8fd3f12ff1f58f09f00ffff2ff4",
  "5f44f4ff88fa3ff3321fff103ff37fffff31fff9987ff77f3ff3321fff101ff1501ff95g22/9bcffff141f",
  "f9f0ffffff9fff9c7ff574fff99affffff1fff183ff67f9fff19ffff98fff45f3ff63a1ff5181ff4581ffd",
  "5f5ffcdg13/bffebe3fff1c1ffcffdff4dc1fff1c5ff47cffff9bffffff1f0f123f227fff0f13ff899f7ff",
  "45f3f3f3f1f01f21f01521f085f5f4cdg13/bff89f3f02163f6af2dfecde1f0f16ffffffff8f9a3fe23f1f",
  "4f103f627f9f4f12ffff987ff45f3ff2321f41103f62721f585g25/3f4214ffffffbff2b21f7f145ff474f",
  "fc89a1f8030g12/9f8f10fff898ffffff3fb2321f81111f80501f8a5f5fdcg14/bff89cbf899cffffff9f8",
  "09f9fff9d5fc474ffccde"]

/-- Packed bitset 9 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask9 : Nat := sunMask% [
  "3fffffdf7ff5ffffffff7ff7g12/bffffbdg13/bfffdg22/dbfbfffff7ff3ffffff3f3ff5ff7ff5fffffff",
  "ff3fbg51/bg26/7f77f7fffffffffbfb7ffff77f7ff7fffbfbffffffdf5ff5ffffffbf3ff3fffffffffdff",
  "fffbfbdf77g35/dfd3f33f71f5ff3fffdff1ffff55f5dfdff9ffbg240/5ffffbg33/bfbdg11/dff9g37/bf",
  "fffff5fffff7ffffffff9fbffffffdf5ff5ffffffff3ff3g36/dg20/dfdbf3bff1f5ff3ff39f9ffffff5f5",
  "ff5ffd9fb1ffdff9f9fffffffffbfbg12/dffbfbfff7g17/dg29/3fdfffffbdff9fbfffffd5ffffffff9ff",
  "3ffdg11/bf3g15/bffbffdff7ffffffffdf9fffdg25/73g10/33ff9f9fffdf57g11/9f9fffff9g21/dffff",
  "bffbg14/b9g25/dfffdfdffffffffbbf9g21/bfbff1g11/3ff3g14/bbfbg15/bg25/dff5ff5fffff3ff77f",
  "ffffffdff5ffdff9bfbg38/bffbg14/bg29/bffffffffbffbffbg21/3fbfffff3g11/bfffffffffdfffffb",
  "fbff7g12/9fffffdg22/75f5ff7ff3ff71ffff7fffff7ffffff9g122/1ff1g14/bg14/dffbffbff7ff7fff",
  "fffffdffdffdffdg17/dfffff1ff5ffffffff1ffffffff7ffffffff9g122/3ffdg14/bfbg21/7g13/9bg26",
  "/3ff9ff7fdfffffffffbfbg11/ddg22/7g12/dg10/77g11/dfffffdg20/7ff5ffffdfffff75ff7f5fff7ff",
  "5ffffffffdffdfdg36/7ff7ffffffffdg26/dfdffffff5ffffffff5g26/9ffff1g11/3g12/bffffb5g38/d",
  "fdfffff55ffff7ffffff9ffffdfff5f5fffdfbffffffbffffbffffffbffffbg12/bffffbg42/3fffff7g11",
  "/3fffff7ff7g14/bf1ff3ffffffff3ff3g12/bfbfff7ff7g10/99fffffdg17/dffbf9bff3f7ff3fffdff3f",
  "dg15/3ff3ffdf7ff9ffffffbg14/dg20/dffdg26/3fd3g11/3f71f7ff57ff5f5fff9fb9ffff9g12/bfbg15",
  "/bffbfbdg11/df9bffdffdg17/dfdbf99fdfffffffff9ffdffffddfddfdffddff"]

/-- Packed bitset 10 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask10 : Nat := sunMask% [
  "g204/7f7g21/7f7g29/7g63/7f7fff7f7g473/7fff7f7g15/7f7fffffffff5fffffdg53/dg29/7fdg47/7g",
  "33/dfdg29/7g17/dfffff5g479/7g369/7g55/dg27/7fffff7fdg23/dg23/7g83/5fff7g11/dg89/5g289/",
  "7g35/dg35/7g113/dg33/dg59/dg25/dg21/dfdfffffdfff"]

/-- Packed bitset 11 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask11 : Nat := sunMask% [
  "7fffffdg13/7ff7g68/7g11/7ff7ff7g93/7f77f7g38/7ff7ffffffff7ff7fffffffffdg11/7g35/dffff7",
  "ff7fffffffffdg11/dfdg303/dg70/7ff7ffffffff7ff7g62/7g21/7f7ff7ffffff5fffffdg26/dfffffff",
  "f7g17/dg29/7fdg18/5g28/7g24/7g40/77g22/77g41/dg23/dg25/dfffffdg11/dg26/dg74/dffdff5g17",
  "/dffdffdg137/7g32/7g65/7g129/5ff5g29/dg11/7ffffffffdffdffdffdg17/dffffffff5ffffffffdff",
  "ffffff7g131/7g41/7g13/dg27/7fffff7fdg23/dg23/7g12/dg10/77g11/dg34/dffffffdffff5fff7ff5",
  "ffffffffdffdg38/7g38/dffffffff5ffffffffdg43/7g57/dfdfffff5g17/dfffff5g134/5ff7ffffffff",
  "7g21/7g13/dg35/7ff7g57/dg23/dg28/dg20/dfffdfdfffdg62/dffdg25/dg17/dfffffffffdff"]

/-- Packed bitset 12 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask12 : Nat := sunMask% [
  "g206/7g23/7g29/bg63/bfbg15/bg13/bg369/df5g51/dg23/bf3fff7f5fffff3fffffffff5f5fffffdfff",
  "ffffff9f9g11/bg15/bfbg21/dg29/3fdfffffbfff9fbfffffdfffffffffbfffffdg13/bg35/bfffdg37/3",
  "fff9f9fffff5g47/bg17/bg221/bg17/bg29/bg11/bg107/7g11/7g11/7g369/3g19/bg35/9g27/3fffff7",
  "fdfffffffffbfbg11/dg23/7g77/7fff7f7fff7g101/dg119/7g35/bg77/3fffff7g11/3g23/bf9g11/7g1",
  "7/bg17/9g27/bf9fff3f7g11/dg15/3fffffdf7g95/7fff7g11/bg55/bg27/bg35/"]

/-- Packed bitset 13 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask13 : Nat := sunMask% [
  "g177/bg26/7f77f7fffffffffbff7ffff77f7ff7fffbfbffffffff5ff7ffffffff3ff7fffffffffdg10/77",
  "g35/dffff7ff7ff5ff3g14/5dfffffffbg279/bg17/bg37/bffffff5g23/dffff7ffffffff3ff7g36/dg23",
  "/bf3g11/3ffbffffff5f5ff7ffdffbffffff9f9g24/dffffbfff7g17/dg29/3fdfffffbfff9fffffffd5g1",
  "1/7g16/3g18/bfffff7g10/bg45/bfffffff77g19/bg21/dg23/9g82/7g17/bbg46/7ff7fffffbff77g10/",
  "7fffffbbfbg56/bg29/bffffffffbffbffbg29/7g32/7g41/7ff7fffff3ff7fffff7fffff7g129/dff5g14",
  "/bg14/dg11/7g11/dffdffdg17/dfffffbffdffffffff7g17/bg122/7g41/7g13/dg27/7fffff7fdg23/dg",
  "23/7g12/dg10/77g11/dfffffdg20/7ff7g10/77ff7f7fff7ff5ffffffffdffdg41/7g35/dffffffffdg35",
  "/dffff3g11/7g18/7g38/dfffffff75ffff7ffffffdg143/bf9g11/3ff7g14/bfff7g13/9g29/dfffff7ff",
  "7ffffff3g17/7ff7ffdf7ffbffffffbg14/dg23/dg28/dbg14/1f7ff77ff5f7fff9fbg120/"]

/-- Packed bitset 14 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask14 : Nat := sunMask% [
  "3fbfff3f7ff7ffffffbf3ff7g12/bfbfffff7g11/9fff5g23/bfbfffff5fffffffffbf9fffff5fffffffff",
  "bffbfeg27/eg20/bffaff7ffeg19/e3f73f7fffaffff73f73ffff7fffffefffbg10/7ff7ffffffff3ff6g5",
  "9/cff5ff7ffdffdffffffff5fffff5ffcfffffeg120/bfb3febfbff6g21/cg20/9fb8ffdffcg20/bff3f5f",
  "fd9f5ffffffffdff4fff7feffdeffffbafeg27/effbfbbffff7fffffffff9fd8ff7g29/bffag22/99g122/",
  "3fbfff3g26/dffffbfff7ff7ffffffff9f9dffdg29/3fdcffdf94ffffbfffffd4ffffdfffbfb3fffffffeg",
  "24/bffbfffff7ffffffffbfbbg20/bffbffff73g14/bf7ffeg23/6g21/cg10/77g10/d8fffffcg19/eff73",
  "f7ffffffff56ffff5fffff5ff5fffffffffaf6ff7g14/eg14/bag41/afcff57f5ffdffdff57fffffffdff5",
  "ffcffbafeffffff7f7ff7g26/beg16/befffffeg20/7f37f7ffffffff3ffefffffffffefefffefefffff7g",
  "17/6g20/7g41/7ff7fffff7ff7fffff7ff6g132/bff2g14/bffff7fffffffffeg11/7ffffffffdffcffdff",
  "dg14/bffdfffff3f7dffdf5fff0fffffff5fffff7fffbg122/7ffff77g35/7g13/dg32/57fdffdfffff57f",
  "dff5ffffffffdg23/7g12/dg23/cg29/7fffffcffff54ffff7ffffff5ffffffff3fb3ff3f3g27/bfffffff",
  "77ffffffff9fbcffdffeg14/bff9ffbf9bff1f5cffff99ffffbg11/bfffffffff3ffff6g11/7g12/bfffff",
  "7g11/bg26/9fcfffff51ffdf5ffffff9ffffd7ffff4fffbfeg126/bffff6ffffffff3ff7g18/7g11/bf9g2",
  "1/bfffffff5ff7g12/3f3ff7g12/bffefffffffeffffffbg14/dg23/cg28/dg15/9ffffdfffdfdffdcfeg2",
  "3/6g12/bfffff7g11/9fffff5g17/bffffebffffdffffffdfffff9ffffdg11/e"]

/-- Packed bitset 15 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask15 : Nat := sunMask% [
  "7g19/7ff7g36/dg49/7g137/7ff7ffffffff7ff7g62/7ff7g20/7ffdg129/7fffffff7g21/dg20/dffdffd",
  "ffdg23/7f5ffddf7ffffffffdff5fff7ffffdg60/dg59/dg155/dffffffff7g11/dffdffdg29/7fddffffd",
  "g12/5g11/7g41/7g40/77g65/dg23/dg67/7g77/dffd7f5ffffffffdffffffffdffdffdg90/7f7ff7g35/7",
  "g17/7g20/7g50/7g167/7g30/dffdffdffdg17/dfffffff7dffff7fffdfffffff7fffff7g126/7g41/7g47",
  "/7fdg23/dg23/7g12/dg23/dg29/7g10/ddffff7ffffff5ffffffff7ff7g40/7g15/dg20/dffffffff5f7f",
  "fffffdg43/7g18/7g38/dfdfffff55ffdg13/dfffff5g137/7g30/7g43/5ff7g63/dg23/dg28/dg24/dfff",
  "fddg25/7g18/7g17/dg28/dg17/dg12/"]

/-- Packed bitset 16 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask16 : Nat := sunMask% [
  "7fffffbg16/7g60/bg166/7g11/7g227/7g75/bfffffbg13/7fff7g254/bg35/7ff7ffffffffbg56/7g89/",
  "bfffffbg43/7g45/bg29/bg163/7g113/7g17/7g71/7g167/7g71/7g11/7fffff7g126/7g41/7g188/7fff",
  "fffff7ff7ffbg71/bffbffffffffbg52/7g18/7g11/bg35/bg22/7g132/bffff7g66/bg184/7g18/7g35/b",
  "fffffbg35/"]

/-- Packed bitset 17 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask17 : Nat := sunMask% [
  "g125/eg27/eg23/afffffeg20/3f77f7g12/3ffff7fffffeg14/7ff7ffffffff7ff6g59/eff5ff7ffdg17/",
  "5ffefffffeg123/7ffbfbff7g21/dg22/b9ffdffdg20/bff3f7ffdff7ffffffffdff7fff7ffffdffffffff",
  "eg32/bbffff7g12/bg58/9g129/bg26/dffffbfff7g17/dg29/3fdfffffd4g10/d4ffffdffffff7g32/bff",
  "bfffff7g32/bffbg20/bf7g48/cg23/9fffffeg34/deffffdfffffdg12/eg34/bag41/affff57ffffdffff",
  "ff7g10/5fffffbag58/befffffeg20/7fbff7ffffffff7ffeg17/efffff7g17/6g20/7g50/7ff7fffff7g1",
  "38/6g41/7g11/cffdffdg14/bffdfffffbffdg26/bg122/7g41/7g47/7fdg11/dg11/dg23/7g12/dg23/cg",
  "29/7g11/6ffff7ffffff5g52/77g17/eg26/5f5fffffddg31/6g11/7g12/bfffff7g38/dfeffffff5ffff7",
  "ffffff9g10/efffffeg126/bffff6g11/7g18/7g35/bfffffff5ff7g12/3g74/dg28/dg15/9ffffffffdff",
  "ffddg25/6g12/bfffff7g17/dg17/bffffebg17/dg16/e"]

/-- Packed bitset 18 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask18 : Nat := sunMask% [
  "g248/7ff7ffffffff7ff6g59/eff5ff7ffdg17/5ffefffffeg128/bff6g21/eg23/afffffeg23/3ffffdbg",
  "10/dffefff7feffdeg35/effbfbg18/ag32/bffbg22/bg129/3g31/bfff7g13/bg35/dfffffd6g11/6ffff",
  "dg39/bffffffff7g35/bffff7g15/bf7g26/6g21/eg23/bfffffeg19/eff73g10/56ffffdfffff5ff7g29/",
  "eg57/afeff77g22/7ffefffefeffffff7f7ff7g44/bg27/7ff7f7ffffffff7g44/6g71/7ff7g186/7g11/e",
  "g20/bffffffff3g29/bg128/7g35/7g49/dg23/dg60/eg29/7g11/6g11/7g14/3fbg27/bfffffff77g10/b",
  "efffffeg14/bg11/bf7fffffdfffffbg11/bg14/6g11/7g12/bfffff7g40/effffffbffff7ffffffbfffff",
  "7ffff6fffffeg126/bffff6g11/7g54/bfffffff5ff7g12/3ffff7g98/dg15/bg13/dg26/7g12/bfffff7g",
  "17/7g17/bfffffbg35/"]

/-- Packed bitset 19 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask19 : Nat := sunMask% [
  "313ff3d57fd7ffffffd13f57137f1f557fd7153f3f513f1b333f77ffffff913f13777f57137f1bdf7f7713",
  "bf1351bff331bf13333f33ffffff99ff9bfffffff9999g14/15f13ff5f57f5193ff1f91bf33b3ffdd99bf1",
  "1d13f75f5ff1591bfd5df7ff9913f11917f13b13f33f33fffffff1d9f3fddffff9999bfffffffd999bfdf9",
  "dbfdffdffffffff9999bfbbfbbf9999bf99bbbfffffff9d99bffdddffbbbbbf99f9bf9bf9ffbffbbg12/3f",
  "99339f9993ffffffdfd9133ffff35fdff75f993f5f9d1f3fbb33fff9fbdfdd577fff775fd91bdfdd571f9d",
  "13ffffff3fbb37bfbfbbffffff1fd9b3g121/1ff73g13/3fb73f1f95ff5ff57f5f97ffffd5bf3fb73f9fff",
  "bf1f953f7fd57f5f95bfdfd57f3f9f3f1f953f1fff3g13/1f9d3777ff7d55df7fffffff77ff7555df7777f",
  "f75ffdffd57dff777ff7fdffffd55df757fdf7555dffddddf757ddff555df7777ff7g12/55ddf73399bf93",
  "99f3ffffff9b991313d9f357ff57179f3f53f91b37bb33fbf99f939f17ffdddf13df1ffffd5f33bb335399",
  "1fbbbfdb3fbf3fffffff57ddd7b11f33d11bb7ffffff999b9bb15b13d55f57f59b3fd11b1bb33b33fb9b9f",
  "911b13d75f57915b1bfd5f579b9f9bd11f1b913b13bf3f3fffffffd1fb93f9f9bbf999dbfffffff99bbbf9",
  "d9bbfddfdffd9fbff9b99ffbbbbbf9b99bff9fbbffdddfffd99bfddddfffddfff9fb9bf9fb9bg13/dddffb",
  "179b39179d3ffffff91f91399d99bd55f57b5793fd55dffb37b33f9d99b915953d75df791591bffffffd3d",
  "d13d17913917b1fb37f73ffffff9fddf3g19/d9913ffffffddff571d993fd9b99b3fbb33f99f9bb9fd135f",
  "fd5719d91fddfdd71bf913f9d91319bb133bbf73fffffff9df937119b7915bf7ffffff91199719f997dddf",
  "df1519bf733bff733bbff9d99fb11997575df719799fddfdd71399d7511997733bb7333fffffffff11dff7",
  "f99973999993g12/99d9135ddf573ddf3f5f991b3fbbb7f9999fbbbb335fdd7f5ff9fbdddd5f5f99137fbb",
  "3319bf1b7fff77ffffff19fb93f15933f37ff3fffffff159f3f17993f55f77f559fff1f91bf37bf3ffffff",
  "f5f933f77df7fddd9bff5d57f3df13f1f913f17b1ff37f3ffffffff5d99333fb33b3bbb3ffffffb7bb3333",
  "fb7377ff7777bb3f73fb3ffffffffbbbbbb3bb33f7ff7733fb3bffff77fbbbbb77fb3337bb3333bf33ffff",
  "ff33fbb3b11d37913d97ffffffbb7f3f99dd9fffffff171d3f511d9f333f37fd9d9ff11df7d7fdf7115f1f",
  "dd5d57ffffff555d571b3f17b33f37ffffff11ddbf3f39ff91399fffffff953d9f1f79ff557fdf153fbff1",
  "399f3b3bbff9bf9f91b99ff7fddf19799g13/51399f913b9f33ffbfffffff11fd9f353fff951ff7ffffff9",
  "71fff95dff3ffffff15fffffd1ffb3f3ff3fd9ffb951ff3775ff7ffffffdd5ff79f9ffb773ff3373fff3f3",
  "ff3ffffff37fff771fd33ddfdffffffffd1ff33f1f95355ff57ddf9bffffffffbfbbbf9f9fbfffffff7fd5",
  "7d1ff1bddfd7753f91373fb3373ff3f73ff33ffffff51f9f73119ff9919f7ffffff9179f7737ff7f5dff73",
  "519ff5119ff3f3bf7ffffff9119f757ddf79159ffddddff3399f75519f7113bffbbbfffffffff11d9f7331",
  "9739999dbfffffff55d57115953555f57555d7f7b3b7b777f77f99bdfb999df777ff7555f7fdd5ddf13995",
  "351195399bbdfbbbffbffffff11d9d333ff37f11d97fffffff55d57115d3f555ff79d9dbfd99d9f333f37f",
  "dddff913d17575f57135d5fdd5d57ffffff515f1f113f37f33fb7ffffff33fff7373b73bbfbbffffffff77",
  "f77777f77777f77ffffff733b3b333b33fbbbbbb33bf3f77f777g11/33bb33733b33777f77333fb3ffffff",
  "33fff3"]

/-- Packed bitset 20 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask20 : Nat := sunMask% [
  "313ff3d57fd7ffffff913f57137f1f557f57153f3f513f1b333f77ffffff913f13777f57137f1bdf7f7713",
  "bf13513ff3313f13333f33ffffff99ff9bfffffff9999g14/15f13ff5f57f5193ff1f91bf33b3ff9999bf1",
  "1913f75f57f1591bfd5df7ff9913f11917f13b13f33f33fffffff1d9f3fddffff9999bfffffff9999bf9f9",
  "dbfdffdffffffff9999bfbbbbbf9999bf99bbbfffffff9d99bffdddffbbbbbf99f9bf9bb9ffbbfbbg12/3f",
  "99339f9993ffffff9f99133ffff35fdff71f993f5f991f3fbb33fff9fbdfdd577fff771fd91bdfdd571f99",
  "13ffffff3fbb37bfbfbbffffff1fd9b3g121/1ff73g13/3fb73f1f95ff5ff57f5f97ffff95bf3fb73f9fff",
  "bf1f953f7fd57f1f95bfdfd57f3f9f3f1f953f1fff3g13/1f9d3777ff7d55df7fffffff77ff7555df7777f",
  "f75ffdff557dff777ff7fdffffd55df757fdf7555dffdd5df757ddf7555df7777ff7g12/55ddf733993f93",
  "99f3ffffff93991313d9f357ff57179f3f53f91b33bb33fbf99f939f17ffdddf13df1ffffd5f33bb335399",
  "1fbbbbdb3fbf37ffffff57ddd7b11b33911bb7ffffff999b9bb15b13d55f57f51b3fd11b1bb33b33fb9b9f",
  "911b13d75f57915b1bfd5f579b9f9bd11b13913b13bf3f3fffffff91fb93f9f9bbf999dbfffffff99bbbf9",
  "d9bbfddfdffd9fbff9b99ffbbbbbf9b99bff9fbbffdddfffd99bfddddfffddfff9fb9bf9fb9bg13/dddffb",
  "179339179d3ffffff91f91399d99bd55f57b5793fd55d7fb37b33f9d99b915953d75df791591bffffff93d",
  "913d17913917b1fb37f73ffffff9fd9f3g19/99913ffffff5dff571d993fd9b99b3fbb33f99f9bb9f9135f",
  "fd5719d91fddfd571bf913f9991319bb133bbf73fffffff9df933119b7911bf7ffffff91199711f997dddf",
  "df1519bf733bff333bbff9999fb11997575df711799fddfdd71399d7511997333bb7333ff7ffffff11dff7",
  "f99933999993g12/19d9135ddf573d9f3f5f991b3fbb37f9999fbbbb335fdd7f1ff9fbdddd571b99137fbb",
  "3319bf137fff77ffffff19fb93f15933f37ff3fffffff159f3f17913f55f77f559fff1f91bf37bf3ffffff",
  "f1f933f77df7f9d99bff5d57f3df13f1f913f17b1ff37f37fffffff1d99333bb33b3bbb3ffffffb3bb3333",
  "fb7377ff7737bb3f73bb3ffffffffbbbbbb3bb3377ff7733fb3bffff77bbbbbb73bb3333bb3333bf33ffff",
  "ff33fbb3311d37913d97ffffffb33f3799dd9fffffff171d3f511d1f333f37f99d9ff11df757fdf7115f1f",
  "dd5d57ffffff555d57133f17333f37ffffff11ddb73f39ff91399fffffff91399f1f79ff557fdf153fbff1",
  "399f333bbff9bf9f91399ff7fddf11799g13/51399f113b9f33ffbfffffff11f99f353fff951ff7ffffff9",
  "71fff155ff3ffffff15fffff51ffb3f3ff3fd9ffb951ff3775ff7ffffffdd5ff79f9ffb773ff3373fff3f3",
  "ff3ffffff37fff771f933ddfdffffffffd1ff33f1f95355ff57ddf9bffffffffbfbbbf9f9fbfffffff7fd5",
  "751ff1bddfd7753f91373fb3373fb3f73ff33ffffff51f9f73119f79119f7ffffff9139f7337ff7f55ff73",
  "519ff5119ff3f3bf7ffffff9119f7575df71159ffddddff3399f75119f7113bf7bbbfffffffff11d9f7331",
  "9739999dbfffffff55d57115953555f57555d7f733b7b777f77f99bdfb999df777f77555f7fdd5d5f13995",
  "351195399bbdfbbbffbffffff11d9d333ff37f11d97fffffff55d57115d3f555ff79d9dbfd99d9f333f37f",
  "dddff913d17575f57135d5fdd5d57ffffff511f1f113f37f33f37ffffff33fff7333b33b3fbbffffffff77",
  "f77777f77777f77ffffff733b3b333b33fbbbbbb33bf3f77f7777g10/33bb33733b33777f77333f33fffff",
  "f33fbf3"]

/-- Packed bitset 21 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask21 : Nat := sunMask% [
  "g127/dfbg22/5ff7ff1ffff9fffbf77ffffddbfbg13/1dbfbfd5g10/b3bfff9bbfffbbffbffffffffdbg21",
  "/dfffbg19/9g30/d9fbfffdfffffbffffbffbfffffffbfffbg253/1g17/7fff3fffffff7fff7fffbffffff",
  "fff7fff7f9fffbfffffff7fff7fff9fbfdfffffff9fff3fbf3f9g23/7g17/7ffff5f5fff77fff7ffffffdd",
  "ffff777ff7g12/d7fff755ddfffdddg14/777g21/77g22/5g10/7ffffffdffffff7g22/d7dg16/7g28/bg1",
  "8/dfffbfffffff7fff7ffffffddfffbf7fff7fffbffffffffdffffffffbfffdg11/7fffff5fbfbg15/bfff",
  "ffffff9g11/9bffbg19/9g11/9bffbg17/bg17/bfffffbg19/7fffff3fbf7fffffff3fff3g14/7bg10/7ff",
  "7fbfbfbfffffff77ff7b37bg16/7bf3bb7bffbbfffbffffffbg35/dfffffdf99fff9bg10/99fffffffffdf",
  "ffffd9dbg11/9fffbfbffd9bbg21/9ffffd1fff7fffffff9ffff7ffdffdfffff5ffffffbffff77fffff9fd",
  "g14/3bfffffdfdg14/7fffffbbg10/1ffffff9f9g22/ddg14/df9ffbfffffffb99g17/dfffdddffffd9fff",
  "fffff3bbffbg12/5ffffffdfdg23/dfff7fffffffbfff9g23/7fffffffdfffffdfffffffff3fbfff7fffff",
  "bg13/bff33fbfff3fbf7fffffff7bff37ffffff7fff77fbbg15/bbbfbfffffff7fff733fbfbfffffffffbf",
  "ff7fffb37bffbfbg10/3ffbg122/3ff9g15/77fffff7dff777fff1f7ffffbffffff7g16/7g28/937fffbbg",
  "10/5fffffbfffffdg17/dg11/1ffffffdfffbfffff7g17/7fffffffdg15/bg11/bffffff3fffff77g17/3f",
  "ff3ffffff77g23/bf9fbfffffff7fff7fffffbfffdfffffdfffffffff7g142/73f9ffd9f9g10/dfffdfddf",
  "f5f5ff75f5dfffbfffb777ff7f9dbg15/75g11/dffff33fffbdbbg14/3ffbff3ffffffffdf7g12/7ffdff7",
  "f7g11/dfffff7ff7g17/7bfddffff5dg10/7fff3f7g40/77fffffffff777ff7g12/777ffffbbbfbfffffff",
  "f7g22/b3bf3ff7ffffbfffbffffff3fffff"]

/-- Packed bitset 22 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask22 : Nat := sunMask% [
  "g152/dfffff7ffff9ffffff7ffffddg16/1fffffddg11/bg70/dg317/bg17/7g35/dg23/dg11/7fffffdg1",
  "42/7g23/7g17/dg48/7g28/bg41/ddg35/dg11/7fffff5g29/9g11/bbg106/3g88/bfffffbbg59/9g11/d9",
  "fffffffffdffffff9dg16/bfffffdbg142/9g40/dg13/9g22/ddfffffdfffffffff3fbg112/3g35/bg11/7",
  "g53/3g23/7bffffbg136/3g19/7fffff7fffffffff3f7ffffbffffff7g45/b7g28/dg29/7ffffffdg76/7g",
  "18/bg77/7g262/3g23/7g71/3g42/7g36/bg46/bg16/"]

/-- Packed bitset 23 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask23 : Nat := sunMask% [
  "g152/dfffff1ffff9fffff77ffffddg16/1fffffddg11/bffffdbffffbbg11/dg22/dg23/9g48/bg10/bg2",
  "57/1g17/7g29/7fffff9g23/dg11/bg148/77g22/5g17/dffffff7g22/dg18/7g28/bg18/dg22/ddfffff7",
  "g16/dg12/dg11/7fffff7g29/9g11/bbg22/9g11/9bg64/7fffff3g11/7g35/bg40/bfffffbbg10/bg43/9",
  "ffff9g11/99fffffffffdfffffd9dg16/bfffffdbg22/9ffffd1g11/9ffff7g11/7ffffffbffff77fffff9",
  "g23/dg16/7fffffbbg10/9ffffff9g24/dg15/dg12/b9g22/ddfffffdfffffffff3fbg22/dg41/9g47/3ff",
  "fff7g29/bg11/7ffff7g11/7g19/bg34/7ffff37bffffbg10/bg125/7g18/77fffff7fffffffff7f7g11/7",
  "g46/77g27/dg17/dg11/7ffffffdg35/dg40/7g18/3g35/bg41/7g142/73g18/dfffdfdfffffdfffff5fff",
  "fbg11/9dg29/dffff33fffbdbg15/bfffff3g23/7g25/7g21/bfdg17/7fff3f7g76/bbg46/bg10/bfffff"]

/-- Packed bitset 24 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask24 : Nat := sunMask% [
  "g152/dfffff7ffff9ffffff7ffffddg16/1dffffddg11/bg10/bg377/bg17/7g35/dg23/dg17/dg166/dg1",
  "7/dg96/dg59/dg17/7g149/3g11/7g18/7g11/7g47/7ffffbg52/dffffff9g12/9g16/9dg22/dbg142/dg2",
  "4/dg15/dg13/9g22/ddfffffdg76/bg47/bg29/bfffffbg89/7bffffbg136/3g25/7fffffffff1f7ffffbf",
  "fffff7g51/bbg52/7g83/7g359/bg23/7g71/3g79/bg34/bbg10/bg16/"]

/-- Packed bitset 25 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask25 : Nat := sunMask% [
  "g129/bg22/5ff7ff3ffff9ffffff7ffffddbg15/1fbfffd5g10/bfffffbbbfffbbg38/bg19/bg31/bfbfff",
  "ffffffbffffbffbfffffffbfffbg253/dg17/7fff3g15/bfffffffff7fff7fdfffbfffffff7fff7fff9fbf",
  "dfffffff9fffbfffbg43/7ffff5f5fff77fff7ffffffddffff777ff7g12/d7fff7f5fdfffdddg38/7g23/5",
  "g17/dffffff7g101/7fff7ffffffddfffff7g29/dg17/7g149/bg11/7fff7g14/7bg17/bfbg11/7g23/bff",
  "7bfffbfffbg50/9dfff9bg10/d9g16/9fbg11/bfffffffff9bbg21/dfffff1g11/9fffffffdg15/bffff77",
  "fffffdfdg21/dfdg14/7fffffbbg42/ddg14/dfbffbffffffff9dg17/dfffdddffffddffffffff3fbffbg1",
  "9/dfdg23/dfff7g11/9g23/7fffffffdfffffdfffffffffbfffff7fffffbg23/bg12/bff3fffffff7fff7f",
  "fbbg17/bfffffffff7fff7g15/bfffffffbf7bffbfbg136/3ff9g22/7dff777fff3f7ffffbffffff7g16/7",
  "g34/bbg40/dg11/7ffffffdg27/7g48/7g18/7fff7ffffff77g25/dfffffffff7fff7fffffffffdg278/3f",
  "fffffffdg14/7ffdff7g22/7g27/dg14/3g71/77ffffffbbfbg38/7ffffbfffbg12/"]

/-- Packed bitset 26 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask26 : Nat := sunMask% [
  "g128/9bg15/ddfffff5ff7f51bfff9fbfffffffffddbfbffdg10/1fffffd5fffffbbf3f9dffff93bfff3bf",
  "f3fffffff9dbg10/ddfffffffffd9ffbg19/ddg17/dg14/bffddfffbbbfbf99ffbf9bffffbfffbg253/5ff",
  "f3g13/3fff3f5fdfff7fff7fff9g15/9fffbfffdfff7fff7fffffbfdfdfff3f9f3fbfff3g24/77fff7d55d",
  "f7fffffff7ffff555df777fff7fffffffdg16/dfddffd7fdf7ddfffffdddfff7fffff55ff7777g16/dddff",
  "77dfffd7dff7ffffffdfdfff57fff777fff777dfffdg17/dfdfffffdfff5g17/77dg28/77fffd57fffffff",
  "ffdddffff55ffff77ffffddfffdddg15/dfffffdf5ffff5fffffdffffffdfffd7dfffd57fffff7g10/dfff",
  "ffdf9fbf999fbfffffff99ffbffffffffdffffddffff9bbfffffffff9b9fbfffffffffdfffffffbfddg10/",
  "9fffbfffbfbg19/7fff7g13/3fff3g13/77bg15/bfbfbfffffff77ff7g13/7fff3fb7ff3fb7bfff37ff3g4",
  "9/d99ffd9bbfffffffff99ffbfffdffdffdf7f9fffffdfdfffbfbf3f9fff3f9bbf3fbbg10/9dffffdf9ff9",
  "1fbf7ffffffd9ffff5dfdf7ffffff35f9fffbfbfffffffff9f9ffffffffdffdff3bfffffdfdfff3f9f7fff",
  "fff7bfbf733g11/9fffffdddff999dg14/ddddffffdfffbddfffdf9g10/99dg11/dfffffffbfdddffff9df",
  "bffffff99bffbg13/bfffff5fdg15/9fffff5fdfff7fffff5fbfff9fbg17/dfffffdfffdfffffffdfff3ff",
  "fff1fffff7fffff3g11/df9fffffffff3bff7ffffffb7bff777fff7f7fff777bbfffffbfffffffffbbbfff",
  "ffffff7fff7g14/bbfff7fff737bfff73bg10/bfbfff55ff7f77df7fffffffbfffffdddfffffffff71dfff",
  "99g10/d9dg11/dfff9g17/55ff7fffffff73ff7fffffff9ddff7f7dffd57g10/77fff5f7dff777fff7d7ff",
  "ffdg16/dffdfff7fdg20/577fffd57g16/dfdfffdffffdfdfffffffffd7ffffdddfffffffff75fffffddg1",
  "1/dfffffdffff7fff7fffffffddg15/777fffff7ff7g12/7dfff7dg11/d5fff7f5fdf777fffffdfdg15/df",
  "dfffffffff7fdf7dffffffdfdfff7fdf777fff777ffff7ffff7fffffffdfdfff5f9ffddfdf7ffffff99fff",
  "ff7fff7f7fff7fffffffffbg14/dfffffd7fdf791g11/3f9f7d5fff79ffbffbbg11/9f9ff7f59f39f99fbf",
  "fffffffdfffdfddf77f5ff77f5dfffffbg10/9bffffddffff7g11/5dffff99f35f1ff3bfbfffbffffbffff",
  "ffffd9ff3ffff7ff3df7g12/7ffdff7f7ff7ffffffffbg11/ddfffffdffffffffbg17/7fdfff3f3ff7ff3f",
  "f7g12/bffbg40/bbfffffffffbbbfbg25/bfbfbg13/bbffbfffffffbffff"]

/-- Packed bitset 27 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask27 : Nat := sunMask% [
  "g128/bg28/71ffff9g11/ddg16/1fffffddfffffbffff9dffff9bffffbbg11/dg46/dg42/bffff99g10/bg",
  "257/5g17/7g35/9g35/bg29/7g17/7ffff5fdg45/ddfffffddg11/5ffff77g21/77g22/5g12/7ffffdg29/",
  "dg18/7dg69/ddg22/dffffff5fffffdg11/7fffff7g23/dfffff9bg10/bbg22/9g11/9bg23/dg40/7g17/3",
  "g17/77g16/bg12/7g28/b7ffffbg54/9fffd9bg10/99fffffffffdffffff9g23/dbg17/dfffffffff91g11",
  "/bffffdg11/77fffffbg11/9g23/dg22/bbg58/dfbg10/b9g23/dfffffdg10/bbg22/dg35/7fffff9g47/1",
  "fffff7fffffbg40/7g11/7g84/5ffffff7g10/bg17/7fffff9bg10/dbg34/5g12/bg15/7g18/77fff5f7ff",
  "fffffff7f7ffffdg53/57g27/dg17/dg11/7ffffffdg35/dg40/7g18/7g35/dg23/dg17/7g142/7fffff9f",
  "bg15/dfdg11/5g17/9g29/dfffff3fffffbg21/3fffffff3g15/7g19/bg27/bg19/dfffff3fffffbg70/bb",
  "g46/bg16/"]

/-- Packed bitset 28 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask28 : Nat := sunMask% [
  "g165/bg11/bg31/3fffffffffbfffffff3fffffffffbg10/dg11/bffbg38/dg14/bfffdffffbbfbf9dffbf",
  "dfffffbfffbg253/5fffbg19/5fdg11/9g47/bfbfffffbg24/77fff7d55ff7fffffff7g40/dffdffffffff",
  "ddfffffdfdfffffffffddffff77g17/ddff77ffffdfdg15/d7g34/dfdfffffdfff5g19/dg33/d5g17/55g1",
  "1/dg21/dfffffdf5ffff5fffffdg10/dffffffd7g24/bfbf9g11/bbffbg14/dffffbbbfffffffff9b9g19/",
  "bg13/9fffbfffbfbg19/7fff7g13/3fff3g15/bg17/bg10/7g22/bfffbff7ffff3fff3g50/9dffffbg11/9",
  "ffffffdfffffffff9fffffdg11/9fffbfdbffbg14/dfffffffff91fff7g12/5ffff7fffffffff9fffbfbff",
  "fffffff9f9ffffffffdffdfffffffffdfffffffff7fffffffffbf733g19/dff9b9g29/dfffffbg10/bbdg2",
  "3/dffffdg11/bffbg19/7fdg15/bfffff5g13/bfffbfbg17/dfffffdg11/dfffffffffdfffff7fffff3g13",
  "/9g26/7g14/bfffffbg41/bg14/7g14/bg28/dg11/9dffffbg11/9g12/dg22/dg11/bg11/ddfffffffff57",
  "g10/77fff7f7dg35/dg33/d7g22/dg22/ddg53/dg17/7fffffffff7g12/7ffff7g17/7g31/dfdg11/dg11/",
  "dfffffff7g27/dfff7fffffffff7g17/7g42/bbg15/7g12/bg17/7ff9f39f9g15/dfddf7ffffffffdfffff",
  "fbg10/9bffffddg17/dffff9bf3ffffffffbg21/3fffffff3ff7g12/7ffdg29/dg40/3ff7ff3ff7g12/bff",
  "bg40/bbfffffffffbbbg29/bfbg17/bg12/"]

/-- Packed bitset 29 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask29 : Nat := sunMask% [
  "g129/bg22/7ff7f73ffffbg11/dfbg15/1fffffd7fffffbffbfbfffff9bbfffbbffbfffffffffbg25/bg53",
  "/bffffffffbbfbffbffbfffffffbfffbg253/dfff3g13/7fff3f7fffff7fff7fffbg15/9fffbfffffff7ff",
  "f7fffffbfdfffffffbfbfbfffbg29/7g13/7fffff75ffff7fff7g31/7fff7fdfffffdddg63/7g11/7g107/",
  "7g47/dfffffdg17/7g29/9g11/99ffbffffffffdg10/bg11/9bffbg17/bffdg14/bfffffbg23/7g13/7fff",
  "7g13/77bg15/bfbfbfffffff77ff7g25/b7bfffbfffbg50/bfffffbg11/9ffbg27/bfbfffffbffbbfbg19/",
  "dfdfff1g11/dg23/bg11/9fdg21/dfdg21/bg42/ddg16/bg10/dbdg21/dddffffdg11/bffbg19/dfdg15/9",
  "fffff7fdfff7fffff7fffffbg37/dfffffffffbfffff7fffffbg13/bfffffffff3g12/bff7fffffff7fff7",
  "f7bbg15/bg11/7fff7g14/bbfffffffff7bffffbg13/bfffffff7fffdg28/3fffffbg11/bdg46/bg18/dg2",
  "2/7dfff77fffff7g28/7g29/77g22/dg35/7g33/7fffffffdg45/7g17/7fffffff7g23/dfdfffffffff7ff",
  "f7fffffffdfdg161/9f3fff9g10/dfffffddffff5ff7ff7g17/dbg28/dfffffbg24/bfffffff7fffdg17/d",
  "g212/"]

/-- Packed bitset 30 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask30 : Nat := sunMask% [
  "g128/bg29/bg18/bg28/bbf3ffffffffbbffffbff3g89/bffffffffbbfbfbfffbg11/bg257/bg19/5fdg11",
  "/bg15/dfffbfffdg13/bfffffffffbfbfffffbg29/7f55dfffffffff7g42/ddfffffffffdfffffdfdfffff",
  "ffffddg23/ddg10/dg16/7fff7g32/dg29/dg52/5g47/5fffffdg17/7g29/9fdfffffffffbbffbffffffff",
  "dg22/9b9fbfffffffffdfffffffbfdg11/9fffbfffbfbg37/7g19/bg17/bfffffffff7g23/bfffffbfbfff",
  "3g54/bfffffbg11/9ffbfffdg23/bf3ffffffffbbfbffbg22/1g17/dg17/bg11/9fdg21/dfffffffff7g13",
  "/3g25/dg17/dg29/dg11/dg11/dg19/bg37/bfffff5fdg15/bg19/dfffffdg11/dfffffffffdfffff7ffff",
  "f3g13/dg25/7g15/bg31/7g15/bg34/dff7ff7dg16/dg11/bg17/9g12/dg22/dg11/3ff7ffffffffddffff",
  "fffffd7g17/7dg35/dg33/d7g22/dffffffdg16/ddg29/dg10/7fff7fffffffdg18/7fffff7ff7g13/dfff",
  "7g17/7g31/dfdfffffffff7fdf7fffffffdfdg35/dfffdg17/bfffffffff7g37/7fdf7fbg17/dg11/bg13/",
  "dffffdff3ff9g17/dff7g26/9bffffdg23/9ff3ffdg14/bg17/7ff3dg17/dg29/dg46/7ff7g132/"]

/-- Packed bitset 31 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask31 : Nat := sunMask% [
  "ff3g17/7fffff7fffff7g11/bfffff3g11/7fffff7ffffffffbg11/bffffffffbffbg27/9g22/5ff7f7bff",
  "ff9fffbff3bfffddg16/1f9fffd5ffffffbf3fbbffff33bfbfbbffbg35/bg19/bffffffbg36/bfbffbffbf",
  "ffffffbfffbg257/bg13/7fbf3f7fffff7fff7f7fbfffffffff7fbf7fdfffff3fbf3f7fff7fff9fbfdffff",
  "fff9f3fbfffbf1fffbg20/7g16/7fff7f55ffff7fff7fffffffdfffff77ff7fdg11/7fff7f5fdfffdddg63",
  "/7fffffffff7f7g11/7fff7fffffff7fff7g23/7g31/dg17/dfffff5fffff7fff7fffffffdfffff7g15/7g",
  "13/dg17/7g145/9fbf3g11/7fff7ffffffffdfffff7bg10/7bfffffffbf37ffbff5ff7g26/7bfffbfffbg3",
  "2/dff7g11/7ffbfffffbffbffbbf7ff9ffbg15/bg11/9fffffffbffbbfbffbffbg13/d9dfff1g11/1dff7f",
  "ffdffffdg10/bbffff7bffffddfffffbff7g13/dffffffdff7g13/bg41/dddg16/9ffbffffffff9fffffbf",
  "fbfffffffffdfffdddffffddg35/bfbg14/7bfbf7ffffff7ffff77ffffbfffbg13/7fbf3f77ff7g17/3fff",
  "ffff77ffffbg19/bfbfbfbg21/7fff7f7bbfffbg15/bf3bff3f7fff7g17/bfffffff7bbfbfbg17/dddffff",
  "fdg16/dg16/dfffff7fff7fddffffffff7f7fff7fdfffffdg43/9fffbf9g16/7dfff77fffff7ffffbfffff",
  "f7bg11/bfff7fffffbg17/bg11/bg18/bg23/dg10/7ffffff9ffbffbff7fffffff7bff3ffdff7g23/bffbf",
  "ffffbffbg13/dg17/5fff7f5fffff7fff7g19/dg11/7fffffdfffffdfdg287/dg13/7fffdg25/7g17/7fff",
  "ffffffdg63/77ffff77ff7g15/bfffffffffb3bfbg23/7fbbffbf77fffffbffbg12/"]

/-- Packed bitset 32 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask32 : Nat := sunMask% [
  "g129/9g22/dg10/9ffffff3bfffddg16/1fffffddg11/bg10/bg59/bg43/bffffbffbfffffffbfffbg271/",
  "7g19/bfffffffff7fbf7fffffff7fff7f7fff7fffbfbfdfffffff9fffbfffbf9g41/7g11/7fff7fffffffd",
  "fffff7fff7g13/7fff7f5fdfffdddg73/7g13/7fff7fffffff7fff7g55/dg17/dg11/7fff7g13/7g15/7g1",
  "3/dg17/7g145/dfff3g11/7g12/dfffff7bg10/7bfffffffbf7fffffffff7g26/7bfffbfffbg62/bbffffb",
  "g18/bg11/9g10/bbg21/dfdfff1g11/9fffffffdg15/bg11/dfffffffff7g13/dg23/bg42/ddg16/dffbff",
  "ffffff9g29/ddg64/7fffff7ffffbg17/7fffff77g28/7g25/bfffbfbg21/7fff7fffbg27/7fff7g25/7bf",
  "fbfbg139/bfffbfbg16/7ffff77fffff7ffffbffffff7g16/7g23/bg11/bg63/bfffff7g11/7fffff7g23/",
  "bg11/bg381/dg17/dg43/7fffffffffdg69/77ff7g15/bg39/bbffbg11/bg12/"]

/-- Packed bitset 33 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask33 : Nat := sunMask% [
  "g129/bg22/7ff7ffbffff9g11/dg17/1fbfffdfffffffffbfbfffffbfbfffbbg38/bg19/bg43/bfbffbffb",
  "fffffffbfffbg257/bg13/7fff3g15/bg15/dfffff7fff7f7fff7fff9fbfdfffffffbfbfbfffbf1fffbg20",
  "/7g16/7ffffff5ffff7fff7fffffffdg23/7fff7f5fdfffdddg73/7g25/7fff7g85/7fff7fffffffdg21/7",
  "g13/dg17/7g161/7fff7g14/7bg19/bf7ffffff7ff7g26/7bfffbfffbg50/bfffffbg11/9ffbg15/bg11/b",
  "fffffffbffbbfbffbffbg13/dfdfff1g11/9fffffffdg15/bg11/dfffffffff7g13/dg23/bg42/ddg16/9g",
  "11/bg18/dfffdddffffdg65/7g10/bg17/7fffff77g28/77ffffbg19/bfffbg23/7fff7ffbbg21/7fff7f7",
  "fff7g25/7bffffbg17/dfffffffdg33/dg11/dg11/7fffffdg49/9fffbf9g16/7dfff77fffff7ffffbg23/",
  "7g23/bg11/bg81/7fffff7g23/bg11/bg93/dg287/dg17/dg53/dg129/bbffbff7fffffbffbg12/"]

/-- Packed bitset 34 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask34 : Nat := sunMask% [
  "ff3g17/7g11/7g11/bg53/bffbg27/bg22/dg10/9fffffffbfffddg16/1fffffdg11/bbg70/bg43/bffffb",
  "ffbg303/bg11/bfffffffffbfbfbg11/bfdfffffffbfffbfffbf9fffbg37/7g11/7fff7fffffffdg11/dg1",
  "1/7fff7g83/7g13/7fff7fffffff7fff7g55/dg29/7fff7g29/7g13/dg17/7g149/bg11/7g12/dffffffbg",
  "11/bfffffffbf3ffffff5ff7g26/7bg71/bfffffffbg27/bfffffffbfffbfbg19/d9ffff9g11/3dffffffd",
  "g15/bbffff7fffffddg22/dffffffdg59/ddg16/9g11/bg66/bg16/7g11/7g10/bg17/7fbfffffff7g25/7",
  "7g24/bfffbfbg21/7fff7fffbfffbg15/bfffffbf7fff7g25/7bffbg141/bfffbfbg21/7g11/bg19/bfff7",
  "fffffbg17/bg30/bg41/9g23/dg26/bffbg390/dg17/dg25/7g17/7fffffffffdg64/7g24/bfffffffffbf",
  "bg27/bbffbg24/"]

/-- Packed bitset 35 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask35 : Nat := sunMask% [
  "g152/7ffff7bffffbg11/dg17/1g17/bfffff37g44/bg19/bg45/bffbffbg269/bg17/bg37/bfffbffffff",
  "fffdfbg11/bfbfffbf9fffbg20/7g22/57ffff7fff7g13/7fff7fdg11/7fff7fffdfffffdg63/7g11/7g11",
  "/7g11/7g83/5fffff7fff7g29/7g31/7g161/7g41/3g81/7g29/7fffffbg35/bfffffbg19/d9ffff1g11/7",
  "dg22/bbffff7fffffddg29/dff7g55/ddg17/bg11/bfffffbffbg20/dg53/7g11/7fffff7g59/7g28/bg23",
  "/7fff7f7bffffbg17/3bff7f7fff7g49/ddffffffdg16/dg26/7fddffffffff7fffffffdg53/bg18/7ffff",
  "f7fffff7ffffbg47/bg30/bg34/7ffffffbg16/7bff3g29/bffbg390/dg13/7g29/7g92/7g35/3g26/7ffb",
  "ffbff7g21/"]

/-- Packed bitset 36 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask36 : Nat := sunMask% [
  "g128/b9g16/7f5fff7f57f7bf7ffbfffffffb7ffdf9ffff7ddffffffff1f9fffdfffffffbf3f9fffff13bf",
  "ff33f73fffffff1f9f3g21/bfbg31/bbbfbfbbbfbfffffffffbfbfffffffffbfbffbffbfffffffbfffbg25",
  "7/3g13/7fb73f7ff7ff7ff57fffb7ffffffff7fb73fdfffbf7f9f3fffffffff9dbfdff57fffbf3fffffbg1",
  "9/5f9f3ff7fffff7g10/77ff7f55dfff77ff7g13/7fff7fdffffffddfff7fff7fdfdfffdddfffffffffddg",
  "22/dddf7ffdg22/7dfffffffdff7ff7ffffffff7ff7ffffffff7df5fffffdg21/dfdg30/7f7g17/5g38/57",
  "fffff7f5ff5ffdffd7ffffdffdffdff7ffffffff7ffffffff5g143/7ff7g11/7ffffb7g10/bfffbfbfff3f",
  "b7ff7g20/7ffbfffffbfbfff3g36/9f77g10/5fffbf7fffbffffffbf3ff9fdbfffd5g10/95g10/b73ffdff",
  "fffbbfbffbg14/3fd1ff7f15g10/55df7ffffdfffdfdffffffffbbffff7fffff9dddg20/dffdfffdfd7fff",
  "ffff77ffff33g24/dg16/ddg16/bg10/dbdffffbffbg11/bfddddfffdfdffffffbfdbffbg13/dfffbfd5g1",
  "6/159fff5fddff5dffff77ffffbfffff7fbfffffffff7f97ff7fffffffddfff5ddfffdf7ffdfffff77ffff",
  "37g10/5d9fffffffff3bg11/bb77fffffff7ff77f7bb7ffbg11/bfffff3bf77f7fff7g10/7ffffbfffffff",
  "ff7bbfff3ff77fffffff3fbffff5ff7ff7dg10/7fffffdg11/7g14/7ffddg13/7fffffffffdf7ffffffffd",
  "g11/7ff7fffffffffdg10/7g17/7dffff7fdfff7g24/ddfffffdffffddg17/dg22/dfffd7fffff5g10/75f",
  "fffddg29/dffff75ff7f75ff7g26/7fffff7ff7fffffff7fff7fdfffffdfdg13/7fffffff5ff77g19/dfdf",
  "ffffffff7fff7fdfffffdfdg33/7fdf7fd7fffff3bfffffffff9f9fffffffff5fff7g25/3bff7f7fff7g17",
  "/7fdbffff3fbfffbbg10/1f9f7ff5ff3fb99g11/dffffddfff77f77f7fffffbbg10/bdbdfffdddg15/dfdf",
  "ffdff3fb9g10/bbffbfffffff3fbf3fffff7ff3dfffffffff55f7ff55d7ff55g11/bffff7ff77fdddfff73",
  "d5ffffffff3fd5ffdff77g13/3fffff37ff7g37/77f7g20/7ff77ffffffff7fffff7ff7g16/77ffffffff7",
  "fffff7ff7fffffff7fff7"]

/-- Packed bitset 37 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask37 : Nat := sunMask% [
  "g129/bg22/7ff7f7bffffbg11/dg17/1fbfffdfffffffbfbfbfffff17bfffbbffbfffffffffbg89/bfbffb",
  "ffbfffffffbfffbg257/3g13/7fbf3f7fffff7fff7fffbg15/dfffbg15/9fbfdfffffffbfbfffffbg21/bg",
  "21/7fff7f55ffff7fff7g19/dg11/7fff7fdfdfffdddg63/7g11/7g107/5g47/dfffffdg17/7g161/7g19/",
  "bg27/7g31/bfffbg36/dg17/bfffffbg11/dffbg15/bg11/bfbffffffffbbfbffbg16/dbffff1g11/dfdg2",
  "1/bbg10/9g23/dg23/bg25/dg16/ddg16/bg10/dg21/bfdddffffdg34/ddg16/1f9fff5fdfff7dffff7g37",
  "/dfffffdg15/77ffffbg13/bfffffffff3g12/bbf7fffffff7fff7f7bbg15/bg11/7fff7g25/7bffffbg13",
  "/bffffdff7fffdg16/dg29/dg89/7dffff7fffff7g82/dg23/ddg44/7g49/dg21/7fffffff7fff7g19/dg1",
  "1/7fff7fdfffffdfdg160/5ffffbfbg11/dffffddfff77ff7f7fffffbbg10/bdg29/dffffbbg14/bffffff",
  "fffbfffffff7fffdg17/dg160/7g29/7g21/"]

/-- Packed bitset 38 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask38 : Nat := sunMask% [
  "g128/bdg16/7fffff7ff7ffbffffbg11/dfffffffdfffffffff9fdfffdfffffffff3f9fffff57ffff3bff3",
  "fffffffffdf3g77/bg11/bfffffbg11/bg257/bg13/7fffbf7fffff7g23/dfffbfffdg11/dfbg11/bfffff",
  "bg23/bffffffff7g10/77ff7fffffff77ff7g19/dffffffddfff7fff7fdfdfffdfdfffffffffddg23/ddf7",
  "g25/7g11/7g107/5g47/5fffffdg17/7g161/7g47/7g23/bg11/3g36/9g23/bg11/dffbfffdg25/3g14/bg",
  "14/3ff3ff7f17g11/7ff7g19/bbg10/9fdg21/dfffffffff7ffffffff7ffff3g25/dg45/dfdg21/dfdg13/",
  "bfdg23/d5g16/9fffff5fffff5dffff7g25/dg11/dfffffdfffffffffdfffff77ffff37g35/bff7fffffff",
  "7fff7ffbffffbg11/bg11/7fff7g25/7fffff7g18/5ff7ff7dg16/dg11/7g17/ddg13/7g11/7ffffffffdg",
  "11/7ff7fffffffffdg10/7g17/7g11/7g82/dffffffdg16/ddg29/dfffffdffff75ff7g26/7fffff7ff7g1",
  "1/7fdfffffdg15/7fffffff5fff7g19/dfdfffffffff7fff7fdfffffdfdg35/df7fd7fffff7g10/9g11/5f",
  "ff7g31/7fff7g31/bg13/dffff5ff3ff9g17/dfffff7ff7ffffffffbg11/dfffffdg23/dff3ffdg14/bg11",
  "/bfffff7ff3dg10/5g35/ddfffffdg19/7g20/7ff7g132/"]

/-- Packed bitset 39 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask39 : Nat := sunMask% [
  "g129/dg22/7ff7f7bf7ffbffffffff7ffdg17/1fdg13/3fbfffff77ffff77ff7g73/bbffbg23/bffbffbg2",
  "87/bg29/bg11/bfffffffffddbffffdffffffbfffffbg49/5fffff7fff7g13/7fff7fdg11/7fff7fffdfff",
  "ffdg63/7g11/7ff7ffffffff7ff7ffffffff7ff7g60/7g19/5g38/77fffffffdff5fffffdg14/7g161/7ff",
  "7g17/7g20/3fffff7g23/bg11/7g36/df77g16/7g15/dffbffff7g11/5g11/7g32/d9ff7f1g11/5dff7fff",
  "fdfffdg10/bbffff7fffff9dg25/dfffdff7g13/7g25/dg16/dg17/bg10/dffffffbffbg11/bfffdffffdg",
  "34/d5g16/95ffffdffdfffdfffff7g25/7g15/7fdfffdf7fffffffff7fffff7g46/7fff7f7bf7ffbg11/bf",
  "ffff3bff7f7fff7g10/7g20/7fff7g14/dff7fffdg16/dg26/7ffdg50/7g38/7fffff7fffff7g37/dg164/",
  "dfffffdg47/dg17/dg168/dffffbg13/dffffdg16/bbg11/dg29/dffffbbg36/dg43/7g53/7g38/7f7g23/",
  "77ffffffff7fffff7g19/77ffffffff7fffff7ff7g12/"]

/-- Packed bitset 40 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask40 : Nat := sunMask% [
  "g146/7fffff7ff7f7bg23/7g26/3fffffff77ffff77g14/3g55/bfffbfbbffbg23/bfffffbg287/bg31/df",
  "ffbfffdfbfffffffffdfbg11/bfffffbg23/bg31/7fff7g19/dffffffddfff7fff7fffdfffffdg35/df7g2",
  "5/7g11/7g23/7g83/dg233/7g41/3fffff7g23/bg11/7g36/dg35/dffbg15/dg43/3fd3ff7f1g12/7ff7g1",
  "9/bbg10/9g33/7fffffff77ffff7g25/dg16/dg17/bg10/dffffffbffbg20/dffffffffbfdg21/bfddg16/",
  "9dg11/dg30/dg11/dfffffdg58/bff7fffffff7fff7ffbffffbg11/bfffff7bff7f7fff7g31/7g11/3ffff",
  "ffdff7fffdg16/dg29/dg24/df7g33/dg28/7fffff7fffff7g202/dfffffdfdg13/7fffffff7fff7g19/dg",
  "11/7fff7fffffffffdg35/dfffd7g16/9g11/7g29/3bffff7g49/dffff5ff3fbg18/dffff77ff7fffffffb",
  "bg11/dfffffdg28/bg23/bfffbfffffffffdfffffffff55ffff5dg28/ddfffffbdg11/dfffffff7g13/7ff",
  "fff77g135/"]

/-- Packed bitset 41 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask41 : Nat := sunMask% [
  "g120/2f80f22f00f2ffffff6ff6f72f00f27f54feafafffbfaag10/88fa7f00fe2f44f26f44f67ff0ff2f0",
  "2f23f4ff26f00f22f00f36f5ff6ff01f2f481f2ff01f2f1f1fff003f2f40ff6ff45f7faabfff667fffffff",
  "ff99bfbf20ffaff8dfaf88df2f4f1f6ff0bf2f05ff2f019f2f111f3f445fef6f5f60081f24001f24545ff0",
  "403fa0c2ff25557f7aaabff6667g14/c221fa0225f20801f20ff1f64f03f2004ff2af89fa0285f24445fef",
  "203f20091f20290f20190ff1993ffa6b6ff44f4f6effeff66f6fffffffff898fa4f90fa0894f22ab2f284f",
  "0f70ff2f231dff38ff8fb44d4f644d5f6ff90f20484faf62afa1591ffffffff0440fa4446febfabff2626f",
  "ffffffffc8afa4600faffffff0c00fa0ff0feff12faaeeffaffffff1511ff5555fff711fb02f4f20004f28",
  "98cff0026f2ffffff6666f6aaaeffe22efffffffffcccffca8cfa010ff2c88cfa25f5f62f26f2644ff6040",
  "4faffffff4444f6f20df2ffffff0f00f20100ffaaaafa9511f34c44ffaaafff22feg14/4308fa0004f2644",
  "ff6g12/115ff30004f222f3f2f444f6f240f28085ff8801ff8101fff22fff8c01ffc445fffbabffa2f3fff",
  "ffffffaabffd221ffc4f5ff8001ffb5f1ff8f23ff804fff9111ff8f01ffff45fff281fff2faf3f0f8f3f1f",
  "9fffa2af3f428f3f44cf7faaafff66efffffffff9b9fbf22afbf0fcf3f10cf3f4fcf7ff6ef7f04ff3f048f",
  "3f208f3f44cf7fffffff080f3fcccfff1f0fff0f2f2f4c0f2f444f6faaafff233fffffffffd88faf2f0faf",
  "444fff111f3fcf8feff02f3f04ff2f100f2f1f1f3fcccfef200f2c88dfe6a23f26121ff440fffff45f6644",
  "ffffaabffeaabg10/89fa42f1fa400ff2f009ff55fff75f83f2c8cffef401faf011ffcfcdfef20ff2f0a0f",
  "2f03ff2f1afffff22f2f4f2f2ff65f6fbbbfff333fffffffff8e8faf331fbf824f2f020f3f4ffffff77f7f",
  "ffff3f520fff021f2f666fff220fbccecfe8888fecb88ffcefefe8f99facccdfeafeaffaaaafffffffff8b",
  "9ffcf88fa888cfaffffff8cf8fecfcefe88cffa88a8fa8888facdcffefb88fa0084ffffffff4124ff0802f",
  "f0440ff44c4ffaebffff232fffffffff888ffc220fff115ff02f1ff0ff1ff0ff2ff44ffff040fff0000ff4",
  "466fff622ff6faff6f73ff7afaaff622af6266afee66ef6eaaaff222afffffffffaaaff6f2afeb3fff7fff",
  "fff26faff2f2af6226ff6733bff262afe666ef6f22af66fcff66f4cf67f45ff6f46f66f44f6ff44f6fffff",
  "f6feg11/cefeffffff6f64f67f5ff77ff5f76f46f66f4ff6ffffff6f44f66f44f6ff45ffffffff102fff41",
  "20ff0132ff8420ff6464ffbbbbffa222fffffffffcecff42f0ff0024ff0020ff04f1ff2ff6ff026fff0020",
  "ff0228ff5f75fff33fff44e5fe4444fe4544ff4f4fffcccffe4c44ffeeefffe666fffffffffcdcfef756fe",
  "444cfe4444fe44fffe4f46fee67ffe6667fe7f77fffffffff64ffef0f0f200f0f213f1ff0ff2f204f0f244",
  "f4f6affaff23f2fffffffff8f8fac2f0fe04f4f210f0f214f8f6fffaf200fff288f8ff11f1f364f4fff2f8",
  "f211d5ff0014f245f5ff0006f25f15f34444f6g19/99dfb420ffa000cfa08f4f2f4fef60f06ff00cff2fff",
  "fff0004f2fffffff654f60f8ff20f8ff20f8fff2f0ff20f0ff24f4ff6efefff2f2g11/8fff4f4ffeffffff",
  "ff4ff60ffff60f0ff20f4ff24f4ff60ffff24f4ff6ff0ff23791f3f131fb1111ff1513ff1591f3ddfdffbb",
  "fbg15/9d9fbf311fbf5fdf71391f315fff79f9bff19dff31311f71111f77555f7f351f30881faffffff090",
  "0ff6cc6f60cf8f2ffffffaaaaff2a62fffffffff888fa5a00fff80ff2ffffff2ef3f61ff3f32a6ff24f44f",
  "64c28f34c44f6fa06f2"]

/-- Packed bitset 42 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask42 : Nat := sunMask% [
  "g120/2f80f22f00f2ffffff6ff6f72f00f27f54f6afafffbfaag10/88fa7f00fa2f04f26f44f63ff0ff2f0",
  "2f23f4ff22f00f22f00f36f5ff6ff01f2f081f2ff01f2f1f1fff003f2f40ff2ff45f7faabfff667fffffff",
  "ff999fbf20ffaff8dfaf001f2f4f1f6ff03f2f05ff2f011f2f111f3f445f6f6f5f60081f20001f24545ff0",
  "003f2040ff25555f7aaabff6667g14/4201fa0005f20001f20ff1f60f03f2004ff28f89fa0001f24445f6f",
  "203f20091f20090f20190ff1193ff26b2ff44d4f6effeff66f6fffffffff898fa4f90fa0094f222b2f204f",
  "0f70ff2f211dff38ff8fb44d4f644d5f6ff90f20480faf622fa1511ffffffff0400fa4444febfabff2622f",
  "ffffffffc88fa4600faffffff0400fa0ff0feff12faaeeffaffffff1511fb5555fff711fb00f4f20004f28",
  "98cff0006f2ffffff6666f6aaaeff2226fffffffffcccffca8cfa010ff2888cfa05f5f62f26f2444ff6000",
  "4f2ffffff4444f6f205f2ffffff0f00f20100ffaaaafa1511f34444ffaaafff22f2g14/4300fa0004f2444",
  "ff6g12/115ff30000f222f3f2f444f6f200f28081ff8001ff8101fff22fff8401ffc445fffbabffa2f3fff",
  "ffffffaabffd201ffc4f5ff8001ff95f1ff8f03ff804fff9111ff8f01ffff45fff201fff2faf3f0f8f3f1f",
  "9fff22af3f408f3f44cf7faaafff66efffffffff999fbf22afbf0fcf3f108f3f4fcf7ff6ef7f04ff3f008f",
  "3f008f3f44cf7fffffff080f3fcccfff1f0fff0f2f2f400f2f444f6faaafff233fffffffff988faf2f0faf",
  "444fff111f3fcf8feff02f3f04ff2f100f2f1f1f3fcccfef200f2c889fa6223f24101ff400fffff45f6444",
  "ffffaabffeaabg10/89fa42f1fa400ff2f001ff55fff75f03f2c8cffaf001f2f011ffcfcdfef20ff2f0a0f",
  "2f03ff2f12fffff22f2f4f0f2ff65f6fbbbfff333fffffffff8a8faf331fbf024f2f020f3f4ffffff77f7f",
  "ffff3f120fff021f2f666fff220f3ccccfe8888fa8988ffccfefe8f99facccdfeafaaffaaaafffffffff89",
  "9ffcf88fa888cfaffffff8cf8fecfcefe88cffa8888fa8888facdcffefb88fa0080ffffffff0100ff0002f",
  "f0400ff4444ffaabffff232fffffffff888ff4200fff115ff00f1ff0ff1ff0ff2ff44ffff000fff0000ff4",
  "444fff222ff2faff6f33ff7abaaff222af6262af6666ef6aaaaff222afffffffffaaaff6f2afe33fff7fff",
  "fff26faff2f2af6226ff6333bf7222af6666ef6f22af66fcff66f44f67f45ff6f46f66f44f6ff44f6fffff",
  "f6f6g11/ccfeffffff6f44f67f5ff77ff5f76f46f66f4ff6ffffff6f44f66f44f6ff45ffffffff102fff01",
  "20ff0132ff0420ff4464ffbbbbff2222fffffffffcecff42f0ff0024ff0020ff04f1ff2ff2ff006fff0020",
  "ff0020ff5f75fff33fff44c5fe4444fe4544ff4f4fffcccffe4444ffeeefff6666fffffffffcdcfef754fe",
  "4444fe4444fe44fffe4f46fe667ffe6667fe7f77fffffffff64ffef0f0f200f0f211f1ff0ff2f204f0f244",
  "f4f6affaff23f2fffffffff8f8fa42f0fa00f4f210f0f214f0f6fff2f200fff288f8ff11f1f344f4fff2f0",
  "f21195ff0014f245f5ff0006f21f15f34444f6g19/99dfb420ffa0004f200f4f2f4f4f60f06ff004ff2fff",
  "fff0004f2fffffff654f60f8ff20f0ff20f0fff0f0ff20f0ff24f4ff6efefff2f2g11/8fff4f4ffeffffff",
  "ff4ff60ffff60f0ff20f4ff24f4ff60ffff24f4ff6ff0ff21191f3f111f31111ff1113ff1511f3ddddffbb",
  "fbg15/999fbf311fbf5f5f71111f315fff79f9bff115ff31111f31111f35555f7f311f30881f2ffffff090",
  "0ff4c46f60cf0f2ffffffaaaaff2a22fffffffff888fa5a00fff80ff2ffffff2ef3f61ff3f32a6ff24f44f",
  "60800f34c44f6fa02f2"]

/-- Packed bitset 43 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask43 : Nat := sunMask% [
  "g129/bg14/7f7g18/bg11/bfbg21/bff7f7bf3ffffff7f7bff7ffbf37f7ff7fffbfbffffffff19f3ffffff",
  "f73ffff57ff7fffdfffffffff77g17/dg18/9f7ff3bfbf15ff3f57ffff9f9f3ff5dg130/dfffbf9dffffff",
  "ff7g14/dffffffff7g14/dffdfddff5fddffffffff9ff9ffbffbff3fdfffdffbff7fddff7fddffffdbfff5",
  "dffbg19/5ddg10/bbfff7bg11/9ffbffdg23/9bfbfffffbfffffff599g10/d9fbfffff39f5ff3ffffff7f3",
  "ff3g12/bfffffff3g15/dfdfff3g11/bffff7bf3ff37f5ff75f3ffbffffff5f5ff7ffdffbffffff9f99f3f",
  "fffffbbbffbd7ddf7fffdffbfbfff33g16/dfddff9b9g21/33dfffdbbffb3ffbf7f7ddf7fbdffff7ffffdd",
  "g11/7ffffff5ffffddg10/7g16/dfffffdg12/dg11/77fffd57fffdf5fffff5fffffdffffffffbf9f9fbff",
  "fffffbbffbfffffffdddffffbg16/9b9fbfffffffbfdfffffffffdg19/bfbfffdfffddg10/7fff3g13/3ff",
  "fbg15/bfff37bg11/bg10/7g12/bffff7ff7f37ff3f77ff7f3fbf3fffffffbfbfbfffffffbfbffffffff77",
  "3fffff5df7fddg10/bbbg10/99fbfffdg14/ddfff77fbbf3d9fffff53bfbf119ffdfddfffbdffbf7fff3f1",
  "fff7g11/3fdfff7fffdfffffbfff37bfffffffff9f9fbfffffffbfdfffffffffdffffff7ff7fffffff57bf",
  "ff17fffff7ffffbf9ffffffff9ffdg23/dffbfffffbg12/bfdffdffdfffbfdffffffffdffdg14/dbfffbdf",
  "fdffdg12/7g16/3bffff55fffffdfdfffffffff3fbg11/9ffdffdfffbfdffffffffdffdffffffff55ffff7",
  "7fffff1f9ff55fffffffbg10/3fffffffff73bfff77g12/bbff377bfffffffffbbfffffffffbg11/bffbff",
  "ffbbfff3ffff733bff373bff777ffffbfbffffdff7ff5df7g14/ddffffddffffffff7g13/dfffffffff7ff",
  "dg11/df77f5fffff5g11/7ff7ffffffffddfffffffffd7fffffffff7f7fffff7dfffdfdg10/7g10/dfdfff",
  "ffdg20/7g12/d7fff7f7dff7f7dfffffffffdfffff7g10/7fffffdddg17/7g11/ddffffdfff7f5dfffffff",
  "fddffffff5fffff7ffff77fffff7g16/dffffd5fff7g11/7fffffffdfdg21/dg10/5ffdg11/df7fffff755",
  "fff7ffffffddfdfff5fdfffffdffffffff9ffff3ffffff33fff35ffdf7fdfdg26/dfffffdbfdg14/3fffff",
  "51fff3ffffff11fdf3fffffffffdffffdfff9f9ffbffffffff3ff35f5ff7ffdfffffffff7fbg11/9fffdfd",
  "g15/9fffff3f9ff31f5ff3dfffff9ffffb5f5g11/dfffff79fbffffff3f7fff5fddfffffdg23/dfbg18/9g",
  "17/5f7bf71f5ff77f5df7fff9fbg120/"]

/-- Packed bitset 44 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask44 : Nat := sunMask% [
  "g165/bg11/bg31/3fffffffffbfffffbf7fffffffffbfbffffffffdg11/bg41/dg18/dffffbbfbffdffbff",
  "fffffffbg255/7fffbg33/bg47/bfbfffffbg29/7df5ff7ffffffff7g39/dg29/7f5ff7ff7g17/dfffffff",
  "ff9f9ff3ffffffbbbffbg12/bfbfffbbg16/dfddffffdg21/33dfffffbffbbffbg15/7ffffdg12/7g40/df",
  "ffffdg31/7g26/bfbfffbfffffffbbffbfffffffffdffffbg16/bb9g11/dg29/bfbg19/7fff3g13/3fffbg",
  "15/bg17/bg10/7g20/7fbfff3f77ffff3fbf7g11/bg44/bg11/9ffffffdg25/bdbffffffbffbg14/dg10/3",
  "fff7g21/dfffffbfffbfbfffffffffbf9g31/7fffffff7fbg15/bg125/7g17/bg13/dfffffffffbfbg11/d",
  "fffffdfffffdg11/dfffffffff7fffff7fffff3fbg11/bg41/bfffffbg41/bg14/7ffbg11/bg58/dg12/dg",
  "14/7fffffffdg23/ddg10/7g11/7g12/dg23/dfffffdg34/7fff7g114/7g28/dg16/7fffffffffdg32/dff",
  "dg11/dfffffff757fff7g21/dffffffff9ffff3ffffffbbfffbfffffffffdg26/dfffffdffdg14/3fffff5",
  "3fff3ffffff37fff7fffffffffdffffffff9f9ffbffffffff7ff7g32/9fffffdg21/3f9ff33f7ff3ffffff",
  "bg25/7g24/dg23/dg40/7bf7ff7ff7g132/"]

/-- Packed bitset 45 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask45 : Nat := sunMask% [
  "g177/bg28/7bf3g15/bf7ff7ffffffbfbffffffff5ff7fffffff77g12/dfffffffff77g17/dg18/dffff7f",
  "fff75ff3fffffffff9ffff5dg136/bg24/dg23/dffffddg23/bffffdg11/ddfffffdffffdffff7fffbg33/",
  "bg55/bfffffffff9g19/3fffff3ffffffff7ff7g20/7g17/dg23/3ffbff5ff7ff7g11/5ff7ffdffbffffff",
  "ff9ffbg21/dffffbffff7g18/dfffffbg22/3dg14/7f7ddf7fbdg22/7g23/7g60/7g22/bfffbg21/dg21/b",
  "b9fffffffffbg37/dffffdg14/bg33/bg65/bg11/bfbfffffffbg81/3fbfffff7g23/7fff7f3fff7g11/7g",
  "19/77g10/bg11/bg29/77fffff7g136/7g31/dfffffffff7g13/9fffffdg17/dfffffffff7fffff7fffff7",
  "f9fff7fffffffbg178/dg35/dg23/ddg22/7g12/dg10/7g12/dfffffdg40/7fffff7dg15/7g36/7g17/dg2",
  "3/5fffff7g11/7g26/7g11/7g57/dfffffffff7fff7fffffffffdfff7fdg19/3fffffff7fff7fffffffffd",
  "g33/bg23/7g11/7fdf7fffffffffdg10/9g11/7ff7g32/dfffffdg23/9ff7ff7ff7g32/7ffbffffffff7g1",
  "2/dg23/dg43/7ff5ff7ff5df7fff9fbg120/"]

/-- Packed bitset 46 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask46 : Nat := sunMask% [
  "g146/7g32/bg29/3ffffffff7ffffffff3g11/bffffffffbffbg74/bffbfbfffbg11/bg253/7fffbg19/5f",
  "dg31/bg29/bfffffbg23/bffffffffdff7ffffffff7ff7g38/dg29/dg23/dg11/9dfbfffffffbbffbf7dff",
  "7ffffffffbg23/dg28/bdg28/7fffffdg71/dg47/9fdfbfffffffbbffbffffffffddffffbg16/9fdfbffff",
  "fffffdfffffffffdg41/7g17/7g71/bg11/3g36/bg23/bg11/dffbfffdg25/3g14/bg14/bf7fff7f1fff7g",
  "13/dfffffffdfffffffffbg11/9fdg11/dfffffffffdg17/77ffff37g24/dg23/dg21/bfdg11/dg11/dg39",
  "/7g17/bfffff5fffffdfdfffffffffbg19/dg17/dfffffffffdfffff7fffff3g24/bg11/bg17/bg47/bg17",
  "/bg17/dff7ff7df7g14/ddffffdg23/dg12/dg13/7ffffffffdg11/7ff7ffffffffddfffffffffd7g17/7f",
  "fffdg23/dg65/dg23/ddg29/dfffffdg16/dg18/7fffff7g16/dg21/7fffffffdfdg21/dg25/dfffffffff",
  "dg25/dg13/3fffffffbfffbfffffffdfdg35/dg21/dfffbfffffffbfffbfffffffffdg10/9ffbffffffff7",
  "ff7ff5ff7ffdg11/bg11/dfffffdg23/9ff3ffdg14/bg20/7dg10/7ffffffdfffffdg23/dg46/7ff7g132/"]

/-- Packed bitset 47 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask47 : Nat := sunMask% [
  "g179/bg29/3ffffffff7ffffffff7g11/bffffffff5ff7ffffffff7g23/7g17/dg23/bffbfddffbg152/bg",
  "24/dg23/dg11/dg11/dg10/dg23/dffff7fffbg32/bffff7g12/dffbg26/9ffbfffffbffffffffbg11/dg2",
  "3/7g23/7g53/7g29/9ffbg26/bffff7g18/dg28/bdg28/7g41/7g83/9fffbg20/ddffffbg16/dfdg11/dff",
  "fffffffdg167/bg11/7g43/dg25/3fbg11/7g17/7fff7f1fff7g11/7fffffffffdfffffffff77g10/9fdg2",
  "1/dg17/57fffff7g12/dg35/dg21/bfdg11/dg11/dg39/7g41/7g19/dg27/dfffff7fffff7g35/7g18/bff",
  "ff7g53/77ffff73g10/bffffffdfffffdg23/ddg22/dg12/dg11/dffffdfffffdg14/7ffffffffddffffff",
  "fffd7g22/dfdg10/7g10/dfdfffffdg100/7g11/ddffffdfffff7dfffffffffdg24/7g22/5fff7g11/7g31",
  "/dg25/dfffffffffdg39/3g19/dfdg35/dg37/7g20/9g11/7ff7ffffffffdg23/dfffffdg29/dg35/7ffbf",
  "fffffff7g36/dg46/7ff7fffffffffdfbg120/"]

/-- Packed bitset 48 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask48 : Nat := sunMask% [
  "g153/eg22/beffff3effff7g17/36f7ffffffff76ffffb7f7fffff7ffbg11/7ff7fffffffe7ff6g13/efff",
  "fff7g10/d9ffbfe1g20/eff1ffbfd5ff3ffffffff5fffff5ffefefffeffffffffbff3ffffffff7g10/dg12",
  "/77g15/b3dfffb3g12/dffff97f3fb5ff3ffffffffddffffddfffb9ffbffffffffbff3g21/cg22/bcfbffb",
  "eg17/dfffff7fbffdff3ffffffffd5fffff5f6ffdefeg31/efeffffbffffe7g10/edefbfeg33/bfffffffd",
  "15g10/9g131/3g24/dfffabffffeg17/b1fffff3g22/b5ffffe54fffaf7fffe54g15/eg23/efffffbfffff",
  "ef7fffffffffefffffb3ffffeg18/3g12/7ffff77fffffffffbbg14/3ffffffff7ff7fffffffffcfffffef",
  "fff7g11/bdfbff3eg17/cffff7ef7ffffffff5cffffdff7ff5ff7g29/eg14/beg23/eg17/efefffeg25/ef",
  "fbefafffffffafff2fffffffeg11/eg25/dfffafdfffeg21/3fbfffffefffefafffffffdfefefffeg20/7f",
  "f6g13/bffffff77fffffffff8fcfbfb7dfff8g27/3fd7cfffc75f6fffffffafcg35/dfffffefffeg11/afd",
  "fffffcg15/efcfefffefffbfffbfefffefafdfeg57/7g11/cfffffcg17/dfffffeg17/7g34/7g16/bbg23/",
  "3g29/7fffff7fffff3fffff7ffffbg27/efffffffffcg22/deg23/dffffd6f7ffdg11/d5f7ffffffffddg2",
  "2/7g10/dfdg21/cfcg29/6g11/6fffe7fffff75g15/eg29/efffffe77fffffffffcdcffff5efffe7g14/ef",
  "ff6ffff7ffffefffefff7g13/efffffffefff2g11/6fffffffefefffffefffff7fffffffffcfffbfffcfff",
  "cg11/efcfefffefbfdfff3fcfcfffdfdfffcf4fffefefafffffffabff6g11/7fffffffcfcg21/99dfffa9f",
  "fff8bg10/cfefefff6fffddg12/5f6fffffffedefeg11/6g11/7g32/dfffffdg29/dfffffdffefffff7ffd",
  "ffeg14/7ffbffffffff7g10/dg23/bfdfbg26/dg12/5f7f955f7fd75f7ffddfbg120/"]

/-- Packed bitset 49 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask49 : Nat := sunMask% [
  "g206/77f7ffffffff77fffff7f7fffff7g14/7ff7ffffffff7g23/7g17/dg23/5fffff5ff3g14/5g137/bg",
  "24/dg23/dg29/7ffffdg11/d5fffff7ffffdg41/bfffff7g11/dg38/bffffffff15g10/9g156/dfffbbg23",
  "/dg28/bdffffff7fffbf7ffffd5g53/7g85/3g21/dg10/7g12/dg28/7ff7ffffffff7fffffdff7ff5ff7g4",
  "4/bg77/bffbfffffffbg81/3fbg51/7g13/bffffff7g10/bg39/3ff7fffff7g10/bg169/7g11/dfffffdg1",
  "7/dg23/7g190/dg24/dg10/dg11/ddg10/ddg22/7g12/dg23/dg29/7g11/7ffff7fffff75g52/77g11/dff",
  "ffdg24/7ffff7g12/7g25/3g11/7g57/dfffffffbfffff3fffffffffdfffff5fffffffbfffffffbg15/7g3",
  "1/bfdg29/7g17/7f7g23/7g11/7g32/dg50/7g20/7ffbffffffff7g36/dg46/55f7fff5f7ffddfbg120/"]

/-- Packed bitset 50 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask50 : Nat := sunMask% [
  "g153/eg28/7eg34/77fffffff7g20/7ff7ffffffff7ff6g13/eg23/e5g20/eff5fffff5ff3g14/5ffefeff",
  "feg128/bff3g21/cg23/cfffffeg23/7fbffdffbffffffffdffffff7feffdeg33/effffffbfffff7g11/df",
  "fffeg33/bg20/bg156/dfffabffffeg18/dg28/b5fffffd4fffefffffe54g15/eg23/efffffbfffffef7ff",
  "fffffffeffffff7g23/3g17/7g26/3g21/cg23/dffff7eg17/effff7ff7ffffffff5effffdff7ff5ff7g29",
  "/eg15/eg23/eg17/efeg29/efffefefffffffafff3g19/eg29/eg27/3fffffffefffeg11/efefffeg23/6g",
  "13/bffffff7g10/8ffffff7g32/7fd7g16/ag37/dg21/bfdfffffdg17/dfffffffffbfffbfffffffbg73/c",
  "fffffdg17/dg181/efffffffffeg22/dg32/7ffdg11/dg11/ddg35/dg21/cfcg29/7g11/6fffefffffff5g",
  "52/77g11/cffff5g20/effffffff7g26/efffffffefff6g11/7fffffffefefffffeg15/cfffffffcg15/ef",
  "cfefffffbfffff3fffffffdfffffcfffffefffag23/7fffffffeg29/eg17/efffeg23/6fffffffefeg13/6",
  "g11/7g32/dg41/dffefffff7g23/bg19/dg23/bfdg28/dg16/95ff7ff77f7ffddfbg120/"]

/-- Packed bitset 51 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask51 : Nat := sunMask% [
  "g182/bg23/bg17/bg71/dffbff9g23/dffbffdffbg14/dg137/bg24/dg23/dffffbg41/ddfffffdffffdg4",
  "1/bg17/dffbg35/bfffffffd9dg10/dg156/dffffbg23/dfffffbg22/bdg17/ddg139/bg21/dg23/dffffb",
  "g18/dg22/dfffffdg136/bfffbg45/dfffbfdg25/bfbg11/bfffffffdg63/9fffbfffffff9g27/bfdg19/d",
  "g35/dg21/bfdfffffdg27/bfffbfffffffffdg77/dg94/bg23/bg41/bg10/bg37/dg22/dg24/dffffdffff",
  "fdg11/ddg10/ddg33/dfdg21/dfdg118/ddffffdg112/dfffffffdfffdg13/dfffffffffdg11/dfdfffdfd",
  "g184/dfffffdg29/dg17/dg40/dg23/bfdfbg43/9ddg11/dfbg120/"]

/-- Packed bitset 52 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask52 : Nat := sunMask% [
  "g153/eg28/bg23/bg17/bg52/eg21/bff9g20/effdffbffdffbg17/efefffeg31/dg30/bg18/dffff9ffbf",
  "fdffbffffffffdffffffdfffbdffbffffffffbg24/cg28/bg29/dg11/dffffffdffffdeg33/efeffffbg16",
  "/edffbg35/bffffffffbg172/ebffffeg17/bdg28/bdffffefcfffafffffefcg15/eg23/eg11/eg11/eg75",
  "/bg21/dg28/bg18/cg17/cffffdg142/afffag19/eg29/bg27/bfffffffefffefafffffffdfefefffeg23/",
  "eg31/8g41/dg17/ag37/dfffffefffeg11/ag35/bfffbfefffefffffeg275/efffffffffcg22/dg24/dg10",
  "/dg11/dg11/ddg35/dg21/cg43/efffeg23/eg29/eg17/cdfffffdg20/eg13/eg21/efffffffeg23/efeff",
  "fffeg15/eg23/efcfffffffffdfffffcfcfffdfffffcfcfffeg66/bg16/efffeg23/efffffffefefeg11/e",
  "g44/dg44/eg49/dg23/bfffbg43/9dg11/ddfbg120/"]

/-- Packed bitset 53 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask53 : Nat := sunMask% [
  "g128/bg17/7ff7ff7fffffbg20/bg29/3fffffbff7fffff3ff3g11/3ffffffff7g11/7g11/7g11/7g10/bf",
  "ffbfbbffbg11/bg11/bfbfffbff7ffffffffbg140/9dg10/dg36/dffffbfffffddg11/dg34/dffffffffbg",
  "19/5dffff7dg10/7bg10/ddffbff9dfbfffffffffdfbfffdffffdffbfffffbffffffffbg11/dffbfffffff",
  "fdff7ffdffffffff7g11/7g26/dffffffff7g20/dg23/dff7ffffffff9dffffbdfffffffff7dg11/bg23/d",
  "g28/bdffff7g53/dg11/7g35/dg11/dfffff7g17/7g11/9fdfffffdfffffffffdffffffddffffbg16/dfdf",
  "fffbffbfffdfffffdfbfdfdfffffffff9fffbfdg41/7g11/7g29/bfffff7g23/bg11/3g11/3g18/7fffff5",
  "g11/7g23/dffbfffdfbfffffffffdg13/3ffdfffff7fffff7g11/7ff3ffbffbf13ff7ffbfffff7ff7fdfff",
  "ffffdffffbffff33g10/9fdfffffffffdfdfffffffffdg17/57ffff3fffbg26/bg28/bbg10/9fdffffbffb",
  "fdddfffffffffdfdffffdffffffffbfdg18/dffbfd9g11/bdfffddffffdfffffdddfffffffffbbg17/bdg1",
  "1/dg15/dg11/bbg17/bg11/bffffffff7fffffff77ff7ffbffff33g10/bffffffbffffffff7g25/77ffff7",
  "3g10/3ffffffdfffff5df7fffdg10/dfffff5df7g20/dg12/df7fffffffffdf7fffff7ffdg11/7ff7fffff",
  "fff5dfffffffffd7g10/dffffff7ffffd7g11/7g10/dg60/7ffffdffffffddffff7dffff5ffffddffffdfd",
  "g10/7g11/ddffffdffff55dfffffffffdg18/7fffff7g10/7fffffdfffff5fdf7fffdfffffff7fffffff5f",
  "df7g19/dfffffffdfff5fff7fffdfffdfdfffffffffdg23/7fdf7ffffffff3ffffffdfffdg11/5fdf7g25/",
  "b9ffbf5ddfffffdfbg14/dffbg20/5ff7fffffbff9fffff9fffff5ff7ff5ff7ff5ff7ffffffff3g11/dfff",
  "ffdg29/dffbg11/bg20/3dffff3dfff55ffff5dffffdfdg21/dddffffbdfff5fff7fffdfffffff7g13/7ff",
  "fff37ff7fffffff37df7g120/"]

/-- Packed bitset 54 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask54 : Nat := sunMask% [
  "g128/bg50/bg29/bg14/bffbg11/bg55/bfffbg17/bg11/bfbfffbg11/bg257/bg19/dg29/dfffbfffdg13",
  "/bg11/bfffffbg23/bffffffffdg53/dg29/dg23/dg11/9dg16/dg11/bg23/dg28/bdg154/9fdg22/ddfff",
  "fbg16/dfdg11/dfffffffbfdg11/9fffbg115/bg11/bg11/bg24/dg35/dffbfffdg25/bg29/bfffffff9g1",
  "7/dfffffffdfffffffffbg11/9g13/dfffffffffdg23/bg73/dg11/dg11/dg13/bg25/dg17/dg11/dfdfff",
  "ffffffbg19/dg27/dg11/bg54/bffffbg11/bg59/bffffffdfffffddg16/dg29/dg12/dg11/dg10/dg24/d",
  "fffffffffdg23/dg89/dffffffdg16/ddg29/dfffffdfffffdg10/dg41/dfffffdfdg21/dfdg21/dg25/dg",
  "35/dg10/bg10/dg11/dfdg35/dg55/bff9g11/dfffffdg17/bg11/dfffffdg29/dg35/bdg10/dfffffdfff",
  "fffdg22/ddg59/dg122/"]

/-- Packed bitset 55 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask55 : Nat := sunMask% [
  "g224/bg70/bfffbfbbg26/bfffffbg164/dg36/dffffbffffffdg11/dg34/dg47/bg11/dffbg26/dffbfff",
  "ffbg86/dg29/dg23/dg41/bg23/dg28/bdg156/dg22/ddffffbg16/dfdffffbffffffdg11/dg217/bfffdg",
  "25/bg37/dg25/dg21/9g11/dfdg27/dg79/dg11/dg25/bg87/dg94/bffffbg11/bffffffbg41/bg10/bg12",
  "/ddg22/ddg22/dg12/dg11/dg10/dg23/ddfffffffffdg11/dg11/dg23/dg73/dg46/ddffffdffffdfdg57",
  "/dg47/dfffffffdfffdg13/dfffffffffdg89/bg66/dg11/dg11/dg11/bg11/dfffffdg29/dffbg33/dfff",
  "ffffffddg10/dg23/dddg45/bg11/bfdg122/"]

/-- Packed bitset 56 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask56 : Nat := sunMask% [
  "g128/bg50/bg29/bfffffbg23/bg55/bfffbfbbffbg23/bfffffbg289/dg29/dfffbfffdg13/bg11/bffff",
  "fbg32/dfffffdg47/dg29/dg23/dg29/dg35/dg29/dg118/dg288/dg35/dffbfffdg11/dg13/bffdg26/bf",
  "fffffffbfffffbg18/dg10/bg10/9g11/dg96/bg10/dffffffbffbfdg18/dffffffffbfdg18/dffbg15/df",
  "ffddg42/dg11/dg15/dg42/bg23/bffffbg11/bffffffbg52/bg12/ddfffffdg10/dg29/dg24/dg10/dg24",
  "/dg249/dfdfffffdg15/dfdg21/dg19/dfffffdg99/bbg65/9fffff9g11/dg17/bg11/dfffffdg29/dg35/",
  "bdffffbdfffddffffddffffdfdg21/ddfffffbdg11/dg164/"]

/-- Packed bitset 57 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask57 : Nat := sunMask% [
  "g295/bfffbfbbg26/bfffffbg164/dg41/bffffffdg11/dg63/dg29/dfffbfffdg25/bfffffbg86/dg29/d",
  "g53/dg11/bg23/dg28/bdg58/dg59/dg53/dffffffddffffbg16/dffffffbffffffdg21/9fffbfdg201/bf",
  "ffdg25/bg55/dfffffffdg21/9g11/dfdg27/dg66/bg17/bg23/dffffffffbg43/dg43/dg27/dg66/bffff",
  "bbg10/bffffffbg52/bg36/ddg22/dg12/dg11/dg10/dg24/dg21/dg11/dg23/dg239/dg25/dg99/bbg83/",
  "dg17/bg11/dfffffdg29/dg46/ddfffffdffffdg23/ddfffffbdg51/bfdg122/"]

/-- Packed bitset 58 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask58 : Nat := sunMask% [
  "g164/bg17/bg41/bg70/bfffbffbg23/bffbfffffbg86/bfffffbg17/9ffbffdffbffffffff9ffbfffffff",
  "fdffbg20/dg41/bffffffdg11/dg17/dffffddfffffdffffdg41/bfffffbg10/ddffbfffdg22/9ffbfffff",
  "bfffffffdbdg58/bg11/dfffff9fffffbg23/dg23/dg41/bg23/dfffffbdg21/bdffffffdfffbfffffffdg",
  "161/dg27/bbffffffdg11/dfffffffffbdffbfffdfffbdffbg151/dg11/dg29/bfdg25/bf9fffffdfffff9",
  "fffffffdg41/dg21/9fffbfffffff9fdg25/bfdfdg51/dfdfffffffffbg11/9g13/dg21/bfffbfdfdfffff",
  "dg77/dg94/bffffbbg10/bffffffbg41/bg10/bg37/dg22/dg12/dg11/dffffdfffffdg11/dg11/ddg21/d",
  "g11/dfdffffbg16/dg48/bg70/ddfffffdffffdfdg105/dfffffffdfffdg13/dfffffffffdfffffdfdfffd",
  "fdfffdfdg63/bfffffbbffffbbg17/bg89/dfffffdg29/dg46/dg11/dg23/ddg46/bbg10/bddfbg120/"]

/-- Packed bitset 59 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask59 : Nat := sunMask% [
  "g164/bg17/bg41/bg74/bffbg26/bfffffbg164/dg41/bg18/dg22/ddfffffdg46/bfffffbg11/dffbg35/",
  "bfffffffdbdg172/bg23/dg28/bdg18/dg161/dg28/bg18/dg21/bdffbg193/bfdg25/bfbg11/bfffffffd",
  "g41/dg21/9fffbfffffffdg27/bfdg65/bg11/bg35/bfffbfffffffffdg77/dg94/bffffbg18/bg41/bg10",
  "/bg37/dg22/dg24/dffffdfffffdg11/dg12/dg21/dg11/dg23/dg120/dfffffdg112/dfffffffdfffdg13",
  "/dfffffffffdg11/dfdfffdfdg70/bg113/dfffffdg29/dg46/dg11/dg71/bg13/dfbg120/"]

/-- Packed bitset 60 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask60 : Nat := sunMask% [
  "g182/bg41/bg74/bffbg26/bfffffbg86/bfffffbg20/bffdffbffffffffdg14/bg20/dg41/bg41/dg53/b",
  "g17/dffbg35/bffffffffbg173/bg23/dfffffbg22/bdg10/bfffffffdg161/dg28/bg18/dg22/dffbg193",
  "/bg27/bg13/bfffffffdg63/9g41/dg55/dg21/bg35/bfffbg182/bg23/bg41/bg10/bg37/dg52/dfffffd",
  "g11/dg12/dg21/dg11/dfdg21/dg119/ddfffffdg124/dg13/dfffffffffdfffffdfffffdfffffdfdg70/b",
  "fffffbg107/dfffffdg29/dg46/dg11/dg71/bbg12/dfbg120/"]

/-- Packed bitset 61 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask61 : Nat := sunMask% [
  "g295/bfffbffbg26/bfffffbg206/bffffffdg34/dg70/dfffbg29/bfffffbfffffffdg174/bg23/dfffff",
  "fdg21/bdg18/dg161/dg28/bffffffdg21/bfffbffffffffdg154/dg11/dg29/bfdg25/bf9fffffdfffffd",
  "fffffffdg41/dg21/9g11/dfdg27/dg117/bg87/dg94/bffffbbg10/bffffffbg52/bg37/dg22/dg12/dg2",
  "2/dg11/dg12/dg21/dg11/dffffffbg16/dg120/dg10/dfdg113/dg17/dg15/dg13/dg70/bg113/dfffffd",
  "g29/dg46/dg11/dg24/dg58/bfdg122/"]

/-- Packed bitset 62 in the quad geo5r07neg z certificate. -/
noncomputable def certificateQuadGeo5R07NegZMask62 : Nat := sunMask% [
  "g164/bg17/bg116/bffbg26/bfffffbg86/bg26/bffdffbffffffffdg14/bg62/bg41/dg53/bg17/dffbg3",
  "5/bg182/bg23/dg29/dg180/dg27/bbg41/dg196/bg27/bg21/dg41/dg21/9g41/dg65/bg51/bg182/bfff",
  "fbbg10/bffffffbg52/bg37/dg52/dfffffdg11/dg12/dg21/dg11/dg23/dg119/ddg160/dfffffdffffff",
  "fdg70/bg113/dfffffdg29/dg46/dg36/dg58/bfdfbg120/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R07NegZMask0
private noncomputable def m2 : Nat := (sunMask% ["g2880/"])
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := certificateQuadGeo5R07NegZMask1
private noncomputable def m5 : Nat := (sunMask% ["g2880/"])
private noncomputable def m6 : Nat := (sunMask% ["g2880/"])
private noncomputable def m7 : Nat := certificateQuadGeo5R07NegZMask2
private noncomputable def m8 : Nat := certificateQuadGeo5R07NegZMask3
private noncomputable def m9 : Nat := certificateQuadGeo5R07NegZMask4
private noncomputable def m10 : Nat := (sunMask% ["g2880/"])
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := certificateQuadGeo5R07NegZMask5
private noncomputable def m13 : Nat := certificateQuadGeo5R07NegZMask6
private noncomputable def m14 : Nat := certificateQuadGeo5R07NegZMask7
private noncomputable def m14c0 : Nat := certificateQuadGeo5R07NegZMask8
private noncomputable def m15 : Nat := (sunMask% ["g2880/"])
private noncomputable def m16 : Nat := (sunMask% ["g2880/"])
private noncomputable def m17 : Nat := certificateQuadGeo5R07NegZMask9
private noncomputable def m18 : Nat := certificateQuadGeo5R07NegZMask10
private noncomputable def m19 : Nat := certificateQuadGeo5R07NegZMask11
private noncomputable def m20 : Nat := certificateQuadGeo5R07NegZMask12
private noncomputable def m21 : Nat := certificateQuadGeo5R07NegZMask13
private noncomputable def m22 : Nat := certificateQuadGeo5R07NegZMask14
private noncomputable def m23 : Nat := certificateQuadGeo5R07NegZMask15
private noncomputable def m24 : Nat := certificateQuadGeo5R07NegZMask16
private noncomputable def m25 : Nat := certificateQuadGeo5R07NegZMask17
private noncomputable def m26 : Nat := certificateQuadGeo5R07NegZMask18
private noncomputable def m27 : Nat := certificateQuadGeo5R07NegZMask19
private noncomputable def m27c0 : Nat := certificateQuadGeo5R07NegZMask20
private noncomputable def m28 : Nat := certificateQuadGeo5R07NegZMask21
private noncomputable def m29 : Nat := certificateQuadGeo5R07NegZMask22
private noncomputable def m30 : Nat := certificateQuadGeo5R07NegZMask23
private noncomputable def m31 : Nat := certificateQuadGeo5R07NegZMask24
private noncomputable def m32 : Nat := certificateQuadGeo5R07NegZMask25
private noncomputable def m33 : Nat := certificateQuadGeo5R07NegZMask26
private noncomputable def m34 : Nat := certificateQuadGeo5R07NegZMask27
private noncomputable def m35 : Nat := certificateQuadGeo5R07NegZMask28
private noncomputable def m36 : Nat := certificateQuadGeo5R07NegZMask29
private noncomputable def m37 : Nat := certificateQuadGeo5R07NegZMask30
private noncomputable def m38 : Nat := certificateQuadGeo5R07NegZMask31
private noncomputable def m39 : Nat := certificateQuadGeo5R07NegZMask32
private noncomputable def m40 : Nat := certificateQuadGeo5R07NegZMask33
private noncomputable def m41 : Nat := certificateQuadGeo5R07NegZMask34
private noncomputable def m42 : Nat := certificateQuadGeo5R07NegZMask35
private noncomputable def m43 : Nat := certificateQuadGeo5R07NegZMask36
private noncomputable def m44 : Nat := certificateQuadGeo5R07NegZMask37
private noncomputable def m45 : Nat := certificateQuadGeo5R07NegZMask38
private noncomputable def m46 : Nat := certificateQuadGeo5R07NegZMask39
private noncomputable def m47 : Nat := certificateQuadGeo5R07NegZMask40
private noncomputable def m48 : Nat := certificateQuadGeo5R07NegZMask41
private noncomputable def m48c0 : Nat := certificateQuadGeo5R07NegZMask42
private noncomputable def m49 : Nat := certificateQuadGeo5R07NegZMask43
private noncomputable def m50 : Nat := certificateQuadGeo5R07NegZMask44
private noncomputable def m51 : Nat := certificateQuadGeo5R07NegZMask45
private noncomputable def m52 : Nat := certificateQuadGeo5R07NegZMask46
private noncomputable def m53 : Nat := certificateQuadGeo5R07NegZMask47
private noncomputable def m54 : Nat := certificateQuadGeo5R07NegZMask48
private noncomputable def m55 : Nat := certificateQuadGeo5R07NegZMask49
private noncomputable def m56 : Nat := certificateQuadGeo5R07NegZMask50
private noncomputable def m57 : Nat := certificateQuadGeo5R07NegZMask51
private noncomputable def m58 : Nat := certificateQuadGeo5R07NegZMask52
private noncomputable def m59 : Nat := certificateQuadGeo5R07NegZMask53
private noncomputable def m60 : Nat := certificateQuadGeo5R07NegZMask54
private noncomputable def m61 : Nat := certificateQuadGeo5R07NegZMask55
private noncomputable def m62 : Nat := certificateQuadGeo5R07NegZMask56
private noncomputable def m63 : Nat := certificateQuadGeo5R07NegZMask57
private noncomputable def m64 : Nat := certificateQuadGeo5R07NegZMask58
private noncomputable def m65 : Nat := certificateQuadGeo5R07NegZMask59
private noncomputable def m66 : Nat := certificateQuadGeo5R07NegZMask60
private noncomputable def m67 : Nat := certificateQuadGeo5R07NegZMask61
private noncomputable def m68 : Nat := certificateQuadGeo5R07NegZMask62

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [33855, 20, 63800, 23933, 27185, 35906, 180271, 63863, 108090, 111878, 18442, 134933, 109100,
    74025, 24352, 160549, 188208, 7469, 180281, 188543, 43839, 43127, 29649, 29687, 27328, 64184,
    30297, 176222, 183795, 151627, 535, 109001, 7871, 26253, 47535, 135131, 139918, 225955, 416,
    176379, 31454, 256382, 54254, 94615, 222415, 142363, 190160, 182851, 108136, 174897, 70872,
    27662, 19354, 206408, 108146, 169081, 79240, 32871, 107717, 144113, 36212, 216041, 78924,
    106124, 176494, 1954, 1374, 8163, 48001, 93817, 194389, 8212, 20243, 69628, 101066, 48150,
    19404, 96158, 140096, 859, 48349, 144387, 131453, 19672, 180462, 54588, 975, 70914, 1052,
    42851, 70970, 1233, 92501, 990, 69216, 83777, 74396, 164805, 150258, 121961, 144430, 192772,
    172102, 109588, 111990, 189417, 142405, 164380, 27981, 1910, 206600, 46936, 92684, 149443,
    33250, 55796, 29946, 135260, 76829, 45503, 193642, 160393, 20403, 106572, 249057, 55189,
    101153, 166338, 128802, 57726, 152390, 109531, 120615, 1944, 176832, 164872, 10239, 9248,
    79799, 266383, 49238, 49973, 194938, 144456, 106256, 98796, 10868, 43242, 101647, 48834,
    145679, 225809, 28232, 96423, 155654, 2610, 211043, 57074, 132008, 94436, 136615, 134450,
    127265, 235283, 25432, 28814, 78502, 83880, 10510, 102510, 232710, 34717, 25500, 22043,
    142746, 102557, 152360, 28904, 94480, 151739, 119371, 245812, 181597, 3165, 24791, 173378,
    41667, 32992, 48713, 140657, 219486, 37113, 75209, 56904, 152021, 57886, 34587, 44438, 96779,
    44473, 44492, 154814, 145820, 95112, 86279, 57969, 114446, 184419, 4202, 132702, 140734,
    114462, 34351, 219401, 119420, 58270, 172153, 69979, 21958, 210689, 86471, 34377, 21005,
    85267, 90272, 145219, 41822, 160081, 227153, 222503, 131734, 95354, 151827, 99222, 80691,
    46183, 122568, 184591, 156905, 67142, 113334, 142973, 169614, 113793, 9141, 26799, 128104,
    152301, 2528, 2583, 57953, 155537, 102399, 160707, 198776, 136124, 156826, 99767, 270100,
    93128, 92790, 58743, 114510, 223525, 282459, 184554, 155352, 141969, 136683, 240776, 34734,
    12736, 223562, 145546, 114731, 66144, 149759, 146727, 84346, 214580, 115792, 225689, 237084,
    289064, 246710, 217278, 86767, 185413, 115857, 224240, 39011, 266397, 81655, 5355, 134112,
    293427, 172288, 189588, 276669, 132352, 264288, 22850, 224366, 193766, 265246, 158296, 269256,
    61069, 270382, 227562, 15185, 284382, 118881, 285878, 126212, 27050, 228952, 251511, 81930,
    289858, 276223, 279519, 247639, 246896, 175722, 88629, 147210, 82048, 270033, 82112, 246917,
    288966, 29186, 255938, 119632, 193033, 202480, 265800, 164986, 221462, 272475, 247001, 147633,
    61747, 168718, 82336, 268493, 247011, 196756, 6344, 182730, 39798, 186309, 264699, 247066,
    104553, 247177, 23225, 138414, 141464, 104650, 247225, 147931, 160260, 104745, 127844, 292889,
    16593, 124880, 249973, 247248, 247267, 158940, 247901, 283745, 224981, 32450, 42091, 68280,
    246334, 150060, 261680, 160836, 180977, 138787, 167499, 156136, 70461, 186670, 159016, 245371,
    249749, 247324, 29379, 280868, 228175, 75969, 52754, 125060, 117357, 243131, 247343, 202914,
    7192, 7213, 121428, 245428, 289288, 186892, 159235, 175642, 17260, 217949, 264824, 154220,
    63012, 193345, 240545, 108927, 113124, 194666, 250905, 26063, 98382, 203389, 148803, 293176,
    203412, 293442, 263327, 282957, 17805, 63437, 230828, 245745, 163576, 271770, 228572, 209692,
    105608, 242001, 287731, 278658, 155430, 209760, 68738, 95924]
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [7266]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 24 m2 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [7266]
private theorem eq3 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [18335, 31151, 35455, 210828, 42338, 78713, 41245, 78683, 190384, 108069, 7422, 24011, 376,
    142338, 112806, 7570, 64098, 76490, 76763, 18580, 41217, 64079, 47339, 105868, 225930, 26184,
    18424, 7785, 7796, 118369, 216079, 69317, 68770, 183189, 94632, 180363, 727, 182290, 29798,
    83748, 225936, 73750, 35416, 7841, 106081, 36314, 74920, 149221, 73603, 8931, 161325, 64931,
    194005, 211195, 175488, 35945, 1182, 27387, 19290, 89009, 41626, 151492, 73591, 88374, 169872,
    43174, 216658, 77717, 220033, 878, 77155, 100891, 192637, 48041, 106550, 101005, 232948,
    133756, 226011, 175857, 101470, 35511, 2370, 56137, 69746, 209874, 187581, 106765, 94453,
    65324, 34252, 149340, 233362, 121592, 22243, 7661, 19061, 71136, 19558, 135276, 64921, 223115,
    43939, 88085, 101087, 36895, 135730, 9980, 135748, 181580, 255742, 209858, 9503, 56626,
    260093, 109907, 65231, 72022, 106666, 109183, 142547, 223456, 135547, 194213, 28150, 188764,
    20584, 48699, 9277, 89212, 101603, 214337, 66473, 37675, 247530, 12425, 21904, 244562, 156722,
    20938, 11439, 57144, 132026, 142907, 21998, 136160, 209961, 229773, 44285, 195540, 169889,
    142217, 121572, 85199, 90340, 58792, 144532, 140864, 132714, 56499, 145520, 120461, 177365,
    12765, 136293, 98871, 57642, 224293, 15101, 191639, 208110, 60998, 215844, 247564, 155158,
    61284, 15444, 292286, 82030, 278436, 187857, 250740, 6806, 158855, 169365, 138516, 40165,
    264764, 194618, 82844, 264347, 228144, 285218, 132539, 225028, 287197, 250980, 161139, 174724,
    174736, 159524, 273524, 287844, 282229, 266631, 68636, 154331, 209669, 221894, 282344, 143978,
    87151, 118198, 151425, 83655, 183182]
private theorem eq4 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [7266]
private theorem eq5 : m4 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [7266]
private theorem eq6 : m4 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [78312, 7307, 81, 24164, 105893, 7294, 35895, 35921, 128600, 176248, 54149, 36007, 68880,
    188250, 118351, 47282, 27292, 135043, 64505, 42813, 33622, 211365, 266413, 119249, 85711,
    26327, 49022, 44129, 96865, 140795, 102667, 66179, 100871, 27564, 226636, 55615, 56064, 33671,
    160909, 49271, 65941, 194458, 57548, 93173, 72829, 227590, 236487, 124945, 228115, 225732,
    250967, 33165, 214095, 289360, 179915, 203553, 159743]
private theorem eq7 : m4 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 24 m7 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [78304, 24164, 105893, 35895, 105913, 128600, 24130, 36181, 54149, 188244, 18798, 68880, 85711,
    139873, 33622, 181067, 26327, 140615, 204256, 885, 211365, 119249, 44129, 102667, 41612,
    48239, 135243, 54809, 70802, 20301, 226636, 55156, 247504, 55615, 56064, 33671, 160909, 49271,
    233670, 67053, 2940, 57548, 93173, 58504, 72829, 227590, 210326, 51888, 167411, 288462,
    148058, 124945, 214095, 187216, 187254, 171343, 209740, 203553, 159743]
private theorem eq8 : m4 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [18335, 210828, 23983, 24164, 78683, 190384, 142338, 24011, 108069, 18798, 24130, 105893, 18464,
    120491, 161, 159826, 64079, 74676, 139873, 47339, 26182, 225930, 144274, 188244, 128600, 7785,
    7797, 216079, 125786, 36181, 83748, 106081, 85711, 211195, 71703, 113621, 98712, 36314, 68774,
    175488, 47799, 8290, 119249, 73750, 77442, 48239, 109129, 41612, 34411, 89009, 1417, 47914,
    19061, 27425, 36467, 100891, 20301, 142493, 133756, 140615, 106666, 48699, 195818, 122391,
    166407, 48863, 83949, 54809, 134228, 47920, 27834, 48041, 223115, 26465, 55156, 212368, 48404,
    55222, 56125, 142564, 27963, 194213, 21466, 112040, 122110, 37311, 112319, 112331, 2765,
    90160, 37419, 114483, 57228, 72706, 145443, 58331, 187640, 57446, 149340, 71307, 22150, 29935,
    145563, 220033, 112131, 26553, 54020, 211540, 145027, 188721, 177405, 101957, 132795, 129118,
    106648, 79413, 187581, 28391, 160909, 9277, 27987, 169638, 214337, 44252, 206818, 136088,
    21904, 3693, 257121, 134260, 247592, 136160, 75232, 229773, 161917, 56459, 121572, 199619,
    37927, 93137, 140865, 132714, 120461, 112388, 58504, 94498, 95395, 75065, 58826, 15101,
    215989, 208088, 208138, 247564, 183527, 158529, 153251, 258130, 15444, 153313, 248488, 167217,
    213342, 82030, 278436, 249692, 205049, 250742, 6806, 230424, 259340, 16536, 169365, 74334,
    247859, 23294, 247875, 228078, 138655, 148058, 245287, 233569, 125015, 233136, 213738, 132539,
    225030, 156218, 202900, 250982, 236779, 226457, 105439, 292227, 229220, 248873, 73478, 187230,
    273524, 187254, 252018, 287844, 68636, 267904, 154331, 187292, 286101, 282344, 286746, 143951,
    259620, 83655, 286123, 248915]
private theorem eq9 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 1, -4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [7266]
private theorem eq10 : m9 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [7266]
private theorem eq11 : m9 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [31151, 35455, 78304, 7422, 376, 204256, 42338, 112806, 105913, 76490, 35416, 69317, 23990,
    105868, 76763, 41217, 68880, 7570, 54149, 94632, 183189, 127030, 180363, 210985, 18424, 74920,
    27387, 64931, 66336, 226011, 34252, 44734, 18580, 132958, 69595, 107785, 54698, 885, 77155,
    73591, 106550, 225936, 247504, 183378, 232948, 1682, 255742, 55615, 150766, 27936, 33671,
    69746, 135547, 135847, 36744, 106699, 55778, 49271, 66473, 37675, 247530, 80168, 169889,
    216658, 2940, 56499, 12765, 72829, 98873, 171024, 210326, 15424, 292286, 51888, 30740, 158855,
    40165, 188037, 228762, 288462, 124945, 52711, 174736, 214095, 291937, 209740, 118198, 151425,
    159743]
private theorem eq12 : m9 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [87168, 78304, 35921, 85506, 26138, 41321, 78711, 105913, 76488, 30266, 35416, 30364, 106177,
    76763, 47016, 126838, 7570, 107785, 180363, 210985, 18540, 151667, 92670, 24990, 169202,
    88719, 27387, 139961, 151492, 8799, 19518, 24394, 76770, 48358, 32848, 66336, 163804, 182871,
    189706, 132958, 77148, 885, 1022, 111656, 36895, 101297, 77474, 145080, 132964, 135547,
    135847, 36744, 106691, 113869, 180568, 33030, 164310, 37336, 149521, 30983, 25442, 11613,
    26966, 150525, 184473, 41853, 12765, 98873, 137798, 279041, 61014, 195414, 51888, 188037,
    228762, 52711, 228379, 278631, 291937, 143875, 226678, 149042, 209740, 141789, 268565]
private theorem eq13 : m9 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [47, 43518, 70601, 203618, 193369, 47265, 23983, 70629, 63899, 18472, 128600, 26182, 111878,
    18442, 53781, 71516, 47435, 78777, 24089, 47016, 74025, 159826, 100431, 85528, 188554, 120491,
    63931, 88719, 29649, 76488, 26235, 31155, 69180, 47503, 85586, 189704, 43602, 78363, 88785,
    154551, 47706, 183816, 206347, 47638, 105924, 78888, 206365, 230964, 255511, 187473, 7797,
    26253, 144274, 139961, 78852, 149162, 54020, 180426, 43749, 30373, 48349, 41629, 183805,
    64267, 27722, 19681, 69216, 20301, 27614, 100988, 169114, 71829, 47037, 198444, 77148, 77442,
    92670, 48168, 223374, 720, 106177, 98712, 36314, 70884, 54565, 183756, 144387, 160646, 189177,
    79240, 144127, 34028, 47920, 1427, 106154, 206435, 144904, 41612, 43938, 144926, 183947,
    183934, 189353, 19672, 1052, 32924, 27852, 19502, 151739, 33565, 1022, 36408, 24403, 211004,
    112131, 31626, 113698, 29747, 245812, 106572, 101110, 182448, 11873, 113829, 79770, 79413,
    189417, 173378, 49238, 140657, 26553, 55907, 77334, 160915, 49819, 55222, 76866, 166342,
    10105, 200539, 145080, 20517, 9630, 206600, 161397, 101543, 233609, 164311, 246459, 184310,
    72417, 145286, 152008, 56325, 129159, 120625, 25322, 95153, 129372, 20886, 257121, 149521,
    235541, 102867, 69963, 44116, 131596, 65057, 96139, 159889, 244721, 151862, 175511, 194967,
    132630, 89059, 37977, 119371, 192774, 55532, 210916, 132795, 49856, 111130, 206061, 142519,
    184373, 172075, 154726, 160909, 203745, 257106, 189776, 48715, 109681, 122110, 11957, 28464,
    56277, 56816, 152257, 199557, 194277, 96304, 28608, 44510, 89360, 28675, 155537, 50378, 80076,
    10308, 4101, 12337, 50829, 136028, 99084, 74210, 127802, 58689, 37311, 114446, 184419, 10404,
    66828, 216111, 99868, 145430, 134260, 28789, 3746, 192845, 131734, 28868, 37537, 226743,
    34795, 58590, 1465, 156665, 72354, 247984, 181653, 161438, 169544, 114176, 85245, 140481,
    55471, 184245, 79401, 235256, 140629, 215655, 35528, 33250, 20112, 109962, 50023, 188780,
    76359, 28188, 57808, 145328, 110023, 215135, 75201, 57886, 57905, 37726, 2528, 238217, 169689,
    57953, 57969, 145389, 80094, 80479, 102281, 37793, 12387, 157068, 172139, 129431, 96852, 3625,
    211041, 131700, 2877, 235609, 4219, 163947, 41774, 206946, 111464, 140865, 99220, 102591,
    57526, 72802, 31971, 13137, 136757, 45717, 77799, 83797, 144305, 36589, 94797, 248009, 211355,
    3000, 79638, 119155, 84065, 187699, 45557, 49534, 114369, 28232, 50317, 238573, 50436, 93948,
    232962, 11342, 129069, 33353, 41853, 155575, 120125, 165580, 113334, 274419, 216488, 248095,
    223578, 248108, 77836, 195897, 58940, 280946, 201181, 97134, 223732, 248137, 145963, 205445,
    184761, 261222, 245831, 282813, 59319, 250288, 77883, 290239, 183062, 195090, 170390, 157337,
    214934, 273169, 44933, 260222, 271019, 217033, 73857, 254564, 13677, 184917, 164426, 4755,
    215574, 210956, 137161, 268935, 248160, 137222, 217047, 134081, 72953, 212946, 59478, 238820,
    166833, 170556, 236012, 99988, 248217, 103082, 234155, 152872, 243535, 51077, 196356, 247433,
    121114, 108415, 173037, 241329, 248326, 213067, 247348, 81655, 123815, 248378, 248390, 123840,
    176070, 255533, 259245, 255911, 215289, 192963, 230082, 183486, 30098, 291117, 258471, 158150,
    189744, 175197, 22823, 237120, 280760, 267235, 219963, 276669, 236217, 185706, 22850, 172340,
    137798, 279041, 224334, 247930, 111046, 39278, 107977, 161049, 120212, 25923, 282612, 39335,
    147146, 248473, 130776, 239127, 246896, 5986]
private theorem eq14c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [6065, 238313, 253121, 268327, 103919, 107250, 195414, 246917, 6173, 186042, 78235, 134161,
    202436, 238444, 147492, 147566, 186267, 235203, 188901, 272475, 208645, 273463, 276392, 52330,
    239270, 242377, 287795, 128582, 250649, 238134, 126387, 164116, 255192, 199751, 82586, 104472,
    82663, 284019, 253253, 249692, 250735, 259340, 68117, 127412, 247225, 217708, 278497, 117147,
    104684, 247247, 134197, 236462, 256825, 243794, 153714, 131279, 42116, 105099, 213738, 156206,
    7192, 228255, 168789, 284205, 73423, 221638, 248623, 248630, 222802, 151569, 97919, 248655,
    62668, 234752, 97942, 234774, 209204, 148392, 248677, 248688, 241927, 289288, 248719, 225475,
    62866, 248778, 62900, 189685, 192330, 154165, 32576, 168186, 164528, 168242, 248826, 246065,
    107475, 125333, 203271, 286315, 278769, 260056, 194666, 35253, 248853, 100095, 125557, 229220,
    248873, 32702, 289127, 174750, 192505, 125600, 293457, 163595, 41020, 274616, 259620, 53576,
    164745, 41114, 144862, 248908, 63716, 175352, 83655, 93748, 248915, 214218, 274066, 165925,
    76455]
private theorem eq14c450 : m14c0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [7266]
private theorem eq15 : m14 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, -1, -4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [7266]
private theorem eq16 : m14 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, -3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [33855, 18335, 26138, 23925, 68774, 18340, 210828, 203643, 85506, 139873, 63979, 24352, 78711,
    109100, 134933, 95962, 180281, 63863, 105893, 18866, 100498, 88022, 161, 206308, 18798, 74676,
    29683, 108069, 188208, 68915, 176222, 180400, 78422, 190160, 108136, 18911, 160549, 1417,
    70914, 105978, 119249, 181278, 169202, 135184, 71703, 142333, 71658, 169463, 678, 54908,
    113621, 780, 109129, 24394, 8658, 47668, 194985, 47914, 859, 107785, 25009, 100891, 27871,
    211540, 101957, 136795, 55725, 120615, 10239, 89257, 112331, 220033, 20243, 32848, 118369,
    31549, 181693, 142405, 1910, 101971, 10254, 189205, 140065, 223165, 101647, 49321, 194267,
    102127, 99040, 122165, 46962, 90083, 181550, 4202, 72633, 57151, 3797, 126087, 131453, 100916,
    19518, 135260, 27425, 33531, 27834, 48358, 221998, 55156, 27894, 144416, 194848, 48404,
    189931, 128742, 206690, 176772, 140615, 152390, 56125, 27981, 188764, 9248, 55796, 101654,
    107852, 129145, 132670, 169698, 49572, 80481, 49593, 20842, 261048, 193702, 129385, 243188,
    2765, 114462, 90221, 30983, 120461, 247974, 222678, 133923, 118810, 213189, 247379, 208208,
    51688, 247487, 6450, 280776, 130992, 227918, 247141, 217678, 252176, 250742, 230424, 239416,
    138787, 138851, 68346, 91403, 250829, 289545, 222848, 279291, 53499, 240545, 113124, 236779,
    148747, 282344, 143951, 288082, 279786, 267485]
private theorem eq17 : m14 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -1, -4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [76145, 63800, 20, 24149, 105868, 47339, 27185, 139735, 64079, 78666, 47314, 27259, 43127,
    42338, 24164, 64008, 27662, 47799, 32871, 19354, 69330, 21466, 69628, 101066, 48150, 48239,
    8163, 89150, 85920, 140096, 55189, 3165, 118464, 11364, 57228, 93137, 13080]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, -1, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [76145, 139735, 24149, 47314, 27259, 64199, 150240, 18586, 24517, 64008, 43127, 47567, 71620,
    42338, 183665, 27662, 32871, 68940, 92573, 89150, 100733, 101520, 78666, 181476, 88084, 74974,
    182972, 19354, 189382, 112892, 89101, 106445, 92834, 222471, 42851, 69628, 181292, 8428,
    48239, 108250, 71570, 111960, 233711, 78407, 10006, 55189, 21466, 37113, 189499, 149568,
    163842, 50793, 45511, 122545, 118464, 11364, 211475, 13080, 67090, 42487, 121606, 280451,
    234672, 189089, 262748, 17070, 253981, 245483, 175655, 98382]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, -3, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [63800, 20, 27185, 64079, 76763, 35416, 47339, 190384, 43127, 47799, 32871, 24164, 27662,
    206408, 216079, 105913, 30299, 19061, 65433, 73750, 22150, 83748, 180363, 57228, 78666, 69628,
    48150, 8163, 36467, 111656, 77474, 111990, 9556, 135547, 109672, 28391, 9294, 43242, 37336,
    93137, 136293, 248492, 246497, 169365, 233136, 132539, 159551, 149042]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -1, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [76163, 7323, 27185, 139748, 42338, 150240, 18580, 64199, 33518, 119874, 24517, 92573, 18763,
    88319, 47593, 24164, 105913, 70784, 71620, 107716, 42851, 106520, 65433, 28088, 73750, 78666,
    182972, 180363, 69125, 9543, 72029, 189438, 204702, 49210, 9294, 43242, 222471, 46111, 102437,
    13080, 118493, 77425, 92615, 109877, 74974, 111960, 233711, 106648, 135847, 106431, 142630,
    33030, 189499, 92834, 155530, 4126, 107919, 229535, 11365, 102354, 228601, 101890, 136293,
    37582, 49743, 86861, 103939, 162697, 288677, 253316, 232449, 132539, 105165, 262748, 245483,
    175655, 149042, 41137]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -3, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [18335, 63845, 26138, 18355, 68774, 31140, 210828, 18340, 42338, 78666, 105878, 85506, 203643,
    139873, 29616, 78711, 109090, 95962, 74708, 63979, 27228, 33518, 27259, 24096, 64199, 150240,
    88024, 24517, 74676, 18580, 150232, 353, 29683, 181476, 242248, 119874, 183665, 24034, 77425,
    70784, 181278, 135184, 7658, 109136, 182972, 71703, 28088, 43186, 71658, 25009, 48309, 94702,
    8658, 64964, 107716, 166305, 68940, 19518, 41396, 74974, 225973, 100733, 169202, 820, 73731,
    142130, 48143, 27310, 71620, 54908, 122061, 101520, 47914, 220033, 107785, 135260, 92615,
    88084, 1417, 151449, 87400, 27871, 194848, 206612, 92834, 50597, 2650, 89994, 20243, 106520,
    135217, 26728, 190254, 100891, 71919, 27834, 48358, 32848, 28312, 71946, 145598, 211261,
    215109, 72029, 211610, 204702, 142630, 89101, 9250, 189205, 189491, 152224, 89257, 222471,
    258509, 72534, 20846, 122165, 107919, 46111, 181550, 121042, 72631, 142901, 25416, 3797, 3822,
    126089, 240787, 118493, 7672, 211888, 33993, 26343, 96024, 26465, 221998, 21233, 32960, 19789,
    140122, 212526, 113896, 144414, 94754, 111960, 55156, 233711, 78407, 3071, 140540, 189382,
    169619, 189931, 9543, 189438, 9078, 135528, 135541, 106431, 235568, 49309, 149568, 194267,
    21565, 102127, 205234, 50185, 95085, 11167, 169698, 80481, 49593, 77646, 228601, 114462,
    161872, 30983, 211475, 58799, 13098, 106473, 90372, 86142, 233240, 101890, 37582, 98873,
    132050, 191031, 277253, 73843, 162242, 234067, 259893, 256487, 137008, 254884, 220082, 76647,
    38435, 75662, 130097, 60205, 39227, 208022, 247379, 15134, 51688, 186327, 126413, 227918,
    288677, 23213, 197983, 268420, 237861, 232449, 7046, 153838, 91403, 234672, 262748, 53499,
    243979, 236779, 95895, 41137, 279786, 159723]
private theorem eq22 : m14 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -3, -4) (1, 1, 0) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [76145, 33855, 47314, 18798, 18638, 206308, 171430, 108136, 24149, 105978, 27662, 134933, 24456,
    118369, 142333, 183919, 32871, 105893, 108069, 69628, 89150, 194782, 106445, 43127, 131453,
    48055, 8428, 71570, 65433, 193405, 194043, 140065, 73805, 163842, 56885, 132670, 50793,
    261048, 45511, 118464, 11364, 112331, 114685, 58743, 57494, 110215, 121606, 285401, 29071,
    272884, 133923, 250829, 189089, 281254, 279291, 113124, 255715]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, -5, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [32759, 33855, 47228, 41298, 74669, 139748, 68813, 24149, 47314, 108136, 18570, 230984, 105829,
    134933, 68875, 154, 88743, 139799, 118384, 183919, 215647, 71060, 69628, 71570, 79146, 65433,
    35585, 128823, 36692, 189948, 106445, 169978, 73805, 56885, 160068, 252194, 57494, 11690,
    110215, 155473, 209081, 186692, 250829, 189089, 198389, 32541, 105368, 236702, 278661]
private theorem eq24 : m22 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, -7, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [27185, 76163, 139748, 24352, 100498, 105913, 18798, 53810, 42402, 18866, 171430, 108136, 54708,
    154, 105829, 206308, 134933, 214281, 10239, 99057, 105893, 68919, 89151, 109129, 109877,
    76208, 139799, 772, 35585, 135335, 156672, 71060, 9294, 101647, 101654, 177438, 261048, 11365,
    112331, 136566, 65433, 133227, 133756, 36692, 9729, 33030, 84784, 132670, 37246, 45871, 4124,
    46083, 161720, 2685, 102354, 114685, 58743, 120461, 155473, 86861, 213245, 280776, 130992,
    138787, 40343, 105165, 250829, 245483, 281254, 279291, 250966, 23567, 255715, 282344, 143951]
private theorem eq25 : m22 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -5, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [23870, 35388, 76163, 74669, 27185, 45745, 105913, 154, 113313, 18866, 171430, 105, 105829,
    42402, 24164, 230984, 175450, 64052, 48055, 69629, 19439, 160622, 215647, 68919, 68875, 27350,
    89151, 79146, 139799, 118384, 48560, 71060, 9235, 99057, 4124, 11365, 65941, 155473, 8458,
    26362, 180363, 35585, 133227, 72155, 36895, 56016, 36692, 49926, 79452, 197530, 9729, 33030,
    177438, 46083, 118464, 90146, 114685, 11690, 253908, 138787, 209081, 52923, 198389, 70486,
    105180, 279291, 259590, 255715, 125710, 278661]
private theorem eq26 : m22 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -7, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [33855, 76173, 180205, 78304, 210828, 23933, 63863, 78683, 26182, 204256, 35906, 109100, 30266,
    18798, 35416, 76763, 76467, 69560, 69180, 76490, 108069, 27336, 64079, 43127, 30299, 119874,
    105913, 43634, 181442, 26235, 78361, 31155, 18580, 225955, 47429, 24185, 7785, 36158, 209782,
    211195, 113158, 197427, 31365, 47593, 121879, 119249, 188588, 151492, 111235, 109001, 84656,
    8467, 43068, 242807, 206361, 108136, 8080, 54149, 83748, 149221, 8707, 180363, 142333, 64839,
    209836, 79169, 151051, 119063, 226636, 194371, 36306, 220014, 19061, 24990, 678, 85711,
    203695, 77132, 120442, 64921, 211365, 26465, 203720, 79213, 831, 79005, 26327, 144127, 26553,
    89009, 83777, 101005, 8386, 216079, 64884, 180462, 73750, 8163, 164805, 34068, 132958, 878,
    885, 1233, 36467, 20301, 27834, 70970, 77112, 100960, 55669, 135547, 7661, 54698, 66289,
    133825, 206854, 181597, 226011, 19942, 111707, 161536, 20487, 164382, 49911, 19965, 182322,
    210643, 101971, 222419, 28391, 160909, 113869, 77148, 183378, 9980, 66336, 169614, 49839,
    65201, 166338, 55615, 135483, 140615, 9091, 33669, 65634, 194213, 49183, 188764, 9277, 92680,
    9752, 69783, 20091, 49969, 112040, 180568, 106256, 65418, 93819, 55156, 11867, 188721, 36895,
    101957, 214899, 231030, 113829, 187559, 142515, 56101, 101233, 37019, 168960, 9248, 9294,
    36744, 195818, 43242, 164310, 3962, 149622, 49534, 12226, 50325, 11441, 211931, 69971, 149340,
    121572, 67053, 2940, 74176, 20403, 101110, 71079, 266676, 214337, 20674, 237250, 72425,
    152224, 188780, 65745, 96703, 169822, 77372, 96277, 77391, 108638, 154781, 174950, 112103,
    37122, 84065, 190898, 44438, 92976, 3968, 106857, 102779, 45557, 66666, 66689, 28600, 194429,
    225809, 169689, 50309, 57961, 190827, 44525, 156383, 72510, 37246, 177109, 95204, 181223,
    80143, 3457, 20842, 44258, 58025, 58043, 222488, 72221, 127802, 77638, 93974, 102327, 90087,
    194076, 108350, 211043, 65941, 72670, 94436, 90160, 131696, 198776, 2831, 2852, 57174, 34351,
    129253, 134262, 142907, 37441, 57273, 57297, 145443, 210693, 44734, 22020, 25500, 33716,
    226038, 44281, 140840, 154845, 22150, 150525, 184591, 87758, 86142, 12765, 93173, 136293,
    113334, 72829, 57627, 98873, 102667, 12884, 119155, 188819, 122254, 49405, 79932, 106813,
    219275, 92899, 125916, 125871, 110023, 2467, 252833, 34587, 279799, 223512, 96340, 238217,
    37769, 155654, 3384, 4075, 102281, 20721, 4126, 122278, 49614, 57011, 94419, 12387, 161837,
    89534, 96865, 21904, 227119, 145734, 142852, 156722, 46647, 93128, 132026, 93855, 56439,
    154820, 136160, 135563, 187662, 177357, 114538, 184487, 122568, 2954, 31971, 146725, 172717,
    103196, 275627, 213067, 133458, 38864, 201986, 115852, 86767, 146845, 215258, 249232, 170778,
    248346, 123815, 249286, 279975, 236932, 263350, 283083, 178405, 86844, 252102, 249353, 60749,
    270321, 146932, 213219, 236251, 290763, 171024, 208138, 143237, 236256, 264610, 216013,
    249379, 158342, 178622, 229278, 25923, 15171, 120227, 249414, 238162, 156034, 235354, 116338,
    210324, 218732, 120254, 23060, 147106, 208352, 185965, 232027, 241530, 251024, 213342, 275224,
    147210, 82030, 278436, 193023, 103935, 224668, 191784, 103939, 218749, 222744, 250049, 249516,
    150028, 279086, 251050, 82190, 113045, 104054, 253176, 260785, 224781, 15781, 271886, 241710,
    279809, 284136, 249525, 265821, 279678, 52243, 202496, 249564, 249574, 61796, 205684, 68030,
    16001, 282071, 252814, 213589, 116907]
private theorem eq27c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [249584, 147742, 249606, 252466, 247087, 192030, 256795, 193891, 150707, 6535, 165811, 104381,
    16231, 150728, 147785, 217621, 208782, 52532, 287688, 147846, 23213, 61963, 46314, 6806,
    104654, 158855, 6896, 40112, 247676, 147946, 104754, 74334, 131166, 217746, 224883, 190084,
    35014, 143689, 30163, 288462, 23357, 158940, 148058, 40271, 174343, 131210, 32450, 209048,
    42091, 246334, 211183, 264347, 245371, 249749, 7019, 32492, 209088, 213702, 211696, 284904,
    150330, 209129, 215452, 273048, 250980, 259444, 150083, 204356, 278761, 276753, 226898,
    117491, 248655, 241852, 52981, 199761, 222826, 163055, 289288, 175487, 17213, 279935, 280885,
    194341, 118983, 231188, 148529, 263630, 155317, 91966, 110820, 264487, 68515, 239787, 258184,
    228422, 40745, 288842, 163505, 222156, 291659, 266631, 166191, 27121, 226678, 98496, 95825,
    267342, 271770, 143951, 171378, 267774, 209740, 264944, 258444, 284303, 93748, 118236, 159745,
    268565]
private theorem eq27c450 : m27c0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1,
  0) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1, 0)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [18335, 42338, 27185, 35455, 68774, 128600, 108090, 35921, 24164, 41217, 47282, 7408, 35895,
    18424, 134933, 376, 7570, 83716, 176208, 43839, 24499, 85781, 36007, 18653, 68880, 47337,
    105868, 41245, 78777, 29687, 210838, 180281, 18866, 188208, 190384, 139993, 78732, 112806,
    225930, 94632, 189635, 18940, 118369, 48001, 19290, 111897, 26253, 100817, 79012, 69317,
    47924, 64931, 19354, 73603, 27564, 106081, 182979, 8931, 274471, 216041, 74920, 43655, 106208,
    140096, 48399, 7705, 206408, 101066, 1374, 100885, 135266, 88085, 128675, 126857, 8658,
    111990, 131453, 48150, 92566, 33622, 171440, 25053, 940, 70802, 144387, 223115, 1052, 132802,
    727, 232948, 172102, 187581, 169638, 49271, 216658, 990, 19672, 135217, 176494, 71136, 99728,
    48041, 1384, 194389, 32848, 74974, 180548, 77216, 193642, 160913, 255742, 109907, 106648,
    189421, 235279, 79807, 89212, 84698, 55796, 48844, 249148, 175902, 161879, 4219, 120087,
    65324, 34377, 102510, 266413, 166407, 58792, 144532, 13131, 144371, 46183, 193742, 42851,
    83949, 200281, 8459, 73591, 54588, 1417, 247504, 10709, 181580, 55222, 56594, 3132, 172684,
    3165, 260093, 135801, 72022, 112016, 109183, 120615, 20584, 188622, 44252, 37679, 37113,
    199943, 129123, 155530, 28188, 102724, 125926, 56327, 107891, 129021, 4056, 95183, 119376,
    212463, 4128, 77662, 197670, 58705, 95269, 184419, 160703, 114633, 106969, 214382, 58256,
    57228, 57319, 114510, 80168, 34252, 28251, 223525, 169872, 235559, 43174, 90328, 83908, 85199,
    136683, 38042, 37927, 131734, 90340, 88210, 214488, 57548, 22243, 149759, 192967, 14795,
    123900, 51492, 175705, 39171, 224293, 118870, 215844, 199148, 227590, 67773, 118924, 270033,
    213392, 88643, 275283, 78235, 281586, 224748, 6450, 286048, 130994, 198655, 227932, 293485,
    213644, 271927, 247248, 264764, 212151, 124945, 245287, 226977, 138787, 167499, 225028,
    121428, 151569, 257964, 288978, 53050, 203050, 241913, 236784, 105439, 107548, 33165, 289145,
    214095, 282957, 293497, 179842, 273524, 275985, 179915, 171343, 92156, 245749, 288635, 203553,
    68716, 118198, 83655, 286123, 41169, 159743, 149132, 105797]
private theorem eq28 : m27 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [63800, 20, 74, 81, 31151, 78713, 7294, 18539, 111227, 35476, 225936, 188250, 32871, 118351,
    169474, 144904, 176248, 180271, 182300, 35945, 47535, 135043, 142111, 24352, 88877, 8956,
    181067, 79149, 7871, 49022, 44129, 34717, 18442, 27292, 183189, 100871, 106550, 975, 27662,
    54943, 24746, 218868, 209858, 55294, 56626, 56064, 142547, 55706, 48713, 10298, 101603,
    140734, 106953, 172916, 134450, 140795, 20175, 4242, 61284, 272277, 236487, 250967, 167892,
    228521]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [63800, 20, 31151, 78713, 160549, 159826, 111878, 188244, 32871, 47535, 225936, 182419, 975,
    24352, 183189, 78924, 87414, 199838, 27387, 183013, 18442, 190160, 7871, 108111, 44129, 48863,
    151739, 106550, 189846, 27662, 101087, 150258, 209858, 55706, 48713, 140734, 134450, 229759,
    90272, 222503, 224443, 247568, 167411, 236487, 187254, 228521, 151425]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [63800, 20, 74, 81, 31151, 78713, 7294, 26174, 63951, 18539, 111227, 35476, 225936, 188250,
    118351, 169474, 176248, 88910, 24073, 182300, 42815, 106303, 199838, 135043, 205997, 142111,
    24352, 74676, 88877, 182419, 8956, 33311, 108111, 189816, 277917, 206012, 114048, 47368,
    27292, 100871, 70901, 7871, 8648, 101330, 218868, 56064, 55706, 44095, 10298, 37099, 20938,
    106953, 172916, 89643, 140795, 149299, 11627, 140913, 116209, 224443, 153250, 84372, 124232,
    236487, 288611, 83423, 167892, 228521]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 7, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [74, 7294, 26174, 63951, 176248, 111227, 237, 41321, 100498, 35476, 18539, 169474, 47368, 24352,
    88910, 24073, 63953, 182419, 113670, 47535, 189226, 34042, 199838, 151667, 206419, 44129,
    26205, 74676, 48863, 54020, 43924, 55706, 92603, 114048, 33698, 88022, 24966, 24551, 87414,
    8956, 54809, 76829, 85202, 41396, 975, 144274, 8648, 55490, 212368, 24746, 109575, 218868,
    212579, 44095, 144324, 33030, 25270, 197623, 151995, 88167, 173513, 127920, 20938, 106953,
    77273, 149299, 136671, 66983, 11627, 116209, 224443, 229078, 147422, 292686, 30740, 291101,
    83423, 17964, 228521]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 5, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [18335, 26138, 27185, 68774, 128600, 35921, 24164, 160549, 237, 134933, 7422, 189706, 24130,
    43839, 159826, 29649, 47339, 83722, 100498, 181469, 68880, 47368, 24352, 41321, 118316, 78777,
    29687, 18866, 107763, 180400, 139777, 100704, 189635, 225930, 71703, 19354, 151667, 27588,
    48150, 26253, 47535, 144274, 95962, 74676, 47924, 106081, 209816, 182979, 135184, 64698,
    68915, 111656, 43924, 48863, 1052, 975, 42851, 34411, 182419, 100891, 100547, 8290, 206600,
    220033, 77442, 48001, 199838, 54809, 223115, 69216, 48404, 76876, 163804, 27963, 135847,
    48713, 169638, 144456, 44252, 33030, 101647, 48844, 78502, 102566, 80691, 1374, 43961, 107785,
    78924, 27425, 54588, 32848, 1417, 160913, 55532, 172102, 101153, 3165, 106648, 27981, 187581,
    197518, 20020, 182465, 273424, 106691, 194938, 49271, 50010, 55796, 106791, 155530, 74552,
    102399, 260974, 4219, 34377, 102510, 266413, 166407, 161917, 66964, 11627, 84142, 184473,
    58504, 131453, 150258, 247504, 194848, 212368, 204640, 133756, 77474, 55222, 48469, 3122,
    142564, 20575, 164872, 79807, 55778, 69408, 33250, 9824, 129123, 88592, 129021, 233722,
    149606, 95183, 228612, 21749, 140704, 37824, 58705, 21841, 173513, 50832, 37323, 37336,
    162081, 136096, 3693, 58256, 57228, 3769, 215670, 57319, 187640, 229759, 220529, 85267,
    229773, 156748, 83904, 3849, 46183, 107033, 120461, 28904, 90386, 58826, 30098, 51492, 39171,
    15101, 213244, 230135, 60849, 208088, 215844, 247747, 208208, 46891, 180870, 247564, 217474,
    290814, 118924, 246896, 208370, 247833, 234449, 258316, 293485, 252176, 30740, 247225, 249973,
    138582, 138598, 212151, 138787, 167499, 202914, 287197, 121428, 209166, 222802, 151569,
    241913, 236779, 236815, 261867, 218082, 289145, 214095, 261911, 291937, 282957, 293497,
    273524, 187254, 169183, 289190, 159643, 203466, 286101, 228530, 68665, 149042, 286123, 159743]
private theorem eq33 : m27 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [63800, 20, 42338, 78711, 139873, 41217, 18424, 105893, 41245, 376, 35895, 142338, 135131,
    139993, 112806, 182859, 180281, 24011, 188244, 94632, 119912, 176208, 19290, 120491, 64931,
    48399, 139853, 87414, 140096, 74920, 18442, 19672, 101066, 19829, 70802, 94326, 132802,
    190160, 206408, 189417, 136615, 149299, 34252, 25442, 190384, 47914, 106208, 135217, 33622,
    171440, 71136, 940, 48349, 73591, 1384, 88085, 77216, 192772, 232948, 1682, 255742, 128742,
    111990, 72022, 211590, 144324, 37675, 37113, 184419, 206818, 4202, 114633, 214382, 120087,
    65324, 80168, 223525, 169872, 216658, 160081, 222503, 118870, 224443, 15424, 88629, 247859,
    264764, 124945, 225028, 236784, 293176, 288635, 151425, 83655, 105797]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [63951, 78711, 78666, 85506, 139873, 41217, 161, 41237, 105893, 30364, 24081, 96007, 88719,
    142338, 135131, 107695, 180281, 43990, 27671, 24011, 188244, 71516, 176222, 139853, 71620,
    206435, 106177, 76770, 48358, 113621, 183945, 120491, 206308, 47914, 87414, 94326, 189113,
    188208, 190384, 88022, 19672, 33565, 54829, 221998, 128675, 139961, 206408, 274494, 189353,
    98712, 192772, 55543, 128742, 9496, 111990, 79413, 189417, 211590, 154726, 50625, 30983,
    187712, 92670, 106126, 33622, 134228, 176494, 1022, 24394, 255742, 132795, 10105, 152390,
    106666, 142601, 37113, 249148, 87702, 96304, 169698, 211625, 129243, 93948, 175902, 37845,
    157068, 95269, 184419, 181550, 57074, 136124, 114462, 69963, 21958, 223525, 57446, 70136,
    57459, 26680, 136208, 44769, 140886, 237107, 118810, 218679, 280758, 250534, 279041, 141216,
    124159, 183527, 258130, 190052, 153313, 130992, 104454, 233115, 257855, 23266, 247859, 247875,
    219235, 224981, 52711, 243131, 113124, 236784, 278631, 187230, 252018, 141789]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [181188, 42338, 70629, 63951, 105868, 18424, 41217, 47282, 78666, 35895, 45769, 41245, 96007,
    83731, 259, 376, 139993, 63953, 210838, 180281, 105984, 79012, 24073, 78732, 35476, 111897,
    169474, 85781, 71620, 27671, 176222, 19290, 48399, 100817, 119912, 72022, 34042, 76770, 64931,
    113670, 74974, 189846, 8648, 232948, 189421, 211590, 55706, 33698, 57459, 142707, 188208,
    88022, 19672, 135217, 87414, 33622, 71136, 85202, 135266, 43939, 41396, 132802, 126857,
    180548, 77216, 193642, 172684, 111990, 79770, 235279, 212579, 142601, 188622, 102673, 249148,
    89839, 50625, 151995, 107891, 212463, 37845, 77662, 160703, 106953, 214382, 120087, 65324,
    34252, 28251, 223525, 169872, 66983, 222503, 280758, 250534, 224293, 141216, 224443, 130994,
    104454, 292686, 213644, 264764, 260915, 124945, 236784, 17773, 179915, 159623, 245749, 258087]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 3, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [181188, 70629, 63951, 78711, 41217, 78666, 41245, 30364, 139873, 85506, 45769, 64221, 100461,
    96007, 83731, 64086, 376, 63953, 142338, 24073, 85781, 27671, 24011, 169474, 88719, 43990,
    71620, 139853, 235513, 19455, 79012, 76770, 48358, 183690, 43679, 255987, 100817, 255511,
    8648, 189353, 34042, 33565, 54829, 74974, 139961, 206435, 274494, 189421, 2371, 228888, 3625,
    30991, 142707, 47914, 64744, 92670, 135217, 106126, 87414, 33622, 171440, 1290, 24394, 65433,
    188749, 55543, 134372, 176747, 128742, 56633, 79770, 215109, 211590, 212579, 55706, 142601,
    9743, 144324, 249148, 75164, 151995, 211433, 169698, 183255, 211625, 90051, 37845, 114633,
    114462, 93101, 89641, 120087, 129440, 169872, 70136, 57459, 26680, 136208, 25610, 44769,
    118810, 280758, 250534, 266249, 224293, 265174, 224443, 153313, 67931, 104454, 292686, 252764,
    23266, 219235, 182736, 236798, 17773, 252018]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 1, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [18335, 181188, 7294, 74, 42338, 26174, 68774, 237, 63951, 7408, 64140, 35895, 47282, 70629,
    18424, 43839, 105868, 35921, 35476, 24073, 47368, 47337, 142111, 85781, 376, 33518, 63953,
    41245, 71524, 83731, 189635, 41321, 169463, 169474, 78732, 100817, 100498, 259, 19244, 79012,
    216041, 73603, 111227, 54084, 113670, 215717, 126857, 35625, 98707, 64698, 189816, 108217,
    43655, 199838, 33311, 225930, 151667, 43924, 107763, 88910, 106303, 69200, 182419, 200281,
    1384, 88085, 189846, 111675, 87414, 84986, 171440, 25053, 99728, 940, 43939, 19290, 48399,
    9141, 49942, 55706, 44095, 9306, 112939, 206012, 169638, 114048, 34042, 1374, 48150, 24966,
    47924, 85202, 32848, 7705, 160913, 10709, 172684, 56035, 189421, 77489, 135801, 128863,
    195515, 89212, 33698, 21536, 102747, 277150, 127920, 65324, 77273, 266413, 206943, 96949,
    216658, 160081, 142707, 11627, 135217, 24551, 8956, 8459, 135266, 132802, 8648, 151757, 55490,
    24746, 65536, 101153, 211036, 215645, 211590, 235279, 74735, 212579, 55725, 48762, 194942,
    44252, 37679, 56786, 89839, 197623, 169803, 181731, 151995, 88167, 56327, 12105, 107891,
    99057, 11279, 212463, 72529, 21767, 4128, 77662, 237986, 197670, 58705, 4157, 160703, 37323,
    162081, 201067, 25399, 106953, 57144, 99767, 93093, 31730, 161879, 44669, 69923, 57228,
    120087, 102474, 3769, 71260, 28251, 167969, 136671, 187735, 90328, 14795, 158124, 29081,
    123900, 280758, 267234, 103433, 282285, 244216, 213244, 227590, 67773, 15367, 190052, 276223,
    84372, 242603, 292642, 186267, 250111, 292686, 227932, 227983, 61932, 134415, 265126, 239416,
    147955, 16631, 247880, 264764, 124945, 33457, 82991, 251812, 194631, 153986, 91526, 251834,
    274009, 174762, 289145, 83423, 17773, 169183, 179915, 17964, 242775, 253713, 225269, 171343,
    203464, 203480, 265499, 141653, 245749, 258087, 35287, 228521]
private theorem eq38 : m27 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [128600, 35455, 27185, 24499, 203654, 176208, 7570, 94632, 36007, 88877, 8931, 274471, 180247,
    18653, 53827, 27292, 18866, 68860, 1213, 43997, 135043, 188216, 27223, 70901, 139993, 134418,
    108111, 204544, 92603, 30970, 20938, 24951, 100871, 34127, 48001, 106124, 100952, 48242,
    48041, 1044, 74920, 192796, 174880, 55222, 101330, 187581, 20584, 34334, 55796, 95183, 133696,
    89571, 164234, 247723, 258137, 78235, 229078, 293485, 236487, 212151, 198087, 205305, 288611]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 7, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [26138, 128600, 27185, 18866, 176208, 7570, 94632, 36007, 8931, 180247, 105984, 95962, 27588,
    24164, 113708, 71620, 139993, 119912, 27671, 188208, 27223, 134418, 182979, 187581, 92597,
    55796, 48001, 54809, 27425, 48041, 223115, 1044, 41396, 74920, 48404, 55222, 3165, 135847,
    33030, 25270, 155530, 200726, 95183, 173513, 50832, 238580, 149710, 164234, 114510, 141216,
    130994, 293485, 284805, 30740, 212151, 241913, 236784, 293497]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 5, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [129, 35455, 64116, 24499, 100464, 203654, 85513, 27223, 24206, 88877, 94632, 8931, 95956,
    180247, 120547, 53827, 1213, 113708, 71620, 139993, 77263, 188208, 70901, 30534, 135147,
    134418, 135043, 160613, 204544, 142486, 34334, 109044, 28011, 30970, 238580, 247723, 24951,
    33862, 106314, 34127, 106124, 24619, 31395, 76829, 192796, 101330, 127562, 172658, 109661,
    187581, 212342, 33030, 21572, 96271, 92705, 79891, 95183, 95269, 58203, 3721, 184349, 86503,
    27014, 15002, 141216, 258137, 6604, 164774, 133563, 198087, 289192, 84566]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 7, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [30240, 129, 27185, 64116, 100464, 18866, 216528, 78666, 180247, 24206, 43679, 64086, 68860,
    8931, 27588, 94745, 100461, 88024, 7769, 95956, 113708, 71620, 215093, 205342, 31395, 127191,
    135147, 27671, 128079, 149207, 183690, 8696, 86503, 53827, 24951, 1213, 106124, 54809, 76829,
    1676, 127562, 3165, 21390, 142552, 135847, 212342, 33030, 21572, 200726, 96271, 233722,
    215497, 30970, 10431, 238580, 58203, 10490, 27014, 141216, 146997, 258137, 284805, 30740,
    260915]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 5, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [181188, 78332, 27185, 68774, 26174, 63951, 237, 78666, 24164, 7422, 70629, 45769, 24073, 35921,
    47337, 159826, 96007, 47368, 376, 100498, 100464, 18866, 64086, 100481, 41245, 107763, 41321,
    24352, 83731, 100461, 169474, 63953, 31198, 78732, 259, 100704, 100817, 27671, 127535, 27588,
    79012, 71620, 151667, 174871, 183690, 33518, 204512, 85781, 43679, 31395, 88831, 78870,
    126857, 534, 73603, 54084, 43924, 95962, 88024, 43655, 274494, 189149, 48150, 19375, 54809,
    76770, 64551, 8648, 92670, 26449, 182429, 87414, 199838, 171440, 27425, 111656, 113708,
    113670, 183898, 114048, 49271, 990, 64744, 48863, 135217, 8956, 33622, 1290, 85202, 32848,
    7705, 190731, 172684, 55628, 79770, 9110, 9141, 9306, 183013, 212342, 102673, 182876, 50010,
    20178, 131452, 34042, 135256, 78924, 54829, 24647, 203771, 132802, 88085, 180548, 194848,
    55532, 176747, 3132, 106648, 189421, 163804, 55706, 135847, 9743, 188594, 48762, 106691,
    106744, 55778, 106791, 102747, 86247, 222457, 30471, 44477, 86279, 21749, 237990, 3625,
    149662, 74552, 162081, 177319, 266413, 74238, 57459, 25610, 83904, 11627, 88910, 34411,
    107785, 109129, 76829, 41396, 247504, 212368, 160913, 109575, 77484, 101153, 136375, 3165,
    56633, 215109, 101477, 211590, 212579, 164872, 142601, 188622, 20020, 194938, 33698, 33030,
    223165, 112953, 184302, 155530, 249148, 126888, 156716, 87694, 84784, 197623, 96271, 151995,
    107891, 233722, 102127, 34573, 50682, 190770, 128104, 210664, 44492, 80390, 28233, 87200,
    152107, 173177, 247394, 183255, 211625, 212463, 72529, 96837, 21841, 173513, 173433, 160703,
    136605, 238580, 58203, 136100, 106953, 129069, 44669, 114685, 120087, 102474, 71260, 114510,
    28251, 169872, 166407, 235559, 220529, 136671, 126729, 161917, 66964, 31776, 66983, 84103,
    142734, 118696, 146794, 75720, 271587, 210195, 236067, 262996, 215302, 123874, 280758, 250534,
    103433, 266249, 224293, 213244, 284242, 141216, 208208, 255923, 208255, 74771, 224443, 39437,
    260474, 190052, 23075, 67931, 104138, 82268, 250111, 292686, 227932, 252764, 134415, 30740,
    213644, 210432, 147955, 75956, 23260, 23266, 168122, 260915, 151318, 289096, 261764, 174540,
    266576, 209251, 29472, 281460, 35212, 217948, 154177, 293268, 125510, 289129, 274009, 125571,
    225262, 17773, 282957, 159643, 242771, 225275, 244473, 255457, 265499, 23729, 245749, 258087]
private theorem eq43 : m27 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 1, -4) (1, 1, 0) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [18335, 42338, 26138, 18424, 41217, 134933, 128600, 83716, 105868, 43839, 35895, 71524, 47282,
    35476, 111897, 105984, 71703, 189635, 35625, 106303, 47924, 98707, 64698, 64377, 68915, 84986,
    48041, 43939, 225930, 199277, 182979, 189846, 55796, 109230, 201067, 164234, 1374, 24551,
    48001, 99728, 1384, 232948, 72022, 142552, 49942, 37675, 48844, 200726, 242346, 211433, 95183,
    11279, 77662, 58705, 11365, 21898, 260974, 149710, 57228, 215670, 65324, 77273, 167969,
    156748, 142707, 158124, 123900, 14990, 227983, 61932, 284805, 230885, 264764, 219235, 212151,
    288978, 289145, 179915, 289192]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 3, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 24 m44 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [18335, 30240, 41217, 134933, 26138, 43839, 128600, 7323, 154, 24130, 7769, 71703, 189353,
    88719, 64221, 43990, 7718, 189846, 68915, 53985, 47924, 33642, 139961, 19455, 233711, 212474,
    4219, 164234, 136208, 70722, 100916, 24551, 106126, 64769, 24394, 109877, 199277, 72155,
    128742, 142552, 27963, 37001, 56206, 107835, 248016, 101647, 75164, 242346, 211433, 58705,
    11365, 21898, 149710, 93108, 215670, 129440, 12528, 31962, 75259, 172773, 26680, 142707,
    158124, 123900, 39119, 15101, 215844, 247747, 247564, 275822, 138558, 219235, 251781, 236779,
    261911, 218149, 255715, 291937, 286101]
private theorem eq45 : m43 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 1, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [7294, 30240, 42338, 35895, 64116, 43839, 129, 70666, 35476, 47282, 106006, 105868, 94745, 154,
    53909, 216528, 205342, 71524, 7769, 164356, 180247, 215093, 8520, 98707, 64698, 204544,
    189635, 47924, 1384, 33311, 64351, 100616, 88815, 8772, 200055, 24951, 24551, 54565, 127191,
    33642, 225930, 189846, 149207, 21536, 181426, 53985, 106303, 1374, 69200, 84986, 134228,
    46845, 199277, 75029, 55490, 36692, 74735, 142552, 89212, 112939, 200726, 211433, 215513,
    10490, 65324, 86503, 142707, 263856, 167043, 158124, 123900, 282285, 14990, 146997, 258137,
    213496, 219233, 288978, 117675, 179915]
private theorem eq46 : m43 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 3, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [18335, 30240, 129, 47387, 70666, 26138, 105868, 64116, 7323, 74024, 154, 47282, 41279, 205342,
    216528, 7769, 127011, 71524, 33189, 71703, 30287, 88719, 68915, 43990, 7718, 225930, 8520,
    98707, 36322, 53985, 48228, 127191, 139961, 189846, 43858, 64377, 33642, 199277, 19455,
    204544, 37001, 75115, 46034, 248016, 21536, 136208, 100916, 1215, 106126, 84986, 24394, 46845,
    233711, 72155, 26620, 206688, 36692, 142552, 56206, 106255, 200726, 242346, 211433, 212474,
    21898, 10490, 75259, 215844, 261547, 213496, 104867, 219235, 203389, 209532]
private theorem eq47 : m43 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 1, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [18335, 26138, 76163, 27185, 18472, 26182, 109090, 85506, 42402, 78666, 70629, 100498, 88719,
    41237, 189706, 24352, 33518, 107763, 105913, 24517, 76488, 24130, 30364, 95962, 100431, 76467,
    63979, 74676, 31155, 18580, 96007, 78363, 18866, 68915, 119874, 71620, 7718, 255511, 166093,
    139961, 77148, 100916, 48863, 83945, 43990, 69216, 85656, 127011, 100704, 54049, 29835, 1290,
    48358, 65433, 183816, 127030, 175450, 94702, 252831, 47027, 151461, 19183, 32848, 76208,
    180363, 71703, 159840, 8842, 144113, 169202, 24350, 64964, 140411, 71658, 107785, 182429,
    106126, 113708, 221998, 206435, 8658, 135260, 31520, 31549, 149207, 220033, 27588, 33622,
    109129, 33531, 1451, 274494, 189353, 34411, 43970, 27425, 24394, 111656, 225650, 216162,
    145012, 132583, 20331, 155329, 136326, 30889, 55895, 235260, 55671, 132964, 135541, 10202,
    20575, 122061, 203745, 20020, 248016, 9824, 71946, 83797, 19789, 140122, 144134, 94776,
    169100, 1580, 42449, 10648, 36589, 248009, 21248, 231019, 27894, 20398, 74176, 108231, 214909,
    210916, 25152, 171458, 195230, 211590, 34182, 119734, 19972, 188637, 211610, 209874, 3269,
    135847, 32992, 142601, 83846, 189776, 49210, 200596, 9306, 266676, 194938, 10868, 33030,
    246459, 169698, 99057, 211625, 150779, 21841, 102854, 11365, 21898, 31721, 46135, 3693,
    108360, 198776, 26878, 145430, 142907, 11456, 180638, 69945, 114699, 30991, 145451, 20976,
    57459, 136208, 44769, 227153, 140865, 102591, 11673, 13131, 122568, 22269, 31579, 211833,
    180436, 72354, 2053, 184135, 133227, 55129, 149267, 211393, 211355, 149373, 122034, 36895,
    194848, 189382, 77474, 190894, 136375, 9496, 206690, 79770, 9556, 152390, 20487, 109531,
    109183, 56125, 2371, 163804, 128870, 35528, 66434, 206630, 56763, 106791, 89257, 75164,
    122254, 211916, 242346, 2650, 37246, 49593, 228612, 46083, 129243, 80141, 90032, 145710,
    21749, 232960, 161837, 11313, 50832, 46111, 181550, 102354, 108350, 37336, 72631, 216111,
    149521, 34351, 134260, 163947, 215670, 236918, 89725, 201074, 140804, 136160, 31962, 140344,
    249889, 247712, 164258, 187712, 31776, 22035, 58410, 26680, 152139, 3799, 84142, 102566,
    80691, 187669, 120461, 42486, 95395, 98873, 225422, 36834, 135393, 113896, 220477, 233711,
    77241, 160913, 133756, 209856, 215109, 9091, 66392, 9110, 101233, 9636, 150443, 50035, 49321,
    237250, 126888, 156716, 84784, 10983, 96271, 79924, 106813, 233722, 20713, 102127, 129159,
    145190, 12286, 49614, 250188, 215176, 107919, 77646, 37845, 215035, 72575, 229732, 237990,
    57042, 96540, 229842, 212495, 250202, 110107, 3734, 57297, 66907, 136628, 114510, 141969,
    66046, 210047, 70136, 44764, 93137, 11706, 11743, 136293, 94502, 49743, 75065, 108523, 140540,
    9078, 194267, 92927, 31877, 25322, 173513, 228601, 129069, 56439, 66964, 58504, 122728,
    248095, 13155, 223592, 190922, 291501, 233864, 157110, 226696, 115097, 166591, 145997, 177656,
    77870, 250267, 277253, 169011, 59287, 73843, 136925, 214934, 273169, 211104, 170406, 212876,
    191250, 201418, 137008, 162367, 97420, 44961, 137082, 262416, 157427, 177785, 76645, 184917,
    278100, 257486, 133376, 95479, 210956, 204839, 272088, 97513, 129820, 157533, 146294, 269863,
    290676, 260008, 45009, 97596, 173700, 205519, 67408, 173715, 78576, 137401, 288254, 293518,
    276898, 288376, 272122, 123399, 166927, 84253, 260336, 292992, 243084, 241265, 32120, 293534,
    231357, 38725, 91281, 132203, 270718, 250504, 164675, 207728, 130073, 189720, 39050]
private theorem eq48c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [103344, 130394, 258471, 118810, 86861, 221070, 257608, 236147, 250534, 236196, 141188, 243586,
    279041, 27031, 73133, 5790, 208088, 171040, 141216, 208136, 215844, 214985, 216081, 175973,
    250568, 231934, 278715, 208208, 120227, 289693, 275161, 143253, 143272, 208255, 180870,
    235352, 183527, 127129, 228956, 130732, 175992, 142063, 103759, 103773, 51688, 147146, 51772,
    248492, 5994, 241530, 185968, 292281, 270033, 143423, 249027, 250576, 282667, 15571, 165735,
    226313, 247487, 67931, 250601, 147398, 250620, 234449, 247372, 249606, 264200, 256795, 208703,
    230392, 257042, 124698, 217623, 208812, 108831, 293485, 131059, 147846, 117038, 205573,
    250735, 246497, 292459, 250771, 104654, 127414, 40112, 147931, 62068, 250794, 293400, 23260,
    217746, 233115, 138558, 16631, 23266, 247859, 23294, 23323, 219235, 270784, 62369, 209048,
    43390, 289889, 104999, 256360, 261680, 138787, 70461, 248579, 250810, 7046, 23416, 254558,
    211696, 150330, 7180, 121418, 239730, 127445, 7251, 139018, 105110, 125105, 91403, 251789,
    209166, 248623, 222802, 250847, 261752, 182736, 264107, 209212, 148392, 174579, 213955,
    163176, 163188, 289624, 174629, 175655, 32625, 159386, 163218, 167776, 105321, 161224, 63135,
    216340, 279291, 218002, 45356, 91889, 40634, 250892, 218855, 236815, 161263, 23567, 148760,
    250905, 117930, 125571, 203389, 274603, 164161, 159556, 290955, 182834, 42216, 42252, 252018,
    292184, 274349, 261952, 179924, 282963, 219778, 92162, 245745, 92219, 187326, 286101, 280209,
    225335, 139480, 183597, 149042, 273300, 258444, 23820, 18169, 53668, 41137, 288082, 284303,
    286123, 276128, 141789, 139650]
private theorem eq48c450 : m48c0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1,
  0) c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1, 0)
  (c48c0 ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [33855, 180205, 43518, 210828, 68774, 7323, 128600, 78711, 35921, 111878, 47368, 134933, 24164,
    237, 159826, 18798, 212317, 139873, 43839, 29649, 29683, 74075, 27323, 100461, 107695, 64221,
    43127, 18843, 47593, 27671, 7785, 43068, 108136, 144274, 100547, 188244, 78777, 7797, 36158,
    31365, 678, 182979, 139853, 113621, 119249, 43924, 225955, 135184, 106177, 47668, 183690,
    18763, 92670, 54829, 47920, 76770, 151667, 109136, 189113, 36314, 183718, 20243, 1417, 85697,
    720, 216079, 77425, 1374, 19518, 70970, 20301, 132795, 140615, 189417, 70722, 19061, 134228,
    93819, 27834, 106587, 161536, 79413, 154726, 160909, 188764, 48713, 113869, 33250, 112331,
    90164, 25610, 28868, 47914, 48150, 54698, 33565, 1022, 26553, 180462, 100891, 109877, 26465,
    100988, 83777, 101005, 144416, 11867, 247504, 189931, 149381, 76876, 3165, 145080, 41472,
    140629, 28391, 10254, 9277, 106691, 180568, 223165, 101654, 155530, 65745, 211433, 132670,
    110023, 96304, 109221, 80094, 168392, 190842, 109564, 58743, 69963, 75381, 210693, 34377,
    140822, 3853, 99222, 107033, 31971, 132958, 54809, 55156, 212368, 101957, 55532, 55543,
    128742, 9294, 71079, 231422, 273424, 92680, 43242, 101647, 50023, 162014, 76359, 28188,
    206872, 119155, 145620, 125871, 89994, 95204, 140704, 93948, 122167, 96837, 58043, 229535,
    157068, 102346, 58705, 243188, 96554, 94436, 114462, 129253, 114483, 132026, 102871, 72706,
    187640, 135563, 220529, 44281, 121572, 11613, 142237, 84103, 131734, 58799, 46680, 108381,
    155583, 233240, 255533, 30098, 14851, 170984, 15101, 143237, 158342, 195269, 124159, 258130,
    153313, 265728, 248477, 246896, 251024, 191784, 116559, 51945, 250049, 162697, 255192, 107357,
    39961, 162942, 111058, 6896, 256825, 226668, 212151, 42091, 131277, 245371, 32478, 107413,
    241831, 256878, 40469, 228251, 97919, 203023, 206235, 148327, 262748, 236779, 275972, 32702,
    148803, 261911, 277594, 192505, 159549, 255715, 17721, 98485, 27121, 226678, 282344, 143951,
    171378, 259620, 53576, 168926]
private theorem eq49 : m48 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [78304, 18340, 87168, 23933, 23983, 47339, 204256, 30266, 35416, 24089, 188208, 105893, 24011,
    108069, 176222, 142338, 78683, 63863, 206365, 71516, 120491, 64079, 154551, 151492, 183947,
    206308, 26253, 106081, 180281, 42851, 98712, 18442, 181442, 30299, 131453, 19672, 7661, 48160,
    223115, 203720, 77132, 8799, 64698, 192774, 111130, 33669, 210643, 206600, 164872, 50010,
    214337, 48844, 74460, 72510, 22150, 41612, 8163, 1052, 89009, 48404, 55796, 44252, 188780,
    95183, 58025, 93034, 194076, 4202, 2765, 65941, 136124, 69979, 57446, 94480, 185584, 158218,
    272900, 25923, 213342, 147210, 247087, 130992, 283681, 247225, 167402, 169068, 271335, 167499,
    248655, 241913, 113124, 236798, 98461, 187230, 273524]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [181188, 87168, 18340, 47265, 105829, 154, 203643, 24089, 24206, 108069, 264, 26269, 23983,
    71516, 150240, 18442, 43679, 154551, 35589, 63863, 47016, 64199, 180281, 98712, 120491,
    206308, 19672, 194357, 69125, 189438, 70884, 211888, 48168, 89151, 25009, 183947, 135034,
    8799, 111130, 206600, 106431, 56277, 177438, 102437, 73731, 142130, 27310, 92615, 1052, 74974,
    77132, 160646, 111960, 3071, 192774, 184245, 49856, 161522, 211261, 21349, 36692, 9729, 30005,
    92834, 20846, 261048, 93034, 96852, 3625, 90097, 2765, 260974, 90184, 192845, 206841, 156748,
    80569, 158124, 111046, 25923, 232109, 227760, 169068, 190085, 248655, 251850, 250966, 236798,
    98461, 280723, 187230, 154319]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [181188, 30240, 78304, 204256, 63951, 47339, 23933, 154, 35416, 83731, 108069, 24073, 64086,
    30266, 142338, 78683, 376, 151492, 53985, 64921, 199277, 203720, 77132, 119063, 194371,
    181442, 43679, 203771, 210643, 49183, 50010, 214337, 260974, 7661, 34042, 89151, 135217,
    64769, 1233, 41396, 74974, 100817, 156672, 188721, 26742, 206854, 3122, 113829, 56633, 161522,
    111707, 33669, 3259, 197518, 164872, 9743, 188594, 144324, 55796, 249148, 87694, 74460, 72510,
    177438, 20846, 58025, 93034, 136834, 136538, 3625, 65941, 93128, 4219, 89641, 120087, 69979,
    129440, 226640, 156748, 83904, 158124, 266941, 158218, 224293, 213244, 284242, 25923, 277968,
    224443, 190084, 202860, 248655, 251854, 174542, 250966, 214127, 17773, 282957, 187230]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, -1, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [181188, 30240, 18340, 78304, 204256, 63951, 105829, 154, 24206, 26269, 64086, 78683, 203643,
    74082, 151492, 64199, 18442, 30266, 48228, 154551, 199277, 26409, 24679, 64521, 43679, 211888,
    194357, 119900, 376, 26362, 33642, 69125, 77132, 8799, 200363, 98712, 28357, 184245, 111130,
    48630, 106431, 50010, 21965, 12528, 215470, 89151, 64769, 1233, 41396, 41629, 74974, 64950,
    100817, 135034, 111960, 156672, 9456, 206854, 49819, 49856, 113829, 56633, 161522, 101011,
    156640, 56101, 223442, 197518, 9729, 92834, 56277, 242084, 177438, 135976, 10327, 20846,
    58025, 161720, 136538, 3625, 89641, 102437, 69987, 44290, 226640, 233746, 83904, 123840,
    185584, 158218, 272900, 213244, 232109, 186149, 73279, 104807, 169068, 160520, 250966, 218118,
    98461, 280723, 253704, 187230]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, -3, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [181188, 63845, 68762, 30240, 43518, 23870, 18340, 210828, 31140, 7323, 78711, 111878, 264,
    29616, 107695, 105829, 154, 77042, 26269, 70712, 85528, 43052, 78777, 24206, 105, 24089,
    29683, 27327, 18442, 64199, 30348, 74024, 203643, 24164, 84623, 88024, 139873, 64221, 159826,
    47638, 188554, 100237, 88785, 154551, 120491, 353, 199977, 43800, 139853, 20243, 28312,
    211888, 25009, 24679, 54978, 24264, 98712, 70722, 77425, 92670, 48228, 1022, 20301, 194357,
    85697, 70832, 135184, 8799, 189113, 47914, 73731, 19518, 27834, 89151, 33565, 134228, 26728,
    92615, 190254, 19281, 203684, 720, 19486, 231503, 21965, 142130, 19681, 48168, 112131, 109877,
    26362, 211365, 41396, 33642, 69125, 96139, 3000, 156672, 101110, 135748, 28357, 184245,
    111130, 211261, 141890, 145080, 223442, 71060, 173378, 215655, 144994, 216635, 154726, 168960,
    160909, 106431, 42528, 48715, 205234, 110023, 80094, 80479, 89994, 4075, 20846, 93948, 122167,
    26840, 3625, 220133, 90146, 102448, 69987, 75381, 233670, 135563, 90237, 206841, 54809,
    106326, 93817, 183756, 100891, 29757, 43938, 26465, 44116, 131830, 65057, 55824, 32836,
    235520, 176619, 175511, 195554, 247984, 57667, 133821, 111960, 55156, 3071, 1676, 65195,
    189931, 250956, 156640, 35636, 36692, 10254, 9729, 9277, 273424, 9752, 235568, 33250, 109962,
    92834, 50599, 56277, 119159, 110015, 114325, 177438, 80481, 90006, 210004, 258509, 4124,
    72534, 101788, 161720, 183030, 136538, 96852, 90097, 30507, 114462, 90182, 235609, 114483,
    114685, 25416, 192845, 69963, 129440, 11505, 20164, 127621, 28855, 44290, 189916, 22097,
    132050, 248108, 97134, 223732, 205445, 234124, 220082, 59577, 38637, 224029, 143154, 123840,
    255533, 236090, 264238, 119802, 107977, 156531, 23015, 124159, 265414, 258130, 232109, 227760,
    73279, 237151, 288673, 68117, 208890, 104807, 234633, 169068, 190085, 186626, 52923, 159154,
    97919, 105180, 203023, 141557, 245483, 35242, 243979, 214045, 236779, 250966, 40715, 32702,
    218118, 255715, 262667]
private theorem eq54 : m48 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [33855, 68774, 87168, 128600, 47265, 23983, 70601, 134933, 71516, 150240, 18843, 29649, 237,
    47593, 199277, 36314, 47016, 119257, 106177, 206308, 376, 106520, 32924, 118352, 27871,
    189438, 132670, 112331, 70884, 19672, 70784, 48143, 19061, 27310, 96024, 26553, 47920, 55907,
    111972, 101654, 211433, 50829, 132678, 37311, 211475, 30098, 237120, 172340, 111046, 203090,
    17363, 192505]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [68774, 47435, 70601, 204, 47265, 170, 24096, 150240, 71516, 31454, 33857, 69629, 64633, 199267,
    139918, 7658, 34028, 47016, 7564, 106520, 106177, 141946, 222471, 41612, 70884, 19672, 27350,
    32924, 161298, 214281, 261019, 86165, 48560, 189438, 211475, 47387, 70784, 48143, 26343,
    27310, 96024, 79146, 77131, 30433, 27871, 198996, 2085, 72155, 55907, 128628, 56016, 79452,
    101520, 9250, 20106, 49309, 79837, 72417, 10308, 120040, 37267, 93834, 50829, 127802, 132678,
    161872, 57186, 66849, 83880, 149341, 102520, 284648, 248137, 191031, 235769, 59317, 166738,
    93433, 255911, 30098, 237120, 172340, 111046, 208259, 15914, 153838, 198389, 209395, 209428]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [33855, 12, 68774, 170, 237, 47368, 47593, 199277, 18843, 30433, 29649, 119257, 36158, 225955,
    69629, 31395, 261019, 86165, 184286, 64086, 43679, 135280, 27350, 19061, 1215, 27310, 1233,
    132802, 11867, 161522, 161538, 48630, 11089, 135976, 210693, 220529, 118821, 283762, 160231,
    269437]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, -5, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [12, 71530, 70601, 180237, 42364, 170, 24096, 47435, 237, 18843, 47265, 47368, 193383, 199277,
    134351, 150240, 1215, 64633, 30421, 69629, 119257, 36158, 27600, 161298, 225955, 261019,
    77131, 30433, 86165, 176697, 42852, 70884, 135280, 27350, 106520, 48143, 26343, 19061, 27310,
    96024, 31395, 132802, 182524, 135464, 128789, 128628, 48630, 72425, 211433, 11089, 135976,
    127802, 132678, 177467, 189989, 149341, 102520, 235769, 59317, 166738, 67431, 14137, 158218,
    172340, 269437, 265441, 155233]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, -7, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [33855, 181188, 180205, 30240, 68774, 78304, 7323, 7507, 204256, 63951, 41279, 41321, 105829,
    154, 78683, 24164, 18798, 24073, 376, 134933, 53792, 74024, 83731, 35921, 74075, 27323, 47368,
    64086, 18843, 47387, 159826, 30266, 100461, 88024, 43679, 7769, 47593, 199277, 151492, 27751,
    183690, 128674, 36158, 237, 73603, 31365, 678, 53985, 18763, 119257, 225955, 113158, 36306,
    204544, 203720, 8520, 183726, 144270, 189149, 70970, 19281, 151667, 85697, 131452, 31395,
    1233, 33642, 92670, 48228, 64769, 54829, 203771, 76770, 64921, 42511, 100817, 190731, 55971,
    21349, 161538, 140615, 49183, 50010, 20178, 64744, 87414, 134228, 89009, 20301, 64950, 101005,
    206854, 28357, 20459, 55990, 56633, 184286, 48630, 222419, 37001, 273424, 106691, 112040,
    113869, 144324, 164310, 112294, 212474, 112331, 37439, 219836, 34356, 183638, 57273, 210693,
    12528, 154820, 30052, 195540, 25610, 83904, 215470, 48150, 19061, 25001, 89151, 54698, 135217,
    885, 180462, 100960, 190261, 41396, 26465, 113670, 83777, 74974, 180548, 11867, 156672,
    247504, 26742, 212368, 1676, 55532, 109575, 55543, 19942, 194244, 3144, 128742, 3165, 9141,
    56101, 212579, 206601, 28391, 197518, 160909, 9729, 188622, 71079, 188594, 92680, 102673,
    180568, 48801, 43242, 189237, 112953, 87694, 125871, 95041, 177438, 135976, 10327, 20846,
    122167, 58025, 161815, 183030, 3625, 136605, 211043, 94436, 109564, 11441, 132026, 44669,
    160001, 93855, 89641, 173454, 129440, 109817, 33716, 220529, 25560, 226640, 121572, 66981,
    123840, 236932, 255533, 283083, 14851, 158218, 51578, 283762, 224293, 160231, 111767, 213244,
    284242, 171024, 143237, 243646, 229278, 130637, 236337, 167155, 277968, 224443, 126212, 39437,
    104071, 252764, 232356, 75956, 251084, 206178, 168122, 23357, 204356, 248655, 203097, 187087,
    250966, 68515, 148803, 218149, 277594, 255715, 225242, 280723, 17773, 282957, 159643, 258087]
private theorem eq59 : m48 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, -1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [12, 128600, 210828, 23933, 108069, 181469, 43839, 29683, 7785, 181450, 64221, 174871, 135184,
    64199, 139853, 34068, 203695, 77132, 8648, 70722, 78910, 33565, 1022, 26553, 27834, 100547,
    188721, 183378, 176747, 76876, 101153, 249148, 173433, 160703, 34377, 30098, 118821, 15101,
    247747, 124159, 175253, 261547, 251050, 6896, 208890]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, -1, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [12, 210828, 18340, 43518, 23870, 18452, 170, 85528, 216528, 68860, 29683, 64221, 43052, 26269,
    24206, 19518, 139853, 64199, 42852, 69629, 1022, 27834, 132802, 194357, 135184, 8648, 184245,
    49856, 231503, 29649, 70722, 78910, 7661, 27350, 1215, 33565, 54809, 106154, 26362, 111960,
    189931, 111130, 56277, 161720, 58705, 102437, 34377, 28251, 123926, 118821, 247747, 5882,
    258130, 278427, 6896, 62269]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, -3, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [12, 26174, 205342, 143, 170, 23870, 23933, 108069, 7422, 216528, 126857, 259, 71524, 33189,
    26269, 26362, 8386, 43655, 990, 34068, 8648, 207045, 42852, 1215, 54809, 85202, 106154, 64633,
    132802, 194357, 111952, 188721, 183378, 66361, 188797, 176747, 3132, 142552, 249148, 84813,
    145311, 212463, 11301, 173433, 114685, 57256, 28251, 261547, 190052, 134146, 6896, 62269]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, -1, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [12, 210828, 29616, 205342, 143, 43518, 23870, 18452, 170, 108069, 85528, 71524, 216528, 68860,
    29683, 121821, 42364, 24206, 139853, 26362, 194357, 135184, 8648, 184245, 33189, 70722, 42852,
    1215, 88563, 33565, 54801, 106154, 47940, 69125, 111960, 183378, 66361, 188797, 176747,
    111130, 142552, 72544, 161720, 114685, 28251, 12654, 261547, 62269]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, -3, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [33855, 12, 181188, 30240, 23870, 43518, 210828, 18340, 42364, 18452, 29616, 7323, 105829, 154,
    24073, 170, 64199, 74024, 24206, 64221, 29683, 43052, 47368, 237, 85528, 74075, 107695, 71530,
    27323, 27328, 194005, 36158, 199277, 225955, 120491, 74898, 336, 119257, 229700, 68860, 18763,
    69629, 85711, 18843, 131452, 92670, 1022, 194357, 69125, 135184, 70722, 189149, 42852, 27350,
    134228, 2171, 21349, 88024, 77425, 19061, 48228, 54698, 1215, 54801, 54829, 31395, 86165,
    156672, 28357, 184245, 113351, 111130, 161538, 9571, 184286, 56101, 48630, 231503, 90237,
    47914, 135280, 215470, 25001, 112131, 135217, 33565, 64769, 93817, 26728, 190254, 183756,
    144387, 64450, 106154, 26362, 43938, 111960, 55156, 220369, 3071, 1676, 206854, 189931,
    206591, 119955, 3259, 154755, 56277, 150508, 89994, 136468, 197578, 210004, 102271, 258509,
    135976, 10327, 20846, 161720, 161815, 90146, 30507, 109564, 90182, 114483, 90218, 114685,
    12528, 28251, 233670, 109817, 206841, 255533, 204931, 158218, 172306, 160231, 116260, 221160,
    210310, 61178, 124159, 186149, 237151, 46737, 247225, 258367, 62269]
private theorem eq64 : m48 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, -3, -4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [68774, 31140, 264, 47593, 24679, 78683, 19518, 25009, 121821, 139853, 159826, 30433, 53985,
    8799, 11867, 65195, 49819, 190731, 223442, 220133, 114462, 210693, 220529, 265414, 258130,
    252764, 269437, 6896, 234633, 208981]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, -5, -8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 20 24 m65 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [31140, 264, 47593, 203643, 24679, 47435, 180237, 121821, 70712, 25009, 139853, 30433, 78826,
    7564, 19518, 77131, 141890, 57102, 25528, 26343, 87347, 8799, 176697, 65195, 128789, 223442,
    220133, 114462, 158123, 264238, 265414, 258130, 269437, 234633]
private theorem eq66 : m64 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, -7, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [68774, 143, 47593, 78683, 108069, 47435, 121821, 26409, 139853, 8648, 30266, 73603, 30433,
    53985, 64744, 48150, 88563, 8201, 203720, 55908, 183378, 26742, 66361, 128789, 190731, 83976,
    9141, 109416, 34643, 72544, 211043, 11441, 28814, 220529, 158123, 123926, 265414, 208981]
private theorem eq67 : m64 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, -5, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [143, 31140, 264, 200075, 47593, 78683, 35362, 47435, 180237, 121821, 24679, 25009, 139843,
    77131, 30433, 57102, 53985, 78826, 7564, 8201, 87347, 8971, 7733, 209811, 8799, 176697, 66361,
    65195, 128789, 190731, 83976, 211043, 220133, 25528, 265414, 258130, 224732, 269437, 127982,
    209023]
private theorem eq68 : m64 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, -7, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R07.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,3,-4) (1,1,0) R07.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,1,-4) (1,1,0) R07.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,7,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,5,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,7,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,5,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,3,-4) (1,1,0) R07.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,3,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,1,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,3,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,1,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,1,-4) (1,1,0) R07.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,-1,-4) (1,1,0) R07.union m14 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,-3,-4) (1,1,0) R07.union m14 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done18 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,-1,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,-3,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-1,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-3,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-1,-4) (1,1,0) R07.union m14 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,-5,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,-7,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-5,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-7,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-3,-4) (1,1,0) R07.union m14 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,7,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,5,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,7,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,5,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,3,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,3,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,1,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,3,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,1,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,1,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,7,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,5,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,7,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,5,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,3,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,3,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,1,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,3,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,1,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done43 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,1,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-1,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-3,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,-1,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,-3,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-1,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-5,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-7,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,-5,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,-7,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-3,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,-1,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,-3,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,-1,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,-3,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,-1,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,-5,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq65
    sp65
private theorem done66 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,-7,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,-5,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,-7,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done64 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,-3,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 19 23 dirs19 dirs23 (3,3,5) (0,0,-1) (1,1,0) R07.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 19 23 dirs19 dirs23 (3,3,5) (0,0,-1) (1,1,0) R07.union 0 :=
  done0

end Sun273568.Quad.Geo5.R07.NegZ

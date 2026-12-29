/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R07Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R07.NegZ
/-- Packed bitset 0 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask0 : Nat := sunMask% [
  "fdffbfbbffbf5dff7ff1ff3fbbffbf5bffbffdff3f55ff7f55ff7ff5ff3f9bfffff1ff3fffffff73ff7fff",
  "ffffbfffbf37ff3ff9ffbg13/dd7f5ff57f5fbbbfbffffffff9fffff13f1fd57f5ff53f1fd77f5fd17f3fb",
  "5bf1ff33f3f99bfbf9bff9ffffffff9bfdf9ddf9fbbffbf5d7f5f199f1f3b3f3f991f1fffffff5d5f5ffdf",
  "f5ffdff1fffffff9b5f3f3d1f1f7b3f3f999f9fdbffdfbbbfbff99f9fffffffbbffbfffffff111f3fbbbfb",
  "f191f3f19ff3f111f3fdddffff5ff3f131f3fd5ff7ff51f3ffbbfbf99ffbfffffff333f3fff9fbfbfbfffb",
  "bffbf7f7f7f33ff3ffbbfbfffffff3bff3f333f3f777f7ff73f3f333ffff37f3fffffff733f3fbbbfbfbbf",
  "fbf333fbfffffffdddf9fffffbf7f7fdf517f1ff77f3f595f3f5bffff515f1f55df5ff55f1f535f1f51df3",
  "ff55ffff37f3ff9ffdfdbff9f73fffff9df9fff9f9fbfffff7f7f5f371f3f373f3f3f1f3f3fff3f371f1ff",
  "75ffff7ff1fbf9fdf775f7f37ff1fffffffbf9f9fbfffdg11/df9dbfbfffffbffdff7f193f3f3b3f3f9d3f",
  "3f59ff3f193f3f5d7f7fff3f7f1b3f3fffff3f3d3f3g13/9bffbf3b3f3ff9bfbg13/7f7f7fffffff777f7f",
  "ffffff7fff7f777f7fffffffff7f7f777f7f777f7f777f7ff7ff7g13/777f7fffffffdddfdfbbffbffdffd",
  "fbf9f9fbbbfbfdddfdf9fffbfffffffdddfdffd9f9f9b9f9f99dfbfbd9f9ffbbfbfdddfdf9bff9ffffffff",
  "9ff9fbfdf9fffffbfddffdffddf9fbfffbf9fdf9f9dffff9ddf9fdddfdffdffff9fdf9f9ddfbfbddf9ffff",
  "fbf9ddf9fbfffbfbfffbfffdf9f9d9f9fbbffbf5d7f5f119f3ff33f3f191f1ff9ff3f111f1ff55f5ff51f1",
  "f337f3f115f3f777f7f733f3f999f9fffffff333f3ff9df9f9f9f9fbbffbf5d7fff111f9f333f7f199f1f1",
  "9ff3f111f1f7f5f5fff9f9f131f1f315fffbd9f9f733f3fb99f9f9bff9fb33f3ffd9f9g14/dffdffddfdff",
  "ffffffddfdffdfffffddfdffddfdffddfdffffffffddfffffdfdffffffffddfdfffffdffffffffddfdf9d9",
  "f9fbbffbf5dff5f511f1fbbffbf191f1f19ff3f111f1f555ffff51f5f535f1f115fbffffffff33f7ff99fb",
  "fffffffb3bf3fff9fbf9d9f9fbbffbffdffdf151fff3f3fbf191f9f1fffff193f9fdddfdff55fdf1f1f9f1",
  "35fbf3f1f9f733fbfbfbfbf9bff9f373fbffddfdfbd9f9fffffff7f7f5f311f1f333f3fffffff3dff3f339",
  "f1ffddfdff51f3f3b3f1f3fff3f3dff1f733f3fbb9f9fffffff777f7ff9bf9fbfbfbfffffff5d7f5f999ff",
  "fffffff199f1f19ff3f193f1ffffffffd5f5f1f1f1ff95f3f3d5f1f7f7f7f999f9fbbff9f3b3f3ff99f9fd",
  "ddfbfbbffbfddffff115f3fff7f7fffffff19ff3f115f3f555f7ff55f3f335f3f11ff7fbd5f3f73ff3f9fd",
  "fbf9bffff33ff3ff9dfbfbd9fdfbbffbffdffdf999f9fbbbfbfbbbfbf99ffbfdddfffdfdfdfffffffbbbf9",
  "fbbffffbd9f9ffbbfbf9f9fbfbbff9fbbbffff99f9f"]

/-- Packed bitset 1 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask1 : Nat := sunMask% [
  "fdfffffbfffffdfffff5g11/bg11/5g23/dg10/7bg16/3ffffff9g16/ddfffff5ffffbbg11/9fffff5ffff",
  "f5fffff5g11/7fffff5g10/99fffffbg11/9g137/bfffff99ffffdg12/dg10/bg11/57ffffbfffffbg11/3",
  "ffffffdg21/3ffffffbg16/3b7g11/7fffbbg16/7b7g15/3bg12/dg29/dg11/dg23/dg41/9fffbg23/3f9f",
  "ff3g18/7ffffffbffff77ffff7g10/bg24/dg11/dfffffdffffbfffff9dffffdfffffbfffffddg22/bdg17",
  "/bg11/bg16/7f7fffffffff7g35/7ffffff77g10/7g34/bbfffffdffffbfffffbbffffddffff9g11/dfdff",
  "ffdffffbbbffffddg10/bffffdffffffbg11/bffffbfdg16/dg10/9fdfff9fffff9fdfffdddffffdg11/dd",
  "fffbdg10/9g11/bg23/df7ffff7g23/7fffff7dffff77ffff7fffff75fffff7ffff7g17/7ffffffdfff9f9",
  "fffffffff5d7fff35ffff3bffff399fff19ffff175fff7fffffffbfff33bffff9dfffbdffff737fffb9bff",
  "ffbffffb3ffffff9g34/ddg10/dg11/dg52/bg11/7fffff7g11/bfdfffffffff7fdfff7g19/dg27/bg12/d",
  "dffffbg11/5g11/9g11/9fffffddg11/bffff3ffffff7ffff3ffffffbffffbfffff7fffffdffffbg11/7ff",
  "fff3dg16/7dffff77dg10/5g16/bdg10/bg18/dbfffbg29/bb9fffbbg22/bffffffbdfffbg18/bfffffbff",
  "fffb9fffdfffffbbg10/35g16/3fffff99ffff77fffff57fffb3fffff1ffffbdffff77ffff9ffffffbffff",
  "b3fffff9ffffbf9g15/bg11/bfbfff9fffffdfdfffdfdg11/bfffffffffbg11/dfbfffffffffbfffffff9f",
  "ff"]

/-- Packed bitset 2 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask2 : Nat := sunMask% [
  "fdfffffbfffffdfffff5g11/bg11/dg23/dg10/7g17/3ffffff9g16/ddfffff5g17/bg17/5g17/5g11/bg1",
  "7/9g137/bfffffd9ffffdg12/dg10/bg11/5g11/bg11/bffffffdg21/7g59/7g17/7g43/dg77/dfffbg23/",
  "3fdfff3g72/dg11/dfffffdg16/dg36/dg17/bg11/bg16/7f7fffffffff7g43/7g305/dg17/dg35/dfffff",
  "dg10/d7ffffdg11/99ffff9ffffffdg22/9dffffdg11/bbffffbfffff3ffffffbg34/ddg10/dg11/dg84/d",
  "g35/dg46/bg35/bg18/bffff3g11/7ffffffbffffbfffff7g29/dg23/7g11/5g17/dg30/bfffbg59/bffff",
  "ffbffffbg18/bfffffbfffffbg220/"]

/-- Packed bitset 3 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask3 : Nat := sunMask% [
  "fdfffffbfffffdfffff5g11/bg11/5g23/dg10/7g17/3ffffff9g16/ddfffff5ffffbg12/9g11/5fffff5g",
  "17/dg11/9fffffbg11/9g137/bffffffbg28/bg23/bg11/3g35/bg16/bb7g33/7g17/3bg42/dg35/dg41/9",
  "fffbg23/3f9fff3g25/bfffff7g40/dg11/dfffffdg16/dg12/dg23/dg29/bg16/7f7fffffffff7g90/bg1",
  "7/bg24/dffffdfffffbbg28/bg174/dg17/dg35/dfffdfdfffffffff5d7g15/399fff19ffffbfffff7g18/",
  "bdfffbfffff777fffb9bffffbffffb3ffffffbg34/ddg10/dg11/dg84/dg11/dg23/dg40/ddffffbg11/dg",
  "11/9g11/bg18/bffff3g11/7ffffffbffffbfffff7fffffdg23/dg35/5g17/dg30/bfffbg59/bffffffbff",
  "ffbg24/bfffffbbg113/9g39/dfdfffffdg11/bg21/dfbg17/9fff"]

/-- Packed bitset 4 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask4 : Nat := sunMask% [
  "fdfffffbffff7dfffff1g11/bg11/5g11/7ffffbbfffff9g10/73g16/77fffff9g16/dd7ffff5ffffbbg11",
  "/9fffff97ffff5fffff57ffff7ffffd57ffffdfffff37fffd9bffffbg11/9g131/7fffffbfffffb3g10/37",
  "g22/7g11/bfffffbg11/33fffffbfffbfffffbbg10/7ffffffbg10/7fffffb37fff777ffff7fffff3fffff",
  "3g10/73ffffbbg11/bg22/7fffff77fffff7ffff7fffff7ffffff7ffff77fffff7ffff77fffff7g11/7g16",
  "/77g12/bfffffffff7f7fff77fffff7ffff3fbfff3fffffb75g15/bf9fff7f7fffbg11/bg24/dbg10/dfff",
  "ff9g10/9dbfffd9ffff99fffffdffffffbfffbbbfffffffffbdbg16/bfffffbbffffbbg15/7f7fffffffff",
  "77g10/7ffffff77g11/7fff7fffff7g29/777g15/bbfffffdg10/bbfffffddfff9g11/dfdfffff9ffffb9f",
  "ffbg12/bffffdffffffbg11/bg23/dg10/dfdfffffffffdfdfffdddffffdffffffdffffddffffdg10/dg23",
  "/dg17/dg25/7fffffdfffff5g11/5g15/dg19/dfff9fbfffbbffff5d7fff5fffff33ffff199fff19ffffb7",
  "7fff7f7fffffbfff339fff335fffbdffff737fffb9bffffbfffff33ffffd9g16/dg17/ddg10/dfffffddff",
  "ffddg11/dg16/dg17/dffffbdg10/7dffff73ffffbbfffff91fffffffffb15fff755ffff51fff77dfff395",
  "g10/37ffff9bg10/3bg10/dffffbbg10/ddffff3fffff19ffff1ffffffbg11/77fff3f9fff13ffffbfbfff",
  "73ffffbfbffffbg11/dfffffdbg11/7ffff1fffff3g11/dg11/dfffff53g16/dg11/bg12/7ffff9bfffbfb",
  "fffffffff5f7g15/5f9fffffffff997g15/3ffffffb7fffbdffff7f7fffbfbfffffffff7b3ffff99fffdg1",
  "7/5g17/5fffffd55fff777ffffd5fff77dfff57fffffdffff77g16/77fffffddffffdg11/dffffddg17/df",
  "fffdddfffdfdg11/bg11/bfffffffffdfbg16/d9fff"]

/-- Packed bitset 5 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask5 : Nat := sunMask% [
  "fdfffffbffff7dfffff7g11/bg11/5g11/7fffffbfffff9g10/7bg16/7ffffff9g16/ddfffff7ffffbg12/",
  "9fffff9g11/5g23/3ffffd9fffffbg11/9g137/bffffff3g34/7g11/bg17/3ffffffbg39/7fffffbf7g33/",
  "7g72/7fffff7fffff7fffff7fffff7g11/7g17/7g12/bg16/7g12/bfff3fffffb77g15/bfbfffff7g15/bg",
  "24/dbg10/dg22/dg12/dg23/dbg22/bffffffbg15/7f7fffffffff7g11/7g78/bg17/bfffffdg18/dg10/b",
  "bg16/bg11/bg46/dfdfffffffffdfdfffdfdffffdg11/ddffffdg10/dg73/dfffffdg11/5g35/dfffbfbff",
  "fffffff5d7fffffffff3bffff399fff19ffffbfffff7g11/33bfffffdfffbfffff737fffb9bffffbfffff3",
  "ffffff9g34/ddg10/dg11/ddg11/dg40/dg17/7fffffbfffffbg11/5fffff7fffff7fffff7fffff9g29/bg",
  "11/dfffffbg23/9g11/bg18/bffff3g11/3ffffffbffffbg11/dg18/7g22/dg11/dfffff5g17/dg30/bfff",
  "bfbg57/bffffffbffffbg24/bfffffbbg153/dfdfffdfdg11/bg11/bfffffffffdfbg17/9fff"]

/-- Packed bitset 6 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask6 : Nat := sunMask% [
  "g19/7g23/7g11/7ffffbg18/7g16/7g23/df7fffffffffbbg17/b7g10/7g23/bffffdbbffffbg11/bg131/",
  "7fffffbffffff3g10/37g22/7g11/bg17/3ffffffbg39/7ffffff77ffff7g28/77g168/bfffffffffbg17/",
  "bf9g21/bg59/dfffffbg13/bfffffbfffffffffbg31/bg118/bg17/bffffffdg17/dfffff9fffff9g16/bg",
  "11/bg46/dfdfffffffffdfdfffffdg17/dg15/dg67/7fffffdfffff5g11/dg35/dfffbfffffbbg16/73fff",
  "f3bffff5fffffb7g22/77ffffbfffff73ffffbffffffbfffff3g118/bg18/7fffffbfffffb9fffffffffb3",
  "dffff7fffff7bfff7fdg34/bg17/bg16/7fffff5bffff5ffffffbg11/77fff3fdfff9bg10/73ffffbfffff",
  "fbg30/7ffff7fffff3g30/bg28/bg17/bbfffbg11/df7g15/5f9fffffffffdf7g15/3ffffffbg16/bfbg10",
  "/bfffffb9g155/dfffffdg11/bg41/9fff"]

/-- Packed bitset 7 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask7 : Nat := sunMask% [
  "9fa9f81fc0519ff8105fe4d47fc4541ff019g14/e9101f8f91bfb115ff8f32ffd1111f8014ffffff1ff050",
  "5f9111ff8011bfffbf1f4f101f0f1fffcf543f0f1f1fff119f8f989f6f1aff4f181fff907fff54ff0f307f",
  "8f101f0f101f0f1f1fff397f0f54ffcf1fbfabffffeaff7f667fbfaaffbfaaff3ff67f3fbf7fbf677fff62",
  "7f3f6fff3f227fffabffffffff3f227fffffff3ff27fffabffffb27f9fafb89fcf109f0fd0bf9f94bf0f18",
  "9fff11ffffff9f4f32ff4f129f2f90bf0f14ff2f72ff1f109f0f909f0f109fff50ff0f14ff8f11ffa9b8ff",
  "c898ff88f8ff88f8ff889fffffffffaf98ffc99bffca98ffaf98ff88dcff88bffffafaffeefeff8898fff9",
  "d9ff9d98ffaabbfffdff7ff45f7ff55f7ff45ffffcff7ff45f7fff5ffff75ffff4dfffffdf7ff4dffff47f",
  "7ff45ffff45f7fff5f7ff45f7ff75ffff45fbfbbfa3f72333f32323fb2327f7676fff3333f3fb2ffffffff",
  "f3f2bffffa3f3236ff323f7f3272ffffff3f33323ff2327f3b32ffb233ffafb81f4f301ff130ffcd54ff03",
  "111ff1111f0f119f4112ff41101f0f90bf1915ff01307f0f103f0g12/1187f3332ff81119fa9f81f40501f",
  "00585fc4547f44551ff0515f1f509f4153ff425f1f0fd07ff056fff0707f00501f02541f00703ff2725f31",
  "51ffb051dfedff1f48ff1f085f3fc85f3f0aff1ffa5f1f0f5fffffffffdd5f5f8fdf3f8f5fff2f7f7fff5f",
  "1f085fff4f5f1ffa5f5f0b5fff885fdfedff5f4cdf5ffcdfdfccdf7f6eff5ffddfffffdfdf4ddfff4cdf5f",
  "4fdf7f4cdfffddff7f4fdfff6eff5f4cdf5fffdf5f6ddfffccdg217/bff9bcfffffffff99fbfff9effffff",
  "bff89dbfff9cbff99efff8bdbfff9cbffc9effffbcfffcdcbff89cfff89cfff89cffff9cfff89dbfadbc3f",
  "52343f00143f8114bf00f4fff1153f1f15bf4316ff62143f2fd43f001cfff0f47f0014ffffffbf15157ff0",
  "1fffc99cffffff9fe9f8ffd9f91ffff1ffffff3f48f01ff8ff1f4ff0ffffffff48f21f4ff23f4cf4ff48f8",
  "ffffff1f4af01f48ff1ffff0dfcffcffcff59fa9b9ffffff9f0094dff4d4bf0090ffffff9f0f919f4192ff",
  "409f9fff98g14/1195ff4ff49f00d09ff098df4194ffa3b39fafbc3f4f341f0ff4ffffff3f0fff5fff15ff",
  "ffff9f5f37ff6f14ffffff3f1f14ffff367f2f765f1f141f0f7f1fff1f5f4f54ff9ff5dfedfc5f4d745f46",
  "f45fcc74ff45755ff4755f4f74df5d7fff44765f4ff47f6e76ff44747f447fffffff7f66765ff4747f457f",
  "ffc675fffffffffbbffffc9aff889bff999bfff89fff8f9affefbeffd99bff8f9aff999fffafbeffbabaff",
  "889efffffffff89fffcddfff8f9b"]

/-- Packed bitset 8 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask8 : Nat := sunMask% [
  "9fa9f81fc0511ff8105fe4d47fc4541ff019g14/e9101f8f913fb115ff8f32ffd1111f8014ffffff1ff050",
  "5f9111ff8011bfffbf1f4f101f0f1fffcf543f0f1f1fff119f8f989f6f1aff4f181fff907fff54ff0f307f",
  "8f101f0f101f0f1f1fff397f0f54ffcf1fbfabffffeaff7f667fbfaaffbfaaff3ff67f3f3f7fbf677fff62",
  "7f3f6fff3f227fffabffffffff3f227fffffff3ff27fffabffffb27f9fafb89f4f109f0fd0bf9f94bf0f18",
  "9fff11ffffff9f4f32ff4f129f2f90bf0f14ff2f72ff1f109f0f909f0f109fff50ff0f14ff8f11ffa9b8ff",
  "c898ff88f8ff88f8ff889fffffffffaf98ffc99bffca98ffaf98ff88dcff88bffffafaffeefeff8898fff9",
  "d9ff9d98ffaabbfffdff7ff45f7ff55f7ff45ffffcff7ff45f7fff5ffff75ffff4dfffffdf7ff4dffff47f",
  "7ff45ffff45f7fff5f7ff45f7ff75ffff45fbfbbfa3f72333f32323fb2327f7676fff3333f3fb2ffffffff",
  "f3f2bffffa3f3236ff323f7f3272ffffff3f33323ff2327f3b32ffb233ffafb81f4f301ff130ffcd54ff03",
  "111ff1111f0f119f4112ff41101f0f903f1915ff01307f0f103f0g12/1187f3332ff81119fa9f81f40501f",
  "00585fc4547f44551ff0515f1f509f4153ff425f1f0fd07ff056fff0707f00501f02541f00703ff2725f31",
  "51ffb051dfedff1f48ff1f085f3fc85f3f0aff1ffa5f1f0f5fffffffff5d5f5f8fdf3f8f5fff2f7f7fff5f",
  "1f085fff4f5f1ffa5f5f0b5fff885fdfedff5f4cdf5ffcdfdfccdf7f6eff5ffddfffffdfdf4ddfff4cdf5f",
  "4fdf7f4cdfffddff7f4fdf7f6eff5f4cdf5fffdf5f6ddfffccdg217/bff9bcfffffffff99fbfff9effffff",
  "bff89dbfff9cbff99efff8bdbfff9cbffc9effffbcfffcdcbff89cfff89cfff89cffff9cfff89dbfadbc3f",
  "52343f00143f81143f00f4fff1153f1f15bf4316ff62143f2fd43f001cfff0f47f0014ffffff3f15157ff0",
  "1fffc99cffffff9fe9f8ffd9f91ffff1ffffff3f48f01ff8ff1f4ff0ffffffff48f21f4ff23f4cf4ff48f8",
  "ffffff1f4af01f48ff1ffff0dfcffcffcff59fa9b9ffffff9f0094dff4d4bf0090ffffff9f0f919f4192ff",
  "409f9fff98g14/1195ff4ff49f00d09ff098df4194ffa3b39fafbc3f4f341f0ff4ffffff3f0fff5fff15ff",
  "ffff9f5f37ff6f14ffffff3f1f14ffff367f2f765f1f141f0f7f1fff1f5f4f54ff9ff5dfedfc5f4d745f46",
  "f45fcc74ff45755ff4755f4f74df5d7fff44765f4ff47f6e76ff44747f447fffffff7f66765ff4747f457f",
  "ffc675fffffffffbbffffc9aff889bff999bfff89fff8f9affefbeffd99bff8f9aff999fffafbeffbabaff",
  "889efffffffff89fffcddfff8f9b"]

/-- Packed bitset 9 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask9 : Nat := sunMask% [
  "9ff9ff3ff3f99fffff5ff5fdfffffffff1f9g15/9f91ffff9bff1fffffffbfffffffffbffffffff9ffbfb5",
  "ff1f9fff9f9ffffffbfdff99f3ffffffff5bg11/dfdffd9f7fffffdff99ffff1ffffffffdff9fffffdffbf",
  "f3dfbfff9ffff9ff1ff5ffdg117/bffffbffbfffffffffbffffbbffff3ffffffbf7fffff7fffbf3ff3g17/",
  "bffbffbbg13/3ff7ffbg114/dg11/dfffffdg11/dg17/dg11/dg41/dffffbbfbffffffbfbbffbffbfbffff",
  "fffffbfbg18/bffffbbfbbg13/bffffffbfbfffbffbfbfffbfbffbffbffffff7f7fffdff7g11/7ffffffff",
  "5fffffdf7fffffffff5f7g39/7f77g116/dffdffffdbffdffffffffbfffffbffffffffdg13/ddffdf9ffff",
  "f9g17/bbg11/bg10/9bg14/dfffffdffdg11/dffffffffdg11/dffffffffdg20/dffdg11/dfffffdg233/d",
  "g19/dg15/dfdfffffdg11/dg15/dfdfffdfdfffffdfffdfdbffdfd3ff3fffff5ff3ffff5bffbfffff1f57f",
  "5ff5bf5ffffff3f53f3ff53fd1g13/dffffffffbg11/dffdg11/bffdg15/7fffff5fffff5f5ff7ffffffff",
  "7fff5f5fff3fdffffffffbffffff7fffff9fffff9ffffbdfdfffffdfffffbbf9ffffffffb1fffff5f7fff3",
  "f3ffffffff7ff5fffffffff9fffffff9g17/dff7ff7ffb9fdfffdfdff71ffffbffb9fbffd3ffff79f3ffff",
  "fffff7fffff5ffff5ffffff9f7g15/3f9g15/7f7ff7bfbfffbfffffdf5ff7ff9ffddffdfd7ffff5ffffff7",
  "ffff7fff7f75ff5f55ffff5dfdfffff77f7ffdff5ffffffffdffdg18/dffdff7f75ffffdffdfffffffffbf",
  "ffffdfffffdfbfffbfbfff9ffffdg11/d9fbff9ffbff99g13/bfffbg17/dffff9fff"]

/-- Packed bitset 10 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask10 : Nat := sunMask% [
  "g90/dfffff7g271/7g53/7g585/dg13/dfffdfdg105/dg29/dg365/7g17/7f5fffff5fffffffff7f7g75/7",
  "g11/5f5g15/5f5fff7g17/7fffffdg145/7g29/7g35/7g17/7g27/7g11/dfffff5fffffffdfffff7fffffd",
  "g11/dg27/7g61/dfffffdg51/"]

/-- Packed bitset 11 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask11 : Nat := sunMask% [
  "fffdfffffffdffffffdff5fdfffffffff5g17/dfddg35/dg25/dg14/7g12/dfdfffff7g206/7ffffffff7g",
  "11/7g162/dg17/dg11/dg17/dg200/7g17/7f7g167/dg27/dg14/dffdfdg69/dffdg11/dg20/dg29/dg20/",
  "dg271/dfffffdg11/dg17/dfffdfdfffffffffdfffffffdg12/7ffff7g12/7f5ff5ff5ffffff7ff7f7ff5g",
  "17/dg20/dg17/dg27/5f5ff7g12/5f5g21/7fffffdg44/dg29/dfffffffdg17/dg11/dfffdfdg26/7g20/7",
  "g62/dffffffffdfffdfdg12/7ffff7ffffff5ff5f75ffff5ffdfffff77f7ffdff5ffffffffdg38/dg21/dg",
  "11/dffffdg11/ddffffdg51/"]

/-- Packed bitset 12 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask12 : Nat := sunMask% [
  "bg53/7fffffbg29/bfffff7g17/bg29/dfdfffff7fffffdfff9g13/dg15/dfbfff9g13/dg155/7fffff7g5",
  "3/bg279/bg23/bfffffbg283/dfffff9fffffdg87/dg11/dg29/dg347/bfffffbg29/7f5fffbf5ffffffff",
  "f3f3fff3fdg23/bg51/5fffff5f5g11/7fff5f5fff3fdg15/7fffff9fffffbfffffdfffffffdg123/df7g1",
  "5/5g11/9f7g15/3g17/7f7fffffffffbfffffdfffffff9g39/5fffffdfdfffff7fffffdg11/dg27/7fffff",
  "ffdg41/dg11/dfffff9g47/9fff"]

/-- Packed bitset 13 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask13 : Nat := sunMask% [
  "dg11/dffffffff7g11/5g17/dff5ffffffff5g26/dfffffdff5g16/dffbg11/7g12/dfdfffbg10/b9ffff3",
  "ffffffffdg11/bfffdfbg14/7ffdg125/bg15/bffff7ffffffff7fffffffffbf3ff7g20/bfffbg16/7g147",
  "/dg17/dg11/dg65/bg11/bg20/bffffffffbg20/bfbfffbffffffffbffffbg11/7g27/7g17/7f7g42/7g12",
  "4/dg12/bg29/dffffdg36/bg10/9g36/dg20/dg29/dg14/dfffffdg233/dg35/dg41/dg11/dffbg22/7g12",
  "/7f5ff7bf5ffffff3ff3f3ff77ff3g22/bg29/dg27/5f5ff7ffffffff7fff5f5fff7g17/7fffff9fffff9g",
  "13/dg18/bfffff7f7g14/7ff7fffffffffbfffffffbg26/bbg11/3g20/9f3g15/5g29/7g17/7f7ffffffff",
  "fbfffffdfffffff9g36/dff5ffff7ffdfffff7ff7ffdff7ffffffffdg21/dffdff7ff5ffffdg18/dffffff",
  "fbfffffffff9ffffdg11/d9fbff9ffbg39/dffff9fff"]

/-- Packed bitset 14 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask14 : Nat := sunMask% [
  "g12/bfffff7ff7f7ffffff3ff2g17/bf73fbff7g11/7ffffffbfbag11/6ff7fb3f7g14/7g21/7ffff7ffff",
  "febf7ffefffffeg14/7ff77ffff7bfbfff7f3fffffffff7f3ff6g114/bfbffefffff7bfbffebg16/7fffff",
  "fff7ff6ffffffbf3ffeffffffff7ff7ff3ff7bfbfffbf3ff7bffffeff3g120/dg17/eg11/dg17/cg29/eg1",
  "1/cg11/effbffbg14/bffag11/bg17/bffbg14/ag14/bfbfffbfffffffbbfffffeg10/7ffffff7g14/7g23",
  "/7f7g11/7fffff7fff7f7g15/7f77g124/dfff9f9fffbffaffffffff9fffffffdg12/dffdfdg21/9fdag11",
  "/ag11/cg20/dffeg11/dg17/dff5g14/dg11/eff5ffeffdffffffffdfffffcg218/bffbfefffffffff9ffb",
  "g14/9fffffffcfffffffff9ffbffffcg11/dfffffffff8fffffefcfff8fcfffffffffcfdbfbg11/53ff3ff",
  "ff5g12/7f5ff5ff5ff7fff3fd3f3ff5g12/7f3ff7ffffffbf1ff7fff7ffffdfffffffffbff9fdffdg24/8f",
  "f5f5g12/af75f5ff7ffffffff5cfdffffff1ffaff1f5aff9ffffdffdfffffffffdfbdfdffffffdff6f4dff",
  "6f7g14/7ff7ffdff6ff50g22/1ff5ffffffdf9bfddff0fcfff1ffffffffbfbffeff7fff9f1ff6g35/4g17/",
  "7g12/5fdfffbfffffdfdffefffffdg14/56f47ffef7ffffff5ff5ff5ffff4ffdfffff76f6ffdff5g14/dg1",
  "8/4fc7f55fffffefdg15/cfefffeg11/8ffffdffefffffeffd9ffff9ffeg14/bffffffdg11/9fffffdffff",
  "ffff"]

/-- Packed bitset 15 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask15 : Nat := sunMask% [
  "g33/7g20/7ffff7g92/7g32/7g173/7ffffffff7ff7ffffffff7g20/7g141/dg29/dg190/7g45/7f7g189/",
  "dg23/dg23/dg47/dg14/dg20/dg29/dfffffdg274/dg29/dfffffffffdfffffffdfffdfdfffffffffdg16/",
  "7g21/7f5ff5ff5ff7ffffff7f7ff5g12/7ffff7g20/dg12/dffffdg24/dff5f5g15/5f5g21/5fffffdg67/",
  "dg32/dg11/dfffdfdg26/7g83/dffffffffdg30/5ff5ff5ffff5ffdg11/dff5g33/5g13/dg33/dffffdg17",
  "/dg24/dg11/dg14/"]

/-- Packed bitset 16 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask16 : Nat := sunMask% [
  "g30/7g23/7ffff7g83/7ffffffbg34/7bg172/7g11/7g29/7g408/7g191/bg50/bg11/bg341/bg29/bg20/",
  "bg137/bg26/bg29/bg25/7g30/bg142/7g107/7g12/7g28/7g33/7g47/bg59/bg14/"]

/-- Packed bitset 17 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask17 : Nat := sunMask% [
  "g33/6g19/77ffff7g11/7g21/efffff7g43/7ffffffbg10/eg14/7ff7fffff7bfbfffffbg14/7g119/eg29",
  "/7ffffffff7g11/7g11/7ffffffff7g17/eff7g138/eg29/cg56/bffbg17/ag11/bg20/bg31/bfffbg14/e",
  "g10/7g45/7f7g11/7g30/7g137/ag29/dg41/ag11/eg23/eg11/dg20/dg35/dffffffffdfffffcg221/bfe",
  "fffffffff9g17/9g17/9ffbg38/8fefffffffffcffbg13/57g20/7f5ff7ff5ffffff3ff7f7g15/7ffff7ff",
  "ffffffbg11/dg17/dg27/5f5g15/5f5ff7g18/5fffffbfffff9fffffffdg24/eg22/7ff7ffdfffff54g25/",
  "7g15/cfeg20/7fff9f1g56/7g18/bfffffdfdg23/d7fffffeffffffff5ff5ffdffffeffdfffff7ef6ffdff",
  "7g33/cff7f55fffffeg17/cfffffeg11/8ffffdffeffffffffd9ffff9ffeg33/9fffffdffffffff"]

/-- Packed bitset 18 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask18 : Nat := sunMask% [
  "g116/7g21/7ffff7ffffffbg28/77ffff7ffffff7f3fffffffff7ffff7g131/eg17/7ffffffff7g11/7g11",
  "/7ff7fffff7ffffffff7ff7fffffeff7g168/eg41/eg68/bg31/bfffbg25/7g21/7g37/7g30/7g130/bg78",
  "/ag68/7g29/7g20/eg221/bg29/bg17/bffbg38/afefffffffffeg16/5g23/5ff7ff5ffffff3ff7f7g15/7",
  "ffff7ffffffbf3ff7fff7g17/bffffdg24/bffff5g12/bfffffff7ffffffff5g17/5fffbg34/eg20/7ff7f",
  "fffffff76g25/7ffffffffdffffff6feg14/bfffff7fffbf1ff6g53/7g12/7fdfffbg31/5ff7g12/7g10/e",
  "ffdfffff7effffdff7g33/6ff7f77fffffeg19/eg15/affffdg12/bffff9g36/bg14/"]

/-- Packed bitset 19 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask19 : Nat := sunMask% [
  "b59f33791933311937f719b3b3fbf37119f3313933b11973b99fbb319f37319d33311b33fdddff7f7f77ff",
  "fffff33bbbfdf933319d379599d3df5ddf911997f71993f3fbb79199b39139939999d3b15f93919f9fb19d",
  "9bdd5ff7fd999bf77ff7ffffffff1d9b91f993919997g108/959913ffffff911917f71d17bbfbbf9519339",
  "139139139539f1f13999f1791fd13d55f57fdfddff7ff77ffffffff1d5b91f9139199f795dd331d591399d",
  "99ffff913f3fb33337b331179939179571f5f1319df97g13/dd99b77ff77g12/11f91311dfffffffffdd5f",
  "57555f57g12/555f775f7f77d55f5755ff5755ff5755df5f555f57dddfdf777ff7fffffffddfdf55ff57f5",
  "ff57d5dd7f1d193f151d3ff79d3fffffffff993f15b93fb73b7f555f7f55bf3f159d7f551b3fdd9fbf777f",
  "7ffffffff51f3f1df93f5f993ff5f91b5d5f5f511f1ff7191f73fb3f733b3b577d7ff33b7bd19f1bf3bf7f",
  "f19d1b51fb1bfd999bg13/1191b51f95b5f991fb7bb33fb3f33333f3ff73b3373fb33ffffff3f3b33b33b7",
  "3333f3f33bf3733bf33f73b33ffbbbbg13/b3b3g16/bbbf999ffff999fff999bfbfbbbfffffff9f99bf999",
  "dbf99f9bf99f9ff99d9ff99b9bfdff9bg13/99f9ffdff9fffffffb7bf33dd5d57fffffff71913ffffff911",
  "bb3933953919b539f1f13b59f17fffffff99b9b9d9f9bg13/9191b91f913f59d17d7df5f5f5df75f5d57f7",
  "dd7777ff77575d77777f77f77f77575f575fdf5757dd57f75f5g20/75d5f57fd5f57dd5f97d91b195f1bff",
  "ffffff59fb33fb7b1159fb19791fbbfbfb3f7f3b91df9f11dd1b315bfbbffbbf777f7ffffffff1599b11f9",
  "1b11dd1fdfdf57dd5f57dd5d57ffdddfffff7ffddfffffffffdd7d57fffffffddf57ffffffdd5ff7dddddg",
  "14/d5d5fddff57ddfd579799935fddf7339f17f7d913fbfbbbf39933ffffff93995333bf33339f1713dd93",
  "139b13ffffff77ff77fffffffb99fb9bfd9f1f9917d5991359191fffffffffbfbb73fbf351f93351bb13d1",
  "3d53511f1373bf37519d13519b13ffffff77ff77fffffff1191b51fbf351d9f795fb131f3bf311fb17f73b",
  "1333fb3711fb3311bb13df7b5311bf3f11bf17g12/9dbb9b777f77ffffffff7f1b19fb1333bf37b7bf337f",
  "7ff7337f77f7bff333ff3377ff7737bff3f77f77333f3b33bf373fbf3b333f33bfbfffff7f77fffffff3bf",
  "fbf3ff3333bf37g108/95d99319f99b9bd9fff7d99333ffb391fbb395f99f91d9f311dfb311ffff33ffb31",
  "5db93ddd99bg13/1d99f11f993f1d997"]

/-- Packed bitset 20 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask20 : Nat := sunMask% [
  "fffffffbfbfffdfdfff7g11/bf9ffbffffff5g11/7fffff7fffff9fbffffffff7g20/bffb1fdg14/ddfdf7",
  "f7fffffffbfff9f9ffdff9ffdbfffff1fff7f5g10/ddfffffdfbg17/dffffffffd1fbg130/9ffffbfffffd",
  "1ffbfffff7ffffffff1ff3fdfffffbg11/dfffff7fff7g11/bf3fff3f19g15/dffdfffffdffffffff7g11/",
  "dg13/dg21/7g17/7fffffdg17/5f7g15/dfdfffdffff7d75ff777fff7f7fff777ffff77ffffdffffff7fff",
  "7g19/7g10/bfffffdffdffff9dg10/99ff1ff9g20/3fbfff5g29/7fffff5fddg15/dffffff9g15/dg10/bf",
  "ddg15/d9fffffdfffbg19/bfffbffbg15/7f7fffffffff7ffff7ffffff7ffff7ffffffff7fffffffff7fff",
  "fff77g46/bg12/99g17/dfbf9dffbffdffbfddffffbbg28/bg136/dffff7f7fffffffff7g11/7f77ff7f7d",
  "ff7ffdffff7fffff75g28/7fffff7dg14/bffffffffdfffffffff39dbfb1ffbffbbfffb3fffffffdffffff",
  "fffb9dbffbffbff777g10/3ffffb3fffbg20/7fffffddfffffffffddg10/d7g10/ddg11/5ffffffdg17/dg",
  "34/dffffffbffffddg34/dbg35/9fffffffffbfbg10/bffffffbf3fbfbfbfffffffbfff3f33ff3ffffffff",
  "bffff3g11/7fff7fffffff3fbfff7fff3f7g23/7fbffbbfbff19fffb1fffffdf7fffbdbffff5g16/ddfbfb",
  "777g14/bfffffff3bg23/bg15/bffffbg18/bffffffbffffbg18/bfffffbffffbbbg120/bffdfffffffdbf",
  "fbfffffbffbff9ffbffbfdfffffdg15/3ffbffdffbg20/bfffffffdbff"]

/-- Packed bitset 21 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask21 : Nat := sunMask% [
  "fffffffbfffffdg17/bffffbffffffdg23/9g10/7g24/9g16/ddg17/bg23/5g17/dg29/9g132/9g10/d9g1",
  "7/dg10/bg11/dfffff7g17/bffffffdg81/7g17/7g43/dg81/bg29/3g29/7g37/dg16/dg22/dg30/9fffff",
  "dg46/7f7fffffffff7g11/7g31/7g59/9g22/dffffffdffffdffffffbg203/dg17/dg35/dg23/dg10/9dg1",
  "0/bg23/9dg10/77g10/bfffff3g30/dg10/ddg10/dg11/dg12/dg71/dg82/bg12/bg22/bg18/bffff3g11/",
  "7g11/bfffff7g65/5g17/dffff777g63/bg23/bffffffbffffbg18/bfffffbfffffbg220/"]

/-- Packed bitset 22 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask22 : Nat := sunMask% [
  "fffffffbfffffdg17/bffffbffffff5g11/7g11/9g35/9g16/ddg41/5g10/ddg35/9g143/d9g17/dg10/bg",
  "11/dfffff7g17/3ffffffdg15/dg17/7g11/dg97/dg81/bg25/9fff3g23/bfbg58/dg22/dg12/dg17/9fff",
  "ffdg23/bg22/7f7fffffffff7g11/7g30/77g46/bg35/9dfffffdffffdfffffbbg28/bg174/dfffffdg47/",
  "dg33/39dfff1fffffbbffff7g18/dffffbfffff77g11/bfffff3g41/ddg10/dg11/ddg11/dg71/dg35/dg4",
  "6/bg23/bg11/bg18/bffff3g11/7g11/bfffff7g59/dfffff5g48/bg39/bg23/bffffffbffffbg24/bffff",
  "fbbg123/dg11/bfffffbfffffbfffffbfdfffffdg15/bfffffdg31/dfff"]

/-- Packed bitset 23 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask23 : Nat := sunMask% [
  "g13/dg17/bffffbg30/dg35/bg17/dg17/dg23/5g11/dfffffdg29/9g132/9g11/9g17/dg10/bg11/dg23/",
  "3fffffdg16/dg17/7g25/dg39/7fffffdg17/dg17/dfdfffdg35/dg41/bfffffdg23/3g59/7fffff5g18/d",
  "g22/dg30/dg54/7g21/7g91/dg29/dg11/bg203/dfffffdg47/dg23/dg10/9dg10/bg12/dg10/ddg10/7g1",
  "1/3fffff3g24/7fffffdg10/ddg22/ddg11/dg71/dg118/bg18/bg28/bg46/7dg17/dfffff5g22/777g63/",
  "bg23/bg11/bg18/bg232/"]

/-- Packed bitset 24 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask24 : Nat := sunMask% [
  "fffffffffbfffdfdg17/9ffbg30/dg31/bfffdg17/dfdg11/bfffdf9fffffffffbfffff9fffff5g11/dfff",
  "ffdg19/dfffffffff9g132/dg10/d1ffbg14/dff3fffffffbg11/dg23/3fff3f9bg15/dffdg14/7g25/dg4",
  "5/dg19/7g17/dffffffff7f75ff777fffffffff777fffff7g55/dffffbdg10/9bff3g23/bg35/7g24/dfff",
  "fff9g15/dg10/bfddg16/dfffffffffbg26/bg17/7fffffffff7ffff7ffffff7ffff7g25/7g60/d9g19/bf",
  "fdffbffdffbffdg188/7g11/7f7fff7f7dff7ffdffff7fffff7g29/7ffffffdg14/bg19/9fbfffffffffbg",
  "23/dg23/3fffff3g24/7fffffddfffffffffddg11/7g10/ddg11/5ffffffdg17/dg41/bffffddg94/bg22/",
  "bfffbfbg41/bfffffffffbg27/bffbffbff19ffff1fffffdffffffdfffff5g16/dffffbg50/bg15/bffffb",
  "g18/bg36/bffffbbbg219/"]

/-- Packed bitset 25 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask25 : Nat := sunMask% [
  "bdfff37ffbf33559fff7g11/559fbfffffff57fffbddffb75dff735ddffbddg24/bfbfdf9f3bdddg14/911",
  "9fff79ffffbfbg14/99dfffbfdffb95dfffb7ffffdd5ffffffbfbg15/dfbfbfbf7f9d9g129/7dfffbbffff",
  "951ff3ffffff917fff9f5fffbfbff7b3ffffd5fffffdg23/1fff3999fffdffff77ffff7ddddfffffdfff7f",
  "ff777g10/d57fff5f7ff75dfff7g36/ddfdffddg15/77f5g15/77dff7fffffff75ffff7fff7f7fff777dff",
  "ff77g27/77fff7fffffffdffff3fffff351dffff9dg10/99ffffffffb77fffffffff7fffffbdddffff7g22",
  "/dfffffdf9ffffbffffdg10/d9ffffff9bfffffbfffffbfffffffffbffffddffffffbffff9dffff9fffffd",
  "g22/d9fbffffbbg115/bfffbffff9dffffd9fffbfffbg13/9dfffffdffbfd9ffffbddg27/9g36/ddffffff",
  "ffdfdfffffffffdfdfffdfdg17/dfffdg26/dfffffdffdg10/7fffffff7ddfff7fff7d7fdf7fffffff77ff",
  "ff7dff7dfdff7f7ddfff75g27/d7ffffdfddffbffffb7ffffbg12/33fffb31g10/bbffff3ffffb9fffff31",
  "ffff75ffffbg18/9fffb51fffb99g17/d7dffffddfffffffffddg10/d7g10/ddg11/5ffffffdg17/dfffdf",
  "ffffffdfffffffbfffffff39ffff7dffffbfbfbf399f3fffffff3dffff7fff3f79ff7f3ddg33/bfdffffbb",
  "fffdfffb7g13/bfff7fffff51g10/d9ffff777ffff7bfff7fdfff53g23/9ffff55fff3dddfff9dfff3ffff",
  "ff99fbfff7bbffb3fbf711fbffffffffdfffff9dffff15bff7g12/9dfbg20/59fbf3bbffffbffff37ffff7",
  "3b7fffffbfffffffff7ffff7fffffff77g15/3ffffffbffffbg22/bfbfff3bbbg112/dfffffffbfffbd9ff",
  "ffd9fffbfffffbfbfffffffff9dfffffdffffdfffffbg13/9g15/9fffff9f9fff9dfff"]

/-- Packed bitset 26 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask26 : Nat := sunMask% [
  "fdg10/7dfffff7g23/5g11/7g11/dg35/dg16/ddfffff7g23/9g11/5g10/dd7g34/9g131/7fffffbffffff",
  "3g11/7g16/bg35/3ffffffbfffdg11/dg17/7g11/dg205/9fffffffffb77g15/bfdg46/dg11/dg35/dg17/",
  "9g29/bffffffbg136/bg17/9dfffffdffffddffffbdg28/bg174/dfffffdg11/7g35/dg27/3bffff39g10/",
  "bfffff7g23/bg18/bfffff3g41/ddg10/dg11/ddg11/dg71/9g11/dg17/dg46/dg29/9g11/9g18/dffff3g",
  "23/bfffff7fffffdg23/7fffffbg23/dfffff5g47/bffffbg59/bffffffbffffbg24/bfffffbbg155/dfff",
  "ffdg53/dfff"]

/-- Packed bitset 27 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask27 : Nat := sunMask% [
  "bdfff3fffbfbf5fffff7g11/7f9fffffffff5ffffbdfffbf7fff7bffdfffdg25/bfffffbf3fffdg14/d57f",
  "fff7fffffbg17/9ffffffdffff5dffff7ffffdd5g28/bfff7f9dg130/7g12/3g10/37g14/7f3fffff7g29/",
  "3fff3ffbfffdffff7ffffffddfdfffffdffffffff77g10/d57fff5f7ff7fdfff7g171/dfffffdg10/b9fff",
  "fffffbg17/bfddg40/bg24/bfffffbfffffbfffffffffbg12/bffffbfffffbg29/bffffffbbg119/bfffff",
  "dfffffbfffbg17/9dfffffdffffd9ffffffdg27/bg37/dffffffffdfdfffffffffdfdfffdfdg17/dg36/df",
  "fdg20/dffffffffdffdg10/7fffffdfffffdg11/7g35/ddffbffffbg19/bfffb31g10/bfffff3ffffbg18/",
  "bg18/bfffff3fffbf9g17/dfdfffffdg21/dg11/dg19/dg17/dg11/dfffffffbg26/9bg10/dffffffff3ff",
  "bff7ffdg46/dfffbg24/d9g11/9g18/dffffbg23/bg11/ddffffdfff3g13/7fffff3fbfff3fbg15/dfffff",
  "dbg16/dg23/bfbfbfbg34/7g13/7g15/3ffffffbg29/bfff3fbbg120/bg11/dg11/bg10/dfffffdg24/9g2",
  "3/bffffdfff"]

/-- Packed bitset 28 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask28 : Nat := sunMask% [
  "fffffffffbfbfdfdg15/df9g25/7fdfffffdg33/3g19/5fdfff7fffffffbg15/bg11/5g11/dg25/dffffff",
  "fff9g131/7dg11/9g11/7fffffdg10/bg35/3fff3f99g17/ddg106/5g28/75ffff7fff7f7fff7f7dffff7g",
  "60/bg11/bbfffffffff77g59/bg23/bg83/bg120/bg10/d9g21/bdfffffdffbffdffffbfdg27/bg143/7ff",
  "fffffff7g13/77ffff7dff7ffdff7f7fffff7g36/dg14/bg13/bfffbf9g11/bg17/9fffffdg23/bfffff3f",
  "ffffbg18/7fffffddfffffffffddg11/7g10/ddg11/5g24/dg28/dfffffdg11/9g20/bg50/bg23/bg10/bg",
  "11/bg47/bfffffffffbg27/bfffbfbfff9fbg15/dfffff5g47/bg24/bg76/bfffffbbg120/bffffdfffffd",
  "bg11/bg16/dg53/dfff"]

/-- Packed bitset 29 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask29 : Nat := sunMask% [
  "g11/3fddg16/ddg16/dfffbfddff7ffdffffddg28/dffffffdg16/55dfff79g22/bffffffdffff5dffff7f",
  "ffffd5g24/dfffbfffff9dg130/7g12/bg11/7g14/7f3g35/3fffffbbg14/7fdddfffffdfff7g24/7ff7fd",
  "g41/dfdfffdg18/dg29/dg17/dg65/bg11/bbg70/bg23/bg40/bg42/bg120/bffffddfffffbg28/dffbffd",
  "ffffffdg27/9g36/dg11/dg17/dg17/dg50/7fffffff7fffff7fff7fffdfffffffff77fffffdfffffdff7f",
  "ffffff7g36/dg28/bfffbf9g11/bg23/5g23/bfffff1g23/dfdfffffdg71/dfffdg24/dg17/9g20/3g50/b",
  "g34/9g11/bg18/dg28/9fffffdfffffddg28/3fbfffbfbg15/dfffffdg41/9g21/7ffffffffbg22/77g52/",
  "bfffffbbg126/dffffdg29/dg48/dffffdfff"]

/-- Packed bitset 30 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask30 : Nat := sunMask% [
  "fffffffffbfbfd59ffffbbfffffffbfd39ffffbfffff7dfffffffffddffffffffbfd5g11/7g11/7ffffffb",
  "fbffbg16/9f9g11/bg15/bf9fff1fffff5g11/dg29/3fbfff9g132/1dfffffffff719fffffff7ff79f3ff1",
  "ff3fffffffbfffbg26/5ffff3fbf3f9bg16/dddg29/dfffffffffddg40/7fffffddg17/5g16/7dffffffff",
  "7ff5g14/7ffdffff7g11/7g12/dg23/7bg10/bg11/bbfffffffff77bg33/77g10/77g28/9dfffffbg26/bg",
  "13/9dffbg11/bg26/bg14/7ff7fffff3g17/bff7fffffff73g16/7g24/7bg34/9g20/bffdffbfd9ffbffdg",
  "34/dg24/7ff7ffffffff3g10/bbffffffff3fffbf3ffbffbg23/bg13/bfbfffbfffbffbg34/7fffffffff7",
  "f77ff7f75ff7ffffffffdg28/77ffff7ffffffdg14/bg15/bfbf1fdfffffffffbg11/5fffffdfffffdg11/",
  "7g11/1fffff3fbfffbg12/7fffff7fffffddfffffffffddg11/7dfffffffffddg11/5g22/dg27/7ffdg17/",
  "ddg13/7fffff3g11/bg17/7g44/bg22/bfffbfbbffbfffffffbg29/bfffffbfffbfbg12/7bg11/bfffffbf",
  "ff1g12/7bfbf5fffff5g21/bf77g11/7g28/bffffffbg17/bffbffffffffbg40/bg11/bbg219/"]

/-- Packed bitset 31 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask31 : Nat := sunMask% [
  "fffffffffbfffdd9ffffbbfffffffffd39ffffbffffffdg21/dg12/7g18/bffffbg16/dfdg11/bg15/bf9f",
  "ffffffff5g11/dg35/9g132/9dfffffffff71dg16/1g10/bg35/3fffff9g18/ddg29/dg10/dg65/5g16/7d",
  "g26/7g19/7g61/bg87/9dg32/bg29/bg44/7fffffbg17/bff7ffffffff3g16/7g25/bg34/9g20/bfffffbf",
  "fdffbffdg34/dg57/7fffff7g91/7fffffffff7f7fff7ff5ff7g43/7ffffffdg14/bg19/1fdfffffffffbg",
  "23/dg11/7g11/1fffff3fbg22/7fffffddfffffffffddg22/ddg11/5g22/dg30/dg17/ddg117/bfffbfbbf",
  "fbfffffffbg29/bfffffbfffffbg25/bfffffbfff1g13/bfbf5fffff5g23/77g68/bg49/bg232/"]

/-- Packed bitset 32 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask32 : Nat := sunMask% [
  "fffffffffbfbfdd9ffffbbfffffffbfdbbg11/dg21/ddg30/bfbffbg16/9f9g11/bg15/bf9fff9fffff5g1",
  "1/dg35/9g132/9dg10/9dg11/df3ff1ff3fffffffbg35/3fff3f9bg17/ddg29/dg10/dg65/5g44/7g68/bg",
  "11/bbg11/bg75/9dfffffbg83/bg131/9g29/dfffffdg34/dg63/7g103/7ffffffdff7g50/dg14/bg19/9f",
  "dfffffffffbg23/dg23/9fffff3fbg22/7fffffddfffffffffddg12/dg10/dg11/5g53/dg17/dg20/bg74/",
  "bg22/bfffbffbg40/bfffffbfffbfbg25/bfffffbfff9g13/bfbfdfffff5g21/bg50/bg29/bg273/"]

/-- Packed bitset 33 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask33 : Nat := sunMask% [
  "fffffffffbfffdd9ffffbbfffffffffdfbg11/dfffffffffddg10/dg31/bffffbg16/9f9g11/bg15/bf9ff",
  "fffffff7g11/dg35/bg132/1dg10/9dg16/1g10/bg30/dffff3fffffbg18/ddg29/dg10/dg47/dg17/5g44",
  "/7g32/dg24/bg23/bg87/9dfffffbg83/bg70/7g25/bg34/9g28/d9fffffdg34/dg47/bg15/3fffffbg23/",
  "bg13/bfbfffbfffbg56/5ff7g50/dg14/bg19/9fdfffffffffbg11/dg11/dg23/9fffff3fbg22/7fffffdd",
  "fffffffffddg23/dg11/5g22/dg30/dg17/dg118/bfffbffbffbfffffffbg29/bfffffbfffffbg13/bg11/",
  "bfffffbg17/bfbfdg382/"]

/-- Packed bitset 34 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask34 : Nat := sunMask% [
  "g13/ddfffffbffffffffbfdbg11/7g10/ddffffffffbfd5g35/bg16/9fdg27/bfdfffdfffff5g11/dg35/9",
  "g132/1dg10/9dg10/7df3ff9g10/bfffbg26/dffff3fffffbg18/dg40/ddg46/dg18/5g29/5g14/7ffdg29",
  "/dg35/bg11/bg10/7g77/bg47/bg42/bg14/7g55/7g60/9g28/d9fffffdg34/dg24/7ff7g19/bbg14/3ffb",
  "g26/bg13/bfffffbffffffbg47/7fffff5g11/dg41/dg14/bg17/bf9fdfffffffffbg17/dfffffdg23/9ff",
  "fff3g24/7ffffffdg22/7dg22/7g50/7ffdg17/dg14/7g17/bg62/bg22/bfffbffbg40/bfffffbfffffbg1",
  "2/7g35/7ffbfdg27/bg354/"]

/-- Packed bitset 35 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask35 : Nat := sunMask% [
  "ffffffff7ff3fd1fffff3ff3fffff3fd9g11/1ffffd9ffbfddff7fddffffd5g23/bg11/bff7g13/119fff7",
  "1ffff7fbfffdddfffffffffb99fffbdffff5dffff5ddfffd5g23/9dfff3fdfff19g124/999fff75df7ffff",
  "ffff99g10/39ffff9f73ffff77f3ff7g27/ddfff3fdfff19ff7g10/7ffdddg29/ddfff5f7ffdffdg40/ddf",
  "fdg14/77f55g16/dg12/5f7ffdff57f5ff77f5df5ff77f7g20/ddg10/7ff7g14/73f7fffbg11/bbfffffff",
  "ff73bffff7f7fffff7ff7ff7g27/bfffffff7fffbf7g14/bbfffffbg40/bg42/bg13/73f7ff7ff7ff73f7f",
  "f73g13/7fb7fffff7g14/7g49/bffff9dffff99dbg25/99fdbffdg34/9g24/7f77ffffffffdd77fffffffb",
  "9g10/3bf5fff1f53f7df57g10/dffffffbg13/bd9fffbffdfff9f57g14/5ffff7fff7f7fff7ffdg11/7fff",
  "ff5ff7ffffffffdfdfffffdg33/dg13/7g10/dfffffbfbf9f9fffffffffbffffffff7ff5ffdff1ffdffdg2",
  "3/9fbfff3fd5fffff7g11/77fd5d7fffddffffff7ffddg11/7d5fffffffffdfdfffffffff5g22/dfdfffff",
  "fdg21/df7fffff57ffffffffdg20/3ffdfdg34/bffffffdfffdf57g20/bffbfffffffdg11/bffdffd9fdff",
  "fffffffdfdfffdfdg20/99ffffbfffff9dg11/7bg11/bfbf7fbfff9fbg10/7bfffdfffff5g21/bg25/7g12",
  "/7ff7f3fffff7bff3g19/77fffff3f7g39/bffffbff7ffbbff7g119/bfbf9ffffdbfff7fff7f9fbg11/dff",
  "ffdff3f5fffff3fffff7dffffffffbg13/9d9fff3fffff1dff7"]

/-- Packed bitset 36 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask36 : Nat := sunMask% [
  "g11/3fd5fffffbffffffffbfd9g11/7ffffd9ffffddff7fffffffddg23/bg11/bg16/9f9g11/bg15/bf9ff",
  "fffffff5g11/dg25/dfffffffff9g132/ddg10/99g10/79ffff9g10/bg30/ddfff3fffff99g16/dddg29/d",
  "ffff7ffffdg47/dg18/5g29/5g14/7ffdg29/dg35/bg11/bbfffffffff77bg46/bg11/bg16/bffffffbg40",
  "/bg42/bg131/dg29/dfffffdg34/9g168/7fffffdg11/dg41/dg30/bfbf9f9fffffffffbg17/9fffffdg23",
  "/9fffff3g24/7fffffddg10/dg11/7dg10/dg11/5g24/dg28/dg17/dg95/bg22/bffffffbg40/bbffffbff",
  "fffbg25/bfffffbfff9fbg10/7bfffdfffff5g65/bffffffbg29/bg41/bg10/bbg126/bfffffbg11/bg74/"]

/-- Packed bitset 37 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask37 : Nat := sunMask% [
  "ffffffff7ff3fddfffff3ff3fffff3fd9g11/7ffffd9ffbfddffffddffffddg23/bg11/bff7g13/11dfff7",
  "1g10/dddfffffffffbfdffffdffff5dffffdddfffd5g23/9dfffbfdfff19g124/99ffff75g11/9g11/7fff",
  "ff9ffffffff7f3g30/dffff3fffff19g16/ddg35/7ffffdg47/dg15/7ff5g16/dg12/5ffffdfff7f5fff7f",
  "ddffff77g22/ddg10/7g17/73fffffbg11/bg10/77g16/7g30/bg11/bg16/bbg46/bg42/bg125/ddffffdd",
  "fbg26/dffbffdg34/9g36/dg11/dg17/dfffffdg70/7fff7f7fff7g14/7fffffdff7g50/dg32/bfdfdffff",
  "fffffbg23/dg23/bfffff7g21/7fdfdfffffdg23/dg47/dg28/dffffffff7ffffffffdg20/3ffdg50/7g23",
  "/bfffffffdg11/bfffffddg11/dg28/9dffffbfffff9dg28/7fffffdg12/7ffffdfffff5g47/7g12/7ff7f",
  "bffffffbff3g19/77fffff3g52/bbff7g123/dffffdg24/dffffdff3g23/bg14/dg11/dff7"]

/-- Packed bitset 38 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask38 : Nat := sunMask% [
  "ffffffff7ffffddfffff3ffffffffbfd9g11/7ffffd9ffffddg10/d5g23/bg11/bg16/9fdg27/bfdfffbff",
  "fff5g11/dg29/bfdfff9g125/bddffff5dg10/9dg10/7dffff9ffffffff7fbg30/dg25/7fffdg40/dg47/d",
  "g18/5g29/5g14/7ffdg29/dg29/7fffffbg11/bg10/77g47/bfffffff7fffbg16/bg47/bg56/73ffff7fff",
  "ff7g29/7g14/7g60/dg28/9dfffffdg34/9g24/7ff7g10/7g27/3g26/bg19/bffffffbg47/7fffff5g11/d",
  "fdg39/dg13/7g18/bf9fdfffffffffbg17/bfffffdg23/9fffff3fd5g21/7f7ffffdg22/7dg22/7g31/dg2",
  "1/dfffffff7fffffffffdg71/dg23/bg22/bffffffbg40/bbffffbfffffbg12/7g22/dg12/7ffffdg66/7f",
  "f7g31/77fffff7g273/"]

/-- Packed bitset 39 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask39 : Nat := sunMask% [
  "ffffffff7fffff7fffff3ff3fffffffd9g11/1ffffddffffddg10/d5g23/bg11/bff7g13/bfdfffffffff7",
  "fffffdg11/bfdfffffffff5fffffdfffffdg29/bfdfff9g125/b9fffff5ff7ffffffffbg11/3fffff9ffff",
  "ffff7fbg30/dg70/dg47/dg18/5g29/5g10/7fff7ffdffff77g23/dg29/3fffffbg11/bg10/73g47/bg11/",
  "bg16/bbg46/bg168/dfffffdffbg26/dfffffdg34/9g24/7ff7ffffffffdff7g19/bbfffff1fffffdg20/b",
  "g14/ddfffbfffffffff7g44/7fffff5g53/dg36/dg89/dg29/dg47/dg28/dffffffff7ffffffffdg23/dg4",
  "7/dff7g23/bg73/bfffffbg12/7g22/dg12/7ffffdg66/7g34/77fffff7g176/bfbfdg15/bg13/dfffffff",
  "ff7g11/7fffffffffbg13/bfdfff3fffffbfff7"]

/-- Packed bitset 40 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask40 : Nat := sunMask% [
  "8f9f61193f380cff6f6a2f340c0f62880fa66eefe1080ff3991f355d7f700c4f200cff3fffffff092ff119",
  "3ffa2b2f6f0f0f23391f308f9f60f0afa8101f6f608f30049f24c44f6444cfe8888ffaf88fa544ef604c0f",
  "2084ff30ff8f22883ff1113f79501f608f0f2f108ff4dg18/88ff1140ff090fff454cff01f0ff39f1ffc5f",
  "6ff23eaff89cfffffffff01c2ff1113ff8f00ff89f0ff8100ff08fbf60f22f2888afef746f7cfcafb0f06f",
  "24fceff1002ff2802ff4c46f622e2f2004ff304faf2ffffff1f1ff78202f6f0f2f2454fff4ff9f71513f38",
  "d00f6f601f30450f22c00f24f4cf60400ff2e00f2ccfefeffffff36fff315f9f34446ff151bf78400f644f",
  "cf60520f2ffffffcf46f6c444f6ffecffccccffccccfe444dfe5557fffc44f744f7f6ccccfe666ff746fcf",
  "64446ffffffffcf44f654f4f77766ffbbfbffffffffaaaaffffaaffeeeefffaaafffefeffffffffefaaffe",
  "eeeffaaeafffaefffaafaffeeeefffbbbffbbbbffaffaffebaaff2affff667effa32fffffaaffa262fffa2",
  "2ff777fff2222ffaefaff666effbafaff226fff26faff222ffff333ffb6a2fff2f2ffab22g111/8f9fefc8",
  "afaff9dffffaafbf8c9fef8c8fafefefef888ffff8ffafccffff9d9fbfcfffbfffffff88afff99bfff8a8f",
  "efffffffd8fff4ff9fef202faea0ffef600fb52c0fa4f04fafe4cfe430fff6a01fa56c6feffffff735ffb7",
  "6fafa5e02ff5f13ffc300fef2f0fa43f0fa08fff71086f2fffffff644f70044f20c04f6f4ccf62004ffa88",
  "cfa5d57f7fffffffaeffb44fcfe2f2fff199ff78004ffffffff0104f2aafbfeaaaafffffffff600f34140f",
  "20c10f26e7ef60200ff2c00f24466f6ffffff00fff722faf22222ff1553f78300f600fff20114f20cf9f60",
  "4fff6c4f0f7fff8ff26f2f60ef0f644fcff04f1ff7df9f74ff6f604f8ff44fff704f8f6f4f2ff35f3f784f",
  "0f604f0f705f0f62ffffe0f42ff8f02f7ff22f3ffffff8f02f25f4ff60f02ff2ff2f24f66f62fc2f2fffff",
  "f2ffaf20fffff1f1bf78ff2f6fff6f6ff03f20bfff6004ff2fffffff64ffb646ffe084ff24c4ff688cfff2",
  "c4ff3444ff62fcffa104ff3ffffff004fff115ff780fff600fff2215ff219f9f72f22f28a88fef600f3236",
  "2f20800f2c44cf60000ff2800f64546f6f1d1ffffffff11fff7ffffff111bff8f44fe00f0f24544f6fffff",
  "f2623f28808f6ff00f3f262f20ff4ffffffff0000ff3911f3ffffff00d0fa00cff3f1f8f20052ff3193f78",
  "000f608f0f23111f3ccfdffffffffcc44f6f666f75f55f76d44f6ffffffccccff6e66f654c6f7fffffff64",
  "ff744fcf64446ffffffffc464f744f4ff4544f6fbfff7f342f2f2f0f6f604f3f240f2fa00f6f66cf6f200f",
  "fff00f2f64efef2c0f2f64ff3f6f8f2f2f2fff3f3fff201f7f2f8f2f340f6"]

/-- Packed bitset 41 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask41 : Nat := sunMask% [
  "8f9f61193f380cff6f6a2f300c0f62880f266eef61080ff3991f355d7f700c4f200cff3fffffff092ff119",
  "3f7a2b2f6f0f0f23391f308f9f60f02f28101f6f600f30041f24c44f6444cf68888ffaf88fa5446f604c0f",
  "2004ff30ff8f22003ff1113f79501f600f0f2f100ff4dg18/88ff1140ff090fff454cff01f0ff39f1ff45f",
  "6ff23e2ff89cfffffffff0142ff1113ff8f00ff01f0ff0100ff08fbf60f22f2888afef746f78fcafb0f06f",
  "24f4eff1002ff2802ff4446f622e2f2004ff304faf2ffffff1f1ff78202f6f0f2f2454fff0ff9f71513f38",
  "500f6f601f30450f22c00f24f4cf60400ff2e00f2ccfefeffffff36fff315f9f34446ff1513f78400f644f",
  "4f60520f2ffffff4f46f6c444f6ffecffccccffccccfe444df65557fffc44f744f7f6ccccfe666ff746fcf",
  "64446ffffffffcf44f654f4f77766ffbbfbffffffffaaaaffffaaffeeeefffaaafffefeffffffffafaaffe",
  "eeeffaaeafffaefffaafaffeeeeffbbbbffbbbbffaffaffabaaff2affff6676ffa32fffffaaff2262fffa2",
  "2ff777fff2222ffaefaff6666ffbafaff226fff26faff222ffff333ffb622fff2f2ff2322g111/8f9fef88",
  "afaff9dffffaafbf8c9fef8c8fafefefef888ffff8ffafccffff9d9fbfcfffbfffffff88afff99bfff8a8f",
  "efffffffd8fff4ff9fef202fae20ffef600fb5240fa4f04faf64cfe430fff6a01fa5646feffffff735ffb7",
  "6fafa5602ff5f13ffc300fef2f0fa43f0fa08fff71006f2fffffff644f70044f20804f6f44cf62004ffa88",
  "cfa5557f7fffffffaeffb44fcf62f2fff111ff78004ffffffff0104f2aafbfeaaaafffffffff600f30140f",
  "20c10f2667ef60200ff2c00f24466f6ffffff00fff722faf22222ff1553f78300f600fff20114f20cf9f60",
  "4fff684f0f7fff8ff26f2f60ef0f644fcff04f1ff3df1f74ff6f604f0ff44fff704f8f6f4f2ff35f3f784f",
  "0f604f0f705f0f62ffff60f42ff8f02f7ff22f3ffffff0f02f25f4ff60f02ff2ff2f24f66f62fc2f2fffff",
  "f2ffaf20fffff1f13f78ff2f6fff6f6ff03f20bfff6004ff2fffffff64ff3646ff6084ff2444ff688cfff2",
  "c4ff3444ff62fcff2104ff3ffffff004fff115ff780fff600fff2215ff219f9f72f22f28a88fef600f3236",
  "2f20800f2444cf60000ff2800f64546f6f1d1ffffffff11fff7ffffff1113f78f44f600f0f24544f6fffff",
  "f2223f28000f6ff00f3f262f20ff4ffffffff0000ff3911f3ffffff00d0f2004ff3f1f8f20052ff3113f78",
  "000f600f0f23111f34cfdffffffffc444f6f666f75f55f76d44f6ffffffccccff6e66f65446f7fffffff64",
  "ff744fcf64446ffffffffc464f744f4ff4544f6fbfff7f342f2f2f0f6f604f3f240f2fa00f6f66cf6f200f",
  "fff00f2f646f6f2c0f2f64ff3f6f8f2f2f2fff3f3fff201f7f2f0f2f340f6"]

/-- Packed bitset 42 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask42 : Nat := sunMask% [
  "fdffffffdff3f5dffff7fff7fffffffddffbf7fffff5dffffdfffbf5dff7f5dff7f5dg10/5ffffffdg10/5",
  "ffffffdffb99ffffbfdbfbfffffff7fdf7ffffffdd5df7dd5dff99ffffbfd9fbd5dff7f5d9ff995fffdffd",
  "ffb9bbffd31bf79df9ffd9f9fff999g110/bbfff7ffffffbfbffff7g10/3f3ff3ffffffb37fff3fffff7ff",
  "ff733ffff337fffbffffbffffff3f7ff7fffffff3g10/dffff77f5ff7dd5dfffffdf7ffffff7d5df75f7df",
  "fd55fff7f5ff7ddg10/77g10/55ffff555ff7ffffffddfdffddfdg16/ddfffffdfffffffffdffffffddfff",
  "ddffffdfdfffdfffffdddg11/dg16/dffffdg24/bg17/bbg17/bffffffffbffbg11/bg10/bfffbfbffffff",
  "bffffbffffbffff7f7fffb7fffffffbfffffffffb7bff77ffffb37fffbffbff77ffffbbfbfff37fffbffbf",
  "f337ffff37bffffbbfff3fbffbfbbg111/bffffffdbfbff9dfffffbg21/9dfffffdffbfddffffff9g15/9f",
  "bfffffffff9f9g22/dg12/dffffffffdfddfffffdffdfdfffffddffdg13/dg15/dfdfffffddfffffdfffff",
  "dffdbffff3fdg12/dffffffffdf5dffffffffbb7fffbfddff5fdg27/9b9fff9b9fffffffff9b9dg115/7bf",
  "fffffdfdfffff9g11/bffdffdff9dfffffdf9f7dffff7ffffffddffff9ffdfffdfbfffdfff79ff9fffdfdf",
  "f9df9ffbfffff3f5fffbf5ffffffff3ffffffff1bf37f5ff7bf5fff3ffbf3ffffff3fdbf7ffffffbffbfb3",
  "fffff3f1ff7bffbg20/bfdg14/bffffff59ffff5f5ff7f9ffff3f7fff55dfff3fdfff13g10/11ffff155ff",
  "f99ffff55fffffddfffd9fff7ffffffdfbbfffffff7ffffff7bfbffd57ff7dffffffdfbffddg16/ddg10/5",
  "37bffdfffff7bfbg14/3f7bf79d19fffff9f3ffffff5ffdffffffff915fff3df9ffffffff31d9ff33fffff",
  "df9fb517bff3f9bffbd99ffddfdffb999fbfdg17/7g11/dfdf7ffffffdddfff7f7ff75ddff7fffffff75ff",
  "fddfdff577fffffffffddfdff55fdffdddffffbfffffffbfffff9fffffdfffffffffbfbfffffdfffbdffff",
  "fd9fbffdg20/bfbfbfffffbfffbd9fffbf9fffbdfff"]

/-- Packed bitset 43 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask43 : Nat := sunMask% [
  "g11/3f7fffff7fff7g19/7fffffffffbf7fff7f7g17/7g47/7fff7g12/dfdfff9bffffffdffbd7dff7f7ff",
  "ffdf5g10/bg10/9ffffffbfffffbdg130/7g10/bg11/b37g14/7b3ffffb3g29/3g133/dg47/dg11/dg65/b",
  "g26/bffbg26/bffffffffbffffbg24/bg11/bffffffffbbg17/bfbffffffffbg20/bfffbffffffbbg125/d",
  "fffffbg21/bdfffffdfffffdffffff9g15/bg11/bfbg44/dg11/dfdfffffdfffdg13/dg30/dfffffdffdg2",
  "0/dffffffffdffdg10/7fffffdfffdfdg47/ddg125/dg59/dg17/dg11/dffbfffff3g16/3fffffffffbfff",
  "fffffbfdffffffff3ffffff3fdbg50/bg23/5fffff5fdff7ffffffff7fff57ffff3fdffff3g10/73g10/9b",
  "ffff57ffffffdffffffff7g35/7g55/bfbg19/7g18/7g11/bb7g15/3ffbfffbfffffffbff7f7fffffffffb",
  "ffbfffffffffbbbg125/dfffffdg11/bfffffffffbffffffdffbffdg34/bfffffbf9fffbdfff"]

/-- Packed bitset 44 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask44 : Nat := sunMask% [
  "g11/bg11/7g29/bf7fff7g37/7fffffffffbfbffffffdffbg11/7g14/dffffbfffffffffbf7fff7fffffff",
  "f5g10/bbffffbbg10/bfffffbdg154/77g14/7ffffffff7g28/7g169/dg11/dg11/dg95/bg11/bg10/bg12",
  "/bffffbg11/7ffff7g54/7g28/7g126/dfffff9dfffffbg21/bg12/dffffff9g15/bg13/9g22/dg24/dg10",
  "/dfffffdg17/dg30/dfffffdfffbg41/b7g40/bg17/bbg126/dg77/dfffffdfffffdg10/5fffff5fffffff",
  "f3g14/5ff7ff5ffffffbf3fffffffffbg11/bg10/bg29/dg29/5ff7ffffffff7ffff7g23/3g17/7ffffffd",
  "g41/7ff7g74/7fffff19g17/dfffffffffb5g18/9g11/bffff7g12/9fffffdfffb9dg35/dg10/dfffff7ff",
  "7ffdff7ffffffffdg24/dfff7fdffffdg18/9g17/bfffffffffbffffffd9fbffdg42/dfffbdfff"]

/-- Packed bitset 45 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask45 : Nat := sunMask% [
  "g11/bf5dffffffff7fffffffddg10/5dffffdfffbf5dff7f7dffffddg28/dffffffdg26/7fffffffdddfff",
  "ffffff9ffffffdffbf5dff7f7ddfffd5g24/dfff9fdfff9dg125/bg17/bg10/b7g14/7f3g35/3g18/7ffff",
  "dddfffffff7g19/dffffff5ff7fdg41/dfdfffdg18/ddg15/dg11/ddffffdfffffdffffffddg28/dffffdg",
  "24/bg17/bg59/bg11/bg64/bg42/bg125/ddg34/dffbffdffffffdg27/9fdg58/dfffffdg90/dg10/7ffff",
  "fdfffffdg47/dg124/dfdg33/dfff7fffff7g33/dfffdg24/dffffffff3ffffffff9g20/3g77/bfffffff9",
  "g11/9g11/dffffffdg28/dfffffdfffffddg52/dfffffdg60/7g14/3g19/37g58/bbg126/dg15/bg18/dff",
  "bffdg34/bdffffbfdfffbdfff"]

/-- Packed bitset 46 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask46 : Nat := sunMask% [
  "g11/bg11/7g19/7dffffffffbf7dff7f7fff7ffdg38/bf9fffffffffbg11/7fffffffddg10/9fffffffffb",
  "f7dff7f5ffffff5g22/dfffff9fffffb9g154/77g14/7f7ffffff7g28/7g149/dg11/ddffffdg11/dfdg28",
  "/dffffdg42/bg59/bg11/bg11/7g59/7g148/bfffffffffbffddg37/bffdffffffdg27/9fdg58/dg47/dff",
  "ffffdg41/dg10/7g186/dg33/dg43/dfffdg24/dffffffff3g29/3g11/7g65/bfffffffdg59/dg12/dg52/",
  "dg66/7g14/7g19/b7g58/bbg126/dg37/bffdg34/bfdfffbfdfffbdfff"]

/-- Packed bitset 47 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask47 : Nat := sunMask% [
  "g109/affffff7ffeg11/3fffffffefffefffffefafffffffffafefffefefff2ff7ff3fffffffbbffffb3ff",
  "7ff7ffffafffffbbg112/efff6fffffffefffeg25/e7ffffeffffff7ff7ffffffff7ff7g14/7ff7ff7ffef",
  "eg133/efffffefffffffffcfffffffdfffdfffffcfcfffffffffcfcg11/dg17/cfffcg11/bg19/efffffff",
  "ffabffffffeg15/efefffbg23/bbfffffbg10/bbg11/7g40/eg18/7g11/7g18/7g117/8ffffffdfffff9df",
  "ffffefffffffffafffbfffefff8bffffffffbfedffffffdfbfffffbfffffffbdg12/cg10/9ffffffdffff5",
  "ffffefffffffeg11/dg10/1ffffa7dfffefeg22/3fffff1fffff1ffffafdfffbfcfff8g29/cbg10/83ffff",
  "8ffffff7g16/dffffff3ffff9ffffff3g10/9bg112/efffefffffffffdg15/efdfefffcg11/dfffffefffc",
  "g23/dfffffffcfefcfffffdfcg10/7fffff56fffffff3g14/5ff7ff1ffffff6f3fffffffff6f3g20/1ff7f",
  "ffeg22/dg22/9ffffff5g11/7ff3fffff7fffffbff5ff7ffffffff5ffff95g22/dfdfffffffffedcfefffe",
  "g16/5ef7fcdffffc74f6fffeg15/dg12/dfffff5cfefffffffffeg10/7ffeff1df6g25/81ffff9f5f7ffff",
  "fff8f5fefffff7fffdfffb5ffffdd7ffff1dfffef5fff99dg16/55f7fff6f7fffffffddcfffffffffcdfff",
  "ff7ef6fed7f7g32/7cfffcf5ffffdg16/efcfefffefbfffffffb9cfffffdfefbbffffffdfbffdefeg32/bd",
  "fffafdffffdfff"]

/-- Packed bitset 48 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask48 : Nat := sunMask% [
  "g109/bg41/bfffffffffbg11/7fffff3fffffffbbffffb3g10/bg162/7g11/7ff7ffffffff7g17/7ff7g17",
  "7/dg11/dg11/dg17/dg15/bg59/bg23/bbg16/bbg11/7g59/7g11/7g18/7g124/dfffffddg27/bg12/dfff",
  "fffdg15/bg13/dg10/dg11/dg24/dg10/dffffffdg34/dg12/dfffffdg233/dg17/dg17/dg41/dg11/dg10",
  "/7fffff57fffffffbg14/5ff7ff5ffffff7f3g32/3ff7g26/dg29/5g11/7g20/7g14/7g59/7ff7g74/7fff",
  "ff1dg28/5ffffff5fffffffffbf5fffffff7fffffffb7fffffd7fffffdfffff5fffb9dg16/d5g17/dg10/d",
  "fffff7ff7ffdff7g33/dfffff5ffffdg18/dfffffffbfffffffffdfffffffffbfffffffdfbffdg36/dfffb",
  "fdffffdfff"]

/-- Packed bitset 49 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask49 : Nat := sunMask% [
  "g116/7ffeg31/ag17/efffefffff7g14/3fffff7ffffag135/eg26/7g23/7ff7g14/7fffff7ffeg163/dff",
  "fffffcfffffffffcfcg11/dg17/cfffcg65/eg30/bg16/bg12/7g59/7g30/7g124/dfffffdg28/8g12/dff",
  "ffffdg29/cg17/dffff5g24/dg10/5ffffffdfffeg30/5fffff5ffffefdfffffcg219/eg31/dg17/dfffff",
  "ffffcg31/cfffcfffffffcg10/7fffff57g22/5ff7ff5ffffff7g34/3g29/dg29/5g29/7g17/5g22/dfdg1",
  "0/defeg20/7ff7fcffffff74g34/dfffff5dg11/eg10/7fffff1ff6g43/cfffefffff7g14/dfffff5ffffe",
  "fffffbg18/d7f7g15/dg10/dfffff7eg41/efffdf5g21/efefeg15/cfffffffefbg12/dg36/dfffafdffff",
  "ffff"]

/-- Packed bitset 50 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask50 : Nat := sunMask% [
  "g109/bg41/bg35/bbfffffbg10/bfffffbbg358/dg11/dfffffffdfffffffffdfdg33/dg114/bg220/bfff",
  "fffdfffffddg27/9g12/dffffffdg15/bg13/dg22/dg24/dg10/9ffffffdg28/bfffffdfffffdffffbfdff",
  "fbfdfff9g29/dbg10/9bg35/bg22/bbg126/dg17/dg17/dg41/dfffdfffffffdg16/dffffffffbg14/dfff",
  "ff9g41/9g29/dg22/9ffffffdg47/dg64/dg78/9dg27/99ffffffdfffffffff9fdg15/bffffffdg12/dg22",
  "/ddg15/dddfffffffffddg52/dfdffffdg18/dg15/bdg23/dg36/dfffbfdffffdfff"]

/-- Packed bitset 51 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask51 : Nat := sunMask% [
  "g109/efffffffffeg19/efffffffffefeg15/efefffeg20/bg10/affffffbg128/eg77/eg151/eg11/dfff",
  "ffffcfffffffffcfcg11/dg17/cfffcg65/eg30/bg17/bg220/effffffdfffffdg28/cg11/eg96/9g41/df",
  "ffffdffffbfffffbg251/efdg17/dfffffffffeg31/cfffcfffffdfcg16/dg23/dfffffdg41/dg29/dg22/",
  "dffffffdg47/dg22/dg13/efeg25/cfffffffcg41/dg11/eg13/eff9ffeg25/cdg16/dfffeg20/dfffffdf",
  "fffeg41/dfcfffffffffcfffffffeg41/efffdfdg21/efefeg13/bdefffffffeg51/dfffafdffffffff"]

/-- Packed bitset 52 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask52 : Nat := sunMask% [
  "ffffffffbffbffffffffbffbfffffffd9g10/d9ffffd9ffbfddffffddffbfddg23/bffffdffffffbg11/bf",
  "fff31dffff1ff7f77ffffdddfffffffff9fdffffdffff5dff7fdddfffd5g23/9dfff9fdfff19g23/9fffff",
  "7fffffbg12/dg22/dg23/9dfffffdffffdg17/dfffff7ff7g20/7ffffddffffffff7f7g30/dffff5g24/7f",
  "ffff5ff7f7fffffddg10/55fffff5ff7fdg11/7g29/dfffffdg17/75dg15/dg11/55ffffdfff7f5fff7fdd",
  "dfff77g23/dffffdfdfff7g18/bfffffbg11/bg17/bg41/bg11/bg11/7ffff33fffffbg10/bbg28/bfffff",
  "77g161/ddfffffffbg26/dffbffdg34/9fdg25/bffffffffdg22/b9fffff9ffbffdg34/bddfffbg30/5ff7",
  "f77ffffdddg10/7ffffddffffffff7g31/dfdfffffffff7dg36/dg19/bg69/dg33/dfff7g13/dg23/dfdff",
  "fdg24/dffffffff3ffffffffdg20/3g11/3g38/dff7g23/bfffffff9g11/dfffffddffffdffffffdffbffd",
  "g22/dfffff9fffff9dg11/7g22/dg12/7ffffd7ffff5g47/7g12/7ffffbffffff3ff3g19/b3ffffb3g14/b",
  "g31/bfffff3bff7g119/bfbfdffffdffff77ffffbg11/77dffff5ff7f7dg11/5g22/bddfff3fdfffbdfff"]

/-- Packed bitset 53 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask53 : Nat := sunMask% [
  "g11/bg11/bfffffffddg11/dffffdfffbfddffffddffffddg28/dg23/b9dffff9g10/dddfffffffffbg11/",
  "ddffffdddfffddg23/ddfff9fdfff99g125/dg77/dffffdg30/dg34/dg41/dfffffdg18/ddg15/dg12/dff",
  "ffdfffffdfffffdddg28/dg29/bfffffbg11/bg59/bg11/bg16/bbg46/bg168/ddfffffffbg29/bffdg34/",
  "9fdg34/dg71/ddg34/dg11/ddg59/dg10/dg56/bg69/dg33/dg43/dfffdg24/dffffffffbffffffffdg20/",
  "bg50/dg26/bfffffff9g17/dfffffdffffffdg28/dfffff9fffff9dg34/dg17/dfffffdg65/bffffffbffb",
  "g25/bg179/bfdffffdg10/bg24/dg34/bddfffbfdfffbdfff"]

/-- Packed bitset 54 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask54 : Nat := sunMask% [
  "g128/dg10/dddfffffffffdg12/dffffdfdg28/dffffdfdffffdg125/dg34/dg42/dffffdg149/dg11/ddf",
  "fffdfffffdfffffdfdg28/dffffdg30/bg11/bg71/bg23/bg10/bg29/bg168/ddg40/dg34/9fdg34/dg23/",
  "9fffffbg40/bdffffbg41/dfdg15/dg43/dg137/dg77/dg28/dffffffffbffffffffdg32/bg65/bfffffff",
  "9g17/dg15/bg25/dfffffbfffff9dg52/dg78/bffbg20/bffffbg15/bg165/dffffdg10/bg24/dg34/bddf",
  "ffbfdfffbdfff"]

/-- Packed bitset 55 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask55 : Nat := sunMask% [
  "g121/b9dffff9g10/ddg12/dg10/dffffdddffffdg28/bfdfffb9g23/9g71/ddfffffdffffdg17/dg77/dg",
  "59/dg10/dg47/dg18/dg16/dg12/dffffdfffffdfffffdddg28/dg29/bfffffbg11/bg59/bg11/bg16/bbg",
  "46/bg168/dffffffffbg32/dg34/9g36/dg23/bg11/dg35/ddfffbg41/dg109/dg89/dg77/dg28/dffffff",
  "ffbffffffffdg32/bg38/dg26/bfffffffdg17/dfffffdffffffdffbffdg22/dg11/9dg34/dg17/dg285/b",
  "fbfdffffdg10/bg13/dg10/dg34/bddfffbfffffbdfff"]

/-- Packed bitset 56 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask56 : Nat := sunMask% [
  "g338/dg34/dg42/dg35/dg10/ddg22/dg47/dg35/dg12/dffffdfffffdfffffdddg28/dg29/bfffffbg83/",
  "bg34/bbg28/bg168/dg41/dg34/9g36/dg23/bg47/ddfffbg43/dg59/dg137/dg77/dg28/dffffffffbfff",
  "fffffdg32/bg38/dg26/bfffffff9g17/dfffffdffffffdffbg25/dg11/9dg52/dg289/dg15/bg13/dg47/",
  "dfffbfdfffbffff"]

/-- Packed bitset 57 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask57 : Nat := sunMask% [
  "g338/dg29/dffffdg36/dfffffdffffdg149/dg11/dfffffdfdfffffffffdfdg29/dfffdg114/bg34/bbg2",
  "8/bg168/dg41/dg34/9g60/9fffffbdg34/dffffbdffffbfdfffbg35/dbdfffffffffdbdfff9bdg41/dfff",
  "ffffffbbg126/dg17/dg15/dfdg41/dfffdfffffdg18/dg17/9g11/9g20/bg20/dg52/9dg16/dg15/bg20/",
  "dffffdfffffbfffffbg19/dg27/dfdfffdfdg41/dfffffffffdg18/9dg27/d9dfff9bdg11/dfbfffffffbg",
  "12/dg12/dg23/dg15/dfdfffffffffdfdg45/dfdfffdfdg23/dg15/bdg23/dg34/bfdfffbfdffffffff"]

/-- Packed bitset 58 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask58 : Nat := sunMask% [
  "g338/dg34/dg42/dffffdg149/dg11/dfffffdg11/dfdg33/dg114/bg34/bg29/bg168/dg137/9fffffbg4",
  "1/dffffbfdfffbg35/dg11/dfffffdg181/dg17/dg15/dg43/dfffdfffffdg18/dg17/9g11/bg20/bg73/9",
  "g17/dg15/bg37/bg47/dfffffdg73/dg27/d9ffff9g13/dfbg33/dg23/dg15/dfdfffffffffdg49/dfffdf",
  "dg23/dg15/bg61/dfffbfdffffffff"]

/-- Packed bitset 59 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask59 : Nat := sunMask% [
  "g338/dg71/dg10/dg149/dg11/dfffffffdfffffffffdfdg29/dfffdg114/bg233/dg137/9fffffbg35/df",
  "ffffdffffbfffffbg35/dg11/dbfffffbg52/bbg144/dg17/dg41/dg28/dg17/9g11/bg20/bg20/dg52/dg",
  "33/bg20/dg64/dg78/9g28/d9g20/bg20/dg52/dfdfffffffffdg53/dfdg39/bg61/dfffbfdffffffff"]

/-- Packed bitset 60 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask60 : Nat := sunMask% [
  "g338/dg34/dg42/dffffdg149/dg11/dfffffdg11/dfdg33/dg114/bg34/bbg28/bg168/dg76/9g60/9fff",
  "ffbg41/dffffbfdg41/dfffffffffdfdg47/dg137/dg77/dg28/dg17/dg32/bg73/ddg16/dg15/bg25/dg6",
  "5/dg101/ddffffdg73/dg15/dfdfffffffffdfdg45/dfdfffdfdg23/dg15/bg61/dfffbfdffffffff"]

/-- Packed bitset 61 in the quad geo1r07neg z certificate. -/
noncomputable def certificateQuadGeo1R07NegZMask61 : Nat := sunMask% [
  "g338/dg29/dffffdg47/dg149/dg11/dfffffdg11/dfdg33/dg114/bg34/bbg28/bg168/dg137/9g47/dff",
  "ffbg53/dfffffdg288/dg17/9g11/bg20/bg74/dg32/bg85/dfffffdg53/dg47/ddffffdg157/dg39/bg61",
  "/dfffbfdffffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R07NegZMask0
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R07NegZMask1
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := (sunMask% ["g2160/"])
private noncomputable def m7 : Nat := certificateQuadGeo1R07NegZMask2
private noncomputable def m8 : Nat := certificateQuadGeo1R07NegZMask3
private noncomputable def m9 : Nat := certificateQuadGeo1R07NegZMask4
private noncomputable def m10 : Nat := (sunMask% ["g2160/"])
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := certificateQuadGeo1R07NegZMask5
private noncomputable def m13 : Nat := certificateQuadGeo1R07NegZMask6
private noncomputable def m14 : Nat := certificateQuadGeo1R07NegZMask7
private noncomputable def m14c0 : Nat := certificateQuadGeo1R07NegZMask8
private noncomputable def m15 : Nat := (sunMask% ["g2160/"])
private noncomputable def m16 : Nat := (sunMask% ["g2160/"])
private noncomputable def m17 : Nat := certificateQuadGeo1R07NegZMask9
private noncomputable def m18 : Nat := certificateQuadGeo1R07NegZMask10
private noncomputable def m19 : Nat := certificateQuadGeo1R07NegZMask11
private noncomputable def m20 : Nat := certificateQuadGeo1R07NegZMask12
private noncomputable def m21 : Nat := certificateQuadGeo1R07NegZMask13
private noncomputable def m22 : Nat := certificateQuadGeo1R07NegZMask14
private noncomputable def m23 : Nat := certificateQuadGeo1R07NegZMask15
private noncomputable def m24 : Nat := certificateQuadGeo1R07NegZMask16
private noncomputable def m25 : Nat := certificateQuadGeo1R07NegZMask17
private noncomputable def m26 : Nat := certificateQuadGeo1R07NegZMask18
private noncomputable def m27 : Nat := certificateQuadGeo1R07NegZMask19
private noncomputable def m28 : Nat := certificateQuadGeo1R07NegZMask20
private noncomputable def m29 : Nat := certificateQuadGeo1R07NegZMask21
private noncomputable def m30 : Nat := certificateQuadGeo1R07NegZMask22
private noncomputable def m31 : Nat := certificateQuadGeo1R07NegZMask23
private noncomputable def m32 : Nat := certificateQuadGeo1R07NegZMask24
private noncomputable def m33 : Nat := certificateQuadGeo1R07NegZMask25
private noncomputable def m34 : Nat := certificateQuadGeo1R07NegZMask26
private noncomputable def m35 : Nat := certificateQuadGeo1R07NegZMask27
private noncomputable def m36 : Nat := certificateQuadGeo1R07NegZMask28
private noncomputable def m37 : Nat := certificateQuadGeo1R07NegZMask29
private noncomputable def m38 : Nat := certificateQuadGeo1R07NegZMask30
private noncomputable def m39 : Nat := certificateQuadGeo1R07NegZMask31
private noncomputable def m40 : Nat := certificateQuadGeo1R07NegZMask32
private noncomputable def m41 : Nat := certificateQuadGeo1R07NegZMask33
private noncomputable def m42 : Nat := certificateQuadGeo1R07NegZMask34
private noncomputable def m43 : Nat := certificateQuadGeo1R07NegZMask35
private noncomputable def m44 : Nat := certificateQuadGeo1R07NegZMask36
private noncomputable def m45 : Nat := certificateQuadGeo1R07NegZMask37
private noncomputable def m46 : Nat := certificateQuadGeo1R07NegZMask38
private noncomputable def m47 : Nat := certificateQuadGeo1R07NegZMask39
private noncomputable def m48 : Nat := certificateQuadGeo1R07NegZMask40
private noncomputable def m48c0 : Nat := certificateQuadGeo1R07NegZMask41
private noncomputable def m49 : Nat := certificateQuadGeo1R07NegZMask42
private noncomputable def m50 : Nat := certificateQuadGeo1R07NegZMask43
private noncomputable def m51 : Nat := certificateQuadGeo1R07NegZMask44
private noncomputable def m52 : Nat := certificateQuadGeo1R07NegZMask45
private noncomputable def m53 : Nat := certificateQuadGeo1R07NegZMask46
private noncomputable def m54 : Nat := certificateQuadGeo1R07NegZMask47
private noncomputable def m55 : Nat := certificateQuadGeo1R07NegZMask48
private noncomputable def m56 : Nat := certificateQuadGeo1R07NegZMask49
private noncomputable def m57 : Nat := certificateQuadGeo1R07NegZMask50
private noncomputable def m58 : Nat := certificateQuadGeo1R07NegZMask51
private noncomputable def m59 : Nat := certificateQuadGeo1R07NegZMask52
private noncomputable def m60 : Nat := certificateQuadGeo1R07NegZMask53
private noncomputable def m61 : Nat := certificateQuadGeo1R07NegZMask54
private noncomputable def m62 : Nat := certificateQuadGeo1R07NegZMask55
private noncomputable def m63 : Nat := certificateQuadGeo1R07NegZMask56
private noncomputable def m64 : Nat := certificateQuadGeo1R07NegZMask57
private noncomputable def m65 : Nat := certificateQuadGeo1R07NegZMask58
private noncomputable def m66 : Nat := certificateQuadGeo1R07NegZMask59
private noncomputable def m67 : Nat := certificateQuadGeo1R07NegZMask60
private noncomputable def m68 : Nat := certificateQuadGeo1R07NegZMask61

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [24159, 20, 45992, 38737, 17226, 114677, 81627, 31465, 111226, 22301, 54254, 121221, 50864,
    71879, 46151, 78106, 71888, 110169, 25442, 134223, 80630, 13722, 97349, 78908, 134249, 187365,
    29819, 126854, 105228, 97371, 113752, 39189, 166356, 122784, 80554, 72048, 274, 404, 101353,
    97432, 122208, 101283, 101390, 171091, 656, 39486, 137043, 111531, 631, 78857, 97483, 130859,
    22814, 193422, 78136, 145335, 79026, 141504, 135955, 18957, 34159, 97566, 6335, 67623, 168479,
    38942, 61214, 103723, 155396, 67914, 51195, 23537, 31803, 34470, 34548, 72094, 994, 53103,
    77182, 30888, 148439, 150081, 25899, 13939, 1208, 78114, 6006, 204219, 46845, 78350, 95533,
    76928, 164740, 32889, 40213, 120047, 20196, 46953, 81966, 105361, 81982, 98156, 15648, 144463,
    7123, 105376, 155483, 92323, 38990, 35027, 22818, 98562, 78837, 199059, 215224, 40973, 72689,
    161812, 131361, 72540, 124964, 195448, 119793, 121845, 149982, 9500, 105467, 7478, 29914,
    15676, 145619, 98997, 159513, 131488, 109326, 41928, 71017, 105929, 15913, 189571, 124289,
    170844, 96581, 139972, 53646, 95507, 161513, 148674, 190529, 104791, 87806, 2589, 158375,
    77391, 129865, 66346, 24627, 129615, 68943, 22339, 20806, 137489, 197942, 47501, 77108, 51827,
    68069, 142024, 188303, 106019, 119973, 188307, 103551, 51926, 25351, 47978, 56905, 87822,
    98862, 134510, 73555, 171133, 139939, 82591, 51501, 174101, 161232, 79053, 93038, 35660,
    55063, 8931, 24054, 71057, 68164, 54496, 1415, 153906, 60751, 135159, 146069, 9582, 115958,
    54769, 33613, 131806, 105915, 71037, 158444, 155643, 166142, 171193, 97807, 27268, 118791,
    103439, 73544, 73886, 63757, 63761, 36225, 162291, 115317, 131632, 79588, 87780, 71086, 78995,
    197368, 170634, 151547, 168626, 163631, 146749, 203809, 128800, 217636, 78041, 174537, 4497,
    80896, 118347, 93899, 145263, 161616, 179408, 176681, 202584, 11253, 138551, 44041, 172629,
    197996, 58276, 144265, 182263, 4713, 162214, 44100, 185400, 88952, 170778, 107283, 58323,
    180032, 58346, 28751, 58379, 152087, 90402, 186969, 196560, 195773, 11791, 219656, 4892,
    44451, 220135, 187897, 107475, 125158, 4949, 153485, 147023, 107593, 133352, 139667, 133416,
    75426, 100392, 187061, 218937, 190347, 215742, 172907, 12237, 139994, 147378, 187075, 19302,
    117512, 123928, 192859, 100691, 221496, 201726, 187319, 75887, 143237, 48943, 84342, 108108,
    130409, 170435, 84579, 211846, 133943, 196413, 118733, 121180, 181186, 141460, 189658, 162825,
    78768, 76262, 79933, 152833, 202734, 108502, 152898, 208267, 215156, 45773, 49085, 209479,
    49114, 89931, 77836, 19350, 103259, 200502, 195732, 45900, 143592, 214439]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [5490]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5490]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [13535, 158140, 17353, 81174, 55643, 29853, 55705, 141648, 134744, 53198, 348, 29729, 5708,
    46076, 13688, 33787, 76508, 18760, 6221, 6793, 125641, 200354, 54550, 171050, 46499, 46772,
    6855, 148477, 104651, 67800, 76673, 25513, 39821, 6340, 171056, 136421, 67586, 30804, 487,
    148967, 6657, 52531, 111252, 54035, 144725, 158363, 14125, 51035, 111509, 66074, 62920, 46328,
    59620, 80761, 169039, 15145, 92919, 20052, 80273, 134862, 55451, 1066, 96935, 14242, 134400,
    49675, 35022, 49322, 47180, 60487, 34774, 39148, 154528, 150450, 1454, 177291, 91343, 56488,
    25311, 15075, 81986, 103982, 197137, 157547, 80831, 137227, 51480, 102396, 30383, 166598,
    63802, 8964, 17381, 150051, 46486, 5895, 97664, 23579, 150069, 78947, 85860, 22909, 86620,
    111730, 32858, 126950, 125946, 17790, 144106, 32035, 145661, 26613, 103962, 174802, 114113,
    81261, 121805, 178516, 124673, 72789, 29984, 98672, 122910, 115653, 98222, 153855, 219761,
    159621, 169068, 72966, 157524, 17914, 131516, 26840, 104821, 92254, 143799, 173842, 105744,
    86831, 14841, 20931, 195431, 90683, 114241, 47110, 49945, 48047, 101944, 14903, 102470, 27280,
    137564, 79562, 61544, 42009, 2248, 18328, 48079, 2265, 22066, 87764, 183528, 168349, 32268,
    21015, 41623, 43711, 169639, 127183, 170877, 210692, 186894, 186899, 11209, 109666, 132990,
    148225, 202613, 95061, 158910, 105002, 185467, 190317, 192809, 111025, 172975, 107843, 173027,
    149357, 170214, 89467, 212124, 107938, 192154, 180773, 217585, 113337, 75913, 77800, 220349,
    13203, 205488, 100961, 220765, 101011, 79942, 195648, 212207, 216963]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [5490]
private theorem eq5 : m4 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [5490]
private theorem eq6 : m4 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [55384, 130776, 5563, 5550, 25431, 25489, 33730, 76517, 139930, 92136, 49456, 19564, 22551,
    39381, 32516, 25559, 19735, 97571, 134283, 62987, 5939, 6426, 39804, 19916, 85023, 110208,
    56662, 35817, 179369, 68801, 8148, 34412, 91319, 25906, 72306, 85761, 59878, 111712, 22913,
    87410, 150508, 87020, 7870, 24583, 67312, 124775, 96369, 114238, 47137, 202872, 21262, 107694,
    29079, 107895, 162448, 65618, 183284, 221892, 197678, 108567]
private theorem eq7 : m4 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [55376, 25431, 46058, 76537, 139924, 92136, 22551, 33706, 101329, 76517, 49456, 19735, 26037,
    39381, 153568, 25906, 35817, 179369, 34525, 62987, 5938, 39281, 39804, 130263, 54834, 118849,
    56662, 87020, 92995, 97684, 34412, 91319, 72306, 25874, 181607, 85761, 59878, 111712, 26294,
    7298, 22913, 147992, 104760, 164717, 7870, 41918, 26864, 41999, 98841, 158058, 47137, 148212,
    202872, 21262, 74767, 188703, 29079, 107895, 138834, 162448, 65618, 45679, 108516, 221892,
    197678]
private theorem eq8 : m4 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [13535, 158140, 17353, 55643, 101329, 33706, 13840, 348, 46076, 76517, 86539, 141648, 33787,
    18758, 6221, 46772, 181607, 6793, 90042, 26037, 92136, 6236, 90467, 46499, 171050, 148477,
    139924, 125641, 6341, 22617, 6268, 104626, 76673, 5881, 158363, 54035, 35022, 51035, 55451,
    6820, 49474, 49675, 22120, 85761, 59620, 130263, 150460, 54834, 118849, 18096, 81946, 92917,
    92995, 46445, 111509, 60487, 66086, 5938, 34774, 115618, 167951, 7298, 141757, 80761, 155594,
    128399, 178516, 7870, 103982, 197137, 26840, 137227, 186746, 158058, 93145, 24759, 136593,
    60118, 103449, 27339, 17931, 8964, 18866, 1128, 33595, 23579, 150069, 78947, 85860, 90550,
    26154, 176733, 32858, 141742, 141834, 148488, 119616, 32035, 102132, 153270, 29984, 18142,
    87122, 219761, 42183, 72966, 157524, 144499, 41918, 54974, 105744, 26864, 14841, 90683, 73813,
    69317, 41999, 47110, 102396, 48047, 14903, 30383, 73856, 102470, 27280, 20989, 158074, 73092,
    32251, 176081, 176872, 168349, 105798, 32270, 43711, 127602, 210692, 102815, 186899, 148204,
    11209, 148212, 50122, 132990, 11307, 102915, 202613, 188147, 95061, 74767, 158942, 52972,
    205044, 133435, 80096, 111025, 188703, 172975, 29043, 149347, 138834, 143192, 201704, 75913,
    162448, 154189, 166327, 77800, 217430, 110578, 108516, 120762, 152930, 197678, 134113]
private theorem eq9 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 1, -4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [5490]
private theorem eq10 : m9 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5490]
private theorem eq11 : m9 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [55376, 81174, 17238, 13688, 49456, 153568, 5708, 90806, 46058, 76537, 187270, 76508, 136421,
    67800, 53198, 134744, 29729, 148967, 104651, 39804, 39381, 30804, 171056, 56020, 14125, 24322,
    39050, 14242, 134402, 46486, 1454, 122840, 56488, 15075, 179369, 15145, 81986, 92254, 8154,
    86280, 97684, 17381, 76837, 150051, 66074, 34528, 17984, 39148, 154528, 39821, 59878, 22909,
    26294, 111740, 92378, 126950, 149111, 17790, 104760, 177267, 164717, 91343, 56281, 91514,
    145657, 174802, 35817, 128451, 80831, 86831, 51480, 20931, 195431, 30074, 101903, 73824,
    166598, 126192, 79562, 61544, 63802, 47139, 41623, 197448, 148225, 114441, 185467, 89289,
    44741, 159337, 170214, 29079, 107895, 107938, 113337, 13203, 221892, 101011]
private theorem eq12 : m9 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [61760, 55376, 29833, 55703, 18698, 25489, 61026, 18811, 5708, 46058, 111491, 13625, 90630,
    111252, 76537, 19605, 62783, 92352, 19737, 101492, 32522, 39787, 61135, 141146, 24322, 62637,
    39042, 104651, 101481, 56281, 56488, 187450, 171145, 155753, 97684, 81646, 17387, 76837, 1066,
    154528, 39821, 111740, 1454, 149111, 177267, 137265, 128451, 19107, 8096, 41332, 195431,
    30074, 92987, 101654, 42009, 188943, 104736, 86280, 47670, 153377, 73649, 110964, 185467,
    44741, 214083, 109889, 217923, 129261, 216369, 173179, 78737, 157205, 214170, 221892, 175476]
private theorem eq13 : m9 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [47, 31502, 50297, 153138, 144121, 71879, 50325, 46171, 13848, 92136, 18758, 80630, 13722,
    38789, 50892, 33899, 55785, 17449, 29819, 134845, 61000, 140042, 71951, 46203, 157459, 33887,
    62783, 86539, 187365, 134746, 13625, 141144, 31570, 72094, 13939, 39042, 111511, 885, 35037,
    139265, 137053, 113767, 137000, 31845, 46379, 31957, 34298, 108858, 175556, 101481, 96838,
    110185, 30824, 18957, 104626, 155435, 34182, 76596, 46445, 1128, 33595, 79026, 51053, 34103,
    6236, 32650, 181607, 6341, 76837, 49474, 5881, 187381, 148337, 126854, 158187, 22617, 49410,
    56164, 5821, 53089, 22120, 24370, 46499, 24283, 76609, 62993, 155421, 17464, 95642, 34143,
    81646, 14537, 39189, 90467, 193047, 56104, 130939, 155396, 67589, 90021, 1022, 26078, 39038,
    34470, 80530, 32845, 24397, 53447, 40994, 24561, 137183, 139359, 128451, 59878, 131187,
    126921, 90550, 73111, 56390, 165668, 141834, 7031, 159394, 32755, 20196, 9492, 153906, 140506,
    111772, 137471, 112187, 111780, 131829, 78204, 78218, 109220, 54271, 72977, 9323, 51851,
    41918, 135188, 78980, 157541, 69271, 158444, 2341, 188919, 59696, 95488, 82017, 54829, 178176,
    174064, 122641, 145004, 26154, 61420, 35095, 98615, 24555, 135788, 24007, 149982, 18096,
    30945, 171688, 137151, 154375, 70813, 20262, 72862, 8346, 36361, 135141, 63381, 129596,
    162989, 140757, 78418, 82089, 7992, 21782, 66227, 112062, 66408, 60072, 142015, 68969, 15812,
    173572, 94864, 36524, 140356, 41860, 64012, 53403, 17886, 105977, 79398, 30038, 186684,
    172007, 158315, 155623, 71052, 9606, 87745, 187402, 92499, 92515, 20497, 187414, 52593, 1363,
    39932, 103527, 127795, 149862, 161123, 148488, 164740, 81293, 32122, 129615, 187428, 153288,
    141253, 187136, 31096, 103999, 154292, 140825, 24500, 9300, 14817, 71033, 51903, 176081,
    103449, 86280, 105798, 32270, 87780, 73649, 42083, 63143, 71726, 98562, 115618, 130263, 61432,
    215224, 171145, 21768, 182977, 147959, 91732, 63496, 36479, 36010, 122937, 112267, 51424,
    41928, 79473, 140839, 137420, 57248, 131632, 141765, 57269, 55063, 2324, 109380, 131923,
    82678, 177350, 42343, 57517, 187503, 208416, 61624, 177371, 42370, 187513, 201400, 106149,
    110904, 177436, 119307, 219113, 210534, 69844, 201416, 162086, 137914, 191984, 3543, 82926,
    172132, 187609, 27797, 42783, 209767, 187626, 137971, 187663, 132262, 209160, 93433, 212947,
    21226, 110389, 222324, 79601, 155012, 43312, 141589, 116634, 200514, 208045, 128782, 203742,
    180532, 107011, 178394, 74144, 55302, 77556, 4105, 203339, 19241, 127164, 215561, 160104,
    83387, 140857, 151720, 74237, 135989, 144563, 189083, 129701, 4289, 190830, 10906, 172461,
    187779, 93818, 193749, 43834, 110964, 99789, 187801, 138490, 33473, 189106, 178871, 11003,
    104885, 179723, 4665, 123553, 11314, 107283, 117177, 167309, 187305, 218450, 142770, 197463,
    74991, 213764, 91124, 144323, 196915, 187871, 187881, 169963, 44393, 129045, 203991, 133150,
    160575, 91496, 162738, 44418, 201644, 37561, 44490, 187897, 58612, 220524, 220023, 196238,
    28833, 182417, 28863, 149064, 194098, 5144, 140886, 221666, 18476, 52972, 184599, 33129,
    206819, 48787, 91444, 188559, 117529, 173127, 140916, 104400, 140937, 201704, 187977, 216093,
    189312, 59046, 208977, 195006, 12506, 12565, 120581, 140620, 76028, 108078, 156989, 198462,
    140634, 120643, 215915, 179213, 68390, 100810, 144713, 200916, 160952, 30610, 31011, 78721,
    29386, 197972, 118733, 12999, 143526, 70507]
private theorem eq14c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, -1, -2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [147700, 197630, 212859, 101076, 84918, 154916, 200510, 111202, 216968]
private theorem eq14c450 : m14c0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, -1, -2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, -1, -2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [5490]
private theorem eq15 : m14 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, -1, -4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [5490]
private theorem eq16 : m14 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, -3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13535, 24159, 18698, 13540, 158140, 61026, 153179, 101329, 68506, 348, 33706, 17226, 121223,
    55703, 18811, 70717, 54254, 46151, 78908, 71986, 76517, 25190, 97349, 32522, 134249, 114679,
    33798, 52485, 17353, 22301, 183762, 90560, 14399, 141504, 55510, 78136, 33923, 76634, 125767,
    23753, 6221, 404, 103649, 46772, 61214, 6833, 101353, 101492, 78114, 72048, 85761, 23537,
    66086, 165794, 102093, 153270, 153883, 161161, 168349, 150081, 77178, 6820, 49675, 23579,
    150460, 176825, 199059, 166433, 72689, 161812, 137265, 40241, 81966, 137111, 98156, 124467,
    76831, 15676, 70891, 41664, 35919, 161870, 47030, 8362, 73270, 8009, 14807, 63955, 71418,
    163081, 66504, 131550, 51863, 98495, 17931, 92352, 19945, 38882, 148439, 95507, 54834, 34850,
    131361, 155594, 40631, 102132, 169032, 162928, 67873, 176110, 206264, 147928, 71606, 178147,
    150580, 109287, 81312, 121903, 52685, 189751, 30244, 68979, 35551, 141175, 77108, 31114,
    157526, 197137, 41332, 92747, 87612, 131283, 14841, 155726, 137393, 51501, 137445, 176872,
    155753, 32986, 27534, 21207, 106724, 73988, 16222, 128707, 52093, 83349, 127352, 203214,
    132796, 126586, 93899, 182263, 188147, 158677, 133298, 178974, 84114, 133416, 152302, 138834,
    104376, 216369, 84342, 183088, 212172, 78737, 147655, 166327, 189658, 220346, 152833, 223009,
    66983]
private theorem eq17 : m14 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, -1, -4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [54001, 20, 45992, 17717, 76508, 33787, 38737, 53198, 33682, 149161, 14342, 50864, 33762, 18732,
    81627, 55690, 27505, 53646, 31341, 34421, 33534, 34766, 79309, 32858, 32770, 7478, 144463,
    85044, 71017, 36241, 35660, 24054, 133064, 133943]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, -1, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [54001, 60443, 17106, 33682, 50864, 33762, 34239, 17717, 136074, 38864, 111478, 18706, 14342,
    18732, 38946, 56058, 161541, 55690, 65880, 13904, 13644, 34635, 31341, 31725, 27505, 34421,
    62634, 70768, 5967, 49703, 51076, 168502, 154306, 79309, 111740, 126951, 131318, 35730, 78351,
    32770, 7478, 144463, 63225, 47842, 47448, 36241, 55234, 130161, 163583, 10837, 116914, 88774,
    138511, 123983, 12544, 33505]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, -3, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [20, 45992, 5708, 111226, 33787, 46058, 141648, 59620, 18706, 50864, 55690, 76537, 32694, 274,
    19605, 148477, 97684, 5959, 81719, 35129, 71017, 93038, 31341, 51039, 34774, 79309, 178326,
    85044, 155812, 47501, 72966, 26840, 53056, 35672, 24846, 4497, 100105, 205044, 75913, 216832]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, -1, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [54019, 101204, 18706, 5708, 62765, 19432, 86114, 19465, 46058, 34249, 65880, 241, 14342, 76537,
    38946, 5959, 52809, 14018, 62575, 55690, 19605, 34675, 85044, 23521, 13749, 153209, 70768,
    81719, 161541, 96054, 39315, 51076, 207592, 35129, 36241, 27505, 46296, 34635, 51039, 5969,
    49693, 81909, 168502, 77211, 186414, 26590, 144462, 63229, 26680, 63072, 131710, 8437, 20679,
    73345, 161201, 36570, 144522, 180288, 68121, 73904, 88774, 100105, 115087, 169940, 77706,
    139683, 194988, 12544, 183673, 201928]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, -3, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [13535, 18698, 46037, 18706, 17106, 13571, 13540, 158140, 76438, 55690, 61026, 101329, 21552,
    153179, 68506, 55703, 52485, 241, 65880, 19432, 19548, 78898, 17312, 18811, 136074, 22301,
    183762, 86114, 17353, 34437, 51076, 62787, 30841, 101492, 18857, 6880, 52809, 101353, 183064,
    78864, 55435, 62634, 70768, 5969, 56058, 81909, 78114, 92352, 31725, 1576, 38946, 23571,
    34675, 49693, 60554, 161541, 65933, 5959, 177188, 14342, 131318, 35181, 72751, 105357, 71418,
    144522, 27505, 51039, 836, 962, 49703, 111478, 114018, 51289, 53117, 150450, 54834, 102093,
    176825, 125954, 78351, 199059, 166433, 90929, 35129, 32901, 137109, 124672, 124467, 144462,
    162928, 41664, 162787, 15786, 57344, 35551, 161161, 141175, 163081, 69243, 31114, 157526,
    66504, 155726, 137401, 98495, 137445, 34701, 34635, 39099, 77178, 148439, 119500, 92591,
    128499, 111927, 135247, 168846, 161803, 168502, 26590, 51615, 163044, 79316, 31361, 40549,
    155594, 141228, 104791, 111948, 81966, 19107, 169032, 63229, 40299, 72821, 7146, 168541,
    73222, 8362, 120068, 178147, 20679, 150580, 73278, 120901, 189751, 78461, 109318, 8732, 3199,
    41332, 153365, 180288, 40910, 82101, 143808, 98507, 73904, 155728, 21015, 32986, 93156,
    216423, 87871, 198034, 64463, 188982, 91814, 177471, 177496, 16222, 128717, 157732, 52093,
    118996, 176238, 198288, 142623, 132786, 88774, 182263, 115087, 44165, 166241, 143048, 133298,
    185607, 182468, 77706, 139666, 139683, 152302, 130118, 138844, 115468, 187096, 123983, 12544,
    222437, 212785, 179452, 118697, 147655, 189658, 118952, 196455]
private theorem eq22 : m14 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, -3, -4) (1, 1, 0) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [54001, 24159, 30711, 60443, 33682, 121223, 33762, 25190, 130727, 32522, 38864, 76517, 6221,
    126886, 13904, 76634, 70717, 23753, 17717, 994, 61214, 97349, 150081, 66086, 78136, 79309,
    76831, 67873, 70891, 161870, 47448, 56871, 121903, 36509, 68979, 2793, 197137, 168349, 55234,
    106724, 171313, 163583, 83349, 126586, 116914, 223009]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, -5, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [23495, 24159, 33660, 60420, 30711, 60443, 29698, 49245, 101204, 76469, 33762, 121223, 25190,
    13904, 18732, 186, 175544, 17717, 55871, 78136, 114103, 35885, 97349, 51172, 994, 191269,
    153773, 144372, 76831, 36509, 26756, 52873, 138668, 133634]
private theorem eq24 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (3, -7, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [54019, 76469, 71986, 101204, 121223, 130727, 13749, 32522, 70717, 76537, 33923, 186, 46058,
    126886, 54254, 76517, 6221, 21918, 23753, 81719, 80164, 78136, 80282, 62032, 23537, 22141,
    144372, 40241, 35885, 121903, 2144, 197137, 97349, 49675, 72306, 153773, 92636, 63120, 40064,
    70840, 114103, 26680, 76831, 63072, 70891, 206264, 51672, 47030, 147928, 95821, 30244, 179381,
    36570, 121269, 131283, 14841, 68121, 51501, 205540, 168349, 17931, 126215, 83349, 203214,
    178974, 94601, 12486, 223036, 183673, 196690, 201928]
private theorem eq25 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, -5, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [25164, 17134, 54019, 32673, 60420, 19403, 76469, 13904, 32522, 33923, 81665, 186, 22316, 18732,
    21918, 80499, 126886, 137, 54564, 175544, 76537, 22141, 14079, 144372, 27031, 35885, 2144,
    31120, 80282, 62032, 153773, 55871, 92636, 63120, 70840, 26680, 63072, 51672, 73668, 147928,
    2027, 95821, 26756, 121269, 73443, 14841, 68121, 205540, 137573, 126215, 106071, 184542,
    133634, 223036, 183673, 186606]
private theorem eq26 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, -7, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [24159, 49157, 54029, 134141, 55376, 158140, 22551, 46151, 55643, 18758, 17226, 114677, 33706,
    78908, 153568, 25442, 5708, 46076, 46058, 348, 86114, 157469, 33960, 76537, 49410, 46772,
    39804, 24230, 167914, 181607, 24193, 96838, 1066, 35018, 23571, 14371, 34774, 34083, 187270,
    65933, 171091, 60560, 6707, 111509, 820, 34525, 150069, 393, 25687, 147859, 22661, 33893,
    127926, 39306, 33983, 166356, 104651, 80554, 80211, 78857, 6793, 26030, 39381, 81494, 18841,
    59620, 157446, 6976, 34381, 87255, 31308, 78136, 38976, 195207, 101262, 34249, 85761, 158363,
    155417, 140076, 183463, 49266, 56020, 76837, 97552, 111252, 97684, 38971, 137015, 38882,
    134402, 5895, 72306, 47180, 17984, 124964, 32035, 178516, 36343, 121845, 18866, 26294, 49559,
    118849, 1454, 166433, 119616, 166379, 174802, 35817, 119793, 86798, 51342, 14790, 103982, 988,
    994, 22818, 167951, 108925, 141742, 141757, 149111, 122840, 166525, 80761, 56488, 114129,
    128451, 191759, 7123, 137149, 7870, 59878, 1415, 126950, 149885, 54736, 56468, 26646, 159387,
    101784, 179369, 47015, 155483, 40001, 145426, 162069, 90188, 124739, 95729, 49863, 2579,
    56826, 188124, 23102, 92917, 41446, 51905, 200824, 114238, 73824, 87721, 101944, 158058,
    159663, 103449, 86280, 131825, 78204, 73667, 150580, 47072, 35998, 129865, 119878, 114203,
    114012, 20771, 77392, 22339, 166583, 121885, 73334, 187136, 99038, 26737, 162271, 73345,
    154288, 41860, 63537, 161201, 36570, 35556, 207761, 72977, 104821, 173846, 78932, 119973,
    144513, 179516, 188307, 171165, 97807, 98862, 91697, 15416, 47631, 104691, 150677, 82492,
    193426, 42009, 2926, 130296, 18328, 20989, 158074, 162307, 104736, 86841, 106045, 49841,
    90101, 47397, 77956, 81295, 9504, 20638, 67060, 36395, 56751, 68910, 155760, 145396, 97023,
    146069, 150769, 31096, 154396, 186684, 87122, 157524, 77424, 188303, 63680, 26864, 87621,
    51480, 27502, 136593, 150690, 35616, 2248, 174101, 51956, 86261, 47670, 8964, 74127, 48463,
    156357, 165768, 128800, 28251, 19241, 139529, 16346, 43673, 86513, 174522, 188412, 186092,
    91400, 77596, 123467, 109639, 145263, 210692, 162202, 175060, 132990, 148225, 168662, 83584,
    58276, 4737, 162214, 220438, 54349, 112920, 95061, 129768, 156594, 74943, 161999, 75033,
    209685, 162364, 210075, 167348, 187881, 200543, 203991, 162738, 220135, 107475, 125158,
    147023, 168165, 37689, 143022, 174041, 5006, 107611, 200782, 135931, 92283, 5033, 31186,
    81388, 109833, 16546, 188476, 165008, 124352, 188489, 145611, 181543, 84142, 133416, 188541,
    16590, 162056, 81083, 188572, 78660, 188588, 195404, 215742, 188623, 172982, 100505, 152367,
    103084, 29079, 171808, 181113, 144901, 129261, 130209, 29177, 192154, 201726, 140993, 160780,
    75913, 50198, 110022, 117602, 189375, 12534, 138948, 108076, 133783, 212785, 48993, 160864,
    114557, 70311, 45294, 164356, 178036, 182824, 84557, 179215, 38381, 108367, 162448, 66946,
    171494, 77790, 70535, 152793, 108453, 216832, 188256, 199541, 162827, 77800, 184360, 111384,
    76264, 171651, 217430, 100915, 174364, 201864, 13139, 113599, 117884, 13203, 221892, 175476,
    157315, 197678, 181569, 84838, 221739, 219729, 162851, 157397, 180984, 62522, 29679, 67556]
private theorem eq27 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 1, -2) (1, 1, 0) c27 =
  m27 := by decide +kernel
private noncomputable def c28 : List Nat :=
  [13535, 136486, 81627, 78106, 13688, 38737, 92136, 53198, 25489, 29819, 50864, 29729, 111226,
    110169, 59576, 134249, 25431, 33785, 13869, 76508, 33730, 59604, 97349, 183762, 17955, 29853,
    25559, 49456, 141648, 61157, 49250, 55785, 23521, 71888, 33798, 32522, 400, 81174, 122784,
    122208, 171050, 72337, 55724, 25874, 148967, 76673, 30804, 39281, 92195, 19916, 101283, 80649,
    126876, 80273, 62418, 25906, 46499, 56000, 14044, 101321, 18957, 274, 141059, 67914, 96935,
    19735, 23537, 97371, 101353, 67800, 111712, 68771, 49675, 46486, 54039, 96545, 62920, 62987,
    34548, 60487, 67637, 1212, 35037, 52531, 14727, 72487, 15075, 15145, 20052, 150081, 878,
    53103, 55451, 77182, 14242, 150051, 67586, 85860, 98562, 7660, 126981, 17790, 215224, 113949,
    40973, 195448, 77990, 32907, 29984, 181697, 122910, 98156, 144476, 81986, 164865, 161161,
    8636, 8057, 67312, 14819, 166142, 87822, 118791, 48047, 166692, 48079, 80056, 25899, 165668,
    92378, 32858, 125946, 46845, 104760, 114113, 20558, 115520, 32923, 68801, 56307, 29914, 24583,
    35895, 8346, 63849, 41102, 57070, 73240, 7971, 9057, 99040, 9227, 141890, 68996, 206522,
    153855, 78021, 124775, 26840, 71019, 143799, 105744, 96369, 137227, 85180, 131525, 20931,
    171193, 47110, 24735, 139943, 166594, 79562, 77136, 131636, 63802, 189571, 170844, 168349,
    68164, 90824, 43621, 142572, 136479, 116848, 202549, 107042, 160325, 11209, 202872, 44041,
    16429, 169917, 185467, 74846, 151977, 214223, 204487, 33116, 30549, 207286, 11988, 75396,
    165285, 179944, 94395, 182450, 100354, 190347, 173027, 152345, 107895, 89481, 107938, 113337,
    120581, 30653, 78768, 77811, 166347, 100961, 152947, 45773, 76328, 198813, 209479, 200502,
    76394, 182952, 218349, 139236, 119035, 216963]
private theorem eq28 : m27 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [45992, 20, 5550, 55705, 130776, 22301, 31465, 139930, 17302, 187365, 136421, 79026, 200354,
    25513, 80235, 125778, 91319, 39821, 34159, 97571, 54254, 134223, 13722, 31062, 19564, 39686,
    49322, 6335, 111730, 103551, 8148, 34470, 34386, 46328, 5939, 85023, 110208, 87410, 85880,
    177291, 26613, 150508, 46953, 81982, 7478, 98222, 102396, 49945, 124289, 47137, 93024, 4470,
    102804, 52181, 190317, 212124, 65618, 183284]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [45992, 20, 17353, 55705, 31465, 22301, 139924, 187365, 136421, 79026, 13722, 31062, 51039,
    91319, 39821, 34159, 54254, 61214, 49322, 22617, 6335, 56281, 103551, 8148, 80630, 31783,
    34386, 141504, 78095, 171056, 34824, 22913, 26613, 46953, 81946, 81982, 7478, 98222, 164720,
    92254, 54974, 80831, 15887, 101903, 188943, 124289, 120024, 47139, 93038, 35660, 30449,
    104154, 130338, 127602, 74767, 190317, 188703, 157191, 65618, 189658, 208267]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [45992, 20, 5550, 55705, 130776, 46095, 139930, 31465, 110616, 17302, 18749, 125778, 6335,
    80235, 39686, 39273, 97571, 162485, 25468, 31062, 145739, 34738, 91319, 49322, 39821, 168422,
    78095, 2841, 8148, 19564, 851, 31783, 39111, 95479, 34386, 46328, 5939, 25805, 101492, 171056,
    85023, 102030, 34824, 22913, 161122, 26613, 150508, 148003, 98218, 41913, 92254, 150917,
    171214, 136099, 188943, 115845, 104154, 43724, 4470, 102804, 52181, 190085, 151766, 158121,
    11358, 107242, 171347, 190317, 188559, 214073, 100513, 212124, 157191, 167635, 54490]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 7, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [5550, 19403, 130776, 46095, 110616, 22301, 33880, 50898, 18749, 104626, 31062, 71986, 29833,
    34159, 80235, 39273, 121725, 32694, 158191, 111491, 125778, 70717, 851, 96054, 6255, 39821,
    101492, 207592, 150508, 19107, 2841, 145739, 92352, 1128, 34824, 46852, 24403, 137265, 102132,
    81946, 81982, 95542, 47030, 112219, 77313, 80831, 15887, 171214, 64277, 136099, 111872,
    120024, 47139, 115845, 30449, 181656, 37033, 104154, 43724, 52181, 190097, 151766, 11358,
    58459, 62288, 188559, 188703, 100513, 164518, 189658, 134113]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 5, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [13535, 17086, 18698, 92136, 19403, 22301, 29819, 25489, 274, 141146, 33923, 33787, 49456,
    49250, 183762, 19465, 23521, 19605, 145739, 97349, 33798, 32522, 135021, 55785, 59610, 71986,
    103645, 61214, 103649, 122784, 171050, 29833, 101441, 70717, 6833, 188767, 34159, 104626,
    72163, 1212, 72256, 111491, 76673, 158191, 46499, 18957, 54254, 23753, 68506, 34548, 32694,
    90560, 49474, 23537, 49675, 60487, 35037, 30888, 148439, 101353, 22617, 141059, 150081, 5938,
    90467, 32650, 878, 92352, 62418, 154304, 40121, 34824, 54834, 81946, 46989, 29984, 19107,
    87822, 55451, 51195, 77182, 1710, 85860, 176733, 1764, 56281, 137265, 81982, 98156, 29914,
    63072, 47030, 8362, 77313, 140757, 142015, 81312, 63955, 161161, 8057, 142024, 137227, 158444,
    118791, 98841, 8910, 78114, 25899, 95507, 7660, 46824, 46845, 177267, 215224, 72689, 161812,
    102132, 139359, 46953, 77280, 178314, 188272, 63849, 59999, 82201, 73270, 98734, 64004,
    126095, 206522, 155812, 219761, 197137, 41928, 54974, 158387, 105744, 85180, 31890, 101903,
    73544, 48047, 8154, 93145, 139939, 102470, 98454, 155726, 36582, 189571, 124289, 120024,
    30877, 57271, 161591, 87764, 168349, 17931, 142572, 104154, 107042, 144608, 118347, 175047,
    99802, 16372, 197448, 177634, 169734, 58195, 112772, 176681, 11209, 74534, 94038, 170778,
    185467, 197463, 144327, 120538, 52972, 133435, 44741, 188559, 190347, 188703, 75583, 147386,
    136530, 113337, 70222, 140620, 183088, 30653, 189658, 77811, 45637, 157270, 108516, 45773,
    49061, 213292, 134113, 119035]
private theorem eq33 : m27 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [45992, 20, 76517, 17353, 38737, 111226, 55703, 101329, 29729, 29853, 81174, 110169, 134249,
    25431, 139924, 13688, 187365, 404, 25874, 122208, 141648, 19737, 135963, 50864, 97371, 101321,
    31465, 13722, 86539, 14242, 46486, 148967, 101283, 97483, 150051, 79026, 39821, 15075, 68801,
    81986, 146027, 93038, 80273, 67914, 96935, 54035, 67637, 76767, 113752, 39281, 111712, 78837,
    92378, 32858, 17790, 54856, 113949, 153270, 181697, 7478, 67312, 80831, 103551, 15887, 24735,
    61544, 170844, 68164, 36335, 54496, 43711, 130338, 151766, 148212, 44041, 158942, 218937,
    149347, 107895, 107938, 196423, 100961, 208267, 209479, 200510]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [38737, 111226, 55703, 76517, 17353, 46095, 101329, 29729, 29845, 110169, 134249, 50864, 55690,
    187365, 139924, 78271, 17441, 404, 61026, 62783, 141648, 19737, 97371, 96054, 77871, 50892,
    86539, 81719, 97483, 46445, 46475, 67675, 101492, 51076, 92195, 15075, 171145, 56332, 105376,
    93038, 92323, 77877, 113752, 101481, 19073, 32858, 154680, 34850, 148488, 40973, 164740,
    24561, 7758, 115765, 82236, 36094, 68063, 163081, 72995, 71017, 3221, 103551, 56927, 92987,
    64314, 111872, 2929, 170844, 32251, 219223, 110964, 178871, 102815, 203421, 148212, 136772,
    44041, 172625, 91080, 133298, 149347, 138872, 173179, 200120, 208267, 218334, 209479, 200510]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [134820, 136486, 38737, 29723, 111226, 50325, 29729, 29853, 76508, 134249, 50898, 55690, 39273,
    109, 25431, 46095, 144839, 50864, 33730, 125778, 118846, 13688, 46097, 148967, 110616, 78271,
    55724, 307, 61157, 80273, 96054, 121725, 101321, 68771, 96935, 54035, 67675, 97371, 80649,
    51076, 72337, 76704, 17790, 104760, 72487, 68805, 81986, 2841, 146027, 78152, 851, 67914,
    14242, 150051, 46486, 34386, 67637, 111712, 150446, 78837, 92378, 32858, 7678, 46852, 15075,
    32923, 153934, 35895, 95542, 36506, 63575, 67312, 124775, 72995, 14819, 171214, 24735, 28447,
    198609, 160325, 203421, 158121, 214223, 94395, 107895, 200120, 182894, 100961]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 3, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [134820, 136486, 29723, 111226, 50325, 55703, 59586, 29729, 29853, 101329, 71933, 55690, 50898,
    62783, 109, 39273, 46095, 61026, 144839, 125778, 96054, 178425, 118846, 110616, 78271, 61157,
    19737, 46475, 51076, 46097, 155395, 67675, 121725, 72337, 193047, 34850, 72487, 24561, 18134,
    68805, 2841, 20929, 146027, 78152, 851, 96935, 13964, 34386, 67637, 113752, 193251, 101481,
    150446, 7678, 154680, 207592, 171145, 178478, 26667, 56332, 153934, 82089, 2043, 41294, 72995,
    158313, 3221, 56927, 171214, 4305, 165552, 110964, 189106, 28447, 161983, 178871, 198609,
    52181, 160325, 203421, 83522, 91971, 136772, 214223, 94250, 94395, 107895, 200120]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 1, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [13535, 134820, 136486, 5550, 110616, 81627, 13688, 76508, 59576, 46095, 118846, 25489, 38737,
    109, 50325, 46097, 25431, 33785, 33730, 49250, 33880, 29853, 78271, 29833, 50898, 25468,
    50346, 61157, 25922, 6255, 50836, 1212, 96054, 46499, 168422, 171050, 125767, 31062, 111491,
    72337, 141059, 55724, 32694, 165150, 32522, 61076, 39273, 14011, 24282, 101283, 162229, 39732,
    71986, 96935, 34738, 61212, 80235, 125778, 126876, 307, 54039, 121725, 23521, 70717, 80273,
    878, 150051, 67637, 52531, 59900, 17790, 15145, 145739, 851, 68771, 150081, 97590, 62418,
    34508, 54805, 38903, 49675, 46486, 96545, 62987, 34465, 79129, 102030, 150446, 34824, 7678,
    1764, 207592, 161122, 150468, 24403, 145661, 195448, 114127, 15630, 35193, 66284, 30000,
    68805, 161142, 171996, 161161, 8636, 8057, 92733, 124775, 137227, 14819, 131525, 14903,
    146027, 20052, 31783, 34548, 34386, 147784, 39148, 111712, 85860, 7632, 92378, 1745, 46852,
    104760, 113949, 40973, 150508, 137265, 72487, 26440, 32907, 15075, 178478, 32923, 81986,
    95542, 62171, 78375, 150398, 111973, 112219, 73240, 131683, 2043, 164865, 36506, 95565,
    101819, 183832, 153855, 161884, 78021, 2841, 41913, 67312, 141269, 172000, 92755, 119984,
    8763, 56910, 171214, 98841, 64277, 111599, 24735, 43724, 4430, 99802, 4609, 52181, 11209,
    117090, 158121, 162341, 214223, 58459, 81583, 23854, 190914, 179944, 94395, 84069, 123758,
    190297, 172878, 140545, 75958, 173263, 77811, 173783, 108522, 71799, 23432, 221361]
private theorem eq38 : m27 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [92136, 17302, 29819, 153190, 50864, 53198, 17955, 13869, 19564, 25559, 67914, 101321, 96706,
    8148, 14242, 25906, 78095, 97571, 32858, 124515, 162183, 118791, 19543, 25899, 53103, 39111,
    67586, 30804, 35037, 67800, 162485, 72419, 98131, 7851, 144466, 72830, 55582, 206522, 159567,
    150917, 20929, 48047, 107042, 11518, 100354, 166347, 193165, 152947]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, 7, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [92136, 18698, 17302, 19403, 17086, 54254, 29723, 50864, 53198, 33798, 67914, 171665, 101321,
    96706, 29819, 68506, 25906, 32650, 76704, 32858, 162485, 118791, 25559, 78152, 14242, 155395,
    35037, 77877, 51076, 67800, 72419, 98131, 29984, 72830, 47030, 159488, 63903, 20929, 87822,
    48047, 83433, 107042, 198609, 177634, 91971, 100354, 188703, 159245, 30653]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, 5, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [17086, 54254, 17302, 19403, 29723, 50864, 153190, 161, 53198, 19543, 71952, 17955, 171665,
    86595, 68500, 67914, 101321, 96706, 67586, 25906, 97571, 162183, 150661, 8148, 153317, 78152,
    34358, 39111, 14242, 155395, 30804, 51076, 97499, 162598, 98131, 105467, 72830, 202141,
    159488, 63903, 55582, 159567, 47965, 150917, 20929, 155849, 83433, 198609, 123506, 28878,
    159245, 209038]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, 7, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [21952, 17086, 54254, 19403, 22316, 29723, 161, 59586, 71952, 55690, 171665, 161781, 68500,
    71933, 162864, 67914, 155395, 6521, 150661, 118791, 153317, 78152, 34358, 77877, 51076, 97499,
    137293, 98131, 72830, 63347, 63903, 87528, 159567, 40829, 20929, 87818, 107042, 198609,
    163855, 159245, 205902, 200120, 216812, 161056, 209038]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, 5, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [134820, 55404, 17086, 136486, 29723, 81627, 118846, 110616, 19403, 54254, 33923, 109, 55690,
    46095, 33785, 50325, 25489, 59586, 50898, 33798, 29853, 72001, 71933, 71952, 17564, 46097,
    29833, 6255, 5803, 39273, 62895, 78271, 71986, 96054, 23521, 70717, 130556, 144839, 171665,
    111491, 56086, 125778, 32694, 630, 46615, 32522, 307, 61157, 155395, 51076, 52531, 39732,
    55724, 96935, 34508, 121725, 24282, 72256, 72337, 145743, 153728, 20052, 34548, 67637, 68771,
    92352, 62418, 49474, 54805, 38903, 77877, 7660, 111948, 137293, 46989, 115232, 68805, 162928,
    20929, 68506, 78152, 878, 13964, 62987, 67675, 46308, 79129, 168502, 102030, 150446, 46824,
    34824, 7678, 46852, 207592, 24403, 32894, 72487, 79349, 1867, 35193, 81946, 66284, 24455,
    178478, 66136, 56332, 141549, 153934, 77280, 8057, 161884, 87818, 73546, 146027, 851, 55451,
    76862, 34386, 19641, 111712, 1764, 95530, 161812, 145657, 137265, 102132, 7829, 19107, 153941,
    92683, 111973, 47030, 73270, 21782, 78438, 114864, 3050, 141870, 73707, 159011, 27449, 57107,
    60034, 145919, 180315, 158745, 60072, 2043, 95565, 186735, 2819, 92733, 2841, 127942, 54974,
    158387, 105744, 14819, 3221, 85667, 155644, 171214, 111599, 155057, 47596, 15930, 148157,
    151594, 160060, 179322, 213933, 4150, 188398, 4305, 107042, 4430, 28447, 161983, 198609,
    52181, 160325, 185274, 112772, 176681, 11209, 91971, 112805, 158121, 214223, 107401, 196983,
    81583, 94250, 75310, 23854, 94395, 123758, 190297, 140545, 120538, 173723, 195317, 188703,
    75583, 159245, 107871, 220289, 178016, 155005, 211846, 200120, 161056, 120750, 189526, 215418,
    134031, 167819, 45637, 176021, 152931, 209038, 221361]
private theorem eq43 : m27 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, 1, -4) (1, 1, 0) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [13535, 76508, 29729, 49250, 22316, 18698, 92136, 33730, 25431, 13688, 97349, 50346, 1212,
    171050, 25468, 46393, 38737, 126876, 50836, 14011, 168422, 31062, 46499, 101283, 80649, 17790,
    59604, 67914, 150051, 61212, 35037, 188767, 32650, 149277, 59900, 98131, 131525, 118791,
    141059, 150081, 49675, 1710, 92378, 126981, 104760, 161122, 29984, 32923, 81986, 171996,
    63955, 164865, 8636, 8763, 64277, 48047, 175047, 99802, 177634, 136772, 144327, 30653]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, 3, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [13535, 21952, 29729, 18698, 92136, 97349, 62783, 6646, 46499, 186, 19737, 6521, 101481, 149277,
    5938, 188767, 95507, 8362, 118791, 98454, 130836, 61304, 46475, 49675, 97675, 35027, 1710,
    78355, 40667, 29984, 20592, 29914, 176110, 178147, 91732, 9219, 63955, 219761, 53573, 197137,
    158762, 137227, 40829, 48047, 101646, 175871, 165552, 175047, 99802, 177634, 83522, 136772,
    180724, 206631, 160809, 30653, 65695, 221358, 213292]
private theorem eq45 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, 1, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [5550, 21952, 76508, 25431, 33730, 49250, 22316, 50346, 76550, 25468, 161, 46260, 46296, 171050,
    46142, 31062, 14011, 101283, 161781, 126876, 46499, 19754, 62408, 46486, 61076, 168422, 46671,
    6521, 162864, 186, 50836, 150051, 49675, 61212, 72328, 149277, 62879, 97951, 59900, 26393,
    98131, 63347, 87528, 131525, 150661, 118791, 14903, 34358, 19073, 92378, 17790, 104760, 72718,
    40667, 15143, 15180, 72830, 171996, 150398, 155776, 63527, 8636, 137227, 40829, 101931, 64277,
    99802, 163855, 74576, 197801, 152255, 160809, 143317, 160897, 210796]
private theorem eq46 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, 3, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [13535, 21952, 76508, 29775, 22316, 18698, 33730, 161, 62783, 46296, 125461, 6646, 25468, 17512,
    46393, 171050, 31063, 52809, 168422, 101283, 90787, 186, 21935, 6521, 101481, 149277, 62408,
    46486, 5938, 162864, 59900, 26393, 87528, 219761, 150661, 48047, 50836, 153211, 46475, 97675,
    147784, 2417, 129578, 72718, 40667, 63347, 171996, 150394, 9219, 32665, 42145, 79475, 137227,
    40829, 101931, 8154, 155680, 93751, 116975, 28516, 152255, 165055, 180724, 100427, 177898,
    160809, 157338, 164624]
private theorem eq47 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, 1, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [13535, 18698, 54019, 21914, 109, 18811, 78898, 61026, 13848, 18758, 55690, 50325, 23753, 5708,
    32522, 19605, 46058, 29845, 71986, 141146, 62783, 65880, 33923, 76537, 68506, 71951, 86114,
    19737, 46475, 820, 34525, 14371, 5938, 30824, 207638, 90787, 51076, 6646, 72256, 51039, 61138,
    50955, 62787, 6880, 101351, 46762, 104651, 161552, 103734, 103711, 171665, 122209, 103645,
    30841, 78152, 97590, 23571, 39281, 39857, 21595, 193047, 77178, 19945, 49474, 5969, 161541,
    187270, 96054, 165794, 39315, 61176, 90806, 15551, 96838, 18930, 5881, 67675, 144176, 125744,
    6833, 32694, 101492, 128365, 76837, 81719, 195207, 1022, 46772, 137000, 92352, 101481, 78114,
    18857, 87165, 55451, 67589, 77877, 72306, 91613, 124731, 145799, 49540, 111927, 2378, 63293,
    67758, 207592, 91623, 111938, 26667, 137149, 155487, 127790, 46785, 61193, 92591, 188915,
    40042, 149527, 137157, 114691, 68720, 82136, 168502, 1415, 8261, 27006, 125950, 131225,
    211918, 94760, 86798, 66284, 20592, 18134, 19107, 169032, 26680, 193186, 15685, 63072, 162928,
    9219, 186735, 63647, 141175, 163081, 219761, 2819, 31114, 32961, 41332, 106019, 97235, 137207,
    158313, 51905, 14877, 101903, 87818, 150679, 98918, 150690, 24770, 8910, 69380, 36582, 2926,
    82101, 188943, 111872, 20497, 179459, 56603, 26294, 19073, 7660, 26186, 46824, 150460, 56443,
    111758, 176825, 72393, 177267, 46872, 7031, 72540, 137265, 53447, 102132, 32059, 30945, 20219,
    124467, 178197, 40001, 24478, 154373, 20262, 8362, 131710, 73270, 2027, 93076, 140356, 115884,
    36570, 90669, 9269, 173588, 164720, 63680, 105931, 134478, 99163, 30074, 155849, 48047, 8154,
    127451, 19026, 93145, 92987, 64314, 63747, 155726, 68121, 48050, 63821, 96581, 176081, 155753,
    111900, 71086, 7214, 171943, 63177, 195613, 102093, 34850, 1764, 78188, 163044, 20575, 169054,
    77307, 92683, 176110, 72862, 56698, 139361, 150721, 147928, 15767, 82236, 35383, 166626,
    87563, 51768, 68063, 106005, 64138, 47934, 54974, 158387, 153307, 73813, 73546, 98415, 73886,
    171123, 101646, 104691, 63761, 63777, 87044, 20989, 120024, 161591, 86280, 51289, 158726,
    179528, 137298, 24593, 63981, 32722, 92747, 92765, 27280, 102494, 93156, 188959, 210478,
    126215, 87871, 210229, 171216, 64417, 69504, 163204, 123072, 188969, 9889, 188982, 110925,
    153984, 174969, 178550, 177471, 9994, 135613, 174609, 177510, 27775, 156079, 129637, 189002,
    158255, 95935, 116315, 42783, 161962, 137981, 189945, 165685, 218126, 199156, 219991, 127503,
    222354, 204556, 109501, 210654, 163444, 71783, 10230, 57777, 183332, 43143, 166882, 156163,
    168447, 10269, 116444, 181275, 169399, 57803, 83026, 151301, 10312, 106597, 24095, 180456,
    214424, 106629, 217151, 189033, 120320, 57856, 10430, 193624, 156194, 67362, 95979, 189066,
    16324, 189077, 91400, 107040, 132814, 4458, 110964, 127602, 33095, 156400, 52181, 161630,
    162524, 203421, 83522, 214523, 11197, 148204, 44009, 109666, 136772, 172625, 99920, 160348,
    189151, 16445, 188147, 221875, 104216, 91080, 4773, 11407, 169860, 158910, 100105, 191835,
    167293, 221597, 115087, 48631, 158677, 144327, 94166, 172711, 129012, 158659, 144625, 167331,
    174041, 135931, 165273, 179359, 123758, 215698, 133298, 120538, 18468, 58764, 129101, 84142,
    189219, 187031, 189237, 147198, 180724, 189286, 75479, 188601, 155209, 147319, 214083, 75541,
    165101, 156806, 212526, 182493, 188623, 172975, 75583, 159245, 18568, 85741, 206631]
private theorem eq48c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, -1, -2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [75590, 94498, 179429, 181113, 75726, 85757, 129275, 173171, 188806, 200564, 187977, 188784,
    189312, 140220, 113368, 202625, 110030, 195470, 189375, 177964, 65126, 206858, 140620, 183088,
    189417, 212785, 61716, 100798, 89656, 108288, 138992, 179452, 189443, 208375, 141089, 65448,
    168224, 52367, 103140, 200433, 29372, 139832, 108340, 70405, 12933, 118697, 45511, 52413,
    78737, 181054, 147655, 206465, 139113, 200648, 211584, 203678, 178083, 45643, 198739, 157270,
    210886, 164584, 214170, 221892, 192977, 157315, 192171, 181569, 174387, 113674, 213292,
    195498, 205509, 108671, 214699, 45823, 203701, 188069, 212207, 161082, 67556, 38701]
private theorem eq48c450 : m48c0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, -1, -2) (1, 1,
  0) c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, -1, -2) (1, 1, 0)
  (c48c0 ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [24159, 134141, 18706, 31502, 158140, 22301, 25489, 92136, 80630, 101329, 55703, 159357, 54254,
    33706, 17353, 97349, 183762, 145743, 59586, 23521, 71933, 19465, 111491, 5959, 104626, 31308,
    77871, 46499, 85761, 6793, 78864, 78136, 72124, 158191, 34249, 6341, 171091, 90021, 22661,
    55785, 24283, 39804, 181607, 24193, 70717, 38971, 39099, 38882, 66086, 35027, 150069, 103649,
    141188, 22617, 72163, 46445, 34381, 18866, 153211, 111509, 188767, 97684, 51195, 139924,
    115618, 215224, 161812, 155594, 171145, 98156, 70813, 186746, 158058, 90467, 166358, 26030,
    59878, 35717, 22818, 54834, 149885, 154680, 199059, 161123, 40549, 47817, 24561, 20196, 81946,
    178474, 111973, 47030, 77313, 140757, 142015, 36096, 186002, 197137, 8732, 134973, 78932,
    92917, 158444, 114764, 56927, 124289, 32251, 86261, 17931, 1128, 34774, 130263, 141757,
    134445, 166433, 80761, 148488, 139359, 14781, 14790, 47015, 7870, 70891, 178314, 137471,
    82188, 78388, 8437, 178147, 91732, 150580, 150593, 7992, 8009, 81312, 57333, 73345, 52685,
    189751, 179381, 161161, 161201, 67289, 131777, 161884, 157526, 53573, 72995, 110487, 173846,
    105744, 87612, 26864, 87621, 41446, 101877, 73856, 15416, 114283, 136593, 98454, 32215, 9606,
    32230, 103449, 103812, 24846, 203337, 88614, 160117, 135989, 43673, 86513, 189106, 178871,
    187813, 11003, 198609, 177634, 179408, 178897, 103588, 169730, 176681, 107148, 104938, 162540,
    182263, 213085, 196983, 182331, 11710, 11910, 182417, 109833, 175912, 205044, 178998, 102974,
    77706, 18495, 44741, 152302, 188703, 170128, 172907, 124896, 138844, 173127, 129261, 89522,
    201704, 216369, 117571, 94601, 77722, 216093, 84342, 121458, 70222, 127644, 162448, 200120,
    189658, 217430, 120762, 108593, 66983, 108802, 219754]
private theorem eq49 : m48 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, -1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [61760, 49157, 13540, 55376, 153568, 33787, 17449, 111226, 33960, 134845, 55643, 46151, 13625,
    274, 76517, 29819, 18957, 78271, 134249, 80554, 33887, 86539, 35018, 85839, 72048, 155421,
    13722, 13749, 187365, 97552, 22120, 95648, 2929, 33798, 59574, 50892, 150081, 30888, 148439,
    404, 113767, 111252, 76673, 119616, 32035, 121845, 46989, 63955, 97805, 35672, 17226, 25899,
    994, 79026, 61214, 24370, 17984, 148477, 154306, 95507, 40121, 98615, 131361, 29984, 153906,
    153934, 31096, 36094, 64012, 63537, 30038, 142024, 3221, 137385, 115317, 18328, 189571,
    104736, 160104, 174522, 165552, 172496, 91174, 169940, 52972, 109876, 18547, 216832, 188256,
    174364, 117884, 218334]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [134820, 61760, 13540, 153179, 17449, 121223, 134845, 186, 19517, 29819, 134249, 76469, 46151,
    52809, 6221, 62765, 29723, 33887, 13802, 31063, 61135, 144933, 71879, 13749, 241, 59574, 312,
    86539, 22120, 53205, 13722, 33798, 50892, 5821, 23537, 13964, 38946, 85839, 153773, 141834,
    35129, 40241, 63955, 150081, 81646, 6049, 49675, 17464, 885, 24370, 34675, 80530, 49703,
    33997, 81909, 113767, 61420, 186414, 98615, 95682, 26590, 131361, 137111, 105647, 153906,
    153920, 72821, 103999, 23081, 15825, 30244, 2189, 31120, 69271, 97807, 103438, 88774, 149146,
    52972, 109876, 117885, 218334]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [134820, 21952, 49157, 55376, 17086, 153568, 19403, 136486, 29723, 81627, 33787, 52809, 33960,
    110616, 55643, 50898, 118846, 46095, 53205, 186, 78271, 31063, 155395, 113752, 153773, 111252,
    166525, 33798, 96935, 39310, 95507, 68805, 3221, 97807, 20052, 851, 61304, 878, 1066, 836,
    13964, 149277, 72337, 150446, 7678, 32894, 121845, 46989, 29984, 103982, 31096, 2043, 63955,
    127942, 31124, 137227, 126184, 114238, 171214, 174522, 4430, 28447, 162202, 11209, 118507,
    52972, 100427, 147386, 174364, 19339]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, -1, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [134820, 21952, 49157, 13540, 55376, 153568, 17086, 19403, 19517, 29723, 76469, 61346, 86156,
    81627, 153179, 55643, 33960, 62765, 52809, 14079, 159047, 186, 144933, 118846, 46095, 13722,
    46186, 50898, 31063, 155395, 38946, 6573, 111252, 13964, 59647, 155039, 85839, 153773, 113767,
    2417, 26590, 3221, 97807, 137385, 78271, 851, 61304, 31048, 836, 19591, 34675, 80530, 125461,
    149277, 72337, 102030, 98615, 7678, 102071, 32894, 7889, 31096, 103999, 127942, 31124, 178860,
    118368, 100427, 174364, 218320]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, -3, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [134820, 46037, 21952, 49210, 18706, 17134, 13540, 31502, 158140, 21552, 80630, 55435, 29723,
    22301, 183762, 17353, 19517, 55703, 13802, 59586, 77908, 55668, 101329, 312, 55785, 137, 186,
    153179, 76469, 13722, 61000, 17449, 59574, 77871, 241, 46186, 145743, 110185, 86539, 144933,
    150317, 140042, 153209, 158187, 62993, 34182, 31063, 79026, 52809, 14079, 80190, 159047,
    65933, 149945, 62765, 5959, 6170, 31944, 113767, 34701, 80282, 39099, 38946, 34675, 187383,
    125461, 153773, 46445, 5821, 34437, 111509, 17464, 49693, 141188, 70840, 59878, 147992,
    171145, 178474, 155625, 72094, 6049, 950, 25610, 836, 13964, 22120, 35027, 166358, 145854,
    92636, 54829, 127795, 199059, 35129, 150338, 153920, 82188, 7992, 142015, 103999, 66240, 2758,
    179381, 161161, 127942, 31120, 172007, 126176, 56927, 13749, 81646, 1576, 19591, 80530, 42083,
    187414, 87340, 47718, 71726, 39966, 62095, 122641, 39983, 73111, 53117, 54834, 98615, 26590,
    135788, 125954, 161123, 148488, 97714, 114103, 128451, 72751, 27031, 144462, 70813, 8347,
    135141, 137471, 51672, 147959, 120068, 140757, 94852, 56757, 178147, 15786, 150593, 81316,
    95821, 31100, 57332, 35551, 30038, 2804, 161884, 2189, 9323, 110485, 8732, 158762, 87612,
    87702, 64255, 27268, 103438, 55005, 14903, 98454, 32215, 66574, 198034, 57507, 102543, 69809,
    55150, 88138, 177496, 69844, 185054, 104118, 199204, 184482, 125124, 203339, 219881, 208400,
    178860, 95427, 188137, 102839, 102879, 118368, 179408, 50074, 189622, 136350, 77706, 152302,
    178255, 222437, 218003, 38325, 183673, 189658, 195105, 212859]
private theorem eq54 : m48 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, -3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [24159, 61760, 29819, 50297, 92136, 97349, 130727, 134845, 50892, 46499, 85839, 34249, 85769,
    33887, 72124, 90021, 98156, 70717, 149277, 47369, 47030, 197137, 71879, 157459, 19465, 60692,
    49703, 61420, 56495, 20196, 70891, 112187, 206264, 111973, 157526, 61801, 142644, 184542,
    52972, 172907, 70222, 186606, 196690]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [50297, 60420, 22316, 19403, 29797, 33899, 60692, 136074, 33887, 49224, 157459, 121235, 70768,
    55830, 46238, 17312, 134845, 25929, 119570, 153163, 81658, 50892, 31725, 49703, 148337, 54564,
    6573, 22814, 149267, 101390, 49759, 47369, 71879, 148439, 22629, 14086, 70857, 1363, 63120,
    135247, 56197, 102059, 131326, 32036, 35315, 20679, 2162, 3199, 26854, 73443, 61801, 171209,
    180132, 106071, 137914, 168829, 106521, 208062, 184542, 146917, 105082, 12079, 195006, 117600,
    186606, 196690]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [24159, 12, 121235, 60692, 22024, 153747, 25929, 85769, 118846, 90021, 34249, 171091, 33887,
    72124, 149277, 110616, 61304, 38971, 6573, 26030, 19465, 34412, 38882, 155039, 78955, 56197,
    102059, 96637, 32894, 72476, 20196, 197137, 160117, 208062, 43673, 118463, 196983]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, -5, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [12, 50297, 60420, 60692, 19403, 22316, 33887, 33899, 134237, 49224, 121235, 144167, 55830,
    85769, 17312, 157469, 22024, 25929, 17606, 119570, 96623, 50842, 38971, 80557, 149277, 110616,
    67582, 148337, 54564, 149161, 26030, 171091, 49759, 19465, 22629, 14086, 70857, 1353, 47307,
    56197, 161505, 135817, 96637, 56495, 72476, 35325, 61801, 69065, 47631, 180132, 106071,
    137914, 138092, 208062, 43673, 109651, 178927, 118463, 12079, 107870]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, -7, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [24159, 134820, 21952, 134141, 49157, 19403, 17086, 55376, 136486, 54254, 114677, 153568, 29723,
    29775, 59586, 110616, 33706, 145743, 29833, 5747, 186, 46095, 38800, 76469, 55643, 25489,
    97349, 17512, 118846, 33960, 49410, 81627, 50908, 52809, 85769, 111491, 23521, 153773, 70717,
    39804, 149277, 22661, 46186, 78271, 31063, 153211, 125461, 39310, 6255, 34249, 171091, 34508,
    6521, 26030, 52531, 71933, 96935, 155395, 13964, 38971, 92194, 72337, 81494, 111252, 46296,
    34774, 141757, 20052, 97684, 80282, 851, 61304, 34381, 111511, 38882, 836, 34548, 55981,
    34824, 2417, 137293, 119793, 166542, 115521, 141549, 111973, 173846, 158762, 3221, 97807,
    158058, 878, 62418, 31048, 59647, 150077, 59878, 102030, 150446, 7678, 118849, 54736, 32894,
    26393, 1867, 72732, 81946, 46989, 178478, 144462, 153920, 145426, 70891, 49841, 82188, 78388,
    51672, 47030, 150580, 31096, 2043, 179381, 127942, 31124, 135094, 105744, 26864, 92917,
    150864, 68090, 87621, 155644, 41446, 114238, 54420, 27502, 171214, 73824, 155680, 188398,
    160117, 43673, 86513, 4430, 28447, 175060, 198609, 184125, 217731, 28516, 202564, 176681,
    156460, 202394, 196983, 118507, 152255, 176474, 195317, 188541, 147245, 100427, 212511,
    177898, 157248, 189526, 118746, 221358, 218320, 209038, 19339]
private theorem eq59 : m48 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, -1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [12, 158140, 14079, 92136, 72163, 39273, 33798, 6793, 183762, 22024, 68771, 62987, 158187,
    166525, 56488, 135021, 130836, 24282, 91732, 53573, 197137, 110487, 40829, 101944, 161983,
    162202, 177634, 11209, 136350]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, -1, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [12, 17134, 158140, 13540, 13780, 14079, 153747, 162864, 62765, 141188, 144933, 77908, 183762,
    22024, 34491, 5959, 17606, 26590, 31502, 46445, 25610, 79026, 19591, 34675, 25929, 53117,
    161123, 56757, 57333, 103999, 32669, 197137, 110485, 8732, 79473, 69065, 137385, 117035,
    118368, 58155, 177678, 44741]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, -3, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [12, 17134, 175, 14079, 17564, 22316, 39273, 150038, 144933, 162864, 307, 50836, 62987, 34465,
    17606, 19517, 68771, 25610, 31681, 19641, 1470, 46852, 72718, 135799, 1505, 56468, 36343,
    2771, 40797, 40829, 20970, 150661, 69065, 101944, 4150, 93751, 161983, 117035, 58155, 58229,
    107871]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, -1, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [12, 17134, 21552, 175, 158140, 13780, 14079, 17564, 87197, 22316, 39273, 144933, 162864, 77908,
    50836, 19591, 26590, 31502, 68771, 79026, 22629, 25929, 17606, 141188, 51592, 150367, 72718,
    1505, 72476, 110485, 79473, 40829, 20970, 92948, 150661, 85191, 161983, 58229, 182331]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, -3, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [24159, 12, 134820, 21952, 17134, 13540, 31502, 158140, 21552, 18706, 60420, 19403, 76469,
    13780, 17086, 136486, 186, 77908, 121235, 118846, 110616, 81627, 14079, 85769, 50908, 159047,
    153755, 25929, 17606, 62765, 22629, 144933, 171091, 19517, 50842, 22024, 125461, 144725,
    149277, 59586, 46186, 86539, 61304, 38971, 141188, 46445, 153209, 34508, 33997, 26030, 101528,
    46296, 80282, 111509, 836, 155395, 79026, 14450, 78955, 161513, 7298, 2417, 155625, 92948,
    97807, 77871, 61000, 851, 39099, 72094, 34412, 13964, 1576, 19591, 34675, 79230, 34824, 26590,
    161123, 135817, 96637, 26393, 72476, 19103, 31100, 57332, 103999, 179381, 2189, 31124, 110485,
    79473, 150864, 41446, 127431, 73825, 208062, 136457, 43673, 178860, 28447, 102839, 102879,
    118368, 156460, 156570, 152255, 175246, 100427]
private theorem eq64 : m48 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-3, -3, -4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [49157, 55643, 33960, 183762, 67582, 13802, 312, 166358, 34249, 87197, 59878, 7678, 148488,
    8732, 3221, 160117, 175060, 188137, 44741]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, -5, -8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 20 m65 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [60692, 13802, 33899, 312, 55830, 153179, 34249, 67582, 134237, 162878, 183762, 34701, 166358,
    87197, 59878, 56197, 8997, 148488, 47817, 8732, 219188, 175060, 188137, 107870]
private theorem eq66 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-5, -7, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [175, 55643, 33960, 49157, 33899, 34249, 162864, 87197, 52531, 59878, 7678, 150367, 72718,
    121903, 92255, 3221, 115715, 155644, 20970, 85191, 86513, 175060, 58229, 11253, 107870]
private theorem eq67 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, -5, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [25138, 175, 55643, 13802, 49157, 33960, 150027, 183762, 55830, 6917, 67582, 33899, 312, 134237,
    5835, 34249, 87197, 56197, 8997, 7678, 3221, 155644, 85191, 160117, 179660]
private theorem eq68 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-7, -7, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R07.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,3,-4) (1,1,0) R07.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,1,-4) (1,1,0) R07.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,7,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,5,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,7,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,5,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,3,-4) (1,1,0) R07.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,3,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,1,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,3,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,1,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,1,-4) (1,1,0) R07.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,-1,-4) (1,1,0) R07.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,-3,-4) (1,1,0) R07.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,-1,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,-3,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,-1,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,-3,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,-1,-4) (1,1,0) R07.union m14 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,-5,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (3,3,5) (3,-7,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,-5,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,-7,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,-3,-4) (1,1,0) R07.union m14 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,-1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,7,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,5,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,7,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,5,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,3,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,3,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,1,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,3,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,1,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,1,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,7,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,5,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,7,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,5,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,3,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,3,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,1,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,3,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,1,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done43 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,1,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,-1,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,-3,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,-1,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,-3,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,-1,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,-5,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,-7,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,-5,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,-7,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,-3,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,-1,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,-3,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,-1,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,-3,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,-1,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,-5,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 19 dirs17 dirs19 (3,3,5) (-5,-7,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,-5,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (3,3,5) (-7,-7,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done64 : Certified 17 19 dirs17 dirs19 (3,3,5) (-3,-3,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,-1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 17 19 dirs17 dirs19 (3,3,5) (0,0,-1) (1,1,0) R07.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 17 19 dirs17 dirs19 (3,3,5) (0,0,-1) (1,1,0) R07.union 0 :=
  done0

end Sun273568.Quad.Geo1.R07.NegZ

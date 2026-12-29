/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R04Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R04.PosX
/-- Packed bitset 0 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask0 : Nat := sunMask% [
  "f5c5ffffaf3ff18180f1df00f989fff1f100f5d54ffff720ffcdc4f18100fd8107f1c500g13/58ff8f9b98",
  "af18100g114/0183cfffffff198300019f0f898bf809f3f091f7000ff322c5dfc4f18f100983419f870f23",
  "a322ffffff018f20f99b8a118300f5f75f0183b067ef7f11a11001df1823aff283f110f19110ffffffc5cd",
  "dcf18110098111919f11g24/118114fdfdfc898ff8fbafffc98ff8899ff8998ff8a9fff8999fff8ffff8ff",
  "fffff98ff8cdcffd89cff8abaffaffffff9f8fff999ffaf98ff8fdfffc2581842fafbf058900059f10f591",
  "f005f10095911105f3f0c5cfcff7f1f00dc1019f9511g12/058f6015910a158100f5f556ebffabebafbfeb",
  "abafebbffaebbbffebfbaafbfbaefffbafefefeefbefaaebababebafaafbafaafffffffbafaafbbbeafbab",
  "aafffffe61f18f63ff3f43ff01ffffffc1f1ffebfbafd5f545fff323f5ffd7f1f1015dff85c1f701ebfba3",
  "ffffff5fff3155f10355f555fff77f018180f7af3ff1c180219f0041a1f8f1f1009191101dfb20e5cdf4f1",
  "9113ffffff918f002fa322ffffff419f2015f102138100ffffff45f5cf23ff7f118140019f4f0191f081f1",
  "50919140f5f372f7efe6f989c8a981f381854f23a762ffffff199f71119162198140f5fd540fc1802fafbf",
  "0fc9008f9f200f81f2fff1009f91400ff330cfedc5ff91391fa101ff8500afabaaffffff0f8f2f1f9102ff",
  "af2fffff5427a3a22faf3f37b333afbfea37b3f327f322fff7f627f322e7efe6f7f3373fa323ffffff27a3",
  "22ffffff67ef66ffffff37a322fff7768da9f82fafffffffff05bff027a3f28df9f895f1f0f7f3f2d5edf4",
  "fda1f40da3f1fffffff7f3f2ffffff05aff015f1f2f5a1f0ffffff83f7a02faf3f09a72001bf2f05a7f041",
  "f72291b72005f721dfeff5f1a7f009a725d1a7202fef22ffffff01af2011b72a11af23f5f7f4g108/978d8",
  "237bf3f178b4f179f02g12/979902ffffffdfcfc6f789021f8d03bfdd8ag12/178f62d7fd5e178906f7fd7",
  "69f81a1afff3fcfc54fff9f019f83f1aff1819ff1498ff731dffdc5ff81f1ffcf458f8505afaf3bffffff8",
  "faf21fff103ffc745ffffdd11999133af3f11890f119f0f33abf211fd19d5fd4495fb35fdcdc4f189005dc",
  "d45918d0077ef66ffffff358f24119902f18f00f5fd5489df8823bfbff1d120f1ff000399f401f108d5d54",
  "42ff324d5dfddf191900df18189b5006ff766ffffff899fa811910255f545fdfddc89898fabafbff98b8ff",
  "99fdf9999ff8df98fd9998fcdffffcdcdfff989aff989ff8d9d8fafabbfffffff999fbf999d8f9f898ffdf",
  "ddfa589afa7af3f81812f81df2f8181ff81f13f91912f8ff32fc5fdeff981afc9c12ff3a7ffa3af3ffffff",
  "f818f2f91912f9189aff5f5ff959f9fb3bfbf1f9711919f111193f111f31191f31115f339ddffdff99b9f1",
  "99311ddd75f33b333fffffff5dfff119313119711f5f757ffffff23af3f318100319f952181f431f1f0f5d",
  "54425f320f5cdc4f1f110398101a3a7f223a32g13/77ff66318100fdfddf09f58f63af3f01854f019f8f01",
  "85fff1f50fffffff05f73fddcdcff1850f4dc54f83854f6fa72fffffff0f8f2f999d9f11858ff5f55f2ba3",
  "a22bafbf2fa3a22bbfa22ba3ff3bf3bbfff7f72ff3a2g14/e7f7aba7e33ba3a2g12/3bb3ff3be3f2fff7f6",
  "13b19fffffff03a91f47ff5ff7e5ff23f31f93b11f17f7bffffffff3a59f4fef5f93bf1f23a33fffffff23",
  "af3f13f11g10/dff01f1a4fbffbfa9f9ac23ff2601f1f40ff1af95f1241df335e5fde4f1f124ffffff8ff5",
  "2523f32fffffff41ff6459ff26fffffff5f574f3abf2fffffff3a326f3ff2bf3fff2fffffff3b332f7f322",
  "ffeff6f3a322fbababfbafaaffb332ffffffffaf2af7bb32fffffff7f776g108/4fcfc5efefff4dcf4fcdd",
  "fcc45cff645ff44d5df4f67ff66c5efc4g12/c5cf4467ef66ffffff45cf6475df575fef44f5ffd4"]

/-- Packed bitset 1 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask1 : Nat := sunMask% [
  "f5c5ffffaf3ff18100f19f00f989fff1f100f5d54ffff320ffcdc4f18100f98101f18500g13/18ff0f9998",
  "af18100g114/01838fffffff018300019f0f898bf801f3f091f3000ff320c5cfc4f18f100983018f870f23",
  "a322ffffff018f20f99b8a118300f5f75f01819067ef7f018110019f1023aff201f110f19110ffffffc5cd",
  "d4f18110098111919f11g24/118110fdfddc898ff8fbafff898ff8899ff8898ff889fff8999fff8dfff8ff",
  "fffff98ff8cdcffd898ff8abaffaffffff8f8fff999ffaf98ff8fdfffc0581802faf3f058100059f00f581",
  "f005f10095911105f3f0c5cfcff5f1f00d81019f9511g12/058f20159102158100f5f554ebfbabebafbfeb",
  "abafebbffaebabffebfbaafbbbaafffbafefefeefbabaaebababebafaafbafaaffffffebafaafbbbaafbab",
  "aafffffe41f18f63ff3f41ff01ffffff41f1ffebfbafd5f545fff323f5ffd5f1f10149ff01c1f50163f323",
  "ffffff5fff3151f10355f555fff77f018180f3af3ff18100019f000181f0f1f10091911005f320c5cdf4f1",
  "9111ffffff818f002fa322ffffff018f2011f102118100ffffff45f5cf23ff7f018140019f4f0181f001f1",
  "40919140f5f370e7efe6f989c80981f181854f23a362ffffff119f71119142118140f5f5540f81802faf3f",
  "0f81000f9f000f81f0fff1009f91000ff330cfcdc5ff91110f8101ff8500afabaaffffff0f8f2f1f9102ff",
  "af2fffff5427a3a22faf3f37b333afbfaa37b3f327f322f7f7f627f322e7efe6f7f3332fa323ffffff27a3",
  "22ffffff67ef66ffffff37a322fff7768da9f827afffffffff05bff027a3f28df9f895f1f0f7f3f2c5edf4",
  "f5a1f00da1f1fffffff7f3f2ffffff05aff015b1f2f5a1f0ffffff01f7a02faf3f01a72001bf2f01a7f001",
  "f72091b72005f721cfeff5f1a7f009a72181a7202faf22ffffff01af2011b72211af21f5f7f4g108/17898",
  "237bf3f17890f179f02g12/979902ffffffd7cfc6f789021f89039f8d8ag12/178f2257fd56178902f7fd5",
  "68f8181afff3fcfc54fff9f018f81f18ff1019ff1018ff331cffdc5ff81f1ffcf458f8501afaf33ffffff8",
  "f8f21fff103ffc545ffffdd11999133af3f11890f119f0f33abf211f911d5fd4415fb31f5cdc4f189005dc",
  "d45918d0077ef66ffffff118f20119902f18f00f5fd54899f8823bf3ff19100f1ff000191f001f100d5d54",
  "40ff320d5dfd5f1911009f1018195006ff766ffffff899fa811910255d545fdfddc89898fabafbff9898ff",
  "99f8f9999ff89f98f99998fcdffffcdcdfff9898ff989ff898d8fafabbfffffff999fbf99998f9f898ffdf",
  "ddf8181afa3af3f81812f819f2f8181ff81f13f91912f8ff32fc5fdeff1812f89812ff3a7ffa3af3ffffff",
  "f818f2f91912f91812ff5f5ff119f9f33bf3f1f9311119f111193f111f31191f31115f331d5ffdff99b9f1",
  "99311d5d75f33b333fffffff5df7f119313119311f5f755ffffff23af3f218100319f112181f021f1f0f5d",
  "54425f320f5cdc4f1f110298101a3a7f223a32g13/77ff66318100fdfddf01f58f23af3f01850f019f0f01",
  "85fff1f50fffffff05f73fcdcdcff1850f4dc54f81850f2fa72fffffff0f8f2f999d9f11850ff5f55f2ba3",
  "a22bafbf2fa3a22bbfa22ba3ff3bf3b3fff7f72ff3a2g14/e7f7aba7a32ba3a2g12/3bb3ff3ba3f2fff7f6",
  "13b19fffffff03a11f47ff5ff7e5ff03f11f93b11f07f33ffffffff3a11f4fef5f93bf1f23a33fffffff03",
  "af3f13b11g10/dff01f1a4fbffbf89f9ac23ff2601f1f40ff12f91f12415f335c5fde4f1f124ffffff8ff5",
  "2523f32fffffff01ff2411ff26fffffff5f574f3a3f2fffffff3a322f3bf23f3fff2fffffff3b332f7f322",
  "f7eff6f3a322fbababfbafaaffa332ffffffffaf22f3b332fffffff7f776g108/4fcfc5efefff45cf4fcdd",
  "fcc45cff445ff44d5df4f67ff66c5cfc4g12/c5cf4467ef66ffffff45cf6455df575fcf44f5ff54"]

/-- Packed bitset 2 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask2 : Nat := sunMask% [
  "g20/dff7ffcffffffff6g11/6ffffffffcffcffffffffeffcg26/8ffag114/efeg14/d1g11/cffff4fffff",
  "f6ffffeffdffdffcff63fffffdfeffffffffeffffff6fffffff9ffbffefffffffff6fe7f7g12/bffffb7ff",
  "ffffff7f7g14/effffff3f2ffb3g32/bfb7fefffffeg56/effaffcfffdfefffffeffeffffffbg13/dffeff",
  "ffff7g11/9ffff9ffbff3ffffffdffffdg24/dg10/dg12/3g11/dffffdg126/dffff9g27/7g11/dfbg11/d",
  "fffffbg21/5fdfffffffff7g16/bfff7ff5fffff5ffffffff7fffffffddffffd1ffffffffdfffffffbg15/",
  "5ffdg14/6ff7g13/edfdfffffffffcff5fcfffffffff7f7ffeffeffc9f8afffffcfeg23/ddf79fcff8fffd",
  "f56fe7g14/dfdffffff5feg15/7ffffedfdfff1f97fafffffedfdffbffaffffff6fffff5ff9fbg11/cefef",
  "ffffffffbffffbbffffbffffffeffffeg12/efeffeffffffffeg11/bbfbg18/bfaffaffffffeg22/3fffff",
  "ecffdfeg11/efffdfdfff3fcfff3g11/3f2ffffff3fffffbffbg32/bfbfffffeg15/eg13/effbbfbg11/ef",
  "fbg14/bffbbfaffbg126/9fffff5fdg35/d9ffffdffffffdg20/dfffffbfbg12/7f7ffffffcfffffffdff7",
  "ffd7ffeffdffffffffeffffffffdfffff5ffffffffeg166/9fffffbeffdfccffdg13/6g18/dffdfcg12/af",
  "ffff1ff9f7dffffdfffdfcg20/dfffffddffdffdg14/efefffffddffffbfffcffdffffabg14/9f9fff9f9f",
  "fffffdffeg11/dfffffdfffffeff5g23/dffffffffeff3g34/bffffffdg130/dg29/ddfffff5fffff7ffff",
  "eg29/e5fffffdg127/eg78/bffffafffffeg12/eg14/5ffeff7g11/7g11/5ff4g13/b3ffffffff2fffffdf",
  "fbg11/dffeg11/afffffbg47/eg17/eg52/eg17/7g11/effbffffffffefffff7g29/6g216/"]

/-- Packed bitset 3 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask3 : Nat := sunMask% [
  "g26/cg29/dffcg38/eg173/dff7g32/9ffbffeg14/7g18/7g25/effffffbf2ffbg107/dg14/eg20/dg39/d",
  "g29/dg23/bg208/bg21/5g11/7g29/7g16/dfffffd3g16/bg15/dg47/eg19/effefffbf8ag32/df7g15/7g",
  "23/7g22/edfffff1ff7fag27/5g94/bg18/bfbg38/ecg16/efffffdg23/2g12/bg43/eg15/eg17/bfbg11/",
  "effbg14/bffbbfag174/bg38/bfbg35/dfffeffdffffffffeffffffffdfffffdg187/ecg16/eg47/7dg38/",
  "dfffffdg14/efeffffffdg16/eg60/5g23/dg46/bg429/bg38/5ffeg26/5ff6g14/3ffffffffbg160/eg32",
  "/bg261/"]

/-- Packed bitset 4 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask4 : Nat := sunMask% [
  "g26/cg74/ag116/eg14/dg12/dg11/7g13/cff73g31/9g39/7ffffffff7g16/effffff7f6ffbg36/7feg13",
  "1/9g83/dg126/dffff9g27/7g53/5fdfffffffff7g29/7g16/dfffffd7g16/bg15/dg34/eg12/cffdg22/e",
  "ffcag35/bffff8ffffffffe7g23/7g17/7g11/7ff7fag11/bg15/7ffbg26/bffffbg119/ecffdg19/dffff",
  "fffffbg11/bf6g15/bg40/eg15/eg13/efffbfbg11/eg17/bfffbfbffbg210/bg23/cg20/dffffffffefff",
  "fffffdfffffdg175/9g12/cg59/7fffffdg44/dg16/eg11/bg11/abg16/bfffffbg21/dg11/eff7g23/dg4",
  "6/bg350/eg78/bffffag18/eg14/7ffeg14/7g11/5ff6g14/3ffffffffbg35/ag157/bg261/"]

/-- Packed bitset 5 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask5 : Nat := sunMask% [
  "g26/cg71/bg173/dff6g17/eg14/9g65/eg11/bg107/eg14/eg47/9g210/dffff9g27/7g31/bg21/5g11/7",
  "g20/7ffffffff7ffffffff7fffffffdfffffdg17/bg15/5g34/eg12/eg26/dfcag44/dfdg27/5feg15/7ff",
  "fffdfdfff5fd7fag11/bffag12/5ff9g62/efeffeg83/ecffdg17/dfdfffffcg15/3f2ffffffbfffffbffb",
  "g40/eg15/eg17/bfbg11/effbg14/bfffbfbg213/bfbg21/cg13/dffffffdffffffffeffffffffdfffffdg",
  "175/9fffffffffdfccffdg13/7g36/effffffffbffdffffffffdfdg26/ddfffffdg16/eg41/dg12/dg14/d",
  "g11/eff5g23/dffffffffeffbg34/bg167/ddfffff7g41/7fffffdg206/bg23/eg14/5g17/7g11/5ffeg13",
  "/b3g29/dg14/ag71/eg70/7g14/bg261/"]

/-- Packed bitset 6 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask6 : Nat := sunMask% [
  "g23/7ffdg207/5g11/cffff5g23/7ffffffdg17/7g23/6g23/7ffffffff7f7g14/effffff7f6g39/7g128/",
  "dffffdfffff7ffffffdffffdg35/dg156/dffffdg81/5g58/dfffffdfffffffffdg23/dg17/eff7g13/edg",
  "11/eff7g16/effeffcffcffffffcfeg23/dff7ffdfffffffff7ff7g23/7g22/edfffff5g10/edg14/7ffff",
  "f7g17/eg107/eg22/7fffffecffdg13/efffffdg21/7f7g56/eg15/eg13/eg17/eg23/eg135/5g50/dg20/",
  "dg29/eg17/effdffffffffeffffffffdfffffdffffffffeg173/effffecg16/eg47/7dg41/dffdg14/efeg",
  "15/cffdffffeg21/dg23/dfffffdffffffff7g23/dg515/7ffeg26/5g17/7ffffffff7fffffdg29/eg53/e",
  "g365/"]

/-- Packed bitset 7 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask7 : Nat := sunMask% [
  "f5g11/bffe6fffffffdcffff5f9c0ffffefffff6fffcde4fffffffdfbf7f5ed65g13/5eff8f9bbcff99960",
  "g114/bd8fcffffffffdffecffffffddcffcddfffabfffea9fffefdddfedfffffffdfff99fafcfffaffefff",
  "fff9ddff9fd9fcffd9fe8fffffff383f977ffff13fbf0ffffff67effe83f1f4ffbbfaffffffcfcdfcg11/1",
  "d3bff5g24/dfd5feg115/dafcffffffff5ffe8fffffff7fffdffff42ffbffbf5fffff7ffeffffffffdff77",
  "ffbf7g14/5effcfffffffdff64g114/69f1ff7bffff4bfff1ffffffcdf7ffebfbg11/3g14/5dfff7ffffff",
  "fbfbf7ffffff5ffff97df3ffdff5f5ffffff0583edf7fffff1fbe8ffffff45effcfff368fffffe1ffb6fe7",
  "effeg12/91af6fffabeeffffffffdf6c55f3ef9b9368g12/77ffff33fbf2ffffff77ffffa3f3fafffffeff",
  "fffff7g11/bfffba3afffffe7f6fffffffbfffb33b3fffbb3f2ffffff2fc3f1bfffff3ffbf1ffffffefcff",
  "efff360ffffff2ff37fffffe5ffffff3ff3f3ffa745ffbbeeffffff3fcf6f3fd35fffbf6fffffffafeffb3",
  "g17/77f7ffb7fffbffffffbffbffe7eg12/3fbffffffffe3ffffffff77eg21/8da9f9bg18/7effe8df9f8f",
  "ffffbf7fbffd5eff4fffffffdfbg13/6ffffff95eff0dffbfffdb9f0ffffffd7ffe1bg17/c5fffddfff77b",
  "ffffb8dfffffffff5ffffff8dffffd5ff7fffffeffffffff5ff6395ff7f9dff6g116/7efe737g28/bfbbfb",
  "ffffffffefe7g10/73bfffeg13/37ff63f7ff7fbffbf7ffffffdffff5ffffffcffdg11/7ffeffdfdffffff",
  "cg10/7g12/cff5f5g12/dffff5fff7g14/9999d53bffff19fbffffffff7feffe9dfd5dffffff9dffffffef",
  "f6ffffff5dff7599ad45g12/7dcf6419fb6ff9ff64g12/33fffffbf9e8ffffffcfffff83f148fffffe2ff3",
  "6g19/9bfdcdg12/dbffe813ff5fdff565ffffffa9b9cffbfffff9fbfffffffffdffffbdf9dfffbbefedfff",
  "fededfffffffff9fbffaffdcfffabffffffffb9ffffb9bfcfbfb9efffffffedddefffffffcffdefffffffc",
  "fdfffabfbg14/edfdefffffffcffffffbbffffbbg16/ddfefbbbbefffffff9f9fdfbfffff1ffff3ffffff5",
  "fd7ff9ff357bffbfb1ff37g13/1ff37bdff75fffb7g10/dfff3ff37f9f9f7g14/3fffff9fbedfffffff5ff",
  "fcf1f1f4ffffeffdfbeffdcde4fffffff9f3f5f3a7fffbfbg15/7ffeff9bffcffffff6ff7ef77ffff6ffdf",
  "fffffff45c7fff5f5cfffffff75f7ffddcdefffffff4dff7fdff55fffe7g14/ddffdfddf5ffffffff3ba3f",
  "3ffffff3ffbf6ffffff7ff7ffbbf3fbffffff3ff3g17/7f7bba7f7ffe7f7g12/3bb3ffbff3f2ffffff5ff1",
  "ffffffff2ffbg11/7fff7f3fffffbff17f7g14/cfffffd7fffffff3ffffffff37ffff9ff3g14/23f5effbf",
  "fffabfdefffffff67f7ffbffdefbfffef3ff77g19/bff77ffbf7effffffff7ff7f7bffeg14/3bbf7ffffff",
  "fbfbg22/bbg13/7g13/bbffffff7f7g10/7fffbbg230/"]

/-- Packed bitset 8 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask8 : Nat := sunMask% [
  "g17/6ffffffffcg19/6g21/ef67g14/effeffffffffbf6ag116/cfcg12/dg12/dg15/eg21/efeg21/9ffff",
  "f9feg10/7fdffffff1ffff0ffffffefeffedff5f5g14/cdfdg42/dff5feg131/8g16/6eg28/7fffff7g18/",
  "eg10/75g114/eg11/cffff1ffffffcg20/7g29/bf7g21/5f5ffffffffd7fdg11/dffffffdffffffff7g36/",
  "7g19/dg34/6g12/eff7feg30/efeg30/3f2ffffffefc7f5g18/efcffefff764ffffff7ff77ffffffdfffff",
  "f3ff3ffffe767ffbffeffffffbfefefbffbg14/efeg45/efeg57/cfedfdg20/effecffdfeg17/dffffffff",
  "fbg13/6ffffffbfeffedffbffffb9f3g35/dg12/eg17/9g35/9fffeg179/7g29/7fbffbf7ffffffdffff7f",
  "fffffcg20/dffffffffeg23/eg43/dfdg29/7g15/eg13/7fffef6g15/efeffffb7g30/9ffffffcfffffcff",
  "dg56/1fff7fdfff77fffffffffdcg28/dg16/eg19/efffeg17/bfffffb9efffffffefddffffffffdg11/ef",
  "dg24/dffffffffdg37/bg26/7g16/77g24/3ff37ffff77fffb7g17/b7g234/7g11/6g15/7g29/7fffff7f7",
  "g24/bffff2ffffffdff5g23/7fffff7ffffffff7ff7g14/dg14/3ffffffffbfffff9ffbg14/eg11/ag21/e",
  "g11/7g23/7g112/7f7g14/bg231/"]

/-- Packed bitset 9 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask9 : Nat := sunMask% [
  "g17/6g28/efffcde4g11/7ffef67g14/eg12/b7bg116/afcg24/dg16/efffffeg12/9ffafffffag25/e9g1",
  "1/dffffff7ffff7g30/dfddfdg14/bff7g24/dffdg118/afcg59/7fffbf7g15/eg13/ecg117/3ffffffff4",
  "ffff1fffffffff7g32/5ffff7fffffffffbg13/bffffffdffdf5fffffffff3fdg11/cg11/dg16/6g19/bff",
  "f6ffffffeg10/6effffff9ff36g115/bfe3ffffffff7ffbf3g24/6fff7fffffe7ffffff3ff3ffffa767ffb",
  "bfeffffffbfeg13/6fffffffbg49/eg12/3g10/efffffffff7g23/9faffdg42/dffff5g47/3ffffffdffff",
  "5g23/dg12/eg10/5ffffffdg35/dg123/e7g44/efeg11/7fbfffeg17/efffffffbffbg13/7g36/eg23/eff",
  "ff7g17/7g18/dffbd7fffffffffbg34/efffffffffdffffdffaf6g13/7g15/ecg23/dg24/6g27/eg17/eef",
  "fffffdffdedfffffffffbcg10/bg54/eg28/bg11/dffffffffcg35/effdffffffffdfffffffbg27/bg11/9",
  "g11/5ffff7g24/7fff7g13/1ff37bffff7g52/bg36/eeg11/7ffb7fffffbg25/eg18/7g35/dfcfefffffff",
  "5fff7fffff7fffeg35/e7ffffffff7ffff7fffffffff7g14/7g20/7f7bfa7f7fff7f7g18/bffff2ffffffd",
  "ff1g23/7g14/7g17/dg14/3ffffffff7g27/eg41/7g23/7g17/7g34/bg37/7g21/7f7g10/7g235/"]

/-- Packed bitset 10 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask10 : Nat := sunMask% [
  "g17/7ffffffffeg13/efffffeg18/7g20/effeg10/eag116/efcg12/cffffffffeffcg11/effffefffffeg",
  "12/dg11/eg14/dfffffffecg11/d7fffff3ffffeffffff6feffeffffffffbffeffffffefcdfcg11/dg30/d",
  "ffdfeg152/bffbg22/7g35/ecg114/eff7ffffffffcffff1ffffffcg35/dffff7fffffffffbf7g21/5f5ff",
  "ffffdff7g20/5g17/7fff7g43/7g34/eg23/eg23/bg33/bfaffffffefe7ffbfffff3ffff3ffffffffeffeg",
  "12/7fff7g13/3ff7g13/eg12/bg17/efffff3g17/7ff7g20/efeg57/cfeffdbg19/eg26/dg23/7ffffffbf",
  "ffffdg10/3g30/eg17/eg17/eg27/efffff7fffff6g117/efe77g31/bbfbffffffffefeg11/7g29/7fbffb",
  "f7ffffffdffff7g36/eg68/ddg10/bg34/eg37/effffb7fffffeg13/7g10/9ffffffdg65/5fff5fdffd77g",
  "10/cg10/bg22/bbg10/eg23/abg18/cffffbffffffffeffdffffffffcg11/eg26/dffffffffcg53/bfffff",
  "7ffff7g42/3ff37bffffffffbg15/3ffb7g28/bfdg11/cg20/ddecfffffffffbfdg35/cg117/7ffffffff3",
  "ffff6g24/7g20/7f7g24/3fbfffbffff2ffffffdff5g23/7g11/bff7g17/cg14/3ffffffffbfffff9ffbg1",
  "7/5eg19/eff7g12/efffff7g28/7g18/eg51/bg36/7f7g14/bg231/"]

/-- Packed bitset 11 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask11 : Nat := sunMask% [
  "g13/bfff6g28/efffcfe4g11/7f5ef65g13/5effff9bfffffff6ag114/bfffcg19/dffffddffffbffffffb",
  "fffeg19/9fffcg13/bffffdg10/effffffffbb3fdffffff7bfff7g12/dffdf5g14/ddfdg13/bbg27/dff5g",
  "117/dag10/5g11/7fffdffff62fffffff5fffff7g15/7ffbf7g14/5eg10/dfffdg223/7f3edfffffff5fff",
  "cffffffd5fffffff3f8ffffffbffb6ff7fffeg12/9fff6ffffbeg11/6cd5f7ffdff76cg114/7fe3f5g27/3",
  "60fffffffff37fffffe5ffffff7ff3f3ffa745ffbbefffffff7fcf6f7ff3ffffff6fffffffbfeffbg36/bf",
  "fbg28/ebg10/eg21/9daff9g24/8dfff8g13/dfffdg31/dfffddffffffdfff9g30/dffffdg12/9g10/dfff",
  "fffbg29/9fffffdg120/7g62/7g26/7ffffbffbg13/7ffffffcg14/7ffeg11/dg10/7g12/eff7f5g17/5g1",
  "9/9fbdffffffff9g20/7ffffffffdffffffeg16/9ef4g14/ddffff9fbfff9ff6g24/9g16/ecg34/ddg16/e",
  "ff7ffffffff6fffffffb9f9cffffffff9g17/dfdg27/bfbffbffdcg13/b9ffffb9ffffbff9effffffffdfd",
  "efffffffcg17/bbfbg15/dfdeg14/bbg22/ddfffbbffefffffff9g16/7ffffff5ff7ffffff77ffffff1ff3",
  "7g13/3ff37bdff75g22/3ffbfff7g240/eg12/bbfbfbffffffbffbg20/bfafffffeg15/bbbbffbffbfafff",
  "fff5ff7ffffffff7g14/7fff7f3ffffffff57f7g29/3ffffffff37ffffdff7g15/bg11/bg20/eg11/7g23/",
  "7ffbffeg11/7ffbg17/3fff7fffffffbg39/7g13/bfffffffff7g14/bg231/"]

/-- Packed bitset 12 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask12 : Nat := sunMask% [
  "g17/6ffffffffcg13/6fffff6g15/dg38/8g116/c7cg12/dffffffffcffcfffffffff772fff767fffffdff",
  "df54fff3f9fffffffffbfeg14/9beffff360fff7fffffffdffffff1ffff8ffffff6feffeffffffffbffaff",
  "ffffefcdfcffbdfd9fbdf9g30/dffdfcffffffffeffdg11/cffffffdfeffdffffffffbg21/dffffdg11/eg",
  "12/dg10/afffffdffd5f5g11/0ffffffffddg10/b77bg15/dfcffd559g22/eg10/565g117/7efffffffcff",
  "ff1g21/767fff7f7fffffffff9ffdg14/bf7g12/dfffeffff575ffffffffd7g20/5g14/77f7fff7fffdfff",
  "ff935g15/bg15/5g32/df4g21/bf7g15/9fdaffffbg27/dffdff9f8fffdfdffe7f7ffffff3ffbf3fffffff",
  "fe7feg12/7ff77fffffffffb3ff3fb37bffffffffeffeg12/bffbg16/efffffffff3ff3f3ffffff7ff7g20",
  "/efefeeffff77ffff7bg39/7ffffedfdg20/eg14/3fff7f7fffdfdffb9f5cfb3g11/3f7ffffffbfffffdff",
  "9fffffff3g47/beg17/bg35/bfffeg153/bbfbg16/77ffbf7bg28/7fbffbf7g11/7ffffffcg29/efffffff",
  "fdfffffdg52/dddg10/9g24/6fffff7fffcdffffd9dfffdd5g23/efffd96g10/dg17/9f8ffffff5ffdfcg1",
  "1/7fffff7fffffffff9d4g30/5ff97fdffd75fffdfdffcdcg10/bg10/ddg22/efffff99ffffbg11/abg16/",
  "9deffff9effffdfffffdffffffffcff5ffffffffeff5g23/dfffff3ffcff17g31/dffffffff7g14/7ff7f7",
  "ffffff7g14/373g14/bbff3ff37bffffffffb3f7g14/bb7g10/7g14/7ff7fcffffff7fd5fcfffffffff766",
  "ffffffffcdecfff754g30/7ffffffff56cg117/7f7ffffffeff7f6g21/7f7eg53/bffff2fffffffff5g23/",
  "5g10/b3ff7ff7g10/b5ff4g13/b3ffffffffbfffff9ff9g11/dfffffdefffffffaffbg24/6f7fff7g10/bg",
  "17/bg12/efffff6g10/dg17/3g22/b37g16/77fffbbg10/b3f7g14/bg12/7g218/"]

/-- Packed bitset 13 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask13 : Nat := sunMask% [
  "g17/7g83/ag143/eg29/6g17/eg23/7g47/eg11/eg114/dg16/eg23/eg234/dffff1g21/7f7fff7f7g51/5",
  "f5fffffffff7g20/7g14/7ff7g14/bg32/5g34/6g21/bf7g15/9ffag59/3ffff3fffffffff7feg15/7g11/",
  "7ff3g16/eg12/bg44/7g20/effffefffff7g95/7fffffffffdf7g15/7f7ffffffbg65/eg17/bg35/bg158/",
  "bfbg17/7g36/bffff7g11/7g36/effffffffdfffffdg175/9ffffff7ffdfcg11/7fffff7fffffffffdg32/",
  "5ff9ffdffff5g33/dg71/dfffffdg14/cg11/eff5g23/dffffffffeffbg56/7ffff7g42/7ffbg11/3g17/b",
  "g26/7g26/7g11/dfffff7g32/7ffffffff7g119/7f7g11/6g21/7f7g54/bffff2g33/5g11/3fffff7g11/5",
  "ffeg14/3g44/ag44/bg17/bg71/3g23/bg11/3f7g246/"]

/-- Packed bitset 14 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask14 : Nat := sunMask% [
  "g17/7ffffffffcg13/eg60/ag116/cfcg12/dg11/cg11/effffeffffffdg11/dg11/eg14/dfffffffedg11",
  "/dffffff1ffffcg20/bffeffffffefcdfdfffdfffffffdg30/dffdfcg131/9g20/bffbg22/7dg34/edg117",
  "/7ffffffffcffff1g22/effff7g11/9ffdg14/bg18/effff575ffffffffd7g20/5g17/7fff7fffdfffff93",
  "5g15/bg15/7g34/cg21/bg20/affffbg54/3ffff3ffffffffeffeg15/77fffffffffb7ff3fff7g12/eg12/",
  "bg41/7ff7g20/efeg54/7ffffedfdg20/eg18/7fffffdfdffbffffffbg11/bffffffffbfffffdff9ffffff",
  "f3g48/eg57/eg153/bbfbg22/7g29/7fbffbf7g11/7g36/effffffffdg58/dddg35/efffffffffcdffffd9",
  "dg29/efffd97g10/dg19/9ffffff5ffdg29/9dg31/5ff97fdffd77fffdfdffddcg21/ddg22/eg23/bbg16/",
  "9deffff9g11/dffffffffcg11/effdg23/dffffffffcffbg32/dg23/7ffff7g42/3ffb7bffffffffb3f7g1",
  "4/bb7g10/7g14/7ffffcffffffffdffcg11/effffffffddecffff5g31/7g10/eg117/7f7g11/6g78/bffff",
  "2fffffffff5g23/5g11/bff7ff7g11/7ff4g14/3g14/dff9g17/dffffffffag29/7g62/dg40/bbg17/7fff",
  "ffbg11/7f7g14/bg12/7g218/"]

/-- Packed bitset 15 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask15 : Nat := sunMask% [
  "g101/eg143/eg17/7g29/eg23/7fff7g14/bffffeg23/eg11/effffffbg158/dg23/dg11/7g23/dg164/cf",
  "fff1g21/7f7fffff7g12/dg14/bg25/7g30/5g14/7ff7g80/dfcg21/bg20/ag59/bffff3fffffffff7feg2",
  "7/7ff7g16/eg12/bg44/7g20/effffeg51/7fffffdfdg41/7g36/bg16/3g48/eg214/bg54/bffff7g11/7g",
  "36/effffffffdfffffdg173/df9ffffff5ffdg13/7fffff7fffffffff9g32/dff9ffdffdf7g117/dffffff",
  "ffcff5ffffffffeff5g23/dfffff3ffcff9g32/dg71/7ffbg11/3f7g15/bg31/dg11/dfffffffff7g11/dg",
  "176/eff7f6g21/7f7eg53/bffff2fffffffff5g23/5g11/3g17/5g17/3g35/dffffffffaffbg41/bg17/bg",
  "71/3g23/bg11/7f7g246/"]

/-- Packed bitset 16 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask16 : Nat := sunMask% [
  "g17/7ffffffffcg19/7g54/ag116/cfcg12/dg11/eg16/effffffdg23/eg14/9fefffffe8g30/7g25/eg11",
  "/bg38/eg30/dg52/eg23/eg23/1g82/65g126/cffff1g27/7g11/dg19/7g21/5f5ffffffffd7g20/5g17/7",
  "fff7fffdfffffd77g15/bg15/5g34/6g42/ag32/dffdffff8fffdfdffeff7ffffff3ffff3fffffffff7feg",
  "12/7ff77g10/7ff3fbg14/eg12/bffbg16/efffffffffbffffbg30/efefeg58/dfdg45/dfdfffdfffffbg1",
  "1/bf7ffffffbffffffffbg56/eg17/bg35/bg181/bg31/7fbffff7g11/7g36/effffffffdfffffdg175/9f",
  "fffffdffdg62/5ffdffdffff5fffdfdffedcg22/dg22/effffffdffffbg11/abg16/bfeffffdg11/dfffff",
  "fffdg11/eff5g23/dffffffffeff37g55/7ffff7g42/3ff37fffffffffb7g16/bb7g39/dg23/ddeffff75g",
  "162/7g11/6g78/bffff2fffffffff5g23/5g14/7ff7g11/5ff6g14/3ffffffffbg20/dg14/ag33/7g47/eg",
  "71/7fffbg12/7f7g14/bg231/"]

/-- Packed bitset 17 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask17 : Nat := sunMask% [
  "g17/affff57ff8bg18/7fffcddcg14/ed5dg14/afffffbbfbffef7ag118/cfffffff9ffff9ffff0fffffff",
  "cffff1ffffff2fff2fffffdfffff77ffffff9fff0fffff77ffffff3g10/bbfff2fffffff2fag20/aefeffe",
  "fff777g14/effffff776g36/bff77eg114/2fafffffffffeffff8ffff92fffffdefff20ffffff6ffffceff",
  "fcg13/bfbf37g12/3g13/bffdffffffeffffbffffffeg10/bffbffffffffag17/efffffeffffffefbg17/a",
  "fffffbffbffaffbfffffffffdffffffffdffff9g27/7g11/dg26/7g11/dff5fdffffffff81a1g11/cffff2",
  "fefb3fffff1f1g12/efeffeffd577ffffff9faf27ffa3e7g10/6fdff7f7dff5fcffffffeg11/bffffag12/",
  "aff3g11/3feffffffffeffeffffffefeg15/3fffff3ff3f3bfeffaffffff7fc381g21/3fefffba8fffffff",
  "ff33dffefcdfff7fdffffffffaf8dffbfafffffff7fcf2f7ff333g12/afefabffffffbffffbffffebbfbbf",
  "faffbabffffffaffbag27/bbbg31/8faff9g17/aefaffe8ff9fafffffffffbfefffffdfffdg28/afffdffb",
  "ffffadffffffff9fffbbffffff9ffff9ffff2fffaffccfff2effffff0fff2dffefffffeffcffffffffbfff",
  "ffef2fffffff3faf2f3fbf3bdfaf6bg114/dfdddg17/1g27/dfffffff7g10/ddg19/dfff7fbfff3fffffff",
  "9f89fbffffffeg11/bfabffaff9f9ffffff8ffffdfffdfdffcdffffffffefeg15/bfbg14/dffffffffdfdg",
  "17/0ffffbffffff3g11/7fffcfdfffcf4fffffffffef4fffefefffffffffcf6ffffb3fffcf0g24/9ffff02",
  "afffff8ffbecffffffaffbacg10/d5ffffff9fff95fff76g11/af9fff37dfff4fffffffaff98g17/dfbffb",
  "ffcffdeg13/efffffffffefffffff8ffdg14/bfffbfffffbf9fffcfffffffffcdffffffff9fffffffff7fb",
  "f83ffbffb3g16/defffcfeg15/af3fffffffffcf6fffffffbfafag226/58fffffffafffffffff8f2ff7fff",
  "ff72g10/7ffffddcffff54fffffffafed4fffe72g22/5g10/bfbbg11/efffffeffffffbffbbbffffffbffb",
  "aeg20/efefffafag13/bfbbffbfeffaffffff5ffddfffffffafffffffffdffff7fffff3ffffffff1g14/5d",
  "g16/3bfffffff3fffff1ff3bg25/ag17/ag35/ag17/7g25/bffbg16/3g35/7fffffffffbfbfffff3g15/bf",
  "3bg228/"]

/-- Packed bitset 18 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask18 : Nat := sunMask% [
  "g22/d7ffdg23/ddddg15/dddg166/5fffffffcffff5g16/dfffff77ffffffdfffdg13/7g15/7g40/777g14",
  "/effffffff6g39/77g138/7fffffdeffffcg12/efffdg262/5g30/7g35/7fffffffdg23/dg47/eff7g13/e",
  "g11/effffffeg23/7ff7f7g15/7g23/7g18/7fffefdg15/efdg13/7fff7f7g47/eg211/eg15/eg13/eg17/",
  "eg23/eg139/5g47/dg19/dg47/eg11/cffffffffdffffefffffffffefeg61/5g23/7fffffdfffff7g11/dg",
  "17/7g11/5g31/efffffcg11/eg52/7dg41/cffdg32/effdg26/dfffdg33/dg24/dg294/dg10/7g16/ddfff",
  "fff7g16/7g23/5g138/dffff7fffff7g41/7ffffffff7fffffdg147/7g35/7g265/"]

/-- Packed bitset 19 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask19 : Nat := sunMask% [
  "g23/7ffdg23/ddfdg15/dfdg20/bbg126/dg17/afffffffcffff9ffffffbfffag19/9fff8g13/bg11/bg13",
  "/bg20/bg11/7g60/bff7g118/ag19/96fffffdefff60ffffff7fffffefffeg13/bfbf37g12/3g134/dg80/",
  "7g11/dff5g11/1b5g16/3g10/1f1g34/37fffbf7g10/7ffff7fffff5g38/aff3g32/efeg21/3fffffbg13/",
  "dbf1g23/efffbe8g10/3fffffedg14/af8dffbfafffffff7fcf2f7ff3bg17/bbg17/bfffffffffbeffffff",
  "fbfffbg28/bbg144/bg20/effcdg11/1g25/bfffffeg11/efff3fbfffdfbg119/dddg17/9g27/dg18/ddg1",
  "9/dfffffbg13/cg23/efffeg11/dffffffffdfdg12/efeg43/dg17/0g11/7g35/4g22/bbfffff0g29/02ef",
  "ffffcffbecffffffbfffag19/9fff9dfff77g11/af9fffbfffff6g40/deg31/bffdg18/bfffffbfbfffcff",
  "fffffffddg26/bffbg17/deg23/bg19/bfffbg245/ef6ff7fffff7eg15/ddg14/bffd5fffe7eg22/dg10/b",
  "fbbg17/effffffbffbfbg10/eg21/efefffefeg13/bfbbffbg15/dg17/dffff7fffff3g41/3bg13/dff7g4",
  "4/ag35/bg17/7g45/3g47/bfffff7g17/bg229/"]

/-- Packed bitset 20 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask20 : Nat := sunMask% [
  "g26/cg19/7fffcfdcg14/efddg14/afffffbfffffff7ag118/cg12/dg12/dffffdg10/efffffdg13/9fffc",
  "g13/bg11/bfffefffffff2feg21/efeffefff7f7g14/eg48/7feg114/7fbg14/8g16/6cg16/eg13/bfbg15",
  "/3g16/dg117/dffffffffdffff9g27/7g53/5fdffffffff93g29/7g32/dfbfffffbg15/dff7g31/eg12/ef",
  "f7g11/7g20/efeg24/7ffbffffaffffff7fc3f1g21/7feg15/77fffffcdg14/afcdffbfefffffff7fef6f7",
  "ff3g14/affffbffffffbffffbg57/bg174/efffffffcfffeg21/bfffffefefffffffffafffffbfffdfbffb",
  "g208/7fbg11/dg11/eg17/effdffffffffcffffffffdg14/eg45/dg29/7g17/dg17/cg17/6ffffb7fffff6",
  "g24/9ffffffefffffcg11/eg47/9fffffdg41/effdeg13/eg17/affdg26/bfffefffffffffddffffffffdg",
  "13/d7ffffff7g16/dg46/bfeg333/bffbg11/eg28/eg21/efeg25/bffffaffffff5ffdffffffffeg14/7ff",
  "fff7ffffffff5g32/3ffffffff3fffff9ff3g26/ag53/ag17/7g25/bg65/bg23/bf7g229/"]

/-- Packed bitset 21 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask21 : Nat := sunMask% [
  "g23/7ffdg23/ddfdg15/dfdg166/5fffffffdffff5g16/dg17/dfffff77ffffff7g15/7g41/77g63/77g13",
  "7/defffffdfffffcg12/eg251/7g11/dff5g11/7f7g16/7ffff7fffffdf5g34/7ffff7g17/7f7g45/7g32/",
  "eg23/7ffff7g17/7g21/7fefffffcg16/ddg14/efddg12/7fef7f7ffff7g254/eg15/7fffffffeg23/efff",
  "ffffff7fefff7g147/dg47/dg19/dfffffffff7g58/dg14/efeg61/5g11/7g17/dg47/5g30/eefffffdfff",
  "feg59/7g42/dffdg32/effdg26/dfffdg58/dg34/cg11/eg249/7ff7fffff7g40/eg56/eg44/efffffeg55",
  "/dg67/dg147/7g301/"]

/-- Packed bitset 22 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask22 : Nat := sunMask% [
  "g12/cf0ff3bf3b3bafabbb9f9b9b3f2b236ffff70fcd03ffffff1f1b11cf4d454f0f4fff1d2f0f091g13/4",
  "f4d45ff45ffffffffef4fffff75ff4ff5ff5ff5ff6f7fff6f6fff4f45ff5f55ff7f77ffcf45ff6f4fffff6",
  "5ff4f75ffffffff5fc5ff4f45ffff8900ffffffff8bffffbb3fffaf10fff913ffab22ffaf22ffad00ff8ff",
  "2ff9f51ffcd64ff8f50ff8d04ff8910ffffffffcdd4ffcd4fff1511ffffffff5ff33f373b3fbf113f1d13f",
  "f3773g14/9df93f1511fff7777f5f55ff1591ff1551ffffff7ff755ffddddff6ff5ffffffcf2ff31fbff9f",
  "fffff1fbff7affffbaf2ff31f3ff31f2fff1f3ff1ff7ff74f3fffff3ff16ffff5ffffff5f6ff56f6ff5ffa",
  "bafffffffff1bffffb99fff2111ff1113ff23a3ff6f23g14/1159ff454fffffffff1511ff555dfffffffff",
  "545ff4545g111/3f2ffffffcffff21fffff0ff1f01ff1f32ff3f26ffff24ff5f85ff5f41ffff1dff7f5fff",
  "ffffff5f0fff5f0ffffff4ffdf44ffdf6g218/4544ffffffdf1bf33f31f90fa114ff11132f2362af6f220f",
  "0520ff11f11f111fcf55454f0ff0ff55550f41f0ffffff4f45444f45f4ff2322g14/333f6f23b2ffffff2f",
  "23663f2f22efafaa3f23f23f3333ef7766ff6f62ffff327f7333ffffff6f6f6f6fe76effabacffffffcffb",
  "fe9fb99dffa99ebff99fbfbbbfafefbedfbd9fbfbbffffffffdffdccfffffffffdccg12/cfedccffffffff",
  "45f4ffffffcf4ff67f77ff4fe5ffffffff6f67ffefeffe4f45f55f55f55f55f5dfd5f54f4ff4ff4df4ff45",
  "fcg12/4fcff4g12/ef5ff67f757f6f75567f55576f77666f7ff66f77667ff7f6ffffffef55466f5f46ff75",
  "4e6f555effffff7f77666f554ffff900g14/39992f2b321f391f2fab263f3f334f4d4ffffff2ffffffef4d",
  "44cf0f40ff2d040f1910ffffff4f4d444f4d44ff2323ffffffcf0bf3ff711f0fa3131f1313afabab3f3f33",
  "ffffff1f01f91f1111df7f55ffffffff05011f1111ffffffcfcdcdfffffffff3f3ffffffcf0bf31fb1f9af",
  "a9f91f91f32f27f32f2ff32f25ff5f01fb1f31ffdf55fd6fffffff27f30f09g14/4f45f5g111/bc8ffffff",
  "cf6bf21f73992f63d01f53932f63a2ef6fe60f47801f43f81f53f1cf67c44f4fc0ff47f30fc3f0ffffff4f",
  "47cfcf4fc4fff544ffffffef4fff3f39194f655f9f9b9b3f33332f2f220f15001f01f05f5555df4544ffff",
  "ffff0500g12/6f67664ff544ff4141ffffffcf4bf31ff1594f65553f51136f63232f6f234f454f1f41f11f",
  "f111g14/cd210f4191ffffff5f55d5cfedcdff01f0ffffffdf1bf39fb9d9ffffff3fb3f3ffffff2f6fe29f",
  "8dc85f0ff11f5fd1df45cf6fffc0ffffc08f01dfffffff4fc5cc4f45cfff233affffffef2bf2ffffff0f21",
  "90ff11176f233affffff1f0500ff01f05f1111df45444f0f50ff05008f0118ffffff4f47467f67e6ff4d44",
  "ffffffdf0bf31ffd191f2f101f1913bfaba2ff3f33ffffff1f09f41f1911df4d445f0f40ff0f001f0910ff",
  "ffff5fcd44df4d44fff900fffffffffbf25ffd5f6ff9525ffb97efff666fffe66fffa2fff9f0dfff5fffff",
  "ff4fff4fffffffcff999g12/cffd44ff3931ffffffff6fffff3919ff6d54ff3913ff2b22ff2f2fff2d40ff",
  "f9f0ff7d55fffd4cff3f55ff2d00ff3f51ffffffff6d44fffd55fff508ffffffff8ff2ffbdbffff530ff15",
  "1fff2722ff3f3fff0f00fff5f0ff1551ff6766ff4f44ff4501ff4554ffffffff4544ff4544ff4f4fffffff",
  "ef2fff1f3f1f0f2f1f5fff5f2f2f2f3f3f3f4f0faf1f0fff1f5f1fcf4f4fffffffff0f0f0f4f1fffffff4f",
  "6f4f4f4fffff0111ffffffef2bf21fb1190f21103f33f72f23232fff220f15f81f01f03f1111cfc5445f1f",
  "51ffad88g12/4f4544cf45c4"]

/-- Packed bitset 23 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask23 : Nat := sunMask% [
  "g12/cf0ff33f3b3bafabbb9f9b9b3f2b236ffff70f0d03ffffff1f1b11cf4d454f0f4fff1d2f0f091g13/4",
  "f4d45ff45ffffffffcf4fffff75ff4ff5ff5ff5ff6f7fff6f6fff4f45ff5f55ff7f77ffcf45ff4f4fffff6",
  "5ff4f75ffffffff5f45ff4f45ffff8900ffffffff8bffffbb3fffaf10fff913ffab22ffaf22ff8d00ff8ff",
  "2ff9f11ffcd64ff8f50ff8d00ff8910ffffffffcd54ffcd4fff1511ffffffff1ff33f373b3f3f113f1513f",
  "f3733g14/9df93f1511fff7777f5f55ff1511ff1511ffffff7ff755ffddddff6ff5ffffffcf2ff31f3ff9f",
  "fffff1f3ff3affffb2f2ff31f3ff31f2fff1f3ff1ff7ff74f3fffff3ff14ffff5ffffff5f6ff54f6ff5ffa",
  "bafffffffff1bffffb99fff2111ff1113ff2323ff2f23g14/1111ff454fffffffff1511ff5555fffffffff",
  "545ff4545g111/3f2ffffffcffff21fffff0ff1f01ff1f32ff3f22ffff20ff5f05ff5f41ffff1dff7f5fff",
  "ffffff5f0fff1f0ffffff4ff5f44ff5f6g218/4544ffffffdf1bf31f31f90f2110ff11132f23222f2f220f",
  "0520ff11f11f111fcf55454f0ff0ff55550f01f0ffffff4f45444f45f4ff2322g14/333b2f2332ffffff2f",
  "23223f2f22afafaa3f23f23f3333ef7766ff2f62fff7323f3333ffffff6f6f6f6f6766ffabacffffffcffb",
  "fe9fb99dffa99e9ff99fbfbbbfafafbe9fbd9fbfbbffffffffdffdccfffffffffd8cg12/cfedccffffffff",
  "45f4ffffffcf4ff67f77ff4f65ffffffff6f67ffefeffe4f45f55f55f55f55f5df55f54f4ff4ff45f4ff45",
  "f4g12/4f4ff4g12/ef5ff67f757f6f75567f55576f77666f7ff66f77667ff7f6ffffffef55466f5f46ff75",
  "466f5556ffffff7f77666f554ffff900g14/39192f2b321f191f2f2b223f3f334f4d4ffffff2ffffffcf4d",
  "444f0f40ff2d000f1910ffffff4f4d444f4d44ff2323ffffffcf0bf3ff311f0f23131f1313afabab3f3f33",
  "ffffff1f01f11f1111df7f55ffffffff05011f1111ffffffcfcdcdfffffffff3f3ffffffcf0bf31f31f98f",
  "a9f91f11f32f23f32f2ff30f05ff1f01f31f31ffdf55f56fffffff27f30f01g14/4f45f5g111/b88ffffff",
  "cf4bf21f73990f63901f53932f63a26f6fe60f47801f43f01f53f1cf67c44f4fc0ff47f30f43f0ffffff4f",
  "47cf4f4fc4fff544ffffffcf4fff1f31194f655f9f9b9b3f33332f2f220f15001f01f05f5555df4544ffff",
  "ffff0500g12/6f67664ff544ff4101ffffffcf4bf31ff1194f65551f51132f63232f6f234f454f1f41f11f",
  "f111g14/45210f4111ffffff5f5555cfedcdff01f0ffffffdf1bf39fb9d9ffffff3f33f3ffffff2f2fe29f",
  "8dc81f0ff11f1fd1df45cf4fffc0ffffc00f01dfffffff4f45c44f45cfff2332ffffffef2bf2ffffff0f21",
  "10ff11132f2332ffffff1f0500ff01f01f1111df45444f0f50ff05000f0110ffffff4f47467f6766ff4d44",
  "ffffffdf0bf31ff9191f2f101f19133f2b22ff3f33ffffff1f09f01f1911df4d445f0f40ff0f001f0910ff",
  "ffff5f4d445f4d44fff900fffffffffbf25ffd5f4ff9125ffb136fff666fff666fff22fff9f05fff1fffff",
  "ff4fff4fffffffcff999g12/4ffd44ff3931ffffffff6fffff3919ff6d54ff3913ff2b22ff2f2fff2d00ff",
  "f9f0ff7d55fffd44ff3f51ff2d00ff3f11ffffffff6d44fffd55fff500ffffffff0ff2ffbdbffff530ff15",
  "1fff2722ff3f3fff0f00fff5f0ff1511ff6766ff0f40ff0501ff4554ffffffff4544ff4544ff4f4fffffff",
  "ef2fff1f3f1f0f2f1f5fff5f2f2f2f3f3f3f0f0f2f1f0fff1f1f1fcf4f4fffffffff0f0f0f0f1fffffff4f",
  "6f4f4f4fffff0111ffffffef2bf21f31190f21103f33f32f23232fff220f15f01f01f01f1111cf45445f1f",
  "51ffad88g12/4f45444f4544"]

/-- Packed bitset 24 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask24 : Nat := sunMask% [
  "g12/cffff7ffffffffabff9ffbdbbf2b6befffffcfcd67ffffffdffff7cf4d75ef2f6fffff6faf6f7g31/e",
  "g17/dg17/cg17/efffffeg11/eg11/dg13/afc9g20/afd8fffffbfffffaffefefffefeeg10/ddffcfedffa",
  "ffeff8fccfffffbg11/cffffffff75f5g11/7ffffffffbffdbffdf7ff37f7g27/7f7g14/77f7fffffffff7",
  "f5g116/abeg10/bg10/a359fff15bff33fbff6f6g16/35bff554fffffffff1559ff77g11/5edg117/3ffff",
  "ffffcffff2fffffffff3f89ff9fffff7f7eg17/9ffff1dff7f5fffffffff5f0fff7fbffffffcffdf4g237/",
  "bf3g15/373ffffeeafff6ffff7e6ffffffbffbffeff767effffefff777affff2g10/66ffffffffabfbg20/",
  "33fbg12/bf3fffefeg15/ef77ffff6ffffffffbff77ffffffffeg13/afedffffffcg13/afffbfffdffffff",
  "fffefffdg21/cg11/eg13/cfffedg11/5g36/efffffcffff5ffffffdfffffdfffffeffffefffff4g36/eg1",
  "3/777efff777ff7f66ef7fffef7766g12/eff77fff7f7ffff76eef777g10/766fffffffffb63g20/2b7bbf",
  "fb7fbfab77ff3fffef6f6g13/efff6fef2f6fff2f6fffff73ffffffefff7fffffffff7f77ffffffcffff7g",
  "10/5g11/efff7f7g19/df7ff5g10/cfffff77g21/3f7ffffffdffff7ffffffffabfd9ff1ffff2ff7bf3fff",
  "ff67ffffffff9ff1ffdf55fdffffffffafffff7g132/bcg10/bf6ffffffff7bdeffffffbf6befef6fefef6",
  "ff6ffffff9ffbfdcfffc7efeffeff4ff7afeff7ffffffcg14/dedffffffeg17/bffbfbffffffafbfefcffd",
  "ecffffffdffdfddfddedg24/efffeefffffffff1d1ffffffcffff3ffffffff675dbffb57ff7373bf6g15/9",
  "fff59g14/cd75ff7ff3ffffffdff5g10/31f3fffffffffbf3g15/3f3ffffffff7fefffddecg10/d1ff77ff",
  "ffffeeffffe2ff77g13/cfffffffff77fffffffeg13/67dffff5dfff677fffffffdf656fffffffdfff5fdf",
  "755fef6fffffedcfef67ffffffffcff76fffffffff6d4dffffffdffff3ffffffff6f589ffb5bffabe6ff3f",
  "7g13/9ff959ff6f67ff3f6fff0fc1bf7f72g10/64fffffffff95bfffffffffbfbfffffffffb5affffdffff",
  "f7fefffeg13/dfff5fffffffefff6fffffffeg25/3971g20/6f5dfffff3ff2f62ff2f6ffffdfdfffffffff",
  "d55fffd5dffffffff2d40ff7f77g21/df9g11/3g20/2772ffffffffcffefffffffff55dffefefff6f6ffff",
  "541ff6776fffffffff7f4g222/"]

/-- Packed bitset 25 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask25 : Nat := sunMask% [
  "g17/7g32/cd67ffffffdfffffff4d75g12/bf6f7g67/eg61/afc9g23/dfffffbffffffffefefffffeeg10/",
  "ddffeffffffffeg11/bg11/cffffffff77fdg11/7g12/bffdf7g35/7g27/7fdg116/abeg10/bg17/b7bfff",
  "fffff6f6g16/b7bff7f7fffffffff7g19/eg118/3ffffffffcffff2fffffffff7fffff9g26/9ffffffff7f",
  "5fffffffff5fffffffbffffffcffdf4g237/bf3g15/bfbffffffbfff7fffffe6ffffffbffbfffff767efff",
  "fefff7ffbffffag10/6fffffffffebfbg20/77g14/bf3fffffeg35/7g23/affdffffffeg17/bg13/efffdg",
  "47/cffffdg11/5g42/cg11/dg11/effffeg142/67g38/3fffff6f6g17/6fffffefff6fffffff7bg20/7ff7",
  "g62/7ff7g17/7g21/3f7ffffffdffff7g12/9ff5ffffffffbf7fffff6fffffffff9ff9ffff55fdg147/bcg",
  "10/bg30/eg16/bffffffcg42/dffffffeg17/bffbfbg12/cffdfcffffffdffdfdffddfdg24/eg14/1f1fff",
  "fffcffff3ffffffff77fdfffb57ffffffbf6g15/9fff59g15/dg14/dg26/bf7g15/3f7g14/ddfcg11/5ff7",
  "7fffffffeffffffff7g14/efffffffff77fffffffeg13/77fffff7dg15/7d6fffffffdfff5fff755feffff",
  "ffffdg14/eff7g10/6g14/3ffffffff7fffbffbfbffffffff3g18/bfbff6ff7ffffffff6fffff7g14/6fff",
  "ffffff9g11/bg44/dg11/eg37/bdg40/bg18/dfffffdg10/edg31/9g44/dg12/55dg10/7ffff5ffff7f77g",
  "11/dg222/"]

/-- Packed bitset 26 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask26 : Nat := sunMask% [
  "g12/cg17/bffbfbfffbffffffffcfdfffffffffdfffffffddfdffeg143/eg26/dg14/effffffffeg11/dff",
  "fffdffeffefffffcg27/dg26/bfffffffbg215/bffbffeg20/bg17/bg135/bffffffffcffffafffffffffb",
  "fffffbg26/9g10/dg11/dg12/eg337/bbg23/bfbg14/bg29/effffffffbg12/eg23/eg57/dg25/effffdg5",
  "4/dg11/dg22/cg65/eg41/eg160/dg42/dg39/bffffffffdg17/bff9ffffffffbfffffffefffffffff9ff9",
  "ffffddfdg161/eg26/efffffeffeg20/eg11/eg132/dg24/ddg34/d9g15/dfdg15/dg10/b9g29/bg16/dff",
  "cg23/eg42/eg15/dffffddg13/dfefffffffffdfffdffffdffffeffffffdffefefffffffffeg14/ddfffff",
  "ffdg15/ddffffdg25/dffffdg17/dfffffeg11/dfffffffffbg11/bg11/bg32/dg49/b9g24/ddfffffbfff",
  "ffag11/dfffffffffddffffdfdfffffffffdfdg27/dg13/bg20/effeffffffffcffefffffffffdddffffff",
  "ffeffffffff9ffeffeg234/"]

/-- Packed bitset 27 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask27 : Nat := sunMask% [
  "g12/effff7ffffffffefffdfffdbbf3f6bffffffefef67g11/7ff5f75g10/6fbf6g131/eg23/eg17/effff",
  "ffffeg11/dffffffffeffeffeg44/7g12/bffff7ff3ff7g29/7g14/7ff7g130/eg21/efffffff5fff3ffbf",
  "fef6g18/bff7f4fffffffff5f7g17/edg126/cffff2g12/9g10/7eg28/5g24/effff4g275/7g16/77g10/7",
  "g17/7g33/7g47/6g11/7g33/eg83/effffdg48/efffffcg23/eg75/66ef7fffef7f67g16/7fff7f7fffff6",
  "fff7g13/66g116/7g41/7g23/7ff5g17/7g30/dffff7ffffffffefffbfffffffbff7ffffffff7g17/5ffdg",
  "182/7fffff6fffff6g23/efffff6g75/dg16/dfffffdg70/77ff7f7bff7g19/59g14/dg44/3g17/3g14/df",
  "ecg10/d3ff7fffffffeeffffffff7g14/cg10/7g21/7fffffffdfff7f7fffffffff7f6g11/dfff7f7fef7f",
  "ffffffcfff7fffffffffeg13/7fffffffffdffff7ffffffff7fffdg13/7g23/7ff7ff7g11/7g14/4g48/eg",
  "91/effffffff3fffff6g23/5fffffdffffffffeffffffff7g35/3g20/bf73ffffffffdg13/ddffffffff7f",
  "7fffff5fff7ff7g234/"]

/-- Packed bitset 28 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask28 : Nat := sunMask% [
  "g26/bbg22/ef67g22/6g103/eg37/eg23/bffbg14/efffffeg29/eg29/77g31/7g63/7f7g116/afeg29/7f",
  "ffffffffeg20/bg14/7f7g17/eg118/bffffffffeffffafffffffffbg32/bffffbg30/eg242/bfbg24/bg1",
  "0/7ffffffbffbg18/7g17/77fffffffffbg22/33fbg12/bfbg89/bg17/eg37/eg13/efffeg90/eg36/eg13",
  "/7f7g19/efff67g27/76eg15/766g203/7g21/bg29/7ffffffffbfffffffefffffffffbff3g22/7g132/bg",
  "13/eg35/effffffbffbg20/bg35/eg83/effffefffffffff7ffffffffeffffbffffffff77ffffff77fffff",
  "fbfeg15/bfff7bg20/7ff7fffffffff7g10/33g29/7f7g17/eg47/efffffffff77fffffffeg13/77fffff7",
  "g16/eg21/eg23/eff7g10/ef6g21/7f7fffff7g29/7g11/6fff6fffff7f76g10/66fffffffffbg11/bfbff",
  "fffffffbg44/efffeg33/3b7g21/7f7g35/7g15/6f6fff7f7g36/bg45/77g16/77fffff77fffffffff7f7g",
  "222/"]

/-- Packed bitset 29 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask29 : Nat := sunMask% [
  "g12/eg19/dg15/efdg11/dffdffffffffeg143/ddg29/dffffefffffeffffffdfeffffffffdffdffffffff",
  "cffcfffdfdg26/9dg13/bg20/bg35/dg11/bg23/eg41/bffffffffbffffffffbg20/9g20/efffffffbffff",
  "fffffbg23/bfbfffffbbg14/bffbg16/bbg566/bbbg33/effeffbfbbefffbag28/bbfffbffffffffefefff",
  "eg17/eg29/bfffbg49/efeffdg23/eg63/dfdg36/eg28/effffffeg34/eeg133/abbfffffffffbffbg14/d",
  "fffffafbfffbfbbg39/bg11/dfdfffffffffbg29/dffffefffbfeffbbg11/bff9g19/bfffbg16/eg128/eg",
  "26/effffffffeg20/cffdffffffffeffeffffffefefffefeg114/dg28/dg14/bg16/bdg15/db9g14/ddfdf",
  "fffffff99g46/dffdffffffbfdffbg11/dffffffeg11/efddfdg18/eg20/dg31/dg11/dfffdfeefeffffff",
  "fffefefffffeg63/bffffdg11/cfffffcg135/dg37/efffffffffdfcfffffffffdg17/dfeg14/edg11/dbf",
  "ffffffffbg23/eg24/dg10/efffffffbfffeg33/efbg27/bfbfbfefdfbfffffffbfffbg17/bg13/efffffe",
  "fffffffebg11/bfbg20/ebffffffffeffffaffffffbffbg18/bag12/eg11/"]

/-- Packed bitset 30 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask30 : Nat := sunMask% [
  "g12/eg35/efdg14/dffffffffeg144/dg29/dg10/effffffffeg11/dffffffffcffcfffdg29/dg34/bg47/",
  "bg23/eg41/bg38/9g62/bfbfffffbbg17/bg16/bbg566/bbg34/effeffbffbfffffeg29/bg12/eg23/eg33",
  "/bg49/effffdg87/dfdg65/eg41/eg134/abg13/bg20/afffffbffbg39/bg23/bg29/dffffffffbffffbbg",
  "11/bff9g169/eg26/effffffffeg20/cffdffffffffeffeg129/dg28/dg14/bg16/bdg15/dbbg15/dg11/d",
  "g46/dffdffffffbg16/dffffffeg11/eg23/eg20/dg31/dg11/dfffdffefefffffffffeg76/dg11/cfffff",
  "cg135/dg37/eg11/dfffffffffdg17/dg29/dbg33/eg24/dg18/bfffeg237/"]

/-- Packed bitset 31 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask31 : Nat := sunMask% [
  "g32/dg17/dg14/dffffffffeg143/dg35/eg14/eg20/cffeg47/bg20/bg35/dg35/eg41/bg17/bg20/9g38",
  "/bg23/bg23/bffbg16/bbg567/bbg33/effeg11/eg28/bbfffbffffffffefefffeg103/effdg23/eg65/dg",
  "107/eg136/bg96/dfffffffffbg44/bg11/bffbg19/bg20/eg392/dg16/bbg14/dffdg66/bg16/dg18/eg2",
  "3/eg52/dg11/dffffffffefffffffffefefffffeg80/efffffeg173/eg11/cg44/eg13/bg33/eg43/bfffe",
  "g35/bg29/bfffffdg31/bg13/eg13/ebg11/bfbg20/efffffffffeg59/"]

/-- Packed bitset 32 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask32 : Nat := sunMask% [
  "g50/dg14/dffffffffeg144/dg29/dffffefffffeffffffdfeg20/cffcfffdg29/dg13/bg20/bg71/eg41/",
  "bg38/9g38/bg23/bg26/bg17/bg566/bbg34/effeg41/bg12/eg23/eg83/effffdg87/dfdg65/eg41/eg24",
  "3/bg29/dffffefffbg17/bff9g19/bg206/dffdg203/dg15/dfbg15/dg11/dg49/dffffffbffffbg11/dg1",
  "8/effdfdg39/dg31/dg11/dfffdffffefffffffffeg94/eg135/dg47/dfdg27/dg64/eg47/eg35/bg29/bf",
  "ffffdfffffffffbg35/eg13/ebg11/bfbg20/efffffffffeffffefffffffffbg19/ag24/"]

/-- Packed bitset 33 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask33 : Nat := sunMask% [
  "g12/eg35/eg25/eg179/efffffeffffffffeg20/effeg32/bg14/bg20/bg71/eg41/bffffffffbffffffff",
  "bg41/efffffffbg33/bg23/bffbg585/bbg33/effeffbffbfffffag33/bffffffffefffffeg17/eg29/bg8",
  "2/eg173/eg134/bfbg33/bfbfffbg66/bg38/bfefffbg11/bffbg40/eg437/bbg56/bg23/eg11/eg23/eg7",
  "3/efffffffffefffffffeg63/bg16/efffffeg173/eg11/eg58/bg214/bg11/bfbg90/"]

/-- Packed bitset 34 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask34 : Nat := sunMask% [
  "g17/3g14/bbfbff3fe7ffffffffcdc7g11/5ff5dd5ff6fcfff5fefff7g132/dfdg20/effffffdffffeffff",
  "feffffffdfcg11/dfffdfcffcffcffcdfcg15/dg11/5f5ffffffff7ff7g12/bf1ff7ff37f7g18/bff5f5ff",
  "f7f7g14/77f7fffffffff7f5ffffffffeff7ffffffff3ff3g14/bff7ffffffff3ffffffff7g11/5fffffff",
  "f7fffff7ff9fffff7g11/7fffffffffbg10/3bg11/1dffff1dfff33fffffffbg15/3f9ff75dfffffffff55",
  "d9ff77g11/7fdg117/3f3ffffffeffff2ffffffeff1ff9ff1ffaff3f6effff3g12/bffffffff7f5fffffff",
  "ff5fcfff7ffffffffeffff4g332/bbf3g20/7bg10/aff6g26/7ff6ff6ffffffffbff7ff7ffffffeg23/eg1",
  "5/dfffffdg17/dg17/cdg10/cg13/efffedfffffffff5f5g11/7fffffffff7g20/dg11/dff7f5fff5fddff",
  "ffffffdfcfff7feg54/efffe6ef7fffff77f7g15/7ffff7ffffff7eeff77g11/7f6g119/7g18/efffffdfd",
  "fd7efffeffffff7g22/d5g17/7ffffffefffeg10/3f3ffffffff3ff3ffffffffe9ffbf95f3ffafffaffff3",
  "ff65ffffffff9ff9g16/effbg144/ef7ff6ffffffeff7ffdf57f7ffffffefefffff67f6g15/7f5ffcffdff",
  "6fffefeffefffffffff7g119/1f1g20/75dfff73f7ff73ffff7ff3ff5fdg11/d5g14/ddfbg15/5g11/5f5f",
  "ffffffffbf3g15/3f3g10/e7ffffccg10/d3g11/cfffffffff7g11/5fcffffffffe7g10/7ff7ffffffcf65",
  "dfff57d7ef67g10/67e7ffffffdfffddff55eddf5fddff55cdefefffffffffeff7g11/dcdg11/7ffffffdf",
  "7fdfdfdfd7ffffefff7ff7g20/5dc4df5fddffffcdg16/e4fffffffffbf3g18/effbffdffff7effff6efff",
  "f7g12/dg11/dg11/eg26/9f1g20/eddfff7fd3ffefe6ffffefffedfdg15/dddff7fddff6dcafffff7g10/e",
  "6fffffffff5fdffffffffbff7g20/27f6ffffffffcff6fffffffff5ddfffffefffffdffffddff67f6fffff",
  "ffff5f7g20/3g11/7fffffffffef3fefffbfffcf5fefffffff9fffffffdg11/dfefaf7fffffffffeg119/"]

/-- Packed bitset 35 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask35 : Nat := sunMask% [
  "g17/7g20/3feg12/7g11/5ff5ff5g10/efff7g155/eg17/effffffffeg11/dffffffffeffcffeg41/7ff7g",
  "20/3ff7g29/7g14/7ff7g11/dg128/3g23/3g26/9ff7g11/5fffff7g14/dg126/effff2g23/7eg28/7g24/",
  "effff4g356/7g11/bff6g32/6g11/7ff7g30/eg58/dg24/effffdg95/eg58/e6ef7fffff7ff7g20/7fffff",
  "ffefff7g14/6g185/7g17/7g32/3ff3ffffffffeg11/bfffefffffff7g29/eg389/7fffff7fffffdg13/dd",
  "g14/dg44/3g34/ecg10/dg12/cg23/cg20/7g11/7g11/7g11/7feg11/dfff7fffdf7fffffdfcfeg11/eg28",
  "/7g26/7g23/dffddf7ffdg23/4g47/eeg41/eg49/eg14/6g29/dff7ffdff6ffffffff7g32/bff7g20/3ff7",
  "ffffffffcffeg10/ddg16/dfff6ff6g32/3g11/7g11/3fefffffffcfdfeg15/dg11/dfefaf7fffffffffeg",
  "119/"]

/-- Packed bitset 36 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask36 : Nat := sunMask% [
  "g50/ddg13/dffddfdffeg144/dg34/efffffeffffffdfeg11/dfffdffffcffcg33/dg26/bf9fffffbg24/d",
  "g46/eg119/bg23/bg26/bg620/effeg32/eg45/eg58/dg24/effffdfffffffffdg61/dfffdfdg17/eg59/e",
  "eg244/dg39/bg26/bf9dfbffag12/dg11/9g371/bg29/bfffffbg25/dg45/dg13/bg15/bfbg17/dg11/bg1",
  "1/cg21/dfdg71/dg11/dffffffefefffffffffeg79/ddfeffdffdg23/dg117/dg47/dfdg15/dfdfffffdg4",
  "4/bg23/eg47/eg35/bg33/efdg17/dg27/eg119/"]

/-- Packed bitset 37 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask37 : Nat := sunMask% [
  "g38/3g14/7g11/5g16/eg138/dg38/effffffffdg11/dffffffffeffeg68/3ff7g23/5g35/5g128/3g23/3",
  "g26/9g35/dg119/bffffffeffff2ffffffeg11/affff7g54/effff4g371/6g32/eg129/effffdg71/5g23/",
  "eg54/effffeef7ffffffff7g28/eg18/6g138/eg71/eg16/bg32/bfffeg394/bg44/dfdg11/ddg59/3g34/",
  "ddg10/dg12/eg23/cg30/cg11/eg28/dg30/eg28/7ffffffdg19/7g56/4g30/eg11/effff6eg70/dg35/7g",
  "80/bff7g20/3ff7ffffffffdff7g10/ddg16/dfffeffeg32/bg33/dfdg31/eg13/eg119/"]

/-- Packed bitset 38 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask38 : Nat := sunMask% [
  "g33/bfbg14/ddg13/dffddfdffeg185/effffffffeg11/dfffffcffeffcg33/dg26/bfdfffffbg191/bg23",
  "/bg26/bg17/bg135/bffffffffeffffafffffffffbfffffbffffffffeg17/bg10/dg11/cg12/effffdg332",
  "/bbg23/bg10/effeg32/effffffffbg12/eg23/eg58/dg24/effffdfffffffffdg65/dfdfffffffffdfdg6",
  "5/eg41/eg203/dg39/bg23/bffbf9dfbffefffbg17/bff9g169/eg24/efeffffffffeg17/dffeffdffffff",
  "efeffeg129/9g29/bfffffbg25/dg15/dfbg15/dg11/dg29/bfbg17/dg11/bg11/cg95/dg11/dfffdffefe",
  "fffffffffeg82/efffffdfffffdg17/dg47/eeg41/eg26/9g31/bffeffefffffffffdfdg15/dfdffffffff",
  "fdfag38/bg23/effeg11/efffffffffdfdg17/dffeffeg32/bg23/bfffffbfffffdfffffffffbfffffffdg",
  "27/eg119/"]

/-- Packed bitset 39 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask39 : Nat := sunMask% [
  "g26/bbbg10/bbfffffffbfefbbffffffbfbbbbg54/eg71/eg25/ebg11/bfffffbffffbffbffffffffabfbf",
  "faffbffeffbffeg47/efffffbfbg12/bbfffbbg14/bffbg78/effffbbffffbg18/bfafffbffffbffefffff",
  "bffbg38/efffffafbg17/bg15/afbbffefbg15/bffbg38/eg114/bffffffffeffffafffffffffbg20/efff",
  "feffffffbffffbg30/eg338/bbg16/bbfffbbbbffffffffeffeffbffafffffaffefffbfbbfbg21/bffffff",
  "ffeg23/efffffbfffbg15/bfbfbfffbeffffbg30/eg26/efffffffffeffffeg20/effffffffeefeg32/eff",
  "eg17/eg20/eg65/eg134/abbg10/bfbffffbfffbbbbffffffffabbbffbfbbffffffffefffffbfbbg21/bg2",
  "3/bg38/bfefffbfefffffefffbffbg22/eg17/eg128/eg35/eg35/eg138/efffffbg23/bfeg11/efffbfff",
  "bg19/bg19/efffffbbg14/bffbg38/bg23/eg11/eg23/eg43/eg27/efefffffffffeg29/bfffbfffffbg12",
  "/effffbg13/bfffbg12/efffffebffffeg21/bbg10/bfefffffffffbg13/efffffeg39/bg22/bbbg35/baf",
  "fffffffeffag58/bg12/bffffbg18/eg10/baffffffffbg14/eg11/eg234/"]

/-- Packed bitset 40 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask40 : Nat := sunMask% [
  "g26/bbbg10/bbfffffffffeg12/bfbg54/eg71/eg26/bg25/bfffffffffbg13/bg71/bg20/bffbg176/afb",
  "g33/afbbffefbg18/bg585/bg22/bbfbg14/bffffffffbg96/bfffbg36/eg215/eg147/bfbffffffffbbg1",
  "0/affbffbg66/bg38/bfefffbfefffffffffbffbg169/eg35/eg174/eg29/bfeg15/bg49/bbg116/eg71/e",
  "fefffffffffeg52/eg41/efffffeg33/bfeg92/bbbg35/bag70/bg12/bg23/eg11/ag35/eg234/"]

/-- Packed bitset 41 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask41 : Nat := sunMask% [
  "g219/bg11/bg23/bfffffffbfffffbg56/bg14/bg20/bffbg78/effffbg24/bfafffbffffbffffffffbg41",
  "/efffffffbg33/bfbbg20/bffbg585/bbg33/effeffbffafffffaffffffbfbffbg21/bffffffffeg23/eg2",
  "9/bg40/eg215/eg134/eg14/bg20/afbbffbffbg14/bfbbg45/bg38/bfeg15/bffbg40/eg128/eg35/eg35",
  "/eg190/bg45/bbg56/bg23/eg11/eg23/eg73/efffffffffeg52/eg18/bg22/ebffffeg59/efffffeg101/",
  "eg11/eg58/bg12/bg35/ag35/eg234/"]

/-- Packed bitset 42 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask42 : Nat := sunMask% [
  "g39/bbfffffffbfffbbffffffbffbfbg152/ebg35/bffffeffbfffffbg92/bg81/effffbg24/bfafffbfff",
  "fbg58/bg33/bfbbg23/bg153/bffffffffeffffag42/bffffbg30/eg338/bg34/effeffbffbfffffag42/e",
  "g23/eg178/eg107/eg134/ag14/bg20/affbffbffbg63/bg38/bfefffbg11/bffbg169/eg35/eg226/bg45",
  "/bbg116/eg71/efefffffffffeg52/eg35/efffffefffffeg21/bbg36/eg68/bbbg35/bag11/bg58/bg12/",
  "bg23/eg11/ag35/eg234/"]

/-- Packed bitset 43 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask43 : Nat := sunMask% [
  "g50/eg168/bg11/bg23/bfffffffbfffffbg56/bfbg12/bfffffbg14/bffbg78/effffbfffffbg18/bfaff",
  "fbffffbg11/bg44/afbg17/bg15/efbbffeg20/bg585/bbg16/bbg21/bffbg12/bffbfbg21/bffffffffeg",
  "49/bfffbffffeg35/eg26/efffffffffeg25/efffffffffefeg35/eg38/eg65/eg149/bg26/bffbg63/bg3",
  "8/bfefffffefffffffffbffbg22/eg182/eg206/eg65/bbg56/bg23/eg11/eg23/eg71/efefffffffffeg1",
  "36/eg23/efffffeg62/bbbg35/bag70/bg12/bffffbg18/eg11/ag35/eg234/"]

/-- Packed bitset 44 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask44 : Nat := sunMask% [
  "8fff418ff9f1af3f63ff1bf39fc9f1cff9418f1969ffffffef6f678f994fdf7df5ff4d65ffffffdfcd4fbf",
  "6f638f094feffb6b8f49c1g110/cfcdfffffcffdfccffdfffffcffcffefeeffdfccffefefffffccffffeff",
  "fffddffcfefffeffcffefeeffffffffcfceffffccffffccfff5f51ff5f50f15f4ff55f70f45f48f25f4ff3",
  "7f6ffffffcfcdfc3ff5ff0f35f4ff45f58ffffcffffffff6ff61ffdf60ff5fc1f8df4g110/01c9fff1fcff",
  "114fff9fd9ff41faff214aff1359g15/36fff3158ff454fff33ffff0568ff6f6aff01cafff1c8ff236afff",
  "fff0ff1f00f1540ff11510f51f09fb1510f1140ff6f6f4f45440f116f8fb9d8ff45451f33f01f01403f7f7",
  "34f47460ff14f0f0140aff3632ff3f60f5f40ff5f510f41f08fa1400f51416f6f6fffffff1ff15f0f31f2f",
  "f57550f23f03ff141ff7f730f01420ff150ffffff8f014ffff1ff0f5f4fff33ff0f41ff8fa9cf0f534f6f6",
  "f6f6f454f0f114fffffffff454f0f2fff1f034fbf6f6f2ff14f8ff9cg13/cff9f89f99f8ff99d99fdfff8f",
  "a9c98f99c8ffffffdfdddd8f99cfafbdf8ffcdff8fabf8dfcdccffefea8f89caffffff8f89ccbf337bbffb",
  "fa3f3b73ff3f7b2f6ff2af3362ffffffef6f6f6f67f62f336f2f337fff67672f33f23ff373bfefea2f2362",
  "fff3663f23628f11612ff1f00f1160ff99ff6f41f0ffffffff1160ffffff4f45640f116fffbff8ff45650f",
  "23f81f01603f7f730f0f62ffffff0ff3608fa1f50ff1f30f31ffff71f9ff65f1g14/6fff4f65f5ff3fff4f",
  "33ffffffff0f23f31f21f3bffff3cfe9fb0ff1f10f2fffcff5f55ff5f5ffffffff55f54ff5ffef6766cfdd",
  "dc6f6f6fffc7644f554f4f7554ff555f4f6ff4ff4544ff6f66ffffff4ff5444f4546aff36f2ff3f2ffffff",
  "ff37732f63f2af23622ff7626f6fff6f67662f336fffffffff777f2f23f23ff3623f6f632f23f22ff366af",
  "abeacf014b4ff5f61f115fff11532f63f28f23420f9142ffffff4f454fff114f1f3f52fff547afabfa1f01",
  "427f6f678f0f422ff146ffffffcf5df57ffff6ffffffffddff6f7ff6cffdfccfdffc6fffff6f5dg16/5df5",
  "ff7ffc5f5ff47ffff66f5ff66ffff64f5df59f1153ffffff1f1150ff11512f41f08ff5410f95406f7f6fff",
  "45548f115f8fb9d8fff545ffffff9f89c87f7f6f0f0942ffffff0fa140af2f6fffffffffbbebff337f3f73",
  "ffaf23626ff7666f6fff6f6f662f336fffffffff676f2f23f27f33663f6f623f33732ff3e32f2362ef89cf",
  "6ffdffff394fff195f5f59ffdff95f4f194f6f6f6fcf4dffdf99ef4f3f5fff6d4fcfabff5f0d4f7f7f7fdf",
  "0d4f4ff95f4f096f8f01410ff1f14f5545ff39510f41f1af21414ffd4f6fef6f4f4d450ff14f4f7151ff45",
  "45ffffff5f0f41bfefef0f0143ffffff2f23639f11591ff1f15f55d5ff1151ffffffbf37771f11517f7f7f",
  "5f555f3ff15f1ff159ff5d5f9fbbf99f99ddffffff1f1153ffffffff3377ff1141fff9ffff1140ff99d9ff",
  "51f4ff31f0ff11f2ffffffffd544ff1f4fff3151ff776ffffbfaffffffff7f72ff1342ffff40ff1f40cf55",
  "454ff5f45f5545ffffff4f55f4cf77444f5544ffffff4f57444f555f4f7554ff55574f77f45f55447f7ff6",
  "cf554e6ff7f64f55448f01f96ff7f60f11f0ff13f14f45f48f31f21f11f16f6fff4f4ff4af3fff2f33f2ff",
  "45f51f33f15f47f57f6ff60f05f20ffff00f25f08f09f10ffff1ffffffff1df50f49f18f2df10f59f16f6f",
  "ffff4fffaf3fff0f79f1ffffff2f2bf71f89f97f6ff78f09f3ffffff8f09f3cf01f10ff1f80f11f0ff51f1",
  "4f45f48f2ff00f91f46f6fff4f45ff3fb3ff0f35f4ff55f50f23f03f01f07ffff20f01ff0ff1f00f01f08f",
  "89d90ff1f01f1151ff1151ffffff8f21700f9150ffffff4f45f70f115f0f31d8ff45554f67f51ff5517f6f",
  "76g12/0f0150ffffff0ff1f01f134fff11f13f51f0ffb1420f11407fff7f4ff5462f336f1f7151ffd5451f",
  "33f11f914f3f7f621ff1530ff150ffffff8ff5510ffdf84ff540fff571ffffff8ff5c04ff5446fff6f4ff5",
  "54fffdcf4ff754fffd451ffff19ffde83fff622ff5460ff5f10ff540"]

/-- Packed bitset 45 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask45 : Nat := sunMask% [
  "8fff418ff9f1af3f63ff19f18f49f18ff9418f1941ffffffef6f678f194fcf7df5ff4d45ffffffdf4d4fbf",
  "6f638f094faffb638f0941g110/cfcdfffffcffdfccffdfdfffcffcffefccffdfccffefefffffccffffeff",
  "fffddffcfcfffeffcffefeeffffffffcfceffffccffffccfff5f50ff5f50f15f4ff15f50f45f48f25f4ff3",
  "7f6ffffffcfcdfc1ff5ff0f35f4ff45f58ffffcffffffff6ff60ff5f60ff5f41f05f4g110/0149fff1f8ff",
  "114fff9fd9ff41f8ff2148ff1159g15/36fff3158ff454fff33ffff0148ff6f6aff014afff148ff236afff",
  "fff0ff1f00f1140ff11510f51f09f31510f1140ff6f6f4f45440f114f8fb9d8ff45450f33f01f01403f7f7",
  "34f45460ff14f0f0140aff3632ff3f20f1f40ff1f510f41f08f21400f11416f6f6fffffff1ff15f0f31f0f",
  "f55550f23f01ff141ff7f730f01420ff150ffffff8f014ffff1ff0f1f4fff33ff0f41ff8fa9cf0f114f6f6",
  "f6f4f454f0f114fffffffff454f0f2fff1f014f3f6f6f0ff14f8ff9cg13/8ff9f88f99f8ff99d99fdfff8f",
  "a9c98f99c8ffffffdfdddd8f99cf8fb9f8ffcddf8fabf8dfcdccffefea8f89caffffff8f89c8bf3373affb",
  "fa3f3373ff3f732f6ff2af3362ffffff6f6f6f6f67f62f336f2f337fff67672f33f23ff373bfefea2f2362",
  "fff3623f23628f11610ff1f00f1160ff99ff0f41f0ffffffff1160ffffff4f45640f116fffbff8ff45650f",
  "23f01f01603f7f730f0f62ffffff0ff1608f21f10ff1f10f31ffff31f1ff61f1g14/6fff4f65f5ff3fff0f",
  "31ffffffff0f23f11f21f13ffff38fa9fb0ff1f10f2fffcff5f55ff5f5ffffffff55f54ff5ffef6766cfdd",
  "dc6f6f6fff45444f554f4f7554ff555f4f6ff4ff4544ff6f66ffffff4ff5444f4544aff36f2ff3f2ffffff",
  "ff33732f63f2af23622ff3626f6fff6f67662f336fffffffff777f2f23f23ff3623f6f632f23f22ff362af",
  "abea8f01434ff5f61f115fff11532f63f28f21420f1142ffffff4f454fff114f0f3f52fff5478fabfa1f01",
  "427f6f670f0f420ff142ffffffcf5df56ffff6ffffffffddff6f7ff6cffdfccfdffc6fffff4f5dg16/5df5",
  "ff7ff45f5ff47ffff64f5ff66ffff64f5df59f1151ffffff0f1150ff11510f41f08ff1410f11406f7f6fff",
  "45540f115f8fb9d8fff545ffffff9f89c87f7f6f0f0142ffffff0f0140af2f6fffffffffbbebff337f3f73",
  "ffaf23626f77666f6fff6f6f662f336fffffffff676f2f23f23f33623f6f623f33732ff3632f2362cf89cf",
  "4ff9ffff194fff195f5f59ffdff95f4f194f6f6f6f4f4dffcf99cf4f3f5fff4d4fcfabff5f094f7f7f7f5f",
  "094f4ff95f4f094f8f01410ff1f14f5545ff11510f41f18f21414ff54f6f6f6f4f45450ff14f0f3151ff45",
  "45ffffff1f0f41bfefef0f0143ffffff2f23639f11511ff1f15f5555ff1151ffffffbf33731f11517f7f7f",
  "5f555f1ff15f1ff151ff555f9fbbf99f99d9ffffff1f1153ffffffff3373ff1141fff9ffff1140ff99d9ff",
  "51f0ff31f0ff11f0ffffffff5544ff1f4fff3151ff776ffffbf8ffffffff7f72ff1142ffff40ff1f40cf55",
  "454ff5f44f5545ffffff4f55f4cf75444f5544ffffff4f55444f555f4f7554ff55554f77f45f55447f7ff6",
  "4f55466ff7f64f55448f01f16ff7f60f11f0ff11f14f45f48f31f01f11f16f6fff4f4ff42f3fff2f33f2ff",
  "45f51f33f15f45f57f6ff60f01f20ffff00f01f08f09f10ffff1ffffffff19f10f49f18f29f10f19f16f6f",
  "ffff4dff2f3bff0f39f1ffffff2f2bf31f09f17f6ff70f09f3ffffff0f09f18f01f10ff1f00f11f0ff11f1",
  "4f45f48f2ff00f11f06f6fff4f45ff2f33ff0f31f0ff55f50f23f01f01f03ffff20f01ff0ff1f00f01f08f",
  "89d90ff1f01f1151ff1151ffffff8f21500f1150ffffff4f45f50f115f0f3150ff45554f67f51ff1517f6f",
  "76g12/0f0150ffffff0ff1f00f114fff11f10f51f0ff31400f11407f7f7f4ff5442f336f1f3151ff55451f",
  "33f11f114f3f7f621ff1530ff150ffffff8ff5510ff5f00ff540fff551ffffff8ff5404ff5446fff6f4ff5",
  "54fffdcf4ff554fff5451ff7f19ffdc83fff620ff5420ff5f10ff540"]

/-- Packed bitset 46 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask46 : Nat := sunMask% [
  "g26/cg11/bf6g24/5g34/6bfffff9g110/cfcfffffffffdfdcffffffffcffcg10/eeffffefffffedg11/dg",
  "11/eg14/dfffffffedfffffdfffffd5fffff1fdffcffffff6feffeffffffffbffeffffffcfcffcffffff3f",
  "bffdffffffaffffeg18/4ffffcdg118/dffffffff9f7fffffffffdg11/bf7bg20/bf79g22/eg11/e8fffff",
  "bg112/67efffffcfff70g23/3g16/7g13/effffeg12/dfffffcfff70ffffffffcg11/dfffffffff4g11/6f",
  "ff7f7fff6fefcfefffbfdg13/2fag13/efbfffcf8fffeg21/bff8g18/afbffaffffffdfffffffbfffaffff",
  "bffffffaffffeg24/eg11/bfffffffbff3ffffffffeffeg12/efff6ffffffeffbfff7fbf7fffffffeffffe",
  "g12/bfafffffffff7ffffbffffff2g17/7g31/bf7g13/2feffeg24/6fffffffeffdag22/dg23/dffbfffef",
  "bfffffffffafbg21/affff3eg41/efffffefffffffffeg11/dfffffffeg15/efffffffefff6g11/7f2g17/",
  "6feffeffffff2fff7e6g13/bg15/3faffeffffffbfffffffefffbffffeg12/7g29/bfbfeaffffffffefeff",
  "fffff3fbfffffffffbfbffeg14/efff3ffff6g11/77g17/7g16/eefffffffdg26/eg24/4fffffffdfdffff",
  "fffff9ffag23/ag11/dffdfdfffbfd9g22/efffcg29/bffbffffff7g11/7fff77g14/bf7g29/efffbfffff",
  "fff7g116/dffd9fffffdfdffdffffffdfdffdg18/dffffdg11/9g24/bfbg14/bffdf5dbfffffdfdfddg24/",
  "7fff7fdg11/3fff59ffffffbfbg15/bfbg32/8g11/cg11/ag10/ecffff5g41/62g120/6fffff2f9ff0ffff",
  "ffefdg15/6g17/6fbff7g30/2ffff0effffbffcfff8g19/cg15/eg13/bg17/ag15/9f8fffffffffeg10/7f",
  "fffffaffffeffffff4ffffcffffff2fffff6g29/2ffff6g24/7g19/bg23/bg23/bg14/7g36/9fffffbfbfd",
  "fffffffffdfffffffffefbfeaffffffcfffefffbfffbffff9ffffffbfbfffffffffbfffeg12/bg10/750ff",
  "fffcg23/6fff66efffefcffffcg18/3ffff7g10/efbfffef8fffff4fffff"]

/-- Packed bitset 47 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask47 : Nat := sunMask% [
  "g65/dg41/dg112/cg12/eg11/eg11/effffefffffeg24/eg35/dffffff9ffffcg23/effffffeffffcfffff",
  "fbffffdffffffbffffeg226/eg144/5g23/3g59/7g30/5g17/7g15/dg13/3g52/eg23/bg18/affffbg102/",
  "7g16/eg12/bg89/3g64/dg30/eg40/3g48/efffffffffeg204/bg18/3g35/bffff7g48/eg197/7g16/7g46",
  "/eg12/7g126/dg11/dg143/7ffffbg59/cg11/cg11/eg10/ecffffdg169/effff6g24/eg53/bffff3fffff",
  "bg90/dg29/ag29/eg29/3g112/7g150/cg33/effffffcg18/7ffff7g10/efffffffdg11/"]

/-- Packed bitset 48 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask48 : Nat := sunMask% [
  "g100/7g117/dfcfffffffffdffcffffffffeg19/efffffedg11/dg11/eg14/dffffffffdg11/dg18/6feff",
  "eg11/effffffcffffcg47/dg119/dg34/7bg22/79g35/9g131/5g23/7g16/7g41/77g30/6g17/7g29/2feg",
  "15/bfffffbg28/cg18/effffaffffffdg16/bffffffaffffeg72/efff6g17/7fffffffeg19/eg89/eg62/d",
  "g23/dg96/efffffffffeg11/dg79/affffeeg29/bffffeg66/bffffaffffffffefeg19/bffffeg14/efff3",
  "g35/7g17/eg67/dfdfffffffffdg26/eg11/dffdfdfffffddg26/cg39/7g11/7ffff7g176/dffdffffffff",
  "dffdffffffdg23/dg16/dg44/dfddffffffffdffdg24/7fff7fdg15/59g59/cg11/eg22/edffff5g42/bg1",
  "31/6ffffffeg17/7g22/7g30/3ffff3ffffffffdg39/eg31/eg17/eg39/cffffcffffffbfffffeg29/afff",
  "feg174/effffaffffffcfffeg12/9ffffffbg11/bg16/bg11/dg30/6fff76efffefcffffcg18/7g21/eg13",
  "/"]

/-- Packed bitset 49 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask49 : Nat := sunMask% [
  "g220/cg12/eg23/effffefffffeg24/eg35/dg11/dffffff6ffffeg11/effffffcffffcg18/bffffeg358/",
  "eg12/5g23/7g59/7g48/7g29/3g17/bfffffbg28/eg18/affffag23/bg227/eg59/dg23/dg18/bg28/7g48",
  "/efffffffffeg91/affffe6g29/3ffffeg66/bffffag10/eg19/bffffeg18/3g35/7g16/eeg34/eg162/7g",
  "11/7ffff7g59/7g119/dg11/dffffffdg23/dg16/dg167/cg11/eg22/edffffdg42/3g131/4g47/7g30/bf",
  "fff1g48/eg101/3fffffeg29/bg112/7g78/efffeg91/6ffff6ffffefcffffcg18/3ffff7g16/eg13/"]

/-- Packed bitset 50 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask50 : Nat := sunMask% [
  "g40/6g59/eg119/cg12/cg11/cg10/eeffffefffffedg11/dg11/eg22/edg11/d7g10/cffffff6ffffeg11",
  "/effffffeffffcffffffbffffdg30/dffffcg119/dg34/7bg22/79g34/e8g118/7g12/1g23/7g58/75g30/",
  "6g15/7f7fffeg25/3g17/bfffeg30/8g18/bffffag18/affffbg48/bg10/3g11/eg30/7fff7g12/eg12/bg",
  "23/3g17/7g47/3g40/dbg46/dg47/3g48/efffffffffeg47/eg121/7g29/bffffag10/efffffff3g35/bff",
  "ffeg11/7g36/eg69/dg53/dfffffdg60/bffffff7g15/77g180/bg83/bg21/7g55/3fff7bg24/bg34/8g11",
  "/cg22/ecffff5g42/ag131/6g24/6g53/bffff2g12/bg83/9g22/7g30/bg35/bg112/7g178/6fefffeffff",
  "ffcg18/7ffff7g16/eg13/"]

/-- Packed bitset 51 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask51 : Nat := sunMask% [
  "g14/7g14/5ffffffff3ffbg23/5g16/efff6fffff4fdfffffeg117/dg11/dffeffffffffeffcg14/efffff",
  "fffdg11/dffffffffeffeg14/dg20/dffffffef7ffeffffff7feffcffffffff3g47/6ffe3ffffe7ffffcg1",
  "18/e9ffffffff3g11/eg11/3ffbg23/9g14/1fffff7g13/edg18/dffffaffffff5f7ff5g14/6fff5f5ff5g",
  "11/dffffff7f7fffff9fffff7ff7ffeffe4g16/bffffffcffff2ffffff5f7ff5ffffff0f7ff36f6feg35/c",
  "fff7fff0f6ff24ffff4g126/df9ffag18/cfbffbffffffdfdfddg11/bffffffefeffeffffdfffffff8f8fd",
  "ag29/7ffffffeffffeg12/efffef7ffff7g18/eg22/6g36/7f7ff7ffffffffbff6g30/6f6fffff3fff7f7f",
  "ffaf6ff6g26/bg29/eg27/efeg15/efffffeffffdg11/dg18/6g17/eg10/5g11/5ffffff6fffffffffcfff",
  "fff6g22/eg31/effffe6f7fff7f7ff7g18/7f7ffeffffef7f7ff76ffff7ffffe6ffffffffeffbffffffff7",
  "g11/6ff6ffffff3fbff7ffffff7g23/efefffffffff7f7ff7ff2ff26fffeeg30/6ffff6ffffffdffffeg42",
  "/7ffff76f5fff6ffff6g11/bffffffdf1ff3ffffffff7ff5g11/3efffefff5ff5g11/bg14/bfffffffff8f",
  "0ff3g232/ddffffffdf5fffffffff5f7g21/5f7fdg11/ddg14/1fdfbfffffbfbffbg14/dfd9g32/7fffff7",
  "fffff5fdg11/ddg14/dg11/7ff3g29/3g11/6g22/ddg10/dg12/eg23/cffffffffdfcdffffffdfdfffffff",
  "ff4f7fffffffff4f7ff6g22/d5ffffff6ffffeff5fcf7f7ffeffffff6ffffeg18/cffff7ffffff4ffff4g1",
  "2/7f7fff5f5g14/7ffffff7f7fffffffff7f7fff5f5fff4ffff4ffffffffcffbg18/6f7ff7ffffffeffff7",
  "6f6fffff7g21/7fffffffdfffffefffffeffbg17/bg20/eff4g11/6ff6g29/6ffeff7ffffffff7ff6fffff",
  "fff6ffffffffcffdffffffff1ff7g20/bff7ffffffffdff7g10/ddffffffff6fffffffdfff6ff6g30/df1f",
  "ffffffff7f7ffeffffff0f3ffe7fffff5g16/dffffff7f7fffff9fef3f7fff1fffff4ffffcg10/d9ffffff",
  "dffff3g24/6fffef5fffd5g10/d5ffffff7fffffffffefffffff2ffff6eg11/"]

/-- Packed bitset 52 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask52 : Nat := sunMask% [
  "g38/3g26/5g20/eg13/eg117/dg11/dffeffffffffeg17/effffffffdg11/dg11/eg14/dg20/dg18/7feff",
  "effffffff3g47/eg14/cg118/edffffffff3g23/3ffbg23/9g14/3g19/edg131/6g23/7g59/4g128/bffag",
  "18/efbffbffffffdg16/bffffffeffffeg72/efffeg25/eg61/7g47/6fffff3g71/eg45/efffffeg16/dg1",
  "8/eg17/eg29/eg71/effffe6f7g27/7f7ffeg12/eg53/bfbg33/efeg17/efffeg35/7g97/1ff3g23/bg23/",
  "bg14/bfffffffffcfcg236/dg18/dg23/dg16/dg44/dfddg58/dg60/bg11/eg23/dg47/cg10/cfffffffff",
  "dfffffffffdg11/6f7g25/dfffffff6fffffff7g15/7g28/7ffffffcg17/7g22/7ffffff7f7g21/cffff4f",
  "fffffffdg39/ef6g41/efffffeg44/eg11/6g35/eg32/dffdffffffff9ff7g20/bg25/ddffffffff7g47/b",
  "g14/effffffefbffeg23/dg14/bfffbg11/effffeg10/ddg11/3g24/efffefdffffdg10/d5ffffff7g23/e",
  "g11/"]

/-- Packed bitset 53 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask53 : Nat := sunMask% [
  "g38/3ffbg23/5g176/eg17/eg20/dffffffffeffeg35/dg20/eg11/3g47/effefffffefffffcg119/bffff",
  "ffff3g23/3ffbg23/9g14/3g20/dg32/7g17/7g20/dffffffff7fffffbg14/eg29/6g18/bffff7ffffeg35",
  "/dg12/efffff4g268/eg87/7g11/bff6g32/6fffff3g71/eg56/dg71/5g23/eg22/eg36/eff7g29/7fffff",
  "ffeg169/dg76/bg20/7g14/bg23/bg14/bg247/ddg58/ddg14/7fdg30/bg38/7g19/ddg59/3g46/dg12/eg",
  "23/cg10/ddg18/dg11/dffff7g22/ddg14/7fdg42/7ffffffdg40/7ffffffff7g26/4g47/7g71/bg20/eg1",
  "4/6g32/effeff7g11/eg29/bff7g20/bff7g22/ddg16/dfffeffeg32/bg65/bfeg30/bg40/eg18/7g16/eg",
  "12/eg12/"]

/-- Packed bitset 54 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask54 : Nat := sunMask% [
  "g38/3g47/eg131/dg11/dffeffffffffeg17/eg29/effeg35/dg20/eg11/3g47/eg14/cg128/3g23/3ffbg",
  "23/9g14/3g20/dg71/dffffffff7g50/6g23/7ff7feg54/4g128/bffeg18/dfbffbg23/bg26/ag61/eg87/",
  "7g11/bff6g32/6fffff3g41/bg29/eg128/5g46/eg36/eff7g29/7ffeffffeg99/eg17/afffffffeg48/eg",
  "59/6g20/5ff7g74/eg236/dffffffff5g50/dg14/7g91/dg120/eg23/cffffffffdfdfffffffffdfffffff",
  "ffdg11/df7ff6g23/dg14/7g20/eg23/7ffffffdg40/7ffffffff7g26/4ffffffffdg38/7ff6g41/efffff",
  "eg41/eg14/6ffeg32/eg14/effffffff6g20/1ff7g20/bg25/ddg56/bg21/bfbffeg38/bfeg18/eg10/ddg",
  "11/7g28/eg17/d5g16/eg25/"]

/-- Packed bitset 55 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask55 : Nat := sunMask% [
  "g14/7g23/3ffbg23/5g16/efffeg143/dg11/eg17/effffffffdg11/dffffffffeffeg35/dg32/3g62/dg1",
  "18/ebffffffff3g23/3ffbg23/9g14/1g19/edg131/2g18/bffff3efffeg35/efffffffefffffeffff4g24",
  "6/eg17/efffeg25/eg61/7g47/6fffff3fffffffffeg61/eg45/efffffeffffdg11/dg18/eg17/eg10/dg1",
  "8/eg71/effffeef7g29/7fffffffefffffffefffffffffe6g42/bfbff7g30/efeg17/2fffeffffeg30/eg1",
  "1/dg76/bffffffff1ff3ffffffff7g14/3eg37/bfffffffffeg237/ddg18/dg39/ddg14/9fdfffffffffbg",
  "20/9g32/7fffff7fffffdg13/ddg14/dg44/3g35/dg23/eg23/cg30/cf7fffffffffcf7g25/dg15/5feg13",
  "/eg28/7ffffffdg19/7g20/7ffffffff7g17/7ffffffff4g11/bg36/eg70/bg20/eg14/6ff6g29/6ffeg14",
  "/6g20/dffffffff9ff7g20/bg11/dg13/ddg16/dg39/3g11/7fffffffff8f3fffffffffdg31/9feg13/eg1",
  "5/d9g11/3g24/efffeffffffdg10/d5g16/eg13/eg11/"]

/-- Packed bitset 56 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask56 : Nat := sunMask% [
  "g26/dg11/7g17/dg25/7fffeg131/dfcfffffffffdffcffffffffcg17/efefffffecg23/effffeffffffff",
  "fdffffffffdg11/dg18/5fcffeffffffff7ffeffffffdffffcg32/eg14/dg118/edffffffff7ffffffff9f",
  "f5g11/7ffbg22/7bg14/7f7fffeg14/9g20/7ffffffffbg26/efffff7f7g15/7ffbff7f6g17/7g11/effff",
  "fffff7ff4g23/7ff7g13/5g23/7g17/77g20/7g11/7g11/7fff7fff6fffffffff7f7g13/3f7fffbf7f6fbf",
  "efffbfffffbg28/eg23/ag23/bffffffbffffag74/ef6g17/7g17/7fffffffffeg41/6ffeg26/7g17/6ffe",
  "ff7g50/dg20/effffffffdg18/bfffffbg52/7g26/dg23/7fffff7g19/7g29/7bg12/bffffe7f7g11/7g15",
  "/3f7ffeffff7g48/3g12/bffffaffffffffefefff7g15/bfeffabfffffffefffffefdfbg35/7f7g14/eg35",
  "/eg18/7ffff7ffffffffdfdfffffffffdffdg23/eg11/dffdfdfffffddg24/dfcg39/7f7fffffffff7ffff",
  "67f6fffffeffeg26/7f6fbfefffbg10/3g116/dffdffffffff5ff5ffff755f7g21/dfdfffffff7fffff75g",
  "14/7f7g39/dffdffff55g18/7fff7fdg15/5g47/ddg11/cg11/eg22/edffffdg42/3ffffffffdfcdffffff",
  "ffdffdffffff5f5g11/7ff6g23/5g11/eff7f6fffffffdfdfff7g28/4fffff1dfdg21/dg16/3ffffffbf7f",
  "fbg18/9ffff1ffffffffdg20/dg20/6fffffcfffff7g17/6g11/efffffeg38/55ffffeffffff3ffff6ffff",
  "ffdg16/5ffffff3ffffabg17/3ffff3ffffffffdffdffffffff5ff5g18/3g11/dfffffff5fffffffddffff",
  "ffff7fffbg43/7fffffffff7f7ffeffffff7f7ffa7fffffffffeeff7ffffffff3ffffff3f7ffbffffefbff",
  "fffbfffff3ffff3g10/ddg11/5g28/efdffffcg10/55ffffff3ffffbbfffeg11/dfbg11/"]

/-- Packed bitset 57 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask57 : Nat := sunMask% [
  "g220/eg12/cg28/eg30/eg35/dg18/5ffffeg11/eg394/eg12/4g23/7g59/7g48/7g29/3g17/bfffffbg28",
  "/eg23/ag23/bg88/eg138/eg102/bg179/bffffe7g29/3ffffeg66/bffffag30/bffffag18/bg35/7g16/e",
  "g35/eg162/7g11/7ffff6g59/7g119/dg11/5ffffff5g40/5g59/dg24/7g21/dg60/cg11/eg28/dg42/3g1",
  "31/4g47/7g30/bffff1g138/dffffeffffff3ffff6g23/5ffffffbffffag179/b7g22/3ffffff3ffffbfff",
  "fffbg16/3g10/ddg40/eg17/d5ffffff3ffffbg30/"]

/-- Packed bitset 58 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask58 : Nat := sunMask% [
  "g38/7g47/eg131/dg11/dffcffffffffeg17/eg32/eg14/dg20/dg18/7feg11/7g47/eg14/dg128/7g23/7",
  "ffbg23/bg35/dg80/7g50/4g23/7g59/7g20/7g11/7g11/7g33/7g13/efffbg34/eg23/ag23/bg88/eg87/",
  "7g47/6g77/eg207/bffffe7f7g27/7f7ffeg104/eg17/eg39/7g16/eg59/7g10/dfffffffffdffdg46/ddg",
  "24/dfcg233/dffdffffffff5fffffffff5f7g38/dg84/7g21/dg60/cg92/dfdfffffffffdffdffffffdg13",
  "/7ffeg23/5g11/eg14/dfff7g28/4ffffffdg40/7ffffffff7g26/5ffffffffdg41/6g41/efffffeg39/dg",
  "11/bffff6g30/7ffffeg18/7ffff7g20/5ff5g18/bg27/ddffffffff7g47/7g27/7g29/7f7fffffffffbff",
  "fffbfffff7ffff7g10/ddg11/5g28/eg17/d5g42/"]

/-- Packed bitset 59 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask59 : Nat := sunMask% [
  "g233/cg59/eg35/dg18/7ffffeg11/eg359/bg34/eg12/4g23/7g59/7g48/7g29/7g17/bfffffbg28/eg23",
  "/ag23/bg11/bg76/eg90/eg47/eg282/bffffe7g29/7ffffeg71/eg35/ag18/bg35/7g16/eg59/7g138/7g",
  "11/7ffff6g198/5g40/dg84/7g21/dg48/dg11/cg11/eg71/3g47/eg23/7g11/eg18/7g28/4g47/7g35/5g",
  "138/dg11/bffff7g30/7ffffbg18/3ffff3g42/3g112/b7g22/bffffff7ffffbffffffbg16/3g10/ddg40/",
  "eg17/d5g11/bg30/"]

/-- Packed bitset 60 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask60 : Nat := sunMask% [
  "g218/dfcfffffffffdffcffffffffeg19/effffffdg23/eg14/dg20/dg18/7feffeg11/eg59/dg119/dg35",
  "/bg23/bg35/9g131/4g23/7g59/7g48/7g29/7g17/bfffffbg28/eg23/ag23/bg11/eg76/eg45/eg89/eff",
  "eg282/bffffe7g29/7ffffeg71/eg32/effeg14/efffbg35/7g16/eg35/eg34/dfffffffffdg26/eg11/dg",
  "10/ddg24/dfcg39/7g11/7ffff67g175/dffdffffffffdfffffffffdg23/dg16/dg56/dffdg24/7fffffdg",
  "15/dg60/cg11/eg23/dg47/bg131/4ffffffdg23/dg16/7g30/dffff5ffffffffdg47/dg41/eg39/dffffe",
  "ffffffbffff6g35/eg179/bg23/bg18/bg16/bg10/ddg40/efdffffdg10/d5g30/bg11/"]

/-- Packed bitset 61 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask61 : Nat := sunMask% [
  "g14/3ff7ffffffffedg10/196fffffffffef67fffffffffdf7ff4d65g10/7fff6f6g10/b7bg116/efcdfff",
  "fffffdffcffffffffeffcg10/ceffefefffffecg10/ddffefffffeffcg14/dfffffffecg11/55fffff7f7f",
  "f6ffffff6feffeffffffff3ff6ffffffcfcdfcffffff8ffdf5ff7ff7g14/6ff6ffffff4ffdfcg116/a9c9f",
  "fffffff1bg11/5g10/1379g21/359ff554ffff7ffff1579ff6f6fff23effff1e8g117/3ff6fffff4ffff0f",
  "fffffcff5feffffff5ff5656fff6g13/0ff3f3fff7750ff3fffff571ffff7b1ff56f0ff170g126/df9bf8f",
  "fffffdg11/8f99f8ffffffdfddffffffffaffffbffcdff8febfcffddfdfffffb9f89g16/73fbffffff7f7b",
  "f3ffffffffeffeg12/ef6f6ffffff6ffffff2ff37fff6767af33fefff777bfeffa3f236ffff366ffffffff",
  "fbff6g17/7f77g44/2f63ffff3ff77f7ff7ff6g17/affdefffffef7g11/6ffdg14/6fffdfeff5g29/bbfff",
  "f3dfffffcffff3g11/5dg17/cg11/cfffdfefffffffff65ffffffdfff5fffff5fcffff4ffff55ffff66fff",
  "fffcfff6g13/eg17/6f67feffffff2fff626f6fff6f6f66g14/777f2f2bf6fff7733f6f637f67ff3ff366f",
  "fffffff2b6bg30/3fbb72ffffff7f6f6fffffff3fff7fffff67bfaffeff3fffffff67ff6f7f3ffbfefffff",
  "fff7ff77g17/7f7fffffffffefdfffeg25/5ff7ff7fffffffff7ffff7ff5g18/153ffffff5f13f1ffffff7",
  "f65fcffffff5f9f407fff6fff7f77ffffff9ff9d9fff547ffffffff9dfb7f7f6f1f497g37/7f77ffffffff",
  "6ff7f66f7fff7f7f77g16/eg17/ee7f777fefffefffffffffebcfffffffff7bg10/7g11/5bcfff6fffff4g",
  "19/cfffebffff5fdg11/dffffbg11/dedcfffffcffffdffffffcffdg20/cffdedffffffcffdfdffddedfff",
  "fffff9ff9ffffffbf99eg15/3159dfffff5fd7f5g20/31517f7f7f5fdd7fffffff1ff159ff5d5fbfbbffff",
  "9dfdffffff3f3f7g27/13f1fffffffffdfcffffffff95g10/dd6cg11/1ff776ffffbfeffffffff7f7fff53",
  "fffffff8fffffffff54f7fffff5f57ffffffff4f75ffffffff4f5f5fffffffcfdfefffffff4fff5fff555f",
  "4f77ffff55ffffffffdf556f6ff7g10/65fd6fffff4f3ff0ffffff4f65ffffffff1ff1ff7f7g18/3f3ff45",
  "f51f37f5ff5ff57f6fff1f05ff0ffff0fffffffff9f94g20/dfdffffff5ff9f96g17/cg11/6ffbffffffff",
  "7ffffffffbg17/1f1g21/5fcfffffffff3f4g21/5f5fff5fdfff3f6fffdf9fffff7g20/bdfdffffffff97g",
  "22/955fffffffff5df7fffffffff5ddffdffdff77f5fff555ff7f77g24/efffffdfbbg11/dfeffffff8f99",
  "e8ffffffcfffeeffffff9ff9f9ffddefffffffffbfffbfffefffffff9ff9f9g10/55eg10/dg18/6fff4fff",
  "ffff6ffff4g16/457ffff5ffffff7fff777fff6f6ffffdffffff"]

/-- Packed bitset 62 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask62 : Nat := sunMask% [
  "g17/7ffffffffeg11/bfeg24/7g20/eg14/bg116/efcg12/cffffffffeffcg10/eeffffefffffedg10/ddg",
  "11/eg14/dfffffffecg11/d7fffff7ffffeffffff6feffeffffffffbffeffffffcfcffcg11/dg30/5ffffc",
  "g152/bffbg22/79g34/e8g120/efffffcffff1g72/dfffffdffff5g234/7ffff3ffffffffeffeg12/efff7",
  "ffffffeffffff3fff7g12/eg12/bfbg21/6g17/7g47/3feg38/deg46/dg30/bg16/3g30/eg11/efffffeff",
  "fffffffeg11/7g23/eg11/6g117/ef6g31/bfbffbffffffffefefffffff3fff7g29/7f3g16/7g36/eg69/5",
  "g35/eg23/dg23/efffff7g37/7g11/effffe7g45/ef7fff7fffffefffffffffefcg45/dg43/dg19/efffff",
  "cg11/cg23/cg11/cg29/bfbg19/5fffffffdffffdg24/7fff7g13/1fff59ffffffffbg15/3fff7g30/9g11",
  "/cffffffffbg11/dfecg11/9g35/8g126/6ffff7ffffff7g17/7g22/7g24/3fbfff3ffff2g48/7g17/cg11",
  "/7g40/7g23/cg116/bg38/7g142/75eg29/efffeg31/7ffff7g12/7fff6g13/"]

/-- Packed bitset 63 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask63 : Nat := sunMask% [
  "g14/7ff7ffffffffeg11/1f6g24/7g16/7fffeg131/efcdffffffffdg11/effcg10/efffefefffffeeg10/",
  "ddffffffffeffeg22/eg12/5ffffffff7ff7g20/3ff7g23/5g35/dg118/efffffffff3g23/1ff9g22/79g1",
  "4/1f7g17/edg126/cffff2ffffffdg16/5eg46/bffffffcffff4g239/7g24/efff6ffffff6g10/7fffffff",
  "efffffffff7g51/7g47/6g77/eg51/eg16/dg18/cg11/dfffffeg10/5g18/eg16/eg54/efff66ef7fffff7",
  "f77g20/7ffeffff7g17/66ffffffff6g33/bfbff7ffffffff6feg21/efffff3g29/7ff7g30/efdg73/77ff",
  "ffffdf1ff7ffffffff7ffdffffffff9f65ffffefff7f7g27/bg248/dg18/dg23/dg16/dg14/bg29/7ff9g3",
  "2/7f59ff7fffffdg13/59g14/dg44/3g11/eg22/edg47/cg10/7g19/cf7fffffffffcf5f5g11/eg11/5fff",
  "ffffef7fffff5g15/eg23/cf7ff7ffffffcg11/dfffffff7g20/7ffffffff7g21/effff4g11/bg30/dffff",
  "deg70/3g23/cg11/4g23/5g47/dffffffff9g23/9f5fffffffff5ff7g10/ddffffffff7fffffff5g241/"]

/-- Packed bitset 64 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask64 : Nat := sunMask% [
  "g38/3f7g24/7g34/7g119/cfffffffffdffeffffffffeffcg14/efefffffedg10/ddg11/eg14/dfffffffe",
  "g12/dffffffff7ffeffffff7feffeffffffff3ffeg59/cg119/dffffffff1g23/3f7bg22/79g26/bffffff",
  "fecg131/2g23/7g59/4g128/bffag18/efbffaffffffdg16/bffffffaffffeg59/eg12/efff6ffffffeg10",
  "/7fffffffeg59/7f7g45/6f6g77/eg51/eg16/dg18/eg17/efffffffffeg11/5fffffffeg27/eg43/effff",
  "eeg34/eg23/eg42/bfbffaffffffffefeg19/bfaffeg14/efff7ffffeg30/7f7g15/eg79/9ffbg23/ag23/",
  "9g26/cg236/dg18/dg23/dg16/dg24/bfbg19/ddffffffffdg27/7f7fffdg15/59g59/bg11/eg22/edg47/",
  "cg10/cfffffffffdfffffffff5f7fffffffff6f7f7g31/6f7g15/dfdfff7g25/7ff7ffffff4f7g15/7g22/",
  "7ffffff7f7g21/4ffff4g48/6g29/7g64/cg11/6g23/5g11/eg44/bg23/bg35/7g47/bg14/effffffefbff",
  "effffffcfffeeg11/dg18/bg11/dg15/ddg30/6fff7fffffffeffffcg18/7g23/eg11/"]

/-- Packed bitset 65 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask65 : Nat := sunMask% [
  "g17/7ffffffffeg11/bbefffffffffef67g14/4d75g14/6g13/7g117/efcdg20/effcg10/eeffefefffffe",
  "g12/dffefffffeffeg22/ecg11/57fffff7ffff7g20/bg21/dffdf5fffff7g24/dffdfdg116/a9cg10/bg1",
  "1/7g10/bbfbg21/37bff555fffffffff77fbff7g12/5edg117/3ff6fffff4ffff2fffffffff7g14/6g17/5",
  "ff7f7fff7f5fffffffffdf9fffffbffffffcffdf4g234/7ffff3g24/efff7ffffff6ffffff3ff7fffff767",
  "effffefff7f7bffffag10/6g10/bff6g19/77g46/6fffffffff7f7g23/affdeg19/eg17/efffdg34/bg12/",
  "eg16/5g30/efffffeg10/5ffffffdg11/effffefffff5g12/cg121/6f6g31/bfbbg10/6f6fffffff3fff7f",
  "ffff6fffffffff7fffffff67g20/7ff7g20/7fffffffffefffffeg25/7fffff7g14/7g21/b57ffffff5ffb",
  "f7ffffffff6ffeg12/7fffffff7f7fffffff9ff9fffffd4g148/bcg10/bg23/beg29/cg40/dffefffffcg3",
  "5/cffdffffffffdffdffffddg40/7fdbffffff5ffff7g24/7f7f7g13/1ff37bg57/bf7g11/cffffffffbg1",
  "1/ddecg11/5ff77g31/cg10/7f7fffff7g13/7g21/dfdfeg15/5f5f6f7fffff5g15/eg13/67ff7fffff7ff",
  "ff3ffffffff67g14/7f7g18/3f3ff67f7ff3fffff7fff7f6g14/6fffffffff9g35/bff7g17/dg11/6g38/1",
  "f5g21/7fcfffffffffbg23/5f5fff7fdg17/7g21/dfdg32/bg11/5ff7fffffffffdfdffffffff7ffffffdf",
  "dff7f77g234/"]

/-- Packed bitset 66 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask66 : Nat := sunMask% [
  "g12/d0f80014f840988a88105840ffffff101820554c64ffffffbffbbb102c0558180ffc4d64146f0f9999",
  "f9bafa22ffffff1fff89ffffff40ff0000ff0000ff0000ff5fffffff1fff2000fff0ffffff3fff3300ff05",
  "40ff50f5fff504ff0055fff5ffff40ffffff342281ffffff44fa0126f2238e02094c52f1ffffff16022145",
  "0223ffffff7ff337042285440211ff46e5044f811513f18cf20fffffff193199ffffff59f9113bf333fd57",
  "571b5955g12/391131g12/1d311559ff51ffffff9d5f119999f999f111ffffff9cb88bffffffccfcdf88f8",
  "ab888a8ba8d8dbffffff988fabbaaabbfffffffbfbbbaca88fca888bfdddffb8ff8b999bfbccfccfffffff",
  "112f85ffffff40ff0ff8ff1f420ff00fdf40ffffff100fa000ff60ffffff77fff70f2f05511f11f44f6400",
  "cf40dddffdccffc5g114/5821e7ffffff4af820ecf46448622ff8d8e8ffffff58062ff80020ffffff7bfb3",
  "3593135c8a8a8fc44644f5f29591ff5ccf464fffffff03081fffffff4fc44f0f200f0320ff050f0fffffff",
  "f1020f2332afffffffff333f03805f0f000f45f64f45f44f111f1f8f000g18/6ffbf6ffffff2f23f72f73f",
  "fffffff3f23f23f33fbfffffffff7f32f6bf76f23f2ff67f6afefff3f3ff3aff3f2ffffff102a85ffffff5",
  "0fa1088faf9888a88005240fffffff0023000f320ffffff33f3f3fc2205c00300f44664004f081953f1a8f",
  "200ffffff306899ffffff61f98820f0882102982150c8ffffff3f11b92880f8ffffff33f3bbf03f8d60008",
  "8f44cec604f8ag18/9caf89g10/cc8cff88aeafea8cdfc8ffffff9c8fa8dd9fb9g18/cc8f88fcefec9ddf9",
  "9df9ff98cff89ffffff5665f5ffffff44fdf444f6f6444ffc465cf4ffffff5454f45444f4ffffff77f7f74",
  "46ff54644f4f444f4444ff45557fdccfff4ffffff98f88fffffff40f880ffffff226222227263ffffff1f6",
  "0a0000020ffffff33f33300200d400000f4f564ffffff9999f9aff222ffffff102081fffffff0fa00f8f89",
  "8888a88f05040ffffff111135404160ffffff73f333202005400010ff4464f8ff8811f1f1ccf444ffffff9",
  "020f1fffffff0f8f092f1f4a222f2a2f2f2ffffff9111f18820f0g12/8024f5c10ff0ffffff884ff09131f",
  "1c8f0f0ffffff1060f1ffffff50f8f111f2f1ffffff1f52f9ffffff9040f11840f1ffffff33f3f31060f55",
  "4c0f1f6f6f7544ff715f1g14/9ca889fffffff4f82004f0008e8e8f8edaecfffffff6a22f362232ffffff3",
  "7ff33153115f40000f4d464cccf88159ff1aef222ffffffb8f8c9fffffffcfccc98ff989ffa8898f8c8fff",
  "fffdffeec98f8a8ffffffbbfbfb9df88fdcffcefcfcec98fff999f9f99cf88ffffffffcecedffffffc9f8a",
  "988f8a8cfcfecabfafag12/8888a8g12/88a8adcff8b8ffffff89cfa89999f9aafaaaffffff5062f1fffff",
  "f48f80101f0800042f4005840ffffff104024g12/37f333086005407000f4f466404f041151f188f000fff",
  "fff3f23ffffffff4ffd551ff1958fff8c0f5354ffffff5f45641f0524ffffff3ff3373f250d4f4104ff456",
  "40fcf0c5f5df5afffbefffffff3f7f3ffffff4ff84001ff400142404150c0fffffff1406ff140f0ffffff7",
  "7f77711715d4540c0f5646589cfc89fdbf989f040ffffff71248bffffff50f80211f41290020211535bfff",
  "ffff00022g18/362267f00002f44466105f821111f7bff002ffffffdfffddffffffeafaaaaff888cceecff",
  "8f8c8ffffffdcecec88a8a8ffffffbbffbbffffffc8a888fffffff8ef8899b9f9g13/93191ffffff68fa00",
  "28f008284644287040ffffff39113g13/3ff33339ff15fffffffc446f6c4f443911f1fff208ffffff51ff8",
  "1ffffff41f80401f00fffffff4f5040ffffff11f021591022ffffff77f7772333afd55555f55465015f441",
  "119f189f2f0ffffff102091ffffff62faa2c4f644f10200f05052ffffff10002010f421ffffff33f333002",
  "0054f000ff55775f04f0f1511f188f040g114/"]

/-- Packed bitset 67 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask67 : Nat := sunMask% [
  "g12/50f80010f800988a88105840ffffff101820554c64ffffffbffbbb10280550180ff44d64104f0f9999",
  "f9bafa22ffffff1fff81ffffff40ff0000ff0000ff0000ff5fffffff1fff2000fff0ffffff33ff3300ff05",
  "40ff10f5ff7500ff0055fff5ffff00ffffff142281ffffff44fa0126f2230402010452f1ffffff14022105",
  "0221ffffff37f333042205440211ff4665044f011513f18cf20fffffff193191ffffff59f9113bf3335d57",
  "55195151g12/191131g12/19311559ff11ffffff195f119999f999f111ffffff98b88bffffffccfcdf88f8",
  "8b888a8b88d8dbffffff988fabbaaabbffffffbbfbbb88a88fc8888bfdddff98ff8b9999fbccfccfffffff",
  "112f81ffffff40ff0ff0ff1f000ff00f5f40ffffff100f2000ff20ffffff77fff70f2f05511f11f44f6400",
  "4f00dddffdccff45g114/5821a1ffffff48f8204cf46448022ff8d8e8ffffff58002ff80020ffffff7bf33",
  "3593135c888a8fc44644f5f21591ff1ccf464fffffff03081fffffff4fc44f0f000f0120ff050f0fffffff",
  "f1020f23322fffffffff333f03005f0f000f45f64f45f44f111f1f8f000g18/6ffbf2ffffff2f23f32f73f",
  "fffffff3f23f23f33f3fffffffff3f32f23f76f23f2ff67f6afefff3f3ff3aff3f2ffffff102281ffffff5",
  "0fa1088faf9888a88005240fffffff0023000f320ffffff33f333f02205400300f44664004f001113f188f",
  "200ffffff302099ffffff61f98820f0882102982150c8ffffff3f11b92000f8ffffff33f3bbf03f8d60008",
  "8f444ec204f8ag18/9caf89g10/cc8cff88aeafaa8cdfc8ffffff9c8fa89d9fb9g18/cc8f88fccfec9ddf9",
  "99f9ff98cff89ffffff5465f5ffffff44fdf444f4f4444ff44454f4ffffff5454f45444f4ffffff77f7f74",
  "46ff54444f4f444f4444ff45555f5ccfff4ffffff98f88fffffff40f800ffffff222222227263ffffff1f0",
  "020000020ffffff33f333002005400000f4f564ffffff9999f9aff222ffffff102081fffffff0f800f8f89",
  "8888a88f05040ffffff111131000120ffffff33f333002005400010ff4464f8ff8811f1f1ccf444ffffff9",
  "020f1fffffff0f8f090f1f0a222f2a272f2ffffff9111f18000f0g12/8020f5c10ff0ffffff804ff09111f",
  "188f0f0ffffff1060f1ffffff50f8f111f0f1ffffff1f50f1ffffff1040f11040f1ffffff33f3f31060f55",
  "040f1f6f6f7544ff711f1g14/9ca889fffffff4f80004f0008c8a8f8cd8c8fffffff6222f362232ffffff3",
  "7ff33153115f40000f454648ccf88151ff1aef222ffffff98f889fffffffcfccc98ff989ffa8898f8c8fff",
  "fffdffcec98f8a8ffffffbbfbbb99f88fdcffcefcfcec98fff999f9f998f88fffffffdcecedffffffc9f8a",
  "988f8a8cfcfecabfafag12/8888a8g12/88a8adcff8b8ffffff89cfa89999f9aafaaaffffff1060f1fffff",
  "f40f80101f0000042f0005040ffffff104020g12/33f333006005405000f4f466004f001151f188f000fff",
  "fff3f23ffffffff4ffd551ff1158fff8c0f5154ffffff5f45641f0124ffffff3ff3371f21054f0104ff456",
  "40f4f045f55f5afffbefffffff3f3f3ffffff4ff84001ff40014240015040fffffff1406ff140f0ffffff7",
  "7f777117155414040f5446589cfc89fd9f989f040ffffff112083ffffff50f80211f012100202115153fff",
  "ffff00022g18/322227f00002f44466105f021111f39ff002ffffffdffdddffffffeafaaa8ff888cceecff",
  "8f8c8ffffffdcecec88a8a8ffffffbbffbbffffffc8a888fffffff8ef8899b9f9g13/93191ffffff68f800",
  "28f000280200285040ffffff39113g13/3ff33339ff15fffffffc446f6c4f443911f1fff000ffffff11ff8",
  "1ffffff41f80001f00fffffff0f5040ffffff11f021111020ffffff77f777233327555555f55465015f001",
  "111f189f0f0ffffff102091ffffff62fa2244f444f10200f05050ffffff10002010f021ffffff33f333002",
  "0054f000ff55575f04f0f1111f188f000g114/"]

/-- Packed bitset 68 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask68 : Nat := sunMask% [
  "g23/7fbbbfbg37/3bfb7g13/7g13/bbg116/7g20/2ffffffffefff3ffffffbffffbg18/3fffa7ffff77fff",
  "fff76ffe3fffffbbfffafffffffffbg16/bffbbg10/77g30/bfbff7g24/bbf33g116/3afag14/affbf66ff",
  "ffffff62ffffffbefffeeeg16/2faf27fffffff7ffff72eff2g235/2b3a3g13/2ff2ff2b3fff3fbf2g13/e",
  "fffeg13/abf6ffff76ff7fffff6ff66f7f7f7fbf3ag31/2ff3ffbff3ffffffffbffbfag18/6g23/3ffff3b",
  "ffbfffffffff3ffb7g19/babfafbfbeafffffffffbfaffffeg15/afaffff767f7efff77ef2b7bf3f3g13/e",
  "efbbg13/effebbfbbfbfffbefffffffbffbg40/efabg20/afabg16/aaafafffbfffeag11/ag40/bbffbg16",
  "/eg17/6ffff76effef6g11/efffefeeffeg13/6eg10/7efff76effe77g41/7fffff7f373fffffffffbg30/",
  "7g34/7f7g16/bbfbbbfbg12/bffbg20/77fffffff7f7g12/bbfbfbfff77g26/affffa2a3fabffbfeffffff",
  "bffbfbg18/efeff7g13/bfff3fffffffbf3fffffffff6f7f7g13/7g10/bff3ffffffffbffbfffeeg15/32e",
  "ff7fffffff6fffff6eff737f3g33/6ff22fefffffeffeeg13/efffeg16/bfffff6ff6fffffeffaef7fff3f",
  "fff2ffffffffafbfbg18/bffffbfeffeg31/bg12/efffffafffffbfbffbfffaffffffffeefeg25/bbfbfag",
  "13/effeeg32/efeebbfbffbffbbffffffff6g17/bfffa22f3fff2fbf2ffffffbefbfeg18/2afffffff7fff",
  "7fffff2ffff73f3f3bffbg117/bf7g15/3ffef23f3fff3f3eg10/bffffeg25/eff7eg15/bbfbfffffffffb",
  "bfbbg13/bffbefaebffbbfbfbg31/eefefffffeg13/bbbbffbffbg32/effffffffbfeg11/eg28/eg11/aag",
  "37/aff3f2affffbg35/3fff7ffffffffeffff7eff7ffbbg16/3fff3g13/3ff3g12/7ffffffbg24/bbfbfff",
  "fff7ffffff73fff777fff3g228/"]

/-- Packed bitset 69 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask69 : Nat := sunMask% [
  "g23/7g43/7g17/7g152/6ffffffffefff7g34/efffff77fffffff6ffeg53/77g63/77g139/efffffffffee",
  "g11/eg277/7ffe7g13/6ff6ffefffff7fff7g34/6fffffeffffffff6ff6ff7f7f7fff7g41/7g32/eg23/7f",
  "fff7g17/7g23/effffeeg32/efefffffefffffffffef6f7ffff7g31/effeg219/effeg56/efff7g224/77g",
  "75/eg40/6g17/7g47/6g17/6ffff77g35/6ff66fffffffeffeeg40/6g11/eff7fff7ffffeffffffffeg29/",
  "effeg50/eg14/effffffffeg84/efeg254/7ffef7ff7fff7f7eg41/eg54/eg43/eefefffffeg158/effff6",
  "eg59/eg346/"]

/-- Packed bitset 70 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask70 : Nat := sunMask% [
  "g26/bbfbg41/7g27/bbg137/bg19/bg27/ag17/ebffffffbg33/bbg11/7g30/bffff7g24/bff3bg117/afa",
  "g17/bg11/6fffffffbg23/3fff3g13/7feg240/3ag17/2ffffbfffffffeg34/6ffff76g11/7efff7fffffb",
  "bg119/b7g28/eefffffffffbg24/affffff7g10/2bfffbf3g17/bg16/ebbfbbfbg12/bffbg42/bbg20/afe",
  "bg17/bbfbg61/bbffbg101/efff7g62/bg30/7g34/7f7g20/bbfbg15/bg20/7ffffffff7f7g12/bffbfbff",
  "f77g78/7g17/3fffffffffbg41/7ffffffffbffbg20/3g19/eff73ff7g36/aag10/eeg34/bg17/aefffff3",
  "ffffeg10/bfbg18/bffffbg36/bg26/bffbfffag11/eg30/eg52/eebffbffbffbbg31/bffbfffffff7ffff",
  "ffbffbg20/eg26/bfbbffbg119/7g20/bffbfffff7eg10/bg30/eg19/bffbg30/befffbg42/efffffeg13/",
  "bfbbffbffbg43/eg52/aag40/3g47/7g17/7g24/3g16/bg12/7g34/bg18/7fffff7g228/"]

/-- Packed bitset 71 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask71 : Nat := sunMask% [
  "g25/bbbg39/3g17/7g13/bg138/bffffffffefffbffffffbg27/ag14/effebffffffbg13/bg16/bffbbg11",
  "/7g60/bbf3bg117/afag17/bg11/62g12/eg17/afbf3g13/7ffff2g235/6f3a7g13/2ff2ff3f3fff3fbf2g",
  "13/efffeg16/6ffff7effffffff6ff66f7f7fffff3ag119/b7g20/bbfffffbeafffffffffbffffffeg15/b",
  "fafffffefffffff7fef2f7ff3g15/eefbbg13/effebbfbbfffffbffffffffbffbg40/efeg21/affbg17/ef",
  "fbfffbffffag53/bffbg65/eg17/eg17/effe7g147/bg22/bg53/77g37/bffbffffffffbg23/efeg20/bg1",
  "9/6fff7g13/7g10/bg18/eeg15/b3g17/6eff737fbg33/6ff22fffffffeffeeg13/efffeg16/bfffff7fff",
  "fffffeffaff7ffffffff6ffffffffafbg20/bffffffeffeg31/bg18/afffffbfbffbfffaffffffffeg28/b",
  "bfbg15/effeg43/bffbbg224/bf7g15/3ffffb3f7fff3f7eg41/eg20/bg29/bffbefbfbffbbfbfbg31/eef",
  "efffffeg13/bbbbffbffbg41/bg54/bg38/aff3fbbg40/bfff7g13/7eff7g20/3fff3g13/3ff3g44/bffbg",
  "20/7g232/"]

/-- Packed bitset 72 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask72 : Nat := sunMask% [
  "g251/7g41/7g65/7g63/7g182/7g19/eg272/eg57/7g127/7g29/eg59/7g98/eg219/7g50/7f7g138/7fff",
  "fffff7g23/7g74/eg74/7g32/7g19/efff7ff7g37/6g11/eg59/7g206/eg44/eg11/6g30/6g152/7g29/7g",
  "46/eg50/eg258/7g365/"]

/-- Packed bitset 73 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask73 : Nat := sunMask% [
  "g17/effff6fffbbbg18/eg15/bbbg10/6fffffffff7g33/6g17/7g29/bg11/6g11/2g26/bb3fffffffffbe",
  "ffff7bfffffbbfff7f7g11/bfffff7fffffffff3b7fffffffff7f7fff7fffffff3fffffffff3bfffffffff",
  "3fbbffffff7fff3bfff77bffffff7f7f77g12/bf7ff3g18/7fff7fffffffff7ff3ffffffbff73g19/eg10/",
  "bg18/bfbfffbffffbg11/bffffffeg37/2fafffffff6fffafffff3g11/77ffffffbfag20/7g14/6f6f3fff",
  "fbg454/a7fffffffffb3bfffbfbfffbbffff777g11/afffff2fffffffffbg11/7f7fffffefffffafffffff",
  "ff73g10/bbbg10/eefffbffffbbbbg12/bfbffbg12/bffbbbg23/bg34/eeffffbbg18/bfeffafffffbg26/",
  "efeebffffbg20/77f7ffffff7ffffffff7feffffff7f7g17/7g12/7f7ffffff7ff7f7ff7fffff7g36/bfeg",
  "24/bfeffabg32/76eg12/bff32g130/bfbfff3ffffbbfbfff7f7ffffffffbffbg29/7g11/3fffffffffbg1",
  "1/bffffffff7g17/7f77ffffffffbfefffbf6fffffffffbff3g20/7f6ff7g129/bebg10/eeffffbg24/ebf",
  "fffaffffffbffbfbg10/efffffeebg11/bffbag22/bbbg35/bg35/efffffffffbbg10/7f3ffffffeffffbf",
  "ff7g20/bfeg15/bff7ffffffff7g13/7ff7ffffffbg122/7ffffffff6fff7g15/77g30/7fffffffeg11/ef",
  "efffffffffeff76fffffffff67efffffff7fffffffff7effffff7f777g40/767ff6f6e7f7ff6fffffffff7",
  "7g22/baaffffeeg20/effeg24/efffefffffffffeffag20/7ff7g10/6fffff2g12/7ffffffffbg18/b33g1",
  "4/7f7fff6ff6fffffffffb2g11/a3fffffffffb7ffffbafffffffff777g18/afffffffff777fffffffff7f",
  "fff776fff7ff6fffffffff3g224/"]

/-- Packed bitset 74 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask74 : Nat := sunMask% [
  "g26/bbbg34/bbbg20/7g134/bg22/bbg34/bg24/bg10/bg30/bffffff7f7ff7g12/bffff3g18/7g23/bfff",
  "bg137/bg12/7ffffffbfeg20/7g14/7fff3ffffbg455/7g15/bfbfffbbfffff77g17/2fffffffffbg13/7g",
  "11/bg10/3g12/bg15/bffffbbbbg12/bfbg15/bffbbbg23/bg41/bg20/effffffffbg26/effffffffbg23/",
  "7g24/7f7g39/7ffff7ffffffff7g102/7g155/bg22/bg44/3g21/bg26/7f77ffffffffbfefffbf6g12/3g2",
  "2/6ff7g129/bfbg47/bfffffffffbfbg10/eg19/bffbag106/bbg12/bg15/7g20/bg17/bff7ffffffff7g1",
  "3/7fffffffffbg122/7g28/77g30/7fffffffeg215/efffeg12/ag40/2g21/bg19/7g15/7fffff7g26/3g1",
  "6/bfffffffff7g20/bg10/77g14/7fffff7ff7g234/"]

/-- Packed bitset 75 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask75 : Nat := sunMask% [
  "g26/bbbg34/bbbg102/bg23/bg52/bg17/bg77/bfffffbg96/eg10/bg18/bfbfffbffffbg11/bg44/ag19/",
  "bg21/eg606/bg17/bffffbbbbg12/bfbffbg12/bffbbbg59/effffbbg18/bffffafffffbg29/eg149/eg29",
  "/eg35/eg147/bfbfffbg22/bffbg63/bg38/bfefffbfefffffffffbffbg385/bg210/eg71/eg11/eg136/a",
  "g29/eg190/bg30/ag35/eg234/"]

/-- Packed bitset 76 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask76 : Nat := sunMask% [
  "g26/bbbg34/bbbg102/bg11/eg11/ag26/bg25/bg59/bg20/bfbg12/bfffffbg194/afbg17/bg21/eg510/",
  "bfbfffbfbfffbbg24/bfffffffffbg25/bg22/bg16/bffffbbbbg12/bfbg15/bffbbbg23/bg41/bg18/bfe",
  "ffffffffbg29/eg149/eg65/eg147/bfbfffbffffbbfbg14/bg44/bg21/bg38/bfefffbfefffffffffbffb",
  "g22/eg357/effffbg24/bfeg15/bg167/eg59/eg23/eg13/eg20/eg56/effefffffeg33/bfag54/eg16/bg",
  "130/bg10/bfffffbbg30/ag35/eg234/"]

/-- Packed bitset 77 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask77 : Nat := sunMask% [
  "g26/bbbg34/bbbg179/bg33/bg25/bg34/bffffffbg29/bg46/bg127/efffbfffffbg19/bfag39/bg470/b",
  "bffffbg78/bg28/bffffbbbbg12/bfbg15/bffbbbg23/bg35/effffbbg20/effffffffbg35/bg143/eg65/",
  "eg147/bfbfffbg22/bg44/bfffffffffbg11/bg38/bfefffbfeg12/bg275/bbg82/bbg24/bg210/eg83/eg",
  "135/bag26/eg44/ag82/bbg23/eg40/bg30/ag35/eg234/"]

/-- Packed bitset 78 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask78 : Nat := sunMask% [
  "g13/aff26feff6ffbbbbg13/3f3f2fffefe6ffffffbffbbb3a2f27fffffffeffff3e6fffbbbbfffbfb22ff",
  "ffff3g11/7efffffffffefbfffffbg16/eefffeffffff3fffff6effff6bg10/3efffe7g19/afabfffffffe",
  "ffaffeffbfffbfbbfffffbfffffffeafafffefeg14/eafag14/effabffbfffffffbffffffffb33bbffffff",
  "7bfbb3fbffbbffffff3bfbf7g14/7ff7g12/7f3fb7g24/bbf3b7g114/bfafafffffff6eff2ffeffbg11/73",
  "ffffff3e6fafeeg10/7ffff72f3f3fffffffff6fff7eefffffffffefffe7g114/7b23ffffffff6bfbf2fff",
  "ffffbf3fffbfbffffffff7f27g14/7bfff3ffffffebfbffff67ff7f7ffb7bbfffeffff6fffffffef3a7fff",
  "ffffeffe6faff2ffbfbbffbf3f3fffffffff32ffefffefffffffff3f3faff27fff367fffffffeff76fbf3f",
  "ffbf332g114/3afba7ffffff7bfb33fafffbfbfbbf3bf373fffffffef33ffeffe6ffffffbbfbfbfef727eb",
  "f3fffef7ff3aff2a3bf3fffbff22ffffffbeffbbg13/effabffbbbbfff3ffffffff3f33bffeefffffffff3",
  "ff3bbffffffeffbefffffff7f7fbbg18/bfafbbg17/bffbffbbffffbfffffffeafbg32/effffbfffbbffbg",
  "16/efff7ffffff6efff6feg10/7g12/efffffffff7ffffff7fffff7ffff76ffff7ff7fffff7fff7f7fffeg",
  "120/effe7g13/effbbfbbbbbg14/7bfffe6fefffffff7fff3b3a2f2ffbfbf7ff6ffffaffebbbfbffffff77",
  "ffffffba2g10/efff7fafffffbb3fbbbfbffffffffbf33g20/aa27f7ebg10/bbfff3bbf3g17/3ffffffff7",
  "ffff7g12/3ff3ffffffffbf73ffff6fffffffffbff3ff3f77g14/7f6ff73ff7g27/effa2feffaeffbfbg14",
  "/ebf2ffefff6g10/bbffbfbfffff7ffefffffeffaaffbfffffff22ffffffbafbebfffffffeffeffaffbbff",
  "fffbbbfbfbg10/effeg11/bfbfbbfffaffffffffeffffbafffbbbfbffbffbaffffffffeffefffffffebffa",
  "bfeffeeffffffbbfbfbg12/eeffeeg13/abg21/bbbbffabfbaaffffff7b63f3ffffff6fff33fbffbffbf3f",
  "f3bfb77ffffff3f633g13/3ff33b7f67776bff7ffff7fffb7fbf3b73ffaff333ffffffff23g12/77ffffbg",
  "10/3f7ffffffff676fffefeefffffffff33fff77fffff367ffffffffef7eg10/befffffffbf7ffffffff6f",
  "fb7ffbfffffbf3ff7bf3g10/73ffff6fffffffff7fff7f3b777f6ff3ffffefffffffffbffbffabf3ffffff",
  "ff7f67efffffff7bfbb3fbff3afbf3bf3bf37bffffffff333g19/3f2767fbf367fe6fff3e7fa23b33ffbff",
  "322g21/baaffffeefffffffffbfffffffffeffeg18/bffffffeffbeffffffffeffaafffbg15/b3fbffffff",
  "ffaff2ffaff2ffbg18/3f3g17/7ffbff3ffffffffe6fffff7f7fffbg16/bfff3fffffffbfb3ffbffbg10/7",
  "f7fffffffff33fff7ff7fffffffff777fbffbffff777fff7fffb7f77fb3bfffbf3f7g222/"]

/-- Packed bitset 79 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask79 : Nat := sunMask% [
  "g22/6g27/efe6fffffffffbfbffef67g19/bbbfffffb6g117/ag32/bg32/afeg14/effebffbg17/bffbg13",
  "/bfffbg11/7g17/7g12/7fbff7g24/bbf3g118/afeg14/eg14/73fffffffefffffeg15/7ffbf7fffffffff",
  "effffeeg238/ef3e7g13/aff6ffffffffbf3f3fffffffffbfffefffeg13/aff6ffffbe7fffffffeff76fbf",
  "3fffbf37g115/7ffbf7g17/bfffffffff373fffffffff3ffffffe7fffffffffbfbffffeffff3fffff7ff7f",
  "ff6f7ff3ffffff6fffffffbefffbg17/bfffffffffbffffffffbffbg64/affbg24/bffffbfffffffeg35/e",
  "fffffffffbffbg16/efff7g13/eg23/efffffffff7ffffff7fffff7g23/7g130/7g17/bg21/bg20/bfbg31",
  "/7g26/efffffff7g38/eff7f7g17/7fff7g17/bg26/bg11/bffbffffeg15/3g19/eff73g93/7ffefffffef",
  "feeg10/6fffffffbafbeg56/bfbffbfffeffffffffefffffafffffbfbffbffbeffffffffeffeg14/effeff",
  "fffffbbfbg15/effeg14/abg27/bbfbefffffffffeg24/7fffffbf7ffffff3ff3g14/3ff3fbg15/7ffffff",
  "ff7ff3ffbff7g117/bf7g15/bfffffff7fffbf3g11/3ffffefffffffff7fff7g10/3ffffeg16/bg29/bfff",
  "effffffbbfbfbg32/efeffbfbeg13/bbbbffbffbg30/eg10/bg41/beg11/eg38/aff7g41/7fffff7ffffff",
  "ffeffffffff7g20/bfff3g13/bg33/7g13/bfffffffff7g14/bg231/"]

/-- Packed bitset 80 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask80 : Nat := sunMask% [
  "g17/eg66/7f7g33/7g47/3g11/6g11/3g28/bg82/ebg20/3ffbffffff7ffffbg17/7g63/7g118/afeg29/7",
  "7ffffffffeg35/7g319/7g143/e7fffffffffbfbg15/777g17/6fffffffffbg24/6ag10/6g12/bg36/bfbg",
  "15/bffbfbg44/ag41/eg68/7g54/7g11/7ffff7g143/7g44/7g26/7g11/bg10/7g34/7g16/bg44/3g21/bf",
  "fffffff7g20/7ffffffffbfffffff6fffffffffbff3g20/7f7g132/beg58/bfbg18/bg15/eg19/eg83/eg1",
  "4/7f3ffffff6ffffbfffffffff7ffffff77ffffffbfeg15/3ff77bg20/7g12/77g118/7ffffffff6g14/7f",
  "ffff7g26/7fff7fffffffeg23/eff7g10/67efffffff7g14/7fffff77g41/67ff6fff7f7ff7fffffffff77",
  "g22/bfag54/efffeg11/ebg20/3g61/7g15/6fffff7f7g24/bfffffffffbg47/777g15/7fffffff7ffffff",
  "fff7g224/"]

/-- Packed bitset 81 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask81 : Nat := sunMask% [
  "g13/bfff6g32/efe6g14/ef77g14/eg33/7g35/eg17/eg45/ebg29/bg16/eg17/eg18/bg19/bb7ffffffff",
  "7bfff7g12/bbfff7g35/7g27/7g118/afeg29/73ffffffffeg20/7ffff7g29/e7g115/bf3ffffffff6bfbf",
  "2fffffffff7fffbfbffffffff7fbg15/7bfff7g23/bg11/6g10/e7g11/6g15/bfbg34/67fffb67g10/76ff",
  "fffffbfb73g126/7ffbf3g15/373g16/e6ffffffbffbfffff767eff3fffff7ff3fff6ag10/6g12/bg36/3f",
  "bfffffefffffffffbff3fbffffffeffbffffffff7g25/ag41/eg68/7g47/7g18/eg147/e7g44/eg13/7fff",
  "ffefffffffffefffffffebg10/7g73/effff7g17/7g21/bffffffff7ffff7g12/bg11/bfffffffefffffff",
  "ffbffbg20/7g111/eeg10/eefffffffbfbeg56/bfbffffffeg13/bbg10/bffbg20/eg17/bbfbfbg12/efff",
  "feg42/bbg15/3ffffff6ffff3fffffffff7fffffb77ffffff3feg15/3ff37bffffff6fff7g19/bfff7g40/",
  "3f7g17/eg15/7fffffbg25/efffffffff7ffffffff6g14/7fffff7g16/efffffffff7fff7ffff77f6ff7g2",
  "3/7g10/e7efffffff7ffff3fffffffff7ffbbf37bffffffffbg23/e767fff367ffefff7ffff7ffffffbff3",
  "f2g21/bg17/bg38/eg36/bg62/7fffff7g17/7g20/bfffbfffffffbfbg59/777fff7ffffff77fffffffffb",
  "g224/"]

/-- Packed bitset 82 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask82 : Nat := sunMask% [
  "g26/bbg35/bbbg179/bg58/ebg10/bfffffffffbfbbg17/bg11/7g17/7g42/bff3bg117/afag17/bg11/77",
  "ffffffbfefffeg11/7ffff7g18/7g242/7g18/7ffffbfffff7g11/bg29/77g11/7g10/bg120/b7g17/bfff",
  "bfffff777fffffffffbfffffff6fffffffffbfbfffffffff7g12/2bg10/3g11/bbg16/efffbbfbg12/bfbb",
  "g14/bffbbbg22/bbg20/affbg17/bffbg17/eg43/bbg23/7g24/7g29/7g160/7g16/bbffbbfbg15/bg31/7",
  "g22/7g51/bbg43/3g21/bg26/7ff7ffffffffbffbffffeg12/3g22/eff7g71/6g11/bg22/aeg10/ag10/be",
  "bg23/bg33/bfbg30/bffbag60/eg42/bffbbfffffffffeff3g29/7ffffffbfeg15/3ff7g32/bff7g119/7g",
  "23/bfffff7g26/7fff7g31/bffbg31/eg52/eg96/bg10/eg11/aag40/2g21/bg19/7g23/7g24/3g16/bg12",
  "/7g17/7g10/77g11/7g11/7g234/"]

/-- Packed bitset 83 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask83 : Nat := sunMask% [
  "g26/bbbbg33/bbbfffff7g27/bbg120/3g15/7ffbffbbbfff7f7ffffffbffbfbg15/33fffffa7ffff77fff",
  "fffbfffe3bff3ffbff33g28/bfbffffff7fff77g30/bffff77fff7g13/bfbbfbbff33g137/bg19/bfag25/",
  "3f7fff7fffff6f3fff7g456/7g15/bfbg10/eefffffffffbfag22/bffffff7fffffeffff6bfffbf3ffff3g",
  "12/bg17/bffbbbbg12/bfbbg14/bffbbbg23/bg23/bg16/bbbfbg17/effag32/efeffffffbffbg18/7g26/",
  "7g32/7ffffffff7ff7g13/e7ff7g17/bg23/bfbg15/bfag15/b3bffff3ffff777ffff6eg27/7f7g18/bfbb",
  "bbg12/bffbg20/3fff377ff7f7g12/bffbfbfff77g28/bg11/7f7g35/7g17/3fffffffffbg50/bfebg17/3",
  "ff3g22/73ff7g36/2bffbfbfffffefffffffffag19/3fffffbfffff6fffff7fffffebffbff3ffffag10/bf",
  "bg57/bfbbfffafffffefffffeg10/bffbffbag42/eg30/bg17/bfffeabffbffbffbag12/bg12/eff7febg1",
  "0/6ffffffbffffeg12/bff7ffafffff6g10/e7fffffbffffbg123/7g14/6fffffbffffffff7efffffffffe",
  "g18/77fffffffefffffffff7g13/bfffeg137/bbg11/eg11/eg16/bbg22/eag40/afbg17/bfbg15/bfffbf",
  "3fffbg13/7fffeg24/3g12/7fffbfffffff7ffff7ffffffbffffbg16/7fffffbg11/7f3ffff73ffff3g228",
  "/"]

/-- Packed bitset 84 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask84 : Nat := sunMask% [
  "g71/7g179/7g35/7fffff7g791/7g29/eg41/7g17/7g167/eg150/7g128/7g62/7ffffffff7g23/7g79/7g",
  "102/7g23/7ff7g265/eg107/6g30/eg152/7g29/7g229/eg492/"]

/-- Packed bitset 85 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask85 : Nat := sunMask% [
  "g26/bbbg34/bbbg155/3g15/7fffffbbbfff7f7ffffffbffbfbg15/3bg12/7ffffffbffff3fff3fffff3bg",
  "30/bg11/7g40/7g15/bffbffff3g157/bfag27/7g11/7g476/bg71/bffffff3g12/bg20/bbbbg12/bfbbg1",
  "4/bffbbbg23/bg40/bbg23/ag32/effffffffbffbg18/7g26/7g32/7g11/7g59/bfbg15/bfag189/bg11/7",
  "f7g53/3fffffffffbg50/bfebg17/3g25/7fff7g125/bfbg57/bg12/eg16/bffbffbag96/efffbfffffbbg",
  "12/bg89/bg123/7g29/7g29/77fffffffeg27/eg162/eg16/bbg23/ag62/bg19/bg48/bg16/bg19/bg41/b",
  "g10/bg228/"]

/-- Packed bitset 86 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask86 : Nat := sunMask% [
  "g26/bbg43/7g27/bg145/bg59/bg39/bfbg11/7g30/bg23/bfbbfbbff3g158/bg41/7g460/7g15/bfbg21/",
  "bg31/7g11/bfffbf3g17/bg20/bbfbg12/bffbg43/bg23/bg17/bffbg62/bffbg105/7g62/bg29/7g35/7f",
  "7g20/bbfbg12/bffbg29/7f7g12/bffbfbfff7g29/bg49/7g17/3fffffffffbg50/bffbg20/bg22/73ff7g",
  "103/bfffff3g15/bfbg60/bg26/bffbffbg97/efffbfffffbg13/bg15/7feg18/bg23/ag23/bffffbg123/",
  "7g29/7g62/bg208/ag131/bg89/bg228/"]

/-- Packed bitset 87 in the quad geo3r04pos x certificate. -/
noncomputable def certificateQuadGeo3R04PosXMask87 : Nat := sunMask% [
  "g71/7g149/7g29/7g35/7g17/7g1037/eg63/7g26/7g124/eg27/7f7g35/7g65/7fffff7g101/7g17/7g10",
  "7/7fff7g265/eg53/eg53/eg183/7g29/7g229/eg41/eg450/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R04PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R04PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R04PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R04PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R04PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R04PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R04PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R04PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R04PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R04PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R04PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R04PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R04PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R04PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R04PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R04PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R04PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R04PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R04PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R04PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R04PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R04PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R04PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R04PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R04PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R04PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R04PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R04PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R04PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R04PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R04PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R04PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R04PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R04PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R04PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R04PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R04PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R04PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R04PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R04PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R04PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R04PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R04PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R04PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R04PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R04PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R04PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R04PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R04PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R04PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R04PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R04PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R04PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R04PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R04PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R04PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R04PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R04PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R04PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R04PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R04PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R04PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R04PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R04PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R04PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R04PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R04PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R04PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R04PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R04PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R04PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R04PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R04PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R04PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R04PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R04PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R04PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R04PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R04PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R04PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R04PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R04PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R04PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R04PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R04PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R04PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R04PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R04PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [28276, 20137, 25288, 27246, 8150, 115849, 25469, 136949, 123584, 8191, 48291, 266578, 165411,
    118657, 59092, 51441, 198494, 184385, 198505, 48368, 150804, 51644, 25386, 204295, 277974,
    165, 47958, 76931, 74709, 95128, 217489, 39227, 26040, 192, 206550, 26021, 102376, 102565,
    70285, 153978, 79239, 25448, 31896, 138158, 224065, 198558, 231191, 166075, 39495, 8708, 673,
    258823, 275738, 25721, 240469, 92370, 198610, 70295, 93319, 25928, 206574, 207927, 130991,
    171832, 217073, 22191, 135850, 75997, 249176, 70689, 997, 38772, 60375, 151206, 39798, 47213,
    151168, 91375, 145636, 93047, 47283, 166084, 39546, 988, 22165, 70469, 223828, 96000, 70745,
    131093, 36706, 252452, 91507, 168046, 75939, 119832, 21477, 29412, 59839, 244784, 232077, 914,
    228240, 123843, 77047, 60231, 123867, 212511, 39707, 163237, 85491, 228870, 137046, 1386,
    85504, 218650, 79691, 9412, 207955, 178944, 151007, 46176, 49980, 107499, 85417, 165691,
    20914, 203288, 9951, 151055, 100592, 156840, 287157, 174732, 94503, 71685, 213638, 145565,
    61005, 230459, 61370, 168964, 154921, 76047, 28990, 136602, 110765, 271715, 213121, 70797,
    228368, 29512, 207354, 168953, 80864, 232017, 152036, 288976, 48778, 53504, 53523, 2410,
    157934, 154709, 85919, 168479, 22400, 146253, 214298, 151368, 284613, 91273, 154094, 204994,
    158148, 29529, 61950, 53471, 54417, 123888, 151507, 199181, 163812, 110831, 276508, 146907,
    271271, 231477, 120520, 169004, 29610, 172023, 151570, 232115, 269277, 30228, 116931, 230477,
    274116, 85956, 11939, 54689, 248806, 303755, 237788, 184187, 232238, 13776, 212612, 138631,
    63805, 86497, 124726, 55032, 37816, 112028, 54187, 146646, 41612, 278163, 152724, 30666,
    188403, 96219, 93560, 308513, 131271, 272211, 71777, 83445, 157735, 81991, 60581, 175415,
    22329, 204657, 257720, 165525, 248098, 271516, 166673, 204676, 60663, 151291, 216403, 11890,
    94669, 11339, 96987, 86388, 100824, 102085, 34156, 96424, 232214, 63125, 269309, 240935,
    102940, 72035, 37001, 242035, 72747, 175654, 62216, 232399, 37438, 83678, 158095, 144538,
    80959, 56007, 158425, 62591, 295607, 12560, 128475, 260784, 152535, 249909, 41062, 55458,
    63558, 94723, 4555, 29954, 120849, 13712, 5126, 4699, 228364, 167154, 60727, 248660, 60840,
    3194, 155124, 137212, 22248, 268530, 33793, 53104, 11868, 214409, 208456, 23358, 299145,
    62102, 222739, 54818, 181532, 12053, 86033, 75489, 123199, 13871, 4911, 55065, 158591, 55123,
    147035, 22595, 167321, 105182, 77573, 55236, 179128, 199268, 232444, 41747, 182293, 87026,
    232572, 56018, 112356, 274141, 123656, 242202, 186087, 116687, 79471, 179035, 103476, 242219,
    39038, 46408, 204346, 104857, 77327, 111823, 123250, 158797, 22773, 146463, 120620, 14012,
    23645, 82331, 156472, 80021, 253463, 72273, 168881, 154174, 102174, 249841, 169477, 182229,
    184541, 116713, 116735, 259645, 175592, 2937, 101028, 22902, 50323, 91752, 87180, 141707,
    123496, 4829, 39003, 119150, 80900, 93642, 117054, 13206, 107802, 111504, 83171, 101776,
    216444, 2713, 40634, 97306, 191276, 163693, 189954, 131901, 4009, 111658, 168410, 151638,
    21613, 186100, 284802, 143102, 259322, 46440, 154755, 249602, 147682, 105425, 232305, 292832,
    32573, 152689, 64008, 280499, 268773, 278188, 14125, 14133, 299275, 289117, 139203, 214670,
    186200, 254172, 221852, 94284, 304348, 312384, 105733, 225291, 82121, 73227, 75642, 175984,
    87725, 139389, 244620, 42006, 318115, 200166, 105849, 318133, 139422, 194127]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [169771, 261836, 182405, 182478, 318151, 318164, 42286, 216573, 139575, 256472, 65335, 285279,
    284379, 272586, 253885, 318180, 109723, 125452, 15184, 31007, 301802, 34582, 31033, 15222,
    272232, 235903, 238185, 310972, 191944, 65999, 200797, 189355, 5981, 209307, 164487, 88158,
    56126, 37884, 56157, 303080, 286640, 166988, 24255, 233329, 254636, 66293, 226027, 310259,
    250394, 139896, 312246, 262142, 85069, 209485, 274750, 311794, 281966, 56526, 318202, 205437,
    140182, 6621, 36277, 191109, 289350, 187028, 318221, 80086, 201151, 307519, 130117, 314849,
    148617, 318229, 233615, 166364, 187230, 223561, 318255, 196713, 245534, 177353, 283177, 92115,
    149073, 198304, 238568, 318257, 292856, 118827, 286821, 272887, 117686, 164750, 43984, 126452,
    272915, 89025, 305517, 135817, 267405, 317663, 304745, 289474, 318274, 187403, 67587, 67605,
    170842, 161186, 217364, 89156, 318292, 251122, 231621, 57075, 314965, 296699, 134129, 119421,
    302134, 201575, 305616, 238760, 309656, 315531, 226873, 314455, 308916, 318319, 215521,
    201642, 155843, 283956, 270204, 318334, 122893, 114393, 183008, 185475, 215596, 275442,
    260639, 206482, 44293, 201746, 187645, 179811, 74021, 34807, 313733, 44362, 7708, 165671,
    239747, 155914, 234106, 123353, 44472, 276561, 177693, 201932, 290062, 206299, 149532, 149556,
    195812, 308986, 305703, 49277, 311208, 161787, 234155, 177752, 114777, 283357, 260300, 316849,
    202071, 221110, 261373, 295675, 36090, 251327, 318339, 68486, 202221, 130290, 117873, 301736,
    141132, 289638, 308409, 218445, 18024, 185251, 238963, 103817, 115108, 299792, 109525, 307344,
    290628, 58297, 252602, 267758, 241516, 210500, 318353, 128825, 162234, 68866, 95594, 127469,
    68903, 318373, 282320, 165241, 298417, 293801, 178169, 162413, 180900, 279007, 318393, 127588,
    185297, 252094, 173438, 168564, 295549, 157405, 18792, 78981, 245664, 45167, 288583, 99608,
    300221, 244717, 288503, 19411, 282448, 309242, 318404, 306192, 285990, 178680, 301552, 210919,
    267935, 243823, 285798, 45442, 228788, 178696, 203000, 282518, 307453, 104089, 49403, 107353,
    81848, 178800, 268008, 318429, 272269, 234834, 79129, 25208, 171788, 298368, 203110, 297567]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [20090, 39, 25243, 94356, 58960, 25434, 69922, 20099, 140, 228164, 115814, 203147, 69949,
    230852, 207893, 154042, 129777, 20457, 184421, 203166, 51631, 70159, 28453, 51768, 150910,
    32870, 27445, 98, 214118, 36387, 8299, 82269, 36322, 25582, 38719, 118949, 39449, 228206,
    240404, 736, 121667, 45736, 142811, 203203, 33522, 218096, 47153, 20523, 203227, 82801, 59462,
    163142, 8607, 51604, 115935, 59392, 249733, 165799, 110155, 31732, 82877, 52764, 283221,
    82934, 84772, 74754, 245991, 50895, 52394, 1144, 163268, 25971, 9558, 27535, 33668, 70102,
    25816, 212069, 21651, 1896, 123797, 26109, 197208, 276679, 181592, 271488, 77809, 218206,
    203492, 33968, 76873, 231971, 294281, 47232, 116161, 75978, 54712, 13675, 198699, 71099,
    85455, 52510, 9102, 75094, 9863, 145985, 86826, 53183, 29566, 2196, 243999, 186015, 261508,
    138551, 107861, 242252, 105286, 87141, 190777, 199412, 165552, 28540, 9307, 60015, 45815,
    39675, 213357, 121685, 50031, 3096, 21367, 59593, 1368, 75198, 124225, 296494, 168900, 288997,
    60571, 228895, 60959, 158164, 194410, 244442, 116431, 61432, 40187, 2438, 266649, 1865,
    185353, 120507, 35317, 154987, 48854, 212144, 211251, 11471, 158382, 229417, 105213, 55286,
    151605, 87311, 117254, 61657, 111687, 199336, 49642, 111203, 12826, 252518, 72363, 120844,
    83944, 13730, 56094, 36561, 154775, 70895, 70754, 92529, 70903, 52881, 1551, 131126, 228312,
    20848, 91523, 60700, 156506, 3149, 108815, 151828, 205911, 142523, 77868, 60878, 232084,
    60904, 3218, 198829, 208141, 302946, 48613, 224283, 100642, 199452, 53240, 29190, 297689,
    85753, 152003, 223978, 263751, 214273, 212113, 71417, 214081, 131315, 199064, 237590, 168976,
    40164, 232032, 2456, 10176, 37299, 248288, 288797, 96166, 100333, 152182, 45914, 224559,
    318441, 123995, 163525, 103130, 240569, 138575, 23392, 277951, 105047, 119872, 26790, 224742,
    40262, 3909, 3927, 3965, 13896, 152236, 55389, 240286, 4209, 50123, 236185, 163972, 249801,
    46175, 141684, 12810, 190626, 73058, 63661, 23688, 86792, 208247, 4655, 56070, 83920, 14058,
    269339, 249717, 211415, 135389, 55732, 214528, 291893, 254122, 164113, 318448, 179466, 317090,
    290375, 250120, 291946, 137495, 179513, 244891, 156581, 200729, 160099, 268675, 160136, 15385,
    222255, 318467, 129535, 66340, 304632, 209501, 293325, 130105, 277705, 50465, 133639, 279366,
    38080, 76429, 31172, 226477, 113617, 160940, 183837, 126512, 161044, 56974, 226631, 252019,
    212769, 241489, 198326, 264689, 285234, 142141, 142148, 216759, 24803, 58227, 296393, 34874,
    115128, 178032, 34954, 81757, 115607, 120246, 47044, 45614, 216228]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [92289, 79167, 58941, 25260, 91141, 27284, 118931, 115777, 207919, 35165, 8386, 20877, 393,
    181794, 241832, 59853, 184033, 28446, 49933, 75918, 247940, 1020, 130388, 8238, 110374, 32886,
    93417, 110089, 123140, 154364, 28778, 143030, 81933, 277475, 118196, 9662, 48425, 131223,
    47758, 103196, 86990, 20427, 110141, 308130, 9847, 230822, 21077, 294006, 146108, 189315,
    34127, 83714, 211272, 147149, 208314, 118374, 97848, 190131, 139757, 315852, 269863, 299380,
    201485, 155786, 318482, 114276, 277197, 153442, 202721]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [92289, 79167, 25260, 120, 27284, 118931, 32251, 35165, 525, 20877, 48494, 85203, 49933, 108590,
    247940, 184033, 59033, 75918, 95864, 93295, 80384, 214135, 1107, 59704, 130390, 100350,
    110374, 241832, 277475, 52219, 9662, 48425, 197999, 123140, 32886, 28778, 82970, 137067,
    118196, 169504, 47758, 103196, 111466, 236791, 20427, 168068, 93417, 77383, 230822, 61239,
    294006, 245106, 29873, 48676, 83714, 4962, 208314, 13519, 118374, 4659, 302235, 139757,
    225898, 170293, 315852, 176801, 299380, 266342, 155786, 114276, 74014, 277197, 153442, 217436,
    68788, 234482, 202721]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [92289, 79167, 91141, 120, 27284, 118931, 393, 8386, 525, 108590, 59033, 49933, 277985, 181794,
    241832, 59853, 28446, 75918, 48494, 95864, 184033, 224085, 1020, 59704, 9662, 197999, 92469,
    123140, 70871, 184086, 165497, 21420, 308130, 21031, 118196, 32920, 169504, 294006, 131223,
    71841, 47758, 25941, 116237, 224114, 154364, 53130, 168068, 277475, 51460, 81961, 21077,
    107569, 61239, 151895, 230431, 110488, 198962, 146108, 166710, 55845, 23338, 29873, 217955,
    83714, 211272, 61699, 208314, 71640, 4659, 103539, 302235, 139757, 190794, 317804, 299380,
    155786, 153442, 252190, 318511, 202721, 18986]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [81882, 25277, 25260, 115777, 91141, 35165, 47136, 25513, 32251, 82769, 25543, 75918, 20877,
    247940, 85203, 222166, 151147, 130388, 28446, 197999, 93295, 110374, 32886, 131223, 59704,
    81933, 110141, 77383, 48425, 9280, 196383, 103196, 8739, 102408, 222679, 39600, 96048, 1495,
    28778, 145490, 93417, 230822, 21077, 71735, 151895, 116819, 294006, 245106, 3363, 48676,
    214494, 83714, 4962, 218568, 118374, 22935, 158842, 83383, 190131, 170293, 315852, 176801,
    266342, 201485, 174415, 68788, 234482, 75767]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [8103, 92289, 84750, 69922, 25260, 32251, 123727, 140, 35508, 69949, 51803, 207893, 81919,
    203166, 141186, 59033, 525, 59052, 70064, 94435, 36552, 49933, 36387, 198539, 20553, 20523,
    736, 108590, 197999, 214118, 91174, 33273, 118567, 36513, 204534, 49544, 304255, 197442,
    59392, 8620, 8872, 163268, 92344, 247940, 93295, 168769, 85203, 33522, 80384, 249733, 1563,
    31771, 39233, 198021, 70521, 8451, 82801, 546, 136060, 104417, 104436, 110089, 45736, 95850,
    115945, 82873, 271502, 102408, 77383, 228220, 38748, 60320, 51682, 79601, 20427, 52394,
    121685, 60421, 26392, 75094, 75118, 21456, 25816, 47982, 1107, 163322, 1199, 82970, 130390,
    9800, 1230, 52219, 185060, 128242, 70655, 31882, 71216, 168068, 21421, 283221, 20881, 84772,
    26109, 243870, 137071, 241832, 276679, 156442, 9307, 21367, 27676, 52881, 1325, 91340, 76856,
    95989, 82934, 95722, 231971, 110400, 228895, 53318, 206042, 47758, 3417, 151501, 135334,
    190777, 129195, 1551, 53128, 76945, 79278, 261616, 198945, 40025, 53329, 205009, 3324, 245106,
    214273, 61047, 2456, 204736, 71893, 61533, 10198, 96162, 23214, 80653, 11987, 158116, 139044,
    13674, 1520, 52930, 100450, 74891, 169504, 3200, 232084, 173734, 263747, 53477, 168299, 2307,
    231326, 185353, 138241, 204179, 199215, 47665, 154987, 45914, 54608, 230909, 261586, 219569,
    278028, 86308, 36953, 157950, 80888, 111466, 240146, 116630, 72117, 96506, 53922, 236791,
    40739, 107680, 51171, 62486, 224858, 219489, 97483, 124534, 112594, 152603, 138455, 12826,
    118628, 87141, 96881, 101049, 71640, 217968, 52644, 104618, 95506, 124144, 84921, 141478,
    168901, 144072, 61239, 10855, 74911, 29190, 95224, 50980, 239421, 199045, 138270, 136307,
    61072, 61442, 214081, 244449, 247993, 196938, 35317, 30244, 26768, 11418, 277951, 119872,
    184566, 86048, 184596, 13821, 4879, 297997, 188467, 234977, 166235, 146348, 55286, 96531,
    54058, 83754, 257758, 240286, 152317, 37609, 229609, 214522, 299864, 169410, 37669, 253564,
    96673, 228444, 137280, 237001, 211934, 276068, 105409, 108055, 252518, 75569, 73058, 34410,
    211415, 63009, 30705, 312419, 256676, 105628, 235122, 169723, 205213, 41969, 42023, 103638,
    216524, 250015, 200224, 310037, 159254, 98374, 250120, 164348, 200729, 160092, 46608, 139767,
    80077, 174985, 135531, 205382, 128480, 66149, 216609, 186693, 42714, 179629, 170431, 269769,
    200948, 176801, 239990, 257494, 43427, 318514, 130105, 177082, 295330, 140489, 233656, 318535,
    7001, 226477, 140548, 250929, 312311, 281010, 183837, 236413, 318556, 228630, 252019, 16615,
    243093, 189086, 283986, 307270, 74014, 313054, 222051, 136511, 153442, 27105, 243378, 141001,
    222310, 142114, 217436, 46789, 17672, 301816, 303335, 8015, 301461, 253074, 17946, 292407,
    300063, 308416, 58196, 297372, 243465, 171292, 119667, 178032, 179966, 68788, 90568, 173324,
    258552, 222876, 127474, 215941, 58511, 295521, 78886, 149989, 150125, 202721, 196231, 315755,
    222932, 312870, 156261, 115607, 74454, 251838, 268179]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [39, 58960, 228164, 115814, 25243, 35165, 59020, 203203, 58997, 129777, 154042, 184033, 51631,
    20099, 20457, 79217, 45767, 74594, 245991, 245079, 8607, 51604, 240404, 48494, 47153, 211143,
    70102, 51768, 82269, 36427, 36322, 240925, 51972, 218206, 25971, 32886, 31930, 32870, 1144,
    39600, 107486, 74696, 82206, 59462, 100403, 60015, 77809, 91490, 70974, 70845, 181592, 48425,
    75978, 40469, 224301, 2196, 107633, 228312, 9558, 219265, 165799, 60056, 52181, 141340,
    142523, 60571, 205052, 198109, 1865, 249631, 23218, 103130, 212144, 41291, 96489, 23481, 4209,
    13519, 62852, 46175, 120844, 83920, 50895, 213357, 50031, 70895, 145371, 92529, 59714, 145457,
    131126, 52424, 52764, 36681, 294281, 296494, 288997, 4808, 3218, 198829, 194410, 61323,
    244442, 243999, 266649, 146164, 10668, 40237, 123995, 108616, 118731, 130437, 172484, 97101,
    75533, 3788, 92604, 230712, 193476, 224742, 3927, 3965, 229417, 152236, 175534, 13434, 61657,
    208314, 105301, 208235, 111203, 190626, 63661, 138851, 4659, 56070, 12938, 269339, 135389,
    32124, 164113, 184159, 14772, 160099, 225898, 56165, 15385, 66239, 170293, 129535, 66340,
    191049, 299380, 279366, 76429, 143396, 243106, 157238, 285234, 234314, 162155, 234470, 318573,
    81757, 318578]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [39, 8121, 25300, 25243, 59020, 355, 20221, 154042, 58997, 20099, 141167, 8253, 51857, 82821,
    211142, 33549, 36322, 272310, 254, 70328, 48494, 283519, 36427, 25594, 240404, 120013, 8918,
    207908, 82923, 74696, 313, 59066, 45749, 75850, 393, 169548, 82206, 109821, 85230, 100403,
    21526, 91490, 166601, 32886, 70845, 52312, 47763, 119017, 212588, 142266, 13180, 1598, 129317,
    163250, 168732, 51468, 84896, 36533, 52181, 59845, 141296, 77427, 116819, 168101, 13032,
    61406, 146164, 119006, 30207, 129935, 71997, 199796, 142701, 217711, 169365, 3788, 23481,
    86602, 5158, 135381, 145371, 47328, 145406, 8981, 102824, 173697, 48425, 269246, 249269,
    142523, 151888, 54271, 61323, 61071, 257581, 266649, 198109, 60646, 23218, 123995, 169563,
    294570, 118745, 13191, 128355, 55964, 193476, 158604, 82304, 229417, 152236, 147581, 208308,
    26912, 26928, 244782, 13519, 286279, 30595, 37136, 300528, 269450, 181095, 141815, 259328,
    239570, 222469, 147903, 23918, 284745, 56165, 170293, 66340, 230557, 318600, 307132, 16604,
    243106, 226971, 137113, 307554, 234314, 255790, 18073, 179972, 74218, 202490, 313665, 313685,
    106903, 90796]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [39, 8121, 79167, 228164, 58960, 203203, 154042, 58997, 184033, 8253, 45767, 74594, 206321,
    79217, 118949, 51604, 115880, 211143, 272310, 109821, 59066, 8607, 245991, 48494, 245079,
    36427, 218206, 207908, 8918, 166601, 36322, 70159, 82269, 85230, 91490, 70845, 138188, 75978,
    82206, 203188, 120013, 59462, 213357, 25941, 77809, 31930, 52312, 168732, 36681, 74761, 2196,
    1865, 13180, 100403, 60015, 50031, 1144, 1484, 52424, 91474, 1598, 70974, 219265, 51460,
    118196, 36533, 32920, 59845, 168101, 198109, 249631, 53636, 107633, 23218, 199796, 142701,
    96491, 23481, 29873, 3980, 120844, 33549, 393, 50895, 3096, 92529, 59714, 102824, 21157, 9558,
    129317, 165799, 163250, 181592, 52181, 109565, 269246, 142523, 288997, 137197, 131380, 60926,
    4808, 198829, 302944, 116818, 61323, 244442, 116872, 251893, 118998, 212588, 60646, 123995,
    118731, 180290, 75533, 3788, 158330, 193476, 3927, 158604, 229417, 152236, 229435, 224804,
    179301, 131936, 225037, 208308, 13519, 190626, 62980, 300528, 181095, 174046, 269492, 147903,
    14772, 109687, 23918, 66074, 225892, 56165, 170295, 66340, 42736, 279366, 92129, 143396,
    144032, 285234, 234314, 179972, 74218, 202490, 183174, 318573]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [58960, 35165, 20221, 27267, 25243, 20099, 141167, 27445, 8496, 45767, 74594, 82769, 32684,
    80367, 20457, 8253, 75850, 39600, 32870, 207908, 33549, 25594, 20400, 70330, 94172, 277671,
    211143, 228206, 240404, 70102, 82269, 82821, 80279, 47232, 45749, 51972, 8918, 245079, 70974,
    21175, 92830, 169548, 8749, 35604, 120013, 283519, 50031, 25971, 96018, 48425, 94609, 74696,
    115935, 121667, 59462, 163142, 32886, 60056, 221598, 80557, 3518, 13180, 40339, 70903, 21526,
    110374, 20848, 102588, 84896, 145439, 141340, 185746, 142523, 116819, 36757, 194410, 53356,
    168101, 13032, 85865, 243999, 208079, 146164, 40237, 103130, 118731, 71997, 169365, 3788,
    92604, 96489, 175534, 62852, 41822, 12938, 135389, 39667, 9667, 1057, 59890, 300551, 296494,
    198829, 10318, 10891, 10960, 83510, 244442, 205052, 280330, 142902, 198109, 51472, 10668,
    212588, 107790, 97101, 13191, 184853, 119065, 128355, 193476, 158604, 61657, 79455, 26912,
    147650, 104867, 81160, 305076, 253399, 118374, 190626, 2981, 56070, 3063, 32124, 300528,
    239570, 147903, 160099, 88119, 225898, 37912, 170293, 6455, 318619, 164689, 226451, 315879,
    288856, 143396, 270047, 318638, 161270, 16604, 16652, 226971, 293618, 127180, 202490, 293781,
    288097, 318578]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [39, 79167, 8121, 92289, 84750, 58960, 20099, 123727, 69922, 140, 228164, 207899, 211143, 8253,
    230852, 154042, 184421, 27284, 59033, 203166, 69949, 51768, 109821, 70159, 184033, 74594,
    82206, 79217, 525, 49933, 214118, 393, 82269, 51661, 189804, 36322, 197999, 70102, 94435,
    36432, 118949, 31732, 91174, 52110, 203188, 203203, 181792, 80384, 8607, 51604, 95864, 31771,
    59392, 58997, 45767, 39233, 249733, 163268, 48494, 277985, 82801, 247940, 240925, 546, 92469,
    1107, 50895, 59704, 1199, 52764, 20523, 25816, 8451, 110062, 70845, 165799, 241832, 104511,
    52181, 9662, 49544, 92344, 52394, 77809, 102824, 39553, 91490, 166601, 31930, 181592, 59845,
    59462, 100403, 245991, 218206, 283221, 21031, 151114, 51460, 294281, 32920, 59310, 91340,
    228312, 52424, 85455, 197208, 1144, 154364, 52881, 59714, 1325, 71218, 9183, 20832, 168068,
    168769, 82934, 84772, 27535, 80444, 277475, 107486, 156442, 75978, 224301, 1865, 248288,
    107633, 11471, 111203, 31882, 60015, 213357, 25941, 3096, 21367, 59593, 1563, 20848, 76873,
    231971, 118196, 169504, 296494, 198945, 224421, 194410, 245106, 244442, 169237, 116872, 48625,
    206777, 135330, 198109, 2456, 185353, 249631, 10176, 131444, 157672, 288711, 80653, 23338,
    11995, 41291, 93648, 180290, 3728, 297997, 163903, 96491, 105140, 23481, 193476, 3927, 29873,
    229417, 152236, 3980, 55286, 236959, 96531, 179301, 61699, 4209, 242252, 13519, 208235, 62852,
    87141, 96881, 120844, 62980, 269339, 60109, 77368, 9307, 39675, 121685, 50031, 29430, 145371,
    92529, 27676, 31913, 1551, 53128, 70974, 76856, 9558, 219265, 124144, 269246, 124225, 151828,
    283525, 107569, 142523, 288997, 131380, 151249, 4808, 74911, 208141, 230431, 146041, 80855,
    198087, 214273, 61323, 47758, 2196, 257581, 199064, 27815, 104580, 101766, 23140, 224341,
    116923, 261586, 123995, 108616, 86309, 138575, 23392, 254092, 34136, 277951, 240146, 86048,
    41299, 54932, 185902, 75533, 3778, 3809, 234977, 72117, 55964, 2721, 108952, 261653, 152249,
    158630, 107680, 61657, 50123, 117325, 206666, 138746, 208314, 46175, 12826, 252518, 190626,
    73058, 83944, 249717, 283112, 139301, 184159, 41969, 216524, 269492, 293079, 14772, 302235,
    102235, 272254, 139757, 15286, 56165, 200821, 128480, 222255, 66340, 317804, 239990, 318641,
    229898, 277705, 113379, 254815, 295330, 279366, 143396, 183837, 57013, 228630, 252019, 264590,
    135723, 153442, 245005, 81618, 285234, 142114, 217436, 255710, 258534, 318665, 234314, 58227,
    212831, 252190, 214071, 298265, 258552, 58402, 318511, 115311, 202721, 305936]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [20090, 51551, 20457, 150910, 28453, 81941, 45736, 203147, 51631, 36387, 94356, 1020, 308130,
    28540, 224085, 123140, 1484, 21420, 9102, 205903, 8386, 70424, 142811, 110155, 138188, 124898,
    192725, 27690, 21157, 1598, 145658, 26109, 9863, 81961, 145985, 235716, 60959, 53240, 85949,
    138551, 54712, 107861, 13675, 145174, 115880, 218096, 1043, 70871, 184086, 39902, 165497,
    231949, 302946, 291299, 110488, 228895, 110903, 82288, 166710, 23228, 48854, 211251, 199078,
    224742, 40262, 46326, 83714, 54058, 141684, 190777, 63661, 138859, 103539, 225089, 269451,
    15385, 304632, 209786, 155786, 76429, 126512, 218407, 318678, 297372, 115128, 34954, 81757,
    120248, 251864]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [35508, 231873, 20457, 32251, 59052, 81919, 115880, 36387, 79298, 1012, 70064, 165497, 21421,
    51803, 59066, 33273, 20427, 82873, 224085, 168732, 138188, 36533, 145999, 115945, 39902,
    116793, 1484, 1598, 26109, 276679, 1230, 235716, 110488, 52985, 53477, 61533, 110946, 85949,
    111466, 214485, 214467, 105301, 13674, 190777, 206321, 70871, 184086, 224114, 70917, 85532,
    21157, 102833, 20881, 230698, 95904, 109565, 302944, 189049, 291299, 116818, 156881, 214081,
    82288, 212588, 54608, 199796, 142701, 119872, 116630, 158330, 156799, 40682, 107861, 54058,
    163972, 103539, 225089, 164113, 269450, 235122, 181095, 174046, 241453, 314396, 250120,
    244891, 164348, 23918, 225892, 92129, 7001, 142150, 74218, 202490, 215941, 18986, 120248]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [20090, 51551, 231873, 32251, 150910, 81941, 35553, 94356, 51631, 115880, 224085, 1012, 21420,
    213065, 95974, 100257, 123140, 1484, 308130, 205903, 138188, 82236, 59066, 147018, 130885,
    206321, 217095, 192725, 21157, 1598, 52670, 145658, 168732, 145985, 235716, 110488, 146738,
    60959, 110946, 85949, 230911, 124898, 111466, 214467, 83714, 87342, 13675, 1043, 70871,
    184086, 39902, 71099, 27690, 102833, 60269, 231949, 81961, 302944, 291303, 116818, 53477,
    181687, 232048, 82288, 166710, 276317, 219569, 199078, 144686, 240439, 46326, 40682, 214485,
    244767, 54058, 36005, 22668, 63661, 138851, 103539, 225089, 269450, 225892, 92129, 7003,
    134215, 287951, 318691, 17705, 228752, 318715, 296011, 81757, 120248, 251864, 20003]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [25243, 94356, 120, 231873, 20457, 150910, 51631, 59052, 28453, 36387, 32870, 45736, 123140,
    9102, 110155, 130390, 51803, 95813, 198539, 240404, 203227, 736, 218096, 28540, 276679, 52219,
    145985, 464, 1598, 26109, 36681, 60959, 53240, 52985, 40469, 61533, 138551, 111466, 119872,
    105213, 54058, 13675, 20427, 115945, 85532, 20881, 230698, 181886, 95722, 9863, 84921, 3218,
    198829, 302944, 110488, 228895, 53477, 37299, 23218, 45914, 211251, 265393, 116630, 228977,
    230712, 156799, 224742, 158382, 40262, 46326, 107861, 151605, 214467, 13434, 105286, 199336,
    105301, 141684, 190777, 63661, 138851, 164113, 235122, 181095, 250120, 244891, 15385, 304632,
    209786, 155786, 76429, 31172, 126512, 114276, 243093, 297372, 90568, 127474, 18986, 81757]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 25277, 25243, 35165, 25434, 20099, 69922, 32251, 25260, 211143, 120, 69995, 230852, 207893,
    20457, 203166, 141186, 150910, 47153, 32870, 74594, 94435, 25543, 198539, 25582, 79301, 82769,
    214118, 36387, 27445, 45749, 45767, 197999, 70102, 75918, 240404, 20400, 82795, 91174, 121667,
    45736, 247940, 93295, 144165, 80384, 197442, 240925, 59462, 142811, 218171, 218096, 39600,
    25816, 8739, 163142, 214135, 249733, 59704, 51604, 82801, 85203, 145457, 20427, 51972, 33522,
    181817, 50895, 52394, 163322, 71216, 52764, 1563, 115935, 212069, 1107, 32886, 79601, 95850,
    59392, 271488, 25971, 118256, 9863, 145439, 205980, 145174, 228206, 60015, 50031, 52424,
    181886, 81933, 95722, 60056, 137067, 276679, 75094, 257326, 219242, 28918, 257651, 294281,
    47232, 221598, 32439, 70903, 110374, 20848, 26109, 145490, 93417, 230822, 116161, 48425,
    86826, 116819, 94609, 244442, 204736, 141566, 83383, 1144, 71099, 1896, 9102, 1495, 20881,
    77383, 21077, 228895, 158164, 196383, 205009, 305204, 208079, 3510, 51472, 71893, 54605,
    138551, 219663, 158247, 184566, 184596, 208527, 86481, 92604, 37483, 96489, 199338, 119278,
    11628, 83920, 131544, 135389, 39675, 70895, 47727, 52471, 102408, 1551, 1325, 185062, 141340,
    75198, 300551, 142523, 169504, 296494, 60571, 194158, 10891, 224283, 52985, 3324, 245106,
    204167, 199045, 205052, 74781, 74950, 280334, 2381, 29021, 186015, 266649, 166655, 237602,
    10668, 40210, 40237, 100573, 103130, 103196, 34127, 111466, 97101, 119872, 91471, 184853,
    116632, 188467, 53922, 107861, 256061, 4962, 257758, 62470, 122132, 61657, 184202, 26904,
    4278, 146428, 218568, 141684, 138859, 208247, 71640, 224711, 52881, 156506, 288997, 4808,
    84930, 221662, 198829, 197044, 269292, 194410, 83510, 263747, 214275, 239421, 136307, 61432,
    145800, 136098, 214194, 168976, 2438, 232032, 146164, 72669, 248288, 29659, 100792, 138575,
    165760, 172511, 129427, 175469, 185902, 248364, 112312, 26790, 224742, 158382, 3927, 232418,
    3965, 48676, 151605, 55389, 13434, 23561, 152317, 62486, 218133, 236185, 63442, 163972,
    299864, 208235, 118374, 2981, 124861, 55732, 97775, 318731, 244077, 125129, 237127, 64366,
    169723, 41969, 73296, 186331, 290375, 250120, 291946, 65158, 194628, 192951, 65320, 157098,
    258936, 106510, 225898, 250320, 205382, 300712, 222255, 66239, 170293, 129535, 75673, 135542,
    6041, 179629, 176801, 318737, 265801, 56774, 315879, 174415, 89010, 183837, 161044, 56974,
    226631, 318638, 244171, 16652, 67741, 262458, 121873, 299442, 311850, 209963, 140791, 149313,
    74014, 140913, 277197, 304805, 195656, 198326, 187695, 27105, 315121, 127170, 142141, 217436,
    17672, 301816, 318766, 301461, 68521, 293697, 44874, 243514, 18259, 68788, 258552, 165206,
    239017, 183250, 304178, 291512, 318573, 81735, 81759, 47044, 318578]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [81882, 228149, 203147, 58941, 53, 165454, 27290, 51768, 70159, 184421, 47136, 38719, 20877,
    91141, 95813, 70454, 33508, 69949, 203203, 25513, 118949, 70064, 98, 272305, 174831, 193968,
    59593, 82934, 8551, 95139, 104417, 283221, 110141, 165799, 168803, 145985, 47630, 269120,
    10349, 154738, 152182, 245991, 70754, 77809, 21367, 144452, 151147, 74854, 21293, 74754,
    75978, 9280, 74891, 22232, 168900, 72544, 294006, 53356, 10176, 224559, 35987, 54712, 23400,
    104979, 163885, 29798, 212542, 212649, 122466, 86990, 219691, 124444, 249801, 252518, 22935,
    4655, 56070, 290587, 279366, 280343, 259277, 99289, 58511, 318768, 115607]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [8103, 58941, 53, 140, 27290, 70330, 69949, 91141, 203203, 59033, 51803, 272305, 20523, 59052,
    70454, 75831, 25594, 25513, 35604, 546, 70064, 174831, 1368, 82934, 33549, 102337, 168803,
    108590, 47630, 102588, 110089, 110330, 261616, 85865, 72117, 118567, 121685, 71038, 93431,
    40000, 53356, 206042, 61047, 77233, 240146, 169365, 276538, 121829, 12818, 252518, 3063,
    27676, 59647, 21293, 28778, 92419, 231971, 74891, 168901, 83468, 189054, 206738, 222386,
    53477, 10198, 54608, 123435, 35987, 97077, 107790, 29798, 107680, 120757, 79455, 249801,
    214522, 26912, 251936, 219796, 318793, 222469, 293079, 190016, 94880, 318619, 161232, 16615,
    278605, 220875, 153442, 226971, 308376, 251347, 229059, 215941, 58511, 184277, 78886, 288097,
    202721, 18977, 115607]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [84750, 8103, 92289, 58960, 53, 115814, 140, 69949, 203203, 154042, 59033, 95813, 51803, 51768,
    70159, 70454, 49933, 59052, 38719, 20523, 1368, 108590, 76145, 121685, 168769, 82269, 245991,
    77809, 92529, 151147, 203492, 70974, 84772, 165799, 110089, 224301, 92344, 39233, 283221,
    82934, 82970, 241832, 168900, 61239, 2196, 1865, 185353, 212144, 72117, 252518, 56070, 49544,
    104417, 70754, 21367, 27676, 59593, 76856, 28778, 219265, 231971, 75978, 302946, 95224, 47758,
    2456, 55906, 240146, 265393, 72075, 107680, 240286, 249801, 214522, 62625, 46175, 111203,
    12810, 12826, 4655, 211415, 184159, 318815, 293079, 66340, 259900, 295330, 279366, 252019,
    262501, 153442, 266009, 285234, 130259, 24803, 318102, 162155, 215941, 78886, 202721, 115607]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [81882, 228149, 8103, 203147, 58941, 53, 27290, 91141, 231907, 70454, 203203, 51153, 115862,
    70264, 95813, 70330, 25594, 25513, 35604, 69941, 118949, 70064, 33508, 70001, 272305, 20608,
    174831, 102337, 151147, 71038, 168803, 8551, 245991, 59647, 204123, 165799, 163393, 163157,
    70754, 21367, 74854, 47630, 59593, 85353, 21293, 110141, 74754, 74891, 261616, 22232, 77858,
    40000, 294006, 144616, 223917, 53356, 204179, 180931, 154738, 224559, 123435, 35987, 230940,
    23400, 104979, 97077, 55906, 169365, 105072, 219404, 86990, 276538, 219691, 4155, 124444,
    79455, 214522, 152654, 238115, 259900, 280343, 299566, 102261, 58511, 184277, 297486, 288097]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [41, 25300, 20097, 20139, 32234, 20221, 71, 69949, 36322, 123726, 8191, 145123, 129777, 74696,
    82188, 98, 70131, 211142, 25404, 27290, 79181, 20400, 51441, 143019, 59066, 184940, 51884,
    20427, 25449, 272310, 25594, 76731, 198533, 70285, 153978, 75850, 525, 393, 8425, 480, 224065,
    70328, 59225, 168658, 85275, 85230, 120013, 204556, 70392, 8620, 145271, 142177, 38757, 25929,
    150920, 8648, 222345, 116027, 115991, 283519, 1512, 121685, 70797, 145406, 33968, 243903,
    75047, 20850, 21339, 217667, 102607, 92528, 208103, 59704, 59714, 26350, 198681, 166527,
    82923, 54246, 26364, 142223, 313930, 203400, 39836, 104500, 79362, 217146, 8981, 230689,
    131011, 52312, 60087, 21029, 60254, 189010, 84896, 60350, 52162, 287157, 104603, 123785,
    20914, 165469, 47213, 33289, 1416, 93043, 71093, 204616, 52511, 168068, 70469, 157614, 185062,
    155082, 70899, 21430, 26109, 36679, 51468, 173697, 94503, 47328, 70674, 22949, 978, 21421,
    28947, 1435, 82424, 285292, 228895, 231326, 236576, 232055, 271267, 120466, 156781, 11295,
    120295, 91392, 142527, 151245, 207175, 144072, 38944, 36757, 196383, 146066, 116397, 147475,
    3358, 280459, 223508, 206042, 13032, 11769, 138270, 229090, 203582, 278116, 71885, 80605,
    169548, 204736, 22387, 198833, 219455, 146216, 53093, 288703, 53104, 219569, 222421, 13080,
    186035, 72188, 72892, 21987, 197113, 26912, 26928, 244782, 286279, 80567, 154372, 269246,
    236108, 60736, 22217, 10295, 151862, 96302, 146725, 151399, 171958, 198945, 10318, 93099,
    52947, 276483, 236121, 265544, 11716, 232103, 206738, 135953, 146108, 2267, 79893, 296859,
    165521, 135982, 224314, 163808, 39940, 2456, 230993, 47665, 284268, 121490, 239383, 184173,
    23309, 11868, 216403, 26741, 129931, 71997, 96974, 172443, 13123, 63119, 26768, 100669, 29704,
    142701, 218118, 217711, 118745, 108636, 307465, 55913, 13191, 169345, 124326, 13800, 53826,
    62192, 37483, 86602, 80958, 40682, 80763, 224823, 240286, 21968, 274233, 77709, 4294, 39038,
    222449, 12826, 194394, 56062, 54191, 146647, 83944, 5126, 139072, 84921, 156506, 61211, 32484,
    72460, 35680, 235703, 166148, 131271, 61220, 95639, 93447, 199167, 61323, 136247, 142910,
    155231, 11213, 112093, 268553, 157950, 62098, 172060, 105014, 194061, 194458, 172503, 129426,
    13167, 167229, 194296, 54840, 13172, 120556, 232399, 55021, 211391, 263791, 4924, 207138,
    78084, 63833, 80912, 232444, 143827, 182293, 194094, 109466, 232572, 83194, 48992, 122156,
    225040, 50105, 22012, 97389, 295219, 34336, 81094, 124775, 182208, 33922, 281632, 236983,
    304319, 141439, 211981, 78276, 62959, 37760, 87176, 55664, 13748, 158845, 77183, 224501,
    181992, 26011, 13790, 119872, 156799, 12249, 80982, 4035, 56009, 4136, 158654, 104247, 206654,
    236613, 23600, 146590, 182337, 300475, 290333, 318819, 291893, 132186, 299275, 290361, 219786,
    254172, 219796, 236826, 307864, 169723, 142399, 318842, 318852, 222471, 318865, 209024, 65151,
    14792, 214897, 318893, 308591, 292915, 300294, 242513, 143286, 286630, 283642, 289219, 94810,
    125433, 144777, 318909, 34578, 31015, 179558, 148437, 299681, 296153, 197550, 318917, 160271,
    318467, 211448, 229135, 88294, 318932, 73592, 267092, 220218, 230549, 261181, 252476, 174299,
    274673, 274698, 238291, 170470, 76386, 82561, 266445, 233452, 186928, 56546, 318202, 303954,
    56668, 140182, 238342, 276888, 113243, 6621, 318600, 318956, 295734, 126023, 148520, 206458,
    177088, 294192, 209619, 179670, 15929, 130528]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [193776, 148630, 233577, 279211, 31152, 28111, 56801, 113522, 238568, 276972, 38101, 7129,
    217354, 164760, 284432, 283810, 160948, 209836, 260849, 318969, 240781, 307091, 170788,
    292215, 281533, 268391, 195422, 255079, 226718, 247133, 231615, 236857, 262443, 296699,
    119942, 270140, 117737, 236749, 16771, 305616, 161343, 279820, 309656, 130200, 218894, 313000,
    226854, 263327, 226922, 318978, 275379, 285661, 315064, 281196, 195656, 308954, 198326,
    153442, 255345, 287987, 264666, 17168, 234081, 302488, 17228, 204003, 180536, 180732, 273211,
    161900, 50627, 251332, 157365, 318997, 295081, 114931, 114947, 202203, 17832, 262682, 318663,
    58184, 281272, 98961, 58196, 288271, 196762, 255790, 99019, 101278, 58253, 278866, 294811,
    38409, 58262, 300131, 319012, 318357, 251469, 296426, 259472, 68866, 162307, 315177, 231140,
    298417, 217887, 18563, 249476, 127526, 297589, 285248, 193649, 313665, 255820, 213436, 50673,
    181661, 288097, 197184, 309761, 38615, 69300, 310375, 307387, 123536, 205842, 48261, 313219,
    19278, 222143, 288150, 99764, 227759, 162720, 27215, 202866, 81823, 230238, 276624, 319039,
    252439, 128900, 31605, 153896, 39135, 268175, 268481, 99970, 289847, 251838, 297548, 120248,
    150676, 228110, 92264, 217927]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [25260, 8103, 92289, 240046, 69922, 84750, 58997, 8150, 207893, 32251, 136949, 81919, 51803,
    204295, 8253, 355, 95128, 109821, 70064, 48291, 20523, 59052, 49933, 8451, 25412, 59143,
    33273, 92344, 20553, 59392, 79601, 736, 82801, 275738, 85203, 45736, 39233, 59361, 207908,
    95850, 546, 145254, 79209, 217968, 197468, 76803, 212310, 8316, 118567, 27567, 20832, 1520,
    168732, 80384, 999, 52930, 95989, 231956, 79278, 8918, 9307, 224114, 21526, 76136, 52644,
    129317, 914, 228242, 241340, 52181, 229484, 91330, 107499, 168769, 145658, 166601, 20881,
    60044, 84772, 38748, 36533, 172023, 9242, 213640, 1325, 82934, 196343, 144603, 29512, 194413,
    257581, 207406, 151507, 157845, 53073, 53607, 40571, 253477, 10240, 158591, 166098, 47807,
    77695, 21157, 271202, 258766, 261616, 85683, 137212, 204476, 21809, 53356, 55770, 154987,
    146253, 54608, 80653, 278028, 36953, 80888, 208469, 266666, 37001, 109598, 29367, 297987,
    294992, 96506, 146348, 208193, 229609, 4248, 242219, 295607, 175366, 37125, 37816, 4697,
    47283, 60727, 74891, 168901, 157723, 81991, 242100, 151885, 268530, 212099, 53318, 3324,
    29529, 50980, 239417, 53471, 2307, 10145, 199476, 96951, 169563, 112133, 208183, 230895,
    229350, 80900, 181006, 303755, 135452, 117120, 116630, 175654, 111512, 123199, 2632, 3792,
    3836, 55036, 131879, 155038, 41394, 261650, 111612, 259084, 147095, 229435, 194324, 50269,
    37609, 236164, 116711, 2937, 83887, 49847, 73058, 37788, 46504, 71640, 168192, 84015, 298492,
    312419, 175892, 14161, 235122, 181095, 237936, 73227, 218777, 73248, 287140, 105849, 103638,
    286095, 282622, 147903, 272523, 314006, 139531, 81374, 153065, 129510, 15441, 66149, 286640,
    315828, 170295, 228519, 312902, 135994, 170431, 240348, 240511, 84405, 56638, 56693, 125986,
    295942, 193089, 240964, 136465, 270047, 89132, 236413, 252019, 270269, 275442, 24684, 114621,
    266009, 136732, 301639, 307554, 308416, 104357, 90407, 299491, 171292, 188009, 262742, 290630,
    252602, 179972, 202490, 213807, 229059, 68914, 58511, 127617, 156126, 247692, 300213, 299629,
    234639]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [25243, 115849, 35127, 49451, 140, 49457, 31882, 141167, 266588, 204096, 266, 214118, 59092,
    45749, 48494, 197999, 102571, 79298, 49544, 165, 22191, 35604, 222358, 151013, 39227, 247940,
    39600, 70847, 207321, 70407, 185598, 94435, 198610, 9667, 244784, 1598, 269134, 174732,
    110400, 54598, 22512, 11392, 74709, 60375, 22159, 232077, 71216, 181847, 71893, 154731, 11890,
    54750, 277951, 184566, 166235, 62551, 54196, 1107, 163322, 9229, 27405, 52881, 102824, 8956,
    151206, 165799, 145439, 83445, 54271, 110483, 80864, 230985, 214273, 71133, 30207, 10161,
    212588, 278066, 35317, 116178, 172365, 248806, 63133, 240146, 128355, 199268, 194306, 147581,
    208308, 46487, 22902, 29978, 37136, 2952, 41808, 221874, 259328, 318119, 91990, 318742,
    279722, 289350, 192257, 215596, 319055, 27105, 271654, 300063, 273236, 68788, 19069]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [8, 228158, 8162, 20189, 49818, 219, 141167, 25800, 8360, 266, 204096, 8394, 25471, 115880,
    52136, 36387, 32283, 35604, 171806, 70230, 74790, 51785, 49544, 8682, 52022, 39303, 110400,
    29082, 28500, 145385, 102588, 21021, 874, 222695, 107459, 70088, 245078, 8956, 28620, 31942,
    36189, 145439, 94487, 131329, 11392, 63133, 147165, 193511, 144548, 77340, 8216, 203187,
    76931, 70407, 9172, 123104, 92417, 203416, 223403, 3200, 205782, 110483, 221676, 3455, 214204,
    151559, 86328, 103121, 212603, 11379, 54750, 111429, 124901, 34156, 230273, 157979, 3686,
    249384, 128355, 53999, 107884, 51014, 208308, 121825, 37136, 107749, 54204, 235104, 225130,
    87408, 125063, 299338, 316088, 139552, 300656, 160228, 139987, 317138, 42951, 145058, 318619,
    229922, 113898, 67660, 251138, 171160]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [69872, 20189, 35129, 25800, 25778, 31882, 74586, 79298, 204096, 75893, 266588, 197999, 92331,
    154042, 8360, 49544, 102571, 28500, 48494, 25471, 115880, 29082, 94435, 39227, 39495, 70230,
    244784, 207321, 269134, 76931, 118522, 247940, 52022, 9558, 28487, 222360, 9667, 212525, 1598,
    11392, 95480, 8682, 110369, 102824, 22191, 36189, 204585, 208036, 120029, 54598, 103121,
    22512, 54750, 111429, 184566, 119065, 78223, 131742, 77340, 52136, 245078, 1107, 9229, 50899,
    27405, 52881, 39553, 116793, 102833, 38871, 91490, 154805, 31942, 96219, 208117, 104573,
    205782, 172207, 10349, 151956, 146088, 116847, 214273, 154731, 30207, 100527, 166559, 29637,
    212603, 248804, 143623, 124901, 40304, 51014, 208308, 147165, 167358, 97421, 72962, 83803,
    13519, 107749, 125063, 65231, 319065, 300656, 160228, 285481, 94920, 148543, 195118, 160886,
    183892, 67660, 27105, 68506, 304860, 300063, 282272, 58357, 192411, 173334, 19069, 99715,
    135056, 284184]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [35093, 25243, 79156, 20189, 115821, 141167, 115777, 49457, 25800, 33420, 190698, 75893, 36387,
    198418, 8360, 70001, 165, 197999, 45749, 35604, 247940, 76693, 51785, 115862, 214118, 94435,
    8749, 245078, 145385, 70407, 28500, 59535, 92487, 28620, 32886, 70847, 102588, 181847, 54598,
    95480, 198505, 163322, 60375, 8956, 92419, 110400, 229300, 190608, 214204, 190603, 184566,
    12105, 29798, 147165, 29082, 70090, 1107, 27405, 70670, 222695, 145439, 70497, 203416, 205782,
    29021, 151559, 248594, 100513, 29637, 278066, 86328, 54750, 230273, 63133, 172522, 105072,
    119065, 72101, 53884, 97347, 135461, 147125, 62551, 37136, 63678, 12953, 225130, 125063,
    299338, 91990, 27105, 144048, 121963, 127313, 316272, 221235, 90771, 18953, 319074, 19069,
    19368]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [8, 8131, 27256, 49903, 228158, 8103, 92289, 79156, 115821, 49818, 20189, 8162, 59003, 166039,
    25800, 219, 27267, 20553, 25471, 115880, 203187, 25359, 212487, 107459, 8394, 20538, 79194,
    31689, 8451, 76931, 219218, 51576, 20775, 266, 35604, 77119, 32283, 95864, 74790, 129813,
    235685, 207908, 21526, 8216, 32762, 277985, 28487, 70088, 245078, 224114, 206510, 129317,
    241243, 196343, 222695, 145439, 8288, 8316, 36387, 198632, 914, 136590, 951, 975, 53523,
    52136, 370, 50899, 109996, 203356, 28620, 31942, 83496, 137836, 151559, 92344, 110283, 151055,
    1389, 145385, 1278, 52717, 1325, 100427, 9172, 21157, 25751, 95969, 166601, 258766, 102853,
    91232, 10373, 194413, 2336, 40099, 131329, 2404, 27814, 212603, 22575, 62470, 40298, 62889,
    245972, 60109, 9242, 70656, 76136, 84839, 939, 165823, 40395, 224523, 223403, 205782, 100509,
    198969, 21809, 11008, 2307, 23069, 124262, 103121, 96951, 169563, 11379, 54750, 97050, 105001,
    124901, 157979, 266666, 111504, 2632, 111530, 199253, 53985, 302784, 146348, 166098, 27873,
    30502, 203600, 37572, 41771, 208193, 107884, 13345, 138705, 39013, 199119, 105264, 50269,
    129396, 147165, 193511, 152421, 144548, 295607, 175366, 77340, 29946, 12813, 274267, 169158,
    4697, 167363, 235760, 125015, 87408, 125063, 158979, 103609, 236675, 148095, 174253, 200821,
    242631, 88234, 160228, 229012, 170295, 240348, 212327, 254730, 125986, 195000, 66849, 140326,
    161073, 288651, 89096, 16763, 296583, 136039, 117845, 171160]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [69922, 8150, 8253, 25260, 81919, 33273, 207893, 8918, 21021, 198757, 51785, 229192, 110483,
    128326, 144200, 8360, 9229, 27405, 47283, 168769, 102588, 110400, 168732, 229300, 144603,
    3200, 53356, 53471, 278028, 111119, 167358, 242219, 37136, 37816, 235104, 289278, 229689,
    240892, 277726, 278748, 266009]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [38696, 25489, 454, 70015, 20366, 32749, 247941, 229192, 157556, 21144, 85545, 32318, 26038,
    118226, 21021, 228268, 36128, 25892, 30097, 8360, 71195, 9229, 22148, 145531, 35895, 48521,
    110400, 229300, 141463, 3200, 110483, 23008, 116847, 110665, 144200, 11348, 116542, 199543,
    199554, 29836, 208292, 290749, 111119, 2854, 37136, 311702, 317527, 316591, 170154, 289278,
    319088, 192287, 123311, 189533, 238760, 278748, 313627, 27105, 266009, 268955]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [84750, 25489, 454, 8253, 192620, 51803, 81919, 39202, 20366, 247941, 229192, 85545, 26038,
    8918, 110369, 21021, 36128, 128326, 8360, 9229, 47283, 28723, 118226, 39553, 48521, 228268,
    229300, 249277, 141463, 104573, 50190, 61277, 116847, 173912, 119867, 53471, 144200, 278028,
    122583, 290749, 111119, 167358, 13519, 152689, 37816, 87524, 316591, 170154, 289278, 277726,
    313627, 57962, 268955]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [35093, 8150, 33420, 25489, 145161, 70015, 8253, 207893, 123797, 21021, 228268, 36128, 30097,
    32318, 35895, 110400, 79278, 219311, 229300, 3200, 239417, 11348, 116542, 199543, 199554,
    29836, 208292, 37136, 242495, 42368, 15098, 264547, 313627, 27105]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [25260, 8103, 39155, 92289, 49818, 240046, 69922, 20189, 84750, 8162, 58997, 25471, 25778,
    81919, 8253, 20523, 48291, 8360, 20553, 51576, 8451, 8394, 115880, 76931, 20366, 26038,
    198428, 204096, 29082, 28508, 32762, 8316, 207908, 736, 82815, 219218, 39233, 59361, 8288,
    49544, 59052, 95864, 129813, 36407, 52136, 198632, 27567, 230398, 33273, 8682, 52022, 70230,
    138162, 204585, 74790, 245078, 9229, 1520, 52930, 39553, 9172, 107499, 206510, 9558, 82991,
    118309, 92344, 8918, 222360, 50899, 198780, 92417, 70501, 146088, 8216, 70342, 9667, 102728,
    52717, 224114, 91490, 212525, 154805, 28620, 166601, 231971, 168732, 36533, 52181, 151956,
    1389, 47283, 213640, 110369, 38871, 84772, 143119, 61277, 194413, 116847, 172023, 229559,
    120025, 11392, 166098, 47807, 111119, 167358, 62619, 118567, 1325, 21157, 123104, 219321,
    258766, 249277, 74891, 223403, 81991, 50190, 128326, 245104, 268744, 257581, 144200, 181742,
    147517, 53073, 29629, 29637, 253477, 61571, 278028, 103121, 179248, 212603, 229350, 54750,
    97050, 111429, 80900, 131653, 62229, 53999, 117234, 203600, 208193, 87030, 78223, 147165,
    72962, 182332, 152718, 11603, 116793, 91474, 84839, 36189, 165823, 141320, 1919, 102853,
    71764, 76169, 104573, 11648, 189732, 205782, 100509, 219339, 3343, 163498, 77231, 137836,
    53471, 40109, 10145, 212588, 208083, 230881, 23338, 11389, 235043, 124901, 135452, 119065,
    297987, 111504, 158591, 23481, 97268, 146348, 27873, 261650, 259084, 179292, 107884, 194324,
    50081, 34326, 229609, 236164, 51014, 208308, 83803, 229464, 77340, 13519, 62924, 169158,
    152689, 37816, 3032, 107749, 84015, 125015, 298492, 87408, 231539, 271460, 105614, 87524,
    174967, 200100, 235122, 87636, 218777, 73248, 286095, 264055, 148095, 148107, 98893, 144240,
    170154, 300656, 200821, 242631, 289278, 211435, 160228, 315828, 312902, 319111, 139987,
    196624, 94920, 15680, 319127, 84405, 212327, 56638, 56693, 318742, 318619, 148543, 66849,
    195118, 277726, 160886, 129221, 266379, 229922, 89096, 283018, 236413, 67660, 270222, 190221,
    270269, 215596, 268955, 280227, 202343, 216773, 101878, 90407, 299491, 313414, 106755, 179972,
    230611, 218454, 291284, 273316, 252636, 227671, 99715, 245351, 49368, 267873, 115451, 234639]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [69872, 8121, 25800, 35553, 35129, 32251, 51803, 31882, 74586, 79298, 203187, 39227, 355, 39495,
    95128, 95850, 244784, 269134, 266588, 94435, 546, 190986, 154042, 999, 21526, 221553, 38914,
    40423, 108844, 166559, 11969, 80888, 77695, 82206, 29412, 9307, 1107, 102824, 102833, 168769,
    145695, 241332, 261616, 144603, 208117, 172207, 21850, 276056, 10349, 208036, 157845, 40571,
    10227, 36953, 248804, 231495, 208765, 175892, 172934, 164529, 170295, 170431, 252019, 300063,
    171292, 262742, 196166, 69406]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [8, 8131, 228158, 27267, 27256, 35129, 35553, 49903, 25800, 219, 36387, 154042, 20538, 25359,
    212487, 20775, 217118, 203187, 32283, 74586, 196343, 39202, 266, 79194, 25751, 145695, 31942,
    10349, 27814, 248804, 62889, 454, 70088, 29412, 1107, 28723, 100427, 52656, 914, 241243,
    10960, 10373, 156897, 171983, 173912, 119867, 131329, 2404, 29694, 22575, 199253, 152421,
    40325, 295607, 315236, 233298, 170295, 275433]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [69872, 8121, 79167, 35553, 35129, 136951, 32251, 224024, 219, 184035, 51803, 109765, 342,
    74586, 39202, 31882, 102330, 39227, 39495, 59535, 51677, 277654, 120420, 25751, 100427,
    154042, 79298, 244784, 9097, 145695, 269134, 221553, 103112, 208036, 123967, 11969, 316868,
    79194, 115833, 189159, 94435, 370, 29412, 1107, 109995, 102824, 102833, 38802, 52656, 22191,
    70974, 119867, 2404, 184076, 124262, 231495, 105047, 152421, 91747, 208765, 175888, 319149,
    125544, 160391, 171292, 262742]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [8, 8131, 228158, 49903, 25800, 219, 36387, 141159, 32251, 203187, 45736, 20775, 32283, 85203,
    51803, 190986, 266, 21526, 10349, 115833, 77119, 107459, 25751, 874, 110483, 151559, 122583,
    62889, 70088, 27405, 9242, 76136, 914, 21021, 31942, 241243, 196343, 21848, 10373, 53318,
    53356, 173912, 131329, 213121, 2404, 151507, 169563, 124285, 152421, 242219, 144548, 81112,
    295607, 54204, 4697, 235760, 223105, 315236, 175892, 5897, 88234, 233298, 229012, 170295,
    240348, 252019, 256813]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [8, 35093, 228158, 115821, 69922, 49818, 20189, 8162, 8150, 120, 141167, 33420, 20553, 8394,
    79156, 25800, 207893, 203187, 49457, 8253, 277974, 35604, 219, 25539, 231873, 107459, 74790,
    32283, 245078, 277985, 235685, 28487, 118567, 136590, 355, 95128, 28500, 36387, 45749, 32886,
    129317, 110400, 222695, 207908, 70088, 79278, 77119, 59143, 145385, 21526, 213640, 95969,
    123797, 102588, 145439, 232032, 52512, 28620, 914, 21021, 131329, 214204, 29021, 8216, 217968,
    1325, 52644, 85372, 181847, 271202, 137836, 239417, 2404, 151507, 189901, 163612, 147165,
    193511, 144548, 151055, 29430, 70670, 1278, 109996, 8956, 219311, 60723, 258766, 198073,
    203416, 157723, 3200, 154868, 242100, 205782, 145850, 40109, 207422, 122367, 151559, 96951,
    169563, 212603, 199543, 33811, 199554, 97050, 208469, 34156, 230273, 63133, 303755, 157979,
    29836, 2632, 34252, 259591, 41725, 40282, 41745, 261650, 194324, 138705, 242252, 295607,
    175366, 121829, 32573, 37136, 63678, 235104, 87408, 125063, 225184, 175892, 105636, 232858,
    299338, 139545, 65231, 236675, 139556, 176384, 319163, 89096, 270047, 113898, 243008, 251138,
    252019, 319180, 16813, 213495, 27105, 144048, 260957, 171160]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [92289, 32251, 27267, 82783, 51803, 8103, 81919, 8358, 94435, 8451, 25260, 92987, 736, 145254,
    224114, 52881, 151789, 33273, 26040, 8749, 21157, 20832, 92419, 51472, 92344, 1107, 1520,
    20881, 128978, 39960, 85693, 199181, 272388, 54767, 124901, 266666, 105040, 297987, 41771,
    2937, 12953, 147903, 113920, 189094, 266009]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [92289, 27256, 212487, 27267, 82783, 8103, 79194, 8451, 70015, 8288, 52136, 95831, 20775, 84967,
    25471, 76931, 370, 8749, 32388, 21157, 92344, 91490, 951, 40395, 39960, 223403, 2307, 71425,
    51472, 22575, 62123, 124901, 266666, 105040, 206133, 3980, 41771, 13353, 77332, 208765, 15098]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [92289, 27256, 8103, 25260, 81919, 20775, 70015, 52136, 95864, 8288, 8360, 8451, 736, 145254,
    224114, 198757, 25471, 52930, 21157, 91490, 168769, 168732, 242219, 76931, 33273, 92344, 1520,
    166601, 92417, 40395, 144603, 23069, 22575, 124901, 266666, 297987, 111504, 41771, 107680,
    77332, 37816, 168192, 298492, 189546, 189094, 24684, 266009]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [27256, 35861, 212487, 27267, 82783, 8103, 25260, 81919, 69995, 94435, 52136, 207306, 95831,
    52881, 151789, 25471, 92987, 70015, 110374, 20832, 8749, 1520, 128978, 39960, 168901, 71425,
    51472, 272388, 62123, 124901, 105040, 185906, 206133, 13353, 12953, 266787, 307983, 161536,
    311930, 319192, 177636]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [39, 20137, 84750, 32251, 25471, 58997, 36322, 98, 129777, 48291, 154042, 231873, 8253, 238,
    206321, 59052, 82206, 266588, 51682, 204096, 69995, 144398, 8316, 109821, 102571, 70159,
    76931, 736, 525, 237444, 20553, 20523, 59066, 115880, 165, 51803, 79298, 49544, 31882, 94435,
    39227, 92344, 393, 272310, 189804, 181792, 39495, 219218, 95850, 82815, 93302, 247940, 290291,
    190986, 223585, 129133, 271502, 36427, 135850, 118567, 70230, 31771, 71195, 36561, 77368,
    45814, 204616, 84839, 52896, 36533, 79362, 76803, 52181, 185060, 45736, 9951, 29412, 93390,
    33289, 1107, 50899, 27567, 52930, 21157, 52652, 180763, 80244, 181865, 47397, 92529, 27676,
    52616, 91490, 168769, 157606, 79691, 168732, 51460, 1199, 154805, 76856, 92726, 100403,
    163268, 70684, 75997, 102833, 116367, 93000, 166601, 138162, 269134, 84772, 82611, 1020,
    244784, 59714, 116131, 129317, 20914, 47203, 1598, 206510, 1520, 26364, 100618, 9667, 70903,
    166084, 70917, 39546, 39553, 1325, 8981, 116793, 118988, 230431, 208036, 214273, 61323,
    281364, 100527, 53073, 212588, 36877, 11265, 224388, 261586, 59585, 988, 104616, 169504,
    109425, 304511, 54271, 116818, 29512, 191302, 11084, 116847, 53363, 245106, 2218, 50001, 2272,
    2302, 53477, 257581, 110513, 271715, 198109, 2456, 120507, 189930, 30207, 198833, 111259,
    10161, 111264, 196938, 239383, 230477, 123995, 131606, 72011, 189233, 112215, 138705, 123658,
    123234, 47807, 72204, 13519, 219489, 56036, 62957, 199389, 11603, 83944, 228364, 102824,
    53128, 173713, 269246, 60727, 83416, 258766, 236108, 249277, 232084, 60926, 173734, 91262,
    198945, 175415, 189049, 128326, 172207, 151956, 146041, 156881, 254038, 203530, 3356, 223978,
    155204, 83533, 61031, 71885, 122431, 217514, 251893, 253982, 247993, 172312, 11295, 163345,
    184173, 30244, 83565, 224459, 129935, 94680, 11995, 142701, 231495, 111420, 55913, 29755,
    13172, 116578, 123199, 158330, 124724, 97249, 317463, 155018, 23481, 96506, 3909, 53945,
    206429, 225016, 40682, 214485, 208193, 80763, 179301, 56009, 206442, 34322, 13463, 4248,
    138985, 206666, 234993, 163972, 205112, 81112, 62625, 204949, 77325, 139008, 116711, 111222,
    96881, 147404, 152689, 75569, 87176, 3032, 4699, 129195, 96219, 91406, 151377, 181974, 10295,
    205946, 83128, 151862, 155124, 137212, 22248, 242100, 230365, 276056, 52985, 135953, 77231,
    71133, 61406, 30096, 173840, 10145, 107593, 154991, 86302, 23309, 95542, 96974, 23358, 36953,
    91586, 62098, 118745, 112148, 111466, 237094, 86437, 32045, 240935, 11448, 29337, 184566,
    53799, 117120, 117136, 297997, 111512, 75533, 3788, 55021, 184030, 62262, 83690, 191483,
    229417, 152236, 3980, 107670, 23494, 147095, 83754, 257182, 168497, 111079, 112356, 4177,
    39009, 50081, 225037, 77664, 4988, 22014, 62591, 152409, 208308, 97402, 97421, 111132, 2914,
    286279, 141437, 73035, 37816, 280499, 30670, 3152, 74891, 261616, 108815, 107569, 239421,
    240243, 116527, 26768, 175441, 229350, 54697, 157936, 248804, 129426, 13776, 37438, 76290,
    3893, 41394, 97306, 163693, 41771, 4136, 50269, 72892, 37633, 12826, 252518, 261682, 253711,
    268773, 64088, 305143, 290329, 84015, 181040, 298492, 32136, 254122, 175888, 214670, 125106,
    103607, 269450, 268823, 174967, 181095, 94284, 223932, 242338, 14302, 242368, 301049, 316518,
    41969, 216524, 159254, 318852, 147903, 225601, 250120, 164280, 314231, 139531, 42328, 281782,
    256472, 23918, 176503, 316411, 319205]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [24090, 159999, 125484, 269603, 233173, 305356, 98893, 66003, 170154, 284745, 148474, 5973,
    217598, 66059, 268699, 15356, 263110, 211435, 223232, 24237, 268894, 128480, 174284, 315828,
    283287, 282969, 233356, 216609, 186693, 66340, 305421, 262060, 308728, 230557, 281868, 319218,
    285481, 56441, 174299, 170431, 262142, 283721, 235361, 133353, 276822, 125797, 298510, 56500,
    242880, 265427, 43136, 56546, 200943, 318202, 274817, 205437, 6545, 6572, 281989, 136870,
    241752, 318742, 66693, 201055, 177010, 298181, 130095, 312940, 179670, 254893, 279211, 240370,
    92115, 6984, 92129, 7016, 266137, 7024, 318257, 319238, 209808, 267342, 118827, 113617,
    129221, 283810, 143568, 302910, 283827, 89020, 226582, 226614, 135817, 133884, 188931, 319260,
    136465, 123293, 287899, 230788, 183892, 236413, 89156, 241122, 67701, 123508, 307132, 257257,
    144032, 201642, 317743, 306418, 89570, 317416, 164885, 270204, 275379, 89731, 270269, 303216,
    215596, 215608, 264566, 211609, 234011, 319268, 126915, 187645, 255345, 244250, 44360, 195716,
    210172, 134498, 260245, 114653, 204525, 123355, 201932, 236028, 267585, 217436, 295675, 90220,
    174584, 68484, 255710, 68506, 17832, 58060, 171189, 161938, 227268, 300063, 234314, 17978,
    213244, 238963, 243484, 90407, 171292, 262742, 90487, 18259, 319284, 18293, 179972, 299525,
    319299, 74218, 181558, 58380, 202490, 293763, 192411, 230118, 38528, 18747, 284125, 270798,
    157409, 294952, 178228, 106903, 230156, 101394, 197186, 288583, 290088, 299597, 241156,
    218454, 234548, 252384, 291284, 243750, 196153, 251611, 273683, 227671, 227695, 135056,
    245349, 234580, 284184, 288150, 234595, 239235, 279054, 210803, 265131, 153896, 115607,
    312382, 312136, 107353, 58690, 285197, 47019, 288236, 165379, 120239, 120248]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [69872, 27246, 28276, 8121, 69949, 92289, 79167, 58960, 35553, 123727, 51644, 165411, 59033,
    27284, 184033, 51604, 206550, 51661, 228164, 82236, 136951, 230852, 140, 92331, 153978, 45767,
    189161, 70064, 26038, 49933, 79239, 51441, 277985, 92469, 39178, 80384, 59392, 47311, 258823,
    118657, 70295, 123753, 20366, 25386, 74709, 183634, 135781, 25448, 546, 27467, 999, 21420,
    75978, 39233, 70871, 21367, 119832, 70655, 85504, 70797, 1484, 20832, 174732, 36189, 228272,
    81961, 156442, 198699, 52394, 213357, 151168, 110062, 22191, 33201, 228240, 197999, 8451,
    9307, 60015, 77809, 59704, 1551, 110369, 85455, 283221, 52531, 277475, 33263, 38914, 231971,
    32920, 269299, 188403, 141699, 91174, 192725, 39588, 102669, 192705, 151206, 168068, 39798,
    52670, 1563, 80444, 221553, 118196, 194212, 95904, 131380, 81991, 40025, 80864, 136602,
    265558, 55964, 55123, 142590, 60109, 74800, 224139, 249176, 25941, 224114, 39902, 173770,
    52881, 213638, 218206, 9192, 70974, 219265, 165799, 163237, 143042, 109565, 208117, 142527,
    4808, 72544, 235716, 93571, 168953, 198087, 152036, 71305, 136092, 116872, 51210, 29610,
    47474, 208172, 157672, 23254, 214298, 230911, 147018, 80653, 86309, 199796, 80888, 208280,
    232214, 242035, 180290, 3809, 163903, 143808, 249819, 222373, 5062, 208235, 130885, 120844,
    120849, 62980, 56101, 269339, 119072, 39675, 121685, 93047, 49980, 71093, 52764, 9558, 163250,
    80560, 61866, 124225, 151828, 3194, 85683, 74911, 155137, 291299, 10896, 110488, 60606,
    129108, 13032, 230459, 47756, 203565, 53471, 48625, 206777, 135330, 110831, 104580, 271271,
    110946, 82288, 166710, 152205, 146282, 85956, 11887, 96987, 34136, 34156, 303755, 277951,
    138631, 117078, 240146, 72075, 277303, 72747, 2593, 3732, 54964, 185902, 41742, 91674, 72117,
    96491, 143170, 4209, 111687, 151638, 116687, 21613, 83803, 182332, 77340, 118381, 118628,
    4600, 73058, 91752, 225089, 64253, 256676, 91790, 174046, 105735, 246400, 318133, 293079,
    220015, 108683, 302235, 93176, 286626, 319057, 88008, 31007, 310972, 319149, 191933, 15286,
    209307, 24157, 194735, 125572, 56165, 66239, 88279, 272673, 226066, 84294, 42714, 42736,
    278433, 94908, 293284, 166320, 193777, 201242, 310306, 228600, 301360, 161147, 312980, 252019,
    153442, 81618, 180540, 319321, 313116, 44757, 17705, 280226, 8015, 243465, 228752, 318715,
    222876, 18691, 279007, 115569, 91101]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [51551, 20099, 39155, 35587, 8150, 277974, 203188, 94356, 115849, 74785, 79217, 217489, 81941,
    203203, 214118, 288315, 308130, 70102, 8433, 59462, 107486, 109765, 184385, 39381, 1043,
    228312, 231949, 59092, 31732, 36432, 245991, 1144, 70469, 96000, 60269, 288997, 145999,
    100824, 211143, 118949, 141189, 95481, 240925, 249733, 145636, 31913, 27690, 52424, 52768,
    33668, 137046, 35296, 151249, 29468, 146738, 22347, 61950, 244442, 61533, 47361, 107633,
    276317, 129919, 23338, 131647, 63558, 259648, 103539, 184159, 241453, 88073, 238185, 142150,
    215712, 258534, 305936, 251864]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [35104, 20097, 25260, 35587, 168026, 74586, 109765, 118538, 120013, 288315, 28487, 211142, 8322,
    100210, 39383, 20386, 33519, 74761, 59092, 184385, 118606, 8433, 59361, 47283, 38867, 95481,
    109776, 47328, 198681, 70469, 96000, 203400, 70604, 231949, 77427, 29468, 206025, 168101,
    61533, 117002, 175565, 174005, 182352, 118522, 20400, 33273, 32768, 145406, 91474, 189010,
    173697, 33668, 35296, 146725, 11648, 165731, 146738, 180631, 121438, 22347, 47763, 30180,
    155278, 47387, 23338, 143623, 191507, 315238, 221823, 241453, 176336, 257604, 285213, 160051,
    191910, 139863, 274979, 266121, 284082, 79779, 17808, 307554, 312716]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [51551, 20097, 39155, 25260, 35587, 168026, 74586, 94356, 74785, 79217, 28487, 214118, 81941,
    288315, 51677, 142198, 308130, 8322, 109765, 192647, 118606, 20386, 1043, 228312, 38867, 9330,
    141189, 95481, 8433, 45792, 1144, 100416, 198681, 96000, 70604, 231949, 107486, 288997,
    182352, 211142, 118949, 118522, 32768, 21533, 82945, 52424, 52768, 189010, 33668, 35296,
    146725, 29468, 311383, 165731, 146738, 206025, 121438, 22347, 229119, 47361, 107633, 184076,
    143623, 117002, 158479, 87155, 191515, 315238, 88073, 160051, 139863, 284083, 142150, 79779,
    307554, 156288, 315949]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [51551, 25260, 115849, 8150, 168026, 74785, 79217, 74594, 673, 28487, 217489, 304255, 275738,
    228312, 123584, 8322, 184385, 59462, 207927, 211143, 35574, 249733, 52768, 96000, 59092, 8433,
    36432, 245991, 145636, 1144, 47283, 70469, 74761, 137046, 77427, 288997, 61533, 208456,
    100824, 11418, 22902, 118949, 51768, 33273, 52424, 91474, 204131, 20881, 277691, 60269, 83445,
    29529, 61950, 151507, 47763, 248288, 107633, 60661, 37001, 63558, 75005, 13674, 259648, 12969,
    289117, 235122, 103638, 241453, 238185, 286640, 143396, 228630, 215712, 307554, 183174,
    165241, 305940]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [69872, 25260, 8121, 39155, 8103, 20097, 92289, 79167, 71, 35553, 32234, 74586, 35129, 224024,
    25404, 8216, 27284, 81919, 136951, 109765, 51677, 75850, 211142, 712, 145123, 180604, 92331,
    120013, 49933, 20400, 85275, 74696, 150920, 20366, 25412, 108764, 82838, 245078, 218171,
    283519, 51441, 70342, 59361, 8360, 28487, 153970, 52136, 26038, 33490, 28508, 8451, 27589,
    82795, 104603, 52395, 109995, 131027, 143019, 48553, 38867, 91474, 21421, 32920, 118522, 1433,
    1333, 9558, 82991, 110200, 165469, 150986, 1512, 27704, 22191, 20850, 142223, 203400, 60087,
    36189, 231971, 163250, 39233, 60015, 145406, 110369, 198681, 212525, 230689, 218532, 204585,
    84896, 81991, 198928, 93571, 79384, 122440, 230993, 231448, 100669, 11969, 111007, 111188,
    152718, 33273, 198632, 208103, 47283, 75047, 102669, 26350, 218206, 91330, 52656, 221553,
    156697, 38914, 173697, 252126, 109565, 151368, 274201, 4808, 96108, 91232, 206025, 40025,
    252211, 3335, 13032, 23140, 184076, 54608, 123967, 265558, 103121, 22512, 222421, 11389,
    163371, 143623, 235043, 307465, 316868, 78223, 62563, 158412, 229464, 77340, 51046, 13616,
    4452, 104947, 83904, 9229, 25941, 93043, 52764, 189010, 110109, 252452, 84921, 156506, 131806,
    146725, 178998, 171958, 86163, 10318, 100509, 50190, 261141, 204992, 52947, 180631, 146066,
    193462, 121438, 168101, 22347, 122091, 53471, 231312, 135982, 204736, 10622, 253477, 146216,
    100333, 47665, 36897, 172040, 179248, 71997, 212603, 23338, 105014, 124901, 54840, 138631,
    103203, 277303, 97171, 212998, 3809, 158591, 224487, 143170, 225040, 163959, 167358, 83803,
    81131, 222449, 26928, 131742, 118381, 319336, 306623, 319347, 191507, 208765, 298679, 219786,
    319361, 237960, 64615, 318865, 225575, 176336, 141917, 258006, 319065, 88008, 250266, 319149,
    191910, 176594, 284596, 73531, 303080, 211448, 272673, 267092, 84294, 312902, 261173, 42834,
    194003, 274881, 193089, 274979, 266121, 89096, 31254, 268391, 201746, 121117, 207759, 257311,
    296365, 180536, 291219, 17808, 202343, 318663, 307554, 165028, 165066, 58184, 162022, 262728,
    279384, 273316, 265100, 302537, 267873, 81804, 69406, 27215, 234639, 230224, 299656, 115569,
    115646, 33156, 28263, 91101, 228110]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [69949, 82236, 184033, 51604, 8433, 59033, 25320, 59392, 168026, 189161, 228164, 95128, 85099,
    79239, 20668, 660, 70871, 25448, 546, 123727, 197999, 70064, 20386, 9307, 95481, 32768,
    213357, 20832, 151206, 196911, 81961, 230852, 33519, 999, 198699, 39667, 47328, 21144, 9097,
    70469, 228240, 277475, 70604, 70655, 29468, 85714, 53318, 157672, 222402, 80888, 110062, 1484,
    168068, 33201, 241332, 33668, 143042, 85683, 96084, 72544, 74911, 152036, 189915, 47474,
    229559, 152205, 230911, 120709, 96987, 34136, 34156, 232214, 117002, 240146, 163903, 249819,
    4209, 191396, 249935, 108010, 182332, 174005, 158479, 120849, 235274, 125572, 56165, 229709,
    66239, 88279, 254831, 201242, 319377, 135723, 280226, 319405, 284571, 299635, 128900, 294309,
    314182]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [240046, 217021, 47078, 25778, 20221, 20189, 184035, 82236, 51576, 154542, 20427, 660, 109938,
    25449, 143460, 100427, 31689, 8918, 52022, 25751, 230398, 8288, 95481, 189159, 51884, 32768,
    70604, 70328, 35655, 59647, 27730, 9097, 38802, 70469, 9393, 143042, 119867, 124262, 12055,
    62486, 111119, 147161, 277654, 115833, 76731, 47328, 85455, 70974, 9361, 28784, 1919, 11769,
    120466, 29637, 185091, 229559, 222402, 230881, 13191, 13442, 152421, 108010, 182332, 237319,
    106067, 65259, 279239, 157251, 58357, 296455, 319405, 128900]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [240046, 217021, 47078, 25778, 59033, 184035, 154542, 25320, 82236, 168026, 109776, 59564, 660,
    192647, 288315, 230852, 189159, 8433, 197999, 8288, 95481, 118606, 32768, 119867, 35655,
    51946, 33519, 1151, 35637, 59647, 151206, 9097, 38802, 9393, 228240, 243948, 103452, 277654,
    52022, 213357, 110062, 21144, 85455, 8966, 168068, 70974, 277475, 70604, 33668, 143042,
    102853, 11769, 95312, 29637, 47361, 185091, 229559, 157672, 222402, 230911, 120709, 34136,
    12055, 41335, 230766, 145034, 111119, 147627, 249935, 182332, 237319, 106067, 108683, 274514,
    56165, 229709, 305390, 176673, 113574, 17077, 319405, 284571, 299635]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [240046, 25778, 20221, 69949, 59033, 184033, 51604, 154542, 168026, 95128, 20427, 660, 25449,
    25594, 197999, 51884, 546, 8918, 70064, 52022, 9307, 20832, 62486, 277654, 70328, 999, 213357,
    47328, 70789, 151206, 26109, 53318, 80888, 124462, 230852, 76731, 454, 33519, 217667, 168843,
    1416, 75057, 168068, 9097, 21430, 70469, 80444, 277691, 241332, 33668, 102853, 85683, 74911,
    199167, 206042, 11769, 189915, 95312, 230881, 29704, 34136, 13191, 124315, 37001, 240146,
    4879, 111119, 108010, 158479, 259641, 211981, 120849, 222469, 191933, 112986, 94920, 201242,
    279239, 266379, 128900]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [69872, 217021, 25260, 8121, 35104, 79167, 20097, 123727, 184033, 82236, 51604, 25320, 35553,
    168026, 74586, 165411, 109765, 35129, 211142, 25543, 59033, 51677, 27284, 136951, 230852, 140,
    35587, 198494, 79239, 59392, 8629, 39178, 141189, 228164, 81919, 108764, 74696, 82838, 20668,
    59361, 28487, 27467, 8433, 288315, 192647, 8322, 92331, 20364, 20400, 33519, 118606, 20386,
    546, 109776, 118522, 39233, 21367, 27589, 203400, 203276, 33273, 26038, 110062, 109995, 27704,
    1484, 22165, 9097, 9558, 228240, 196329, 228272, 118679, 197999, 95481, 32768, 1433, 94601,
    173770, 35637, 20832, 151206, 85455, 1647, 185692, 221553, 173697, 252452, 81961, 107486,
    70655, 198699, 213357, 75047, 110369, 1333, 198681, 38867, 8966, 240800, 91474, 283221, 33201,
    181886, 36189, 231971, 189010, 70604, 231949, 32920, 95904, 40025, 119867, 265558, 100669,
    111487, 174005, 60015, 70871, 249176, 47283, 224114, 71218, 59606, 52656, 9192, 156697, 77829,
    38914, 60350, 27754, 208117, 35296, 77427, 4808, 29468, 74911, 50190, 206025, 93571, 3335,
    53404, 82445, 13032, 163392, 155278, 47474, 47665, 157672, 184076, 123967, 147018, 86309,
    96987, 80888, 163371, 12055, 41335, 230766, 37409, 63784, 54976, 163903, 124473, 175565,
    72933, 5062, 208235, 182352, 91174, 39667, 25941, 198632, 102607, 93047, 102669, 21533, 46176,
    49980, 47434, 71093, 145406, 192705, 218206, 21144, 91340, 237026, 168068, 1563, 70974,
    145695, 110183, 20850, 163250, 33668, 143042, 109565, 151368, 60756, 131806, 142527, 96084,
    72544, 311383, 11648, 34004, 146738, 204992, 199471, 22347, 61341, 152036, 71305, 240988,
    229119, 135982, 47464, 21947, 47361, 152205, 121490, 232135, 230911, 156966, 120709, 143623,
    34136, 232214, 117002, 232239, 138631, 53777, 277303, 97171, 212998, 2593, 3732, 41684, 54964,
    83176, 3809, 80720, 55069, 158591, 143170, 145034, 78223, 62563, 249819, 4209, 191396, 111702,
    249935, 83803, 182332, 77340, 158479, 118381, 41120, 62980, 191507, 315238, 253583, 221823,
    219766, 237319, 237960, 238010, 269478, 106067, 108683, 274514, 176336, 257604, 317902, 56165,
    229709, 305390, 66239, 242730, 84292, 312902, 296209, 42714, 42740, 140019, 220306, 254831,
    193777, 319420, 286790, 274979, 266121, 283300, 31254, 312980, 243008, 319321, 79779, 280226,
    17808, 202343, 184136, 300117, 18252, 315916, 262784, 183172, 127405, 268980, 319405, 284571,
    302537, 279029, 299635, 230224, 167969, 115569, 314182, 135207, 28263, 91101, 178851, 315949]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [51551, 39155, 47078, 92289, 58960, 28276, 94356, 81941, 118661, 999, 1144, 153978, 9307, 77809,
    52635, 22191, 33263, 118196, 269299, 142590, 69949, 49933, 45792, 1043, 39588, 9330, 80444,
    40435, 81991, 230459, 224375, 208083, 103121, 277951, 96491, 118628, 120844, 193286, 6353,
    161147, 156288]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [28276, 47078, 92289, 8103, 8216, 32234, 39155, 145123, 120013, 25778, 28508, 25412, 25448,
    212525, 38802, 22191, 218532, 243948, 224375, 104665, 222402, 11389, 54840, 158412, 49933,
    8360, 118538, 454, 8451, 52022, 142223, 9393, 165469, 108793, 40435, 274201, 178998, 81991,
    261141, 199045, 169055, 208083, 36897, 103121, 55862, 23338, 119883, 224487, 96491, 96593,
    26928, 13615, 319347, 93885, 318865, 225575, 176673, 318663, 68687, 262728, 58257, 234639,
    128038, 35059, 234804]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [51551, 39155, 47078, 92289, 28276, 115984, 94356, 51158, 81941, 118657, 8360, 28508, 145005,
    70131, 142844, 52635, 33263, 118196, 243948, 11389, 269299, 54840, 142590, 49933, 45792, 1043,
    39588, 212525, 74745, 9393, 165469, 72529, 40435, 261141, 199045, 224375, 208083, 222402,
    103121, 55862, 277951, 96491, 232305, 120844, 93885, 238318, 68687, 262728, 58257, 35059,
    234804]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [27246, 39155, 92289, 58960, 8216, 224024, 28276, 118657, 189161, 47311, 8103, 25378, 120013,
    999, 8360, 70064, 74761, 153970, 142844, 9307, 26350, 22191, 118196, 81991, 243948, 11389,
    269299, 49933, 118538, 8451, 39588, 52635, 165469, 40435, 261141, 199045, 103121, 277951,
    54840, 224487, 96491, 158412, 26928, 142590, 211448, 226066, 193089, 292856, 318663, 35059]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [25260, 8121, 8103, 92289, 69949, 71, 51644, 189161, 59033, 27284, 192, 25404, 85099, 211142,
    140, 70064, 75850, 79239, 51441, 81919, 49933, 95128, 20427, 207908, 153978, 48494, 25448,
    313, 26038, 31896, 79601, 258823, 59392, 8451, 80384, 33273, 70295, 85230, 120013, 22191,
    118146, 8918, 142177, 283519, 198610, 184385, 546, 213357, 70789, 21421, 47328, 52312, 166527,
    197999, 39233, 999, 21367, 85504, 20832, 82934, 287157, 59845, 91174, 110369, 91474, 174732,
    228240, 277691, 39836, 70655, 39588, 1416, 47283, 145406, 70469, 218650, 165799, 231971,
    241332, 156442, 249176, 232077, 203356, 91330, 151206, 168068, 21430, 914, 82991, 80444,
    163250, 36679, 173697, 40025, 169004, 53062, 172023, 9307, 1563, 71777, 81991, 71821, 252211,
    36759, 53318, 80864, 168101, 71305, 151507, 169548, 204736, 47763, 10198, 39003, 80653, 86308,
    222421, 294570, 100824, 111429, 11418, 242035, 180290, 55123, 144538, 86602, 131936, 22730,
    22902, 41807, 120849, 163322, 121685, 71218, 154818, 61866, 109565, 301031, 151368, 208117,
    146725, 74911, 91232, 206025, 53225, 60606, 152036, 136092, 263729, 231312, 61533, 95312,
    54608, 23254, 219569, 172040, 22512, 71997, 194441, 208183, 100669, 199796, 80888, 34136,
    105014, 34156, 232214, 277951, 37001, 240146, 4879, 3809, 234977, 224487, 103325, 232444,
    146348, 23548, 111612, 229435, 37609, 77653, 225040, 229609, 214522, 26928, 13674, 73058,
    52881, 20881, 141296, 84921, 93560, 85683, 171958, 11648, 3234, 261141, 204448, 198442,
    230985, 143800, 13032, 47758, 50980, 53471, 138270, 2267, 189915, 60661, 146282, 205959,
    112133, 13088, 307465, 303755, 13800, 97171, 212998, 232399, 101776, 158591, 72117, 55180,
    208557, 204702, 111573, 175339, 80912, 111592, 259084, 143170, 116687, 242219, 224858, 108010,
    295607, 259641, 300528, 299275, 235122, 261823, 174046, 105735, 259328, 318842, 103638,
    314006, 286630, 133006, 272232, 191933, 65999, 268674, 209307, 56165, 229669, 189362, 139790,
    286640, 88279, 316144, 272673, 231767, 296209, 42714, 42740, 112986, 261173, 306911, 279637,
    66637, 56638, 176856, 289350, 192257, 50497, 201242, 286790, 318535, 16314, 113574, 133846,
    56906, 252019, 126784, 275306, 89724, 153438, 135723, 153442, 134436, 177693, 180536, 27105,
    206299, 284082, 301639, 202322, 307554, 308416, 215856, 253088, 196762, 18073, 271154, 213812,
    210587, 230139, 221324, 99608, 123536, 239846, 45280, 123023, 19278, 162688, 319431, 234639,
    230238, 128900, 127792, 115646, 115658, 28263, 251838, 305940, 91101, 234834, 100179]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [69872, 27246, 79167, 28276, 115849, 58960, 20221, 123727, 8150, 184033, 35508, 51604, 228164,
    207893, 59092, 74594, 118949, 45767, 230852, 673, 75978, 198539, 166075, 118657, 74785,
    102669, 123584, 25386, 217489, 60015, 77809, 145636, 136949, 74709, 85455, 70845, 9558, 36189,
    119832, 32920, 190777, 52394, 25941, 151168, 217968, 218206, 1484, 100592, 95989, 96000,
    219265, 221553, 137046, 116872, 249631, 147018, 208456, 116528, 12969, 39675, 60375, 39798,
    70974, 283221, 52535, 142527, 3194, 137197, 10855, 4808, 204994, 93571, 29529, 61950, 136602,
    53636, 230911, 265558, 96987, 208280, 269309, 102940, 119872, 138631, 72067, 116630, 72747,
    96491, 146387, 4209, 21613, 83803, 131742, 75005, 259648, 91752, 256676, 219786, 246400,
    318115, 280654, 31007, 238185, 302346, 319149, 84294, 197973, 161147, 228630, 313054, 243465,
    183174, 215941, 115569]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [69872, 240046, 79167, 25300, 20221, 184033, 8150, 35129, 74586, 69922, 35553, 32234, 20097,
    8216, 25594, 145123, 70328, 136951, 25412, 85275, 198533, 20366, 28487, 92331, 20400, 59361,
    203400, 8360, 143019, 118522, 60015, 218206, 79278, 228272, 26350, 38867, 212525, 52656,
    95989, 110200, 84896, 143119, 11969, 104603, 82923, 142223, 9558, 221553, 36189, 198928,
    146088, 199167, 71893, 103121, 11392, 119872, 78223, 21968, 131742, 77340, 52136, 217667,
    25941, 208103, 1433, 230689, 165469, 77183, 142527, 151399, 4808, 86163, 3311, 52947, 121438,
    206042, 22339, 135982, 146216, 10227, 123967, 36936, 208456, 96987, 212603, 29704, 143623,
    217711, 124901, 181006, 13191, 2632, 83803, 26912, 211981, 152718, 87389, 191507, 315238,
    219786, 222469, 64615, 319065, 88008, 34578, 191910, 211448, 170295, 318932, 267092, 84294,
    312902, 311020, 94920, 274979, 240966, 260849, 268391, 291219, 282272, 215949, 18563, 127617,
    69406, 27215]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [69872, 79167, 28276, 184033, 123727, 74586, 82236, 51604, 20097, 168026, 109765, 8433, 35553,
    32234, 100210, 228164, 145123, 136951, 27467, 25412, 85275, 230852, 8360, 28487, 39383, 20366,
    108764, 26350, 203400, 118657, 143019, 33519, 59361, 70871, 1484, 92331, 118522, 20400, 47311,
    60015, 109995, 74709, 198699, 36189, 32920, 38935, 143119, 157672, 11969, 174005, 45767,
    102607, 31713, 102669, 218206, 38867, 110200, 221553, 277475, 38914, 218532, 4808, 103121,
    182332, 39675, 75047, 21144, 52764, 85455, 52656, 283221, 33201, 9558, 84896, 231949, 33668,
    95904, 143042, 75173, 142527, 96084, 93571, 180631, 121438, 168953, 22347, 156746, 30180,
    21947, 208172, 123967, 230911, 147018, 265558, 96987, 143623, 138631, 2632, 163903, 253543,
    96491, 249819, 4209, 151638, 21613, 83803, 118381, 191507, 315238, 256676, 221823, 219786,
    257604, 235274, 91926, 319065, 88008, 319149, 191910, 176594, 125572, 66239, 211448, 267092,
    84294, 280226, 17808, 318715, 319405, 115569, 228110]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [25300, 115849, 123727, 35508, 8150, 20221, 69922, 207893, 355, 32234, 79181, 145123, 59092,
    25594, 70328, 51857, 45749, 25412, 85203, 49451, 136949, 198533, 85275, 115945, 222358,
    115991, 74696, 123584, 20400, 249733, 54246, 217968, 246007, 79278, 74709, 59361, 8620, 9229,
    26350, 145636, 31713, 1484, 145658, 70845, 26109, 243870, 77047, 21477, 79699, 71893, 38772,
    82923, 60375, 52806, 1435, 100592, 95989, 163237, 110400, 138188, 84896, 137046, 3200, 52947,
    38944, 136602, 230382, 87201, 11890, 169563, 119872, 116630, 72747, 175654, 56018, 211981,
    206574, 223828, 39798, 230689, 119832, 38748, 284613, 142527, 3194, 3311, 168953, 29529,
    206042, 10460, 230993, 204676, 278066, 146216, 11354, 119174, 208442, 208456, 96987, 130437,
    29704, 217711, 208280, 181006, 63125, 13191, 167321, 194094, 62551, 206654, 21613, 26912,
    256676, 219786, 287140, 318119, 222469, 225575, 34582, 238185, 66149, 211448, 170295, 66561,
    200948, 303954, 318600, 15929, 164725, 312311, 318274, 268391, 282149, 255790, 104357, 127474,
    215941, 127617, 313665, 319444]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [25260, 8103, 25243, 20099, 69922, 69941, 47153, 74696, 80367, 33420, 165, 8253, 25539, 207893,
    8496, 25404, 115862, 70064, 198505, 20400, 150804, 59066, 141186, 25594, 25918, 81919, 76731,
    94435, 102337, 36387, 8519, 36459, 59143, 70330, 91174, 207908, 45749, 95850, 82801, 197442,
    35604, 82821, 115991, 283519, 138143, 33522, 8918, 118567, 165438, 171806, 546, 171832, 85203,
    75831, 9242, 52881, 70797, 217968, 52644, 249733, 8620, 8872, 20848, 32792, 9325, 8956, 92378,
    1107, 988, 71216, 47213, 59839, 70899, 33289, 110155, 21175, 85501, 228220, 128242, 198632,
    271059, 85550, 110400, 38748, 92830, 137046, 166084, 102676, 80516, 48085, 137071, 123867,
    110330, 119832, 52448, 185062, 80557, 31913, 313930, 32886, 75094, 36615, 155082, 79209,
    21526, 76848, 102588, 181847, 228242, 80440, 27567, 141225, 142223, 79922, 26109, 1520,
    123797, 914, 9412, 257651, 84896, 145439, 196994, 245536, 142910, 199181, 236576, 29021,
    51472, 204736, 40237, 45914, 245427, 54608, 185746, 204442, 3154, 74891, 300551, 72452,
    142523, 83445, 151245, 168901, 40000, 93099, 116819, 38944, 179226, 206387, 3324, 53356,
    158499, 29529, 232111, 93447, 263747, 206042, 10417, 26546, 53477, 2307, 231312, 165521,
    217251, 231477, 241003, 181740, 169004, 119017, 82290, 146253, 85946, 53104, 123435, 232135,
    274116, 199017, 224503, 3149, 261616, 151399, 157743, 10318, 268530, 110483, 228895, 52955,
    229484, 205009, 123449, 245106, 206738, 11744, 61950, 222386, 280426, 50980, 205052, 54417,
    214081, 40099, 122367, 248594, 146164, 27815, 100766, 271523, 120520, 278066, 172040, 71997,
    172423, 63115, 199526, 163612, 54785, 97101, 63133, 172503, 167229, 13172, 109598, 72101,
    53884, 77573, 54043, 4066, 147581, 152409, 214522, 299864, 40987, 80021, 245456, 158130,
    154191, 81160, 112594, 100715, 62889, 4553, 29978, 3032, 81196, 208624, 165552, 22949, 72434,
    169504, 60581, 61370, 169256, 239417, 199045, 61533, 204179, 26747, 103130, 269042, 11354,
    108636, 104979, 219663, 111466, 120556, 12156, 92604, 55036, 37483, 128355, 2713, 53922, 3927,
    86999, 239436, 158391, 55263, 83737, 78151, 111658, 62551, 34326, 79455, 96592, 4988, 155291,
    224858, 40947, 169410, 265597, 128475, 97503, 158716, 104867, 96704, 96748, 305076, 158825,
    152603, 49102, 121829, 37125, 72345, 129618, 64008, 37760, 119278, 2981, 71640, 139072, 30666,
    224711, 151559, 189915, 84979, 230273, 29337, 29798, 29836, 4924, 276538, 82304, 117228, 4057,
    62486, 37609, 122156, 117311, 50105, 26912, 295607, 204949, 23622, 244046, 146490, 27626,
    211934, 188380, 167265, 13647, 101049, 120843, 54196, 218988, 12953, 261381, 131544, 157984,
    119065, 96506, 232434, 54058, 197657, 97483, 169454, 272379, 108055, 4697, 32124, 283107,
    168192, 175860, 290329, 284284, 64253, 318448, 235967, 237924, 237127, 105628, 214690, 319460,
    235122, 82121, 249993, 169723, 87671, 238014, 303854, 318119, 98072, 172656, 139422, 276112,
    319480, 81293, 73296, 261836, 169793, 182405, 102464, 219883, 317372, 291707, 222469, 293079,
    244862, 310909, 319493, 241469, 84112, 314691, 319504, 197134, 308556, 200351, 200381, 254296,
    261949, 282622, 268284, 225601, 42238, 220021, 214897, 139547, 84195, 176384, 307822, 155481,
    256918, 24044, 148269, 76358, 207523, 274056, 200593, 73390, 282929, 65717, 309889, 200630,
    194705, 176487, 284379, 125433, 5897, 307950, 31015, 88062, 15222, 209239, 133125, 179579,
    244939, 212663, 289273, 316128, 129510]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [315828, 170293, 282969, 66358, 242734, 262065, 42980, 133398, 274750, 240348, 240892, 125950,
    297089, 66556, 144861, 28006, 81538, 56693, 113208, 130668, 319528, 186989, 302396, 269874,
    304669, 201061, 191109, 318619, 280913, 295636, 177082, 319551, 140259, 177123, 192246,
    264373, 148644, 194042, 318229, 143001, 311096, 67090, 315969, 277808, 43767, 196715, 245534,
    233648, 297154, 67200, 177355, 283177, 240964, 6974, 28111, 302119, 238568, 140532, 38118,
    164750, 16451, 160936, 285308, 160990, 272915, 89010, 281010, 89055, 226631, 175067, 244986,
    270047, 85074, 84530, 318638, 318556, 276985, 236423, 270090, 299957, 231621, 230813, 16604,
    16639, 57075, 114013, 89288, 314978, 119417, 251172, 275247, 302134, 7280, 122268, 7333, 7356,
    260608, 209986, 279827, 226922, 128663, 7497, 220809, 215549, 164884, 149282, 259370, 140848,
    57691, 149313, 285661, 89866, 319558, 222051, 136511, 291605, 7748, 201836, 243211, 237380,
    81656, 27105, 267541, 259427, 173223, 312021, 44517, 305703, 149644, 243338, 293618, 49277,
    201986, 255482, 312682, 155964, 309193, 161859, 282255, 286938, 217436, 258483, 17672, 180728,
    177939, 260957, 303335, 177967, 276225, 157365, 295132, 114981, 187917, 301461, 271860,
    317784, 44874, 127268, 234302, 308407, 161996, 127313, 308416, 103777, 216772, 90382, 31433,
    119667, 282263, 290630, 252602, 219086, 18226, 287047, 179972, 68788, 267765, 202490, 310513,
    284717, 180015, 101333, 229059, 278968, 102261, 127474, 319578, 173350, 58511, 180900, 183233,
    128845, 299573, 157395, 90648, 181661, 149989, 244318, 120219, 247692, 305916, 288097, 290107,
    18977, 253451, 309788, 19069, 285977, 289763, 244338, 227700, 162705, 115511, 45364, 282444,
    99840, 99865, 318404, 74373, 251722, 102011, 301552, 267921, 263065, 227915, 178696, 285855,
    69598, 223489, 100005, 135207, 28263, 268008, 107422, 318578, 163102, 319592, 234855, 45636]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [35093, 58941, 20137, 27238, 25277, 8150, 48291, 27267, 25469, 8216, 35165, 32251, 115777,
    51604, 91141, 69995, 27445, 70102, 303, 25513, 266578, 35548, 47958, 35127, 70001, 49451,
    25386, 203166, 27290, 95128, 109873, 32870, 214118, 231907, 45736, 8749, 247940, 25619, 47982,
    271488, 49457, 27510, 673, 20272, 193232, 25719, 197999, 240404, 82769, 151789, 20903, 8471,
    32684, 51830, 26040, 39675, 52471, 115935, 60015, 70689, 1563, 8551, 108564, 59392, 1386,
    39600, 36706, 221596, 94172, 249178, 47417, 35259, 21293, 20881, 168803, 71893, 20427, 432,
    32775, 60375, 232077, 96034, 1896, 163298, 60138, 79278, 33321, 206007, 244442, 122080,
    280334, 208079, 241944, 54605, 79601, 198641, 163326, 50031, 213638, 110374, 145457, 59647,
    82273, 218650, 266594, 47232, 156506, 84930, 85865, 305204, 74950, 3518, 214194, 168976,
    53568, 22400, 10198, 154987, 158247, 29412, 997, 1401, 52806, 93047, 47283, 92419, 145490,
    22232, 296494, 81991, 74913, 10891, 189054, 204167, 74781, 285090, 163808, 2438, 166655,
    72669, 167192, 172023, 237602, 10782, 86302, 29659, 214409, 232214, 37377, 13776, 102940,
    138631, 86041, 184566, 116632, 208527, 204829, 56018, 4966, 152535, 249909, 169465, 156556,
    208235, 74655, 47328, 1278, 81933, 141340, 3194, 145800, 119108, 232032, 163393, 246368,
    272388, 100792, 230940, 23358, 54697, 86388, 12003, 34127, 97077, 107790, 111010, 237788,
    129427, 119872, 184855, 72747, 105072, 3650, 13871, 219404, 169103, 218488, 158591, 63263,
    163928, 26790, 263464, 40650, 97347, 232572, 23561, 4155, 120757, 208581, 225040, 116687,
    146428, 77327, 221789, 147650, 158700, 260784, 154174, 102174, 93530, 218568, 175592, 2937,
    274256, 4530, 37759, 138859, 37816, 41822, 3063, 218258, 83912, 319615, 289117, 125129,
    252796, 251936, 73227, 190016, 198117, 65335, 23896, 23940, 274560, 65546, 14956, 319628,
    319643, 209140, 203756, 109723, 249060, 113780, 56960, 182728, 282110, 123304, 319660, 226704,
    235461, 252962, 16652, 277418, 57211, 223871, 226873, 7444, 318319, 183008, 262538, 114621,
    206299, 317000, 149532, 256394, 44658, 213782, 202071, 90203, 166407, 318766, 297372, 238963,
    301491, 104357, 90397, 162243, 259472, 298613, 293801, 162413, 183250, 184277, 243654, 115237,
    297486, 90771, 319679, 309877, 258668, 171678, 49403, 253651, 203031, 162961]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [81882, 25434, 47073, 28276, 211193, 58957, 230852, 70264, 53, 115849, 85355, 163157, 25928,
    277661, 8570, 79301, 33508, 52764, 21477, 284613, 29610, 74709, 228206, 70454, 102376, 70895,
    52424, 168046, 110982, 75918, 217489, 74598, 26021, 145636, 70469, 204123, 166491, 288997,
    47762, 166673, 35987, 108616, 97036, 91471, 87247, 96489, 229410, 36005, 184202, 199338,
    40339, 145881, 120849, 83920, 139203, 244077, 219796, 186331, 291946, 273414, 308614, 203728,
    319695, 297031, 165206, 178749]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [41, 115821, 20221, 141167, 20311, 47073, 51803, 75821, 59052, 81940, 75850, 85355, 60331,
    25412, 153978, 92487, 169548, 152140, 33549, 70090, 70392, 52614, 123785, 82934, 93431,
    166491, 269246, 284612, 86144, 23086, 40176, 3632, 62206, 145606, 45938, 76138, 70465, 229300,
    39960, 204705, 230459, 120401, 48778, 152107, 47762, 253973, 100544, 104966, 169563, 3699,
    87247, 185382, 158604, 259630, 4452, 12818, 206806, 152654, 37788, 159063, 219796, 290807,
    23916, 243008, 16611, 278605, 307983, 57438, 57452, 134239, 106654, 255790, 251444, 189133,
    18610, 90625, 18953]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [25434, 141167, 20221, 28276, 211193, 59052, 8570, 115849, 59033, 51803, 85355, 102376, 218171,
    163157, 217489, 26021, 25928, 28569, 203288, 169548, 74709, 228206, 33549, 153978, 151202,
    287533, 21477, 3417, 152036, 29610, 75918, 121685, 168046, 28918, 93431, 32484, 53471, 2381,
    40203, 146463, 40339, 102565, 9307, 145636, 107499, 70469, 82934, 230459, 166673, 108616,
    118731, 11939, 37404, 271077, 87247, 185382, 259630, 184202, 63485, 175807, 184627, 12818,
    152654, 37788, 4644, 299275, 219796, 318793, 221874, 218815, 186331, 318893, 314006, 194628,
    16615, 278605, 57438, 114393, 215596, 226971, 187695, 313733, 222310, 301816, 166417, 68521,
    18024, 106654, 165206]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [81882, 41, 20090, 141167, 230852, 75821, 47073, 20221, 20311, 277661, 163157, 93275, 53, 28446,
    81940, 60331, 152140, 228206, 8452, 25412, 166491, 75918, 217489, 20800, 47630, 59579, 70469,
    231282, 284612, 39983, 253973, 29610, 108616, 62123, 104745, 37404, 229410, 4452, 251452,
    18953, 69253]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [35093, 41, 79156, 20137, 25300, 8150, 20179, 32234, 27267, 35165, 71, 20221, 141167, 115777,
    8216, 115821, 75821, 69995, 82188, 91141, 28487, 92987, 70001, 49457, 51785, 27290, 8358,
    8425, 95128, 109873, 59225, 393, 32870, 82783, 48041, 190698, 272310, 355, 25412, 153978,
    8749, 198428, 235685, 70285, 75850, 50753, 26040, 70396, 70674, 70090, 151789, 294339, 206572,
    70670, 79278, 222693, 104500, 20553, 213640, 145406, 110374, 59714, 92487, 118249, 28620,
    33694, 224065, 217667, 218197, 123785, 185692, 92419, 51460, 53568, 52806, 27672, 93043,
    39600, 103077, 21430, 70465, 230689, 70847, 82934, 21021, 269246, 280412, 285090, 163808,
    258779, 157845, 151586, 296880, 91674, 29430, 47328, 1278, 109996, 96034, 85372, 52511,
    143030, 219311, 141340, 271202, 77183, 101755, 229300, 86144, 242100, 151888, 61341, 278116,
    214204, 232032, 11213, 163393, 55770, 40571, 169563, 22548, 54750, 183702, 138610, 32045,
    194296, 48874, 62206, 185382, 95653, 278142, 26841, 193499, 175366, 26928, 63678, 27405, 8981,
    173697, 198853, 154372, 156506, 39960, 61897, 190616, 198945, 305205, 10129, 110740, 100513,
    272388, 13088, 219463, 100669, 29704, 217711, 172060, 62123, 199554, 194061, 97077, 181006,
    303755, 13790, 37404, 105040, 13191, 119872, 3616, 12105, 105072, 294992, 166224, 208557,
    158604, 146348, 83194, 194426, 111643, 166788, 4136, 4155, 4966, 77695, 2937, 12826, 141439,
    54191, 55647, 158845, 155058, 274272, 219796, 307864, 218815, 200224, 190016, 303870, 23916,
    283642, 236500, 123325, 243008, 235915, 252019, 236749, 161536, 275292, 226880, 288321, 27100,
    319192, 39065, 234081, 58196, 106640, 251444, 189133, 18660, 247555, 90625, 50673, 221235,
    241581, 18953, 34964, 115388, 310551, 319696, 211888]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [58941, 35861, 51803, 59052, 35531, 49451, 32251, 25469, 28446, 115935, 214118, 32775, 35127,
    79601, 997, 93431, 197999, 45736, 60375, 85355, 166491, 25513, 109832, 20427, 51830, 163326,
    168803, 74913, 229090, 154987, 184566, 74655, 673, 9307, 121685, 21293, 183673, 120649,
    163298, 84921, 86302, 214409, 80892, 216901, 182065, 56018, 23561, 112372, 175557, 199314,
    118374, 29954, 37816, 319615, 198117, 73802, 307983, 17228, 308376, 149898, 270494, 238963,
    299534, 127493, 183250, 184277, 273683, 162943]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 228158, 145123, 49818, 8394, 245078, 35861, 8162, 25800, 35531, 184430, 143019, 74790,
    211142, 28500, 52136, 525, 85355, 229090, 98, 219, 115935, 26346, 157614, 107504, 20427,
    74655, 82923, 120649, 184484, 84921, 22232, 47471, 33811, 143827, 219476, 22669, 147165,
    199314, 300475, 318819, 266787, 200056, 65231, 17228]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [8, 228158, 145123, 51803, 8394, 32251, 25800, 211142, 28500, 75893, 95480, 143019, 525, 163298,
    229090, 20427, 163322, 82923, 26346, 84921, 74655, 121685, 60375, 183673, 21421, 157614,
    61211, 138270, 47471, 22387, 124652, 29755, 143827, 23561, 225040, 147165, 300475, 91990,
    307983, 189094, 17228]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [8, 228158, 51803, 8394, 32251, 20877, 35531, 35861, 25469, 25800, 184430, 28500, 52136, 28446,
    217498, 115935, 51830, 85355, 163298, 219, 240404, 104148, 74790, 32775, 23086, 25513, 81940,
    74655, 997, 163326, 60375, 183673, 20881, 184484, 74913, 1838, 47471, 61611, 219476, 23561,
    22669, 147165, 199314, 118374, 37816, 161270, 306630, 44266, 149898]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [35093, 20137, 74534, 8150, 115849, 48291, 141167, 32251, 20221, 82188, 59052, 69995, 49457,
    51803, 49451, 35127, 47958, 59033, 59225, 198533, 355, 95128, 736, 153978, 214118, 80384,
    25412, 8749, 27510, 240404, 33549, 75850, 193232, 116027, 138158, 102646, 198610, 204295,
    32684, 393, 70392, 197999, 94172, 25721, 247940, 104462, 45736, 240469, 206572, 168068, 36706,
    287157, 80493, 93431, 9307, 121685, 39600, 21421, 60044, 236938, 79601, 102408, 145406, 1563,
    287533, 59863, 207808, 75118, 75949, 71893, 59392, 60375, 244784, 232077, 213640, 70689,
    185692, 79278, 28603, 249178, 163322, 27672, 52930, 95989, 174732, 269246, 169548, 20427, 997,
    50899, 93047, 47283, 123785, 163298, 70469, 82934, 218650, 84921, 146727, 151888, 61341,
    48778, 168976, 154711, 10198, 55770, 219569, 72747, 175654, 92528, 20881, 230689, 173697,
    156506, 198073, 10295, 141486, 86144, 198959, 138270, 11794, 119108, 214204, 163812, 157845,
    71949, 172023, 53662, 146216, 47665, 154987, 80653, 86308, 169563, 158247, 37404, 120729,
    184566, 116630, 62192, 62216, 103231, 3792, 185382, 167321, 158604, 107680, 274141, 77695,
    26928, 244782, 208351, 116713, 101028, 37788, 46504, 3063, 55647, 146663, 61844, 27405, 22159,
    47328, 131347, 96268, 271202, 32484, 137832, 229090, 241944, 214409, 13088, 100792, 157950,
    29704, 80888, 217711, 118747, 86388, 97077, 107790, 80900, 232214, 181006, 303755, 13167,
    13790, 277951, 29755, 13191, 167200, 37001, 3650, 123199, 13871, 188467, 294992, 124726,
    53867, 158591, 208557, 199268, 146348, 225016, 80959, 97347, 232572, 23561, 279458, 50269,
    225040, 21968, 131969, 77327, 175807, 213603, 156472, 248386, 86665, 253463, 249841, 249909,
    276068, 132003, 41504, 63558, 2937, 12818, 37136, 73058, 37816, 299275, 252796, 159063,
    219796, 223932, 290807, 307864, 73227, 318793, 221874, 239570, 218815, 200224, 98374, 299921,
    314006, 139531, 23916, 220102, 65546, 319628, 15156, 88119, 91990, 269953, 267405, 226704,
    236413, 235461, 243008, 181315, 252019, 16615, 134129, 236749, 305616, 313000, 307983, 134239,
    183008, 275442, 319723, 39065, 283986, 226971, 284022, 273082, 17228, 114621, 317004, 277879,
    213782, 114828, 24791, 222310, 267585, 301816, 215748, 129676, 58196, 238963, 253088, 255790,
    104357, 316272, 171292, 210411, 251444, 68866, 127493, 189133, 18610, 183250, 18660, 127583,
    279007, 313665, 90796, 202721, 256497, 108424, 207776, 313219, 273683, 19278, 289847, 69732,
    203110, 297567, 135284]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [58941, 84750, 27238, 140, 27267, 35165, 91141, 27445, 25469, 20523, 102376, 70001, 70102,
    25386, 203166, 525, 115935, 26040, 32870, 36552, 271488, 21477, 102565, 109873, 1386, 47417,
    47232, 74709, 673, 54246, 75993, 185631, 151007, 3417, 217489, 75046, 76136, 207825, 243999,
    3518, 237602, 25816, 1401, 145636, 1278, 110374, 21293, 151789, 48540, 71777, 296494, 83468,
    10891, 204167, 152036, 74781, 61442, 28990, 53568, 166673, 204676, 11939, 102940, 56018, 4966,
    29412, 50031, 96034, 107499, 60138, 82273, 84772, 81933, 141340, 22232, 189054, 85865, 53471,
    40203, 35317, 36953, 138631, 86041, 184855, 105072, 259630, 147650, 146463, 260784, 152535,
    154174, 102174, 156556, 93530, 218568, 118374, 41822, 289117, 190016, 303870, 319642, 182728,
    304438, 252962, 309160, 215521, 215596, 149532, 315121, 166407, 308376, 35813, 18024, 243465,
    90397, 115108, 165206, 184277, 78886, 78981, 162943, 298368]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [41, 84750, 79156, 25300, 115777, 27267, 115821, 35165, 92289, 91141, 140, 211142, 145123,
    32234, 79181, 27284, 272310, 190698, 525, 271502, 70001, 70102, 203204, 8358, 32870, 82783,
    48041, 60331, 33305, 39659, 70090, 102607, 218197, 168769, 151789, 257581, 8425, 8451, 217667,
    82923, 1278, 75993, 109996, 26346, 107499, 70847, 92419, 222695, 51468, 50165, 190608, 278116,
    61124, 40571, 175366, 20553, 95480, 245996, 110374, 198853, 154372, 141340, 77183, 229300,
    61211, 53471, 71417, 137804, 100513, 163393, 272388, 129931, 100669, 142701, 54750, 135452,
    184855, 183720, 105072, 4155, 4966, 62563, 147165, 63678, 300475, 190016, 147903, 303870,
    307132, 234085, 319736, 106640, 99019, 300131, 221235, 18953, 319074]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [84750, 25288, 25300, 27238, 140, 92289, 129777, 272310, 70001, 211142, 27290, 20523, 525,
    25929, 20553, 102376, 271502, 217667, 82783, 313, 74709, 70407, 26040, 673, 39659, 184940,
    102565, 36552, 54246, 168769, 22191, 51468, 21477, 79239, 145636, 1435, 76136, 70847, 129317,
    80478, 204676, 11890, 8425, 49544, 82923, 9684, 107499, 52614, 204616, 84772, 168732, 52181,
    70655, 50165, 47758, 71133, 40498, 257581, 154731, 47763, 247993, 278028, 172365, 86033,
    166235, 86602, 56018, 33273, 38772, 21367, 266627, 258766, 229300, 61211, 168449, 71777,
    77427, 135953, 53471, 137804, 100527, 87201, 166673, 40571, 196938, 230909, 261586, 129935,
    36953, 199796, 142701, 54840, 181532, 72117, 193476, 229435, 4155, 4240, 295219, 175366,
    139008, 139044, 185520, 249602, 105409, 286279, 87141, 41808, 146647, 269450, 181095, 287140,
    186302, 147903, 225575, 318274, 307132, 244207, 215596, 234085, 285053, 134534, 227055,
    307554, 300063, 243465, 171320, 115108, 190322, 300131, 74218, 58735, 189698, 91066]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [41, 79156, 58941, 25300, 27238, 115821, 70001, 35165, 91141, 27267, 27445, 8358, 25469, 115777,
    203166, 27290, 109873, 266578, 115935, 8216, 82783, 92987, 203204, 673, 222695, 60331, 70102,
    32870, 48041, 26040, 217667, 75046, 85355, 75993, 218197, 237026, 70847, 75821, 70090, 21293,
    151789, 266594, 50165, 74913, 10891, 53568, 137804, 253973, 4966, 50031, 1401, 1278, 109996,
    110374, 8981, 118249, 81933, 168803, 198853, 141340, 77183, 101755, 229300, 75213, 189054,
    278116, 110796, 47762, 163393, 272388, 22548, 54750, 37377, 32045, 138631, 91464, 184855,
    105072, 3632, 3724, 182065, 56018, 4155, 118374, 54187, 41808, 319615, 274272, 190016, 303870,
    198117, 182728, 277418, 226873, 161536, 57438, 318319, 234081, 308376, 149898, 243465, 184277,
    213436, 221235, 18953, 162943, 272259]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [35093, 41, 47073, 58941, 20137, 27238, 8150, 35861, 35165, 71, 27267, 25469, 141167, 20221,
    32251, 8216, 115821, 115777, 91141, 75821, 70001, 35548, 20311, 27290, 35531, 28446, 109873,
    8859, 70102, 95128, 184430, 81940, 51830, 48041, 214118, 240404, 32684, 197999, 25513, 26040,
    49457, 8749, 115935, 70090, 530, 198428, 294339, 231907, 36432, 79251, 32870, 247940, 70392,
    94172, 673, 222693, 91193, 168803, 118249, 231282, 82783, 32775, 39675, 75046, 221596, 166491,
    25412, 60375, 92487, 103077, 183673, 151789, 163298, 25995, 20881, 79278, 203288, 85865,
    198641, 27672, 47417, 45938, 70689, 85355, 120649, 70465, 74913, 86144, 122080, 278116, 23086,
    40176, 152140, 241944, 29659, 182065, 287536, 74655, 997, 100404, 163326, 52806, 145606,
    47328, 1278, 232077, 52489, 52614, 21293, 81933, 92419, 101755, 229300, 39960, 1838, 232032,
    71893, 163393, 100544, 10198, 237602, 54605, 104966, 214409, 48874, 62206, 62216, 204829,
    216901, 185382, 95653, 22669, 208235, 4530, 152654, 260738, 20427, 432, 29412, 50031, 22159,
    76138, 39600, 1563, 173697, 141340, 269246, 77183, 26446, 181975, 284612, 204705, 204167,
    214204, 189901, 166655, 47762, 75405, 86302, 246368, 272388, 61609, 13092, 100792, 219463,
    22548, 62123, 97077, 37377, 13790, 184855, 212999, 105072, 3650, 3699, 169103, 294992, 218488,
    87247, 263464, 158604, 26849, 56018, 23561, 4155, 120757, 259630, 208581, 218572, 118374,
    63982, 29962, 37816, 4644, 54191, 41808, 55647, 55664, 319615, 274272, 219796, 232644, 307864,
    125203, 198117, 249060, 113780, 56960, 304440, 123304, 243008, 212757, 161536, 27100, 134239,
    264566, 319192, 273082, 234081, 308376, 149898, 17832, 106654, 238963, 255790, 299534, 251452,
    128825, 189129, 183250, 184277, 90625, 221256, 69126, 309218, 18953, 162943, 185509, 162961,
    79129, 319755]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [81880, 20090, 93275, 203166, 69902, 230852, 25277, 51566, 45736, 35127, 277661, 69995, 228206,
    79601, 154987, 303, 70116, 20800, 75850, 271488, 59579, 39983, 104745, 276732, 138631, 40650,
    301491]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [79156, 32234, 20179, 93275, 20877, 69983, 28487, 49451, 52136, 82188, 355, 109832, 70674,
    75850, 104148, 70670, 33694, 35127, 69995, 20800, 50753, 217667, 163808, 20553, 224108,
    188278, 8981, 59579, 85372, 21430, 28620, 70847, 39983, 305205, 47471, 151586, 169563, 172060,
    303755, 276732, 79980, 65231, 133981, 262443, 272039, 190280, 57904, 44931, 298890]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [20090, 25277, 51803, 25386, 59052, 93275, 203166, 355, 82188, 45736, 75850, 50753, 393, 35127,
    69995, 79601, 153978, 25929, 271488, 266594, 285090, 154987, 25619, 237026, 305205, 280334,
    163808, 151586, 169563, 100807, 303755, 138631, 225040, 2937, 262443, 262538, 301491, 104357]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [81880, 20090, 93275, 203166, 69902, 20877, 25277, 51566, 217149, 277661, 25929, 287163, 35127,
    69983, 52136, 154987, 70116, 20800, 230873, 109840, 76003, 39983, 190724, 151586, 169563,
    214217, 276732, 44931]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,7,7) (0,1,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,5,5) (0,1,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,7,5) (0,1,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,5,7) (0,1,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,3,3) (0,1,1) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,3,3) (0,1,1) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,1,1) (0,1,1) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,3,1) (0,1,1) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,1,3) (0,1,1) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,1,1) (0,1,1) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,7,3) (0,1,1) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,5,1) (0,1,1) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,7,1) (0,1,1) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,5,3) (0,1,1) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,3,1) (0,1,1) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,3,7) (0,1,1) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,1,5) (0,1,1) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,3,5) (0,1,1) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,1,7) (0,1,1) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,1,3) (0,1,1) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (2,1,4) (2,1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-1,-1) (0,1,1) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-3,-3) (0,1,1) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-1,-3) (0,1,1) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-3,-1) (0,1,1) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,-1,-1) (0,1,1) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-5,-5) (0,1,1) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-7,-7) (0,1,1) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-5,-7) (0,1,1) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-7,-5) (0,1,1) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,-3,-3) (0,1,1) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-1,-5) (0,1,1) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-3,-7) (0,1,1) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-1,-7) (0,1,1) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-3,-5) (0,1,1) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,-1,-3) (0,1,1) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-5,-1) (0,1,1) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-7,-3) (0,1,1) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-5,-3) (0,1,1) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-7,-1) (0,1,1) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,-3,-1) (0,1,1) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (2,1,4) (2,-1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,7,-1) (0,1,1) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,5,-3) (0,1,1) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,7,-3) (0,1,1) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,5,-1) (0,1,1) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,3,-1) (0,1,1) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,3,-5) (0,1,1) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,1,-7) (0,1,1) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,3,-7) (0,1,1) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,1,-5) (0,1,1) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,1,-3) (0,1,1) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,7,-5) (0,1,1) R04.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,5,-7) (0,1,1) R04.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,7,-7) (0,1,1) R04.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,5,-5) (0,1,1) R04.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,3,-3) (0,1,1) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,3,-1) (0,1,1) R04.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,1,-3) (0,1,1) R04.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,3,-3) (0,1,1) R04.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,1,-1) (0,1,1) R04.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,1,-1) (0,1,1) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (2,1,4) (2,1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-1,7) (0,1,1) R04.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-3,5) (0,1,1) R04.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-1,5) (0,1,1) R04.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-3,7) (0,1,1) R04.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,-1,3) (0,1,1) R04.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-5,3) (0,1,1) R04.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-7,1) (0,1,1) R04.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-5,1) (0,1,1) R04.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-7,3) (0,1,1) R04.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,-3,1) (0,1,1) R04.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-1,3) (0,1,1) R04.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-3,1) (0,1,1) R04.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-1,1) (0,1,1) R04.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-3,3) (0,1,1) R04.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,-1,1) (0,1,1) R04.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-5,7) (0,1,1) R04.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-7,5) (0,1,1) R04.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-5,5) (0,1,1) R04.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (2,1,4) (8,-7,7) (0,1,1) R04.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (2,1,4) (4,-3,3) (0,1,1) R04.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (2,1,4) (2,-1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,0,0) (0,1,1) R04.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (2,1,4) (1,0,0) (0,1,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo3.R04.PosX

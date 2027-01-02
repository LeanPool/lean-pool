/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R04Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R04.PosX
/-- Packed bitset 0 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask0 : Nat := sunMask% [
  "bdf99989899989898989899g13/bbafabfb89cff99b89c9b9b98d8bf8cd8988ffffffd98d8f89899889898",
  "fafabfbefcdcefffddfffffff17ff1701a91f99a98f01a10g13/33e32f07b106cfefce99f9ae01a3f601a1",
  "86ffa9fe01a5ff11b1f7a1a1062faba78fa98ef7e54f81a126d5fd19cd999af19101c1f10g14/3b363c7d5",
  "44c19300c999a8d19328c191f0cf91f0c197a0c19108c19526e7b3a3fffffff3b76fc191205fff1b11dff3",
  "ffffff01ff0g13/33ef630bcf0f8fcfaa4fdf6623eff22fefa20fcff245cfdf05ff0281cf8227effb0fcf0",
  "affffff89cfaaa5f9f2818130c1cf2181812g13/b3a323839121818324899120c383208181a1bf81f081c5",
  "b0898120818120a7a3af8f81a0f3896fc5c56445fff445ff74c7f5654ff56g19/47ff64c5f767cdfdfe55f",
  "7e455f5f5cffdfccdfdecdff577c5fd6c7ff7f7fff575ffffffd5f56415fd08ffffffd5d55dg18/33e32b1",
  "3e128ffffff17d12a11c30811c1889fe1f8ffffff11c10991c10837e3bb1fc148f3ff4ffff128c5ffc4ffe",
  "fdcf5c7c547c7cg13/77e7ef67effec5c7c44fd7e6f5d7d545c7c5ffffff67e7e645c7c4e5c7cc6fefef4f",
  "d7e4f7c7cfc5c7e46ffba22be3f6abe3a37be3g20/afe3a2abf3a22bf7a22be3a62befa22fe3f22be7a2ff",
  "ffffefe3a63ff3b32fe7a6ffffffabe3a2ddfddd99999999b9999b999g15/bfbb9b9999ffffff9999b99d9",
  "f99f99b999f99fdffffff999999dd999fbfbbbbfffffffbbbff9999bb8ffbf8c98bf8898bfff98bg14/bba",
  "bfbffffffbbbbffa99bfc898bf8f98fffafaffa899ff8f98bffffffffafaffbdfdffdfb8bffc98bf825f90",
  "cb9dbfda9830d21850g13/33e3af23810ce18f0c25912c218fff29818e2fa1fc21858f2f810ca1f10d27af",
  "bffffffff381cfffffff05ff60098f50f19f51119f5g13/bbafefcb8fc8858f40019f6001ff40418fd00ff",
  "ff0018fc0018f50c18f4227ffe30f8f42f38f4ff58fe045ff0d218f15899d8f8989cg13/b3b3371391f581",
  "a3054f912523a32701a1858f83f7018585f5e5c5a1810727b3a74f8105f3914f818125f5f911f38132f981",
  "05f1c10g20/b8180f98b89f1f320f3b332f185f0ff81f0f1c580f38102f3a3f2fffbabfff100f3814ff181",
  "38affbaa818132b3b3b38999ag13/b7e32393913381f3228f9f22c5c32281c5a28f81f2c5c5efc5c566fff",
  "ffff7a3a38ff162f3816f8181228df9ba9b999b898b9ba9cbdg13/bfbbbb8b89ba898f9aa9b9baf9cb9a89",
  "899a8fe9fb8d8f9a8b899b99999fafabbbfffffffb89df898dba2dff85898fd3cddfc5298g15/3bafa31b8",
  "f81898f81099fa1098fcf4dcfc50f8ff1898f854dcfc5898f812fafa3ff8f81fbffef898fa155fdf555d5f",
  "5d5d7f5d5d5g14/77f7ff57ddfdd7d7f555d5f555f7f755d5f5dfddfd57dff555d5f5d5dff577f7f75fd5f",
  "5ffddffd5d7f5cdffceffefffcfcfcfefefeg19/cfcfcccdffccddffecfddfccefefeecfcffccfcfccffff",
  "ffdddfddefefefcfcfccffcfffcdcfee8df9aaf38112a3a32ff181g14/33b32f8381c28983020191af1183",
  "0295f1930f81f3ffffffc9898af3c14227a3a30f9102f3814fb3bf339df9515193519991d1f19d7g13/33f",
  "37f1b915199d373ffffff119b519599ff1f99f95f95d51191f191d171f7b3ff1ff153f3b15ff3997105f9f",
  "881811881812f23e32g13/33b33f0b81488187080191ac27a3aaffffff2f81f8ffffff198108f181083fb3",
  "bb0ff148f7c54ff1913b05fbf801c11485c91101c1dg14/3f3f3e7e7f6a7e33201d13045c75401c190ffff",
  "ff41d79001c1f0f3e33237f3b30fc314ffc15f81c130"]

/-- Packed bitset 1 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask1 : Nat := sunMask% [
  "9df99989899989898989899g13/bbafabfb898ff99b898999b9898bf8898988ffffff998d8f89899889898",
  "fafabfbcfcdcefffddfffffff15ff1701a11f99a98f01a10g13/33a32f03b106cfefce99f9ae01a3f601a1",
  "86ffa9fe01a5ff11b1f781a1062fa3a78fa98ef7e54f81a126d5f911c99998f19101c1f10g14/3b323c7d5",
  "44c19300c999a8d19300c191f0cf91f0c19580c19100c19102e7b3a3fffffff3b36fc191201fff1311dff3",
  "ffffff01ff0g13/33ef2303cf0f8fcf8a4fdf6623eff22fefa20fcff245cfdf01ff0281cf0227eff30fcf0",
  "2ffffff89cfaa85f9f0818130818f2181812g13/b3a3238391218183208191208183208181a19f81f08185",
  "b0818120818120a7a3af8f8120f3816fc5c56445fdf445ff74c5f5654ff56g19/47ff64c5f765cdfdfc55f",
  "76455f5f5cffdfccdfdec5ff577c5f56477f7f7fff575ffffffd5f56415f908ffffffd5d55dg18/33e32b1",
  "3c108ffffff11d12811c30811c1881fc1f8ffffff11c10991c10837e3bb1fc108f3ff4ffff12845ffc4ffc",
  "fdcf5c7c545c7cg13/77e7e767e7f6c5c7c44fd7e4f5d7d545c7c5ffffff67e7e645c7c4c5c7c467efef4f",
  "d7c4f7c7cfc5c7e42ffba22be3b2abe3a33be3g20/2be3a2abf3a22bf3a22be3a22befa22fe3f22be7a2ff",
  "ffffabe3a23ff3b32fe3a2ffffffabe3a2ddfddd99999999999999999g14/bbfbb9b9999ffffff9999b999",
  "9b99f999999f99f9ffffff99999999999fbfbbbbfffffffbbbff9999bb8ffbf8898bf8898bf9f98bg14/bb",
  "abfbffffffbbbbff899bf8898bf8f98bffafaffa899ff8f98bffffffffafaffbdfdffdfb8bff898bf825f9",
  "0cb999fda1810d21810g13/33a32f23810ca18f0c21912c218fff21818e2f81fc21858f2f810ca1f10d27a",
  "fbffffffff3814fffffff05ff40018f50f19f51119f5g13/bbafef8b8fc8818f40019f6001ff40018fd00f",
  "fff0018fc0018f50818f4227ffe30f8f42f38f4ff18f6005ff05018f1589998d89898g13/33b3371391f58",
  "183050f912523a3270181850f81f7018585f5c54581810727b3a70f8105f3914f818125f5f911f18110f18",
  "101f1810g20/38100f98b89f1f120f3b332f181f0ff81f0f18580f18102f3a3f2fffbabfff100f3814ff18",
  "130affbaa818132b3b3338999ag13/b3a32393913381f3228f9f228183228181a28f81f2c5c5efc5c566ff",
  "fffff7a3a38ff122f3816f8181228df99a99999b89899b89899g13/bbbbbb8b899a898b9a8999baf98b9a8",
  "9899a8f89fb898d9a89899b99999fafabbbfffffffb89df8989ba0dff81098f91cddfc5098g15/3bafa31b",
  "8f81898f81099fa1098f8f4dcfc50f8ff1098f814dcfc5898f812fafa3ff8f81fbffef898fa155fdf555d5",
  "f5d5d5f555d5g14/77f7f757d5f5d5d7f555d5f555d7f555d5f5dfddfd55dff555d5f5d5dff577f7f75fd5",
  "f5ffddffd5d5f5cdffccffefffcfcfcfefefeg19/cfcfcccdffccdddfecfddfccefefeecfcffccdcfccfff",
  "fffdddfddefefefcfcfccffcfffcdcfee8df98af18112a3a32ff181g14/33b32f03810281830201912f118",
  "30211f1930f81f3ffffff89898af1810227a3a30f9102f3814fb3bf3315f951119151919151f1915g13/33",
  "b37f139151919351ffffff1193511191df1f91f11f95d11191f1919151f7b3ff1ff153f3915ff1917105f9",
  "f801811881810f23a32g13/33b33f03810881830801912823a32affffff0f81f8ffffff118108f1810837b",
  "3bb0ff108f7c54ff1913b05f9f001c11081c11101c11g14/3f3f367e7f6a3e33201d13045c75401c190fff",
  "fff01d59001c1f0f3e33237f3b30fc110ffc15f81c130"]

/-- Packed bitset 2 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask2 : Nat := sunMask% [
  "fffffdfff9f9ffdbfdg27/9ffffdbf9fffff9fffffeffd9f9fffffffffdg25/efffdg20/bfbfffffbg15/3",
  "fefffbfffffeg11/afffff3g23/afag158/bg24/bg11/bffffaffffffbffffag36/bffffbffffffbffffag",
  "125/eg41/7fffff7g11/eg51/7fe3ffffaffffffdfddfdg18/3ffbff7ffbfaffffff3ffffb5fdffdg26/ef",
  "ffffffff3feffag12/cffff6fffffffff7f5eg23/7ffffefff7fccfdffffff7fd5ff7fdffffffefeffffff",
  "fffefeffdffffff6ff7f7fff7ffffffff6ffff3fff7f7ffeff7ffeg21/bffbf3effffe6ffff62ff3fe2fff",
  "fbffffff7g11/efefffffffffaffff6ffffffbff3fbffffff9fdffbdffdg22/bfffdffffbg12/9ffffbffd",
  "g21/dg23/bffbfbeffffedfebf8dfcfffffag15/bfabffffffffbfbfffbf9ffdg18/eg35/cffffaaffffcb",
  "ffffdbf9bfdafeg21/bffffcef8fffffffffaf9fffff8ffeffffffefeg14/dg15/dffffffff0ffff01fcff",
  "fffffffbfbg15/bfffffdffff89f8ff80f9ff01ffff87f9ff9ffffffdg13/ag14/3ffbffffffff85fffff7",
  "fcffdff9fffffeg17/bfff7ffff7ffeff75fdff57fbfffdfaffdffffff7feg11/ag17/bfffdffffdffffff",
  "ffcdfefff7f7ffeg26/effcffffffff7ffffffffeffeg33/7f6fffdfffff7feefffffdfdffaffbff7ffbg2",
  "1/dffff3dffff7ffffffefdffeeffffaffffffffdg21/effffaffbfffffffffeffffeffffffeffbg23/bff",
  "fffdfffffffbeffffffffbfafffffeffffffeg40/afffffdg11/dg29/dffffffffbffbg20/eg11/affdfff",
  "fffffeffbg144/dfcfffefeg27/cffffcfffffcffdffcefeffeffffffffcfffffffffdffffdg11/effffff",
  "cffffefffffffff5fffff7g23/7g11/7g17/5g35/7g139/9ffd5fdffb3g23/7fffff1fbffdffdffffffffb",
  "3fbg29/dg21/3ff5fffff3fe3f6ffc9f7ag28/6afe3f25fdfff4fd7feffcffaffffffeg23/2fe7f6fff1ff",
  "cff7fb"]

/-- Packed bitset 3 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask3 : Nat := sunMask% [
  "g15/bg29/bfffffbfbfffffbfffffffffbfbg341/bg11/bg41/bg11/bg125/eg41/7fffff7g65/e7ffffeg",
  "30/7fffff7ffbfeffffffbg47/bfeffeg12/dffff7fffffffff7f5g36/dg50/7f7fff7ffffffffeffffbff",
  "ffffffefffffeg21/bffbffeffffeeffffeaffbffag35/affffefffffffffbfbg12/dffdg26/dg17/dg29/",
  "dg29/effffeffffffdfcfffffag17/bbg14/bffffdg18/eg35/dffffaaffffcffffffbf9ffdafeg21/bfff",
  "fdef8g17/affeffffffefeg30/dffffffff0ffff8g12/bfbg21/dffffc9f8ff88ffff09ffffag12/dg31/b",
  "ffffffff85g13/9fffffeg17/bfff7ffff7ffeff7ffffffffbfffffafffffffff7feg11/ag17/bfffdg20/",
  "7f7ffeg26/effcffffffff7ffffffffeffeg33/7f7fffdffffffffeg16/7g35/7ffffffefffffeg53/efff",
  "feffffffeg26/bg13/beffffffffbfafffffeffffffeg40/afffffdg11/dg29/dg11/bg194/efffeg29/cf",
  "fffcfffffcffdffeefeffeffffffffcg33/cffffeg245/9ffffffffbbg23/7fffff1ffffdffdffffffffbb",
  "fbg51/3ffdg13/d9g35/3f3dg16/bg42/dffffb"]

/-- Packed bitset 4 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask4 : Nat := sunMask% [
  "fffffffffbffffdbfdg27/9ffffdff9fffff9g21/dg29/dg20/bfbfffffbg15/3fefffffffffeg11/affff",
  "f7g23/afbg158/bg41/bg65/bg125/eg41/7fffff7g66/3ffffaffffffffddfdg18/3ffbfffffbfaffffff",
  "7fffff7fdg41/effeg12/dffff7fffffffff7f5g36/dg50/7f7fff7ffffffffeffffbffffffffeg27/bffb",
  "ffeffffeeffffeafffffeg23/eg16/effffffbffbg14/dffdg44/dg29/dg29/effffeffeffbffefffffeg1",
  "5/bfbbg14/bffffdg18/eg35/effffbaffffcffffffbfdbfdg24/bffffcefcfffffffffafdfffffeffefff",
  "fffefeg39/0ffff0bg11/bfbg15/bfffffdffff8df8ff80ffff09g17/dg13/bg17/bffffffffb5g13/9g23",
  "/bfff7ffff7fffff75ffff57fbg15/7g13/bg17/bg24/7f7ffeg29/cffffffff7ffffffffeffeg33/7f6ff",
  "fdfffff7g134/eg40/beg16/effffffeg46/dg11/dg29/dg11/bg194/efffeg29/effffcfffffcffdfffef",
  "effeffffffffcg33/eg260/bg23/7fffff1fbffdg11/bbg53/3ffdg13/d9g35/3ffdg50/7fffffdfffffff",
  "f"]

/-- Packed bitset 5 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask5 : Nat := sunMask% [
  "fffffffffbfbffdbg29/bffffdffffffffbfffffffffbfbg299/bg53/bg41/bg11/bg167/7fffff7g11/eg",
  "51/7fe7ffffeg30/7ffffffffbfeffffff3g49/effeg12/cffff6fffffffff7f5g29/effffffdfdg33/eg1",
  "4/7f7fff7ffffffff6ffff3g14/eg21/bffbffeffffe6ffff6affffe2g11/7g28/6fffffffff3fbg12/dff",
  "dg104/effffeffeffbffefffffag17/bbg14/bf9ffdg18/eg41/bffffdbfffffbf9ffdg24/bffffcefcg17",
  "/afffffffffefeg39/0ffff0bfefffffffffbfbg21/dffffc9f8ffc0f9ff0fffffag26/bg14/3g11/85g13",
  "/9g23/bfff7ffff7fffff75fdff7ffbfffffbfffffffff7g13/bg21/dg13/effffff7f7ffeg29/cfffffff",
  "f7ffffffffeffeg33/7f7fffdffffffffeg13/bff7ffbg26/7fffff7ffffffefffffeffffeg35/ag12/eff",
  "ffeffffffeffbg23/bg14/effffffffbfafffffeffffffeg40/afffffdg41/dffffffffbffbg20/eg23/ef",
  "fbg146/efffeg29/effffcfffffcffdffeefeffeffffffffdg33/effffeg69/7g35/7g139/9ffffffffb3g",
  "23/7fffff1ffffdg11/bbfbg51/3ffdffffffffbffffc9f7eg28/6efe3f7dfdg11/effaffffffeg32/bffd",
  "ffffb"]

/-- Packed bitset 6 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask6 : Nat := sunMask% [
  "g17/dg35/dfffffdg96/7fefffffffffeg11/efffff7g23/efeg200/eg65/eg125/eg41/7fffff7g65/e7f",
  "fffeg30/7fffff7ffffeg14/dg29/eg11/effeg17/7fffffffff7f5g24/7ffffffff7fdg41/dfffffffff7",
  "f7fff7ffffffffeg13/eg33/effffeeffffeefffffeg35/effffeg18/dfdffffffdg44/dg29/dg29/effff",
  "efffffdg47/dg18/eg35/effffeeffffcfffffdffdffdffeg26/cefcg17/effeffffffefeg14/dg15/dfff",
  "fffff4ffffcdg35/dffffcdfcffccffff4dfffff7g11/dg40/c5fffffffcffdffdfffffeg21/7ffff7ffef",
  "f7g14/efffffffff7feg11/eg21/dg13/dffffff7f7ffeg26/effcffffffff7ffffffffeffeg33/7f7fffd",
  "fffff7ffefffffdg35/dfffffdg11/efffffeg65/eg32/dffffffffeg16/effffffeg40/efffffdg11/dg2",
  "9/dg206/cfffffeg27/cffffcfffffcffdfffefeffeffffffffcg14/dg11/effffffcffffeg248/dffdg27",
  "/7fffff5ffffdg44/dg21/7ff5g13/ddg31/7fff7f7dfffffdfdg42/7f7fff5ffdff7ff"]

/-- Packed bitset 7 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask7 : Nat := sunMask% [
  "bdf9db8999df8bdbf98bfdg14/bbbfebfffdcffbdff9f9bff9bfbbg14/dfddff8999daa9ffcg11/eefffdd",
  "g13/2fabffbfbbffeba76g13/33e3ff7ff77fefefffffffef23abg10/ebffffffffbbbbffa7ff6g14/7e76",
  "fffffffd5ff5dfdffdbfffff1ebff6g14/3ff73f7ff47c1fff0c9ffecf3ff6effffffcffff9dffff4efffc",
  "8c1ff67g13/7ff6ff3ff77ffff7ffffff3g10/7g13/b7ff73ffff7g11/77b7g10/bffffff7ffffbffffbb7",
  "fff3g23/bbffbfbfbf7fbd3fff1ddf5g15/3fbf3dff5f59ffff5f9fff9f3fbf5ffffffbff9f9d5f5fff9f9",
  "ffd1fff1fffffffff7f7fffffff7fff767ffff45ff7fcfffffcffdeg19/77ff6fc5f7ffcdffff55g10/cff",
  "dffdfffffdffdffc5ff6g20/7f76f37ff7affffffd7d5fdg18/3be37fd7f57cffffff7fff7e5dcf5cfffff",
  "fdfedfdffffff9bd9dff1ff59ffffffffef7ef7ff7ffff37bd7ffd7fffffff7f7f5dff7cg13/77f7ef7fff",
  "fefdfffccfffe6f5ffd5g12/77fff7cdffccf5ffcdfffffffff7f7g12/6ffbf3afe3ffafe3f37g26/7e6af",
  "fbfa6ffff62fefe6fffffffffbfbfff7f6ffffffeffff7fffffffff7f7ffffffaff3f7ddfddf9999db9bbb",
  "fbg20/bfffdfffdfffffffdddfff9f9fdfffffff9g11/9999dbddffdg19/bbbbfbeffffcc9cbf8ebebfffd",
  "cg15/bffbg14/b9fffdg23/ef9cbg26/ebebfbadf9dcbdfbfdg24/37f3ff77f74ce5cfff3dff7d25cfffff",
  "ffff2fe9fd77e7ffafd9ccf5ff4dg13/7e7efffffff05ff700fff50f39ff1199fdg13/bbefefdfffccd58f",
  "f40f9f6041ff4cffffff0ffff975cff6a9cff8c1g12/ef6ef78f5fffffff4fffff2f8ff5af9fff8fag15/b",
  "ffff77ffff7afaff7ffffff6fafffffffffafefff5fcff5ffeffdaffff7ffffffffeff7ffffffafaffffff",
  "955f3e77ffbf3f7f9c54g22/5cff9cbfdf9ff75f3fb76ffffffffc9fdf5f5f4fbcbcef3fff7fffffffff7f",
  "6f7fd4fffe37g121/cdfdfefffffbcfffffeg22/bdffdfeddffffedfffafdffdeffffffcffdfbdffffecff",
  "ddbddffdg17/dfffffff6dfff5ebaff3cffff5698g15/7bafff5ffff5ed8ff16bffe3g18/ddcff5cdcfedg",
  "14/eff7g12/77ffffd5d7fffff7ffdfdg15/77f7ffdffdfdfff7f7fffff7fffff7ffffffdfddfd57dff5dd",
  "ddfdd5fff5fffffffff7f7ffddfffffffffdffdeg12/efefeg23/ccedfffcfdffecfddfccffffffeffffff",
  "fcffdfffffffdffddffffffffeffeffcfffefefefadf9fff3815ffffffff995g21/7f5fffbf3g22/cfffff",
  "ffffe989dfffff5g10/77ff78f5fb7bf7f9df951dd9bdd9b91f1fdfd7g13/33f37f5ff555bbfbf3ffffff5",
  "19bd5ffffffffd9fbffffff99f9fd91ff75fffffffff777f7b77g13/d1b1d9dbf1fffbff7g13/77f77f5ff",
  "55dd197fbd99ffd77bbg20/d999f9f5ff5dg19/3b37b95fbffb3f7ffffffff99f5dg14/3f3fff7f7ffb7f3",
  "ff99dfffd5dfdg16/7fffdfdfff3g13/7ffffffffb3f3ff"]

/-- Packed bitset 8 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask8 : Nat := sunMask% [
  "ffffdfbfbbffdfdbfdg20/bfeffffdcfffdff9fffff9g18/dfddffdffdfebfffeg11/eefffddg19/bfbfff",
  "ffbg15/3fefff7fffffeg11/afag27/ag19/eg140/bg28/7g78/bg130/7g35/effff7g42/6g22/7ff3fff7",
  "affffffdfddfdg18/3feb7ffffffeffffff7ffffe5fdf5g21/dddfffff7bg11/effff7g11/d7fffffffff7",
  "f5g21/7g24/dg30/dfffffffff7f7g12/6ffff3fff3ffbff3f7g27/7ffeffffe6ffff62feg27/eg14/7f7f",
  "fffffbff3f7ffffdfbfbbfb9fbbg22/bfffffffdg13/9f9fdg25/dg23/bfbbfbeffffeeffffbfffbg20/bf",
  "fbg14/bffffdg54/effbfbaffffcbg40/cefcffffffffdafcg17/efffeffdecfffffdg16/efffffff0ffff",
  "02fffffffbfffbfbg15/bfefffdffffcdf8ffc0ffff04g19/dfffefcffcg20/bfffffffff5fffff3fbff7b",
  "f9fffffbg15/bg16/7ffffff7fbg15/7g10/dbg23/bfbg11/ef7ffff3f7ffefeg23/cfffcffdfffff5g21/",
  "dffffefeefffff7fffffffff7f6fffd4ffff3g134/eg41/efffffffffdg19/effddg31/7ffff5ffbff3dff",
  "ff5g18/7g10/5ffbffb7ffff3g18/dfffffdffffdg17/7g136/dg13/efefeg25/effffcfffffcffdfcg15/",
  "cg14/dg11/effffffefefffefffffffe7g35/dfffff7g32/efcddfffff7g10/77fffef7fffffffbfffdfff",
  "bbffbfd9fdg18/bffbff5fffd7fffff3ffffff5fbfdg19/dffdfd9fff75g10/77ffbf7g15/bbfbfffbg23/",
  "7ff7ff5ffffdffffffffd7fbg23/ddfdfffffdg21/3ff9fffffbff7ffffffffbg26/7ffbff3ffdg50/7g11",
  "/bff"]

/-- Packed bitset 9 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask9 : Nat := sunMask% [
  "fffdffbfbfffffdbf9cffdg18/ebfffdcfffdff9ffbffdbg17/dffdg24/efffffdg21/bbffffef7g15/ebg",
  "10/efffffffeg35/7g15/ef6fffffffdffffdg11/1g23/3ffffffeffffadffffdfffffeffffffeffffbg17",
  "/7g23/7g11/3g10/7g18/3g30/bg22/7g23/bbffbfbfffffbffffffdff5g17/bfbfff7ff9ffffdfffffbg1",
  "2/bffff9dff5g13/9fffffffff7g20/7fff7g31/7fffeg13/7g11/eg47/3ffffbffffffffd5fdg24/dff5f",
  "dffffff7fff7f7fff7g12/dffffffdfdfdfffff7dg21/3fbdffff7fffffffff7f7dfffcg13/7ff7ef7ffff",
  "effffffcffff6ffffdg13/7ffff7ffffddfffffdfffffffff7f7g12/6ffbfbffeffffffff37g26/7ffeffb",
  "fa6ffff66fffe6g11/bfff7f7g11/7fffffffff7f7ffffffeg11/bfbffbffbbfbg20/bfffdfffdg13/9fff",
  "dfffffff9g11/dfdfdg25/bfbbfbg20/dg15/bffbg14/bg62/bfffffdfdg30/7ff7ff7ffffdffdfff7fff7",
  "dg12/7ffffd7ff7ffffdffdfffffdg15/7ffffffff0ffff07ffff7fffff11g17/bg10/edffffd0ffff04ff",
  "ffeffffff0ffff9g11/dg17/eg135/9fdffff7ffff3f7fff55g23/cffffffdfffff5ffff7g16/5f5g11/7f",
  "ffffffff7f6fffd5ffff3g122/dffdg38/dfffffdg23/dfffffdfffffdfffdg23/dg12/7ffbff3fffff5ff",
  "dg15/7fbffffffff5ff9ff97ffff3g18/dfdfffdfdffdg45/7ffdfdg18/7g11/7g26/dfdfffdfdg18/7fff",
  "ffdg13/eg12/efefeg23/ceeffffeg10/ceffffffefffffffcg33/efefffeff9ffffag11/95g23/5fffff3",
  "g34/dfdfffff7g15/ef7fffbfff9ff9f3ffbfffff9ff3fffd7g13/3ff37f5ff5f7bffbffffffffdg16/bff",
  "ffffdfffffffff77g10/77ffff7g22/bffffff7g13/7ff77f7ff7fffff7ffffbfff7g55/bbfb9g17/9ff5g",
  "17/3fffff7g10/dfffdfffdg16/7g23/7ffffffffbff3ff"]

/-- Packed bitset 10 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask10 : Nat := sunMask% [
  "fffddfbfbfffffdbfdag21/ebfffdcfffdff9ffbff9g18/dfddffcfdffeg16/eefffddg27/af6g13/3feff",
  "f7fffffefffffffffefag49/ef6g18/bfffff7ffff7g18/3fffff7fffff3g10/7g29/77g16/7ffffff7g11",
  "/bg10/7g18/bg16/7g36/bg23/bg130/7g35/eg47/eg25/3fff7affffffffd5fdg27/7feffffff7fff7e7f",
  "ff7g19/dfdfdg18/eg12/dfffd7fffffffff7f5dfffcg13/7ff7effffffeffffffcffff6ffffddg22/cdff",
  "ffedfffffffff7f7g12/6ffbf3ffffffffe3f7g27/7f7effbfa6ffff66ffffeg15/7g23/7f7fffffffff3f",
  "fdffddfbfbffbffbbg22/bfffdfffdfffffffdfdfff9fffdg49/bfbbfbg20/dg15/bffbg14/bffffdg57/b",
  "fbbff9fdg30/bffbffffffddffffffbffffdbg27/ddfffffdg24/0ffff07fff7fff9ffd1fbfdg13/bfffef",
  "dfffccdf8ffc0f9f604fff4cg14/dfffefcffcg16/6effcf7g130/955ffef7ffff3f7ffffdg23/cfffeffd",
  "fffff7fffb7g16/5ffffefeefffff7fffffffff7f6fffd5fffe3g122/cg10/bffffffeg22/bdg11/eg10/e",
  "g12/dfffffefffdg36/5g11/77f9g15/7feffffffff5ff9ff36ffff3g18/dfcfffcfcffdg154/deg12/efe",
  "feg23/ceeffffeffffeeffffceg14/cg33/efefffeff9ffffeg11/9g24/5fffff7g32/efcfffffff7g11/7",
  "fffefffffbfff9ff95g10/9ffffff7g13/3ff37f7ff7g17/bdg19/dg21/7fffff7g15/bffbfffbg23/7fff",
  "ff5fffff7ffff9ffdfffbg22/dffdfffffdg20/b3fb9fffffbg11/9g26/7ffffffff9fdg24/7g23/7g14/"]

/-- Packed bitset 11 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask11 : Nat := sunMask% [
  "ffffffddffdfffdffdeg21/effffdcfffdffdfffffdg18/dg12/dg14/efffffdg15/efffffbbg22/e3ffff",
  "f7ffffeg10/3ag22/bbbfff7g17/7e7eg188/7g17/7g11/7g35/bfffbf7ffffddfdg17/bf3fff7f7dffff5",
  "fffffbf3g16/d5fffff9fbffd5fff1fffffffff7f7fffffff7fff7fffffffdg14/eg20/7ffeff5f7g39/7f",
  "f7g20/7f7ff3fff7bg37/7g10/7fff7f5dff5g20/bdfdff7g27/bfffff7fffffff7f7f7ffffdg16/7g13/d",
  "fffffffdffdg14/7fff7fdffdff5fffdfffffffff7f7g17/bffeffffffbfbg30/effffeeffffeefefeg61/",
  "999fdbfbbbfbg20/bfffffffdg13/9fbfdg19/999bdbddg22/bbbbfbffffffd9fffffbfbfffddg33/bg59/",
  "ebfbffeffffcbffffdg30/7ffffdefcfff7fff7f2feg15/7fefffbffbfdffff7dg14/e7efffffff0ffff09",
  "ffff8fffff39g17/bfffffdffffcdffffc0ffff0dg23/bffff9g38/cffdffdfffcfeg20/77ffff7effff7f",
  "fffff6g17/5fcff5fffffdg17/7ffffffefeg10/bfffffbf3f7f9fddg23/cffdfffdfffff5fbff7g14/dff",
  "fdffffdg16/7f6fffd4ffff3g163/bdffdfefdfffffffffafdffdg13/dfffffdfffdbg30/7ffff5fbbffbf",
  "ffff5f9g16/7fffff5ffff5fffffd7ffff3g18/ddfffdddfffdg155/eg12/efefeg25/edfffcfffffefdff",
  "cg15/cg26/effffffefefffefffffffcg10/ddg24/dg39/ddfdg21/efffffffff9ffff9ddffffff91f9fdf",
  "dg14/bffbff5ff5d7fffff7ffffffdfbg21/9dfffd95ff75g11/7f7b77g13/d9ffdffbf9fffbg16/7ff77f",
  "7ff7ffdddffffffffd7fbg21/d9dbf9fdff7dg19/bf3ff9fffffbbg10/99fdg17/3fff7f7fff7f7fffffff",
  "fd5ffdg49/b7f3ff"]

/-- Packed bitset 12 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask12 : Nat := sunMask% [
  "fffdddbffbfb9fdbcdbfbg17/bfeffff9cfff9ffdffbff9fffffffffbeaffffffdfdddfdfddfcbffbcfbfb",
  "bfbffffeefffddfffffff7fff77g30/7fefef7ffff7effffeffffeeeffffe6fffe6g17/7ffffffefefefff",
  "efefffef6g138/bg46/7g29/7g18/bg11/bg136/7g29/effff7g30/eg11/6g22/7ff3fff7affffffdfd55d",
  "g18/3fe36ffff3eaffffff3fff7f5fff5dg30/bfebfbffebfaffff6fffffffcfffd6ffffffffd7c5ffeg15",
  "/7fe7effffffeffffffcfdff6ffffdd7fe7e7g12/cfcfcdefffefffefeffff7e7ffe7efffffff6ffbf3aff",
  "3ffafe3e7g24/bff3f3eff7f66ffff62ffffe2fffeg10/7ffffffffefffeg10/7e6ffffffbff3f3dffddfb",
  "ffffb9fb9dg21/bfffdfffdg13/9ffffffffbfbg18/dffbdfffbbfbg12/bfbbfbeffffeefeffbffabffffe",
  "g15/bfbbg14/bfbffdg18/efffffffcg23/afffefabfbaffdfcffffffbfdbddg24/bffffcefcffcbfdffda",
  "fffffafebeeffffffffefefefcdccffffcfefeg13/efffffff0ffff02fef7fff9ffdbfbg15/bfffefdfffc",
  "c8f8ffc0f9f604fff4cg12/7fdfdfefcffcffbfcg11/62ff8ffffffff3g123/d55ffef7ffff777ffeg25/c",
  "fffcffdfffff7ffff7effeffeffffffffd5cfffe766fff7ffffffeffff7f6fff55fffe7ffafffffafff7fb",
  "fbff7bfbg21/bffff3affff6afbfeaeffffeefeff6ffffffefefefffef66g16/62ffaf6fffffffeffffebf",
  "fbfbaffbdfag17/bffbffbffffbffffffaffffffffbfeeffffeffffffefffdffffddfbffbdg24/bfffff5f",
  "feff7ffffe7g20/effffffff9ff9ff7ffbff3g20/cfffffcfe5ffffffffafefffafe3ffffeg131/deffeff",
  "fffffffefeg27/effffcffffecffffccefefeeffffffffdfdg11/dfffffffffefffffffffefefffeffdfef",
  "ff777ffffffffeg21/bff5f2bff7f7bf9g12/7f7g12/efcfdffff75fffaff3ffbf72ffafffbfbffb9ff95f",
  "7ff37f9ff9dg19/3ff37g19/9ffbdfbffbffffffff5ff5dfdff5ff9ffbfffff3fffffb7ffffb7ffffbffff",
  "f9f9fff7ffffb3g23/7fffff1ffffd7fdff9ffdfffbg23/5fdffb7ffffb3fbg14/b3fb9ffffabff3f78fcf",
  "d7ag26/7f6afe3f69fdffbffffffafeff2ffffffeffffffff5f6fff3ffbff3f3ffe3f6ffffffeffffb"]

/-- Packed bitset 13 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask13 : Nat := sunMask% [
  "fffdfffffbfbfffbg29/9g13/bg21/dg25/efffdg259/bg95/bg11/bg237/7ff7ffffeg30/7ffffffffbfa",
  "ffffff3g41/bffbfbfffffag12/cffff6fffffffff7f5g21/7fffffffeffffffdg35/eg14/7f7fff7fffff",
  "fff6ffbf3aff3g32/bffbfbeff7f66ffff6affffe2g23/eg16/6fffffffff3fbfffdffbffffbbff9g44/bg",
  "40/bg12/bffbfbg120/bffdfdffffffbffffdg24/bffffcefffffbffffdffffffag29/eg23/0ffff02g11/",
  "bg23/dffffc8ffffc0ffff0effffeg41/3g11/bg135/7f7g41/7g11/eg33/7f7fffdffffffffafffffafff",
  "ffbffff7bg23/bffff3bffff7ffffffeffffeeffff6g35/2g12/effffefffbfbeffbg23/bg14/effffffff",
  "bfeeffffeffffffeg46/5g11/7g29/dg11/3g47/3g150/eg29/effffefffffefffffeeffffeg42/effffff",
  "ffdfffff7g35/dg23/7g175/9fff7fffff3g23/7fffff1g17/bg35/bfbg15/3fbdffffbbff3f7fffff7ag2",
  "8/6aff3f7dg16/2ffffffeg17/bff3f3g17/b"]

/-- Packed bitset 14 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask14 : Nat := sunMask% [
  "fffdddbffbffffdbfdbg19/bffffff9cfffdffdffbff9g18/dfddffdfdffffffbg12/eefffddg43/7fefef",
  "7fffffefffffffffefefffff6g29/efffeg11/6g138/bg46/7g60/bg240/3fff7afffffffff5fdg18/7ff3",
  "7ffffffaffffff7fff7g48/effff7fffffffdfffd7fffffffff7f5g21/7effffffeffffffcffff6ffffdd7",
  "ff7f7g12/cfffcfffffeg10/7e7g12/6ffbf3eff3g35/3f3eff7f66ffff6effffeg15/7g23/7e7ffffffff",
  "f3fffffddfbffffbffbbg22/bg21/bffffffffbfbg21/bffffbbfbg12/bfbbfbfffffeffeffbffefffffeg",
  "33/bffffdg26/cg29/efffbffdfdfffffffffbg26/bffffdfffffdbffffdffffffbffbg19/dg30/0ffff07",
  "fff7fff9ffdbfbg19/efdfffcc8f8ffc0f9f60efff4cg12/7fdfffefcffcffbg13/6eg135/d55ffef7ffff",
  "7f7ffeg25/cfffcffdfffff7ffff7fffeffeffffffffd5ffffefeefff7ffffffeffff7f6fffd5fffe7g122",
  "/effffefffbfbffffffeg20/bg14/effffffffbfeeffffeffffffefffffffffdffffbg25/bfffff5g11/7g",
  "20/effffffff9ff9ff7fffff3g20/cfffffcfedffffffffafefffeff7g136/deg12/eg29/effffeffffeef",
  "fffceefeffeffffffffdg33/efefffeffdfffff7g32/bff5ffbff7ffbf9g12/7g14/efcffffff77fffafff",
  "ffff7fffffffbfbfff9ff95ffffbfffff9g20/7ff37g19/bffbdfbffbffffffff5ff5ffdffffffffbfffff",
  "3ffffff7fffff7g16/7g29/7fffff5ffffd7ffffbffffffbg25/dfff7ffffbbfbg14/b3fb9fffffbffbfff",
  "fcfffag29/afebff9fdfffffffffafefffffffffeg17/bffbg14/efffff"]

/-- Packed bitset 15 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask15 : Nat := sunMask% [
  "fffdffbfffff9fffffbg26/dg13/bg21/dffdg22/efffdg259/bg95/bg11/bg237/7ff7ffffeg33/7fffff",
  "bfaffffff3g41/bffbfbfffbfag12/cffff6fffffffff7f5g29/effffffcffffefffffdfff7f7g12/dg20/",
  "7f7g12/7ffbf3aff3g32/bffbfbeff7f67ffff7affffeg41/7fffffffff3f3fffdffbffffbbff9g44/bg32",
  "/bfffffffbg12/bffbfbg120/bffdg38/bffffdfffffdbffffdffffffbffbg19/dg30/0ffff06g10/dbg28",
  "/e8ffffd0ffff0effffcg12/7g10/dg17/2g135/df5fffffffff7f7g35/dfffff7g11/efffffffffdg23/7",
  "f6fff5g20/bffff7bg29/bffff7bffffbg47/3g17/ebffbfbg27/bffbg11/affffffffbfeeffffeffffffe",
  "g14/bg31/5g11/7g29/9g41/5g17/7g137/eg12/eg29/effffefffffefffffeeffffeg42/efffffeffdfff",
  "ff7f7g30/bffdfbbfffffbg14/7f7g29/3fffff3g252/9fffffbffbff8fffffag29/affbff9g23/eg17/bf",
  "fbg20/"]

/-- Packed bitset 16 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask16 : Nat := sunMask% [
  "fffddffffbffffdbfdg22/effff9cfffdffdfffff9fffffffffbg10/ddg12/cg11/eefffddg43/7fefff7f",
  "ffffeg11/efffff6g43/eg140/bg107/bg166/effff7g42/6g22/7ff3fff7affffffdfddfdg18/3feb7fff",
  "fbfaffffff7fffff5fff5dg38/effeffff7fffffffcfffd6fffffffff7f5g21/7fffffffeffffffcffffff",
  "fffdd7ff7f7g18/efffeg10/7e7g12/6ffbf3aff3ffafe3f7g24/bffbfbeff7f66ffff62ffffe2g23/eg16",
  "/6ffffffbff3f7dffddfbffffb9fbbg22/bfffdfffdg13/9g29/dfffdg19/bffbfbeffffeefeffbffabfff",
  "feg15/bfbbg14/bffffdg18/eg35/effbfbaffdfcffffffbfdbfdg24/bffffcefdfffffffffafffffffebf",
  "effffffffeg13/cg17/efffffff0ffff02fef7fffffffbfbg15/bfffefdfffccdf8ffc0f9ff04fff5cg12/",
  "7g13/bg13/6fffag137/ef7ffff7f7ffeg25/cfffcffffffff7ffffffffeffefffffffffdg23/7f6fffd5f",
  "fff7g12/7fffbff7ffbg26/3fffff7g11/effeffeffffffffeg25/6effaf6fffffffeffffefffbfbeffbg2",
  "3/bg14/effffffffbfefffffeffffffeg15/dg30/5ffeff7fffff7g29/dg11/3g20/eg23/eff7g136/deff",
  "efffffffffeg29/effffcfffffcffffdcefeffeffffffffdg13/dg19/effffffffdfffff77fffffffffeg2",
  "4/dfffff7ffffdg12/7g24/5g11/7fffeg138/7fffff3g23/7fffff1ffffdfffffbffffffbg53/3ff9ffff",
  "fbff3ffffdfffbg29/bff3ffdfdg48/7g14/"]

/-- Packed bitset 17 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask17 : Nat := sunMask% [
  "ffffdbffe99fdfdbf9efebg16/efabfff9cfffdbf9dfffb9efefffffffefffffffdffdffdff9bbcfffafff",
  "ffffefefeefffddg15/efffbfabffffbbg14/3fe3ffbffbffefefffffffffafafff7ff7efffffff6ff7ffb",
  "fbbffag23/efe7eg125/bg35/77g46/bfffffbg23/bg11/bbdffff5bffbg17/3339ff5f1bffff7g10/3g16",
  "/5f59ff9bddfffb9fffffffff7f7ffffffdfff7dfffff6fffffcfff5fffffdg24/e7fffff7g29/dfffdfff",
  "fffeefffffffff77g11/ec3fff3affffffffddfdg18/3ffb3f3ffbfaffffff7fff3a7fdf5g21/d99dfffff",
  "affffffffeffeffffdg11/d5fffffdfff7f5ffffdg28/7fdg10/dg18/7ffffdffffffdfffffffff7f7fff7",
  "dffffffdefffaaffffffbffbfbfffbg20/affbffeffbfeaffffaafefafefffeeffffffefefffffffffefff",
  "feffffffefeffeffffffbffbfbffffff9fd9999fbdfbdfdddg15/bfbffffbd9g12/9f9f9g19/df9b99dg23",
  "/bfbfbb8ffffadffbf9efffffffdg15/bfbbfbffffffbfbfffbffffdg18/cffffdffbbg26/efbbf82fff2c",
  "bffffdbfd3fdafcfeg19/2ffffcefcfffffffff2fcffffff7eeffffff6fc5ffbff9fdafffbdg14/e5effff",
  "fff0fffe09fffd8ffffff9f9g15/bfefefcfffc8df8ff80ffff09fffcf6feffeffffff5ffff59f9ff9ffff",
  "faffffffefffefffbfffffffff5fffdfbfcfddaf9fffcfeg15/bfbfb73ffff7efeff7cffffd6fbfbg13/6f",
  "eff7ffffddbfffbg12/7ffffdf8feg13/bbffb3f7ffc9cg23/c8ff8bf9ffff34ffffffffeffeg14/99dbff",
  "fffafffffffff766fffd4ffff3bfffffaffffdbffff7fffffdg23/5fffff7g12/6ffff7g11/5g24/effffd",
  "effff7ag13/cf9fffffeg17/bfbbdffdfeff9ffbefffbaffff9fffeffeffffffcfffffdf9f9bg20/afffdf",
  "afbe7fff9ddffffbdffffdg18/7fbfff5fffddffbffb5fffb95fbfdg13/dfffffdfffddfffffbg144/cfff",
  "ceffffffcfcfffefefeg25/cffffcfffffcffdfcfefefeeffffffffcg14/dffffffefefeeffffffcfefeeg",
  "120/9fffd9dffbdf9f99f9fffdg14/bff37f1fffd3fff3f3ffffff5fbg21/bfbbff9ffff9g10/77ffb77ff",
  "fbbf9ffffffbfdfd9bff9ffbffbg17/77f3ff1dbffdfff3ffffd3fbg21/bf99d9fffffdfffffffff7g11/3",
  "7f1fffffbfffbfffddff9ffdg17/3fffff7ffbff3ff5fff3f5fdf5f7g11/5ff7g23/77ffff55f9ff3ff"]

/-- Packed bitset 18 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask18 : Nat := sunMask% [
  "fffffffffddffffffdg27/ddffffffdfffffdg51/ddg15/eg27/7fe7ffffffffefefffffffffefffff7ff7",
  "ffffffff6g35/eff7g259/7g21/77ffff7f7fffff7g10/7g40/7g61/7fffff7g51/7g13/e7fff7eg30/7ff",
  "f7f7ffffeg12/7fff7g39/effeg16/d5fffffffff7f7g33/7fdg41/dfffffffff7f7fff7dffffffdfffffe",
  "g42/effffeeffffeefefffeg11/efeg21/effffeg18/dfdfddg35/dg12/dfffdg25/dg34/efffffdg47/dg",
  "18/eg35/effffe7fff7cfffffdffd7fdffeg21/7ffffcefcfffffffff6fcffffff7feffffff6feg14/dg14",
  "/e5ffffffff5ffff4dffffcg26/efffdfffdcdfcffccffffcdfffdf7g53/5fffdfffcfddffdfffffeg21/7",
  "ffff7efeff7cffffd7g17/6feg31/dfcg20/7f7ffeg25/deffcffffffff6g11/eg33/7f7fffd5ffff7g11/",
  "dfffff7g29/5fffff7g17/7g62/dg29/dffdfeffffffeffffeffffdffffffeffffffeg35/dffffe7ffffdd",
  "fffffdffffdg18/7fffff5ffffdffffff5ffffd5g17/dg161/dfffdfffffffffdfffffeg27/cffffcfffff",
  "cffdfdfefeffeffffffffcg14/dg11/effffffcffffeg248/dfddg27/77ffff5dfffdg44/dg21/7ff5g13/",
  "dg30/7fffff7ff5fffff5fdf5g13/7g26/7fffff5dfdff7ff"]

/-- Packed bitset 19 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask19 : Nat := sunMask% [
  "fffffffffddfffdffdeg21/effffdcfffdffdfffffdg42/efffefffffdg15/efffffbfffffbg17/e3fffff",
  "bffffeg11/ag23/bbg283/bdg26/bffbff7f3fffff7g29/7bffbffdffffbfffffffff7f7g17/7fffffdg34",
  "/e7fffff7g29/dg21/77g11/ef3fff7bg36/3ffbfbffffff7fff3b7fff7g23/bffffffbg29/7fffffffff7",
  "f7g33/7fdg29/7ffffdffffffdfffffffff7f7fff7g12/aag42/effffeeffffeafefag15/eg21/eg23/9ff",
  "f99ffbffbg20/bfbfffffd9g12/9f9f9g19/dffb99dg25/bfbfbffffafffbffeg41/bffffdg27/bg26/eff",
  "bff6fff6cbffffdffffffafefeg19/3ffffcefcfffffffff2fcg15/7feffffffffdffffbdg14/e5effffff",
  "f0ffff09ffff8ffffffbg17/bfefffdffff8dfcffc0ffff09g22/5bfdff9g12/eg23/bfeffdefdfffefeg1",
  "5/bfffff3ffff7effff7cffffd6fbg15/7feff7fffffdbg23/afeg13/bffff3f7g28/cfffcffdffff35g26",
  "/dfdg16/766fffd4ffff3bg133/dg27/bfdffdfeffffffefffbaffff9g19/dfff9bg28/bf7ffffdfffffbd",
  "ffffdg18/7fffff5ffffdffffff7fffbb5fbg15/dg16/bg144/eg11/efcfffefffeg25/effffefffffeffd",
  "fcg15/cg14/dg10/eeffffffefefeg121/9ffff9dffbdf9f99f9g18/bffbff5fffd7fffff7ffffffdfbg21",
  "/bfbfff9ffff9g11/7ffb77g13/bfffd9fff9ffbg20/77f3ff3fbffdffffffffd3fbg21/bfdbd9fffffdg2",
  "1/37f5fffffffffbfffddg23/3fffff7fffff7ff5fff3f5fdf5g13/5g27/7ffff5dffff3ff"]

/-- Packed bitset 20 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask20 : Nat := sunMask% [
  "ffffdffff9dfffdbfdg22/effff9cfffdff9fffff9g34/eg11/eefffddg15/efffbfbfffffbg15/3fe3fff",
  "fffffefefffffffffafag27/ag189/7g90/bfffff7g21/bffbff7f3bffff7g41/bfffffffff7g19/6g40/e",
  "7fffff7g40/eg23/ef3fff7ag30/3ffb7ffffbfaffffff7ffffe7fff5g30/bffffffffeffeg16/d7ffffff",
  "fff7f5g35/dg41/dfffffffff7f7fff7ffffffffefffebfffffffffbg26/bffbffeffffeeffffeafeg15/e",
  "fefffffffffeg11/effffeffffffbffbffffffff9fd9dbdg25/bfffffffdbg12/9fffdg25/dg23/bffffbe",
  "ffffefffff9g36/bfbfffbffffdg18/eg35/effbfbaffffcbffffdg30/3ffffcefcfffffffff2fcg15/6fe",
  "g14/dg14/e5efffffff0ffff09fffd8ffffffbfbg15/bfefefdfffc8df8ff80ffff09fffcg41/efffbffff",
  "fffff5fffffbfcffdef9fffefeg15/bfbfff3ffff7efeff7cffffd7fbg15/6fefffffffffbg23/ag20/7f7",
  "ffefeg23/cfffcffffffff7g45/7f6fffd4ffff7ffffffeg101/efffffeg19/eg32/dfffffffbeffffffff",
  "fdg13/eg41/7ffffddffffbdffffdg18/7fffff5ffffdffffff7ffffbg18/dg161/efffcfffffffefcfffe",
  "fefeg25/effffcfffffcffdfcg15/cg14/dg11/effffffefffeg249/dfddfffbg23/7ff7ff1dbffdfff7ff",
  "ffd7fbg32/dg21/3ffdg13/ddg29/7fffff3ffdfffffdfdfdg40/7fffffddffffbff"]

/-- Packed bitset 21 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask21 : Nat := sunMask% [
  "fffffffffddffffffdg27/ddffffffdfffffdg42/effffffffddg45/eg11/eg11/eg54/7g254/dg27/7fdf",
  "fdf7g35/7fffdffdg116/dg32/7fff7g37/7g11/7fff7f7g63/d5fffffffff7f7g33/7g31/7ffffdffffff",
  "dfffffffff7f7fff7dg12/eg42/effffeeffffeffeg17/eg21/efeffeg18/dfffddg34/ddg12/dfffdg19/",
  "dfffdddg34/eg53/dg60/7fff7cfffffdffffffffeg21/6ffffcefcfffffffff6fcg17/cffffffdfdfffff",
  "dg15/5ffffffff7ffff5fffffcg26/efffeffffcffcffceffffcg23/7ffdffdg12/eg28/defdfffffeg21/",
  "7ffff7efeff7cffffd6g17/7feff7fffffdg24/eg20/7f7ffeg25/dfffcfffffff76g26/dfdg16/7f6fffd",
  "5ffff7g134/efdfffffeg21/dffdfeg16/dg19/dfffdg21/eg13/ddffffffdffffdg24/5fffddffffff5ff",
  "ffd5fffdg13/dg173/efcg33/effffefffffcffdfdg15/cg14/dg11/effffffeg167/7ffff7g59/7fff77g",
  "17/ddg27/77ffff7ffffdffffffffdg35/dfffffffff7g11/7g16/dg30/7fffff7ff5fff7f5fdfdg13/5g2",
  "6/77ffff55ffff7ff"]

/-- Packed bitset 22 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask22 : Nat := sunMask% [
  "g128/1908ff09f9ff0908ff2ffaff191dff2bfffffd4eff2908ffff08fffd4cffffffff2968ff49f8ff4ff",
  "cff19f9ff4f08ffffffff4d4fff2ff8g120/6f1ff09f1f001f0ff0ff2f223f3fff3f3fb7af0ff96fff460f",
  "0ff49fff086fff6f4f4f450f2ff00ffff00f0f105fff5f4f0ff04f5ff8ff5f55cf2f025f55fd1f11f81f01",
  "ffff0108ff27fa1f1f1f3f11ff6ff76e4f01084f1f086ff76e0f190d0fa1280f41ffffffff1f1f194f8f08",
  "4f1508ff6f6f9f3f9b2f13ff1f111fdfcdffffffffaff7ff1ff91fff2fff4ff54fffffff4f0f0f7fff7f1f",
  "41ff0f216f1f31ff2f2b2f3ff33f4f0f0f4f150ffff54f8f2f0f1ff1f93ff5195f91f9ff51993f3ffb3ffb",
  "fb3f73fbdff55d1f11191f1f1bfff55f9f15191f31b99f91f91f3f9d1f3119ffff1fff3f1dffffff9f7f19",
  "4f1fff5f111fffffffff111fff27ffffffff6ff1ff6ff76f4f090f4f4f0f5fff5f5f111f4f2fff6f23ffcf",
  "0f1fffffff4fcf0fffbd9fffcdffcf2f0fffffff1fb1201fe1f0ffa9c83fb7f2ffffffffb9f54ffd44ffff",
  "ff0fef004ff544ffa1010fa9200ff1f2ffffff1fb195cfaf0fcffd88ffe545cfeff4ff1ff57f5dd5bf89f9",
  "ff09013f3ff33f19112f09f56fff456f0d01ffffff6ffd4f2f09412f29ff6f4df56f2b0b3f1b11ffffff6f",
  "1d59ff6f67bf3f11ff91f33f11133ff5f3ff11933f37f3bf1d17bf11fbffffff7f5557bfbffb7ff55f3f11",
  "13ffffff7f5df7ff9b9fffffff7ffff37f159bff5557ffffff4fd5fc5f5df45f57f5ffffff6f67f6dfddfd",
  "6f45f5fffdfccf65f44f4ff4cff5fc6f45f54f65f45f45f44f5ff4df55f5cfeff44f75ffff67ffcf6ff40f",
  "f3f05ff7551ffff0fff3803ffff21ffb112ff3f3ffffff4ff7650fff004ff7f40ff3010ff3f00ff3ff0ffb",
  "881ff3114fff084ff708fff7558fff88g120/1f11f91f114f1ff1fcff1149ff37fa1f19592f51f94ff54c0",
  "f11c81f1f596ff77e1f11498f31680f11f82f3bea1f19f94fff484f1d48ff554d8f3f48affbfabff333bff",
  "7f2fff332aff7f6bffb73eff7f7ffff77eff322fffffffff7f6afffabaff322eff3f2affb2fbff333ffff3",
  "3eff72efff767afff2a1f15ff1f551fffffffff151f3f27ff1f1f1f3f05ff5ff54f5f454f1f4f0f5ff5ff9",
  "f8daf1f652fffffff1f1f0fbfbd9f7f2f2f5f15ffff454f9faf0fff15f41f15f05f45f4ff05f82faff21f1",
  "ff12f05f54ff5f42f05f02f2ff24ff5f40f0df10f35f20f0ff00f0ff0ff15ffffffff4f55f8ff45f5ffaff",
  "8ffffff9f510fdf45ffff090faf27ffbf3b3fef45ffcff5ffcff14fbf0f8fcff5cf8f010fffabaf8f01ff8",
  "f0bff9f111fcf4f4fcf150fffcdcf9f7f1fff99fag14/abaaafaffe9f9b99ffb9fbdfffce9ff9988f8f88c",
  "ffdce8f89898fa9eag18/cfaf89dfdf99ffcdcfcfafc84f55fc5f55ddff45fcff45feffffff5f5dddfffff",
  "f4ffdcc6f45ce4f4fccffffff4f45cd4f65eccf45fc6f6feeff55ddff4fcd4f55fcff45cdcf6fcd0ff1f21",
  "f792f1f4ff2ff511b2f67f21f5d132f41f34ff5668fc98f0f4f06fff5461f4103ff61224f45f60ffb02ff5",
  "113cfef8a4f550aff4547ffef26ff3bf27ffb2f7f2bf2ff2b226f2ff27f3f336ffff76fff666f2b2a6f2f2",
  "66fffe67f6fe76feff6ff3bff7f7bf27f3b336f2f22ef3f6fff6f67ef2f620f11f19f9d89ffffffff83016",
  "f67f73f19112f21f14ff54d0ff111ffffff4ff54d0f81f3ffffff0f01f1ffffff3ff33b5f0f11cf1509ff4",
  "5459f2f11"]

/-- Packed bitset 23 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask23 : Nat := sunMask% [
  "g128/1908ff09f9ff0908ff2ffaff1919ff2bfffffd4eff2908ffff08fffd4cffffffff2928ff09f8ff4ff",
  "cff19f9ff0f08ffffffff4d4fff2ff8g120/0f1ff01f1f001f0ff0ff2f223f3fff3f3f332f0ff14fff460f",
  "0ff01fff006fff6f4f4f450f2ff00ffff00f0f105fff5f4f0ff04f1ff8ff5f558f2f025f55fd1f11f81f01",
  "ffff0108ff27fa1f1f1f3f11ff6ff76e0f01080f1f086ff76e0f11090f21280f01ffffffff1f1f194f0f08",
  "4f1508ff676f9f3f1b0f13ff1f111fdfcdffffffff2ff7ff1ff91fff2fff4ff54fffffff0f0f0f7fff7f1f",
  "01ff0f212f1f31ff2f2b2f3ff33f4f0f0f4f150ffff54f8f2f0f1ff1f91ff1191f11f9ff11193f37fb3ffb",
  "fb3f33fb5ff55d1f11191f1f1bfff55f1f11191f31391f11f91f3b191f3119ffff1fff3f19ffffff9f3f19",
  "4f1fff5f111fffffffff111fff27ffffffff6ff1ff6ff76f4f010f4f0f0f5fff5f5f111f4f2fff6f23ff4f",
  "0f1fffffff4f0f0fffbd9fffcdffcf2f0fffffff1fb1201fa1f0ffa9883fb7f2ffffffffb1f14ff544ffff",
  "ff0faf004ff544ffa1010fa1200ff1f2ffffff1fb1114faf0fcffd88ffe545cfeff4ff1ff17f5d55bf89f9",
  "ff09013f3ff33f19112f09f16fff452f0901ffffff6ffd4f2f09012f29ff6f4df52f2b033f1b11ffffff6f",
  "1d19ff6f67bf3f11ff11f33f11133ff1f3ff11133f37f33f19133f11f3ffffff7f5557bfbffb7ff5573f11",
  "13ffffff7f55f7ff9b9fffffff7ffff37f151bff5557ffffff4f55f45f55f45f57f5ffffff6f67f6dfddfd",
  "6f45f5fffdfc4f65f44f4ff44ff5f46f45f54f65f45f45f44f5ff45f55f54f6ff44f75ffff67ffcf6ff40f",
  "f3f05ff7551ffff0fff3003ff7f21ffb112ff3f3ffffff4ff7650fff004ff7f40ff3010ff3f00ff3ff0ffb",
  "001ff3114fff004ff708fff7558fff88g120/1f11f91f114f1ff1f8ff1149ff37fa1f19592f11f94ff54c0",
  "f11481f1f596ff77e1f11490f31680f11f82f3b6a1f11f94fff484f1548ff554d8f3f48affbfabff333bff",
  "3f2fff332aff7f2bffb33eff7f7fff777aff322fffffffff7f6affbabaff322aff3f2affb2fbff333ffff3",
  "3eff72afff767afff221f15ff1f151fffffffff151f3f27ff1f1f1f3f05ff5ff54f5f454f1f0f0f5ff5ff9",
  "f8daf1f252fffffff1f1f0fbfbd9f7f2f2f5f15ffff454f9f2f0fff15f01f15f05f45f4ff05f02f2ff21f1",
  "ff12f05f14ff5f42f05f02f2ff24ff5f40f05f10f35f20f0ff00f0ff0ff15ffffffff4f15f8ff45f5ffaff",
  "8ffffff9f110fdf45ffff010faf27ffbf3b3fef45ffcff5ff8ff10fbf0f0fcff54f8f010fffabaf8f01ff8",
  "f0bff9f111fcf4f4fcf150fffcdcf9f3f1fff99fag14/abaaafaffa9f9b99bfb9fbdfffce9ff9988f8f88c",
  "ffdce8f89898fa9aag18/cfaf89df9f99ffcdcf8faf884f55fc5f55ddff45fcff45feffffff5f5dddfffff",
  "f4ff5cc6f45ce4f4fccffffff4f45cd4f65ec4f45fc6f6feeff55ddff4fcd4f55fcff45cdcf6fcd0ff1f21",
  "f712f1f4ff2ff51132f67f21f59132f41f34ff5668fc98f0f4f02fff5461f4103ff61224f45f60ffb02ff5",
  "113cfef8a4f550aff4547ff6f227f3bf27ffb2f7f2bf2ff2b226f2ff27f3f336ffff76fff666f2b226f2f2",
  "26fff667f6f676f6ff6ff3bff7f3bf27f3b336f2f226f3f2fff6f67ef2f220f11f19f9989ffffffff03016",
  "f67f71f19112f21f14ff5450ff111ffffff4ff5450f01f3ffffff0f01f1ffffff3ff3335f0f114f1509ff4",
  "5459f2f11"]

/-- Packed bitset 24 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask24 : Nat := sunMask% [
  "g128/3ffbff89f9ff4d4g15/6bfffffdefff69ffffff69fffdfdg10/69ffffffff4ffdfff9f9ffcffdffff",
  "ffff4d4g127/efffff9fff51fffff8g18/effff9ffffd6ffffff9ffff9efff7fffffff8fffff9ffff08fff",
  "f8ffff5fcffff0fffffeffffffeffffbdff5fdffbffbff55ffff555g15/1bfffff7ffdf5ffddfbffbffff7",
  "fffffffdfff7d9fd5ffffffffbfffdfdfdf5fff575dffffffff7ffffff3ffdf9f5fffcg30/7efffffffcf8",
  "f6fffff7fffffffcfff6fdff1ffffbbfffff3ffdfffffffdfcfffffffefffff9ff1f9bfff59ffd5fdg18/b",
  "f73fbdff5ddff53fd9f5f7bfffd5g12/d9ff5f99f7fdfffff7fffffffff7f7dffffffbffffbdg20/35g13/",
  "eff3fffff7efcffbffcfffffffff5fffffffdg15/dg17/dfffffffeg11/dfbf60fffff0ffa9g20/dffdd7f",
  "fffffcfef62cffd44g10/71fff3f2fffffffff7f5cfaf4fffffcdffe745efeffffffffdffdfddff8bf9fff",
  "fcg23/cdffcg21/bfffffffedffffbbdbbfffdfffffffffdfddffffffbfbffbfff5ffbfffdfffffffff55d",
  "g13/bf53g10/ddffbffffffffddg15/5g23/57ffff55ffffffffcff5fddf5ffcg26/57f5ffffffcf65f6cf",
  "6ff4cffffcffffffcffff4df65f4cf5ffcfffffdcfeffffff7ffff67ffef6ff7cffff7dffff7fffff2g18/",
  "ag11/dffff79ffff2cffff6ffffff8ffff29fffffaffffabfffffcffffafffffeg135/1f9ffff6ffff3fef",
  "f315g16/3f9fff7cffff9fcff3ff9ffff7g11/68fff3f8ff3beafff9f9ffff49ff7f6cfff54dff3ffbg120",
  "/9ffdffbg29/bfffffdfffdfdffdff9ffffffffdffffffff9g11/dfffdfbffddg17/dg10/7f7bf3ff2ff67",
  "f6g18/af2ff7fff7f6af67feaffff2effff6g12/bf6fffafaffag15/7g10/bffbffffff9f5f5fff77ffff9",
  "fdg15/57ffffffffdff1ffff7g21/9f59ff9f1bfffff15fffffffff5f5fffdddg27/efeg23/cefffdfcfff",
  "ffffffdceffffffefffeeg18/efefcdffdfddffcddfefefffeff5fdff5fddffe7ffff55g20/dffdfceff5f",
  "eg22/ecff55fdef6ffefff5fdff4fcdff5ffcff6fefef6fff8ffff39fffefffcff3ffdf5g13/afcffbdfff",
  "ff8fcfffdfcf6g17/6bdfdff78fff4fffff57ffffffffdf4fffeff7g23/2ff2b6g13/efffffffffe6ef7bf",
  "eff2f76efffe6ffffffeffff6fffffffffbfafffbfbef2f62g12/effff38ff1f5bf9fcbffffffff874g15/",
  "23f3dff5ddg12/cffd4dg12/9ff1f1ffffffbfff7bdf4f51ff575dffffffbf3ffb"]

/-- Packed bitset 25 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask25 : Nat := sunMask% [
  "g134/b9ffff6d4g15/6bg10/69ffffffeg34/9ffffeg12/d4g133/bffff3g29/bfffff7ffffffbg17/bg28",
  "/bg17/bg11/bfff5fffff5g17/bfffff7ffdffffddffffbg12/dffffddff5g14/dg29/dfbf7fffeg30/7g1",
  "0/ag15/efffffdg14/3ffdg23/9ff9f9ffff5dffd5fdg24/dff7ddff5ffdff7f7g18/ddffdfdffffdfffff",
  "7g19/bffffbdg21/dg13/eff7fffff7efcfffffcg33/dg39/bff2fffff4ffb9g20/dg11/cfeff3g17/1fff",
  "7f7fffffffff7f7cfeg11/e7d5eg19/abfbg28/cfffcg21/bfffffffedg32/bfbffbg20/dg18/bg14/bg25",
  "/dg42/dfdff5g29/57f7ffffffff75g25/5ff77f7ffdg23/77ffffffffcffff7dffff7fffff2g18/eg11/d",
  "ffff79ffff3g12/8ffff6g18/cffffag141/9f9ffff6ffffbfeff315g16/3ffffffcffff9fffffff9g17/8",
  "fffffdfffffffff9f9ffffc9fffffffffd5dff3g123/dffdg38/dfffdfdffdg20/dg15/dg23/dg12/7bf3f",
  "f2ffeff6g18/eg10/7af6ffeaffff3g20/6g45/9f5fdffff7ffff9fdg15/57g11/7ffff7g21/df5fffffdf",
  "fffff3g16/dfdg27/efeg23/cefffdfcg18/eg23/efefcfffffffffcdffefefffeffdffffdg11/ddg29/dg",
  "46/cfdg11/efffefffdffff3dfffffffdff3ffdf7g15/dffbdg34/bg16/77g17/7g23/2ff2b6g24/7ef7ff",
  "eff2ff7g38/bffbg17/39fffffffffdfffffffffdfdg16/bffdfffdg31/dffdg32/bfffff"]

/-- Packed bitset 26 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask26 : Nat := sunMask% [
  "g135/bfffffdg29/bfffffff9g33/9f9g144/efffffbg10/eg18/eg10/effffff9ffffbg18/dfffffaffff",
  "effffffcffffag17/bg21/dg59/dg46/bfdfffeg41/cg24/bffffbbg32/9ffdfdffffddffddfdg29/dffdb",
  "fdg24/dffdffbfffdg25/bffffbg48/cfffffcg33/dg25/eg13/bffafffffeg24/dfffdfffffffcffffbg2",
  "1/bg13/dcfbg14/dg16/dfff9bf9g28/ddffcg29/edffffbbg26/bfbffbg21/dg29/dg28/dg29/ddg11/df",
  "dg32/dffdfffffffffdffdffffdg26/dg33/cfffffdg10/ag36/dffffbg24/affffeffffffcg146/dfdfff",
  "ffffffbfefff9g29/9fcffbff9g27/bfefff9f9g20/bffbg120/9fffffbg39/dfffffff9g33/dg39/bffeg",
  "24/eg10/eafeffefffffbg20/efffafaffeg36/bg13/dg27/dg29/dfdfffbfbg23/dg132/dfffffffdffeg",
  "32/efffffeg32/effefffdfdg20/efffffffffbg13/dg15/efcfffdfffff9fdg33/afffdg21/eg26/ag18/",
  "eg11/effbfeffag30/bfefffbfbefeffeg12/effffbaffdfdffffdfffffffffcg17/efffffffddg33/9fdg",
  "14/efdg18/b"]

/-- Packed bitset 27 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask27 : Nat := sunMask% [
  "g142/dg223/bfff7bfffffbg23/bfffff7g16/7fffffffbg11/bg16/3g17/bfffffdfffffbg47/bg17/dg5",
  "0/9f7fffcg41/8f7fffff7g21/bg33/9ffffdffff7dffdg23/7fffdffffdffdffdg23/ddfffffbf7fdg25/",
  "bffffbdg21/dg23/efcfffffcfffffffff5g23/dg25/eg11/dfff7afffff6g24/dfffd7ffffffcfff73cff",
  "f55g10/73g17/5cfeg14/5g20/bffbg28/cfffcg35/bg27/bfbffbg20/7fdg31/bg25/5g29/5fffffffffd",
  "ffffdff5g29/5ff7g11/7dffffdg12/dffff5df7fffffdffdg20/7fffffffffcfffffdg10/ag30/dfffffd",
  "ffffbcg11/8ffffeffffffaffffeffffffcffffag143/dffff6ffffffeff3g25/cffffffcfffff9ffff7g1",
  "1/68ffffffff3feefffffdffffeg15/bg123/bfffffbg39/dfffffff9g17/9g15/dg36/7ff3ffeff6ff6g1",
  "8/efaffffffff7afeffefffff3g20/6fffafaffeg36/9f5f7fffffffffdg17/5g17/7g21/df5fffbf1g23/",
  "dg129/efffffff5g11/dg65/6g13/dg13/efefffdffff7dfffffffdffbffdg17/dffbg12/dg21/7bdfdfff",
  "ffff7g24/7g126/bfffffbg13/dfdg23/dg73/"]

/-- Packed bitset 28 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask28 : Nat := sunMask% [
  "g128/bfffffbfffffffeg15/ebg10/eg35/effffffbfbg16/eg137/7g30/bfffff7g11/bg23/7fffffbg29",
  "/bg123/7ffffff7fffeg30/7eg11/7g28/bfffffbg12/eg13/bff7fbbfff7bg33/7g12/7g22/7ffbg29/bf",
  "fffbg36/efffffffffefefffffeg59/eg13/bf7g43/efff7g22/7g11/7ffeg13/e77g21/abfbg28/efffeg",
  "29/effffffbfbbg23/bfbffbffffffbg29/bffbg40/7g30/7ffffffffeff7ffff7g39/ef67ffef6g23/eff",
  "eeffffeffffffeg13/67ffffffffeffff7g11/2g18/ag16/7bffffbg24/affffabfffffeffffeg141/7fbf",
  "ffffffffbfefff3g17/bg13/eff3ffbg26/bbfafffbfbg11/effffffff3g123/bfffffbg29/bg17/bg35/b",
  "g32/7f7ff3ffefffff6g18/ag10/7ef77fefffffbg20/7fffafbffbg36/bf7g42/7ffff7g23/7fffbfbbff",
  "fffbg48/eg23/eg49/efffefffffffffefffefeg50/eeg37/effeg17/effffefffefffffffffbfffeg11/7",
  "g13/afeg45/afffeffffff7g10/effffff7g23/2fffb6g13/efffffffffe6ef7ffeg33/bfafffbfbg23/3b",
  "ff7g17/77g16/bfffff7g35/7ffffffffbg13/7f7fffffffff7fff"]

/-- Packed bitset 29 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask29 : Nat := sunMask% [
  "g129/bfbffebfffffffdfffffffff9fdffeg11/effffffff9g29/dg26/eff9g120/efffffbg10/efffffbg",
  "12/effffdfffffeffffffbffff9eg10/dffffffeffffcaffff8ffffffeffffcg11/dfffffbffddfdfffdfe",
  "ffffffffcg18/dfffffffeefeffefffffdg18/efcg17/effffffffeffeg11/dfffffbbffffdg18/bg22/dg",
  "11/cg17/abg10/efffffdg18/dfdbffdfbffd9f9ffdff9g24/bfdfbg10/dffbf9ff9g12/bfbfbg18/dffff",
  "ffbfffb9fffffffffdg10/dg27/efefffffdg11/dfffffffffefffffffcfffffffffefeg15/eg14/bfafff",
  "ffeg36/bfffb9effffcg12/effffeg12/eg10/cfffffdg15/dg20/bf9ff9g12/efcfbdg12/affffbffffff",
  "efefffffbbbbg14/dffdffeffffffffdffffffbfbg21/bfddfffffdg23/dg16/dffffffbg22/ddg10/ddfd",
  "fffdffffdg23/dffdffffffffeffdffdffdeffdfcefeg15/efdffcffffffeg13/efffefeffdeg16/ag15/b",
  "fbg22/bbefffffbffffbffffffefffffaffffaffffffeg21/bg124/dfdfffbfffff9fcffdffdffffffff99",
  "f9ffddffffffffefdffcffffffefffffff9ff9ffffffeffffefffbfbffffffeffffeg12/efbffbffffffff",
  "fbg77/bbg29/bg169/bfffffffbffbffffffbfbg15/bfbffbg36/bg23/bfffbg19/bfbfbg25/bg164/dfdf",
  "fcdfcg15/dg13/effeffeffdg14/dffffffffcffcffeffeg17/effddfdffefffffffffbffbg20/bffdfbef",
  "edffffffffbfdfbfbfdfbffffdfebfdffbg12/afffbaffffffefeffeffdfffffcdg22/effag14/bfbbeg11",
  "/efefbeffbfbfeffffeffeg18/bfaffffffefeffeg12/effffbafffffbffdg13/9ffffffbffbffffedg13/",
  "dfffffffffdfdg17/dg14/eg11/edffffffb9"]

/-- Packed bitset 30 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask30 : Nat := sunMask% [
  "g135/bg43/9g186/bg10/eg18/effffdfffffeffffffbg16/dg11/caffffeffffffeffffcg11/dfffffbff",
  "fdfdfffffeffffffffcg26/eefeg29/cg29/eg17/bg24/bg22/dg29/abg35/dfdffffffffd9fdffdg29/dg",
  "17/dffdg12/bfffbg25/bffff9g20/dg27/efefffffdg11/dg17/cfffffffffeg17/eg16/afffffeg40/bb",
  "g23/eg12/eg16/dg38/9ffdg14/cg29/efffffbfbg63/ddg46/dg29/ddg11/dfdg32/dffdg17/dg26/dg33",
  "/eg16/ag40/bbg24/affffeffffffeg146/dfdfffffffff9fcg14/b9fdg17/cg17/dg15/bg28/bffbg87/b",
  "bg199/bfffffffbffbg24/bfbg39/bg23/bfffbg21/bfbg25/bg166/dffcdg17/dg13/eg23/dg14/effeg2",
  "0/ddfdffefffffffffbg23/bfffffefefffffffffbfdfffffdg11/dg15/afffbeg20/eg26/ag14/bfffeg1",
  "1/effffeffbfbfffffffffeg18/bfeffffffeffffeg12/effffbg30/bffbffffeg44/dg26/edfffffff9"]

/-- Packed bitset 31 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask31 : Nat := sunMask% [
  "g135/bg230/bg16/bg12/effffdg12/bfffffeg10/dffffffeffffdag11/effffdg17/bg78/eg43/dfffff",
  "bbffffdg18/bg22/dg11/cg17/abg10/eg35/dbfbffdffbg26/dfbg15/dg17/bfbg30/bg78/efffffffeff",
  "fffffffefeg81/eg17/eg17/eg53/bf9ffdg12/efefbdg12/eg13/efffffbfbg63/dg47/dg41/dg57/efff",
  "feefeg17/dffeffffffeg23/eg16/ag15/bg50/affffeffffffeg148/dg11/cffdffdffffffff9ffdg14/d",
  "ffcg17/dg11/eg32/bffbfffffffffbg78/bg199/bfffffffbg69/bg23/bfffbg21/bg27/bg169/cg32/ef",
  "feg20/dffffffffcffeffeffeg17/effffffffeg39/efeg11/dfbg12/effdg15/efffbeffffffefeffeg35",
  "/ag14/bfbfeg11/efefbeffbfffeffffeffeg18/bfeffffffefeffeg17/bffffffbg16/9ffffffbffbffff",
  "eg14/dg11/dg32/eg19/b9"]

/-- Packed bitset 32 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask32 : Nat := sunMask% [
  "g135/bg17/9fdg23/dg29/dg156/bg29/effffdfffffeffffffbg28/daffffcffffffeffffdg11/dfffffb",
  "fffffdfffdg10/dg18/dffffffffefeffffffffdg18/efcg17/eg11/eg17/bbg23/bg22/dg29/abg35/dfd",
  "fffdffffd9ffffdg29/dg17/9g17/bg32/9g56/dg11/dfffffffffefffffffdfffffffffeg17/eg14/bfag",
  "47/deffffdg12/effffeg12/eg16/dg15/dg20/bffffdg14/cffdg12/ag13/efffffbbg64/ddfffffdg40/",
  "dffffffbg23/dg11/dfdfffdg46/dffdfffdfdg20/dffdg30/eg59/eg17/efffffaffffeffffffeg146/df",
  "dfffbfffff9g16/b9fdfffdffffffffeffffcg14/bfffffffffeffffefffbg26/efbffbfffffffffbg278/",
  "bfffffffbg27/bfbg39/bg23/bg25/bg27/bg169/cdg34/eg35/eg24/dffffefffffffffbffbg20/bffdff",
  "efedffffffffbfdfffbg10/ebfdg15/affffeffffffefeffeffffffffeg41/bfffeg11/efeffeffbfffeff",
  "ffeffeg18/bfeffffffefeffeg12/effffbffffffbffdg20/bffbffffedg23/dg34/eg11/efffffffff"]

/-- Packed bitset 33 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask33 : Nat := sunMask% [
  "g131/bffebg34/effffffffbg56/effbg126/bg10/eg18/eg10/effffffbffffbg18/effffeaffffafffff",
  "feffffeg17/bg128/bg24/bg34/eg17/abg43/bfffbfbg68/bfbg30/bg48/efeg27/efffffffefffffffff",
  "eg17/eg63/bg19/eg17/eg55/bffbg14/eg15/eg11/efefffffbfbbg218/eg20/effffffeg17/efffffeg1",
  "6/ag15/bfbg22/bbg24/affffaffffffeg160/eg14/bffbg17/eg35/bg11/eg14/bffbg87/bbg207/bffbg",
  "24/bfbffbg36/bg23/bfffbg21/bfbg25/bg169/effeg29/eg32/effeffeffeg17/effffffffeg38/befeg",
  "45/efffbag44/effag14/bfbbeg11/efeffeffbfbfffffffffeg18/bfaffffffeffffeg12/effffbg30/bf",
  "fbffffeg80/b"]

/-- Packed bitset 34 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask34 : Nat := sunMask% [
  "g135/bfffffddg10/9fdg15/bfbfffff9g15/bfffffbfffffffdg11/bg138/effff69ffffbg10/efffffff",
  "bfffffeg10/68fffff9g15/e7ffffffdffff7affff6ffffffcffff2g11/7dffff3fff7ffffbffaffffffff",
  "63eg15/77fffffffeef23faef3febffffffbf3fffffffeeff67g14/efafefffffffff7fffff7g11/9fffff",
  "eg18/bdfffeg17/8g17/effffffbffffabg10/9g21/9ff5fdfffffdff99ffff55dg10/bffff77fffff7fff",
  "f19f9g12/9f1fffff7fffdffdffbf3fddg24/bffff9ffffffdfdg11/dfdg22/7ffcfefffcfcfffffffdfdf",
  "dg11/efffffffdfffffffcfcfcg13/cfefffffffffdffff8ffedg31/7ffffffcfffe3cffdc5ffffffffabe",
  "2fffbf6g12/cg16/5g20/9bfffff9ffffffffbfffddg14/8dfdffffffeffdcfafcfc9ffffffffedffefbbg",
  "26/bfbffbfff5f7fffffffffdfffff5dfffffffffdddffff5g10/55f7bfbffbffffdfff1ff7ffffffff5ff",
  "7g26/d5g11/dfdffdg29/5ff5ffffffff75f5fffffddffdfdfffffdff7ff7ffffffff5ff5ffffffdffff7f",
  "fffffff77ffdf7fffcffffedg23/9g17/efffffdfffebcg16/effffffaffffeffffffcfffeg139/bff5fd9",
  "f7ffffffbffff31ffffffffdfb9fdfff5fffff7ffafb9f8ff3ff9fff7ff9f7ff9ffbbfafffbfcef7bfeg24",
  "/af3ffbg39/7f7fffffffff3f3fffffffff7f6ffffebfffbe2fffff6fffbeg12/3g11/7ffffffbffdffbg1",
  "3/bddfffffff9f9fdfffcdg10/cdff9fcg11/afffffefffffffffbf9fdfffffffffag11/ddg11/7f6ff3ff",
  "efffffffff7ffffffff9fffffefeffffffff6af67f2ff3ff3ffffff8f2ff3ff3ff3df6fffafaffeg21/7f7",
  "g12/bf7fffff7fffff6fffffffffbfffffefe7ffffffffeff7ffff3fffeff7efffffffffafefffefffaf2g",
  "153/eff5ffff5fffff6fffff55g12/dg16/7ffef4feg11/cfff6fefffffffff6g13/dfffffffff55ffef6f",
  "ffcffff6bg13/dfffffffff9ffdffefe7f7fff7f68fc9ff9fcfe7fffde69fdfdfffebe6dfd5f7affbe6fff",
  "fffcfefcafffffffff5f7ffeff7g32/bfffeg10/7ef3bfaff3ff7efffe6ff6fe7fffffffffbfffffbf6fff",
  "fffef6fe6ffffffff7ff7effffbaffdffbfdg11/cfcfffffffbffbffefedg20/effdcfffdg11/c9g16/eg1",
  "2/dffffffff"]

/-- Packed bitset 35 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask35 : Nat := sunMask% [
  "g155/dg23/9g29/dg150/effff7bg29/eg10/6efffff9g29/affff6ffffffcffff2g17/bffffffffbffaff",
  "ffffff7feg15/7ffffffffeefeffeefbfebffffffbf3fffffffeeffeg15/efag11/7g23/eg23/eg17/eg29",
  "/eg175/dg31/cfffffffffdg23/dg25/eg16/ag35/7ffffffcfffe3cfffc5g11/3g18/cg16/5g20/9g15/b",
  "fffddg14/cg17/cg45/bfbffbfffff7g16/dfffffffffdfdg19/bffffbg20/5g29/dg14/dffdg29/5ff7g1",
  "1/7fffffdg26/5ff5g20/7fffffffffcfffffdg23/9g17/efffffdffffbcg16/effffffaffffeffffffcg1",
  "43/bffffdbf7g11/3fffffffffdfbffdg12/effffcfffff9ffffffbf7ffffffffaffffffef7ffeg24/afbf",
  "fbg120/bfffffbg13/bfdfffffffdf9fffffcg11/cfff9fcg11/ag17/dfdfffffffffag11/dg14/7ff3ffe",
  "g18/9fffffefeffffffff7g11/3ffffff8f2fffffffffdf6fffefeffeg36/bf7g21/bg25/3g27/bf7g153/",
  "efffffff5fffffeg19/dg41/efffffffff6g27/efefffdffff7g14/dg26/7ffdg15/dfdffffffff7g11/7g",
  "23/7g126/afffffbg13/dfefffffffbfffffeg23/efffffffdg51/"]

/-- Packed bitset 36 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask36 : Nat := sunMask% [
  "g135/bg17/9fdg23/dg29/dg11/bg144/bg29/eg11/efffffbg29/ag11/eg31/bffag35/eefefffffbffff",
  "fffffbfbg11/eg17/ag29/dfffffeg41/dg29/eg209/dg11/dg27/eg17/eg16/ag48/effffdg30/eg16/dg",
  "20/dffffff9ffffffffbffffdg14/cffdg12/ag13/effffffbg53/dg10/ddfffffdg14/bfbg23/dg30/dg1",
  "28/eg29/bg29/eg23/affffeffffffeg146/dfdfffffffffbfffffdg11/9fdfffdffffffffeffffdg33/bg",
  "26/effffbg270/bg25/bg27/bg41/bg23/bg25/bg27/bg169/eg41/dg29/eg24/dffffefffefffffbg29/e",
  "fefffffffffefcg14/ebfdg15/affbfeffffffefeffafffffffffdg131/dffbg23/bffbffefedg20/effdg",
  "16/eg39/"]

/-- Packed bitset 37 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask37 : Nat := sunMask% [
  "g155/dg23/dg29/dg11/bg144/9g29/eg11/efffff9g29/ag11/cg31/bffaffffffff7g17/7g17/3ffffff",
  "fffbf3ffffffffeffeg17/eg35/eg71/eg159/dg47/dfffffffffdg49/eg19/eg32/7g11/7effff5ffffff",
  "ffafe2g18/cg16/5g20/dg15/bfffddg14/dffdg10/dfbfdg45/bfbffbg32/dfdg19/bg13/7g11/5g159/e",
  "ffffeg24/9g17/efffffdg22/effffffaffffeffffffeg148/dbg28/dg12/effffdg12/9g10/effffffeff",
  "ffeg24/affffbg245/6ff3ffeg18/9fffffefeg14/7fffff7ffffff8f2ffffffffbdf6fffefeffeg36/bf7",
  "g11/7fffffffffbfffffeg19/3fffefffefffffffffbfffffffffbf7g173/5g13/dg21/5g13/dfff6fefff",
  "ffffff6g27/efefffdffff7g35/7fffff7ffdg15/dfdfdg18/7ffffffdffffbg11/7fffff7g120/efffffb",
  "g13/dfffffffffbfffffefeg21/efffffffdg11/eg39/"]

/-- Packed bitset 38 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask38 : Nat := sunMask% [
  "g135/bfffffdg11/dfdg23/9g29/dg11/bg138/efffffbg29/eg10/eafffffbg29/affffeffffffeffffag",
  "17/bg11/effffffffeg26/eefeffeg26/eg15/efeg29/9g24/bg22/dg29/abg10/bg21/bffdfdfffffdffd",
  "dffffddg28/dg17/dg12/dffbffffdg24/bffff9g48/eg65/eg16/ag47/beffffdg30/eg16/dg20/dbffff",
  "f9ffffffffbffffdg14/cg20/dffffffffedffffbbg26/bfbffbg21/dg10/ddg20/bg25/dg29/ddg11/dfd",
  "ffdg29/dffdg17/dfffdfdg20/dffdg30/eg29/bg28/beg23/affffeffffffeg146/dfdfffffffffbfffff",
  "dg10/b9fdg17/cg17/dg15/bfeg26/bffbg248/bffeg18/bfffffeg10/eafeffefffffbffffffefeg11/ef",
  "ffafaffeg36/bg23/bg25/bg27/bfbg156/dffffdfffffeg71/eg23/ddffffefffefffffbg13/dffffffff",
  "fbfffffefefffffffffbfdfffffdg11/dg15/ag67/bfffeg11/effffeffbfffeffffeffeg18/bfeffffffe",
  "feffeg12/effffbaffdffbfdg11/dfffffffffbffbffffeg21/effdffffdg12/dg16/eg21/"]

/-- Packed bitset 39 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask39 : Nat := sunMask% [
  "g128/bffbffabg22/eg11/effffffffbg26/eg29/effbg120/efbfffbfffffbfaffeg12/bfbfbfefaffbff",
  "fffeffffffbfffbbffffffeg11/effffeafafbaffffffeffffeeg13/affbg122/bfffffbfffffeg18/bg22",
  "/eg11/eg17/abg32/bffffbbfffbbfffbfbg18/bffbfbg16/bg25/bfffbfbffffbg18/bffffbg36/eg11/e",
  "fefffefeg21/efffffefefffffffffeg13/efffeg11/bfbfbfbg25/bg15/afffbfffffffffefffffffffeg",
  "17/efffffefffffffeg11/bg29/bffbg14/eg27/efefffffffbbg12/eg13/bffbg120/eg47/efefffffeg2",
  "3/effeeffffeffffffefffffefffffffefffefefffeg16/ag15/bfbag17/bfffbbg24/affbfabfffffeg17",
  "/affffbg122/bffbfffffffffbfefffbg10/bbfbfffbfbg11/effbffbg26/bbfafffbfbg20/bffbffffffb",
  "fffbg25/eg11/eg29/efffffbffbg38/bfffbg19/bfffbfbg17/bg33/bfbg23/bg13/bffefffffeg12/bfb",
  "fffag10/eeffffeffbffbg18/effffeafbffag12/eg23/bfffbg19/bfbfbg49/bfbfffbg23/bg37/bbbbff",
  "bbfbg92/effeg29/eeg17/efeg11/effeefeffeg12/effffeffffffffefffffffffbg23/bfffbbafeffbg4",
  "2/afffbefffffbffffffeffffeg17/bffffbfffaffag14/bfbbeg11/efeffeffafbfffffffffeg18/bfaff",
  "fbfbeffffeeg11/efaffbafffffffffbg10/bffffffffbffbffffebffffffffeg29/eg11/bg19/efffffff",
  "fb"]

/-- Packed bitset 40 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask40 : Nat := sunMask% [
  "g128/bfffffbg23/eg11/eg35/eg170/eg23/bfffffeg10/bbg23/effffbag29/bg134/eg72/bg32/bffff",
  "bbfffbbfffffbg40/bg29/bg25/bffffbg36/eg11/efffffeg59/eg11/bfbfbg43/afffbg111/eg29/efff",
  "ffffbg27/bffbg120/eg47/efeg29/effefffffeffffffeg23/eg16/eg18/ag17/bg32/bfebfffffeg148/",
  "bfffffffffbfefffbg17/bg13/eg32/bffag26/bffbg156/bg17/bg35/bg23/bg13/bffefffffeg18/ag10",
  "/eeffffefffffbg24/bfbffbg36/bfffbg73/bfbfffbg23/bg142/eg29/eeg37/effeg17/eg18/bg29/afe",
  "g45/bfffbffffffbg34/bffffffag18/eg11/effffeg33/bfafffffbeffffeg17/bbfffffffffbg28/bg50",
  "/bg29/"]

/-- Packed bitset 41 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask41 : Nat := sunMask% [
  "g131/bffebg22/eg11/eg35/eg29/effbg137/eg16/bg12/eg11/bg28/bag29/bg153/bg34/eg17/ebg37/",
  "bfffffbfffbfbg70/bffffffbg23/bg48/efeg35/efffffffffeg17/eg63/bfffffffffeg27/efffffeg49",
  "/bffbg14/eg37/bbg200/eg38/effffffefffffeg11/eg38/bg24/bg183/bffbfffffffffbfeg14/bbfbg1",
  "7/eg33/bfbfffbg22/bffbg296/bffbg24/bfbffbg36/bg23/bfffbg49/bg29/bg142/eg29/eg20/eg17/e",
  "ffeg17/eg48/efeg49/bg36/bffffffffeffag14/bfbbeg11/efeffeg14/eg18/bfaffffffeffffeeg11/e",
  "g26/bffffffffbffbffffeg51/bg28/b"]

/-- Packed bitset 42 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask42 : Nat := sunMask% [
  "g131/bffebg22/eg11/effffffffbg26/eg153/efffffbg10/eg12/bfffbfeg10/effffffbffffbg23/eaf",
  "fffaffffffeffffeg17/bg128/bg24/bg52/bbg32/bfffffbfffbbg72/bfffbg25/bffffbg48/efeg35/eg",
  "27/eg15/bg47/bg37/eg55/bffbg14/eg29/efffffffbbg26/bffbg170/eg33/effffeffffffeg13/efffe",
  "fefffeg16/ag15/bfbg23/bg24/affffabfffffeg22/bg135/bfefffbg10/bbfbg17/eg33/bfbfffbfbg20",
  "/bffbg248/bffeg18/bfbfffeg10/eeffffefffffbg24/afbffag36/bfffbg19/bfffbg49/bfbfffbg163/",
  "effeg29/eg32/effeffeffeg26/efffffffffbg23/bffffbefeg45/afffbffffffbg41/ag14/bffbeg11/e",
  "ffffeffbfbg28/bfaffffffeffffeg12/effffbafffffffffbg19/bffbffffeg51/bg19/effffffffb"]

/-- Packed bitset 43 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask43 : Nat := sunMask% [
  "g128/bffbffbg23/eg11/eg35/eg29/effbg134/affeg20/effffffffeg11/bg26/afbag26/affbg206/eb",
  "g37/bbffffbfffbfbg70/bfbffffbg18/bffffbg36/eg11/efffffeg41/eg17/eg63/bg37/efffffeg307/",
  "eg38/eg26/eg20/eg18/eg17/bg34/ebfffffeg145/bffbfffffffffbfffffbg31/eg32/bffag26/bffbg2",
  "08/bfbg23/bg13/bffeg24/eg10/eeg10/bg24/bfbg15/eg23/bg77/bfffffbg23/bg142/eg29/eg38/eff",
  "eg66/eg51/bffffffbg38/bffag18/eg11/effffeg33/bfafffffbeffffeeg13/ag24/bg16/eg51/bg28/b"]

/-- Packed bitset 44 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask44 : Nat := sunMask% [
  "dfddf5af93f08fd1fb8f9ff4ffffffff91f4af93f29f91ff8f95f0ff99f88ff1f4eff5f6ffffffcfd1ff8f",
  "93f0ff91f18f99f0fff3f2ffd5f4bfbff70f2950ffffff0f29c30f2f40ffffff1f29442f29cf5f7d740f29",
  "f00ff9600ff9441f39534f29402f6bff8f2f60ff39f10f2944ff2be2ff6d44g126/2f59f21f53738fc9ebc",
  "f4f66g12/afcfea1f41620f45f21f41660ff1660f41620f496fffffff8f4362fff1f30f4962ff63f2ff456",
  "66feff35ff95a1ff3f81ff94b5fff48g12/3ff15b3ff1481ff1f89ff1681ff94c1ff94a3ff9489ff15ffff",
  "34ffff1d91ff14ffff36afffd4d7g11/2fb36f2f237g13/3f2b6f2f236f3f236fffffffffa36f2ffb6f2f2",
  "36fefffff6f636faf237fff377f2f33ffffbbeffff7ff3fafff1ff9585f57643f0547g12/1f01443f41689",
  "f2160ffffff3f3366g14/5d559ffdcf9f03c0ff33771f9151ffabeaff45643ffff35ffd55ffffff4ff5475",
  "fff45ffffff5ff546fffffffff554ffffff4ff564fff5555ff5f64fff444ff56fcfffcefff555fffffffff",
  "766ffffff6ffff75f1951cf136f4f45474f1f4fffffff5f21cfffffff5f11534f01f04f51624fff44fffff",
  "f4f0942df714fffffffff5555fffffffff363ff45446faff37fdd553fbf73bf9953bf9ff9ffffff3ffd553",
  "f9951bfdbd9ff99f53f9973bff9553f99533fb9517ff9ffffbb73ff99513f9959ffbb73ffff773fbff30fc",
  "b500f73600f63430f4f40ffffff1f43442f734fff4745ffffff0f63608ffbccff4f428fefcc0f435ffffff",
  "fff5351ffffffff63e2ff47446feff3bf99f93f13f93f11f3bg11/3ff1f73f51f33f9ff17f11f13f31f1ff",
  "ffff3ff3fb7f5df53f51ffbf17f1ff1ff1ff33f3ff33f3ff55ff3fbff30f0ff05f5f7f1f1f530f2f40ffff",
  "ff1f0f442f0fcf1f0f400f0ff40f1f604fff44ffffff0f0f403f5f5f8f4ff0ff9f510f0f40ff2f62ff4f44",
  "g126/1f09502f736f2ff3638f0f41ffffff1f11442f015f1f03440f01f00ff1e03ff35d2f41428f09404f4",
  "14fef23e2ff51d10f4140ffa3f2fff5552faffbffab7a6ff7662f33733f3ff3ffffff3f23f7ff67663f236",
  "33f33f32f23f26ff7666f776e2ffb626f676faf6f6aff3373ffffffff3362ffe76f2ffff38f89ffbfbbfff",
  "fffff8f8fdfffffff9f89dfaf89df9fcfdfefcdff8fc9ff8ff9ff8f8fff8fc9df8fc9df8f8bdfff99dfafa",
  "bffffabffffcddfffafff0f0b502f33626f2b631fff51ffffff1f03442f0b4f3f1b513f13f10ffb60fffff",
  "f0f2342ffffff0f434f8f8340ffffff4f0340ff2f66g12/0f1f5c1f136ffff7674f1f40ffffff1f11646f5",
  "544ff19f02fb3f2ff53620ff1640f91c2ff1bc00f5f4f9f1340ff1151ffffffff3362ffddcc3fbff34f095",
  "2ff17734f61434fef46g12/6f0143df01424f01f2dfa9ea5ff1666f23624ff94fffffffcf03ffff99db5f1",
  "353ff3373ff55f76faffb8f89d84f57e40f016f0f1f41ffffff5f0144ffffff1ff1f23ff3f30f01601ff35",
  "50ff1528f0940ffffff8f03f0ff1351ff0150ff2bf2ffe7662faff35fd9535f9373ffd9535f9f73g12/7fd",
  "3537fb3735f91f3df99fbfff9df5f915f5f99535fd15fdf9357ff9157df9157ffb373fff7777ffff7g120/",
  "8f8fdf8ffbef8f8fcf8f8fefffffffbffbffafa9cf9f89cf8f89ff9f99ff8ff9df8f8bff8f89cfaffbefff",
  "cbcfffbddfafbbefffabefffffffafafff"]

/-- Packed bitset 45 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask45 : Nat := sunMask% [
  "dfddf58f93f08f91f38f9ff0ffffffff91f4af93f29f91ff8f91f0ff99f88ff1f4eff5f6ffffff8fd1ff8f",
  "93f0ff91f18f91f0ffb3f2ffd5f4bfbff30f2950ffffff0f29430f2f40ffffff1f29442f294f5f7d740f29",
  "f00ff9600ff9441f39530f29402f6bff8f2b60ff39f10f2940ff2b62ff6d44g126/0f59f21f53738fc9eb4",
  "f4f66g12/afcfea1f41620f41f21f41620ff1660f41620f496fffffff8f4362fff1f30f4162ff63f2ff456",
  "62feff31ff95a1ff3f81ff14b1fff48g12/3ff15b1ff1481ff1f81ff1681ff14c1ff14a3ff9481ff15ffff",
  "34ffff1591ff14ffff36afff54d7g11/2f336f2f237g13/3f236f2f236f3f236fffffffff236f2ff36f2f2",
  "36fefffff2f636faf237fff337f2f33ffffbbeffff7ff3fafff1ff9505f57641f0143g12/1f01443f01601",
  "f2160ffffff3f3362g14/5d559ff9cf9f0340ff33731f1151ffabeaff45643ffff35ffd55ffffff4ff5475",
  "fff45ffffff5ff546fffffffff554ffffff4ff564fff5555ff5f64fff444ff56fcfffcefff555fffffffff",
  "766ffffff6ffff75f19514f136f4f45474f1f4fffffff5f214fffffff5f11534f01f04f11624fff44fffff",
  "f4f09425f714fffffffff5555fffffffff363ff45446faff37fdd553fbf733f9953bf9ff9ffffff3ff9553",
  "f9951bf9bd9ff99f13f99733ff9553f99533fb9513ff9ffbfbb73ff99513f9951ffbb73ffff773fbff30f4",
  "b500f73600f63430f4f40ffffff1f43442f734fff4745ffffff0f63608ffbccff43428fefc80f435ffffff",
  "fff5351ffffffff6362ff47442feff3bf99f93f13f13f11f3bg11/3ff1f73f11f33f1ff13f11f13f31f1ff",
  "ffff3ff3f37f5df53f51ffbf13f1ff1ff1ff33f3ff33f3ff55ff3fbff30f0ff05f5f7f1f1f530f2f40ffff",
  "ff1f0f442f0f4f1f0f400f0ff00f1f600fff44ffffff0f0f403f5f5f8f0ff0ff1f510f0f40ff2f62ff4f44",
  "g126/1f09502f336f2ff3630f0f41ffffff1f11442f015f1f03400f01f00ff1603ff3552f01420f09400f4",
  "14faf2362ff11510f0140ff23f2fff5552faff3ff2b726ff7662f33733f3f73ffffff3f23f7ff67663f236",
  "33f33f32f23f26ff7666f77662ffb626f676faf2f62ff3373ffffffff3362ff676f2ffff38f89ffbfbbfff",
  "fffff8f8fdfffffff9f89dfaf89df9f8fdfcfcdff8f89ff8ff9ff8f8fff8f89df8fc9df8f8bdfff99dfafa",
  "bffffabffffcddfffafff0f0b502f33622f23631fff51ffffff1f03442f034f1f13513f13f10ff360fffff",
  "f0f2342ffffff0f434f8f0340ffffff0f0340ff2f62g12/0f1f501f136ffff7670f1f40ffffff1f11646f5",
  "544ff11f02f33f2ff13620ff1640f1142ff1b400f5f4f9f1340ff1151ffffffff3362ffddcc3fbff34f095",
  "2ff13734f21434f6f46g12/6f01435f01424f01f2dfa9ea5ff1666f23624ff94fffffffcf03ffff99db5f1",
  "353ff3373ff55f76faff38f89d84f57640f016f0f1f41ffffff1f0144ffffff1ff1f23ff3f30f01601ff35",
  "50ff1520f0940ffffff8f03f0ff1351ff0150ff23f2ff67662faff35f99535f9373ff91535f9f73g12/7f9",
  "3537fb3735f91f3df99fbfff9df5f915f5f99535fd15fdf9353ff91535f9153ffb373fff7777ffff3g120/",
  "8f8fdf8ffbef8f8fcf8f8fefffffffbffbffafa9cf9f89cf8f89ff9f99ff8ff9df8f8bff8f89cfaffbefff",
  "8bcfffb9dfafbbefffabefffffffafafff"]

/-- Packed bitset 46 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask46 : Nat := sunMask% [
  "ffdfffbfffffcfdfffag13/bfffefbg11/dfffffbfffffffffeg11/cfdfffcfdfffffbfffafbg21/3fbf73",
  "g12/bfbfffffffffbfffff3fffff7fff77g12/bffff77fbff3g16/77ffbfffbfbfffffbff7ffff77g131/b",
  "ffff7bg29/bg16/7g29/7g12/bfffffbg11/bg126/efff7fefff7g17/7feg41/eg17/eg23/7fff7affffff",
  "7fff4g19/7fff69ffff6affffff7fff7g19/dfffcfdg16/bfffffbffff6dffffffdfffdfffffffdfff4f5f",
  "fff5g10/66g10/5cffffffcffffeffff557ffff7ffffffdfffffcfffcfffff7g11/77g12/5f9f51efff6ff",
  "fffff5f9g11/bfefffffffdfff53efeff64fff76effff5g28/7g11/73ffffff6faff37fdf573fff7bbfbf5",
  "g17/7fff9fdbg12/3fff73bffff73fbff3g20/bf7f7fbffbffff7fffff7f3fbff37fdfddbfff6b7fef6fff",
  "cfffffffffbfff663fff7fffff4fffffff3fff64ffffffffeff2ffffff7g15/7g12/3ffff45ffefffbffff",
  "dffffff7g23/3ffff73ffff5fffff5fffff5ffffff3g11/7g10/dg11/7g12/7fffff0f9ff07fff7fdf9fdf",
  "6feff4ffffffbfffffafffcf5fff446fcfff0fbff0efff44g12/7fdfdfefcff4ffbf7g11/73ffff57g126/",
  "1fdf55bfffef2fff6f8fcg21/9fff4fefcffc5ffff7bfff5dafeffeffffffcfdfcfefefe6ffffffafefeff",
  "ffff7ffff552feg129/bg11/8g17/afffff9fffffefffff8fffffafffffeg11/cfffdfffffdg23/dffffff",
  "fff9f75ffffff6fbf6f5ffff1ffffffffbfe66fcf6f7fff717fdff76fff7fffffff6feff6ffffff5fcfffe",
  "fef66ffffff6fafefffbf77g12/dffffdg12/dffff9ffffffffbfffffdffdfffff9g11/bfffffdffbffbff",
  "ffffdfdg11/bg11/bffbfffffdffffffffdf5effff7fffffff6feff6g12/6fdf47ffff666ffff6ffffeeff",
  "fffe6feff6g24/7ffff7ffff7fffffffefefffefdfffeg13/9g21/bfffff7fffffbf9fffffffffbg17/efc",
  "fffffff7fffafffffbfffffffff3fbfffdfff5fffff7fffffff5g17/7fff5f7fff7f7fffffdfffffffffdf",
  "7g11/5fffdfdg27/7g127/bfdfffbfffffafcfdfafcfffffffffbg11/bfffffffcfffbfdfffffffffafeff",
  "fffffffeg17/bg17/efffff"]

/-- Packed bitset 47 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask47 : Nat := sunMask% [
  "ffffffbfffffcfffffag47/eg17/cg11/ag274/bg29/bg65/bg11/bg240/7g15/dg37/7g57/efffffffdff",
  "fdg11/cffffffdg11/eg11/effffffcffffeffffddg18/cfffcg31/7ffff3g41/bfffff77ffff7g47/7g11",
  "/3ffffdfbffffbbfffdg24/bg18/bg40/bg12/bffffbg120/bg41/bffffdfffffdfffffdffffffbg22/dg3",
  "0/0ffff07fffffffffdf6ffff4g18/7ffff6efffff0ffff0efffccg12/7fffdfeffffcg17/3g132/5fffd5",
  "g36/dg10/d5ffff7ffffddg12/dfffdg24/7ffffdg133/bg11/ag23/bg11/ag11/eg11/efffdg42/5g10/e",
  "ffffff3g10/eg18/7g34/e7g10/effffff7g136/deg12/7ffff6g29/6ffffeefffffe7g29/7g23/eg41/bg",
  "11/bg29/eg29/bg245/bfffffbfffffafffdfag11/bg23/bg23/eg17/bg17/efffff"]

/-- Packed bitset 48 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask48 : Nat := sunMask% [
  "ffffffbg11/ag47/eg11/efdfffcfdfffffffffeg28/bg24/bg29/bg35/bg148/bfffffbg46/7g42/bg17/",
  "bg130/7g23/7g43/eg161/dfffdg13/dffffdg10/eeg10/dcffffffcffffeffffddg12/dfffffdfffcg31/",
  "7fff73ffff7fffffff7g27/77ffffff7fff77fffff7g60/bffffbg29/bg12/bffffbbfffffbg47/bffffbf",
  "fffddffffffffefffffdg13/66g10/4g11/eeffffffffeff7g40/55ffefffbffffdg35/7fffffdfffff5ff",
  "fffdffffff3g11/7g10/dg11/7g18/0ffff07fff7fffffff6ffff4ffffffbg17/6fefff0ffff0efff44g12",
  "/7fffdfefeff4g150/3fff5dbfffefffffff9g23/dfffefeffffc5fffffbfff7fbg11/cfffcfefffe6ffff",
  "ffefffeg11/55ag131/bg11/8g23/dfffffefffffafffffag17/cfffdfffffdg23/dg12/5g12/5ffff5g11",
  "/7g12/7fdff76g11/6feff7ffffff5fcfffefeff7ffffff6feg21/dg17/dg40/bg18/dg45/5eg12/6ffff6",
  "g14/dff7ffff666ffffeffffeefffffeg30/7ffff7g18/eg19/dg35/dfffffffffbg19/cg11/eg15/bffff",
  "fdfff5fffff7fffffff5g23/7fffff7fffffdfffffffffdf7g11/5fffdfdg27/7g127/bfffffbg11/afdff",
  "fffffffbg37/eg27/bg17/efffff"]

/-- Packed bitset 49 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask49 : Nat := sunMask% [
  "ffffffbfffffdfffffag47/eg17/dg11/eg274/bg234/eg237/dg13/dffffdg11/eg11/effffffcffffeff",
  "ffddg12/dfffffcfffcg31/5ffff1g12/5g23/dffff7ffffff5ffff7fffff5g48/7g11/3ffffbbg28/bg18",
  "/bffff7g48/3ffff3ffffdg30/7g23/7g11/7g40/dfffffffbffffdg36/bffffdfffffdfffffdffffffbg2",
  "2/dg30/0ffff07fffffdfffff6ffff4g18/7fffe66fffff0ffff0efffccg12/7fffdfeffff4g150/3ffff5",
  "bg11/dg23/9g10/d5fffffbfffddbg11/dfffdg29/df3g131/bg11/ag23/bfffffefffffafffffafffffeg",
  "11/efffdfffffdg36/5g17/3g11/7g17/7g17/7g16/e7g10/eg143/deg12/7ffff6g22/e67ffffeffffeef",
  "ffffeg30/7ffff7g18/efffffeg35/bg71/bfffffdfffdg37/7fffff7fffffdfffffffffdf7g11/5fffdfd",
  "g155/bfffffbfffffbfffffag11/bg11/bg11/bg59/efffff"]

/-- Packed bitset 50 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask50 : Nat := sunMask% [
  "ffffffbg11/ag47/eg17/cg11/ag23/7fff77g36/7fff77g17/77ffff7g17/7g22/7g138/bg29/bg16/7g6",
  "0/bg360/dfffdg13/5g27/7effffffcffffeffff557ffff7g12/cfffcfffff7g25/7ffff3eg40/7effff66",
  "ffff6effff7g58/dfbffffbg29/bg12/bffffbbfffffbffffbg29/bg12/bffffbffffddg48/bfffecg11/a",
  "g40/cfffffffbffffdg41/dfffffdfffffdffffffbg22/dg30/0ffff07fff7fffffff7g21/efdfffccefff",
  "ff0ffff0efff44g12/7fffdfeffff4ffff7g145/7fff55g12/dg23/dfffcfeffffd5ffff7ffff7g17/cfef",
  "ffe6ffffffefffeg11/5feg131/bg11/ag29/efffffag23/efffdfffffdg36/5g47/7g34/e7g10/eg37/dg",
  "28/dg30/dg45/5effff7fffffff6g21/7fffff6eeffffeffffeefffffe6ffffeg24/7g17/efffffeg53/bg",
  "29/efffffffff7g19/bfffffdfff5g35/7f7fff7fffffffdfffffffffdf7g11/5fffdfdg27/7g127/bffff",
  "fbg11/ag35/bg11/eg11/eg17/bg17/efffff"]

/-- Packed bitset 51 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask51 : Nat := sunMask% [
  "g120/dffffdg12/dfffddffffff9fffddg18/9ffff9bg15/ddbfffffdffffdg150/2ffff69ffff3ffffffc",
  "fffe6g12/efffff7ffff66fffff9fffff6fffff1fffff9fffefffffff8ffff6ffffff6ffff2g11/7fffff3",
  "g134/eg23/6fff7g13/efffffffff7g11/6f6fffefefffffffff7f7g141/dffffdg12/dfffd5ffffffdfff",
  "ceg11/effffff4ffff4ffffd5ffffffdffff44fffffffffceg24/effff7g10/efffefffdfbfdg19/7ffff7",
  "6fefff4fffe26ffff5ffffffffafc2g35/4g12/bfbffbff9ffffffffdffffffbfffddffbff9ffffffffdff",
  "dbfbffbffffddbfffdfffbff9g36/bfbffbfffff5ffffffff6fffff7fe6ffffffffdfdcff7g17/6ff2ffff",
  "ffff6fcfffefecff4g32/4g11/dg30/7f7ff7g11/5fffffdffffff7fffffff7ff57f7fffff7ff5g11/7g18",
  "/8ffffcg12/effffcffffff9fffddeg11/effffdcffff8efffccffffff9ffffcbfffff8ffffcffffffefff",
  "fag11/eg126/3ffffdbg11/9g11/dfffff7fffff7fffffeffffdfffff83fffff3g10/acfffffeffffeffff",
  "ff6g16/daffffbg120/bfffffbfbfffffffff9f9fdfffffffff8fdfffcg11/cfff9fcfffbfffffffafff9f",
  "cfdfffcfffffdfdfffffffffag26/63f3ff2ff2fffbffff7ffffff9faffeefafffffffff7ffff7fffff2ff",
  "ffff0f2fffffffff0f6fffefeff6ffffff6f6ff6g24/1f5fffffffffcf5fffffffffbfbfef6f5fffffffff",
  "6fffffff5feb2fffefffffffffbfeb8fdfff9f5g38/eg16/c6g14/aff3fffff7ffcfffffafeafffff6g35/",
  "3g18/efffff7f5fefffffffff5fdfffffffffcfdfffffff7g11/6f4fef7fffffffffdfff4fefffffffff4g",
  "27/efefff5ffff77g11/dg17/7ffff37ffff7ffffffdffffbffffdf5fffdfdfffdf5g10/7g11/7g11/7fff",
  "ff7g120/afffffbg11/efdfffffffffbfffffeg23/afffffffeg47/efff"]

/-- Packed bitset 52 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask52 : Nat := sunMask% [
  "g150/bg220/bg89/bg17/bg134/eg23/eg17/eg21/ef7fffeg11/7g143/dg17/dffffdg10/eeg11/efffff",
  "fcffffeffffddg12/cfffffffffceg48/dg23/7ffff7g11/77ffff5g10/d7g35/dg12/bffffbffbg15/bff",
  "fffffbffbg72/bfbffbfffff5ffffffff6fffff7ffeg11/eff7g17/effeg53/dg11/dg30/7f7ff7g11/5ff",
  "fffdg14/7ff57f7ffffffffdg11/7g18/affffcg12/effffcffffffbfffffeg11/efffffcffffcefffccg1",
  "1/cffffffeffffcg150/3ffffdbg11/9g17/7g11/effffdffffff7g16/eefffffeffffeffffff6g16/dag1",
  "31/bg11/9g35/dg33/dg36/7ffffffff3fffbffff7ffffffbfaffeefag14/7fffff6g18/cf6fffefeff6ff",
  "ffffef6g27/7g11/cg17/6g11/6fffffffffefefffeg11/efcg46/eg17/6g17/7fffff7ffffffffefeefff",
  "ff6g35/7g138/5g17/dg23/7g21/dg11/df5g161/afffffbg11/efdfffffffffbg85/efff"]

/-- Packed bitset 53 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask53 : Nat := sunMask% [
  "g155/dg18/dg22/dg11/dg155/efffffbg10/eg24/eg41/eg11/ag17/bg134/eg41/eg29/eg153/dg17/df",
  "ffdg31/dfffffffffdg23/cg45/eg32/7g10/e7fffff5ffffffffafe2g35/dg20/dffffffffdffffffbfff",
  "ddg14/dffdg10/ddg48/bfbffbfffff7ffffffff7g17/dfdg45/5g164/cg24/9ffffdg18/dffffdfffffdg",
  "11/cffffffbffffeg150/bffffdbg11/9g11/dg22/dfffffdffffffbg10/eg11/eg24/bffffbg126/bg11/",
  "9fdfdfffffffff9fdfffeg11/cfffdfcg11/afffffcg11/dfdfffffffffag26/6bf3ffaffffffbffff7fff",
  "fff9fffffffeg14/7fffff7ffffff9f2fffffffffdf7fffffeffeffffffff6ff6g24/bg23/bg27/efffffe",
  "g19/bg57/eg27/dfffffffeg81/5fdg11/dg21/4feg15/4fefffffffff4g29/efffdffff7g12/dg22/7fff",
  "ff7g16/dfdg11/dg10/7g11/7g17/7g120/bfffffbg13/dfffffffffbg37/eg47/efff"]

/-- Packed bitset 54 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask54 : Nat := sunMask% [
  "g120/dg29/bg23/dg21/ddffffffdffffdg155/efffffbg35/eg28/eg12/eg11/ag17/bg134/eg23/eg17/",
  "eg183/dg29/dfffcg19/dfffffffffdg13/dfffffffffdg78/7g11/7fffff5ffffffffbfd3g35/dg14/bff",
  "bffbg15/bfffdfffbffbffffffffdg15/bg47/bfbffbfffff7ffffffff6ffffffffeffffffffdfdeff7g17",
  "/6ff6ffffffffefefffffffff5g32/eg126/bffffcg24/9fffddg18/dffffcfffffdg11/cffffff9ffffeg",
  "23/eg126/bffffdbg23/dg22/dfffffeffffffbg10/eg11/eg23/dbg131/bg13/dg13/dg15/cfffdfcg11/",
  "ag17/dfdfffffffffag26/6ffffffff2ffffffff7ffffff9ffffeg17/7fffff6ffffffbf2fffffffffdf7f",
  "ffffeff6ffffffffeg27/bg23/bg33/eg13/dfffffbg73/bg11/cfffffffeg181/dg46/7g16/dfdg11/dg1",
  "0/7g11/7g17/7g120/bfffffbg13/dfffffffffbg37/eg47/efff"]

/-- Packed bitset 55 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask55 : Nat := sunMask% [
  "g150/bg28/dg17/dg11/dg150/bffff7bffffbg35/7g24/bg11/bffff7g11/3g17/bg134/eg23/eg17/eg2",
  "3/efffffeg153/dg17/dfffdg31/cfffffffffdg13/dfffffffffcg25/eg19/eg32/7ffffffcfffe3effff",
  "5ffffffffefe2g35/dg20/bg15/bg19/dg13/dg49/bfbffbfffff7ffffffff7fffff7g38/bg20/5g44/dg3",
  "2/7ff7g11/5fffffdg14/7ff5ff7ffffffffdg11/7g18/effffcg24/bfffffeg11/efffffcffff9efffecf",
  "fffff9ffffcffffffaffffcffffffeffffag138/bffffdbg11/9g29/effffdfffff9g17/effffffeffffeg",
  "24/affffbg120/bfffffbg11/9fffdg31/9g17/9g15/dg36/6ff3ffbff2fffbg11/bfffffefeg14/7fffff",
  "3g18/df6fffefeff6ffffffef6ff6g24/9f5fffffffffcfdfffffffffbfffffeg11/efffffff7fefefffeg",
  "11/efdfdfffbf5g38/eg35/7g16/effffff6g35/7g26/5g11/5fdg31/ef4feg15/6fefffffffff4g27/efe",
  "fffdffff7g12/dg28/7g16/dg13/dg10/7g29/7g120/afffffbg11/efdfffffffffbfffffeg23/eg55/eff",
  "f"]

/-- Packed bitset 56 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask56 : Nat := sunMask% [
  "ffffffbfffffdfdfffbg13/dfffffffffbg37/dfffdfdg27/bg10/bg12/bffffbffffffbg214/bff7f7bff",
  "ffffff7g35/7f7g17/7g21/7ffbg17/bg134/eg21/7f6g17/efffffffff7g11/7f7fffffff7fffffff7f7g",
  "141/dfffddg12/dffffdffffffdfffceg11/effffffdffffeffffddg12/dfffffffffdg31/5fff51ff7f7f",
  "dfdfff5f5fffffffffdfffdfffffff7fff777fdfff5f5f77fffff5ffffffff7f57df7fdg30/57g11/3fff7",
  "bbg17/bfffdffffff3ffffffffdff77ffff7fffff73fffffffff57g10/77g24/3ffff3ffffd5ffffffff6f",
  "ffff5ffcffffffffcfccff7fffffff6fffffffff6f66ffffffff6fffffffddffffdg30/4g11/9ffffffff7",
  "g21/7f7ff3bg10/7fffffdffffffbfffffff7ff57f7fffff7ff5ffffffff7ff3g12/3fffffbffff8ffffff",
  "dg10/cffffff9fffddg14/efffdffffcffffccffffffffeffcbfffdfdfeffcg23/cg126/3ffff4bfff6fff",
  "ffff9ffff5ffffffdfffcf7fffffbfff6ffffffc5fffeeffff5d3g10/6dfffcfffffe6ffffff7fff6g12/5",
  "3fffffffff7b7fff77ff7g15/bfffffff7ff7ffffff7ffff7g10/777f7fffffffff7f7g45/bg11/9fdg13/",
  "dfffdfffbfffffffcfffdfcg11/efffffefff9fffdfffdfdfffffffbfeg25/51ffffffff7fff9ffff1ffff",
  "ff9fcffcg14/dff7ffff76ffffffff6fffffffff9f5fffffef66ffffffff6f6g24/eg17/eg29/effffeeff",
  "ffeeg10/eeg35/effffffdfff5eg12/5ffff6g12/7f5ff7ffff667fdffedfefeefffff6g20/efffffffff7",
  "fff77g138/5fff5g13/5g23/7fffff7g15/df7fffffffff5f5fffdfdg15/7g139/bfffffbfffffbfffffbf",
  "dfffffffffbg11/bg25/efffffdfdfffffefffcfcg27/efff"]

/-- Packed bitset 57 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask57 : Nat := sunMask% [
  "ffffffbfffffdfffffbg23/bg71/bg256/bg486/dffffdg23/effffffdffffeffffddg12/dg41/7ffff3g1",
  "2/5g23/7ffff7ffffff5ffff7fffff5g48/7g11/3ffffbbg28/3g12/7ffff7fffff7g48/3ffff3g59/7g53",
  "/7g47/7bg16/dg18/7g10/dg11/7g12/7fffffbffffaffffffdg10/cg30/dffffcffffccg16/dfdffffcg3",
  "96/bg11/9g23/bg11/dg23/dfffdfffffdg36/3g17/1g11/eg17/7g35/6g35/eg17/eg41/eg59/eg12/5ff",
  "ff6g17/7ffffe67ffffedfffeefffffeg30/7ffff7g138/7g17/5g29/7g15/df7g11/5fffdfdg155/bffff",
  "fbfffffbfffffbg11/bg11/bg39/efffffcg31/"]

/-- Packed bitset 58 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask58 : Nat := sunMask% [
  "g150/bg220/bg89/bg17/bg134/eg21/7f6g17/efffffffff7g11/7f7g159/dfffddg17/dffffffdfffceg",
  "11/effffffdffffeffffddg12/dg41/5fffd5ffffffffdfffffdg21/7ffff77fdfffffdff7fffff5g10/d7",
  "ffffdg30/dg17/bg18/bfffdffffffbg72/bffffbfffff5g14/7g11/dffdff7g17/7ff7g17/dg35/dg126/",
  "bffffcg17/cffffff9fffddg18/dffffcffffddg16/dfdffffeg23/eg372/bg13/dg29/cfffdfcg11/efff",
  "ffefffdfffffffdg11/eg26/7g17/7ffffff9feffeg17/7fffff6ffffffff6fffffffffdf7fffffeff6fff",
  "fffffeg85/eg59/dg45/dfffffefeg181/5fffdg59/dg13/5fffdg157/bfffffbg13/dfffffffffbg51/eg",
  "37/"]

/-- Packed bitset 59 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask59 : Nat := sunMask% [
  "g12/dg29/bg71/bg35/bg220/bg294/7g11/7g184/dg23/effffffdffffeffffddg12/dg41/7ffff3g36/7",
  "ffff77g10/7fffffdg10/d7dfffdg48/bbg28/bg34/dg37/bffffbg59/7g101/7bg16/dg17/5g11/5g11/7",
  "g18/bffffaffffffdg10/cffffffbg23/dffffcffffccg12/bfffdfdffffcg23/eg252/7ffff7g18/bg10/",
  "7ffffff7ffff7g11/77g59/bg35/bg11/dg23/9g46/7g17/1g11/eg17/7g34/e6g53/eg40/eeg10/eg36/e",
  "g64/eg181/7g47/7g15/dg13/5fffdg157/bfffffbfffffbg17/bg11/bg33/dfffffefffffcg31/"]

/-- Packed bitset 60 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask60 : Nat := sunMask% [
  "ffffffbg73/dfffffdg27/bg35/bg220/bg89/bg17/bg360/dfffdg13/dffffdg10/eeg11/effffffdffff",
  "effffddg12/dfffffffffdg31/5fffd5ffffffffdfff5fdg21/7ffff7ffdfffffdff7fffff5g10/d7g35/d",
  "g12/bffffbg29/bg24/bfffffffffdg37/bffffbffffddffffffffefffffdg13/eeg23/effffffffefffff",
  "fffdg35/dg11/dg30/7ffff7g11/7fffffdffffffbg10/57g10/dg11/7g18/bffffcg17/cffffffbg19/ef",
  "ffdffffcffffccffffffffeffcbfffdfffeffcg150/3ffffdbfffefffffff9g17/7g16/cg10/ddbg10/edf",
  "ffcfffffeeg23/dbg131/bg11/9g35/dg23/9fffdfffffdg36/7g17/7g11/eg17/7g14/efffffffffdffff",
  "fffeff6ffffffffeg145/deg12/7ffff6g12/7fdff7fffff67ffffeffffeefffffeg30/7ffff7g138/5fff",
  "dg13/5g23/7g21/df7fffffffffdf5fffdg157/bfffffbg13/dfffffffffbg51/efffffcg31/"]

/-- Packed bitset 61 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask61 : Nat := sunMask% [
  "fffdffbfbfffffdbfb8g13/bbfeef9ffbfffdff8fdff9ffbff99ff9fdg12/dfddffcfdfffffffff8f9ff8f",
  "ffffffffdfeffbfff7ffffbffffffffb9fb6f6f4fffffffbfbbeeef2bff7ffd7f2f6ffaefffee3ff9g10/e",
  "9faffffffef6ffeff79fbafafceffffffff6d4eg126/3ffff3bffff3fffffbffff7g18/b7fff77g10/773f",
  "ff7fffffff3g16/7fffff33ffff3g17/b7ff9fb7ffffbfff9ff5g17/7ffbfb7ff7ff1ff3f9dffffb1ff9fd",
  "ffffff3ff9f9dff5g11/5f91g14/dfdg12/6fbf7fffag15/7f6b7fefabff7fff7fffffffffafff7g11/eff",
  "fffff77g14/7g14/7ffffafff1ff9f97f7f7fffd5f7g18/7f73fbdff5f5ffffff3f7f77g14/5df5dfffffd",
  "f5fdfff7377g23/35ffff7fffffffff7f75fff5fffffff7fff66fffffffff75cffffff4ffff4ffff55ffff",
  "ff6ffff67fffffffffcefff75dg30/ef3f6fffe5f74f3fffffffff7f3bffffffff5ff557cff3ff4f7f624f",
  "ff44ffffffff69f2fff7g10/77f5g14/6744efaffffffdffbfbffbffbbfbg12/bfffffff9bfbffffdfffff",
  "ffbf9ffbbff9dfffffffbff9fffffdg11/9dfff9fdbg12/bfbffbfffff4ffffffff63f3ff4f4fffffffff7",
  "f667f73g14/afefee8ffbccg12/7g14/351g14/6744fffffbbff9f97f7ffbg24/7f53f37ffff5ff53f1bff",
  "ff9g12/7f7df57f77ffffdffdffdff1ff7ff3ffffffff77ffffffff0ffff07fff7fff1ff31f3fdfffffff3",
  "f2f66efcfffffffff0f2ff40fff604fff44ffffff0f4ff47f5fffef4ff4ffdf5f1fffd9ffffffff4f5cg12",
  "6/3ff9fdaf7f6fffffff9f3f5fffffff3f3bff7ff3ff5ff7cfafbbfcfffffd3ffb7fffffffaf6bf65fe5ff",
  "ef6fe6ff79d50fffcg10/555afag123/8ff9ffbg11/8fffdg10/bffeffbffdfffdfefffff8ffffffff9fff",
  "fffff8ff9ffdfffffcfffdffff9dfag15/dg12/4af3ff3ff2ff33g11/3f2fff6f0ffffffff53f1ff12ffff",
  "2g18/5f4fffefcff4ffffff4f4ff4g24/3f7ffffff7f7cf9g11/3bf76f57ffffffff6ff3f7ff5ff7affbf7",
  "fffffffffbffdf5fffdf5ff7ff5ff7g14/ddg11/df6g12/6fef6g13/6fdff7ffff466ff7f6ffefee7ffd66",
  "ffffff6ffdg20/7fffd7ffffffffd5ffefefffaff9ff6f7fffffffff2f1fdfffffff7f6fffffffff7ff5ff",
  "3ff3ffaf8g17/49ffffffffef4fffff53ffff0fdfffffffffefffbfbfffdff9f37fbf77ffdff35f9f7g13/",
  "7fd3ff7ff7f77fffffdffffbfff9dfffffffffd9f35fd5ffdfffd7ffd9dfdfbfdg11/77g126/9fffffbg11",
  "/9fdfffffffffbffbfffffbffdffdffffffff9fdfff9ff9dg29/dfbg17/bfffff"]

/-- Packed bitset 62 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask62 : Nat := sunMask% [
  "ffffffbfffffffdfff8g22/bffffffffdff9ffbff9g18/dfdfffcfdfffffffffafbffag36/efeg17/efff7",
  "fff7feffffefffffebg13/effeg18/afbffeg10/7g132/bfffffbg10/7g18/bg16/7g36/bfffffbg17/bg1",
  "26/6fff7g31/7g53/7g143/dffff7g11/75fff5g23/7effffffcffff6ffff55g22/cfffff5dg30/effffff",
  "feff77fbg26/7efffff6ffff6effff7g11/3g36/efafffffffffbffffbffbg23/bfffffffdg13/bfffdg29",
  "/dfffbffbg12/bfbffbfffffcffffffffefffffcfcg31/bffffeg35/9g16/cfffffffbffffdg41/dfffffd",
  "fffffdg17/dg11/dfffffdg24/0ffff07fff7fff9ff71fbfdg25/afaff50fff60efff44g11/47fdfffefcf",
  "f4ffdf5g17/7g132/dffff7fffffffdfffdg19/dfffcffffffdg10/7fffffffffeff6ffffffffefe6fffff",
  "7ffffeg11/5fffeg123/cfffffbg11/8fffdg19/dfffffefffffag23/dfffffffffdfffffdg17/dg12/5g1",
  "1/77g17/7feffffffff5ff9ff36ffff3g18/5fcfffefeff7ffffff6feg27/7g11/dfdg15/7g16/7fffff7f",
  "ffff7g12/dfdffffffff7ffdff7g29/eg12/6fef6g13/7fffffffff4eeffffeffffeefffffeg30/7g17/ef",
  "efffeg19/9g27/bfffffbf9g17/cfffffffffefcfffffdfffffag15/bfbfffdg21/7g13/7fffff7g11/dff",
  "fffffffdg19/dg27/7g127/9fffffbg11/9g35/9fdg37/dfbg23/"]

/-- Packed bitset 63 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask63 : Nat := sunMask% [
  "g142/5g23/7g193/bffff7bffff3g10/7g23/77g10/7fffff7fffffffbg16/7g11/3g17/bg130/7fffeg23",
  "/eg17/eg15/eg167/dg17/dfff5g23/7effffffcffff7ffff5g12/6g10/ceg40/6fffefffdfbg21/dfff57",
  "ffffffcfff73cffff5g11/3g17/5g17/5g20/bg31/dg47/dg19/bfbffbfffff7ffffffff7fffff7f7g15/7",
  "g15/bfffffbg33/77g17/7g11/dff7g29/5ff7fffffdfffff5fffffdg17/5ff7fffffdffdg30/cffffcfff",
  "f7g25/eg11/effffdcffff9cfff4cffffff8ffffcffffffeffffcffff7fdffff9g138/bffffdbf7f6fffff",
  "ff9f3g21/dfffcffffffcffffffbfff7g12/edfffffff7feefffffddfffeg12/dbfbg123/bfffffbg11/9f",
  "ffdg23/dfffffff9g17/9g11/dfffdfffffdg30/6bf3ff3ff2fffbg17/ef2g14/7effff3g18/df6fffefef",
  "f6g36/bf7fffffffffcfdg15/ef5fffffffffefffffff5fffag17/dfdfffdf5g38/eg16/7g13/effff7fff",
  "f46fffffeffefeffffff6g34/d7g14/efffefffffff7g11/5fdg63/4g11/4fdg19/dffff7ffffffffdfffd",
  "fdg17/dffffffff7ffffffdffffbffffdg13/dfdfffdffff7ffffdfdfffdg12/7g126/bfffffbg11/bfdg3",
  "9/bg33/dg25/"]

/-- Packed bitset 64 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask64 : Nat := sunMask% [
  "g120/7ffffbg24/bg11/7fff7g13/bg184/bfffffbg10/7g35/7g42/bg17/bg126/7fff7g21/7f7feg23/7",
  "g19/7g15/7g143/dg17/5fff5g11/66g10/5cffffffcffffeffff55g22/ceg38/7f6fffefff5f3g21/5fff",
  "57efffff4f7f766ffff5ffffffff6ff6g35/5efafffffffffbffffbffbg15/bfffffff9ffbg12/bffffbbf",
  "ffdg49/bfbffbfffffdffffffff6fffff5f7fffffffff7f76ff7g17/efeeg53/5g11/dg30/7f7ff7fffffd",
  "fffff5fffffdg14/7ff57f7ffffffffdffffffff7ff7g18/0ffff07fff7fffffff7fffdfffffffbfff66eg",
  "11/6fffff0ffff06fff44g11/47fffffeffff4g150/3ffffdbfff6fffffff9g17/7fffffdfffcfeffffcff",
  "ffff3fff7g12/edfffffefffeeffffffefffeg12/dag131/bg11/8fffdg13/efffffdfffffefffffbg23/d",
  "fffffffffdg36/7ffffffff3fff7g13/2fffef8fffffffff7fdff76ffff2g18/5f4fffefeff6ffffff6f6g",
  "27/7f7fffffffffcg13/bfff6f5fffffffff6g11/eg17/dfdfffff7g38/eg12/6fff7g13/6ffff7ffff466",
  "ffffeffefeefffffeg30/7ffff7g18/efffffff7g11/1g11/6fffffffff7fffff7fffffffdg17/6g11/4g1",
  "1/ag15/bfbfffdfffffffff7fffffff5fff7g19/7g11/dfffffffffdg13/5fffffdg155/bfffffbg11/bfd",
  "fffffffffbg89/"]

/-- Packed bitset 65 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask65 : Nat := sunMask% [
  "g134/bfffffef4g15/6g19/eg39/afcfffffffff6f4g127/7fffffbffff3g10/7g18/bg18/7g11/bg22/7f",
  "ffffbg17/b7ffbfbfffffbffffffdg17/7ffbffffffff5ffff9dffffbfffbfdffffff3ffff9dff5g11/5ff",
  "dg14/dfdg12/7fff7g31/7g17/7g11/eg47/3ffbfbffffffffd5g20/7f73fbdff5fdffffff7f7f7g18/ddf",
  "ffffdfdfdffff77g24/bdffff7fffffffff7f75fff5g22/7feffffff4ffff6ffff5g13/7fffffffffcefff",
  "77g31/efbfeffffff77fbg21/7ff7f7ffffff6ffff66fffe7g11/3fff7g13/7g14/e7e6eg19/bbfbg20/9b",
  "ffffffdg13/bg11/bg20/dffffbfdbg12/bfbffbg20/dfdg16/bg14/bfffffbffbdg58/dfd7g29/7f77f77",
  "ffff5ff7ff5fffffdg12/7ffff57f77ffffdffdg21/7ffffffff0ffff07fff7ffffff35fffdg13/eg11/5f",
  "fff50fff604fff4cffffff0ffff4ffffffeffffcffffffdffff9g10/5g130/9fdff7f6fffffffffbfdg16/",
  "3fffff7cfffbbfdfffffdfffb7g12/efff5ffffffeeg10/cg10/55dffbg123/dffdg38/dfffdg25/dfffff",
  "dfffffdfffdffffdg18/dg12/7ef3ff3fffff37g17/6f8ffffffff77f1ffb6ffff3g18/5f4fffefcg41/7f",
  "fffff7ffdf9g17/57g11/7g11/bg14/df5fffdfdg23/ddg13/eg12/6fef6g13/6fffffffffcefff7feg10/",
  "eeffffff6g27/dfffffffffd7ffefefffeff9ffff7fffffffff6f9g21/7ff5ff7ff3g34/cffffff7ffff8f",
  "dfffffffffefffffbfffdff9f3ffffffffdff3ffdf7g13/7fd3ff7ff7f7g15/bg13/bffffffdffffffffdf",
  "fffffdg11/77g126/9fffffbg11/9fdg18/bg20/9ffbdg49/bfffff"]

/-- Packed bitset 66 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask66 : Nat := sunMask% [
  "4f4c45447444ffc4f4444444ffffffc4444476f66646f4d4f44ef44f4f545ddf5fffffff44f6cf5cf4d47f",
  "777fddfdfdffffff44566ff46f56ffffffff2f22f13048ff9df9f1004ffffffff5f000f36222f7f1d3f766",
  "ffff080ff90f01fffffff10349f544c4f91319f9f139fffffffdfef9f16440f322236f6ee601388005f8f0",
  "11f9d5ffffff8100c123a2e247f8c86766fe8f898c2b2faaffffff0103c9dddfdd3b33bb19f1b3ffffff85",
  "46a0f766cc3333b7ff0c98f23f30f080f0f64456fffffff040f0f22ff2faf0d0ffffffff8a98fa2f3fffff",
  "fff00219f444d4fd1319fdf575fffffff40630ff2410f22233fffffffbbbfb57d5ffd13175ffffff911151",
  "33337313f5d15f5ff59fd9dbfb3f73ffffff11f35957d5d5ffffff19ff79ffffff1517f1f337733373731f",
  "9d1115b3118481ff0f8144ffffff84810426a3f206f1c075f7f51f99511f9ff1ffffff44ef4ddddddd1d93",
  "1b1df131fffffff48720ffffff76f7671f1d5900b4000091f1444444ffffffa40080ffffff02f0c044c7f4",
  "4f08004c4f44ffffff0013895445f4fb179919f333ffffff140f20ffffff2e22234f1c05ffffff62b2f7g1",
  "2/e61f0562322f62f0d55456f54f1805481f15g12/545fc5d91f9df9f1fdffffff551735f0340d6232a7ff",
  "0c00283000229ff0221044ffffffa2f222f2662222f9f0eccefc2f0f00280f00fffffff913197464c43913",
  "1f39f1b3ffffffa40631f864006676677f5dd51931191199f3111555ffffffd999b9f3b333fbfbd9f557g2",
  "0/179f195575f519f31919f531ffffff151731f1f53f3333331f1c1098f89f109ff2101054ffffffdc5654",
  "bebabafff2f25456fc1f5810181f10ffffff103f195f54d4b9bb99g12/165634f2f4103232336f4c44a9ff",
  "c8ffffff2f446fffffffe04002226332ffffff644fff2f480f284f20ffffff2063097464c43f531939ff31",
  "ffffff244620f2650822622f0fecf010f0f0f1c0f011d1f5ffffff93d1f12ae2f203f0f054c6f40fccf008",
  "cff8ffffff00c2f9f4d4f419d3f919f1f1ffffff04c6f0f5f5f5g12/afbff944cffdc8affdffffffc45ffd",
  "22fff303fff5667ff78f8ff96aaffbffffff222ffb54cff51d3ff919fff1ffffff050ff1ffffff222ffb0f",
  "2c902a3f2208a0f4193155ffffff8820f12a62228afacf5c67f4ff2880393f11ffffff8822f9fcfcc41933",
  "5919f9f1ffffff0c2620fc2c002a322bg120/5ffdff7af72258fcf27af6f6ffffffd8f50f7af72a5af4c25",
  "cf6f67fff0278ff06ffffff59f60b7ff4c65fff1b59f533fffffffcf622f8f4827af6274ffc4620320044c",
  "4f4g12/841f0f22f22256f5c44f46f40ff800480f0fffffff4f464d5444d41993193bf373ffffff4646fff",
  "f2400ffffffdfdddf91311f55d5ff999fdfffffffb3333f33773fffffffff57ffff7f7ff91f3fffffff191",
  "39f5755df19131f19f33fffffff151f3ff1bd1f333f3faf8ccaacb888ae88f8afa8ccffffffbeaaeabfbbb",
  "bafffc8eccefcbf999bac8f88ffffffaf8af9fccccdbd9bg14/af8ea8fcac88eeaeab8ffc8888b8f8fffff",
  "fa89fceffffff888888aaaabf9af8c8fcfefcffffff88cf98ffffff89cf89fccccc999b9999f9b9ffffffb",
  "eaefaf8adf8fbbbbb1f1d1108320f0081f0008044ffffff82050022622f02f0e0444ef4ffffff888ff8fff",
  "fff4f0a09ffffff19133d19f131ffffff0c4fa0f02424222223ffffff1171930098f0802064ffffff810f8",
  "82222222af2e24456feff08040c1f80g18/195399fdf131ffffff842620fffffffa22231f5d1f99bd9ff5d",
  "5ff11155fffffff93911ff3337f93f1df5557ff5f191f19ff1fffffff999bff55f5dfffffff3bff3ffffff",
  "ff51f3ff1751f37333f"]

/-- Packed bitset 67 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask67 : Nat := sunMask% [
  "4f4c45447444ffc4f4444444ffffffc4444466f66646f4d4f446f44f4f545d5f5fffffff44f64f54f4d47f",
  "777fddfdfdffffff44566ff46f54ffffffff2f22f13000ff99f9f1004ffffffff1f000f32222f3f1d1f766",
  "ffff080ff90f01fffffff10309f544c4f91319f9f131fffffffdfef9f12400f322236f6ee601308001f0f0",
  "11f1d5ffffff8100812322a203f0c06766f68f89882b2fa2ffffff010389dddfdd3b33bb19f1b1ffffff05",
  "06a0f564c43333b3ff0c10f03f10f080f0f44454fffffff000f0f22ff2f2f0d0ffffffff8898fa2f3fffff",
  "fff00219f444d4f91319fdf575fffffff40630ff2410f22233fffffffbbbfb55d5ff111155ffffff911151",
  "33337313f1d15f5ff59f99d9fb3f73ffffff11f3595555d5ffffff19ff71ffffff151771f337733333731f",
  "9d1115b1110481ff0f8144ffffff84810026a3f206f1c055f7f51f99111f9ff1ffffff44c74ddddddd1d93",
  "191df131fffffff48720ffffff76f7671f1d110030000091f1444444ffffff800000ffffff02f0c04447f4",
  "0f08004c4f44ffffff0013095445f4f9131919f131ffffff140f20ffffff2222234f1c05ffffff62b2f7g1",
  "2/c01f0562322742f0d54456f54f1805481f15g12/545fc5591f1df9f1f5ffffff551735f03405623227ff",
  "0c00203000209ff0201044ffffffa2f222f2222222f1f0eccefc2f0f00280f00fffffff113197444c43913",
  "1f39f131ffffff240631f024006676675f5d551131111191f1111155ffffff999999f33333fbf9d9f557g2",
  "0/111f195555d519f31919f131ffffff151731f1f51f3333331f1c1098f89f109ff0101054ffffffd45454",
  "bababafff2f25456f41f1810181f10ffffff101f195f54d4999b99g12/141630f0f4103232336f4c44a9ff",
  "88ffffff2f404fffffffa04000226332ffffff644fff2f480f284f00ffffff2043097444c43f531939ff31",
  "ffffff244620f0650022622f0fccf000f0f0f1c0f011d1f5ffffff91d1f122e2f203f0f044c6f40fc8f008",
  "cff0ffffff00c2f9f4d4f419d3f919f1f1ffffff04c6f0f5f5f5g12/8fbff944cff5888ffdffffffc45ff5",
  "22fff303fff1667ff78f8ff92a2ff3ffffff222ffb544ff5191ff919fff1ffffff050ff1ffffff222ff30f",
  "2c102a3f2208a0f0193155ffffff8820f12a22228af8cf5c67f4ff2800193f11ffffff0822f9fcf4c41933",
  "1919f1f1ffffff0c2620f824002a3223g120/5ffdff7af72258f4f27af676ffffffd8f50f7af7225af4c25",
  "cf6f65fff0258ff02ffffff59f60b5ff4c65fff1b59f533fffffffcf622f8f4027af6234ffc4400300044c",
  "4f4g12/801f0f22f22246f5c44f46f40ff800080f0fffffff4f464d5444d41913193bf333ffffff0406fff",
  "f2400ffffffdfdddf11311f55d5ff999fdfffffffb3333f33333ffffffff557ffff7f7ff91f1fffffff111",
  "31f5555df19131f19f13fffffff15173ff1351f333f3faf8c88acb888ac88f8af88ccffffffaeaaaabfbbb",
  "bafffc8eccefcbf9999ac8f88ffffffaf8af9fccccdbd9bg14/af8ea8fcac88aeaaab8ffc8888b8f8fffff",
  "f889fccffffff888888aaaabf8af8c8fcfefcffffff888f98ffffff898f89fccccc999b9999f9b9ffffffb",
  "eaefaf8adf8fbbbbb1f1d1100300f0081f0000044ffffff80010022222f02f0c04446f4ffffff888ff8fff",
  "fff0f0209ffffff19131919f131ffffff040f20f02400222223ffffff1131110090f0000044ffffff810f0",
  "022222222f2e24456f4ff0800081f00g18/191319f9f131ffffff040620fffffff222231f1d1f99b99ff5d",
  "5ff11115fffffff91111ff3333f13f1df5557ff1f191f19ff1fffffff999bff55f5dfffffff3bff3ffffff",
  "ff51f3ff1351f33333f"]

/-- Packed bitset 68 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask68 : Nat := sunMask% [
  "7fff67feffffffe7f7efefeeg12/7fff66f7f7ffffefff7fff7f7g17/7eg22/6ff76ff7ff7g21/bffffbbb",
  "g16/ebfffff3ffffeg10/bafaffffffff7e7effffffffbbbbg26/7e7ef6fffefbfffbf6fffffbbg16/2fff",
  "fff7ffff67ffffafffbg13/6fffefffffffbbffbfbfffbg14/7ffeff3ffbfffffbffffffbg26/bffbfffff",
  "bg14/bg10/7ff7ff7ffffffffbbg20/bfbg18/bf7fffffbbbg14/bfb373bff7f3g13/bbf7g14/7fff7g11/",
  "bfffffffff7fffbbffff7ff7g23/eg53/eg41/ef3fff7bffffbg31/33fbf377fff77fffbb7fff7fffffff7",
  "7g11/bffbbffffbbffffff7fff7g18/7fffffff7f7f7g21/7fff7fffffff7f7g25/7fff7g21/7f7f7f7g13",
  "/afeg10/abbbeeg24/effffeafffbabaafag14/eeffebbbbffbffffbffffffefeg135/bffffag13/bfbfeg",
  "21/bfbffffffbffffefeg11/efffffffffefbfbg26/bafbff6fff66bg11/afefeg25/e7efffefffff2feff",
  "fffffff6ee7ffffefffffffffbfffbfffffff7ff7f7ffef2fbff3bf3ffff3bffffafffff2bg17/2fefffff",
  "fffbffeffe2ffffaffefffffffff6g10/6bffffbbg11/6feg21/bffffbeeffffebbg15/bffffb33fff7e7f",
  "ff7efffff6abg10/7ffff76fff7fffffbbg11/7ffff7ffffffa2g17/aa7f6fbg23/bffffffe7f6ffffbag1",
  "5/7g10/bffbg15/7e7ffafaffab7g135/efffbfbfffeg16/bag19/bffbg18/effffbbg19/bfffffbffbf7f",
  "fff7fffffb7ffff7g18/7ff3b37ff7fffff7f77fffbb7bbfbfffffff7ff7fffffff7fffbbbfffffbffffff",
  "fff7g24/bfffffffffbg19/3g17/7ffbbf7g14/7fffffbffbfffffbg11/7ff3bffff3bf3feffffaffffffe",
  "feffag20/bffbffffffefeffeg25/eeg21/efefeffebfefeeafeg130/bff26a3feffffeeg12/bfebef33fb",
  "f7efeffeffffffeaag11/ef7fffffffbbbfffbg11/6ffff7f2a76ffaabefffffffbfffbbfffbf2afebeg13",
  "/6fe76f3ff3f36ffffeffffff3fbfbg19/bffbbbg12/efe7f7fffffffff32fffffffbfffbfffffffbbg19/",
  "37ffffffff7f7ff7fff3f7fff3g13/77g26/7ff3f73ff7f7ff"]

/-- Packed bitset 69 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask69 : Nat := sunMask% [
  "fffffffefffffff7f7g22/e7f7g14/7g43/eff76ff7ff7g45/eg11/eg11/efeg50/7f7eg200/7g53/7g27/",
  "7fffff7g31/7fff7g154/ef7fff7g37/77fffff7ffff7fffff7g41/7g22/7fffffff7f7f7g25/7fffffff7",
  "g27/7fff7g21/7f7f7f7g13/efeg14/eg25/effffeeffffefeefeg15/effeg18/efeg140/eg77/eg36/7ff",
  "f7eg16/eg25/efefffffffff7feg17/eg31/efffffff7ffff7fffffeg24/7feg11/effeeffffeffeg20/6g",
  "18/6g29/eeg34/e7fff7efffff6eg17/7fff7g18/7ffff7ffffffe7g17/ef7f7g32/effffffffeg45/7e7f",
  "fffeffff7g135/eg69/eg78/7g11/7fffff7g191/efeg65/eg21/efefefffffffefffeg133/eeefffffffe",
  "g15/efef7ffff7ffeffeffffffeeeg39/6ffff7f6e76fffffeg40/7ff7ffff7g12/7g44/7f7fffffffff7g",
  "41/7fffffffff7f7ff7fff7f7g18/7g26/7ffff77ff7f7ff"]

/-- Packed bitset 70 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask70 : Nat := sunMask% [
  "7fff77ffffffffe7ffffffeg17/eeffffffffefffffff7g53/7g21/bg23/ebg10/eg11/afeg51/efff7fff",
  "ffbfffbf7g23/ag11/6fffffafffbg25/bfffbfbg21/eg11/bg33/bffbg20/bg25/bbg20/bfbg149/eg97/",
  "3fff7bffffbg43/7fffbb7g27/bfffffbbg29/7fffffffff7f7g87/7f7fff7g26/bfbg27/effffeafffbab",
  "fbfag19/bffbg14/eg137/bg113/bffbff6ffff6g42/efefffefffff6feg39/7ff7f7ffefffffffff3ffff",
  "3bffffafffff2bg17/afeg11/effebffffbffeg21/bfffffbg11/6feg21/bffffbeg23/bffffbffffffeff",
  "ff7efffff6g28/bg12/7ffff7ffffffag19/e7f6g32/e7f6fffffag26/bffbg15/7f7ffafffffb7g139/bg",
  "22/bg23/bg23/bbg42/7g26/bbf7ffffffff7ff7fffbf7g26/bbg16/7g24/bfffffffffbg37/7fffbg31/b",
  "g21/bg20/bg20/bffbg60/efefffffbfffefeg135/2fag21/bfefef7g17/efag21/bfbfffbg11/6ffff7ff",
  "ff6g13/bfffbbfffbf2bffbg14/efefef7ffff76ffffeffffff3fbfbg19/bffbfbg12/effff7g22/bfffff",
  "ffbg20/bg11/7g12/bg46/7fffff7ff"]

/-- Packed bitset 71 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask71 : Nat := sunMask% [
  "fffffffeg10/eg21/eg38/eg22/efffeg27/bg23/ebg10/eg10/bafeg20/bbbg231/7g51/bf7g22/bfbb73",
  "fff7f7g13/bbg16/7fff7g11/bfffffffff7g36/eg97/3fff7bffffbg31/77fffff7ffff7fffbb7g24/bff",
  "bffffffbg10/7g18/7fffffff7f7f7g21/7g11/7g27/7fff7g21/7f7fff7g13/afeg11/bfbg26/effffeaf",
  "fffabaefag15/effffbfbg14/efeg135/bg60/eg53/bfbff6fff6eg12/efefeg25/efefffffffff6feffff",
  "fffff6ff7ffffeg29/efefffffff3ffff3bffffafffff3bg17/bfeg11/effebffffbffefffffffff6g10/7",
  "bffffbg12/efeg21/bffffffeffffeg17/bfffff77fff7e7fff7efffff6abg15/77fff7ffffffbg16/7fff",
  "fffa3g17/aa7f7fbg30/effffffffeg15/7g10/bffbg15/7f7ffffffffb7g139/bfbg20/bbg19/bffbg23/",
  "bbg19/bfffffbffff7g10/bg24/7ffbff7ff7fffff7ff7fffbb7bbg32/bfffffffff7g139/effffffffeg3",
  "8/eg25/eeg21/efefeffeffffefeg136/ea7g20/bfefef7ffff7efefffffffffeeag21/bfbfffbg11/efff",
  "f7f6a76g13/bfffbbfffbffbffbg14/7ff77f7ff7f7g12/3fbfbg19/bffbbbg27/3g12/bfffffffbbg19/3",
  "fffffffff7f7ffffffff7g17/77g26/7ffffffff7f7ff"]

/-- Packed bitset 72 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask72 : Nat := sunMask% [
  "7g14/7g25/effffffffeg51/eff7g52/eg11/eg65/e7g482/7g41/7ffff7ffffff7g70/7fffffffff7f7g3",
  "3/7g53/7f7fff7g13/eg42/effffeeffffeg42/eg142/eg53/eg60/7ffff6g42/efeg66/7ff7ffff7fffff",
  "eg24/efeg11/effeg48/6feg27/eg35/effff7eg47/7ffff7ffffffeg20/7f6g32/e7f6fffffeg45/7f7ff",
  "fffffff7g254/7g29/7g11/7g197/efeffeg84/efefffffffffefeg135/6fe7g22/efff7fffffefeg51/6f",
  "fff7ffe7ffffeg39/efeffffffff7eg53/efe7f7g63/7g59/7fffff7ff"]

/-- Packed bitset 73 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask73 : Nat := sunMask% [
  "g130/efffbfffffffeg15/ebefffffffffefffffabg54/efffabff6f7ff7af7ff6ffffffbffbg14/affbfb",
  "7fffffefe7febffbg26/bffbfb3ff3ffffffffeff7f3ff6fff7f73ffff3fffff7f7g27/affbg15/bbbg26/",
  "bfbbffff77ffffffff2fffff6f77ff2bg122/bfffffbfffffefefffffffeg64/bbfbffbg26/3ffffb3fff3",
  "b7ff3fb7ff77g25/7ff7ffff7b3g29/bf3fff3bffffffff7ffbffffff3f7bffff7fffffffff6ff7f7g18/e",
  "fffef7g11/6f7f7g45/77f7ff7fffeg23/bg19/efbfffffffefefffafbfbg25/bffbbg13/efffffffeg150",
  "/bg80/7g11/3f73ff6f7ff7g15/7g26/efeg51/6f77f7ff6fffff67ff7ffff77fffffffe3f63ff3g14/afe",
  "bff7fffff7fe7f63g32/bff3g11/6feff7g18/affffb6feg21/affffbg12/efeffbg35/bg18/ag20/3f6ff",
  "f3g17/bg11/7f6ff3bfag26/bffbfffff7ffffffff37f3ff7ff7ff33g139/a7g21/abg46/bb7fff33g11/3",
  "fffff77fffff7ffff72f3ff26ffff6g18/affffbfffff7eff7ff2ffffbg24/bfbffb3ff7fbffffff6f77g2",
  "0/bf3f3fffffffbg32/7ffff7g27/bfbbffbfffbfffffffffbfffffff7fbg17/afabfafffbg80/efaffbff",
  "ffefefefffefffffffbg77/bbbffffbbfffffffffag11/bbffffffffafbfffafaff2bg17/afefag43/bfff",
  "bfffff73ffffffeffff3ffff67g16/b3ffbff2fffb6g13/efafeffffff7effffeg33/bfbffff73ffffffef",
  "fff3ffffffffabff3fffffffffbfffffffbg20/bffffffff7ff7ffff7bg32/3fff3fffffffff7fffff7fff",
  "ff73ff"]

/-- Packed bitset 74 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask74 : Nat := sunMask% [
  "g130/efffbg23/ebg10/eg61/efffefff6fffffbffff6g24/afffff7fffffeffffebg29/bffffb3g31/bff",
  "fffff7g27/bffbg44/bfbbffff77g16/77g132/bfffffefefffffffeg67/bg29/7ffffb7fff3b7g45/3g29",
  "/bfffff3bg18/bf7bg17/7f7g22/eg64/7f7g30/bg29/efffffafffbg25/bffbg14/eg259/7g47/eg54/7f",
  "7g12/7ffff7fffffffff3f63ff3g14/affbffffffff7ff7f63g32/bff3g11/6g23/bffffb6g23/bffffbg1",
  "2/eg40/bg18/ag20/7f6g33/7f6fffffag26/bffbg15/7f7fffff7ff37g139/bg22/ag47/bbg23/7ffffff",
  "7fffff3f3fff7g23/bg14/7ff3g35/3g14/7g22/3f3g75/bfffffffbg17/7g109/efefffffffefefefffef",
  "ffffffbg85/bfffffffffeg11/bbffffffffbfbfffafaff7g18/afffeg43/bfffffffff77ffffffeffff7f",
  "fff67g16/b3fffff2fffbg14/efefeffffff7effffeg33/bfbffff77ffffffeffff7ffffffffabff7fffff",
  "ffffbfffffffbg20/bg50/3g26/7ff"]

/-- Packed bitset 75 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask75 : Nat := sunMask% [
  "g134/bg23/eg11/eg65/efffeg35/affbffffffffeg35/bffbffbffbg64/affbg16/bbg26/bfbbg14/eg11",
  "/bg129/bfffffffeg72/bg37/bbffffbfffbg42/bg29/bfbfffbbg18/bg41/eg77/eg45/bg15/bfbg43/eg",
  "307/eg86/eg18/ag16/ebg32/bffbg166/eg35/effbffbg26/bffbg26/bg211/bg37/efbg27/ag11/eg35/",
  "bg17/eg23/bfbg75/bffbffbfffbg19/bg229/eg21/efbg27/efffbg47/bffffffbg38/bffag18/efaffff",
  "fffffeffffeg33/bfbfffffbffffffeg13/ag42/bg50/bfffbg25/"]

/-- Packed bitset 76 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask76 : Nat := sunMask% [
  "g134/bg23/eg11/eg69/eg10/efffffffffbg14/affbfbffffffefeffebg29/bffbfbbg11/eg19/bg35/bf",
  "fbg44/bfbbg26/bg123/bfffffbfffffffeg72/bbfbg29/bffffbbfffbbfffffbg40/bg29/bfffffbbg18/",
  "bg41/eg17/eg59/eg45/bg13/afbfbg43/eg307/eg86/eg18/ag17/bg32/bffbg164/bfefffbg17/bg13/e",
  "ffbffbg26/bffbg26/bg163/bg47/bg37/efbffefffffeg18/affffbffffffeg10/bg24/bg17/eg23/bfff",
  "bg73/bfbbffbfffbg19/bg119/efeg129/ag29/ag47/bg10/bffffffeg27/bffffffafffbg14/efeffffff",
  "fffeffffeg33/bfbfffffbffffffeg13/afffbfffffffffbg28/bg50/bfffbg25/"]

/-- Packed bitset 77 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask77 : Nat := sunMask% [
  "g134/bg23/eg11/efffffabg58/efffefffffaffffeg24/ag11/effffeg30/bffffbbg67/bffbg15/bbbg2",
  "6/bfbbg156/bfffffffeg110/bfffffbg46/bg29/bfbfffbbg18/bg143/bg29/efffffbfbfbg25/bffbbg1",
  "3/eg307/eg65/eg18/bfebg17/ag16/ebg32/bffbg11/eg23/bg52/bg35/bg18/bg22/eg35/effbffbg26/",
  "bffbg26/bg140/bg22/bg47/bbg36/efbfffeg23/ag11/efffffbg29/bfffffbg11/eg25/bg77/bfffffff",
  "bg37/afebfeg84/efeg15/eg103/eg21/efbfffffag21/efffbg90/bfffffag18/efafffffffffeffffeg3",
  "3/bfbg12/eg13/abg20/bg20/bg50/bg29/"]

/-- Packed bitset 78 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask78 : Nat := sunMask% [
  "ffffffeeffefffefffeg18/effeefefffffeeg28/efffeg19/effeffefffeg14/3f6fffbfffff777g14/b6",
  "3fffff7ffff67ffffefeffb2f6ffffffffbffeg14/bff7g15/676fffffff6ffffeaffffefffff3bg17/2ff",
  "ff26ffffe6ffffeaffffe3ffffaffffff2ffffbffffffbffffb3ffff7g11/6fffffefffff7ffffffff3f33",
  "g10/7g15/3ff3fffff7g14/3f3g12/bfffff7ffbfbbffff77ffffffff7f7fffffffffbffbfffffffbbffbf",
  "ff7ffff777g13/3b3b737ff7f77f7ff7fffffbff3f73ffffffbbfffbfff7ffffffff7bfffbffffffff77f7",
  "ffffffbb7bf33fffff7fbf7ffea3ff2faf6g19/6ef7ef7ff7ff7fff7f3fbfffffffff7fff6fffffffffbbb",
  "f3fff3g10/77ffffffffeffff3ffffb3bff3bfff7fbg24/7ff7ffffffff7f7f3b7f7f7fffffff3bffbbfff",
  "ffffbffbffbff3fffffffff7f7fffffffbff3fbeffff7fffffffff7f7g18/6ff76f6ff7ffffffff6fff67f",
  "fff7g13/7ffff7g21/777fff7ffeg10/effbfa2fefff22bbbg20/6effffeefffeafafaa2aafa6fffffffbf",
  "fbb7ef7f6bbfbfffffff7fffffffef7f7ffe7e7eeg18/bbfbg19/bbbbg31/bfffbfffffffbbfbbbbbffbg1",
  "9/bbbbfbfffffffbffbfffffffff777g13/bffbffffffff7f77ffbfffff3b7f3g13/7f77g22/77fffff77f",
  "bb73ff6ffff6ffffeeg24/7f77f7ffffffee6fff6f6f6f6e6ff6ffffff6fff6f7e67f6g19/ef766ff676ff",
  "fffff2ffff23ffff2fffff23bg16/aaffffeffffe7efff73ffff3fafffaffffff2bfffbfefff6bbfffb3bg",
  "11/efffeg18/affffbfeefffebeg15/bbfff36ffff7ee7ff7efefff6aeffbffffff2bfffb7eeff7bffffb3",
  "bfff3ffffffff6ff7ffffffaaeffbfffffbfaff2ffeb3f6fb337g14/af322feffeffe77f6ff3fb3fb3f33f",
  "ffffffbfffbfefff6fbbffbfffff7fffffffef766ffff66ff33g122/7fffff7aff32fffffbfbg16/7aff3a",
  "7ffff67efff67fff32fbff36ffffff7fff3bg10/bbg13/eff77fffff7fafff76ffff62a3ff2fee7f6g18/2",
  "af3f27ff7f76f67fe3ffff36ag16/7e67f6fbbbfb3bfff3fffffffe67g20/bb7f3fffffffbfbg17/777g10",
  "/7ffff7fffff3fbfffffffbbffbfff7fffbbbbbfbbff3g11/7fffff7fbbfffffffffeg12/efefeg19/efff",
  "eefefffeffffffeeffeeffffffeffffffeeg23/efeefeefffeeefffeffffffabfffffffffebbg28/eg23/b",
  "ffbffffffffbbbbfffffbffffffffefffffeeffffbbfffbffff3afbfefffaff3ffff7g13/afefef6ffff7e",
  "f6fffffffffefaffbg10/6bffffffbfffffffff77ffffffff6fe7ff6f67g12/bbffb3fefbf2abab6g13/6e",
  "ef6f6effe66efffeffbf372ebfa2g18/bbfbfbffff77fffffffeff66fffffffaabf33ffffffbffbfffffff",
  "3bf77g14/b737ffff7ff7f77ffffffff3fffbg13/7ff7ffffffff3bff3fffffffff7f7fffffffbf73ff"]

/-- Packed bitset 79 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask79 : Nat := sunMask% [
  "g134/bg23/ebfffff7ffffeg10/bag74/3g23/3ffffffeffffeeffffeg12/effffbg11/bfffff7g11/6g23",
  "/bg29/3g35/bg11/bfffff7g35/bg27/bf3fff7f7g11/bg17/bg17/bfffffffff7f7g27/7ffffffeg28/7g",
  "42/7g10/77g13/3ffffbg48/7fff7b7fff7g20/bffffffff7g11/7g10/bfffffff7fffffffff7f7g21/7g4",
  "3/7g21/7f7fff7g13/eg12/effbg26/effffeeffffaefefeg18/eg50/bbfbg20/bg45/bbfbfbg24/bbbbg5",
  "6/bg60/bfbff6ffffeg30/7g11/eeefffefffffeeefffffffff6fffff7eeg29/e7efffffff2ffff2bffffa",
  "fffff3bbg16/bg11/7fffff3ffffbfbg10/2ffffbfffff6bbfffb7g42/effffeg23/7ffff7eefff7efffff",
  "6eg16/7ffff7ffffff7g16/7ffffffeg18/eb3f7fbfbg37/bfbbg14/bffffffffbffbg15/7f6ffffffffb3",
  "g139/bg23/bg17/ag17/bg11/bg30/7ffff7ffbffbfffff7g18/7ffbff7ff7ff7ff7ff7ffffb7bg24/bbfb",
  "7ffff3fffffffff7g34/bg41/bg22/bbg28/bfffffffffeg43/efffeg26/eg23/efeefeffffefefffeffff",
  "ffebfffffffffebg29/eg35/bbbg21/eefffffbg11/bfffffbg21/bfffff7ffff7g14/bg21/bfffffffff7",
  "7g11/7ffff7g13/bffffbfefbffabebeg13/7fef6f7ffff76efffeffffff3fbg21/bbfbfbffff7g20/bbbf",
  "f3g17/bbg19/3fffff7ff7ff7ffffffff7g17/7g27/7g10/7ff"]

/-- Packed bitset 80 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask80 : Nat := sunMask% [
  "g128/bfffffbg23/ebg10/eg61/efffffffeg16/7g18/effffbffffffeffffeg35/bg17/eg11/7g10/7g30",
  "/bg41/7fffffbffff7g24/bg134/eg72/bg32/3ffffb3fff7bfff7fbg38/7f7g35/7fffffffff7f7ffffff",
  "fbff7fbg36/efffef7g11/6g23/7g35/eg13/bg11/bg33/efbg53/eg207/7g32/77fffffff6g47/ef6fff6",
  "f6g23/effeg21/7ffff6fffffffff6ffff77g10/2g18/ag11/7ffff73ffffbg29/b3g16/eg147/3f6ff33g",
  "17/bg13/eff3ffbg26/bffbfffff7g11/efffff7ff37g122/7g41/7g11/7g70/72f3ff2ffe7f6g18/affff",
  "f7ffff76f67fe3ffffbg18/7f6ff6ffbffbg14/77g22/7g11/bg35/7g23/7fffffbg113/eg33/efefffeff",
  "fffffbg77/bbg28/bfffffffffafffefffeff3g18/afefeg43/bfffffffff77g10/effffff7g23/2ffab6g",
  "13/efefef7ffff76ffffeg33/bfbg26/aff33g20/77g16/bg38/7ff7ffffffff3fff7fffffffff7f7fffff",
  "ffff77ff"]

/-- Packed bitset 81 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask81 : Nat := sunMask% [
  "g128/bfffffbfffffff7g14/bebg10/efffffffefffbg31/7g15/ef6g24/3g23/bffffffeffffeg11/efff",
  "fffeffffbg11/bfffff7g11/6fffffefffff7g11/7g10/7g18/bg22/7g24/bfffff7g23/bg11/bfff7ffff",
  "f7g15/bfbff7ff7ff7g10/bg12/bffffbfff7ffffffff7bg13/7g14/7fffff7fff7g31/7ff7eg13/7g11/7",
  "g14/bff7fff7g25/3ffffb3fff7bg42/7fff7f7fff7g20/bfffffbff7g11/7g10/bfbfffff7fffffffff7f",
  "7g22/ef7ff7ffffffff6ffff7g18/7ffff7g21/7f7ffffffeg13/bff6fffff26fbbg20/7g11/efafea6fef",
  "e6g11/bfff7f7g11/7g14/e7e7eg19/bbfbg20/bbg32/bg11/bbfbfbfbg22/bfbbfbg54/bfffffbg56/bg5",
  "6/7fff7g13/7fffff7ff7f7g21/77ffff77fffffff2ffff37ffff7fffff23bg27/e7ffff73ffff3fffffef",
  "fffff2ffffbffffffbbfffb7bg15/eg137/bffff7ffff3f6fbf37g17/efffffeg12/3ffbf77g11/bfffff7",
  "fbbffbfffff7fffffffff766ffff66ffb3g247/7ffbff3fffff7g19/bfffffffff77fffff7ffff37g24/bb",
  "ffbfbg48/bg41/bg22/bbffffbg46/efefeg30/eg10/eeffffffefffffffeg33/efefffefffffffbffffff",
  "fffebbg64/bbbg28/bfffbffff7bg10/7ffff7g19/7g41/bfffffffff77g11/7ffff77g21/bf2ebab6g19/",
  "7fffe66ffffeffbff77fbff7g19/bfbfbg26/bbf33g17/3bf77g14/bfbfffff7g14/3g17/7ff7ffffffff3",
  "bff7g11/7fffffffbff3ff"]

/-- Packed bitset 82 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask82 : Nat := sunMask% [
  "g134/bg23/ebg10/eg69/7fffffbffffefffff7g18/affffeffffff6ffffebg29/bffffb3ffff7g11/7g34",
  "/7g15/bffbg44/bfbbfffff7g144/bg14/bffffffeg67/bfffbg25/3ffffbbfffbbg46/3g29/bfffff3g11",
  "/7fffffffbffbfffffff7fffffffff7f7g22/eg42/7g21/7f7fff7g26/bfbg27/efffffafffbg25/bffbg2",
  "06/bg59/bffbff6ffff7g42/efefffeg25/effeg21/7f7ffefffffffff3ffff3g11/23g17/ag11/7ffff73",
  "ffffbg23/efffffb3g65/bffffb7fffffeffff7eg23/7ffff7fffffbfffffbg11/7ffffffag19/b3f6fff3",
  "g29/7f6fffffbg26/bffbg15/7f7fffff7ffb3g139/bg22/bffffff7g40/bbg17/7fffff7ffffff7ffff7f",
  "fbffbfffff7g21/bfb7fffff7ff7ff7ffffbg23/7fffbfbfffffbfffffffff7g24/bfffffffffbg65/bfff",
  "ffffbg11/7g93/eg23/efefffffffefefffefffffffbg85/bg21/bg11/bfffffaff7g18/bfefef7g41/bff",
  "fffffff77g11/7ffff67g16/bbfffff2ffabg14/efefef7ffff76ffffeg33/bfbffff77g10/67ffffffffa",
  "bff3fffffffffbfffffff3fff7g16/bffffffff7ff7g26/7g11/3g15/7g10/7ff"]

/-- Packed bitset 83 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask83 : Nat := sunMask% [
  "6fff6fffffefffe7fffff766g16/ee7ffff7ffefffffff7g53/77ffffffffbfe6fffffeffbffbfff7g16/e",
  "bfafffff3ffe7fffffbg58/e7ff6fffefbfffafeg23/afffff7fffff6fffffafffbg25/bfffbf3g21/ef7f",
  "ffffffffbbg16/77g14/bffbfffffbfffffffffbbbg26/bfbbg20/bf33g130/bfbfffffefebffbfffeeg66",
  "/bg29/7fff7bffffbb3ffbff7ffff7g18/bffff37fffff7fffbbg28/bf3fff33g11/7ffffff3ffbfffffff",
  "7fffffffff7f7g22/eg10/7ffffff7g46/7f7fff77g25/bffffeg17/effffffeffffeafffbag24/bffbbg1",
  "3/efffffffffbbg130/bg15/bg36/bg56/bfbbfffffff6g15/7g16/effeffffffffeg54/7ffffefffffe7f",
  "f7ffff7bffffffff3f67ff7f7g12/afebffbfffff7fe7f6bg32/bffbffff7ffffff6feffffff7g14/bffff",
  "b6g23/bffffbbfffff6ffff7affffbg54/ag19/e7f6g32/e7f6fffffag26/bffbg15/7f7ffeff7ffb7g139",
  "/bfff7f6g16/affffff3g40/bbg21/7f3g10/7fbfbfff7g23/bffbbg10/7ff3ffb3g25/bffbbf3fff7g10/",
  "7ffffbfbg15/bfbfffffffffbg73/bg17/3fffbg15/efeffabg17/bfbffbg60/efefffffbffbefefffefff",
  "bfbfbfffffffffbg71/bfffbfffffffffefffffafffffbbg10/bfff2faffeffffe6g12/afefaf3fffffefe",
  "g33/bfbfff3fff77ffffff6ffff7ffff67g12/bffffbfffff2bfbg15/efabefbffff3effffeg30/bffbfbf",
  "fff77ffffffefeff7g22/bfffffffbg20/bffbffffffff7fffffbg32/3g20/7bffff7ff"]

/-- Packed bitset 84 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask84 : Nat := sunMask% [
  "7g14/7fffffffeg17/eg195/7g482/7g46/77fffff7g40/7g29/7fffffffff7f7g33/7g53/7f7fff7g31/e",
  "g24/effffefffffeg42/eg262/6g99/7g11/7ff7ffff7fffffffff7f6g18/eg16/eg48/6ffffffff7g20/6",
  "g35/eg65/eg20/7f6g33/7f6fffffeg45/7f7fffffffff7g145/eg147/7ff7g35/7g14/7g151/eg84/eg11",
  "/eg137/7g29/7g47/7ffff7ffffff6ffff7g29/eg18/eg11/eg53/eg68/7g38/7g20/7fffff7ff"]

/-- Packed bitset 85 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask85 : Nat := sunMask% [
  "g131/effbg23/eg11/effffffbg58/efff6fffffbg29/ag11/eg35/bfffbf3g23/7g28/7g14/bffbg15/bf",
  "bg26/bfbbg22/33g138/efebffffffeeg66/bg29/7g10/b3g35/7fffffffffbg29/bf3fff3bg18/3g20/7f",
  "7g87/7f7g30/bg29/efffffffffbg25/bfffbg13/eg262/7g15/7g16/eg11/eg54/7g10/e7ff7ffff7bfff",
  "fffff3f67ff7f7g12/affbffffffff7ff7f6bg32/bffbffff7ffffff6g23/bffffb6g28/bffffff6g10/bg",
  "54/ag20/7f6g32/e7f6fffffag26/bffbg15/7f7fffff7ffb7g139/bfffff7g16/ag47/bbg23/3g12/bfbf",
  "ff7g23/bffbbg10/7ff3ffb3g25/bffbbf3fff7g10/7g22/bg85/bg17/3g19/efeffabg83/efeg15/effff",
  "fffbg85/bfffffffffeg11/bbg10/bfff7fbffffffffeg12/efffbf7g43/bfffffff7fffffff6ffff7ffff",
  "77g17/bfffffag18/efafffffffffeffffeg33/bfbffff7fffffffeg35/bg20/bg50/3g26/7ff"]

/-- Packed bitset 86 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask86 : Nat := sunMask% [
  "g134/bg23/ebg10/eg65/efff6fffffbg29/ag11/6g35/bfffff3g67/bffbg44/bffbg20/bff3g138/eg10",
  "7/7g10/bg36/7g46/bg18/bg10/7fffffffff7f7g87/7f7g30/bg29/efffffag29/bffbg14/eg251/bffbf",
  "ffffff7g32/effeffffffffeg54/7ffffefffffe7ff7ffff7bffffffff3f6g18/affbg13/ebg32/bffbg11",
  "/6g23/bffffb6g23/bffffbffffffeffff7eg59/ag19/e7f6g32/e7f6fffffag26/bffbg15/7f7ffeff7ff",
  "b7g139/bg29/7g41/bg23/3g18/7g26/bg11/7ff7g32/bff7g14/7g146/efeffabg17/bfbffbg60/efefff",
  "ffbfffefefffeg103/efffffbfffffbbg14/2fag21/bfffff7g41/bfbffffffff7ffffff6ffff7fffff7g1",
  "2/bffffbfffff2bg17/efeffffffff7effffeg30/bffbfbfffff7ffffffefeff7g30/bg20/bg11/7g38/3g",
  "26/7ff"]

/-- Packed bitset 87 in the quad geo5r04pos x certificate. -/
noncomputable def certificateQuadGeo5R04PosXMask87 : Nat := sunMask% [
  "7g14/7g26/7g197/7g47/7g41/7g23/7g118/7g149/eg96/7g46/77g41/7ffff7g11/7g17/7fffffffff7f",
  "7g33/7g53/7f7g60/eg53/eg298/eg63/7g11/7ff7ffff7fffffffff7f6g18/eg16/eg48/6g29/6g35/6g6",
  "5/eg20/7f6g35/6fffffeg45/7f7fffff7fff7g169/7g65/7g57/7ff7g35/7g14/7g151/eg84/eg173/eg5",
  "8/7ffffffeffff7fffff7g23/eg18/eg11/effffeg48/eg107/7g26/7ff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R04PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R04PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R04PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R04PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R04PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R04PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R04PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R04PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R04PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R04PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R04PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R04PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R04PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R04PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R04PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R04PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R04PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R04PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R04PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R04PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R04PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R04PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R04PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R04PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R04PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R04PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R04PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R04PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R04PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R04PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R04PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R04PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R04PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R04PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R04PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R04PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R04PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R04PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R04PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R04PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R04PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R04PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R04PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R04PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R04PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R04PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R04PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R04PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R04PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R04PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo5R04PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo5R04PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo5R04PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo5R04PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo5R04PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo5R04PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo5R04PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo5R04PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo5R04PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo5R04PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo5R04PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo5R04PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo5R04PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo5R04PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo5R04PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo5R04PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo5R04PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo5R04PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo5R04PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo5R04PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo5R04PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo5R04PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo5R04PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo5R04PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo5R04PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo5R04PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo5R04PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo5R04PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo5R04PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo5R04PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo5R04PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo5R04PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo5R04PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo5R04PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo5R04PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo5R04PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo5R04PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo5R04PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [47240, 18344, 18393, 23880, 26158, 78344, 70638, 47367, 24357, 7413, 18572, 64198, 92409,
    203649, 83683, 85633, 180240, 18667, 84612, 18790, 214246, 26217, 7534, 42372, 64078, 180277,
    43075, 41274, 53990, 150241, 351, 188541, 69175, 108076, 7740, 100766, 183842, 215469, 151733,
    26711, 27707, 54800, 30536, 48397, 8038, 54380, 88770, 100611, 73635, 71672, 64332, 27467,
    225942, 151672, 54130, 18978, 8255, 19666, 27353, 78858, 33658, 127184, 88828, 36281, 230979,
    203794, 126703, 45779, 19649, 54402, 222368, 71925, 810, 219016, 70833, 113645, 253804,
    183685, 36333, 897, 45498, 93879, 211533, 27672, 64846, 199255, 121549, 112838, 100832,
    181273, 209812, 274479, 92467, 65028, 79176, 167932, 161330, 83946, 19582, 54613, 19107,
    151693, 8624, 36240, 54687, 206416, 132932, 64526, 92533, 166314, 48059, 8424, 64906, 19342,
    36225, 33928, 88572, 106107, 25062, 947, 135301, 24531, 100795, 24967, 8953, 41388, 192649,
    122033, 211249, 156641, 142129, 77434, 106382, 119357, 66354, 134376, 206851, 2264, 55233,
    113803, 188812, 55590, 56043, 44372, 211593, 34162, 205368, 176827, 9605, 239817, 163799,
    10841, 195609, 65019, 55743, 55750, 46852, 1471, 135643, 55104, 25114, 44350, 156353, 222878,
    169601, 48429, 211954, 126713, 119831, 48522, 120579, 135780, 10145, 72378, 45988, 49185,
    44196, 155461, 106725, 49240, 94825, 194410, 32904, 140235, 219482, 184123, 66467, 145146,
    244085, 215138, 94400, 145806, 50770, 95149, 135591, 80606, 67173, 107089, 140117, 145021,
    55844, 211830, 140429, 151864, 66266, 269111, 242310, 128971, 94869, 144162, 56534, 199398,
    135692, 45829, 71018, 55459, 85865, 181679, 142189, 47091, 151910, 34156, 127519, 165384,
    34217, 46020, 84015, 107749, 94840, 246542, 149572, 50634, 127108, 88597, 10976, 121566,
    150501, 220402, 12096, 50726, 152295, 222456, 92988, 106856, 80383, 114382, 2574, 57982,
    72483, 96456, 102217, 89422, 96846, 28734, 89550, 114440, 34686, 160696, 4171, 90112, 132700,
    218341, 47064, 203868, 156868, 96578, 90274, 141990, 83933, 149740, 192855, 72786, 233366,
    201005, 86143, 57555, 242845, 31978, 21159, 96165, 55419, 73776, 73664, 131860, 173121, 76238,
    19986, 107838, 79855, 119294, 152255, 126887, 12024, 89866, 84789, 102739, 199553, 74119,
    214479, 73681, 110027, 65829, 57892, 152033, 86242, 89312, 56944, 96438, 118457, 37226,
    258500, 37777, 46088, 140301, 25347, 161688, 101787, 210938, 3578, 3595, 218412, 42635,
    181751, 11362, 89577, 58164, 57097, 36772, 93064, 187621, 238503, 120082, 58282, 102909,
    195782, 122423, 162118, 142939, 66094, 58444, 42916, 67067, 37934, 101884, 80687, 72778,
    96036, 65351, 223567, 226775, 89769, 31593, 3931, 222912, 34815, 10685, 58596, 122136, 50094,
    99822, 112968, 49475, 274518, 56886, 238218, 93901, 58003, 50797, 49624, 127795, 108322,
    114104, 37379, 161870, 70033, 136668, 36813, 44778, 199351, 126108, 155485, 223619, 284044,
    233827, 252212, 31987, 170159, 223632, 184688, 75430, 272653, 170205, 177559, 13240, 90615,
    235668, 207212, 279498, 233974, 215069, 284063, 166652, 242327, 86630, 195049, 4476, 276437,
    140981, 240280, 229934, 160172, 166785, 31011, 238815, 255866, 262489, 165625, 166852, 75566,
    59501, 91024, 265510, 185004, 180714, 278986, 59904, 14267, 269592, 5066, 5080, 97848, 284064,
    173311, 45087, 185287, 67596, 191403, 266426, 276558, 130094, 60131, 248209, 189461, 132242,
    103061, 224114, 75663, 67648, 249862, 243459]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [191473, 190223, 231634, 249919, 75669, 73091, 146697, 272145, 277727, 194121, 284087, 249793,
    130239, 173034, 201975, 60444, 233255, 60481, 146838, 279440, 5309, 123783, 170765, 51334,
    5359, 115927, 153111, 5422, 103296, 282423, 60670, 236102, 158126, 169287, 123883, 237106,
    284008, 246823, 30112, 202180, 5626, 14983, 270856, 75793, 15014, 189594, 231098, 116163,
    193762, 227514, 60834, 265169, 269250, 160485, 111803, 284098, 216001, 103604, 251444, 222706,
    247542, 231964, 141274, 124148, 178688, 275178, 267045, 147057, 226704, 120267, 138022,
    266364, 217472, 272958, 61336, 130777, 204014, 246911, 233558, 111187, 153412, 138140, 147218,
    202304, 246924, 244524, 249499, 186036, 153549, 165722, 104004, 281589, 61548, 241615, 120312,
    229409, 258281, 186126, 237613, 29213, 52205, 284112, 147536, 284141, 174179, 164990, 61654,
    237677, 269376, 52298, 240431, 208642, 252433, 222777, 284154, 239271, 32297, 206165, 126362,
    52392, 143485, 263447, 165187, 16164, 124658, 111827, 165052, 219196, 196806, 229624, 284170,
    16310, 144665, 124717, 281854, 23190, 132525, 240466, 226372, 253268, 144712, 34946, 40055,
    208842, 182123, 68133, 247574, 283196, 208893, 205587, 147947, 134196, 179169, 236449, 104833,
    208898, 40177, 202814, 249985, 158919, 188059, 126979, 168113, 104870, 208978, 221559, 271940,
    230525, 40243, 120378, 104916, 23368, 260548, 238390, 209036, 196978, 153696, 213668, 112733,
    245350, 230606, 284184, 131283, 167514, 232479, 126649, 29378, 52735, 167595, 257941, 193925,
    193121, 232505, 125059, 250094, 138977, 73401, 284196, 245396, 273945, 258793, 162955, 277495,
    117484, 52941, 99585, 203012, 198073, 95635, 159196, 192241, 267497, 250861, 148393, 265646,
    221723, 256905, 84481, 230681, 167673, 263208, 225531, 245463, 236622, 53158, 62875, 221785,
    86987, 277545, 203205, 168189, 154229, 205608, 174618, 245952, 45600, 46424, 245494, 199933,
    105372, 279280, 243149, 203289, 91909, 270930, 187242, 139293, 276242, 141600, 278001, 197383,
    274177, 230830, 284217, 166182, 181022, 139453, 172525, 141687, 99684, 84569, 262010, 264502,
    87984, 18153, 98556, 209749, 159680, 180141, 144021, 141760, 139614, 284227, 118256, 53718,
    223319, 88013]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [18330, 39, 27153, 43513, 23935, 23949, 107636, 78, 47251, 47352, 204271, 24037, 35943, 64369,
    139872, 100501, 71523, 189637, 53959, 74843, 43124, 42409, 47459, 85575, 120565, 7617, 83672,
    18600, 100452, 33196, 63868, 119877, 68855, 188218, 29652, 205217, 64190, 131388, 29724,
    135099, 46535, 74023, 181100, 194010, 200157, 168239, 120805, 64445, 54206, 24316, 648,
    200236, 29824, 169201, 88102, 36205, 242241, 176295, 176562, 108155, 740, 78780, 74884,
    205648, 54312, 182505, 193398, 194831, 180352, 63936, 64735, 44110, 76835, 128527, 19357,
    108170, 131449, 181065, 111896, 31625, 45811, 1966, 181282, 48184, 8727, 24402, 139825, 56338,
    122571, 54394, 47990, 69646, 28057, 180449, 109872, 198868, 79198, 132805, 106548, 71545,
    10625, 231228, 1771, 119958, 145093, 77511, 2463, 169441, 49468, 90035, 58768, 211633, 42837,
    8597, 47078, 851, 134237, 168488, 43975, 33522, 36479, 88376, 20302, 100996, 18994, 131831,
    113901, 184172, 145262, 85852, 255752, 65156, 131885, 189383, 125793, 172031, 36530, 57696,
    10721, 169947, 55226, 204417, 55580, 48539, 200680, 187556, 34256, 128857, 71067, 49099,
    184072, 212183, 2436, 79787, 215662, 187577, 164245, 212339, 34237, 86195, 92904, 102764,
    149607, 11126, 270694, 181627, 44588, 210617, 89507, 177164, 212465, 72663, 11437, 156992,
    114457, 12486, 77679, 127270, 28885, 150513, 155576, 142947, 26538, 34792, 56525, 65379,
    22270, 77445, 1295, 26733, 107710, 100703, 48368, 189157, 161246, 132621, 9339, 216114,
    268095, 132600, 144946, 55439, 248006, 1628, 2124, 176680, 101085, 121965, 9931, 109164,
    260092, 145067, 9129, 1855, 189010, 56684, 2352, 10207, 144437, 1902, 1940, 152212, 109664,
    28404, 169561, 256057, 20053, 20073, 9316, 206627, 149471, 194901, 79978, 227034, 173162,
    129025, 102229, 189295, 136802, 37810, 164209, 176930, 44635, 66815, 211048, 25392, 99853,
    129262, 246364, 192842, 58750, 69952, 184469, 237271, 195842, 275504, 22316, 240939, 240956,
    145884, 13209, 216940, 235917, 228625, 157503, 262151, 201502, 166889, 277348, 32109, 201788,
    143174, 223008, 222068, 269628, 227345, 214570, 60108, 235183, 126744, 121107, 152914, 191533,
    173875, 284241, 208098, 15178, 213275, 259248, 275695, 253122, 283166, 178847, 39662, 232131,
    284256, 249609, 160805, 255224, 202712, 251657, 143708, 183239, 68308, 209106, 254553, 7254,
    249761, 260573, 226921, 262387, 204161, 150145, 186864, 241937, 17368, 148658, 236699, 27117,
    245775, 167906, 283397, 284281, 125727, 253773]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [188526, 74666, 64063, 105841, 83710, 192590, 43586, 134932, 68906, 142120, 42347, 176229,
    24115, 76474, 69587, 94848, 131805, 181495, 126674, 87312, 100732, 30305, 30343, 171442,
    134972, 19418, 85836, 71775, 46480, 48163, 77161, 45683, 54026, 69292, 190430, 79072, 168516,
    211237, 190709, 101651, 228592, 101064, 92564, 252656, 183944, 54929, 19790, 142395, 200388,
    49148, 175375, 79468, 49162, 140678, 145604, 25254, 65280, 92888, 94357, 160065, 215183,
    21830, 151840, 133860, 67197, 151157, 228685, 45050, 155733, 102983, 283525, 182014, 61388,
    143519, 211171, 256882, 125192, 258019, 281270]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [29625, 85529, 64063, 83710, 105841, 78674, 192590, 132, 68906, 43586, 53946, 45676, 200100,
    46798, 194, 113467, 18530, 42347, 176229, 24003, 128014, 24159, 24115, 45683, 1048, 206413,
    78998, 8525, 168516, 30305, 54026, 69282, 46846, 19080, 31350, 47632, 606, 54929, 145047,
    92679, 30343, 101064, 171442, 252656, 200388, 45939, 164623, 55711, 175375, 79468, 49162,
    89118, 199947, 101651, 20701, 149478, 98931, 120027, 50440, 144469, 215175, 183408, 102875,
    155675, 151840, 228685, 207482, 170564, 51034, 149957, 182014, 275715, 215382, 238416, 6744,
    52600, 52752, 213709, 189627, 281270, 284294]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [29625, 74666, 105841, 24159, 134932, 45672, 68906, 47294, 194, 128014, 215719, 126674, 76474,
    24115, 71647, 69587, 45683, 94848, 131805, 31350, 181495, 100732, 30343, 193384, 171442,
    69292, 1048, 35551, 134972, 85836, 206413, 71775, 168516, 77161, 54026, 96156, 54929, 66210,
    134517, 145047, 101064, 48163, 108246, 79139, 111649, 1398, 183944, 47044, 133157, 200388,
    45939, 211237, 36898, 57729, 49148, 175375, 49162, 101593, 216564, 145604, 199947, 20701,
    169799, 65280, 149478, 28536, 127248, 160065, 50440, 144469, 215183, 37454, 151840, 140384,
    67197, 233883, 252228, 228685, 123543, 102983, 109270, 51034, 283525, 182014, 61422, 143519,
    52600, 131112, 211171, 156189, 284294]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [76154, 64063, 83710, 105840, 85529, 192590, 42347, 134932, 45676, 53946, 43586, 131805, 87312,
    128703, 85836, 30305, 24003, 190430, 188695, 46480, 48163, 77161, 94848, 19080, 242717,
    237220, 190709, 102875, 101064, 46846, 79072, 606, 57687, 145047, 79468, 140678, 145600,
    87663, 101651, 11105, 120027, 243171, 89533, 228592, 25625, 155675, 133860, 78553, 67187,
    207482, 170564, 155733, 51034, 149957, 256882, 258019, 281270]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [70605, 47269, 78334, 23949, 46798, 203647, 204271, 41300, 53821, 42409, 100497, 63868, 71523,
    64303, 47418, 29699, 113467, 30343, 132, 74023, 176207, 120565, 85130, 45442, 366, 18817,
    33196, 64063, 47463, 300, 100572, 24159, 315, 18813, 200251, 24624, 1048, 68855, 181102,
    27400, 190172, 195451, 64279, 26733, 163698, 134422, 135099, 42837, 101064, 48007, 70975,
    176295, 47632, 54854, 216071, 120805, 47493, 111649, 142154, 200100, 113524, 252656, 167948,
    36205, 69196, 24552, 1398, 46846, 210852, 176562, 194831, 206413, 128705, 8397, 41336, 47904,
    27528, 176152, 32920, 172843, 113161, 76280, 78998, 255816, 189142, 8597, 36410, 242240,
    209783, 257095, 187503, 64574, 54929, 8615, 29971, 8525, 200305, 1771, 187556, 43243, 68937,
    8330, 47990, 199830, 100996, 47850, 36530, 169947, 55185, 109164, 49871, 188344, 48631, 36127,
    54026, 19392, 132805, 85996, 45939, 189383, 172031, 31244, 21309, 28103, 55280, 1754, 200680,
    10088, 119942, 135792, 168274, 145093, 212183, 187577, 122236, 56226, 87455, 246455, 149476,
    95095, 188834, 102875, 177230, 13132, 152365, 46177, 65393, 54394, 181282, 180416, 78445,
    41645, 133137, 20362, 268095, 145262, 85852, 129358, 37979, 36512, 87561, 79371, 55226,
    204417, 55580, 19939, 145047, 55604, 56624, 156389, 145067, 71067, 189010, 140639, 164245,
    212339, 188298, 169979, 56294, 10962, 212599, 163896, 102764, 50123, 114323, 11105, 89908,
    120027, 34562, 161654, 110057, 168620, 80124, 75355, 229736, 176930, 2728, 12416, 24812,
    90139, 201058, 133184, 114676, 140736, 183408, 66889, 12533, 25471, 135553, 247936, 243216,
    207050, 11630, 66102, 150513, 184469, 257198, 131753, 226739, 194797, 34794, 99271, 135291,
    851, 48368, 83955, 160024, 222018, 200388, 89052, 176680, 127543, 210582, 114199, 55711,
    144439, 1942, 222420, 83816, 12037, 112069, 101673, 122488, 76594, 34542, 173162, 129025,
    197632, 168982, 168588, 254654, 66606, 50220, 44478, 50757, 169662, 114597, 84848, 231046,
    86373, 50440, 144469, 210615, 50463, 66815, 37337, 102398, 46153, 182592, 114474, 246364,
    12509, 58750, 12580, 31955, 184544, 33723, 195551, 97030, 218315, 155555, 22109, 79561, 37530,
    46160, 163963, 110221, 11766, 11837, 67210, 129522, 195900, 181786, 205446, 216940, 241026,
    233964, 284312, 234013, 271821, 196132, 137199, 59508, 207482, 269628, 284334, 137760, 269466,
    60182, 167000, 51034, 284343, 152914, 149957, 51130, 213103, 284354, 123862, 275658, 191612,
    173875, 126522, 257635, 175957, 196533, 208196, 208215, 284379, 156040, 235081, 23061, 221217,
    245145, 202264, 174049, 175715, 61422, 174096, 283166, 178847, 275715, 215382, 51959, 239948,
    234313, 238416, 120330, 153603, 273315, 234440, 6736, 52583, 162933, 62009, 202695, 113092,
    275845, 284399, 236483, 228087, 155271, 62392, 82780, 138778, 6978, 186711, 110667, 156189,
    52752, 213709, 174415, 284401, 214737, 7254, 202970, 204355, 198109, 234724, 62720, 197058,
    284423, 240512, 163142, 182785, 276515, 241937, 253654, 280185, 279312, 183558, 244427, 40901,
    218248, 209648, 262682, 94109, 183739, 63658, 95900, 83619, 125727, 284294, 166076, 118255,
    159804, 98631, 253763]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [39, 43513, 107636, 23935, 47251, 29625, 181055, 139872, 43124, 30305, 194, 189637, 85529,
    100452, 7609, 83672, 188218, 192590, 100602, 47352, 204515, 43586, 389, 85575, 169201, 53970,
    119877, 106548, 205648, 151638, 128703, 263762, 19357, 193255, 180229, 43953, 180449, 189157,
    31625, 7636, 24114, 45683, 134467, 194010, 71545, 131524, 180352, 161246, 231228, 77511,
    106240, 56338, 109228, 64735, 108246, 100937, 36479, 109872, 19080, 206545, 169573, 125793,
    127908, 49099, 56684, 152212, 112254, 86195, 98931, 38003, 164209, 28885, 93183, 66170,
    205217, 71135, 1966, 1087, 168488, 181065, 69282, 88376, 79198, 31350, 131831, 10621, 135412,
    9339, 144946, 46590, 9931, 131885, 127464, 48539, 144969, 175375, 9220, 222179, 74475, 48825,
    149471, 101651, 96251, 162021, 152256, 92904, 227034, 3286, 37152, 2604, 207007, 168012,
    192721, 189295, 77626, 215175, 89533, 44635, 69952, 34744, 136704, 108394, 155675, 237271,
    56525, 268473, 235703, 182936, 284445, 262151, 166889, 214570, 126744, 284460, 121107, 110246,
    130486, 60828, 247921, 260741, 191800, 121652, 39662, 179052, 52600, 205568, 202712, 226388,
    143708, 68316, 143762, 192151, 272338, 215443, 62496, 76032, 260573, 17335, 105282, 281270,
    182805, 284281, 163640]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [39, 23977, 181055, 29625, 24102, 70650, 112810, 29731, 7568, 149141, 24093, 27218, 7609,
    181463, 41292, 30305, 35998, 181486, 30300, 71631, 64158, 206310, 64040, 205217, 18850,
    100602, 73775, 204515, 41314, 151638, 180229, 181494, 144392, 144916, 106024, 106, 64087,
    7933, 113681, 8757, 183876, 8850, 68957, 194010, 198438, 24494, 9995, 140549, 152212, 44618,
    18468, 69272, 181064, 69282, 100102, 33940, 48364, 106548, 100898, 131524, 183861, 19791,
    55122, 55437, 10662, 9457, 200481, 211236, 106628, 226008, 49099, 127595, 9755, 72411, 79863,
    254585, 30457, 207012, 89508, 44313, 93183, 1000, 69205, 54002, 26604, 200447, 198997, 254210,
    200412, 88476, 183983, 20380, 9931, 169581, 101126, 106622, 113817, 144969, 209886, 9220,
    189778, 220281, 34237, 33703, 9833, 11924, 184300, 25261, 20700, 156714, 12073, 98931, 11094,
    50671, 50717, 256070, 49532, 78491, 28618, 169836, 4005, 168012, 195645, 180607, 215183,
    44588, 21878, 25392, 65970, 113140, 66851, 97071, 136704, 28270, 154857, 136317, 66170, 49769,
    66191, 273592, 168669, 243479, 182679, 218662, 78253, 186168, 73264, 179052, 179073, 232602,
    104705, 186731, 192151, 215443, 148208, 76032, 260573, 76715, 153965, 271217, 192286, 151351,
    86923, 187007, 40526, 17335, 29530, 42324]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [39, 43513, 23977, 23935, 47251, 181055, 29625, 70650, 18747, 43124, 200061, 41292, 189637,
    24093, 27218, 24074, 188218, 112810, 78780, 64158, 71631, 100602, 204515, 68840, 151638,
    85575, 144392, 64941, 106548, 205648, 106024, 7636, 204532, 134467, 183876, 161246, 64735,
    43953, 68957, 29824, 198438, 211236, 181591, 231228, 152212, 56338, 18468, 134774, 71135,
    45683, 108246, 69282, 36479, 188715, 200320, 65114, 55437, 79632, 200412, 9931, 49099, 86203,
    210657, 76500, 164209, 97071, 93183, 49769, 992, 69205, 100102, 48364, 33574, 1416, 131831,
    200447, 19791, 211013, 135412, 198997, 9339, 144946, 10662, 131885, 169581, 182460, 223502,
    48539, 36898, 21396, 9685, 27967, 127595, 109664, 9220, 42535, 31858, 9755, 49988, 11924,
    74475, 184300, 25261, 3286, 133989, 49532, 169664, 4013, 50383, 192721, 77626, 215183, 50835,
    45901, 77679, 108394, 151840, 49736, 56525, 66170, 182617, 172929, 235703, 44841, 13948,
    201902, 237338, 284473, 126744, 121107, 232737, 110246, 156503, 167137, 153396, 147212, 82080,
    78253, 179052, 179073, 232602, 202712, 239421, 143708, 6937, 192151, 189627, 159141, 117499,
    260573, 151351, 86923, 148554, 160350, 40526, 17335, 105282, 29530, 192432, 167907, 283397,
    284281]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [107636, 43513, 47251, 7431, 45676, 24102, 108083, 70650, 142310, 83710, 35953, 43124, 85529,
    7568, 7609, 100452, 36000, 83672, 35981, 30300, 30305, 47352, 24093, 71631, 139718, 88039,
    83736, 106, 100602, 64087, 53970, 64040, 100514, 109000, 151638, 192590, 204515, 18897,
    180229, 144392, 131804, 76835, 141833, 231458, 43586, 24114, 69205, 180449, 109872, 7923,
    113681, 128703, 180352, 33966, 94742, 9995, 48476, 19080, 189157, 113673, 198438, 211863,
    183876, 161246, 231228, 140549, 106240, 30455, 992, 106211, 26446, 54298, 64945, 498, 134467,
    194010, 8757, 131524, 273420, 31625, 206033, 131885, 223502, 209886, 9755, 48825, 11094,
    164209, 25421, 190330, 34744, 44313, 1087, 181064, 43975, 79198, 131831, 200412, 206545,
    194851, 127908, 113817, 181719, 131930, 212715, 142611, 156942, 89118, 25261, 101651, 20700,
    56785, 96251, 152256, 156714, 110013, 92904, 98931, 198471, 65817, 3286, 145670, 197557,
    256070, 207007, 169836, 4013, 168012, 207012, 195645, 212014, 180607, 95211, 189295, 44589,
    33277, 238239, 243199, 25392, 109781, 181522, 200963, 75244, 28885, 136704, 240793, 155675,
    11841, 168669, 181863, 137260, 72970, 166889, 222068, 14419, 50981, 273748, 243479, 284460,
    172569, 130486, 213275, 197872, 121467, 82080, 39662, 219708, 78253, 138182, 39829, 232268,
    78279, 104705, 230451, 271977, 143762, 155308, 76032, 260573, 267701, 164786, 86923, 225206,
    281270, 276205]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [39, 23935, 23977, 107636, 78334, 43513, 47251, 29625, 105841, 204271, 181055, 24115, 24037,
    46798, 139872, 35939, 176229, 141817, 42409, 27218, 47422, 74843, 189637, 53959, 188218,
    71523, 120565, 68840, 43124, 30343, 24159, 200061, 18817, 83672, 74023, 204515, 119877,
    204532, 206432, 7636, 200100, 8613, 63868, 76474, 92564, 204412, 163698, 215719, 176562,
    176207, 85575, 45683, 176295, 263762, 29724, 24624, 69292, 182999, 31350, 172841, 128014,
    54520, 648, 200236, 105949, 78780, 68937, 171442, 205648, 29824, 47850, 206413, 169201, 8525,
    54929, 193984, 70799, 181100, 181065, 1398, 47632, 1161, 64752, 43953, 108246, 111649, 19392,
    151638, 29981, 255816, 69196, 131449, 34410, 180449, 220030, 109872, 106548, 46809, 182505,
    194831, 161246, 200680, 187556, 205217, 64735, 42837, 8597, 54394, 47990, 54026, 1048, 78473,
    133157, 135412, 113901, 66210, 85996, 128943, 65156, 9931, 45939, 169581, 189383, 172031,
    231228, 165497, 1942, 187577, 152212, 65280, 149478, 66569, 70159, 71135, 101064, 69646,
    36479, 32920, 131831, 55878, 9339, 216114, 268095, 145262, 132600, 85852, 55437, 222018, 2124,
    176680, 36512, 140138, 36530, 109164, 55226, 48539, 36898, 145047, 24769, 57729, 145093,
    71067, 77511, 79787, 1922, 175375, 109664, 9220, 164245, 87224, 10237, 42531, 214448, 141924,
    75049, 256057, 9755, 56723, 74475, 84778, 86203, 28536, 56338, 11126, 34562, 210657, 215517,
    2604, 270694, 37253, 90035, 77626, 215175, 164209, 44588, 210617, 72616, 161849, 2728, 212473,
    37337, 188842, 77679, 89632, 79561, 118611, 28885, 150513, 46160, 108394, 28057, 26733,
    132805, 65114, 160024, 144946, 200388, 1628, 34256, 152194, 49099, 20539, 55711, 27967, 1902,
    112887, 169561, 56211, 65272, 49988, 112254, 9842, 199947, 25288, 11105, 89908, 3286, 145670,
    168588, 50227, 49532, 193655, 50757, 169662, 50383, 192721, 76500, 80484, 89995, 102279,
    93018, 135954, 86373, 181627, 57006, 50440, 144469, 176930, 44635, 177164, 50835, 183024,
    229813, 66815, 211048, 69919, 11437, 102413, 246364, 37454, 216724, 66136, 46989, 90375,
    13109, 226739, 151840, 56525, 22270, 22316, 13154, 267368, 182617, 216940, 84181, 233964,
    195033, 223806, 235703, 283068, 171571, 234013, 44841, 284485, 115374, 284445, 32025, 157503,
    262151, 207482, 166889, 59540, 173697, 13948, 81235, 283698, 67554, 284334, 214570, 277392,
    60108, 237338, 284473, 126744, 121107, 152914, 51130, 152955, 284510, 110246, 231788, 156503,
    132320, 173875, 284517, 175957, 202266, 174049, 61422, 178847, 232131, 238416, 151286, 104207,
    217573, 245245, 52600, 232602, 131056, 143611, 117113, 75930, 202712, 247673, 275845, 143708,
    153722, 237920, 179287, 156189, 284541, 209106, 254553, 192151, 214737, 189627, 204146,
    221619, 279235, 260573, 127899, 86923, 264826, 17335, 105282, 29530, 282692, 27117, 63658,
    283397, 284281, 125727, 284294, 253773]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [18330, 47231, 78, 27153, 74666, 42355, 33196, 100501, 7617, 135099, 18600, 96156, 19255, 69587,
    74884, 131805, 181495, 100732, 134932, 77161, 189157, 211633, 33990, 48184, 94848, 35551,
    134972, 54312, 106024, 183944, 31627, 255752, 134517, 119958, 56656, 49148, 216564, 92904,
    102764, 12412, 122571, 41586, 168488, 8727, 100102, 24402, 64941, 48304, 18994, 71545, 193398,
    47044, 76534, 175525, 2352, 184072, 182437, 101593, 222187, 169799, 49468, 160065, 189295,
    187540, 142947, 37579, 237271, 67197, 275504, 240956, 252228, 123543, 51034, 284549, 143519,
    211171, 68308, 249761, 241937, 17368, 167906]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [47269, 41292, 113467, 29699, 70650, 33196, 47294, 132, 41300, 193384, 100572, 18813, 68855,
    160551, 71629, 135099, 27276, 128059, 183876, 112810, 24063, 33990, 96156, 46846, 134972,
    24435, 188715, 216071, 88736, 34045, 19742, 35551, 54854, 106024, 43243, 189142, 8330, 181282,
    189863, 8442, 79139, 64941, 100996, 242811, 10662, 37979, 175525, 56656, 184300, 18468, 88729,
    47904, 135291, 69587, 66206, 94848, 100102, 24589, 45532, 19255, 19791, 211013, 198997,
    129092, 145067, 164850, 184072, 127595, 182437, 87671, 57836, 120027, 168982, 254654, 133989,
    182592, 140736, 37579, 67210, 170112, 146028, 284564, 157483, 59508, 228685, 277940, 269466,
    51034, 205719, 191612, 141384, 247105, 202695, 52752, 204355, 160350, 40526, 241937, 218013]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [18330, 47231, 78, 111618, 113467, 74666, 42355, 77040, 41292, 160551, 24103, 252518, 112810,
    205926, 96156, 100732, 131805, 71629, 19255, 8442, 128059, 107732, 24589, 30850, 106024,
    63936, 189142, 33990, 1089, 71545, 242811, 44362, 226009, 206689, 119958, 49965, 49148,
    101593, 222187, 216564, 240095, 122571, 237271, 41586, 8330, 69585, 94848, 8727, 100102,
    198867, 64941, 35551, 47044, 198997, 79679, 44135, 56656, 119148, 127595, 65664, 120027,
    215120, 160065, 11722, 3941, 58563, 67210, 240957, 273593, 277940, 205719, 39528, 263908,
    124474, 284549, 143505, 211171, 284582, 284602, 17368, 218013]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [27153, 78, 23949, 64063, 29699, 18530, 47352, 113467, 100572, 132, 100501, 33196, 193255,
    68855, 135099, 27276, 64383, 18813, 7617, 389, 189157, 46846, 740, 74892, 44110, 8727, 24402,
    54854, 31625, 189142, 47078, 8330, 168488, 134220, 71545, 119958, 216564, 57836, 92904,
    102764, 95095, 26538, 211633, 18600, 135291, 181282, 100996, 194010, 193398, 180352, 255752,
    248006, 223410, 145067, 2352, 184072, 222179, 149471, 194901, 120027, 254654, 189295, 201058,
    72663, 182592, 183408, 122571, 37579, 237271, 275504, 168265, 284312, 235917, 254930, 228685,
    143174, 269628, 51034, 149957, 191612, 5798, 275715, 215382, 175802, 68308, 52752, 213709,
    251782, 204355, 284606, 241937, 17368, 148658]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 42347, 107636, 43513, 23949, 47251, 105840, 204271, 78674, 53821, 85529, 192590, 47422,
    29707, 41300, 132, 24114, 35943, 113467, 30305, 100501, 45676, 63868, 42409, 71523, 64303,
    18530, 24102, 83672, 74023, 43124, 43586, 83710, 53946, 47463, 64063, 30343, 100572, 180229,
    100452, 24003, 63936, 300, 121812, 53970, 100602, 68855, 8258, 200236, 135099, 111896, 194010,
    54854, 64574, 88102, 586, 252656, 151638, 199537, 44110, 128703, 231441, 176207, 189142,
    64735, 27528, 48184, 48083, 109872, 79198, 200157, 180352, 19357, 606, 231458, 47729, 19646,
    8279, 180449, 189157, 7923, 498, 76835, 190428, 8525, 740, 18813, 69192, 1087, 181100, 181065,
    24402, 19080, 54316, 131524, 78998, 151050, 31625, 8597, 71796, 220030, 46846, 100996, 131831,
    106595, 223502, 1771, 135497, 181282, 29725, 168488, 64945, 85852, 125793, 200680, 49871,
    49099, 212183, 2436, 2463, 131930, 145604, 161654, 38003, 164209, 44589, 65397, 26446, 74892,
    43975, 10621, 79355, 114161, 145262, 222018, 65156, 206545, 21267, 36512, 19914, 21299,
    127464, 204417, 3106, 55580, 231228, 19939, 83969, 145047, 55604, 187556, 145093, 189008,
    56684, 10207, 55711, 114216, 215662, 79468, 151778, 28404, 219457, 206627, 112254, 48825,
    101651, 102764, 98931, 79978, 198471, 120027, 2472, 254654, 210657, 256070, 75355, 243171,
    2730, 162088, 72661, 25392, 2801, 114676, 183408, 102875, 28885, 155576, 26538, 155675, 56525,
    71135, 47078, 851, 77445, 25006, 134237, 1295, 198868, 88376, 48368, 273420, 142395, 254210,
    259667, 1628, 2114, 57687, 37630, 77244, 131885, 194851, 28364, 210582, 56624, 10122, 145067,
    140145, 9129, 1855, 2352, 184072, 181719, 37006, 122236, 168963, 20053, 92679, 89118, 34237,
    149471, 87663, 152256, 12003, 79863, 92904, 50123, 76594, 173162, 155635, 197632, 3286, 98955,
    145670, 95095, 197557, 50220, 2604, 207007, 169662, 4013, 49561, 127776, 44526, 180607, 90035,
    140281, 189295, 136802, 37810, 89533, 243199, 212465, 65936, 136083, 30041, 238589, 46642,
    11437, 129262, 246364, 25421, 58750, 69952, 25625, 184469, 34744, 120120, 26689, 145547,
    108394, 237271, 211633, 11837, 240956, 145884, 115150, 13209, 284312, 268473, 223798, 252572,
    168669, 182936, 157503, 228668, 137260, 133041, 207482, 166889, 277893, 170564, 277348,
    115545, 201788, 223008, 123518, 222068, 269628, 279593, 269466, 51034, 126744, 284460, 281897,
    121107, 149957, 110246, 255068, 5451, 213099, 213150, 252380, 123862, 22829, 227432, 173875,
    60828, 247921, 260741, 213254, 196533, 15178, 213275, 188430, 51671, 138113, 82080, 283166,
    178815, 39662, 275715, 234317, 147357, 147371, 284620, 259828, 273315, 147531, 202482, 275729,
    245210, 283860, 208595, 52382, 147737, 130967, 158706, 252655, 52520, 6725, 6744, 245257,
    162933, 247654, 104552, 113092, 6978, 192089, 186711, 110667, 68316, 52752, 213709, 117341,
    174415, 87265, 260573, 226921, 213832, 230659, 241924, 225206, 276515, 241937, 234930, 217980,
    281270, 284281, 163640, 151434]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [76154, 203621, 27153, 76, 139872, 74412, 100514, 7617, 189637, 46480, 87331, 139732, 120565,
    242241, 183779, 85682, 119877, 193255, 64369, 176295, 242717, 193398, 47850, 188695, 108170,
    10625, 205217, 89170, 136704, 160568, 36037, 45811, 69572, 54394, 1966, 36479, 132801, 20302,
    45544, 128113, 132600, 72169, 189383, 172031, 113819, 76340, 46954, 20701, 194901, 227034,
    65852, 65865, 250148, 251112, 156380, 176930, 177166, 66815, 156992, 58768, 150513, 129304,
    122571, 133860, 78553, 67187, 240939, 272673, 235917, 143070, 32059, 32109, 235183, 271853,
    267639, 52926, 84468, 100049, 29455]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [70605, 47269, 108083, 139872, 7431, 83727, 30300, 120565, 106, 139732, 7609, 47493, 100514,
    45442, 119877, 71631, 46798, 64040, 36037, 144392, 142154, 27400, 109000, 134422, 176562,
    64791, 47823, 128705, 168516, 42837, 8160, 19705, 54298, 96151, 182852, 206413, 188695,
    135193, 47904, 41610, 113673, 176295, 47850, 8397, 216071, 200412, 109164, 48476, 140549,
    106667, 71067, 26516, 9660, 212715, 106240, 149476, 25323, 176930, 177166, 212201, 136704,
    240793, 78553, 54394, 1966, 132801, 20362, 268095, 9911, 176680, 183983, 65527, 172031, 36530,
    69352, 113817, 140639, 101509, 9755, 20700, 56294, 30455, 227034, 2517, 250148, 76574, 195645,
    212014, 95211, 210615, 66815, 109781, 114474, 140332, 67083, 150513, 107085, 11845, 67210,
    235917, 72970, 32109, 14419, 273748, 152914, 191612, 174049, 265752, 267637, 6187, 130946,
    39829, 232268, 179095, 78279, 100049, 164786, 253654, 280185]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [27153, 78, 78334, 70605, 139872, 74412, 74843, 120565, 53959, 7617, 46798, 189637, 119877,
    100514, 120805, 64369, 142154, 242240, 134422, 176562, 168516, 26733, 1048, 200100, 255816,
    54929, 45442, 47493, 42837, 54298, 131804, 176295, 205648, 193398, 206413, 169201, 188695,
    205217, 193255, 47990, 8727, 36479, 194831, 47850, 109164, 71067, 164623, 169441, 187577,
    164245, 246455, 86195, 34562, 215517, 156992, 150513, 136704, 54394, 1966, 101064, 54497,
    132805, 20302, 128113, 268095, 144946, 176680, 140138, 189383, 172031, 48539, 77511, 79787,
    152212, 175375, 49162, 56294, 149478, 227034, 189264, 250148, 261064, 50381, 144469, 210617,
    176930, 66815, 136125, 109781, 58768, 65379, 216940, 233964, 235703, 284632, 235917, 32109,
    214570, 152914, 51130, 191612, 215382, 238416, 179095, 52600, 254553, 127444, 52926, 84468,
    17500, 280185, 284294]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [76154, 203621, 70605, 139872, 69058, 47269, 139732, 106, 46798, 88050, 100514, 46480, 74673,
    64127, 30300, 64040, 105869, 64791, 47823, 83727, 64369, 45442, 27400, 242717, 183779, 85682,
    2197, 119877, 7609, 8160, 142154, 200181, 149155, 193398, 206413, 106042, 108170, 87345,
    144392, 88090, 113673, 48476, 89170, 183020, 106240, 36037, 69572, 1966, 72093, 19705, 33581,
    132801, 240213, 176680, 183983, 94760, 9995, 69352, 113817, 171457, 44186, 9755, 155388,
    206759, 20700, 149476, 30455, 227034, 250148, 76574, 156380, 95211, 177166, 2748, 2762,
    212201, 156992, 136704, 78553, 49774, 272673, 235917, 32109, 91282, 115561, 249195, 5831,
    265752, 267637, 221336, 6187, 52926, 84468, 164786, 29455, 268549]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [41, 18395, 23969, 107637, 27191, 180265, 18468, 128602, 203647, 180240, 149143, 76474, 47347,
    18850, 106, 43549, 100572, 53873, 29707, 35998, 190388, 181486, 206310, 88020, 18817, 7568,
    30296, 64158, 64040, 43888, 41257, 18480, 71521, 27218, 35943, 85633, 134774, 24003, 351,
    88729, 183928, 240717, 64526, 73775, 8830, 1087, 64906, 83944, 8742, 259990, 36281, 144916,
    72109, 54952, 131461, 76836, 121812, 47523, 18994, 135012, 54106, 109137, 76215, 134467,
    54227, 614, 36049, 180399, 24494, 92533, 71578, 233594, 176347, 200299, 188700, 19255, 64713,
    100102, 94728, 169080, 47894, 8841, 8850, 24967, 181064, 8757, 120805, 767, 21194, 8424,
    25046, 131634, 36410, 19298, 131393, 54380, 71631, 113681, 48370, 8063, 70861, 8494, 78998,
    181282, 88909, 77068, 135314, 199830, 48364, 27440, 257389, 106215, 48219, 119851, 19392,
    24215, 24624, 24589, 8885, 94706, 71640, 74884, 111649, 1048, 100996, 1000, 947, 203767,
    122033, 214908, 49107, 142577, 183020, 56255, 223120, 85869, 55909, 194852, 154710, 169581,
    48429, 28364, 140549, 113348, 189533, 48522, 112188, 144969, 156692, 44077, 9086, 111335,
    119730, 3186, 11918, 127595, 184090, 164876, 160901, 28425, 55311, 182469, 95005, 96674,
    156714, 84077, 29898, 168578, 57894, 203853, 166102, 31659, 102170, 72472, 12450, 2853, 37379,
    177179, 47115, 99136, 13132, 4241, 49769, 65449, 64979, 19791, 132585, 184172, 268095, 156367,
    128946, 45939, 86047, 249067, 119357, 49823, 211954, 109164, 119831, 216617, 218877, 206584,
    44156, 114199, 212183, 200560, 120601, 182320, 260706, 10841, 9674, 19986, 140197, 136434,
    46020, 29861, 266686, 220186, 106257, 11951, 10887, 50062, 190611, 120518, 163896, 133764,
    12116, 30457, 11094, 198471, 11105, 197632, 233731, 210659, 66606, 222456, 212233, 129217,
    195534, 237092, 49532, 89958, 2587, 12318, 80134, 89471, 44618, 122551, 101799, 89577, 136567,
    72239, 90137, 187621, 219405, 10450, 12509, 180636, 102441, 215674, 67071, 66119, 70159,
    13082, 42935, 22207, 111487, 136292, 190879, 222113, 177377, 22271, 66191, 154585, 133137,
    66236, 44350, 142395, 73664, 169546, 211422, 200381, 254232, 65152, 184039, 30881, 10662,
    76238, 9425, 48463, 214412, 199051, 223388, 246542, 28452, 106785, 133234, 220491, 11002,
    101675, 254585, 72439, 177025, 2517, 50671, 50726, 161607, 215510, 80400, 50770, 231046,
    21702, 20834, 161816, 150781, 21878, 277119, 33080, 128556, 102398, 129063, 2901, 66851,
    89653, 220432, 11659, 192855, 109235, 100285, 22252, 246143, 142437, 41860, 199992, 114009,
    183983, 180547, 101126, 109988, 50634, 79917, 49485, 50276, 12349, 93946, 50831, 210615,
    161718, 267282, 93032, 93967, 66815, 3816, 233366, 164643, 284649, 272624, 151480, 273592,
    145914, 191008, 38080, 241026, 231070, 152443, 248153, 242481, 86630, 284668, 151565, 242129,
    177633, 256474, 97466, 99450, 196132, 123124, 181877, 175105, 151248, 13902, 201478, 267303,
    59904, 14267, 81235, 270309, 22578, 215223, 284672, 262916, 170703, 146520, 137657, 123572,
    14359, 142047, 146615, 178222, 161020, 243416, 284703, 281545, 126124, 229022, 182662, 254389,
    284715, 231634, 74577, 273761, 257547, 259916, 231673, 194514, 284721, 249807, 283595, 115878,
    60556, 172569, 279982, 263378, 263345, 81786, 231855, 5626, 15014, 187794, 247391, 132364,
    185704, 178511, 257623, 250017, 196502, 137792, 215997, 22882, 243626, 25908, 245087, 258631,
    236299, 124105, 271636, 124231, 208387, 214996, 174096]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [257710, 124313, 25977, 186031, 284738, 158632, 242596, 221402, 281589, 147357, 15727, 186112,
    259945, 78264, 194577, 273315, 239223, 15858, 126278, 150658, 116678, 284760, 52195, 174179,
    278450, 162704, 104209, 164990, 268736, 116803, 269834, 281204, 194601, 167264, 169350, 82442,
    232268, 124658, 16210, 273914, 259705, 227961, 284777, 179073, 6736, 199326, 174302, 217676,
    284792, 255224, 232316, 268762, 284802, 78279, 253268, 30755, 144712, 202663, 186455, 70412,
    128486, 62059, 75951, 198020, 259798, 124845, 46898, 111592, 138778, 192087, 16900, 233174,
    175852, 210469, 284822, 238055, 242964, 133094, 7227, 258793, 221620, 273063, 282178, 284836,
    70484, 82988, 82996, 251823, 240641, 205310, 91480, 91492, 274415, 32533, 68458, 186848,
    276771, 62795, 161062, 265463, 84516, 225121, 248756, 283896, 245463, 274967, 98013, 154154,
    236633, 163142, 256952, 83188, 248807, 174618, 164552, 267156, 283227, 43400, 53317, 217979,
    17500, 107481, 217995, 236688, 254367, 53432, 223178, 23451, 197199, 143843, 236729, 245565,
    105408, 209399, 245596, 264494, 148764, 284848, 281581, 117946, 164169, 236881, 245724,
    214130, 164604, 148993, 171397, 221930, 187392, 141746, 221948, 221952, 109378, 42786, 42324,
    180116, 284865, 284294, 105729, 163691, 242697, 192558, 223359, 53754]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [70605, 214878, 47240, 78334, 18344, 47269, 53832, 64190, 46798, 203649, 24093, 47418, 41314,
    181463, 120565, 64070, 18813, 53821, 18790, 64303, 24527, 7534, 180277, 24159, 132, 204515,
    47367, 7609, 18667, 70650, 150241, 64087, 100611, 77001, 151451, 109485, 151638, 30554, 68937,
    176295, 181509, 68957, 27400, 47632, 70975, 200100, 198438, 35501, 183717, 47990, 69272,
    73588, 225551, 134357, 215712, 125747, 24656, 778, 7664, 180416, 127184, 810, 8597, 77434,
    1141, 66206, 48007, 142154, 105993, 131544, 206413, 216071, 183876, 42837, 135291, 41388,
    88888, 100795, 88376, 9931, 112069, 189142, 54394, 69205, 33940, 183758, 132801, 46846, 70752,
    209808, 132932, 96165, 151864, 83955, 131884, 79371, 210582, 188812, 49871, 198315, 211249,
    10938, 79863, 129025, 87722, 114075, 256070, 94408, 75355, 89508, 243192, 136091, 182592,
    188842, 247586, 183408, 47904, 36127, 851, 34045, 192649, 128881, 219492, 55437, 129358,
    77354, 19939, 1754, 200680, 119942, 168274, 27806, 197500, 140639, 209886, 181719, 128775,
    163832, 164245, 189778, 83816, 106727, 106737, 190757, 33039, 119294, 56294, 152241, 56812,
    149476, 112968, 66589, 190896, 66633, 78491, 50757, 56944, 84848, 96817, 122146, 86369,
    229736, 50464, 42614, 66823, 24890, 97071, 152365, 112390, 48305, 47043, 36842, 65080, 198997,
    161424, 121938, 200412, 1646, 37979, 65527, 55185, 55604, 176999, 56655, 36689, 55711, 187577,
    165386, 10227, 141924, 75049, 9755, 109936, 72411, 110950, 219482, 43243, 72052, 184300,
    49322, 25261, 10962, 65778, 96702, 50097, 99822, 73681, 190769, 50717, 254640, 28618, 152321,
    110057, 4089, 93018, 177133, 129369, 215183, 119396, 176930, 218414, 2728, 194072, 12433,
    69919, 201058, 20918, 149704, 113140, 79561, 184469, 11672, 46177, 28270, 86143, 226773,
    240793, 67210, 195874, 132105, 75466, 38108, 207230, 70201, 175464, 59508, 129989, 223039,
    99550, 284880, 269628, 162537, 218601, 60196, 185317, 243479, 274310, 152842, 194811, 278020,
    84344, 103226, 213047, 51280, 213103, 233389, 231804, 231086, 185619, 103409, 218662, 252109,
    191612, 189594, 5723, 29091, 257635, 107979, 15179, 174049, 253144, 255942, 174138, 217500,
    239948, 78253, 234313, 251539, 124503, 43331, 128422, 126393, 52520, 23175, 251610, 250741,
    104599, 208893, 128499, 174373, 52814, 174415, 284896, 68361, 284923, 277857, 198073, 91462,
    76032, 243943, 35133, 151351, 179436, 86923, 182785, 29530, 197137, 17418, 110794, 280185,
    70545, 117861, 125488, 74015]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [31121, 53775, 181055, 41292, 63868, 24102, 176207, 160551, 300, 88039, 83683, 68855, 26217,
    33196, 30343, 113467, 84612, 206416, 47326, 41300, 64063, 134973, 222368, 112810, 100600,
    180414, 27672, 144392, 199983, 7799, 64649, 194831, 19612, 181273, 126703, 135099, 55844,
    7413, 47493, 53990, 27528, 24552, 54402, 54546, 183270, 167928, 142472, 156389, 109781,
    188541, 69196, 183842, 26711, 32920, 106548, 7933, 74866, 45532, 92628, 55392, 172031, 55226,
    21309, 1785, 145067, 1908, 250175, 9833, 149290, 10354, 46968, 46115, 93064, 37558, 131449,
    26446, 20257, 8953, 54026, 1398, 45498, 33574, 100898, 100583, 36242, 19459, 29971, 46852,
    200447, 128943, 160024, 222018, 73776, 176680, 140538, 28103, 133955, 212544, 21411, 69769,
    76195, 44196, 55750, 34237, 26789, 145604, 12037, 110013, 92923, 102764, 98931, 50123, 65829,
    99826, 86242, 238218, 207007, 168012, 24812, 37454, 109839, 136704, 136317, 66170, 75430,
    235327, 271821, 256099, 207482, 278986, 238982, 277416, 251390, 249002, 225844, 271542,
    239042, 51334, 25829, 103604, 39541, 138136, 165771, 61584, 229624, 52760, 263208, 53158,
    284937, 241937, 198845]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [8, 203630, 43512, 53775, 31121, 68815, 41292, 32773, 64232, 105946, 200139, 8624, 63933, 43123,
    182852, 7799, 47698, 237242, 180219, 183797, 180414, 183822, 169402, 176532, 112810, 100926,
    200200, 41627, 199983, 47617, 29777, 19612, 151653, 19617, 48321, 26711, 48184, 135227, 54402,
    41394, 8220, 7409, 69196, 41610, 27529, 8126, 223113, 1350, 25081, 33574, 7933, 100583,
    120556, 126699, 98749, 119369, 132791, 204661, 156389, 65240, 1908, 184316, 89263, 114310,
    57520, 327, 47493, 189863, 92611, 74696, 198867, 71715, 106548, 74972, 65429, 119255, 19459,
    29981, 114140, 55392, 211353, 76317, 55495, 9442, 140538, 127543, 11881, 3106, 222039, 2280,
    261034, 44135, 74732, 69769, 92854, 87688, 77389, 132660, 206293, 145188, 99826, 98991, 49595,
    41496, 58142, 24845, 109781, 122354, 142903, 73713, 136704, 50881, 136317, 20229, 66164, 2982,
    256099, 150277, 38500, 60277, 115716, 234171, 192936, 239040, 265386, 271114, 243569, 213241,
    29106, 284958, 119619, 283368, 202473, 104170, 110520, 268799, 139002]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [63792, 31121, 111618, 32773, 41292, 64232, 189639, 176207, 300, 26217, 109450, 113467, 30343,
    63933, 33197, 64063, 43123, 35400, 64548, 200139, 112838, 154529, 160551, 47493, 200200,
    134973, 176532, 7799, 47698, 151653, 54169, 64649, 75073, 194831, 126703, 183270, 26733,
    199983, 120556, 27647, 188586, 54345, 45532, 149660, 69196, 41610, 26711, 94848, 128059,
    41394, 54206, 176426, 78858, 8615, 142472, 21309, 1908, 250175, 113787, 152226, 149290, 31918,
    93064, 57520, 183842, 27543, 54026, 198867, 1398, 33574, 106548, 199527, 29981, 128943,
    160024, 211353, 76317, 119369, 200661, 140538, 36659, 28103, 181591, 133955, 1785, 212544,
    189010, 256385, 69769, 42535, 26777, 107838, 37036, 55750, 50009, 112255, 145604, 92854,
    102037, 114310, 132660, 99824, 2547, 45561, 50244, 98991, 251133, 126897, 219059, 37454,
    73713, 50865, 50881, 20229, 280942, 129541, 38500, 283556, 60266, 225844, 239042, 284969,
    171641, 51334, 199676, 284980, 103604, 61422, 82080, 119617, 174159, 165771, 247829, 153619,
    104170, 182952, 268799, 7138, 139002, 105386, 107594]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [32757, 43512, 53775, 23924, 85504, 63868, 7599, 68917, 88039, 30343, 181415, 327, 108083,
    113467, 18632, 71143, 47326, 41300, 63933, 64649, 92521, 64063, 47433, 183842, 41627, 47686,
    47617, 7904, 24114, 54402, 144392, 194390, 8220, 199983, 69020, 126699, 183342, 204551, 55844,
    44180, 43123, 69192, 41610, 48184, 498, 74866, 92628, 98749, 102764, 206293, 57520, 7409,
    100926, 27528, 92611, 32918, 41394, 1398, 200340, 55062, 222005, 160024, 222018, 176680,
    56536, 9220, 88948, 44196, 34237, 101602, 145604, 92923, 151998, 21597, 28507, 199553, 149284,
    114310, 56339, 110027, 10354, 41496, 20868, 24812, 46115, 4170, 181536, 212201, 2837, 109781,
    73713, 42916, 109839, 3874, 136317, 58824, 257207, 256099, 38500, 185243, 202473, 104170,
    179095, 139002, 32546, 164786, 241937, 45611, 40609, 243977]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [8, 45759, 7331, 203630, 43512, 68791, 32773, 18344, 35454, 180219, 53832, 63869, 68815, 30310,
    128, 64190, 134864, 156, 266, 205329, 278, 7534, 78664, 7409, 53946, 18530, 151451, 100521,
    24155, 105946, 29647, 47433, 85551, 43123, 7716, 182852, 47617, 169402, 181509, 212329, 76804,
    120556, 36416, 27275, 200100, 215712, 100553, 27673, 251092, 225537, 24656, 29777, 70650,
    64087, 200200, 73588, 32918, 672, 27529, 135227, 8442, 1235, 180416, 41394, 8220, 119255,
    19459, 8993, 19617, 126699, 106187, 135485, 41610, 8330, 100864, 69646, 112147, 131427,
    223111, 88857, 71715, 41627, 29844, 119369, 55988, 190576, 1893, 206293, 3692, 47904, 36127,
    69196, 100926, 47990, 1222, 88888, 85817, 92611, 198867, 1350, 47976, 76261, 74972, 65429,
    486, 198293, 159893, 128881, 98749, 129358, 111982, 66304, 55940, 34457, 10022, 3106, 142804,
    198315, 140570, 176799, 140173, 74732, 26654, 209886, 69769, 190594, 10936, 119294, 114310,
    77389, 132660, 136501, 243192, 83933, 71116, 24398, 183758, 100795, 33300, 27850, 69648,
    114140, 145596, 55053, 55062, 75295, 25092, 10625, 131659, 55437, 211353, 168551, 233701,
    247505, 55495, 160921, 2232, 127543, 222039, 267277, 261034, 175865, 2409, 121994, 128773,
    109696, 165281, 184316, 89263, 87692, 56863, 50097, 149478, 199596, 25310, 129025, 44439,
    195625, 152049, 93928, 30639, 102817, 49595, 183259, 140266, 136058, 119396, 136539, 42614,
    58142, 46115, 181536, 170029, 42657, 20918, 122354, 107934, 212499, 142903, 163945, 113140,
    24890, 69953, 144502, 73713, 134604, 97071, 76622, 122572, 145529, 57520, 50881, 89761,
    101898, 177247, 66164, 2982, 10599, 281534, 280942, 223650, 115369, 256099, 150277, 166785,
    235929, 47126, 28977, 284994, 250483, 269628, 234135, 60202, 212301, 256596, 115716, 14622,
    157973, 234171, 192936, 239040, 14706, 130176, 271114, 236176, 60828, 29091, 25898, 34864,
    107979, 171771, 171777, 60963, 111499, 141248, 214983, 51937, 67950, 82232, 202473, 202508,
    82409, 238351, 52520, 16329, 143528, 52600, 16443, 110520, 16462, 278521, 183116, 268799,
    168477]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [53775, 78674, 24093, 31121, 41292, 203649, 27400, 47698, 181415, 109485, 30793, 198438, 204515,
    47418, 64232, 26711, 180277, 64070, 150746, 100583, 24527, 42837, 7664, 33574, 88090, 70752,
    36689, 1908, 102037, 73681, 150241, 210841, 851, 48321, 69205, 48184, 70975, 68957, 142154,
    132932, 210981, 183876, 66266, 121965, 2429, 131921, 195699, 21597, 65778, 225821, 188842,
    183408, 110221, 112390, 136317, 58576, 251168, 175464, 185317, 243479, 274310, 189594, 109289,
    257635, 29106, 251539]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [35384, 78674, 68917, 193379, 299, 47698, 34081, 18846, 134510, 189696, 30793, 43755, 19773,
    183277, 204271, 218, 18614, 27409, 64070, 64242, 189845, 74043, 18402, 42839, 8168, 150746,
    88090, 100583, 74372, 194965, 131921, 73681, 24527, 210841, 48321, 70975, 54567, 72093, 26479,
    64627, 140103, 121965, 174891, 165502, 161534, 1908, 102037, 21597, 74516, 58199, 183408,
    93164, 136704, 28301, 110221, 232929, 58576, 4738, 277382, 155009, 173789, 285009, 39248,
    247609, 278717, 232578]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [78334, 100425, 41292, 31121, 107683, 203649, 33197, 47698, 113467, 64242, 30793, 198438, 69029,
    218, 180277, 194001, 199801, 134794, 42837, 48321, 26711, 134230, 33574, 106548, 171966,
    43255, 114658, 139754, 150241, 851, 171442, 128059, 70975, 54567, 19742, 142154, 64627,
    161282, 74372, 209808, 96165, 198997, 41416, 194965, 76541, 121965, 125841, 48438, 2431, 1908,
    195699, 102037, 122300, 132686, 110213, 232929, 177369, 58576, 223604, 129541, 277382, 225844,
    126138, 273802, 116034, 208184, 29106, 232578]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [32757, 78682, 23924, 53775, 108083, 24093, 68917, 181415, 18614, 204515, 193379, 64070, 183277,
    203649, 27409, 74043, 7664, 88090, 210841, 48184, 54567, 150746, 210981, 36689, 21597, 188842,
    93164, 136704, 26538, 110221, 232929, 177369, 136317, 58576, 4738, 157597]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [214878, 35859, 31121, 68791, 78334, 18344, 32773, 74412, 64190, 78664, 24093, 68815, 203649,
    100425, 266, 64232, 205329, 176255, 41292, 180277, 113467, 109450, 47418, 18790, 43123,
    204515, 29647, 7378, 18667, 70650, 78709, 218, 33197, 64127, 150241, 160551, 18530, 85551,
    206382, 27400, 7409, 54206, 100611, 47767, 151451, 7904, 8624, 180359, 327, 200139, 198438,
    154529, 35501, 36318, 200100, 7799, 30793, 120556, 47617, 257093, 151653, 135227, 8442,
    199983, 47698, 183822, 125747, 659, 29981, 1222, 171442, 200200, 41394, 33574, 19617, 126703,
    41610, 48321, 26711, 26733, 73588, 223113, 27647, 810, 41586, 1141, 69205, 85817, 68957,
    112147, 19742, 71715, 45532, 209808, 19459, 69196, 24552, 27543, 128059, 100795, 79124, 98723,
    10022, 142804, 211249, 168274, 27806, 113787, 112069, 145718, 243192, 149660, 36772, 188842,
    89632, 142903, 247586, 83933, 36127, 42837, 64752, 27431, 198867, 19159, 33296, 47976, 8220,
    25081, 142154, 106548, 46846, 65429, 47868, 183876, 65080, 25092, 131659, 198997, 41416,
    55387, 233701, 119369, 142472, 55495, 77354, 169413, 222039, 188812, 119942, 65240, 49893,
    2429, 1908, 188961, 10271, 250175, 106725, 195699, 89263, 119294, 79863, 88597, 87470, 28494,
    99824, 50216, 31918, 136058, 136503, 89561, 42614, 90105, 65956, 46642, 114658, 122572, 26689,
    57520, 44334, 112390, 8330, 34041, 33940, 107738, 74972, 114140, 96165, 171966, 200468, 66266,
    161424, 128943, 255753, 55392, 55437, 79629, 211353, 220362, 76317, 199398, 121965, 106594,
    140538, 127543, 11881, 200680, 261034, 10088, 34162, 2409, 256389, 209884, 69769, 119148,
    128775, 176860, 94899, 76195, 86183, 109936, 235576, 49983, 184117, 72052, 246451, 112958,
    87688, 102037, 149476, 132660, 11121, 190896, 102771, 156443, 209919, 78491, 30639, 102817,
    80421, 156794, 80473, 49595, 177133, 132686, 144340, 218414, 114440, 2728, 69919, 20918,
    244566, 256015, 149704, 212499, 93118, 73713, 50865, 97071, 193441, 201005, 226773, 110213,
    3871, 50881, 177369, 20229, 2982, 280942, 129541, 235327, 207230, 251202, 115334, 115369,
    99963, 47126, 160963, 38500, 175464, 77961, 250483, 99550, 284880, 255018, 60202, 185317,
    115718, 192936, 60401, 121156, 233389, 231086, 273802, 218687, 191612, 271114, 5673, 189594,
    29091, 27025, 109289, 257635, 171777, 60963, 249388, 141248, 116270, 29106, 282618, 73211,
    213318, 61422, 246171, 82080, 174123, 174159, 255174, 51937, 248519, 165771, 247829, 249822,
    239207, 104170, 128420, 126393, 52520, 16329, 143528, 110520, 109087, 117112, 70445, 278521,
    285031, 158895, 182952, 109315, 268799, 111600, 82934, 139002, 68361, 121430, 221632, 52950,
    164286, 91704, 243018, 199933, 283948, 40609, 263748, 70545, 117861, 98286, 107581, 107594]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [63792, 111618, 31141, 26217, 47269, 41314, 108088, 7534, 18813, 107683, 189639, 100491, 27275,
    70975, 73609, 183270, 205217, 188586, 54345, 46798, 18572, 69646, 88888, 225551, 84651, 65106,
    7664, 66206, 27529, 48007, 94848, 54026, 1350, 161282, 70752, 83955, 48438, 3142, 45561,
    136091, 182592, 93064, 47904, 135291, 41388, 20257, 31168, 1304, 26479, 132805, 131544,
    216071, 194965, 160024, 9931, 55604, 204661, 44380, 165386, 112209, 9755, 37036, 83816,
    190757, 10938, 65778, 206293, 50244, 154804, 114104, 251133, 219059, 113140, 37454, 102565,
    11723, 75566, 274310, 225844, 5319, 249274, 233392, 217500, 174373, 125041, 192171, 76032,
    243943, 105386, 125488, 74015]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [8, 45759, 203630, 35454, 31141, 43512, 7331, 108088, 111618, 30310, 27182, 134864, 7534,
    100521, 47442, 64242, 18572, 107683, 189639, 278, 29695, 134794, 36416, 212329, 73609, 135485,
    53946, 134230, 69646, 88888, 31168, 1350, 100978, 24297, 225537, 161282, 194001, 119255, 672,
    159893, 169446, 3692, 139754, 47904, 27529, 1235, 88857, 26479, 27850, 64627, 76261, 29777,
    128881, 194965, 76541, 125841, 48438, 3142, 36689, 26654, 140637, 1893, 50097, 122300, 114104,
    107934, 113140, 134604, 177247, 58576, 269628, 171771, 208184, 251444, 232578]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [63792, 111618, 31141, 35454, 27182, 26217, 47269, 47442, 29695, 134864, 108088, 18813, 42372,
    107683, 105946, 64242, 189639, 100491, 198980, 183270, 205217, 18572, 193384, 72086, 54409,
    54026, 84651, 73609, 65106, 89908, 46798, 139754, 66206, 27529, 190241, 1398, 64631, 161282,
    35549, 188586, 216071, 88390, 45561, 12176, 182592, 64087, 135291, 20257, 1235, 76819, 31168,
    1304, 88857, 100978, 24297, 486, 54345, 78983, 72340, 206505, 10650, 194965, 188731, 1771,
    55604, 3142, 34303, 44380, 160477, 9755, 113261, 34501, 30028, 152412, 50244, 114104, 107934,
    219059, 11723, 232929, 119790, 58576, 182650, 155692, 273699, 224185, 127337, 243608, 51890,
    51929, 257815, 125488]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [8, 45759, 203630, 35454, 43512, 7331, 78674, 278, 18813, 7534, 180219, 134864, 64070, 63869,
    215712, 24527, 30554, 47269, 24656, 189639, 7664, 1235, 225537, 109485, 70752, 1350, 486,
    29777, 672, 98749, 26654, 136091, 3692, 64087, 47904, 68937, 66206, 27529, 69646, 88888,
    70975, 131427, 76261, 119255, 216071, 132932, 168551, 34457, 36689, 74732, 65778, 56863,
    206293, 50464, 182592, 109781, 107934, 113140, 89761, 177247, 284994, 269628, 274310, 239040,
    171771, 258329, 251610]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [8, 32757, 203630, 43512, 23924, 18346, 78682, 108083, 63869, 128, 18614, 203649, 7599, 53775,
    181415, 64070, 7534, 46510, 7409, 53946, 43123, 105946, 120565, 63933, 8358, 204515, 68917,
    176294, 47617, 92521, 24093, 64303, 200102, 199983, 47686, 225537, 210841, 181509, 126699,
    210981, 24527, 54402, 69272, 8220, 19617, 27529, 180416, 73588, 131427, 150746, 76804, 41627,
    132932, 197500, 69192, 41610, 7664, 70975, 192649, 48305, 29844, 55062, 128881, 98749, 129358,
    180471, 211039, 176999, 65595, 74732, 2409, 128773, 206293, 42614, 57520, 89761, 58563, 47904,
    100864, 189863, 48184, 47990, 24398, 183758, 33300, 47976, 41394, 19080, 65429, 47043, 145596,
    10627, 95997, 56536, 165502, 65632, 10187, 21438, 209886, 31844, 25261, 190594, 89263, 10936,
    56290, 152255, 92923, 21597, 102764, 50097, 149478, 199596, 112968, 145641, 101693, 114310,
    77389, 129025, 212612, 44439, 50266, 93928, 102817, 225404, 206882, 72484, 96817, 25334,
    122156, 95228, 37843, 89508, 136539, 20868, 229813, 46115, 212201, 136091, 46642, 3692,
    122698, 188842, 109781, 113140, 24890, 57272, 102469, 73713, 109839, 240779, 94185, 11672,
    136704, 122572, 87755, 26538, 65351, 240793, 3871, 3874, 177369, 136317, 58824, 195874,
    256099, 235929, 47126, 184987, 38500, 42025, 155730, 175922, 14303, 269628, 285043, 234313,
    202473, 104170, 124503, 202508, 82413, 234568, 246388, 112685, 272482, 208893, 231125, 174373,
    284896, 195366, 168477, 52840, 139002]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [47244, 24114, 64190, 47269, 24159, 180296, 70605, 64063, 18813, 27400, 77135, 47367, 180277,
    71143, 144392, 193379, 189142, 183842, 42837, 1235, 79194, 30554, 183342, 219492, 215108,
    243192, 183408, 70650, 113467, 7609, 66206, 44110, 46838, 1471, 89039, 151864, 176680, 79863,
    151998, 199553, 149284, 110027, 20729, 95211, 182592, 2837, 42916, 184469, 34744, 257207,
    175464, 59532, 207664, 78253, 15627, 15946, 52520, 251610, 179095, 239404, 143742]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [68815, 35368, 24114, 30310, 64190, 35454, 69044, 47269, 134864, 29647, 74043, 77135, 32773,
    193379, 180296, 168947, 31179, 29777, 183342, 92666, 71143, 1235, 140103, 88090, 486, 30554,
    183277, 135485, 190576, 243192, 70650, 31154, 200200, 198867, 74972, 106187, 1471, 55053,
    89039, 159893, 26654, 1893, 56785, 151998, 140266, 38055, 232929, 71116, 50881, 2982, 4738,
    59532, 284994, 219710, 239947, 234497, 16443, 110520, 278521]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [68815, 31121, 64190, 35454, 47269, 70605, 134864, 27400, 32773, 180277, 120556, 183876, 42837,
    92666, 135227, 1235, 486, 29777, 243192, 83933, 70650, 7609, 36127, 8330, 66206, 200200,
    198867, 25081, 69648, 30554, 106187, 159893, 151864, 211353, 79863, 66633, 225821, 30639,
    140266, 58142, 182592, 183408, 69953, 184469, 97071, 71116, 50881, 2982, 175464, 284994,
    78253, 251539, 234497, 52520, 251610, 110520, 278521, 268799]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [47244, 68815, 35368, 24114, 29647, 35429, 70605, 47269, 180296, 193379, 77135, 71143, 134797,
    183342, 189142, 220038, 1235, 140103, 88090, 161268, 29777, 183277, 215108, 77527, 232929,
    7609, 92546, 31154, 87345, 44110, 68959, 25062, 25081, 96151, 79194, 46838, 74972, 36167,
    30554, 1471, 89039, 176680, 94760, 56123, 151998, 200952, 20729, 95211, 140266, 182592, 2837,
    75361, 102484, 42916, 34744, 76429, 175464, 75578, 59532, 284994, 281707, 219710, 15627,
    234497, 179095, 16443, 143742]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [39, 18344, 18393, 78334, 111618, 23977, 107637, 46798, 204271, 160551, 18667, 76466, 205217,
    106, 18468, 189639, 27218, 26217, 41292, 42372, 7409, 300, 78780, 112810, 24159, 47418, 85647,
    18825, 85592, 150241, 18813, 113467, 206310, 41257, 204515, 88729, 47523, 125747, 46809, 1143,
    64752, 70799, 48007, 8442, 29724, 106533, 1304, 106548, 176295, 71631, 222368, 73775, 35501,
    8673, 43881, 111649, 100795, 172843, 176426, 100611, 74088, 163698, 257093, 176562, 69205,
    64906, 447, 64548, 198980, 183270, 171442, 54026, 30536, 127184, 200100, 88770, 30793, 810,
    144916, 27672, 19649, 73747, 8841, 64864, 188586, 78983, 106024, 8624, 206416, 19255, 8850,
    1161, 26711, 20257, 26733, 128059, 54227, 216071, 135324, 47868, 659, 181265, 183876, 66206,
    106105, 19159, 69298, 135291, 101064, 198867, 31168, 19342, 24589, 132805, 8330, 69282,
    100102, 48364, 100898, 69196, 189142, 42839, 94848, 68937, 206745, 49988, 110950, 78473,
    20347, 79632, 1628, 9931, 85865, 142472, 86039, 131884, 169581, 189383, 66354, 55226, 127543,
    28103, 181591, 142804, 1754, 200680, 110937, 168274, 57729, 56656, 164623, 200568, 120601,
    260706, 27967, 119148, 1908, 45988, 152212, 19986, 9220, 48691, 76195, 19817, 9755, 109936,
    37036, 244085, 12096, 50123, 149290, 112970, 122488, 49475, 84035, 114323, 11105, 56338,
    89908, 133184, 36772, 182592, 93064, 24872, 215674, 70159, 22207, 201005, 110213, 26604,
    200447, 19791, 1545, 135412, 122009, 184191, 198997, 44350, 216114, 128943, 65114, 255753,
    160024, 55437, 94869, 129092, 199398, 79671, 36526, 200661, 140538, 169413, 36898, 10088,
    176999, 49889, 114199, 33676, 69769, 164245, 141924, 84015, 55339, 37079, 135931, 246451,
    119294, 10952, 212599, 12037, 112069, 163919, 133989, 174961, 50216, 156443, 50757, 2587,
    93018, 46088, 50440, 44588, 66815, 106936, 46642, 37379, 93120, 89632, 12509, 46160, 37558,
    226739, 12754, 58563, 225655, 10662, 37979, 119942, 55604, 1785, 211249, 34172, 9133, 10187,
    144439, 127595, 37054, 28433, 109988, 88597, 242338, 73681, 65829, 50671, 34562, 168588,
    190896, 210659, 37727, 92988, 166102, 154799, 11238, 72472, 50383, 21642, 11274, 181627,
    215183, 200836, 72616, 46968, 145421, 183024, 218414, 2728, 128556, 20918, 188842, 177185,
    114658, 99158, 37454, 79561, 102565, 257198, 28270, 226773, 177367, 12780, 151840, 37957,
    80265, 231594, 35735, 155485, 65449, 144162, 44412, 128157, 2547, 49532, 93930, 31918, 192721,
    49628, 80134, 177164, 121037, 101799, 136091, 251133, 102409, 219059, 216724, 238672, 67210,
    216894, 269124, 223697, 274220, 28950, 223728, 145914, 271007, 272690, 235327, 207239, 191092,
    284063, 155692, 38179, 4476, 231236, 93339, 261177, 28968, 284485, 262830, 177840, 91019,
    269367, 13822, 273699, 266787, 218512, 38500, 278971, 166852, 97547, 22444, 59508, 207482,
    269089, 157654, 278986, 285058, 129920, 129938, 283698, 223039, 173311, 170703, 284334,
    191420, 152792, 123605, 277940, 283556, 81483, 275037, 185317, 60277, 152842, 225844, 201934,
    81492, 243496, 240375, 130239, 51130, 252627, 115826, 283595, 170743, 196444, 170755, 51280,
    279015, 217307, 249274, 51334, 214970, 5414, 257586, 25829, 126149, 253071, 191533, 14880,
    262443, 81751, 218662, 22829, 218687, 264997, 116087, 283356, 185718, 130542, 199132, 269260,
    257635, 175957, 216015, 245087, 249388, 264271, 61061, 167137, 182014, 285072, 15179, 61422,
    153412, 233392, 275217, 147212, 215343, 174096]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [82080, 285088, 215347, 29196, 178815, 284738, 158632, 202320, 263908, 249517, 217500, 239948,
    78253, 234313, 258919, 238416, 61584, 153603, 239207, 285115, 241706, 251539, 217530, 141384,
    128410, 132484, 131006, 128420, 165052, 133583, 174266, 255202, 251610, 193498, 281492,
    111850, 228026, 285122, 250761, 62009, 144712, 109087, 40067, 186455, 70412, 217698, 16538,
    68133, 283196, 75951, 226388, 147977, 275845, 158881, 75965, 213668, 138778, 241820, 109315,
    192087, 186688, 82869, 16925, 126649, 29373, 156189, 232505, 232514, 126818, 276320, 121411,
    263993, 110675, 162949, 264025, 284582, 284602, 164286, 148208, 285141, 62757, 35133, 284423,
    261773, 174543, 62795, 148427, 97965, 179436, 265461, 225135, 199222, 253492, 86923, 171269,
    264826, 285152, 192395, 172821, 160350, 174618, 29530, 159368, 83228, 285182, 217979, 125319,
    255363, 172450, 105372, 40623, 110794, 267993, 192432, 253667, 151006, 105386, 187094, 281314,
    17563, 274140, 70559, 23576, 225785, 285197, 98346, 285201, 209512, 179777, 214130, 216381,
    63658, 273297, 267766, 109378, 53661, 164203, 254734, 284294, 27140, 203599, 192565, 253763]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [63792, 43513, 26158, 47269, 23935, 64173, 30343, 33197, 218, 23963, 120565, 70662, 78344,
    47294, 181055, 7534, 35939, 108088, 105949, 24115, 105841, 100425, 42386, 29625, 74023,
    176229, 18572, 47367, 200061, 27276, 204532, 24063, 161246, 193384, 27576, 193998, 126703,
    63868, 1398, 64941, 35551, 78858, 24435, 274479, 112903, 135301, 96156, 93879, 19194, 8525,
    69029, 64524, 176207, 19392, 614, 84651, 71925, 45532, 128709, 64574, 142129, 26367, 242811,
    194831, 188715, 8814, 69175, 181102, 214259, 47850, 151653, 29971, 206413, 36479, 32920,
    48397, 200236, 8615, 8397, 240095, 11074, 131449, 24967, 45683, 24624, 79139, 131427, 131395,
    73643, 268095, 109903, 108513, 36530, 187556, 88579, 65664, 55750, 199857, 169760, 84778,
    125910, 149478, 12176, 77679, 67173, 21159, 49769, 3941, 36127, 64735, 897, 34410, 43967,
    108246, 25062, 112147, 1471, 66210, 132600, 25134, 77354, 231228, 223502, 145047, 140623,
    205368, 189010, 20539, 9685, 187577, 184502, 34217, 10237, 256057, 65272, 106725, 49240,
    112036, 34322, 98794, 74475, 180583, 10962, 152014, 96289, 50742, 168653, 193655, 154804,
    200644, 37337, 37366, 187621, 120065, 172852, 90375, 3871, 242845, 22270, 71135, 19666, 92564,
    189863, 47990, 28057, 1048, 54380, 31350, 72323, 151864, 113901, 25114, 66266, 200388, 172598,
    76534, 65172, 76238, 55185, 109164, 120819, 133955, 108302, 111123, 71067, 188639, 36940,
    36712, 108570, 49965, 109927, 75104, 109664, 28385, 87224, 42535, 26777, 75049, 55743, 171982,
    194410, 29878, 219482, 184117, 195699, 87671, 73801, 199947, 152226, 114292, 56886, 77565,
    152295, 50227, 114382, 94408, 93893, 56942, 102814, 96456, 212473, 30043, 110124, 33330,
    140736, 67067, 78518, 50885, 126108, 94505, 182617, 170159, 129541, 145991, 241026, 171571,
    234013, 44841, 115374, 32025, 235971, 185004, 216239, 97848, 67554, 262249, 238957, 67596,
    268292, 180791, 201902, 207763, 237338, 190223, 284473, 207820, 152914, 171641, 231732,
    123783, 153111, 208113, 108759, 111803, 247697, 103604, 174049, 147218, 153509, 178847,
    153549, 194735, 237613, 164061, 174179, 240466, 119651, 23261, 143708, 237920, 179283, 138920,
    40453, 192151, 52838, 214737, 189627, 159141, 68398, 53005, 192241, 53083, 193527, 17102,
    221708, 225479, 236622, 239562, 263620, 105655, 283399, 159680, 88700, 144021, 105722, 141760,
    180171, 165923, 225346, 223072, 223319]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [47231, 35859, 42355, 74666, 121798, 24037, 78, 47251, 188218, 18790, 205926, 210527, 74843,
    18883, 64198, 43577, 53887, 125766, 43124, 54461, 169201, 92409, 27707, 190241, 36281, 203794,
    19582, 54356, 181065, 180449, 78947, 29824, 33658, 226009, 119958, 86143, 1089, 204412,
    192635, 199819, 128924, 85852, 173121, 77244, 119357, 119831, 152194, 24769, 214448, 56211,
    216564, 101689, 215120, 129024, 3286, 189962, 133009, 49736, 31593, 3931, 107089, 269592,
    240398, 39528, 104004, 285226, 258658, 33471]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [32784, 31141, 18790, 31121, 205926, 70650, 18632, 29707, 210527, 53887, 64198, 43577, 29695,
    203647, 180277, 48219, 134774, 74672, 203698, 69250, 68791, 161282, 74764, 36281, 71699,
    190241, 33574, 8063, 176216, 64604, 71578, 68957, 54995, 76836, 88318, 19582, 48429, 95005,
    266672, 184300, 66569, 182309, 122572, 88032, 21186, 113195, 48370, 74972, 118379, 96165,
    42463, 200412, 48463, 11895, 106654, 211064, 250175, 88172, 220502, 66633, 28618, 50865,
    76622, 26689, 223751, 142261, 281774, 39528, 138140, 255174, 249743, 284401, 68376, 243840,
    153940, 73430, 271217, 86987, 284937]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [47231, 35859, 31141, 74666, 121798, 24037, 205926, 31121, 188218, 64153, 210527, 205329, 53887,
    74672, 43577, 29707, 92409, 69250, 7695, 181065, 169201, 190241, 74972, 131461, 19582, 54461,
    226009, 88032, 21186, 54356, 74764, 126681, 72102, 206475, 119831, 184300, 31978, 70899,
    48321, 1089, 947, 192635, 199819, 33574, 33659, 96165, 171487, 66231, 140458, 77244, 152194,
    24769, 211064, 256385, 89113, 84825, 88172, 220510, 129024, 28223, 133009, 145377, 50865,
    76622, 3931, 240398, 274106, 281774, 39528, 255174, 193811, 272197, 249743, 153814, 239734,
    153940, 73430]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [47231, 31141, 18790, 84612, 24037, 31121, 47240, 205926, 203649, 29707, 70650, 188218, 203647,
    64198, 212329, 141817, 92409, 70638, 151698, 79176, 167932, 203794, 169201, 43124, 33574,
    36281, 94825, 24357, 190241, 947, 54130, 19582, 42463, 48429, 119831, 188344, 184300, 66569,
    204286, 86143, 31978, 131831, 200412, 242310, 119357, 79371, 152194, 24769, 56211, 43243,
    9842, 3286, 66633, 222456, 169662, 72483, 26689, 49736, 107089, 75430, 235718, 269592, 39528,
    255174, 104207, 40374, 86987]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [63792, 35859, 31141, 47269, 27191, 23935, 31121, 68791, 7568, 218, 33197, 29695, 70650, 78664,
    18632, 64190, 74672, 18850, 180277, 64006, 108088, 203647, 78709, 107683, 33973, 327, 18790,
    100425, 53873, 29707, 18572, 47347, 193384, 134774, 109450, 100572, 35939, 78383, 8757, 8905,
    35998, 100491, 120556, 36281, 29981, 31548, 240717, 64232, 83944, 1222, 88318, 134973, 203698,
    79057, 35551, 84651, 47698, 109137, 47767, 188707, 126703, 180399, 74438, 64713, 33574,
    206382, 76836, 7863, 206359, 180359, 257389, 41610, 131634, 24297, 73609, 113205, 45532,
    151653, 21186, 1087, 48370, 94706, 19298, 161282, 194354, 57520, 44334, 49769, 64604, 36127,
    71640, 69250, 25046, 68957, 1398, 199527, 250175, 152226, 149660, 24967, 24278, 71582, 190241,
    54345, 66266, 206505, 161424, 25135, 220362, 242270, 106594, 106618, 10022, 113350, 136404,
    188961, 183020, 266672, 184117, 169760, 113261, 79901, 101675, 88172, 220502, 114286, 198471,
    212233, 195534, 50244, 12176, 89351, 10398, 247586, 182309, 73713, 90375, 97071, 76622, 86565,
    122572, 193441, 26689, 11723, 190879, 71135, 48219, 947, 19392, 142154, 74972, 114140, 154585,
    96165, 72340, 165406, 42463, 142395, 79629, 135677, 200412, 254232, 113976, 76238, 188731,
    55495, 108513, 101126, 48463, 222039, 261034, 3142, 44380, 156692, 136799, 135545, 256385,
    88583, 209886, 10271, 46020, 9316, 106725, 10889, 9842, 223153, 195699, 102037, 28494, 149476,
    96289, 132660, 66633, 129217, 45561, 114090, 168653, 154804, 50276, 78491, 4013, 66766, 42614,
    170029, 43255, 50865, 152380, 46191, 80606, 194794, 50885, 31817, 129541, 195916, 145991,
    216974, 115303, 4506, 115334, 259100, 75566, 25748, 59904, 207762, 284703, 155930, 285238,
    51223, 146826, 81681, 208132, 258631, 61012, 284980, 241528, 6128, 202304, 153509, 51890,
    174159, 255174, 165771, 247829, 249682, 117112, 124845, 182952, 7081, 159084, 186731, 268799,
    192171, 111600, 68376, 73428, 192241, 32533, 251946, 174740, 180116, 268548, 29610, 223359]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [42346, 70605, 24115, 120565, 23963, 78696, 176216, 210527, 74023, 88326, 200061, 161246, 30343,
    43577, 64941, 105949, 128602, 194831, 176254, 199830, 200139, 47367, 193998, 8814, 42821,
    30043, 8953, 131393, 27489, 26777, 95005, 84778, 187621, 232929, 29625, 181055, 131449, 45683,
    54409, 25062, 8451, 36479, 27391, 169402, 200236, 128709, 268095, 73666, 65172, 109903, 80307,
    125910, 33203, 193655, 95106, 66823, 93048, 50903, 3941, 97478, 185004, 237338, 190223,
    152914, 103604, 174049, 213318, 51929, 262749, 263582, 95900, 88700, 105722]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [193373, 214878, 78696, 88020, 27182, 64158, 176216, 73546, 24115, 161246, 43549, 176255,
    128602, 68815, 205329, 199983, 233594, 160595, 200139, 72109, 64127, 27543, 41394, 26479,
    25083, 64631, 71614, 27489, 142577, 119851, 47976, 131393, 7799, 10650, 66382, 95005, 89263,
    89781, 29647, 24215, 54409, 100944, 8742, 73588, 251092, 74372, 169402, 486, 27647, 222005,
    73666, 119369, 119357, 48522, 160477, 168630, 114262, 151999, 237092, 102817, 80421, 107934,
    93118, 142903, 232929, 3941, 182650, 244842, 266875, 121173, 141248, 213318, 51929, 46898,
    125041, 250986, 52950, 262749, 107594]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [193373, 214878, 42346, 78696, 88020, 27182, 176216, 190388, 73546, 24115, 210527, 105949,
    161246, 176254, 64941, 194831, 128602, 199830, 71614, 200139, 64127, 160595, 27489, 72109,
    216776, 195656, 193998, 27543, 54995, 47976, 169402, 128709, 10650, 84778, 199553, 96565,
    93118, 29625, 78914, 54409, 100944, 26479, 74372, 245795, 184011, 55387, 73666, 211399,
    131602, 109903, 168630, 114262, 151999, 120627, 109220, 33203, 193655, 93048, 162089, 142903,
    232929, 57632, 3941, 182650, 244842, 266875, 237338, 218630, 121173, 103604, 213318, 226501,
    51929, 46898, 262749]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [214878, 70605, 23963, 120565, 88020, 30343, 64158, 203649, 68815, 43549, 128602, 176207,
    199983, 27400, 233594, 200139, 27489, 194831, 24349, 47367, 64127, 181064, 41394, 209783,
    72109, 142577, 29647, 181486, 54409, 8742, 131393, 7799, 27647, 189010, 26777, 95005, 187621,
    211923, 43123, 48321, 27543, 47976, 26479, 100978, 100996, 31350, 220238, 36049, 73666,
    119369, 36659, 11881, 48522, 160477, 165386, 190757, 79855, 28507, 199553, 93118, 13132,
    244842, 121173, 111050, 103604, 213318, 51929, 278523, 7138, 139002, 250986, 107594]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [63792, 32784, 193373, 42346, 31141, 23935, 31121, 68791, 33973, 18632, 70662, 78664, 64173,
    205329, 30343, 218, 29695, 24115, 74023, 43577, 74672, 77040, 29707, 53887, 78709, 105949,
    180277, 78696, 107683, 100425, 27276, 176254, 181055, 108088, 210527, 200061, 193384, 109450,
    29625, 35939, 105841, 161246, 42821, 134973, 204532, 193998, 126681, 128602, 176207, 194831,
    71699, 88326, 18572, 64941, 84651, 93879, 21186, 33574, 35549, 54345, 33659, 45532, 188715,
    8814, 33296, 161282, 7863, 242811, 168506, 45811, 8953, 181102, 107732, 74972, 71614, 68962,
    151653, 128709, 108513, 84778, 71640, 24278, 69250, 74892, 190241, 48219, 54995, 32920, 19392,
    48370, 119248, 1579, 25135, 250175, 152226, 198750, 64604, 68957, 8451, 27391, 72340, 184011,
    45912, 131602, 109160, 223500, 88579, 9275, 20001, 106725, 266672, 184117, 9842, 195699,
    184300, 125910, 88172, 149476, 114286, 50227, 212235, 168653, 193655, 12176, 28223, 145377,
    93048, 30043, 43255, 195656, 182309, 49769, 3941, 41586, 71135, 849, 47990, 28057, 45691,
    71582, 54409, 79139, 36479, 112147, 1048, 72323, 165406, 156639, 121938, 73666, 211399,
    135677, 172598, 113976, 65172, 106622, 48463, 21313, 11895, 108298, 140570, 106654, 155614,
    140173, 205368, 256385, 55711, 31846, 49965, 9685, 109927, 187577, 9728, 25219, 9316, 172873,
    55743, 171982, 10889, 161781, 152014, 220502, 132660, 57894, 66633, 216647, 33203, 154804,
    66686, 78491, 28618, 42614, 10398, 57096, 162089, 37366, 58227, 77677, 73713, 37939, 90375,
    97063, 76622, 78518, 50885, 50903, 126108, 3930, 2982, 190970, 207183, 145991, 171571, 248177,
    185004, 237338, 190223, 284473, 171641, 245047, 116163, 224377, 61012, 103604, 153382, 39528,
    6128, 153509, 255174, 51929, 153549, 285262, 248581, 249743, 179283, 138920, 192171, 111600,
    239734, 52840, 189627, 68376, 153940, 73428, 262749, 193525, 17102, 225479, 263620, 107529,
    214109, 172646, 105655, 105722, 29610, 270658]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [47231, 68828, 35859, 105879, 43513, 23957, 47269, 64153, 24037, 74666, 112903, 111200, 274479,
    63868, 205926, 69175, 134774, 7695, 131395, 77354, 240095, 142133, 34410, 43967, 54825, 54575,
    25062, 199819, 96156, 72102, 55387, 190520, 9974, 36530, 111123, 152194, 108570, 26777,
    129024, 133009, 166557, 243676, 272197, 53005, 221708, 88700, 278662]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [68828, 35859, 27182, 47269, 190388, 64153, 18790, 73546, 27191, 78383, 64006, 120556, 64713,
    70650, 64190, 1087, 223370, 134774, 31190, 7568, 200139, 47767, 180359, 203647, 24932, 83944,
    131634, 74372, 88318, 27489, 245795, 128034, 10650, 205781, 232929, 111874, 24967, 78914,
    27543, 33620, 7695, 25062, 206382, 109137, 74438, 55387, 106594, 9974, 20586, 168630, 183020,
    11074, 57632, 182650, 207762, 266875, 284980, 241528, 278662]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [47231, 68828, 35859, 105879, 190388, 23957, 18790, 73546, 64153, 64006, 24043, 111200, 274479,
    111874, 205926, 31190, 27489, 72102, 223370, 55387, 205781, 240095, 232929, 100491, 1189,
    29936, 78914, 33620, 54825, 7681, 54575, 26475, 96156, 94706, 100995, 24297, 206382, 47687,
    109137, 106594, 9974, 111123, 108570, 101509, 20586, 44219, 114258, 11121, 129024, 57632,
    166557, 90740, 272197, 285265, 221708, 105675, 278662]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [26158, 35859, 23963, 18790, 47269, 120565, 78383, 120556, 203647, 70650, 240717, 112903, 69175,
    134774, 206382, 73643, 36281, 128034, 206413, 64574, 83944, 131395, 214259, 88318, 27489,
    19194, 47767, 180359, 274479, 268095, 77354, 240095, 11074, 44334, 232929, 100491, 24967,
    25062, 20282, 113195, 109137, 134550, 76238, 106594, 36530, 111123, 108570, 135545, 209886,
    34217, 26777, 256057, 95005, 183020, 96289, 50276, 37337, 187621, 207762, 152914, 146826,
    174049, 243676, 202304, 53005, 221708, 88700]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [70605, 31121, 47269, 23963, 203647, 181055, 70650, 71521, 180277, 203649, 30343, 83683, 29707,
    33197, 18480, 18790, 35939, 53873, 100572, 176207, 24093, 120565, 35998, 29625, 63868, 47367,
    64063, 214248, 47493, 64032, 69175, 134774, 134973, 36281, 8830, 351, 18978, 139957, 34045,
    109485, 176347, 78383, 112838, 33574, 27400, 209783, 259990, 206413, 24349, 64190, 48219,
    142154, 203698, 194831, 128709, 53821, 53990, 1000, 24624, 131427, 1398, 19298, 78858, 198438,
    257389, 126703, 74438, 199830, 947, 209812, 29971, 21210, 83944, 8615, 45532, 54973, 8525,
    778, 169080, 68957, 180416, 112147, 19392, 94706, 47632, 135377, 95005, 106725, 88172, 44334,
    21159, 49769, 41860, 36127, 183842, 106215, 189863, 24967, 47990, 25062, 32920, 32980, 200412,
    242310, 106622, 42535, 250175, 80307, 34322, 152226, 56294, 149476, 56944, 37779, 58166,
    30043, 58221, 161870, 149704, 46177, 86143, 131449, 41388, 33940, 48370, 31350, 132932, 1471,
    1474, 151864, 20362, 268095, 42525, 71018, 45939, 172031, 77354, 36659, 79371, 48429, 109164,
    48463, 21309, 140549, 216617, 136404, 189010, 36712, 2429, 209886, 187577, 10227, 26777,
    75049, 46020, 107838, 65276, 55750, 194410, 190757, 26789, 10887, 184300, 10962, 129151,
    254585, 199553, 101693, 114286, 254640, 222456, 94408, 78491, 28238, 77626, 50831, 44618,
    3595, 89577, 66823, 4194, 126897, 187621, 140736, 97071, 13132, 152365, 4289, 22271, 47904,
    1048, 36410, 54380, 96165, 222018, 200388, 254232, 176680, 20380, 76238, 36530, 119357,
    101126, 48522, 101509, 184502, 165386, 219482, 50034, 79855, 152241, 101675, 30457, 120027,
    152295, 66633, 238218, 28618, 98991, 110057, 177133, 86373, 31921, 93946, 101787, 108322,
    176930, 181751, 10398, 37337, 90139, 102398, 47115, 102875, 215682, 12712, 80592, 93183,
    242845, 94505, 184688, 170205, 241026, 97478, 13876, 235971, 25748, 260001, 97848, 91314,
    278338, 243479, 152914, 149957, 213047, 266918, 213103, 233389, 272873, 231804, 158126,
    191612, 173875, 284517, 185704, 137779, 193762, 111803, 247626, 103604, 39511, 174049, 174123,
    202304, 255174, 186036, 153549, 165771, 229409, 237613, 234440, 124653, 217603, 108823,
    182123, 188031, 202695, 113092, 138434, 124845, 6954, 175852, 7138, 210469, 189627, 68361,
    68376, 243840, 273063, 52941, 153940, 192255, 267497, 164508, 271217, 225479, 236622, 86987,
    163142, 284937, 17335, 267158, 125329, 280185, 110813, 244290, 214109, 236881, 68679, 263582,
    95900, 180116, 284865, 88700, 144060, 242697, 53718, 29610, 223359, 223319]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [63792, 26158, 47240, 23935, 31141, 78344, 176254, 92409, 64198, 188218, 200061, 204532, 108076,
    84612, 193384, 24115, 71672, 70638, 181102, 205648, 203794, 274479, 212329, 161246, 242811,
    151698, 64941, 27505, 167932, 19582, 75073, 70833, 7534, 24357, 193998, 45683, 108246, 73643,
    200236, 188715, 8397, 64574, 55104, 48631, 57555, 67173, 74023, 34410, 27528, 8953, 54130,
    83955, 106382, 109903, 108513, 119831, 98794, 43243, 168653, 132700, 90375, 204286, 31978,
    107089, 897, 142129, 135301, 100996, 35551, 84651, 24435, 55185, 55233, 71067, 9605, 36940,
    10841, 9685, 1942, 34217, 171982, 87671, 84778, 86242, 12176, 114382, 50276, 56942, 50770,
    201058, 37366, 45901, 77679, 246364, 3871, 107119, 182617, 129541, 75430, 273592, 234013,
    157483, 185004, 67554, 45087, 67596, 237338, 190223, 284473, 232737, 201975, 265368, 123783,
    138140, 273315, 208893, 239421, 143708, 159141, 117499, 62720, 148554, 283399, 125727, 144021,
    105722, 141760, 88013]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [63792, 214878, 47240, 27191, 31141, 218, 23935, 7568, 64158, 100425, 109450, 108088, 64303,
    41314, 47347, 18850, 193384, 88909, 8757, 64232, 109137, 27505, 154529, 18572, 181486, 199983,
    151653, 21194, 181064, 76836, 120556, 47767, 72109, 47790, 180359, 240717, 35400, 41610,
    70975, 73588, 47976, 113681, 180399, 64713, 142577, 12176, 77068, 71582, 8742, 131393, 54345,
    83999, 43243, 92854, 113261, 168653, 154804, 30296, 71640, 24215, 190241, 220238, 161282,
    84651, 188700, 183717, 83955, 220362, 242270, 133751, 119831, 256385, 188961, 266672, 223153,
    169760, 49322, 220491, 12073, 102037, 220502, 114075, 50726, 45561, 50244, 56942, 156794,
    42614, 73713, 136685, 50865, 112381, 152380, 190879, 13151, 129541, 273592, 234009, 129989,
    146520, 237338, 284969, 60400, 251400, 265368, 171641, 199676, 81681, 243626, 258631, 284980,
    119617, 174159, 247829, 182952, 7081, 159084, 186731, 7130, 268799, 250986, 73428, 148554]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [63792, 68791, 27191, 31141, 23935, 218, 7568, 176254, 78344, 100425, 109450, 29695, 108088,
    193384, 200061, 204532, 64232, 24115, 18850, 74672, 27576, 64941, 161246, 18572, 181486,
    109137, 19194, 151653, 181102, 76836, 47767, 131395, 188715, 64574, 240717, 125910, 12176,
    67179, 3941, 88326, 64604, 193998, 21186, 8953, 45683, 71582, 8451, 131634, 220238, 161282,
    35551, 84651, 200236, 54345, 8814, 109903, 211064, 65664, 266672, 98794, 184117, 169760,
    84778, 168653, 154804, 190305, 37366, 120065, 90375, 74023, 71640, 34410, 190241, 79139,
    242270, 65172, 108513, 188741, 71067, 88583, 34217, 188961, 183020, 49240, 171982, 220502,
    114382, 50770, 73713, 50865, 223567, 50903, 129541, 145991, 234013, 4506, 4883, 185004, 67554,
    146508, 207762, 237338, 190223, 171641, 123783, 199676, 81681, 258631, 138136, 153509, 111600,
    159141, 53005, 73428, 17102, 221708, 148554, 209379, 174740, 105474, 105655, 283399, 284281,
    105722, 268548, 165923, 225346]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [47240, 27191, 64078, 7568, 181463, 84612, 64158, 30300, 35400, 47326, 64198, 41314, 41300,
    18850, 64303, 68855, 108076, 85575, 100602, 8757, 64087, 88909, 27467, 151638, 135099, 64526,
    181486, 27528, 70975, 151698, 7534, 8953, 181064, 109137, 229655, 47767, 47790, 183861, 64574,
    167932, 71578, 69272, 8742, 48397, 19582, 113681, 78998, 180399, 240717, 64713, 24494, 187556,
    142591, 43243, 163963, 54402, 192649, 100832, 8814, 106382, 55233, 19939, 235576, 49322,
    129025, 75355, 28734, 190305, 45901, 31978, 107089, 77434, 88572, 45498, 74866, 188700, 55104,
    83955, 183983, 133751, 119831, 156389, 112188, 71067, 21411, 11918, 88583, 189778, 44196,
    183020, 72052, 56812, 12073, 220402, 72439, 66589, 95095, 86242, 256070, 114382, 50770, 37259,
    3458, 161688, 89508, 21878, 113140, 58750, 80687, 50865, 223567, 129541, 75430, 273592,
    234013, 271821, 185004, 146520, 269628, 67596, 277416, 60400, 224311, 243626, 258631, 124077,
    138140, 273315, 179073, 208893, 131147, 186731, 52752, 242964, 258793, 198073, 234724, 240641,
    76032, 268964, 225760, 148554, 243963, 174746, 167907, 112778, 18194, 139578, 285288, 88013]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [23949, 70605, 18346, 47269, 106, 24102, 46798, 70638, 63868, 108083, 88039, 180240, 64063,
    7534, 42372, 53821, 7431, 29707, 180229, 35943, 35953, 35981, 85647, 64303, 47418, 47463,
    24114, 30300, 45442, 7609, 120565, 113467, 181486, 24552, 8953, 88376, 194390, 132801, 100752,
    77001, 71631, 18978, 194010, 8131, 151605, 100600, 182852, 252656, 18994, 47617, 26372,
    206242, 24427, 54402, 142154, 210545, 8258, 222368, 200102, 105993, 93875, 151638, 105921,
    74866, 27576, 8597, 1000, 77434, 144392, 46846, 88318, 586, 69192, 151733, 27528, 183758,
    210852, 54227, 113161, 54952, 70975, 1398, 27400, 121549, 189142, 88888, 181064, 206413,
    54780, 135099, 8424, 1087, 64945, 54613, 54845, 131544, 214278, 128703, 76787, 31463, 8757,
    24436, 192623, 64701, 183717, 206416, 155443, 135193, 8525, 54977, 8689, 94742, 911, 180416,
    113673, 85757, 134797, 198438, 78998, 274495, 759, 1130, 74172, 33940, 106211, 73664, 200412,
    112188, 21381, 2429, 140667, 184123, 33039, 72052, 1471, 83955, 198997, 142395, 20362, 65099,
    25134, 242308, 88476, 1646, 212541, 94884, 101952, 9995, 28364, 31244, 184249, 113348, 3131,
    113817, 55604, 49871, 173139, 176799, 49889, 145093, 10841, 181719, 49185, 220281, 96233,
    212339, 176634, 190757, 56241, 41645, 10621, 133137, 66236, 66242, 254210, 176658, 183983,
    65527, 55909, 111982, 19914, 87561, 206849, 211954, 55185, 204417, 106628, 48476, 120843,
    19939, 119942, 66382, 48596, 144969, 197500, 2352, 10163, 21438, 114216, 260704, 9660, 101509,
    45988, 222420, 194047, 55311, 44196, 9755, 83816, 55339, 32908, 49292, 25261, 121558, 110013,
    151998, 149476, 101693, 79978, 198471, 198750, 28238, 155550, 161718, 267292, 80516, 50464,
    89508, 41725, 182592, 33330, 66896, 58289, 96609, 37915, 101884, 240793, 44334, 31593, 222018,
    176680, 122033, 222039, 144437, 65662, 212715, 219457, 72411, 155461, 219482, 101638, 73801,
    20700, 101673, 102764, 199553, 184397, 242338, 194284, 25323, 242082, 65817, 168982, 80008,
    256070, 44478, 102814, 169692, 168012, 195645, 93018, 12318, 86369, 49624, 193696, 50831,
    200836, 33277, 89533, 44634, 57060, 212201, 25392, 256015, 3679, 44641, 109781, 114474,
    101850, 120082, 114695, 66874, 102469, 216736, 157013, 75244, 30053, 66094, 86548, 84108,
    42916, 94185, 149730, 34744, 120462, 57555, 136292, 77805, 11841, 195683, 34237, 195697,
    10952, 57797, 49444, 65778, 96702, 74119, 30455, 50671, 11181, 50726, 96334, 174961, 2543,
    279792, 207007, 169836, 2653, 180607, 231046, 96817, 12349, 168620, 80124, 87235, 247411,
    161688, 229736, 24812, 229813, 136091, 201058, 188842, 65970, 57314, 26915, 156864, 12588,
    102497, 177230, 57466, 155555, 87736, 37534, 204286, 136704, 46191, 163963, 194797, 34775,
    177369, 12780, 155673, 89761, 126108, 211633, 122030, 152285, 212014, 20738, 11282, 75355,
    3595, 42614, 24850, 181522, 190330, 109839, 11672, 110213, 11837, 67210, 13154, 129522,
    132835, 277186, 226691, 58978, 272690, 235668, 284312, 86603, 195033, 280992, 223812, 195041,
    4476, 115269, 278932, 152548, 278242, 67396, 13506, 184836, 211107, 254266, 227203, 285311,
    285319, 234104, 136991, 270279, 192907, 285330, 252908, 260228, 257453, 165601, 123066,
    164731, 177761, 182936, 271823, 216217, 223884, 196158, 13855, 175464, 72970, 91042, 275536,
    59508, 207482, 75570, 77975, 259183, 67425, 81001, 97670, 166918, 242513, 252322, 178047,
    224062, 278309, 278986, 201750, 152711, 285357]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [269628, 81279, 5158, 185287, 81295, 168680, 201881, 278348, 251390, 261426, 224114, 67648,
    273748, 243479, 51034, 259906, 243496, 284735, 285362, 272145, 281897, 103171, 249793, 182679,
    172225, 75694, 171640, 51213, 196444, 217272, 60556, 81648, 268164, 158076, 285387, 60591,
    266188, 285394, 215275, 204975, 218662, 22825, 285408, 14983, 126167, 210293, 276657, 231098,
    60828, 5723, 29091, 283348, 193772, 185718, 5747, 167121, 61061, 196529, 130615, 158449,
    227537, 124139, 285436, 275166, 185814, 284379, 178688, 223250, 237531, 147057, 280346, 15325,
    232560, 142302, 61288, 116393, 130731, 285451, 224566, 103738, 195288, 267637, 23100, 215339,
    138136, 268323, 195416, 213395, 124331, 61447, 6187, 244524, 39662, 275725, 51959, 147306,
    153570, 234317, 147388, 186112, 120330, 202409, 277031, 52195, 245199, 275729, 245210, 52273,
    281204, 202559, 235232, 284154, 214689, 182070, 235480, 187968, 285457, 130954, 6453, 43331,
    232268, 260896, 252655, 208790, 198640, 259705, 52520, 144665, 23173, 179095, 6744, 199327,
    121474, 127402, 243770, 6787, 252177, 255224, 259319, 23202, 78279, 255700, 275332, 175802,
    253912, 68133, 117139, 62059, 239404, 208893, 179160, 230451, 120354, 271977, 144748, 124886,
    124900, 143686, 202814, 279174, 168113, 236522, 23368, 155271, 35773, 258371, 16779, 224972,
    138746, 111592, 192069, 40355, 167577, 110667, 68308, 52752, 143781, 285481, 228228, 272338,
    276320, 162955, 202970, 62544, 226893, 91406, 52941, 198387, 282679, 198109, 234724, 95635,
    205310, 194626, 76715, 153965, 171137, 250857, 285503, 265998, 163012, 193527, 282203, 174543,
    221723, 225094, 154037, 164786, 167673, 161062, 62824, 53134, 225121, 199222, 248756, 17239,
    245461, 86923, 234880, 98045, 203222, 182785, 193344, 285508, 225206, 246077, 241937, 197137,
    267156, 198845, 46424, 164693, 253654, 182241, 236688, 268835, 285534, 281270, 83363, 74823,
    87095, 282731, 197204, 70559, 73460, 125488, 161146, 260778, 42779, 248864, 127986, 285543,
    280714, 209479, 214116, 275487, 225261, 117990, 148863, 144224, 285566, 179914, 40901, 284217,
    139453, 154321, 23728, 279828, 244693, 183594, 148993, 245775, 87126, 141754, 109378, 180141,
    166076, 285288, 92388, 98631]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [32757, 47240, 26150, 18393, 26161, 42347, 88326, 83672, 132, 45676, 63936, 7356, 36000, 41300,
    64040, 18572, 84614, 30305, 83710, 18667, 64127, 92409, 7413, 85529, 30343, 64078, 43075,
    43586, 192590, 83727, 142310, 106063, 180277, 68855, 150241, 366, 176465, 200236, 141833, 351,
    43832, 233209, 109872, 71523, 315, 53970, 135301, 131804, 161264, 54130, 210538, 73747,
    100501, 100514, 188541, 810, 166314, 64735, 96151, 76835, 69020, 244709, 64846, 273420,
    181449, 106105, 26546, 125837, 27850, 498, 161301, 79176, 161330, 100572, 108076, 1060,
    142129, 71796, 54298, 100795, 45496, 48368, 41627, 36281, 31567, 64574, 212183, 43124, 168492,
    19705, 79198, 32853, 88090, 189157, 139800, 216071, 84993, 240215, 135497, 106667, 215662,
    183678, 18726, 41610, 135291, 48184, 27707, 71143, 87345, 33581, 69132, 189182, 31625, 183685,
    55084, 211249, 239817, 37006, 163832, 44186, 106686, 183020, 106240, 112970, 215138, 136637,
    28303, 107085, 47078, 26446, 24279, 69264, 48083, 43975, 100996, 274479, 187503, 30595,
    180514, 46869, 259667, 94760, 145067, 49074, 1855, 184072, 122236, 168963, 250168, 65685,
    49240, 183346, 92579, 94825, 140678, 140235, 127108, 99814, 2472, 75200, 66558, 98955, 184514,
    114382, 161654, 232640, 243199, 114676, 44685, 96974, 97030, 67067, 13132, 31978, 72093,
    180449, 192649, 132934, 161379, 79355, 145021, 85852, 131860, 19903, 56534, 215108, 189010,
    131930, 171982, 206759, 101651, 56294, 50628, 12024, 89866, 50094, 12096, 102122, 206283,
    120027, 129025, 3286, 167998, 89939, 254654, 210657, 92972, 3328, 169664, 127776, 72483,
    76574, 92776, 189295, 108322, 28720, 243171, 21840, 3602, 181751, 11362, 4171, 132003, 90151,
    72630, 76398, 238589, 132700, 161870, 140332, 183408, 72696, 200963, 97007, 218315, 26685,
    36813, 243216, 73713, 135591, 129295, 96036, 184469, 233366, 11766, 240809, 170205, 90604,
    97162, 214505, 13209, 259055, 280984, 168669, 181863, 166889, 170579, 144193, 285579, 123348,
    275561, 91282, 157815, 123605, 272212, 237613, 104209, 104240, 45134, 112644, 249609, 39829,
    16310, 162933, 180954, 205587, 134196, 147977, 237883, 45233, 62392, 264779, 217846, 82811,
    6978, 249754, 153781, 186711, 143762, 125059, 7188, 285598, 73401, 94039, 52926, 127899,
    192241, 68434, 274415, 267701, 204379, 285609, 236605, 285630, 225175, 276515, 198120, 279284,
    253665, 269815, 148898, 179935, 262682, 87984, 18157, 144849, 259645, 193983, 284865, 159726,
    139614]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [76154, 43513, 107636, 42409, 47251, 64864, 203649, 78362, 172741, 7891, 88770, 7828, 242717,
    94646, 64369, 53990, 19666, 74395, 149155, 21505, 112254, 69572, 54380, 161289, 183779, 43059,
    203804, 64526, 106042, 26605, 106725, 156380, 83736, 183842, 44110, 198868, 24402, 71672,
    33658, 65028, 145262, 21267, 89170, 214479, 227034, 145670, 33318, 2730, 2748, 212465, 12511,
    58282, 11574, 86516, 108394, 49774, 75430, 276437, 284632, 262489, 155798, 226921, 179397,
    84468, 230681, 163640, 268549]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [41, 23924, 43512, 85504, 35368, 203647, 204515, 18850, 78362, 107669, 24527, 203649, 88729,
    242717, 85776, 64087, 327, 106206, 48305, 161289, 149155, 98749, 222007, 220474, 156692, 981,
    47904, 19306, 19854, 214884, 64526, 95997, 45829, 176999, 209886, 56226, 21505, 200745, 71221,
    20868, 18632, 183842, 69205, 74696, 30554, 29844, 47894, 26605, 9394, 55459, 180471, 1804,
    55711, 36989, 204717, 89170, 10962, 50097, 66604, 203845, 161668, 56944, 57040, 111425, 34686,
    216101, 220432, 102950, 145529, 44313, 37545, 226739, 112390, 136317, 49774, 272705, 215590,
    214665, 52296, 259336, 224860, 209151, 62766, 100049, 284294]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [107636, 47251, 203647, 214246, 42409, 18850, 204515, 47367, 41274, 70650, 203649, 47904, 68937,
    190428, 88102, 83683, 64087, 327, 88770, 172741, 41314, 36037, 42837, 8160, 7923, 149155,
    219016, 231458, 180373, 45779, 19649, 211863, 140639, 209886, 65397, 54394, 19666, 69205,
    48007, 54380, 203794, 29844, 64526, 95997, 176999, 10207, 55711, 106725, 214479, 71221, 2730,
    49736, 83736, 183842, 69572, 44110, 71672, 30554, 65028, 9911, 21267, 55459, 176827, 107838,
    89170, 206627, 194410, 10962, 50123, 65829, 197557, 89312, 169662, 56944, 114597, 187621,
    140736, 66889, 195551, 28885, 41844, 44313, 37545, 136317, 22271, 75430, 272705, 262489,
    226138, 144604, 146522, 284620, 52296, 208595, 213668, 226920, 230681, 110794, 280185, 209551,
    166182, 172525, 98556]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [76154, 41, 18330, 35368, 43512, 53775, 85504, 107636, 203649, 85776, 242717, 78362, 74395,
    161289, 240731, 23924, 53990, 24402, 48305, 203804, 30554, 95997, 21505, 214479, 981, 44110,
    183779, 19854, 108170, 21267, 89170, 125933, 50097, 200745, 2730, 2748, 12511, 220432, 44313,
    49774, 268209, 17012, 62766, 179397, 155411, 193193]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32757, 41, 47244, 43512, 53775, 18393, 35368, 26161, 85504, 27191, 23924, 41300, 204515,
    203647, 83710, 107669, 7356, 18468, 64127, 7599, 35998, 64078, 18632, 64087, 18850, 24093,
    64040, 83727, 203649, 7413, 68917, 134774, 24527, 68855, 161268, 54106, 54338, 327, 85776,
    33196, 71143, 54380, 19038, 8579, 88729, 29731, 131393, 610, 242717, 77135, 18817, 1961,
    87345, 45496, 48370, 79194, 225551, 132934, 183342, 64526, 92611, 111649, 113681, 47904,
    69272, 32853, 140103, 41627, 126699, 216071, 77084, 120805, 183861, 47894, 27869, 242439,
    44110, 192649, 48305, 189157, 69020, 64649, 92521, 29844, 8494, 214884, 107804, 108170, 24480,
    69205, 8126, 19560, 54298, 96151, 35501, 95997, 55122, 98749, 222007, 176999, 112019, 163816,
    36989, 122236, 56226, 114059, 101602, 206882, 34686, 135291, 106317, 74696, 27850, 33581, 498,
    161424, 129358, 9394, 56536, 215108, 156692, 74732, 9674, 88948, 189778, 106737, 166200,
    206524, 190594, 56339, 206293, 2517, 71221, 25334, 122146, 112301, 3602, 66815, 112322, 73713,
    2937, 102950, 41860, 12879, 41610, 47078, 77068, 36410, 19080, 19306, 100996, 161383, 240215,
    184039, 94760, 180471, 65595, 209886, 127595, 131930, 128773, 176860, 183020, 171982, 49322,
    56294, 10962, 92923, 50097, 145327, 56312, 206799, 99822, 149284, 129025, 125953, 66606,
    203853, 50770, 152321, 190838, 77569, 20729, 37777, 95211, 57044, 238239, 184405, 20868,
    11362, 90137, 2853, 114492, 12511, 99170, 3766, 215674, 220432, 13082, 44313, 3874, 93182,
    145552, 13151, 57628, 21159, 128670, 107085, 136317, 212734, 76429, 272705, 256099, 181863,
    257473, 133377, 177840, 38500, 172810, 61548, 73264, 285640, 30141, 128374, 279124, 234568,
    165812, 245245, 112685, 259336, 82811, 143742, 256849, 193925, 7227, 273074, 268534, 271743,
    76032, 234743, 248663, 98013, 33490, 213964, 253665, 243977, 264364, 285652, 92286, 163591,
    259645, 284865, 259662, 254207, 284294, 214197, 144081]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [132, 78362, 193379, 43586, 366, 53970, 93791, 30305, 47367, 71523, 233209, 35429, 26446, 84614,
    7569, 315, 1060, 31567, 100497, 183842, 19534, 127198, 76835, 36167, 36281, 220474, 30343,
    181449, 27352, 68959, 19854, 69132, 64846, 31625, 220009, 48566, 135497, 3174, 72378, 89939,
    161668, 184469, 183678, 100800, 1048, 30554, 244709, 161330, 131860, 145067, 1855, 212183,
    36947, 55711, 89082, 94825, 56785, 200745, 129179, 92972, 161654, 72630, 75361, 183408, 3784,
    135591, 112390, 31978, 237271, 97162, 168669, 116635, 249609, 251610, 6999, 209151, 62514,
    204359, 186848, 256905, 205906]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 23969, 203630, 128, 235514, 46510, 47347, 78362, 71523, 190388, 8220, 134423, 206310, 47367,
    29647, 193379, 106062, 7569, 35429, 64906, 131461, 36167, 183277, 189863, 8742, 31567, 37379,
    57520, 232929, 99271, 18614, 183842, 27352, 109120, 47931, 119927, 199983, 114139, 55062,
    199992, 142512, 129179, 11094, 37843, 150781, 72630, 75361, 42935, 58824, 285673, 281707,
    202525, 246388, 272482, 16443, 147985, 139002]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [8, 23969, 203630, 132, 235514, 47347, 19392, 71521, 190388, 8220, 206310, 30343, 7568, 193379,
    35429, 64906, 131461, 18614, 100497, 42837, 8742, 134467, 64846, 72378, 37379, 57520, 99271,
    47367, 183842, 47976, 199983, 180399, 19791, 55062, 199992, 142512, 212183, 50062, 77527,
    11094, 37843, 150781, 72630, 75361, 183408, 42935, 184469, 58824, 273592, 104170, 246388,
    251610, 124845, 139002]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [8, 203630, 132, 47347, 194, 78362, 366, 233209, 134423, 183277, 192590, 30343, 29647, 7569,
    31567, 193379, 35429, 36167, 31535, 18614, 1060, 189863, 246109, 19854, 69132, 1993, 142512,
    3174, 181449, 315, 27352, 71578, 47931, 199983, 19100, 145067, 36947, 200745, 129179, 89939,
    86242, 37843, 72630, 75361, 183408, 231597, 269019, 97162, 281707, 237619, 116635, 208536,
    234453, 249609, 6475, 246388, 272483, 147977, 147985, 243122, 209151, 139002, 62514]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32757, 47240, 68758, 18393, 132, 203647, 41300, 18468, 214246, 64040, 18790, 204515, 47367,
    41314, 18850, 70650, 30343, 35998, 64087, 180277, 100497, 64078, 181463, 24093, 18817, 68855,
    7413, 24159, 134774, 315, 24132, 203649, 33196, 29731, 36281, 150241, 71523, 24527, 100795,
    64158, 351, 366, 64526, 68997, 810, 18813, 64102, 111649, 192649, 85151, 27869, 64862, 64713,
    100572, 47904, 1048, 183861, 167928, 7568, 42837, 26446, 154518, 161301, 30554, 113681,
    214884, 216071, 47894, 212183, 183842, 135291, 199830, 24624, 64846, 29844, 126703, 132932,
    187503, 142591, 69205, 127198, 48368, 24480, 129358, 176999, 163832, 68937, 41388, 24215,
    47990, 45496, 8613, 145021, 98728, 259667, 220474, 156692, 72378, 200568, 55711, 2436, 140639,
    209886, 189778, 76195, 95005, 56226, 106240, 43243, 112968, 11105, 216101, 28303, 31978,
    66170, 83946, 48007, 106107, 161383, 219492, 87521, 268095, 95997, 160024, 131860, 9911,
    145067, 215108, 1855, 122236, 165386, 106686, 198254, 55750, 94825, 145146, 56294, 98931,
    99822, 2517, 237092, 215138, 71221, 161654, 238239, 112301, 12433, 114676, 24890, 66889,
    207050, 142719, 13082, 184469, 13132, 226775, 41860, 947, 36410, 9394, 76238, 55459, 189010,
    46013, 107838, 194410, 166192, 145604, 184300, 50034, 49322, 109990, 152241, 10962, 163896,
    12073, 254585, 206799, 120027, 129025, 65829, 190769, 66606, 92972, 50276, 28618, 98995,
    145687, 56944, 114597, 37218, 207012, 95211, 46088, 10354, 184405, 218412, 2728, 181751,
    34686, 4171, 66815, 90139, 102398, 160719, 2837, 187621, 47115, 161870, 149704, 238503,
    140736, 183408, 113140, 89726, 12533, 232704, 184558, 161912, 80193, 26685, 11630, 152365,
    86143, 44313, 131753, 112390, 242845, 237271, 21159, 136317, 22271, 277164, 25699, 273592,
    170205, 252854, 214505, 272705, 168669, 240280, 166881, 144193, 59610, 275561, 205833, 284064,
    146522, 267556, 137744, 239948, 78253, 61548, 229409, 258273, 273315, 73264, 234568, 251610,
    259336, 124845, 45233, 247281, 82811, 6978, 6999, 256849, 186711, 233174, 284196, 283880,
    204355, 277495, 76032, 271217, 192286, 256905, 179436, 282913, 274967, 98013, 40526, 276515,
    280185, 279312, 42762, 243977, 239762, 182271, 164169, 95875, 273297, 214179, 193983, 284865,
    139614, 214197, 118256, 223319, 88013]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [26150, 78334, 7356, 30305, 18667, 139718, 83672, 85529, 27187, 45676, 26217, 36000, 43124,
    83710, 84612, 41336, 176465, 83727, 327, 53970, 141833, 253804, 18572, 43586, 41274, 33928,
    83683, 43075, 233209, 244709, 64190, 19666, 135301, 172741, 69020, 92409, 100514, 69175,
    71796, 54394, 88770, 498, 64574, 183876, 161330, 166314, 181449, 300, 48184, 26546, 79198,
    41627, 54130, 71672, 195456, 45779, 167948, 65028, 31625, 46869, 240215, 211249, 47493,
    108076, 142129, 8126, 54298, 54380, 76835, 69132, 273420, 45829, 168274, 49074, 156942,
    250168, 106725, 50123, 214479, 96036, 192590, 18726, 41610, 64898, 24279, 27542, 71143, 72093,
    96151, 131804, 189157, 46852, 180514, 140483, 56534, 140145, 88137, 215662, 131930, 168963,
    49240, 171982, 206759, 101651, 56785, 96251, 12024, 89866, 206281, 89939, 114382, 238218,
    89312, 101787, 136061, 127795, 28734, 200963, 70051, 96986, 73713, 37934, 244774, 240809,
    75430, 13209, 205446, 166687, 181863, 226138, 249609, 205587, 247673, 134196, 284399, 237883,
    213668, 245350, 153781, 174415, 73401, 277857, 260573, 127899, 68434, 267701, 230681, 263208,
    279284, 110794, 253665, 18157, 98548, 42324, 284294]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [41, 53775, 43512, 85504, 23969, 78334, 23924, 7356, 190388, 206310, 64127, 68917, 26161, 18632,
    27191, 327, 88729, 64190, 27440, 83710, 225551, 235514, 69020, 253804, 85776, 233209, 183342,
    92628, 33928, 44186, 88020, 71640, 54394, 68957, 41627, 54380, 498, 134467, 35501, 106727,
    106737, 101602, 56339, 181449, 64906, 48184, 71143, 54298, 48364, 79194, 131393, 64649, 8494,
    180399, 120805, 778, 161330, 19791, 55122, 98749, 240215, 128775, 50062, 156714, 11094,
    206293, 87722, 42935, 49769, 41610, 48059, 92611, 8126, 8742, 8885, 189157, 183876, 8579,
    222007, 56536, 37971, 9674, 163816, 127595, 140197, 164876, 171982, 106785, 220491, 92923,
    50097, 149284, 168578, 50717, 50266, 152321, 84848, 92774, 77569, 21702, 57044, 20868, 46115,
    30041, 37379, 228924, 12509, 73713, 3874, 99271, 205446, 256099, 181863, 38500, 194577,
    112685, 143742, 277857, 271743, 186848, 33490, 164552, 283227, 264364, 284294]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [23880, 26150, 23969, 78334, 85504, 41292, 206310, 26217, 30305, 84612, 18667, 27191, 176465,
    41274, 253804, 53990, 108076, 176295, 125790, 139904, 233209, 163698, 33928, 83683, 64190,
    48364, 134973, 73775, 69175, 54394, 225551, 71672, 120805, 183876, 8850, 300, 7933, 54130,
    69132, 180399, 64574, 778, 161330, 31625, 19791, 46869, 211249, 212582, 47493, 181449, 41336,
    68957, 8742, 100102, 54380, 167948, 32980, 55122, 140478, 73776, 168274, 127595, 136434,
    164245, 106725, 246451, 50062, 11094, 64906, 20257, 54298, 46852, 10662, 37979, 45829, 9674,
    140197, 10887, 106785, 56812, 79863, 156714, 112069, 50097, 220402, 50123, 72439, 168578,
    50717, 94408, 78491, 238218, 72483, 84848, 93064, 37379, 12509, 37934, 42935, 223567, 93183,
    99271, 49769, 75430, 181786, 205446, 256099, 181863, 238416, 251539, 284141, 126315, 285680,
    134196, 236483, 253402, 209036, 213668, 245350, 230606, 277857, 82996, 263208, 53158, 87984,
    63658, 98548, 42324, 262334, 284294, 53718]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [41, 53775, 26150, 43512, 85504, 23924, 7356, 45676, 26161, 30305, 64127, 68917, 27191, 84614,
    327, 18632, 83727, 43586, 88729, 53970, 83710, 108076, 87345, 161268, 242717, 233209, 69020,
    244709, 85776, 225551, 64574, 100514, 19534, 8126, 79198, 41627, 498, 54130, 76835, 120805,
    36989, 181449, 71796, 48184, 71143, 54298, 131804, 131393, 161330, 55122, 98749, 240215, 3174,
    212582, 177018, 127595, 215662, 44186, 200745, 89939, 161668, 102950, 188541, 41610, 1060,
    19080, 189157, 64649, 19854, 69132, 31625, 222007, 10662, 56536, 94760, 45829, 163816, 131930,
    168963, 88948, 48737, 250168, 171982, 56785, 89866, 50097, 149284, 66558, 29898, 203853,
    92776, 142659, 57044, 20868, 11362, 72630, 228924, 73713, 42935, 3874, 145552, 11766, 128670,
    259055, 256099, 181863, 157815, 238417, 116635, 249609, 112685, 134196, 249754, 143742,
    209151, 73401, 273074, 268534, 127899, 234743, 263208, 33490, 253665, 87984, 284294]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [32757, 41, 47244, 26150, 18393, 53775, 43512, 35368, 26161, 132, 85504, 45676, 23924, 204515,
    41300, 7356, 64127, 84614, 83710, 85776, 100497, 30305, 43586, 64078, 35429, 107669, 106063,
    64032, 83727, 30343, 7413, 64087, 88729, 78362, 24093, 33196, 53970, 327, 366, 233209, 18850,
    24527, 315, 64214, 118309, 131393, 161268, 242717, 134423, 36167, 77135, 192649, 48368,
    161289, 610, 69020, 71796, 111649, 41627, 498, 76835, 71790, 47904, 96151, 45496, 48305,
    19306, 47729, 29844, 31567, 132934, 183342, 183678, 981, 26446, 19534, 69205, 69272, 87345,
    54298, 79194, 189157, 64649, 19854, 273420, 31625, 215662, 181449, 1060, 1961, 106206, 71143,
    74395, 8126, 100800, 32853, 88090, 69132, 139800, 47894, 108170, 176999, 3174, 156692, 36989,
    114059, 106317, 19705, 27850, 33581, 8613, 26605, 95997, 259667, 240215, 94760, 135497,
    101211, 112019, 74732, 3245, 36947, 131930, 243212, 89082, 168963, 101558, 183020, 21505,
    94825, 56785, 99822, 200745, 149284, 102122, 129179, 3286, 89939, 71221, 161668, 206882,
    80049, 20868, 73713, 102950, 31978, 107085, 41610, 47078, 27352, 26347, 33522, 74696, 55084,
    131860, 56536, 180471, 145067, 65595, 128139, 209886, 163816, 87630, 122236, 88948, 44230,
    89170, 183346, 171982, 140678, 166192, 206524, 101651, 10962, 125933, 50097, 206799, 112968,
    56339, 120027, 11163, 12156, 86242, 203845, 50276, 169664, 161654, 127776, 2609, 84855, 92776,
    102248, 190838, 94416, 122308, 181751, 11362, 4171, 164412, 72630, 149704, 114676, 228924,
    140332, 183408, 72696, 3766, 135591, 220432, 44313, 37545, 93182, 21159, 136317, 67262,
    170195, 97162, 214505, 13209, 170252, 168669, 272212, 248536, 61646, 104240, 30141, 214665,
    112644, 249609, 165812, 112685, 75915, 16443, 259336, 217714, 147977, 224860, 147985, 82811,
    143742, 259427, 202913, 209151, 270812, 118960, 73401, 62514, 243840, 62569, 268534, 17012,
    267701, 62766, 100048, 225175, 33490, 83194, 253665, 92286, 285708, 193193, 144849, 259645,
    284294, 214197, 149089, 139697]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [76152, 18330, 63854, 83672, 107636, 92409, 68855, 92468, 65685, 18667, 246109, 183779, 30554,
    43124, 64735, 109872, 100795, 131804, 86008, 112887, 49240, 12096, 184469, 133862, 94979,
    268209, 90604, 75630, 157815, 94039, 148245, 193983, 159726]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [27187, 203647, 35998, 193379, 68917, 18632, 29647, 19038, 183277, 92468, 64526, 7599, 7569,
    47931, 93795, 120805, 183861, 86008, 48566, 242439, 100996, 54380, 246109, 31535, 161330,
    1993, 98749, 192590, 154496, 135291, 28042, 92611, 68959, 127198, 225537, 27869, 200381, 9394,
    163785, 28153, 56226, 50034, 249149, 49485, 114310, 172883, 129025, 152321, 37843, 112301,
    34686, 75361, 12511, 13082, 3874, 11766, 128670, 99923, 238417, 234497, 208716, 45172, 245245,
    193925, 273274, 243122, 148245, 86905, 32533, 248663, 259662]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [18330, 83672, 203647, 27187, 68855, 68917, 71523, 64574, 18572, 200236, 19038, 203649, 7599,
    7569, 131804, 183861, 64526, 65685, 18632, 47931, 36281, 98749, 1855, 212183, 13082, 184469,
    108076, 135291, 43975, 100996, 225551, 30554, 31535, 216071, 9394, 56226, 50034, 56294,
    172883, 129025, 75361, 3874, 11766, 256099, 157815, 238417, 174302, 193983]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [76152, 18330, 63854, 83672, 18747, 18632, 68917, 64165, 19038, 92468, 8579, 65685, 225537,
    246109, 183779, 86008, 43124, 64603, 64735, 68959, 131804, 31351, 65029, 65498, 200381,
    112887, 3874, 11766, 133862, 94979, 97133, 75630, 148245, 246289]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,7,7) (0,1,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,5,5) (0,1,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,7,5) (0,1,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,5,7) (0,1,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,3,3) (0,1,1) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,3,3) (0,1,1) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,1,1) (0,1,1) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,3,1) (0,1,1) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,1,3) (0,1,1) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,1,1) (0,1,1) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,7,3) (0,1,1) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,5,1) (0,1,1) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,7,1) (0,1,1) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,5,3) (0,1,1) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,3,1) (0,1,1) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,3,7) (0,1,1) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,1,5) (0,1,1) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,3,5) (0,1,1) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,1,7) (0,1,1) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,1,3) (0,1,1) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (2,1,4) (2,1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-1,-1) (0,1,1) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-3,-3) (0,1,1) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-1,-3) (0,1,1) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-3,-1) (0,1,1) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,-1,-1) (0,1,1) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-5,-5) (0,1,1) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-7,-7) (0,1,1) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-5,-7) (0,1,1) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-7,-5) (0,1,1) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,-3,-3) (0,1,1) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-1,-5) (0,1,1) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-3,-7) (0,1,1) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-1,-7) (0,1,1) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-3,-5) (0,1,1) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,-1,-3) (0,1,1) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-5,-1) (0,1,1) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-7,-3) (0,1,1) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-5,-3) (0,1,1) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-7,-1) (0,1,1) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,-3,-1) (0,1,1) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (2,1,4) (2,-1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,7,-1) (0,1,1) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,5,-3) (0,1,1) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,7,-3) (0,1,1) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,5,-1) (0,1,1) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,3,-1) (0,1,1) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,3,-5) (0,1,1) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,1,-7) (0,1,1) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,3,-7) (0,1,1) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,1,-5) (0,1,1) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,1,-3) (0,1,1) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,7,-5) (0,1,1) R04.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,5,-7) (0,1,1) R04.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,7,-7) (0,1,1) R04.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,5,-5) (0,1,1) R04.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,3,-3) (0,1,1) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,3,-1) (0,1,1) R04.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,1,-3) (0,1,1) R04.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,3,-3) (0,1,1) R04.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,1,-1) (0,1,1) R04.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,1,-1) (0,1,1) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (2,1,4) (2,1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-1,7) (0,1,1) R04.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-3,5) (0,1,1) R04.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-1,5) (0,1,1) R04.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-3,7) (0,1,1) R04.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,-1,3) (0,1,1) R04.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-5,3) (0,1,1) R04.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-7,1) (0,1,1) R04.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-5,1) (0,1,1) R04.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-7,3) (0,1,1) R04.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,-3,1) (0,1,1) R04.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-1,3) (0,1,1) R04.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-3,1) (0,1,1) R04.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-1,1) (0,1,1) R04.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-3,3) (0,1,1) R04.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,-1,1) (0,1,1) R04.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-5,7) (0,1,1) R04.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-7,5) (0,1,1) R04.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-5,5) (0,1,1) R04.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (2,1,4) (8,-7,7) (0,1,1) R04.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (2,1,4) (4,-3,3) (0,1,1) R04.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (2,1,4) (2,-1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,0,0) (0,1,1) R04.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (2,1,4) (1,0,0) (0,1,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo5.R04.PosX

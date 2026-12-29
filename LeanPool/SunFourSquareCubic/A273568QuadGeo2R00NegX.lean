/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R00Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R00.NegX
/-- Packed bitset 0 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask0 : Nat := sunMask% [
  "7ff93f3ff1ff3ff3333ff5113ff111bff9bd3ffff1fff37fffffff7ff19dfff55fffffffbff9993ff1193f",
  "f111bff191bff3113ffff1fff3735ff1ff7ff3f35ff5f15ff1535ff1755ffffffff3ffffffd95ff1d77ff1",
  "5f5ff1d3dfffdddff9d95ff9d1dff9f97ff1517ff3f3fff1f53ff3ff7ff333fff5d5fff55f3ff1353ffff1",
  "fffbbg10/99dffffffbff193bff9993ff111fff9bfbff1117ff3333ff3f15ff33f1ff1ff3ff37ffffdff1f",
  "f13ffff13f1ffffffff33f9fffbfdff3bf1ff53f1fffbfdfffff5fff7ffff9bf9fffbf3ff1ff1ff3ff5ff1",
  "f11ff1ff3ff3f3fff5f13ff1f15ff1f59ffffffff3ff9ffff9ffffff1ff1g14/1ff5f11ff1f19ff9fd3ff1",
  "f13ff3ff5ff1ff5ff5ff3ffbff1ff5ff1ff1ff1fffff1ffffffff3ff9fffff5ff7ff1ff1ff3ff1ff9ff9ff",
  "5ff5ff1ff1fffff1ff3ff1ff1fffffdfffb99fffffbfffbfdfffff9fff99dffffd9ffffbffffbf9fff9fdf",
  "ffbddfffff9fffff9fff999fff9d9fff99ffffffbfff99bfffff5ff1331fffff7ff7779ff5139ff1137ff5",
  "771ffff3ffffff9fff9bffffff1ff11f9ff99bdff99f1ff1131ff1139ff1937ff55f9ffbfb7ff1f11ff1ff",
  "3ff3333ff733g21/73fdfffdd5fff95ffffff1ff1b39ff99f1ff1311ff1d1bff13bbff1111ff3f15ff1319",
  "ff3ff7ff77f9ffd9d1ff9313ff135g12/bfffbb5ff5d51ff91ffff1939ff9991ff3153ff111bff3333ff11",
  "11ff3f1dff9b99ff9ff3ff3331ff5113ff1115ff5753ffff3fff33fdfffdd5fff95ffffffdff99b9ff999f",
  "fffff5ff5559ff111fff1131ffff1fff77ffff7ffbffb7fbff77fbffb7ffff77g10/b7fbffffffff3ffbff",
  "3fffff3g11/b7fbff37ffff37fbff3ffffffff5ff1311ff1ff3ff3331ff711fff11f9ff1351ffff1fff77f",
  "9fff995ff3d51ff11fffffff9ff99f9ff1111ff511dff5573ff1131ff3f15fff311g11/5fff911fff911ff",
  "f359ffff9ffff7f9fffd95fff951fffffffff939fffb9ffffff1fff11ffff373fff111ffff1dff9b9fffff",
  "fbffbbbdffddddfff999ff9bg10/bbf9fff99dffddf9ff9ffbff9dbbffb99dffdddbfffbb9ffd99bff99dd",
  "ffffdg108/dff9b93ff3ff3fff331ff5951ff1113ff3ff1ffff1fffbbfffffff5ff395fff11f3ff7b39ffb",
  "991ff11f1ff5199ff531bff9995ff7f55ff1371ff1ff3ff3335ff5771ff13b1ff1371ffff3fff3ff9fffbf",
  "5ff1b71ff53f1ff3f3fff9bb9fffbb1ff1f39ff13b7ff1b31ff3fbg108/dffdfd5ff7ff7ff7ffdffdddfff",
  "fff7ff777fffffffff77fdfffdd5ff5f55ffd5f5ff5d7g12/dffff5dffff57ff5555ff7f55fff755fffff7",
  "fff775fff5d5fff555fff75dffffdffffffdffffd7fffd57fff7fdfffdfdfffdd7fff557fff5fffff777ff",
  "f57fffff55ff5335ff5ff3ff3333fff331ff1113ff1355ffff9fff3bfdfffdddff1951ff91ffff1939ff99",
  "95ff5551ff9119ff111fff3111ff3f17ff9f11ff9fffffb731ffd533ffb735ff9751ffffbfffb7f9fffd97",
  "ffbf75fff5f1fffd39ffbd95ffd551ff959bff9513ff9515ffbf15ffd753ffbff3ffbf3dffd99g12/1ffff",
  "1fffb3f9fff99fff9959fff9f1ff9939ff9f99ff9f11ffd519ff9193ff913ffffff"]

/-- Packed bitset 1 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask1 : Nat := sunMask% [
  "2f262f2f2662g12/2266fa222622ffffffafaeab63a62aafafbb32262f33b7332f262a2627f2262f226766",
  "ef6a7f32f62ef60f060c00f4f0ffffff022400002408119511ffffff0a04006185f81f979110f480f2a632",
  "20440a1195f92f2e2289ac8f73bfb3052cf44f0604c88ccffffffff00f002226fa555fd5ffffff12850061",
  "f40800c491140422aaeeaaf22e2f111ff1262fa241840f623f36fd9dfdff3f15191559ffffff11f5111135",
  "19f91511g12/719519139791331511b3bf333115191f15f1f73733f555ff733f33ffffff3ff7371157f1ff",
  "ffff915731115f39117739ffffff13f73175d7391fd7b1ffffff33f7333157393377f3377f33f1573ff3ff",
  "371d5ff78fbe8e0a2442ffffff0224f0022408862400ffffff0a240067a40842f4d11f240f23a622a22ff8",
  "46e5f42f262603240fffffff0f2cf48f9e9c049c54ffffff45f4740414190f54f4ffffff26363e75941835",
  "f59134141066b632241f981435f0aefeba05763f667f32243cfcff2626f3377ffffffff22623f2262af2f6",
  "22fffffff22662f3a66af2f6b7f22626faaeafff362af227f2f62623f3af2ff66f77ffffff2f0f16210fc6",
  "ffffff2f040221162a210403ffffff236622718f0a218c93310402f3a62221040afd57ff2f262221042f6b",
  "2f3225fcf62f0604a10e40ffffff200f08ffffff210c20g12/618408319791380420ffffff20040820f7f0",
  "2e26223115ff622f32644ef4af2637802451ffffff00041144445d800411ffffff02451f6fa63bf0849110",
  "0411a2a633ff1499ffffff66f6ff01049feaaffb444cff2ff62666ef66ffffffeeeeee33262a222622ffff",
  "ff2f262263a6faffffff32262f22a62f2fa66affffff26262223ff2f622f326f7efeaf8e8cf00440ffffff",
  "200c0000f40866e6f6ffffff42040f618608ffffff988c8822a6222004084445f4ffffff018c1f622ff2cc",
  "8cfc8f2f570006c3ffffff40044300144b000443ffffff46544f65c44f2084d390044322e6632084fb0045",
  "f326366301044ff26f73040cf78f8fff8acde9ffffffaaffaf8a8d9c8aafa8ffffff8a8d8fef8d888b8d99",
  "9a8d8caaafbfaa8d888a8df9feafaa8b8dafeaaffa8e8dfc5fff4f1fff4fffffffdfffcf99ff8f11ff0fff",
  "ffff13ff2ff1ff2f17ff9f11ff2fbfffef31ff8f15ffff3fff2f33ff2f7fffbf9dg112/2f2ff66e6f66fff",
  "fff2aff33f22f3a6e6ff6ffffff222f2273bffb22afb3322f2322afb2222f2b22fff2eeefee232f7f622f3",
  "2f62ff65f56541f1f44ffffff32262f32262f544f44ffffff120644ffffff119595f00504f6a63g13/b6f6",
  "3611040ff2af36140cf49f1e2cg12/140c80942c0f140e02ffffff161d0075af18148d91160f403eae3274",
  "0c48148df0ffffff9d8c8f7e2f329f8cfcffffff151f51ffffff8c8f88040f1f140f00ffffff060f01ed8f",
  "8f148f91350f0027af22250f88ffffff262f220d0f0f662f32848ff5af8f8ce88ec8ffffffa88c88b88d88",
  "f88c88g12/e98f8aff8f99fcccccfaaeaae88c88eeeffeaeaeaaa9fc8feaafbaac8cfc2f86ff080fefffff",
  "ff48442f39153ffff53g13/69f42f8884bf182c2f2af6afa8f42f0a05ff2f2f2f0d042fea6f3f0c0cffcf4",
  "744a10464ffffffc50402810508g12/830400ffffff898cd9f985f0ffffffe1240881f5f0a7f663890c4fe",
  "36f32850cf4"]

/-- Packed bitset 2 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask2 : Nat := sunMask% [
  "2f262f2f2662g12/2226fa222622ffffffafaeab63a62aafafbb32262f33b7332f262a2227f2262f226766",
  "6f623f32f62ef60f060400f4f0ffffff000400000408111511ffffff0204006185f81f959110f400f2a632",
  "20040a1115f12f2622898c8f733f33050cf40f0604888ccffffffff00f002226fa555f55ffffff12050061",
  "f408008491100422aaaeaaf2262f111ff1262f2201040f623f32fd9dfdff1715111551ffffff11f5111115",
  "19f11511g12/71951911959111151133bf333115191f15f1f73733f555ff733f33ffffff3f77371157f1ff",
  "ffff115731115f39115731ffffff13f73171d7391fd7b1ffffff33f7333157393377f3377f33f1573ff3ff",
  "33155ff78fbe8e022442ffffff0224f0022408022400ffffff02240063a40802f4911f240f23a622222ff8",
  "4665f42f262203240fffffff0f2cf48f9e9c041450ffffff45f4740414190f14f0ffffff26363275941815",
  "f59114141026b632241f181415f0aebeba05143f663f32041cf4ff2626f3377ffffffff22623f2262af2f6",
  "22fffffff22622f3a62af2f6b3f22622faaeafff362af227f2f62623f32f2ff66f77ffffff2f0f16210f42",
  "ffffff2f040221142a210403ffffff232622718f0a218493310402f3a62221040af555ff27262221042f63",
  "2f3225fcf62f0604210440ffffff200f00ffffff210420g12/618408319591300420ffffff20040820f5f0",
  "2626223115ff622f32644cf42f2637000451ffffff00041144445d000411ffffff02051f6fa63bf0849110",
  "041122a633ff1419ffffff66f6f701041feaaffb444cff2ff626666f66ffffffeeeeee33262a222622ffff",
  "ff2f262263a6faffffff32262f22a62f2f262affffff26262223ff2f622f326f7ef68f8e8cf00440ffffff",
  "00040000f4086666f6ffffff02040f618408ffffff988c8822a6222004084445f4ffffff01041f622ff28c",
  "8cfc0f0f57000443ffffff00044300144b000443ffffff46544f65c44f0084d310044322a6632004fb0005",
  "f326366301044ff22f73040cf78f8fff8a8dc9ffffffaaffaf8a8d988a8fa8ffffff8a8d8fef8d888b8d99",
  "9a8d88aaafbfaa8d888a8df9feafaa8b8dafeaaffa8e8dfc5fff4f1fff4fffffffdfffcf99ff8f11ff0fff",
  "ffff13ff2ff1ff2f11ff9f11ff2fbfffaf31ff0f11ffff37ff2f33ff2f7fff3f9dg112/2f2ff6666f66fff",
  "fff22ff33f22f3a666ff6ffffff222f2273bffb22afb3322f2322af32222f2b22fff2eeefee232f3f622f3",
  "2f62ff65f56541f1f44ffffff32262f32262f544f44ffffff120404ffffff119595f00504f2a63g13/36f6",
  "3611040ff22f36140cf41f1e04g12/140c00140c0f140c02ffffff161d00758f18148d91140f0036ae3234",
  "0c08140df0ffffff9d8c8f762f329f8cfcffffff151f51ffffff8c8f88040f1f140f00ffffff060f01ed8f",
  "8f148f91150f0027af22250f08ffffff262f22050f0f662f32040ff5af8f8ca88cc8ffffffa88c88b88d88",
  "f88c88g12/e98f8aff8f99fcccccfaaeaaa88c88eeeffeaeaeaaa9fc8feaafbaac8cfc0f06ff080f6fffff",
  "ff08042f19153ffff53g13/69f42f0884bf18042f2af62f28f42f0805ff2f2f2f09042f6a2f3f0c0cffcf4",
  "744810440ffffff810402810508g12/830400ffffff898c99f105f0ffffffa1040881f5f0a7f62381040fe",
  "32f32850cf4"]

/-- Packed bitset 3 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask3 : Nat := sunMask% [
  "g24/ef7fffafbfag13/efffefefbfffbfbfffbfffbfafbfafaf3fffafffafff7fefef7fbfffffff8ffffcg",
  "13/2fffcc0fff891fff1g11/0f9fff8dffffb90fff1fefff3acffffbffff9bffffbf9fffffffff3affff4e",
  "ffffeg18/effffag17/eeffffaffffffbffffbaffffag11/bbg11/eg30/1fffd71ffb9ffffb3g13/9ffb9f",
  "bfffbbbfff9fffff77fffbffffffff7ffb3f5g16/7ffff7g18/71fffbfffffbfffffff3fff7fdfffbfffff",
  "bg12/35ffff3ffff3bffffbf1fffffffff73fffffffff9g14/afffdffffc9febfebfffffffafff9ffbfb9f",
  "afffbffbfffffbfaffabffffffffdffffaffbbfafffffffffbfff9fff9dg13/5fffdffffff1ffffdg13/db",
  "f99fdfffbbdbff9ffffff353f9f3f3ff9bffffbf57fbf7f7fbb373fffff7fa6g13/abfffffffeaf2ffa2ff",
  "fffff77ff6fbbfebfffffff2fffffebfafffbfafff3ffff63fafffffffff7ff7ffffff6g22/e63ffbf33bf",
  "b3fffffffbfff2fbbffafbfffbffbff3f7bfb6f3bfbfffffff7fbff3fbffbf6fbfb627fff6g20/3fefffff",
  "ff27ffa6g14/bfbfffbfff3ebff7ffffff263fbf3ffff62f3fa6f77fff6f3fff767ff6ff7fbg14/5ffdf75",
  "7fffd1bfbffffffff3ffffffbfbff9ffffdfbffff7bfbg20/bbfbfffffff577fff2fffag19/737fbb22bfa",
  "ag11/aebbffaffffff32bfff26bfafafffefffffff267faaf7ffef6f7fff6f7ffeffffacg13/3bg10/6fff",
  "6fffffffbfffffdfff8fffffff9bff9feffaaf0ffeffffff4fffffff1bfffffbff2fcbffcdfffd7g18/50f",
  "fcb64g11/6ffffedffcfffffffd4fff766ffe373ffff6ffff366ffe7f3fffffffff7g31/aff9cfabfa8fff",
  "ffffaffffffbf88fbbffbfabffdfebfbffabfafffbff9febffaffffffffbffefebffc5fffdg17/dff9ff9f",
  "f3ffbffffffff3fffff9ffbfffffff1fffffbfffff31ff9f3fffff3ffffffbffbf7fffbf9dg112/7f7g16/",
  "afffff2ffba6efff6ffffffff7ff3fffffffbbffbf2bffb67bff6eebfff6ffff3eeffeeffffff6f3ff2f73",
  "ff65f7fd4g13/37fef737fff5cffe4g11/4ffffffd9bffff1bff5f6bg15/b6fff6f1bfdfffbff6367ff6ff",
  "7faeg13/47fccfffffff6ffa2fffffff67ff6fffffffefffff6fff1feffbfff7fcffffff0fffffffdff9ff",
  "f7ff3g30/5f7f9f16bfa0fffffff67ff9edbf8fdcfffff5fff127bfa2g12/2e3ff6ffffffefbfbaf4bg28/",
  "9fffdf8bfe9g12/edffeefffffbg10/eee8ffefeffffeaebfeaf9ffefefbffabdbffdg22/ef7fffbg19/ef",
  "ffafefbfff5fffff2fffafafffaf2fffff3fffbfffbfbfffffff4fffffdf7fd5g13/53fdfd17f99g17/1ff",
  "fffff9bffff9bff9fffffff57fffffffffb7fff3fd7fdfff7fb3b73ff7"]

/-- Packed bitset 4 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask4 : Nat := sunMask% [
  "g127/effffcg24/dffffdg17/bcg17/dg40/eg22/eg18/affffeg149/7g41/7fdg23/dg17/dg44/cg41/ef",
  "feg34/dfff9dg13/dg29/dffdffdfffbg12/7d3f9g14/d7fffffffff7fbfffffffa6g22/eg38/ebfafffbf",
  "ag31/7g23/7fffbg39/bfbg31/2g25/7feg50/eg29/efff6ffffbg21/7g28/9g12/bfbg21/bfbg182/dfff",
  "fffffbg21/bg11/bfffdfffd7g18/5bffdg20/dg11/dfff76efffb7g143/5fffdg17/dffbff9g20/dg22/b",
  "9ff9g17/bfffffffbg113/7g24/bffbg18/3fffffffbbffbffffff6fbff6febg29/bff65ffffcg14/7fff7",
  "f7g20/4ffffffdfbg35/bfffffffffbffff6ffffag15/7g26/7g17/5feffbfff7fcg14/dff9g37/5f7g20/",
  "deg12/dfff77ffff7g31/eg29/bg26/eg17/eefag20/eg35/eg33/bg13/afffffbg15/bfbg35/dfdf7f9g1",
  "8/1fffffff9bffffdg11/d7g27/bfbff7"]

/-- Packed bitset 5 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask5 : Nat := sunMask% [
  "g132/cffffffbg17/dffffdfffffd1fff5fefff7g19/dg15/dg60/bfffffag154/7g19/bg23/dg23/5g53/",
  "effffffffcdfeffeg35/eg23/eg17/9dg13/5g29/dffdffdfffbfdfffdffffff3fffbg14/5g10/77ffffff",
  "fff7g13/afffffffffbfffffbg25/3fffffeg95/bfffbfffff3ffffb7g30/a7fff7g34/eg30/7g41/7g286",
  "/bg20/dg20/d7g18/daffcbeeg17/dffdg12/7fefff37g18/7g41/effddfaffebg16/cffbfffbfffffdfef",
  "ffffaffeg26/efffdg241/effffeeg23/bfffff3ffff7ffff7eeg29/7fff7fffffdg19/bg28/d9g35/dg10",
  "/beffffffffbg14/5ffddg11/bg25/7fff1ffffbg20/dff9g37/dfffdffeg16/efffdfddfffff7fff5g37/",
  "7g29/bfffdfeffeg14/dffeg17/efe8ffeg14/dffeg12/dg22/eg29/eg17/eg56/dffdffbff9g26/9fffff",
  "9fff9fffffff5g17/dffdfffffffb7ffff"]

/-- Packed bitset 6 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask6 : Nat := sunMask% [
  "g126/eeg22/bff5fffdf5ffdff7fffffffffbf7ffbff4ffdffdffaffffffdg16/cffffffffddg31/9ffde9",
  "ffffffdff7dfffffffaffeebg12/affffbffffdg12/dffffffffbdffffffff5ff5f5g27/5ff7f9fb3fffff",
  "fbfffbfff5fff3f3ff3ff3fb3ff5g18/7fffffffbffffffffd7f7g21/7f7fff7ffffffb3fffffffff7b7ff",
  "ffffff77f3fffffbg17/7ffbefffabceg34/d9dfffcdffbffdg22/dffffbfbg27/bdddg11/7g24/7df5dg1",
  "3/7fb7ff7f1f9fff75f5ffffbfff7fffffffff7f3ffdg224/eeefffffffeeefeg63/e7f7g13/eeff7bf3ff",
  "ff9bddbg30/1fff9ffffffff9bf9fffffffbfbfbbfffddg15/bfbg123/affffdbddffffffffcedg23/59ff",
  "deg16/aefafffe5cfff6g22/ebfffdf3fffffeeg32/dff5fffdf5g14/eaf6f3ff84ffdf55f3fe37fffdg10",
  "/ee8g111/5fffffffffdfffffffdfffdg19/1fffbfffffff7g17/3fff9f3fffff7fffffffffbg121/7f3g1",
  "5/7g27/b3ffffff7bbff3ffffff7fbff7ffbfff7ffffbg20/bff75f56ffffbfffffffff7fe6g20/bffff5f",
  "fffff5f95f7g24/bff7ffff1fffffffffbf0ff7ff3eg14/5fecf5g18/3ffff77fefff5ffdf3ffffff3eaeb",
  "fff4ccf3f8df9fffffffdff8g55/7ffff7efeffffddff7ffffff6feff77f4fffffffffefeg15/eecg10/ee",
  "effffffffeeeeeg25/eg18/eeeefffaeafefefffbeffbg21/c7ffffafefffffffffc6eg33/b7g11/eaffff",
  "eafff27g10/2fbfffffffff4g10/9bcfdffffffeff4dg22/df1ffffffd99ddg15/74df8ff5f1affff3g12/",
  "bffff7"]

/-- Packed bitset 7 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask7 : Nat := sunMask% [
  "g127/eg25/7fffdffffdff7g14/bffffffffdfffffffffdg16/eg46/bg36/affffbg72/7ffff7g18/3ffff",
  "3ffffb3g21/7g17/7g36/bg21/7g79/dfffffdg97/7dffdg19/7f3f9fff7fffffffbfff7fffffffff7fbg2",
  "37/efefeg63/e7f7g13/eeff7g55/9ff9g17/dg15/bfbg140/cfdg23/5fffdg26/cfffeg22/ebfffdg44/d",
  "fffdg24/bfffff7dfffe3g129/5g21/dg31/7g17/3fff9f3fffff7fffffffffbg121/7g17/7g28/3ffffff",
  "7bbff3g14/bfff7ffffbg20/bff75ff6g14/7fe6g25/5ffffff5fb5f7g27/7ffff3fffffffffbfaff7g20/",
  "eeg28/efffdffdg16/6fcfffeg10/dff9g60/7efeffffffff7g24/efeg15/eeeg22/eeeeg53/bfffefffbe",
  "ffbg39/e6eg33/b7g18/efffag11/ag11/eg21/eff4dg24/1fffffff9bddg15/7fffeffdf5affff3g12/bf",
  "fff7"]

/-- Packed bitset 8 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask8 : Nat := sunMask% [
  "g159/7fffff7g14/bg35/dg53/dg29/bffffbg17/dg18/5g35/7ffff7g14/7fff3f3ff3ff3ff3g285/7g22",
  "/3fbfff7ff5g23/dg326/3g53/bfbg33/bg125/bg16/dg60/7g23/bfffdf3g48/7g22/bfffdf7fffff37ff",
  "fdg12/bg111/5g17/dg35/7g17/3fffbfbg137/7f3g15/7g35/7bbg17/bfff7ffffbg20/bfff5g17/7ff7g",
  "32/5fb5f7g27/7g14/bfbg21/dg35/dffdg16/7fffbg84/dfff7g12/7g109/bfbfffffffbfffbg75/bg23/",
  "bg11/bg71/bg21/9ffff9bffffbg12/bfffff"]

/-- Packed bitset 9 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask9 : Nat := sunMask% [
  "g126/eeg29/df5ffdff7fffffffffbf7ffbg11/bg23/eg65/effeeg13/bffffbg36/7ffff5g27/5ff7ffff",
  "7ffffffbg22/3g21/7g17/7g29/7g17/7g41/eg47/cdfffffdg72/7g24/7df7dg13/7fb7ff7f3fbg11/bff",
  "f7fffffffff7f7g238/effeg64/7f7g13/eeff7g55/9ff9fffffffbfbfbbffffdg15/bg142/dfdg45/bffb",
  "g33/bfffdg65/eaffffff9g11/3g129/5g21/dg31/7g17/3fff9fffffff7g131/7g17/7g35/7bbff3fffff",
  "f7fbfffffbg29/bff75ff6g14/7ff6g32/5f95f7g27/7ffff1fffffffffbf0ff7g18/7ffeg26/7fefff5ff",
  "dffffffff7eeebfffcg16/dffdg61/efeffffddff7ffffff6feff77f5g27/eecg22/efeeg44/efeefffffa",
  "fffffffbfffbg40/6g34/b7g11/eefffffeg15/2g11/4g21/eff4dg33/bg27/bffffbg12/bfffff"]

/-- Packed bitset 10 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask10 : Nat := sunMask% [
  "g263/bg36/bffffbg36/5g35/7ffff7g14/7fff3f3ff3ff3ff3g128/bg52/bg30/bfbg93/3fbffffff5g23",
  "/dg303/7f7g20/3g53/bg35/bfbg123/bg16/dg25/5g58/bfffdf3g42/5g28/bfffdf7fffff77g16/bg111",
  "/7g17/dg35/7g17/3fffbf3g15/bg121/7f3g15/7g28/3ffffff7bbg17/bfff7ffffbg20/bff7dg46/5fff",
  "fff5fb5f7g24/bff7g14/bfbff7ff7g15/dg35/dffdg16/7g16/dg63/7g11/7g124/bg87/bg23/bg11/bfb",
  "g60/1ffffffffbg17/7fff9ffff5bffff3g12/bffff7"]

/-- Packed bitset 11 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask11 : Nat := sunMask% [
  "g111/7bg13/e6e6ff8fadffbbbg12/5ffededffdfbfbff3fffffeb6bfb9f5bg13/adafbfffffff97g23/6f",
  "fe7fff6g19/bg12/b7f7f7aefeeeg19/7g124/3ff7bg19/3fffbffffffbfffffffff7fffdffffdfffbbfff",
  "ffffff7bf39ffbg27/7fffffffeg14/7fff7ff6fcfffefeg12/5ffefdfffffdfff7fffffefeffe6ffdg14/",
  "efeg13/9fff9g14/dfff51g24/dffdfffffff7f7ff7ffffff3f3fbg14/d7fffffffff7f3g219/eff7ceg28",
  "/eg27/7fffffffffeff4fcg25/66ff6bg23/df7dffbfbg22/9fd9f3ffff3bfbfb3fffd9g13/bfbfbffffff",
  "fff7g130/dfdg23/5g16/bfffffbfbffff7bg27/bfffdg18/67fe75f3fffeeag16/dfffffbbffbf73ff76e",
  "eff379bg15/e7g40/dffffffeffeeg16/dfffffdffffffffeffffffffeeg24/dffffc5fffdg17/df9fff9f",
  "bbg17/dffffdfff9f73g10/39ff9g17/bfffffff9g113/7g17/6efff7ff6fbfeeeffeg11/3fffffffbbffb",
  "f3fff37fbfb7fbbg28/6aff65ff6feg12/7e66ff7f26fffeeffefffffffff7f4ffffffddbdg32/bd2g10/e",
  "2ff4ffffaeg13/4ecc4dfecfffeeeeafffffffffdf0fdefdfdffd9bf7fff37eeebffcecceg13/dff9g44/e",
  "effeg11/5efefdffdffdff77fff6feff66d6ffcg12/ed6fdffffffffeeg22/cfcecfffd9ffefeeeg13/dff",
  "dg14/efeeee8fc8cg12/bdff9g12/dg20/64efff37g28/bfffff3ffffff6effffeeg15/6g11/3g21/e7f4d",
  "f8f279g25/d9bddffbb7fbffffffed64g14/ed6fdfffffffa7fffe"]

/-- Packed bitset 12 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask12 : Nat := sunMask% [
  "g132/dg23/edffffdffffff7fffffeg22/edg82/effffeg193/dg23/dg30/7g31/dg23/dfffffdg14/eg53",
  "/dg32/dg19/7g18/d7fffffffff7f7g253/eg37/eg30/67ff7g55/dffdf7ffff7g38/7g130/dg107/6ffff",
  "dfffffeeg33/7fefff77dg17/7g47/effeeg16/dfffffdffffffffeffffffffeg30/eg234/6eg10/effffe",
  "g11/7g18/7ffff7g31/6fff6fffffeg48/ddg35/dg11/efffefffffeg13/5ffdeg11/eg11/6g13/7fff7g1",
  "0/deg13/dffdg152/effeeg13/dg20/eeecffeeg13/dg86/eg56/7ffdfffffdg26/dffdg32/d7fdfffffff",
  "f7ffff"]

/-- Packed bitset 13 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask13 : Nat := sunMask% [
  "g126/eeffffdffdg21/dffffdg14/7g60/e7fff7g38/effeeg214/7g34/7g31/cg23/dfffffdg14/eg57/7",
  "g28/dg19/7g18/dg10/7f7g322/e6ff7g26/7dg27/dffdg16/dg159/dfdg53/7g32/dg23/df7g39/6effff",
  "7g143/7g71/7g143/7g17/7ffff7ff7g39/7g40/7dg20/effffeg27/dffdg46/eg22/cfcf7dffdg21/dffd",
  "fdffdffffffff7efefffcfcg15/dffdg61/efeffffdg10/6feff77dg17/deg10/eeg22/cfceg26/dg17/ef",
  "eeffcfcg15/dg37/4ffff7g42/eeffffeg16/eg11/7g21/eff4dfef67dg26/dfdg50/"]

/-- Packed bitset 14 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask14 : Nat := sunMask% [
  "g132/dg23/edffffdg75/eg43/efffeeg198/dg49/7g31/dg23/dfffffdg14/eg57/7dg27/dg19/7g29/7f",
  "7g219/efffeg29/eg68/e7ff7g24/dg30/dffdg176/dg112/dfffffeeg35/efffffdg16/eg41/dffffffef",
  "ffeg16/dfffffdg43/dffffeg216/7g18/efff7ffffffeg35/7ffff7g31/efff7g19/eg34/ddg47/efffef",
  "fffeg14/cffc6dffffffeffeeg13/dffdfdfffdfffffff7efffffcfffeg16/dg140/cffeeffffdffeffeeg",
  "13/dffdg17/eeecg20/dg83/eg145/"]

/-- Packed bitset 15 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask15 : Nat := sunMask% [
  "g127/effffcg24/dffffdg17/b9g17/dg38/eg43/afffeeg202/bg11/bg65/cg18/dg10/dg14/eg57/7g25",
  "/dffdg19/7f3fbg14/d7fffffffff7f3g322/e7ff7bg25/7g28/9ff9fffffffbfbfbbg20/bfbg140/dg50/",
  "bg33/bfffdg23/5f3g22/dg16/6effff7fbg141/5g21/dfffff9g20/dg22/39ff9g17/bfffffffbg113/7g",
  "17/7ffff7ffffbg18/3fffffffbbffbffffff7fbff7fbbg29/bff75g17/7fffff7f3g20/4ffffffdfbg35/",
  "3g11/7ff6g19/cfff5g23/7g11/bfffffffeffbfffffcg14/dff9g60/5effffffdg10/6ffff67f7g28/eg7",
  "4/eefaffeg53/efffbg29/bg13/efffffeg53/dfdf3f9g26/9bfdg14/d7g27/bfffff"]

/-- Packed bitset 16 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask16 : Nat := sunMask% [
  "bfffbfafaeeag12/efeefeg15/efbefefffafafbbg24/afafbaffefeg10/eg20/bafcffcffcg17/cfffdfd",
  "ff9g17/bbffffbffdfffffffffdfdg11/cffffefefefeeeg15/eefeg14/effaeffeffafeg17/efefffffff",
  "bfeffaffefeg15/bffddfbdffffffff9bfdfffffdfdg21/dffbbbfbbg26/bfbbg22/bffbg11/bg23/bg14/",
  "bg14/bffbg11/bfffffbg13/bfbfbffabfeag16/ccg13/afffaffffdfdaffddg23/cbfbfbeg20/befdffbe",
  "defffffffdfeg21/efefefdffdffdff99g14/bf9ffffff8fefffaffffbffffffffebffcffafaffbbg11/ae",
  "fffefeeeg13/eeefffffeeffafeg16/bfafffbfffffafbg21/ef9fafefdfffffffffeedfeg19/eeffffefd",
  "fadfc9g13/bdef9fffffffbfffbfffedffffffffaffcffffffffefeeefffffffefefeg25/effeg24/effff",
  "ffffeeg16/eeeffffaebff8fedffffffffcfcdffeeeg15/aefffffeefff9acg18/dg14/dbf9ffffffffefc",
  "g114/8dfceccefffffffdfdfffefeeeg13/bfdfffdffcffffffffdfffdffffffffafcg15/afdfffffffffb",
  "dfd9fffdfdg17/dffddg14/efcffedfccffffffffdg10/bffffffffdfbaefffbg12/aefeg114/dfdfffdff",
  "fffffdfffdfffffdg20/dffffffffdg13/b9ff9fbg15/bfffffffbg115/bfffefefeefffffffbfffffffff",
  "eg14/effbfffffffbaffbg16/afeffffbefeffeg14/bffefffefdffbffeffffffbfeeg25/cffffffbfbdff",
  "fffffdg18/bffffefffdffffffffbfaefefffeeg15/eeg28/effffcfdg16/efcffffdfffffffffdedcg10/",
  "dfffffffffdg10/ddffffdg18/eefffefeffffeeg27/efeffeg12/eeefffffffbfffefeeffffffbfeeefff",
  "fffeg20/eg25/bffffffeg10/eg15/bffffcafefffffffffeeeg32/eaefffdg14/afffbg11/afaffffffff",
  "eefffdfffddbbbg11/bddfdfffddg17/9ffffffb9bdd9fdfffdfffffff9ff9ffffdfdbffffbg12/bfbfff"]

/-- Packed bitset 17 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask17 : Nat := sunMask% [
  "g263/beffeg32/bffffag20/bffdg12/dg67/bffbg128/bg44/bfffffffbffdg27/bg23/bffdg49/dg18/b",
  "fdffffffdg20/bffdffbg17/eg34/bg18/bfffffbfffffag76/dfddg17/dg49/efffeg25/effeg33/eg17/",
  "effffffbg53/bg35/bg142/dg25/dg28/bg29/bfffdg44/effeffeg29/dfbfeg16/eeg130/dg53/bfffdfb",
  "g139/bg52/bbg47/bffffffeg43/dffffffffbdg26/bg19/effffffeg46/effffffdg18/dg14/dffcg97/e",
  "feffeg12/eeeg23/efeg105/efeg33/bg23/bg11/bfeffffffffeeg111/"]

/-- Packed bitset 18 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask18 : Nat := sunMask% [
  "g12/89ff8bf0f58991ff91e2fbebe0f141a3f72389f989ffffff92f101a2f3aba0f10fdff5f5g12/83f303",
  "f1f121a2f332ffffff89fb9af0f59000fbf063fb7a68f17022f73289f99ac9f99f32f33322f3320ff91259",
  "f191ffffff80f51802f3122ff33ag12/abffaef2f7afffffff73ff7b73ff7babffaefffffffaffaa36f72f",
  "22f72efffffff3f7bfffffff33f73b22f72aaafffag108/51ff01ffffff99ff8affffff91ff0073ff6b71f",
  "f4f33ff2299ff88d9ff8811ff01f3ff2299ff8819ff91ffffff11ff00f3ff52f1ff0ff8f594g10/9ef0f59",
  "6f0ff54f2ff7ef0f554f2f7f6f9fd9cfcff9cf0f51ff2f737f0f514f1f595fffffffff514f2f716f4f5151",
  "3ff11ffffff99ff9ff1ffd511fff177ff7f77ff7733ff7399ff9fd9ff9931fff1ffffff1fff1111ff9ffff",
  "fff55ff5513ff1333ff3300f101ffffff8dfb8af0f5800ff340e2fb6b60f1c023f722a9f998c8f9cc10f18",
  "f22f32202f100f1f191fffffff0f50f57f31b10f10022fbffffffffabfbaaf2fff2ffffff62fb6afafb62f",
  "6ff66abfbabfafbaa32fb23b3fb33ffffff33fbbfffffff22ff2222fb2222fb2220f1a0ffffffaffb8af8f",
  "d80a8fb8866ffea60f9cfffffffb9ff99e8f98830f9a122f3a228f19031f191ffffff34f58122f38230f1a",
  "011f111ffffffddffdff1ff9111f31173fb7b71f153b3f7339ff999d9f99915f51133f33b11f111g12/11f",
  "511ffffff11f11f99ff11ffffff89ff8af5ff8081ff08efff6aefff40f3ff2289ff88ffffffb3ff23a3ffb",
  "28fff0091ff91ffffff81ff0083fff381ff4f35f531g13/dfdb9ffffff77ff7b7df77f3fff33bffffbddff",
  "fdfffffff7f73315f571d5f5f5ffffffbdfdb917f73315f531c0ff12g13/0fff240f70a66fbff62f34276f",
  "722d9f9dfe8f98a50f107f2fb2260f142g12/42f50662f302ffffff00f101ffffff89ff8af0f5900ff3046",
  "2fb6a60f14232ff2f99f98cc8f9881ff50122f3263af32f31f199ffffff00ff0182f32200f1f0g108/00f5",
  "04g13/0f58c00f704ffffff73f55522f7f6ffffffc8fd8c10f50722f73611fffd1ff597ffffff00ff1512f",
  "706f1f51562ffaaffffffebffaaf2ffe2f6ffe662fffa62fff26affa3ebffaaeafffaf2ffa37fffb762fff",
  "373ffb3g12/62ffa262fff288fd88ffffff89ff8affffee88fb89efffefecfdc8ffffffabfbaac8f988f8f",
  "9c9aafbaa8cf99999ff99ffffff88fd888afb8a88fb8809ff10ffffff89fbfaf1fd900ff31f63fbfa65ff5",
  "42bf732c9f99fcbf99891f15123f33201f1123ff191ffffff01f51013fb13ffffff00f320ffffff89fb8af",
  "fffff00f30272fb6ae9fbc863f72f89fb88c8fb88f0f303ffffff00f38055f7d5ffffff00f70022f322f1f",
  "351g12/e9fbcef0f5c470f34c66fb6ee0f154f2f766f9f9ceffffff32f14523f76660f14471f1d5ffffff2",
  "0f55622f34630f1452ffbf2ffffffcfffefffffe40fff20effb6a6ff9602fff228ff9a8effbab1ff9292ff",
  "b228ff9f81ff9b1ffffff4ffd760fff228ff9a819f191ffffff9dfb9bf9fd9931f31f7ffb7f71f15133f73",
  "399f999d9f999f1ff11ffff3353f1g14/99fddd3bf33311f111"]

/-- Packed bitset 19 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask19 : Nat := sunMask% [
  "g12/89ff8bf0f58191ff11e2fb6be0f141a3f72389f989ffffff92f101a2f323a0f10fdff5f5g12/83f303",
  "f1f12122f332ffffff89fb9af0f59000f3f063fb7a60f17022f73289f99ac9f99f32f33322f3320ff11251",
  "f191ffffff00f51002f3122ff33ag12/abffaef2f7afffffff73ff7b73ff7babffaefffffffaffaa36f72f",
  "22f72efffffff3f7bfffffff33f73b22f72aaafffag108/51ff01ffffff99ff8affffff11ff0073ff6b71f",
  "f4f33ff2299ff88d9ff8811ff01f3ff2299ff8811ff91ffffff11ff00f3ff52f1ff0ff0f514g10/9ef0f59",
  "6f0f754f2ff7ef0f554f2f7f6f9fd9cfcff9cf0f51ff2f737f0f514f1f595fffffffff514f2f716f4f5151",
  "3ff11ffffff99ff9ff1ffd511fff177ff7f77ff7733ff7399ff9fd9ff9931fff1ffffff1fff1111ff9ffff",
  "fff55ff5513ff1333ff3300f101ffffff8dfb8af0f5800ff34062fb6b60f14023f722a9f998c8f9cc10f10",
  "f22f32202f100f1f191fffffff0f50f57f31b10f10022fbffffffffabfbaaf2fff2ffffff62fb6af2fb62f",
  "6ff66abfbabfafbaa32fb2333fb33ffffff33fbbfffffff22ff2222fb2222fb2220f1a0ffffffaffb8af0f",
  "580a8fb8866ffea60f1cfffffffb9ff99e8f98830f1a122f3a220f19031f191ffffff34f58122f38230f1a",
  "011f111ffffffddffdff1ff9111f31173fb7b71f15333f7339ff999d9f99915f51133f33311f111g12/11f",
  "511ffffff11f11f91ff11ffffff89ff8af5ff8081ff00efff6aefff40f3ff2289ff88ffffffb3ff23a3ff3",
  "28fff0091ff91ffffff81ff0083fff381ff4f35f531g13/dfdb9ffffff77ff7b75f77f37ff33bffffbddff",
  "fdfffffff7f73315f57155f5f5ffffffbdfdb917f73315f53140ff12g13/0fff240f70266fbff62f34276f",
  "722d9f9dfe8f98a50f107f2f32260f142g12/42f50662f302ffffff00f101ffffff89ff8af0f5900ff3046",
  "2fb6a60f14232f72f99f98cc8f9881ff50122f32632f32f31f191ffffff00ff0102f32200f1f0g108/00f5",
  "04g13/0f58400f704ffffff73f55522f7f6ffffffc8fd8c10f50722f73611fff51ff597ffffff00ff1512f",
  "706f1f51562ffa2ffffffebffaaf2ffe2f6ffe662fffa62fff262ffa3ebffaaeafffa72ffa37fffb762fff",
  "373ffb3g12/62ffa262fff288fd88ffffff89ff8affffee88fb89efffefecfdc8ffffffabfbaac8f988f8f",
  "9c9aafbaa8cf99999ff99ffffff88fd888afb8a88fb8801ff10ffffff89fbfaf1f5900ff31f63fb7a65ff5",
  "423f732c9f99fcbf99811f15123f33201f1123ff191ffffff01f51013f313ffffff00f320ffffff89fb8af",
  "fffff00f30272fb6ae9fbc863f72f89fb88c8fb88f0f303ffffff00f30055f7d5ffffff00f70022f322f1f",
  "351g12/e9fbcef0f5c470f34466fb6e60f154f2f766f9f9ceffffff32f14523f76660f14471f1d5ffffff2",
  "0f55622f34630f1452ffbf2ffffffcfffefffffe40fff206ffb6a6ff9602fff228ff9a8effbab1ff9212ff",
  "b228ff9f81ff9b1ffffff4ffd760fff228ff9a811f111ffffff9dfb9bf9fd9931f31f7ffb7f71f15133f73",
  "399f999d9f999f1ff11ffff3353f1g14/99fddd33f33311f111"]

/-- Packed bitset 20 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask20 : Nat := sunMask% [
  "g121/dfffeffffffdefffefffffeffffffeefffeedfffeddfffff7fff7feff76dg17/cffffecg23/effffe",
  "f6g41/7ffffeeff7eg28/7g119/5g19/dfffdfffffff7ffffff7ff77fdffdfdfffdg11/77g28/5ffdg29/e",
  "ffdg14/efff7fdffdffdffdff5fffffefffffcg33/7ffff77g10/dfffffd7dg27/dfffffff7ffff7ffffff",
  "7g29/7fffffffffe7ffffffeffffff6ffe6efffeeeeffef7fffff67ff66effffeg12/eeffff6efffeg18/7",
  "g30/eg10/eefffefffffffefffeeg41/effffeefffffeefffeffffe7ffffffefffcg13/efffef7g28/7fff",
  "fff6g29/76fff7g12/ddffdfffffd7dg11/7ffff7g13/dffdf5ffff7g46/57ffffffcfffeeffffffdfffdf",
  "eg10/7ffff66ffffceg11/7ffffffcffffeg12/cfffdfcfffffcfffffffff7g14/dg16/7fffff7g29/7g23",
  "/7fffff75ffffffff77g13/4fff6ffffffeeg11/6ff6g18/7feffe67dg16/cffffe6fff7g19/efffeefeff",
  "dfdfffceefffeefffffffeffffffffcfffffdfdfffffeefffefeg22/cfffffcefffeg221/effffffefffff",
  "feffe6fefffeeffffe7ffff76effe7effffeg12/7ffff7g31/6fff6fffffeg11/efffffffeg27/eddg39/e",
  "fffffffdfffeffffdeffffffcdfffef5ffd6cfffdfeffffe7fffff6fff76edffdfdfffdfd7fff76fff7ffd",
  "fffeg12/cfffde5fff5g143/dffeffeefffffffeffeefdffceg16/eeg22/deefffdg19/cfffefffffffdg1",
  "1/7g11/eg11/5fffff6fffefcg23/cfffffcg66/7g10/7g23/7fff7f77ffff"]

/-- Packed bitset 21 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask21 : Nat := sunMask% [
  "g125/effffffdffffefffffeg12/effffedg10/7ffff7g19/cffffedg23/effffeg52/7g169/dg27/dfdg1",
  "6/7g28/dg131/dfffffffdg27/dfffffff7g11/7g29/7g29/effffeg18/effffeg12/efffff6ffffeg78/e",
  "g41/effffeffffffeffffeg120/dfffdfffffffdg87/dg11/eeffffffdfffffeg21/ceg11/7ffffffeffff",
  "eg12/cfffffdfffffcg178/7ffffff7g22/eg28/eeg10/efffffeg17/cg18/eg35/eg221/effffffeg16/e",
  "eg17/effffeg53/efffffeg47/edg52/eg251/eg16/ceg16/eeg22/deffffdg19/cfffeg31/eg11/5fffff",
  "ffffefeg23/dfffffcg107/7fffff"]

/-- Packed bitset 22 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask22 : Nat := sunMask% [
  "g121/dg10/dg23/efffffdg12/eff7g54/eg252/dg15/7g65/dg29/dg14/eg50/dfffffffdg27/dfffffff",
  "7ffff7ffffff7g29/7g225/eg11/cg13/efffeg37/eg30/6fff7g24/dg30/dffdg65/eg11/dg151/7g65/e",
  "eg35/efffffdg16/eg41/dfffffeffffeg16/dfffffdffffffffefffeg30/cffffeg221/eg24/eg35/7fff",
  "f7g31/6fff7fffffeg11/eg36/ddg51/effffdeffffffdffffeffffffcfffffeffffeg12/efffdfdfffdff",
  "ffff76fff7ffdfffeg12/efffdg149/dffeffeeg16/deg16/eeg22/dg25/dfffeg43/7fffffffffeg140/7",
  "ffff"]

/-- Packed bitset 23 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask23 : Nat := sunMask% [
  "g121/dg34/effffffdg14/7g19/eg87/7g29/7g173/dg11/7g29/5g65/dg14/eg50/dg43/7g11/7g29/7g8",
  "2/eg168/efffeg128/dffdg65/eeg59/eg126/7ffffff7g69/7g29/e7g28/eg17/eg22/dg12/eg31/efffe",
  "g221/eg42/effffeg17/7g35/efffffeg11/eg37/dg39/eg11/eg247/eg38/eg23/dfffffdg23/eg43/7ff",
  "fffffffeg109/7g29/77ffff"]

/-- Packed bitset 24 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask24 : Nat := sunMask% [
  "g121/dfffeffffffdg23/edfffedffffff7fff7feff76g18/cg29/effffef6g41/7ffffeefffeg193/dfff",
  "fdg81/dg23/dg71/dfffffffdg27/dfffffff7ffff7ffffff7g29/7g24/eg33/eg13/efffffffffeg120/e",
  "g11/effffeffffeg11/eg13/efffeg67/76g16/ddffdfffffffdg30/dg56/5g11/eeg10/dg36/7g11/eg14",
  "2/7g14/6g10/eeg33/7feffe77dg53/effffffffcfffffeg17/cg14/efffeg35/eg221/effffffeffffffe",
  "g10/effffeg30/7ffff7g31/6fffefffffeg48/ddg51/efffffeg11/ef7fffeffffdffffffeg25/7fff7ff",
  "ff7ffffffeg16/dg149/dffeffeeg13/dffceg16/eeg22/dg25/cfffeg43/7fffff6fffefeg29/eg66/7g4",
  "1/7ffff"]

/-- Packed bitset 25 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask25 : Nat := sunMask% [
  "g63/7fff7fffff7f7g45/dg11/effffeg17/effffffdffffffff7f66ff7f7g17/efffffefffff6g65/7ff7",
  "7f67f76eg145/7g53/dffdffdfff7f7ff77g22/dfffffdff5ffdffcg23/eg32/dffdf75ffefffffcg35/7g",
  "14/dg43/7g11/7ffff7g24/77fffff7g10/eg11/eg23/effffffffdfffffdffefffff67fff7g42/eg35/eg",
  "41/efffeeefffffeefffff6g10/efffdfffffffefffefefffeg20/dfddffdfdfffffffffcg47/dffdg38/d",
  "fddg14/dg29/dffdg17/ceg12/eg33/7fffffffeffffeg12/efffdfeg12/7g101/7fffffffff6g59/7ffff",
  "ff7ffff7g16/eeeg27/eeg10/efffffeeg19/dfdfffff5f7f6f766fef7g27/cfffeg132/eeffeeg25/dfdd",
  "ffffddf6ff776g28/eg12/effffffefffeg11/eg19/effffeg46/efeffffefcfffeffffffefffeeffffffe",
  "fffeg19/effffefdfffffffddffffffffeg16/efffdeefffcffdfffeg241/effeefefffeg17/eg12/efffe",
  "eg22/deefffcffcffcg13/efffeg31/eg11/7fff7fffff6feg23/efffeg71/7g37/77ffff"]

/-- Packed bitset 26 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask26 : Nat := sunMask% [
  "g133/eg22/eg15/7fffff7g101/7fffff7g203/dg11/7g29/dff7g29/eg32/dfffff7ffffffffeg50/dg43",
  "/7g11/7g29/7g17/eg11/eg41/efffffeg125/efffeeffffffeefffff6g10/eg11/efffefefffeg23/dg65",
  "/dg41/dg65/eeg12/eg33/7fffffffeffffeg12/efffdg14/7g101/7fffffffff7g59/7ffffff7g21/eeg2",
  "9/eg17/eg29/7ffff7ffeg29/efffeg132/eeffeeg28/dfffffdfffff7g29/eg12/effffffeg15/eg19/ef",
  "fffeg46/effffffefffffeffffffeffffeffffffeg48/eg16/effffeg11/eg241/effeefefffeg17/eg12/",
  "efffeg23/deffffcffeg20/eg43/7fff7fffffeg29/eg71/7g37/77ffff"]

/-- Packed bitset 27 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask27 : Nat := sunMask% [
  "g138/eg17/eg15/7fffff7g19/eg11/eg65/7fff7fefff7eg209/7fffff7g28/dg131/dg43/7g11/7g29/7",
  "g17/eg11/eg41/efffff6g83/eg41/efffeeffffffeg129/dg41/dg65/eeg12/eg41/effffeg12/efffdg1",
  "26/6g59/7ffffff7g21/eeg28/eeg10/efffffeeg34/eg36/eg166/dfffffdfeffffeg41/effffffeg15/e",
  "g19/eg53/effffefffffeffffffefffeeffffffefffeg19/eg51/cffffffeg251/eg30/efffeeg22/dg25/",
  "efffeg31/eg11/7fff7fffff6feg27/eg71/7g37/7fffff"]

/-- Packed bitset 28 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask28 : Nat := sunMask% [
  "g12/efffafffffafffffbfefffeg13/efffeg11/2fefffafefff2g19/efffbg11/33ffffffefffdbffffd9",
  "cffff97fff7bg12/cfff9bcfffff7fff33efff33efff9bg12/dfff39cffffb6ffffbg12/eg17/7ffffbg24",
  "/7fffffefff7g19/7fff7beg10/bg113/3ffffffdffffbg11/b7ffffbg12/dffffbdg16/7ffffff7ffff3f",
  "fffff7ffff3fffffbg10/b5g10/9fffffbfffffddffff7g17/9dg10/1fffff3fffff35fffff7g10/35ffff",
  "9g11/11g10/9fffffffdffffd7fff7g17/9fffffff7ffff1ffffff7fff117g11/5fff75dfff9f7g22/bfff",
  "ffbeffffbeg17/eg11/7fffffefffff6ffff7fffff3g47/bg24/effffbg16/3bffffff7g11/7fff3befffb",
  "b6fffffffffa3g10/eg13/7fffebg16/bbffffff7fffa3g10/b37ffff7ffffff7ffff3fffffb7ffffbffff",
  "bbffffffdfffdfffff99dfffddfffffbg16/bbdg15/bbg22/bbffffffdfffffffff13ffffffcfff8ffffff",
  "fdfff9beffffbg12/efff8bg10/27ffffbbefff07g12/cfff03cffffbcfffffffff75g16/bg12/bg17/bdg",
  "15/bf7g10/7g10/bbffffbb5ffff9ffff53g17/bdfff8b6g17/dfffdg12/7ffff237ffff3g16/27ffffbg2",
  "3/8bffff9fffff8dffffebg16/8g12/9ffffbfffffag30/dg112/27g18/efffeg25/efffff7fff67efffff",
  "7fffff7g11/7fff37ffffbg11/afffffffeg10/bffffff6ffffbg18/eg10/37ffff7effffbg18/efffbb7f",
  "fffbffffddffffffdfff8fffffefdfff8dffffeg17/afdfffffffffcdffffafffff9dg16/ddffff9g11/55",
  "g16/ddffffdg35/55ffff77fffff7fffff7g10/55ffffdg11/3g11/cbg10/af7fff6bg12/cfff89cffffff",
  "fff23ffffff6fffa3g12/4fff45efffbbfffff9g28/ddffffeg17/cg12/defffefefffcdg12/efffdfefff",
  "dffffffdg12/cfffefffffefeg23/cfffefefffff5fff6f6fff6fefffff7g17/cfffffcfffffffff9dffff",
  "ffdfffbbffff9fffff9g19/dfff99g10/39ffff3bg18/dfffddffffbbfffffb"]

/-- Packed bitset 29 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask29 : Nat := sunMask% [
  "g76/7g48/bffffffdffffbg22/dfdfffff7g10/3ffffdg13/dfff79ffffff7ffffbg30/7g63/7g12/bg113",
  "/3g11/bg11/b7g17/dffffbg24/7ffff3g136/71g18/dffffd7fff7g17/dfffffff7g15/557g21/df7g166",
  "/bg17/bg23/bg232/7g19/dfffdg61/dfff5g17/75g47/bg29/7g18/7ffff9ffff77g22/dbg18/dfffdg24",
  "/7g16/77g29/bg10/ddg22/dg54/dg202/7g43/7g35/7g35/7ffffbg130/dg41/dg18/7g11/7ffffdg143/",
  "ddg22/dg54/dg48/dg17/7g11/7g23/dg22/bffffdg25/dffff9g17/bg18/dfffdg13/"]

/-- Packed bitset 30 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask30 : Nat := sunMask% [
  "g132/cffff9fffffbg12/efffffdg10/3ffff33ffffbbg12/dfff39fffffbg72/eg27/7bg125/3g23/bfff",
  "ffbg18/dg16/7g64/ddg47/dg16/75g16/b3g18/dg27/dfffffff7ffff5g10/bbg12/5ffff5ffffbf7g28/",
  "bfffffbg101/bg46/bbg22/bbefffbfefffffffffa3g28/ebg29/3g11/bg12/7ffff3ffffff7g117/13g18",
  "/dfff9feffffbg36/efffcg13/cfff53effffbcg27/bg47/bg23/bg17/73g17/bdfffebeg34/7ffff63fff",
  "ffbg17/7g40/9dffffebg16/cg12/dffffbfffffag30/dg246/eg35/7ffff7g41/dg48/dg40/dg34/ddfff",
  "fdg36/5ffff7g23/ddg148/ddffffeg17/cg17/eg23/dfeg10/dg48/eg11/5fffff6fffefeg23/efffffcg",
  "27/9fffff9g36/9g24/dfffddffffbbffffff"]

/-- Packed bitset 31 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask31 : Nat := sunMask% [
  "g64/7g55/eg11/dg29/dfffffffff77fffff7g18/dfffffcg23/eg53/eg179/7g40/7g11/7g107/7g28/77",
  "g10/dfffffffdg27/dfffffff7g41/7g29/efffffeg17/eg17/efffffeg10/7g72/eg47/efffffeg125/df",
  "ffdfffffffdfffdg73/dfffffffff77g10/cfffffffdfffdfeg21/cg12/7ffffffeg17/cfffdfcg123/77g",
  "59/7fffff7g22/eg29/eg11/efffffeg17/eg167/eg19/efffeg25/efffffffff77eg45/efffffffeg17/6",
  "g23/eg11/7ffff7g30/7g21/cfffffefffffeg23/efdg39/dfffffdg71/57g17/7g10/dfffffdg143/dg23",
  "/cg13/efffeg23/dg25/cfffefffffeg25/efffffefffff5fff7f6fffefefffff7g17/cfffffcg69/7g43/"]

/-- Packed bitset 32 in the quad geo2r00neg x certificate. -/
noncomputable def certificateQuadGeo2R00NegXMask32 : Nat := sunMask% [
  "g76/7g35/73g17/9dffffbg23/bdfffff7g10/3ffffdg13/dfff79ffffff7g99/7g126/3g23/bg23/bg24/",
  "7g57/dg83/d9g24/7g21/dfffffff7g17/7g23/7g28/bfffffbg30/7g125/7g15/7fffffff7g10/7g24/7g",
  "29/7g17/7ffff7g11/7ffffff7g117/5g19/dfffdg61/dfff5g18/dg47/bg29/7g23/dffff57g18/dfffdb",
  "7g21/dg42/7g40/ddg22/dg54/dg112/77g72/7g59/7g35/7ffff7g40/ddg48/dg39/ddg34/ddg47/7g11/",
  "7g28/7g29/7g19/dg39/77g40/ddg22/dg23/dg17/dg12/dg60/5fffff7g11/7g23/dfffffffffddg16/df",
  "ffffdg24/bg36/dfffddg12/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R00NegXMask0
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := (sunMask% ["g2592/"])
private noncomputable def m5 : Nat := (sunMask% ["g2592/"])
private noncomputable def m6 : Nat := certificateQuadGeo2R00NegXMask1
private noncomputable def m6c0 : Nat := certificateQuadGeo2R00NegXMask2
private noncomputable def m7 : Nat := certificateQuadGeo2R00NegXMask3
private noncomputable def m8 : Nat := (sunMask% ["g2592/"])
private noncomputable def m9 : Nat := certificateQuadGeo2R00NegXMask4
private noncomputable def m10 : Nat := certificateQuadGeo2R00NegXMask5
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := certificateQuadGeo2R00NegXMask6
private noncomputable def m13 : Nat := certificateQuadGeo2R00NegXMask7
private noncomputable def m14 : Nat := certificateQuadGeo2R00NegXMask8
private noncomputable def m15 : Nat := certificateQuadGeo2R00NegXMask9
private noncomputable def m16 : Nat := certificateQuadGeo2R00NegXMask10
private noncomputable def m17 : Nat := certificateQuadGeo2R00NegXMask11
private noncomputable def m18 : Nat := certificateQuadGeo2R00NegXMask12
private noncomputable def m19 : Nat := certificateQuadGeo2R00NegXMask13
private noncomputable def m20 : Nat := certificateQuadGeo2R00NegXMask14
private noncomputable def m21 : Nat := certificateQuadGeo2R00NegXMask15
private noncomputable def m22 : Nat := certificateQuadGeo2R00NegXMask16
private noncomputable def m23 : Nat := (sunMask% ["g2592/"])
private noncomputable def m24 : Nat := certificateQuadGeo2R00NegXMask17
private noncomputable def m25 : Nat := (sunMask% ["g2592/"])
private noncomputable def m26 : Nat := (sunMask% ["g2592/"])
private noncomputable def m27 : Nat := certificateQuadGeo2R00NegXMask18
private noncomputable def m27c0 : Nat := certificateQuadGeo2R00NegXMask19
private noncomputable def m28 : Nat := (sunMask% ["g2592/"])
private noncomputable def m29 : Nat := certificateQuadGeo2R00NegXMask20
private noncomputable def m30 : Nat := certificateQuadGeo2R00NegXMask21
private noncomputable def m31 : Nat := certificateQuadGeo2R00NegXMask22
private noncomputable def m32 : Nat := certificateQuadGeo2R00NegXMask23
private noncomputable def m33 : Nat := certificateQuadGeo2R00NegXMask24
private noncomputable def m34 : Nat := certificateQuadGeo2R00NegXMask25
private noncomputable def m35 : Nat := (sunMask% ["g2592/"])
private noncomputable def m36 : Nat := certificateQuadGeo2R00NegXMask26
private noncomputable def m37 : Nat := (sunMask% ["g2592/"])
private noncomputable def m38 : Nat := certificateQuadGeo2R00NegXMask27
private noncomputable def m39 : Nat := certificateQuadGeo2R00NegXMask28
private noncomputable def m40 : Nat := certificateQuadGeo2R00NegXMask29
private noncomputable def m41 : Nat := certificateQuadGeo2R00NegXMask30
private noncomputable def m42 : Nat := certificateQuadGeo2R00NegXMask31
private noncomputable def m43 : Nat := certificateQuadGeo2R00NegXMask32
private noncomputable def m44 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [31752, 44109, 44, 44117, 44138, 31765, 44151, 44171, 44181, 44192, 44220, 43935, 44229, 44250,
    44269, 44277, 44294, 44305, 44329, 44346, 44354, 17256, 44379, 44385, 44406, 44416, 44444,
    44452, 17178, 44476, 33586, 44495, 44505, 31452, 39854, 44512, 44533, 44558, 44561, 44589,
    44602, 44614, 44635, 44647, 44665, 44672, 44698, 44710, 28199, 44727, 44751, 44755, 44768,
    44798, 44801, 44818, 44838, 44856, 44879, 44885, 44903, 44920, 44935, 44949, 44973, 7975,
    44985, 44993, 45009, 45024, 45041, 45065, 45081, 45095, 45108, 45125, 45136, 45152, 45169,
    25565, 45187, 24124, 45208, 45223, 45247, 45261, 45265, 45288, 45301, 45323, 45332, 45346,
    45361, 45381, 45395, 29978, 45422, 24395, 23328, 45438, 45451, 45467, 45483, 45502, 45516,
    45534, 45538, 45556, 42660, 45573, 45597, 45603, 45629, 45632, 45658, 45669, 18528, 19071,
    45689, 45711, 45716, 45729, 45750, 45761, 45784, 45800, 45822, 45827, 8533, 45842, 45867,
    45885, 45899, 45911, 45922, 45945, 40047, 45958, 45969, 45985, 46009, 46025, 46036, 46058,
    46077, 46091, 46107, 46112, 46129, 46148, 46164, 46176, 46206, 46220, 46231, 46242, 40577,
    46270, 46284, 46289, 41600, 46316, 10762, 46331, 46349, 46365, 46382, 46399, 46402, 46417,
    46433, 46461, 46465, 46483, 46509, 46517, 46536, 46545, 46570, 46582, 26556, 46604, 46610,
    46630, 46643, 46663, 46680, 46695, 46705, 46733, 46740, 46762, 46778, 46797, 46808, 46817,
    46832, 46861, 46867, 46893, 46903, 31316, 46919, 46928, 46954, 46972, 46988, 46997, 47008,
    47031, 47054, 47061, 47078, 47099, 47113, 41297, 19350, 47127, 47142, 47167, 31388, 47174,
    47192, 47206, 47226, 29752, 39956, 47246, 47248, 47274, 47294, 47309, 47325, 47328, 47352,
    47370, 47379, 47397, 47414, 47433, 47448, 47459, 47477, 47491, 47509, 47527, 47547, 47566,
    47578, 47585, 47611, 47631, 47632, 19554, 18844, 47655, 47673, 47693, 47708, 47727, 47730,
    47752, 20860, 47766, 47781, 47795, 47811, 47829, 47853, 47866, 47872, 47889, 47909, 47921,
    47941, 47954, 47969, 47999, 48004, 48028, 48040, 48050, 48078, 48091, 48096, 48125, 48136,
    48151, 48174, 48176, 48195, 48220, 48236, 48250, 48263, 48273, 48299, 48304, 48334, 48350,
    48364, 48369, 48390, 5562, 48411, 48417, 48447, 48462, 48473, 48495, 48500, 48526, 48531,
    48549, 48560, 48581, 48592, 48622, 48634, 48649, 48657, 48674, 48694, 48718, 48722, 48751,
    48761, 48783, 48791, 48806, 48826, 48843, 48854, 48871, 48894, 48899, 48916, 48932, 48953,
    48975, 48984, 48998, 49016, 49037, 49055, 49059, 49083, 49095, 49111, 49121, 49136, 49157,
    6508, 49183, 49189, 49209, 49221, 49236, 49261, 49270, 49283, 49308, 49323, 49343, 49344,
    49361, 49381, 49405, 49418, 49439, 49444, 33238, 49467, 49476, 49488, 49511, 49523, 49540,
    49554, 49576, 49596, 49603, 49630, 49641, 49656, 49670, 49689, 33356, 49711, 49712, 49739,
    49750, 49771, 49785, 49799, 49816, 49836, 49852, 49860, 49872, 49902, 49904, 49933, 49949,
    49954, 49974, 49992, 50007, 50025, 50033, 50058, 50068, 50091, 50108, 50113, 50136, 50147,
    50168, 50179, 50204, 50212, 50225, 50246, 50263]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [6791]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6791]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [6791]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [6791]
private theorem eq5 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [22208, 50284, 33540, 28376, 50302, 50314, 50331, 50344, 28432, 50353, 44229, 50374, 44294,
    41998, 6993, 50393, 43935, 50414, 50422, 22736, 50434, 50453, 50473, 44476, 50482, 50507,
    50521, 50540, 50546, 42414, 17739, 45208, 44985, 50569, 25925, 50579, 22866, 50593, 29421,
    50620, 50627, 50644, 50661, 50677, 50700, 28087, 44622, 50708, 18306, 44828, 50729, 50744,
    50766, 50780, 50798, 50809, 50821, 25419, 50836, 18045, 50852, 50869, 50889, 50902, 50927,
    50931, 50953, 26370, 50964, 41136, 18233, 43417, 50977, 51005, 51021, 51032, 51051, 51066,
    51086, 31959, 51102, 993, 51109, 51134, 24248, 51150, 51164, 51179, 51194, 51214, 51222,
    51242, 51261, 51272, 51284, 51306, 28731, 51316, 24346, 51340, 51358, 28698, 51372, 51376,
    51407, 51409, 51430, 51447, 51460, 18286, 51474, 19662, 51500, 51506, 51527, 51540, 51565,
    2143, 23387, 51571, 51589, 51610, 51629, 51643, 51659, 51669, 51685, 51706, 25767, 51718,
    23300, 9716, 51742, 51750, 51769, 51778, 51804, 51809, 9247, 45987, 51839, 51853, 51870,
    51887, 51895, 23094, 51913, 8661, 51933, 18955, 51945, 51958, 51975, 51990, 52004, 52031,
    45381, 52038, 52049, 52075, 29978, 45422, 52084, 34743, 46465, 47309, 52098, 45949, 52126,
    46600, 52132, 52158, 52170, 52190, 46038, 40063, 52206, 52213, 52227, 52247, 26719, 52257,
    52274, 52290, 52305, 29000, 28149, 52323, 52344, 52361, 52374, 40805, 47689, 52390, 52411,
    52421, 52433, 52450, 52478, 8878, 23350, 45956, 52492, 52499, 52519, 52534, 19868, 52552,
    52574, 52583, 52598, 33803, 52618, 52635, 52655, 52662, 52676, 52700, 52719, 52730, 52749,
    52760, 52772, 52793, 47582, 52813, 11238, 52817, 52845, 52861, 52878, 52889, 52908, 52926,
    52934, 52954, 52975, 52981, 52996, 53018, 53029, 53053, 53068, 53079, 53095, 53114, 53129,
    19442, 53137, 53152, 53171, 53194, 53209, 53220, 53241, 53254, 53270, 53281, 53301, 53320,
    53332, 53344, 53364, 53387, 2608, 53406, 53414, 53438, 53444, 53471, 46339, 53481, 31584,
    53490, 53516, 53524, 53548, 53558, 53568, 53589, 53607, 19969, 53627, 53640, 26623, 53652,
    53674, 53695, 46180, 53699, 53714, 53742, 53747, 53767, 41464, 53776, 53795, 53813, 53835,
    53848, 53859, 53880, 53889, 53919, 53931, 53940, 10300, 53957, 53974, 53992, 54003, 54028,
    54041, 54059, 54064, 43749, 54081, 54098, 54121, 54136, 54152, 54166, 54187, 19486, 18768,
    54202, 54222, 54229, 12070, 54248, 29752, 54259, 41600, 54287, 54294, 54304, 54331, 54340,
    54356, 54378, 54392, 54411, 54426, 54435, 46242, 54462, 54473, 54495, 54507, 54513, 23130,
    54537, 54559, 41556, 11692, 54561, 54581, 54598, 54612, 54628, 54644, 54665, 54672, 54688,
    54707, 54720, 54741, 54761, 54780, 54787, 54810, 54823, 54840, 54852, 54877, 54894, 54905,
    54921, 54929, 54949, 54965, 54977, 55001, 55022, 55026, 55040, 55068, 55080, 55094, 55110,
    55129, 55147, 55163, 55175, 55187, 55215, 55222, 55241, 55251, 55269, 55289, 55304, 55316,
    36226, 55340, 55352, 55367, 55379, 55406, 55411, 55433, 55452, 55467, 13156, 55472, 55495,
    55519, 55531, 55550, 20796, 55564, 55572, 55587, 55607, 55617, 55636, 55650, 55677, 27271,
    55680, 55705, 55714, 55732, 20936, 55750, 55769, 55779, 55792, 55818, 47941, 55831, 55850,
    55867, 55880, 55892, 55916, 55928, 55938, 55963, 48091]
private theorem eq6c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-2, -1, -1) (0, 1, 1)
  c6c0 = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [55983, 55994, 56015, 56019, 56038, 48138, 56060, 56066, 48299, 56093, 56111, 56123, 56143,
    56151, 56174, 56184, 48350, 56202, 56221, 56234, 56242, 56263, 56280, 56294, 56315, 56325,
    56349, 56356, 21315, 14168, 56377, 56392, 56407, 56422, 56439, 56451, 56477, 56492, 56498,
    56521, 48390, 56538, 27460, 56549, 56571, 56590, 56594, 56621, 56634, 48657, 56645, 56665,
    56674, 56693, 56713, 56724, 56736, 14738, 56752, 56779, 56786, 56810, 56816, 56833, 56861,
    48854, 56865, 56886, 56906, 56916, 56929, 56948, 56960, 56990, 56992, 57016, 57024, 57043,
    57065, 57079, 57095, 57105, 57130, 57149, 57157, 57175, 57191, 57205, 57226, 57244, 57257,
    57265, 57295, 57307, 57316, 57328, 57345, 57367, 57389, 57400, 57423, 57435, 57451, 57459,
    57474, 57500, 57511, 57524, 57547, 57560, 57580, 49343, 57599, 49345, 57615, 57617, 57633,
    57653, 57673, 57692, 57704, 57724, 57733, 57753, 57774, 57785, 57792, 57813, 57826, 57853,
    49660, 57864, 57875, 57901, 57910, 57921, 57943, 57957, 57969, 57986, 58004, 58027, 58046,
    58048, 58068, 58083, 49852, 27797, 58097, 58127, 58135, 58146, 58163, 58189, 58202, 58218,
    58229, 58247, 58266, 58283, 58295, 58315, 58329, 58351, 58354, 58374, 58384, 58408, 58420,
    58440, 58458, 58472, 58492, 58502, 58513, 58540, 58554, 58566, 58589, 58601, 58617, 58626,
    58646, 58663, 16578, 58682, 58699, 58717, 58734, 58744, 58758, 58781, 58787, 58810, 58831,
    58847, 58861, 38388, 58866, 58894, 58898, 58922, 58929, 58945, 58966, 58984, 59003, 59018,
    59034, 50246, 59054, 59069, 59083]
private theorem eq6c450 : m6c0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [59089, 16822, 59106, 33940, 59132, 59147, 44416, 59166, 28394, 31431, 40241, 59168, 59192,
    59200, 59216, 44181, 59233, 42047, 59259, 59273, 59285, 59304, 59312, 59330, 460, 59354,
    40979, 59367, 59389, 59405, 366, 59421, 22403, 59429, 59454, 59463, 40949, 25484, 44503,
    59481, 32026, 59497, 59518, 59529, 29613, 59543, 59555, 59568, 59588, 59608, 59621, 59640,
    59650, 59667, 44406, 59687, 44533, 59699, 59713, 59734, 59751, 59761, 59777, 7201, 59799,
    59820, 45065, 59824, 59841, 59859, 59875, 59896, 59910, 59924, 25245, 59949, 59955, 31847,
    59982, 59986, 60012, 60017, 60034, 7627, 60048, 60079, 60088, 60106, 44887, 60117, 60141,
    60155, 60168, 24302, 60184, 60202, 60208, 7791, 60238, 8424, 60245, 7464, 60269, 60283, 60299,
    60308, 60333, 42067, 60340, 60356, 60376, 60386, 60413, 60421, 60436, 60453, 2262, 38777,
    8533, 60467, 60484, 60496, 60514, 60535, 60552, 60566, 60582, 60606, 60616, 60638, 60643,
    60671, 60681, 60696, 11626, 47174, 4054, 60716, 60730, 60751, 40448, 45041, 60763, 40639,
    60775, 60798, 60809, 60822, 60832, 60860, 47266, 45658, 60873, 60884, 60911, 60922, 60931,
    60945, 60974, 60989, 60999, 61017, 2309, 61031, 61055, 9266, 61067, 61083, 19306, 46778,
    61097, 61117, 10008, 61123, 61146, 3164, 61163, 19388, 61179, 61197, 61210, 61218, 61233,
    11636, 61263, 4072, 61276, 61293, 61305, 61327, 61338, 61344, 61362, 9660, 61385, 61395,
    61409, 45323, 61428, 61441, 45689, 61470, 61477, 61500, 61510, 34789, 8596, 61531, 61540,
    46107, 61553, 61578, 61590, 61609, 61617, 61637, 61649, 61678, 61682, 61703, 61718, 61737,
    46903, 47459, 61746, 46993, 61763, 61789, 61801, 11367, 61816, 61824, 61853, 61865, 61876,
    61891, 61914, 61930, 61941, 61963, 61977, 61992, 62004, 39211, 62019, 62038, 62053, 62077,
    62094, 47655, 62104, 62123, 62143, 62150, 62172, 62183, 62200, 62218, 62238, 62241, 62269,
    62287, 62300, 62309, 62328, 62342, 62366, 62371, 62399, 62410, 62419, 62444, 62455, 62478,
    62492, 20831, 62497, 62518, 62537, 62558, 62575, 62587, 62592, 62616, 62627, 62642, 62666,
    62687, 62701, 62712, 62733, 48531, 62749, 62766, 48634, 48649, 62771, 48694, 62785, 62807,
    62830, 62834, 62856, 62868, 62891, 62904, 62922, 62943, 14761, 62958, 62967, 62981, 63006,
    63017, 48871, 63024, 63043, 63064, 63087, 63091, 63107, 63128, 6330, 63138, 63162, 63176,
    63187, 63215, 63228, 63243, 15330, 63248, 63267, 63290, 63296, 63316, 63337, 63350, 63375,
    63389, 63395, 63412, 63437, 63453, 63464, 63483, 63495, 63505, 63526, 63548, 63553, 63573,
    63589, 63609, 63628, 63637, 63662, 63669, 63686, 16620, 63698, 63725, 22121]
private theorem eq7 : m6 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [6791]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [6822, 63743, 63752, 63773, 25007, 63790, 40762, 25034, 63796, 63816, 63824, 25055, 17283,
    63853, 22700, 63862, 63879, 28422, 29364, 34180, 44193, 31919, 63892, 63907, 25181, 63925,
    63945, 63965, 63978, 28906, 63993, 64005, 22445, 7056, 64025, 41021, 64042, 33958, 64056,
    64079, 38622, 25725, 64095, 7265, 64096, 33747, 64113, 25440, 64134, 28685, 64156, 64163,
    64189, 64195, 8732, 64209, 64239, 64245, 12000, 23576, 64269, 38585, 64275, 25565, 64297,
    64307, 64325, 8449, 64339, 64365, 64383, 64388, 9696, 1674, 64411, 64418, 45761, 8893, 64445,
    64449, 35008, 64466, 64489, 64504, 64518, 64539, 64552, 23150, 64574, 64578, 64593, 64614,
    64625, 64648, 64658, 64680, 64690, 64705, 64728, 64750, 64752, 64780, 64790, 64803, 64821,
    64837, 64850, 64866, 64881, 27857, 64908, 64921]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [44109, 63743, 64933, 25034, 25007, 25018, 63773, 44138, 63824, 38483, 39816, 40762, 25055,
    64948, 24047, 64974, 63853, 17283, 64985, 64992, 44193, 63907, 63879, 34180, 7056, 63993,
    65023, 1306, 63892, 65026, 28906, 64056, 65043, 65060, 65073, 44698, 65103, 44723, 65111,
    38622, 33747, 44838, 41021, 7265, 31825, 65135, 64325, 65147, 8088, 64163, 33958, 65156,
    18212, 65171, 8128, 65199, 64307, 65213, 64195, 65216, 1627, 46508, 65245, 65263, 64552,
    65267, 65290, 65306, 46312, 38585, 65326, 25565, 38910, 65330, 25727, 65358, 65361, 65379,
    8449, 26408, 65397, 9696, 65416, 64411, 64239, 64418, 45761, 65427, 8893, 65448, 64445, 46077,
    65469, 65485, 65489, 65508, 65520, 65547, 65564, 23150, 65573, 65591, 65615, 65618, 65636,
    65648, 65669, 65682, 64821, 65701, 65714, 65735, 65754, 65769]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -1, -3) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [6791]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -3, -1) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [22286, 23978, 6822, 63773, 22331, 63752, 33940, 63796, 64942, 25055, 22398, 25034, 28422,
    59147, 25069, 40762, 22445, 65784, 65800, 65823, 31241, 59429, 59389, 42033, 28452, 63978,
    366, 63853, 44193, 59421, 40240, 63993, 65828, 59172, 63945, 33958, 63816, 59285, 59259,
    59312, 29364, 22588, 460, 64025, 59233, 60012, 40979, 64056, 29582, 34180, 7056, 60048, 65841,
    25440, 7265, 59588, 65864, 17853, 59751, 25565, 64134, 44503, 59699, 64163, 31919, 25364,
    64079, 59824, 40942, 42184, 65873, 65889, 65910, 29429, 25253, 65932, 31508, 41021, 7538,
    59896, 59924, 64096, 28906, 60751, 65943, 22945, 65966, 59797, 25725, 65979, 64042, 17373,
    44887, 65991, 60141, 59982, 64269, 66012, 38585, 1291, 66031, 60021, 29185, 31372, 66034,
    66051, 66065, 31847, 66080, 61441, 66099, 60945, 66114, 66142, 60763, 22860, 60088, 66156,
    60340, 64195, 66170, 60873, 45813, 8862, 26556, 66184, 32214, 66200, 66211, 66234, 66251,
    66266, 60184, 66280, 40316, 64275, 7260, 42067, 33663, 64339, 66291, 61385, 66310, 60436,
    66329, 61479, 64239, 66351, 2262, 66353, 66382, 60484, 66388, 60496, 46691, 66405, 66416,
    60566, 26134, 61617, 66439, 47491, 66459, 64245, 66468, 66486, 40107, 66507, 66521, 66531,
    66551, 66567, 26279, 66590, 23576, 66600, 41576, 66621, 66631, 7751, 40448, 60269, 66645,
    8449, 61338, 66671, 66681, 66694, 9660, 60413, 45669, 66716, 66731, 45327, 66742, 2934, 60922,
    38958, 45761, 66763, 66780, 66798, 66800, 61031, 64449, 45516, 24664, 61055, 66818, 66847,
    61609, 66862, 66874, 47459, 31316, 66890, 66899, 61163, 66919, 66942, 66957, 41297, 66972,
    66983, 67006, 67014, 32599, 9510, 67029, 11450, 64539, 39210, 32325, 30214, 67048, 23150,
    67058, 64578, 67073, 64593, 29038, 47655, 67094, 67111, 62269, 67126, 12460, 67145, 67162,
    67172, 67194, 67211, 67227, 67245, 67250, 62455, 23648, 67276, 67289, 67307, 67325, 67332,
    67353, 48277, 67375, 67379, 67399, 67415, 67431, 67446, 64803, 67456, 67484, 30528, 67492,
    67518, 62834, 62868, 62935, 14761, 67520, 67545, 67555, 67574, 67598, 67600, 67630, 67645,
    67663, 67665, 64850, 15506, 67693, 67705, 67721, 67741, 67759, 67768, 67784, 67803, 67821,
    67833, 67850, 67859, 67879, 27857, 67903, 67917, 67928, 16696, 67939]
private theorem eq12 : m6 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-4, -3, -3) (0, 1, 1) c12
  = m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [67958, 16822, 59132, 67980, 44416, 25181, 44444, 59200, 22403, 67986, 59405, 68013, 68022,
    68041, 59777, 68062, 17283, 68064, 59640, 59841, 63965, 64297, 64325, 29466, 68093, 7421,
    44698, 31528, 59949, 68103, 68122, 9375, 11367, 33631, 64011, 60333, 781, 32026, 68136, 8424,
    60168, 60798, 60860, 45658, 64209, 1674, 46903, 68150, 68166, 68180, 61816, 61876, 11636,
    68205, 62287, 64648, 68223, 68224, 68240, 68267, 68281, 68291, 48531]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [31747, 25019, 67958, 16822, 59132, 6857, 16923, 67980, 22487, 28885, 6929, 67986, 25141, 17283,
    68305, 34270, 68062, 68332, 64011, 68344, 64325, 68354, 68122, 29466, 68371, 31340, 32027,
    65375, 68392, 35607, 33631, 68093, 68406, 68428, 31451, 68436, 8170, 68462, 8283, 23020,
    40472, 68472, 68492, 42660, 68205, 68509, 68524, 68541, 68551, 68563, 68586, 68597]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [25007, 25019, 16822, 67980, 25181, 63879, 28404, 59405, 22667, 22403, 44354, 59777, 68354,
    67986, 34270, 68041, 17283, 7421, 8283, 29466, 68406, 64325, 44698, 68462, 65361, 65216,
    68611, 65519, 11367, 33631, 38563, 60333, 31451, 781, 32027, 68136, 68637, 60798, 60860,
    65397, 9696, 68472, 9385, 68642, 68180, 68668, 61876, 68205, 65591, 68677, 26991, 62287,
    68694, 68291, 68714, 68729, 68740, 68754, 68541, 68563]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [31747, 67958, 16822, 59132, 6857, 68783, 44416, 6929, 16923, 67980, 22487, 67986, 25141, 44183,
    22403, 59200, 44220, 68798, 64011, 68305, 68344, 64325, 68062, 68122, 32236, 29466, 68371,
    68808, 59640, 25568, 63965, 68354, 1674, 68392, 35607, 33631, 68823, 68833, 68428, 68436,
    68462, 8283, 45658, 64209, 68472, 68860, 68864, 68885, 11367, 68900, 68924, 68509, 68524,
    68941, 68541, 68947]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [16822, 63743, 25007, 63773, 22331, 33940, 59132, 25034, 25055, 63824, 22398, 28422, 63907,
    68968, 38483, 64948, 63879, 22501, 44416, 59192, 40762, 68990, 17283, 59429, 44181, 59200,
    65800, 29364, 44193, 25181, 33958, 59259, 22445, 63816, 63853, 63993, 22403, 22700, 65828,
    42033, 44354, 68064, 366, 40979, 59285, 28906, 40445, 64056, 7265, 65330, 59588, 34180, 59777,
    25440, 44503, 31825, 7056, 17178, 59824, 29185, 7316, 39855, 25316, 28394, 41021, 68993,
    59518, 32026, 28059, 69012, 60308, 60017, 65358, 69034, 59667, 59699, 69049, 68136, 59924,
    60184, 33747, 22945, 69063, 7421, 69079, 60106, 69095, 65910, 59751, 25195, 66280, 38585,
    59986, 69113, 44698, 60751, 66266, 65943, 18212, 66138, 65841, 17499, 66034, 8128, 59896,
    60141, 68637, 69132, 69141, 64163, 69160, 65213, 26408, 8732, 59650, 69182, 65361, 68041,
    69190, 69214, 31847, 60340, 60798, 65216, 2262, 60945, 46508, 65427, 60566, 69224, 66211,
    66114, 69242, 3538, 69250, 64275, 25565, 60333, 65979, 60088, 65147, 60168, 8449, 66671,
    64195, 64365, 60832, 60413, 60873, 61399, 65397, 64239, 60931, 45761, 69269, 64449, 60496,
    46691, 69287, 69303, 69320, 66251, 64518, 69338, 69351, 69369, 64539, 62004, 47170, 64578,
    62053, 47672, 69389, 60202, 40316, 38910, 69401, 66645, 8088, 69421, 60376, 61385, 1552,
    60860, 45327, 69424, 9696, 65416, 66742, 64411, 69453, 64445, 24664, 61055, 69469, 69486,
    66405, 69489, 64466, 61609, 66862, 61617, 69508, 69522, 66874, 61718, 46903, 69548, 3164,
    64489, 66899, 69558, 69568, 69597, 69604, 68180, 66507, 69620, 66234, 11367, 61816, 26279,
    61876, 61941, 69639, 69654, 69671, 26903, 60638, 23150, 69692, 60681, 64601, 61249, 66621,
    65591, 68677, 67111, 62200, 62238, 62269, 67126, 62287, 69709, 69712, 69742, 69745, 69773,
    69781, 69794, 69822, 69832, 69847, 64690, 62455, 69863, 69876, 69900, 62592, 62627, 69914,
    48156, 67379, 69929, 69941, 68729, 62687, 64803, 69958, 69974, 48649, 62844, 62868, 64821,
    62891, 69989, 14761, 70014, 70027, 70047, 70055, 63337, 70078, 70081, 70100, 70122, 65714,
    70137, 70159, 70173, 49304, 27667, 70186, 70199, 49904, 67833, 70211, 70233, 63609, 67903,
    70255, 63725, 64921, 70271, 67939]
private theorem eq17 : m6 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-4, -1, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [70275, 59089, 59106, 39784, 44138, 70293, 64974, 64992, 59296, 24047, 59543, 70314, 59233,
    42084, 7201, 65060, 65073, 60238, 59312, 59367, 65043, 59799, 59949, 42008, 59273, 70329,
    70350, 59859, 60436, 9266, 46312, 7791, 31349, 59687, 25245, 46402, 70352, 70371, 70396,
    65489, 47499, 70403, 70420, 70439, 60582, 65547, 70454, 65573, 70468, 47617, 65306, 62077,
    70493, 62371, 62444, 70505, 70520, 68740, 48531, 70531, 48634, 70547, 65754]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [70275, 70564, 22286, 64942, 25019, 63752, 70581, 64992, 70293, 42008, 70604, 22667, 63796,
    28452, 31241, 64079, 68406, 25123, 31919, 63945, 31508, 17853, 70608, 59147, 64025, 70626,
    59421, 60014, 70648, 60238, 70665, 59312, 59233, 59687, 64042, 64339, 64245, 3300, 66200,
    44444, 29466, 28573, 64269, 38563, 30965, 59797, 22860, 25587, 33663, 61338, 66099, 9385,
    3212, 47491, 68642, 40582, 64552, 65541, 70454, 47655, 12460, 67227, 67258, 70505, 68740,
    62732, 48531, 70531, 48634, 67784, 70678]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [70275, 59089, 59106, 39784, 22286, 44138, 70293, 63752, 64974, 70697, 64992, 70604, 59296,
    25019, 16941, 42084, 60014, 70608, 22588, 42008, 59166, 554, 70707, 25253, 31508, 70722,
    46312, 59312, 22667, 29466, 28573, 38563, 70737, 25381, 65043, 22860, 70350, 28097, 25245,
    40005, 64339, 46402, 70763, 70772, 70396, 68642, 65541, 65573, 70468, 10825, 70792, 70804,
    70816, 62371, 70505, 70845, 68740, 40397]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [59089, 59106, 22286, 6822, 63752, 63978, 31241, 63796, 59147, 59168, 63945, 59296, 28452,
    59312, 29466, 460, 59421, 31919, 59481, 59949, 22588, 64025, 25253, 59367, 64079, 7201, 60012,
    64042, 59713, 59233, 59982, 7791, 60048, 59687, 22860, 64134, 28685, 66310, 60436, 66099,
    47499, 64245, 60582, 64552, 64269, 59797, 42184, 70350, 64325, 64096, 33663, 64339, 70855,
    61441, 70871, 60922, 66798, 70880, 47459, 70908, 66521, 66531, 61963, 47655, 62104, 12460,
    62371, 68240, 67307, 62616, 48531, 62935, 62958, 63024, 67574, 63128, 67645, 64850]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [2, 6822, 67958, 59132, 63796, 63773, 143, 63790, 63907, 25034, 40762, 59304, 59147, 59168,
    64005, 59200, 44416, 22403, 63978, 63993, 40241, 59389, 44193, 63853, 67980, 63816, 44220,
    68064, 460, 68371, 70665, 59354, 59421, 28906, 68823, 59285, 34180, 64025, 64056, 31919,
    59233, 70926, 63892, 70942, 7538, 40949, 24231, 70954, 7265, 17853, 17864, 67986, 68808,
    60048, 60012, 59608, 28394, 63862, 63945, 65966, 40942, 64042, 70971, 64134, 70976, 70999,
    22542, 45065, 71020, 59841, 7918, 44887, 65991, 781, 42360, 71029, 59820, 63925, 59454, 71047,
    1291, 64297, 71063, 64325, 59896, 60141, 66266, 64079, 60034, 64269, 66142, 59687, 70350,
    17402, 64156, 71072, 64357, 60386, 71093, 45813, 59463, 59367, 66012, 68833, 71111, 64275,
    59797, 25725, 60340, 9660, 71130, 71148, 71164, 45658, 71179, 45800, 71190, 66184, 71207,
    71223, 59982, 60184, 68093, 65934, 59640, 64113, 66031, 25747, 60775, 71246, 29165, 60413,
    60421, 66080, 64209, 61428, 60436, 70871, 46432, 64411, 64239, 68103, 66780, 66798, 60999,
    71249, 2309, 26556, 60552, 68864, 64245, 71270, 19388, 11367, 71284, 71308, 71314, 26895,
    64552, 12000, 61218, 23576, 67058, 71336, 39297, 71358, 71360, 40448, 61338, 66681, 71381,
    66694, 64383, 60832, 71395, 71420, 45669, 46416, 71430, 45327, 61441, 1674, 60922, 38958,
    64418, 71441, 19306, 71466, 61617, 71477, 66439, 61718, 61737, 66890, 47491, 71499, 26726,
    66468, 71512, 46230, 71532, 67014, 68150, 32599, 71549, 71563, 71568, 66507, 68887, 64518,
    66590, 61901, 71594, 71612, 61963, 61977, 61992, 71631, 71632, 60582, 60616, 61197, 61210,
    60671, 61237, 11636, 66600, 71660, 71672, 71687, 47655, 62104, 71709, 71714, 71743, 62150,
    71745, 62200, 64648, 71765, 71790, 62309, 71804, 62328, 62342, 71808, 4378, 71837, 71843,
    71871, 4598, 71875, 71889, 68223, 71915, 36307, 71927, 71939, 67245, 71959, 65648, 64680,
    62455, 67272, 62478, 67289, 62497, 71979, 68240, 71988, 72003, 67332, 42862, 67379, 69929,
    68291, 72030, 72041, 64780, 72061, 72070, 64798, 72091, 37204, 64803, 48531, 37343, 62749,
    62771, 67518, 72109, 72124, 68900, 72137, 62981, 63017, 63024, 72144, 72165, 72190, 68524,
    72201, 72209, 15330, 33878, 72238, 63290, 72240, 72257, 72287, 72302, 39550, 72308, 72333,
    72351, 63395]
private theorem eq22 : m6 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-4, -3, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat := [6791]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16822, 23978, 72357, 6845, 68783, 25055, 33958, 72369, 22487, 59429, 59259, 31241, 65828,
    29364, 28422, 28452, 72396, 22286, 484, 40232, 65784, 366, 59924, 68122, 28174, 65800, 72400,
    42033, 65943, 25440, 29185, 72422, 25950, 66156, 22445, 7056, 72442, 59824, 59588, 72449,
    68305, 44503, 72477, 60873, 72486, 35607, 7751, 22915, 7791, 34579, 59859, 69421, 66800,
    66416, 66847, 72496, 72527, 72531, 66234, 11450, 10420, 72544, 67073, 67126, 72567, 72580,
    32803, 48057, 67353, 72607, 62687, 72622]
private theorem eq24 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [6791]
private theorem eq25 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [6791]
private theorem eq26 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [44109, 63743, 16822, 16862, 44138, 63824, 50323, 31765, 64948, 59192, 44181, 22793, 72634,
    59166, 50397, 59497, 22403, 64992, 59304, 63879, 59429, 59259, 40979, 42047, 72641, 17178,
    72671, 50521, 72674, 65358, 44503, 72701, 34195, 72712, 72721, 72740, 60751, 59777, 72756,
    60017, 60079, 72783, 72788, 59568, 22516, 34080, 39875, 44589, 50744, 72801, 50700, 72824,
    72832, 28477, 72856, 72877, 72883, 66065, 65147, 42084, 69113, 64307, 60216, 44933, 44828,
    38622, 66280, 1306, 65322, 44838, 65171, 72911, 65060, 72916, 45210, 59650, 59824, 72932,
    72951, 72960, 51409, 59713, 72979, 73001, 61276, 60184, 65073, 44755, 44768, 66138, 45125,
    45169, 73009, 60106, 18286, 73030, 60141, 51109, 60308, 73049, 73063, 73078, 73098, 59761,
    73114, 51284, 73135, 51447, 59924, 25245, 59986, 31349, 73141, 25565, 33763, 46402, 61395,
    73161, 73179, 45718, 73192, 71186, 73209, 73223, 73232, 46705, 65379, 73254, 73266, 66671,
    73290, 26408, 19619, 73309, 73326, 51500, 60860, 9143, 9696, 2143, 45761, 73340, 73344, 52170,
    70772, 46691, 73365, 73385, 46107, 73393, 73423, 46129, 52662, 73430, 47448, 69679, 65547,
    65564, 73446, 11626, 73460, 64195, 60356, 23274, 73483, 45323, 73488, 73514, 69453, 52086,
    73528, 52098, 65245, 65448, 70763, 24664, 46077, 73541, 53568, 9375, 69287, 70371, 73558,
    61590, 73578, 61097, 73596, 52618, 73611, 65263, 10008, 46903, 35374, 47477, 73629, 69320,
    69568, 70403, 47578, 46993, 47127, 68180, 10300, 70439, 73635, 73662, 53152, 65520, 73677,
    73695, 47170, 73702, 3538, 53364, 11692, 73720, 54294, 61249, 73731, 61327, 73753, 73773,
    73776, 73806, 46582, 73817, 53589, 52206, 46817, 69508, 73832, 73846, 65489, 3164, 66907,
    73857, 61746, 73876, 73889, 73919, 73934, 42516, 73951, 35054, 73967, 73969, 73997, 74010,
    74024, 74034, 74058, 32325, 19486, 74079, 74085, 28599, 74105, 62038, 74127, 46312, 74136,
    62053, 53444, 65591, 74144, 74160, 74179, 53481, 74198, 65469, 74223, 70396, 74224, 47433,
    61163, 74242, 74267, 74278, 74295, 69604, 74314, 74333, 65573, 74351, 62094, 74358, 74372,
    62123, 74392, 74411, 74422, 74440, 54663, 74457, 74476, 74489, 62200, 74497, 74526, 74539,
    74553, 74560, 74581, 74592, 74615, 62269, 67126, 74629, 74644, 62290, 74663, 74686, 64658,
    74703, 74716, 69712, 55034, 74735, 74748, 62371, 74760, 74773, 62419, 74784, 74807, 74826,
    74833, 13314, 62455, 74860, 74873, 74895, 74900, 62518, 74917, 74929, 74959, 55677, 27271,
    74971, 74984, 75005, 69900, 55714, 64751, 75019, 20936, 75039, 75050, 47845, 75061, 75081,
    75098, 75106, 75120, 75141, 55867, 75158, 75180, 70845, 75194, 48263, 48277, 75207, 75224,
    75242, 68729, 70520, 75254, 75273, 75286, 62687, 75298, 75314, 75334, 75352, 75363, 67458,
    75388, 75407, 75409, 27460, 56571, 75428, 70531, 56645, 75445, 48718, 62844, 75463, 64821,
    62891, 56736, 75472, 75496, 62958, 56779, 75511, 75528, 75546, 75559, 75572, 75599, 56837,
    75604, 63024, 56916, 75624, 72165, 48916, 75642, 63091, 63107, 75652, 75670, 75694, 75703,
    75720, 75734, 75748, 75772, 75785, 75795, 75808, 75834, 75847, 75861, 75878, 57367, 75897,
    75911, 75924, 75945, 70100, 75952, 33166, 75976, 75999, 76007, 76017, 15506, 57500, 57511,
    76037, 76062, 27667, 33199, 63420, 65733, 49405]
private theorem eq27c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-2, 1, -1) (0, 1, 1)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [76076, 76082, 76105, 70547, 15698, 76120, 33301, 76136, 76155, 76164, 76176, 63505, 57875,
    76197, 76215, 76236, 76249, 76257, 76282, 76292, 76315, 76322, 76340, 76353, 76378, 49904,
    76395, 76404, 76419, 76432, 76449, 76473, 76491, 76496, 76518, 76542, 76546, 76565, 76588,
    63686, 76595, 76617, 76635, 76651, 76661, 76683, 76703, 76716, 76727, 76750, 50083, 76764,
    70255, 63725, 76770, 76789, 76804, 76826, 76846, 59069, 50263]
private theorem eq27c450 : m27c0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-2, 1, -1) (0, 1,
  1) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-2, 1, -1) (0, 1, 1)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat := [6791]
private theorem eq28 : m27 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-4, 3, -1) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [70275, 59089, 70293, 39784, 33540, 25055, 25007, 70608, 38483, 23987, 64974, 33958, 28394,
    6993, 24047, 70604, 76848, 44294, 44305, 31431, 76874, 50414, 70697, 50353, 44229, 16941,
    76891, 50346, 50434, 64056, 50809, 31825, 63907, 70707, 76897, 50927, 59667, 51272, 50620,
    63892, 40445, 70350, 59751, 65043, 69079, 69182, 65361, 51474, 18233, 18045, 7201, 1291,
    59820, 69095, 51372, 7056, 28940, 60202, 23171, 50731, 50569, 60299, 65330, 59859, 69214,
    31847, 64357, 41334, 50540, 7791, 22840, 69012, 60763, 76923, 25727, 76942, 51643, 60798,
    60376, 60822, 76955, 46036, 76966, 54121, 76982, 51088, 76992, 18212, 70329, 50546, 43491,
    61293, 69401, 8449, 69160, 65213, 77008, 69421, 51671, 60873, 65397, 18515, 1627, 77036,
    77046, 77060, 77084, 69469, 77090, 42660, 60564, 54340, 53344, 64578, 77113, 39326, 60034,
    41136, 33747, 40316, 24539, 77134, 60340, 77136, 8661, 77159, 61385, 77180, 26429, 77198,
    77203, 45288, 65216, 69424, 51718, 19071, 51540, 77220, 52029, 70352, 77236, 60496, 61055,
    46025, 45597, 23094, 77253, 53640, 77277, 77287, 26623, 53652, 77300, 77321, 77338, 77356,
    61718, 77371, 77380, 53742, 68642, 77399, 20395, 26903, 60638, 53241, 70468, 77411, 69242,
    41600, 53438, 77436, 40805, 38875, 32359, 77452, 77460, 54331, 77486, 77492, 77513, 77526,
    77549, 54905, 77560, 77579, 77595, 54965, 77601, 77627, 77642, 77650, 55550, 69863, 77669,
    39465, 70505, 77682, 55831, 62592, 62627, 77697, 77718, 56451, 68740, 32968, 77735, 69974,
    57673, 77745, 77773, 77783, 77803, 77820, 57943, 77830, 77848, 77866, 58513, 65754, 58699,
    58717, 58781, 58929, 39752, 77880]
private theorem eq29 : m27 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-4, 1, -3) (0, 1, 1) c29
  = m29 := by decide +kernel
private noncomputable def c30 : List Nat :=
  [44, 30857, 25018, 77891, 24008, 22208, 59273, 77916, 526, 34160, 77933, 59216, 69034, 77946,
    64985, 44973, 50798, 44920, 77961, 41213, 77976, 47617, 3629, 77999, 68413, 78010, 61338,
    78026, 9061, 2070, 45332, 52478, 78035, 31572, 78062, 78078, 78085, 78100, 26171, 78118,
    70816, 78137, 78157, 78165]
private theorem eq30 : m29 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, 3, -5) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [25019, 77891, 63773, 22398, 22208, 33609, 22331, 63816, 16945, 78177, 78205, 29466, 33589,
    77933, 68968, 22501, 28097, 40614, 51430, 50374, 25917, 7265, 7316, 41213, 22700, 44973,
    29185, 50798, 69034, 51376, 51222, 64163, 51975, 78222, 66266, 38563, 17739, 68041, 8088,
    40005, 2070, 51853, 64466, 78100, 64481, 52730, 69224, 69558, 69654, 53254, 78118, 3629,
    70792, 70816, 78232, 55495, 31612, 78252, 78260, 56594, 48649, 40397]
private theorem eq31 : m29 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, 1, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [30857, 25018, 42312, 77891, 22208, 22331, 78276, 31234, 63816, 50473, 33609, 29404, 40614,
    16945, 59273, 34160, 69034, 78205, 22501, 18880, 28665, 78291, 526, 78177, 7265, 28097, 78317,
    64985, 78324, 41228, 25917, 78010, 78350, 77961, 41213, 78365, 2407, 78374, 60156, 68041,
    40295, 40005, 78389, 78405, 78421, 19194, 78035, 31572, 64466, 78062, 78100, 78118, 47617,
    3629, 78434, 78157, 62357, 78165, 78453, 78475, 78495, 40397]
private theorem eq32 : m29 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, 3, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [25018, 63773, 59367, 22208, 33609, 22304, 59273, 50473, 50374, 44406, 59543, 69034, 22700,
    59216, 22501, 64985, 51376, 44920, 7265, 78010, 68968, 78317, 59285, 60269, 50798, 51066,
    51142, 51222, 60436, 52730, 47617, 78374, 59389, 40861, 64275, 17739, 68041, 8088, 78026,
    51506, 51853, 51887, 51895, 64466, 78085, 78100, 69654, 60582, 53171, 53209, 53254, 78511,
    9587, 78434, 78137, 54761, 54780, 78232, 55001, 78512, 69832, 65636, 55495, 55617, 56015,
    78541, 56594, 48649]
private theorem eq33 : m29 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, 1, -5) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [70275, 22208, 70293, 42312, 25018, 77891, 39784, 25007, 77916, 70608, 30857, 64974, 38483,
    33958, 70604, 31234, 63907, 78276, 16941, 24047, 78317, 70697, 50353, 25123, 78324, 64985,
    40780, 63816, 50346, 78551, 78564, 76891, 50434, 59273, 34160, 78584, 63892, 77946, 31431,
    78205, 44560, 78598, 76848, 17359, 25294, 25419, 78010, 59667, 18233, 78614, 17194, 76897,
    18880, 78637, 22764, 78350, 78643, 78660, 44354, 23171, 44903, 44920, 69401, 78683, 69079,
    69095, 78697, 60156, 77008, 78035, 46038, 69469, 78716, 78729, 78749, 45603, 41334, 7760,
    44973, 78756, 78779, 65361, 51643, 64357, 60822, 78421, 78795, 39932, 54119, 78222, 51474,
    40541, 61293, 78815, 76923, 25727, 77136, 60798, 77961, 78817, 78365, 51671, 78847, 77046,
    31572, 77090, 78856, 3191, 78872, 78374, 3629, 7056, 59330, 28930, 76992, 60202, 38599, 41136,
    65841, 77134, 78891, 78904, 8661, 69160, 65203, 78026, 77159, 45290, 18515, 52029, 78926,
    78935, 23094, 77253, 78062, 78950, 78078, 77321, 77338, 78963, 78977, 77356, 79001, 54376,
    11102, 46919, 46210, 79014, 79027, 79042, 79057, 47142, 69242, 78118, 77113, 12052, 47617,
    2582, 77436, 79086, 26331, 32359, 77999, 79099, 77492, 77513, 79116, 79135, 79144, 77549,
    78157, 77595, 79163, 77636, 79175, 77650, 55550, 79191, 79213, 79228, 78165, 70505, 79246,
    79258, 79270, 79293, 55831, 62592, 79297, 79321, 79333, 79351, 79373, 79390, 78475, 79404,
    79421, 79425, 58929]
private theorem eq34 : m27 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-4, 3, -3) (0, 1, 1) c34
  = m34 := by decide +kernel
private noncomputable def c35 : List Nat := [6791]
private theorem eq35 : m34 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, 7, -5) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [79444, 6973, 30921, 526, 64056, 79462, 31825, 40861, 44294, 28097, 17040, 29404, 40614, 59751,
    25055, 25195, 70707, 50809, 78389, 79487, 18212, 38573, 18045, 18406, 30901, 8449, 41213,
    78405, 61385, 77399, 2407, 26903, 79495, 79513, 53438, 79521, 55617, 77669, 77682, 79537,
    77697, 57943, 79555]
private theorem eq36 : m34 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, 5, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [6791]
private theorem eq37 : m34 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, 7, -7) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [44, 59089, 24008, 526, 44294, 44229, 44387, 25278, 50809, 59751, 79569, 79585, 79614, 61338,
    60376, 18212, 33747, 45095, 59859, 79624, 77203, 79645, 53626, 79653, 26171, 77399, 53438,
    79671, 77682, 77697, 49711, 50108]
private theorem eq38 : m34 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, 5, -5) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [44, 59089, 40409, 64933, 22208, 25018, 77916, 44294, 59216, 24047, 64974, 64985, 44406, 41998,
    50434, 59273, 59367, 79691, 50422, 44220, 50353, 59389, 78317, 50414, 44229, 59330, 50620,
    44635, 51460, 79710, 59588, 50798, 78010, 59543, 51272, 59841, 65199, 7975, 31944, 60088,
    59896, 60202, 18233, 44973, 44920, 44698, 76992, 7791, 18045, 60269, 60299, 59859, 46220,
    79725, 61293, 50569, 7201, 65330, 78637, 59820, 65361, 51222, 60873, 51718, 61531, 79585,
    46797, 79734, 52715, 46919, 11238, 47617, 51474, 50964, 993, 7224, 79745, 60822, 60413, 60421,
    70855, 79768, 52031, 79781, 51806, 45438, 79805, 64445, 45516, 60496, 61055, 46036, 66874,
    53652, 53695, 78963, 79818, 52700, 65508, 35406, 79834, 77399, 79852, 45041, 44985, 51643,
    61338, 79858, 79886, 60798, 79889, 51514, 60376, 9061, 1534, 79918, 77198, 45658, 1627, 68357,
    60436, 45332, 60911, 45381, 79931, 79937, 60989, 45899, 52492, 79960, 46740, 79971, 79987,
    61553, 46112, 80004, 80016, 61578, 52655, 47397, 77321, 54378, 47459, 80036, 80060, 53767,
    41556, 54229, 18844, 38875, 54331, 80075, 77486, 54905, 77595, 80083, 54965, 55001, 55022,
    79526, 80099, 62558, 62575, 77682, 80127, 47766, 80139, 55831, 62592, 47954, 80156, 80175,
    80183, 48091, 80194, 80215, 77718, 80235, 80242, 80263, 80284, 48649, 80298, 80309, 80331,
    48694, 48751, 80339, 80362, 80370, 80398, 80414, 62868, 80420, 80443, 80463, 80478, 80485,
    48826, 33038, 80499, 80526, 80535, 80550, 80567, 80584, 80606, 80615, 80631, 57986, 80640,
    50108, 80664, 58929]
private theorem eq39 : m27 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-4, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private noncomputable def c40 : List Nat :=
  [31752, 72359, 44269, 24008, 39816, 44117, 44151, 33586, 80686, 17256, 44385, 76848, 44647,
    44602, 7823, 80701, 80709, 44558, 68993, 80721, 76891, 44495, 44192, 65043, 25727, 39854,
    45632, 23171, 46399, 80751, 38730, 80762, 80774, 80788, 42660, 45573, 80801, 45085, 45603,
    79614, 24124, 45009, 45095, 44856, 45065, 60283, 60012, 41023, 80816, 61477, 45395, 80833,
    80849, 45911, 80877, 46630, 77090, 80883, 80896, 80917, 80930, 60564, 33803, 10963, 80956,
    80966, 46867, 80989, 47509, 52730, 47655, 62587, 47872, 48549, 81004, 81010, 81028]
private theorem eq40 : m39 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, 3, -1) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [39784, 50284, 28394, 39816, 33540, 25055, 40762, 64056, 25007, 38483, 50302, 7056, 50473,
    50809, 17283, 65135, 50927, 76891, 59285, 23171, 25727, 50644, 51194, 33958, 18212, 41136,
    65043, 41021, 69079, 81045, 28906, 22840, 60283, 80721, 69095, 31847, 59751, 65216, 51540,
    61477, 70352, 52190, 42660, 61718, 52730, 52813, 41334, 50540, 7464, 33747, 42414, 8449,
    77136, 51913, 69160, 65213, 51669, 64411, 46508, 51778, 34789, 69469, 51853, 51887, 23094,
    60566, 52583, 81063, 61682, 53699, 69303, 52227, 77380, 53344, 77113, 41600, 53438, 77436,
    32359, 77549, 54977, 70493, 69863, 55617, 81073, 62616, 62785, 56665, 56713, 63006, 56886,
    63464, 57943]
private theorem eq41 : m39 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, 1, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [70275, 70293, 39784, 70608, 40780, 24008, 70604, 70697, 44387, 44602, 50809, 44558, 80721,
    63907, 22304, 50927, 78683, 59751, 76891, 7056, 45603, 79614, 28930, 38910, 25727, 69079,
    69095, 80774, 31847, 51540, 42660, 45573, 78118, 77999, 80709, 23171, 33747, 70329, 45095,
    78815, 38730, 45065, 76923, 8449, 79624, 77136, 69160, 65203, 77008, 77961, 51958, 51671,
    64357, 77220, 77090, 80896, 51887, 23094, 60564, 78062, 77356, 77380, 12052, 41578, 81100,
    53438, 81108, 40805, 32359, 47655, 77549, 78157, 78165, 70505, 81125, 49711]
private theorem eq42 : m39 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, 3, -3) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [31752, 72359, 44269, 50284, 59168, 39816, 28394, 50302, 33586, 81137, 44647, 44602, 17256,
    50644, 39854, 50927, 80721, 223, 81045, 59285, 59875, 81159, 45636, 51540, 40533, 46399,
    38730, 59687, 60245, 31847, 80788, 45669, 81176, 61477, 52190, 51887, 81193, 60552, 81209,
    81229, 33803, 50540, 45009, 45095, 45065, 60283, 60012, 65135, 45395, 80849, 80877, 61718,
    81237, 47509, 52730, 26719, 46972, 81249, 53344, 81275, 46331, 81290, 60730, 62587, 47872,
    62616, 81301, 57785]
private theorem eq43 : m39 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-8, 1, -1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [6791]
private theorem eq44 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-2, -1, 1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (0,1,3) (-4,3,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (0,1,3) (-4,1,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (0,1,3) (-4,3,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (0,1,3) (-4,1,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done1 : Certified 17 23 dirs17 dirs23 (0,1,3) (-2,1,1) (0,1,1) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-1,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-3,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-1,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-3,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (0,1,3) (-4,-1,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-5,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-7,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-5,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-7,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (0,1,3) (-4,-3,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-1,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-3,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-1,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-3,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (0,1,3) (-4,-1,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-5,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-7,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-5,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,-7,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 23 dirs17 dirs23 (0,1,3) (-4,-3,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 17 23 dirs17 dirs23 (0,1,3) (-2,-1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done28 : Certified 17 23 dirs17 dirs23 (0,1,3) (-4,3,-1) (0,1,1) R00.union m27 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done30 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,3,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,1,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,3,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,1,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq33
    sp33
private theorem done29 : Certified 17 23 dirs17 dirs23 (0,1,3) (-4,1,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,7,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,5,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,7,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,5,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done34 : Certified 17 23 dirs17 dirs23 (0,1,3) (-4,3,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done40 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,3,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,1,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,3,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 23 dirs17 dirs23 (0,1,3) (-8,1,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done39 : Certified 17 23 dirs17 dirs23 (0,1,3) (-4,1,-1) (0,1,1) R00.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq39 done40 done41
    done42 done43
private theorem done27 : Certified 17 23 dirs17 dirs23 (0,1,3) (-2,1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done34 done39
private theorem done44 : Certified 17 23 dirs17 dirs23 (0,1,3) (-2,-1,1) (0,1,1) R00.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done0 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,0,0) (0,1,1) R00.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done44

theorem complete : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,0,0) (0,1,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo2.R00.NegX

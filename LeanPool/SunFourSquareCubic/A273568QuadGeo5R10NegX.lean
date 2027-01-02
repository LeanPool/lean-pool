/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R10Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R10.NegX
/-- Packed bitset 0 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask0 : Nat := sunMask% [
  "f0af06ff4ffff27f26fc0f14f18f04f22f27f00f84f9ff8cf88ffcffefaef82f2fff8f9cfffffff8ff8cff",
  "9f15f00f84f22f3fffff66ff1f15f21f84f8cf8effefefffffeeffdffffbefaeffcfccffcfccfffffffacf",
  "8cfaefaef8df8dffcf9cfffffff9ff8cf9df9ffaefaefccf9ffaffaef9df9dfbdffdf48f26ff6f6ff2ff26",
  "fd1f15f9ff8cf00f0cf04f04fffffffcffcdfaafafffffffff0f5ffffffff1fff4f11fdff44fc4f00f1ffa",
  "ff27f51f15fe4fc4f08f4fffff4ff2ff2ffe2f3ff30f0fff2f2ff40f8ff32f2ffcaf8ffaafaffc4f4fff8f",
  "1ffffffff0ff0ff11f5ff00f9ff4ff5ffafffff11f9ffacf8ff6ff47ffef6ff2af66feaf54f38ff4fa8f4f",
  "f28f44f38f54facfccfbafeefa8fedff8f54fffffff2ff44f3bf55fa8fccff9ffffaff66f39f55fa8fc4f5",
  "eff7ff6ffff76ff6fd6ff4f56ff4fffffff56ff4fdeffcfdeffcffeffffd6ff5ffeffcfffffff5fff4f57f",
  "f5ffffffff6ffffffff6fdfffff76ffff6ef66ff6f6ff2af26feafbef72f26f22f26f22f26ff2f26feafae",
  "fffffffe2f27ff2f36g10/36f33f37f22fa6fa6f3ffafff6f33f37f22faff4cf66ff6feff62f2ffe3f36f5",
  "1f04f40f0cfc8f8cfffffffe8f8efeaffefc0f05ff0f14fffffff7ff77ff5f55ff0f84f40fdffffffff51f",
  "15f60ff4feef66ff4f4fff7f77fffffffdcf46fffffffc4f44fd7f55fecfccffefeffc4fffffcfdcffffff",
  "fdff55fd5f55fc4fc4fe4f5ffeff66fd5f55fe4fc4f48f0fff4f4ff72f2ffc4f5ff7ff2g14/51f0ffc8f8f",
  "febfeffcffffff0f3ffffffff4ff0ff55f5ffcff8ff40f1ffeffaffd9f9ff7ff8ff99f17ffcf6fff6f66fc",
  "1f14ff0f04f00f0cf00f14f10f24f88f8cfaafaff91f15ff8f1ffffffff0ff44f19f15f80f84f00f1ffeff",
  "26f99f9ff21f84f08f26ff5f4ff33f37fc0ff4f11f15f00f04f00f0cf1ff04f8ff8cfaafaff80f05ffff14",
  "fffffff0ff04f11f1ff22fa6f04ffffaffaefffffffa8f8cf88fbfff4f5fff2f3ffc0f1ff18f1ff44fdff8",
  "0f1ff15f1ff88f9ffaffbffa0f1fff0f1ffffffffcff5ff11ffff44ffff10f1ffeff7ff91f1ff20fdff08f",
  "06ffcf4ff2afa6fc8f34f1af05ffff15f2af2ef98f8cfaaffcfaafffffaf27ffaf36g13/19f95f48f84f08",
  "ffffbff37f19f1dff8f86fcef47ff4f4ffffffffc4f56fd4f44fd4f44fd4f44fd5f44fffffffeefeefc4f4",
  "5ff4f54fffffffcff4ffffffffc4fc4fc4f5ffeffeefd5f55fe4fc5f19ff7ff6f6ff2af26fc8f55f10f14f",
  "51f15f40f06f54f46g13/80f45ff0f14fffffffaff26f11ff5f22fa6f00f5ffag17/4cf86ff4fcff66ff6f",
  "fff94ff5f95f44f94fffffff77ff7g13/e4f85ff6fb6fffffff4ff84fddf9ff44ff4f5ff9ffeffa6ff5f95",
  "f64f84f0ff2effff4fffff26fcff94f9ff04f2ff44f0ff04f1ff04f9ff8ffaffaef9ff0dffff14g13/1ff1",
  "5f1ff95f0ff1ffaff66f3ff37f2ff84f3bf17ff7f5ff33f37ff3ff5fb3f15f33f15f33f15fffffffbbfbdf",
  "bbffffb3f15ff3f15fffffff3ff55f3ff15fffffff33f1ffbff37fffffffbbf9df7ef66ff4f4ff66f67fc4",
  "f54f56fc4fc4f44fc5f44fd4f5cfccfccfeefeefc4fc5g13/4ff46fffffff55fd5f44f5ffeff66f55fdff7",
  "4fc4ffffffffdf5fff3f37ff5f55f51f15ff1f97f11f15f3ff37f99f9dfbbfbff91f15ff5f15g10/15f11f",
  "15f55fd5f91f9ffbff37f11f17ffffbdg121/08fc6ff5fdffe6fe6fd1f97f10f86fabfaef31f97f10ffff8",
  "8f9ffeefeefa0ff7ff1fb7fffffff0ff86f9df9ff4cfcef46fdffbffbff11ff7f20f86g120/"]

/-- Packed bitset 1 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask1 : Nat := sunMask% [
  "f0af06ff4ffff27f26fc0f14f10f04f22f27f00f04f9ff8cf88ffcffefaef82f2fff8f9cfffffff8ff8cff",
  "1f15f00f84f22f3fffff66ff1f15f21f84f8cf8effefefffffeeffdffffbefaeffcfccffcfccfffffffacf",
  "8cfaefaef8df8dffcf9cfffffff9ff8cf9df9ffaefaefccf9ffaffaef9df9dfbdffdf48f26ff6f6ff2ff26",
  "fd1f15f9ff8cf00f04f04f04fffffffcffcdfaafafffffffff0f5ffffffff1fff4f11f5ff44fc4f00f1ffa",
  "ff27f51f15f64fc4f08f4fffff4ff2ff2ffe2f3ff30f0fff2f2ff40f0ff32f2ffcaf8ffaafaffc4f4fff0f",
  "1ffffffff0ff0ff11f5ff00f9ff4ff5ffafffff11f1ffacf8ff6ff47ffef6ff2af66feaf54f38ff4f28f4f",
  "f28f44f38f54facfccfbafeefa8fedff8f54fffffff2ff44f3bf55fa8fccff9ffffaff66f39f55f28fc4f5",
  "eff7ff6ffff76ff6fd6ff4f56ff4fffffff56ff4fdeffcfdeffcffeffffd6ff5ffeffcfffffff5fff4f57f",
  "f5ffffffff6ffffffff6fdfffff76ffff6ef66ff6f6ff22f26feafbef72f26f22f26f22f26ff2f26feafae",
  "fffffffe2f27ff2f36g10/36f33f37f22fa6f26f3ffafff6f33f37f22faff4cf66ff6f6ff62f2ffe3f36f5",
  "1f04f40f04fc8f8cfffffffe8f8efeaffefc0f05ff0f14fffffff7ff77ff5f55ff0f84f40f5ffffffff51f",
  "15f60ff4feef66ff4f4fff7f77fffffffd4f46fffffffc4f44fd7f55fecfccffefeffc4fffffcfdcffffff",
  "fdff55fd5f55fc4fc4fe4f5ffeff66fd5f55fe4fc4f48f0fff4f4ff72f2ffc4f5ff7ff2g14/51f0ffc8f8f",
  "febfeffcffffff0f3ffffffff4ff0ff55f5ffcff8ff40f1ffeffaffd9f9ff7ff8ff19f17ff4f6fff6f66fc",
  "1f14ff0f04f00f04f00f14f10f24f88f8cfaafaff91f15ff0f1ffffffff0ff44f11f15f00f84f00f1ffeff",
  "26f99f9ff21f84f08f26ff5f4ff33f37fc0ff4f11f15f00f04f00f04f1ff04f8ff8cfaafaff80f05ffff14",
  "fffffff0ff04f11f1ff22fa6f04ffffaffaefffffffa8f8cf88fbfff4f5fff2f3ffc0f1ff10f1ff44f5ff0",
  "0f1ff15f1ff88f9ffaffbffa0f1fff0f1ffffffff4ff5ff11ffff44ffff10f1ffeff7ff11f1ff20fdff08f",
  "06ffcf4ff2af26fc8f34f1af05ffff15f2af26f98f8cfaaffcfaafffffaf27ffaf36g13/19f15f48f84f08",
  "ffffbff37f19f15ff8f86fcef47ff4f4ffffffffc4f56fd4f44fd4f44fd4f44fd5f44fffffffeefeefc4f4",
  "5ff4f54fffffffcff4ffffffffc4fc4fc4f5ffeffeefd5f55fe4fc5f19ff7ff6f6ff22f26fc0f55f10f14f",
  "51f15f40f06f54f46g13/80f45ff0f14fffffff2ff26f11ff5f22fa6f00f5ffag17/4cf86ff4fcff66ff6f",
  "fff94ff5f95f44f94fffffff77ff7g13/e4f85ff6fb6fffffff4ff84fddf9ff44ff4f5ff9ffeffa6ff5f95",
  "f64f84f0ff26ffff4fffff26fcff14f1ff04f2ff44f0ff04f1ff04f9ff8ffaffaef9ff05ffff14g13/1ff1",
  "5f1ff95f0ff1ffaff66f3ff37f2ff84f3bf17ff7f5ff33f37ff3ff5f33f15f33f15f33f15fffffffbbfbdf",
  "bbffffb3f15ff3f15fffffff3ff55f3ff15fffffff33f1ffbff37fffffffbbf9df7ef66ff4f4ff66f67fc4",
  "f54f56f44f44f44f45f44f54f54fccfccfeefeefc4f45g13/4ff46fffffff55fd5f44f5ffeff66f55f5ff7",
  "4fc4ffffffff5f5ff73f37ff5f55f51f15ff1f17f11f15f3ff37f99f9dfbbfbff91f15ff5f15g10/15f11f",
  "15f55fd5f11f1ffbff37f11f17ffffb5g121/08fc6ff5fdff66fe6fd1f97f10f86fabfaef31f97f10ffff8",
  "8f9ffeefeefa0ff7ff1fb7fffffff0ff86f9df9ff44fc6f46fdffbffb7f11ff7f20f86g120/"]

/-- Packed bitset 2 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask2 : Nat := sunMask% [
  "feag11/7f7effffbg11/3g14/cfffcffffffff3f3ffffffdfffffffefffffffff5fdag17/7f35ffffbg122",
  "/d9g17/bg16/edg64/eg11/effffffbg13/7fffbfbfffffffffbf3ff7g11/dg12/7fffffff9ffffffff7ff",
  "7fff9fdfff3f9g17/dg44/7g15/dg17/5fffffff7fffffffff7fffffdg23/7fdg35/dfffffffffdg31/7ff",
  "f7ff7ff5g17/7fffffff7g18/af6ffeafbffffffff7bf3fffffffffbf3fffffafffffffffbf3fffffb7g11",
  "/6ffffffffafaffffffffefffeffff37f7ffaffccg11/6fbfffffbfffffffffdfbffeefbffffffffeffbef",
  "fffffff7f37g16/77ff5f55ff6f94g16/9dfffff6feeffeg41/dfffffdg17/dg11/7fffffffeeg14/7g14/",
  "efcfffffffff7f7fffeg25/7fffffeg17/7g11/eg23/efffffdfffffffffbg11/6ffeffbg10/7bf3fff2ff",
  "fffbfbffeffag17/bffffffff6ff6fffbf37feffe6ffffbffeffe6g14/afeg15/bg10/7fffff6afeg12/ef",
  "fffffffbfb7ffffb7fffffff6fff6ffffffffaffef7fffffeffaeg10/bg15/bfbfffffbfffffffffdfffff",
  "3f1fffff1fffffbfffffffff3f3g21/bfffff7fffffff3fffffffff3f9ffffffffcffceg10/affeffbg23/",
  "bffeg14/bfffffbg17/9dfcffccfdffffffffbfffff9dffffaefcefcg32/d6f4g29/5ffffffffeff6fffff",
  "fffcefcefdff5ffeffeeff7f5ffeffe7fddg13/affeg11/5ffbff45fdg21/7g16/effeffffffff67fbffdf",
  "fdg21/cfceg11/eg64/eg35/eeg19/eg14/7ff6ffafffff3g17/bfffff7g20/7ffbfffff3g14/effag15/3",
  "g23/3f7g11/bdffffffff3fb7ffff35fffffff7ff7fffffbdg10/bg33/6f7g15/dfffff5f7fffdffdg14/7",
  "g19/7g27/7g23/bfbg15/9fbfff9f9fffffbffdfffdffffffffbfbfffff9g15/9f9dffffddg10/bfffffdf",
  "ffffbg123/afeeffffffffefefffbg11/bfbff7bg10/cg20/b7g10/efffffbff5efdef5ffdfffffbfffbff",
  "ff6ffe6g120/"]

/-- Packed bitset 3 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask3 : Nat := sunMask% [
  "feg47/cg41/dg149/d9g133/7g20/7g11/dg32/7fffbfffffbfdg17/dg213/7g47/af6ffeeg23/bf3g45/b",
  "faffffffffeg14/effccg34/eg11/eg14/7g27/efdg267/bg11/6g23/3fffffbfbfffffag29/6fffbf3fff",
  "ffefffffbg23/eg32/6ffeg23/bg27/eg10/effbg27/bfbg21/3f3g23/bg21/bg13/3fffffffff3g25/bg4",
  "7/bg41/bfffffdg45/7f6g50/cefcffffffffeffffff7fdfffffeffdg17/eg17/6g44/effffffffeffbffd",
  "ffdg21/cfeg77/eg35/eg20/eg17/effafffffbg47/bfffff3g33/7g23/7f7g11/bg11/bg17/7g17/bg33/",
  "6g29/dg65/7g23/bfbg21/bfbfffffbg17/bg41/bfffffdg129/afefffffffffefeg20/7bg10/cg38/bffd",
  "ffdff7ffdfffffffffbfffffffeg121/"]

/-- Packed bitset 4 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask4 : Nat := sunMask% [
  "g14/7fffffffbg30/cffffffff7f7g24/dffeg19/bg128/d9g17/bg101/bg13/7fffbfbg59/7fffbfffffb",
  "fbg78/dg113/dg41/dg44/af6fffafbg21/bg47/bfag23/eg17/bfffffbg17/bg11/beffffffff7f3g27/e",
  "f9g24/effeffeg47/dg188/bg17/bg17/bfffffbfffffffag29/6fffbfffffffeg12/eg32/bg17/bg14/ef",
  "fffffffbfbg18/effffffffag13/beg26/bfbfffffbg17/bg11/bfffffffffbfbg21/bg23/3g10/dffeg11",
  "/eg95/ddffffffffefeg35/eg50/dffcg15/7fdfffffeg17/ag65/effffffff7ffbg27/cfeg155/ag50/7f",
  "fbg23/eg15/7g37/bdffffffff7fbg17/7g51/7f7g27/dffdg14/7g19/7g27/7g23/bfbg36/dffffffffbf",
  "bg21/df9fffffdg11/bfffffdg176/dg41/5ffdg145/"]

/-- Packed bitset 5 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask5 : Nat := sunMask% [
  "ffff3ffffffffeff3ffdff3fffff3ffffffffcg11/cffffffffbffcg26/bffdffbffeff3g11/bffffffffd",
  "ffcg11/efffdfffffffbfffffffffdfcffffffffaffafffffaff8ffffffffbffffffff9ffcff9dfdfffffa",
  "ffffffffaffbfffffffffdffff59g10/2ff2ffd1f1fffff9ffffffff45f6ffffffffcffefffffaffffffff",
  "fdfdffffffff1g17/03f1ffbfffff55fdfff5fcff1ff5g11/3fffbf3fff1f1ffffffff73fbfffffbffdbfb",
  "fffffbffdff5fff9fbffffffff9ff9ff51f5ff9bf9fffff5ffffffff5ffdg20/7g12/dg11/dfffffdfffff",
  "dg17/dg16/7g23/7dg10/dg17/dffffff7g22/dg11/dg17/dfffffd7g11/7g10/dffffff7ffff7ff6fffff",
  "fff2bf2ffebfbfffbf2ffffffffabf6fffff6ffeffeg15/bfbg11/3ff7fffffaffaffaffbffafffff7bfff",
  "ffffaff5df7ffffffffefffffe7g16/cdfdffffffffeg11/eff7fffffdg15/5f5fffffdff4ffdffffffff7",
  "5fdfff5g245/9f3fffffffff7f6fff1f7fff1fafffffffff3fbfff1f2fff9fafffffbfffff3fff9fbg11/6",
  "fff9fffffbfafff3f3fffff3fffffffff5faff3ff2ffffffff33f3ffebfffff3f3ffffffff23f6ffffffff",
  "bffbfffffag11/bffffffff3ff3ffffffffabffffa7g19/ag15/3f3ffc1f1fff9f1ffffffff81f1fffffff",
  "f99fffffffbffaff1fffdf9ffffffffcfffff33ffffcfffff13f1ffefffffdff9fff5fdffdff8g11/affdf",
  "fbfffffag35/bfffffbg26/dffffffffbffdff9g11/6g14/c5f5fffdfcg11/6g17/effcff4fffdg22/cffc",
  "ffffffffefffffd5fdfff7fcff19g10/2bf6ffcff5fff1f1ffffffff4df4fff5f4g14/8ff4g14/aff2ffff",
  "ffffabfaff47g23/df8ffffffff6g14/9g15/7g16/eff9fffffbffffffff7ff9fffdf9ffffffff7ff9ffef",
  "fffff5fffffdf8ff3ff2g11/3ffeffbfffff7ffffffffaff2fffffag11/affbff3fffffbg26/7ff3ffafff",
  "ff7ffbg20/77fbfff7fffff7f3ffffffff37f3g20/bff3g14/3ff7ff7ff7g11/3fffffbg11/bfffff7ffff",
  "fffff7f7fffdf7fff7g17/dfffffdg59/5fffff5g17/3f3fffdfdfff1f9g17/3fffbfbfffffbff9ff1fffd",
  "fbg11/9ff11f1ffffffffb3f9ffbff3fff5fdfffffbg122/39fcffffffffeffefff9f9fff7fcffffffff33",
  "fbfff1ffff99fbfffffeffaffffffdg10/0ff8ffbffbffdffdffe7fdffbffbff53fffff5feg121/"]

/-- Packed bitset 6 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask6 : Nat := sunMask% [
  "g13/eg35/cg41/dg149/ddg10/effafffbfffffff9ffffffffeffeffffffffeffeg26/dg18/bf9ffffffff",
  "fdfffffffeffdg14/7fffbfbfff3fbffffffff7g11/dbg31/9fffbfffffbf9g17/dg51/dfffffdg59/dg10",
  "/dg24/7g52/dffffff7g46/bbf6ffebfbfffbfbg17/7ffeffeg38/effaffbg20/effddg10/eg23/eg11/eg",
  "14/7g21/5f5ffffffffdffdg263/bfffffffff7fffffbfffff7fbfffffffff3fbfffbfffffbfag11/3g17/",
  "6fffbfffffffefffbfbg20/bffag21/7g10/67f6g38/3g54/bfbfffffbfffbg11/3f3fffffffff9g13/bg2",
  "1/bg11/3f1g20/dffbg11/bfffffbfffffbg35/bg32/dffffffffbfffff9g11/eg35/6g53/cg15/5fdffff",
  "feff9g11/abffffeffffff1fdffffffff6g23/ag17/affaffffffffabfbff57g23/dfag23/bg35/bg17/9g",
  "17/9fffffffffdfffffffeg20/eg17/affeg20/bg38/7g33/7g11/7fbg32/bff3g14/bg20/bfffffbg27/7",
  "f7fffffffff7g17/dfffffdg59/5g23/bfbfffffffff9f9g17/bfffbfbg11/bg21/9f9ffffffffbbfbffbf",
  "fbfffffdg131/effffffffeffefffbfffffffdffffffff3bg10/9bg28/8ffaffffffffdffdfffffdffbfff",
  "fffbfffffffeg121/"]

/-- Packed bitset 7 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask7 : Nat := sunMask% [
  "ffff7g11/7fffff7fffff7g71/7g80/eg41/eg17/5dg10/7ff7fffdf5fffffdffffffff7ff7ffffffffdg2",
  "9/5g17/7ff7fffffffffdfdffffffff5g14/7fffff7fffff5ffffffff7g11/dg32/dff7ff7fffffdg17/dg",
  "33/dg17/dfffffdg59/dg10/dg17/dg29/dg11/dg17/dfffffdg155/dff7ffffffffeg23/eg11/eg14/7g2",
  "1/df5g291/dfffffdg17/dfffffdg35/dg172/ddf5fffff5g11/7fffffffffdg13/dg20/7g11/7ff7g11/d",
  "ffffffffdffdg107/dg11/6g14/ddf5g17/6g20/cff5g29/cg15/dg10/5dg10/6fffffdff5fffdf5ffffff",
  "ff6ffffffff6g14/cff5g14/eff6g116/7ffffffdg23/dg13/eg11/7g11/7ffffffffeff6g23/7g32/7g86",
  "/7g59/7g11/7fffdg23/dfffffdg59/dg25/7fffdfdfffdfdg17/7g17/7g17/dff5df5g17/7fffdfdg128/",
  "7dfcffffffffeffefffdfffffffdffffffff7ffffffdffffddg10/eg17/cffcg11/dg23/eg121/"]

/-- Packed bitset 8 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask8 : Nat := sunMask% [
  "g22/3fffffbg59/bfffffbfffff3g11/bg128/dg14/bfffff9fffff9g20/dg29/dg17/dff9g20/1ff7g11/",
  "7fffff3g14/7g11/dffbg11/dg14/bff9ff7ffffffff9g17/dg128/dg17/dg41/dg17/dg41/7ff6fffffff",
  "faff6ffeffbfffffbffffffffbg44/3g11/affbfffffag14/eff5ff7ffffffffeg23/eg11/eg14/7g23/5f",
  "fffffff5ffdg263/bg23/bg11/bg11/ag11/3g17/6g17/bg17/eg140/dff1fffffbffffffffbff3fffffff",
  "fbg11/bff9g20/3g11/1ff1g20/dg95/dg14/dg11/6g14/eff5g17/6g20/eff5g29/cg17/dfffffeff1g11",
  "/aff6ffcff7fffff9ffffffff6ffffffff7g14/8ff5g14/aff2g11/affdg143/7g14/7ffeg17/eff6g56/7",
  "ff7g59/3g20/bff3g14/3ff7g17/bfffffbg17/7g11/7g347/effffffffeffefffff9fffffdffffffff3ff",
  "bffffffff9g29/0ff8ffbffbfffffdfffffdffbg14/eg121/"]

/-- Packed bitset 9 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask9 : Nat := sunMask% [
  "g13/efffffdg17/cg11/eg47/eg23/dg59/eg17/dfffffdg17/eg17/ddg10/7ff7ffddfffffffdffffffff",
  "7dg29/dfdffffffff5g17/7ff7ffffffff5dg10/dg35/7g30/dg10/dfffff7g23/5g23/7g12/dg11/dffff",
  "fdg23/dg16/7g24/dg10/dg17/dg59/dg53/7ff6ffeffffffff6ffffffffeffeffffffffeffeg29/7ff7ff",
  "ffffffeffeg20/effddg10/efffffeg17/cdfdffffffffeg36/dfdfffffdg15/dfdg275/eg17/7fffffeg2",
  "9/6g11/efffff7fffff7g11/eg137/7fffdfdfffff7g11/5g27/dfdg29/7g11/dffffffffdffdg104/dg14",
  "/eg14/edfdfffdfcg11/6g27/dg25/cffffffffeffffffdfdfffffeffddg10/6fffffcffffffdg10/4dfff",
  "ffdg16/eg17/eg17/6g50/dg81/dfffffffeg20/eg17/effeg59/7ffffffff7g23/7g126/dg23/dg65/dg2",
  "5/7fffdfdfffdfdg17/7g38/5dfdg17/7fffffdg129/dg10/effffffdg16/7g41/cg17/eg11/5g130/"]

/-- Packed bitset 10 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask10 : Nat := sunMask% [
  "ffefafffffffff7fffffff3g17/afffffffff9g13/7g17/cfffff1fff8f8fff3f3fffff7fff5f9fff7g124",
  "/ddg13/afffbg16/effaffffffffdffcg33/9ffffcdfcfff9f9ffeffffffdfffffffeff9dg13/7fff7f3g1",
  "4/77g10/dff9g11/dg17/bfffdfdff9ff9g17/dg15/efffffbfffffag23/9fffffdg10/bg36/9ffffbffff",
  "ffdg10/dffffff6g11/eg17/7g22/dg54/7fffffefefffffefffaf6ffeafbg14/bbf3g20/eff3g17/3ffff",
  "fffffafaffbffbffag12/efeffdcg13/bfffffbg14/effbffffffffeffbg11/3g27/df9ff55fdg15/7ffff",
  "fefefffffeg39/dfdg29/5fffff7ffdcfcfffff7g140/bffbg14/ebg16/b3f3fffbffffabfaffffffffbff",
  "3g17/6fffbg11/bfbffeffffffbfffff7fefffffefffffefffffffff3g16/6bf2ffffffffeffcffffffffb",
  "ff9g21/bf9fffafaff37ffffaffbfffffffffefefffffffff7fffffbfbfffff3g14/b3f3ffffffff99f9g1",
  "1/9g17/5fffbg10/11f1fffffffff1fffff7ffffdcfafffffffffafaffeafbg15/bfbfffdfffffbg13/bg2",
  "1/bfbffffffffd9fffffffbfff9f9fffefffffefefff6fefffffffff6f7g17/6g20/eff5g26/cefcffd5f5",
  "fffffffff7fdfff6feff9ffffffffefffaf2ffeff7g14/67g22/8ff5g17/2fff9ffffaafaff55f5g21/cfa",
  "fffefeg11/bg41/9g17/9fffffffffcfffffff9fffffffffdfffffefeffbffffffffefffff6ffeg17/effe",
  "g20/bg29/bfffff3ff7g17/eg15/7f3g21/7f3ffffffffbffbffffffffbff3g17/7g17/9ffbffbg27/7f7f",
  "ff7g17/7f7fffdg37/7ffffffffddg17/5g253/eg11/eg20/7g11/dffdg29/cffffffffdffdff7ffdg17/e",
  "g121/"]

/-- Packed bitset 11 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask11 : Nat := sunMask% [
  "g14/7fffffff3g41/7g17/dfffff5fffag17/7f9g129/dg17/bg16/eg53/cg11/eg32/7fff7fbg14/7g44/",
  "bg11/bg206/dg60/efefffffffffaf6ffeafbg69/afaffffffffeg14/efffcg13/bfffffbg14/effbfffff",
  "fffeffbg11/3g29/bff7g24/eg88/deg287/bg16/6bg53/affff7g36/bfbfffff3g17/3g11/bg11/bg21/b",
  "g13/1fffffffff3g13/ag11/affeffbg41/bg23/bffffffffdffffffffbfffff9fffffffffefeg35/6g23/",
  "5g26/dfffffdff5fffffffff7fdfffffeg15/efeffeg17/eg23/dffdg17/afffdffffeefaffdffdg21/eg8",
  "9/eg43/6ffeg17/effeg59/7g17/eg15/7g23/7f7g11/bg11/bg17/7g17/bg33/7f7g27/dg37/7g27/7g25",
  "3/eg11/eg20/7g11/dg32/effffffffdfffff7g142/"]

/-- Packed bitset 12 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask12 : Nat := sunMask% [
  "g22/3g17/bg47/1fffffbg17/bg143/ag20/effaffffffffdffeg47/9ffeg32/7fffff3g14/7g14/bg29/b",
  "g11/bg128/bg77/dg62/eg11/6ffeffbg59/3g11/affbffbffag14/eg38/eg11/eg14/7g32/5ffdg263/bg",
  "14/eg17/bffbffffffffaffaffffffffbff3g17/6g17/bffeg14/efffffeg32/6ff7ffffffffeffeg44/3g",
  "38/bfffff3g14/bff3g23/9g32/1ff1g23/ag11/afffffbg41/bg32/dffffffffbfffff9g29/7g17/6g20/",
  "eff5g29/dg17/dfffffeg17/6ffeff7g14/6g23/8ff5g17/2g11/aff5ff5g155/7ffeg17/effeg20/bg38/",
  "7g35/bg23/3ffffffffbffbffffffffbff3g17/7g17/bffbffbg29/7g347/eg11/eg20/7g11/dg32/cg11/",
  "dg23/eg121/"]

/-- Packed bitset 13 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask13 : Nat := sunMask% [
  "g22/3g59/dfffff5fffff9g11/7fffffbg164/eg11/dg53/eg197/bg41/bg77/dg62/eg11/6ffeffbg14/b",
  "ff3g23/3g29/affbg20/eg38/eg59/5ffdg416/eg50/dfffffeffbg44/3g17/3ffffffff9ff9g11/9g17/d",
  "g14/1ff1g23/ag11/affeffbg17/bg23/bg32/dffffffffbfffff9g11/eg35/6g23/5g29/dfffff5g11/df",
  "ffffeg17/effeg17/eg23/9ffdg17/ag11/affdffdg155/6ffeg20/eg20/bg35/3ff7g17/eg17/3g32/bff",
  "bffffffffbff3g17/7g17/9ffbffbg29/7g65/7g281/eg32/7g44/eg11/dff7g142/"]

/-- Packed bitset 14 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask14 : Nat := sunMask% [
  "ffffbg17/3g41/7g23/bg23/bg128/ddg13/afffbg16/effag11/eg45/9f9g17/effddg13/7fff7f3g14/7",
  "g11/dg14/dg17/bfffdfdffdff9g17/dg27/eg23/dg76/dg18/eg40/dg72/af6ffeafbg69/bfaffffffffe",
  "g14/effddg34/eg11/eg14/7g299/bg15/bg17/3fbfffbfffffffag29/6fffbg11/bfbg23/eg32/6ffeg23",
  "/bg27/effff7fffffeffbg27/bfbfffff3g15/3f3g23/bg21/bg11/1f1fffffffff3g10/dffag11/afffff",
  "bg41/bg23/bffffffffdffffffffbfffff9fffffffffefeg15/7f7g17/6g23/5g26/eefcg15/7fdfffffef",
  "fdg12/efeffeg17/6g23/dffdg17/affffffffeefbff55fdg21/cfag17/bg41/bg17/9fffffffffeg25/eg",
  "17/7ffeg17/effeg59/7g33/7g23/7f3g11/bg11/bg17/7g17/bfffffbg27/7f7g23/7fffdg65/7g253/eg",
  "11/eg20/7g11/dg32/effffffffdffdff7ffdg17/eg121/"]

/-- Packed bitset 15 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask15 : Nat := sunMask% [
  "g12/33333bf75719ffffff13913933f33f1ff15913511f371b199b999fffffff9f7139f311595393199f99",
  "9f3313391fff1fff11b95ff55dg12/22376ag12/029108f2f76b12f34862310f1713088b9d8dffffff8ef9",
  "88f31159029ffb9f9bffffffff9afb8f9f99995f555d41542fffffff22322a041608ffffff00b00832f32f",
  "0110fa64544f24f60f80100dffffffff7008f01008009009ffffff31131912fa0f1f1599dfdccc11757fff",
  "ffff3ff33b15f319ffffff11d11933ff3b13f15b1d711f1f571999df9dffffff997919fbd99f11d119bfdf",
  "9b31531fffffff1f519ddffdfd0f5fb8ffffffb333bf371199g18/0211c80210af0733fa8a908dffffff8a",
  "7fa8faf888039ff9ffffff33139b1afacf1f1199fffffff955f9ffffff2af6fb0c54fdg13/af6fb0854f98",
  "cfcff1c56ff8854fdffffffca74fbf8dcf908d4f98fdcfb3d57f91fffff1f57ff5f74fd45546cffffff223",
  "26f8e988cffffff8898f832ff3b0f104c555f5f15531980100dffffff88700fff10090890098ff88a31731",
  "932fa0f1f51995fd44f455d6cffffff66fe6e545c4cffffff46df6c7efe6f4c5f4cc45c4f645e4ccffe6df",
  "fffffcd7cfcf5fc4c4fdccdeffeee755f5d57g10/5f5c4c51543fffffff333f2a3f32aaffffff5f900833f",
  "33b1011489f999f141208f4100fffffffdcf6ccffffff1092499fd8ca33333b12ff0f9f9999g126/455528",
  "g13/c10f8ffffff049008befabf1711591c102f159b9994100dffffffce744cf492082490f99f9f9bf7131",
  "9f6ff8f1f13f95f54cc01f468ffffff23326e0490fcffffff00904f32f27bffffff00106f045248g13/973",
  "59f01148229049ff98ca315359ffffff3f3bfb5f544c155fffffffff37fbff151f1ffffffffddddf37ff3f",
  "15115f17911fffffff9d9d9fffffff9d791fff55df77f7ff9f999ff5131f57ff5f1ff19fff555fc5d42fff",
  "fffff6b22fe6b22fffffffc4900ff6f2ffcc985fc4b20ff5931fc4b03fffffffccf44ff4908fe6b2ffcfdc",
  "cff7939fd7fb9fdf919fdfd44f0154f8ffffffff3f2a441c08ffffff00924976f66f0814c8ffffff8c9fc8",
  "88540dg19/8fc898f988e31131913fa0f5f119b5f5f6c1155fdffffff22326f44100cffffff80991c36f3f",
  "f22326e00100f04120c80124dg18/d1911dafbaafb9171f12fa0f1f519d5f5f5c0fd4f8ffffff6e76fe0e1",
  "4f8ffffff5df5fdffffff4818fbffffff0c12f88f19fdfffffff870f8f890ff88b9ff8f98ff391ff93bfaf",
  "f3f31f9dfddfcb3766effffff32326eb6326efffffff2f36ffaf26fbbbaeeffffff363f6eb3326fffffffb",
  "e726eff766e32b2ffbfbaeef3337f32fa6f3f3fff7f7e6f23762affffff2f322bg12/0f982832f23b00104",
  "822322f4f565c80100dffffff8ff008f01008g12/351319f2fa0f1f11995f564c27762affffff66326e441",
  "0f9ffffff1d9119ffffff8cd8c80f100fffffffa49f0dffffff8f700df414280490898f998a7557fffffaa",
  "f3f119fdfdcccg120/0f5cf8ffffff2a3ffa8ed8f8ffffff4fdcfd3bfaff8a1af88ab9ff0e1aff9f38ffff",
  "ffff8a78fcfa98f8ffffffafbafa3f1bf91afaff1f39f95f5cfc4f5feaffffff6e3faa449f99fffffff29f",
  "ca72ffab401fc8511f9f449f8ac01f8dffffffc87f88f01f88c19f89df9f9b711f995bff9f5f1ff95f5fcc",
  "g120/"]

/-- Packed bitset 16 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask16 : Nat := sunMask% [
  "g12/33333bf71119ffffff13913933f33b1ff15913111f1713199b999fffffff9b7139f311191391199f99",
  "9b3313391ffb1fff11b95ff55dg12/22332ag12/029108f2f32b12f14802110f1713088b998dffffff8af9",
  "88f31119029ffb9f9bffffffff9afb8f9f99995f555d01542fffffff22322a041008ffffff00900832f32b",
  "0110fa44544f04f20f80100dffffffff7008f01008009009ffffff31131912fa0f1f1199dfdccc11553fff",
  "ffff3f733b155119ffffff11d11933ff3b11515b11511f1f531999df9dffffff997119f9d99b11d1199fdf",
  "9b31531fffffff1f5199dffdfd0f5fb8ffffff3333bf171199g18/0211c80210af0713fa82108dffffff8a",
  "7fa8faf888039ff9ffffff33139b12fa8f1f1199fffffff955f9ffffff2af6fb0c54f9g13/af6fb0854f98",
  "8fcff1c56ff8854fdffffff8874fbf8dcf908d4f98fdcfb3957f91fffff1f57ff5f54fd45546cffffff223",
  "22f8c9888ffffff8898f832ff3b0f1048555f5f15131980100dffffff88700fff10090090098ff88a31131",
  "912fa0f1f11995f544f455d6cffffff667e6e545c4cffffff44df6c76fe6f445f4c445c4f445e4ccffc6df",
  "fffffcd7cfcf5fc4c4fdc4deffeee755f5d57g10/5f5c4c11543fffffff333f2a3f322affffff1f900833f",
  "33b1011489f999f141208f0100fffffffdcf44cffffff1092099f988a33333b12ff0f9f9999g126/055528",
  "g13/410f8ffffff049008befabb15115914102f15131994100dffffffcc744cf410080490f99f9f9bf5131",
  "9f6ff0f1f13f95f544c01f468ffffff23326a0410f8ffffff00904f32f27bffffff00106f041248g13/971",
  "59f01148009049ff98ca311359ffffff3f33fb5f544c155fffffffff37f3ff151f1ffffffffddddf37ff3f",
  "15115f15111fffffff9d999fffffff9d711fff555f77f7ff9f999f35131f57ff5f1ff19fff555fc5d42fff",
  "fffff6b22fe6b22fffffffc4900ff6f2ffc4905fc4900ff5931fc4903fffffffccf44ff4900fe6b2ffcfdc",
  "cff5931fd7fb1fdf919fdfd44f0154f8ffffffff3f2a041008ffffff00900976f66f001048ffffff8c9f88",
  "80100dg19/8f8898f988a31131913fa0f1f119b5f5f6c1155fdffffff22322f04100cffffff00911c32f3f",
  "f22326e00100f04120c80100dg18/11911dafbaaf31131f12fa0f1f119d5f5f5c0f54f8ffffff6e76fe0c1",
  "0f8ffffff5df5fdffffff0810fbffffff0c12f88f11fdfffffff870f8f810ff8899ff8f98ff391ff91bfaf",
  "f1f11f9dfddfc33766effffff32326e36326efffffff2b36ff2f26fbbbaeeffffff363f6eb3326fffffffb",
  "a726eff766e32b2ffbfbaeef3337f32fa6f3f3fff7f766f23762affffff2f322bg12/0f902832f23b00104",
  "822322f4f565c80100dffffff8f7008f01008g12/311319f2fa0f1f11995f564c27762affffff26322a041",
  "0f9ffffff159119ffffff8c98c80f100fffffff841f0dffffff8f7009f410280490098f998a7557ffbffaa",
  "f1f119fdfdcccg120/0f5cf8ffffff2a3ffa8e98f8ffffff4fdcfd3bfaff0a18f88a99ff0e1aff9f18ffff",
  "ffff8a78f8fa18f8ffffffafbafa3b1bf91afaff1f19f95f5cfc4f5faaffffff623faa441f99fffffff09f",
  "8a72ffab401fc8511f9f441f8ac01f8dffffffc87f88f01f88419f89df9f9b711f9953ff9f5f1ff95f5fcc",
  "g120/"]

/-- Packed bitset 17 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask17 : Nat := sunMask% [
  "g22/19g16/bg23/dg17/dfffff19ffff9fffff3fffff1fffffbfffff5g18/ag22/ebfffffffff9dg10/dcd",
  "g15/dd9g27/bfbfffdfdg13/efffffdfff9g13/efbfffffffefdg33/9fdfff9fffffffdfffffefbg13/cg1",
  "25/8g41/8fffcg11/1fdg15/dfcfffff9fffffffff7fffffefffff5g11/dfdg15/6g17/6fffffffffdfcg2",
  "9/dfdfdfffdfffcfffff7g11/7fffffffdffffeefffffff2ff6ffeffag14/bff3bg19/aff2g17/2bg10/af",
  "fbffffffffbg11/6ffffdfcg31/efefffffffcg15/efdg21/dddfffefff5ffdg16/ddcg365/dfffffffbff",
  "effefffdg13/efffbfffffffeg32/d9fbffdfffffeg44/dff1g17/3g11/9g10/d9g16/5dffff7fffffffff",
  "5f71g10/5fffff55ffffcaffffffffeffaffefaag16/afffff8fffffag11/ebg16/98g16/bfffffb9ffffd",
  "9g10/eg18/4g16/66ffff6fcg15/64dg22/dfffffdffff75ffffedffff7dfffff6cg13/affeffcffeg14/e",
  "g11/cg11/9ffdg29/aff9ffdg11/bg10/efbfffffffefffffff7fbg21/afbg15/bg17/7g11/afffbfffffb",
  "fffffff3fbg11/efffffffaff6efef2g17/26ffffffeg13/bf3g21/bf7fffffbfff3f37ffbfbg12/6g17/3",
  "bg31/3fbbffffffffbfb3g16/159g15/31ffbfb1g11/ddffffbbfffffff7ff7ffdf3f9g21/bf9fff9g12/b",
  "dg15/dbbfff5f9fff9fffdg13/1bffffdfdg123/cf8fffffffafffafefefdg21/af8g15/cg17/bf8g15/bf",
  "ffafag11/dfcg240/"]

/-- Packed bitset 18 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask18 : Nat := sunMask% [
  "g22/3g17/bg41/dfffff1fffff9fffff3fffff7fffffbg164/eg65/eg199/dg17/dg29/dg11/dg17/eg59/",
  "dg42/eg11/6ffeffbg17/3g20/eff3g17/3g11/ag23/eg38/efeg23/eg29/efff7ffdg398/eg17/eg50/df",
  "ffffeg65/3g23/9g17/dg14/7ff5g22/cag14/efebg16/eg24/bg17/8g23/bffffd9g10/eg35/e6g22/e5g",
  "29/dfffff5ffffeffffffdfffffeg17/effeg17/eg23/bffdg29/afffffdg155/6ffffeg17/eg60/7g17/e",
  "g17/3g44/bff3g17/7g17/9ffbff3g11/dfffffbg11/7g34/dg29/dbg28/dbg130/cg17/eg41/dg41/eg11",
  "/dg242/"]

/-- Packed bitset 19 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask19 : Nat := sunMask% [
  "g22/1g17/bg47/3fffff9g11/3g11/5g41/eg11/dg10/dcg17/dg50/eg23/eg65/eg199/5g17/dg29/7g28",
  "5/efeg23/eg29/efff7g19/ddg374/bffeffeg17/eg11/eg32/dffbg74/3g11/9g10/d9g16/5dffff7ffff",
  "fffff7g13/7fffff5fffffceg34/efffffcg35/dcg76/66ffffeg17/64g46/7ffffff7g166/eg35/7g15/b",
  "g13/7g24/7ffff6g17/66g22/7g54/7g134/7ff7g94/7fffffdg135/afffffefeg23/eg57/afeg254/"]

/-- Packed bitset 20 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask20 : Nat := sunMask% [
  "g22/5g65/59ffffdg11/7g30/ag45/dfdg17/9g29/bfffdfdg37/eg45/9g19/eg15/cg167/9g15/5fdg15/",
  "dfdfffff9g33/dfdg15/6g17/6g11/cg29/dfdfffffffffcg25/dg125/eg31/efefffffffdg45/eg402/ef",
  "feg17/efffbg40/dbfbffdfffffeg65/7g23/dg17/dg14/7g25/ceg16/aeg16/afffffbfffffbg29/9cg16",
  "/bfffffbg36/eg16/66g22/64g53/eeg167/bg65/bg11/eg10/6efff2g17/2g53/bfffffbg18/eg82/ddg3",
  "5/dg17/7g34/bg35/5f9fff9g23/dg125/cfcg11/afefeg23/bf9g35/bg21/ag11/dfeg240/"]

/-- Packed bitset 21 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask21 : Nat := sunMask% [
  "g22/3g17/bg47/1fffff9fffff3fffff7fffffbg47/eg11/dg10/ddg17/dg50/eg23/eg11/dg47/dfffffe",
  "g187/cg11/dg17/dg162/eg11/6fffffbg17/3g23/3g17/3g11/ag23/eg38/efeg23/eg23/ddffffefff5f",
  "fdg16/dg381/eg17/eg11/eg32/dffbg56/3g17/3g11/9g10/d9g16/ddg14/5ff5g16/ddffffceg11/efff",
  "feg17/eg11/eg11/eg48/dg10/eg18/7g16/e6g22/e5g29/dg10/effffffdfffffeg14/affeffeg17/eg23",
  "/9ffdg29/affdffdg22/eg132/7ffefeg17/e6g56/7g38/bg32/bffbffffffffbff3g17/5g17/1ffbffbg1",
  "1/dg14/7ff7g47/bg16/dbg10/dg18/bg487/"]

/-- Packed bitset 22 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask22 : Nat := sunMask% [
  "g19/7ff3ffffffff3f7ff33ff3fbffffff7f77f7fffbffbffbfffffffbfff3ff7f7g14/73ffff3fff3ffff",
  "7ff7ff77g32/2ff2ffaff6bfffffff2ff2ff7ff2afbg11/effabfffffbg19/affaffffffbffffff7g30/7f",
  "fff36ffffbffffbg12/b6g17/7fffbg12/bffffbfeffff7ffffbfffffffff77g13/37f33g10/33fbfffbfb",
  "bfbfffff77fbff7g21/bfbffffffffbfffff37fbg11/3ffffffff7g20/3bbg18/bffbfffff7bffff7ffbff",
  "bbg11/bbfffbfbg12/7fffff3ffbff7ff3fbg24/7g18/ag11/effff3g18/ag16/bfffff3ffffb7fffff7g1",
  "5/eg13/bffbbg10/bff3fff3bg10/7g10/32fffffffbfff3g13/bffababffbff3fff3ffff3fb7ffe6g32/e",
  "ffeffefeeffefffefffffffefeeeg17/efffeg11/efeg21/eeg272/6fb6ffefabfbffbfbffffbfbffbbfbf",
  "fbfffffffffeff6efffbffffffffbffffbf7fffbf6g10/7ffeeefff7g27/3f3fff6f2fbfffffff6f6g27/7",
  "fffbfffffffffbfaf3fbfbfffffffffbfbfffffeg19/7g20/7ffffbfffff73g11/bg16/7g11/bbff7fffff",
  "7fffffff7fffff77g32/7ff6ff7fefffffefffffffff7f77fffff7g14/7feg21/7fffffff7fffff67f7ff7",
  "g14/77ff7g13/77f66fbbfefaffffffbfffeabbf72g25/bfffbffbfbffbbfbbf7ff3fbffff7eg141/7fbff",
  "fffffff7fffffffffafbfbfffffffff3fbfffbfffffffffafffffbf3g15/bfffbfbfbfffff3fbg27/7g11/",
  "77g10/efeg10/6efff77g11/6efff6g13/effffff7ffe6f7fffff7ffe7ffff76g28/bafffffffbefafafff",
  "ffffff67efeffefffffffbfff3ag35/bfff77f7ff7g14/77g13/77g16/7g24/7g31/7ff7g149/bfbg13/bf",
  "ffffefefffag23/afffffbfag11/afbfffbfbfefafffffbfbfffeg242/"]

/-- Packed bitset 23 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask23 : Nat := sunMask% [
  "g22/3g17/3g11/7f7g21/3g19/7g17/7fff7g38/eff6ffffffff6ffffffffeeg13/effeg80/6fffffffffb",
  "g13/6g39/bg22/7g35/bg11/7fbg142/bfffffbg12/7g41/7g18/eg11/eg23/eg22/7g27/eg13/bfffbg17",
  "/bg23/afffffffbfffbg18/abg60/effeffffffefffffffeffeeg17/eg17/eg304/bffffffbffffbfffffb",
  "g17/7g18/bf7fffbg55/6fffbfffffff6g51/bg70/bg11/bg92/7g41/7g80/7ffffffbg11/bffff7g53/7g",
  "180/bg13/bg23/bfffbg65/eg10/eeg16/7eg17/eg18/7fff7fffffeg42/eg11/efeffeg12/eg331/eg23/",
  "bfffffbg15/bfffffbg258/"]

/-- Packed bitset 24 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask24 : Nat := sunMask% [
  "g22/5g17/7g13/3ffffbg12/bg10/b7fff7bdfffdf7ffffb9fff7ffff7ff5ff75dg37/af7ebfffffff2fff",
  "ff7f7effbg11/effeafffff9g29/bfff7fdg37/6fffffffffag35/9b7g15/9b6g15/cg120/dg20/3g23/bf",
  "9fffffffff7ff9ff3g13/bfffff9bffffbffffff7fffff9ffbff5ff7g13/dg12/7ffeg15/efefffffffffe",
  "fefffefeg15/efffffffefd7ffffffffeff7ffffddfffff5g136/eg31/efefffffffcfffffffefefeg17/e",
  "g15/efffffffdg12/dffedddg17/3ffbg21/bfbfbfffbdf77fbg26/33ff7bffffdg13/dffffbg246/dg17/",
  "deg17/efefbfffffffefeg31/bfbffffffffeffffffbg11/bg24/9g18/7ff7ffffbffffffdfffffffbfffd",
  "g16/7fffff7fffffbdff7ffffd7fffffff7fffff77g38/7fafffffafffffbdff7f37ff7ff7g16/eg17/bff",
  "d7fbfffff7fffff6fffffffeg16/eg16/76ffffffcg10/eefff74g34/bfffffbdffff7ffffff7cg138/3ff",
  "7g23/afbffffff3ff3fbbffbfffffffffafffbfff7ffbfffffbfffff7bfffbbffffffff7fbg11/eg15/6g1",
  "7/eeg17/eeg16/efffffff7ffffffffeeg10/eef7fffff7ffe6fffffeeg41/eg11/edfffeg11/eeg41/eg1",
  "8/5g32/bg20/bg11/3ff7fbbffbdg13/7ff7ffdffffdg125/dg13/efeg21/bfaf9fafbg21/bfffffffefbg",
  "15/bf9fafag11/eg242/"]

/-- Packed bitset 25 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask25 : Nat := sunMask% [
  "g22/5g17/7g47/7bffffdffffffbffff7g11/7g84/9g29/bfffffdg37/efffffffffeg35/dg17/bfeg15/c",
  "g167/9g15/3g19/dfffffbg15/bg35/eg15/efefffffffffefeg29/eg11/eg151/eg31/efefffffffcg45/",
  "efffffffdg397/eg17/efffbg41/bfbffffffffeffffffbg11/bg46/7g23/dg32/7g61/afffffag35/eg17",
  "/bfffffbg53/77ffffffdg15/75g54/dg165/afbg15/bg33/bfffbg11/bg11/eg15/6g17/eg78/6g172/bg",
  "35/7fbfffbg151/dg13/efeg23/af9g33/efbg15/bfffafag254/"]

/-- Packed bitset 26 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask26 : Nat := sunMask% [
  "g22/5g17/7g13/7ffffbg12/bg10/bffffffdfffdf7ffffb9fff7fffffff5fff5dg37/affebfffffff6fff",
  "ff7ffeffbg14/eafffff9g35/dg37/efffffffffag53/bfeg15/cg120/dg59/9g16/bfffff9g12/7fffff9",
  "g35/7g18/eg11/efffffeg17/eg22/7g180/efffffffffefffffffefffeg17/eg439/efffbg41/bg17/bg5",
  "8/7g56/7fffff7g14/7g38/7g26/7g37/d7g56/7ffffffdg16/5g54/dg138/bg28/bffffffbffffbbg12/b",
  "g16/bffffffbfffbbg75/eeg16/eg29/efffffff7fff7fffffeg42/eg11/edfffeg12/eg329/dfeg51/bfa",
  "g256/"]

/-- Packed bitset 27 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask27 : Nat := sunMask% [
  "g22/5g17/7g13/7ffffbg24/7fff7bdfffdf7ffffb9fff7fffffff5fff7dg83/9g29/bfffffdg47/ag36/b",
  "7g15/9feg15/cg120/dg59/9g22/dbffffbffffff7fffff9fffffdg29/7g30/efffffeg28/7g160/eg41/e",
  "fffffffefffeg60/dg17/3g24/bfffbfffffff7g28/b3ff7bffffdg13/dffffbg246/dg17/dg22/bg41/bf",
  "bffffffffeffffffbg11/bg24/dg18/7ff7g19/bg36/7fffff7g14/7g53/dg49/dg57/7ffffffdg16/5g54",
  "/dg138/3g28/bffffff3ffffbbg23/bfffffbffffffbfffbbg10/bg11/eg52/eeg24/7fffffffffeg19/7f",
  "ff6g60/eg78/5g65/3ffffbffffdg19/dg130/dg41/dfag53/ag256/"]

/-- Packed bitset 28 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask28 : Nat := sunMask% [
  "g22/5g17/7g47/7bffffdffffffbffff7g11/5g38/affebfffffff2g11/bg21/9g35/dg37/6fffffffffag",
  "35/9g17/bfeg15/cg141/3g41/3g19/dfffffbg15/bg51/eg11/eg33/dg193/efefffffffcg45/efffffff",
  "dg16/ddg379/eg17/efefbfffffffefeg31/bfbg15/bg11/bg46/7g40/7fffff7fffffffff7g19/77g40/e",
  "fffffeg35/eg60/eg16/76ffffffcg15/74g34/bg18/7cg165/bfbg15/bg17/7g15/bfffbg11/bg27/6g83",
  "/eg12/7g208/7fbfffbg25/dg165/efdfag31/eg17/bf9fafag254/"]

/-- Packed bitset 29 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask29 : Nat := sunMask% [
  "g13/77f3ff77f1g14/7ff3ffffffff7ffffffbf1fffffdfffffffff7f3ff7ffffffff1fffffdff73f3ffff",
  "fffff3fbfffff5g14/6ff6g20/eff6ffffffff23f8fffbf2ffbfdfffffffffeffaff3fd5ff3ffffffbg10/",
  "affbfffffffff7ffff1g11/3ff7fff3f5g14/3g14/dfffff7ff3ff7g14/1ff5g14/33f7ffbffffff7fdfff",
  "ffdff1f5g12/3ff7f73g14/7ff3ffff5dffdf59ffffffffdffdffffffffbff3ffbfd9ff5f55fffff9fffff",
  "3g10/79g21/3fffff35g22/3ffffffcfffff7fffffcg10/7ffffffdg16/7ffffffeffff37g21/efffffdg2",
  "9/cg11/eg11/efffffcfffffdg12/7g11/7fffff7fffffff6fffffffffbf6fffbfbg17/7g23/ag11/6ffff",
  "f3fffff7fffffag11/bg11/6ff5fd7g14/77g16/efeffff7f5g10/e7ffffe7fffffffff7eg11/ddffffeff",
  "f7ff7g15/7d5g242/5f73g15/35g18/bfffbdfffcbcafffbfbff7f53ffffffffe766ff5ff6ff5f5ffffbff",
  "ff73f3ffeffbfffffffff77eff5f4fffffffff33ffffdbdg15/3f7fffffffff135fffff6g21/1fffff3f7f",
  "fffbefff37g11/3fffff75g15/7fffff53f1g17/3ffffffff7b59ffffffffdfd9g11/bffff5fff7f7fffff",
  "dfff77f7fffff7ffff79fff755ffdfceg11/efffbg18/efffffeg10/bfdffdfcg11/eeffffdcg15/bg11/b",
  "fdffffffffbf6g15/57f5g14/7f66ffffecg11/cffcf64g28/e8ffffffffbfebffff79fff7f7ff1f5fffff",
  "ffff27f6ff5f51g14/6f7ffff366ff834fffff6fff0f64g27/beafff7f7fffffffff77bg10/4fffffffffe",
  "fffffffdg22/3cg11/7fffffdfffffffffafefffbf5fffbfdffffbffffbfffffbfefffff7fffffdfff7fe6",
  "ffffffffeff7ff7f7g15/ef66ffffeeg11/6ff7f77ffffffffeff6ffff76g14/7fffffefeg12/7g15/7fag",
  "20/3f63fff76eff3f6affff67ff7f66g10/66g33/7fbffff76ff7f6effffffff67f7ffd75g23/ecfff76cf",
  "fffffffdffcfffffffff766ffcfdeg11/eg15/77dffffdeg134/abg22/bfffffffefffaffffffbffffffef",
  "ffffffffafefffeg12/beffffbffffafeg18/effffffffeffeff7bf9g14/2ffafff3ffff13f9fffbf8ff2f",
  "f8ffffffffa7faff0ff8ff1ff9fffbf9ff77ffffbffbfff3fffff7fcg121/"]

/-- Packed bitset 30 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask30 : Nat := sunMask% [
  "g22/1g17/bg23/dg23/1fffffdfffff3g11/bfffffdg14/7ff6g23/6ffffffff2ff8ffffffffbg20/5ff3g",
  "17/affbg14/dg20/dg29/dg59/dffffffff1g14/3fffff3g14/7ffbffffffffdffdg11/dg14/bffbff5ffd",
  "fffff9g17/dg146/dg29/dg29/dfffffdg38/6g11/6fffffbg17/7g41/3g11/ag23/eff5g35/eg50/dffff",
  "ffff7g263/dff3g35/bffffffffcffag11/7g14/dff6ff7g14/bffeffbg11/eg140/dff1g17/3g11/9g11/",
  "9g20/7g11/7ff7g17/dffdffeg11/eg95/dg29/5g17/6g20/eff5g29/dg17/dffffffff1g11/2ff6ffdff7",
  "g14/6g23/9ff5g29/ag38/eg107/7g14/7g20/eff6g56/7g38/bg20/3ff3ffffffff3ffbg11/7g56/7g11/",
  "7ff7ffdg59/dg520/"]

/-- Packed bitset 31 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask31 : Nat := sunMask% [
  "g22/1g17/bg17/9fffffdg23/3fffffdg17/bfffff5g38/eff6ffffffff2ff8fffff2ffbfdg18/5g160/5g",
  "17/73g17/bg10/ddg26/bfffff7f77fffffdg16/79g28/5g29/dfffff7fffffdg17/dg29/7g57/eg74/6g1",
  "7/bg17/7g23/ag23/7fffffbg11/bg11/6g38/efeg17/efffffeg29/efff7g19/dg246/7g56/7ff7g32/7g",
  "59/7g11/7g35/3g11/7g62/3g11/bg10/dbg16/7fff7f7fffffdfff7g13/7fffff77g40/efffffeg12/dg2",
  "2/dcg40/7g18/7g16/66ffffeg12/cffff64g46/7dfffff7g178/7g21/bf7g15/bfffffbfffffff7g29/7g",
  "17/eeg17/6ffff7g41/eg12/7g58/77g53/bg10/7g48/dg11/dg46/7dffffdg167/efffag29/eg23/efeg2",
  "54/"]

/-- Packed bitset 32 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask32 : Nat := sunMask% [
  "f47ff6ffffff445ffc45fff4ccdffc66fff6445ff6667fff66ffff4fffff4cfff5ccdffe555ff5ffffff46",
  "5ff44f7ff4667ffe445ff4555ff5e6fff6ccfffeffffffdcfffeddfffddcfffceefffefcfffeeeffffeeff",
  "ffdcfffeccfffdfefffeddfffdccfffcccfffccffffceefffeccfffeffffffeefffed5df57ffffffd5df5d",
  "d5df57dfff55f7ff77d5dff7f5dffff7ff7fd5ff75f7ff77f5df5dffffffd5dff5dddfffdfff55f7ff7ff5",
  "df55d5dff5fffff74dff56ffffff676f7e454f544dff54ffffff455fd66f6ffff76f7f47fff445ff55cdcf",
  "dc555fd5c54f5cf76ff6ff6f54ffffff454f54557fd5676fffffffcfffffffc44f4f444f444c4f64f6ef66",
  "5d5f5764cf4f666f6f44ff4c4fff65d64ffcd55fdf444f46456fccg12/c44f54f55fd5feefee456f46ffff",
  "ffcfefcf457f44g18/65ef4f676f6f67ff6645ff45c56f5cf57fd5456f44556fc44f6f4cf76f6e456f7455",
  "ffd5676fe6444f46ffffff454f4c444f444c4f4f66ef66f45f46ffffff666f6f4fff45ffffffc44ffe555f",
  "d5555f5554ffc44f6fcf666f6e5f5f55555fd5676fff444f46ffffffdccfcc446f444f4f44eeefeedcdfce",
  "ffffffe66f6f6fff4c6fff67cc5f5c555fd5664f44555fdd5f6ff4ffffff444f54555fd5677fe6g120/666",
  "ff6ffffff644ffc6c4ff4fccffcffffffecdfffeeffff66ffffecfffcf6fff5e4cffd755ff5645ff4644ff",
  "4ffffff66fffe644ff475dff56f6ff6c44f46g12/c44f44cc4fc4f6ef6edf5f57e44f6fe67f6fd5ff55c4f",
  "f45c44f5fffffffcc4f44c44ff4ef6f44f66f6ec44f54d5dfdff66fe6445f6fffffff555f5f444f4f4d4f4",
  "f66ef6f745f4f6f6f4f77ff7f44ff4f4fff4fdcffdf555fdf444f4fffffffefefef6f6f6fffffff5f5fffe",
  "66fef66ef6fffffff444f4f444f4f5cff4ff6ef6f447f4fffffff666fff44ffff64ff4fdf4f5ff55fdffff",
  "fff645fcf5f6fcf666f6f444fdfd5ffff666fefccdfceffffff4fcf4c4fcf45cccf6477ff7764ff666fcf4",
  "f6fef6f45ffc4ccffcdffffff55dff5ffffff66ffc44feff46fef6f44cf5455ffd56eefe6c44f47fffffff",
  "f4f4c4f4f44fccfceffffff44df4675ff5f666f6f46ff4444ff45c45f5cg12/444fc44f6f44ffefee444f5",
  "cf55fd5f66fe64d4f46ffffff4ccfff4c6f44dd5f556eef664c5f466c4f4feeefef6eff665cff45dd5f5d5",
  "d5ff54c4f44ffffffcf6f446e6ffeg30/6f5f4c645f447d5f556eff6f6f5f46745fff667f6ff4ff4474ff4",
  "7e45f5c777fff745f4464dfc4ffffff777f7f677ff6755fd56f7fe6cecfcfffffff464f4c464fcf4e5f446",
  "6effe6e7f66f64f4fffffff46fff457ff5dc65f5c575ff5575f5d4f4fc4ffffff66ff6f464f54f77ff7666",
  "fe6655f76ffffffc54f7d676ff66d5f7567eff6ffffff754f7fffffff45ff7445fff5d55f7d5dfff5cdeff",
  "cffffff4f6f74676f7ecfcffc555ff567eff66f5f47ffffff4f4f4c4f4f444f4f466fef66ffffffffcfcf6",
  "f6f6f4fff544fff4fcf5f5f5f5fd5cfcfec4f4fc44f6f466f6f6e6f6f765f5fd56f6fe6444f4fffffff444",
  "f4dcccfcc4c6f44e6efe6465f466e6f6f666f6feeffee46ff45c44f5c557fdd555f55755fd5ffffff667f6",
  "f644f545d5fd766ffe6666f66ffffff444f4dcd4f444c4f4666ef66475f466e7f6fef6f6f75ffd54fff55c",
  "44f5cd5ffd54f4f4c444ff4ef6f44e66f6fffffffdddfdd666ff6f44ff6fffffffceffef4cff6fc4ff6f6e",
  "ff6f75ff6f44ffff77ffff4fff6f4fff7f46ffef55fffff4ff6f44ff7ff6ff6fe6ffef44ff6f55ffff67ff",
  "e544f5effffff76cf4c544f4e5c4f4c76ef6e5d5f7f744f4f777fff55ffdddcffedf44f5c555fdd744f4f5",
  "45fce5f6f4cfeefee555f5d555fdd7e6fee"]

/-- Packed bitset 33 in the quad geo5r10neg x certificate. -/
noncomputable def certificateQuadGeo5R10NegXMask33 : Nat := sunMask% [
  "f47ff6ffffff445ffc45fff4ccdffc66fff6445ff6667fff667fff4fffff44fff5ccdffe555ff5ffffff46",
  "5ff44f7ff4667ffe445ff4555ff566fff6ccfffeffffffdcfffeddfffddcfffceefffefcfffeeeffffeeff",
  "ffdcfffeccfffdfefffeddfffdccfffcccfffccffffceefffeccfffeffffffeefffed5df57ffffffd5df5d",
  "d5df57dfff55f7ff77d5dff7f5dffff7ff7fd5ff75f7ff77f5df5dffffffd5dff5dddfffdfff55f7ff7ff5",
  "df55d5dff5fffff745ff56ffffff676f7e454f544dff54ffffff455f566f6f7ff76f7f47fff445ff55cdcf",
  "dc555fd5454f54f76ff6ff6f54ffffff454f54557fd5676fffffff47ffffff444f4f444f444c4f64f6ef66",
  "555f57644f4f666f6f44ff444fff65d64ffc555fdf444f46456fc4g12/444f54f55fd5feefee456f46ffff",
  "ffcfefcf457f44g18/656f4f676f6f67ff6645ff45c56f5cf57fd5456f44556fc44f6f44f76f6e456f7455",
  "ffd5676fe6444f46ffffff454f4c444f444c4f4f66ef66f45f46ffffff666f6f4fff45ffffffc44ffe555f",
  "d5555f5554ffc44f6f4f666f6e5f5f55555fd5676fff444f46ffffffdccfcc446f444f4f44eeefeedcdfce",
  "ffffff666f6f4fff446fff67c45f5c555fd5664f44555fd55f6ff4ffffff444f54555fd5677fe6g120/666",
  "ff6ffffff644ffc644ff4fccffcffffffecdfffeeffff66ffffecfffcf6fff5e44ffd755ff5645ff4644ff",
  "4ffffff66fffe644ff4755ff56f6ff6c44f46g12/c44f44cc4f44f6ef66df5f57e44f6fe67f6fd5ff55c4f",
  "f45c44f5fffffffc44f44c44ff4ef6f44f66f6ec44f54d55fdff66fe6445f6fffffff555f5f444f4f4d4f4",
  "f66ef6f545f4f6f6f4f77ff7f44ff4f4fff4fdcffdf555fdf444f4fffffffefefef6f6f6fffffff5f5fff6",
  "66fef666f6fffffff444f4f444f4f5cff4ff6ef6f447f4fffffff666fff44ffff44ff4fdf4f5ff55fdffff",
  "fff645fcf5f6f4f666f6f444f5f55ffff666fefccdfceffffff4fcf4c4fcf454ccf6477ff7744ff666fcf4",
  "f6fef6f45ff44ccffcdffffff55dff5ffffff66ffc44feff46fef6f44cf5455ffd566efe6444f47fffffff",
  "f4f4c4f4f44fccfceffffff445f4675ff5f666f6f46ff4444ff45c45f5cg12/444fc44f6f44ffefee444f5",
  "4f55fd5f66fe64d4f46ffffff4c4fff4c6f445d5f556eef664c5f466c4f4feeefef6eff665cff45dd5f5d5",
  "d5ff54c4f44ffffff4f6f446e6ffeg30/6f5f4c645f447d5f5566ff6f6f5f46745fff667f6ff4ff4474ff4",
  "7e45f5c777fff745f44645fc4ffffff777f7f677ff6755fd56f7fe6cecfcfffffff464f4c464f4f4e5f446",
  "6eff6667f66f64f4fffffff46fff457ff55c65f5c575ff5575f554f4fc4ffffff66ff6f464f54777ff7666",
  "fe6455f76ffffff454f7d676f764d5f7567eff6ffffff754f7fffffff45ff7445ff75d55f7d55fff5cdeff",
  "cffffff4f6f74676f7ecfcffc555ff5676ff64f5f47ffffff4f4f4c4f4f444f4f466fef66ffffffffcfcf6",
  "f6f6f4fff544fff4fcf5f5f5f5fd5cfcfec4f4fc44f6f466f6f6e6f6f765f5fd56f6fe6444f4fffffff444",
  "f4dcccfcc4c6f4466ef66465f46666f6f666f6feeffee46ff45c44f5c557fd5555f55755fd5ffffff667f6",
  "f644f54555fd766ffe6666f66ffffff444f4d454f444c4f4666ef66475f46667f6f6f6f6f55ff554fff55c",
  "44f5c55ffd54f4f44444ff46f6f44666f6fffffffdddfdd666ff6f44ff6fffffffceffef44ff6fc4ff6f6e",
  "ff6f75ff6f44ffff77ffff4fff6f4fff7f46ffef55ff7ff4ff6f44ff7ff6ff6f66ffef44ff6f55ff7f67ff",
  "6544f5effffff564f4c544f4e5c4f4c76ef6e555f7f744f4f777f7f55ff5ddcffedd44f5c555fdd744f4f5",
  "45fce5f6f4cfeefee555f5d555fdd766fee"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R10NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R10NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R10NegXMask2
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := certificateQuadGeo5R10NegXMask3
private noncomputable def m5 : Nat := certificateQuadGeo5R10NegXMask4
private noncomputable def m6 : Nat := (sunMask% ["g2880/"])
private noncomputable def m7 : Nat := certificateQuadGeo5R10NegXMask5
private noncomputable def m8 : Nat := certificateQuadGeo5R10NegXMask6
private noncomputable def m9 : Nat := certificateQuadGeo5R10NegXMask7
private noncomputable def m10 : Nat := certificateQuadGeo5R10NegXMask8
private noncomputable def m11 : Nat := certificateQuadGeo5R10NegXMask9
private noncomputable def m12 : Nat := certificateQuadGeo5R10NegXMask10
private noncomputable def m13 : Nat := certificateQuadGeo5R10NegXMask11
private noncomputable def m14 : Nat := certificateQuadGeo5R10NegXMask12
private noncomputable def m15 : Nat := certificateQuadGeo5R10NegXMask13
private noncomputable def m16 : Nat := certificateQuadGeo5R10NegXMask14
private noncomputable def m17 : Nat := (sunMask% ["g2880/"])
private noncomputable def m18 : Nat := (sunMask% ["g2880/"])
private noncomputable def m19 : Nat := certificateQuadGeo5R10NegXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo5R10NegXMask16
private noncomputable def m20 : Nat := certificateQuadGeo5R10NegXMask17
private noncomputable def m21 : Nat := certificateQuadGeo5R10NegXMask18
private noncomputable def m22 : Nat := certificateQuadGeo5R10NegXMask19
private noncomputable def m23 : Nat := certificateQuadGeo5R10NegXMask20
private noncomputable def m24 : Nat := certificateQuadGeo5R10NegXMask21
private noncomputable def m25 : Nat := certificateQuadGeo5R10NegXMask22
private noncomputable def m26 : Nat := (sunMask% ["g2880/"])
private noncomputable def m27 : Nat := (sunMask% ["g2880/"])
private noncomputable def m28 : Nat := certificateQuadGeo5R10NegXMask23
private noncomputable def m29 : Nat := (sunMask% ["g2880/"])
private noncomputable def m30 : Nat := certificateQuadGeo5R10NegXMask24
private noncomputable def m31 : Nat := certificateQuadGeo5R10NegXMask25
private noncomputable def m32 : Nat := certificateQuadGeo5R10NegXMask26
private noncomputable def m33 : Nat := certificateQuadGeo5R10NegXMask27
private noncomputable def m34 : Nat := certificateQuadGeo5R10NegXMask28
private noncomputable def m35 : Nat := certificateQuadGeo5R10NegXMask29
private noncomputable def m36 : Nat := certificateQuadGeo5R10NegXMask30
private noncomputable def m37 : Nat := (sunMask% ["g2880/"])
private noncomputable def m38 : Nat := certificateQuadGeo5R10NegXMask31
private noncomputable def m39 : Nat := (sunMask% ["g2880/"])
private noncomputable def m40 : Nat := certificateQuadGeo5R10NegXMask32
private noncomputable def m40c0 : Nat := certificateQuadGeo5R10NegXMask33
private noncomputable def m41 : Nat := (sunMask% ["g2880/"])
private noncomputable def m42 : Nat := (sunMask% ["g2880/"])
private noncomputable def m43 : Nat := (sunMask% ["g2880/"])
private noncomputable def m44 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [63799, 181194, 18360, 43511, 7322, 76, 63877, 24097, 204260, 119109, 63888, 109099, 85492,
    88714, 53902, 30411, 47481, 18950, 63967, 27286, 193279, 7527, 18639, 7552, 139740, 47362,
    74833, 229, 7542, 85611, 47449, 18454, 18573, 127020, 94614, 24420, 64276, 94687, 222104,
    84671, 54242, 255504, 183764, 131365, 220239, 175873, 127180, 74167, 7943, 205378, 106178,
    167947, 64510, 43809, 24449, 54553, 164352, 189370, 88912, 149250, 226638, 64965, 45816,
    125829, 48269, 135082, 194769, 189808, 209802, 119926, 131643, 94749, 131789, 133208, 54702,
    1205, 164809, 73597, 8019, 36330, 41399, 71651, 8121, 33939, 1430, 100987, 8407, 24962, 69257,
    200285, 189864, 1097, 74887, 200207, 110852, 64533, 48126, 65056, 135646, 2091, 73783, 176585,
    65159, 206544, 9421, 151884, 77327, 190697, 135713, 206850, 27787, 205248, 192813, 106385,
    198971, 136383, 32993, 140078, 69399, 79488, 166452, 193657, 129426, 11401, 211046, 46641,
    156996, 21930, 136133, 197708, 169914, 32975, 79356, 181078, 113903, 66221, 144413, 144957,
    55438, 89056, 195497, 113941, 88471, 113967, 10678, 200915, 216676, 119350, 159912, 65543,
    2287, 79701, 206577, 10104, 3156, 195217, 65245, 145066, 57718, 184268, 131912, 49907, 56099,
    181700, 135819, 25198, 56175, 2462, 49150, 206262, 41694, 34202, 21455, 49213, 48724, 188986,
    89210, 216183, 21504, 108479, 248017, 26665, 57772, 57817, 10977, 69481, 177030, 2511, 154632,
    145678, 168583, 89300, 79996, 262763, 212621, 50219, 86082, 12177, 154658, 152067, 93910,
    210681, 96390, 269841, 122657, 89392, 58108, 10407, 20155, 34693, 149545, 93853, 142880,
    28798, 114696, 74144, 120665, 161892, 21945, 201077, 120110, 188399, 72736, 71276, 172780,
    21048, 154844, 89732, 65332, 155407, 20318, 1643, 76869, 128807, 49864, 55642, 214334, 56044,
    152206, 20483, 128832, 28126, 20550, 2445, 9684, 227129, 165377, 79308, 240730, 96194, 87642,
    164823, 48837, 154761, 50037, 129128, 21542, 173199, 92880, 49441, 248032, 216154, 71214,
    84068, 66529, 12928, 44485, 78484, 95127, 198925, 90144, 58222, 257128, 24871, 129270, 273633,
    72271, 57388, 141968, 57437, 30646, 220347, 31804, 56478, 144310, 149279, 119968, 193429,
    197523, 88979, 266480, 56782, 110012, 219276, 87482, 233623, 95100, 114390, 44509, 183648,
    11484, 90293, 216830, 260721, 170183, 292293, 268222, 273670, 243261, 184706, 261120, 272659,
    115112, 177577, 272674, 241015, 152475, 286443, 4386, 115258, 4487, 122928, 38228, 216977,
    269540, 164419, 253840, 207406, 32055, 259114, 146293, 166818, 235972, 146316, 236026, 137338,
    201490, 268252, 268269, 290838, 170594, 78588, 173759, 70237, 268016, 288388, 201710, 67478,
    286168, 137535, 157750, 244883, 102979, 289975, 22700, 271077, 50978, 249197, 275049, 127824,
    14617, 234152, 152894, 244413, 239056, 108720, 38937, 185437, 81606, 111732, 215260, 130316,
    283509, 51378, 158095, 260425, 173852, 103303, 156504, 286575, 118738, 178491, 15127, 213249,
    284101, 60936, 278406, 289568, 208173, 268630, 130612, 251443, 260460, 245110, 5926, 224445,
    130698, 247820, 264643, 221212, 277481, 121466, 85367, 78630, 267059, 219585, 67832, 290556,
    277081, 193855, 252431, 52248, 182693, 232200, 121306, 164439, 265032, 268374, 126955, 264687,
    280040, 238105, 268907, 287767, 280059, 143575, 270677, 68087, 78280, 6862, 255784, 16508,
    104668, 247244, 275854, 111575, 232386, 156127, 233131, 258494, 218989, 153679, 238397,
    202842, 229092, 188086, 271419, 269313, 125006, 261695]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [204155, 76014, 35084, 277864, 29419, 286282, 68433, 105257, 198278, 35090, 279690, 174527,
    174544, 285607, 276342, 205961, 225522, 154096, 268968, 209285, 199914, 190121, 186922,
    256933, 268176, 53224, 63019, 236809, 263275, 68487, 229442, 263551, 197305, 161182, 192485,
    277596, 174771, 236890, 125632, 23623, 221840, 218179, 187199, 231302, 156330, 273533, 239648,
    176019, 172493, 63521, 154322, 23703, 181381, 18008, 225305, 209655, 289392, 139515]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [18337, 45424, 188520, 74666, 7304, 181414, 204496, 139872, 35892, 64383, 53802, 43540, 83670,
    134342, 119877, 63910, 100473, 24173, 88034, 29730, 7357, 47492, 41244, 46799, 7516, 18656,
    36021, 43625, 126841, 30345, 47015, 64216, 53835, 302, 142306, 107769, 35420, 188557, 68906,
    134911, 70711, 18503, 203648, 8062, 194002, 8012, 33505, 655, 8151, 113491, 218278, 96000,
    100627, 106059, 144384, 197429, 79117, 139859, 27765, 98672, 63870, 166303, 54040, 70982,
    109199, 71647, 199806, 176552, 150411, 88102, 64706, 77161, 181100, 132782, 211337, 183899,
    199532, 151697, 189106, 194373, 64385, 71812, 43967, 94656, 100792, 27839, 25086, 70919,
    64475, 139837, 26573, 64857, 204558, 228591, 43116, 41613, 106207, 25003, 106325, 168492,
    100703, 70800, 26367, 214308, 221995, 19418, 211521, 193398, 85001, 255738, 106229, 140591,
    140206, 162021, 149573, 223511, 4195, 47079, 142133, 65397, 33990, 106210, 19509, 54005, 1021,
    8735, 48280, 100811, 142155, 42509, 76585, 219034, 235521, 36850, 140427, 69670, 79654, 76312,
    140526, 34447, 26746, 101435, 75309, 233775, 55580, 48490, 200694, 9579, 65612, 10795, 27816,
    106428, 9232, 88974, 189777, 200425, 80306, 74479, 160050, 220394, 79507, 12091, 226758,
    205410, 57883, 205432, 176191, 145691, 114414, 200825, 172911, 200876, 140747, 25446, 177466,
    28248, 22015, 229258, 216798, 64599, 1063, 92805, 34029, 34410, 1295, 24393, 135270, 43945,
    94715, 133157, 94144, 65528, 188724, 9443, 106590, 2197, 101942, 136352, 194880, 10045,
    181694, 134438, 48593, 133854, 135784, 246614, 150758, 205362, 101231, 121995, 9231, 65258,
    214448, 9295, 168632, 165436, 141957, 189210, 205398, 239853, 109976, 151974, 75146, 199941,
    65768, 21558, 163895, 127117, 209888, 92876, 79912, 145301, 69512, 129178, 227034, 215120,
    154772, 11152, 3293, 204342, 66612, 189968, 154645, 2535, 96795, 56409, 2603, 37751, 161666,
    42626, 65940, 41752, 166445, 108694, 140332, 57197, 34353, 11508, 149309, 97008, 66056,
    102519, 189917, 203881, 66066, 12674, 99898, 289178, 262534, 271358, 267384, 220579, 154911,
    170328, 223829, 277882, 288933, 80973, 201561, 271518, 207549, 146387, 219112, 123459, 95554,
    203963, 5392, 171075, 229379, 231880, 121646, 185845, 247544, 70301, 255592, 6233, 239235,
    213508, 214676, 61777, 279135, 290087, 273843, 162826, 222769, 269968, 71414, 68051, 104328,
    199180, 271179, 248640, 206228, 245455, 213847, 289104, 62794, 259472, 225128, 17187, 242639,
    17251, 274968, 223068, 171234, 271744, 154179, 62963, 110824, 194672, 166275, 118007, 265493]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [7265]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27, 47243, 70600, 27225, 105835, 26166, 70637, 85566, 63937, 41221, 43557, 7410, 46480, 85597,
    189153, 23906, 1372, 19530, 107778, 230975, 26261, 48328, 48208, 200112, 199546, 98703, 8524,
    113661, 48191, 128048, 30530, 109007, 92439, 139850, 156595, 235162, 66569, 177300, 119176,
    127270, 8331, 36132, 135258, 24654, 48291, 100909, 9000, 31580, 223400, 89052, 27911, 89113,
    55769, 98951, 84840, 96783, 145803, 37410, 41772, 102483, 156858, 162130, 146268, 281776,
    208251, 222754, 124551, 127653, 159491, 203456]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [23886, 18380, 47243, 70600, 23947, 85505, 26166, 70637, 176229, 125766, 35474, 54923, 85566,
    43557, 176199, 107778, 230975, 54335, 194698, 41221, 8331, 1372, 128048, 27853, 83790, 65426,
    200112, 109007, 92439, 149199, 156595, 64130, 36132, 48191, 30530, 964, 54622, 55924, 128857,
    206715, 89113, 66569, 187698, 127270, 41778, 46501, 54388, 135258, 100909, 151496, 8922,
    46862, 41657, 2051, 101340, 56000, 49887, 92689, 172877, 222520, 84762, 75156, 189253, 96313,
    231508, 96783, 12258, 181757, 77679, 67187, 77852, 80826, 152557, 228633, 146268, 124551,
    143609, 68111]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [7265]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [27, 63846, 47243, 26166, 23914, 188524, 27225, 118283, 26261, 41221, 47492, 126841, 46480,
    63937, 47015, 71495, 180218, 64216, 134911, 30344, 7410, 53835, 35966, 107769, 18912, 223371,
    655, 176553, 183899, 150411, 119259, 70982, 156595, 111658, 199532, 195450, 92439, 79117,
    43783, 54005, 200112, 166303, 132780, 8642, 204558, 25003, 135246, 98703, 43598, 48328, 48191,
    94859, 94670, 48208, 76585, 36154, 118405, 33544, 71804, 88867, 1372, 1974, 106327, 128048,
    94715, 43116, 1063, 47079, 19673, 54495, 8735, 192632, 2197, 55952, 106229, 9579, 65717,
    231508, 94407, 145803, 2603, 232692, 118592, 172911, 92807, 34025, 101059, 135258, 192642,
    46559, 223400, 2051, 184129, 96210, 27911, 55924, 101942, 48895, 109603, 194880, 56000,
    200694, 48593, 189184, 215639, 119733, 21410, 2347, 189027, 120606, 211979, 209989, 173398,
    76333, 55316, 141957, 9792, 50008, 3293, 167995, 69857, 205432, 187698, 189968, 49549, 12236,
    189896, 90197, 58265, 134451, 102483, 25430, 184440, 140807, 12550, 226044, 41836, 69573,
    64746, 106207, 26437, 48280, 42509, 31580, 180534, 145263, 9892, 87551, 10759, 222040, 149376,
    134434, 128849, 1863, 87631, 27816, 197504, 188604, 140222, 55769, 37072, 11933, 29889,
    176191, 177300, 34599, 106859, 12986, 142675, 114627, 41772, 56445, 175665, 94973, 140849,
    162130, 80908, 133338, 134074, 201278, 194494, 84223, 207549, 206125, 261367, 267864, 60497,
    281728, 266392, 46292, 119795, 187815, 249389, 73139, 173076, 196565, 208251, 74781, 224549,
    103757, 81960, 104234, 265424, 124551, 239235, 75891, 221483, 127653, 162826, 175769, 147700,
    269972, 247049, 104628, 29292, 270479, 118948, 202811, 199469, 289108, 205132, 225128, 17187,
    159274, 285625, 171810, 53170, 253546, 150178, 293272, 62944, 35258, 209404, 159491, 239627,
    63306, 285204, 63326, 245705, 17684, 270929, 253705, 203456, 218247, 240035]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [74666, 70600, 139872, 142306, 53802, 64383, 83670, 7304, 43625, 35892, 70637, 88034, 85597,
    35420, 41244, 27731, 18503, 92453, 43557, 96000, 142155, 126, 24173, 74688, 144384, 27765,
    64857, 7357, 46799, 109007, 100545, 142355, 8524, 8794, 8331, 168492, 218278, 26573, 187496,
    64385, 71812, 26708, 1021, 128732, 221995, 199546, 26746, 235162, 233775, 151892, 150758,
    101231, 9232, 200425, 188962, 74479, 66569, 154645, 2535, 200825, 200876, 86476, 102886,
    149309, 18656, 71647, 36132, 24393, 100703, 118422, 25086, 70919, 134220, 228591, 85001,
    20363, 235449, 200413, 79654, 140526, 2181, 135784, 106428, 214448, 89117, 189210, 98951,
    57883, 66599, 189962, 96795, 93004, 134252, 161666, 89363, 114400, 119176, 58122, 42626,
    170030, 66827, 57189, 11508, 156858, 11599, 66066, 216798, 154911, 274722, 286473, 51145,
    271586, 265268, 255900, 175981, 281776, 185845, 23008, 153235, 261504, 153285, 61777, 82388,
    279135, 222769, 16003, 52325, 71414, 68051, 250797, 283205, 232414, 224943, 62786, 223068,
    171234, 271744, 92101]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [76146, 26157, 27170, 70637, 188542, 43625, 43635, 46785, 78339, 70600, 386, 74071, 18736,
    200073, 31190, 7364, 43190, 69043, 8988, 7296, 18503, 126, 85737, 235162, 27325, 8331, 36132,
    26455, 128732, 134220, 199546, 27665, 228591, 211959, 233775, 69379, 122107, 93004, 119180,
    192726, 97054, 64185, 1138, 71812, 112139, 190240, 194019, 2003, 2181, 89117, 172877, 122533,
    65874, 161666, 247404, 166475, 134261, 3767, 3777, 11552, 11599, 21071, 233754, 218941, 90620,
    154911, 22464, 274722, 223989, 167071, 158446, 153235, 267030, 224518, 288846, 118000, 92101]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [47231, 27170, 42350, 74666, 31190, 159824, 43625, 200073, 7304, 35420, 64130, 70600, 18736,
    70637, 92453, 54924, 96000, 126, 69043, 18503, 7357, 142355, 8794, 46799, 43557, 109007,
    71812, 36132, 1021, 27853, 215734, 134220, 8265, 199546, 54754, 132624, 77301, 235162, 66569,
    93004, 57963, 166475, 12258, 3382, 66056, 216798, 27325, 8331, 64385, 112139, 48348, 194019,
    128732, 200448, 2181, 233775, 151892, 200519, 135786, 150758, 106428, 9232, 89117, 172877,
    189210, 69411, 101601, 102013, 98951, 57887, 96783, 247404, 114400, 11599, 189994, 66066,
    233754, 274722, 51145, 220975, 173966, 153235, 224518, 261504, 202569, 222769, 71414, 68051,
    62786, 261803, 118000, 156348]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [76154, 26157, 160570, 27170, 53802, 142306, 36039, 46785, 7643, 35892, 386, 35909, 78339,
    18736, 200073, 149155, 83670, 24173, 96000, 7357, 85597, 64235, 19083, 85715, 199546, 7304,
    66199, 168492, 74688, 27853, 275017, 235162, 151892, 188962, 64385, 36134, 1021, 24393, 48348,
    194019, 19403, 25086, 221995, 70919, 228591, 20363, 220266, 49799, 21293, 74743, 106428,
    69411, 152016, 189962, 169675, 50314, 89363, 58122, 2762, 77695, 42902, 86476, 11508, 11599,
    21071, 286473, 51145, 5764, 229379, 190340, 173966, 255592, 160251, 271758, 98428, 92101]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27, 18337, 47243, 70600, 26166, 42350, 74666, 7304, 27225, 85566, 70637, 125766, 41244, 41221,
    139872, 7516, 126841, 35474, 53802, 46799, 43625, 18503, 63937, 47492, 30344, 46501, 24173,
    29623, 43557, 64130, 35420, 69043, 230975, 8477, 7395, 18912, 53835, 27731, 134220, 100545,
    218278, 1372, 200112, 176310, 92439, 151496, 96000, 109007, 109199, 19648, 7357, 107769,
    34029, 132780, 79117, 54744, 183899, 156595, 8642, 204558, 18656, 8331, 71812, 27694, 30530,
    142155, 27853, 76585, 211521, 24680, 154645, 41613, 142135, 64385, 36132, 107778, 48191,
    100794, 48291, 188712, 8794, 200448, 150758, 106428, 9232, 93004, 12258, 140747, 92805, 48146,
    8731, 96156, 94715, 77301, 79654, 151755, 26746, 55924, 101435, 10759, 48593, 189184, 9579,
    101231, 212718, 101601, 74479, 3293, 66569, 187698, 232692, 172911, 41752, 65977, 134451,
    57189, 127270, 122368, 216723, 69954, 211487, 26890, 149309, 25446, 11599, 66056, 64599,
    69573, 64746, 8867, 135258, 1021, 85923, 48208, 43945, 8231, 7711, 33544, 219034, 2051, 9892,
    69670, 200391, 168431, 65528, 2197, 101942, 24742, 227072, 79370, 75309, 233775, 56000,
    223437, 135786, 128849, 161562, 189027, 120606, 27816, 76333, 55316, 89117, 172877, 214341,
    231508, 66584, 29889, 56921, 189962, 50742, 96726, 96783, 247404, 177067, 3382, 42626, 187630,
    57169, 57207, 34353, 177316, 58745, 181531, 194086, 41772, 184440, 77275, 28862, 96953,
    189994, 177202, 177359, 210042, 216662, 66066, 216798, 220579, 195982, 290141, 115380, 291007,
    115430, 41991, 274722, 271518, 123375, 81078, 51145, 158050, 236193, 22868, 116101, 208251,
    185845, 185857, 124551, 239235, 82317, 211776, 222769, 269968, 39801, 71414, 68051, 199180,
    197972, 196886, 255256, 224943, 62786, 225757, 205132, 62833, 261803, 163095, 271744, 293272,
    62961, 226444, 188132, 239627, 68546, 63326, 203456, 265493, 218247]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [42365, 45424, 181414, 188520, 64216, 29730, 176199, 31190, 64383, 24376, 36021, 302, 655,
    100473, 35982, 194002, 47748, 100593, 176552, 134342, 47015, 142306, 144384, 100811, 139863,
    212513, 33990, 54005, 192633, 215734, 166303, 34447, 189968, 2535, 100270, 114414, 77679,
    87379, 19673, 106207, 106210, 113491, 83790, 113519, 199532, 98672, 194373, 46862, 85001,
    227092, 133854, 65612, 80306, 50702, 57883, 205424, 200876, 140328, 11508, 229258, 152557,
    277882, 146387, 271594, 213508, 61777, 290087, 247008, 247049, 6843, 274968, 209317]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [47231, 200073, 31190, 35982, 23914, 176199, 7410, 188524, 47748, 43190, 166303, 48328, 128048,
    144384, 47015, 19673, 33990, 1974, 189968, 11508, 120867, 183851, 106207, 54495, 94859,
    192633, 215734, 98703, 199532, 212513, 2181, 188604, 204710, 140664, 50702, 205432, 177300,
    49549, 145387, 164259, 162130, 162162, 152557, 194494, 222282, 271573, 127653, 247049, 62944,
    270929]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [47231, 42365, 68776, 31190, 29730, 23914, 200073, 24376, 35982, 7410, 188524, 47748, 43190,
    134342, 188218, 19673, 33990, 94859, 106137, 74695, 2535, 86475, 183851, 108246, 69292,
    192633, 113491, 100811, 215734, 113519, 54754, 161331, 46862, 212513, 134517, 2181, 1673,
    65612, 50702, 57887, 177300, 66730, 166475, 114539, 169901, 173471, 152557, 222282, 246732,
    247049, 234829]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [45424, 64216, 188520, 23914, 46480, 64383, 7410, 48328, 1974, 166303, 194002, 27765, 180218,
    100473, 176553, 150411, 8524, 134342, 142306, 26261, 144384, 655, 139859, 34447, 47015, 34410,
    33990, 54005, 181100, 128048, 70919, 194373, 96210, 205432, 189968, 2535, 114400, 71647,
    47079, 106207, 19690, 106210, 25003, 192642, 98703, 199532, 54754, 98672, 228591, 85001,
    31580, 200413, 2181, 216547, 227092, 188604, 57883, 66612, 49549, 37410, 200876, 140332,
    11508, 229258, 162130, 154911, 194494, 146268, 13982, 271586, 213508, 127653, 61777, 162826,
    147700, 247049, 17187, 274968, 53170, 209404, 159491]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [7265]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 20 24 m17 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [7265]
private theorem eq18 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-2, -1, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [70600, 18337, 188524, 7322, 42350, 26166, 63846, 18370, 70637, 63902, 43557, 63877, 18503,
    63937, 7410, 53835, 43706, 69043, 30344, 43190, 181428, 31190, 47481, 108195, 27286, 43625,
    41221, 30277, 181392, 200073, 190403, 31380, 7542, 36132, 182421, 26282, 94859, 69271, 183757,
    19152, 43945, 26477, 100995, 29806, 7856, 188569, 151494, 8151, 242805, 200277, 76994, 47589,
    100545, 111223, 166022, 113202, 29936, 48191, 109862, 132818, 88346, 71667, 105980, 109494,
    36050, 47620, 209788, 127180, 92439, 48230, 110852, 54375, 18912, 163701, 27853, 7943, 109007,
    8265, 88867, 8121, 100226, 27731, 120802, 64434, 164352, 200337, 215734, 47748, 79035, 257356,
    96106, 8405, 27694, 1974, 64623, 8731, 46829, 70995, 31478, 41613, 192632, 19648, 8642, 70879,
    226634, 220255, 8702, 33544, 69573, 19673, 48291, 712, 27592, 183339, 54984, 31432, 131489,
    127521, 209802, 85737, 8867, 64473, 119926, 8988, 8331, 233775, 190886, 80280, 145263, 132601,
    94795, 134756, 231023, 168427, 45944, 55924, 101942, 28108, 200519, 10104, 188339, 72003,
    88142, 197495, 2347, 181700, 212589, 30845, 30335, 48656, 106710, 212340, 141959, 55769,
    26665, 200448, 44033, 65473, 132624, 142171, 9421, 151747, 77327, 2181, 152386, 109642, 25198,
    49150, 75111, 165377, 214437, 36726, 55316, 89117, 172877, 112931, 204710, 140664, 112044,
    20650, 187698, 222463, 247404, 66709, 174981, 267941, 20140, 71276, 30654, 25582, 199600,
    21152, 118486, 79356, 133142, 223400, 45539, 31231, 9892, 69670, 199987, 192773, 214334,
    246614, 44397, 28122, 87631, 206727, 101529, 154725, 49188, 140222, 107825, 167967, 21558,
    249779, 79928, 233623, 233712, 95081, 233637, 177300, 106833, 195527, 131629, 30934, 93004,
    49549, 80407, 269845, 145387, 190288, 160075, 156982, 44266, 37825, 96504, 96523, 89505,
    136522, 118592, 156829, 11447, 34695, 57388, 20999, 166406, 11552, 11599, 220543, 177202,
    218931, 41823, 216798, 206951, 131740, 22163, 150521, 99219, 29926, 80590, 4273, 58536,
    122606, 65056, 32975, 113179, 235269, 48724, 44193, 183015, 49275, 154761, 50037, 56782,
    102699, 122131, 206876, 87482, 129178, 129026, 66529, 66584, 79533, 184623, 210658, 176191,
    166475, 89392, 50382, 42570, 77570, 21658, 95165, 182568, 28698, 106911, 58651, 10357, 215196,
    57033, 200847, 80513, 44619, 95279, 180609, 142685, 21894, 227109, 58190, 133284, 72691,
    41772, 70026, 11486, 127629, 66006, 102504, 229861, 162113, 180484, 41801, 219078, 41826,
    94973, 140849, 83934, 136261, 89746, 80689, 4268, 50913, 190868, 140907, 156927, 65528,
    205398, 237262, 225588, 28186, 92880, 49441, 199554, 30450, 254781, 50219, 170000, 216716,
    24855, 195650, 122368, 57317, 71098, 84864, 80620, 12850, 114941, 77852, 85412, 282995,
    132890, 276146, 277185, 286899, 248130, 84170, 216919, 4313, 133338, 220074, 44876, 173557,
    152557, 122928, 97302, 90735, 99375, 13493, 281009, 177654, 136868, 251240, 170396, 93406,
    204772, 162258, 271023, 285329, 197778, 207340, 196082, 212905, 162342, 59427, 220732, 22464,
    274722, 185045, 22481, 59731, 271999, 268016, 290016, 288388, 240624, 181149, 59796, 97716,
    286202, 206141, 149898, 91268, 22607, 60006, 45076, 282839, 270714, 284329, 260033, 155880,
    271077, 60230, 201913, 81428, 181943, 243480, 266658, 257536, 284350, 178319, 130204, 38802,
    222282, 224171, 213059, 281128, 81590, 253860, 158050, 246732, 275079, 185469, 217310, 39029,
    5330, 282418, 170825, 60635, 280469, 271782]
private theorem eq19c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [202081, 22777, 123898, 51466, 130442, 277961, 256017, 14934, 207994, 249312, 202151, 266232,
    51542, 112466, 189585, 116048, 248975, 172343, 260738, 258705, 107980, 176037, 284097, 60936,
    25915, 245069, 158336, 120215, 39355, 249930, 185839, 153204, 153235, 224492, 158504, 224518,
    138011, 15308, 271619, 142301, 243101, 271125, 147148, 174041, 143316, 153328, 270406, 226248,
    195295, 169319, 221324, 126920, 82079, 119100, 6127, 267652, 204033, 239175, 130841, 127959,
    248513, 82172, 15792, 147470, 116624, 226332, 82260, 164038, 15902, 208543, 88433, 162745,
    264661, 182041, 221477, 211784, 126947, 52315, 191939, 6313, 232861, 270173, 247049, 71414,
    290190, 287767, 280059, 263454, 227842, 286227, 186345, 6553, 161187, 31065, 150724, 208741,
    261643, 16282, 227930, 250671, 52554, 227973, 251597, 179102, 16353, 286246, 270677, 68087,
    265049, 133615, 134751, 40090, 202690, 16516, 108855, 169363, 138469, 271921, 219726, 286187,
    226520, 29320, 82715, 138696, 256047, 153679, 238397, 219260, 180985, 237891, 264351, 245367,
    195165, 29354, 47198, 52784, 255307, 167631, 7182, 153809, 270813, 291275, 273938, 75984,
    254151, 279707, 62794, 288545, 179444, 53127, 263647, 234829, 257340, 213903, 86980, 53202,
    105278, 45295, 53309, 165900, 148634, 45319, 228303, 91805, 267935, 286309, 274331, 246093,
    83388, 43481, 40735, 245620, 264382, 17616, 161158, 214052, 99648, 245678, 187128, 258057,
    63298, 197315, 245705, 63359, 179772, 286355, 163480, 187201, 118000, 156348, 197355, 277620,
    171329, 163565, 181021, 17971, 274980, 203456, 63544, 23703, 198219, 209655, 222354, 209703,
    286410, 180101, 118195, 278662, 286121, 159788, 273603, 139696]
private theorem eq19c450 : m19c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [181194, 47231, 47243, 43511, 7304, 42365, 23914, 111616, 68776, 29730, 18760, 126841, 85566,
    78815, 53965, 46501, 107769, 26231, 35982, 7527, 125766, 74833, 139740, 45628, 24097, 35420,
    18950, 47492, 87379, 24376, 188218, 27325, 30357, 64130, 53802, 18573, 43043, 176229, 194385,
    53949, 69294, 94305, 187516, 71651, 74695, 251091, 132780, 47031, 8782, 919, 154562, 183899,
    8794, 161331, 92805, 33939, 1430, 54511, 43689, 111200, 134994, 111919, 94614, 79020, 183851,
    181283, 1372, 54702, 135258, 125829, 24562, 8451, 113505, 24420, 135082, 273419, 79370, 70885,
    48146, 71916, 64533, 8884, 200112, 7719, 206243, 64276, 149199, 24680, 29843, 8853, 9579,
    12383, 64746, 48140, 48208, 48280, 94715, 2003, 181078, 212513, 184129, 180534, 89166, 200382,
    134517, 150256, 197586, 206850, 231024, 223437, 49043, 210645, 206262, 188604, 21542, 127117,
    12922, 66569, 56921, 89300, 57887, 212621, 152054, 154658, 152067, 57977, 12258, 177425,
    136464, 25368, 86475, 184440, 58364, 177359, 169901, 45816, 133208, 77088, 34121, 30530,
    48348, 28345, 77301, 88471, 72174, 190697, 56000, 48593, 34299, 128849, 161562, 212718,
    197508, 79308, 9231, 188984, 74479, 239853, 222520, 25309, 189253, 231508, 84068, 79996,
    174968, 50742, 96783, 56418, 3382, 220430, 136491, 136042, 129409, 169736, 156861, 72271,
    28862, 141982, 96953, 120867, 210042, 95438, 177577, 81078, 75661, 50978, 152894, 220975,
    39059, 215298, 283095, 173925, 67878, 269653, 124551, 252431, 287913, 121306, 221500, 268907,
    82524, 134188, 193894, 189342, 116942, 6581, 45733, 208732, 202794, 179225, 264247, 224943,
    268968, 199914, 214030, 93617, 83421, 156330, 154322, 218247, 76104]
private theorem eq20 : m19 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27, 30244, 180194, 87170, 7516, 18704, 389, 84671, 7357, 204260, 150243, 220239, 182986,
    139872, 76819, 55028, 139764, 96000, 189864, 107778, 100944, 72086, 45461, 134220, 111682,
    24742, 169660, 89355, 37812, 58308, 41244, 64599, 131789, 106210, 1097, 26545, 108246, 164809,
    54575, 100811, 142155, 180405, 176623, 85977, 94144, 66321, 9506, 56044, 189184, 34277,
    106428, 112107, 145678, 154645, 101751, 286435, 220698, 166937, 81551, 229688]
private theorem eq21 : m20 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 7, -1) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [27, 30244, 31141, 47278, 100495, 73578, 87170, 18704, 24366, 70662, 54924, 47305, 204260,
    109454, 71734, 107656, 205338, 211367, 19451, 89355, 135326, 72086, 45461, 112107, 139758,
    47341, 24962, 26545, 108246, 19561, 24581, 131408, 220239, 206480, 88449, 122021, 183386,
    113742, 76333, 33257, 45864, 46635, 122296, 101753, 187610, 102323, 89566, 79536, 162130,
    90620, 194494, 292615, 118694, 199678, 115951, 187772, 256625, 148554]
private theorem eq22 : m20 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 5, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 24 m22 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [78324, 31141, 47278, 111250, 87170, 7357, 24366, 203648, 100495, 7516, 70662, 139764, 150243,
    18704, 389, 204260, 139758, 84671, 107656, 107778, 193398, 111682, 109454, 359, 96000, 135326,
    26731, 34059, 72086, 7924, 203704, 34086, 9506, 173198, 28499, 232538, 169660, 89355, 122296,
    102323, 58308, 47341, 43577, 100865, 1097, 26545, 108246, 100944, 54575, 45461, 180407, 837,
    180327, 176623, 113742, 222040, 102028, 112107, 177102, 101751, 21071, 288856, 220698, 292615,
    67621, 276556, 32135, 81551, 118694, 199678, 115951, 187772, 225575, 229593, 265879, 104495,
    148554, 253971]
private theorem eq23 : m20 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 7, -3) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [27, 30244, 180194, 76, 73578, 74071, 139872, 54924, 159824, 84671, 204260, 220239, 71734, 7357,
    96000, 1205, 134220, 48328, 164809, 142155, 98703, 85492, 64599, 131789, 34025, 24962, 1097,
    54005, 108246, 180407, 176623, 128909, 212382, 75309, 56044, 189184, 34277, 27816, 2511,
    145678, 65874, 205432, 44453, 45864, 46635, 187610, 65332, 162130, 194494, 81551, 14841,
    115951, 187772, 256625, 173966, 285464, 62944]
private theorem eq24 : m20 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 5, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [32756, 47231, 210818, 27158, 47278, 23914, 193363, 111616, 47341, 7364, 181464, 139758, 29730,
    47362, 43577, 359, 46501, 159824, 100571, 96069, 183185, 139713, 74071, 100495, 27325, 232907,
    73578, 188557, 88728, 118317, 18708, 63977, 35437, 107656, 74695, 18642, 252518, 35982, 76819,
    121868, 109450, 1270, 26455, 26360, 7820, 70694, 180327, 72126, 125766, 44107, 200207, 7924,
    7835, 211880, 8794, 19561, 98665, 150350, 231461, 47666, 8853, 1138, 131408, 270965, 98703,
    27704, 25032, 47932, 48348, 8451, 1430, 55003, 106357, 30557, 131809, 139932, 24487, 1819,
    47079, 919, 1117, 54409, 69294, 211367, 113666, 76261, 149199, 199801, 190438, 206480, 65442,
    269112, 34299, 189951, 26525, 79308, 253818, 49998, 122121, 34029, 135326, 33557, 106112,
    31491, 64585, 88449, 141872, 212513, 144405, 77503, 66409, 26652, 135861, 34210, 257110,
    79472, 109944, 94996, 37072, 190774, 94407, 66697, 34627, 89355, 3382, 37238, 80453, 129241,
    99087, 37902, 229249, 169914, 12839, 84980, 34059, 19083, 120440, 180530, 2091, 254219, 2998,
    9371, 37600, 34277, 48621, 56152, 49938, 164300, 87220, 66438, 85894, 164823, 106746, 184111,
    119165, 154618, 87698, 102065, 56921, 131971, 46635, 120991, 122296, 101753, 215751, 102323,
    37293, 169736, 110128, 80184, 57433, 120867, 144525, 37939, 22141, 127300, 129284, 100273,
    57522, 131758, 149749, 58576, 288856, 85431, 162130, 90620, 44801, 182650, 13347, 157304,
    243272, 150799, 256999, 215881, 186055, 128354, 124447, 158663, 237604, 168085, 291524,
    196714, 249568, 61786, 237698, 16089, 257770, 229426, 293615, 230880, 202769, 226406, 217788,
    264247, 224943, 202840, 169385, 180997, 249743, 292542, 228178, 193122, 221732, 234876,
    268180, 156309, 213965, 42166, 282707, 98211, 260615, 154322, 287707, 180123]
private theorem eq25 : m19 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-4, 1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [7265]
private theorem eq26 : m25 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 3, -5) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [7265]
private theorem eq27 : m25 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 1, -7) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [63792, 31133, 47243, 78308, 141816, 205926, 64130, 85551, 134849, 18573, 47407, 121798, 33973,
    43043, 64071, 19725, 32773, 64153, 24366, 70662, 47492, 74672, 94687, 203648, 63935, 27334,
    113585, 71812, 135231, 34428, 8090, 184075, 92854, 156861, 26731, 48198, 85817, 176148,
    107697, 113505, 54080, 70853, 231448, 183625, 111669, 128849, 101235, 231508, 65909, 66025,
    34733, 108508, 207260, 97671, 153619, 249993, 255641, 148554, 141794]
private theorem eq28 : m25 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 3, -7) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 24 m28 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [7265]
private theorem eq29 : m25 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 1, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [47231, 47243, 31141, 210818, 42365, 47278, 35379, 111616, 68776, 78324, 193363, 87170, 53802,
    70662, 188218, 29730, 24366, 359, 7381, 46501, 47341, 232907, 210527, 159824, 18573, 203648,
    47305, 119117, 43577, 181464, 96069, 64071, 85566, 100571, 24097, 27325, 30295, 125766,
    139758, 43043, 100495, 87379, 18704, 64130, 252657, 200218, 176229, 205926, 107656, 161349,
    252518, 85534, 109454, 190420, 132782, 183948, 47492, 211367, 7924, 94687, 111200, 70694,
    54443, 19493, 183851, 140060, 70791, 44107, 100794, 54145, 111919, 47793, 180327, 8794, 85923,
    85630, 154562, 128715, 33926, 181283, 1372, 26545, 26731, 1430, 194385, 113505, 134994,
    199254, 30557, 149199, 199801, 206480, 98703, 203704, 1270, 34121, 135326, 919, 125829,
    108246, 54409, 47932, 69294, 106357, 113666, 34086, 74997, 8668, 273419, 79122, 8318, 134517,
    34299, 189951, 231508, 101753, 34029, 48140, 54702, 135258, 8183, 84980, 34059, 190247, 8451,
    48282, 64276, 2091, 200382, 55158, 9506, 176998, 101235, 88401, 113789, 151985, 28499, 56921,
    57977, 89355, 136464, 46635, 122300, 102323, 229249, 37939, 28893, 12839, 70885, 64746, 48126,
    76819, 72086, 74695, 76585, 88449, 212513, 2051, 183625, 180525, 260956, 122021, 71955, 83839,
    200925, 190697, 113742, 206850, 11889, 101340, 231024, 56000, 223437, 48593, 34277, 77495,
    48621, 210645, 197508, 79308, 257118, 188984, 222520, 173198, 238559, 232538, 98967, 69876,
    131971, 3382, 177425, 36759, 136491, 237984, 37293, 169736, 79536, 110128, 156861, 66915,
    44719, 83902, 120867, 69531, 33349, 136253, 129310, 77747, 244775, 37554, 131758, 288856,
    87775, 90620, 166686, 150799, 235847, 146244, 288381, 227332, 67621, 146648, 14509, 32135,
    199877, 146769, 118694, 196443, 199678, 237576, 61387, 82022, 112565, 130854, 256757, 293615,
    104495, 202794, 264247, 217813, 224943, 156147, 105039, 249743, 273266, 234876, 148554,
    253971, 254507, 42166, 91746, 282707, 98211, 197407, 287707, 53578]
private theorem eq30 : m19 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-4, 3, -3) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [181194, 7304, 43511, 23914, 111250, 121798, 30357, 7527, 107769, 150243, 43689, 35420, 18825,
    24562, 74833, 78815, 19561, 54511, 27857, 8853, 2003, 181078, 111686, 79848, 126841, 389,
    26231, 100865, 48146, 100944, 54575, 94614, 183899, 49043, 189455, 239853, 127117, 75211,
    112107, 169660, 12383, 276556, 50968, 81551, 269653, 225575, 154322]
private theorem eq31 : m30 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 7, -5) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [63792, 27158, 78308, 23914, 121798, 32773, 53851, 18642, 63977, 78339, 64816, 88066, 78757,
    35437, 34428, 131408, 54080, 26525, 34501, 100865, 33557, 19561, 54995, 113585, 257363, 65442,
    96213, 135861, 119165, 154618, 75211, 129284, 162130, 182650, 97671, 223953, 230486, 193122,
    260615, 83454, 154322, 225291]
private theorem eq32 : m30 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 5, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [63792, 43511, 121798, 30357, 107769, 53851, 63990, 226949, 18825, 64816, 78757, 389, 34428,
    94715, 257363, 26525, 79848, 34501, 100865, 54575, 55003, 200112, 65442, 79611, 144981, 79370,
    3095, 49043, 88579, 135861, 20586, 119165, 127117, 75211, 56449, 129284, 95344, 232936,
    190970, 276556, 81543, 225575, 40341, 193122, 53556]
private theorem eq33 : m30 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 7, -7) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 24 m33 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [181194, 7304, 43511, 23914, 63990, 18642, 139713, 107769, 73578, 7527, 43689, 64816, 26525,
    100865, 54995, 88857, 131408, 150350, 94614, 79020, 8853, 34501, 26231, 19561, 200112, 270965,
    183386, 34155, 49043, 135894, 33257, 239853, 119165, 127117, 12383, 162130, 243272, 73083,
    50968, 154322]
private theorem eq34 : m30 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 5, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [181194, 27, 63838, 30244, 47243, 23914, 126841, 7364, 7381, 107769, 35966, 73578, 359, 18760,
    78339, 27225, 24097, 74071, 88714, 88728, 47492, 45628, 27325, 26231, 18736, 7552, 47362,
    255504, 205338, 54273, 30586, 73607, 154562, 203671, 71734, 107656, 132780, 54924, 204260,
    94305, 25003, 200112, 43689, 94614, 159824, 18573, 26455, 69294, 94715, 8394, 43783, 53913,
    19561, 48208, 223370, 19451, 8782, 8853, 204558, 1270, 92807, 1138, 48328, 24962, 54005,
    135258, 98703, 64185, 1372, 1097, 64533, 156595, 154792, 45816, 47079, 71804, 8183, 48348,
    1430, 8884, 229725, 144413, 136383, 65245, 189184, 188604, 189210, 94407, 66697, 152054,
    106207, 34025, 101059, 200207, 88912, 48280, 76585, 118405, 180530, 96210, 129353, 200387,
    150256, 183386, 31243, 206577, 34277, 184268, 77503, 21373, 1819, 212560, 49907, 56175, 9684,
    76333, 88534, 85894, 27991, 79472, 106746, 34238, 33257, 37072, 57887, 44453, 152067, 93910,
    46635, 129241, 277151, 12383, 2704, 10407, 189297, 134451, 114696, 140807, 229249, 233754,
    1063, 70885, 64746, 2051, 184129, 128909, 254380, 2091, 151884, 78414, 190697, 212382, 49816,
    135762, 56000, 48593, 34299, 9579, 168283, 128849, 189951, 193429, 26652, 212718, 197504,
    79308, 9302, 164823, 108479, 69407, 11933, 231508, 167995, 65874, 95100, 189972, 145803,
    169675, 192726, 232692, 45864, 80453, 177134, 169727, 187610, 99087, 89566, 2721, 136591,
    198486, 89589, 66842, 257128, 114653, 57254, 183648, 188399, 203886, 235626, 162130, 90620,
    67372, 194494, 292571, 273726, 67478, 59819, 199877, 293190, 275603, 226833, 253031, 187772,
    283095, 210241, 14994, 116319, 130698, 137997, 224549, 124551, 291524, 164439, 276728, 175769,
    6886, 247221, 196886, 147950, 217735, 275854, 186574, 202842, 221732, 83073, 30222, 171810,
    268180, 293272, 62944, 156309, 165140, 95757, 198404, 285190, 63312, 17684, 258422, 154322,
    287707, 270627, 76104, 18051]
private theorem eq35 : m19 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-4, 1, -1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [63799, 47231, 111616, 43511, 27170, 7304, 35420, 125766, 76, 46501, 84663, 64276, 8794, 74833,
    64130, 7527, 24420, 135082, 167947, 164809, 134220, 183899, 161331, 71812, 54702, 1205, 31364,
    54754, 9232, 66569, 12258, 3382, 71651, 131789, 64385, 128048, 94749, 212513, 89166, 227072,
    206850, 74479, 2511, 56921, 145678, 69857, 50742, 166452, 96783, 37902, 28862, 96953, 120867,
    172780, 65332, 157750, 173374, 220975, 265251, 118891, 116352, 239235, 249568, 61786, 268907,
    261803, 209285, 199914, 139515]
private theorem eq36 : m35 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 3, -1) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [7265]
private theorem eq37 : m35 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 1, -3) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [47231, 111616, 47278, 43511, 210818, 87170, 78815, 46501, 88736, 35420, 7527, 35982, 100495,
    87379, 125766, 64276, 198301, 47305, 64155, 29730, 74695, 64816, 8794, 74833, 18704, 64130,
    76819, 161331, 181283, 54702, 113666, 111919, 31364, 270965, 206480, 253818, 47341, 43043,
    34121, 27704, 131408, 227072, 206262, 113789, 49998, 89355, 3382, 101753, 102323, 48140,
    135326, 33557, 919, 1117, 71916, 19083, 27624, 88449, 212513, 71955, 2283, 66438, 2511,
    152016, 66569, 56921, 96783, 122296, 136491, 25368, 169736, 37902, 120867, 292615, 118694,
    199678, 29079, 115951, 256625, 196714, 61786, 230880, 247863, 202794, 226406, 264247, 224943,
    234876, 199914, 17868]
private theorem eq38 : m35 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 3, -3) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 24 m38 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [7265]
private theorem eq39 : m35 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-8, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [76146, 63799, 188524, 23914, 63877, 131344, 46785, 78339, 35909, 23954, 18639, 18736, 95964,
    27227, 43598, 200073, 7643, 92548, 85597, 68839, 7540, 35462, 134911, 181392, 386, 64235, 655,
    200222, 8147, 230971, 262512, 175873, 94631, 106093, 7943, 100821, 200150, 8012, 84663, 92439,
    85715, 85631, 200112, 131365, 26329, 33921, 46524, 189831, 229725, 135082, 141863, 226638,
    19277, 48191, 88836, 131543, 199532, 78896, 1207, 19083, 176561, 126861, 19256, 70768, 92807,
    25003, 92498, 27853, 26297, 169200, 112139, 192642, 194783, 19673, 46927, 101069, 27690,
    36134, 135246, 54495, 176487, 128048, 48208, 48269, 48348, 192632, 74688, 54553, 66199, 19690,
    26437, 26280, 26360, 45816, 131789, 199825, 8735, 110852, 71812, 19509, 84976, 8019, 1297,
    76824, 140433, 184002, 219501, 87429, 128909, 219851, 98766, 235162, 267279, 27816, 188962,
    69407, 50008, 122107, 141872, 144310, 20322, 254380, 145263, 96210, 135437, 200387, 169549,
    89056, 65159, 10678, 113179, 144425, 176734, 109603, 31243, 48906, 199026, 101137, 55271,
    254447, 128737, 140183, 144997, 140646, 34210, 188604, 258228, 65275, 199862, 237049, 9792,
    65717, 10882, 176645, 71804, 1514, 184147, 180530, 216119, 205346, 72135, 113967, 48895,
    181592, 27787, 2287, 252538, 189777, 25224, 165436, 45487, 156411, 56748, 141957, 55330,
    88995, 151966, 160054, 108604, 56867, 11043, 92959, 96322, 65894, 154813, 44501, 119176, 3638,
    134261, 77687, 120665, 102483, 22015, 96589, 25520, 229863, 96961, 164259, 122430, 136654,
    57437, 44286, 57450, 94955, 216669, 21071, 97054, 41823, 102538, 140849, 107011, 95384,
    122598, 120702, 135627, 9900, 190697, 48490, 1741, 9500, 135894, 216183, 11933, 154761,
    259880, 266480, 49352, 162046, 211087, 10977, 112002, 184398, 120880, 79979, 30450, 145185,
    69857, 86245, 187698, 166452, 209908, 12973, 66697, 190790, 30930, 169675, 28216, 58108,
    118592, 58724, 96869, 76390, 169842, 211461, 46641, 57161, 57183, 140747, 172154, 77710,
    136631, 86476, 110139, 156858, 175665, 11599, 175913, 177359, 226052, 84081, 144525, 232921,
    166155, 3839, 38079, 21123, 111296, 80236, 156896, 72310, 93172, 140905, 80620, 140942,
    222120, 69437, 173199, 154619, 122502, 96707, 74506, 66562, 34551, 29889, 96726, 30878, 28586,
    95111, 180613, 101800, 20155, 260831, 56445, 140786, 43304, 145496, 223547, 58459, 111459,
    89746, 10568, 11744, 121077, 58527, 199082, 233783, 84151, 134033, 226550, 266291, 75453,
    97138, 269021, 280964, 84170, 233944, 177577, 241015, 90632, 184795, 115216, 146112, 43318,
    115391, 211276, 149840, 269557, 228640, 283249, 182377, 143068, 38479, 100185, 283271, 166828,
    74564, 207471, 277882, 288929, 75594, 97604, 38514, 80973, 201561, 22464, 22481, 217139,
    271025, 97716, 162495, 166937, 261367, 286473, 276631, 45053, 231332, 97814, 239910, 45065,
    286480, 244620, 47155, 160977, 223010, 164659, 137622, 45076, 146541, 279591, 157827, 133056,
    123571, 259213, 268303, 191404, 289975, 244164, 227388, 286505, 217192, 210168, 279964,
    123673, 285016, 207847, 187754, 217208, 280400, 249014, 267590, 51145, 60396, 213059, 217256,
    51253, 185439, 253031, 215260, 146857, 231759, 60564, 185524, 156504, 143193, 15053, 15127,
    158277, 130515, 5764, 236258, 61007, 229379, 195253, 195270, 193791, 208185, 130629, 5926,
    173950, 137909, 15225, 137975, 267030, 198587, 103668, 249446, 273825, 78630, 61209, 70291,
    173987, 130755, 275206, 261555, 232009, 232023, 144636, 174050, 277986, 119224]
private theorem eq40c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [253104, 82022, 239166, 221320, 103927, 264189, 275248, 175269, 241558, 108789, 205094, 174429,
    150087, 99594, 195184, 105178, 97933, 240118, 239999, 286698, 241861, 29423, 53038, 108890,
    241900, 198278, 248678, 289108, 154095, 17170, 274968, 182236, 179474, 286716, 218812, 171810,
    209293, 190121, 150178, 159334, 268180, 254185, 198404, 263749, 125438, 248838, 261884,
    163408, 205193, 264892, 239627, 63298, 70560, 174771, 252007, 92073, 267099, 244532, 270929,
    63468, 285557, 40818, 203435, 166189, 209643, 218222, 203456, 240033, 92190, 198420, 280219,
    187345, 141732, 105536, 228573, 267136, 53536, 216378, 108977, 292713, 287723, 203513, 291318,
    214180, 118195, 267784, 183173, 159754, 203576, 274075, 273603, 105791]
private theorem eq40c450 : m40c0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1,
  1) c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1, 1)
  (c40c0 ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [7265]
private theorem eq41 : m40 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-4, -1, 3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [7265]
private theorem eq42 : m40 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-4, -3, 1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [7265]
private theorem eq43 : m40 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-4, -1, 1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 24 m43 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [7265]
private theorem eq44 : m40 ||| fastAccum 6555 maskTab 15 pool (5, 2, 5) (-4, -3, 3) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 24 m44 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,7,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,5,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,7,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,5,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (5,2,5) (-4,3,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,3,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,1,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,3,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,1,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (5,2,5) (-4,1,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,7,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,5,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,7,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,5,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (5,2,5) (-4,3,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done17 : Certified 19 23 dirs19 dirs23 (5,2,5) (-4,1,3) (0,1,1) R10.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq17
    sp17
private theorem done1 : Certified 19 23 dirs19 dirs23 (5,2,5) (-2,1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done18 : Certified 19 23 dirs19 dirs23 (5,2,5) (-2,-1,-1) (0,1,1) R10.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done21 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,7,-1) (0,1,1) R10.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done22 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,5,-3) (0,1,1) R10.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,7,-3) (0,1,1) R10.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,5,-1) (0,1,1) R10.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done20 : Certified 19 23 dirs19 dirs23 (5,2,5) (-4,3,-1) (0,1,1) R10.union m19 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,3,-5) (0,1,1) R10.union m25 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,1,-7) (0,1,1) R10.union m25 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,3,-7) (0,1,1) R10.union m25 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,1,-5) (0,1,1) R10.union m25 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done25 : Certified 19 23 dirs19 dirs23 (5,2,5) (-4,1,-3) (0,1,1) R10.union m19 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,7,-5) (0,1,1) R10.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,5,-7) (0,1,1) R10.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,7,-7) (0,1,1) R10.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,5,-5) (0,1,1) R10.union m30 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done30 : Certified 19 23 dirs19 dirs23 (5,2,5) (-4,3,-3) (0,1,1) R10.union m19 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,3,-1) (0,1,1) R10.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,1,-3) (0,1,1) R10.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,3,-3) (0,1,1) R10.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 23 dirs19 dirs23 (5,2,5) (-8,1,-1) (0,1,1) R10.union m35 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done35 : Certified 19 23 dirs19 dirs23 (5,2,5) (-4,1,-1) (0,1,1) R10.union m19 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 19 23 dirs19 dirs23 (5,2,5) (-2,1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 19 23 dirs19 dirs23 (5,2,5) (-4,-1,3) (0,1,1) R10.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (5,2,5) (-4,-3,1) (0,1,1) R10.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 23 dirs19 dirs23 (5,2,5) (-4,-1,1) (0,1,1) R10.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 23 dirs19 dirs23 (5,2,5) (-4,-3,3) (0,1,1) R10.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq44
    sp44
private theorem done40 : Certified 19 23 dirs19 dirs23 (5,2,5) (-2,-1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,0,0) (0,1,1) R10.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done40

theorem complete : Certified 19 23 dirs19 dirs23 (5,2,5) (-1,0,0) (0,1,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo5.R10.NegX

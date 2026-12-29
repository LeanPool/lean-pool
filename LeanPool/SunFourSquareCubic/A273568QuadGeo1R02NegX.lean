/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R02Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R02.NegX
/-- Packed bitset 0 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask0 : Nat := sunMask% [
  "ffffff76fff5f9fd897affe3f2248f9cac99ffffff9284811804ff100f81f005835df5d5dfcccf320f81f2",
  "27ffffffff104f83g12/76f4f5f0f08f3af3e312248f91f1b1f28185da88891000f11201855f44c755f5d5",
  "ff8c8d105085ff33ff5444c7104f93g12/56f4f5fff4c53ffbe312209ff44fd53222a31280815111f150f0",
  "815454c777fff79fafa9900081f2fffffc0089g126/47fcf5fff8813afbe39f2f8f820c91f22aa3428a814",
  "fccf50f08811f1d9355fdd5ffffff000881f26aff17199ff84f83g12/46f4f5f0f1892af3e302a08f99f1d",
  "122f2a3f2a08101aff313bf9100a08fffffff9fa8af88afc9f2a2ff26a2e300fff3g12/57fff5f0ffa12bf",
  "fe3033f8f801f91200f81028f81004fff000f83180f8355ffd5cf9f99f11fb1f22fff040f8100cg15/cfff",
  "f5ffffc1bffff3ff2fdf8f0fd1ff4fc1dfdfdf8f0ff58f0fc18f0fc3dfffd5cfcfe99f9fd1ff2fffcf0fc1",
  "af6fe3g12/dffdfdf0f18f2ef3e302619f88039100018f028381024ff3000f9f00f183ffffff8f999ff101",
  "81f323ff040185805f83g12/cefffdf8fff9eaffeb8baf9f88ff99aaafaf8a8f8f8f8ff9888fff88ff8bdf",
  "ffdd9fdf9b888fcfffaffffdcfa988cf8bg12/46f4fff0f68b2af7ebffffffc88f9b0094cfca8c8bffffff",
  "0404ab44e4cfddfddf9f9f9bfffffff227ff04058b2a6fag13/6efef7f8f0f1ffffff8aacff88f0f10800f",
  "10a80f10800f10804f108f0f37df5f58f88fdf8f2f5faaffffc44f5084ffbg12/dffcfdf8fef9baffeb9ab",
  "c8fffffffd88c89db8c89f8acf99d9c899f8c8bffffff9f9d999ffc89faaeffbcfc89beefabg12/cffefff",
  "efaff2effe707ff8f85f29515f7d526fa8555f3f504f28d46f28f5ff7d5affaaf04f2f5f7ffff05f687a4f",
  "f8g13/effefffff2f32ffbf3afffafaff2f7fff2a3fffaaf3ffbf72ff2af3ff2af7ff7f7affaab2ff2a3ff",
  "f6ff2ff2a32fffa7g13/6f7f7f2f3b76ef7f7aaaffff2abb7aaafbfffffffa2a3f763f3b733bbb77fffffa",
  "fabff22a3b7f2a3ffffffff2aefbg13/d6f5f5f0f193faf7f392399f900391900fd19681f59401f1f02391",
  "90159fd5f5d59f899b9201f3f22bffdf0191914fd3g15/4f5f0f4912bf3e382f08f80409140008502f089f",
  "028f1eafaab4554c755f5d78f8889a222a3f666ff8ca889236fabg12/cefcfffff2a32af3e302208fa98c9",
  "bf0048fffffff0f00f340008300008777f7ff8f888b000283f22ffffc40f3084f83g12/5ffff5ffffc5aff",
  "ffb4f7fcf8fdf990f3f81ff9f818f1ff10f1ff18f9f8b5fffd58f9fc9ffffffff3fff6fffe7ff5fcffffff",
  "f"]

/-- Packed bitset 1 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask1 : Nat := sunMask% [
  "ffffff76fff5f9fd893af7e3f2248f98ac99ffffff1284811004ff100f81f0058355f5d5dfcccf320f81f2",
  "27ffffffff104f83g12/76f4f5f0f08f3af3e312208f91f1b1f201859a88891000f11201855f44c755f5d5",
  "ff8c8d101085ff33ff5444c7104f93g12/56f4f5fff4c53ff3e312209ff44fd53222a31280811111f110f0",
  "815454c777f7f79fafa9100081f2fffff40081g126/47fcf5fff8813afbe31f2f8f820891f22aa3028a814",
  "f4cf50f08811f1d9355fdd5ffffff000881f22aff17199ff04f83g12/46f4f5f0f1812af3e302a08f91f1d",
  "122f2a3f2a08101aff313bf9100a08fffffff9fa8af88afc9f2a2ff26a2e300fff3g12/57fff5f0ffa12bf",
  "fe3033f8f801f91200f81028f81000fff000f83100f8355ffd58f9f99f11fb1f22fff040f81004g15/cfff",
  "f5ffffc1bffff3ff2fdf8f0fd1ff0fc1dfdfdf8f0ff58f0fc18f0fc3dfffd58f8fe99f1fd1ff2fff8f0fc1",
  "af6fe3g12/dffdfdf0f18f2af3e302219f80039100018f028381020ff3000f9f00f183ffffff8f999ff101",
  "81f323ff040185005f83g12/cefffdf8fff9aaffeb8baf9f88ff99aaafaf8a8f8f8f8ff9888fff88ff8bdf",
  "ffdd9f9f9b888fcfffaffffd8fa988cf8bg12/46f4fff0f68b2af7ebffffff888f9b0014cf8a8c8bffffff",
  "0004ab4464cfddfddf9f9f9bfffffff227ff04058b226fag13/6ef6f7f8f0f1ffffff8aa8ff88f0f10800f",
  "10a80f10800f10804f108f0f37df5f58f88fdf8f2f5faaffffc44f5084ff3g12/dffcfdf8fef9baffeb9ab",
  "c8fffffff988c899b8c89f8acf9999c899f8c8bffffff9f9d999ffc89faaeffbcfc89baefabg12/cffefff",
  "efaff2effe707ff8f85f29515f3d526f28515f3f504f28506f28f5ff7d5affaaf04f2f5f7ffff05f68724f",
  "f8g13/effefffff2f32ff3f32fffafaff2f7fff2a3fff2af3ff3f72ff2af3ff2af7ff7f7affaab2ff2a3ff",
  "f6ff2ff2a32fffa7g13/6f7f7f2f3b76ef7f7aaaffff2a3b7aaabbfffffff22a3f723f3b733b3b77ff7f7a",
  "fabff22a3b7f2a3ffffffff22efb7g12/d6f5f5f0f193faf3f392319f900391900fd19281f59001f1f0239",
  "190159fd5f5d59f899b9201f3f223ff9f0191914fd3g15/4f5f0f0912bf3e302f08f80009100008502f081",
  "f020f1aafaab4554c755f5d78f88892222a3f666ff8ca889236fa3g12/cefcfffff2a32af3e302208fa988",
  "9bf0008fffffff0f00f300008300008777f7f78f888b000283f22ffff400f3004f83g12/5ffff5ffffc5af",
  "fffb4f7fcf8f9f990f3f81ff9f810f1ff10f1ff18f9f8b5fffd58f9fc9ffffffff3fff6fffe7ff5fc7ffff",
  "ff"]

/-- Packed bitset 2 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask2 : Nat := sunMask% [
  "g47/7ffffffff7g14/7g11/7g14/7ff7g131/7fffff7f7g11/77ff7f7fff7fffffffdfffff7fff7fffff7f",
  "ffffff7g11/dg141/3g19/77ff3fffffbfffffdff7fffff7ff3fdfff5g11/9ff7g14/bg29/7g17/7g82/bf",
  "fbfffff3g11/bfffff3ffbfffdffff55fffff5g11/dffff1fffff37ffff5dg32/bfffff7g11/7ff7ff7fff",
  "fffffdffdff5ffffffff3fffffdfffffdfffff1ff7fffffdfffff7ff7g29/7g11/7g11/7ffdfffff5g26/d",
  "ff7fffffdffffffff7g25/bg17/bfffffbffbfffffffffdg14/dffdffff9g14/bg32/bg23/bfffbfffffff",
  "fdg28/bfffffdg170/bffffffffddg34/dffffffffbg32/7ffbffffff7f7fff7ffffbffffffff5fffff7g2",
  "3/7fffff5ffbfffffbg24/7fffff7g17/7g29/7g59/7g11/7g47/7g16/bg26/bg17/bfffbg11/bfffffffb",
  "g21/bg17/bg22/bbg10/bfffffffff7fffffffbbfffffdffffffff5g11/dffdfffffbg10/bfff7fbg23/bf",
  "fbfffff3ffbffffffff3g17/7fffff3g17/bfffff3g14/bg115/"]

/-- Packed bitset 3 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask3 : Nat := sunMask% [
  "g271/dg35/dg191/dg167/bg17/bfffffbffffffdffffddfffffdg16/9g93/bg17/bg151/bg23/bg12/dg1",
  "4/dfffffff9g14/bg32/bg23/bg12/dg34/dg170/bffffffffddg34/dffffffffbg35/bg17/bg44/dffbg2",
  "21/bg26/bg17/bg15/bg29/bg40/bg11/bg65/bfffffbg23/bffbffffffffbffffffffbg62/bg115/"]

/-- Packed bitset 4 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask4 : Nat := sunMask% [
  "g233/7fffff7f7g11/7fff7f7g11/dfffff7fff7fffff7fffffff7g11/dg141/7g19/7fff7g11/dg11/7fd",
  "fff5g11/dg47/7g17/7g82/bffbg17/bfffff3ffffffdffff5dfffff5g16/1g45/bg32/dfffffdffffffff",
  "bg17/bg47/7g11/7g11/7g35/dg43/bg17/bg33/dfffffff9g47/bg23/bfffbffffffffdg34/dg179/ddg3",
  "4/dg44/bg26/dg35/dffbg30/7fffff7g47/7g59/7g59/7g43/bg17/bfffbg11/bg29/bg17/bg22/bbg10/",
  "bg33/7g31/bg29/bffffffff7ffbffffffff7g23/7g154/"]

/-- Packed bitset 5 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask5 : Nat := sunMask% [
  "g233/7fffff7f7g11/7fffff7g11/dfffff7fff7fffff7g19/dg161/7g29/dg81/7g85/bfffff3g17/3fff",
  "fffdffff5dfffff5g16/1fffff37ffff5g72/dffffffffbg17/bg47/7g11/7g20/dg29/7g14/7g25/bg36/",
  "dg14/dfffffff9g14/bg56/bg12/dg28/bfffffdg170/bffffffffddg34/dffffffffbg35/bffffff7f7ff",
  "f7ffffbffffffff5fffff7g23/7fffff5ffbg30/7fffff7g17/7g29/7g136/bg60/bg29/bg17/bg22/bg11",
  "/bg65/bfffffbg23/bffffffff3g11/3g23/7g17/bfffff3g14/bg115/"]

/-- Packed bitset 6 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask6 : Nat := sunMask% [
  "g667/bg17/bfffffbg81/bg47/bg169/bg17/bfffffbg83/bg23/bfffbg304/bg65/bg248/bg17/bfffbg1",
  "1/bfffffffbg63/bg10/bg18/bg46/bg41/bg187/"]

/-- Packed bitset 7 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask7 : Nat := sunMask% [
  "g13/9fdfbfffffbfbffbg14/bfffff9fdffddffbfffffffddfdfddffdfffbg16/d9g34/7fbfbffffff7ff9",
  "fbdffbffb5f9fffdf9fff5fdff75ffff5ffdffd7fdg15/5g26/5f57ffff3f333bfff7ff7f333bb77bffff9",
  "f5ffddfdff77f5f77ffff7dfbfb9f337fffffffffdb9b9g127/7fffffffbff7bfbf7ff7fffff7ff7f33fff",
  "77ffff7fffffffbfff7fbfb7fffff7ffffff733g10/7bfbffbg16/d7f5fffff5ff7bf3f7fffffffff7f7f3",
  "f3bbffbff3f1g10/d3b5bfffffffdfb9bg13/77b3ffdg17/dg10/1fffff3ff3fbfff7ff7ff1fb9ffffffdf",
  "5fffdfdfffdf1fb3fffff5dfdffdff1g11/dff5dg125/dffdfff7f5ff7ff3f37bf3ffff7ff7f55fff77fff",
  "753ffffdddfffdbfffbffffffdf99fff3b5ffffffff7f91f5dg17/dffffff9fff9fbfffffbbfbffffffffb",
  "bfbfffffffdfffffdd9fffffffffdffffddfdfbbf99g11/dfb9d9g16/dffdfff1f7ff7bf7g14/d19ffffbb",
  "fffffffffddddff57f5ffddffffffbg16/5d5fbfbg23/9g11/bfffffffff7d95ffd7bbfff5d1fffdfffff5",
  "bfff37dfff5dffffdf9g11/ddff559g16/dg10/9fbffffffbfbffffffff99fb9fbfffbf9bfffdd9fbfffdf",
  "bbg29/9g35/7ffffbffff7f7f5f7fdf7fffff7f7fffffffff7f7g11/bbff7f7fffffffffdffbff5g25/7ff",
  "fffff7fffffffff7f7g27/7fffff7f7fffffffff7g11/7f7g21/7fffff7ff7ff7fffbbg10/bbfbffffffff",
  "3b7ffffffbf73bbb77g11/73f7g14/7bg16/dff5fffff1fffff7ffffbbbffff7ffdf9fffffbfffdffdffff",
  "bfffff95bffff5ffdfddbfff95g10/91bg22/dfff7fdf57ff7f7f3f3ffff77f7f777ff7ffffbf13dffffff",
  "ff5755ff5df5f7ff9bfdf337fffffffffdb9f973g27/3ffffff773fbffffffff73fbfffffffff7fffffffb",
  "f777ff77g11/773g14/3g18/dg16/b7f7g11/7fbbffbff3df1fffdf9fffdf9fbbfffffdfffffbg12/7ffff",
  "7g12/"]

/-- Packed bitset 8 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask8 : Nat := sunMask% [
  "g239/7f7f7fffffffff7f7fff7g11/dfffff7f5f7fffff7fffffff7f7fffffffffdg145/bg15/77g26/7ff",
  "fff7g51/dfffff7f7fffffffff7f7fff7g35/dg17/7g40/7g11/7g11/dfffffdfffff5g168/5fffff3f7ff",
  "f3ffff7ff7g11/7g33/5g11/1g27/bfffffbg17/bg33/dfffffff9g17/dg23/9fffffbg17/bfffffbg12/d",
  "ffffffdg27/dfffffbg135/bfbg17/bfffbfbfffbfbfffffddfffffdg73/bffffff7f7g11/7g11/7g17/7g",
  "11/dffbg28/7g47/7g17/7g11/7g77/bf7g15/7g41/5fffff7g11/7g28/d5fffff5fffffdfffff5g10/d5g",
  "41/bg10/7g23/7g30/bg39/7ffbg32/7g17/7g136/"]

/-- Packed bitset 9 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask9 : Nat := sunMask% [
  "g13/9fffbfffffbfbg23/dfffffdffbfffffffddfffdfffffffbg75/bffdfffffdfffffdff7fffff5ffdff",
  "dffdg42/5g33/dfffffdfffff7f5f7ffffffdffffff777fffffffffdfdg137/bff7g29/7g15/bg13/777g1",
  "3/bg28/5ff7ffff7g23/bf9g11/7f5bfffffffdffdg17/7g31/9fffff3ff7g21/dfdg11/5fb3fffff5ffff",
  "fdff5g15/dg137/7ffff37bg22/7bfffffddffffffffbffffffdfddfff3f5g14/dg24/bfff9fbg28/dg17/",
  "dffffddfdffffbdg11/dff9fbg23/1f7fffbg35/ddffff7f5ffdg30/bg23/9g11/bg17/bffffdddg14/7fd",
  "fff7fffffff9g11/ddff5d9g27/9fbg23/bfffbfbffffffffbfffdfbg30/9g35/7g67/dffbg28/7g47/7ff",
  "fff7g11/7g11/7g29/7ff7ffffffbg23/bg13/bf7g12/73f7g15/bg25/dg47/dbffffdfffffdfffffdg11/",
  "dbg38/bg23/bg29/bg17/bg27/bffffff7f7g31/bff7fff7g29/bg35/b7f7g20/bdfdfffffdfffffdfbbff",
  "fffdg18/7ffff7g12/"]

/-- Packed bitset 10 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask10 : Nat := sunMask% [
  "g13/bfffbg31/bg29/bg151/5fffffffff7f7g15/7fffffdg11/7f5f7fffff7fffffff7f7fffffffffdg14",
  "3/bg36/bfffffbg34/bg19/5fffffdfffffff7g23/3g14/b5bg27/bg32/bffffffff3g23/5g11/1fbbffff",
  "fdffffffff1g11/dg146/7g23/7ffffffffdg23/b5g39/bfffffbg36/9g22/bdg13/bg22/dfff9fffffbg2",
  "4/bg11/dffffffdfffdg29/bg135/9fbffffffbg16/bfffbffbffffddfffffdfbg92/7g11/7f7g15/7g11/",
  "dffbffdg25/7g47/7g17/7g35/7fffff7g34/bg11/bbg17/7g35/7fffff7g28/bg11/bfffffb7fffff7g22",
  "/bfbg26/7g11/7g23/33g10/77g16/33g11/bffffbg27/bg43/7fff7g13/7g136/"]

/-- Packed bitset 11 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask11 : Nat := sunMask% [
  "g17/bfffffbffffbg107/bg12/dfffffbg17/7fffff5fffffdg47/7fffffff773bffffffff7f3bbfffffff",
  "9f5fffdfdfff7f7f7g10/bbg13/df9bg139/7g29/7g16/7fffff7ffffffff7g42/5ff7ff7g17/7g32/dffd",
  "g14/7ff7g40/7g35/7g11/dfffff5g158/77g23/7ffffffdg16/dffdfffff7ffffffff7ff5g27/bfffbfbg",
  "17/bg28/dffffddffffffdg17/9g23/9f7ff7bf7g15/1fffffbg11/ddffff7f7g27/dd5fffbg23/bg29/bf",
  "fff7g17/7g29/7bg27/bfbffffffffbffffffff9fff9fbfffbfbg15/bg70/bffffffff5fffdg19/7g14/bf",
  "f7g11/dffbg28/7g47/7fffff7g11/7g11/7g29/7g21/bffbg10/7fffffffff3fbf7g13/7f7g15/bg25/dg",
  "35/dg17/dfffffdffffddg10/ddg29/dg31/bfbfdg14/dffdffffdg18/dfffbg34/7fffbffffffff7ffbg2",
  "0/7g154/"]

/-- Packed bitset 12 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask12 : Nat := sunMask% [
  "g231/5fffffff7f7g17/7g11/df7f7f5d5f7f7fff7fffffff7f7fffffffffdf7g137/9fffbfbffffffbg14",
  "/bg13/bfffffdfff5fdg15/3fbfffffffff9g25/9fdfbf3f7fffffffff7f7fffffffbffb3g13/dfdg21/bf",
  "3fffffffff9fff3g19/dfffffbfffff33g16/3bffbff5ffff59fffff1ffbfffffdfffffff11ff9f33ffff5",
  "dffff9g133/5fffff3f7ff73ffff7ff7g11/7ff7ff7ff9ffffff1f7g14/51ffff77ffff91fffffff7g19/d",
  "fffffbg36/9ffffdfffbfffffdfffffff9dg13/bffdffbg20/dfffffbg23/bbffbffffffffdffbfffdfffd",
  "g17/bbffffdbffffbg131/dfffffbffffffbg16/bffbbffbff9fddfffff9ffbg20/bffffdffbfffffbg22/",
  "bg12/bffffff7fffffff7g11/5f7fdf7f7fffffffdfffffff7f7fff7fffff5f7bfffffbg22/7fffffff7g2",
  "9/7fff7fffff7fffffff7fffffffff7fffff7fffff7g35/7g28/bff7fff3f7ffbbg17/3ffffbg13/bg20/d",
  "ffbffbfff7fbfffffffff7g11/7fffff9fdfff1fdfffffffff5fffffffbfffbg10/bff9fff3g19/7g11/7f",
  "bffff7g17/3ffbfffbfff77ffff7g11/b3bg10/bbfffbg26/bffffffff3ffbg32/7g17/3fffff3g11/bffb",
  "g115/"]

/-- Packed bitset 13 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask13 : Nat := sunMask% [
  "g241/7g17/7g17/7g17/7g11/dg143/bg23/bg23/dg17/bg68/bg80/bfffff3g17/3ffffff7g11/7g16/7f",
  "ffff37ffff5g156/7g17/7fffff9g29/7fffffdg34/bg36/9g37/bfffffbg50/bbg11/dg10/dg17/bbffff",
  "dg150/bg19/bffffffffddfffffbg23/bffffdffffffffbg35/bg65/bg221/bg62/dg144/bg31/bfffffff",
  "f3g35/7g23/3g14/bg115/"]

/-- Packed bitset 14 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask14 : Nat := sunMask% [
  "g231/5fffffff7f7g17/7g13/7fff7d5fffffff7fffffff7g11/dg139/9fffbg43/dfffdfdg15/bfbfffff",
  "ffff9g25/dfffffff7fffffffff7f7g11/3g15/dg23/3g13/bg25/bffffff3g16/3bfffff7g11/3ffbffff",
  "fdfffffff77ffff33g10/bg141/7g23/7ffffffffdg23/dfffff7g14/7g25/bg36/9g23/dg13/bfffffbg2",
  "0/dg30/bg11/dffffffdfffdg17/bbg10/bg137/bffffffbg16/bffbbffbffffddfffff9g28/dffffffffb",
  "g35/bg28/7fffff7g30/bg28/7fffffff7g33/7fffff7fffffff7g15/7g70/bffffff7ffffbbg36/bg42/7",
  "g19/dg41/dfff7g19/7g11/7fbffff7g17/3g10/77g17/7g11/bbfffbg26/bffffffff3ffbg32/7g17/7ff",
  "fff3g130/"]

/-- Packed bitset 15 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask15 : Nat := sunMask% [
  "g241/7g35/5g17/7g11/dg143/bffffffffbg38/5g17/bg41/bg41/dg65/bfffff3g36/7g22/37g155/7g2",
  "9/9g29/7g34/dfffffbg36/9ffffdg59/dg42/dg10/dg17/bbg155/bg19/bffffffffddfffff9g23/bffff",
  "dffffffffbg35/bg65/bg183/bg37/bg62/dfffffdg138/bg31/bffffffff3g35/7g23/3g130/"]

/-- Packed bitset 16 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask16 : Nat := sunMask% [
  "g239/7f7g17/7g11/dfffff7f5f7fffff7fffffff7f7fffffffffdf7g141/bfbg41/dfffdg17/3fbffffff",
  "fff9g25/dfffff3f7fffffffff7f7g10/bg40/7g13/3g19/dfffffbfffff3bg16/3bfffffdffff59fffff1",
  "ffbfffffdfffffff1fff9f33ffff5dffff9g141/7ffffffff7ff7g11/7ffffffffdg29/7fffff9ffffffff",
  "7g25/bg36/9g14/dfffffff9g14/bfffffbg20/dfffffbg23/bbffbffffffffdffffffdg21/bbffffdffff",
  "fbg144/bg19/bffffffffddfffff9g28/dffffffffbg35/bffffff7fffffff7g11/5f7fff7g19/7fff7fff",
  "ff5f7bg28/7fffffff7g33/7fffff7fffffff7fffffffff7fffff7fffff7g35/7g35/7ffffbbg17/7g18/b",
  "g30/7g11/7g11/7fffffbg17/7g11/bg17/3g38/7g24/bffff7g29/bbg30/bffffffff7ffbg32/7g23/7g1",
  "30/"]

/-- Packed bitset 17 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask17 : Nat := sunMask% [
  "g17/b7bfff7ffffbg13/bbf7f77g20/7f7ffffff7ffff7g12/3f7ffbg30/bfffbg12/dfffff9bffff9g17/",
  "dfffffdg18/bffffbg23/7fffff7f7f1bfff5ff7f7f3b3f3f1fbf1f1fbfdfdfff7f7f7fffff7fffffbf7f7",
  "fffffffffd51bg138/37ffbg10/5df7f7fff777dbf97fffffffdfff3ffff3fdfff5fffffffffdg15/dfffb",
  "g21/5ff7ff7f7ffffffdff5ff7ff7f7g12/dg17/dffdg14/7ff7ffdg30/bg12/7ffff1fffff7dffff1dfff",
  "fddfffff7ffffdffffffdffff5g17/1g27/3g12/dffff7fffff9ffffffbffffd9fffffbffff3dfffffdfff",
  "fdfffff7g12/bffffbg27/7f75ff5ffff7ff7ffffff7ffff77fffffddg16/dffdfffff7g10/75fffdg27/b",
  "fbffffbg11/bbfffffbfffffffff9g17/dbffffffdg11/dffffb9g25/7fffbf7fffffffffddffff1f5fffb",
  "dffbffffffffdffff7f7fffffdg21/d5ffffb7g24/1ffffffffdffdffdff5ff59f9ffdbd9ff7bd1ffffddf",
  "f7ff7ff7dg13/7fffffffffd55ff59g27/bffffff9fffbfffffffd9fff9fbfffbf9fff99ddfffbffffbg24",
  "/bfffffbffffbg34/bffffffffdfffdfffffffffbfffdfffffffbg11/bg15/dffbg28/7f7fffff7g15/7g2",
  "3/7fffff7f7fffffffff7f7fffffffff7g29/3ffffffffbg11/bfffbg10/7g29/7f7g12/bg26/5fffbf7ff",
  "fffdfff757fff3fffff7dffff7ddfffffffff377fffff5fffffdfffff5g10/55fff37g24/dffffffffbffb",
  "bfffdffffffbbfbff9fbfff9g14/dffdffdfdg15/bff9bfbg35/37ffbffffffff7ffbg20/7ffff7g11/7g1",
  "7/3g119/"]

/-- Packed bitset 18 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask18 : Nat := sunMask% [
  "g667/bg17/bg87/bg251/bg73/bg23/bfffbg196/bg107/bg65/bg248/bg17/bg23/bg86/bffffffbg46/b",
  "g41/bg11/bg175/"]

/-- Packed bitset 19 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask19 : Nat := sunMask% [
  "g132/bfffbg12/dfffffbbg28/dg18/bg28/7fffff7f7f1bfff7ff7f7f3bbf7f7fff9f5fffdfdfff7f7f7g",
  "11/bg13/df9bg139/7g37/dffffffff7fdg13/dg15/dg25/5ff7ff7g11/7fffff7g32/dffdg14/7ff7g46/",
  "7g29/7g11/dg164/75g10/7ffffff7ffff77ffffffdg16/dffdfffff7g11/5fffdg27/bfbffffbg11/bbff",
  "fffbg35/dg16/b9g25/7fffbf7g15/1fffffbfffbffffffffdffff7f7fffffdg21/dfffffbg25/7g27/bff",
  "fffff7g11/7ff7g14/7g11/7ff7bg27/bffffff9fffbfffffffd9fffbfbfffbf9ffffbg35/bfffffbg39/b",
  "ffffffffdfffdg49/dffbg28/7g47/7fffff7g23/7g29/3g24/bg10/7g29/7g41/dg11/dg23/dg17/dffff",
  "fdfffffdg11/dg29/dffffffffbg17/bffffbfffdg14/dffdffdfdg15/bffdffbg35/37ffbffffffff7ffb",
  "g20/7g34/bg119/"]

/-- Packed bitset 20 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask20 : Nat := sunMask% [
  "g233/7fffff7f7f7ffff7ff7f7f7f7f7f7fffffdfffdfffff7f7f7fffff7fffffff7f7fffffffffdd7g139",
  "/7g19/7fff7g23/7fdfff5fffffffffdg15/dg25/dfffff7f7fffffffff7fffff7f7g33/dg17/7g33/bg17",
  "/3fffff7fffff3dffffddfffff7ffffdffffffdffff5g17/9g139/7f7fff7ffff7ff7g11/7g33/7g11/5g3",
  "3/bg17/bfffffbg27/dfffffffdg17/9g29/bg23/bfffbffffffffdg34/dfffffbg25/5g17/7fffffffffb",
  "ffffffddg11/7fffdg13/7fffffffffdd5fffbg27/bg23/bfffffbfffffffddg44/bg34/bg62/dffbg28/7",
  "f7fffff7g39/7fffffff7g21/7g95/7g45/bg17/bg23/bg30/dffffbg25/dg12/bg18/bfffdg22/dg18/9b",
  "g38/7ffbffffffff7g23/7g154/"]

/-- Packed bitset 21 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask21 : Nat := sunMask% [
  "g132/bfffbg67/bffffbg34/bg11/bg36/bg695/bffffffbg11/bg90/bg17/bg59/bg142/bfffbg25/bfff",
  "ffbg29/bfffffbffffbg237/bg111/bg17/bg23/bg35/bg50/bg53/bg37/bfffbg11/bg55/bg119/"]

/-- Packed bitset 22 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask22 : Nat := sunMask% [
  "ff00202f22220f0f20ff00200f00f45fdf7f8f8fffff4cf4fff224afafb9ff0422ffffff1f24f02f10f9ff",
  "ffff2f62220f08612f2222ff0228af2f2a8f8f29g12/8faff88f88f8ff88a88f282cafcff8ff4f6e8f202c",
  "ff446caf1038bf33fbaf222a8f086f8f003cff00280ff02a0f0f280f00298f88f80f8ff88f98f8ff4cf82f",
  "203faf9fb8ff456effffff1ff128af1038ff77ff2fe32bffffff1f00a8g110/22ff7f33ff2f2fff2f2ffff",
  "fffff2fafffafaafffffeff6f66ffbfffffff23ff2ff2ffff22ff2f32ff3f33ff2f22ff2f2effeffafffff",
  "fffcfb4266fff224fa0f06fa0f24fff20ffffffffb9314fa026efafb8ffa8aacfa0205fa4a0ffbf387fb7f",
  "b7fa22affffff4fa020ff00310f00330f0ff11ff0310f00f12f8f31afaafbff4c750f2035ffffffff01330",
  "f20f13f33b32f1fb9ffffff3f223b0f1c35ffffffff4ff44f4f666fcf744f4f645f5ff5ffff64dfdffdff4",
  "f6c4f6f64efcffcff4f7f4f6f647f4fe4ffffff7f7ff7ffffff4f4f654f4f64ff85a0df81225fff2f4f812",
  "04ff9f2ff9f24ffffffff89604fe124ef8fb8ff812fffaf20df83207f9f387ff7f7ffffff4f8b31cfc120f",
  "f2f222f2faf2f2f227f3f3f3f3ff32fff2aafaffbffffff2fbf2fafafbaff2f2f2f2f2f3f3f3f2f3f3a3f3",
  "ff33f3f332f2f27ff2f22ffffff1f19bb8f8fa90ff0220f0ff05f9f31af88f8ff2f22ffffffaf8fb8fff02",
  "24f6464df4464ffffffbfbbfbffffff0f08210f0123ff82201f80620fff2f0fc0f0ff84f8ffffffdf88f8f",
  "fa8210fa0f4af8fbaff80320faf205fa420ff9038bfb3f33fa2231fac61ffd131ff80f49ff6f2bf8ff1df9",
  "1f2ffc4f4dfcffc9f89f8ffaaf29fa8fcbf8ff9ffffff9fe0f09f91f1bf90fcfff7f7bfa3f2bfbbffdf80f",
  "1ff08600f00620f0f700f04e04f80f14fcffc8f88fafff8600f2474efcffcff00f20f20607f22722f3a7a3",
  "fb3f33f33730f08610f0060ff322f2fff2a2f3f2e2f3f2a2f32fa2fbf2aeffefeff3a2b6f322effbfbbff3",
  "22a2fb2ff3f322e2f323aff33ff2f32aa2fba3baf322aff80f10f08ff0f0ff80f28ff0f0ff0ffffff8f8cf",
  "8ff08f00f20f4af8ff8ff00f20f70f85f45f42f10f8bfbbfb2f36f20f88f10f4ff0ffbfbbdffdff9f9fb99",
  "f99b99fbbfdff9fbfbfbffbff99b99ff9bfbf9ff9ff99bb9fb9b9dffdfdbf99f9bfbbfbfffbbbbfb9f9bf9",
  "9bbff20e0ffffffff4f64ff00e0fff2f2ffdf71ffecfcffffffff3175fffff9ff0f62ff2061ff0070ff107",
  "fff3g11/0cf1fff070ff4fff3ffffb2f4ff07f6ff42f4ff46fcfffafcffcff4ff0ff6ff5efcff8ff4ff62f",
  "6ffa3ffff02ffff93f7ff32f6fff2fcff12f4ff4ff0c300f0cf24fff641f1d390f0cf4efaffacfadfaff0c",
  "600f2cf5af8fb8ff0c228faca89f4c202f3e3abf7ff36f2e220f2c39ffffff"]

/-- Packed bitset 23 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask23 : Nat := sunMask% [
  "ff00202f22220f0f20ff00200f00f45fdf7f8f8fffff4cf4fff224afafb9ff0422ffffff1f24f02f10f9ff",
  "ffff2f62220f08612f2222ff0228af2f2a8f0f29g12/8faff88f88f8ff88a88f202caf8ff8ff4f6e8f202c",
  "ff446caf1038bf33fbaf222a8f086f8f003cff00280ff02a0f0f280f00298f88f80f8ff88f98f8ff0cf82f",
  "203faf9fb8ff456effffff1ff1282f1038ff77ff2f632bffffff1f0028g110/22ff3f33ff2f2fff2f2ffff",
  "fffff2fafffafaafffffeff6f66ffbfffffff23ff2ff2ffff22ff2f32ff3f33ff2f22ff2f2effaffafffff",
  "fff4fb4266fff224fa0f06fa0f24fff20ffffffffb9314fa026efafb8ffa8aa4fa0205fa420ffbf387fb7f",
  "37fa222ffffff4fa020ff00310f00330f0ff11ff0310f00f12f8f31afaafbff4c750f2035ffffffff01330",
  "f20f13f33332f1f39ffffff3f22330f1c35ffffffff4ff44f4f666f4f744f4f645f5ff5ffff64dfdffdff4",
  "f644f6f64efcffcff4f7f4f6f647f4f64ffffff7f7ff7ffffff4f4f654f4f64ff85205f81225fff2f4f812",
  "04ff1f2ff9f24ffffffff89604fa124ef8fb8ff812fffaf205f83207f9f387ff7f7ffffff4f8b314fc120f",
  "f2f222f2f2f2f2f223f3f3f3f3ff32fff22afaffbffffff2f3f27afafbaff2f2f2f2f2f3f3f3f2f3f3a3f3",
  "ff33f3f332f2f27ff2f22ffffff1f11338f8fa90ff0220f0ff01f9f31af88f8ff2f22ffffffaf8fb8fff02",
  "24f64645f4464ffffffbfbbfbffffff0f08210f0123ff82201f80620fff2f0f80f0ff84f0ffffff9f88f8f",
  "fa8210fa0f4af8fbaff80320faf201fa420ff90383fb3f33fa2231fac61ffd131ff80f49ff6f2bf8ff19f9",
  "1f2ffc4f4dfcff49f89f8ffaaf29fa8fcbf8ff9ffffff9fa0f09f91f1bf90fcfff7f7bfa3f2bfbbff9f80f",
  "1ff00600f00620f0f700f04600f00f14fcff48f88fafff8600f2474efcffcff00720f20603f22722f327a3",
  "f33f33f33730f08610f0060ff322f2fff2a2f3f2e2f3f2a2f32fa2fbf2aeffefeff3a2b2f322effbfbbff3",
  "22a2f32ff3f322e2f323aff33ff2f322a2f3a3b2f322aff00f10f00ff0f0ff00f20ff0f0ff0ffffff8f8cf",
  "8ff08f00f20f4af8ff8ff00f20f70f05f45f42f10f8bfbbfb2f36f20f08f10f4ff0ffbfbbdffdff9f9fb99",
  "f99b99fbbfdbf9fbfbfbffbff99b99ff9bfbf9ff9ff99bb9fb9b9dffdfdbf99f9bfbbfbbffbbbbfb9f9bf9",
  "9bbff2060ffffffff4f64ff0060fff2f2ff9f71ffecfcffffffff3175fffff9ff0f62ff2061ff0070ff107",
  "fff3g11/0cf1fff070ff4fff3ffff32f4ff07f6ff42f4ff42fcfffafcffcff4ff0ff6ff5afcff8ff4ff62f",
  "6ff23ffff02ffff93f7ff32f6fff2f4ff12f4ff4ff0c300f0cf24fff641f1d310f0cf4afaffa8fadfaff0c",
  "600f2cf5af8fb8ff0c228faca81f4c202f3e3a3f7ff32f2e220f2c31ffffff"]

/-- Packed bitset 24 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask24 : Nat := sunMask% [
  "fffeg12/a8fffffag21/efcfffaafffffbfffffbg12/afffag11/aaaffffeg17/eaff8ff9g14/affcff89f",
  "8ff99fcff2fefffcfffffcfeefff7ecffe5eeff13g10/33fbfff9efffffffff90g10/4fag15/8ffeff98fa",
  "ff5cffff30bfffdfbffff5eefffffffff1aaff32bg10/babg122/a3fffff3ffff6fffff6g11/afffffabg1",
  "0/67g10/a3fffff7fffff7ffff33g10/2g24/5g10/bff7g10/bg16/1bfffffbffff9bbffffffffb5b3g14/",
  "b7bg15/ccfffffdbbff0ff1fffff3ffffffffafbfffafffff5cfdff24g10/15b3fffef5ffbfb3ff5g11/e6",
  "fbfffcg118/a7fffff5faffffffffaff3ffffffffbffcffffffff99f2fffbffffcfffff8ffffffff7ffa3f",
  "2ffbg29/efffffffbfff2fb2ff3fbg11/beffaffbg10/bfffffffff2fbfffffffffbfffff3fbfffffffff7",
  "fb3ffffbg16/dfbff8ffffffff3ffffffff9fffff8cfaff3ff6ffffffff8ffffff4f2fff6f6ffeff6g21/e",
  "g10/bfffffffeaffffffffeff2g14/effeffbfefffag19/e6ffffe2ffbg11/afe3ffffeg18/aff8ff9ffbg",
  "17/9ff8ffbffaffbfffff9g14/cffbffbff9g11/affag14/8fffffffeaffcff0ff2fe2ffffffffcffcff9f",
  "fbffffeaffffffffefffff0ff2ffffffffaff2ff3g11/bffbffffefffffffffbafffffffaffbfefffffeaf",
  "fffffffbffeg10/ebfffaefffbfffffbbeafffefffffaeeffbag10/baeag21/9ffffcff8ffeg17/ccfdff9",
  "af8ffb9ffff8ffffff8fafffeffffedfcff98g11/efafff8g10/bffffffdffffbfbfffbfbg11/bfffbffff",
  "fb9fffffdbfffbfffffb9bg10/dg17/bbg16/4g10/5ff4ffbffaffffffffdffdfffffeffffffff35g10/1f",
  "f3fff6f5fff4f4fff4g17/cg10/cg11/4ff2ff6ff6ffffffffefffffdffeffffffff6g11/cff6fffffefff",
  "ff3g14/6g18/eg12/efffbfbbffffffffafffffeffaff3ce0ffffffff8fbfff8caafffefcfffdb1g14/2ee",
  "2fffcbfffffff"]

/-- Packed bitset 25 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask25 : Nat := sunMask% [
  "g16/bbfffffag28/afffffbg18/eg16/eeffffeg24/9g17/dff8ff8ffbfffff2fffffcfffffdffffffffdf",
  "fefeeff1g11/bffbg14/b1g12/eg21/98fag10/bfffdfbffff7eefffffffff1aag15/bbbg152/bfffffeg1",
  "1/6g11/b3g28/bg67/bg10/dbfffffffffbdbg15/bfbg30/9fffff3ffffffffafbfffag11/6g11/1fb3fff",
  "ff5ffbfb3ff5g138/7g19/3ffffffffbffeg20/efffff8g11/a3ffffbg158/3ffffffff9fffff8fffffbg1",
  "1/cffffff4f2fffffeffeg74/effbfffffag19/e6ffffefffbg11/afebffffeg24/9g20/9ff8fffffbffbf",
  "ffff9g14/effbffbff9g11/affag14/bg14/8fffff2ffffffffcffcff9ffbfffffbffffffffefffffcg11/",
  "aff2ff3g11/bfffffffeg30/eg11/eg16/eg11/eg11/eeg16/eg30/cg32/bfffffbffffff9faffffffffef",
  "fcff99g13/ag14/bg31/bfffbfffffbg11/bfffffbdbg10/dg18/bg30/eg23/effffffffbg11/bffbfffff",
  "ffffefeg47/efffff7ffffffffeffffffffeffffffff6g26/bg14/eg38/bffffffffefffffeffaffbffbff",
  "ffffff8fbfff8ffafffffcfffff1g14/effeffffbfffffff"]

/-- Packed bitset 26 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask26 : Nat := sunMask% [
  "g17/bg77/ag29/9g14/affcff9ff8ffbbffff7g18/7fdffffffff17g10/bbfbg14/98g28/9fffff98fafff",
  "fffff3fffffdg18/9g17/bfbg122/eg11/6fffff6g11/ag17/7g18/7fffff7g16/ag35/bg53/bg65/bffff",
  "fbffffffdffff3g23/bfffff7g137/e7g16/eff7ffffffffbffcfffffffffdg28/a3ffffbg149/8g17/9ff",
  "fff9g17/dg17/eg35/bg17/effbg17/effbfffffbg20/7ffffffffbg11/affbg32/bg17/9fffffbfffffbf",
  "ffff9g17/bfffff9g11/ag17/8g11/cff8fffffbffffffffdffdffdffbg32/afffffbg30/eg31/eg57/efe",
  "g26/cff8g26/9bg10/bg23/bbg11/efag14/bg35/bffffff9g10/bg18/dg17/bg17/4g19/bffffffffdffd",
  "g14/3g18/7f5fff4fffffeg28/cg11/cffeff6ff7ffffffffefffffdffeffffffff7g41/eg35/bffbfffff",
  "fffbffffffffag14/bg51/"]

/-- Packed bitset 27 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask27 : Nat := sunMask% [
  "g17/9g63/bg13/ag26/dff9g17/dffcff8fffffeg23/dffe5ffff57g11/bfbfffbg10/90g10/7g17/dffff",
  "f98faffffffffbfffffdg18/1ffff33g11/bfbg129/3ffff7fffff6g11/bg17/7g18/7fffff7g16/ag24/5",
  "g10/bff7g50/bdg64/ag11/7fffff7g18/effffbfffff7g11/eefffffeg118/e7fffff7g10/aff3fffffff",
  "fbffeg11/6ffffffffeg17/a3ffffbg29/eg11/7ffag17/effeffbg53/bg21/dfbff9ffffffff3ffffffff",
  "9fffff9fffffbff6ffffffff8g14/6g27/eg19/bffffffffeg17/efffffbfffffbg20/7g20/affbg26/9ff",
  "9ffbg17/9ff9fffffbffbfffff9g17/bfffffbg14/bg14/8ffffffffeffdff8fffff2ffffffffdffdffdff",
  "bfffffaffffffffeg17/afffff3g30/efffffffeg11/eg11/eg39/efffffeg11/eg23/9ffffdffcg26/dg1",
  "1/ag23/99g13/ag14/bg11/bg23/bg17/bg54/4g28/dffdfffffeffffffff3g18/6f5fff6fffffcg17/eg2",
  "2/7ffeff6ff6ffffffffefffffdg11/7g20/eg20/eg35/bffbffffffffefffffeffaff7ff7ffffffff8g14",
  "/cg36/"]

/-- Packed bitset 28 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask28 : Nat := sunMask% [
  "g51/eg73/dg17/dfffffcffffffff6g20/cffeffeff7g11/7g18/5g28/cg11/ddffff77ffffdg18/5feg17",
  "0/eg17/67g23/7ffff77g10/6g66/5g23/5f7g15/7g16/dg41/dg26/dffffffff5g138/7g19/7g11/eg39/",
  "7g154/dffffffff7ffffffffdffffffffeg14/dg14/6g59/7g47/6g20/eff7g68/dg35/eg17/dg11/cff4f",
  "ffff7ffffffffcffcg38/eff6ff7g62/eg15/eg17/efffffffeg15/efeg26/effcg29/dg29/dg17/eg57/d",
  "fffffdg23/dg35/5g10/5ff4g32/7dg17/6f5fff6f4g44/6ffefffff7ffffffffeffffffffeffffffff6g2",
  "6/7g14/6g71/dg18/dg32/"]

/-- Packed bitset 29 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask29 : Nat := sunMask% [
  "fffffeeffffe7ffffbfffffbg35/bg12/7fffff7ffffbffffff6ffffa7g19/effeg20/efffffdffeg17/ef",
  "ffffffff7g10/d5g11/7ffffdg11/9ff9fffffe7g19/bffdef9ff8ffffff7fffffef9ff8g12/7g145/e7g1",
  "0/efffffeg11/afffffbg30/7fffff7fffff7ffffb7ffffa7ffffeg21/7fffffffbff3g35/bg11/b7fbfff",
  "ffffff7fbfff7fbg17/bg29/bfffffbfffffddffffbg18/7ffffb7ffffdg12/7g31/4effff7g17/dg17/dg",
  "29/7ffffffeg13/e7f6ffefff7fffff6fcff7ffffffffbffdfffffffffdff7ff7g22/a7ff7f9ff97ffff7f",
  "fffffefeg23/effeg23/bg17/bg23/efffff3ffffffffeg23/8fffeg13/bfffff9g15/efbg17/eg11/bg11",
  "/cg11/aefafffeffffffffefeg18/dffffbdffffbg20/bffecffffbcfaffbfffffaefbfffeg10/86fffff6",
  "g10/bg23/bg11/9g12/7ffffb5ffff94fffff7ffffa7g16/8cfaefeefeff8ffaeffffbffffffffefffefff",
  "faffffffffbfffeg19/aeffffbefag26/beff7ffffe7fbfff7fbg27/7g23/7fbg17/befffffeg14/efeeff",
  "ffeffaeg25/bfffffffffefbffag20/bffbffffffefbefag14/bg11/9fffffdg17/bffffffdg10/9g18/dg",
  "35/6f2g14/bffbg11/dg23/bg11/9fff4fffffeg16/deg20/7fdff57feff7ffffffffefffefdffcg12/efd",
  "ffcg24/7ffff76fefff7fdg26/4ff9ffbffffffffbffffffffag14/bffcg11/9ffffffffbffafffff7ffaf",
  "f2ffefffffffff"]

/-- Packed bitset 30 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask30 : Nat := sunMask% [
  "g11/efffffbg101/eg20/effffffffeg27/7g11/7g11/7g16/9g29/bffdff9ff8g14/dg161/e7g10/effff",
  "feg11/ag36/7fffff7g16/a7ffffeg29/bg50/bffbg35/bg29/bfffffbffffffdg28/bg18/7g31/cg23/dg",
  "68/e7ffffeg11/cff7ffffffffbffdfffffffffdg28/a7ffff9g17/eg131/8g17/bg41/eg23/eg11/ag17/",
  "eg23/bfffffbg20/bffefffffbg11/affbg14/8g17/bg23/bg11/9g17/bfffff9g11/ag17/8fffffeffeff",
  "8ffafffffbffffffffeffffffffag32/afffffbg30/efffffffeg81/efffffeg22/effag26/bg11/bg23/b",
  "g12/efag14/bg35/bffffffdg10/bg18/dg35/eg31/dg35/9fffcfffffeg17/eg22/dff7ffeff7ffffffff",
  "efffffdg53/eg35/bffbffffffffbffffffffag14/bg23/bg11/aff2g12/"]

/-- Packed bitset 31 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask31 : Nat := sunMask% [
  "ffffffeffffeg84/7g80/7g11/7g11/7g19/bg29/dg183/7g65/7fffff7g17/7g37/3g47/bg18/7g92/7g1",
  "7/7g31/eeffff7g17/dg54/eg14/7g14/6g29/7g26/7ffffffff7g40/eg65/eg42/eg94/bg12/eg20/dg35",
  "/cfffffcg11/efffffeg11/7g65/7fffff5fffff4fffff7fffff7g20/eg11/eg17/eg164/efffffeg17/ef",
  "ffffffag65/bffffffeffefag87/dg37/3g17/bg11/dg35/9fffcfffffeg17/eg26/7ffff7g60/7fffff6f",
  "ffff7g52/bg29/9g11/bg11/3g12/"]

/-- Packed bitset 32 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask32 : Nat := sunMask% [
  "g11/eg83/ag23/eg29/eg27/7g11/7g28/9g29/bffdff9ff8g176/eg11/efffffeg11/ag36/7fffff7g16/",
  "bfffffeg29/bff3g47/bffbg35/bg29/bfffffbg11/bg23/bg50/eg23/dg69/7g31/dg39/7g46/effeg104",
  "/8g17/bg41/eg23/eg11/ag17/eg18/dffffbfffffbg23/edffffbdg10/ag17/87g16/bg48/7ffffb5ffff",
  "b5g10/ag17/8fffffeffefffffafffffbffffffffeffffffffaffffffffbg23/afffffbg38/eg104/effff",
  "feffag62/bg14/ag14/bg11/bg23/bg36/dg35/7f7g17/bg11/dg35/9fff5g46/dfffffeff7g14/dg53/eg",
  "32/eff9g11/bffffffffag29/9g36/"]

/-- Packed bitset 33 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask33 : Nat := sunMask% [
  "ffffffeffffe7g65/7g98/7g11/5g11/7g19/dffffff7g22/dg12/7g23/7g146/7g65/7fffff7fffff7fff",
  "ff7fffff7g26/7g59/7g17/7g92/7g17/7g31/6effff7g17/dg47/7g21/7g14/6ffff7g24/7g26/7ff7fff",
  "ff7ffff7g144/eg107/eg311/7g11/7g29/7g23/7g20/eg31/eeg71/effefeg87/dg35/ef7g29/dg35/dff",
  "fcfffffeg38/7ffff77ffff7g17/cg42/7ffff76g106/7fffff7g12/"]

/-- Packed bitset 34 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask34 : Nat := sunMask% [
  "fffdfefffffefffff9g27/dg13/9g15/dfffffdg13/afffff9g17/efffffdg17/cfffffcfffdg13/cg11/d",
  "fff5fffff7g28/9ffeffffffffbfffff3g11/bffdff9ff8ffffffff3fffff9ff8g20/1g14/bg122/efffff",
  "f7ffffefffff6g11/ag36/7ffff77g16/afffff2g20/6fffffeffaff6g23/7fffff7fffffag11/2ffbg17/",
  "effag14/bffffffdg22/bg11/7dffff3g18/dffff3fffff7g44/cg17/efffffdg17/dg11/dg29/dfffffff",
  "fe7f6ffcdg10/eff6ffffffffbff4fffffffffdf7fffff7ff8ff8g14/a7ffff9g17/8ffdg20/effag17/af",
  "feffbg14/effbg14/7fffff7g14/bff6ff7g14/ddffff8g17/bfffff9dffffag11/ag17/e7g22/ag11/aff",
  "6fffff7ffffffffeffag14/effcffaffbffbg20/1ffffffffbg11/affbffaff3ffffffff8ff6ffffffffef",
  "fdffbg14/cff9ff8ffaff3ffbfffff9ff9g14/bfffffbg11/affag14/8ffeffeff6fffff8fffffag11/dff",
  "cffafffffbffbfffffeg17/2fffff3g38/effffffff7ffeg11/eg14/7g23/7g41/cdffffcff8g26/eff7ff",
  "ffffffaffafffffffff5g10/b7g13/aff8ff9ffffffffbffffffdffffbff9g20/bffbfffdfbffffffffbff",
  "9fffffffffdf9fffdg22/bffbfffffffff5f6g14/affag11/1ffeffcffffffff3ff7fffffbfffffffff5f1",
  "ff25g22/2ff1g20/effeff6ff6ffffffffefffffdfffff5fffff7ff7fffffeg11/ag20/eg32/effbffbfff",
  "fffffaffaffaffaff6ff7ffffffffaffcg11/cff6fffff3g20/9ffffff"]

/-- Packed bitset 35 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask35 : Nat := sunMask% [
  "fffdfffffffefffff9g41/9g15/dfffffdg13/ag29/dg17/dg23/cg11/dfffffffff7g28/9g11/bg35/bff",
  "fff9ffag20/9g14/bg122/effffff7g10/6g48/7fffff7g16/ag26/6fffffeffaff6g29/7fffffeg11/eff",
  "bg17/eg17/bg41/7fffff7g23/bfffff7g138/7g19/7g23/7fffff7g21/7g49/ag38/effbg20/7g14/bg21",
  "/dffff9g29/bg11/ag18/7g52/effbg20/bfffffbg41/ag17/8g14/dffbg14/dg11/3ffbfffff9ff9g14/b",
  "fffffbg14/bg14/8g14/8fffffag11/dg11/bg26/afffff3g38/eg11/eg93/dffffdffcg38/affafffffff",
  "ff7g10/b7g13/ag14/bg11/bg41/bg54/5g16/affag26/3ff7fffffbfffffffff7f7ffa5g49/eff6ff6g20",
  "/7fffff7ff7fffffeg11/eg20/eg35/bffbffffffffeg11/7ff7ffffffffag14/dg36/"]

/-- Packed bitset 36 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask36 : Nat := sunMask% [
  "g11/eg83/ag23/eg29/efffdg35/7g28/9g29/bffdff9ff8g38/1g14/bg122/eg11/efffffeg11/ag36/7f",
  "ffff7g16/bfffffeg29/bff7g50/bg35/bg41/7dffffbg23/3fffff7g44/cg23/dg69/7g31/dfffffffffd",
  "g29/7g46/effeg62/7g17/6g18/dffff8g17/bffffffdffffeg65/ag17/effbg20/efffffbg29/bg11/ag1",
  "7/8g11/efffffbg17/bfffffeg29/bfffffbg11/ag17/8fffffeffefffff8fffffbg11/dffdffaffffffff",
  "bg23/2fffff7g38/effffffff7g29/7g23/7g41/edffffcff8g51/7g10/b7g13/ag14/bffffffdffffbg23",
  "/bffffffdg29/dg35/5g19/bg51/5g52/6ff7g14/dfffff5fffff7g41/eg32/effbg11/affffffffaff6g2",
  "6/dg36/"]

/-- Packed bitset 37 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask37 : Nat := sunMask% [
  "g11/eg107/eg33/dg35/7g28/9g17/bg29/bg29/9g14/bg129/7g10/eg48/7g28/eg20/6fffffeffaff7g4",
  "7/7g20/eg17/bg66/dg149/7g41/dg79/eg17/bg44/7g17/eg18/dffffdg29/eg83/effbg20/efffffbg20",
  "/dg20/afffffeg11/9g17/bg59/bg14/bg14/9g14/cfffffbg11/dg14/bg29/7g38/effffffff7g29/7g66",
  "/dffffdffcg26/eg35/b7g13/affcffdffffffffbffffffdfffffffdg27/dg65/5g16/affbg11/bg33/dg2",
  "8/eg29/6ff7g20/5fffff7g41/eg32/eg14/eg11/7g26/dg36/"]

/-- Packed bitset 38 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask38 : Nat := sunMask% [
  "g11/efffffbg41/bg35/ag23/eg29/efffdg13/eg21/7g28/9g29/bfffff9ffag14/dffag20/1g14/bg122",
  "/eg11/efffffeg11/ag36/7fffff7g16/afffffeg29/bff7g35/bg14/bg35/bg29/bg11/7dffff3g23/bff",
  "fff7g44/cg23/dg17/dg50/e7g16/eff7ffffffffbffdfffffffffdg28/a7ffff9g17/eg23/effeg23/bg1",
  "7/bg20/7g17/6g23/8g17/bg23/bg17/eg23/eg29/effbg20/bfffffbg29/bg11/affbg14/8g17/bg17/9f",
  "ffffbg11/9g17/bfffffbg11/ag17/8ffffffffefffffafffffbg14/dffag32/afffffbg38/eg105/dffff",
  "cff8g38/bffag20/bg14/ag14/bffffffdffffbg23/bffffffdg10/bg18/dg35/5g16/bffbg11/dg14/bff",
  "ffffffbg11/dff75g52/6ff7ffffffffefffffdg11/7ffffffffeg32/eg35/bffbffffffffbffffffffaff",
  "7g11/bffeg20/3g27/"]

/-- Packed bitset 39 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask39 : Nat := sunMask% [
  "g54/eg23/7g17/7fffff6g22/dg14/effceffdfcffffffff7fffeg13/77fdff64fcff75fdffffffff77ffe",
  "fffffeff4fcff7cffffffff7ffffeg14/cg11/ddff7f7fffefdg15/7ffdfeffffffff7g15/7ffcfeg110/6",
  "7g10/6fffef6g11/eg17/77g17/7fffff7ffff77ffff77ffffe7ffefefffeg17/7ffffffffdg50/7ff5g11",
  "/7ff7ff7ffffffff7fffffff55g17/dg22/ddg22/7ffffff7ffff5g12/7g124/e7g16/eff7g11/eg12/7g2",
  "5/e7ff7ffffefffff7ffffffefefffeff7feg122/dffdfffff6ffffffffdffdfffffcg14/dg14/5g26/dff",
  "ffffff7g18/6feff7g24/7fffffeg16/77feffffffffeffffffffeff77g10/7ffeg53/dg23/dg11/eg125/",
  "7effffffff7f7fff7f7g27/7g23/7fffffff7g11/7eff7ffffffffeffffeeg10/effceffeg17/efcfffffd",
  "g23/dfffffdfffffdfffffffffefeg26/dffffffdg23/dg10/dg18/dffffdg24/dffff7eg10/5ff4ff5cfe",
  "g26/7g17/7ff5ff7cfeff5effff7g33/7f4ff47f6ff7ffffffffeffffffffcffffffff7fffefdg20/cffff",
  "fdff7ff77f6fffffdffffffffcg17/eff7g20/eg14/dg18/dffff7ffeff7ff7ff6ff6g12/"]

/-- Packed bitset 40 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask40 : Nat := sunMask% [
  "g125/dg17/cfffffcg27/7fdfff7fcfff7g11/7g17/dg41/dg29/dfeg141/7g47/7g23/7fffff7g101/5g2",
  "51/7g19/7g11/eg39/7g163/7g11/dfffffcg29/5g59/7g47/7g23/7g321/eg31/cg21/efffffffdg23/df",
  "ffffdg15/efeg87/dg49/6g53/7fffefefffeg43/efffff7g17/eg35/eg105/dg32/"]

/-- Packed bitset 41 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask41 : Nat := sunMask% [
  "g78/7g70/eg27/7fffff5fffff5g11/7g26/7g35/7fffffeg17/7ffffeg141/7g71/7fffff7fffff7g32/7",
  "g59/7g17/7g62/dg29/7g17/7g125/7g19/7g24/7g26/7ff7g10/7g161/dfffffcg29/dg54/eg52/7g270/",
  "7g29/7g23/7g53/eg76/eg57/dg29/dg35/eg67/5fffcfeg42/7fffff7ffff7g17/cg12/eg34/77g92/dg3",
  "2/"]

/-- Packed bitset 42 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask42 : Nat := sunMask% [
  "g140/effefffffeg27/7g11/7g11/7g46/dg23/dg20/eg140/e7g10/efffffeg11/eg18/7g17/7fffff7ff",
  "fff7g10/e7g166/ddg29/7ffffdg12/7g124/e7g16/eff7g11/eg38/e7g154/dg17/dffffffffeg86/eg50",
  "/7g20/eff7g68/dg23/dg11/eg126/eg89/eg28/effeg75/efeg57/dg29/dg35/eg67/5fffcfefffeg40/c",
  "ff6ffeff7ffffffffeffffffffeg50/eg56/eg33/dg16/eff6g12/"]

/-- Packed bitset 43 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask43 : Nat := sunMask% [
  "g78/7g23/6g40/deffffdg12/eg14/7fdfff7fdfff7g11/7ffffffffeff7g50/7fffffeg17/7ffffeg24/7",
  "g188/7fffff7g20/eg77/7g17/7g256/7g24/7g26/7ff7g23/effffeg131/7g11/dfffffcg29/5g54/7g29",
  "/7fffffeg16/77g269/7g29/7g23/7g56/eg73/eg33/dg53/dg29/dg23/cg49/7fffcfeg48/7ffff7g17/c",
  "g12/eg22/cg12/7g16/eg75/dg32/"]

/-- Packed bitset 44 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask44 : Nat := sunMask% [
  "fdfcfcfff8f8f9f9f9fefffffafafafffbfffffffff8fffaf8fff8f8fff8fff8f8f8f8fcfffcf8f8f8fffb",
  "fafff8f8f8f8fbf8fcfcfcf0c0c0ff40c0f050c8fffffffaeafaff53d1f040f0f84fc2f04ff0f440cffccc",
  "ecf86fe4ffc4c0f040f8fffffffce8c8f053c4fffffff3918efffffff1908afb2feaffffffff46cef980fa",
  "f10f8ff98f8ff100faf501aaff2fceffa2aaf3008af1008afda88afffffffdedfef19f91ff1ff1f11f99fb",
  "3ff3f77ff7ff3f91f55ff5ff1f9ff91fd3f11f91fd1fb1g10/d1f11f99f11f91fffffff15f91fddffdf888",
  "88ff0080ff188ffa6feaf2fff2ff13f1f010f0f5ffd7f00f80ff0080f401f8f860f4ff8180fffffff88888",
  "f88889f04290fffffff0a08fff2080f8f0c8fa2fe6f222f6ff23f1f222f2f02ff2f02f80f06080f4248ffa",
  "20c4ffb591fffffff420a0f8ec8bfffffffffdfdfaaf88ff2880f23288fa2ff3f222f2ff22a2fffffff22f",
  "faf26f82ffffffff3191fa20c4ffbf91f23088f230c0faa888f2f290feecfcg109/4e6e4g13/a2fe2fa22f",
  "2ff8f88f00ff0f54fc6f26fa2f0808ff71191ffffffff808ff11199f0c480fffffff04280feeefef48092f",
  "f0882f010fafaafe2f722f2ff428aff21f2fffffff0ff8ff000f3f5018aff20c6ff80c2f00f8aff44c7fcc",
  "88af4439afeccfef78482ff05a2f1148bfb2fe2ffffffff0692f186ffff1f86f5ff8ff10482f70c82fd2fc",
  "6fff482ff0f8af30483fffffff14ec2fdddfff8ffa8ff8f88f8ff8efaafeafaeffafffffffccffcf8af8ff",
  "88f88fdffccfcffccf8afccffff88f8ff88ff8f88fccfccf8df88fccffcfceffffffff1ff5ff9fb2ff3fa3",
  "ff3ff0ff1f81ff1f9fff3f80ff1fd1ff9fc0ffff86fffff9ff1f8aff9f81ff1f8fff9f84ff3fccffdf083f",
  "0ff03c0f053f8fa2fe2f3a7faff0390f013f0fbaffaf11f9ff467c4f60381f8abccff8380f223aafffffff",
  "98b88f063c8fecffdf7f7ffffefeef6f6effe6ff6feeffeff66e6f67efeffffe6f66fe6f666e6f777fffe6",
  "6f6ffe6e6f666eefee6e6ffeeeffe66fefeeefeffffffff00b8ff54dcff6fffff33fbffffffff88ffff4fd",
  "7ff1f91ff00b0ff00d0fff0d4ff8f90ff4098ff00dfffffffff43f0fffffcf8af8ffff88cf9b88cffefeef",
  "bbbffffea8cf8a8fcf8af8ef8bf8cf8af8cfcb88cf8a8ccffa88cf8f8fefaa88cf8a8acf8eacefffcfcf0f",
  "2f0ff40f2f010f8fa2ff2f223f2ff02f0f00ff0fffffff02ff0f0f2f8f515f1f820f4ff80f0f020fdf00ff",
  "1f889fcf042f2feeefef689ffff10f2f632fafe6ff2f626f2ff8afaff11f3f73ff3fe4ff2f784f6f644f6f",
  "e30f6fffffff600fbf740f2fe8cfafefefeffddfff08090ff0290f011d8fb3ff3f2a2f2ff029ff140f2f13",
  "ff3f00fd0f001b0fd88d8f8aadcff80f0f00098f00090fcccdcf04290fcccfe"]

/-- Packed bitset 45 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask45 : Nat := sunMask% [
  "fdfcfcfff8f8f9f9f9fafffffafafafffbfffffffff8fffaf8fff8f8fff8fff8f8f8f8fcfffcf8f8f8fffb",
  "fafff8f8f8f8fbf8fcfcfcf0c0c0ff40c0f050c8fffffffaeafaff53d1f040f0f04fc2f04ff0f040cffccc",
  "ecf86fe4ffc4c0f040f8fffffff8e8c8f053c4fffffff3918efffffff1108afb2feaffffffff46cef100fa",
  "f10f8ff98f8ff100faf501aaff2fceffa2aaf3008af1008af9a88afffffffdedfef19f91ff1ff1f11f99fb",
  "3ff3f77ff7ff3f91f55ff5ff1f9ff11fd3f11f91f51fb1g10/d1f11f99f11f91fffffff15f91fddffdf888",
  "88ff0080ff108ffa2fe2f2fff2ff13f1f010f0f5ffd7f00f80ff0080f401f0f820f4ff8180fffffff88888",
  "f88889f04290fffffff0a08fff2080f0f0c8fa2fe6f222f6ff23f1f222f2f02ff2f02f80f02080f4248ffa",
  "20c4ffb591fffffff020a0f8ac8bfffffffffdfdfaaf88ff2080f23288fa2ff3f222f2ff22a2fffffff22f",
  "f2f22f82fffffff73191fa20c4ffbf91f23088f230c0faa888f2f290feecfcg109/4e6e4g13/a2fe2f222f",
  "2ff8f88f00ff0f54fc6f22fa2f0008ff71191ffffffff808ff11199f00480fffffff04280feeefef08092f",
  "f0082f010fafa2fe2f322f2ff0282ff21f2fffffff0ff8ff000f3f50182ff20c6ff80c2f00f8aff44c7f88",
  "88af04392feccfef38482ff05a2f1148bfb2fe2ffffffff0692f106ffff1f86f1ff8ff10482f70482f92fc",
  "6fff482ff0f8af30483fffffff146c2fdddfff8ffa8ff8f88f8bf8efaafeafaaffafffffffccffcf8af8ff",
  "88f88fdffccfcffccf8afccffff88f8ff88ff8f88fccfccf8df88fccffcfceffffffff1ff1ff9fb2ff3fa3",
  "ff3ff0ff1f81ff1f9fff3f80ff1f91ff1fc0ffff82fffff9ff1f8aff9f81ff1f8fff9f84ff3fccffdf083f",
  "0ff03c0f013f8fa2fe2f323f2ff0390f013f0fbaffaf11f9ff467c4f60381f8abccff8380f223aafffffff",
  "98b88f063c0fecffdf7f7ffffefeef6f6effe6ff6feeffeff66e6f676f6f7ffe6f66fe6f666e6f777fffe6",
  "6f6ffe6e6f666eef666e6ffeeeff666f6feeefeffffffff00b0ff54dcff2fffff33f3ffffffff88ffff4fd",
  "7ff1f91ff00b0ff00d0fff0d4ff8f90ff0098ff00dfffffffff43f0fffffcf8af8ffff88cf9b88cffafeef",
  "bbbffffaa8cf8a8fcf8af8ef8bf8cf8af8cfcb88cf8a8ccffa88cf8f8fefaa88cf8a8acf8eacefffcfcf0f",
  "2f0ff00f2f010f8fa2ff2f223f2ff02f0f00ff0fffffff02ff0f0f2f0f515f1f820f4ff80f0f020fdf00ff",
  "1f889fcf042f2feeefef681ffff10f2f632fafe2ff2f626f2ff02f2ff11f3f73ff3f60ff2f704f6f644f6f",
  "e30f6fffffff600fbf700f2fe8cfafefefeffddfff08090ff0290f011d8fb3ff3f222f2ff029ff100f2f13",
  "ff3f00fd0f001b0fd88d8f8aadcff80f0f00098f00090fcccdcf04290fcccfe"]

/-- Packed bitset 46 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask46 : Nat := sunMask% [
  "fffffffffdf9fffdfdg29/bfffff9fbfff9fffdfffffdfdfffffffffdfffbfffffffdfbfbfffbfffdfdfff",
  "ffffff5f5g21/7f7g21/7fffffdfffffff5g11/dfffffffffdg63/dfffffff7fffdf5g21/dfffffdfdg11/",
  "dg129/bg47/dg17/9g11/dg19/3fdfdfffdfbfff7fffffffff7f7g11/3fdbg10/db7g21/db3g19/dg17/df",
  "bfffffb37g16/3ffbff7g11/31f9ff75fdffffffff7dfdfb31fffffdfdfbg141/7ff3g17/7ff7ff7ff7ff9",
  "g23/5fffffdg14/7g19/dfffffbg35/9dffbfdfffbffbg11/dfffffdfffffdffbfdg19/dfbfdg30/bg11/d",
  "ffbfffdfbfdbg16/bbdfffffffffbfffbffdg128/dfbfff7ff3g20/bfd1ff1fddff9ff3fffff7g17/3ffff",
  "dfff9fffff7ffdffdg23/7ffbg23/bffffffffdfff7ffffbffdg20/9ff9ffffffffdffdg23/7fffffffff7",
  "g19/7fff7fffff7fffffff7g15/7g29/bfdfffffdg32/1ff5ffb3f5ffb3fdfffbf5ffffffff5ffdg23/dff",
  "fffffffbfdfdg35/dfffdfdfffdfdfffffffffdg15/bfffffbfdfdg19/bfbg14/3bffff7g17/3ffbfbfbff",
  "ff7fffff7g11/7g11/bbg25/bg11/7g47/7g23/bg120/"]

/-- Packed bitset 47 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask47 : Nat := sunMask% [
  "g63/dfffffdg15/bg191/dg29/dg191/dg17/9g35/dfffffbg41/dbg22/dg41/bfffffb7g17/7g17/7dfff",
  "ffdg10/7dfffbfdfffffdg148/3g17/7g11/dg23/5g40/dfffffbg35/dfffffdg18/dg40/dg42/dffffffd",
  "fffdg17/bbg148/bffffff3g28/ddfffff3g23/bffffdg79/7g101/7fffff7g23/7g77/3ffffb3g16/dg40",
  "/dg41/dfffffdg103/bg34/bg231/"]

/-- Packed bitset 48 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask48 : Nat := sunMask% [
  "fffffffffdfbfffdg31/bfffffbfffffbfffdfffffdg11/dg11/dfbg45/7f7g27/dfffffff7g21/dg361/7",
  "g23/7g14/bg71/bg17/bffbg21/dg11/dg11/dg148/bg20/7fffff7g113/bg20/dg11/dffbg21/dfbg32/b",
  "g11/dffbfffdfbg176/bg20/bff9ff3ffdffbg35/bg38/bg36/7g28/9ffbg45/7g29/7g53/bg52/b3fffff",
  "bg10/5g36/bg83/bg64/bffbg38/bbg37/7g47/7g23/bg120/"]

/-- Packed bitset 49 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask49 : Nat := sunMask% [
  "fffffffffdg53/dfffffdg35/dg35/7g29/dg29/dg63/dg11/dg29/dg191/dg53/dfffffbg29/dg11/dbg7",
  "1/bg36/5fffff5g11/dg11/dg148/3g17/7g35/7g82/bg24/dg36/dfffdg42/dffffffdfffdg36/dg130/b",
  "ffffff3g22/dfffffddg34/dg12/dg66/7g77/7g29/7g53/bg52/b3g16/5g40/dg41/dfffffdg101/bg36/",
  "bg231/"]

/-- Packed bitset 50 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask50 : Nat := sunMask% [
  "fffffffffdfffffdg47/dfffffdg209/5g269/7g23/7g28/b7g70/3g17/3fffff7g11/3dfffffdg10/7dg1",
  "1/dg148/3g17/7g11/dg23/5g83/dg23/dg11/dg24/dg34/bg11/dffffffdg178/bg23/bfffffdfffffbg1",
  "08/7g107/7g94/9g11/bbfffffbg10/dg120/bg41/bffff7g17/3g11/7g17/7g11/bbg230/"]

/-- Packed bitset 51 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask51 : Nat := sunMask% [
  "fffdfffffffbg35/afffffbfffff9fffdfdg15/dg13/afffff8fffffffff7fffffffefffffcg15/7fdg11/",
  "eg17/cfffffdfffffffff7g28/9g11/dfffffag11/dg17/bfffff9ffafffffeg14/8g11/affbg32/7fffff",
  "7g17/bfffff3g29/7g17/7g11/bfffffb7g10/6g12/7g16/6g12/7fffff7g22/afffff6g17/bff6fffffcf",
  "f2ff6ff2ff6g14/7ffefffffefffffcg11/4g20/eg17/bg17/3fffff3ffffff7g10/3fffff7g12/5fffffd",
  "g10/7g138/7f7g17/afff7f6fffffag11/efffff2fffffffffdfbg35/affffffffdfffff9ffafffffeffff",
  "ffff3ffbffeffag20/affbg11/effffffff4g11/effaffcffafffffffff7f3ff9dfbffdfffff2ff2ffffff",
  "ffd7g10/1ffeffffffff9ffbfffdfafffff6g26/7ff2g26/effbffeffbg14/afffffaffbg11/dfffffdg20",
  "/efffffdff9g20/dffdffbffffffff7fffff5g11/bffbffbff9ff9g20/ag14/bg32/3ffaffaffaffdff9ff",
  "ffffffaffaffbfffffeffefffff9fffffcffffffff3g17/6g12/7fffffffeffffffff6ffeffeffeffe7g16",
  "/6ffefffffffff7g16/67g16/effeg14/95ffffdffcffefffff3ffbg14/4g11/affafff5f8g14/45g16/4f",
  "f8ffffffffbg14/dg26/bg11/bffdfffffdg45/7f3g14/affaffffffffdffbg14/2ff3g15/dfefffffffff",
  "5g10/afffff6ff2g14/9ff2fffffeff6ff6ff2ff6ffcffaffffffff3fffff7ffbfffffefffffefffffeg20",
  "/affag14/9ffbffbff2fffffefffffbffaff3ffeg11/7fffff2fffffaffffffff8fffffcg36/"]

/-- Packed bitset 52 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask52 : Nat := sunMask% [
  "g11/bg35/afffffbfffffbfffdg17/dg13/afffffbg17/efffffcg15/7fdg11/eg17/efffffdg56/eg35/d",
  "ffefffffeg62/7fffff7g23/3g59/bg17/eg29/eg41/ag26/6ffffffffaff7ffaff6g17/eg23/4g20/eg17",
  "/bg17/bfffffbffffff7g35/dg169/eg23/efffff2g11/bg35/bg23/eg17/eg20/effbg11/eg20/effag21",
  "/dfbg21/7g10/7ffeffffffffdffbfffdfafffff6g29/bg26/efffffeg23/bffbg17/dg29/9g23/dffbfff",
  "fffff7g17/bffffffffdff9g35/bg32/bffeffaffffffffdg11/effffffffeffeg11/cg39/7fffffffeg11",
  "/efffffefff7g19/efffffffff7g53/5fffffffeffeg23/7g11/effefff5fdg14/7g29/bg108/7g16/affe",
  "g26/2ff3g17/eg20/ag26/2g11/6fffff6fffffeg23/efffffefffffeg23/ag14/bffffffff2g14/aff7g2",
  "0/afffffeffffffffafffffeg36/"]

/-- Packed bitset 53 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask53 : Nat := sunMask% [
  "fffdg55/bg21/dg19/bg17/eg69/7g28/9g47/bfffffdffag20/dg14/bg122/bg116/6fffffeg41/eg11/6",
  "g20/eg17/bg30/7g35/dg149/7g31/bg17/7g71/eg17/bg20/effbg20/7g14/afffffbg15/dg23/7g118/e",
  "fffffbg20/dg29/bg23/dg17/5g20/dff9g35/bg47/dg11/bffbg29/7g30/7fffffffeg21/7g16/7g66/5g",
  "34/eg11/effag21/7g19/bffffffffbg14/dg41/dg51/7g31/bg14/3ff7g15/dfeg20/afffff7ff3g17/6g",
  "47/eg11/eg20/eg26/6fffffeg26/7fffff3fffffeg14/dg36/"]

/-- Packed bitset 54 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask54 : Nat := sunMask% [
  "g11/bg35/afffffbfffffbfffdg17/dg13/efffffbg17/efffffeg15/7fdg29/cfffffdg92/dffefffffeg",
  "68/7g23/3g59/bg89/ag26/6g14/2ff6g14/7ffeg23/4g20/eg17/bg23/bffffff7g35/dg149/7g23/7fff",
  "ffffbg11/efffff2g65/afffffeg17/bg20/effbg11/eg23/ag21/dg23/7g10/7g18/dg94/bffbg17/dg29",
  "/9g23/dg11/7fffff5g20/dff9g35/bg38/affffffff9g11/affbffffffffeg20/7g30/7fffffffeg17/ef",
  "ff7g19/efffffffff7g53/5g46/effffff5g46/bg14/dg41/dfffffdg45/7fbg44/2ff3g15/dfeffffffff",
  "fdg10/ag26/2g17/efffffbg17/bfffffefffffefffffeg23/ag14/bffbfffff2fffffeffffffffaff7g14",
  "/7fffff2fffffeffffffff8fffffdg36/"]

/-- Packed bitset 55 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask55 : Nat := sunMask% [
  "fffdfffffffbg47/9fffdg17/dg13/ag23/efffffdg17/dg29/efffffdg38/9g11/dfffffbg29/bfffff9f",
  "fafffffeg14/bg14/bg122/bffffff7g10/6g29/6g12/7fffff7g22/ag26/6fffffeffaff6g29/eg17/6g2",
  "0/eg35/3g23/7fffff7g18/dg10/7g138/7g19/ag11/eg17/6fffffffffdg61/eg17/eg20/effbg35/ag21",
  "/dffffdg17/dg23/dffffffdg64/effbg26/ag20/dg20/eg29/dffdffbg14/dg14/bfffff9ff9g20/bg14/",
  "bg35/affffffffdffdg11/bffffffffeffeg20/7g38/eg11/eg29/eg63/5ffffdffcffeg35/affafff5fag",
  "14/ddg28/bg53/bg54/7g16/affag26/3ff7g15/dfefffffffffdg10/ag26/2fffffeff6ff6ffffffffcg1",
  "1/7fffff7ffffffffefffffefffffeg20/eg26/2g20/eg11/7fffff2fffffaffffffffafffffcg36/"]

/-- Packed bitset 56 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask56 : Nat := sunMask% [
  "fffffffffdfbg17/eg17/afffffbfffffbfffdfffffdg11/dg11/dfafffffbfffdfeg11/efffffeg11/eff",
  "f7f7g11/eg15/dfefffff7fffffffffdg11/dg34/eg28/dffffffcffefdfffeg14/eg10/dfffefffffffdf",
  "ffeg20/7fffff7g23/1ffffbdg40/bffffffdffffbbfffffbg11/eg28/defffffeffffdfffffdeg22/9aff",
  "ffdg12/bfffff6ff6fdfffffb2ff6fb2ff6g14/7ffefdg11/dg48/bffbg14/bfffffbff7g17/bg21/5f7ff",
  "fffffffdg11/dfffffff7g133/bfffefffff6g17/efffff2fbfffffffffbg35/3fffffefffbffffabfafff",
  "ffefffffffff7fffff7feg19/bfffbfff3fbffa3feffffffffeg11/ebfafffbfffffffefffffbff9dfbfdf",
  "dg17/7g10/7ffefdfffff9dff3fffdfafd6ff6g25/bfffbfddg23/efffffeg23/bffbg14/bg32/bffcg22/",
  "b3ff7fb3ff7g17/bfd5ff7fddffbg31/9fffbfdfff7fddg23/3ffeffag20/eff1fffffeff6ffffffffaffe",
  "ffffffff6g11/8ffafffffbffdg14/eg11/6fffffefff7g19/6fffff7fff7g52/89g10/eg23/7g11/effef",
  "ff1fffffbg10/6g18/bf7fffffffdbffffffbfefdg35/dfffefdfffefdfffeg27/bfefffbfffffffffbfbf",
  "bg13/baffeg11/eg14/affbfbg12/effeg19/babfeg15/9fffff9f2g11/6g11/eg23/efff5fefff1f6ffff",
  "fffffdg11/dfafffffffffdfffbbbfbffa3f2fffffefbfffffbag20/bffaff2fbeffffffbfaffabfeg36/"]

/-- Packed bitset 57 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask57 : Nat := sunMask% [
  "fffffffffdg53/dfffffdg11/dg11/dg11/dg65/dg29/dg63/dg11/dg29/dg42/7g23/9ffffbdg47/dffff",
  "bbg46/dg17/dg48/7ffffdg30/7ffffdg11/dg115/5g11/dg11/dg177/bg107/bg61/dfffdg41/9dffffff",
  "dfffdg35/ddg137/3g22/ddffffddg34/9g11/ddg95/dg11/dg66/7g52/dbg34/7g18/3fffffbg10/7g28/",
  "dg11/dg41/dfffffdg31/bg64/bffffbg35/bbbg230/"]

/-- Packed bitset 58 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask58 : Nat := sunMask% [
  "g11/bg35/afffffbfffffbfffdg17/dg13/efffffbg17/efffffeg11/eg17/eg17/eg98/cffefffffeg14/",
  "eg53/7g23/bg59/bg89/ag26/6g14/2ff6g14/7ffeg62/bg23/bg42/dg11/dg181/efffff2g11/bg35/bg1",
  "7/afffffefffffffff7fffffffeg23/bfff7fbfff7feg23/ag21/dg34/7g18/dg94/bffbg83/7g23/7ffdf",
  "fbg35/bg38/ag20/effbffffffff6g20/6g38/eg17/eg23/efffffffff7g52/ddg34/7g11/effffff5g16/",
  "6g29/bg110/bg44/affbg17/eg20/ag24/df2g47/efff5fefff5fefffffffffdg13/ag14/bffbfffff2fff",
  "ffeffffffffag20/bffafffffeffffffffafffffeg36/"]

/-- Packed bitset 59 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask59 : Nat := sunMask% [
  "fffffffffdg53/dg17/dg11/dg77/dg29/dg70/cg23/eg10/dg42/7g23/bffffbdg40/bg11/bbg94/dg18/",
  "eg35/7g132/dg11/dg11/dg177/bg60/eg18/7g27/bfffffff3fffff3g23/bfffffbg17/dfffdg41/9ffff",
  "fffdg39/dg54/bg17/bg94/ddg34/9fffffdfffffdg30/eg41/eg11/6g11/cg78/7g52/cg35/7g11/effff",
  "ff3fffffbg10/6g18/bg101/bfffffbg11/bg46/ag17/eg22/babg23/dg53/5fffff1g11/dg11/dg11/dff",
  "fbg23/bg29/bg52/"]

/-- Packed bitset 60 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask60 : Nat := sunMask% [
  "fffffffffdfbg35/afffffbfffffbfffdg17/dg11/dfafffffbg17/eg17/efff7g13/eg17/eg27/dg73/ef",
  "ffffeg14/eg53/7g23/3g59/bg47/eg68/6g11/7ff2ff6g14/7ffeg62/bg23/bg20/bg21/dg11/dg11/dg1",
  "69/efffff2g11/bg35/bg17/afffffeg17/eg23/bfffffbfffffeffffffffeg11/effag17/bfffdfbg21/7",
  "g10/7ffeffffffffdff3fffdfafffff6g29/bg143/7g17/bffdff7ffdffbg35/bg35/effag20/effffffff",
  "effeg11/eg20/8ffag23/eg11/efffffefff7g29/7g53/bg34/7g18/3fffffbg10/6g18/bg10/bffffffbg",
  "83/bfffffbg31/eg11/eg14/affbg17/eg20/abg25/2g11/6g11/eg23/efffffefffff6g23/ag14/bffbff",
  "fff2g14/ag20/bffaff2ffeffffffffafffffeg36/"]

/-- Packed bitset 61 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask61 : Nat := sunMask% [
  "fffcfffffcfafffdf9fffffffffefag17/afffff9fffff9fffdfffffcfcfffcfafffdg13/8g14/e7effff3",
  "f3fff1f8g11/aff73f5g10/eaff4ff0ffcfffffcfeefffff5ffc5e4ff5bg10/e9fbfff3g11/5g11/4effff",
  "feg23/efffffffffdffeffc5eeffffffffe6eg16/deeg129/bfffffaafffffefffffffff3bg16/2fafffaf",
  "ffffaffffffaffffffeg15/aaafffffbg16/0f6fff0ecffffe7ffa2f6fff3f5ffffffffbff2ffffa1fffff",
  "fffa4affff8ecffb5bg15/eeag15/afbg11/b8fffff3ff26f2ff36f6ffffffff3ffaff6ff2ffffffffb5bb",
  "fffcf4ffbfb3ff3dbfffffffffecfcfff6bg117/e7g19/2ffa3f2ff9ffcg11/6fffff2ffcfffff9ffbffff",
  "ffff81ffff99g17/bg10/afbffffffefffffaffffffffbffbffffbeg20/8ffbff8fbffffffeffffffff9fb",
  "fffffffffcfbaffffbfffffffffa5fffffdfafffefffffff3ffffffff86f6ffffffff3ffeffffffffcffaf",
  "f8cfafffffefffff2ffdg31/effffffbffffefffffffffeffag14/bfefff8fe8ffffecfffffeffffecffff",
  "e8g14/cfedffffeg18/3fffff9ffffffffbff7g17/bff8ff1ff9ff9ffcg11/9ff3ffbg14/9g21/bg12/e2f",
  "faffbff03bcg11/affffbfffefeeff47efffffffffa3a2ff3bg10/8bb8fff3eg10/7fffffffefff7efffff",
  "fefffffefff6feg10/efffffeeffffeefff7g11/6eeg15/eeg22/1fffff5fcffffffffbg17/7ff7ff1ff5f",
  "faffeff11fffff1ffffcff4ff59g17/3g10/affffffafefffabffffffeffffffffefbfffffffffbffeffff",
  "beffafbfffbabffffafeffaebefffbg10/aabeg15/6g11/6fefffff2ff73f3ff2af6g14/2ff3fffffbff37",
  "fbfff2f6ffa2fffffbg10/abfffff2g10/ag14/efffff6ff2ff6ffaffeg14/6ff2fffffeffeffefffff6ff",
  "ffffff3g11/affag14/afbffffff2g11/bffeff6ffafbfffffffff3ff3ff0ff3ff8fb8ff8ffafffffcff8f",
  "f0g14/effeffffbfffffff"]

/-- Packed bitset 62 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask62 : Nat := sunMask% [
  "g15/df9g29/bg15/dfffffdfdg23/9g23/7g23/7g35/5ffffffff7g42/5g46/d5g29/dg137/bg101/5ffff",
  "fdfdfffff7fffffffff7f7g11/3g14/b5g61/9ffffffff3g17/7fffff7g11/bffbfffffdffffffff3g14/d",
  "g143/7ffbg20/7fffff7ffdg23/9g83/dg23/9g11/dffbg21/dg34/bg11/dffffffdg169/9ffffffffbg20",
  "/bffbff9ffdfffffdg32/9g35/7g39/7g59/7g17/7g29/7g53/5fffff7fdg32/1ff5ffffffff19g16/59g4",
  "1/bg28/bg17/bg18/bg10/bbg46/7g17/3ffbffffffff7g29/bg38/7g71/bg23/7g32/3ff3ff1ff3ffdfff",
  "ff9ffbfffffdg36/"]

/-- Packed bitset 63 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask63 : Nat := sunMask% [
  "fffcg13/dg29/efffffdfffff9fffdg17/dg13/ag29/dg17/dg11/ag17/efffffdfffffffffbg11/bfbfff",
  "bg11/5g52/dffefff7feg200/6g18/eg22/ag24/0f6fffffefffff7ffa2f6g17/7fffffdfffffffff4ffff",
  "fcfcg20/eeg40/2ff3ffbg11/7fffff6ff7fffffffff5fbfffdf5ffffffff7g11/eefffffeg118/e7g19/2",
  "fffff6ff9ffeg11/6fffff6ffcg23/9g18/bg10/eg14/eg11/bfffffeg23/bg20/dg11/effag15/dfffffd",
  "fbg11/bffffffff9g11/bffeffffffffcffafffcfafffffeg47/bg14/effbg14/bfffffaffdg38/eg32/dg",
  "11/7g17/bffbffdff9ff9g20/bg14/bg35/2ffaffbffdffdg11/bffffffffeffeg20/3g38/eg11/efffffe",
  "g23/eg63/1fffffffcffffffffbg17/7ff7g15/9fffff3g10/59g17/bg10/bffffffbg34/bg11/bffffffb",
  "fffffbg23/bg17/6g19/ag11/7g14/3ff7g15/6f6g20/ag32/efffff6ff6ff6ffeg17/6ff6fffffefffffe",
  "fffffeg20/eg17/bffffffff2g11/bffeff7ffag11/7ff7ff2ff7ff8ffffffffafffffcg36/"]

/-- Packed bitset 64 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask64 : Nat := sunMask% [
  "g11/bfffffdg29/afffff9fffff9fffdg17/dg13/ag29/cg11/efff7g13/eg17/efffffdg95/efffffeg20",
  "0/eg41/ag24/2f6fffffcfffff7ffa2f6g17/6g15/6g28/eeg31/dffffffff2ff6fffefeffffffff3ffaff",
  "6g18/df4ffffffff7dg10/eefeg143/7fffff6g17/6fffff2g11/bg53/efffffeffffffffbffffffffeg20",
  "/effbg11/effffffffdg11/effag21/dfbg21/7g10/3ffeffffffffdffbfffcfafffffeg155/3fffffdfff",
  "fffffbff7g17/bffbff3ffdff9g35/bg35/effag20/effffffffeffeg59/eg11/efffffefff6g29/7g29/e",
  "g23/1fffffffcg26/7ff7ffffffffeffffff1fffffbg10/5dg35/bg34/bg47/bbg37/efffffffffef6g14/",
  "2ff3g15/efeg20/abg31/efffff6fffff6fffffeg23/efffffefffff6g23/ag23/2g14/eff7g14/7ff7ff2",
  "ff3ffeffffffffafffffeg36/"]

/-- Packed bitset 65 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask65 : Nat := sunMask% [
  "g17/9g11/bg17/eg27/cfeg17/eg29/9g11/ag16/eaff6fffffcfffffcfeefffff5ffcfe4ff5g43/eg46/7",
  "eefffffffff7eg17/eeg136/afffffeg27/efefffafffffbg29/bfbfffffbg16/4feffffefffffe7ffa2f6",
  "g22/bfffffffffa4afffffffffbdbg15/eeeg30/8fffff3ff2ff2fffffeffffffff7fffff6g11/bfbbffff",
  "f4fffff7ff7g11/effeg143/3fffff2fffffeg11/6ffffffffcffffffffbffffffff81ffffbg44/affffff",
  "ffbffffffffeg28/bffffffeffffffff9fbfffffffffefbaffffbg16/dg13/bg20/bffeffffffffcffffff",
  "cfafffffefffff2g155/9ffffffffbg20/bffbfffffdfffffeg32/bg34/e2ffaffbffeffeg11/bffffffff",
  "efffff4g11/aff2ff3g11/bffbffffeg18/eg11/efffffefffffeg10/eg16/7g11/7eeg16/eg30/effffff",
  "ffbg23/bg11/bbg10/effeg46/bg27/bg11/bfffffbfbg11/bg17/bg30/efffffeg26/3g11/3ffbfff6f6f",
  "fa6g16/ag32/efffff6ff2ff6ffeg17/6g11/effefffff6ffffffffbg11/affag23/eg11/bffeff6ffeg11",
  "/3ff3ff2fffff8fffff8ffafffffcfffff3g17/effffbfffffff"]

/-- Packed bitset 66 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask66 : Nat := sunMask% [
  "d153fffffffff153f3f042208fcaa8814a22f6ff28824360ff422faccebfffffff004220f4c76455577fff",
  "ffffd4f6642fcf218ffaf9d55fffffffff00fff100cf20084f20804f22c0ff2c024f640f4fafe8cfbff36f",
  "664f4fe424cf20555f7fffffff104f2000fff38ffff89151ffffffff40cffac44f6e88c8af8f402a80f02a",
  "66447f0f642fa8ccbff6f2aa226f3a00f02ag12/98c8ba00cfff8ff8faf35g10/25ff0f24f30ff4f31f7ff",
  "77ffff78f24f70ff4f3ffecffff36fb3f64f76f2cf30f75f7ffffffff34f30facfb9fffff89d5fffffffff",
  "24f1f0044f20ffffff8641228ff12836636a6f672fadcfbff7f3338c4f200fc52075557g13/04cf218ffdf",
  "89551ffffffff4544f405402f8cc8a884402284f0681f5f71ff513ffccebff66faa06402015d135dddffff",
  "fffff3f6020ffffff8fffff9d51ffffffff0440f08454208f5422a7622284f1284644ef0ff02facccbfff7",
  "322045025f5d13155557fffffff15d13104cf61fffcfcg108/91f1g14/10e1a000f136a3e322ffffff23ef",
  "620fe92fa8edbff6ef66ffffff11f13b77f77fffffff10e520a8ffa98ffdf8b9dbffffffff2040f02041f0",
  "2040f0a040f2a2f3fa2240ff2f40fffffffff272f22f58ff20c0ff7d55ffffffff3f51f120eff1affffaf7",
  "77ffffffff80cff100ff6000f420804c2280f469224c600ff42fb8ccbff2f6664f442000c42g13/1054200",
  "2cf25cffcf8b37g10/26ff222fff2aaffaaa2ff22e2ff6a226f6f2f6fffabefbff6ef6722ff3222ef2ff77",
  "f7fffffff7f6fa322ef23fffffab3f3fffffffff0c0f001c0200ff120ffffff80f0286ae362ffc8afa8ccb",
  "ff2e22200c82000d020ddfdffffffff3fc0f120cf218ffff8f55g10/24ff4f04ff4f04f2cff4f26f1ff3df",
  "26f67ff5f3ffaeffff26f36fffffff2ef26f55f7ffffffff9dfbfffff35fffffc9755ffffffff1644f00f4",
  "c68064f709654f286f66c064c600fc46fafcdfff6e66286c4f006f56457557ffffffff7446046cf718ffef",
  "8ff51ffffffff0f42f8abeaaf01502080602f82f02f0240610f416fe8ccbff262228ac8a851d13555d57ff",
  "fffff32622ac8efa99ff9f9fbfbfffffffffcdefff8f8afffc8affffaaffaffaffad8ffffc8fff8cefffae",
  "aaff8c8affcf8affdddfffffffff8c8aff8dfaffff9ff9fddffffffff8adcfac9dcefaaffeaffffffaafff",
  "a8fdeea8fdcefb9ddfffafefa88dceaccdeeefdg16/a8ffeb8ffcfaf773ffffffff2f63fa766326276322e",
  "76322a6f32effffff2f6bffaeefbff66766f6632ff6e322g12/3e632fbeefabaffbfaf3fbffffffff555cf",
  "f10782f545d7f985a2fd0ff2f52586fbffaffb8dfbffafaaf1058ff91f82ff55d7fffffff50d92f1aff2fd",
  "fffff"]

/-- Packed bitset 67 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask67 : Nat := sunMask% [
  "9153fffffffff153f3f042208fcaa8814222f2ff28024360ff422fa8cebfffffff004220f4c76455577fff",
  "ffff54f6642fcf218ffaf9d55fffffffff00fff1004f20004f20804f2280ff2c024f640f4f2fa8cfbff36f",
  "664f4f6420cf20555f7fffffff104f2000fff38ffff89151ffffffff004ffa444f6e88c8af8f402a80f02a",
  "66447f0f602fa8ccbff2f22a226f3a00f02ag12/98c8ba00cfff8ff8faf35g10/25ff0f24f30ff4f31f7ff",
  "77ffff38f24f70ff4f3ffecffff36f33f64f76f2cf30f75f7ffffffff34f30facfb9fffff8955fffffffff",
  "24f1f0044f20ffffff8641228ff1283663622f632fadcfbff77333044f200fc12075557g13/04cf218ff9f",
  "89551ffffffff4544f405402f8cc8a884402284f0281f5f71ff513ffccebff66f2206402015d135dddffff",
  "fffff3f6020ffffff8fffff9551ffffffff0440f00450200f5022a7622284f12846446f0ff02facccbfff7",
  "322045025f5d13155557fffffff15513104cf61fffcfcg108/91f1g14/10e12000f136a3e322ffffff23ef",
  "620fe12fa8edbff6ef66ffffff11f13377f77fffffff10e120a8ffa98ff9f8b9dbffffffff2040f02041f0",
  "2040f0a040f2a2f3fa2240ff2f40fffffffff272f22f50ff20c0ff7555ffffffff3f51f120eff1affffaf7",
  "77ffffffff004ff100ff2000f42080442280f4292244600ff42fb8ccbff2f6660f442000c42g13/1054200",
  "2cf258ffcf8b37g10/26ff222fff2aaffaaa2ff22a2ff2a226f6f2f6fffabefbff66f6722ff3222ef2f777",
  "f7fffffff3f6f2322ef23fffffab3f3fffffffff0c0f001c0200ff120ffffff80f02822e362ffc8afa8ccb",
  "ff2e22200c02000d020ddfdffffffff3fc0f120cf218ffff8f15g10/24ff4f04ff4f04f24ff4f26f1ff3df",
  "26f67ff5f3ffaefbff26f36fffffff2ef26f55f7ffffffff9dfbfffff35fffffc9755ffffffff1644f00f4",
  "460064f709654f286f66c0644600f446fafcdfff666620644f006f56457557ffffffff7446006cf718ffef",
  "8ff51ffffffff0f42f0abeaaf01502080602f82f02f0240610f412fa8ccbff262228ac8a811d13555557ff",
  "fffff32622288efa99ff9f9fbfbfffffffffcdefff8f8afffc8affffaaffaffaffad8ffffc8fff8cefffae",
  "aaff8c8aff8f8affdddfffffffff8c8aff8dfaffff9ff9fddffffffff8adcfa89dcefaaffeaffffffaafff",
  "a8fdeea8fdcefb9ddfffafefa88dceaccdeeefdg16/a8ffeb8ffcfab773ffffffff2f63f2366326276322a",
  "76322a6f32effffff2f63ffaeefbff66766f6632ff6e322g12/36632fbeefabaffbfaf3fbffffffff555cf",
  "f10782f545d7f905a2f90ff2f12586f3f7affb8dfbffafaaf1058ff11f82ff55d7fffffff10592f12ff2fd",
  "fffff"]

/-- Packed bitset 68 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask68 : Nat := sunMask% [
  "g13/dfffffffff7dfdfffdd6ef7ffffffffd7f5ffcffffdfeg11/7fffccfff7f5g15/7feg21/4ffff77fff",
  "f74fffffdffff7g11/dffffffeg10/75g10/d7g17/4g30/7fffffdddg15/7f5fffff5fffdddfff7f7g27/d",
  "fdfff7g23/e7ffff6ffffff6g16/7dfffffcg10/77fffffdffffecffff7g17/eeg22/dg16/eeddffffffef",
  "ffffffffefffeddg10/ddg11/ddg15/ceffdg18/4fe4ff7ff7ffdfccefcfe4ffdff4efffdff5ffdfffffdf",
  "ffffefffdffdffdfddffffdfffffffff7ff4e5g25/e6g11/7fffff6ffffeffeg21/7g17/7g16/eeg140/74",
  "ff5ffefeff7ffffff7ffff7fffdffeffdg14/dffdfffff7ffffffff7ffff5effffdg18/edf4f7fff7f765f",
  "6ffe7f6f7f7f7fff7f5fffff4g17/dfffdfdff7dg10/7ff5f565g23/dffff77g11/ddffff5f5ffffdffdff",
  "ffffffddfff7f7fffffdg23/5fd7g25/6fffffffffeeffffeffffffeg12/efffeffffffeffff7g13/7ffff",
  "fffff7fffff6eg34/dfffefffffffdcffeg26/dffffdffffffdg17/cg130/dff7f7ffffffcfffffdffff7f",
  "ff7ffdffdf5fff5ffeffdfffff7fffff5ffcffdfdfff5g11/5f5cffffdg21/6g11/eeffee6fffefeefffff",
  "f7fff7fffffffff7fff7g13/7f7fffffffffef6effeg37/dg22/ddffffdg11/ddfffffdffffddg11/dg29/",
  "dfffffffffeffeffffffffeg13/cg16/ddg27/eg22/6f6fff76fff7676fffefeffff6ffefffffffffeg22/",
  "eeg16/efffffeeg24/eff7fffff7f7g13/eg22/eg11/eg14/7fffeg13/"]

/-- Packed bitset 69 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask69 : Nat := sunMask% [
  "g568/eg11/eg21/eg82/effeg56/eeg141/eg29/eg41/eg252/eg11/eg12/eg85/effffffffeffeg56/eg1",
  "42/eg29/eg17/eg23/eg39/eg65/eg172/eg75/eg17/effeg32/eg17/efffffeeg117/"]

/-- Packed bitset 70 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask70 : Nat := sunMask% [
  "g24/dfdg23/dg18/7ffffdfff7f5g15/7g23/cffff77ffff7cfffffdg23/eg10/75g10/d7g17/6g37/ddg1",
  "7/dfffff7ffffddfffff7g29/dg245/7ff7fffffdfddffdffdffdffdffffdffdffdfffffdfffffffffdffd",
  "ffdfddffffdfffffffff7ffdf7g251/7ffffffefeg21/eg35/7fffffeg26/7f7g12/eg14/dfffff5g17/df",
  "ffffdff7g11/7ff5f7eg43/dffffffdffffdffdffffffffddg11/dg23/5g38/efffffeg23/eg11/7g13/7g",
  "15/6g35/dg11/dfffeg31/dg167/eg29/eg17/eg22/7eg26/7g16/efffffffeg10/7g13/7g27/6eg63/ddf",
  "fffdg18/dffffdg12/dg83/dg56/7ffff7ffefffffeg17/eg47/eg49/eg49/7fffeg13/"]

/-- Packed bitset 71 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask71 : Nat := sunMask% [
  "g23/7g31/dg13/7ffffdfff7g17/7g58/dg17/7g11/dg57/dg17/dfffff5fffdfdfff7f7g27/dfdg242/6f",
  "f5ff7ff7ffdfecefdffdffdff4efffdffdffdfffffdfffffefffffffffdfddg14/7ff6eg26/eg12/7fffff",
  "effffeffeg21/7g34/eg141/74fffffefeg18/dffeffdg14/dffdfffff7ffffffff7fffffeg26/dg14/eg2",
  "0/dg17/dfffffdfffdg13/dffedg23/dffff7g12/ddffff5ffffffdg11/dffff7f7fffffdg23/5ff7g35/e",
  "effffeffffffeg12/efffeg11/7g29/6eg34/dfffefffffffdcffeg31/dg24/eg133/7g23/7g11/7g11/7f",
  "ffff7g11/7g11/7g29/7g15/eeffffeg13/7fffffffff7fff7g13/7f7fffffffffef7fffeg61/dg23/dfff",
  "ffdg11/dg29/dg12/eg22/cg17/dg50/6ffffffeffff67efffefeffff6ffefffffffffeg40/efffffeg34/",
  "7f7g13/eg49/7fffeg13/"]

/-- Packed bitset 72 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask72 : Nat := sunMask% [
  "g132/eg29/eg211/eg519/efeg21/eg283/eg121/eg11/eg199/eg29/eg17/eg63/efffeg61/eg269/eg10",
  "7/eg53/eg13/"]

/-- Packed bitset 73 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask73 : Nat := sunMask% [
  "g21/effffffffefffffffffeg10/6ffeffeg17/7ff5ff7g14/6fffffcffeg19/55ffff6ffffffcfeffecff",
  "ffcffffff7fffffeg11/4f6ff4ffeff4ff7fffffffff5ffff76fffffcffffcg30/efcfefffffffffddffff",
  "76ffefdcg14/7ff7g20/6fcfffeffcg236/7fddffffffffdfffffdg14/5ffffdfffffffffdffdff5fd5f7d",
  "fdfffffffff7ffdg250/eff7ffffffefeffeg12/7fffffeg20/7ff7g11/7ffffeefffffeffffeg122/dffd",
  "fffff6ffffffffdffffffcfdffdffdfff5ffffdcg11/4f5ffd4g17/4f6ffdffffffdfdg23/6g24/7fffffe",
  "g11/6ffff77fefffff7g13/ef7fffeg43/cfffeg11/eg13/cfffffdg23/efffefcg127/6fff7f4g11/dfff",
  "efffffffdfff7fffefefdfffffffffefefff7fffffff5g13/ef6fcg23/effcfffeg14/dffefffffffddg17",
  "/effefcdffffddg14/efeeg25/dffffffdg29/dffffdg12/dfffffdffffdg12/dg11/dg16/dffeffdcg35/",
  "dg11/cfffffefeg22/effffffeg14/6ffe7ffff7ffffffefefeffffffeffffff7fffffeg19/eff6g12/7ff",
  "fefffffeffffffeg18/5f7dffffffffdfffffffffefffdffffffeg14/dffdffdffdffff7fffffffff5ffde",
  "fffffefdfffff"]

/-- Packed bitset 74 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask74 : Nat := sunMask% [
  "g54/effeg17/7ff7g17/6fffffcffeg19/75ffff6ffffffcffffecffffeffffff7fffffeg11/4f6fffffef",
  "f4ff7fffffffff5ffff76fffffcffffcg34/efffffffffddfffff7ffffdcg40/cffffffdg236/7g11/dfff",
  "ffdg19/dfffffffffdffdffdfd5ffffdfffffffff7ffdg253/7ffffffefeffeg12/7fffffeg20/7g14/7ff",
  "fffefffffeffffeg131/7ffffffffdg11/dffdffffffffdg38/6ffdffffffffdg23/6g30/eg11/6g13/7g1",
  "3/efffffeg43/dfffeg11/eg19/dg29/dg127/eg17/dg11/dg11/dg11/eg11/dg17/cg30/eg25/dg29/dg1",
  "5/efeg33/dg29/dffffdg12/dfffffdffffdg12/dg11/dg23/dg35/dg11/dfffffefeg22/eg25/7ffff7g1",
  "0/effffffeg35/6g12/7fffffffffeg25/5ffdffffffffdfffffffffefffdg24/dffdg17/5ffdefffffffd",
  "fffff"]

/-- Packed bitset 75 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask75 : Nat := sunMask% [
  "g40/eg13/eg23/5g23/eg41/cg17/eg22/dg24/cffffdg54/eg17/7g287/dg29/dfffff5g17/7g256/7g24",
  "/7g29/7g23/effffeg131/6g17/dg65/dg23/6g24/7fffffeg17/7g71/cg15/eg19/dg29/cg131/7g53/7g",
  "130/eg197/eg22/eg25/7ffff7g10/effffffeg35/6g12/7fffffffffeffffffeg40/eg53/eg13/"]

/-- Packed bitset 76 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask76 : Nat := sunMask% [
  "g51/6ffeg20/7ff7ff7g14/6fffffeffeg19/dg12/cffffefffffcg12/eg11/dffffdffeffcff7g15/efff",
  "ffcffffcg32/cg11/ddfffff7ffffdg18/7g22/effffffcg239/dffffffffdfffffdg14/5ffffdffffffff",
  "fdfffffdff5f7ffdfffffffff7g256/7g11/eg12/7g26/7ff7g17/efffffeffffeg131/7ffffffffdg23/d",
  "g14/7g26/dffffffffdg23/6g30/eg16/7g22/efffffeg43/cfffeg11/eg13/dfffffdg29/cg131/7g25/d",
  "g51/7fdg26/cg18/dffefffffffddg22/ddffffdg15/efeeg32/dg29/dffffdg18/dffffdg24/dg19/efff",
  "dg53/efeg22/eg24/e7ffff7ffffffefefeffffffeg12/eg22/6g12/7fffffffffeg28/dg18/eg34/dg18/",
  "eg13/"]

/-- Packed bitset 77 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask77 : Nat := sunMask% [
  "g30/eg23/eg23/7g23/eg22/dg12/cfffffcg17/eg11/dg10/dg12/5g11/cffffdg34/eg319/dfffffdg29",
  "/dfffffdg17/7g256/7ffffffeffffeg42/7g11/7g11/effffeg125/dfffff6g23/dg47/7g11/dg23/6g30",
  "/eg39/efffffeg43/cg15/eg19/dg27/efcg131/7g184/eg220/eg25/7ffff7g10/effffffeg35/eg12/7f",
  "ffffffffeffffffeg40/eg53/eg13/"]

/-- Packed bitset 78 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask78 : Nat := sunMask% [
  "dg12/dfffffffffecffffcddfffffffffdffdffdfffeffeddeffffffffcdfffcfddfeeffdfffffffffdfff",
  "eeeg12/7g11/7fff5f7fff7ff6fe4g10/ecffdffdff4fffffcffff77ff7fffff4f7cfe4ff5g11/5ff7f7g1",
  "0/d7f5ffffffff4g11/cfecefffcffeffffffffddfffff5ffeddcfff7f6eeffffffc7f5eeg12/ddfcfef7g",
  "130/6ff7ff77ffefffffffefffffefffefffffff6fe7ffffeffff7f7ffeg11/7777g14/67g22/6ff5ff77f",
  "7ffcfececddfffecffcecffdffdff55fffdcffff76feecffdfcddd5fffddfffffffff7f66eeg25/5fff6f7",
  "fff6ff7fe6ffeffefdffeeffdg17/7ff7fdfff7f5dff7f55g16/5g119/7f7g14/77f7f747fff6effffeg12",
  "/4ffdffedfdfffffffeffffffd5f5ff77g10/5fe5f7eg23/75fff4f7ffff677ff5edfffeefffffffdfff6g",
  "12/77fff6fffffe5cfff7d5fffffffff7f5ff765g11/7f7ffffffffc5ffff77fff75ffff5dddfffedfcfff",
  "fdffddff5fffdccfff7f6f6cff5fee7eg16/d54f6f7g11/7g11/7ffff77fff6efffeeffffffefffeefffff",
  "f6f6fffeffffff7efe76ffff6fffffff77g11/6fe767g27/dffffefdfffecffffffddffecffffffffcg15/",
  "ddfffcdddffdfdg12/cg16/7g11/7fff4f7fff6ffefedffcffefdfffdg14/efffffeg10/7efe6ff7g10/dd",
  "g16/7f5fffffffff7f7fffffffef7fff6fffffefffeeefffdfffff4fffffdfff7f7e7fff5f6fff5e6fff5g",
  "11/4e6g15/7ffffffff4ff7fcffffffdffdfdfdefffcffcffffddfddf57fffdddffff7ef6cffdfcd5f5f57",
  "5d5ffffffff7f66fecdg54/ddfffffdffffdg12/dfffffdffffddg10/ddg17/dffffffffcffdfeffffefef",
  "ffeeffffffeffffefffffffffdfffdfdffffffffcdfdffcddeeefdg16/edg11/7g10/6ffffe77ffe66f6fe",
  "6efefffffffeeffffffff6fffeg19/efe7g14/6g27/dffdffffffff5f7dffdfffffffffefffddg10/dffff",
  "ffeefdffdffdffdg14/7fffef5g11/"]

/-- Packed bitset 79 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask79 : Nat := sunMask% [
  "g13/dg41/dg15/dffdfffffdg68/dg23/7fffff5fffffdg57/dg23/5fffdfdfff7f7g27/dfdg162/efffff",
  "ffffefffffeg63/6ff5ff7ff7ffdfecefffffffdffcedffffffffdg11/efefffffffdfddg14/7ff6eg39/7",
  "fffffefffffffeg21/7g11/dfffff5g153/7ffff74fffffeg17/6ffdffedfdg14/dffdg14/7ff5f7eg24/d",
  "g16/eg17/eg30/dg16/edg23/dffff7g18/dg18/dffff7f7fffffdg21/df5g38/eg23/efefffeffffff7ff",
  "ff7g12/77g15/6g35/dfffeffffffffdffeg31/dg158/7g35/7g11/7fffff7f7fffffffff7g11/7f7g24/e",
  "ff7g16/eg18/7g13/7g13/7f7g11/7ffeg62/dg17/dfffffdfffffdg11/dg29/dffffffffefffeg22/dg14",
  "/dffdffcfdeg20/eg23/eg11/6f6fffefefffffffefffffffffefffeg19/eg57/5f7g13/eg23/efdfffffd",
  "g17/7fffeg13/"]

/-- Packed bitset 80 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask80 : Nat := sunMask% [
  "g23/eg30/eg22/eg18/eg28/5g23/cffffffffeg20/4ffefe4ff7g14/7g15/5g28/cg18/7ffffdg18/5eeg",
  "17/eg132/eg35/efeg15/eg53/7g17/dfffffdffdg11/5g14/dffdffdfd5ffffdfffffffff7g236/7g19/7",
  "g11/eg12/6fffffeg20/7ff7g17/eg142/7ffffffffdg23/dg12/5feg59/6g24/efffffeg11/effff7g22/",
  "eg63/eg15/dfffffdfdg144/dg19/eg11/eg15/dg23/dfefffdg12/eeg24/cffffcg18/dg11/dg17/cffff",
  "cdffffdg17/eeg62/dg17/dfffffdg35/dg13/eg33/dg17/dfffffefeg47/e7ffff7ffffffefeffffffffe",
  "ffffffff6fffeg21/e7g42/dg53/dfffffdffdg14/7fffef7g11/"]

/-- Packed bitset 81 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask81 : Nat := sunMask% [
  "g13/dg37/efffdg10/ddfffdffffeg17/eg26/7fff7g23/dffffffff6fffffcfffff7ffffffff5ffcfe5ff",
  "5g16/7g22/6g19/eg18/5fffddffff7f7ffffffffdff5eg16/dg134/7fffff7fffeg13/eg11/6fefffffef",
  "ffffffffeg11/777g39/7fffff7g32/5fffffffff7ffffdffdfddfd5g14/7ff7g31/7fffff7ffffffffeg2",
  "9/7ff7fffff7ffdff7ff5g153/7ffff7g24/4ffdffeg17/dff5fff7g16/eg23/77fff7g12/efffffeg11/6",
  "g17/6fffffffdfff7fdfffffffff7f5ff767g22/edffff7ffff7g12/edg17/dcffff7f7f7cff5ffffeg22/",
  "7g23/7g34/ef6fffeffffff7fff7effff7fffffff77g11/6ff7eg33/eg14/dfffdffffffffeg21/dfdg17/",
  "eg28/7fff7fffff7ffffffffeffffdfffdg14/eg17/efe7ff7g10/ddg66/7g11/7fffff7fffff7effff7g1",
  "1/7eg25/eg23/eg29/eg29/eg62/dg17/dfffffdfffffdg11/dg26/eg23/eg14/dfffdg10/cdfdffffdeg2",
  "0/eg23/efffffffffefffffffefeg17/6fffeg21/e7g14/6g71/dg33/7fffeg13/"]

/-- Packed bitset 82 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask82 : Nat := sunMask% [
  "g24/dffffdg27/eg16/dfffffdg44/7fffff7fffffdg11/dg35/5g57/dg16/ddfffff7ffffddfffff7g29/",
  "dg248/7fffffdffdffdfffffdffdg16/dfffffffffdffdffdfd5ffffdfffffffff7g256/7efffffeg17/6f",
  "ffffeg20/7g14/7fffffeg151/dffffffcffffdffdfff5ffffdcg11/5g23/4g38/eg23/efffffeg11/6g13",
  "/7g15/7g47/dfffeg25/dfffffdg188/dfffff5fffffdfffff7fffff5fffff5f7fff5g11/5f7g41/dfffff",
  "ffffeg37/dg15/eg65/dg17/dfffffdg17/dg83/dffffdeg44/efffff7ffff7efefffefeg17/efffeg22/7",
  "g42/dg11/dg15/efffdg21/dfffffdg17/7fffeg13/"]

/-- Packed bitset 83 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask83 : Nat := sunMask% [
  "g14/7ffffffffddfcffdffeg17/cg17/6fffffcffd7f5g17/effffffffdg17/75ffff5efffffcfffefcg15",
  "/efeg10/74g10/5g12/5ffff7ffffffcffffdg26/dg29/dg65/7ff7fffff5ffdffdg14/dfffffefffffdff",
  "fff7fffff4fffffcfffff7g14/7ffdffdfffffdg23/dffffffffdg35/dg11/dg17/dffdg24/7fffffdfdff",
  "ddfdfffdg13/dfffffdfffffffffdfffffdfdfffffdfffffffff7g256/7ffffffefeg21/eg35/7g11/eg13",
  "0/7fffff5ffffffffdg11/dg11/dg11/7g26/7ffdffffffffdg23/7efffffefffeg19/eg10/76g13/7g13/",
  "eg31/dfffffcg11/cfffeg11/efeg11/efffffcg27/efcg127/efffffffffefeg27/eg13/efffeg25/eg23",
  "/7g14/dffefefffffefffffffffefefffffffff7ff7ffeffffffff5g16/efffffedg32/dg23/dfffffdg23",
  "/dg71/dg11/dg11/dg31/eg25/7ffff7g10/eg55/7fffffffffeg25/5fffffdfdfffffffefdfffefffdg27",
  "/dg17/5fffefffffefdfffff"]

/-- Packed bitset 84 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask84 : Nat := sunMask% [
  "g132/efffffeg23/eg211/eg23/eg495/efeg21/eg293/efffffeg23/eg93/eg189/efffffffffefeg27/e",
  "g17/eg67/efffffffefffffffffeg43/eg377/eg53/eg13/"]

/-- Packed bitset 85 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask85 : Nat := sunMask% [
  "g24/dg53/7g46/75ffff7ffffffcfffffcg17/eg11/4g10/5g12/5g11/cffffdg26/dg104/7g44/efffffe",
  "g159/7fffffdfffffdfffffdg13/dfffffdg15/dfdfffffdfffffffff7g256/7ffffffeg59/7g11/eg136/",
  "7g20/dg11/dg41/dffffffffdg23/7g30/eg11/6g13/7g13/eg37/cg11/cg15/eg13/efffffdg27/efcg12",
  "7/eg53/eg29/eg49/eg11/eg41/efffffeg33/dg23/dfffffdg23/dg127/eg25/7ffff7g10/eg55/7fffff",
  "ffffeg25/5fffffdfdfffffffefffffefffdg27/dg17/5fffefffffffdfffff"]

/-- Packed bitset 86 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask86 : Nat := sunMask% [
  "g14/7fffffffffdfdg23/dg17/7fffffdfff7f5g44/75ffff7efffffcg21/efeg11/4g10/5g56/dg29/dg6",
  "8/7fffff7g26/eg17/efffffeg159/7fffffdfdfffdfffffdg13/dfffffdfffffffffdfffffdfdfffffdff",
  "fffffff7g256/7ffffffefeg21/eg35/7g157/dg11/dg11/dg11/7g63/eg29/eg11/6g13/7g51/dg11/dff",
  "feg11/eg19/dg157/efffffffffefeg27/eg13/eg29/eg49/efffffffffefeg24/dg16/eg63/dfffffdg23",
  "/dg83/dg11/dg57/7ffff7g66/7g35/7g21/eg49/7fffeg13/"]

/-- Packed bitset 87 in the quad geo1r02neg x certificate. -/
noncomputable def certificateQuadGeo1R02NegXMask87 : Nat := sunMask% [
  "g78/7g46/77ffff7efffffeg23/eg11/6g10/7g206/efffffeg159/7g71/7g256/7ffffffeg23/eg35/7g2",
  "56/7ffffffeg23/eg11/6g13/7g13/eg37/eg15/eg11/efeg45/eg129/efffffffffeg29/eg13/eg79/eg1",
  "1/eg41/efffffeg215/eg25/7ffff7g10/eg55/7fffffffffeg41/efffffeg49/7fffeg13/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R02NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R02NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R02NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R02NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R02NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R02NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R02NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R02NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R02NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R02NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R02NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R02NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R02NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R02NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R02NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R02NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R02NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R02NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R02NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R02NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R02NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R02NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R02NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo1R02NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo1R02NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo1R02NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo1R02NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo1R02NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo1R02NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo1R02NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo1R02NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo1R02NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo1R02NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo1R02NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo1R02NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo1R02NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo1R02NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo1R02NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo1R02NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo1R02NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo1R02NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo1R02NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo1R02NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo1R02NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo1R02NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo1R02NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo1R02NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo1R02NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo1R02NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo1R02NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo1R02NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo1R02NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo1R02NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo1R02NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo1R02NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo1R02NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo1R02NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo1R02NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo1R02NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo1R02NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo1R02NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo1R02NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo1R02NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo1R02NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo1R02NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo1R02NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo1R02NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo1R02NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo1R02NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo1R02NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo1R02NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo1R02NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo1R02NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo1R02NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo1R02NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo1R02NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo1R02NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo1R02NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo1R02NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo1R02NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo1R02NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo1R02NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo1R02NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo1R02NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo1R02NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo1R02NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo1R02NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo1R02NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [17097, 136490, 17162, 50279, 25400, 38766, 17202, 110612, 77905, 70, 33705, 33734, 33747,
    97337, 78899, 38869, 136954, 111234, 29739, 90625, 60855, 17344, 187351, 29778, 61153, 81674,
    17515, 285, 50857, 62776, 29842, 19472, 50838, 154599, 19568, 17235, 33857, 13814, 33266, 976,
    5845, 33588, 5837, 137023, 130794, 114810, 31657, 130947, 183323, 81810, 17463, 1265, 56053,
    86699, 55476, 127878, 97376, 139931, 51013, 51186, 39267, 49400, 25936, 137082, 31285, 6438,
    6480, 68685, 167842, 54379, 39854, 56072, 94698, 137001, 14429, 39869, 56111, 32608, 137068,
    26011, 95450, 137029, 6949, 34170, 21586, 85098, 130867, 92069, 80524, 6381, 46452, 31932,
    147778, 94662, 135055, 39223, 97927, 1715, 158718, 98624, 72434, 103789, 164743, 78967, 92512,
    7196, 87337, 8254, 122830, 137254, 56437, 92446, 31364, 26212, 35155, 47358, 121650, 51564,
    97882, 91654, 168845, 81483, 131203, 21758, 96319, 26170, 150353, 79281, 166381, 24008,
    137098, 26686, 7489, 85052, 72811, 177216, 63357, 98236, 163015, 17916, 87666, 135195, 105922,
    137219, 53613, 60090, 57212, 137557, 114712, 181724, 42218, 40901, 14913, 194301, 168564,
    91714, 57291, 90621, 101996, 111911, 68786, 194307, 91640, 137161, 7204, 115566, 32846, 40480,
    20530, 35134, 135843, 110647, 194324, 191744, 53341, 63028, 161140, 113959, 24309, 34997,
    72816, 113835, 122281, 144968, 128114, 135864, 155537, 131418, 109227, 119827, 87793, 60744,
    71624, 129868, 159021, 8532, 137497, 171697, 85139, 41854, 63983, 73374, 131444, 8593, 77411,
    137321, 137516, 64043, 93102, 73392, 63646, 27215, 148752, 36198, 125887, 127422, 51458,
    81706, 72993, 66493, 86821, 118125, 51910, 79526, 69343, 118206, 64267, 48038, 87725, 55027,
    63733, 9424, 137398, 73063, 52930, 35641, 98496, 137568, 136192, 137429, 35653, 105801, 77512,
    35665, 162782, 128320, 121263, 68868, 168894, 125472, 141837, 114829, 137185, 141547, 112174,
    40716, 35925, 63404, 139374, 41083, 67056, 36377, 137301, 109017, 109035, 70966, 137609,
    63501, 51365, 126036, 63600, 30045, 47950, 31122, 101870, 137344, 19017, 128162, 40870,
    103860, 18323, 68146, 20449, 27504, 73652, 154651, 135823, 14775, 35307, 144494, 150731,
    90155, 120060, 150600, 126008, 154299, 20363, 80042, 30356, 47987, 90696, 2279, 24819, 9784,
    194339, 194357, 69668, 137791, 194383, 137807, 21089, 137813, 159848, 21840, 194398, 119274,
    42528, 137843, 137871, 135617, 137919, 193521, 194407, 27778, 18375, 18394, 183879, 137980,
    185005, 99355, 194423, 146396, 178640, 138022, 138038, 169331, 194437, 99487, 194463, 169346,
    138075, 132307, 138080, 194479, 194485, 99599, 194510, 71790, 159124, 102761, 138102, 194519,
    118290, 53822, 138143, 194537, 183347, 24110, 184773, 183566, 194548, 138221, 64980, 177561,
    143886, 138240, 36657, 138256, 135413, 135903, 194573, 151425, 144766, 10653, 116625, 86861,
    88517, 138325, 169528, 36856, 126534, 194576, 127143, 138380, 55324, 144238, 93735, 132717,
    74242, 138406, 194604, 141080, 138426, 194609, 194639, 138470, 138481, 194653, 33101, 4612,
    83551, 169693, 11169, 138520, 86923, 138531, 123510, 141357, 138572, 28630, 194670, 162539,
    4681, 11331, 100001, 11421, 171345, 100103, 194675, 194701, 156596, 176323, 11568, 91114,
    194704, 194731, 194736, 138592, 115136, 155153, 138620, 121086, 180619, 152008, 194766,
    194773, 78577, 58532, 122460, 194787, 141106, 176402, 125159, 138643, 177079, 138671, 5070,
    37806, 94359, 194814]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [182445, 133290, 194830, 100266, 138745, 143098, 194839, 140206, 194859, 174253, 185633, 170039,
    138771, 160695, 194873, 107759, 194883, 138789, 164180, 194899, 194913, 188733, 167444,
    100496, 152337, 194932, 75607, 29097, 89437, 89441, 192254, 129258, 124920, 133651, 124406,
    104379, 29198, 85746, 5431, 81585, 23262, 138891, 194952, 177106, 194961, 85464, 133690,
    138921, 133696, 194981, 89573, 59024, 70197, 133742, 195001, 70235, 170374, 195019, 139004,
    45436, 110568, 139014, 143398, 12877, 143453, 195026, 186353, 195051, 143510, 119149, 16821,
    76141, 195059, 65555, 195083, 139088, 195099, 195112, 195133, 171564, 173434, 170482, 13117,
    29520, 13242, 65736, 139151, 139173, 139199, 29573, 173497, 181229, 139209, 84943, 195140,
    195159, 195169, 111211, 113705]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [24144, 134828, 45995, 5580, 23519, 140016, 50294, 5544, 33765, 76462, 50358, 86123, 5736,
    18761, 31273, 13554, 101201, 155348, 38816, 52508, 24173, 81767, 23956, 130526, 270, 60689,
    134782, 144164, 14062, 65891, 76441, 150029, 46264, 97350, 21945, 55761, 120922, 39707, 55900,
    19955, 24360, 19711, 134836, 351, 55992, 113751, 39820, 125780, 80506, 53209, 52905, 162233,
    46368, 87007, 90801, 29794, 19494, 122793, 24247, 85774, 85849, 13773, 72004, 55467, 131101,
    34383, 34496, 103770, 66024, 110309, 101368, 19060, 81937, 188904, 68811, 171976, 150546,
    101601, 40781, 14123, 130932, 17526, 19715, 1106, 38949, 54365, 46304, 1287, 7604, 73131,
    111582, 97972, 177285, 81210, 72723, 115300, 7462, 24451, 27046, 63068, 15165, 70789, 35903,
    15713, 77965, 96640, 141234, 8391, 72911, 140351, 105863, 60732, 72925, 118777, 114867,
    127737, 112236, 141879, 150756, 141248, 26820, 106028, 82436, 105567, 8794, 82566, 131576,
    14892, 68103, 98361, 101935, 171212, 174063, 155685, 4444, 4454, 195191, 88743, 93879, 93954,
    21337, 37374, 147013, 187913, 125740, 156911, 59099, 140564, 170500, 13193]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [3, 55714, 21534, 49165, 29812, 140326, 153582, 33920, 71955, 195209, 79164, 81890, 31047,
    70779, 61930, 143634, 26201, 144101, 131368, 35793, 41673, 41537, 141305, 91972, 189543,
    177782, 44926]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [49165, 13727, 25494, 38806, 147863, 21534, 31630, 25682, 145756, 71891, 39792, 63103, 140326,
    22490, 153582, 5704, 41537, 31528, 68518, 874, 70779, 155405, 76739, 79164, 31842, 122676,
    8409, 80975, 89595, 147468]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [55714, 38806, 147863, 21534, 33920, 71890, 39792, 29812, 130743, 140326, 171064, 153582, 13692,
    68518, 155405, 195209, 81890, 5704, 70779, 62897, 153255, 25230, 79164, 51570, 26201, 131368,
    35793, 122676, 34990, 15694, 82372, 25329, 66526, 141305, 189543, 60370, 91543]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [23499, 3, 49165, 22558, 25494, 31630, 25682, 119516, 6245, 31842, 145756, 41673]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [24144, 31247, 5580, 46011, 49165, 50358, 76462, 46234, 24173, 65886, 22306, 13773, 25555,
    134222, 17442, 38806, 130767, 315, 22111, 134782, 155348, 114681, 13934, 80205, 5704, 31678,
    59596, 25682, 183773, 139295, 134250, 31630, 54614, 24360, 72064, 34208, 122793, 153767,
    52905, 135020, 113751, 49470, 70733, 95288, 136988, 195230, 33919, 17526, 6117, 46367, 124692,
    145756, 185985, 29802, 25244, 159277, 19782, 134362, 34496, 103770, 50949, 24247, 65993,
    24451, 19490, 150046, 1174, 6051, 39121, 1199, 54065, 147873, 26149, 81210, 40606, 55553,
    56664, 121837, 121802, 7424, 67870, 120104, 106028, 73530, 8768, 155405, 73131, 135270, 40583,
    155588, 50586, 7383, 56638, 119636, 40204, 34902, 72424, 22475, 26234, 139321, 72838, 183795,
    63889, 8409, 195245, 36138, 2767, 195256, 41900, 40781, 135100, 77133, 119196, 41353, 41980,
    55012, 8847, 57217, 98453, 181008, 161585, 79044, 19060, 32739, 97972, 121618, 102114, 159451,
    98662, 34944, 34990, 66184, 63878, 141993, 94863, 9042, 139385, 15788, 72925, 9064, 139337,
    112236, 3106, 110816, 96286, 36117, 136183, 105727, 79464, 20878, 135587, 3178, 15359, 41384,
    69307, 120001, 82436, 27492, 15424, 131593, 155714, 15457, 68133, 120025, 161244, 63823,
    159572, 8912, 48092, 104038, 181647, 164948, 43646, 195191, 195275, 195291, 102912, 141377,
    133030, 179751, 4756, 37114, 37322, 94238, 143961, 195311, 83802, 182324, 11681, 53948,
    168721, 139642, 37775, 84021, 12006, 195315, 138762, 171385, 149087, 107711, 107718, 159310,
    165613, 136934, 118559, 16629, 170225, 141423, 181155, 110026, 50231, 113401, 141028, 139827,
    12966, 195336, 195352, 59382, 45787, 195369, 195389, 113721]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [134828, 23519, 50294, 38816, 5544, 140016, 52508, 31273, 18761, 86123, 81767, 13554, 76441,
    101201, 5736, 153582, 150029, 97350, 270, 5629, 140063, 21945, 33962, 55761, 55900, 71978,
    144164, 90801, 19711, 46268, 65891, 31528, 55992, 22490, 72155, 76706, 53303, 72004, 144084,
    34383, 125756, 103691, 39820, 162233, 63068, 161198, 71759, 18264, 63103, 1258, 70779, 1106,
    38949, 71707, 54365, 66024, 46304, 1287, 125393, 111582, 33454, 188906, 68811, 114741, 7858,
    15165, 99014, 60705, 8391, 140351, 118777, 103996, 120964, 131491, 14892, 101935, 174063,
    30379, 10725, 4444, 99775, 112839, 147013, 187913, 195396, 12810]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [17080, 23519, 13687, 13554, 29721, 153582, 49309, 5629, 76430, 195422, 52508, 180215, 31263,
    18747, 81199, 33962, 80679, 33771, 79164, 39820, 171669, 85775, 101409, 55714, 63103, 24521,
    125393, 131097, 34267, 72155, 90801, 76706, 76677, 52630, 140500, 157463, 46193, 71978, 76523,
    14148, 31691, 15522, 122145, 14403, 103837, 36183, 18264, 195426, 144084, 68779, 1258, 68701,
    70779, 46304, 51570, 97747, 195451, 18099, 187455, 35217, 21761, 8345, 60705, 15860, 14892,
    14899, 171131, 101971, 80730, 63795, 141766, 48062, 142389, 99775, 186942, 80916, 130058,
    89169, 16663, 179058, 38128, 139078, 45711]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [134828, 17080, 21534, 50294, 29721, 38816, 5544, 140016, 52508, 153582, 76441, 31263, 5736,
    54250, 150029, 180215, 55761, 34251, 144164, 97350, 46268, 33962, 81199, 31791, 125393,
    101409, 140063, 55714, 80679, 19955, 85775, 72155, 143618, 157463, 34383, 66024, 24521, 6281,
    53361, 14403, 19711, 76706, 53303, 36183, 145731, 46193, 68701, 70779, 22649, 1287, 15522,
    72196, 131097, 162233, 35864, 68811, 99014, 60705, 118777, 158381, 120964, 73778, 85082,
    68088, 195426, 101935, 98388, 14899, 69350, 171131, 106943, 10725, 4454, 186942, 89121, 89169,
    77701, 107680, 148879, 195396, 18564, 140469, 138816, 195467, 77757, 133888, 12810]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [23519, 13687, 5544, 76482, 13554, 29721, 38816, 53197, 76441, 18761, 71891, 86123, 76430,
    78097, 18747, 22558, 33771, 49309, 195422, 6245, 21937, 71978, 55761, 46264, 144084, 31528,
    76499, 55992, 39280, 39506, 85015, 175538, 65891, 77868, 72004, 50309, 130801, 22490, 54554,
    14403, 72155, 90801, 76522, 154935, 34383, 15522, 24521, 39820, 171669, 25274, 76706, 103837,
    52630, 71759, 18264, 68779, 63103, 31691, 1258, 1106, 46304, 122145, 21647, 131097, 98545,
    97746, 35143, 195451, 82008, 7858, 40008, 120954, 95775, 140351, 176841, 66387, 161198,
    173553, 36183, 57381, 51803, 120964, 131491, 79478, 195426, 131576, 14892, 127445, 171131,
    104016, 48062, 2999, 109640, 186942, 112839, 80916, 104951, 11861, 187913, 16663, 195473,
    195501, 108715]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [24144, 134828, 17080, 5580, 140016, 50294, 21534, 46011, 76462, 13554, 50358, 5544, 101201,
    52508, 38806, 24173, 13829, 5736, 38816, 55714, 80195, 135028, 76441, 144164, 68518, 60689,
    134782, 97350, 153582, 65891, 150029, 46268, 21945, 61242, 33962, 183773, 86532, 19955,
    130717, 140063, 173972, 195209, 141189, 143618, 77920, 31791, 122793, 46368, 19711, 53303,
    13773, 5704, 29802, 135010, 70733, 79164, 162233, 81890, 19490, 34383, 1174, 55467, 125393,
    131101, 134277, 1199, 70779, 155405, 66024, 125756, 6281, 147873, 114681, 32812, 14123, 38949,
    52905, 39792, 19060, 22475, 148015, 140277, 73225, 112211, 26763, 68103, 34442, 76739, 71707,
    54365, 1287, 51570, 81210, 76940, 7383, 121618, 55557, 102114, 26234, 20599, 122676, 52656,
    68811, 34990, 15165, 81984, 99014, 35903, 77964, 82372, 8409, 94863, 186696, 118777, 67468,
    127737, 66312, 92859, 140409, 141879, 56858, 141248, 51420, 36117, 105727, 8046, 157527,
    106028, 15359, 27239, 82436, 105567, 15386, 98363, 101935, 171212, 15428, 101639, 98453,
    195513, 10725, 4444, 4454, 195191, 28554, 141313, 146908, 177728, 80975, 94188, 94217, 140537,
    147013, 174574, 11924, 84021, 195531, 77701, 141402, 107680, 107711, 195396, 140469, 48950,
    195467, 195538, 50231, 183708, 29349, 195564, 117876, 108544]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [45995, 30, 23956, 13692, 61062, 22549, 270, 130526, 97573, 55761, 53016, 113751, 158180, 72005,
    68701, 80191, 24247, 171064, 87007, 19715, 46304, 25230, 26201, 72708, 30155, 31860, 166462,
    112236, 25329, 40781, 98388, 93879, 180666, 195579, 170500]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [333, 22549, 22306, 61062, 155348, 55761, 53016, 97477, 54250, 31263, 52548, 101409, 124692,
    24247, 171064, 72005, 80679, 81199, 68701, 113751, 24263, 40515, 113882, 69122, 41537, 65886,
    39121, 25230, 22044, 53361, 34277, 26201, 30155, 40204, 34902, 7424, 31860, 47011, 60705,
    63416, 57058, 141993, 9064, 112236, 9287, 41353, 98388, 14899, 180135, 57217, 94238, 195592,
    107718, 123950, 147514, 12966, 139884]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [45995, 30, 23958, 13692, 22570, 22549, 61062, 17341, 270, 97573, 97477, 53016, 72005, 144095,
    80679, 81199, 171064, 54250, 68701, 25230, 80191, 46511, 87007, 40515, 26201, 30155, 86068,
    31860, 113882, 112236, 25329, 40781, 101912, 98388, 180135, 57217, 195592, 195579, 170500,
    68461]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [333, 270, 155348, 31273, 55761, 14062, 101368, 145756, 171064, 158180, 39707, 39820, 72004,
    34496, 95288, 24247, 110309, 87007, 8391, 120964, 71759, 46304, 55992, 113751, 40515, 26201,
    86068, 40204, 7424, 24451, 27046, 150546, 141993, 112236, 53525, 66247, 161198, 30262, 20878,
    9287, 40781, 69307, 73517, 14892, 57217, 112839, 21337, 110417, 94380, 195315, 28905, 107718,
    195579, 170500, 13193]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [24144, 5580, 23519, 13554, 76462, 22558, 5544, 46234, 49165, 53197, 32602, 18761, 78097, 13687,
    13727, 76441, 134780, 13773, 154935, 38816, 130526, 77868, 13934, 86123, 90773, 50309, 71891,
    80205, 17442, 76522, 31678, 155348, 270, 22111, 46264, 25504, 31273, 65891, 55761, 54197,
    150029, 31630, 25682, 21945, 139295, 34383, 111473, 19955, 643, 140713, 135020, 61930, 6245,
    30790, 85015, 351, 55992, 80506, 122793, 39707, 39820, 6361, 72155, 33420, 103770, 6263,
    108882, 22490, 101368, 31528, 76499, 63103, 17526, 1106, 124688, 24247, 14148, 19715, 70729,
    39280, 21647, 145756, 90801, 125780, 144084, 34496, 6117, 46367, 131101, 39506, 155508,
    118861, 40572, 128396, 24451, 7858, 72004, 76842, 1258, 38949, 46304, 24521, 98545, 147873,
    40496, 134362, 85104, 76815, 131221, 97746, 35143, 18154, 8391, 103996, 102240, 51791, 166102,
    120964, 71759, 131576, 101955, 8912, 19490, 14170, 122145, 19056, 195608, 73131, 136590,
    147995, 56262, 50586, 178327, 119636, 121800, 72424, 18099, 25302, 72723, 81937, 187455, 7462,
    7105, 15679, 139321, 35903, 63878, 120954, 150546, 140761, 72911, 140351, 139385, 72925,
    112236, 176841, 66387, 53525, 161198, 173553, 140805, 55579, 53540, 64080, 79464, 20878,
    131491, 40781, 106028, 97234, 18264, 195426, 120001, 82566, 14892, 98361, 101935, 60109,
    85195, 41537, 92998, 66591, 49954, 161244, 170841, 40925, 67483, 110515, 155864, 2999, 135427,
    36702, 43646, 4276, 139520, 91485, 93977, 112786, 58225, 104951, 184169, 188782, 37220, 21337,
    143961, 11861, 187913, 16663, 195473, 136374, 100726, 107957, 140566, 195621, 38212, 113401,
    195642, 147468, 141017, 141028, 117694, 38436, 29437, 195336, 170500, 70583, 70599, 13389,
    108713, 195659, 195389, 195678]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 23499, 134828, 45987, 52508, 14062, 101201, 23956, 140016, 25494, 50294, 87007, 80236,
    49676, 90016, 741, 177285, 118777, 37374, 141135, 125740]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [76482, 46011, 33771, 25555, 38806, 50358, 24173, 101201, 22306, 29812, 23526, 14403, 49309,
    128362, 171065, 59596, 71978, 81181, 195422, 72064, 19790, 40220, 65886, 130801, 90016,
    136988, 103837, 40204, 68811, 63068, 139337, 2767, 36183, 5704, 39053, 49676, 25244, 171669,
    56122, 39534, 32739, 159451, 98662, 52630, 95775, 15788, 136183, 57381, 51795, 77133, 82436,
    127445, 48062, 61572, 109640, 195684, 16629, 195696, 38011, 195712, 160983, 195743]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [134828, 52508, 13829, 46011, 24173, 81767, 50358, 97350, 140016, 38806, 25494, 61242, 101201,
    22306, 52905, 128362, 114683, 71978, 103691, 55900, 130906, 87007, 185985, 65886, 5736, 54803,
    63068, 39053, 105204, 71707, 125756, 25244, 30763, 6283, 85849, 22509, 111582, 32739, 22475,
    52656, 68811, 15165, 99014, 118777, 36117, 136183, 30262, 77133, 82436, 10725, 4444, 195756,
    147013, 75385, 16629, 195696, 125740, 12810]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [3, 23499, 103369, 153176, 25148, 25494, 101201, 22306, 188762, 14403, 14367, 17724, 81181,
    128362, 80236, 171094, 141527, 13622, 78159, 90016, 741, 87007, 109769, 195774, 141135,
    195696, 195787, 38011]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [40, 17162, 5580, 21904, 46234, 23725, 153176, 13667, 33771, 103666, 38766, 233, 13906, 49309,
    33946, 18731, 55714, 33747, 85627, 80205, 17724, 180215, 157463, 79100, 46193, 59560, 31737,
    50838, 134222, 61153, 19568, 33855, 101520, 76667, 68779, 130794, 980, 31691, 1079, 5837,
    54073, 46607, 130851, 54579, 49336, 49365, 130947, 54614, 153757, 130717, 39331, 50977, 80687,
    81199, 70779, 18016, 72316, 14069, 195422, 19888, 76706, 131055, 24112, 34576, 70827, 22131,
    39565, 22633, 46367, 140696, 178427, 22163, 658, 39534, 131087, 65917, 68675, 56072, 19790,
    6194, 19797, 6381, 81510, 195799, 130867, 61306, 76739, 130880, 131110, 78132, 19739, 1106,
    66997, 155405, 46304, 874, 34406, 13937, 68693, 992, 20088, 141781, 131183, 7245, 195819,
    124196, 155588, 7373, 24429, 1621, 49542, 114695, 71724, 92808, 59740, 102016, 131203, 40480,
    145991, 131312, 87353, 119731, 145418, 40583, 103785, 164743, 119636, 195451, 119654, 27008,
    97780, 114829, 31377, 23648, 63184, 122879, 120070, 94863, 120096, 131418, 35381, 68962,
    162609, 131440, 102240, 61524, 20363, 20380, 131274, 155876, 99126, 8104, 73465, 118125,
    141916, 99149, 118243, 48092, 8929, 53643, 68786, 194306, 68724, 122863, 68748, 63161, 63343,
    63289, 131308, 19060, 87399, 46844, 130156, 131347, 90504, 121618, 35155, 56664, 26372,
    153858, 115531, 20598, 137185, 140500, 59926, 109082, 59965, 63416, 20286, 131692, 150576,
    145402, 115785, 32121, 41152, 27445, 73726, 50595, 62029, 73740, 20020, 1964, 162280, 53510,
    42151, 15291, 161165, 51795, 131791, 131472, 47930, 47950, 179492, 63704, 69299, 158317,
    131520, 8739, 73475, 98929, 40894, 14927, 162306, 8912, 77490, 155755, 56542, 111631, 131221,
    26580, 91534, 102114, 72424, 150381, 26682, 95550, 7918, 135137, 120954, 131674, 195835,
    61477, 77321, 111996, 56753, 110862, 121862, 113989, 68025, 41787, 41181, 40744, 155790,
    20825, 121359, 186727, 8686, 131807, 54964, 86821, 164801, 30356, 126100, 131542, 51860,
    51497, 131644, 130294, 109053, 26170, 131833, 47859, 63501, 67277, 73392, 2798, 131491, 77133,
    131558, 17690, 85210, 9632, 87843, 142092, 82641, 96392, 187479, 195842, 131894, 106087,
    131916, 131935, 195856, 61606, 142108, 55118, 157598, 131936, 195886, 149680, 131974, 64432,
    143833, 181782, 178209, 21059, 131999, 132015, 27558, 42440, 9813, 193085, 146215, 3330,
    60628, 57618, 195903, 121439, 132111, 132127, 181899, 195916, 88016, 195921, 64675, 132150,
    195950, 88128, 132198, 132220, 94965, 195953, 180375, 88188, 42788, 132261, 180403, 88212,
    159950, 125147, 43161, 169409, 195981, 122399, 132454, 195986, 132490, 21193, 196000, 196030,
    189064, 132533, 57923, 196040, 36680, 144766, 177579, 132620, 180523, 48419, 95027, 106893,
    112625, 132631, 179617, 33458, 132697, 132748, 132762, 91404, 132777, 132789, 172475, 179687,
    91050, 132854, 132890, 116955, 196053, 33101, 132924, 146797, 11032, 28495, 169653, 175101,
    151831, 133038, 4745, 133049, 142740, 189166, 172658, 100124, 133075, 196072, 74888, 128985,
    156583, 37220, 196092, 196110, 37308, 142812, 196117, 194736, 154078, 120412, 107393, 196143,
    162354, 167337, 196147, 113082, 196165, 196183, 44399, 196193, 53948, 133161, 44558, 196210,
    11901, 133226, 111000, 196232, 31398, 121922, 196254, 147071, 176462, 165265, 172830, 120527,
    5142, 133290, 143098, 125171, 85364, 173742, 133343, 181547, 133350, 96218, 84132, 133363,
    133382, 170031, 133397, 5203]
private theorem eq22c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [33147, 133439, 107745, 79759, 194909, 133461, 176964, 196267, 160766, 89433, 140899, 37986,
    133651, 78234, 182653, 94567, 113296, 133679, 45103, 85464, 79800, 110447, 133690, 84326,
    133696, 59068, 79823, 21425, 133743, 195000, 85476, 196272, 196292, 84385, 164308, 133770,
    140228, 141436, 123998, 119417, 196308, 113497, 170418, 196331, 196349, 121147, 66841, 25009,
    84575, 126731, 196365, 133849, 125444, 133888, 89695, 45448, 196369, 133925, 120693, 196394,
    133942, 118663, 196408, 12957, 23369, 133956, 147711, 23393, 133987, 196428, 117842, 117984,
    38575, 196434, 38584, 139207, 50269, 196461, 45848, 134115, 188104, 67554]
private theorem eq22c450 : m22c0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [134828, 17097, 25400, 18716, 46011, 49165, 5704, 17705, 31263, 110612, 155348, 285, 65886,
    71978, 315, 134250, 59596, 31557, 22306, 135020, 33919, 46083, 17202, 13814, 23733, 19490,
    38806, 24184, 13934, 6753, 24238, 33989, 67419, 97607, 110299, 50957, 127920, 97337, 46479,
    14944, 125647, 593, 80707, 131034, 111248, 5845, 15522, 130825, 136563, 153767, 96760, 34267,
    85775, 757, 31978, 29721, 47681, 148445, 135055, 131097, 77920, 51013, 39121, 1265, 39076,
    49425, 144929, 14403, 80524, 47215, 51029, 1258, 76753, 85098, 108975, 42091, 82027, 195245,
    154299, 36138, 8719, 80814, 40781, 8121, 109132, 135212, 91654, 147873, 134362, 76815, 35758,
    94752, 135125, 40572, 98058, 136139, 82008, 7424, 67870, 98133, 53331, 145628, 150535, 63889,
    8409, 9042, 63920, 8527, 36492, 14808, 8591, 96286, 24019, 98737, 41900, 3178, 135100, 5973,
    25682, 53322, 92618, 145840, 135119, 145003, 168880, 21758, 92562, 32739, 51570, 136588,
    135270, 87366, 79248, 85660, 149976, 77252, 98662, 20623, 35864, 141547, 145894, 78412, 59970,
    147956, 15788, 72925, 9064, 119826, 2575, 135164, 129614, 67089, 126008, 145929, 122173,
    119942, 136183, 119964, 9268, 40766, 105734, 9297, 63694, 41338, 119196, 41353, 96381, 119220,
    42279, 82735, 145668, 163195, 60206, 122072, 125340, 168579, 33002, 102578, 158260, 116359,
    196478, 165687, 196487, 196507, 196526, 186774, 149477, 135413, 172378, 36969, 158649, 195275,
    28441, 196541, 196545, 94236, 107361, 11681, 140178, 196562, 89169, 135498, 124357, 185633,
    176492, 12033, 107718, 91447, 165613, 136934, 139700, 16619, 81073, 48846, 196579, 133473,
    100414, 129150, 130112, 196601, 182832, 65421, 127308, 196621, 188039, 139078, 195336, 84707]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [136954, 13554, 5566, 33962, 18790, 24173, 17344, 134782, 38869, 92213, 13687, 17442, 153582,
    54250, 76430, 130801, 62828, 96557, 55664, 29778, 81674, 31791, 19943, 54365, 6239, 183773,
    147778, 46740, 125393, 196628, 135667, 90932, 9013, 35925, 150731, 63103, 31657, 26011, 67219,
    72155, 15009, 128320, 62107, 150353, 196647, 55553, 128391, 7807, 63878, 90155, 8458, 2767,
    106028, 13773, 103770, 1199, 34170, 92512, 7196, 68706, 61786, 122830, 8263, 167937, 103920,
    85104, 166381, 7383, 166723, 22475, 24008, 51324, 124677, 35217, 35323, 63404, 47847, 67056,
    95775, 27099, 135872, 95782, 126022, 123005, 126036, 36502, 20853, 61519, 36117, 53525, 15359,
    53613, 3259, 93168, 137636, 170596, 48164, 159848, 3691, 164948, 37424, 122460, 58564, 84021,
    107711, 194893, 164180, 38227, 167537]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [17110, 13525, 46188, 13554, 33962, 5566, 18790, 134782, 65, 38865, 54250, 14053, 86124, 25476,
    76430, 6894, 119531, 25868, 61002, 71931, 49652, 130801, 148993, 150014, 13727, 31791, 96557,
    14535, 120820, 53016, 29779, 134233, 141930, 3243, 85891, 17544, 34685, 39655, 6724, 2359,
    135261, 40148, 79341, 55553, 128391, 32765, 105338, 53358, 19140, 131843, 17294, 39052, 46452,
    38911, 134789, 5885, 125393, 139274, 130235, 40385, 39898, 60606, 62107, 14660, 167937, 26363,
    32890, 1523, 166723, 51324, 7807, 26481, 105861, 119698, 69273, 73449, 98776, 14820, 150914,
    9958, 187668, 4201, 118335, 37424, 37745, 134976, 107711, 136794, 103022, 196665, 125221,
    196685, 196698]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [17110, 13525, 46188, 33962, 183773, 134782, 54250, 86124, 145769, 150299, 29779, 150014, 96557,
    148993, 158155, 149273, 49652, 31791, 46740, 14535, 22153, 6472, 26011, 53016, 125393, 6504,
    131843, 47152, 17544, 62897, 49683, 34251, 2359, 135261, 128320, 32890, 196647, 55553, 128391,
    121802, 90155, 105861, 20699, 36117, 2767, 19140, 119698, 127422, 69273, 1222, 92360, 46448,
    134789, 39019, 6018, 77881, 6310, 72155, 166430, 7158, 15009, 26096, 14592, 61786, 62107,
    167937, 103920, 125472, 134423, 78975, 20564, 22475, 2489, 51324, 7807, 52656, 23675, 81991,
    154199, 7952, 8458, 36502, 20853, 64016, 17916, 30319, 15359, 98776, 150914, 3259, 93168,
    137660, 106141, 151169, 146396, 196717, 196726, 43646, 93858, 178875, 156440, 37424, 11726,
    37745, 134976, 194893, 16586, 136794, 164180, 136559, 117420, 196685, 196737, 166329]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [54004, 17110, 13525, 13554, 71891, 18790, 92213, 38865, 17344, 59605, 5566, 81674, 17442,
    76430, 14053, 13870, 119531, 55664, 6894, 25476, 134233, 39655, 727, 135962, 143621, 31792,
    26011, 3243, 13773, 130801, 1574, 95448, 17645, 22490, 39898, 70928, 128320, 9013, 63878,
    141930, 141948, 33266, 34433, 46452, 5859, 5885, 46740, 7204, 101564, 51307, 98619, 40496,
    85104, 81991, 141993, 87449, 95775, 53525, 119213, 79478, 85891, 196766, 188990, 9958, 135968,
    106932, 4201, 43646, 93859, 175672, 88840, 154871, 140009, 196685, 143398, 196781]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [13525, 17097, 18716, 31246, 18677, 21954, 17110, 32681, 46188, 65, 150014, 33927, 59596, 31263,
    14053, 134250, 33741, 13727, 86124, 18790, 50803, 77904, 17251, 31557, 13776, 46083, 134188,
    61002, 33262, 71931, 25476, 25504, 76543, 31568, 81623, 13934, 141150, 97289, 29779, 25868,
    149273, 119531, 60665, 140084, 13814, 134233, 5774, 85636, 34208, 148345, 6894, 32622, 22306,
    39052, 80531, 129919, 34231, 18747, 130815, 38911, 15522, 22153, 127920, 125647, 33989,
    131034, 54803, 148993, 148445, 153769, 97607, 134268, 150100, 29721, 17294, 97345, 19808,
    70920, 96557, 136563, 49707, 196786, 110299, 96764, 49425, 130235, 144929, 125769, 1222,
    51029, 46452, 5885, 196808, 14506, 51070, 35758, 63920, 131843, 141930, 47152, 46540, 6746,
    1174, 34433, 134342, 13968, 34685, 39076, 49683, 42091, 40393, 105271, 70842, 66169, 40148,
    90921, 78347, 109192, 40547, 82008, 32765, 51324, 46977, 36363, 165656, 53358, 8719, 73449,
    98776, 150914, 3243, 85891, 2334, 62040, 6051, 92360, 47681, 134791, 1031, 14944, 17544,
    79030, 1265, 5973, 50928, 77879, 67821, 47215, 39898, 14574, 60606, 101564, 77945, 105630,
    32739, 34812, 98619, 2436, 131337, 98044, 40528, 135821, 96998, 94752, 40572, 72532, 98058,
    32890, 1523, 62014, 1539, 7424, 105338, 77252, 128457, 25302, 17827, 52630, 98133, 51660,
    127319, 145628, 66154, 7138, 145894, 143734, 15230, 150535, 150547, 155522, 8468, 15784,
    20699, 96362, 19140, 92906, 42189, 169069, 196830, 69273, 8726, 41336, 106023, 30340, 104004,
    51872, 119220, 155714, 9413, 2967, 95865, 196833, 196863, 159681, 64457, 196877, 154730,
    82932, 64709, 136644, 187668, 95001, 168357, 171760, 180472, 132577, 74013, 4201, 134630,
    116907, 118335, 132910, 196545, 167312, 48665, 156609, 176492, 175240, 109853, 165333, 136794,
    136559, 48846, 196579, 100414, 155249, 147520, 195019, 196685, 143398]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [134828, 155348, 49165, 17705, 65886, 135010, 315, 134780, 71979, 5566, 85775, 135962, 33266,
    139274, 85098, 53016, 147865, 140056, 145003, 121800, 172005, 33962, 31791, 49676, 50957,
    14592, 21758, 128391, 166723, 145433, 105861, 63551, 2099, 2127, 9268, 3178, 8121, 149710,
    134897, 36969, 196881, 196899, 196914, 11681, 134976, 107711, 91447, 125221, 65421]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [33654, 5519, 141058, 17275, 71979, 81663, 183770, 134145, 33266, 31792, 54570, 30826, 150220,
    49470, 14140, 55999, 49632, 6018, 140056, 14592, 153803, 33962, 17434, 17952, 31791, 59672,
    13993, 85098, 187400, 102014, 76936, 14709, 97732, 18998, 31868, 56702, 105861, 67972, 196928,
    196952, 196973, 109588, 36969, 196985, 180857, 197000, 65421, 79974]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [134828, 5519, 13602, 65886, 71954, 121229, 54250, 134782, 76504, 54570, 183770, 49652, 39319,
    81225, 17275, 55999, 22513, 85775, 53016, 172005, 33962, 71979, 31791, 59672, 59643, 6018,
    50949, 13993, 85098, 80691, 147865, 14592, 135245, 21758, 76936, 196647, 148377, 128391,
    26481, 56702, 105861, 63551, 2099, 2127, 82313, 9268, 31106, 116298, 36973, 196881, 93858,
    11605, 196985, 134976, 180857, 197000, 65421]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [33654, 54004, 5519, 25148, 135010, 315, 13646, 54570, 150220, 5566, 25451, 33266, 31792, 55999,
    49632, 38865, 183770, 140056, 145003, 17952, 77176, 24521, 139274, 51272, 145433, 90621,
    32976, 150957, 196928, 125221, 197000, 65421, 127308, 84892]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [134828, 13525, 21962, 13602, 17097, 18716, 17110, 46188, 49165, 76504, 65886, 134250, 17202,
    13814, 54250, 17251, 61002, 25504, 86124, 150014, 77904, 17275, 134782, 38806, 315, 33262,
    14535, 71979, 135020, 13993, 39319, 62809, 149273, 85636, 24238, 22153, 25476, 17294, 33962,
    96557, 178413, 147865, 13776, 29779, 136563, 125647, 51070, 53016, 31263, 54803, 80531, 39228,
    49652, 46448, 148993, 39076, 85098, 85775, 131034, 150547, 154199, 30303, 31791, 47681, 17544,
    62940, 49707, 197016, 166430, 35307, 150535, 9042, 63920, 2099, 8719, 98776, 131843, 22513,
    47152, 51029, 134789, 6018, 49683, 148445, 14592, 2359, 14660, 167937, 32739, 7302, 32890,
    196647, 7401, 82008, 32765, 101773, 180248, 145628, 182986, 105861, 20699, 20853, 36117,
    64016, 2127, 180283, 41900, 3178, 63694, 150914, 51872, 119220, 39052, 1174, 1031, 62897,
    79030, 39019, 34685, 50928, 50957, 14506, 110627, 39904, 15009, 135119, 105271, 1370, 135261,
    62107, 66169, 35725, 22502, 21758, 34814, 98619, 59916, 125472, 20134, 109192, 94752, 98058,
    55553, 128391, 7424, 105320, 51324, 105338, 25302, 127319, 35864, 18145, 141547, 7881, 145894,
    26481, 59946, 155522, 122694, 15788, 63551, 119942, 19140, 95330, 9268, 173844, 93111, 93168,
    197032, 196863, 159681, 155976, 196877, 151169, 181422, 136644, 165687, 146396, 196717,
    132577, 74013, 4201, 36973, 16332, 10945, 196881, 93858, 136713, 118335, 126660, 175077,
    156440, 11133, 43940, 83758, 37241, 196914, 167312, 48665, 44329, 162375, 11681, 37424,
    176492, 134976, 16586, 136794, 136559, 48846, 196579, 170319, 89573, 197049, 120599, 196665,
    196685, 65421, 12918, 196621]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [17080, 5704, 59596, 71954, 17705, 13934, 148345, 67419, 145769, 183773, 6753, 110205, 46011,
    285, 127920, 130139, 17942, 33989, 144968, 50803, 51013, 39035, 21640, 131097, 34251, 22323,
    111248, 159470, 53358, 127422, 3259, 14944, 15522, 72196, 77881, 158155, 6472, 49425, 6310,
    47215, 105832, 61786, 22475, 98133, 114750, 113882, 56688, 63893, 195245, 17916, 30319, 8121,
    15359, 134975, 197067, 60206, 106141, 158109, 132901, 194893, 156956]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [5519, 59596, 14053, 71954, 17705, 31557, 33927, 97289, 148345, 6894, 13934, 25868, 22306,
    71931, 127920, 34231, 33989, 46509, 153769, 96760, 21640, 80691, 87238, 29721, 1222, 34433,
    15522, 59643, 51094, 49425, 22323, 70842, 46985, 53358, 31106, 135587, 106023, 172005, 50803,
    97345, 46540, 5885, 59672, 77879, 62795, 6472, 135245, 27002, 1820, 20173, 1539, 35171, 98133,
    51660, 66154, 56688, 92906, 42189, 30319, 8726, 30340, 3243, 126349, 116298, 197076, 135427,
    11605, 196985, 165333, 28956, 180857, 45546, 197103]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [5519, 17080, 21534, 97289, 92212, 33927, 111222, 71954, 148345, 6894, 145769, 130139, 110205,
    46011, 50803, 22306, 17942, 71931, 39035, 62795, 46509, 53294, 21640, 34231, 54095, 29721,
    96840, 51094, 56122, 6310, 130235, 87238, 35171, 34919, 46985, 168533, 127422, 86769, 31106,
    8726, 46540, 72196, 77881, 135087, 158155, 131097, 22323, 26096, 135245, 61786, 70842, 1820,
    76962, 144470, 122263, 56688, 147956, 148742, 17916, 15359, 3259, 197067, 126349, 185185,
    196985, 194893, 5287, 45428]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [59596, 14053, 17705, 31557, 13934, 97289, 33927, 285, 38911, 148345, 6894, 18790, 119531,
    25868, 34231, 22306, 71931, 127920, 130139, 13727, 134233, 33989, 96760, 131097, 111248,
    87238, 29721, 46083, 50803, 1222, 5845, 5885, 15522, 62795, 139274, 150100, 49425, 130235,
    70842, 46977, 53358, 135587, 106023, 172005, 3259, 46540, 77881, 153769, 101564, 77945,
    105630, 40572, 1523, 1539, 35171, 98133, 66154, 92906, 42189, 8121, 30340, 141930, 3243,
    149710, 187668, 196545, 91447, 165333, 197103, 171469, 184348]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [54004, 13525, 25148, 18716, 13554, 46011, 17110, 32681, 5566, 150014, 65, 46083, 18790, 134250,
    25451, 14053, 76482, 13870, 31557, 71931, 136079, 135010, 86124, 155348, 38865, 71891, 17705,
    134178, 315, 17251, 76430, 25476, 134233, 141150, 59596, 90773, 15522, 17952, 130815, 119531,
    60665, 131034, 34208, 150263, 175508, 127920, 39427, 108975, 727, 135962, 140056, 22306,
    13934, 196786, 65953, 97607, 131097, 39655, 6724, 22028, 80531, 96760, 139274, 29721, 5885,
    31792, 148445, 125647, 134268, 187351, 49683, 20490, 17495, 17645, 42091, 47215, 3243, 1222,
    70920, 49676, 13968, 5845, 1574, 1265, 34685, 140084, 166430, 40385, 67821, 39898, 98619,
    40148, 136159, 17827, 98133, 166680, 63878, 95823, 9297, 141930, 2999, 62040, 33266, 34433,
    46452, 38911, 47681, 14944, 5946, 24521, 101564, 135270, 87366, 76815, 131337, 78347, 177265,
    159445, 14775, 52630, 145433, 35921, 147957, 9064, 96362, 115815, 36520, 93078, 136182, 2099,
    42189, 2150, 135587, 105734, 41338, 73449, 78941, 14820, 150914, 85891, 155703, 9413, 9424,
    49954, 141766, 30870, 90621, 139979, 95865, 3305, 146122, 196764, 170596, 42386, 60206,
    188990, 9958, 135631, 82932, 187668, 196487, 196507, 116494, 95001, 168357, 91896, 10433,
    36642, 4201, 4317, 196881, 196899, 88840, 50776, 12446, 108038, 125221, 65421, 127308, 188039,
    118680, 152747, 171469, 173497, 38597]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [33654, 134828, 17097, 61, 65886, 49165, 31263, 92213, 59605, 13773, 61345, 6894, 21647, 87449,
    34383, 53217, 110299, 72925, 63920, 53525, 43646, 140009, 65377]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [33654, 17097, 70713, 31263, 13646, 33741, 59605, 34231, 5774, 33262, 55664, 76677, 97345,
    18747, 6051, 148343, 6894, 67218, 60606, 31568, 34383, 54803, 136563, 129919, 109192, 145894,
    165656, 87447, 8468, 53525, 19140, 2967, 32976, 69753, 197111, 128058]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [134828, 18677, 17097, 33741, 31263, 34231, 49165, 65886, 5704, 33254, 148993, 135055, 5774,
    85098, 85775, 60606, 97345, 96557, 136563, 6894, 109192, 53358, 6051, 17544, 76753, 51070,
    34812, 2436, 145894, 63920, 19140, 8719, 41900, 3178, 149710, 36969, 118335, 196665]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [33654, 70713, 136490, 65886, 13646, 49165, 61, 33741, 111237, 5774, 33262, 22737, 61345, 59605,
    154621, 6894, 76570, 67218, 110298, 55664, 6040, 896, 34383, 53217, 148343, 129911, 21647,
    49504, 49844, 87449, 98707, 53525, 2967, 69753, 197111, 196665, 128058]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [134828, 46011, 25400, 114681, 17202, 5588, 5660, 134782, 33747, 22294, 54250, 33962, 183773,
    50857, 29794, 145731, 134250, 33771, 50803, 135020, 150029, 33855, 31263, 79100, 77920, 59560,
    25581, 315, 38806, 55781, 33828, 180215, 68779, 130794, 14276, 34426, 1174, 31791, 46448,
    68701, 24521, 14535, 158155, 130139, 79164, 62897, 145769, 22633, 67419, 24238, 34277, 150299,
    80679, 81199, 76739, 72196, 50957, 125393, 6438, 196628, 85090, 53361, 85775, 155405, 136563,
    25740, 31657, 86699, 130717, 24247, 67427, 23627, 61178, 135055, 22153, 31639, 94662, 131097,
    53016, 130867, 6923, 80514, 145756, 31978, 6194, 81810, 70779, 39854, 97477, 122628, 6051,
    137023, 38993, 33588, 34576, 92325, 150190, 30098, 54065, 96929, 40409, 33299, 1648, 145840,
    51273, 150353, 76940, 121618, 51324, 61378, 125799, 111631, 104568, 92618, 137161, 197124,
    14592, 61786, 128320, 177239, 145861, 20125, 19060, 51570, 79281, 145816, 55553, 40204, 78975,
    22475, 159451, 31860, 53341, 20623, 7121, 29908, 137456, 35925, 67070, 144968, 36393, 87449,
    147956, 63467, 121359, 2068, 20853, 42132, 64016, 119942, 195256, 119698, 47950, 26855,
    119188, 15359, 73473, 60090, 73557, 114712, 92476, 26096, 1370, 47260, 131183, 62107, 78275,
    33454, 136588, 92432, 50586, 97747, 196647, 82008, 114125, 145872, 87010, 77252, 63188,
    148001, 35864, 113882, 113835, 26481, 105650, 60705, 73225, 174651, 159492, 90155, 111996,
    94863, 139337, 35387, 63501, 158381, 159021, 110816, 145913, 22859, 126022, 8532, 171697,
    41208, 154283, 63551, 36117, 131772, 64043, 36198, 2798, 127422, 17916, 41900, 30319, 197147,
    68088, 119220, 3259, 31142, 137344, 26899, 57191, 14899, 146019, 57217, 135119, 135212, 76811,
    125472, 40515, 164743, 52656, 7489, 145894, 141843, 154199, 61477, 63889, 146048, 8409,
    105861, 47449, 118174, 95739, 57325, 68545, 95782, 146073, 140409, 63939, 119693, 68962,
    105727, 77088, 2127, 180275, 73778, 145958, 87666, 135100, 96381, 63704, 126100, 131558,
    56525, 101912, 98382, 114281, 77019, 41083, 15788, 110862, 70978, 32121, 145929, 27201,
    131791, 98308, 20951, 30379, 69399, 93168, 197067, 197166, 146106, 95367, 174126, 96394,
    197179, 64356, 159681, 137660, 197191, 149671, 64432, 71455, 69575, 146176, 197213, 146246,
    159848, 64602, 177423, 191417, 197218, 104060, 197244, 197262, 127333, 146262, 132150, 195950,
    197275, 88151, 126334, 168606, 183847, 146307, 197287, 146341, 197302, 10095, 3568, 64705,
    27853, 42726, 197320, 184753, 132241, 185005, 187643, 183912, 102650, 93397, 165687, 196717,
    138038, 120289, 196507, 10157, 194463, 120304, 42963, 155099, 146426, 168823, 123210, 158455,
    48244, 194510, 146476, 146489, 102761, 138102, 197342, 197346, 164942, 187709, 21215, 10508,
    112551, 88441, 138240, 57981, 43314, 132620, 116642, 74042, 197364, 146633, 197380, 146682,
    146707, 4019, 112668, 4039, 182133, 154061, 91945, 151641, 197395, 127581, 135909, 179644,
    197410, 197435, 178817, 10945, 74309, 146756, 195191, 52136, 93849, 93858, 4532, 138481,
    28441, 132901, 196053, 185263, 116961, 28501, 146838, 43940, 197450, 146857, 179412, 186882,
    93954, 28591, 86921, 146908, 79689, 146953, 80611, 197457, 176309, 80975, 48665, 94238, 81361,
    11681, 197472, 123654, 194766, 149767, 142923, 197488, 186987, 122460, 37530, 146979, 58564,
    147001, 168151, 197511, 197520, 147055, 182391, 75283, 89169, 174574, 147071, 5070, 176462,
    94337, 84021, 122728, 100286]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [197537, 185633, 134976, 24909, 195531, 138762, 33145, 147146, 109853, 159310, 107745, 194893,
    136934, 139702, 147190, 170100, 5304, 136559, 16619, 48846, 133473, 24942, 75464, 187054,
    195396, 147280, 197559, 147321, 147354, 187223, 167444, 104324, 109910, 179058, 141423,
    109953, 147401, 48950, 197572, 78703, 111063, 68302, 197585, 126686, 196601, 147468, 75987,
    164308, 183096, 138956, 149403, 197609, 12790, 147596, 100865, 65485, 147642, 100904, 196621,
    29410, 152747, 129401, 147657, 147680, 195099, 197618, 76211, 139866, 23393, 89893, 143574,
    197643, 105114, 65736, 100973, 147733, 147756, 197658, 197672, 152987, 59382, 178096]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [24144, 13521, 5544, 17080, 136490, 17162, 21534, 49213, 50294, 111222, 22549, 153582, 76462,
    55714, 97350, 144164, 78899, 68518, 52508, 84963, 154599, 80195, 76504, 17344, 17515, 38869,
    285, 22570, 50838, 17275, 50358, 13776, 333, 61062, 5704, 5736, 1199, 135028, 31922, 19955,
    188765, 34251, 18036, 86159, 149435, 25936, 52548, 39660, 19711, 143618, 53303, 136954, 17235,
    56053, 46426, 87253, 34170, 140063, 6381, 6749, 39035, 92069, 79986, 24173, 22649, 70733,
    77881, 24263, 171064, 126911, 6018, 125746, 80191, 162233, 81210, 7383, 112211, 130846, 32812,
    47696, 5845, 17463, 1265, 61149, 5960, 39792, 6310, 90651, 80247, 147873, 20165, 148672,
    72434, 47011, 148665, 78412, 150903, 73374, 24693, 135195, 101935, 67916, 34383, 134277, 976,
    5837, 55467, 54365, 25230, 22044, 78959, 131201, 122830, 97972, 72481, 122676, 179371, 26686,
    34990, 177216, 70806, 35307, 77964, 112174, 139374, 150731, 111807, 36377, 128114, 109017,
    135352, 60722, 56866, 36535, 51420, 17887, 41886, 8108, 106028, 73464, 51908, 82436, 15386,
    69343, 118206, 98388, 87725, 15424, 55027, 101639, 57923, 143882, 73996, 187737, 36969,
    141080, 142668, 138463, 172510, 197681, 163768, 141313, 177728, 160512, 118511, 113082,
    138671, 37806, 143118, 197698, 107680, 107711, 139690, 148877, 188733, 197713, 103030, 140469,
    138816, 89573, 70235, 120620, 45428, 31200, 148938]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [30, 17341, 13554, 13814, 23958, 17097, 140016, 13692, 60689, 5774, 33254, 97573, 110757, 62776,
    122793, 25878, 188866, 72154, 80706, 110612, 33266, 24348, 130932, 38949, 101407, 46511,
    39223, 86068, 109307, 8593, 98757, 118125, 136607, 10914, 4454, 197732, 197757]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [40, 54017, 49165, 13692, 157463, 54095, 17097, 59596, 13814, 5774, 134789, 39534, 33254, 76706,
    131047, 40614, 25452, 34556, 70827, 25878, 70889, 41222, 19739, 62940, 5973, 22323, 91534,
    181701, 144472, 150535, 63416, 9042, 53408, 173844, 197732, 33155, 120599, 65421]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [30, 49165, 17341, 157463, 23958, 13692, 62776, 54095, 5774, 33254, 110612, 101409, 25452,
    25555, 19739, 25878, 46511, 72154, 40614, 25540, 33266, 39019, 70827, 101407, 91534, 70889,
    8593, 53408, 164732, 92240, 118127, 49937, 136607, 10914, 4454, 197757]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [30, 40, 49165, 140016, 13814, 17097, 157463, 77905, 62776, 97337, 110757, 25878, 39223, 118125,
    33266, 38949, 80707, 8593, 41353, 173844, 10725, 194653, 139014]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [40, 13521, 13602, 21962, 49165, 17080, 21534, 62760, 17097, 86124, 13814, 55714, 46234, 65886,
    103666, 17275, 153188, 71954, 76504, 111222, 92212, 17251, 13667, 134222, 50838, 5766, 46607,
    29779, 80205, 135087, 178413, 110205, 6472, 54614, 141680, 65917, 13776, 17942, 13906, 34556,
    13993, 91213, 25476, 71979, 70827, 24263, 22323, 19797, 157463, 39019, 39035, 21640, 47152,
    980, 134789, 18005, 34251, 76706, 131055, 122263, 31106, 131807, 1079, 17544, 62940, 22044,
    79123, 6310, 61333, 35307, 150535, 159470, 41717, 72892, 2099, 8719, 3178, 173844, 49652,
    92360, 148993, 6018, 77881, 49683, 119724, 7020, 122863, 2359, 135261, 68748, 167937, 59916,
    32890, 97780, 46985, 114750, 141547, 145628, 95550, 7918, 63416, 111807, 9042, 122694, 150576,
    110353, 162280, 162609, 61524, 54964, 93111, 105946, 96840, 31691, 54803, 47696, 1031, 79030,
    49365, 150071, 154532, 72316, 15009, 82027, 7204, 111925, 71724, 111674, 7245, 67746, 21758,
    32739, 46844, 147984, 129574, 135789, 91534, 130156, 97006, 94752, 30164, 35155, 7401, 153858,
    102114, 102134, 153885, 128457, 34919, 25302, 180248, 150381, 47011, 144470, 40311, 70889,
    72858, 8345, 182986, 63920, 42151, 20363, 53408, 2823, 63694, 77133, 85082, 82641, 197032,
    106087, 131935, 145115, 116018, 137682, 69894, 126349, 10122, 193558, 88188, 158260, 178637,
    197764, 88212, 36973, 185193, 91963, 132777, 196881, 74322, 118335, 197740, 197780, 176629,
    21318, 11648, 196143, 197805, 167337, 84132, 176492, 148268, 5287, 133461, 78656, 89573,
    133743, 167533, 197809, 182748, 180832, 120599, 119417, 59104, 45428, 65421, 108328, 120693,
    197833, 76245]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [5704, 144164, 285, 52504, 17235, 23805, 17705, 134847, 25230, 25878, 46509, 76462, 144920,
    19955, 54095, 136954, 84963, 54579, 52548, 33399, 333, 6753, 110308, 130235, 92069, 6381,
    24173, 153582, 85627, 130846, 1199, 1265, 22649, 148467, 140064, 79986, 39669, 87238, 14668,
    76962, 150731, 77332, 9071, 145402, 41222, 25901, 148445, 6237, 91640, 161835, 26139, 77186,
    147873, 135282, 72481, 35197, 81967, 77964, 150903, 112211, 164853, 195245, 8066, 116079,
    61828, 197852, 159143, 187737, 153448, 160512, 33155]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [60423, 18716, 17110, 23805, 77904, 134847, 150014, 61002, 25878, 46509, 153757, 62809, 54579,
    17162, 85627, 136954, 17294, 84963, 80531, 148345, 51094, 148467, 34231, 39228, 54095, 24173,
    39052, 53294, 130235, 39506, 166430, 87238, 77186, 22502, 14668, 59926, 168533, 150547,
    139390, 86769, 25901, 18016, 148445, 39319, 51070, 130851, 6381, 105832, 70842, 34814, 76962,
    148377, 195451, 26372, 59965, 120070, 145402, 36174, 30303, 161876, 73465, 196863, 143833,
    158109, 4201, 37241, 133363, 196677]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [60423, 5704, 61002, 144164, 285, 52504, 134847, 23805, 25878, 46509, 17235, 144920, 136954,
    84963, 52548, 54095, 148345, 6753, 6237, 183058, 130235, 92069, 39228, 24173, 130846, 134277,
    1199, 46490, 53294, 51070, 39669, 14668, 76962, 150547, 150731, 77332, 9071, 41222, 85627,
    25452, 25901, 22649, 147813, 148447, 148467, 149273, 40393, 105832, 161835, 77186, 147873,
    126961, 135282, 148377, 105474, 77964, 20286, 112211, 164853, 139390, 8066, 161876, 42360,
    61828, 197857, 158109, 197879, 159143, 118349, 37241, 37259, 197897, 70491]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [18716, 59596, 5704, 61002, 285, 17235, 130947, 46509, 153757, 233, 62809, 33989, 17162, 17705,
    54579, 52548, 17294, 6753, 141916, 85627, 39121, 80531, 51070, 110308, 131034, 39228, 6381,
    59926, 145402, 41222, 131843, 1199, 54365, 18016, 148445, 130851, 149273, 166430, 39669,
    49542, 147873, 7302, 87399, 1820, 7383, 195451, 59965, 20286, 109102, 120070, 195245, 161876,
    8121, 86821, 143833, 197912, 196985, 133363, 107711, 130112, 84385]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [13521, 49165, 17080, 17190, 54017, 13610, 21534, 49213, 62760, 22549, 111222, 134847, 5704,
    157463, 144164, 55714, 33399, 13692, 76504, 76462, 85627, 92212, 17275, 25476, 52508, 153582,
    22568, 5774, 84963, 71954, 13776, 153188, 38834, 25540, 71887, 17235, 61062, 23805, 71979,
    144920, 6472, 19955, 188765, 39792, 65886, 333, 33254, 141680, 18036, 25878, 46509, 97503,
    136954, 96840, 39035, 101399, 54095, 25555, 31922, 1199, 25230, 6753, 24263, 65917, 52548,
    34251, 134789, 39019, 77881, 6237, 34170, 171064, 140064, 24173, 25452, 17942, 55805, 32812,
    34556, 70827, 79123, 46426, 85848, 92069, 80707, 49445, 39669, 87238, 130846, 980, 92360,
    34348, 22649, 150071, 22323, 72838, 159470, 150903, 173844, 22027, 49652, 25901, 134277,
    31691, 47696, 153598, 61149, 6018, 18005, 174827, 119724, 68748, 7245, 14668, 81210, 20173,
    76962, 102134, 153885, 148665, 56317, 70806, 70889, 150535, 111807, 128114, 112211, 135352,
    72892, 41222, 197930, 164732, 32550, 67916, 51029, 19739, 5845, 1031, 79030, 62940, 54365,
    149007, 22044, 76753, 154532, 148447, 60889, 56349, 60580, 110635, 15009, 91640, 149529,
    82027, 148358, 161835, 7204, 2359, 26139, 63289, 67746, 90651, 35725, 21758, 147873, 122830,
    167937, 126961, 129574, 91534, 147898, 135282, 148672, 72434, 46899, 7383, 40614, 72481,
    35197, 81967, 122676, 181701, 47011, 141547, 144472, 54880, 77964, 162995, 57056, 164853,
    170589, 60732, 139390, 9071, 150576, 110353, 56866, 53408, 8066, 197950, 99102, 31106, 8719,
    92240, 77129, 85082, 105946, 73530, 51908, 98388, 136607, 149628, 197032, 106087, 131935,
    145115, 149654, 137682, 149680, 61828, 197852, 159116, 197764, 88212, 185193, 23198, 43749,
    139556, 142691, 177728, 196092, 11648, 160512, 156768, 197956, 5287, 133461, 94439, 78656,
    188733, 197713, 139748, 44972, 84390, 120599, 45428, 100894, 197971, 197833, 76245]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [30, 24144, 60423, 5544, 80195, 50838, 23958, 24274, 90113, 50294, 97350, 34383, 70733, 39815,
    49236, 38869, 226, 39660, 20579, 135028, 34521, 5837, 79986, 97972, 24428, 49937, 15424,
    36969, 141080, 197681, 109660, 43960, 48825, 18500]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [40, 60423, 21962, 13814, 61002, 110457, 103666, 13667, 86124, 24274, 226, 47152, 187389,
    135087, 17251, 39815, 41717, 76706, 19797, 77332, 13906, 29779, 1079, 46490, 147813, 49683,
    72308, 178413, 183058, 91213, 131047, 20092, 135245, 122863, 111674, 130156, 148377, 97780,
    25302, 35307, 95550, 47405, 8345, 150547, 42151, 161878, 54964, 82641, 197857, 158109, 36973,
    118349, 109660, 37259, 89573, 133743, 65421]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30, 60423, 46387, 17251, 29779, 149159, 226, 13653, 34383, 70733, 95650, 24274, 90113, 130767,
    25208, 39815, 49236, 49683, 39660, 97780, 64134, 13906, 19506, 135028, 1079, 147813, 178413,
    131047, 20092, 55536, 96865, 170727, 102024, 20012, 149974, 161878, 54964, 126160, 158109,
    36973, 118349, 109660, 197998, 18500, 103045, 148297, 65421, 70533]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [40, 17344, 17097, 285, 13814, 80195, 50838, 13665, 29779, 50294, 76706, 143618, 34383, 39660,
    91213, 19797, 79986, 131047, 68716, 20579, 77332, 13906, 1079, 5960, 72316, 162782, 111674,
    97972, 97780, 25302, 35307, 95550, 8345, 9042, 195245, 42151, 54964, 82641, 60206, 116079,
    10122, 88188, 36973, 197681, 198005, 33155, 89573, 70235, 65421]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [40, 49165, 5580, 17080, 17162, 17097, 59596, 157463, 285, 55664, 17344, 17705, 13814, 55714,
    29778, 50838, 5704, 52504, 136954, 80205, 19490, 153582, 46234, 65886, 33857, 33919, 134222,
    137068, 17235, 54614, 33989, 6753, 130947, 80707, 34170, 72316, 52548, 13773, 55447, 54365,
    24263, 110299, 110308, 34251, 757, 1199, 1265, 70827, 46740, 6239, 593, 195799, 92069, 76706,
    137082, 24173, 22044, 77881, 39534, 6381, 46193, 51013, 39121, 5845, 18005, 26011, 68685,
    49445, 39669, 7383, 92360, 147778, 5973, 131055, 53303, 81210, 98058, 20630, 63404, 150535,
    195245, 150600, 154299, 36138, 8121, 19992, 15009, 91640, 82027, 7204, 2387, 68748, 96319,
    147873, 40494, 167937, 110647, 72424, 98133, 26686, 113959, 72838, 63416, 9042, 56753, 3106,
    36492, 14808, 57122, 36502, 42165, 67291, 8719, 3178, 173844, 86821, 30356, 76753, 114810,
    102012, 63289, 7272, 8254, 145991, 32739, 46844, 91534, 198018, 40583, 155588, 102114, 20579,
    41028, 25302, 135327, 179371, 137185, 34990, 141547, 122879, 63357, 8345, 183795, 139374,
    78412, 77321, 122694, 60722, 120104, 72925, 150576, 27098, 71624, 145042, 67277, 51365,
    149541, 176863, 2041, 41887, 20363, 73416, 9297, 77133, 41353, 106028, 73465, 41423, 142092,
    197032, 183148, 131894, 198032, 131935, 195856, 145115, 171231, 149654, 55104, 195886, 163195,
    116079, 137705, 106141, 198058, 57594, 195916, 120226, 33540, 197852, 88188, 180401, 178640,
    143886, 196526, 135413, 163531, 36969, 160141, 141080, 132777, 146797, 196143, 58491, 37424,
    118490, 118511, 113082, 148828, 143997, 44622, 37775, 94359, 149087, 107711, 107718, 12130,
    198073, 38227, 198089, 196292, 65421, 70381, 139078, 195083, 198097, 195336, 152802]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [24144, 21534, 13521, 136490, 17515, 76462, 77905, 155348, 38869, 62776, 50294, 17442, 81674,
    50358, 144164, 68518, 19955, 110612, 25878, 13776, 333, 135953, 19711, 143618, 140063, 70733,
    14403, 112211, 97337, 31932, 17463, 137001, 162233, 21586, 72434, 26212, 119636, 150903,
    135864, 72993, 135195, 34383, 134277, 976, 71707, 22649, 130825, 186415, 72481, 7424, 63028,
    47011, 161140, 99014, 128114, 118777, 109227, 8593, 105922, 53613, 118125, 177561, 185193,
    23198, 194639, 194653, 138671, 11924, 37806, 148879, 133742, 12572, 120620, 45436, 139014,
    166329]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [21534, 13525, 62760, 13906, 233, 13667, 103666, 76504, 153757, 39331, 71979, 111222, 134789,
    34556, 6472, 130851, 47152, 1079, 130825, 65917, 46607, 14403, 149273, 19797, 14069, 97628,
    159470, 49652, 62940, 49365, 6018, 131034, 68706, 122863, 2359, 71724, 111674, 32890, 119636,
    7401, 59926, 170589, 162280, 36183, 53408, 131274, 54964, 69299, 105946, 130846, 51029, 980,
    54803, 148993, 49683, 148445, 67219, 6310, 166430, 128409, 49542, 114695, 7245, 171949, 8263,
    114067, 186415, 26580, 94752, 163070, 35155, 195451, 26372, 97780, 150381, 145628, 21761,
    15706, 59965, 20286, 111807, 120070, 72892, 145402, 96286, 162609, 61524, 131807, 31122,
    85172, 82641, 106087, 82712, 50000, 116018, 137682, 143833, 127285, 158260, 196726, 142389,
    106932, 185193, 176629, 197805, 167337, 11726, 84132, 194909, 130112, 133743, 182748, 110035,
    139014]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [21534, 13521, 62760, 136490, 13906, 50294, 76462, 13667, 22549, 38869, 103666, 144164, 76504,
    13776, 50358, 144920, 19955, 25878, 84963, 71954, 47152, 31932, 134789, 111222, 33399, 1079,
    34556, 92304, 46607, 19797, 71979, 333, 150903, 128114, 112211, 47696, 62940, 87253, 140063,
    40361, 119724, 71724, 111674, 67746, 32890, 7401, 148665, 159470, 41222, 53408, 17942, 980,
    96840, 22649, 25230, 148993, 14069, 79986, 87238, 162782, 2359, 26139, 126931, 7245, 8263,
    130156, 20165, 72434, 40614, 35155, 46985, 145628, 111807, 36377, 135352, 72892, 170589,
    131274, 54964, 82641, 198118, 137682, 60206, 127285, 158260, 36706, 185193, 197732, 197681,
    160512, 37806, 120599, 45428]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [22306, 136490, 50294, 13906, 76462, 29721, 155348, 13667, 38869, 77905, 33734, 81674, 46083,
    103666, 50358, 31932, 95288, 34556, 110612, 71978, 17442, 17526, 1079, 14944, 153767, 233,
    1258, 130825, 14069, 19888, 92512, 40606, 135587, 8104, 72993, 150046, 39565, 67219, 14403,
    72155, 141781, 122863, 71724, 111674, 8263, 94752, 35155, 119636, 9064, 36183, 135195, 31122,
    69307, 97337, 51186, 15522, 97607, 47215, 7196, 49542, 162782, 96956, 7245, 26149, 97937,
    90932, 166381, 195451, 121802, 52630, 7807, 63028, 145628, 21761, 141993, 120066, 145402,
    119827, 129868, 135872, 73726, 126036, 155790, 96286, 162280, 8593, 61524, 63582, 80042,
    81706, 99124, 40781, 105922, 50000, 60206, 143833, 9813, 193085, 195925, 158260, 88725,
    195275, 144627, 194773, 53948, 84132, 171385, 107680, 139088]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [49165, 13554, 46011, 5580, 23519, 55664, 92213, 22294, 46234, 53197, 22558, 13687, 33771,
    13773, 76482, 22306, 38865, 60698, 31678, 141653, 155348, 139295, 126911, 71978, 55781, 17442,
    17705, 71891, 49309, 59605, 76522, 144084, 315, 33828, 136079, 13934, 23733, 65886, 34383,
    46452, 1265, 46304, 1106, 24521, 68779, 39565, 25682, 39267, 67419, 61306, 5845, 1574, 22131,
    65953, 124688, 72078, 24196, 643, 39121, 103770, 175508, 136988, 183323, 34267, 111473,
    195422, 97652, 80524, 24218, 171094, 131110, 71820, 95448, 95248, 18834, 97489, 145756, 97515,
    166497, 97607, 22490, 137003, 24184, 14403, 90801, 68685, 96760, 131097, 6194, 131047, 980,
    130801, 1258, 21647, 19790, 39534, 39898, 111631, 104572, 114703, 187455, 137140, 15679, 7858,
    92576, 70928, 62107, 79302, 54751, 90932, 166381, 183757, 98662, 52630, 137102, 24305, 140502,
    141781, 1621, 7196, 96956, 137250, 118861, 51594, 76815, 131221, 79248, 177265, 166440, 32040,
    198135, 40220, 110647, 159451, 18099, 25302, 67870, 77019, 63878, 120954, 59965, 109035,
    141993, 95775, 71759, 18264, 195426, 120001, 14892, 57189, 60099, 101955, 15424, 131593,
    20449, 48092, 53643, 153384, 92227, 47216, 91654, 62094, 98545, 40480, 35105, 155508, 40496,
    134362, 56433, 85104, 131347, 113944, 40572, 124975, 50586, 97746, 119766, 114829, 7424,
    72582, 53341, 59770, 92682, 59926, 9013, 47847, 63889, 87449, 140761, 61909, 27099, 112236,
    135164, 41152, 59805, 27445, 123005, 73740, 142003, 183474, 2023, 95823, 53525, 42128, 161198,
    166102, 102273, 73406, 15291, 27201, 57181, 51803, 79464, 141183, 51815, 145645, 26855, 79478,
    101621, 141916, 141948, 85891, 92958, 82436, 134470, 26916, 131818, 127445, 19037, 153316,
    155684, 41537, 64308, 163105, 32220, 9415, 49954, 63795, 141766, 48062, 161585, 139979, 30462,
    3305, 71577, 137161, 32739, 136588, 125070, 119636, 166723, 94773, 41030, 150381, 140774,
    8458, 94863, 32121, 135872, 126008, 135737, 53540, 2150, 131491, 105734, 99124, 2833, 8104,
    40781, 78941, 137219, 150878, 22893, 14820, 77444, 98363, 55012, 97827, 137557, 96096, 98929,
    145069, 141962, 57278, 17925, 60887, 78959, 90483, 35323, 8409, 51365, 36138, 119942, 2099,
    26822, 135587, 41384, 69299, 109132, 41515, 8847, 35618, 168997, 142070, 60921, 142092, 97058,
    42310, 123053, 137650, 50000, 142112, 64420, 64446, 143835, 132015, 48164, 142149, 135376,
    137723, 193085, 198155, 170751, 142186, 96490, 194383, 188990, 9958, 33002, 64675, 55142,
    42611, 198167, 116212, 88151, 198186, 198198, 183847, 198217, 142259, 198224, 91835, 184753,
    198244, 180395, 71220, 93354, 186124, 127057, 142319, 169331, 185028, 64788, 142325, 10153,
    171584, 167737, 43071, 99538, 123202, 71304, 146476, 71776, 106479, 60268, 171542, 132396,
    43114, 118298, 198270, 197342, 166886, 106506, 132431, 95001, 189037, 142374, 127109, 21193,
    198276, 114965, 151371, 186774, 16267, 48419, 142441, 164948, 142504, 4193, 198297, 43646,
    144238, 167097, 4276, 135440, 142595, 43679, 74252, 142617, 23198, 142633, 196881, 116913,
    146756, 145380, 198312, 93848, 93859, 142691, 188142, 196899, 117048, 163768, 176684, 28589,
    117123, 107141, 58253, 28630, 102912, 194670, 107229, 142732, 104951, 130058, 4681, 187837,
    198331, 133049, 180593, 142766, 161362, 37206, 21274, 172696, 142812, 121907, 142847, 11643,
    142890, 107361, 154078, 198350, 180619, 197805, 170655, 142937, 179822, 107464, 53948]
private theorem eq64c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [44497, 154836, 156690, 125159, 4933, 89143, 142985, 37698, 37716, 75302, 107643, 143061, 84055,
    143104, 109826, 180116, 198355, 198374, 94492, 139989, 198393, 143147, 113156, 185687, 160766,
    107935, 37972, 180014, 104371, 136374, 118622, 143200, 81599, 182653, 94567, 143231, 133679,
    144817, 104446, 152439, 48936, 5483, 198402, 154871, 198428, 113401, 138956, 195726, 140009,
    141436, 45225, 198433, 198457, 156996, 135564, 129327, 198468, 110075, 12824, 162648, 183677,
    127308, 143443, 157115, 76086, 141049, 143510, 196781, 188039, 108386, 133956, 198485, 198497,
    195336, 143541, 173372, 13081, 143557, 143574, 122547, 13117, 84773, 153515, 25103, 129481,
    149413, 198523, 183241, 76343, 62373, 50259, 45884, 167797, 84943, 195159, 45917, 29687,
    53995, 143609]
private theorem eq64c450 : m64c0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [54004, 25400, 50279, 136490, 18790, 70, 25148, 17202, 17097, 33705, 50322, 61869, 96608, 33734,
    33399, 38797, 13665, 97337, 22111, 29812, 13622, 31528, 17235, 76499, 5736, 55761, 17515,
    135020, 81674, 29842, 29731, 23526, 17344, 154935, 380, 153188, 81181, 29838, 50309, 21937,
    17724, 39174, 114810, 54205, 60855, 33266, 119531, 31285, 139931, 46557, 80205, 185969, 39778,
    49726, 25274, 141527, 154621, 55992, 403, 108882, 39820, 67219, 101368, 125780, 51186, 103327,
    80506, 21586, 33420, 77868, 86123, 150046, 19943, 137023, 55476, 46367, 72302, 34496, 31796,
    101284, 56072, 137029, 6361, 39223, 19472, 14148, 122145, 24247, 56122, 6377, 91640, 111665,
    73131, 1715, 85052, 72816, 297, 5986, 5837, 53217, 33588, 147778, 194307, 177254, 147995,
    191744, 98133, 63028, 26686, 7489, 161140, 113959, 41825, 2068, 163015, 140805, 126074, 63646,
    40799, 57217, 170841, 57291, 33919, 29899, 6117, 68786, 141806, 68716, 135212, 128320, 122255,
    81483, 21758, 60907, 144444, 97927, 167931, 103837, 2405, 158718, 63188, 105845, 24451, 18154,
    137187, 63404, 41083, 72911, 9064, 60744, 149563, 69208, 8593, 77411, 137516, 26806, 135172,
    35523, 63600, 57381, 120964, 30274, 31107, 87666, 135195, 30327, 8733, 41353, 66493, 97234,
    131576, 64184, 18295, 69343, 101935, 137388, 85195, 82588, 98438, 181724, 42218, 40901,
    194301, 18333, 98478, 98494, 91724, 110515, 35653, 2999, 198536, 198552, 3568, 158813, 198564,
    53822, 198587, 10260, 138204, 145727, 198601, 135413, 139520, 4294, 144601, 145227, 4480,
    142680, 198615, 4612, 11032, 161341, 198624, 186915, 53916, 185325, 115030, 162217, 174239,
    187338, 139014, 38436, 16821, 70491, 152822, 173434, 198653, 198662, 198672, 90013, 140314,
    188085]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [23499, 3, 54189, 5660, 5544, 149, 29751, 136954, 60658, 26011, 70743, 31273, 150029, 105186,
    134317, 54379, 351, 130526, 78119, 118100, 150228, 23634, 112294, 182999, 126365, 99491,
    10211, 169476]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [40, 31553, 71908, 17162, 29721, 50351, 76430, 25451, 61, 134222, 29751, 6347, 149, 136954,
    90525, 105186, 23715, 29778, 148456, 55826, 101491, 23634, 72224, 13814, 90773, 39019, 162968,
    97545, 96841, 5859, 129875, 552, 34051, 20488, 125768, 49542, 72521, 51307, 102067, 26580,
    34924, 25318, 141547, 15788, 162280, 158206, 41887, 119213, 9424, 186200, 198701, 66712,
    169476, 198712, 198724, 163659, 38168, 65377]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [78899, 17162, 33747, 18747, 134222, 76430, 29721, 149, 38816, 136954, 270, 26011, 50857,
    105186, 134269, 5704, 29778, 31273, 127876, 6438, 94670, 168845, 13814, 31932, 118100, 49400,
    92808, 162968, 102067, 139321, 2767, 36183, 179492, 59596, 96841, 5960, 552, 417, 135055,
    39506, 131203, 8254, 122830, 141547, 15788, 173553, 64043, 41887, 105922, 77133, 79526,
    104016, 9424, 77512, 10211, 169476, 198724, 144586, 138468, 112839, 108053, 198736]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [23499, 3, 40, 45995, 31553, 144175, 149, 13632, 61, 29751, 5566, 23634, 134317, 5960, 118100,
    150228, 144984, 119213, 182999, 198755, 198712]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [54004, 40, 18716, 25400, 61, 5566, 17110, 17162, 18790, 136490, 76430, 25148, 149, 31557,
    134222, 29721, 71908, 90773, 29812, 17952, 135010, 134250, 38797, 14053, 13870, 111237, 13667,
    25451, 46083, 29838, 17724, 376, 54205, 6347, 233, 13906, 71936, 119531, 22633, 39655, 51152,
    14317, 85969, 135962, 46193, 1079, 154621, 96532, 108975, 727, 97337, 59596, 33946, 80195,
    31796, 49336, 39619, 17645, 33919, 33266, 31691, 5946, 14069, 6381, 34433, 5916, 76739, 34576,
    15522, 34061, 20488, 98133, 23725, 34691, 70920, 53217, 90525, 140084, 49542, 131298, 63184,
    81539, 92929, 158317, 3243, 51514, 134274, 31087, 70779, 14944, 5859, 20088, 42091, 47215,
    135119, 94834, 71724, 131183, 33455, 72521, 51307, 186404, 135270, 102067, 131337, 26580,
    122879, 115759, 114863, 120066, 9064, 35965, 69171, 2588, 9175, 148705, 41181, 114015, 36520,
    162280, 30963, 186727, 30274, 42189, 127936, 47950, 73429, 119213, 127832, 30356, 155703,
    24782, 9424, 18323, 30870, 79044, 90621, 2977, 2999, 87843, 49985, 198770, 170596, 60206,
    186200, 64541, 132127, 195921, 135968, 82932, 180375, 198792, 120264, 43165, 91896, 136449,
    178792, 172475, 107075, 99814, 74410, 91069, 83701, 123629, 197111, 38168, 79823, 143380,
    65377, 198802, 38597, 45848]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [134233, 23526, 17344, 81181, 50309, 144175, 134268, 56072, 33420, 6896, 55992, 403, 297, 14148,
    62828, 46367, 23634, 111249, 163015, 140805, 40799, 33588, 39820, 62399, 49504, 40349, 56542,
    7204, 92808, 73131, 26334, 51350, 63404, 90155, 60744, 8593, 36111, 77411, 26806, 158206,
    31107, 53613, 77465, 194301, 8912, 131869, 57451, 163195, 136517, 198824, 198564, 166954,
    112884, 162217, 195743]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [45987, 33654, 13646, 33741, 134178, 65, 141150, 70713, 23526, 22737, 78132, 19797, 296, 19479,
    80687, 81199, 134268, 103666, 38911, 54073, 148343, 17495, 23634, 46787, 49504, 40349, 56542,
    102016, 87399, 63404, 60744, 1925, 131644, 8912, 42063, 95865, 93308, 166954, 162217, 83721]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [134233, 65, 136954, 141150, 17344, 50309, 19797, 78132, 103666, 157463, 127920, 76677, 55472,
    46367, 134268, 296, 80687, 81199, 54073, 125647, 62399, 56542, 87399, 32975, 35653, 13814,
    51013, 38911, 47681, 50977, 24112, 46787, 40349, 7204, 111655, 92808, 102016, 98619, 51350,
    72925, 60744, 131472, 41900, 106028, 104010, 53613, 8912, 42063, 77490, 95865, 163195, 93308,
    180403, 142407, 163560, 86303, 110962]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [45987, 33654, 13632, 33741, 141150, 65, 23526, 13622, 22737, 50309, 19797, 6896, 62399, 297,
    54073, 46367, 17495, 23634, 134268, 72302, 38911, 33588, 46787, 40349, 7513, 102016, 126131,
    63404, 60744, 1925, 95865, 198834, 166954, 162217, 144367]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [54004, 17191, 25400, 17162, 17097, 18790, 17202, 76430, 29721, 13814, 136954, 97337, 18747,
    38806, 81674, 134222, 49470, 50838, 154935, 13667, 17344, 23725, 17235, 135020, 59596, 29731,
    5704, 114810, 233, 60855, 55714, 39174, 144156, 127876, 24238, 18036, 154621, 90525, 6239,
    80205, 62399, 130767, 31792, 62828, 49400, 91270, 19490, 19943, 55476, 122145, 24247, 56072,
    72224, 33938, 552, 94670, 697, 113959, 14148, 51186, 72308, 46367, 198852, 73131, 33919,
    63103, 51013, 31691, 19739, 68693, 15522, 42091, 135667, 68706, 7204, 71724, 47260, 7225,
    96319, 98133, 35217, 9064, 119196, 155714, 2900, 34576, 47215, 68794, 92618, 145840, 49542,
    135212, 94834, 111655, 128320, 92808, 21734, 103837, 35758, 24451, 34990, 63404, 63416, 56753,
    15788, 120104, 72925, 154299, 20380, 36183, 40766, 8121, 86821, 30356, 15860, 98453, 63733,
    15457, 8912, 79044, 27504, 2279, 135119, 131183, 131203, 8254, 47780, 135270, 176668, 63184,
    141547, 145433, 150731, 90147, 120060, 120066, 9042, 60744, 20020, 8527, 36502, 162280,
    137516, 26806, 186727, 41887, 135195, 3178, 47950, 8733, 77133, 41353, 106028, 179492, 53613,
    73530, 41980, 166129, 30084, 64184, 121392, 49927, 171131, 69367, 57217, 114712, 40901, 9424,
    168564, 90621, 3285, 57451, 42279, 195842, 137636, 195886, 64398, 163195, 60206, 131974,
    137705, 186210, 159848, 198869, 195921, 102578, 198894, 172199, 109456, 198898, 88188, 180403,
    158813, 198919, 195986, 57909, 198724, 135413, 142407, 175038, 144601, 198930, 198946, 99814,
    4612, 163805, 53916, 138548, 189166, 58341, 123635, 79823, 38227, 139014, 139088, 197643,
    157280, 198962, 45711, 17043, 195140, 128064]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [50279, 33734, 25148, 78899, 136490, 24173, 29812, 33705, 38797, 61869, 17515, 76499, 50358,
    96608, 25555, 70, 33747, 50857, 185969, 6438, 54197, 29778, 50309, 380, 77868, 86123, 19472,
    39820, 101284, 56122, 54554, 25274, 297, 29838, 31528, 55761, 31932, 26011, 67219, 137029,
    21586, 175538, 29842, 22111, 33266, 1199, 5837, 55992, 417, 85775, 85015, 122830, 139321,
    163015, 181724, 130794, 150046, 1174, 33588, 137023, 147778, 6117, 39223, 6381, 194307, 61786,
    68748, 177254, 98585, 1715, 191744, 41083, 109227, 149563, 69208, 77411, 173553, 64043,
    140805, 2767, 57381, 87666, 105922, 30327, 79526, 101935, 42218, 194301, 170841, 61572,
    104038, 77512, 198536, 198552, 138204, 145727, 185315, 80121, 108053, 198976, 173434, 195743,
    76406]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [40, 18716, 17110, 5566, 24173, 29812, 25148, 61, 31557, 46083, 38797, 157463, 90773, 103666,
    17724, 33855, 50309, 131034, 14053, 25451, 376, 13906, 80679, 1079, 14069, 39655, 76677,
    134250, 81199, 119531, 67219, 135962, 76706, 31263, 33266, 5837, 5916, 34061, 26011, 108975,
    85775, 727, 24112, 2767, 18731, 77920, 31087, 1199, 5885, 76739, 54073, 18016, 17645, 6381,
    51307, 46844, 102067, 131674, 155522, 131692, 115785, 140805, 131472, 119213, 42218, 104038,
    77490, 154718, 2999, 95865, 49985, 196766, 170596, 145573, 195916, 43161, 91896, 10433,
    106656, 163659, 127581, 145593, 107075, 197111, 65377, 166322, 76406]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [18716, 50279, 33734, 136490, 24173, 46083, 50861, 49289, 50358, 6438, 31557, 33855, 157463,
    25555, 80679, 13906, 81199, 33747, 49336, 55992, 417, 76706, 76677, 134250, 150046, 5837,
    14069, 67219, 137029, 85775, 101409, 137082, 6381, 122830, 92432, 31263, 77920, 29778, 29843,
    1174, 34496, 1199, 6117, 26011, 139321, 2767, 181724, 42218, 19472, 130794, 33588, 76739,
    147778, 54073, 194306, 61786, 81483, 97927, 26149, 103920, 122879, 9268, 131472, 99159, 79526,
    118206, 64267, 194301, 181008, 136123, 104038, 77490, 195916, 132490, 145727, 196526, 198993,
    179751, 117614, 196737, 198976, 170482, 76406]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [40, 50279, 5566, 29812, 25148, 61, 31557, 81181, 61869, 76499, 50351, 136490, 149, 38797,
    90773, 46083, 17724, 25451, 23526, 49289, 39655, 54205, 13906, 50309, 148456, 14053, 29778,
    137029, 727, 380, 77868, 29838, 39820, 67219, 108975, 85775, 21586, 297, 19472, 33266, 55992,
    20488, 101491, 17645, 162968, 77411, 163015, 181724, 150046, 31087, 53217, 14944, 5859, 5916,
    33588, 76739, 137023, 147778, 14069, 125810, 1715, 72521, 51307, 7297, 102067, 25318, 20598,
    41083, 41825, 140805, 131472, 30327, 119213, 40799, 194301, 98514, 85210, 2999, 186200,
    198536, 43161, 163659, 38168, 117614, 65377, 195743]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [54004, 40, 45987, 25400, 50279, 61, 5566, 25148, 33745, 18790, 76430, 76499, 90773, 61869,
    81181, 136490, 149, 17344, 29812, 31553, 29721, 50351, 13632, 13622, 23526, 111237, 13667,
    14053, 144175, 29838, 38797, 17724, 380, 25451, 54205, 50309, 21650, 403, 148456, 144156,
    119531, 727, 33920, 141527, 55992, 39820, 62399, 6361, 124989, 90525, 108882, 96532, 17645,
    23634, 137029, 33946, 33919, 154621, 46367, 76707, 125768, 97337, 297, 5946, 6377, 33266,
    14148, 51186, 5916, 111249, 33420, 144444, 125820, 102067, 7337, 63184, 63404, 144853, 31107,
    34691, 896, 72302, 19943, 31087, 53217, 14944, 33588, 137023, 144984, 42091, 131193, 60907,
    167931, 73131, 72521, 157489, 162968, 26334, 30944, 25318, 24451, 145433, 144480, 9064, 9118,
    35965, 60744, 143717, 148705, 114015, 69237, 30274, 42188, 124772, 54966, 30327, 41336,
    119213, 41353, 97234, 26867, 40799, 24782, 136098, 9424, 194301, 51514, 18333, 98478, 170841,
    137569, 98514, 2977, 2999, 186200, 198536, 198755, 198564, 198712, 144611, 169623, 145225,
    112884, 162217, 197111, 38168, 79823, 144367, 144662, 134115]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [23499, 3, 17097, 70, 29751, 39174, 22456, 114810, 185969, 94655, 56072, 41316]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [134250, 134222, 91215, 17110, 17514, 134836, 140084, 38816, 19567, 134268, 174766, 33741,
    46083, 13870, 34576, 14317, 39619, 59596, 34538, 38911, 76739, 49365, 49336, 40349, 92601,
    47269, 130431, 135270, 131337, 122879, 1925, 127936, 69078, 172223, 146554, 11059, 199021]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [17097, 33399, 29751, 134222, 91215, 17110, 39174, 114810, 56072, 17515, 140084, 150046, 21586,
    174766, 46083, 59596, 35653, 77868, 13870, 30098, 70779, 76739, 34576, 49336, 94655, 131337,
    30356, 180375, 93811, 11032]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [23499, 134250, 17110, 17097, 38816, 174766, 46083, 134836, 61003, 14317, 49336, 39619, 76739,
    23567, 39778, 40349, 92601, 167860, 47269, 67450, 41316, 35653, 57678, 172223, 33366, 199021,
    199033]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,7,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,5,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,7,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,5,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,3,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,3,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,1,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,3,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,1,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,1,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,7,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,5,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,7,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,5,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,3,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,3,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,1,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,3,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,1,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,1,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (1,0,3) (-2,1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-1,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-3,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-1,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-3,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,-1,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-5,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-7,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-5,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-7,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,-3,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-1,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-3,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-1,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-3,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,-1,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-5,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-7,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-5,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-7,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,-3,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (1,0,3) (-2,-1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,7,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,5,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,7,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,5,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,3,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,3,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,1,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,3,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,1,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,1,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,7,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,5,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,7,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,5,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,3,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,3,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,1,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,3,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,1,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,1,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (1,0,3) (-2,1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-1,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-3,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-1,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-3,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,-1,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-5,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-7,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-5,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-7,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,-3,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-1,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-3,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-1,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-3,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,-1,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-5,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-7,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-5,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (1,0,3) (-8,-7,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (1,0,3) (-4,-3,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (1,0,3) (-2,-1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,0,0) (0,1,1) R02.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,0,0) (0,1,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo1.R02.NegX

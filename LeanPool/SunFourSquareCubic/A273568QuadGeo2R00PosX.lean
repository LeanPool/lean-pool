/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R00Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R00.PosX
/-- Packed bitset 0 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask0 : Nat := sunMask% [
  "afcc8f8g11/9fd9ffffffff8fcfffefeeaf9fc88f9fc8afefeeef8fc88fbff99f9fd99f8ff88f9fdfdfeff",
  "aaf9fc98f8fc88fbf9dff9fffffbfbdff9ff9fffffdff9fdfffbfbfff9f99ffbfffffdffdff9fb9ff9f99f",
  "f9fffffbfffffdfffffdf99ffffffff9f99ffafff8fafffafafffef9fffffffffcf8fffff8fffff8fff8f8",
  "fffafcfffdfafffaf9fff9fcfff8f8fff8f8fffffcfff8fffff8f8fff8faf8f8f8fff8fffffff9f9ffffff",
  "fcf9fffffafaf8fcf8f8fff8fafcfcfcf8f8fag13/8fff8fcfffcfcf8f8f9fbf9f8f8f8faffccf8fff8fbf",
  "fdcf9ffdfffffccf8ffffffffc8f8ffc8fffffbfcffecfaffeffbfffff8ffdff8ffcaf8fffcfcfff8f9ffd",
  "fffffd9fffaf8fcfffcfffb99g10/ddfcf8fffcfac8ffffaafffabafefcccfcf888fdf999fdfc98fffffff",
  "cf8fcfefcccfdf888ffffd9fffcecfafff8fafeb8fff9bffffffcfafffffafae8fafca8faf8fafefcfcfbf",
  "9b9fbfbbffafcb8feffa8fefcfcfef8a8fbf9f9faf8b9feffc9fcfff8fefb98g10/ecfcf8fffdfbd9fcf88",
  "8fcf88afcfcccfcf988fdf999g10/aafcf8fffdf88cfdf898fcf888ffffeefffffefffffcfdffffffffedg",
  "10/eefdffedfdffeefdffedffffedg11/cfdfffcfffffffdfffcffffecfdffecfbf9d9f9fff9fafa9ffbfb",
  "bfffffccfcfcfffafaeafcf888f8f88afcfcccfffffff9f999fbfd99fffffff8f8fffffc88f9f888fafaaa",
  "faf8c8f9fffcfafabafdfddg14/cfac8f8f8c9f9fb9bfeffeef8fa8cf9f999fffc98f8ff89f8f8fcfcf888",
  "fdfcccfcf888fef8f8f8fff8fafa9ffbfbbfffffceg19/cfccefcfcccf8f8c8f9ff99f8fcd8fffffff8f8f",
  "cfdf888fdfdc8f8f8b8g109/bf9d9fffffffbffbbf9f99fffffddfffffff9ffd9fbf99ffbfbbbfdfdddfbf",
  "bbbfdf99dfdfdb9f9fff9fbfbfffdfb99f9f99bfdfddffaf8cff8fffffafa9ff9f9bfffffeff9f9fff8fac",
  "ff8f89ffaf89g14/9f9dffffc9ff8fffff8f8fffcf88ffffecff8f88ffaf8c8f8fff8fafabcf9f99fffffe",
  "ef8f8fff9fac8ffff88f8f88efcfcccf9f888f9ff99fffffff8ff88f8f8fcfcfc88fbfeaaf8f88afafaebf",
  "cfffdfffa99f9f99fffffcdf8f8g15/bf99bfcfcfdf9f8f9f9f9f9f8fc99f9ff9ffffffffcfc89f9f989f8",
  "f8abfef8f9f8fff9fefefdf9f9bfffffedf8fdfffafae9fcfcedf8fcabfffcedfafaabf9f9bdf8fcbffaff",
  "affaf8fdfcf8a9fdf8a9f8f9a9fafccafafffafbfa98fbfbbfffffdcfaf9fffcfac8f8f888fcfccffcfccc",
  "fafaaaf9f999fffc98f8ff89f8f8fcfff88cf9f888f8f889fafaeffafffffefabffbfbfffffffffbfbfffa",
  "faeffafaaffafbaffefeeffefaaffbfbbffbffbffeffeffffafffefeaffffeeffeffaffbfbfbfafffefafa",
  "fafbfbbfffffeefffffffefeeefffffffbfbbbfefffeg13/afebafaffabfafafefefaaafbfafffbfag111/",
  "afec8f8fff8fafed8f9ffdffffffcf8fcfff8fec8f8fdc8fafeeafcfcccf9fddffffdd9f8fcfcf8ffcaf8f",
  "dfcfefcd8f9fdc8f8fcf8fbf9d9fcfffcfafa9cg10/ddf8f8fffcfffcf8f888f8fa9afcfccff8ff88f9f99",
  "dfcfcdeffff88fafafefdf999f9f8caf8f98af"]

/-- Packed bitset 1 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask1 : Nat := sunMask% [
  "ff6464fcfeecf4ed6ffc5665f44664fffffff4446ff45464f4c464fffffff44fe4ff546cf5f575f46464ff",
  "fffff6eef6fcf4f5f6c4641f3979022a39ca89afea1829467c6cffffff0f2f2a0298282a2e2fffffff820f",
  "ac4219f8664c6dc20828423f3c664cfe0afc6e575d7f1f717d054224248b2f6e1025050024ffffff160024",
  "041024040f24ffffff262fa7541ff44c44658ff0240f2f34ffffff0cf0244f6464cfecef888fea8f8debea",
  "9ceb8c8cefffffff889cee889cfa988ceaffffffcccfeec89ceaccccefffffff8beffafcecfff8fceacecc",
  "feffa8fc899aa88c89e9e898a9g13/988a88898ac8888afffffff8f8fa8c898a8dcccfdcc88a8ffffffecc",
  "cfcfaffaafeccec2f206031f33100892368102f8400a1ffffffaaabfa445f64f000f0ffffff888ff8f4f47",
  "4555577824420fbbfb9646cfc28f0214645f40f3060000f2f8f89e9681fa1050020ffffff8888a90010240",
  "40024ffffff889fa9405022f44c6580012f0a2f34eccdfd19f1354f44744ff4644f46645fddf56c54655fd",
  "575ffffff444464445f66g12/464fe44f5464ccccedc4f464f66f74654cfe6ef7664644f44f646f6666f7f",
  "fffff6c5f654f4464ffffff444464cc5464777777g12/4f566544f465c4f4646f7f7e644cf44cf4ff46446",
  "45fec64108a24f089216fdc6504f8a2ffffff10882022ba22008820g14/992854cc6580882022ff3275dff",
  "508f92066ff6f4f2060580270c889e9681021g12/480430ffffff4010f0ffffff400fef401020ffffffc10",
  "420622f72644cf4c8ffa84744644f68f04863f048c931e850f14c4466ffffff48c0204854684f4020fffff",
  "ffbffea485020fc4465c840204a6f3f6d4cf448f4204f4464aff2ff8ff2ff8ef9fff8f4ff8cf4ffffffff8",
  "8f0ff99f1ffbff3ffffffff8affffc8f1ffdff7ff88f4ff9bffffeffdffccf4ffcff4ff1ffff11597b31d9",
  "9b17f11b115f1b1ffffff1515f51539b155f5ffffffff159fb15511b155fdf59531b1173fb1755ff51df5b",
  "1f755f51feaf400c36040cb216af22326f22affffff00c22000d22820c220ffffff00cfa240df2144c6679",
  "0c22002ef30f4cef608f22046c66c5f3171f00220ffffff68106124f020ffffff666f6700102f400030fff",
  "fff222fa2401020444465911131333f31644ff408f831ffffff3f22e2582620199b31ffffff1c0020g12/1",
  "810a03a4020ffffff180faf781024fffffff90fa11a2f307c4cf619f2305ec66f4fff6101f7f011fd2169f",
  "42g16/cafc9fca821f422ffffff05ffa051f42f45f56f81f43403ff3075fcf60bf4204ff4f45f31f171137",
  "1ff99f17951f1g13/11131d111b1511131ffffff777ff7711131f55575f33333533f31755df559f13f5755",
  "75ffffff8a8af88289f17bf1f10680f0ffffff8200f002f8f01311f1g12/4a11f04e44f5ca00f012aff166",
  "4cf40bf0f04644f49f3478ffffff8289b1ea18f58600b8ffffff82407092f034820130ffffff820fb1e212",
  "30c74c758602f09f3f31e74cf49bf131ffffffaf2a6a8f22f888a9a9ffffff842260ffffffa222f2c4f464",
  "c4f464g19/6fc65f020a0822f30f46cf588f020d66c6f4f6ff46766f644cdf5ecdffd4444f4ffffff676ff",
  "6f45cf445ccffffffff444fff44d4f4444df5c4c4f4f66ff4644cf44cfef47777f7g108/"]

/-- Packed bitset 2 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask2 : Nat := sunMask% [
  "ff6464fcfeecf4cd6ffc5465f44464fffffff4446ff45464f44464fffffff44fe4ff5464f5f575f44464ff",
  "fffff66ef6fcf4f5f644641f3979020a398a89af6a1829465c6cffffff0f0f28021828222a2fffffff020f",
  "a84219f8464c6d820828023f38664cfc0af828575d7d1f317505022404892f6c1025050024ffffff140024",
  "041024040f24ffffff262fa7541ff44444658ff0240f2f34ffffff0cf0244f4464cfecef888fea8f8debe8",
  "9ceb8c8cefffffff889cea889cfa988ceaffffffcccfeec89ceaccccefffffff8baffafcccfff8fceacecc",
  "feffa8f8899aa88889a9e898a9g13/988a88898a88888afffffff8f8fa8c898a8dcccfd8888a8ffffffecc",
  "cfcfaffaafeccec0f206011f33100892168102f040021ffffffaaabfa445f64f000f0ffffff888ff8f4f47",
  "4555575800020fbbfb9644cf408f0214645f40f3060000f2f8f89a9681f21050020ffffff8888a90010200",
  "00020ffffff889fa9401020f4446580012f022f30eccdfd19f1314f44744ff4644f46645fddf56c54655f5",
  "575ffffff444464445f64g12/444fe44f5464ccccedc4f464f66f74654cf46ef7664644f44f646f6666f7f",
  "fffff6c5f654f4464ffffff444464445464777777g12/4f546544f465c4f4646f7f76644cf44cf4ff46446",
  "44fec64108a20f089216fdc6504f820ffffff10882022ba22008820g14/992054cc6580882022ff3275dff",
  "508f92066ff6f4f2060500230c889a9681021g12/400030ffffff4010f0ffffff400faf401020ffffffc10",
  "020622f32644cf4c8ffa84744644f60f04843f048c9316850f14c4464ffffff4840204850204f4020fffff",
  "ffbffa2485020fc4465c840204a6f3f6d4cf448f0204f4464aff2ff8ff2ff88f9fff8f0ff8cf0ffffffff8",
  "8f0ff99f1ffbff3ffffffff88ffffc8f1ffdff5ff88f0ff9bffffeffdffccf4ffcff4ff1ffff11513b1159",
  "9b17f11b115f1b1ffffff1511f11511b155f5ffffffff151fb15511b155f5f59511b1173fb1755ff51df1b",
  "1f755f50fe2f000c32000cb216af22326f222ffffff00c22000d22000c220ffffff00cfa040df2144c6659",
  "0c22002ef30f4cef408f22046c6641f3171f00220ffffff68102104f020ffffff666f6700102f000030fff",
  "fff222fa2401020444465911131133f31644ff408f031ffffff3f2262180220199931ffffff1c0020g12/1",
  "81020180020ffffff180faf581020fffffff90f211a2f307c4cf419f0305e446f0fff6101f7f011fd2169f",
  "42g16/caf89fca801f420ffffff01ffa051f42f45f56f81f43003ff3075fcf409f4204ff4f45f317151133",
  "1ff99f17911f1g13/11131511131511131ffffff777ff7511131f55575f33333533f31755df559f13f5755",
  "75ffffff8a8af80289f17bf1f10600f0ffffff0200f002f0f01311f1g12/4211f04644f58200f0122ff166",
  "4cf40bf0f04644f49f3070ffffff828931ea10f1860030ffffff82003092f030820130ffffff820fb1c210",
  "30c744758200f09f3f31e74cf49bf131ffffffaf22628f22f088a9a9ffffff842020ffffffa222f2c4f464",
  "c4f464g19/4f465f02020822f30f46cf588f020d6646f4f6ff46766f644cdf5ecdffd4444f4ffffff676ff",
  "6f454f44544ffffffff444fff4454f44445f5c444f4f66ff4644cf44cf4f47777f7g108/"]

/-- Packed bitset 3 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask3 : Nat := sunMask% [
  "ff65feg13/dd7fdfe6ffefffffff445ffff57fff5fffdg11/cfff5fdf7f5fdf4g12/effefffffff6f5fc9f",
  "b9fffffffffbdffffb99fdg12/8fbg10/abfffffffffcf9ffccaf9fcffffffdb9ffdcefffcefddfefafdfe",
  "dfdffffff9fffffffff5dfffff9dfdf59g10/7d7fdff93fff5bg11/bffff5fffdfff5fdfffffdfffffdfff",
  "ffffdf5fdfff5ffefeg11/dffffbdffffceg11/dfffe8dg15/cfcfffcag16/cfffffffeffff8ffffdfdg16",
  "/ddffff99dg16/cdffe89dfff8bg15/effdffffefffdd9g16/afffffecdff7f7g15/7f5fffff7g15/7f5g1",
  "7/dfffffffff5f5fffdfdfffffffff7g11/dfffff1f3fffffffffbfdffff91fffff0fffffffff988fff301",
  "ffff43fffffffffdf9fff53fffff7cfff908fff5f2fffffcffff9ffffdfdg15/7ffffd7ff7g14/5ff5fd7f",
  "fffeg12/5ffffc5ff5fddffdffdffffdffffff7ffdfefff7fe5ff5ff4ff5g14/7d5ffdff5fffffffff4455",
  "fdecddfeg18/5ff7ff46f5fdc4fffd6f7ffe6ffffefef7ff4655fefffdfefffffff9fffffffdfdfcg10/b8",
  "fdfdeafffefafbg21/efdfdbffffdaefffefffffffdfdfdg23/dfffdfdg12/4e65g11/7fcffffffcf6fff4",
  "6fdfcffffffc7effde66ffe6ffffcfefffe4f65fc6g12/ddffffd5ffdfd4fffffffffcccdfd6cfdffff7g1",
  "6/cfdfdfe6dfdffcffd4e6fff6f6dfdfdfdffefcffdaffbg15/9fdfffcg11/cfdfff9f9fffffbffffffffc",
  "fffffc8f9ffdfffff8fffff9bffffeffdfffdfdffcg18/ddffdff11fdf5g11/515fdf539g16/9ffdf5f5fd",
  "f7fdfdf5bffdf73ffdff7ffdfffffff75ffdbfebg14/7bf3fff6g10/62ffffa0d3g14/6fcfffecffff66c7",
  "ffb2eg11/effffcffff66e7ffff35g15/b1ffffdg11/66g10/cfffdffffffff2ffff0f7fff755fff99ffdf",
  "33ffdff4ffdf8fffdffffffbfabfefffffff9fffdffffffff8g15/b899fefafbfcg13/afffefffffff99ff",
  "ddeeffcffcdfefbfbfedecg15/7ffffd7ff5g20/effdfffff7ffffffff4fffff5ff5ff4ff5ffafffff2g14",
  "/dfdcffdg16/dfff7b77g15/197fdf9bg15/7f7fff71f7ffff77ffffffffdbbffd7f5ffdf9f7ff5757fdg1",
  "2/b3ffff7bf1fdf69ffeffffff8605fdaff9feg24/4e45fdfa8ffff2fffd7f5dfdffffff476ffcff75feff",
  "fffff7g11/66ffefffffff645fffffffff233feffffffff0ffffff3fef7fdfff68g11/cffefbf9ffffffff",
  "af2bfeffffffb9fffdffffffff2fffffffffa327ffecfffefcf7feg19/6fffdf8affdc66ffeff6ffdf8fbf",
  "dd66fffeffffefffffffddffdffffffffcffeffffff676ffff45dfff5g10/6fcfff77fffd6e6ffdf4dffdf",
  "e6ffc6f4ffcffffff7777g110/"]

/-- Packed bitset 4 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask4 : Nat := sunMask% [
  "ff65g41/7g23/5fdf7f5fdg30/bfb9fffffffffbdffffbfbg27/bg16/ebf9fcg12/effffdfffffffbfffeg",
  "51/3g21/7fffffff7g34/eg16/bffffffeg40/bg29/bg144/7g15/7g29/5f7g45/bffffffbg22/3ffffff7",
  "g16/d3g29/bg229/dfffffffff9g33/eg27/dfdg21/dfdg57/7feg13/7g17/76g21/eg41/effdg29/dfdff",
  "ffff4g23/affbg15/bg23/df9fffffbg14/d9f9g14/dg14/dg116/bfebg15/bg22/adfbg20/efffff67dff",
  "ffbeg102/dfffbfffffffffdg11/dg19/9fffdffffffff8g15/bff9fefffbg15/bfffefffffffbffffdfef",
  "fdg35/dg33/7g17/dfffff5g23/dfdg27/7g21/dg23/5ffffff77g23/7g26/7fffffffbg15/affffeg24/e",
  "feffffbeffff7g25/5g22/eg26/eg15/3fef7fdffffag16/bf9ffffffffaf3fffffffffbffffdffffffff2",
  "g15/effffefffffeg30/df6g14/dffffffeg12/ddffdffffffffcg16/dfdg21/7fffd6f6ffdffffffff6ff",
  "dg126/"]

/-- Packed bitset 5 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask5 : Nat := sunMask% [
  "ffeg35/dfffffdffff5g23/7fffffcg30/b9fffffffffbdffffbfbg27/ag16/cffdfffffffffbbfffeeg11",
  "/ag47/7f7ffffb3fff7g25/7g23/7g10/eg16/bg23/dg23/ag220/5fffffdg41/bffffffbg17/dffff3g30",
  "/7efffb8afffffbg10/bg373/7g40/efffffeg34/ddg59/edffffcfff5eeg142/ddffffff3g15/5d7fff7b",
  "bg21/5f7fff7ffffffbffff7bg23/ebg15/bfbg14/77ffffb5d3g20/effffff7cfffffeg16/eg85/dg21/b",
  "g23/9g29/df9fffbfbg15/ag11/99fffdeg11/bfbg29/7g29/7g23/7g51/bf7g15/7f7fffdbg21/71f7fff",
  "ff7g10/bg10/bf7g20/bbffff7ffbg15/7ffffbffbg33/eaffffeg25/dg34/dg10/abbg23/dfffe8g16/bf",
  "9g10/bfffffffffb9g29/dg40/d7g11/bg23/dg22/77fffff7g22/77ffffefeffffcfffffeeg129/"]

/-- Packed bitset 6 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask6 : Nat := sunMask% [
  "g116/bbbdffffffebfbag27/eg11/afaeeff9f8efffedffffffefbffcg11/efffdffffff7df5f73dfdfbff",
  "fffb3fffb9bg35/bg40/dfdffffefffdfffffcdffffffefffefeg21/efebffffffffcfeeffffffffedefff",
  "ffffffeg17/dg13/bdefcdf9ffffag25/afafafffffffcfcffcfffffadffdg25/affcdfc3ffffffffbbfbf",
  "fbefffffff9f97bg43/5fd77fffffffffbg12/bff5fdg15/bfffeffbffafdfffag19/77g10/bfffbfdfff2",
  "ffdffeg20/bffff5g221/dffffcf9dbbdf9f9fdffffff8ff9g41/bbfdfddfdg21/dfdg15/777g36/77f7f7",
  "g31/7eff7g14/efe7g108/affffffffbffeg11/8ffdg20/bffbffffffffcfffffcff9g29/dffeg113/bfff",
  "fcffff77fffffffbffafbfffag31/bfcfaaffff2175cf6fffffff77fff1fffffffbfffff7ffecfffff5fbf",
  "bbdfffffffbfff7fff9ag20/3ffb7g11/6fff3a7f5f5f7fffffff7fffdg25/9bf3db9fbb9ffffffff8fbg1",
  "9/7ffb2fffffff1f8faffffb2eg12/dfeg15/5fcfffffffe3fff7f5ffffedg33/763g10/e4fff57ffff57g",
  "12/2fffffffffdf4g13/7ff77ffffff7g29/77f777ffffff7ffff7fff575f7f777g24/d7fdg15/beffb7ff",
  "ff7efeg39/effff26feff7ffffff77fff3g12/7ffff7ffff7cffffffafcfbfeffff7cfeg21/afaf37fffff",
  "fcf9fb1fff332c7fd75g19/bf1ffffffffafff6afffffdafefa9ffffffdfag21/efff67g30/dfeff0g11/8",
  "dfffefeffffcffffffedcffdffffffffcdg20/eg11/efdffffffffdefeffdffffffffeffdg126/"]

/-- Packed bitset 7 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask7 : Nat := sunMask% [
  "g126/ebfbg43/eeff9fcg12/effffdg11/efffdg17/bfffffbg90/eg10/dg36/eg12/eg54/efeg45/cfcg4",
  "1/cdff7g25/dg75/5fdg15/bfffeffbffffffffeg20/7g14/bfdg30/bg239/9f9g53/bg29/dfdg54/7ff7f",
  "7g31/7eff7g14/efe7g108/ag11/eg38/bffffffffcfffffcff9g29/dffeg113/bg18/bffffffffbg35/be",
  "fffffdg31/7fffcg19/bffffffffag20/3ffbg12/7fff3g15/7fffdg31/9fbbdffffffff8g21/7ffb2ffff",
  "fff7fafbffffffeg12/dfeg15/5fcg19/edg33/767g11/5fff7g19/7g11/5g55/7f777g11/7fffdg32/d7f",
  "dg16/efff7ffff7ffeg57/77fff7g12/7ffff7g12/bfffbffffff7g28/77g11/7fff3f6g25/bf9ffffffff",
  "afff6fffffffafefadffffffffag21/efff67g30/dfeff5g11/cffffefeg11/edcffdffffffffcg21/eg11",
  "/efdffffffffdg14/effdg126/"]

/-- Packed bitset 8 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask8 : Nat := sunMask% [
  "g130/eg39/affefffdfcg14/bg249/efeg33/ag11/cfcffcfffffeg32/cffcbg11/bg73/bg15/dfdg19/ef",
  "ffffeg43/dg262/cfffffffffdfdg83/dg222/ag11/eg35/bg11/dfffffcffdg146/bffffcg16/eg37/bff",
  "ffefffffdg17/dfffffffbffffffffecfffffdg43/bg15/eg23/dg35/dg42/9f9g21/dg17/dfdg20/dg47/",
  "dg35/dg75/dfdg30/dffdg15/beg51/eg53/bfffbg31/bg11/dg10/eg36/ag11/afefadg30/efffeg31/df",
  "fffdg16/efeffffcffffffedfffdg30/eg11/efdffffffffdg17/dg126/"]

/-- Packed bitset 9 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask9 : Nat := sunMask% [
  "g126/ebfbeg27/eg15/effdfcefffedffffffeffffeg11/efffdffffff7g10/bfffffb3g89/eg17/eg29/e",
  "g23/eg43/efefffffffag25/efag21/dg31/cfff7g71/7ff77g25/dfdg15/bfffeffbffag25/77g16/dfff",
  "fffdffeg25/dg234/9f9g53/bffdfddfdg23/dg55/7f7g33/7eff7g14/efeg109/ag11/eg38/bg14/cff9g",
  "32/eg113/bg70/975g33/cg49/bffbg20/dfdg13/dg35/dg30/7ffb2g31/dg17/dfdg19/edg34/6g16/7ff",
  "fff77g12/2g11/4g55/7f77g16/5fff7f77g25/dffdg15/beffb7ffff7g42/effffa6feff7ffffff77fff3",
  "g30/afffbfeffff7g24/efff7g18/3e7fd77g19/bfbffffffffafff6fffffffafefa9g30/efff6g31/dfef",
  "f0g11/8ffffefeg11/edcffdg30/eg22/deffffdffffffffeffdg126/"]

/-- Packed bitset 10 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask10 : Nat := sunMask% [
  "g170/affffffdfcg14/bg26/dfffffffdg91/dfdg120/efeg33/ag11/cfcffcfffffeg32/cffcg26/dg75/",
  "dfdg332/cg11/dg81/dfdg110/efeg109/eg11/eg35/bg11/cfffffcffdg29/dg116/bffffcg22/ag31/bf",
  "fffefffffdg17/dg16/eefffffdg22/ag20/bg39/dg35/dffffffff8g33/9faffffffffeg12/dfeg15/dfc",
  "g20/dg47/dg33/dfdg75/dg52/eg11/eg86/effffffbfffbg31/bg22/eg25/bg10/bg11/afefadffffffff",
  "ag57/dfeffdg12/dfffefeffffcffffffedfffdffffffffcg21/eg11/efdffffffffdg14/effdg126/"]

/-- Packed bitset 11 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask11 : Nat := sunMask% [
  "g108/9ff9g15/bfbg20/8ffffffbag15/cffdfcffffffefeffeeffffcfffffffbfffefffffffff7g11/bff",
  "fffbf7ffag12/7f7fff3f6feeg16/7bff6fff7f7fffffeg15/7f7ffffffcffdefffffffbfddfffbfffffff",
  "fefffffffffdfffcffdg20/c9fdfffffdeg12/eg152/dg19/6ff6e7g20/57777fdeefeg14/eg13/defffff",
  "ffbffdfd7bffb7ffffafffffffddfffd1fffb576ff67g12/d9fdaff7fd6dfcffff9eg10/5bfdf5g222/dg1",
  "2/9f9bg19/dffffdbfffbeg21/9bfdfcdfdcfcffffffffeffffffdffdfdffffff7f73eg34/7g26/7f3f2g1",
  "2/ef66ff6g126/affbffffffffbff9fffbg16/ddffff9ff9fffffbg14/c9f9ffffffffecffff9g14/dg23/",
  "bfffffbg15/777ffbg25/77fff7g10/bf3g21/bg12/ddffdfbg16/77fff5affffcf6e7feg12/e9fffd67cf",
  "f7feeffcg12/7eg38/ag20/bffbg16/deffffdfdfffffdfffffdg30/b9fbbdg24/1ff9e47efb2g13/7bff2",
  "6fffffffddfed5e7fffffffff7bfbf6g23/dg28/ecfff726g15/77ffff76ffffffcfffffcg11/6g25/bfbg",
  "15/7777ffff9bff3373g13/71313ff7777fffffffffbfffffffffdbf9g21/bfbff7ffbf7ffag10/77ff7g2",
  "4/6b3ff66f6ff7fefffef7fff7ffffff7bfbf6ffffffff75ffffffffbfd9bffbfbf7ff0fbffffffff75777",
  "bfff37f22337g13/37337e7fd77fecg16/bf9ffffffffaf7f6fffffffbbffbdffffffff2feffffffff77ff",
  "7efff64e7ff66g31/72ff4ffffffdbfff4ffffffeg12/ddffdffffffffcfffffffff777ff7fffdf667eg16",
  "/dfffdefedfdfccffff66ff5g126/"]

/-- Packed bitset 12 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask12 : Nat := sunMask% [
  "g129/bg27/bg16/eg17/effffefffffffbfffeg21/bfffffbg23/bg21/7g59/bg47/bg21/eg198/7f7g45/",
  "bfffff7bg22/bg30/7fffffeg16/7bg239/bfbg62/efeffffffffeg57/7g26/7g18/6effeg249/bfffffbg",
  "15/777g29/7fff7g12/7g57/77ffffbffffff6g16/ebfffff7efffffeg16/eg59/bg71/bfbg29/bfffefbg",
  "33/eg11/bfbfeg81/7g51/bg17/777g26/7377ffff77g21/bg120/7g23/6g11/7g10/a7bg16/7bffffffff",
  "feeg16/bfbg10/7fffffffffbbg71/77g10/bg36/efffffffff7f7fffffffff67g22/efeg10/66g129/"]

/-- Packed bitset 13 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask13 : Nat := sunMask% [
  "g129/bg28/eg15/eg17/effffefffffffbg25/bfffffbg23/3g21/7g116/eg12/eg172/efffe7g20/7ff77",
  "g43/bffffffbg22/bfffbf77g26/eg260/bfbg30/beg22/bg122/7eff6g126/eg65/eg149/bg41/bffffeg",
  "18/efffff67g83/bffbg17/eg50/bffbg25/7ffbe67ffb2g102/effff2g17/7ffff77g12/eg11/7g25/bg2",
  "9/3f73g14/3ff3ff7f77g20/bg23/bffff7ffff7g42/ebffff6feff7fffffff7fff7fffffffbfff7g18/bf",
  "ffbffbfbg20/bfffbff3ef3g14/3ff3fe7ff7g20/bfbffffffffbg11/bfffbg30/7ffff7g36/7g18/eg46/",
  "eefeg21/eg13/eg129/"]

/-- Packed bitset 14 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask14 : Nat := sunMask% [
  "g129/bg20/bfffffffeg15/eg17/effffeg33/bfffffbg23/bg21/7g52/bg76/eg177/7g20/7f77g44/bff",
  "fff7bg22/bg294/bfbg26/bg65/7ff7g35/7g45/7effeg249/bfffffbg15/77fffbg41/bf7g57/77ffffbg",
  "24/bfffff7g22/7g60/bg241/7g51/bfbg15/777fffffbfff377g14/73ffffff77g23/bg119/7ffffffffb",
  "ffbfffbfbg15/777ffbffffff363g15/37fffe7g25/bg20/bbg35/7g35/77g21/eg35/7g12/7eg21/efeg1",
  "0/7eg129/"]

/-- Packed bitset 15 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask15 : Nat := sunMask% [
  "g127/bfbg28/eg15/effdfcg12/effffcfffffffbfffeg21/bg10/bg18/3g21/7g55/dg59/dg191/7g20/5",
  "f77g44/bffffffbg22/3ffffff7g16/d9g29/bg226/dg12/9f9g31/eg24/dfddfdg21/dfdg91/7effeg126",
  "/ag18/bg25/9fffffbg14/c9f9g14/dg14/dg116/bg18/bg22/affffcg18/effffd67g83/bg25/dg13/dg3",
  "1/9fbfdg24/bff9fcfffbg15/bfffeg12/dg40/dg29/dfff7g17/7fffff7g99/5f7ffff77g45/bffff7fff",
  "ffffag39/effffe6f6g10/7g36/dg11/eg22/3ag18/3fff7fdg21/bf9ffffffffag11/bffffdffffffff2g",
  "15/effffceg37/6ffeg11/cffffffeg12/ddffdffffffffcg18/dffefeg16/dfffdefeffdffffffffeffdg",
  "126/"]

/-- Packed bitset 16 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask16 : Nat := sunMask% [
  "fff5f5fdfffdf5ff7ffff77ff7ff77g13/7777fffff75g11/dfff5fdg33/df5ffbf7dff7b7dfb99fffbfbf",
  "ff77f7g20/bff7fffffffff1ffffff9fdg13/73ffdfffffffffdfff75fffdffdfdf557fdb5bbfffffbfff5",
  "5g17/33g16/3g39/df7dfdfffdfffdfffffffdfffffffffdg23/dg17/dfdg29/dfffffdffffbffdbfffbdd",
  "dddfdffffbg21/bfbf9dffbg51/ddfdfff7f77ff7775ffff77fff7fff5ff7g14/7f77g21/7f7g27/7f7df5",
  "ff7g12/9ffffffbffbfffff3g13/3fff3fd5ff3fffffffdfffbfddg20/3ffffffffbffbfffffffdffdff5f",
  "57755fddf57ffff7ffdf7g13/7f7f77g40/7g10/7f75f5df5g111/d75f1fb7ff9ff35ffff77f5fff7g13/7",
  "ff77f3fb3g16/bg15/7ff3ffffffffbf9fdg12/7ff777ffffff7fff7g25/7ff7f7g15/7g15/7ff77g13/7f",
  "ff7fff9f75ffbf75bf93ffffbf7ffff77g12/7ffffffffb77g12/dbf9f7g12/5fff3g11/b7dffdfffffbff",
  "bffbfffffbfffbg25/bffbffbffffffffdfffffd9f9g14/dg14/dg116/9ffbffbg11/7bf33ff7ff3g13/bf",
  "fbbg15/dfbfdg12/bffff57ff7g13/57dfffffb1fff37337fffffffbf3fffdffbg14/7777ffbffbg16/3f5",
  "fffffffbbfffffbfbdfffffffffbf5ffffffbfbbffddfffdd99bbdffffffff9g15/bfbbfffffbbdfffffff",
  "fbfbff9f9fffffffffbbfffdffffdg12/dfdffffffffdf3f7f5f7ff75g33/777g11/dfff5fffffffffbfff",
  "ff7fff7fffffffff5f5fffffffffdffff77f7g11/7g20/7fffdff777ffffffff7ffffffdg29/7g15/bffff",
  "f7fff77ffff7f7fff7g12/bfffffbbg34/77fff7g12/7f7ff7fff77ffffffff3ffbffffff7g28/77g10/bf",
  "fff3f7g16/bffffffffbf3b7ffffffffbf7fff7ffddfffbdffffffff3g21/dfff77g26/bfffdf7f75g10/b",
  "fdf7ffffffffd7f77f7fddff5ffffffffdff7g14/7ffffdg10/7fdffffff5g16/7ffdg12/7f7ff7g108/"]

/-- Packed bitset 17 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask17 : Nat := sunMask% [
  "fffffdfffffffdg39/7g11/dfffffdg35/5ffbffdfffffffbg48/bffffffbfdg14/bffdg23/dfffffffdfb",
  "g10/dg80/dg110/bffdg42/bg55/dffdg18/7fff7fffdg75/df5g332/dg11/dg83/dg24/7fff7g25/7ff7g",
  "33/7g17/7g17/bfbbg52/bg86/bg11/dfffffdffbg146/bg17/7fff7fffff7g33/dfbg19/77g17/7g32/bg",
  "20/bg21/dg17/dg143/dg33/7f7g11/dg19/7fff7fffffffff7fdg57/7f7g138/77fff7g12/7f7ff7ffff7",
  "g11/bffffff7g45/bg27/bf3g12/7g11/bdffffffffbg62/7g12/dg10/dfffffffdfffdg71/dg126/"]

/-- Packed bitset 18 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask18 : Nat := sunMask% [
  "808fffffff31339f59199f4c44ef60038f74d6df0f02cff001af1b51dff8898f04008f4444cf80f18f8000",
  "8faed8cff0f0afffffff8c88ffffffffb999ff99f9ffccceffeeeeffeefeff888ffff8abff99f9ff88f9ff",
  "8f88ffffffffc88fffccccff8cc8ffaaaafffffffff129affffffff339fff939bff46feff02aaff47efff0",
  "2afff069afff79fff8a9aff028aff4eceff0f8aff2a8aff468efff28afffffffa880ffffffffb911ff9911",
  "ffcc44ffe8f2ffecd6ff9800ffffffff9951ff8989ff9911fffc44ff8880fff8f0fffc4aff8800g129/555",
  "ffffffff5d75ffecdeffecdefffffffff4f5ef5d75fffcfdefffffff4474efc6f4ef555fff4454efccdcef",
  "ffffff544ccfffffff39f99f19599f444cef610e8f6c5edf000fdff009af1959dfa9898f0f489f444ccfc4",
  "cccf4f5ccf0448cf1018ag25/19919f5cc4ef70828f74d7df9889fff091af19d1ffbfafaf50f08f54d5cf9",
  "4808ff8848f1cc0cg13/9988g14/1911fffc44ff7f02ff7f56ff1810fffa01ff1951ff9889ff1f00ff5c4d",
  "ffdcc4ff18f2ff1ccfff1800ffffffff88888fffffffb9999f9f999fdcccefe8ca8fecdedf8888cff889ff",
  "bbfbffffffff88888fccdccf8a88af88f88fffffff8888afffffff40058fffffff71119fd999ffffffff60",
  "f39f6657ff5111dff101bf5f51dfc8898f41098f4445cfc0859fc0058f4441cfc281afffffff44ffdfffff",
  "fff555df5dd5dff666fff546df6456dffffffff44fff5d55dfccfddfffffffdcccdfc4c4df4444df4444df",
  "4444g116/00808fffffff31119f99319fc4f4ff60428f6456df0f20cff009af1951ffc8998fc5f4cf4464c",
  "f8f80af000f8f1444cf0080ffffffff3048ffffffff71519fb9fb9fe644ef6442cf66ffdf2050eff04g15/",
  "60428ff444dfa0e08fffffff6440cf2460afffffffca8cafffffffbbbfffdfdfffcfccffebfeefeedeffff",
  "fffffb9dbfffffffbaafaf8a8eaffeccefffffff8a8caf8eccefdb9dbfffffff89898fffffffb9999f9999",
  "9fccccefe88a8feffedfc8f8cff999bf9bd9dfffffffacff8fffccfff888ff88888fcdcccf99bbbfffffff",
  "4f4fdfffffff7fd5df1f159f4f44ff6f069f7f56df0f04ffff27ff3ff7ff8f8d9f1f1f9f4f44df8f949f1f",
  "159f0f44ff2f6ebg26/9739ff466ef702a8f6676dfe032cff023af7973dfe8ab8f60228f4c66efc4a28fc0",
  "a28f4462cf406aafffffff0004cfffffff3111df1911df6cf4ef7913dfe456df0040cfffffff1951dfaaab",
  "ef0001cffffffff0c0cff88acf4444cf0000efffffff0908ffffffff3d199f39f99f4d4cef6a2aff6c5fdf",
  "0ff8cff809bf195fdfcf898f08488f4c4ccf988a8fffffff8cc8df0808afffffff1111bfffffff31119f5d",
  "55dfffffff7313bf7ff7ff1191dfff77ff1951ff9999ff13999f5555dff1939f1111df1551df1111bfffff",
  "ff6455ffffffff755fff7d55ff65c5ff644fff645ffff667fff447ff7d55ffeccdff64cfffefedfff4c5ff",
  "644fff6445g14/0020afffffff3131bfffffff446fefecaaafffffff0020eff031afffffff8fe9af88bfff",
  "446cef80e0aff8a8af8460ef00a8ffffffff"]

/-- Packed bitset 19 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask19 : Nat := sunMask% [
  "8fffffff31339f19119f4444ef60038f7456df0f02cff001af1b51dff8898f04008f4444cf80f18f00008f",
  "aed8cff0f0afffffff8c88ffffffffb999ff99f9ffccceffeeeeffeefeff888ffff8abff99f9ff88f9ff8f",
  "88ffffffffc88fffccccff8cc8ffaaaafffffffff129affffffff339fff939bff46feff02aaff47efff02a",
  "fff069afff79fff8a9aff028aff46ceff0f8aff228aff468efff28afffffffa800ffffffffb911ff9911ff",
  "cc44ffe8f2ffec56ff9800ffffffff9951ff8989ff9911fffc44ff8880fff8f0fffc42ff8800g129/555ff",
  "ffffff5575ffecdeffecdefffffffff4f5ef5d75fffcfdefffffff4474efc6f4ef555fff4454efccdcefff",
  "ffff544ccfffffff31f99f19599f444cef610e8f645edf000fdff009af1959dfa9898f0f489f444ccfc4cc",
  "cf4f5ccf0448cf1018ag25/19919f54c4ef70828f74d7df9889fff091af19d1ffbfafaf10f08f54d5cf948",
  "08ff0848f14c0cg13/9988g14/1911fffc44ff7f02ff7f56ff1810fffa01ff1951ff9889ff1f00ff5c45ff",
  "dcc4ff18f2ff1c4fff1800ffffffff88888fffffffb9999f9f999fdcccefe8ca8fecdedf8888cff889ffbb",
  "fbffffffff88888fccdccf8a88af88f88fffffff8888afffffff40058fffffff71119fd999ffffffff60f3",
  "9f6657ff5111dff101bf5f51dfc8898f41018f4445cfc0859f40058f4441cf4201afffffff44ffdfffffff",
  "7555df5d55dff666fff546df6456dffffffff44fff5d55dfccfddfffffffdcccdfc4c4df4444df4444df44",
  "44g116/00008fffffff31119f19319f44f4ff60428f6456df0f20cff001af1951ff88998f45f4cf4464cf8",
  "f80af000f8f1444cf0000ffffffff3040ffffffff31519fb9fb9f6644ef6442cf66ffdf2050eff04g15/60",
  "428ff444dfa0e08fffffff6440cf2460afffffff8a8cafffffffbbbfffdfdfffcfccffebfeefeedeffffff",
  "fffb9dbfffffffbaafaf8a8eaffeccefffffff8a8caf8eccefdb9dbfffffff89898fffffffb9999f99999f",
  "ccccefe88a8feffedf88f8cff999bf9bd9dfffffffacff8fffccfff888ff88888fcdcccf99bbbfffffff4f",
  "4fdfffffff7f55df1f159f4f44ff6f069f7f56df0f04ffff27ff3ff7ff8f8d9f1f1f9f4f44df8f949f1f15",
  "9f0f44ff2f66bg26/9739ff466ef70228f6676df6032cff023af7973dfe8ab8f60228f4466efc4a28f4022",
  "8f4462cf4062afffffff0004cfffffff3111df1911df64f4ef7113df6456df0040cfffffff1951dfaaabef",
  "0001cffffffff0c0cff88acf4444cf0000efffffff0908ffffffff3d199f39f99f4d4cef6a2aff6c5fdf0f",
  "f8cff809bf195fdf8f898f08488f4c4ccf988a8fffffff8cc8df0808afffffff1111bfffffff31119f5d55",
  "dfffffff7313bf7ff7ff1111dfff77ff1951ff9999ff13119f5555dff1939f1111df1551df1111bfffffff",
  "6455ffffffff755fff7d55ff6545ff644fff6457fff667fff447ff7d55ffeccdff644fffefedfff4c5ff64",
  "47ff6445g14/0020afffffff3131bfffffff446fefecaaafffffff0020eff031afffffff8fe9af88bfff44",
  "64ef80e0aff8a8af0460ef0020ffffffff"]

/-- Packed bitset 20 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask20 : Nat := sunMask% [
  "ffe7g14/7f7fff6e66ffefffff77f7ff7f77fff667ff7g11/677fff77g16/eg19/eeg17/bg20/bfffffffe",
  "bfffffbffffffffeg11/efefffeg36/bfbfffbfbfff7eg16/7fbg21/3fffff7fffffaffffffeg24/afffff",
  "fffbffbfffbfbfffeeeffeg11/bffbg28/eefffffffffbfffffffag171/6ffff7f7g15/777efffeg13/eg2",
  "6/bbffff7b7fff777g11/7fffb77g10/b7fffffffffbffffff76efffeefffffffff3fffff3f7g119/eag16",
  "/73ffff66ffffefff7fffffbffbffffffff3f77ffffffff3f7g11/efff3fffff3fffff3ffbg21/bfbg14/e",
  "fefffffffffbfffffffebffbbfbg20/afeg29/e7g26/efffff7ff7g14/7ff3ffffffff6g13/efffe6eg39/",
  "7ffffff77fffffffff777g10/7g34/777fff7fffff7f7g132/bfffff3fff7g10/7f77ffbf73fff7fbff7f7",
  "7fffffffff7ffff777fffbfffff377fff3g19/eeg21/6f6ffffffff77g11/26g15/ebfffff767ffffeffff",
  "fffff6ffeff3f7g12/eg20/efffffeg18/bg16/eg17/eaffffeg83/eg12/effffeeffffeffeg32/7g11/eg",
  "11/bg11/3ff7ffffffff3fffff6ff7ffafffff3fffff3g36/b73fff777fffffffff777fffffbg28/77g14/",
  "7ffbffff7bg118/7bffffffffbffbff7bfbff6f6effefffff7f7fff3ffbfffa6bff3b7g10/b7fff6ffeffb",
  "eefffffffffaffaff3f7bg10/7fffffffffbbffffff7g22/7g12/7g28/b7g11/7g11/7g15/7f7fff67e7ff",
  "efefff7f7ffff77ffff767ff7g17/efeg10/66g129/"]

/-- Packed bitset 21 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask21 : Nat := sunMask% [
  "g18/7f7g21/7f7g21/6f7fff7g56/bg20/bg14/bffffffffeg11/efffffeg143/bffffffffbg20/bg31/eg",
  "18/bg176/7f7g18/eg44/bfffff7f7g17/7fffbf7g11/7g18/effffefffffffffbfffff3f7g120/bg16/73",
  "g14/7fffffbg13/77ffffffff7f7g11/efff3fffffbfffff3g53/bg11/bffbg176/7g65/7f7fffffffff7f",
  "7g138/3g17/7fffff7g10/77g16/7g11/7g87/eg13/eg17/7g201/eg41/7g35/3ff7ffffffff7ffffffff7",
  "ffafffff3fffffbg37/73g16/7g35/77g17/bffff7bg226/7fffffffffbfffffff7g65/7g23/7g15/7f7g1",
  "5/7fffffff7fffffffff7g31/7g129/"]

/-- Packed bitset 22 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask22 : Nat := sunMask% [
  "g129/bg20/bg14/bffffffffeg11/efefffeg38/bg29/bg21/7g52/bg62/eg196/7g63/bfffff7g23/bg12",
  "/bg17/7feg185/bg11/7g63/bfbg26/bg68/7g32/7ff7g17/3ffffffff7g18/6eg252/bfffffbg14/7f7ff",
  "fbg30/77fffffffff3f7g57/77g29/bfffff7g22/7g77/eg126/eg76/bff7g17/7ffeg49/7bg15/777ffff",
  "fbg28/77g23/bg118/7bffffffffbffbff7ffbg14/7f7fff3g11/bf7g10/b7fff6ffeffffeg15/7ffbg10/",
  "7fffffffffbbg42/7g29/7g23/7g33/7g35/efeg10/6eg129/"]

/-- Packed bitset 23 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask23 : Nat := sunMask% [
  "g68/7g96/bffffffffeg11/efffffeg38/bg51/7g55/bg59/eg17/ag197/eg17/eg27/bffff7g36/bg19/e",
  "g20/7g175/77g10/7g52/bfbg128/7ff7g299/bg22/7g17/7g17/7g10/77g101/efffffffffefffffff7g9",
  "4/effffeg83/eg17/eeg79/7g17/7ffeg66/7g37/7g17/bfffffbg226/7g10/bg42/7g29/7g11/7g11/7g1",
  "5/7f7g53/eg11/7g129/"]

/-- Packed bitset 24 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask24 : Nat := sunMask% [
  "g20/7g28/7g18/7ffff7g55/bg20/bg14/bffffffffeg11/efefffeg44/bg23/bg74/bffffffbg245/6fff",
  "f7f7g15/777ffffeg40/bfffff7b7g21/bg12/b7g16/76efffeeg15/3g122/ag41/bg10/77g10/7g11/eg4",
  "0/bg28/bg11/bbfbg53/7g32/7ff7g17/7g26/e6g106/7f7fffffffff7g140/3g17/7fffff3fff7g23/77g",
  "11/7g24/eg32/77g11/6g16/ebfffff7e7ffffeg214/efffffeg76/3ff7ffffffff7fffff6ff7ffefffff7",
  "g42/b73g15/777fffffbg28/77g23/bg118/7g35/7ffffffbfffe7fffff7g11/7ffffffefffeeg18/bg10/",
  "7fffffffffbbg72/7g23/7g33/7f7g10/7ffff7g17/efeg10/67g129/"]

/-- Packed bitset 25 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask25 : Nat := sunMask% [
  "feg14/bf7g23/7g11/7g11/6eefff7fffffffffbg26/eg55/bffffffffefefffffffffefffffeeg23/3g13",
  "/bg27/7g23/3fffff7fffffbfaeg26/eg11/bfbg57/eeefffbeffffafbfffffbfffffbg188/6e76efeffee",
  "g38/bffff7g17/7ffffff7g11/bg10/efffff66fefffffeff6fffff7fffff7g78/effeffeffffffffeg61/",
  "7g19/73ffffffff7f7g12/effffffff7fffff7ffbg21/bfbbg38/bfbfffffffffbg17/bfbg21/6g11/bfbb",
  "g19/7ff7ff7ff7ffffffff7ffbfffffffff3g11/bffbg43/7g35/7g29/77ffff7fffff7f77g129/bffbg21",
  "/77fffff7g10/77fffffffff7ffeff666efffefaff37g23/6g63/efeg11/efffffffff7fffffff77ffffff",
  "fffeg83/eg103/effeeg40/7g35/7ff7ffffffff7ffffffff6ffeffeffffffff7ff7g34/7g16/77ffff777",
  "g26/7f77fffffffff3f3ff7ff3ffff7bg225/37g10/bffff7f7g21/7ff7ffffffff7f77fffffffff7g13/b",
  "bffb7fff7ff3ff7f7bg10/7g15/7f7g24/7ffffffff7ff7g26/7f7ffffff7g27/bfbbg25/7777g26/6f6ee",
  "ffffbbg10/7g14/"]

/-- Packed bitset 26 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask26 : Nat := sunMask% [
  "g42/7g11/7g11/7fffff7g92/bffffffffeg11/efffffeg38/bg27/7g23/7g13/eg41/bg59/efffffffffe",
  "fffffffbg197/efffffeg44/7g24/7g31/efffffeg170/7g19/77ffffffff7f7g12/eg14/7ffbg23/bg41/",
  "bg51/6g13/bg20/7ff7ff7ff7ffffffff7g137/77g10/7f77g154/7g17/7g10/7fffffffeffffeffff77g2",
  "3/eg63/eg13/eg17/77fffffffffeg83/eg103/effeeg79/7g17/7ffeffeg11/7g34/7g16/77ffff777g26",
  "/7ff7fffffffff7fffffff3ffff7bg226/7g39/7g11/7f7g10/7g18/7fffffffff7f7g11/7g15/7f7g24/7",
  "ffffffff7g31/7ffffff7g29/bg26/7777g29/efffffbg11/7g14/"]

/-- Packed bitset 27 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask27 : Nat := sunMask% [
  "g42/7g11/7g11/6fffff7g92/bffffffffeg11/efffffeg205/efffffeg12/bg194/7f7effeffeg44/7g17",
  "/7g38/efffffeff7g11/7g155/7g19/77ffffffff7f7g27/7ffbg23/bg41/bg176/7g65/7g11/7f77g154/",
  "77fffff7g10/77g17/7g10/7g23/6g63/eg13/eg17/77g197/effeg41/7g35/7ff7ffffffff7ffffffff6f",
  "feffeg11/7g52/7g33/7f77g23/bg226/7g15/7g23/7ff7ffffffff7f77g28/7ffffff3g16/7g15/7g26/7",
  "ffffffff7g29/7f7g36/bg56/7f7ffffffbg26/"]

/-- Packed bitset 28 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask28 : Nat := sunMask% [
  "g18/7g17/7fffff7fdfffffdfffffdfffffcfff6fefff7fffffeg31/88g17/9g14/effeffbfbg12/9ffeff",
  "fffef88ffffffffef8fffefffffbff9ffafaeg10/adg16/b9g17/effffbbfffffdfffff9ffffefffffacff",
  "fffcfffff8g11/9ffffacg10/cfffffffffbfffffbfdg15/efdfffffdfffffffffbfdfffefcg11/eg17/df",
  "ffefcg153/efdg15/7g17/7ffeffefffffffdfff7fffffefdeg10/ccffffffff3fffff3fd9g14/efdeff3f",
  "9fffff9bff7fdbffffffff7fd9ff7fccffefccff6fdfff3fdfffbf9cg26/7ff7g14/7ff7fffffdfffff5ff",
  "7ff5ffffffff7ff4ff7ff5fffff4ffffffff7ffdg16/c8g14/7fd1g14/7fdfffbfd9ffffffff3ff1ffffff",
  "ff7fe0ffffddffffe4ff3fffff3fdfff3fc0g10/ddffffffffbfffffffddg16/dfffbfbbffff99ffbffbg1",
  "6/ddffffffffbg13/ddg10/c5g16/ddg14/efd7g17/7ffefefffffcdffffffffefc5ffefdfffffdfffefcg",
  "27/7fdg29/dfffffffffeg13/dcffffffff6fffff7fddffefdcg137/1g16/d7ffffb1fffff9ffffd1g11/5",
  "fffffdffff9fffffbg23/cag14/bffbg14/6fffffbfd1ffffdg15/efcfffffc4ffffeg12/dffffe4g10/ae",
  "ffffffffbfffffffdg17/dg12/dg10/efffeffffffffdffffffffaf9fffffddffffddg10/b9g14/bf99g23",
  "/9fffff9ffbfddg16/dcffff9cffffdfffffddffbfbbg20/7fffff3ff7g20/7ffffffff7ff3ff7ffefffff",
  "7fffff6ff6ffaff6ff3fffff3g38/3g17/7ffffbbg20/7fb3ff7ff7ffffbfffffbfff7ffbff7ffbg11/cff",
  "ffffff3fffff3f91g14/efd6fffff5g10/d3ffffffff6fc5g10/c4ffff9fff7fddff2fa2g10/aag41/bfff",
  "fbbg10/efffffefffffeeffffaag11/bffffaag10/bbffffffffbffffffff5g17/7ffbfb1fffff7ffbff1g",
  "10/b9fffff5ffffb3g11/9ffffbbg11/5ffffffff7g23/6fdg11/dfff7g11/7fdfffefefffffcfffefdfff",
  "7fddg16/e4ffffffff7g29/7ff7g14/efffffefffff7fffffefe6g11/dffefecffffffff"]

/-- Packed bitset 29 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask29 : Nat := sunMask% [
  "g110/8eg17/bg14/effeffbfbg15/efffffffaaffffffffefffffeffffffffbg124/cg15/bfdg15/efffff",
  "ffdg11/dfffefcg189/eg49/dg12/eg20/bffffffffbg20/bfdg11/dg12/bffffcfffefffffefdffffffff",
  "fbf9eg77/eg41/eg38/bffbg50/bffag244/dg53/dg23/dg138/bg22/bbg10/dg29/bg23/eeg14/bffbg22",
  "/dbg22/eg29/eeg10/aeg16/dg41/eg21/ef9g39/bf9g30/bffffdg17/dg21/bffbg26/bg41/eg11/eg11/",
  "bg44/bg22/bbg40/bg180/bg10/eg18/bg11/bffffeg153/eg35/eg11/efdg120/effffffff"]

/-- Packed bitset 30 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask30 : Nat := sunMask% [
  "g44/dfffffdg59/cdg17/bg20/bg25/ddffffffffefafffeffffffffdffafag53/bbg22/bg29/aeg10/cff",
  "fffffffbg25/dfffffdg29/eg213/7g25/deg20/bfffff7g19/dfff3f9g23/ddffffccffffcg11/dfffbf9",
  "cg118/c8g32/7fdfffbff9g20/7ff3g14/3fffff7fdfff3fcag118/c5g34/d7g28/dg11/cfffeg11/efcg5",
  "9/dg23/ddffffffff7fffff7ffdffffddg137/3g16/d7ffffb9g23/5fffffdffffbfffffbg23/ceg32/7ff",
  "fffbfd7ffffdg17/dfffffc6ffffeg17/eg60/dg23/dg23/dg53/9fffff9g28/9g11/ddffbfbbg26/7g47/",
  "7fffff6ff7ffafffff3fffff7g38/3g17/7ffffbbg29/7g10/bfff7ffffffffbg161/bffffbbg23/effffa",
  "g17/bbg10/bfffffffffbg85/bg45/7g35/efeg141/"]

/-- Packed bitset 31 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask31 : Nat := sunMask% [
  "g18/7g17/7fffff7g19/efff7fffff7g37/eeg17/bg20/bg14/bg20/efffffeg85/eg81/eg25/eg11/eg19",
  "5/7g17/7g47/bg29/bg11/7g19/efffffeeffffffff3fffffbg92/eg28/eeg17/3g14/7fffffbffbg11/3f",
  "fffffff7g13/efffffffff3fffff3ffbg50/bffbffffffffbffbg26/bg149/7g65/7fffff7g146/7g17/7f",
  "ffff7g11/7g52/eeg70/efffffeg18/7g197/eg38/7fffff7g32/7ff3ff7ffefffff7fffff6ff7ffaffeff",
  "3fffff3g38/3g23/bg26/7ff7g23/bg178/eg17/eag11/bfffffbg20/bffffffff7g23/7fffff7fffff3g3",
  "5/bfffffbg11/7ffffffff7g23/6g17/7g17/efefffffffffeg26/7ffffffff7g29/7ff7g26/7fffffffee",
  "g26/"]

/-- Packed bitset 32 in the quad geo2r00pos x certificate. -/
noncomputable def certificateQuadGeo2R00PosXMask32 : Nat := sunMask% [
  "g44/dfffffdg27/eg31/9bg17/bg14/eg23/eg17/efffffeg68/bg64/cg17/dg23/dg15/eg254/eg10/cef",
  "fffffffbfffffffdg21/bfdfffff9g18/bffffcfffefffffeg11/bf9eg77/eg41/ag38/bffbg50/bffag11",
  "8/eg33/eg23/efeg15/efffffeg13/eg69/eg23/eg14/eg137/bg22/bbg40/bg23/eag17/bg14/efffffbf",
  "dbg52/eg11/bg17/dg41/eg23/bg23/bbg16/dg24/bfffffbg44/bfbbg68/eg11/efffffafffffbg44/bg2",
  "2/bbg23/bg16/bg12/bg11/effffffffbg26/eg58/eeg58/bbg10/eg11/eg35/bbffffffffbg85/bbg44/e",
  "g35/efeg35/eeg56/eg47/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R00PosXMask0
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := (sunMask% ["g2592/"])
private noncomputable def m5 : Nat := (sunMask% ["g2592/"])
private noncomputable def m6 : Nat := certificateQuadGeo2R00PosXMask1
private noncomputable def m6c0 : Nat := certificateQuadGeo2R00PosXMask2
private noncomputable def m7 : Nat := certificateQuadGeo2R00PosXMask3
private noncomputable def m8 : Nat := (sunMask% ["g2592/"])
private noncomputable def m9 : Nat := certificateQuadGeo2R00PosXMask4
private noncomputable def m10 : Nat := certificateQuadGeo2R00PosXMask5
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := certificateQuadGeo2R00PosXMask6
private noncomputable def m13 : Nat := certificateQuadGeo2R00PosXMask7
private noncomputable def m14 : Nat := certificateQuadGeo2R00PosXMask8
private noncomputable def m15 : Nat := certificateQuadGeo2R00PosXMask9
private noncomputable def m16 : Nat := certificateQuadGeo2R00PosXMask10
private noncomputable def m17 : Nat := certificateQuadGeo2R00PosXMask11
private noncomputable def m18 : Nat := certificateQuadGeo2R00PosXMask12
private noncomputable def m19 : Nat := certificateQuadGeo2R00PosXMask13
private noncomputable def m20 : Nat := certificateQuadGeo2R00PosXMask14
private noncomputable def m21 : Nat := certificateQuadGeo2R00PosXMask15
private noncomputable def m22 : Nat := certificateQuadGeo2R00PosXMask16
private noncomputable def m23 : Nat := (sunMask% ["g2592/"])
private noncomputable def m24 : Nat := certificateQuadGeo2R00PosXMask17
private noncomputable def m25 : Nat := (sunMask% ["g2592/"])
private noncomputable def m26 : Nat := (sunMask% ["g2592/"])
private noncomputable def m27 : Nat := certificateQuadGeo2R00PosXMask18
private noncomputable def m27c0 : Nat := certificateQuadGeo2R00PosXMask19
private noncomputable def m28 : Nat := (sunMask% ["g2592/"])
private noncomputable def m29 : Nat := certificateQuadGeo2R00PosXMask20
private noncomputable def m30 : Nat := certificateQuadGeo2R00PosXMask21
private noncomputable def m31 : Nat := certificateQuadGeo2R00PosXMask22
private noncomputable def m32 : Nat := certificateQuadGeo2R00PosXMask23
private noncomputable def m33 : Nat := certificateQuadGeo2R00PosXMask24
private noncomputable def m34 : Nat := certificateQuadGeo2R00PosXMask25
private noncomputable def m35 : Nat := (sunMask% ["g2592/"])
private noncomputable def m36 : Nat := certificateQuadGeo2R00PosXMask26
private noncomputable def m37 : Nat := (sunMask% ["g2592/"])
private noncomputable def m38 : Nat := certificateQuadGeo2R00PosXMask27
private noncomputable def m39 : Nat := certificateQuadGeo2R00PosXMask28
private noncomputable def m40 : Nat := certificateQuadGeo2R00PosXMask29
private noncomputable def m41 : Nat := certificateQuadGeo2R00PosXMask30
private noncomputable def m42 : Nat := certificateQuadGeo2R00PosXMask31
private noncomputable def m43 : Nat := certificateQuadGeo2R00PosXMask32
private noncomputable def m44 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [9, 28, 45, 52, 75, 90, 100, 118, 132, 157, 161, 180, 203, 222, 235, 247, 256, 280, 300, 308,
    323, 346, 361, 375, 384, 401, 429, 437, 459, 477, 483, 510, 527, 536, 557, 564, 591, 593, 619,
    631, 652, 656, 678, 698, 706, 734, 747, 759, 774, 790, 801, 824, 833, 863, 864, 883, 903, 921,
    942, 948, 966, 985, 998, 1020, 1028, 1046, 1064, 1073, 1088, 1104, 1128, 1136, 1160, 1174,
    1189, 1200, 1217, 1233, 1252, 1266, 1292, 1309, 1326, 1340, 1353, 1366, 1376, 1402, 1418,
    1439, 1453, 1459, 1477, 1503, 1508, 1525, 1548, 1563, 1570, 1588, 1615, 1626, 1647, 1658,
    1665, 1684, 1705, 1715, 1728, 1749, 1770, 1778, 1800, 1808, 1824, 1848, 1861, 1884, 1898,
    1915, 1920, 1936, 1959, 1970, 1999, 2009, 2025, 2038, 2051, 2078, 2088, 2108, 2122, 2132,
    2154, 2163, 2183, 2193, 2219, 2228, 2252, 2257, 2286, 2296, 2318, 2325, 2342, 2355, 2381,
    2399, 2400, 2416, 2445, 2463, 2474, 2481, 2501, 2517, 2528, 2545, 2570, 2577, 2605, 2619,
    2639, 2652, 2668, 2686, 2695, 2710, 2722, 2736, 2761, 2774, 2796, 2812, 2818, 2832, 2859,
    2871, 2880, 2900, 2921, 2941, 2957, 2963, 2979, 2992, 3020, 3024, 3050, 3063, 3078, 3092,
    3119, 3127, 3142, 3159, 3176, 3184, 3213, 3230, 3244, 3250, 3276, 3286, 3301, 3318, 3341,
    3357, 3371, 3377, 3396, 3409, 3435, 3451, 3461, 3484, 3497, 3505, 3520, 3545, 3563, 3577,
    3591, 3607, 3621, 3633, 3663, 3676, 3692, 3711, 3723, 3728, 3754, 3769, 3780, 3794, 3823,
    3834, 3846, 3860, 3874, 3899, 3913, 3921, 3943, 3960, 3972, 3995, 4002, 4030, 4033, 4061,
    4067, 4092, 4104, 4118, 4141, 4157, 4173, 4191, 4193, 4209, 4229, 4247, 4265, 4275, 4300,
    4316, 4326, 4343, 4360, 4381, 4393, 4408, 4431, 4434, 4462, 4473, 4490, 4504, 4518, 4535,
    4545, 4570, 4586, 4599, 4622, 4635, 4645, 4668, 4676, 4693, 4717, 4729, 4739, 4754, 4774,
    4789, 4801, 4827, 4840, 4848, 4864, 4893, 4901, 4922, 4928, 4949, 4973, 4978, 4994, 5017,
    5033, 5047, 5062, 5081, 5095, 5116, 5134, 5145, 5162, 5174, 5186, 5214, 5222, 5232, 5249,
    5271, 5286, 5311, 5320, 5333, 5349, 5362, 5391, 5395, 5415, 5438, 5448, 5462, 5479, 5502,
    5515, 5530, 5540, 5565, 5582, 5588, 5605, 5620, 5640, 5648, 5678, 5681, 5706, 5714, 5741,
    5756, 5767, 5777, 5804, 5821, 5839, 5846, 5857, 5885, 5890, 5913, 5921, 5947, 5958, 5978,
    5984, 6015, 6031, 6045, 6048, 6064, 6094, 6096, 6116, 6131, 6153, 6173, 6181, 6202, 6223,
    6227, 6247, 6260, 6275, 6302, 6313, 6333, 6336, 6353, 6372, 6396, 6411, 6418, 6434, 6452,
    6464, 6494, 6507, 6522, 6535, 6559, 6574, 6581, 6600, 6623, 6635, 6648, 6660, 6673, 6703,
    6705, 6724, 6738, 6752, 6771]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [6790]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6790]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [6790]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [6790]
private theorem eq5 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [6813, 6817, 6837, 6857, 6875, 6895, 6906, 6912, 180, 6929, 6953, 247, 6975, 6983, 6992, 7016,
    222, 7031, 7055, 7057, 7075, 7092, 7112, 477, 7123, 7146, 7160, 7181, 7192, 1064, 1353, 7210,
    7231, 7235, 7252, 7267, 7282, 7296, 7324, 7333, 7348, 7373, 7378, 7397, 639, 7414, 7428, 7453,
    7459, 893, 7480, 7503, 7513, 7525, 7546, 7560, 7572, 7599, 7613, 7628, 7640, 7653, 7668, 7682,
    7703, 7726, 7736, 7747, 7761, 7784, 7797, 7816, 7824, 7852, 7868, 7882, 7897, 7910, 7935,
    7947, 7967, 7968, 7988, 8007, 8027, 8047, 8058, 8079, 8089, 8111, 8125, 8139, 8149, 8170,
    8181, 8203, 8219, 8236, 8249, 8269, 8283, 8301, 8305, 8334, 8351, 8357, 8368, 8391, 8406,
    8431, 8435, 8458, 8466, 8491, 8500, 8524, 8542, 8549, 8572, 8582, 8607, 8611, 8637, 8654,
    1810, 8670, 8684, 8703, 8718, 8727, 8742, 8767, 8768, 8797, 8807, 8824, 8835, 8854, 8869,
    8885, 8903, 8922, 8932, 8954, 8964, 8987, 9007, 9013, 9039, 9051, 1863, 9070, 9082, 1563,
    9088, 9111, 1588, 1615, 9125, 9142, 2832, 2092, 9155, 3692, 9183, 2953, 9191, 9205, 9230,
    9236, 9256, 9274, 9292, 9302, 9320, 9335, 9347, 9364, 9385, 9395, 9408, 9426, 9449, 9462,
    9474, 9488, 9518, 9535, 9540, 9560, 9575, 4088, 9588, 9607, 9618, 9641, 9661, 9671, 9686,
    9703, 9727, 9741, 2181, 9744, 9763, 9791, 9802, 9812, 9835, 9845, 9870, 9876, 9892, 9915,
    9928, 9942, 9958, 9980, 9997, 10003, 10028, 10032, 10056, 10077, 10095, 10108, 10119, 10143,
    10155, 10173, 10190, 10197, 10217, 10236, 10251, 10264, 10284, 3903, 10295, 10310, 10327,
    10351, 10359, 10382, 10395, 10410, 10426, 10437, 10456, 10465, 10491, 10498, 10512, 10532,
    10544, 10567, 10581, 10599, 10616, 10633, 10645, 10666, 10673, 10693, 10709, 10727, 10751,
    10753, 10783, 10792, 10814, 2658, 10817, 10839, 10853, 10877, 10883, 10909, 10919, 10937,
    10945, 10964, 10986, 11000, 11021, 11026, 11042, 11066, 11076, 11097, 11105, 11122, 11145,
    11162, 11182, 11184, 11209, 11221, 11245, 11252, 11267, 11282, 11298, 11318, 11343, 11345,
    11360, 11386, 11401, 11414, 11428, 11454, 11461, 11483, 11502, 2549, 11511, 11529, 11545,
    11552, 11571, 11592, 11611, 11617, 11647, 11658, 11673, 3545, 11687, 11700, 11727, 11735,
    11758, 2577, 11762, 11786, 11793, 11818, 11826, 2355, 11854, 11864, 11887, 11898, 11915,
    11929, 11947, 11957, 11973, 11984, 12011, 12030, 12040, 12053, 12077, 12080, 12107, 12118,
    12138, 12148, 12166, 12187, 12193, 12211, 12231, 12250, 12270, 12280, 12293, 12313, 12329,
    12347, 12361, 12381, 12391, 4173, 12405, 12418, 12432, 12452, 12467, 12486, 12510, 12514,
    12540, 12555, 12569, 12588, 4397, 12596, 12611, 12624, 12644, 12662, 12674, 12700, 12711,
    12720, 12741, 12755, 12778, 12799, 12801, 12829, 12836, 12856, 12873, 12888, 12900, 12925,
    12943, 12952, 12961, 12984, 12999, 13011, 13032, 13052, 13069, 13083, 13095, 13104, 13131,
    13146, 13155, 13174, 13196, 13209, 13223, 13247, 13260, 13266, 13294, 13307, 13317, 13340,
    13358, 13360, 13379, 13403, 13411, 13439, 13451, 13466, 13479, 13497, 13504, 5047, 13531,
    13551]
private theorem eq6c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (2, -1, -1) (0, 1, 1) c6c0
  = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [13564, 13578, 13584, 13606, 13617, 13641, 13650, 13670, 13688, 13700, 13718, 13740, 13755,
    13760, 13784, 13805, 13819, 13828, 13846, 13870, 5271, 13884, 13888, 13909, 13931, 13936,
    13959, 13983, 13985, 14001, 14016, 14037, 14052, 14067, 14088, 14104, 14117, 14138, 14145,
    14163, 14177, 14195, 14219, 14225, 14250, 14262, 14272, 14293, 14305, 14330, 14346, 14366,
    14377, 14396, 14403, 14418, 14442, 14453, 14470, 14493, 14510, 5678, 5680, 14525, 14537,
    14558, 14560, 14576, 14595, 14619, 14636, 14651, 14663, 14681, 14694, 14712, 14725, 14745,
    14754, 14772, 14796, 14810, 14825, 14838, 14855, 14871, 14882, 14909, 5915, 14918, 14942,
    14954, 14974, 14979, 15004, 5978, 15023, 15033, 6031, 15051, 6116, 15062, 15083, 15098, 15113,
    6202, 15130, 15145, 15155, 15181, 15189, 15214, 15227, 15246, 15256, 15269, 15283, 15304,
    15319, 15337, 15346, 15361, 15378, 15404, 15414, 15432, 15453, 15459, 6535, 15483, 15492,
    15509, 15532, 15539, 15562, 15583, 15595, 6752, 15604, 15624, 15636, 15650, 15672, 15685,
    15699, 15721, 15734, 15746, 15773, 15785, 15807, 15816, 15826, 15853, 15865, 15885, 15890,
    15910, 15928, 15946, 15962, 15975, 15991, 16007, 16030, 16041, 16059, 16070, 16095, 16108,
    16117, 16136, 16152, 16168, 16180, 16196, 16208, 16224, 16255, 16259, 16273, 16293, 16309,
    16327, 16340, 16353, 16376, 16389, 16408, 16429, 16436, 16449, 16465, 16482, 16498, 16522,
    16542, 16545, 16566, 16581, 16605, 16621, 16639, 16650, 16661, 16674, 16694, 16705, 16732,
    16739, 16752, 16773, 16790]
private theorem eq6c450 : m6c0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [16800, 16823, 16835, 16853, 16877, 16890, 401, 16911, 16923, 16934, 16944, 16961, 16985, 16993,
    17009, 100, 17024, 17054, 17066, 17080, 17092, 17105, 17129, 17139, 17163, 17181, 17186,
    17206, 17228, 17244, 17263, 17276, 17282, 17300, 17327, 17334, 17348, 17373, 17384, 534,
    17403, 17416, 17439, 17442, 17462, 17480, 17500, 17508, 17529, 17541, 17553, 17577, 17587,
    17602, 375, 17622, 564, 17639, 17648, 17670, 17680, 17698, 17712, 17728, 17750, 17773, 17777,
    1128, 17792, 17820, 17826, 17852, 17862, 17881, 17890, 17911, 17925, 17938, 17967, 17971,
    17997, 18000, 18019, 18042, 18049, 18078, 18089, 18106, 18116, 18140, 18155, 950, 18169,
    18185, 18203, 18223, 18238, 18241, 18260, 18281, 18303, 18313, 18330, 18346, 18357, 18380,
    18396, 18402, 18421, 18434, 18454, 18467, 18481, 18500, 18520, 18535, 2132, 18548, 18572,
    18581, 18597, 18611, 18633, 18645, 18663, 18681, 18697, 18719, 18727, 18751, 18761, 18779,
    18792, 18814, 18818, 3607, 18839, 18861, 18875, 18881, 18910, 18922, 1136, 18934, 18947,
    18974, 18986, 18994, 19019, 19039, 19040, 19060, 19080, 19094, 19116, 2219, 19128, 3715,
    19149, 19166, 19173, 19198, 19206, 19231, 19240, 19255, 19265, 19290, 19309, 19314, 19339,
    19357, 19370, 3451, 19387, 19402, 19420, 19432, 19449, 19468, 19477, 19488, 19515, 19523,
    19550, 19561, 19581, 19596, 19607, 19620, 19642, 19653, 19677, 19680, 19698, 2296, 19727,
    19728, 1770, 19749, 19764, 19787, 19806, 19816, 19825, 19843, 19869, 19880, 19900, 19912,
    19922, 19944, 19964, 19974, 19993, 20001, 20025, 20037, 20058, 20072, 20084, 20107, 20123,
    20130, 20149, 20168, 20183, 20195, 20223, 20224, 20246, 3794, 3318, 20259, 3392, 20272, 2474,
    20293, 20311, 20331, 20340, 20360, 20368, 20394, 20402, 20420, 20439, 20457, 4118, 20479,
    20492, 20503, 20525, 20528, 20548, 20572, 20585, 20604, 20614, 20634, 20640, 20660, 20680,
    20701, 20708, 20724, 20751, 20755, 20775, 20797, 20812, 20824, 20835, 20859, 20873, 20882,
    20905, 20923, 20931, 20945, 20970, 20989, 21006, 21016, 5286, 21028, 21055, 21057, 21074,
    21090, 21118, 21122, 21145, 21158, 21183, 5415, 21184, 21210, 21219, 21241, 21253, 21270,
    21294, 21311, 21320, 21339, 21353, 21362, 21384, 21403, 21413, 21425, 21447, 21470, 21484,
    21490, 21509, 21521, 21538, 21561, 21578, 21587, 21611, 21628, 21641, 21662, 21676, 6635,
    21682, 6648, 21711, 6738, 21724, 21742, 21756, 21773, 21785, 21796, 21815, 21838, 21850,
    21869, 21879, 21903, 21915, 21929, 21942, 21952, 21983, 21998, 22002, 22029, 22034, 22059,
    22077, 22095, 22102, 22126, 22143, 22158, 22168, 22176, 22199]
private theorem eq7 : m6 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [6790]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22215, 22238, 22249, 22268, 22286, 22303, 22315, 22331, 22341, 22361, 22369, 22398, 22402,
    22428, 22445, 22455, 22470, 22487, 22501, 22517, 160, 22542, 22549, 22562, 22588, 22596,
    22616, 22636, 22651, 22667, 22680, 22700, 22708, 22728, 22737, 22764, 22779, 22791, 22809,
    22830, 22847, 22860, 22864, 22894, 22897, 22914, 22928, 22945, 22967, 22978, 23005, 23020,
    23038, 23040, 23068, 23074, 23101, 23108, 23121, 23145, 23164, 23176, 23186, 1292, 23202,
    23220, 23240, 23248, 23265, 23283, 1920, 23308, 23324, 23339, 23345, 23370, 23376, 23394,
    23422, 23436, 23445, 23463, 23482, 23496, 23513, 23523, 23545, 23567, 23583, 23587, 23600,
    23619, 23632, 23648, 23677, 23688, 23700, 23716, 23731, 23745, 23775, 23785, 23805, 23815,
    23826, 23849, 23856, 23875, 23895, 23907, 23929, 23936]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [28, 22238, 23956, 22331, 22286, 23979, 22268, 75, 22369, 23986, 24009, 22315, 22398, 24021,
    24046, 24063, 22428, 22402, 24072, 24081, 160, 22562, 22470, 22517, 22737, 22680, 24110,
    24123, 22549, 24131, 22667, 22809, 24146, 747, 24174, 786, 24181, 24192, 24214, 22914, 22847,
    903, 22764, 24224, 22864, 24249, 22978, 24270, 23220, 24282, 22791, 24293, 24309, 24322,
    23202, 24337, 24366, 2813, 24380, 24394, 24401, 24428, 23074, 24446, 23545, 24459, 24466,
    2601, 24491, 24511, 23176, 24515, 24543, 1292, 22862, 24559, 24560, 1884, 23283, 1920, 23038,
    24585, 23308, 24594, 23324, 24612, 24633, 23345, 23370, 24642, 23376, 24665, 24677, 24688,
    24716, 24732, 24749, 24762, 24769, 24788, 23583, 24814, 24822, 24838, 24859, 24872, 23700,
    24884, 24899, 24916, 24931, 24947, 24965, 24977]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -1, -3) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [6790]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -3, -1) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [25007, 25019, 22215, 22268, 25034, 22249, 16853, 22341, 23967, 22398, 25055, 22331, 22487,
    16890, 25068, 22315, 22700, 25081, 25097, 25118, 25128, 17300, 17228, 17040, 25141, 22651,
    17263, 22428, 160, 17244, 16945, 22680, 25157, 16965, 22616, 22791, 22361, 17092, 17105,
    17066, 22501, 25181, 17181, 22728, 17024, 17997, 17186, 22809, 25199, 22517, 22737, 22945,
    18049, 25200, 22864, 25225, 17541, 17670, 25244, 1292, 534, 22967, 22978, 17698, 22542, 25253,
    22830, 17777, 25273, 25295, 25303, 25316, 25328, 25344, 25364, 25381, 25405, 22764, 25411,
    17881, 17925, 22897, 22667, 25430, 18910, 25440, 25471, 17748, 22860, 25484, 25498, 22779,
    18140, 25510, 950, 25533, 17967, 23164, 23176, 25550, 25562, 18004, 25568, 25597, 17862,
    25600, 25618, 25635, 19040, 25649, 25666, 19728, 25683, 18922, 25711, 25725, 25741, 18169,
    25751, 25775, 1988, 2941, 25785, 19128, 18597, 23074, 25803, 25819, 25826, 25850, 25865,
    18185, 25883, 25897, 23186, 25917, 25933, 18402, 25950, 18421, 25967, 18481, 25973, 2770,
    25998, 23038, 18535, 26000, 26024, 18581, 26039, 19766, 23394, 26050, 19880, 26070, 26086,
    26104, 26114, 26134, 26159, 26170, 26183, 26202, 23108, 26213, 26234, 3874, 26241, 26260,
    18663, 26279, 20368, 26294, 23145, 26313, 26329, 26342, 26364, 18881, 26374, 18380, 26388,
    23248, 18934, 18974, 26409, 1453, 26431, 1920, 19019, 26442, 26461, 26479, 26481, 2228, 18572,
    26509, 26522, 26535, 1774, 26551, 19787, 26574, 23376, 26584, 26599, 19869, 23482, 26619,
    26628, 26655, 26668, 26678, 26701, 3184, 26711, 26726, 26743, 26767, 3794, 3301, 26774, 19370,
    26786, 26811, 26819, 26846, 26859, 20360, 26879, 20395, 26884, 26903, 23583, 26921, 26931,
    26944, 23587, 23600, 26967, 26991, 4118, 26998, 27010, 27032, 27051, 27062, 27081, 27100,
    27114, 27132, 27144, 27166, 27180, 27192, 27209, 23648, 27230, 27244, 27250, 27273, 27289,
    27308, 27326, 27343, 27345, 27368, 27377, 27394, 27415, 27439, 21219, 21253, 21286, 21320,
    27440, 23731, 27459, 27478, 27494, 27510, 27522, 27544, 27566, 5988, 27580, 27589, 27610,
    23826, 27623, 27633, 27663, 27665, 27685, 27709, 27723, 27738, 27754, 27765, 27783, 21756,
    27805, 27816, 27835, 27852, 27857, 27885, 27891, 22102, 27912]
private theorem eq12 : m6 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (4, -3, -3) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [27927, 16823, 16877, 27949, 401, 22588, 429, 16993, 17282, 17276, 27955, 27980, 27991, 28008,
    17712, 28031, 22402, 28033, 17577, 22636, 17792, 23220, 23240, 28059, 28076, 28092, 17820,
    28105, 747, 28118, 28139, 19974, 28158, 28174, 22714, 18396, 18089, 17403, 28185, 18281,
    28204, 2219, 19149, 23339, 23040, 19231, 19993, 20149, 28215, 28231, 28245, 3318, 19477,
    28268, 28282, 28290, 28312, 6738, 28321, 28350, 21742, 23849, 28353]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [2, 23978, 27927, 16823, 16877, 28376, 28394, 27949, 28404, 28422, 28432, 27955, 28452, 22402,
    28479, 28480, 28031, 28509, 22714, 28521, 23220, 28139, 28531, 28059, 28546, 28573, 24574,
    17402, 28585, 28598, 28174, 28076, 28621, 28631, 28645, 554, 28665, 28685, 28698, 28719,
    28731, 28749, 1525, 28761, 28268, 28774, 28786, 28811, 28820, 28845, 28860, 28876]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [22286, 23978, 16823, 27949, 22588, 22470, 28885, 17276, 28906, 17282, 323, 17712, 28531, 27955,
    28479, 28008, 22402, 28092, 28698, 28059, 28631, 24560, 747, 28719, 23220, 28914, 24401,
    19974, 24686, 28174, 28930, 18396, 554, 28956, 17403, 28185, 28204, 28761, 19149, 24612,
    23345, 19231, 28973, 20149, 28245, 28979, 29000, 28268, 29012, 29038, 24822, 28786, 29043,
    28876, 28290, 29067, 29080, 29093, 29111, 21742]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [2, 27927, 16823, 16877, 28376, 29134, 401, 28432, 28394, 27949, 28422, 27955, 28452, 102,
    17282, 16993, 157, 29151, 22714, 28521, 28480, 28031, 23220, 29165, 28139, 28059, 28546,
    29177, 17577, 22636, 29185, 23339, 28531, 28585, 28598, 28174, 29206, 28621, 29216, 28645,
    28698, 28719, 29245, 28761, 2219, 23040, 19974, 29252, 29265, 29282, 29308, 28845, 28860,
    29325, 28876, 29333]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [16823, 22238, 22286, 22268, 25034, 16853, 16877, 22331, 22398, 22369, 25055, 22487, 22562,
    29353, 23986, 24021, 22470, 29364, 401, 16985, 22315, 29391, 22402, 17300, 100, 16993, 25097,
    22501, 160, 22588, 22791, 17066, 22700, 22361, 22428, 22680, 17282, 22445, 25157, 17040, 323,
    28033, 17263, 17186, 17092, 22667, 29404, 22809, 22864, 24515, 22517, 17541, 17712, 22945,
    24224, 534, 459, 22737, 17777, 526, 29413, 25568, 29429, 16923, 22764, 29440, 17439, 17403,
    29466, 18357, 29477, 18000, 29499, 24559, 28185, 17925, 29512, 17698, 17602, 18185, 22914,
    29526, 25440, 28092, 25303, 17670, 18155, 29542, 29558, 29578, 23176, 17971, 25897, 747,
    29592, 25430, 24293, 18910, 25883, 25707, 25200, 29610, 28956, 29629, 29636, 22978, 17881,
    18140, 24337, 25635, 24665, 29657, 24428, 23101, 17587, 24560, 28008, 29671, 29695, 17862,
    29711, 2813, 19040, 18535, 24594, 24401, 18597, 19231, 25683, 25826, 29721, 18663, 29739,
    29747, 29763, 23186, 1292, 18396, 25498, 18089, 24282, 18169, 23248, 29780, 18481, 2770,
    18994, 1920, 23038, 19128, 18572, 24612, 19702, 26574, 23376, 23436, 23074, 19265, 29803,
    29814, 23463, 25850, 23482, 20037, 29832, 29846, 29865, 29878, 3603, 23587, 20420, 29900,
    4105, 18203, 24543, 25917, 29912, 24249, 26388, 18974, 29932, 26409, 29951, 29964, 23324,
    29969, 19149, 26535, 24633, 23345, 1774, 29985, 23370, 18633, 30012, 19880, 25819, 30021,
    19974, 19993, 26134, 30038, 20084, 20149, 30060, 30069, 28245, 26202, 20183, 23496, 19357,
    30093, 3318, 30103, 30113, 26786, 26260, 30128, 23523, 26859, 30149, 30163, 20360, 26879,
    20368, 30182, 30199, 18719, 30214, 18792, 30237, 23583, 19536, 23608, 29012, 24822, 26364,
    26998, 30242, 30264, 27032, 4209, 30278, 20680, 20812, 30302, 27230, 30318, 27250, 23688,
    30326, 30350, 30362, 21210, 30372, 21229, 23700, 21253, 30399, 21320, 21384, 30405, 30427,
    30447, 30448, 30472, 24899, 30494, 30508, 30523, 30530, 5737, 5853, 30548, 30568, 27522,
    21521, 30587, 21538, 30605, 29080, 23826, 30615, 21662, 6648, 30631, 30644, 30659, 30687,
    30703, 30704, 30732, 21742, 27783, 21756, 30737, 30764, 21903, 21929, 30777, 30790, 23907,
    30806, 22102, 30821]
private theorem eq17 : m6 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (4, -1, -3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [30834, 16800, 16835, 30857, 75, 30868, 24063, 24081, 17121, 24046, 17462, 30891, 17024, 30901,
    17728, 18303, 24181, 24192, 17105, 17206, 24146, 17750, 17820, 30921, 17080, 30936, 17938,
    30959, 18947, 18581, 2601, 18238, 17622, 30964, 17852, 2979, 30977, 30997, 24688, 31010, 3882,
    31026, 31053, 31062, 18727, 24762, 31077, 24788, 31095, 4016, 24491, 20492, 31106, 24859,
    31129, 29093, 31138, 6635, 6738, 31164, 22002, 22029, 31176]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [30834, 31189, 25007, 23967, 23978, 22249, 24081, 31204, 30868, 30921, 31229, 28906, 22341,
    25141, 25128, 22830, 28631, 31234, 22542, 22616, 25381, 25244, 31249, 16890, 31267, 17244,
    22728, 17999, 31289, 18303, 17105, 31304, 17024, 17622, 22779, 23394, 31317, 25865, 23108,
    429, 28059, 28930, 23164, 31340, 31348, 17748, 25725, 31362, 25950, 25666, 19787, 2407, 28979,
    3874, 31389, 29000, 23545, 24756, 31095, 4118, 27081, 31399, 29093, 21677, 31138, 6635, 6738,
    27738, 27805, 27899, 31176]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [30834, 16800, 16835, 30857, 25007, 75, 22249, 30868, 24063, 31416, 24081, 31229, 17121, 23978,
    31436, 30901, 17999, 31249, 30921, 25181, 16911, 31451, 25364, 31458, 25381, 31475, 2601,
    17105, 28906, 28059, 28930, 31340, 31488, 31508, 24146, 25725, 17852, 31520, 30959, 31546,
    31557, 2979, 23394, 31572, 28979, 31053, 24756, 31077, 24788, 31592, 31612, 31628, 29093,
    31641, 31653, 31665, 22002, 31176]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [16800, 16835, 25007, 22215, 22249, 22651, 25128, 22341, 16890, 16961, 22616, 17121, 17105,
    25141, 17244, 17181, 28059, 22542, 17384, 17820, 25181, 22728, 25364, 17206, 22830, 17728,
    17997, 22779, 17680, 17024, 17967, 18238, 17622, 18049, 25725, 22967, 23020, 25666, 18581,
    26039, 23108, 3882, 18727, 23545, 23164, 17748, 25273, 25950, 23220, 22897, 30959, 31681,
    19019, 26479, 31702, 31718, 19728, 23394, 26104, 26114, 20058, 3794, 31741, 20457, 4118,
    20873, 27308, 21057, 27415, 21286, 21311, 23731, 21561, 27610, 6738, 27805, 22002, 28353]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [31747, 22215, 27927, 16877, 22341, 22268, 31774, 22303, 22562, 22331, 22315, 17129, 16890,
    16961, 22708, 16993, 401, 17282, 22680, 22651, 16944, 17228, 160, 22428, 27949, 22361, 157,
    28033, 17181, 28546, 31304, 17163, 17244, 22667, 29206, 17092, 22517, 22809, 22728, 22542,
    17024, 22549, 31791, 17348, 25411, 31807, 31819, 22864, 31830, 25244, 31849, 27955, 29177,
    17997, 18049, 17529, 16923, 22455, 22616, 25471, 22967, 25295, 22779, 31866, 31873, 31894,
    31919, 1128, 31933, 17792, 31945, 25510, 28204, 950, 31967, 31972, 17773, 22596, 17327, 31990,
    25562, 17881, 23220, 18140, 32006, 23240, 22830, 23164, 18019, 25883, 17622, 25711, 23005,
    32027, 30959, 1988, 32033, 18611, 23428, 32052, 17334, 17206, 25533, 32070, 29216, 23186,
    17748, 22860, 32087, 2025, 32102, 25785, 2219, 32122, 18597, 32141, 32155, 19869, 32173,
    32182, 28076, 18185, 17967, 22928, 17577, 25407, 25550, 23038, 26461, 28118, 32192, 19060,
    19094, 26479, 2941, 18548, 18572, 25649, 31718, 18581, 23040, 19749, 3025, 23370, 19206,
    32210, 32236, 32255, 19309, 32261, 19974, 32285, 32291, 23108, 29265, 32311, 18681, 32334,
    23121, 23545, 23145, 19523, 26931, 32345, 32352, 32383, 32385, 18881, 26431, 23283, 19019,
    32400, 32429, 2228, 32434, 2993, 32455, 19728, 23339, 1774, 19787, 26584, 23422, 26599, 32468,
    19265, 23463, 29254, 20025, 20058, 20072, 32493, 32507, 26159, 20140, 32521, 2343, 32540,
    32554, 26726, 28215, 26743, 32573, 26202, 32577, 20168, 20183, 26213, 32599, 32618, 3874,
    26811, 19387, 32635, 32644, 20368, 26294, 32657, 32686, 18697, 19468, 18727, 19477, 19492,
    18814, 19515, 26313, 32701, 32713, 32726, 20457, 32748, 4118, 32755, 28845, 32776, 20931,
    32784, 32807, 32831, 21016, 21028, 21057, 32833, 32852, 32879, 32888, 21403, 32910, 32912,
    32929, 32959, 32975, 32981, 33004, 33022, 21490, 33039, 28290, 33055, 30568, 27522, 33064,
    33074, 27589, 33093, 23805, 23823, 33111, 33132, 23826, 33146, 33157, 27663, 33180, 21682,
    33198, 6738, 21724, 33213, 29333, 33216, 33239, 33250, 33266, 33286, 33298, 28350, 33322,
    33329, 33355, 33372, 33378, 33406, 23849, 21785, 33412, 33439, 33453, 21796, 21815, 33470,
    21879, 33472, 21929, 27852, 23929, 24977, 33494, 27881, 22095, 22102, 27912, 28353, 33514,
    22176]
private theorem eq22 : m6 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (4, -3, -1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [6790]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16823, 25019, 33524, 33548, 22398, 29134, 22791, 28422, 33552, 17300, 17066, 25157, 25128,
    22501, 22487, 25141, 33581, 25007, 33589, 33609, 25081, 17263, 17925, 28139, 33631, 25097,
    33633, 17040, 25430, 22945, 25568, 25741, 33663, 33671, 22700, 22737, 17777, 33691, 534,
    28480, 33696, 17541, 33724, 33735, 19128, 28598, 26374, 18238, 33746, 33762, 17938, 26481,
    30012, 25819, 33777, 33797, 26619, 33822, 33826, 33841, 26241, 26846, 26944, 33870, 27544,
    6232, 33874, 33903, 21662, 33910, 33925, 27783]
private theorem eq24 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [6790]
private theorem eq25 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [6790]
private theorem eq26 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [28, 22238, 16823, 33951, 75, 22369, 33960, 100, 16985, 6898, 24021, 132, 33979, 16911, 24081,
    7020, 17416, 17282, 17129, 22470, 17300, 17066, 17186, 17054, 33984, 34014, 459, 7160, 24559,
    34019, 34032, 34053, 34073, 34082, 34108, 534, 34117, 18910, 17712, 18000, 18078, 34142,
    34149, 652, 34162, 34181, 34193, 17553, 34209, 34233, 34240, 7513, 7453, 34268, 34284, 34297,
    34306, 25600, 24282, 23202, 29592, 30901, 24507, 24123, 22847, 25897, 18249, 1044, 893, 903,
    24322, 34334, 24181, 17777, 17587, 1355, 34341, 34354, 34376, 17680, 8368, 34389, 34406,
    34417, 18185, 19581, 706, 833, 24192, 1200, 1252, 25707, 34439, 18140, 18155, 8431, 34448,
    18357, 7988, 34475, 34486, 34503, 17648, 34520, 34539, 17852, 17925, 34558, 8181, 8406, 17971,
    34564, 30964, 1292, 34578, 34598, 34609, 2736, 34633, 32083, 34648, 2979, 34664, 19698, 34682,
    2327, 9051, 31557, 34692, 2770, 1920, 34705, 34733, 19149, 34742, 8542, 23345, 26574, 34755,
    34775, 24642, 24665, 34786, 34811, 8637, 34828, 34847, 3769, 34855, 34864, 34888, 2474, 10359,
    34910, 2528, 30190, 24749, 24762, 34919, 18779, 34933, 31546, 26409, 1884, 34948, 29964, 9127,
    24585, 24380, 9155, 34969, 34977, 1770, 35003, 35019, 23074, 18645, 35034, 3142, 28245, 11245,
    3780, 35055, 3318, 31010, 30113, 29865, 35068, 3899, 3392, 11345, 20311, 29878, 31026, 35079,
    28158, 24446, 35098, 35117, 10395, 19432, 35131, 19449, 31062, 10465, 24769, 35151, 35154,
    35182, 35196, 12077, 35207, 3603, 10693, 29747, 19536, 11735, 35225, 35234, 35256, 2871,
    35279, 35281, 35308, 35320, 19806, 35342, 35359, 35375, 35390, 35397, 35419, 35433, 35452,
    35456, 35486, 35495, 19357, 24688, 35504, 35525, 20259, 35536, 26794, 9535, 11428, 35561,
    30149, 3520, 26884, 35579, 35587, 35606, 35624, 35646, 35652, 11647, 10709, 35678, 35689,
    2601, 20420, 20439, 10792, 35698, 35713, 35729, 24822, 35754, 35771, 35788, 30069, 35798,
    35815, 35827, 19370, 24716, 35847, 35857, 3960, 31053, 35886, 35902, 24788, 20479, 35909,
    4209, 35931, 35936, 35952, 35976, 35985, 36002, 36021, 36042, 36061, 36068, 36086, 12674,
    36101, 36112, 36139, 36152, 36170, 36179, 36205, 4668, 24836, 36217, 31106, 36227, 36248,
    36259, 36277, 36289, 36308, 36329, 36346, 20640, 36362, 36383, 36387, 36407, 36417, 36442,
    36450, 36472, 36490, 36509, 36516, 20775, 36538, 36548, 36574, 36589, 36607, 36614, 20812,
    30302, 36637, 4914, 36655, 36661, 36683, 36692, 36707, 13564, 5062, 36726, 36745, 36767,
    36776, 36789, 36813, 36823, 36834, 13892, 36862, 36870, 36891, 36901, 36921, 13909, 21057,
    36933, 36949, 36967, 21074, 21090, 36987, 5349, 32852, 36996, 5391, 21210, 21229, 37014,
    23700, 37033, 37046, 14138, 21311, 37065, 37073, 14177, 37094, 37115, 37121, 37143, 14262,
    37156, 37177, 37198, 37215, 37224, 30405, 37233, 37253, 37270, 37288, 37302, 14470, 14493,
    37312, 27459, 37342, 30530, 37359, 37364, 21517, 37387, 37403, 37417, 37430, 5958, 5988,
    37441, 37467, 37475, 15098, 37492, 37511, 37533, 31628, 37545, 37562, 37578, 23774, 30605,
    15283, 37596, 37608, 37620, 37643, 6388, 15337, 37662, 29080, 37672, 37687, 31129, 37703,
    37715, 37731, 21662, 37751, 37762, 37785, 15509, 37806]
private theorem eq27c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (2, 1, -1) (0, 1, 1)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [37808, 27635, 37837, 31138, 37845, 15562, 15604, 37860, 27783, 21756, 37878, 37889, 37910,
    37935, 37941, 21763, 30737, 37965, 37982, 23875, 16267, 37993, 38010, 38023, 21850, 38039,
    38053, 38072, 16374, 38089, 38106, 38127, 38128, 21929, 38152, 38173, 38184, 38196, 38209,
    38237, 38254, 22002, 38256, 38283, 38292, 38310, 38321, 22034, 38345, 38366, 38376, 38387,
    22102, 38413, 38421, 16694, 16732, 38446, 38448, 38468, 22199]
private theorem eq27c450 : m27c0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (2, 1, -1) (0, 1, 1)
  c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (2, 1, -1) (0, 1, 1) (c27c0
  ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat := [6790]
private theorem eq28 : m27 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (4, 3, -1) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [30834, 16800, 30868, 30857, 6837, 22398, 22286, 31249, 23986, 38482, 24063, 22791, 16923, 6992,
    24046, 31229, 247, 256, 38497, 16934, 38523, 7055, 6912, 31416, 180, 31436, 38538, 6955,
    22809, 7075, 7560, 24224, 22562, 31458, 38544, 7726, 17602, 8249, 29404, 22549, 7373, 30959,
    17670, 24146, 24560, 29542, 29711, 8435, 7628, 7784, 17728, 25562, 29558, 8301, 17773, 22737,
    18203, 38573, 38578, 24515, 18346, 7192, 7482, 29695, 17862, 17938, 23428, 38599, 38617, 7181,
    18238, 38634, 29477, 18922, 22862, 38655, 1861, 38663, 8922, 19231, 38682, 18633, 19255,
    11592, 38695, 38705, 24293, 7953, 30936, 19596, 38722, 7235, 29912, 38749, 38755, 29932, 1525,
    19128, 24394, 24612, 38770, 38791, 38813, 38821, 23376, 38833, 29657, 24428, 8934, 30012,
    18661, 11973, 38856, 10673, 23587, 38879, 18019, 22914, 7761, 38895, 38906, 25917, 38917,
    18974, 1848, 18481, 1548, 8727, 38930, 1705, 38956, 38975, 38989, 24401, 8549, 38997, 2318,
    8903, 29985, 9228, 30977, 9236, 39009, 18597, 39030, 19880, 20183, 39046, 28979, 11343, 39061,
    39082, 39092, 11401, 39112, 39131, 11454, 11461, 39141, 39164, 39174, 39197, 39210, 18719,
    30214, 39218, 31077, 10616, 29739, 39245, 2577, 10751, 39263, 11786, 39277, 39285, 39302,
    9588, 39322, 39338, 39357, 12662, 39367, 39385, 39403, 12856, 39420, 39430, 39440, 13104,
    24859, 13146, 13196, 13260, 13360, 39465, 39481, 21521, 15062, 39488, 21538, 39511, 15378,
    29093, 39526, 39545, 30631, 39564, 16136, 39577, 39584, 16180, 39610, 39626, 39642, 39655,
    39672, 39685, 39707, 39715, 16639, 30806, 39731, 39752, 31176, 39764]
private theorem eq29 : m27 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (4, 1, -3) (0, 1, 1) c29 =
  m29 := by decide +kernel
private noncomputable def c30 : List Nat :=
  [45, 39784, 23979, 39794, 39817, 6817, 17080, 39837, 39855, 39868, 39873, 17009, 29499, 39899,
    24072, 1020, 7599, 985, 39912, 39932, 39945, 4016, 39964, 39982, 28636, 39995, 40005, 40018,
    1749, 40039, 9791, 19787, 40052, 40075, 40085, 40106, 40127, 40132, 40159, 40167, 40188,
    31665, 40200, 40212]
private theorem eq30 : m29 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, 3, -5) (0, 1, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [23978, 39794, 22268, 25055, 6817, 40232, 25034, 22361, 40240, 40256, 40284, 28059, 484, 39868,
    29353, 29364, 8391, 31520, 40295, 6983, 40316, 22864, 29413, 39932, 22445, 1020, 29499, 7599,
    25568, 8007, 22978, 8305, 9302, 28930, 40335, 25883, 7210, 28008, 24249, 8684, 40039, 31572,
    40085, 23488, 29721, 30103, 10251, 23523, 30199, 10599, 40167, 39964, 31612, 40349, 40357,
    15539, 6648, 31641, 40377, 31665, 16566, 40397]
private theorem eq31 : m29 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, 1, -7) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [39784, 23979, 40409, 39794, 6817, 25034, 40421, 25123, 22361, 7112, 40232, 40445, 40295, 40240,
    17080, 29499, 39873, 29364, 40284, 40449, 40472, 22864, 40482, 39855, 40256, 31520, 40508,
    24072, 40517, 40541, 40316, 39995, 40559, 39912, 39932, 40572, 40582, 40599, 18109, 28008,
    40614, 40635, 40005, 40018, 31572, 40644, 40660, 40676, 40085, 23523, 40127, 4016, 40167,
    39964, 40702, 31612, 40708, 40730, 40188, 40739, 21972, 40212]
private theorem eq32 : m29 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, 3, -7) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [23979, 22268, 17206, 6817, 40232, 40753, 17080, 7112, 6983, 375, 17462, 29499, 17009, 22445,
    29364, 24072, 8305, 985, 39995, 22864, 29353, 40508, 17092, 18380, 7599, 8007, 7947, 8103,
    18581, 10251, 4016, 40599, 40780, 17228, 7210, 23186, 28008, 24249, 8684, 8718, 8742, 8611,
    40075, 40085, 23523, 40132, 30199, 10456, 18727, 10498, 40798, 10599, 40802, 15246, 40828,
    15539, 6648, 40833, 16168, 40377, 16408, 16429, 40200, 40739, 16566, 30777, 24965, 16752]
private theorem eq33 : m29 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, 1, -5) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [30834, 6817, 30868, 40409, 23979, 39794, 30857, 22286, 39837, 31249, 39784, 24063, 23986,
    22791, 31229, 25123, 22562, 40421, 31436, 24046, 40508, 6912, 31416, 31234, 40517, 24072,
    40861, 22361, 6955, 40870, 40885, 38538, 7075, 17080, 40905, 39873, 22549, 39899, 16934,
    40284, 40919, 657, 38497, 7546, 40943, 40958, 39995, 17602, 7784, 40967, 40987, 38544, 40449,
    41004, 41021, 41026, 40559, 323, 41045, 966, 38578, 985, 29912, 18109, 29542, 41066, 29558,
    41080, 41101, 29932, 1863, 40018, 38833, 41112, 38599, 41132, 1778, 1020, 41137, 24560, 41162,
    41173, 41194, 41213, 8922, 40644, 23428, 19255, 11590, 41228, 40335, 8435, 38634, 41246,
    19596, 22862, 38755, 40005, 41262, 38791, 39009, 39912, 41264, 19231, 8934, 40572, 41289,
    41302, 41321, 39964, 40599, 22737, 17139, 38705, 18203, 41334, 38563, 7761, 38895, 25200,
    41354, 41369, 41382, 8727, 1707, 38770, 41407, 9228, 9236, 29657, 24418, 39030, 40075, 3127,
    41408, 41426, 41443, 11913, 41471, 41480, 2435, 3286, 41495, 39092, 40127, 39112, 39131,
    40159, 41511, 39197, 41520, 41538, 41557, 4016, 38856, 29739, 40167, 39245, 41578, 41599,
    41607, 39982, 39302, 41616, 13360, 41640, 41652, 21521, 15062, 41671, 41692, 41707, 41712,
    41743, 41756, 41766, 41789, 40730, 41804, 41817, 39564, 41838, 41850, 40188, 39610, 41866,
    41885, 39672, 39685, 39701, 41894, 41910, 41932, 39715, 16639, 41951, 31176, 41965, 40212]
private theorem eq34 : m27 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (4, 3, -3) (0, 1, 1) c34 =
  m34 := by decide +kernel
private noncomputable def c35 : List Nat := [6790]
private theorem eq35 : m34 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, 7, -5) (0, 1, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [41973, 41996, 42008, 39855, 22809, 24224, 42023, 40780, 247, 31520, 42033, 40445, 17670, 40295,
    22398, 29578, 31458, 7560, 40660, 42062, 28940, 24293, 7628, 42071, 42084, 23376, 39932,
    40676, 19880, 39046, 40582, 30214, 42102, 42120, 10751, 42130, 12662, 42144, 39488, 42160,
    39731, 39764, 16752]
private theorem eq36 : m34 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, 5, -7) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [6790]
private theorem eq37 : m34 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, 7, -7) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [45, 16800, 39817, 39855, 247, 180, 386, 7560, 42191, 17670, 42192, 42208, 42239, 19787, 18633,
    24293, 22914, 1174, 17938, 38930, 42249, 42260, 40106, 39046, 42284, 11387, 10751, 4462, 4893,
    39488, 39731, 42294]
private theorem eq38 : m34 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, 5, -5) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [45, 16800, 42312, 23956, 6817, 23979, 39837, 247, 17009, 24046, 24063, 24072, 375, 6975, 7075,
    17080, 17206, 42330, 6912, 157, 7031, 40508, 17228, 7055, 180, 17139, 698, 7373, 8357, 39995,
    17462, 42351, 17541, 7599, 8249, 17792, 24366, 998, 17881, 42361, 18169, 18203, 1020, 7784,
    985, 747, 38705, 7628, 18238, 18346, 18380, 17938, 2445, 42380, 41004, 17728, 24515, 7192,
    19596, 24560, 8007, 17773, 42192, 19642, 19128, 8903, 3286, 10186, 10295, 3484, 42391, 4016,
    8435, 7797, 7968, 42409, 42416, 18974, 1861, 18481, 1453, 42436, 42460, 1647, 8799, 23324,
    18548, 18572, 31702, 42473, 9230, 19255, 10173, 42491, 42507, 42527, 24677, 39046, 26859,
    11461, 11502, 41538, 42541, 1064, 1136, 42553, 42570, 1588, 2122, 19116, 42576, 9741, 2219,
    38975, 42607, 24394, 19166, 1749, 18581, 28532, 42611, 19787, 42639, 8922, 19231, 40052,
    18633, 8619, 42640, 42671, 11915, 42677, 3794, 11318, 42701, 42706, 20272, 42722, 3461, 20331,
    42737, 2481, 42757, 39112, 3972, 10382, 12053, 11700, 4061, 39263, 11786, 42778, 39322, 42790,
    12755, 42806, 13360, 42825, 4893, 42833, 42863, 42879, 42882, 42902, 42921, 42935, 42950,
    42975, 5415, 42980, 43002, 43013, 43039, 21253, 43055, 43067, 43075, 5438, 43090, 43119,
    43134, 43146, 5515, 43156, 6131, 21521, 15062, 43174, 43198, 43213, 43222, 43235, 6202, 39511,
    6247, 43262, 43274, 43290, 43299, 43323, 6648, 43334, 43357, 16136, 16168, 16180, 43362,
    39610, 16255, 43378, 42167, 39731, 22143, 22158]
private theorem eq39 : m27 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (4, 1, -1) (0, 1, 1) c39 =
  m39 := by decide +kernel
private noncomputable def c40 : List Nat :=
  [9, 33526, 300, 39817, 24009, 52, 118, 483, 43407, 384, 361, 38497, 43422, 619, 678, 43436,
    43444, 43456, 29440, 591, 38538, 510, 161, 24146, 22862, 527, 2193, 43486, 38578, 2686, 43499,
    43511, 43531, 1508, 1525, 43541, 43552, 42239, 1164, 1778, 1088, 1309, 17997, 18330, 1128,
    921, 1174, 22766, 43569, 2695, 43586, 38755, 43601, 1570, 43616, 43632, 2038, 43660, 19764,
    3250, 43671, 3860, 43692, 10251, 43699, 43716, 18661, 43741, 10426, 43746, 4118, 43765, 21578,
    6353, 43779, 43805, 6724]
private theorem eq40 : m39 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, 3, -1) (0, 1, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [30857, 6813, 16923, 24009, 6837, 22398, 22315, 22809, 22286, 23986, 6895, 22737, 7112, 7560,
    22402, 24270, 7726, 38538, 17092, 38578, 22862, 7333, 8027, 22791, 24293, 7761, 24146, 22764,
    43812, 29542, 22667, 38617, 18330, 43456, 17670, 17862, 29558, 9007, 1525, 24401, 8549, 19764,
    30977, 20183, 10251, 10284, 38599, 22914, 18313, 7181, 7231, 8684, 29932, 19620, 8718, 8727,
    2813, 8835, 23370, 9256, 39009, 23376, 29657, 24428, 8932, 20195, 11282, 29846, 9474, 39061,
    10310, 18663, 43830, 38856, 10673, 39245, 2577, 10751, 39302, 12662, 20585, 21055, 13959,
    21184, 14088, 14104, 21561, 43840, 39564, 31164, 16208, 30806, 16752]
private theorem eq41 : m39 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, 1, -3) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [30834, 30868, 30857, 31249, 40861, 39817, 31229, 31416, 386, 619, 7560, 43456, 591, 40753,
    22562, 7726, 17670, 41066, 38538, 22737, 42239, 38563, 1778, 24543, 22862, 43511, 17862,
    29542, 29558, 1508, 1525, 8549, 40167, 39982, 43444, 30936, 22914, 38578, 38634, 1128, 41246,
    43499, 1174, 38755, 43601, 8718, 8727, 38997, 42249, 39009, 23376, 38833, 39912, 29657, 24418,
    8934, 23428, 9335, 39061, 40127, 18661, 39197, 41557, 10751, 43869, 26331, 39302, 4118, 43877,
    9588, 4462, 43892, 39564, 40188, 31176, 40212]
private theorem eq42 : m39 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, 3, -3) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [9, 33526, 300, 6813, 16961, 24009, 16923, 6895, 483, 619, 43904, 678, 361, 527, 7333, 43456,
    7726, 43934, 43812, 17092, 43942, 17890, 2197, 8549, 41220, 2686, 17622, 43499, 18260, 17862,
    9007, 8718, 43541, 2228, 43961, 19764, 43976, 43996, 44008, 18681, 10426, 1088, 7181, 17997,
    18330, 1128, 1174, 24270, 1570, 43616, 43660, 20183, 44020, 3357, 3860, 10251, 9518, 44032,
    10673, 44058, 2570, 44075, 18875, 12952, 44084, 21561, 21578, 6353]
private theorem eq43 : m39 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (8, 1, -1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [6790]
private theorem eq44 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (2, -1, 1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (0,1,3) (4,3,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (0,1,3) (4,1,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (0,1,3) (4,3,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (0,1,3) (4,1,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done1 : Certified 17 23 dirs17 dirs23 (0,1,3) (2,1,1) (0,1,1) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-1,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-3,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-1,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-3,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (0,1,3) (4,-1,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-5,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-7,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-5,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-7,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (0,1,3) (4,-3,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-1,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-3,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-1,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-3,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (0,1,3) (4,-1,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-5,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-7,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-5,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,-7,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 23 dirs17 dirs23 (0,1,3) (4,-3,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 17 23 dirs17 dirs23 (0,1,3) (2,-1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done28 : Certified 17 23 dirs17 dirs23 (0,1,3) (4,3,-1) (0,1,1) R00.union m27 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done30 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,3,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,1,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,3,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,1,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq33
    sp33
private theorem done29 : Certified 17 23 dirs17 dirs23 (0,1,3) (4,1,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,7,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,5,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,7,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,5,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done34 : Certified 17 23 dirs17 dirs23 (0,1,3) (4,3,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done40 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,3,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,1,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,3,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 23 dirs17 dirs23 (0,1,3) (8,1,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done39 : Certified 17 23 dirs17 dirs23 (0,1,3) (4,1,-1) (0,1,1) R00.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq39 done40 done41
    done42 done43
private theorem done27 : Certified 17 23 dirs17 dirs23 (0,1,3) (2,1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done34 done39
private theorem done44 : Certified 17 23 dirs17 dirs23 (0,1,3) (2,-1,1) (0,1,1) R00.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done0 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,0,0) (0,1,1) R00.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done44

theorem complete : Certified 17 23 dirs17 dirs23 (0,1,3) (1,0,0) (0,1,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo2.R00.PosX

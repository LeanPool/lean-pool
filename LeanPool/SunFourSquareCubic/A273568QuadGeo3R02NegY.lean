/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R02Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R02.NegY
/-- Packed bitset 0 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask0 : Nat := sunMask% [
  "8ffd689fcd844f554fffffff3f0504cf4f511f85020f050ffffff54f47720ff5f88f051ffffff22ff7690f",
  "f7844f45764f45fffffff99fffb99f99b9dfd9bdff9fffbfbfbd9f9bb9df99b99f99b99f99b9df99fb9f9d",
  "f99f99b99f99bffffff99ff9bddfdfffffffffdfddf01ff9233ff3b44f55f22f2f2f3f0502af633ffffff0",
  "0f01000f89c00f016ffffff00f0f100f83c22ff12c0ff1044f45775f55520f1f8f8ff92fffffff8f5f0f8f",
  "ff0f9f858fff119fffffff9ff11f8ff38f8ff16f8f85ffaf633f8f810f8ff52faffbafcf557fcf454f8f5f",
  "2f0ffdf51f8ff11ff1f00f8fff1f85f08f8ff01f81f0ff81f45fc5f08f83fa0f8df22fe3f4ffc5ffaff3f8",
  "fff5f4cfc5f64fc5fa2ffbf46ffdfffffffdeffdf46f4fffffcdf4ef45f47ff5f46fc5ffffc5f76f67f66f",
  "45f4ef45f46fc5fffffffc7ff7fcefcff66ffff67f5dfdcfffe45f45f44f5d6c4f4f6fff5564cf45755f45",
  "644f47654fc5ef5f55764fc5ff4f65744ff56f4ff76dcffdeffffffecfcde64f5d680ffd289f8d822f3722",
  "0f0f0fff0f0f8f0514df45400f05001fa580ff056b9f9dff2f67300ff5404ff5280ff5044f47764f45430f",
  "1d41fff9313f1b915f11199f9f9f9fdd919f91311f11511f119f1f95911f31fffffff11f3951ff91915ff1",
  "393ffb155f557fdfddd31f191fafffbf3f73ff2f732faf6f2f3f672fffebbfff6faf2ff3af6fe7af2f636f",
  "2f67ffaf633f2fe32f2ff33f2ff32f6f677fff676f3f7f388ff9b89f89cccfddc88fcfcfbfafeccfcdffff",
  "fffa8f8b8ffffffdcfcfeffffff88f89988f898fffffe88ff98fcfcffeffefea8f99823fff211f31900f19",
  "044f5f4f1f15f0ff1f101f110ffffff08f9188df99e21f15f2ff33300ff1002ff12ffffff46f5576ff5552",
  "0f1f040fff245f4ff00fff088f8f8f1f4f008f0f501f4f04ff4f488f8f800f0f670f0ff4cf6f5c0faf000f",
  "ffa82fff0ccfcf76ff4f422f1f081ff9201f11800f11002f1f0f1f1f008f11123f33a88f9980ffd18fffff",
  "fa4f1ff32f33b0ff91002ff12c4ff5544f7577df55538f5d880fff2ffffff80f11cf2faf3f1f0f488f4138",
  "1f810cff455f0f81f80f017ffffffc4f45582f810c4ff5680ff30c4f45fe4f474a0f1f101ff9201f01821f",
  "11401f0f2fff0f00ffa110ff01001ff1017f81c01f05665f4df01f01101f81001ff1289ff9c55f4576ff45",
  "429f1f08fff9ffff27ffff11f0ff0fffff05f5ff11f0fff1f0ff01f2fff1f0fff1f2ff05f1ff01f0ffaff0",
  "fffff8fff1f6ff67f6ff45f2ff19f88fffa89f8f8b9f9b988f9f8f9f8f888f8b9a9f8b8abfaba8cffb888f",
  "8bfa9ffff8cf8bdffffff9bffbb8fffb8ccfcffecfcfca8fdb849ff934ff4dc09ff1f89f8f8f9f0f00ff01",
  "94df454ffffff29f81c89f8f629f07f1bf01109f81819ff128fff994dff577df45429f19000ffff11f0ff0",
  "0f1ff04f0fff1f0ff28f0ff01ffff9ff0ff8cf8ff00f0ffa0f0fff0f4ff22faff04ffffa8ffff44fdff7cf",
  "4ffffffff80ff9fc5f0f8f4f554a0fff0f7f276faf23391f111aff23280f81a80f01eb1f15fa0f011fffff",
  "f80ff1290ff10c4f457eff555e4f5d4ccfffe01f0f900f1f044f4f4f1f0ff08f0f101f8f100f0f244fcfc0",
  "4f0f62ff8ff26f0f5f0f8f81ffff280fff0ccfcff64f4f4f0f5g110/1fff9f5ff55f33f33f55f5fff1f15f",
  "99f99f55f57f33fb3ff1f91f11f11f31f35f11f11f1ffd1f11ff1fb3ffff55f55f75f55ff9ff9f00ff9fff",
  "ffff00f1ff00f2fff5f45f08f01ffff45f0ff01fa0f81fffffffb3f27f00f11f00f81f22ff3fffffff75f5",
  "5ffdf55faaf99f22fff211f119ffffff88f8f8f1f0504cf45501f05022ff3200f81888f89effffff00f011",
  "44fc5400fff380ff1044f4df66f67620f5f054ffde31f118f0f91110f0f0f1f1503fff1111f11198f8d898",
  "ff98f0f01631f0ffffffff1fff1010ff1690ff1054f657f4f6553fffb288ffdfabfaba88fb9888f8fcf9f8",
  "f888fab9cdfedcfafa988cf898ffffffbafefff8f8f9fffffffdffdea8ff98dcfcdffcfddda8f99ff1fff7",
  "fffd9df9f9d9fdf5f5f5f151f9f111f1f115f3f333fffffff5f557f5f55ff1ff91f1f911f1ff1g10/557f5",
  "f555f1ff9111fff701f11cf5f11400f1f4f1f15528f11505f11400f13424f9fc02f11620f57fffffff00f9",
  "1400ff16a0ff1555f55764f55420f1f4"]

/-- Packed bitset 1 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask1 : Nat := sunMask% [
  "ffd289f8d844f554fffffff1f0504cf4f501f05000f050ffffff44f45720ff5f00f051ffffff22ff7280ff",
  "5044f45764f45fffffff99fffb99f99b99f99b9ff9fffbfbfb99f99b99f99b99f99b99f99b99f99fb9f9df",
  "99f99b99f99bffffff99ff9bddfdfffffffffdfddf00ff9233ff3b44f55f22f2f2f1f0502af233ffffff00",
  "f01000f81800f016ffffff00f0f100f81000ff1280ff1044f45775f55520f1f0f8ff92fffffff8f1f0f8ff",
  "f0f9f050fff111fffffff9ff11f8ff18f8ff16f8f05ffaf233f8f810f8ff12faff32fcf557fcf454f8f1f0",
  "f0ff9f01f8ff11ff1f00f8fff1f85f08f8ff01f81f0ff81f44fc5f00f81f20f85f22fa3f4ffc5ff2ff3f8f",
  "ff1f44fc5f64fc5f22ffbf46ffdfffffffcefddf46f4fffffcdf4ef45f47ff5f46f45ffffc5f66f67f66f4",
  "5f46f45f46fc5fffffffc6ff5fcefcff66ffff66f5dfccffde45f45f44f55644f4f6fff5564cf45745f456",
  "44f45644fc5ef5f55764f45ff4f45744ff56f4ff56ccffdeffffffecfcde64f5d600ffd289f8d822f37200",
  "f0f0fff0f0f8f05145f45400f05000f8580ff056b9f9dff2f27300ff5000ff5280ff5044f45764f45420f1",
  "d01fff9311f11911f11199f9f9f9f9d919f11111f11111f111f1f91911f117ffffff11f1111ff91111ff13",
  "91ff1155f557fdfddd31f191fafffbf3f73bf2f732f2f6f2f3f672fffebbfff6f2f2ff32f2fe3af2f636f2",
  "f67ff2f633f2fe32f2ff33f2ff32f6f677fff676f3f7f388ff9b89f898ccfddc88f8f8fbfafaccfcdfffff",
  "ff88f898ffffffccfcdeffffff88f89988f898fffffe88ff98fcfcdfeffefea8f99822ffb211f11900f110",
  "44f5f4f1f15f0ff1f101f110ffffff00f91888f99e20f15f2ff33300ff1000ff12ffffff44f5576ff55520",
  "f1f000fff245f4ff00fff088f8f8f1f0f008f0f101f0f04ff4f400f8f800f0f620f0ff44f4f500f8f000ff",
  "f280fff044f4f76ff4f420f1f000ff9201f11800f11000f1f0f1f1f008f11123f33288f9980ff918ffffff",
  "20f1ff22f3330ff91000ff12c4ff5544f55775f55520f19080fff2ffffff80f110f2f2f3f1f0f088f01181",
  "f010cff455f0f81f80f017ffffffc4f45580f810c4ff5680ff10c4f45fe4f454a0f1f101ff9201f01801f1",
  "1001f0f0fff0f00ff0110ff01001ff1001f81801f01665f45f01f01101f81001ff1289ff9845f4576ff454",
  "21f1f08fff9ffff23ffff11f0ff0fffff05f1ff11f0fff1f0ff01f0fff1f0fff1f2ff05f0ff01f0ff8ff0f",
  "ffff8fff1f6ff67f6ff45f2ff19f88ffba89f8b899f9b988f9f8f9f8f888f8b989f8b8aafaba88ffb888f8",
  "bfa8ffff88f8b9ffffff99ffbb8fffb8ccfcffecfcfca8f9b809ff934ff45c09ff1f89f8f8f9f0f00ff011",
  "4df454ffffff09f81809f0f629f05f09f01109f81009ff128fff994dff576df45429f19000ffff01f0ff00",
  "f1ff00f0fff1f0ff08f0ff01ffff0ff0ff88f8ff00f0ff20f0fff0f0ff22faff00ffff80ffff44f5ff64f4",
  "ffffffff80ff9f81f0f8f4f55480fff0f3f272faf23391f111aff23280f81880f016b1f15f80f011ffffff",
  "80ff1280ff10c4f457eff555e4f5d4ccfffe01f0f900f1f044f4f4f1f0ff08f0f101f0f100f0f044fcfc00",
  "f0f62ff0ff00f0f1f0f8f00ffff280fff0ccfcff64f4f4f0f1g110/1fff9f5ff55f33f33f55f5fff1f15f9",
  "9f99f55f55f33f33ff1f91f11f11f31f15f11f11f1ff91f11ff1fb3ffff55f55f75f55fb9ff9f00ff9ffff",
  "fff00f1ff00f0fff5f45f08f01ffff45f0ff01f00f81fffffff22f27f00f11f00f81f22ff3fffffff55f55",
  "ff5f55fa8f99f22ffb211f119ffffff88f8f8f1f0504cf45501f01022ff3200f81888f89effffff00f0114",
  "4fc5400fff380ff1044f45766f67620f1f054ffd611f018f0f11110f0f0f1f1501fff1111f11198f89898f",
  "f98f0f01630f0ffffffff1fff1010ff1290ff1054f45774f4553fffb288ff9fabfaba88f99888f8f8f9f8f",
  "888f899cdfcdcf8f89888f898ffffffaafafff8f8f9fffffffcffde88ff98ccfcdffcfddda8f99ff1fff3f",
  "ff999f9f999f5f5f5f1f151f9f111f1f111f3f333fffffff5f557f5f55ff1ff11f1f911f1ff1g10/557f5f",
  "555f1ff9111fff701f11cf0f11400f1f4f1f15508f11501f11400f11400f9fc00f11620f15fffffff00f91",
  "400ff1680ff1555f55764f55420f1f4"]

/-- Packed bitset 2 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask2 : Nat := sunMask% [
  "g11/eg16/7g11/7ffffffefffffffff77fffff7fffff7g12/effff7g250/7g11/efffff77g17/7g17/7fff",
  "fe7g16/7g30/7g11/7ffffeg18/7ffffe7g11/7ffffe7g11/7ffffeg131/67ffff7g41/77g10/77g46/efe",
  "fffffefffefefffffffffefffffefefffffefffffefffefeg17/efffffefffffeg143/efffefffffefffff",
  "efffffffefffffefffffefffffeg15/eg13/efffeg23/efffffffefffeg53/efeg15/eg23/77g16/77g12/",
  "eg11/eg10/7g18/eg15/77g24/eg23/efffffeg11/eg17/efffffefffffeg141/77efffffffff6g11/e7g2",
  "8/77g18/efffffffff77g23/7efffffffffefffffe7ffffefefffffefffffeg16/7ffffe7eg22/7g232/6g",
  "11/efffffefffff67g29/7g52/6g35/7g23/7fffffeg23/7g341/77fffff7g10/7g11/77g11/7fffff7fff",
  "ff7ffff77g89/7g11/7ffff7g29/77g16/7g60/7g28/77g124/eg11/efffffeg65/eg35/7fffff77g10/7g",
  "17/77fffff7g11/7g16/7fffff77g115/"]

/-- Packed bitset 3 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask3 : Nat := sunMask% [
  "g28/7g11/7ffffffeg16/7g274/7g11/eg47/eg60/7g23/7ffffeg12/7ffffeg12/7g137/7g118/efeffff",
  "fffffefffffefffffffefffffeg23/efffffefffffeg143/efffefffffefffffeg13/efffffeg21/eg49/e",
  "g57/efeg39/77g16/77g24/eg45/7g25/eg59/efffffeg147/7feg21/e7g28/77g18/efffffffff77g24/e",
  "fffffffffefffffefffffefffffffefffffeg21/efeg279/6g30/7g52/7g59/7g29/7g341/77g16/7g11/7",
  "7g23/7ffff77g101/7ffff7g29/77g16/7g89/77g142/eg296/"]

/-- Packed bitset 4 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask4 : Nat := sunMask% [
  "g11/eg28/7ffffffeg16/7fffff7g12/eg255/7g11/eg47/eg60/7g41/7ffffe7g11/7g136/e7g59/7g46/",
  "efefffffffffefeg15/efffffffefffffefffffeg23/efffffeg143/efffefffffefffffeg13/efffffeff",
  "fffeg15/eg13/eg27/efffffffeg57/eg41/77g16/77g24/eg29/eg15/77g24/eg29/eg29/efffffeg147/",
  "7fefffffffff6g11/e7g28/77g18/efffffffff77g34/efffffefffffeg293/7g23/6g30/7g88/7g395/77",
  "g16/7g11/77g28/77g101/7ffff7g29/77g16/7g89/77g124/eg11/efffffeg108/7g35/7g11/7g23/7g11",
  "5/"]

/-- Packed bitset 5 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask5 : Nat := sunMask% [
  "g40/7ffffffefffffffff77fffff7fffff7g12/effff7g250/7g17/7g41/eg258/7g47/7g70/efeg15/eff",
  "fffffefffffeg29/efffffeg143/eg35/efffffeg15/eg13/eg35/eg99/77g88/7g25/eg41/eg17/efffff",
  "efffffeg141/7feg21/e7g28/77g18/efffffffff77g24/eg21/efffffffefffffeg21/efeg255/7g11/eg",
  "12/7g29/7g118/eg23/7g341/77g28/77g23/7g95/7g11/7ffff7g29/77g16/7g60/7g28/77g136/eg125/",
  "7g17/7g41/7g116/"]

/-- Packed bitset 6 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask6 : Nat := sunMask% [
  "g28/7g11/7g17/7fffff7g23/7g617/7g72/eg23/efffffeg23/efffffefffffeg251/eg100/7g42/eg71/",
  "eg59/efffffefffffeg143/eg22/7g29/7g18/eg10/7g24/eg29/efffffeg23/eg280/7g29/7g485/7g29/",
  "7g11/7g119/7g35/7g107/7g439/"]

/-- Packed bitset 7 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask7 : Nat := sunMask% [
  "g10/deg15/edffff6fffffe7g16/77fffff5fffff5g12/effff7eg10/7g133/effefefffedg16/dfffffdd",
  "dfffdffffffffeffdfffffffeffffffefffdg10/ddffffdg17/7g11/edffff7dg29/dg34/7g20/7fffff6g",
  "17/6ffe7g11/df7fff7fefffff6fff7fffff5fffffffefff5g46/cdfffffffeg14/ddg13/effddfffffdg2",
  "8/dffffffff7ff65f7ff7g12/df6ff6df7fff7ffff5g11/77g10/75fffff5g11/dg10/ddffff5dfffffffe",
  "ffedc6fffff6ffcfeg12/6ffe7ffffdffffffff7ffd7eg10/7fffff5dfffffeefffdefffffffffdfffffdd",
  "g118/7fffff7fefffffefffeg29/7fefffffffff7fffffffeg11/efffffffff7fffff7g11/edceffffceg3",
  "8/dg19/dg10/deg15/dg11/77g12/eg39/77g12/efffffeg15/77ffff7ffffffff6fffffeffffceffffeff",
  "fffdefffff6fffff7g10/d6ffffe7fffff6g10/cfffffeeffffeg143/cg11/dffff7fffff7g11/5g17/5ff",
  "fffdg12/eg10/7g16/6dg10/cfffffdfffffedffff67g10/ddffff5ffffffdffff55fffff5g23/5g25/eff",
  "efffffcg26/eg14/dg29/dfffffdg119/7ddffffffeffcfffffcfdfff67ffff77g10/d5dfffdffeffd7g23",
  "/dg16/5dfffffff7g23/6ff6ff7ffffffff7g14/eg23/eg32/7fdfffffdg15/7g11/7fffffdfffff5g41/5",
  "fffffdg236/7ffdfffffdffffffff7ff77f7g20/7ff7ff55fffffdg22/55fffffdg13/7ff7ff7ffffffffc",
  "dffffedg10/dffffff5g10/77f7ff55fffff5g22/55ffffddfffffff7ff77g19/7ff77f7ff7ff7g23/7fff",
  "7g28/77g17/5g17/dfffff5g23/7g17/5g23/dg25/effcfefffcffffffffeffeg11/dfdg15/dg14/eg14/d",
  "g25/dg16/5dg22/7fffff5fffffdfffff5g23/7fffffdg22/dffffffdfefffdfeg14/dg24/dg23/dffffdf",
  "f"]

/-- Packed bitset 8 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask8 : Nat := sunMask% [
  "g11/eg28/7g16/77fffff7g18/eg255/7g11/efffff7g132/7g17/7g11/7g136/e7g47/7g70/efeg15/e7g",
  "17/7eg23/efffffeg143/efffffefffeg31/eg29/eg27/efefffffeg154/7g18/eg15/77g24/efffffeg53",
  "/efffffeg172/7g48/eg51/efffffeg36/7g52/eg215/eg11/7g545/77g59/7g71/7g34/77g46/7g59/77g",
  "17/7g47/7g17/7g52/eg144/7fffff7g11/7g23/7g115/"]

/-- Packed bitset 9 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask9 : Nat := sunMask% [
  "g33/6fffffe7g23/7g23/7eg203/eg45/7g17/7g86/7fffff7g17/eg23/eg23/eg140/e7f7ff7g17/6ff7f",
  "fffffff7g30/7g49/7g17/efff7g43/eg146/7feg59/eg11/eg27/effeg158/77g40/7ffffffffefffffeg",
  "29/7g225/7g36/eg57/eg36/7g280/7fffff77g11/7g52/7g155/7g314/7ff77f7g20/7g108/7g11/7g37/",
  "7fff7g22/7ff7ff7g78/7g133/eg47/eg87/7g11/7g139/"]

/-- Packed bitset 10 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask10 : Nat := sunMask% [
  "g33/7fffffe7g16/77fffff7g23/7eg249/7g17/7g300/7ffff7g17/7ffffff7g16/77g46/7g41/e7g48/e",
  "g141/7g41/7feg17/eg11/eg190/7g12/eg27/7g270/7g36/eg27/eg29/67g316/7g30/7g40/7g473/77g1",
  "19/7g11/7g53/7g22/7fffff7g78/7g47/7g88/eg132/7g151/"]

/-- Packed bitset 11 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask11 : Nat := sunMask% [
  "g11/eg21/7ffffff7g16/77fffff7fffff7g12/effff7g250/7g11/efffff7g65/7g234/7ffff7g41/77g1",
  "0/77g46/efefffffffffefeg15/eg43/efffffeg135/7fffff7fefffffefffeg29/7fefffffffff7g19/ef",
  "ffffffff7g17/efefffffeg99/77g53/7g18/eg15/77g24/efffffeg35/eg17/efffffefffffeg166/7g29",
  "/7g18/eg10/7g28/eg17/eg30/7fffff7g23/7g232/7g11/eg11/77g29/7g514/77g119/7g11/7ffff7g29",
  "/77g16/7g23/77ffff7g30/7g28/77g17/7g47/7g17/7g52/efefffeg138/7fffff7g11/7g23/7g115/"]

/-- Packed bitset 12 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask12 : Nat := sunMask% [
  "ffffdfffffdff4f756g10/dcfdf7fff7fe7ffffffcfffffff4f67ff4ff5fffff57g11/effff7df7fe7g14/",
  "dg11/dffdg14/dg17/dffdffdfffffdffdffffffffdffdg26/dffdffdffdfffffffecffdfeefffeffffdce",
  "g12/dfffdffffffeffedg14/cfeffeefffeg18/eefffdfdffdffffffffcf7f6fefff6ffffdcfff7dffffff",
  "ffdfff5fdff7dfdffdefdff5ffff777fcfedffefffefffffffff777fff754fdf7fefeffdf7ffffff5ffdf7",
  "6fffffdffff7dffff67ffff7ffffffdffdf7fffffe4ffff6fffff7ffffffeffffffffdfeeg125/dffff7ff",
  "f5fe5f7dfe7feffffffdfffffff77ff7f7dffff75ff5ff7f77g11/5ff5ffdffffffffdffdffffffffdffdf",
  "e5f7dfecg10/e6fff766fefefffffcffffff6ffefffffffffdfffdg17/774ffffeffffff7fff776fef7f5f",
  "ff5f5fff5ffffff7ffffff5f777fffffffdfffd7dff7f77f77f7fffffffff7d75f77fffffff7ffff7g13/7",
  "fff5g13/7f7f5fefffffff7fff7f7fffefff6fffffefffffffff6fffffffff7fffff6f6f6fefefffffffff",
  "efefffefffff7fff7f6fff7fff7f6f7f7f7fcffdfffffdffcffdeeeg35/efeg15/dffdffffffefdffddfef",
  "efffffffeg15/77ff6fff6f6g41/7ff7ffff777f6fffffffffefffffffff77ffff777f6f7f764ffff7ffff",
  "fedfffeeefffefffffc6dffff67ffff7ffff6fffffd64fff674ffff6ffffff4ffffeefffef7fff7eefff7f",
  "fffffe6fff5g108/e4g10/e4ff5ef6fff7fffffeffffffe7ff7ffffffff7ff5g17/57f7g14/77f7ff7ff4f",
  "f74e4fff5fffffffff7dffdffdef7fef6fffffcffffdffff67ffffff6f7fffdf5f6f6f5fffffff777f7fed",
  "ffffffefdffddf7f77ffff774g222/6dffdf7ff7dg12/efdfffc6ff75g20/dfffe6dfffffff757g11/efff",
  "fdd7ffff7fdf754eff7d477g10/e6f7ffeffeg11/7ff67g22/eefefffffffff6feffeeg10/66fffffff7ff",
  "fffffff5g11/5ff57f7fff7g13/7ff7ffffff7f5ff5ff5ffdff5ff5fffff57g13/7ff77f7ff77ffff55fdf",
  "fd5fcfffffff7fff4f7f7f6fef7fdfffffff7fff7fefffcfff7f5fffff4f6f7fffefffff7fff4fefffffff",
  "ff5fffffefefff4f7f7f6f7g114/dffff75ff7f77ff7fffffdfffffdfffff7f77g11/dff7f7fff5ff5g11/",
  "dg17/7fffff5fffffffecg10/e4f7ffeefffffdffdfedf75ffff7fffffffff7ff7ffffffff7ff7fefffdff",
  "4fedfeg12/7fffffdf75fefffff77ffff7ff75g14/dffdd7df75f77f77f7ffff7fdffddfdffdfffffff7ff",
  "fd775ffdg14/7f7fff7f777ffffff7cffdf7fff5ff4ff5776fff7fdffddffffff7fff7ffcfffdfdffdff6f",
  "f77fdg10/7fffdffeffffffff5f76ff77f5ff55ffffffecffdg13/eefefefdfffcefffffeffefffffffcfd",
  "ffddfffffffefeg25/dfefefffdffddeefffff5g11/dffdffffff7fffffffdf75ffff77ffffff7fffffff7",
  "f777fdff5fffffd7f5ffdg16/77ff7f777f5ffdffdg11/dffdefefffefffffffdffdffffffffcfffcg10/d",
  "ffcg11/effdffeg17/cffdcfcfffc"]

/-- Packed bitset 13 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask13 : Nat := sunMask% [
  "ffffdfffffdg17/ddfffffff7ff7ffffffdg10/7ffcff5fffff5g12/effff7g128/dffdg23/ddg13/dfffd",
  "g25/efffffffffeg19/effffffffdg23/dfffffdg29/dffffffffefffffeg20/dg32/dg11/7g11/dffdfff",
  "fffffcg17/eg146/7g47/7g44/7g77/6g11/7g11/7g119/eg57/eg13/efffffefffff7g15/ef7fffffefff",
  "fffffdffdfffeg55/dg11/dg32/7g62/eg35/4g11/dfffeg11/dfdfffff7g21/efcg11/4fffffefffef7g1",
  "31/5g11/dg26/7ffffffff7g20/5g26/6ff7cf5g21/eg11/dffffdfffff7ffffffff7fffdfffffefdfffff",
  "fff7ff7ffdg23/7dg232/dg23/5g53/dg17/dg38/7g23/eg11/6fffffeg29/5g11/dg23/7ff7g11/7g47/7",
  "dfffffffdg11/dg11/dg11/7fffffdfffff5g23/5g11/5g11/7fffff7g137/dfffffdfffff7ff7g11/dfff",
  "fffffdff5g44/cg11/dg14/dffdff5g14/7ff7g11/7g35/5ffffffff7g23/dffdffdff5ff7g11/dffddg16",
  "/dff5g23/7ff7g17/5ffdg14/dg14/dfffffdffffffff7ffdg17/eg20/dffffffffdffdg20/dfffdg17/dg",
  "13/eg39/dfeg17/dg59/5g23/7fffff5g35/dffdffffffffdg17/eg11/effdffeg17/effdffdffff"]

/-- Packed bitset 14 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask14 : Nat := sunMask% [
  "g33/7fff7fe7g16/77ffeff7fffff7g17/7g170/dg29/eg49/7g17/7dffffffffdg11/dfffffdffdg34/7f",
  "ffff7ffffffff7ffffff7ffff7g11/7dffff67ffff7ffffffdffdf7fffffecg10/7g15/dg133/7fff5ff5f",
  "7g20/77ff7ffdg11/7f77g11/5ff5g11/dffdg11/dff5f7g14/e7ffff7g17/6ffeg32/75g11/7g11/7fffd",
  "f5g121/7fff7f7g23/7g17/7feg13/eg11/7g13/7feg16/dg44/eg17/dg11/dffdg28/7g54/7ffff7g29/7",
  "fffff7ffffffff7fffffedg16/effffff7g17/6fffffcg11/5g11/7g143/5g35/7ff5g17/5g17/7fffffff",
  "f7fffdg15/7dg23/dffff67ffffffff7g11/dfffffff77g262/7dg19/eff75g25/eg27/dg16/7dg122/5g3",
  "23/7g17/dfffff7f77g14/7fffffdff5g55/eff7g14/eff75g17/7g11/7fffffdg28/7dg125/5ff5g26/7f",
  "fffffffdffdff6ff7ffdg38/dg43/effeg13/dfffffffefeg36/ddg39/75ffff7g24/5fffffdg26/7f7fff",
  "7ffdg14/dg17/dffdffffffffdg17/eg11/eg23/effdffdffff"]

/-- Packed bitset 15 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask15 : Nat := sunMask% [
  "g58/7g11/7g17/7g20/dg11/dg17/dg29/dffdffffffffdg29/dffdffdg41/dg29/dg33/dg61/dg11/dg27",
  "/5fdffffffffdf7g11/7g11/7dffffeg12/dffdf7ffffffdg10/7g149/7fff7feg45/7g14/7g28/e7fffff",
  "dg10/efffff7g17/eg16/dg18/75g11/7fff7fffffff5fff5f5fff5ffffff7ffffffdg16/7dg20/7f7fff7",
  "g48/7g49/7g35/7fff7g11/6f7fff7ffffdfffffdg90/eg67/7ff7ffffffff7g26/77f7g233/dfffffffff",
  "7g28/dg17/5ff7g14/77fffffff5fff5f5fff5g23/7g10/dg14/7fffdfffffff5ffffffff7g29/75g222/6",
  "fffff7fffdg19/6fff5g26/dffffffff5g29/54ffffd4g109/dg11/dg38/5ffffffffdffdfffffdg29/5ff",
  "fffdffdg11/dfffffffff7g19/dfffff5g23/5g11/7g11/5g122/dg26/dg29/5ff5g35/5fffffffeg11/ed",
  "g16/edff5g14/7ff7ffffffff7ff7fffffdg26/dff5g115/7fffdf7fff5ffdffff7g30/dffdfffff7ffdg3",
  "5/5ff5ffffffffdffdg25/efffffeg12/dffddg43/dffddg103/7fff7f7fffffdg29/dffdg62/dffdffdff",
  "ff"]

/-- Packed bitset 16 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask16 : Nat := sunMask% [
  "g58/7ff7ff7fffff7g146/dffdffffffffdffdg26/dfffdg59/dg17/7g29/7fffffdg41/7fffffdg10/dff",
  "ffffffdffdff7g29/dffdffffffff5g160/7g12/7g29/7ff7fffff7g66/777g16/eg12/dfffdg18/77g11/",
  "7fff777fff7f5fffdfffff5g193/7fffff7g26/dg78/dg28/7ffffff7g52/7g36/777ffff7g23/7g16/7g1",
  "8/7ffffff7g11/7fff7g17/7g108/eg12/dfffff7fff7g12/eg12/7ff7g17/5g17/77ffff7ff5fffceffff",
  "5g16/dffffff7g23/7fffffdg16/7g17/ddffff7fffff7cg222/6fffff7fffdg19/6fff5g25/7dg44/dg11",
  "0/5g11/dff5ff7g29/5ffdffffffffdffdfffff5g20/7ff7fffff5dffffddfdg11/dg29/dfffff5g23/7g1",
  "1/5g11/5g128/5fffff7g14/dg20/dffffffff5ff5g29/7g13/edg11/dg16/edff5g17/7ffffffff7ff7fe",
  "g24/7fffffdff5g125/5ffdff5ff7g23/dfffffdffffffff7ffdg29/7ff7ff5ffdg116/7g71/7g23/7g26/",
  "dffffffefffffffdffdg62/dffdcfffffd"]

/-- Packed bitset 17 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask17 : Nat := sunMask% [
  "dfffdfdfffd9ffffddfffffff3ff5fdfffffd7ff59fffffdg10/7ff3ff5fdbff5ffffffffbfffff7ff7ddf",
  "ffdg122/7ffdfffff7bf6ff5ff2fffff3ff5fefff7ffffffff6fffce2fffdefff7effffffe2ffffe6ff7ee",
  "ffffag18/effffafeg11/ag11/bg23/eg11/efffffafffffbfffffafffffag11/eg11/7ffdffffffff7ff9",
  "ff6g29/7ffdfffffbffefffff6ffffffffdffeg11/effdg140/7ffffffff7g11/7ff7fffff7ff7fffff7fe",
  "ffffff7g53/6fffff6fffeg12/effffff6fffeeffffeg18/e6fffeeffffee6fffff7fffff7fffffffffeg1",
  "09/eg11/6ff7ffffffff7g17/6ffffffff7fffff7ff6ff7fffff7ff7ff7ffefffff6ff7ff6ff7fffff7fff",
  "ffffeeffffdffffffefffcfafffefbffffeg12/efffcg18/caff9fdbfffbffffffeefffcfeg14/9affffff",
  "dfff19feffdcg10/dfffffffcfff18ffffffcaff5cffffffefffdfffff3fceff1acag10/cg11/effffbc6f",
  "ffedffffff3fff8g12/cbffffc3fffbfffffdfafffaeffffff2ffffceffffc6fffecffffae2fffecefffff",
  "ffffceffffag108/c7fffefffffff2ff1cf2fffff3ffffebffffe3ff18fffffff2g16/c6ff5ff3fffbceff",
  "fed2ff3ce6ff5ff6ff7ceg11/dfffddffff1cg12/cfff3fcfff38fffffcdffffcefff7effffffcfff7feff",
  "f3aeffffbcfffdcdfff5fffff5ceffffag108/eefffefffffdfbffb9fafffaffffffebffbfeffffefffffe",
  "cefffcefffbfebffffceg16/cfffbccffffffefffcffffbacfffdfdfffdfffff9g13/cfff1g49/cfff9fdg",
  "15/9feg12/eg16/efffffe7g10/eeffffefffffeefffffeffffe6ffffeeffffeeffffeefffffeg10/d7fff",
  "fdffff9f7fffdfffffff7g11/3fffbfffffff3fffbg13/7g11/bfffbd3fffdf7fffffffffdfffffffefffe",
  "fffff9fafffafffffff3g11/3fff9f6fffef6g17/6fffff2fffffffffaf2g11/6g118/dfffffdfff5ff3ff",
  "3ff7fffff3ffffdbff9ff7ff7ff7ffffffff5fffff7ff3ff5fffffffdffffffbg10/d7ff5g11/bfceffdff",
  "ffffff6fffffeffffffff5fcfff1g13/eeff7ffffffff7ff7fcefffffeff3ffeg11/7ff5fffff5fefffbfe",
  "efffedg12/efffeffffdfffff5fcfff5efefffeceffdceffffeffffffeeffdg13/eefffeceffdffeff7eef",
  "ffffdfffffffff5df6ff5df2fffbffff5fffffffdffff9fefffddeffffffff7ffbg16/daffffd3ff5dd6ff",
  "5ff6ffddfffffbceffdffffffbffffd8fffffefbffffdbffbfcfffddfffffcg13/ag22/eafffcfefffffff",
  "ffdefffbff7fffffffffdfbfff9fffffff7g15/df7g23/7fffff3fffbfbg17/7g10/dfffffdfff3fffff1f",
  "fafffffbffdfebff5fcffffffeg16/eag10/daff1feafffffaff5fdfff5ffeff5fffffff"]

/-- Packed bitset 18 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask18 : Nat := sunMask% [
  "g11/bg13/bff7g11/7g17/7fffff7g272/ag11/bg23/eg35/ag23/7g11/7ffbffeg29/7ffffffffbffffff",
  "ff6g176/7g20/7ffffffff7ffffffff7g53/6fffffefffeg19/efffefffffeg23/efffffef6g11/7g131/7",
  "g11/7g17/7g29/7g11/7g23/eg11/efffeg55/bfffbg40/7ffefffeg22/7ffffffffefffeg19/eg35/7g11",
  "/bfffbg19/3g11/bfffbg19/7g11/3g131/7g11/3ff3efafffffbfffffbg41/3fffffffffef2fffeffffff",
  "f6ff7eg53/efffffeg23/afffffbfffffeg11/efffffbg250/3g53/bg17/bg14/eg23/7g11/eg17/efffff",
  "6g23/eg11/7g23/7g11/7g11/3g17/7g11/bfffbf3g35/bfffbfffffffbg11/bg45/bfbg140/7ff7ff7g20",
  "/7ff7g68/eg17/eg14/bg14/eg14/7ffefffffeg26/7fffffbg101/7g116/eg15/afffffefbfffffbffbg1",
  "2/eg37/afffeg16/bg14/bfffbfffffff7g41/7fffffbfffbfbg17/7g26/3ffefffffbfffffbg41/eff7ff",
  "ffffffbg11/eff7fffffff"]

/-- Packed bitset 19 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask19 : Nat := sunMask% [
  "g28/7ffffffff7ff7g17/7fffff7g23/7g248/eg35/eg35/eg35/7fffff6g47/6g167/7ffffffff7g29/7f",
  "fffffff7g53/6fffff6fffeg19/efffefffffeg19/6fffffffffef6g11/7fffffffffeg121/7g11/7g59/7",
  "g23/eg11/efffeg89/eg10/7g30/eg31/eg35/6g15/eg19/7g15/eg13/efffff6fffefffffef6fffeg11/e",
  "g115/7g11/6ff7ef6fffff7g11/7ff7eg25/6ff7g14/6fffefffffff6ff7eg23/eg16/7fffff7efffffeff",
  "fffeg16/7ffffffeg11/eg10/7eg256/7g86/eg23/7g11/eg23/6g23/eg11/7g11/7g11/7g11/7g11/7g17",
  "/7g17/7g47/7g11/7g11/7g17/7fffff7g11/7g11/7g128/7ff7ff7ffffffff7g11/7ff7g23/7g44/eg11/",
  "7fffffeffffffff7fffff7g14/eff7g11/7ffeg32/7g107/7g138/eg23/eg37/eg47/7g41/7fffff7g23/7",
  "g29/eg53/eg23/eg10/"]

/-- Packed bitset 20 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask20 : Nat := sunMask% [
  "g217/7g17/7fffff7g23/7fffdg19/7g146/dg11/dff7g32/dg41/dg140/7ffffffff7g11/7ffffffff7ff",
  "7g74/7g16/eg11/effffeg31/7fffff7fffff7fffffffffeg133/7g59/7fffff7g33/dg12/eg35/eg22/dg",
  "28/7g25/eg23/eg16/eg12/eg11/effffff7g35/7g35/7g11/7g130/e7g15/df7g10/eg39/5ff7ffffffff",
  "fef7ff7fffff5ff7ff7ceg21/ddg12/efff7fefff7g12/cefff7g11/7ffffffeg10/ddffff7fffff5ceg22",
  "1/efffffffffdfffffdg13/efff5g71/dg110/7g15/dfffffff7g11/7g11/7g51/dg89/eg142/5fffff7ff",
  "ffffff7g11/7ff7g11/dfffff7fffff7g26/7ff5g13/eg27/5fefff7g13/efff7g11/7feg24/7ff5fffff5",
  "feg39/7fffff7g59/7g17/5fffff5df7ffffffff5g62/7ff5ffffffdg115/7g23/7g47/7g23/7g26/5g83/",
  "5fffffff"]

/-- Packed bitset 21 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask21 : Nat := sunMask% [
  "ffffdg11/ddfffffffbffdg11/d9g22/dffbg149/7fffffffffbfffffff3fffff3g17/7fffff3g17/3ffff",
  "f7g33/bg25/bg23/eg35/ag26/dg11/9ff7g38/bffffffff7g167/7ffffffff7g11/7ffffffff7g17/7g59",
  "/6g23/6fffffffffeg23/efffffef6g11/7g134/7ffffffff7g17/6g14/7fffff7fffff7g14/7ff7g11/7g",
  "24/dfafffffbg17/eg23/affbffbfffbg40/3ffffffdg10/dg11/1g12/dg10/dffffffffefffffbg27/bf7",
  "g35/3g11/bfffbg19/7g11/3g131/7g15/df2fffffbfffffbg41/7fffffffffef2ff7efffffff6ff7dg17/",
  "dffff9dg16/bfffffbg12/cg23/eg10/dcg11/cfffffbg124/bffeg14/bg14/effffffffbffffffffeg20/",
  "bg17/bg17/bg17/3g71/bg228/9fffffbfffffffbg11/bg35/bg11/bg140/7fffff3ffffffff3fffffbfff",
  "ff7ff7g38/bg26/bg35/7g14/eg14/7ffeg32/5fffffbg24/effffdfffff5fffffdffefffffefffeg31/eg",
  "11/eff7g264/dg25/7fffff3fffbfbg17/7g20/bfffff1ffafffffbffdffbg41/afffffbfffffaff5fffff",
  "fffeff5fffffff"]

/-- Packed bitset 22 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask22 : Nat := sunMask% [
  "6cc6566ee54e64d4467fd557fffffff4c6ffe4f46ff5ddff75dfff74c74e64c4fff7dd5f64cf46fffffff6",
  "cf66g13/4c456edefcfefffefecdfcg14/ccfcfeccg10/ddfdffccfcfeccffffddfdfeccfcfffffffeccfc",
  "ffffffffccfcffccfcfeccefcefeccfffffffffdffdffffffffcecffffffffdddfffddfddeccdccg12/ecc",
  "fdcffffffecfffefffffffcccccfccfcdefcecc67f4ceffffff7ff5d5fffffff5c6cf65c4ef75d5df75ffd",
  "d65f5ef65ffc5f5d5d565cfc4ffffffe7efe6fffffff5d4f4ffc4c46ceec466e4ee66dfc47fd7d5fffffff",
  "4c7cf64c4ff75d5dffddfdd66e7eeecfdcdfdf5d564cfd4ffffffe6cfc6fffffff6e6e6f6e6e66dc64f66e",
  "4ff74f44f7fdf5ffffffff5d7ff64cf6f75d55f75df5feecfcf6cf44fffd55feccfcfffffffe4cf4ffffff",
  "ff4cfcff4c44fedc64ce7e44f65d4fc7fd57dffffffffe6cf67ef6ff5d55f75df5f67e76e67cc4ff5f55d7",
  "5df4cffffffedffcefffffff5c4dcf5c44c6ccf4766ec4e64de647fdd5dg12/64cc6fffffffffdfdd66ef7",
  "6f4fc45f5fd7575df55ffffffe6efe6fffffff4ecc4f4fc447fd74667f76e64d746g13/4d7df6dd5ff77d5",
  "5ff5df5f64d756fffffff5dfd7g13/4df46ffffffffdfc6f4d5467cc6c477e4cf74d4c47fd5d5fffffffff",
  "7cff5c4ef7fd5dff7ffff74f5c4fccccdfddfd774cfc4fffffff6cfd6fffffff4c4c4ffffffedceecfffff",
  "fecfcccg36/eccdcefccecdfdddddeccfddffffffeccfcefffffffcecccffffffffe666f6e6fef6fe66fff",
  "77ffffffff6e6eff6f66ff7f77ffffffff6e766f6e677f7f7f7f6ef66fffffff6ef66ffffffffe6e6fef66",
  "66ccff6e6efffecdffeffdg10/4fffff4cfff75dffffddfff76cff6f4cff7fddfffe5cff6ffffffe6eff6g",
  "13/cfff67fd7d7f7f5df75d5d57fd5f5fffffff5d7dfffddfffddddf75dfdd75ddd575d7d5f5f5d575dfd7",
  "fffffff5dfdg14/5d5f5efdecceff66f64d54ffffff7fffffff4dfcf6cd4fffddddffddfddecddcc64dff5",
  "f5d55564df4fffffffefdf46fffffff4d4c4f4d444ffffffffe45fffd4dfffd55ffffffff4c6dff6e67fff",
  "fffff5df5ffccdfff5df5fffd55ffecf5g20/4e4fffcccdg110/cc644fef44efcd545ffd555fffffff4c7c",
  "fffffffffd55ff5df5dffe767f4c45ff5d55dfccfccfffffff4cf4fffffffffc6e4f4c4cc6cce4477f5df6",
  "4f445ffd555ffffffffc6cf6fc46ffffffff5df5d6cc54464e54ff7d55564cf44fffffffccfcefffffff4c",
  "fc4f4c444g114/77f55f64d44f7ff55ffffffff6c6ff64c46f7fd55ffddfdf6fc5ff64c44ffddddf64cf5f",
  "ffffffe4cf4ffffffff4c4cffcc44fecffc56fffef64dfc57fdfd7fffffff4dfcff4dfeff5ffdf75dfdf64",
  "dfc564ffc5f5ffd564dfc5ffffffe6ffeffffffffcdfc7ffffffffd755fff55fffdd5dfff555ffffffffd7",
  "dfffd57fffd5ffffdffdffd555ffffffffd557ffdf55ffffffffdfdfffffffffd5d5ffdddd7ff757ffffff",
  "f7f77f7ff557fffffff5f7df75f57f77f77fffffff75fdf775f577fdf5577fffd7fffffff5ff5ffffffff5",
  "f5d7f7f7776fce6466ff6e64dc447fdd5ffffffff4cecfffffff75ddff75df5deccdcc75dd55f5dd5564cf",
  "44fffffff4cff6ffffffffccd4f4cc4f6dc64477e64ff5ff54g13/5c6cf75c46f75df5f75dfddfdc54465c",
  "445f5df5565cf44ffffffedcfcefffffff5c4c4ffffff6cc64666f54e64fc467ff777fffffff4c6cf6fc46",
  "ffddddf75dfdf67e76664c467f5d55766cf46ffffffefcfcffffffff4f4c6f4c4676cd644g12/7fd755fff",
  "ffff4f6cf64d46f7fff7f75df5d66f76664d445f5d555f4df44ffffffe6df57fffffff5f5d5f5dd55effe4",
  "466f4fe66f644fff557fffffff7f6cf66f46f77f77g13/6ef4f7f7f5d56fff44g10/46fffffff6f6e6f7ff",
  "4f6ccf4f66e54ff4dd4f7fd55ffffffff4cfcf64e57f75d55f75ff5f6fd54f6cc54ff5d55f76cf4fffffff",
  "e4cf4ffffffff4fdcff4cfff"]

/-- Packed bitset 23 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask23 : Nat := sunMask% [
  "6cc65666e54e64d4467fd557fffffff4c6ff64f46ff5d5ff75dfff74c54664c4f7f5d55764cf46fffffff4",
  "cf66g13/4c456edcfcfefffefecdfcg14/ccfcfeccg10/ddfdffccfcfeccffffddfdfeccfcfffffffeccfc",
  "ffffffffccfcffccfcfeccefcefeccfffffffffdffdffffffffcecffffffffdddfffddfddeccdccg12/ecc",
  "fdcffffffecfffefffffffcccccfccfcdefcecc67f4ceffffff7fd5d5fffffff5c6cf65c4ef75d5df75ffd",
  "d65f5ef65ffc5f5d5d565cfc4ffffffe7efe6fffffff5d4f4ffc4c46cc6c466e4ee64dfc47fd5d5fffffff",
  "4c7cf64c4ff75d5dffddfdd66e7e6ecfdcdf5d5d564cfd4ffffffe4cfc6fffffff6e6e6f6e6e66dc64f66e",
  "4ff74f44f7fdf5ffffffff5d7ff64cf6f75d55f75df5feccdcf64f44fffd55feccfcfffffffe4cf4ffffff",
  "ff4cfcff4c44f6dc64c67e44f65d4fc7fd57dffffffffc6cf67ef6f75d55f75df5f67e76e65c44ff5f55d7",
  "5df4cffffffedffcefffffff5c4dcf5c44c6ccf4766ec4e64dc647fdd55g12/64cc6fffffffffdfdd66ef7",
  "6f4fc45f5dd7575df55ffffffe6ef66fffffff4ccc4f4fc447fd74667f76e64d546g13/4d7df65d5ff75d5",
  "5ff5df5f64d556fffffff5df57g13/4df46ffffffffdfc6f4d5467cc6c477e4cf74d4c47fd5d5fffffffff",
  "7cff5c4ef7fd5df77ffff74f5c4fccccdf5dfd774cfc4fffffff4cfd6fffffff4c4c4ffffffedceecfffff",
  "fecfcccg36/eccdcefccccdfdddddeccfddffffffeccfcefffffffcccccffffffffe666f6e6fef6f666fff",
  "777fffffff6e6eff6f66ff7f77ffffffff6e766f6e677f7f777f6ef66fffffff6ef66ffffffffe6e6f6f66",
  "66ccff666efffecdffeffdg10/4fffff4cfff75dffffddfff74cff6f4cff7fddfff65cff6ffffffe6eff6g",
  "13/4fff67fd7d777f5df75d5d57fd5f5fffffff5d7dfffddfffddddf75dfdd75d5d575d7d5f5f5d575dfd7",
  "fffffff5dfdg14/5d5f5efdecc6ff66f64d54ffff7f7fffffff4dfcf64d4fffddddffddfddecddcc64dff5",
  "f5d55564df4fffffffefdf46fffffff4d4c4f4d444ffffffffe45fffd45fffd55ffffffff4c6dff6e67fff",
  "fffff5df5ff4c5fff5df5fffd55ff4cf5g20/4c4fffcccdg110/cc644f6f44ef4d545ffd555fffffff4c7c",
  "fffffffffd55ff5df5dffe767f4c45ff5d555fccfccfffffff4cf4fffffffffc6e4f4c4446cc64477f55f6",
  "4d4457fd555ffffffffc6cf6fc46ffffffff5df5d64c54464c54ff5d55564cf44fffffffccfcefffffff4c",
  "fc4f4c444g114/77f55f64d44f7ff55ffffffff4c6ff64c46f7fd55ffddfdf6fc5ff64c44ffddddf64cf5f",
  "ffffffe4cf4ffffffff4c4cff4c44f6cdfc56fffef64dfc57fdfd7fffffff4dfcff4dfef75dfdf75dfdf64",
  "dfc564dfc5f5ffd564dfc5ffffffe6ffeffffffff4dfc7ffffffffd755fff55fffd555ffd555ffffffffd7",
  "dfffd57fffd5ffffdffdffd555ffffffffd557ffdf55ffffffffdfdfffffffffd5d5ffdddd7ff757ffffff",
  "f7f7777ff557fffffff5f7df75f57f77f77fffffff75f5f775f577f5f5577fff57fffffff5ff5ffffffff5",
  "f5d7f7f7776fce6466ff6e64dc447fdd5ffffffff4cecfffffff75ddff75df5deccdcc75dd55f5dd5564cf",
  "44fffffff4cff6ffffffffccd4f4cc4f6dc64477e44ff5df54g13/5c6cf75c46f75df5f75df5d75c54465c",
  "445f5df5565cf44ffffffedcfcefffffff5c4c4ffffff6cc64666f54e64d4467ff777fffffff4c6cf6fc46",
  "ffddddf75df5f67e76664c467f5d55764cf46ffffffefcfcffffffff4f4c6f4c4676cd644g12/7fd555fff",
  "ffff4f6cf64d46f7fff7f75df5d66f76664d445f5d555f4df44ffffffe4df57fffffff5f5d5f5d5556ff64",
  "466f4fe66f444fff557fffffff7f6cf66f46f77f77g13/66f4f7f7f5556fff44g10/46fffffff6f6e6f7ff",
  "4f6ccf4f66e54ff4d54f7fd55ffffffff4cfcf64c57f75d55f75ff5f6fd54f64c54ff5d55f74cf4fffffff",
  "e4cf4ffffffff4f5cff4cfff"]

/-- Packed bitset 24 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask24 : Nat := sunMask% [
  "g10/dg20/ef6fff7fe7g16/77g11/5ffffffefffffff7ff76g15/7d7g153/dffffffddfeffdg40/dddffff",
  "dg34/7dg10/7dffffffff7fffff7ffffffffdff7g31/7dfffffff7fffff7fffff7g17/67feff7fffdfffff",
  "df77ffffeeffdfffffdf76g10/efffdg25/7fffff7fffff7g14/7ff67ff7f7ff5ff7fff5ffeg13/55g13/e",
  "7ff7ffffffffefffff7f5g12/dg23/dg11/dfffffffefffffefffdfffffdg17/dg11/dg13/7fff5f6ffef7",
  "7ffdfdg12/67fe7g13/76ff7ffffffff7ff77f7g10/e7g11/efddcf7fdd7ffffff7fffff7ffff6g16/df7f",
  "f7ff7fffdfffffdf77ffdffffffff7ffd7g13/7ffd6g10/defff5f7g15/ef67ffff7fffffffff7ffffffff",
  "7g11/77f7g14/76fffeg11/6g11/eg61/efddffefefffffffffeg51/7g27/77g10/77ffff77ffff7g15/7f",
  "f7g16/7f7ffffffefffffeg18/eg10/7g11/76fffffeg11/7g49/df57ffdf5fffffffff7dg10/ddf7fffdd",
  "g13/7f5df7g12/7ffdg14/7f5f7g23/7g22/dfffffddg13/7ff55g17/eg10/dcg15/edffffcfffffdg12/d",
  "ffff67g11/5ffffffff7ff5ffff55g28/dg245/df5fffffffff7fffff67g11/7dfffdfffffd7ffff777g17",
  "/eg11/dfff5g116/7fffff6fffff7ffdfffffffffef6ffffffff7ff7ffffffff6ffdff66f6g33/efdfffff",
  "7g120/5ffffdfffffdf7fffffffff7dg10/5g12/5g10/5d7g33/ddg19/7ffdf7g12/77f77f7fff7fffffff",
  "f7fdff7ff7fffff5577g12/7g13/ddff7f7g14/7ffff77g29/7fff7fffffff7fff7fffff777g16/7g24/7f",
  "ff7g22/7ff7ff7g30/77g42/6fff5f6ffdff7g12/effff6ff77ffffddfffffdff7f77feffffffffddf7g26",
  "/ddff7g27/dg12/effeg12/ddffffffeefefffffdddg12/eg15/ddg12/efffffeffffcfffff7g10/df67ff",
  "7f7fff7g13/6ffffff7ffd57ffffeg10/d6g11/ef7ffdfffffffefffdffffdfffffdfffffffffeffdfeg20",
  "/ddffeg11/eg10/eg12/effdfffffff"]

/-- Packed bitset 25 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask25 : Nat := sunMask% [
  "g10/dg22/6fffffe7g47/7g172/dffffffddg45/ddfffffdg34/7dg85/7fffff7g33/dfffffffefffdg19/",
  "eg75/dg16/dg126/dg11/dg17/dfffffff7ffdg14/efff7g43/eg14/ddffffddfffffff7fffff7g23/7ff7",
  "ff7g62/5g19/eg59/eg11/eg171/7g17/7g41/7ffffffffefffffeg29/7g80/dfdg15/7g11/dg23/dg90/d",
  "g36/eg27/edffffdfffffdg12/dffffe7g11/5g11/dffffdg275/dg11/7fffff67g11/7dfffffffffdg41/",
  "5g336/5ffffdfffffdg11/7dg94/dg41/7g35/ddg19/7fffff7g95/7fff7g22/7ff7ff7g212/eg16/dffff",
  "ffeffffffffdg14/eg40/dg16/dfffff7g65/dfffffffefffdg10/dg12/dg73/"]

/-- Packed bitset 26 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask26 : Nat := sunMask% [
  "g33/6fffffe7g47/7g16/7g209/dg41/7dg10/7g80/7g41/efffdg76/7g18/7g16/5g18/7g16/7g90/dg25",
  "/7fff5fffffff7ffdg62/eg14/dg14/7fffff7ffffeg16/dffff7ff7g46/eg15/7g35/7g43/eg11/eg81/e",
  "g158/efffffeg29/7g83/7g14/7g35/5g155/edg10/dg12/dffffe7g23/dffff5g275/dg11/7fffff6g23/",
  "dfffff7g19/eg15/7g122/6fffff7g23/7g17/6g165/7g10/dg11/7g35/dg59/dg38/7ff7g35/dg20/7fff",
  "ff7g41/7g86/7g245/dg44/eg10/dg16/dfffffff7g17/6g53/efffdffffdfffffdg12/dg49/eg23/"]

/-- Packed bitset 27 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask27 : Nat := sunMask% [
  "g31/ef6fff7fe7g17/7g11/7g14/7ff77g17/7g166/dg40/dg41/7dg35/dff7g52/7g45/dffffffff6g10/",
  "eg56/7fff7ff7g11/7g16/77g14/7ff7ffffffffefffffff7g72/dg17/dg37/7ffdfdg13/7g33/7f7g10/e",
  "7g11/efdfcf7fff7ffffff7fffff7g21/dfffffff7g11/77ffdg11/d7g13/7g15/efff7f7g33/7g21/7g17",
  "/7fffeg11/6g11/eg64/dffffeg275/dff7g14/7g35/5g15/7g92/57g29/dg15/edg10/dg12/dfffff7g23",
  "/5ffff55g274/dfdfffffffff7fffff6g23/dfffff7g19/eg11/dfff7g122/6g18/ef6ffffffff7g11/7ff",
  "ffffff6g33/efdfffff7g120/7g10/dg11/7g24/7g10/7f7g57/dg20/7g12/7fffffff7ffffff57g13/7g1",
  "3/dfff7f7g14/7fffff7g33/7g11/7g282/dg15/eg29/dg31/dg43/7ff7f7g27/d7g31/7g19/dfffffdg12",
  "/dg23/dg49/"]

/-- Packed bitset 28 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask28 : Nat := sunMask% [
  "g10/dg22/6fffffe7g16/77g11/5g17/7eg178/ddffffdg40/dddffffdg34/7dg11/dg67/7fffff7fffff7",
  "g17/7fffff7fffdfffffdf7fffffefffdg19/efffdg103/eg57/dg35/dg17/dg11/dg19/6ffeff7ffdfdg1",
  "2/7ffe7g29/7g13/eg14/dfcfffddfffffff7fffff7g21/df7ff7ff7fffdfffffdf7fffdg11/dg17/dg11/",
  "dffff5g59/7g19/eg11/eg11/eg63/ddg106/7fffff77ffff7g35/7ffffffffefffffeg41/7g68/dfffffd",
  "fdfffffffff7dg11/df7fffddg34/dg16/5g48/dfffffdg17/5dg29/dg15/edffffefffffdg12/dffff67g",
  "11/dg11/dffff55g274/dfdfffffffff7fffff7g13/dfffdfffffdfffff7g19/eg15/5g167/dg41/dg126/",
  "5g10/dg11/7dg23/7g46/ddg19/7ffdg14/7ff77f7fff7g10/dfffff7ffffff5g28/ddg19/7fffff7g33/7",
  "g11/7g49/7fff7g25/7ff7g30/7g43/6fff5f6fffff7g17/7fff7fffffdfffffdfffff7g41/dg30/dg15/e",
  "g13/dfffffffffefffffdddg12/eg15/ddg40/dfffff7fffff7g23/ddg34/dg16/dfffffdg12/dg22/dg42",
  "/dfffffff"]

/-- Packed bitset 29 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask29 : Nat := sunMask% [
  "g10/7g11/7ffffffff6f6fff6fe7g26/7ff7ffeg11/7ff77g17/7g117/eg89/dg31/dg10/dg35/dff7fff7",
  "g36/77g10/7fffddfffffff7ffdg11/dg17/dfffffd777g15/7g13/7fff7fffffff6fcfffffcffffff5fff",
  "fffff7f7fff7ff7ffff7ffffff7g11/5ffff55g14/7ff7ffffffff6fffffff6g12/dg35/dg17/dfffffdg3",
  "0/eg24/7ffd5dg13/7g29/7fff7f7ff77fffffff7g11/7fdfcf7fff7ffffff7ffffeg19/7f7dfffffff7ff",
  "fdg23/d7g13/7g15/efff7f6fffffffffcg11/dddfffffffff7dg10/7dg30/eg11/6fffffffff5feg69/eg",
  "51/eg23/efffffeg65/eg119/7g10/7g12/7f7dg11/dg20/7f5d7fffff7fffffff7ffdg34/dg30/dg20/7f",
  "dd7f7g27/dg15/cdg10/ddffffffff7ffdg29/dffff5dg26/7g127/eg12/7ffffffff6f7g11/77fffff7g1",
  "0/67ff7f77g28/7fff6g37/7fffff6g23/7fffff7g19/eg15/7g122/efffff7ffdfffffffff6f6ffffffff",
  "7ff7g17/6ffffffff66g23/6fffffef6g24/dg11/dg11/dg23/dg46/d7g10/d7g10/7g11/7g23/577g54/7",
  "ffddffffffff7f7ffffffff7ff77g13/7ff5ffffff777ffff7fffffff7ff5g10/5fff7f7ffffffff6fff7e",
  "ffffff7fff7g29/7fffffff7fff7fffff7feffffeg11/eg11/dg66/7ff7fffffff7effffeffffffeffffef",
  "ffffff7g16/66ff5feffdg15/7f7dffff77fffffdg20/7f55766ff77g23/ef6fff7g22/7dfffffffef6fff",
  "ff67g11/7g10/d7ffff5f7feff76g10/77g11/dg12/eg15/7ffffffff7g10/7fff7g13/7ffffff7ffd76ff",
  "f77g19/7fffff7g13/ddg10/ddffffffffeffdffeg31/ddg28/dfffeffff"]

/-- Packed bitset 30 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask30 : Nat := sunMask% [
  "g10/7g20/ef6fff7fe7g29/7ffeg11/7ff7g226/dg42/dg35/dg55/7fffdg41/dfffffdg46/eg12/5g10/7",
  "fff7ff7g28/55g14/7ff7ffffffffefffffff7g66/dfffffdg55/7ffd5g14/7g29/7g31/dfff7g10/7g26/",
  "7dfffffff7g27/dg14/7g19/7g11/eg11/dg11/7g43/eg11/efffffffffdg71/eg278/7g14/7g33/7f5g15",
  "/7g89/7ffdg46/edg10/ddg11/dg34/ddg286/7fffff6g29/7g19/eg15/7g122/efffff7g12/eg10/7g30/",
  "6g23/eg32/dg11/dg35/dg47/7g10/d7g10/7g11/7g23/d7g59/dg40/dg21/7g13/dfff7f7g20/7fff7g37",
  "/7fffffffff7ffffffeg11/eg303/dg44/eg15/7g19/7g24/7ffffffff7g26/7g14/dg10/ddg11/dg73/"]

/-- Packed bitset 31 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask31 : Nat := sunMask% [
  "g31/6f6fff7feg27/7fffffeg11/7fff7g17/7g117/eg224/7g52/7g35/7fffffffffeg21/7f7fff7fffff",
  "ff7g23/5g15/7g19/eg128/7g52/7g29/eg12/7g24/7f7ffffffff7g28/7g33/7f7g77/eg11/6g11/eg69/",
  "eg278/7g12/7f7g33/7fdf7fffff7fffffff7g37/dg101/eg59/dg179/7g29/7fff7g35/7g251/6g41/6g2",
  "3/efffffeg183/7g67/7f7g29/dg13/7fffffff7g17/7f7g91/eg89/7fffffeffffffeffffeg159/6fffff",
  "6g23/dfffff5f7fffffeg36/eg35/7g28/7fffff7g99/dg38/"]

/-- Packed bitset 32 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask32 : Nat := sunMask% [
  "g31/ef6fff7feg33/eg11/7fff7g17/7g117/eg89/dg31/dg49/7g40/7g11/7g53/7g34/7fffffff6fefff",
  "ffcg17/7fff7g31/5g15/7g11/7fffffff6g103/eg29/dg47/7g27/dfcg39/7ffffffff7g28/7g13/7g19/",
  "7f7g23/dg65/6g11/eg121/eg23/eg191/7g10/7g14/7g35/dg15/7g93/7g29/dg15/eg59/5g155/eg21/e",
  "g31/eg39/eg43/eg49/eg159/eg29/effffffffe7g31/eg143/7g35/5f7g69/7g29/dg21/7g13/5fff7f7f",
  "fffffffeffffeg77/eg89/7eg11/effffefffffff7g16/eeffffeffdg53/dfffeg27/efeg37/efffffeg23",
  "/dfffffdf7g17/7g11/dg12/eg35/7g28/76g66/eg37/dg29/dfffeffff"]

/-- Packed bitset 33 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask33 : Nat := sunMask% [
  "g10/7g20/ef6fff7fe7g29/7ffeg11/7ff77g17/7g117/eg89/dg42/dg35/dff7g52/7g15/dg11/dg17/df",
  "ffffdg46/eg12/7g10/7fff7ff7ffff7ffffff7g16/77g14/7ff7g16/6g48/dg23/dg55/7fff7dg13/7g33",
  "/7f7g11/7g11/7fdfcg12/7g26/7ffffffff7fffdg23/d7g13/7g19/7f7fffffffffeg13/dfffffffff7dg",
  "11/dg30/eg11/6fffffffff5feg69/eg147/eg130/7g14/7dg11/dg22/5g15/7ffdg65/dg23/d7f7g27/dg",
  "15/eg12/dg11/dg34/5dg26/7g259/7fffff6g29/7g19/eg15/7g128/7g12/ef6ffffffff7ff7g17/6ffff",
  "fffff7g23/6fffffef6g24/dg11/dg11/dg23/dg47/7g11/7g10/7g11/7g23/5f7g54/7fffdg19/7fff7g1",
  "6/5ffffff7g14/7g13/5fff7f7g20/7fff7g29/7g11/7fffff7ffffffeg11/eg267/efffffeg23/d7ffffd",
  "f7g29/dg12/eg15/7g19/7g28/7g25/7fffff7g35/effdg34/ddg32/effff"]

/-- Packed bitset 34 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask34 : Nat := sunMask% [
  "ffffff7ffffff7feff7ffff7fffffffef6g20/7ffffffffeffffffffeeg11/6fff7g13/efff7ffffffefff",
  "ffeeg17/efffffeg34/eeg10/eeg11/efffffeg13/eg23/eg63/efcg15/7g15/5g49/7g11/7fff6g17/6ff",
  "ffff7g11/7g14/7fffffdg23/dfdfffdff7g16/7g15/7f7ffffff66feff77fcff7g14/7fffefffff7ffff7",
  "g14/dfffff5ffeeg10/e6g17/6f6g14/eg107/67fffffffdfdg15/dg14/77fffffffdfdfffdfff7g11/7g1",
  "1/7fdg14/e7fffe67g19/7ffffffff77g27/7g13/7g17/7f7fefffffffffefffffdfffffdf5fffffffff7g",
  "29/cfdg23/6fffffffff4g93/eg11/eg17/efefffeg17/efefffeg35/eg11/eg13/efffefeg117/7fffff7",
  "fdg17/7g14/7fffff77fffffffff7fff5fff7g11/7g17/7f7f7g13/7fffffffff7g47/7f7g15/7fffffff7",
  "fffff7fff7fffffffffeg11/dg47/5fffeg23/7f5fffefeg117/efefffeg17/eg31/efffffffffeg29/eg1",
  "9/eg17/eg55/eg15/eg131/dfffffffffef6fffffdg23/efffffdffe7g23/6f4fffef6g14/eeg23/eg34/e",
  "eg10/eeg43/df5fffffffff7fffffdg29/5f7g54/7ffdg11/7ffffffff77g11/7fffffffdf7ffffff7g12/",
  "7g13/5fff7f7f7ffffff66fffe77g17/eg10/77ffff7g16/5fffffff6g11/6fff6g13/7g52/7g16/5fffff",
  "7eg11/effffeg25/6fffff6fcg17/6g21/7fffffffff7fff5f776g23/7fffff6f6g20/7ffff5fffffffffe",
  "fffffdg14/7ffffffffdfffffdf7g17/7g24/66feff6ffefffffdf7g13/effff77g19/df7fff5f76g30/7g",
  "35/eg11/7g29/eg29/6ffff"]

/-- Packed bitset 35 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask35 : Nat := sunMask% [
  "g31/ef6g51/7fff7g17/7g12/eg18/eg65/efffffeg103/dg31/dg49/7g33/6ffffff7g11/7g53/7g41/66",
  "feffffffff7g14/7g14/7g20/7g15/7g19/6g122/eg10/dg30/77g17/7g11/7g11/7g21/eg21/7ffffffff",
  "7g28/7g13/7g19/7fefffffffffeg11/df5fffffffff7g55/7fffffffff5g123/eg95/eg119/7fffffffdg",
  "17/7g14/7g20/dg15/7g45/7g47/7f7g43/eg11/dg47/5g27/7g473/ef6g29/efffffdg27/6f5fffef6g13",
  "3/7g47/7g54/7ffdg20/7g12/7fffffffdffffffff7g12/7g13/5fff7f7ffffffff6ffffeg30/7fffff7g4",
  "0/7g133/6fffffefdg17/7g21/7g13/dff76g29/6g27/5fffffffffeg29/dfffffdf7g17/7g41/7g18/7g2",
  "8/77g30/7g35/eg41/eg29/effff"]

/-- Packed bitset 36 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask36 : Nat := sunMask% [
  "g23/7fffffffef6g39/eg11/7fff7g30/eeg23/eg46/eg18/eg13/eg121/dg49/7g148/66fefffffcff7g1",
  "4/7g14/7g20/7g14/e7g19/6g133/dg117/7g37/7g13/7g19/7g25/dg65/6g133/eg23/efefffeg67/eg11",
  "7/7g25/7g51/7g45/7g47/7f7g43/eg59/7g155/efffeg17/eg31/eg39/eg253/eg29/effffffffe7g31/e",
  "g133/5fffffffff7g35/7f7g54/7g36/7fffffffdffffffff7g12/7g17/7g10/effffeg77/eg89/7eg11/e",
  "ffffeg25/eg65/eg29/eg27/5fffffffffeg29/dfffffff7g17/7g24/eeg15/7g47/76g30/7g35/eg71/6f",
  "fff"]

/-- Packed bitset 37 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask37 : Nat := sunMask% [
  "ffffff7ffffffffeff7ffff7fffffffefeg51/6fff7g30/eeg23/eg46/eeg17/eg13/eg23/eg65/eg15/7g",
  "15/dg49/7g11/7fff6g17/eg114/eefefffffcff7g18/eg10/7g20/7ffeeg10/e6g17/6f6g133/dg155/7g",
  "13/7g17/7f7g25/dg223/efefffeg35/eg11/eg17/efeg117/7fffffffdg57/7g11/7g95/7g23/7g19/eg5",
  "9/7fffeg29/efeg117/efeg21/eg71/eg253/eg38/e7g31/6g15/eg59/eg57/5g45/7f7g54/7g53/7g12/7",
  "g17/7fff7g89/6g89/7g51/eg17/eg39/eg29/efeg25/5fffffffffeg37/7g17/7g25/7g15/7g48/7g66/e",
  "g71/6ffff"]

/-- Packed bitset 38 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask38 : Nat := sunMask% [
  "g15/eg17/6g51/7fff7g24/efffffeeg17/eg41/eg23/efffffeg37/eg81/7g15/dg49/7g11/7fff7g17/6",
  "g114/eefeff77ffff7g14/7g14/7g14/dfffff7fffeg11/7g17/6f6g225/7ffff77g19/7g37/7g13/7g17/",
  "7f7g11/efffffdfffffdfdfffffffff7g29/dfdg33/7g129/eg89/eg119/7fffff7fdg17/7g39/7g11/7g1",
  "7/7f7f7g13/7fffffffff7g47/7f7g23/7fffff7fff7fffffffffeg11/dg47/7g567/7f7fffff6g15/eg59",
  "/eg55/df5fffffffff7fffffdg86/7ffdg33/7fffffffdf7ffffff7g12/7g17/7fff7ffffff76ffff77g17",
  "/eg16/7g24/6g11/7g137/6fffff6fdg39/7g15/7f6g23/7fffff6g27/5fffffffffefffffdg23/dg25/7g",
  "25/7g13/df7g39/df7fffff77g30/7g35/eg41/eg29/effff"]

/-- Packed bitset 39 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask39 : Nat := sunMask% [
  "feff7ffeff6efffeeg14/ef6fff7f66ffffffff7fffffff76ffffeffffff7g14/7ff77g15/676edffffeff",
  "fefecffcg14/cffefeg15/dffcffcg11/dffcg23/efffffcffcffdffffffffdg12/dg10/effffffffdg11/",
  "cfdcg14/dg32/ddefffcg13/7ffdf5fffffffff7dffffffffdg11/dffefffffdffff5d775g11/7fff7ffff",
  "fff7f5f4fff4f4fcffcf76ffef77ffdf7g12/cffcf77ffff7dffdffdffdf7fffffffffcfffffff75g14/dg",
  "19/7fff7f77f7ff77ffef7g14/7ff67ff6f7fffff77ff7ffeffeffffeeffff77ffeg11/7ff7ffffffff6ff",
  "fff6f6efffffefeffecfedfcfffffdg11/ecfefffeffdffdffdffffffffeffffccfffffdffdg11/dffdfff",
  "fffffdfdfffdfcefecg10/66ffff7ffdfdg12/67g15/dg17/775g11/7fff7fffffff4fdf4f5fdf5ffffff6",
  "7f76e65f74g14/cf7ffffffff7fff5ff5ff5f64ff5g11/d7g13/5ff5g12/ef6f5f6fefffff7f6fff7f7fff",
  "ffff7fffffffff7fffff6fffffffff7fffff7f7fffffefffffffff7g15/7fffffff6f7f6fffffffdg11/ef",
  "eeg38/cfdcffffeeffffddffdg11/dffdg23/effefefffeffeg16/efffffeg15/effeg44/efefeg112/dff",
  "7f7df77f5df7ffdf5fffffffdf7dffffffffdffdf77ffddg31/5ffdg14/5f5f5ffffdfffff7ff5ffffffff",
  "f7g19/dffdffdffddg16/57f7g14/7ffffffff5fff5f5ff55fffffffff6dffffcdffffdfffffffffdffdff",
  "ff67ffffffff7ff7ffdfdffffff5ffff55g26/5f5g224/6fff4f7ff7dg10/dfdfffffffff6cf6ff66g11/d",
  "deffdfffffdcffff557g16/dg12/4fff444g120/64ff4g19/77f77f7fff7fffffdf6ff5fffffd5ffffddf7",
  "g24/4f5fffcf64fecffcf6fffef64ffcf7g12/dffdfffffeffdffdf75ffdf64ffcfffffcffffffff4g11/7",
  "g11/cg14/dffff75fffffdffffdf7g10/dffff7g17/55g11/77g16/dg12/7ffffdf7fff5ffffffff7f77f7",
  "ffdfffffffffdffff77f77f7g12/5fdfffffd7fffff577g12/5g13/5f7ffffff6fffff66ff6f64fcg15/cf",
  "eefffffff7fffff77ff7fecfdefffff7ffffdfff4g11/7g13/dfffffc6g109/6cff4f66ff4ef4fd4f7ffff",
  "7g12/6fff6fffffdffdffdff7f76ffffdfffffddf7g24/4fff6f6ff6fecffdg18/dfffffffefeffeffefff",
  "ffffffdffddfffffffffcdffffddg17/dffffffffdfffdg10/5g11/dffffdf7fffffffff7ff77f77f7fff7",
  "g16/dffffffd77g15/d7fffffff7f7f7f7ff5ffcffcg10/dcffffdfffffffffcffcffffffffdg14/dffffd",
  "cffffffffeg23/cfffffcffff"]

/-- Packed bitset 40 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask40 : Nat := sunMask% [
  "g11/eg19/ef7fffffeg17/77g11/7g17/7g184/ddg48/dg33/7dg64/7fffff7ffffffff7ffffff7ffff7g2",
  "3/7fffffffffdf7fffffffffdfffffff77g14/dg137/dg23/dg35/dg17/dg31/67g57/7f7g11/7fff7ffff",
  "fff6fdf4f7fdf5ffffff7fffff7g29/7ffffff7ffff77g15/7g13/7g19/5f7g13/7fffffffff7fffffffff",
  "7g15/7fffff7f7g15/7g15/7fffffffff7f6g21/eg39/efdg276/dffffdff7ffff7fffffffff7dg13/7fff",
  "ddg31/7ffdg16/5f5g10/7ff7fffffffff7g28/dg17/57g25/7fff5g15/edffffeg18/dffffefffffffff7",
  "g14/dffff55g26/7fdg234/dg22/7dg17/ddfffdfffffddffff557g16/dg12/4fff5dg122/7g43/dg39/7f",
  "dg237/7ffff7g23/7g12/7fdg12/577g12/7g13/5f7g18/6g39/7g11/7g157/6fff5ff7fdff7g33/dff7f7",
  "7ffffdffffffff7g24/7fffff7g35/efffffffeg12/ddfffffffffefffffddg30/dg29/7fffffffff7ffff",
  "ffff7g20/dffffffd77g15/d7fffffff7f7f7f7ffdg16/dg18/dg23/dg14/eg23/eg10/"]

/-- Packed bitset 41 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask41 : Nat := sunMask% [
  "g31/ef6fffffeeg17/6g11/7g14/7ff77g17/7g142/eg20/effcg83/dg23/efffffdfffffdff7g23/7g16/",
  "7g11/7g27/dg17/dfffffff7g41/7fffff77ffff7g14/7ffffffff7fffff7fff7ffeffeg10/77g14/7ff7g",
  "14/7f7g36/efffffefffffdg11/eg11/dg49/66fffffffdfdg49/7g11/7g11/6fdfdf7fff7ffffff7fffee",
  "7g20/7ffffffff7fffdfffffff77ffdg11/d7g13/7g19/7f7fffffffffefff7fffffffff7fffffffff7g21",
  "/7g17/7g15/7fffffffff7g63/effdffffeg57/eg44/eg172/dg17/7dg11/df7g36/7ffdg14/7f7f7g13/7",
  "fffffffff7g22/dg23/57f7g23/7fffdg15/efffffefffffdg12/dg29/7ffff5dg26/7f5g245/dfdffffff",
  "fff7fffffeg23/dfffff5f7g29/dfff7g152/7g11/6g42/6f5fffff7g36/dg11/dg71/7g10/df7g34/7g62",
  "/7ffff7ffdg20/7g12/7fffffffdffffff577g12/7g13/5g14/6fff6f7g21/efffffff7fffff7fff7g11/7",
  "g157/efff6ff6fdg24/efffffdffffffff7g13/ddf7g24/7fffff7g27/dfffffffffefffffeg29/dg31/dg",
  "29/7g18/7fff7g23/d77g15/d7fffffff7fffff7g35/effeg29/effffffffeg34/"]

/-- Packed bitset 42 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask42 : Nat := sunMask% [
  "feff7fffff6efffeeg14/ef6ffffffeg17/6g11/7g17/77g17/eefffffefffefefffcg14/effeg20/effcg",
  "11/dg26/efffffeffcg35/eg20/effcg48/dg21/dfdg10/dg34/ddff7g11/7fff7fffffffffdfffffef6g2",
  "20/eg29/efffffefffffdg11/eg11/dg37/eeg10/66g59/7g11/7fff7fffffff7g16/77ffff77ff7g16/7g",
  "18/7f77ff7g12/7g16/7g16/7fffefffff7fefff7fffffffff7fffffffff7g21/7fffffffefffffffff7g1",
  "5/7fffffff6f7g78/dg41/effffffffeffeg86/eg119/7fffff7fdfffffdg11/7g14/7g36/7ffdg14/7f7f",
  "7g10/7ff7fffffffff7g22/dg23/57f7g14/7ffffffff7fffff7ff77fffffffffefffffcdffffdg12/dg17",
  "/7g11/7ffff5dg26/7f5g228/6g16/dfdg10/efffffeg23/effffd57g34/4g163/eg14/ddf7g24/6fdfffe",
  "fecfeeffefefffefeeffcg17/dg11/dfffffffeeffcfffffcffffffffeg44/7g10/df7g34/7g49/7fff7g1",
  "3/7ffdg33/7fffffffd7fffff5f7g12/7g13/5ffffffff7fffff76ff6f77g17/effeg13/7fff7g11/7ffff",
  "ffff6g11/7g20/6g109/6efffff6fffff6fdg39/7fffffffdffffffff7g24/7fffff6ffffeg22/dfffffff",
  "ffeg29/dfffffdg42/7g16/df7g39/dffffffd77g15/dg14/7g20/eg14/effeg29/effffffffeg29/effff"]

/-- Packed bitset 43 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask43 : Nat := sunMask% [
  "feff7g10/eg15/ef7g15/7ffffffff7g11/7g17/77g18/edg10/eg18/cg23/cffdg11/dffcg23/efffffcf",
  "fdffdg41/dg11/cffdg14/dg33/dffffdg16/dfdg10/dg34/5d7g17/7fffffffff5f5fff5f6g229/dfcg27",
  "/dg26/dffdg11/dffdffffffffdfdfffdfdffeg11/66g22/eg35/75g11/7fff7fffffff5fff5f5fff5ffff",
  "ff7fffff7df7g15/dg10/7fff7fffff7f7dff7g12/7g16/7g16/7fffeg11/7f7fffffff7fffffffff7g15/",
  "7fffff7g33/7fffffff6f7f7g21/eg53/ddg50/eg89/eg116/dfffffff77f5g15/dffdg13/7g36/5ffdg14",
  "/5f7f5g10/7ff5fffffffff7g22/dg23/57f7g14/7ffffffff5fff5f5ffd5g15/cfffffdfffffffffdffdg",
  "14/7ff7ffdffffffff7ffff5g27/7f5g224/6fff5f7g14/dfdfffffffff7dfeg17/effffffffdfffff557g",
  "29/5fff5dcg150/7fff7fffffffeffffffffddffffddg26/4fdfffeffdfecg10/64g29/dffff77ffff64g1",
  "7/4g23/cg118/7fff5ffffffff7f7ff7ffdfffffffffdg10/7g12/7ffffffff7fffff5f7g12/5g13/5f7ff",
  "ffffefffffffff7fe4fcg15/cg17/7ff7g11/7ffffdg29/dg116/6cg11/4g22/eg18/7g41/4fffff6g27/d",
  "fffffffeffffeg32/ddg17/dffffffffdfffdg10/7g16/df7fffffffff7ffffffff7fff7g16/dffffffd77",
  "g15/dg14/7g77/eg29/effff"]

/-- Packed bitset 44 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask44 : Nat := sunMask% [
  "6ef6666ef66667f66f66f666e6f666fef666efffeefffffffff7776fff67g10/77fffffffefeeee7f766ff",
  "ff66f6f66feefeeeccfcfeeffeeecefecfcefececcfccefcfccfdffddfdg11/ccffcefffddfddfddfccfcf",
  "fffffffcdfdcefefeeefcfccfcefcdeecf444f7f777c6f44fc4f544c4f644fcfcf4cefddcddffddffffffc",
  "4ff44fffd57ffffffc4fcfff4f444c7f5f4fffffffcfccfcff46cfef454f6f67ffffcdffcfcdcf4f455fcf",
  "454fffddefdfffdfffffff4ff54ffff7ff5f557f5f5fff5f555f5f574f6f676fff5dff4f474g108/ccfcff",
  "eefeff46f4ff46f4ff44f4fffdf5ffceffffddffff7ff7ffccfffffffdffdff5ffccfcff54f4ffe7f7ff66",
  "f6ffffffff44f4ff4cf444e6fef646f44f45f44f46fcc4fef766ceffceddffdd7ff777f4ff44fffdf7d5f5",
  "5744f4ff54f444c5fd4666f666f4f45f44f4e44cffc4ffffff66ffef44ffc44cffc4ffffe6ceffceg12/44",
  "fff6ffffd7d5ffdf55ffffdcffccc5ffc4e6ffeff4ffdfffffff5ff57577f7f757f57fffffff55f575fdf5",
  "fffffffffdfffdfff77757ff75fffd77d5f5f755f5ff55f57dd5f77g13/55f77d4cf4f566f6f6f7f4ff44f",
  "5f44ff4f4fcf4f5cefdfddffffdfff7f7c4fff4fffdf7d5f5ff45f4ff54f4fcc5f5f466f7f6f4f4ff44f4f",
  "4fcfc56fff66e76f44fffffff5cf447fdf557defdcg13/54ff46fffd57f5f55754f4ff54f446d5fd6676f6",
  "66f4f44f54f4f6fcffccfffffffefdcffffdccfcfdccfeffeefeffccg13/effeefffddffdfddffcfdfffcf",
  "dccfdfdcfffffeefcffdffcfdg110/cdfcce67f6ef47f4cfcdfcee4df4cffdf4e6cffdcfffffff7ff7f7ff",
  "fffffffdd7ffffffc5f6ff55fcc6f5f5ce6ff6f7ffffff45f4c6dfff55f7ff77d7ff5fd5fff5d5fff5g12/",
  "ddffddffff77d5ff5dffff57f5ff57d5ffffd5ffd5dfff75ffff77f5ff5fd5ff55cff4f466f6e646f44f44",
  "f44444f64cfcf444g12/7ff77f5cfff4ffff77d5f5d744f4fffcfcccd5f544fffffffcfccfeefeeeccfccc",
  "fefeefcefccfccfdccccfcccfcfccccefdccg12/ccffccffffffddfddfccfcffdcfccdefffeeeefeeefdfd",
  "dfccfcccg108/4cf44566f66657f5dfccfcec44f645fcf464cffdccg12/44ff44fffddfd5f55744f6ff54f",
  "444f5f54566f666f4f44f5ff444ffffff77ffff57f5ff5df5ff55f5fffdf5ffdffdffddffff7ff7ffdffff",
  "ffffdffd7fdff55f5ff55f5ffd5f5ff7ff7fff5f5g14/6eff6646f64fffffff44f6c6ffffffceffcefffff",
  "f7ff77744ff46ffff57ddffdf44f6fff5f757c5f746fff77ff4f64fc4f6464cf54c66f76e56f54ff4fd4e6",
  "6f76efcfd4ecefddcddffdf7ff77f44ff4cfffd5fd5f55ff4f5ff54f54effffff66f76efcf55fffffff4cf",
  "46466f66e6ef4ff44f46444fcf4fdf464cefdecddfffd7ff77766ff74fffd77g12/d5f4e4c5f56466f6f6f",
  "4f66f64f6ec5ff44666f66646f44f44f4de44f446fcf566cefdceg12/c6ff46fffd57dffd5f44f4ff54f64",
  "6c5f7466eff66f4f44f54f6665cfccf76fe6756fcfffcfc44d5fd55fcfe4cg12/7fff77fffffffffd57fff",
  "ffff4fcff5ffc44ffffff76fe66f4fc4f54ff65g108/4cfff4f6f6f6f6f4ff64f4f4fffffffcf4f4ffffff",
  "dffffdffffff44fff4fffdf7d5f5f7f5f5ff54f4f4d5f5f566f6f6f4ffff44f4ff6ef666ffffff4ff44f4c",
  "f4444cf4f4fef666cefdcfffffff7ff77f4cff44fffd5fddf557fff4ff5cf444fdf5446efe66fcfc4fffff",
  "ffddf575f7f77777f77f55f55555f5d5fdf5ffdfffddddfffdffffff77fff7fffd57d5f5d75dfdff55f557",
  "d5f55f7ff777ffffff55f5d5ccfe44e6f666c6f44fc4ff44c6f464fcfc44eefffefdffddffffffc4ff45ff",
  "fd57ffffffccf4ffd5ff44c5f54g10/ccfc4fc44"]

/-- Packed bitset 45 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask45 : Nat := sunMask% [
  "6ef66666f66667f66f66f66666f666fef666efffeeffffff7ff7776fff67fffffff7ff77fffffffefeeee7",
  "f766ffff66f6f66feefeeeccfcfeeffeeecefecfcefececcfccefcfccfdffddfdg11/ccffcefffddfddfdd",
  "fccfcffffffffcdfdcefefeeefcfccfcefcdeecf444f7f777c6f44fc4f544c4f644fcf4f4cefddcddffddf",
  "fffffc4ff44fffd57ffffffc4f4fff4f444c7f5f4fffffffcfccfcff46cfef454f6f67ffffcdffcfcdcf4f",
  "455fcf454fffddefdfffdfffffff4ff54ffff7ff5f557f5f5fff5f555f5f574f6f676fff5dff4f474g108/",
  "ccfcffeefeff46f4ff46f4ff44f4fffdf5ffceffffddffff7ff7ffccfffffffdffdff5ffccfcff54f4ffe7",
  "f7ff66f6ffffffff44f4ff4cf44466f6f646f44f45f44f46f4c4fef766ceffceddffdd7ff777f4ff44fffd",
  "f7d5f55744f4ff54f444c5f54666f666f4f45f44f4e44cffc4ffffff66ffef44ffc444ffc4ffffe6ceffce",
  "g12/44fff6ffffd7d5ffdf55ffffdcffccc5ffc466ffeff4ffdfffffff5ff57577f77757f57fffffff55f5",
  "75fdf5fffffffffdfffdfff77757ff75fffd77d5f5f755f5ff55f57dd5f77g13/55f77d4cf4f566f6f6f7f",
  "4ff44f5f44ff4f4fcf4f5cefdfddffffdfff7f744fff4fffdf7d5f5ff45f4ff54f4fcc5f5f466f7f6f4f4f",
  "f44f4f4fcf456fff66e76f44fffffff54f447fdf557defdcg13/54ff46fffd57f5f55754f4ff54f446d5f5",
  "6676f666f4f44f54f4f6fcffccfffffffefdcffffdccfcfdccfeffeefeffccg13/effeefffddffdfddffcf",
  "dfffcfdccfdfdcfffffeefcffdffcfdg110/cdfcce67f6ef47f4cfcdfcee45f4cffdf4e6cffdcfffffff7f",
  "f7f7fffffffffdd7ffffff45f6ff55f4c6f5f5ce67f6f7ffffff45f4c6dfff55f7ff77d7ff5fd5fff5d5ff",
  "f5g12/ddffddffff77d5ff5dffff57f5ff57d5ffffd5ffd5dfff75f7ff77f5ff5fd5ff554ff4f466f66646",
  "f44f44f44444f64cfcf444g12/7ff77f54fff4ffff77d5f5d744f4fffcfcccd5f544fffffffcfccfeefeee",
  "ccfcccfefeefcefccfccfdccccfcccfcfccccefdccg12/ccffccffffffddfddfccfcffdcfccdefffeeeefe",
  "eefdfddfccfcccg108/4cf44566f66657f5dfccfcec44f645fcf464cffdccg12/44ff44fffddfd5f55744f",
  "6ff54f444f5f54566f666f4f44f5ff444ffffff77ffff57f5ff55f5ff55f5fffdf5ffdffdffddffff7ff7f",
  "fdffffffffdffd7f5ff55f5ff55f5ffd5f5ff77f7fff5f5g14/66ff6646f64fffffff44f6c6ffffffceffc",
  "effffff7ff77744ff46ffff57ddffdf44f6fff5f757c5f746f7f77ff4f64f44f6464cf54c66f76e56f54ff",
  "4f54e66f76efcf54ecefddcddffdf7ff77f44ff4cfffd5fd5f55ff4f5ff54f54effffff66f76ef4f55ffff",
  "fff4cf46466f66e66f4ff44f46444f4f4fdf464cefdecddfffd7ff77766ff74fffd77g12/55f4e4c5f5646",
  "6f6f6f4f66f64f6ec5ff44666f66646f44f44f4de44f446fcf566cefdceg12/46ff46fffd57dff55f44f4f",
  "f54f646c5f74666ff66f4f44f54f6665cfc4f76fe6756fcfff4fc4455fd55fcfe4cg12/7fff77fffffffff",
  "d57fffffff4fcff5ffc44ffffff76fe66f4fc4f54ff65g108/4cfff4f6f6f6f6f4ff64f4f4fffffffcf4f4",
  "ffffffdffffdffffff44fff4fffdf7d5f5f7f5f5ff54f4f4d5f5f566f6f6f4ffff44f4ff6ef666ffffff4f",
  "f44f4cf4444cf4f4fef666cefdcfffffff7ff77f4cff44fffd5fddf557fff4ff5cf444fdf5446ef666fcf4",
  "4fffffff5df57577f77777f77f55f55555f5d5fdf5ffdfffddddfffdffffff77fff7fffd57d5f5d755f5ff",
  "55f557d5f55f7ff777ffffff55f5d5ccf644e6f666c6f44fc4ff44c6f464fcf444eefffefdffddffffffc4",
  "ff45fffd57ffffffc4f4ffd5ff44c5f54g10/ccfc4f444"]

/-- Packed bitset 46 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask46 : Nat := sunMask% [
  "6ef776fef666f7f66g14/ef66fefffeeg10/7f6fff6g11/77g15/777ffff66fffffffefefeedfdfeeffeee",
  "fefecfeefefefffffffcfceffffdg15/cffcffffddffffddffcfdg18/eefcfcfffefcdefcffc4f7ff77f6f",
  "ffff6fff4g16/dffdg11/4ff4cg13/4g33/dfffddcfff67g10/cfcfffffffff4dffffddeg17/cffff7ffff",
  "557fffdg11/777fff676fff5fffff47g218/cfdffeffefffefcffedfcg14/effffffdg11/cfffffffdffff",
  "fffffcfcfffffffffdfdffeffefffcfcfffcffffedfffdfffffff6fffff4g52/75g11/7fff7f7fffff5g16",
  "/7ff7f7fff57g14/dg11/dffffffff777fff7dfffff7fffff77df5g11/77g16/7fdfef7f7fffffff7f7fff",
  "6fff6fffffffef6g19/7f6fffeg29/7f7fff6f6f6fff6f6f6fffd76fffffffff66g23/eg17/6effffd7fff",
  "5577ff5g11/d777ff66efff4g12/eefffffffeffeffffffefffffffeffeffffffeg13/efffeg13/eg29/eg",
  "112/edfdcee7ffeff7f4dfedfcfefffffffdf4efefffcfffffff7ffff7fffffffffdf7fffffffff6ffffff",
  "fff5f5df6ffff7fffffff5ffe6ffff55ffff77f7fffff5fff5g19/dg11/dffddffff57ffff57f5g14/77ff",
  "ff77f5fffff5ff55fff5fcfef7eefff54ff4fdfefffffffcf54g17/7ffcfffcffff7ffff5fffcfdfffffff",
  "ff5f55dfffffffcfdfffeffeg217/6ff5457ff766fff5dffffffcfffffffff56feffdccg12/6ffffffffdf",
  "ffff5577ff7g11/5fdffff66fffdfffff544g114/7fff7g25/efffefffffff7fff7feeff6g13/7g15/7fff",
  "ff7ffefefffefe6fecfdccefffeff6fdcffffdfefffffffdfddffffffefdffdf7fffffecffccfffddffffd",
  "fff4g21/efcfdg116/7ff556eefffef6f55f64fdfefffffffcf57feffddeg13/7fffffffd7fffff5f74f5f",
  "ffffffff5f7d76fff7efff5fffefffe7efdff76ff6ff6fcfffcfcg11/e4g13/7fff7g10/d5g10/cg14/77f",
  "ffffcfdfffdff7g109/6cfffff6f6fff6fcg39/7fffffffdfffffffff5f5g14/e7f7fff4fffff6f6g18/df",
  "fdfffdg15/dg15/dffddfffddg22/dddfffffffdfdg11/57ff7fffff7f77ffffdf7fffffffff5ffffffdg2",
  "2/df7fffff77ffdfffffffff7f5df7ff777fffffff7fffdfeff66g10/6ff6fffeg10/6g23/7fffff77ffff",
  "fffeg11/7f77g14/7fffe"]

/-- Packed bitset 47 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask47 : Nat := sunMask% [
  "6fff7ffffffff7f66g19/efffeg13/7fff6g11/77g16/77ffff6efffffffffefeedg14/cg14/dffeg23/cg",
  "11/dg35/dg59/cg48/dg21/dfdg45/5f7fffdg13/7fff7g11/6g233/eg20/eg53/effeg14/edg11/7fffff",
  "5g52/77g11/7fff7fffffff5g16/7fffffffff7g14/dg20/7f7fff7g12/7g16/7g18/dg13/7f7fff7g35/7",
  "g35/7fffff7f7g12/7g10/e6g41/6g10/d577ffdg12/777ffe6eg16/eg11/eg199/efffcff7fffff7f4dg1",
  "4/dffefefffefffffff7g26/7fffffffff5ffdf6ffff7fffffff5ffe6ffffdfffff7ff7fffff7fff7g19/d",
  "g26/57f7g14/77fffffff5fffff5ff55fffffffff7fffffdcff5fdfffffffffdff4g34/5g15/7ff7g10/df",
  "fffffeg217/6fff6f7ffffffffddffffffdg10/6fefffeg13/eg14/d57g22/66g10/44g156/7fff7feg17/",
  "7g15/7fffff7g10/eefedffeffffffff7fdeffffdfffffffffdg11/dffff7fffffefffeg14/7g23/dfdg11",
  "6/7fff5ffffffff7f77ffdfdfffffffffdfffffffdg15/7g14/7f77f5fffffffff5fff76fff7efff5fffff",
  "ffefffffff7ff7ff7fcfffdg14/4g17/7g22/dg15/7fffffdfdg116/6dfffff7f7fff7feg39/7g34/e7f7f",
  "ff5fffff7feg114/7ff7g13/df7g47/77ffdg14/7fff77fffffff7ffffffffeg11/eg17/eg72/e"]

/-- Packed bitset 48 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask48 : Nat := sunMask% [
  "6ef77fffff7ef7f77g16/effeg17/6fff7g11/7g17/77g19/dffffefffeffeffcg14/cg23/cffcg11/dffd",
  "g20/effefffffeffdg56/effcg70/dfdg10/dffffdg30/dg18/7g15/eg227/efffffcfffffdg41/dg26/ef",
  "feg86/7g16/7g27/7fffff7g15/dg22/7g16/7g33/7fffef7fffffffff7f7fff7g35/6g35/7fff6f6f7g12",
  "/7g11/6g41/6ffffff7ffff777g15/777g21/effffffffeffeg38/eg17/eg29/eg119/7fffff7f5dffdfdf",
  "ffffffffdg53/5ffdf7ffff7fffffff5fff7g10/7ff7fffff7fff7g41/7ffff57f7g14/77fffffff7fffff",
  "7ff57fffffffff7effffdcff5fdfffffffffcffcg17/7ffcffffffff7ffffffffeg14/7ffffffffcfffffe",
  "ffeg469/efffeg13/eg17/7g24/efffffefeefecffeffffffffeg17/dffdg13/7fffffecffcfffffdfffff",
  "fff4g23/cg118/7fff7g13/75fdfffffffffdg23/7fffffffdffffff5f7g12/5ffdfffff7g12/e7fffff76",
  "ff6ff6feg17/eeg13/7fff7g11/7g25/77g14/7g109/6cfffff6fffff6feg39/7fffffffdg26/effffff4f",
  "ffff6f6g25/dg15/dg23/dg48/7ff7g13/df7g39/df7fffff77g15/df7fff77fffffff7fffffeffeg68/eg",
  "34/"]

/-- Packed bitset 49 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask49 : Nat := sunMask% [
  "effffefffffeg42/eg166/cg107/efff7g11/dfdg15/dfeg27/7fffffdg13/7fffffffff7fffff6g221/df",
  "feffefffffcfffffdg53/cg17/efffffeg13/dg66/7g16/7g33/dg95/7g11/7g83/6fffff6fffffff6g65/",
  "77g16/77g22/eg216/effffffff4g32/7g26/eg14/7ffff7g11/6fffffdg17/5g47/7g17/7g17/7fffffff",
  "ff7fffff5g59/dg518/eg44/efffffefffffffcg35/effffff7fffffeg40/eg123/df6eg14/dg14/effdfe",
  "g30/7ffdg14/7g16/eg15/eg59/eg140/effffffff6fffffeg59/7g14/eff7g11/6g25/dg65/dg21/dg11/",
  "7fffffdg53/dg37/6g101/e"]

/-- Packed bitset 50 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask50 : Nat := sunMask% [
  "g16/7g19/effffeg10/7f6g15/7g23/7eg28/dfeffefeg46/dffffdg19/efffdfffffedeg10/77g11/6g16",
  "/dg17/dg58/7g11/cfcg15/dg29/7fffffdg13/7g15/6g236/eg161/7g16/7g34/7g35/7f7g17/7ffdg131",
  "/7fffff6g18/7g55/7ffdg11/df77g40/eg208/dg23/dfffffff7g26/eg11/5df6ffff7g11/6g10/77g11/",
  "5g46/7g18/7ffff7g11/77fffffffff7ffffffdffffdfeg10/dg52/5ddfffffffffdg446/7fff7g43/eg17",
  "/7g32/eg23/dfeg17/effffff7fffffeg40/efffdg134/effdfeg15/ddeg28/7f7ffdg12/d76fff7efffdf",
  "ffffffeg10/7g41/7g22/eg30/7g118/7g83/7g11/6g126/7ffffdg50/7ffdg11/5ff7ff77g100/7g19/e"]

/-- Packed bitset 51 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask51 : Nat := sunMask% [
  "6ef7f67ef7fe67f6ff7ffff7fffffffffefeeffffeg12/6g29/e7fff6g19/dfdffeffefeeeg17/cfcg20/e",
  "efffffffdffffffffedfcffffffffedfffffffffefcfefffefefffefdfcfffffffffdg15/efcfefefffeg1",
  "3/efffdg37/efeg13/cf7g15/dfffffffdfffffffffefdg15/dg13/5g11/7fff6g13/dfff6g109/dfdffee",
  "feffe7f4ff7ffdfffffffffdfdffeefffffdffff7fffffeeg13/7ffecfcffffffffe7ffff77f6fffffffff",
  "4f6ffecfdfcffffffeefcfffffdg15/efffeg13/efffffffdfffffffffcfcg14/effefffcfefffffefffff",
  "ff5g53/7g29/6g18/7ffdf7f7f7ff77f5g15/dfdfffffffffdg19/df7fffff77df7fffffffff5g17/5f7ff",
  "fcfff7feg15/dfffffffcfffdfffffdg13/efff5fffff7fffffffdg15/efffff6fcg11/eg10/76g41/efff",
  "7fffff7fffff775g11/5fff677fffff4fffff4fff6fffffeg25/efffffefffeg13/eg17/eg21/efefffffe",
  "g115/dfff7f7ff77f5g15/dfdg39/5g11/5ffff7ffff7fffffff5fff7fffffff7fffff7fffffffff5g35/d",
  "fffff7fffff7f7g15/7fffffff7fffff7fff7fffffffff6fffef4fffffdg33/eg17/efcg21/cfefffefeg1",
  "1/efffffdfffffdfdfffffffffcfcfffdfdg12/effffdg15/cg14/effefeg372/eeg16/e6g16/e5f6fffff",
  "fffeg12/cfefff4f6ffecfffcfffffffeg17/dfffffefffeg13/eg17/cg21/efdg13/dfffff7g11/df5fff",
  "ffffffdfdfffdfdg17/5g35/7g12/7ffdf6g12/7ffdfffffffffdfdg21/7fff7fffdffffffff67fcffffff",
  "ffe5g11/dfffff5fef67fffff76ffff76feg15/efefeg12/7g16/7fffffff6feg14/77fef6fffeg116/6cf",
  "ff7f6fffff6feg17/cfeg19/7fffffffdf7fffffff5f5g14/e7f6fef4fffff6f6ff6ffff6ffffff6ffeff7",
  "ffdf5fffffffffefeeg11/7fffff6ffff7fffdfffffff7fffcg13/76ffeg17/dfff7f7ff77f7ff7ffdf5g3",
  "9/df7fff7f77ffdfffffffff7ffff7ffff7fffffff7fffffefff6fffefeg11/7fffffffefffefffffeg23/",
  "7fffffffeg11/7g13/efff6fff6"]

/-- Packed bitset 52 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask52 : Nat := sunMask% [
  "6efffefefffe67g40/7g30/7g163/eg79/ef7g15/dg49/7g11/7fff7g17/6g114/effefffff4g53/7ffeg2",
  "0/6g11/6g17/cg47/dg35/eg13/7g83/7g131/7g17/dg71/7g24/7g52/7fffff77g16/77g54/eg35/eg29/",
  "eg119/7ffff77f5g57/7g11/7ffff7ffff7fffffff7fff7g13/7fffffffff5g41/7fffff7f7g15/7ffffff",
  "f7fffff7fff7fffffffff6fffff4fffffdg51/eg29/efeg471/eg34/eg24/efefffef6ffeeg11/eg23/eg3",
  "5/eg43/7g11/dfdg15/dg68/7ffff6g12/7ffdg33/7fffffffdffffffff6g12/7g19/efe7fffff76ffff77",
  "g17/eg16/7g24/6g16/77g124/6efff7f6fffff6feg39/7fffffffdf7fffffff7g16/effffff6fffff6f6f",
  "f6ffff6g12/7ffff5fffffffffeg14/7fffff7ffffffffdg25/76ffeg21/7f7ff7ff7fffffdf7g39/df7ff",
  "ffff7g17/7g12/7fffffeg29/eg41/eg29/effff"]

/-- Packed bitset 53 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask53 : Nat := sunMask% [
  "6eg10/efffff7g66/7g163/eg81/7g15/dg17/eg31/7g15/6g17/6g114/eefeffeffcff7g18/eg10/7g23/",
  "eeg10/e7fffff7f6fffffffff6f6g15/eg27/eg31/eg39/7g83/7g18/7ffff7f7f7fffffdg55/77g12/7g1",
  "7/7f7fffffff7g17/dg71/7g13/eg69/77g16/e7g48/efffffeg35/eg29/eg119/7f7fffffdg57/7g11/7f",
  "fff7ffff7g19/7g15/dg73/7fffff7g13/6fffffcg87/efeg506/e7g10/eg20/6fffffffeg35/eg53/eg21",
  "/7g11/dfdg84/7ffff6g15/dg50/6g11/e7g17/7fef67g30/eg41/eg16/77fff6g120/6efff7f7fffffefe",
  "g17/eg39/7g16/effefef7fffff6f6ff6ffff6ffffffeffeff7ffff5fffffffffeg55/76ffeg21/7g10/7f",
  "fdf7g45/7ff7g12/7g45/7fffffffeg41/eg29/6fff7"]

/-- Packed bitset 54 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask54 : Nat := sunMask% [
  "eeg82/eg166/eg77/df7g15/dg17/eg31/7g15/6g17/6g111/dg11/dff7ffdg11/dg38/eg20/eg11/6fffe",
  "g13/dfffffdg15/efffeg55/efeg13/5g83/6g21/dg11/dg97/7g17/dg11/dg73/eg11/eg58/77g15/efff",
  "ffffefffff6fffeg31/efffffeg35/eg23/efffffeg115/dfff7g25/dg39/7g11/7ffff7ffff7g35/dg73/",
  "7fffff7g13/6fffefdg101/efffffdfffffdg11/dfcfffdfdg462/eg11/eg28/cg89/eg15/dfffff7g11/d",
  "fdfffffffffdg61/7g15/df6g15/dg11/dg38/eg11/eg20/efeg31/eg41/6g16/77g131/7g25/cg39/7g16",
  "/effefff6fffff6f6ffeffff6g12/7ffdf5g11/eg12/7g40/76g20/dfff7g77/7g31/eg13/7g49/eg25/ef",
  "ff7fff7"]

/-- Packed bitset 55 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask55 : Nat := sunMask% [
  "eg220/cg107/cg17/dg17/eg47/7g17/6g231/cfffffdg19/eg33/cg17/efffffeg13/dg83/7g21/dg11/d",
  "g212/7g58/77g16/77g22/eg35/eg177/dffffffff7ff5g17/dg56/7ffff7g11/7g23/5g47/7g17/7g17/7",
  "fffffffff7fffff5g59/dg41/efffffdfffffdfdfffffffffcg56/effefeg408/eg32/6ffeffffcg35/eg5",
  "3/eg15/dfffff7g11/dfdfffffffffdg77/df6g15/dg11/dg38/6ffcg29/efeg12/7g35/7g41/7g140/eg5",
  "9/5g14/eff7g11/6g14/7fffff7ffff5g24/7g26/dg13/77g20/dg11/7fffffdfdg51/dg37/6g101/e"]

/-- Packed bitset 56 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask56 : Nat := sunMask% [
  "g221/cg29/cg66/eg10/4g17/dg17/eg47/4g17/6g111/cg11/5ffeffeg53/cg17/eg11/6fffff5g11/5ff",
  "fffcg19/eg33/4g11/dfffff6fffff6g13/cg17/5g65/4g21/dfdfffffffffdg59/dg38/6g11/6g53/7g11",
  "/efffffeg11/6g10/7g83/6g17/efffffefffffffffdfffffdfdg11/efffffdg180/7fffff7g38/7g35/5f",
  "f7ff7f7ffffff7ffff7g23/5g47/7g17/5g17/7fffffffff7fffff5g35/7g23/dg11/7f7g27/efffffdffe",
  "ffdfdg11/cfffdfdg297/5g32/7g23/7ff5g14/7ffffffff7g49/eg33/6ffffffffeg20/7fffffffcg30/e",
  "ffffcg48/effffeg15/5fffff7ffffffff7ffdfdg63/5f57ffff7fff7ff7ff7fffffcf66ffeffffffffeff",
  "cg13/eeffdfeg42/eg20/efeg12/7g35/7g41/7g11/7g122/6fffff7g59/5g11/7fffff7ffffffff7ff6ff",
  "fffff6ffffff7ffdff7ffdf5g11/eeg11/7g26/dg11/df56ffff7g15/dg11/7fffffffdg17/dg33/dg11/5",
  "g17/7g11/6feg11/7g63/7g11/efffffff6"]

/-- Packed bitset 57 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask57 : Nat := sunMask% [
  "g329/eg17/dg65/5g17/6g219/dg17/cg19/eg33/cg17/efffffeg13/cg83/5g21/dfdg108/6g11/6g53/7",
  "g17/eg11/eg94/7g23/eg15/dfdg17/dg186/7g74/5ff7ffff7g11/7g23/5g47/7g17/7g17/7fffffffff7",
  "g65/dg11/7g29/effffffffeffdfdg11/dg501/7fffffffcg35/eg48/effffeg123/cf66ffeffffffffeff",
  "cg14/effdg65/efeg225/6g65/5g17/7g11/6fffffff7g12/7ffdf5g24/7g38/df57ffff7g15/dg37/dg33",
  "/dg11/dg107/7g19/e"]

/-- Packed bitset 58 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask58 : Nat := sunMask% [
  "g329/cg17/dg17/eg47/6g129/dg11/dg59/cg17/eg11/7g17/dfffffcg19/eg33/cg17/efffffeg13/cg8",
  "3/7g21/dfdfffffffffdg98/7g11/7g53/7g124/eg324/7ffff7g129/7fffffdg59/dg41/efffffdffeffd",
  "fdg11/dfffdfdg474/eg28/cg30/eg53/eg20/dfffff7ffffffff7ffdfdg65/7fffff7g15/df6g12/effcg",
  "62/eg113/7g134/6g65/5g17/7g11/7fffffff6g12/7ffdf5g12/eg11/7g26/dg13/76g58/dg33/dg41/ef",
  "eg11/7g75/effffffff"]

/-- Packed bitset 59 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask59 : Nat := sunMask% [
  "g251/dg77/6g35/eg47/dg275/eg33/cg11/dfffffefffffeg13/eg83/dg21/dfdg120/7g53/7g142/eg30",
  "3/5fffff7f7g129/7g65/dg11/7g29/effffffffeg16/dfffdfdg330/7g23/7ff5g107/7g29/7fffffffcg",
  "30/eg53/eg20/dg83/dg23/df66ffeffffffffeg86/efeg225/6g65/5g11/7fffff7g11/6fffffff6g12/7",
  "ffff7g12/eg11/7g26/dg13/d6ffff7g53/dg33/dg11/dg17/7g11/6feg75/7g11/efffffffe"]

/-- Packed bitset 60 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask60 : Nat := sunMask% [
  "g329/7g83/7g237/dg37/eg33/dg37/dg83/7g21/dfdg69/dg38/6g65/7g17/eg22/7g405/7fffff7f7g12",
  "9/7g65/dg11/7f7g27/eg25/dg437/eg71/dg30/effffdg48/effffeg123/df76ffeffffffffeg17/effdf",
  "eg291/6g65/7g11/7fffff7g317/7g20/"]

/-- Packed bitset 61 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask61 : Nat := sunMask% [
  "g221/effff7fffff5ffffffeg23/dg10/dg30/dg21/7f6fff7g11/cfcg15/dfffffffdg21/7f7fffdg11/5",
  "f5g15/6g221/5fceffff6ffffff4ffdg19/effffff7g17/dffff7dff5ff5ffff5dffdf7fff7fffff7ffcg1",
  "0/cg48/4g17/5fffffdfffdddffff5eg64/dg18/dfffffdffdffffffffdg26/5ff6g11/4g17/effdg11/7f",
  "fcg17/5ff4ff5ff5ffdfffff6ff7fffff7ff4ff4fffffd76fff67effff7g17/dg34/7f75ff5ff5ff557dff",
  "df7fffffffff55g12/eg10/dffffdfcg46/dg10/dfdg16/dffffdg116/efffffffffdfeffefeg12/dfffdg",
  "34/effdffdd7fff5ffeff6f7g11/6g10/77g11/7g46/77g17/7g17/7fffffffff7f7ffffdg17/ddg39/5g1",
  "1/5f5fffffffffddg16/effffffdfcffdfcg10/ddeffffeg12/cfffdfffffffdg152/77f7fff77ffffdfff",
  "fffdg11/dffffddg12/7g14/7f7fffffffff555fff5f5ffff77fff55ffff557g114/6ffff6g29/eg12/6g1",
  "7/7ffffffff7f7g15/7ffeff6f6fff57ceffffefffffffffdfeg12/efffdcffffff7ff77fefffdg10/7fff",
  "fffff7ff55fffffffeffffefff55g118/d76effe76ffffffcffcfeg12/cffddeg12/cfffdg13/7ffcfffff",
  "f57dffff76fff76fffddffffefefffffffffe7g10/eg30/7g22/effffff7g10/effffff7fffff7g118/6ff",
  "ffffff7g35/dg20/7ff5ff7ffdff7ff7ff7ffffffff7ff6g113/77fffff7fffff7g64/77ffff7fffff77g1",
  "0/7fffffff6g81/7g19/e"]

/-- Packed bitset 62 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask62 : Nat := sunMask% [
  "g226/7fffffdffffffeg34/dg72/cg306/effffeffffffeg22/eg60/eg77/5fffffdffffdg90/dfffffdg4",
  "1/6g29/eg17/eg17/7fffff7g11/6g11/eg16/effff7g55/5fffff5fff5g41/dffffffcg46/dg12/dg138/",
  "efffffffffdg23/dg41/dfffffffeffff7g11/6g11/7g11/7g46/7g36/7g11/7ffffdg17/dg65/dg229/7f",
  "ff7fffffdg23/dg13/7g27/5g11/77ffff7fffff57g114/7ffff7g29/eg12/eg17/7g29/effff6ffffffef",
  "fffeg11/eg17/effffff7fff7fefffdg19/7fff5g12/effff5g133/dffffeg12/dfffdeg12/dg17/7fffff",
  "ffff7fffffff7fff76g11/eg52/7g29/7g17/7fffff7g187/dg153/7g65/7g11/7g120/e"]

/-- Packed bitset 63 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask63 : Nat := sunMask% [
  "g345/efdg15/dg35/dg11/df5g15/eg224/eg11/effdg19/eg33/dg11/dg14/eg77/7g16/7eg92/dg38/6g",
  "11/6g53/7g17/6ffffffff7ffeffeg71/7fffff5g11/df7fffffffff7g29/dfdg198/eg11/effeg53/eg11",
  "/5fffff6f7g11/6g23/7g47/7g17/7g17/7fffffffff7g65/dg11/5fdg27/effffffffeffffdg513/7g43/",
  "eg53/eg126/effeffffffffeffcg14/effdfeg33/cg13/7g15/efeg225/eg95/eg197/7g107/7g19/e"]

/-- Packed bitset 64 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask64 : Nat := sunMask% [
  "g363/dg35/dg29/eg221/5ffeg11/6g22/effffff7g26/5g17/7ffffffffeg10/dg48/eg28/dffffffeg12",
  "8/5ff6g29/effdg14/eg17/7ff4ff7ff7ffffffffeff7g17/df7g63/7fffffdg113/dfdg21/dg185/eg17/",
  "6f7g11/6g23/7g47/7g35/7fffffffff7g65/dg11/7g29/eg44/eg383/7g34/eg12/eg26/7g23/7fffffff",
  "dg30/effffcg12/eg35/effffeg123/df7g15/cg17/dfeg63/efeg225/eg95/eg191/7fffff7g17/7fffff",
  "ff7g81/7g19/e"]

/-- Packed bitset 65 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask65 : Nat := sunMask% [
  "g239/eg23/dg83/eg23/dg294/4g22/effffff7g17/dg11/5g23/cg59/6g17/5fffffdg76/dg18/dfffffd",
  "g71/eg17/eg17/7fffff7g11/6g95/dg335/effff7g11/6g23/7g83/7g174/dg406/eg12/eg76/eg17/eff",
  "ffff7fffffeg40/eg138/dffffeg12/dffffeg48/7ffff6g306/dg352/e"]

/-- Packed bitset 66 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask66 : Nat := sunMask% [
  "5f5f55df9f99ff1f11ffffff5f5f1f5f7f1fdf9f99ff1f195f1f115fff1fffdf5d5f1f11ff7fb3df9f99ff",
  "ffff5f1f11ff3f515f1f11cfff4ccf1f00ff3f01cf1f10ef7f0fcf3f0fdf9f99ff1f51ffffffcf9f0fff5f",
  "44df1f11df5fc4df1fffef1f04cf1f10ff1f40cf1f105f7f554fff01ff3f8f4f2f104f6f0f4f2f2fefbf8c",
  "ffff11ff3ff04f2f0fff7f446f2f005f2f805fbf11ffffff4f2f00ffff435f3f39ffcffcff0ff0fffff1ff",
  "0ff0ffcfffff2ffffffff9ff1ff1ff0ff0ff0ffffffff4ff1ff0ff0ff0ff5ff5ff0ff5ff1ff1ff0ff0ff0f",
  "f8cfcfcf4f4fafff0f8f4f0f9f6fffcf6f2fafdf9fffff0f9fdf8f8f5f3f9fffffef6f4fcf5f0f8f5f9f9f",
  "ef2fefcf8f8fffffefcf8f8fefffff6f6ff2ffeff36f6ff26f6fff6f6fffeffffaff6ff3ff6ff26f6fffff",
  "7ff66f6ff27f6ff27f7ff3ef6ff66f6ffaff6ff26f6ff26fff666f6fe6ffefef6f7f766f6f6fffffffefff",
  "eeff6f777f6f666f6f6fff7f666f6f66ff6fe67f7f77ff7f77efefeeffff666f6f67dfcffcefcff4ffcff5",
  "5f4fff4f4fff4f6g11/4ff55fcff4ffffffffdffcef6ff75f4ff45f5ff5cf6ff55f4ff4ff7ff54f4ff4fff",
  "fff4f2fa1ff0f25cf8fb84f4f2f4f2f2fcf9fa8ff0f395f0f204f0f2fff5f644f4fe45f0fe0ff1f31cf0f2",
  "4g14/8f206f6f6f6f6fffff7f6f6f6f7f6f6f6fefefefefffefffff7f7f6f6f6f6f6fff7f6fff6f6f7fffe",
  "f7f7f7fff7f7f6f6f6fffff6f6f7f7f4f4f446f0f08ff4f654f0ff04f5f0f4f2f4fefbfaaffff11df8ff84",
  "f0f0fff5fc4cf8f885f4f805f1f11cf4ff44f0f28ff2f624f0f004f4f444f0f00ff2f014f0ff0cf4f8ffff",
  "fffcf9f8fffff1f5f1f084f0f0fff5f444f1f005f0f905f1f11g14/6f664f0f017f7ff77f3ffbff7ff7ff3",
  "ff37f7fff7f3fffffbffbff3ff3ff3ff37g11/7f3ff37f3ff3ffbffbff3ff7ffbffbff3ff3ffffff6f6fc4",
  "6f4f80ff0f91ffffff6f4f8f6f2f8fef9f88ff0f917fffc1ff4f8fff5fe46f0ff0ff2f807f1f91ef1f846f",
  "0f84ff1fd56f0f884f4fcc4fff00ff2f91ff2f106f6f3f4f2fffefbfaaff8f99ffffff4f4fffffdfcc4f0f",
  "005f1f915f9f11ffff665f1f19ff0ff04f6f00ffffffcf0f00ff0f05cf0f10cf4f0fcf6f0fcf9f88ff0ff9",
  "df0ff0cf2f4fff5f45cf0f20ff6ff6ffff11dfcfc4df9f11ff0f40cf0f2f4f4f447f2f62ff0f01ffffffcf",
  "cf8f5f3f1fcfdf8cff0f117f4f004f0f0fffdfcc4f0f0f5f4fc45f1f11ff1f156f8f02ff8fc8ffffffff6f",
  "6fffffffff6f0fff6f1fffff4fff6f2fffffefff7f1fffef0fff7f0fff7f6fff6f8fff6f8fff7f1fff6f0f",
  "ff6f0g11/0f6fff674f1f82ff1f0bcf5f564f5f0f4f7f0fcf9f8ag12/4f1f0fff5ff6ff1ff25f1f93ff1f1",
  "3cf9ff7ff1f02ff1ff2ff5f02g108/4f4f444f0f00ff0f016f2f3a6f4f0f6f2f0fff9f99ff0f115f0f01cf",
  "4f4fffdfcd4f0f005f1f91ff1f11df0f04ff8f00ff0f444f4fc44f4f4ccfff88ff0f05ff0f12cf4fff4f2f",
  "2fcf9f98ff0fff5fff66cfff8fff5fc44fff005f0f805f5f11cf1f444f0f84ff8f404f0f805f5f755f1f31",
  "ff9ff95f3f715f5f3f5f3f3fffdffdff1f395fff31ff1fffff5ff55f1f31df9ff95f5f31ffffff5f5ff1ff",
  "1f715f5f314f4f44cf0f00ff0f01cf9f9c4f4f3fcf6f2fdfdfccffffffffaf984f4f4fffff44ffffff7f0f",
  "80ffbf33cf0f144f0f00ff1f64ff0f884f6f464f2f02ffaf834faf124f6f0f4f2f4g13/7f2f224fef0fff7",
  "f5fcfaff2ff2f825f3f13ffffff4f2f82ff2f424f2f226f6f667fbf37ffafab6f6ffe6fef2f7f2f2fefffe",
  "eff2f337f2f26ffffffff7f776f2fa27f2fa27f3f33efbf2f6f6ff2ff2f627f3f334f4f4f6fff4fff4f4f4",
  "f0f5f4f4f4fff3f6fdf9fdfff2f5fdf8f4fff2fffff7f4f4f0f4fffffff5f1f7fdf0f4f4f0f4fffff4f4f0",
  "f6g109/4f4ff44f0ff0ff0ff16f8ff04f4fff4f2fffcffff8ff4ffd5f1ff04f2fffff7ff44f2ff05f0ff05",
  "f1ff1cf0ff75f8ff0ff0ff64f0ff2ffcf44ff8f88ff8f01ffff5fff4f0fff2f0fffbf9bff6f33fffff2ff0",
  "f4fffff46ff8f88ff4f80ff9f99ff1f04ff0f00ff0f40ff0f08"]

/-- Packed bitset 67 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask67 : Nat := sunMask% [
  "5f5f55df9f99ff1f11ffffff5f5f1f5f3f1fdf9f99ff1f115f1f115fff1fff5f555f1f11ff3fb3df9f99ff",
  "ffff5f1f11ff3f515f1f11cfff44cf1f00ff3f01cf1f10ef7f0fcf3f0fdf9f99ff1f11ffffffcf1f0fff5f",
  "44df1f11df5fc4df1fffef1f04cf1f10ff1f40cf1f105f7f554fff01ff3f0f4f2f104f6f0f4f2f2fefbf88",
  "ffff11ff3ff04f2f0fff7f446f2f005f2f805f3f11ffffff4f2f00ffff435f3f31ffcffcff0ff0fffff1ff",
  "0ff0ffcfffff2ffffffff9ff1ff1ff0ff0ff0ffffffff4ff1ff0ff0ff0ff5ff5ff0ff5ff1ff1ff0ff0ff0f",
  "f0cfcfcf4f0fafff0f8f4f0f9f6fffcf6f2fafdf9fffff0f9fdf8f8f5f3f9fffffef6f4fcf5f0f8f5f1f9f",
  "ef2fafcf8f8fffffefcf8f8fefffff6f6ff2ff6ff36f6ff26f6fff6f6fffeffffaff6ff3ff6ff26f6fffff",
  "7ff66f6ff27f6ff27f7ff3ef6ff66f6ff2ff6ff26f6ff26fff666f6f66ffefef6f7f766f6f6fffffffefff",
  "eeff6f777f6f666f6f6fff7f666f6f66ff6fe67f7f77ff7f77efefeeffff666f6f67dfcffc6f4ff4ff4ff5",
  "5f4fff4f4fff4f6g11/4ff55f4ff4ffffffffdffc6f6ff75f4ff45f5ff5cf6ff55f4ff4ff7ff54f4ff4fff",
  "fff4f2f21ff0f21cf8fb84f4f2f4f2f2fcf9fa8ff0f315f0f204f0f2fff5f644f4f645f0fa0ff1f31cf0f2",
  "4g14/0f206f6f6f6f6fffff7f6f6f6f7f6f6f6fefefefefffefffff7f7f6f6f6f6f6fff7f6fff6f6f7fffe",
  "f7f7f7fff7f7f6f6f6fffff6f6f7f7f4f4f446f0f00ff4f654f0ff04f5f0f4f2f0fefbfaaffff11df8ff84",
  "f0f0fff5f44cf8f885f0f805f1f11cf0ff44f0f20ff2f624f0f004f4f444f0f00ff2f014f0ff04f4f0ffff",
  "fffcf9f8fffff1f5f1f004f0f0fff5f444f1f005f0f905f1f11g14/2f664f0f017f7ff77f3ff3ff7ff77f3",
  "ff37f7fff7f3fffffbffbff3ff3ff3ff37g11/7f3ff37f3ff3ffbffbff3ff7ffbffbff3ff3ffffff6f6fc4",
  "6f0f80ff0f91ffffff6f4f8f6f2f8fef9f88ff0f917fff81ff0f8fff5fe46f0ff0ff2f807f1f91ef1f846f",
  "0f84ff1fd56f0f804f4f444fff00ff2f11ff2f106f6f3f4f2fffefbfaaff8f99ffffff4f0fffffdfcc4f0f",
  "005f1f915f1f11ffff265f1f11ff0ff04f2f00ffffffcf0f00ff0f01cf0f10cf4f0fcf2f0fcf9f88ff0ff1",
  "df0ff0cf2f0fff5f45cf0f20ff6ff6ffff11df4f44df1f11ff0f40cf0f2f4f4f447f2f22ff0f01ffffffcf",
  "cf8f5f3f1fcf9f88ff0f117f0f004f0f0fffdfcc4f0f0f5f4fc45f1f11ff1f156f0f02ff8fc8ffffffff6f",
  "6fffffffff6f0fff6f1fffff4fff6f2fffffefff7f1fff6f0fff7f0fff7f6fff6f0fff6f8fff7f1fff6f0f",
  "ff6f0fffffffff7f0f6f7f674f1f02ff1f034f5f564f5f0f4f3f0fcf9f8ag12/4f1f0fff5ff6ff1ff25f1f",
  "93ff1f13cf1ff7ff1f02ff1ff2ff1f02g108/4f4f444f0f00ff0f016f2f326f4f0f6f2f0fff9f99ff0f115",
  "f0f014f4f4fffdfcd4f0f005f1f91ff1f11df0f04ff0f00ff0f444f4f444f4f44cfff88ff0f01ff0f124f4",
  "fff4f2f2fcf9f98ff0fff5fff66cfff8fff5f444fff005f0f805f1f11cf1f044f0f04ff0f404f0f005f5f7",
  "55f1f31ff9ff95f3f315f5f3f5f3f3fffdffdff1f315fff31ff1fffff5ff55f1f31df9fb95f1f31ffffff5",
  "f1ff1ff1f715f1f314f4f444f0f00ff0f01cf9f984f4f3f4f2f2fdfdfccffffffffaf984f4f4fffff44fff",
  "fff7f0f80ff3f33cf0f144f0f00ff1f64ff0f004f6f464f2f02ff2f034f2f124f6f0f4f2f0g13/7f2f224f",
  "2f0fff7f574f2ff2ff2f825f3f13ffffff4f2f02ff2f424f2f226f6f667f3f33ffafab6f6f766f6f2f7f2f",
  "2fefffeeff2f337f2f26ffffffff7f776f2f227f2fa27f3f33ef3f2f6f2ff2ff2f627f3f334f4f4f6fff4f",
  "ff4f4f4f0f5f4f4f4fff3f6fdf9fdfff2f5f5f0f4fff2fffff7f4f4f0f4fffffff5f1f7fdf0f4f4f0f4fff",
  "ff4f4f0f6g109/4f4ff44f0ff0ff0ff16f0ff04f4fff4f2fffcffff8ff4ff55f1ff04f2fffff7ff44f2ff0",
  "5f0ff05f1ff1cf0ff75f0ff0ff0ff64f0ff2ff4f44ff8f88ff0f01ffff5fff4f0fff2f0fffbf9bff2f33ff",
  "fff2ff0f0fffff46ff8f88ff0f80ff9f99ff1f04ff0f00ff0f40ff0f00"]

/-- Packed bitset 68 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask68 : Nat := sunMask% [
  "ffffffdfffdbffffddffffffdfffdfdfffdfffffd9ffffdfffffffdfffdfffffdfdfffdfffffffdfffdfff",
  "ffffdfffdg29/93ffffbfffffffcfff8g11/dfffffffcfffffffffc6ffffffdffff6dfffffefffbecfffdf",
  "fffffaefff92ffffff7fffdbffffdf7ffff66fffcf6fffefefffcfffffdffffff87fffefffffce6fffff7f",
  "fffe7g22/b7ffff9g17/1g23/dg11/8g11/6g11/2g23/cg16/bfffff9g11/dg29/bg11/dg23/9g127/7g11",
  "/7fffff6fffeg11/eg11/eg25/7g11/efffefffffef6g22/77g34/cg12/efffff5ffff65fffffcffff55g1",
  "0/d6ffff6ffffffdffffbfffffdffffbbdfffffffffbfffffbbffffbfdfffb9ffffbfffffffdg10/bg10/b",
  "dg17/bg34/efffffeg11/efffffefffffefffffeg43/7g10/57ffff65fffef4fffcg11/9ffffffa5ffffff",
  "fffcecfffaf5ffffbffffffcffff4ffffeffffffa6fffb2ffffff5fff9fffffd5ffffffdfffdfffffffdff",
  "f8fffffff5fffddg10/c65fff9f5ffff25fffdg19/7fff91ffffff7g10/7ffffff7fffff7g22/b7g11/7g1",
  "0/7g11/7g11/bg17/bg29/cg11/dg11/6g11/2g11/5g17/cg17/bfffff2efffffeg33/eeg11/7g11/6g12/",
  "effff6ffffffdfff9bffff95fffff7cfffdfcfffafcfffcfffffffdffffccfffeffffff7ffffaffffffeff",
  "ffffdfffdcffffbfffffc8efffbg125/9fffffbfffffcfffffag11/bfffff8fffff8fffffefffff8g17/9f",
  "ffff8g11/9fffffff5fffdfffffdfffffffdfffff5fff9g23/9g13/5fffffffffdfdg21/9g115/dfffdbff",
  "ffd5g10/dg11/d9ffffdfffffdfdfffdfffffdfffffdg11/dfdfffddg10/ddffffd5ffffffdffffbg12/df",
  "ffff5fffffdffff9ffffff5g16/6dg11/5fffffdfffffdg11/7g119/dfffdfffff9fffffffdfffffdfffbf",
  "dfffdg11/9fdfffdg29/bfdfff9g11/bg18/7ffffbecfffcfcfffcg17/aecfffcfffffffcg10/6ffffdfff",
  "ffffefff8fffffffefffb6g23/eefffef7fffefffffeg31/7ffff7ffffffefffffefffffffffef7ffff7g1",
  "0/dfffffdfffffffdfffdg19/dg15/cg13/dfffffdfffdfffffcg162/cg23/7g11/2g11/7g17/2g10/bbff",
  "ff91g10/cg12/bffffbg11/dfffffe6g11/6ffffdfffffdfffffdfffffceffff99"]

/-- Packed bitset 69 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask69 : Nat := sunMask% [
  "g10/dg17/dg35/dg29/dg132/bg41/bg220/bg349/eg269/efffdg31/eg51/9g17/dg11/9g12/dg10/dfff",
  "ffbg90/bg179/bg12/eg327/bg23/bg29/bfffffbg23/dg23/9g300/bg214/dg23/bg59/9g43/eg23/eg14",
  "3/eg351/bg17/dg59/dg11/dfffffff"]

/-- Packed bitset 70 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask70 : Nat := sunMask% [
  "g10/dbffffddg10/dg11/d9g22/dg29/dg29/bbg16/bg53/bg30/bffffdffffff6g16/dg12/8g53/9g17/1",
  "g23/dg11/9g47/dg324/eg22/7g35/cg35/5g11/dfffff6g239/effffffeg35/eg22/dg11/eg16/bffffff",
  "7g22/bg29/bg35/b3g17/7g71/7g29/bg29/eg11/dg35/5g17/cg17/bg12/eg58/7g12/effff7g16/95fff",
  "ff7ffffffefffbfefffdg12/ceg33/ddg10/dcefffbg227/dfffffdg17/9g71/bg119/dbffffdg23/dbg10",
  "/dg11/dfffffdg17/ddg10/ddffffd5g11/bg29/bg184/dfffff9g17/bg59/9g11/bg29/dfefffdg17/bfe",
  "g11/eg27/9g11/bg119/dfffffdg11/dg59/dg168/dg82/9g83/dfffffff"]

/-- Packed bitset 71 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask71 : Nat := sunMask% [
  "g10/dfffffddffffffdfffdfdfffdfffffdfffffdg11/dg19/dfffdfffffffdfffdg29/d7g12/cfffcg11/",
  "dfffffffdg17/dg17/cfffdffffffeefffdeg10/dg12/6g16/cfffffdffffffeffffeg48/dg17/dg35/dg4",
  "7/cg240/7g59/7g11/eg11/eg22/77g34/cg12/efffff5g17/5g10/d6ffff6g142/efffffeg11/efffffeg",
  "11/eg61/dfffffdg22/edg11/cfffefdg21/eg29/d5g10/dg24/dg16/dg36/5g161/dg53/cg23/7efffffe",
  "g76/7g330/5fffffffffdg13/5fffdg37/5fffffffffdg23/dg247/7g47/7g143/dfffdfffffdfffffffdf",
  "ffffdfffffdfffdg49/dfffdg37/dfffdfdfffdg47/dg11/dg131/dg13/dfffdg19/dg29/dfffffffffdg2",
  "51/d5g10/eg29/dg23/dg23/dd"]

/-- Packed bitset 72 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask72 : Nat := sunMask% [
  "g10/dg13/dfffdfdfffdg11/dg43/dfffdg30/7g12/efffeg19/eg10/7g11/7g12/eg40/7ffffcfefffffe",
  "fffcfffffdg11/efffffffeg106/7g11/7g252/7g11/7g59/7g46/77g34/dg12/efffff5ffff7g23/dg148",
  "/efffffeg11/efffffeg11/eg43/7g10/7g12/5fffcg35/eg23/eg23/dffffff7g10/dg11/eg12/dg16/dg",
  "276/7efffffeg46/7g274/efffffeg17/efffffeg11/eg23/eg19/5g23/5fffdg37/5fffffffffdg306/7g",
  "156/dg23/dg59/dg41/dfffdg53/dg49/efffefffffefffffeg49/efffffffffeg17/dg17/dg49/dffffff",
  "fffdg263/eg53/dg25/"]

/-- Packed bitset 73 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask73 : Nat := sunMask% [
  "g16/7g13/7fff7g11/7fffffff7g15/7g19/7fff7g13/effffcg10/cfeg11/efffeffffffdffff55g42/ef",
  "ff76ffffffefff54ffff55ffff5fffffcffffff6g10/6fffffcfffff75g10/cg23/7g24/dfffffcg35/dff",
  "fff5fffff4g41/7fffff4g228/7g11/6g17/eg11/7g29/7g11/eg11/eg10/cg12/7g11/6g16/7fffffcg18",
  "/7g16/77ffff6fffff57ffff5ffffff7ffffdffff7g13/7fff7g11/7fffff75g18/7fffffffff7fffff75g",
  "17/5g112/44ffff5dffff6g37/7g15/df7g16/56fff6effff66ffffffefff46g10/cfeg17/eg16/deg15/5",
  "g29/66effff5g108/efffc4ffffddffffdg17/cfefffccffffdd7fffc5g24/7fffffffffd56ffff6ffffdf",
  "7fffcc6fffcc7fff5g12/5ffffff7fffffefffeefffffdg22/5f7g15/777fff7ffffff46fff45g16/4ffff",
  "ff4g10/4fffffccg11/4ffffeg11/7g11/7fffffd5g10/44ffff6g217/6fff677fffdfffffcfeffffeffff",
  "ff6fff4fefffceg30/7fffffffff7g11/66fffff6ffff46g108/6ffff67fff7fffff6ffffffeg22/777fff",
  "6fefffeg11/7f7g15/7fffff66ffff666fffe6effffcfffffdg11/6ffffff6g17/7fffffeg23/7g10/5eff",
  "ffeg120/7fff5fffff5fffff5feg11/efff7fffffdg13/efffdg13/7fffffffff7fffff5f6fff7fffff7g1",
  "1/6fffff5fffffdg17/4g17/7g29/7g17/5fffff7g109/efffcfffff5fffff4feg27/5fffffcg29/7fffff",
  "5fefff6fffff4fefff6g120/dg18/7g10/dffffff7g23/7g17/7ffff7fffff77fffffffff44g10/4g17/4g",
  "11/7g11/dg29/7g11/44ffff5c"]

/-- Packed bitset 74 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask74 : Nat := sunMask% [
  "g124/dg89/d7g10/5fffffdffffff6g10/7g11/75g59/dg47/7fffffdg47/dg228/7g11/7g83/eg23/7g28",
  "/7fffffcg18/7g16/77g10/d7ffff7ffffff7fffffffff7g13/7fff7g11/7fffff7dg18/7g16/5g17/7g11",
  "8/dg59/dg18/dg11/eg42/eg33/7g29/7feffff7g144/eg10/dfffffdg24/7g11/6g11/7ffffcg23/7g46/",
  "5g17/77g11/dffffd5g16/dffffff7g10/7g18/cg16/7g11/7fffffddg10/dcg228/7fffdfffffdg13/6ff",
  "f5g37/7fffffffff7g23/dg119/7g35/77g22/7g29/7ffffff7g226/5fffff5g41/dg23/7g59/5g17/7g29",
  "/7g17/7g125/5fffff5g29/dg35/7fffff5g11/7g239/5g17/5g23/dg29/7g11/dcffffdc"]

/-- Packed bitset 75 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask75 : Nat := sunMask% [
  "g16/7g13/7g15/7fffffff7g15/7g23/7g13/eg15/dfeg11/eg71/efffdfffffdfffff7g12/6g10/7g11/7",
  "5g10/dg48/dg47/7g47/7fffff4g228/7g11/6g17/eg11/7g41/eg11/eg23/7g11/7g41/7g16/77g10/5ff",
  "fff5ffffff7fffffffff7g13/7g15/7fffff7g35/7dg17/dg112/dg65/dg24/efffffeg10/7g65/7g29/77",
  "g114/eg35/eg11/7g41/6ffff7g11/cg10/7g12/7g46/5g17/77ffff7ffffff5ffffd5g16/dffffff6g10/",
  "dg53/ddg11/eg222/6fff7f7fffffffffdffffffeffffff7fff7g37/7g22/6fffff6ffff56g108/efffff7",
  "fff7fffff7g29/7f7fff7feg17/7g15/7fffff7fffff7feffffeeg22/effffff7g17/7fffffeg40/eg120/",
  "7fff5g11/7feg53/7g17/6fff7fffff7g41/5g17/7g47/5g115/efffdfffff7fffff5g29/dg43/efff7fff",
  "ff5fefff7g181/7g17/7ffff7fffff7g10/dg11/dg17/dg23/dg41/dcfffffc"]

/-- Packed bitset 76 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask76 : Nat := sunMask% [
  "g30/7g23/7g69/dg13/eg64/6ffffffefffdcg16/dffffff6g16/dffffffdg10/dg48/dg342/7g29/7g29/",
  "7g11/eg11/eg35/7g41/7g16/77g11/7ffff7g53/7g35/dg17/dg178/df7g16/77g33/dg53/dg161/dg19/",
  "efffdfffffff7ffff7g24/7fffffffffdf6ffff7ffffff7ffffeffffff7g16/7g48/7g16/77g16/7g330/7",
  "fffffffffdg13/7fffffffffdg31/7g22/7g10/d7g114/7g41/7fffffeg17/7g29/6ffff6g23/eg24/7fff",
  "ffeg23/7g16/eg136/dg23/dg31/7g15/df7g51/dg227/dg41/dg11/dg145/7g59/7g11/7g63/dg41/dfff",
  "ffdc"]

/-- Packed bitset 77 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask77 : Nat := sunMask% [
  "g124/dg13/efffeg11/dg43/eg11/efffdeg16/dffffff6g16/cffffffdg59/dg47/dfffffdg47/cg240/7",
  "g59/7g11/eg11/eg23/7g34/eg18/7g17/7g10/d7ffff7g53/5g53/7g162/7g17/7g17/6fffeg29/dg36/d",
  "g16/dg29/effffff5g155/dfffff5g53/cg23/7g83/7g23/7g10/eg18/effffeg41/eeg228/7fffffffffd",
  "g13/7fffeg37/7g33/dg115/7g41/7fffffefffeg42/e6ffff6g48/7g29/7g11/eg141/dg23/dg17/dg65/",
  "dg17/dg233/dg35/dg251/dg41/dg41/ceffffdc"]

/-- Packed bitset 78 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask78 : Nat := sunMask% [
  "g17/7g12/dfffdg11/dd7fffff7fffdfffffffdfffdfffffffdfffdg19/5ffff5g16/d5dffffcffffffcff",
  "fcfdfffddffffdg11/cfffffffdfffdfdg17/effff6ffffffcffff4g16/dffffffeg16/ccfffffdg10/dg4",
  "8/dg17/dfffffcg17/dfffffdg47/7g239/6ffffff7ffffeg17/eg36/7g16/effffffeg22/75g53/5fffff",
  "dg11/7g11/6ffff6g17/5dg47/dfffffdg34/dffffff6g23/efffefefffeg11/efefffeg13/7fffff7g11/",
  "6fffefffffef6g15/efffffe7g12/dfffffefffefffffffdfffffefffefffffffdfffdf5fffff5fffdg41/",
  "c5fffff4g16/eg29/dg29/effffff5g119/7ffffdg17/cfefffceg10/dg29/dfffffdfeffff7g11/efffff",
  "feffff7fffff7fffff6g30/eg52/7g11/7fffff7fffff7g100/dg17/dg11/ddffffdfffffdg163/7ffffff",
  "fffdfdg11/dfffffdfffdg13/7fffdg23/dg139/6fffefffffeg31/7fffffefffeg43/6ffff6ffffffefff",
  "eeffffcffffffeg12/efffdcffffff7fffefefffcg11/dfffffff7fffdfffffff6ffffeg131/7ffffe7dff",
  "ffeffffffdfffefdfffeeg16/eg13/7g17/7fffe6g42/dfffdg43/dfffdg19/dg159/dfdfffdg25/dfffff",
  "ffffdg11/dg121/7g11/7g17/effffcfffffd7fffffeg35/7g11/6ffffeg16/c5g22/dg17/cg23/dg12/ef",
  "fffcffffffc"]

/-- Packed bitset 79 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask79 : Nat := sunMask% [
  "g30/dfffdg11/ddg10/dfffffffdfffdg53/dg13/efffcfffffdfffffdg43/eg11/effffcg16/dffffffeg",
  "16/cffffffdg10/dg48/dg47/dg294/7g59/7g23/eg23/5g53/5g17/7g11/6ffffeg18/dg47/dfffffdg65",
  "/efffefefffeg11/efefffeg13/7fffff7g11/6fffefffffff6g35/dg17/dfffffefffefffffffdg57/dg2",
  "3/eg59/effffff5g215/eg23/6g83/7g340/dfdg11/dg23/7g209/7fffffefffeg43/6ffff6g36/eg11/7f",
  "ffffeg23/7g155/dg11/dfffffdg35/7g17/7g47/dfffdg67/dg161/dfffdg35/dg145/7g28/d7g41/7g11",
  "/7g21/dg23/dg17/dg48/c"]

/-- Packed bitset 80 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask80 : Nat := sunMask% [
  "g54/7g69/dfdg17/dfffdg31/dg22/effffffeffff6g16/dffffffeg16/dffffffdg10/dg48/dg23/cg17/",
  "dfffffdg287/7ffffff7g22/eg36/7g16/effffffeg23/dg53/5g17/7g83/dfffffdg34/dffffff7g29/eg",
  "17/eg17/7fffff7g11/6g11/6g77/5g51/dg53/dg161/dg23/dg47/dfeffff7g11/eg11/7g11/7g83/7g11",
  "/7g318/7fffffffffdg23/dg13/7fffdg163/7g41/7fffffeg47/6ffff6g23/eg12/effffeffffff7fffff",
  "eg23/7g16/eg131/7ffffffdffffeg12/dffffeg30/7g17/7ffffeg46/dg67/dg370/dg48/7g11/7g45/dg",
  "17/dg41/dffffffc"]

/-- Packed bitset 81 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask81 : Nat := sunMask% [
  "g144/dg29/dfffffdg22/effffffcffffeg23/eg23/dg83/eg17/dfffffdg294/7g22/eg36/7g23/eg23/5",
  "g53/5fffffdg11/7g83/dfffffdg34/dg36/eg17/eg17/7fffff7g11/7g53/eg41/dg286/eg53/7g11/eg2",
  "3/6g30/eg52/7g378/7g209/7fffffeg47/7g28/eg12/effffcg12/eg35/7ffffeg138/dg17/dg53/7ffff",
  "7g306/dg352/c"]

/-- Packed bitset 82 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask82 : Nat := sunMask% [
  "g125/dg12/efffcfffffddffffdg84/eg23/dg10/dg90/dfffffdg294/7ffffeg17/eg36/7g23/eg23/5g5",
  "3/5g17/7g34/ddg47/dfffffdg65/efffefefffeg11/efefffeg13/7fffff7g11/7fffefffffeg24/7g12/",
  "dg17/dfffffffffefffffffdg15/dg42/5g22/eg59/effffff5g148/eg84/7fffff6g83/7g342/dg11/dff",
  "fffdfffdg17/dg205/7g95/effffeg12/eg23/7g155/dg11/dfffffdg53/7g47/dfffdg43/dfffdg19/dg1",
  "61/dfffdg25/dg155/7g17/effffeffffff7fffffeg35/7g11/6ffffeg17/5g22/dg17/cg23/dg24/c"]

/-- Packed bitset 83 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask83 : Nat := sunMask% [
  "g17/dffffffdfffdfdfffdfffffffffdfdg11/dfffffffdfdfdfffffffdfdfdfffffffdfffdg27/7ff7ff5",
  "fffffffffefffcfffffffffdfdfffffffefffffffffe7g24/efffdfffdg23/7fffffeff7ffffeg11/cffff",
  "fdffffff7ffffdfffffe7ffefcfff6g32/dg26/dg17/dfffff5ffdg11/7ffffffff4g23/cffdg128/efff7",
  "f6fffefeg35/7fffffefff7fffff7f7g21/7g19/efff7f7ff7g29/7ffffffff7fff7fefffff6fff7f7ffff",
  "fffffeg11/eg19/effd5f4g29/dffdg12/efefff5f4g15/5g10/d6g19/effddfcfffcfcfefffffffefffef",
  "ffffffdfdfedffffefffffffcfcfffdfcg53/efff6fefefefffefefffefffffff7fffefefffefffffeffff",
  "fff7g17/6fffefffffef6g19/eff7ffffff5fffff5g17/dfdfffffdfcfffffefdfcfefffffffffdfdfffff",
  "ff5fffefffffff7ffff7g14/6ff5ffffffff6fcg11/eg11/cdffffeg11/cfff6fffff7g19/effffff5g134",
  "/cg17/dg11/dfffff7fffffdg11/dg41/7ff7ff7ff7ef7fffeg33/efffffefff7g32/7g230/6fffffeffff",
  "fffcfffffefffffeg11/cfffffcfffffffffeg11/7fffffffdfffffeg27/7fffdf5fffffffff5g25/dfdg2",
  "1/5fdg255/efffff6fffef6fff4fffffcg11/5ffff7ffffffff7ff74fffffdf6fff5f7fffffffffdg11/5g",
  "131/dfdfffffffffdfffffdg19/dg15/7f7g15/5fffffffdg33/df7fdfdfffdg15/7g11/7g11/7fffff7fd",
  "g11/dfffffffdg67/7ff7g41/7g14/eg11/5fdg19/dfdfdg25/df5fffffffdg13/dg127/6ffd7fefff6f6f",
  "ff6g17/7f7fffeg11/6g13/7fffffffff7fffffffefff6g19/eff5ffffffffefeg11/dg15/dfcfffffe7ff",
  "dg11/dfdg24/d"]

/-- Packed bitset 84 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask84 : Nat := sunMask% [
  "g24/dfffdfdfffdg11/dg11/dg31/dfffdg43/efffeg19/eg10/7g24/eg40/7ffffeg11/cfffffdffffff7",
  "g16/dg379/7g47/7g11/7g11/eg35/7g47/efffff5g167/7fffffffffefffffeg11/efffffeg31/7g34/7f",
  "fffffdfffff5g27/dfffffffdg15/dfffffff5fffeg41/dg11/eg12/dg16/dg276/7efffffeg321/cfffff",
  "efffffeg11/cfffffcg35/eg43/5g27/dg23/dg271/5fffffdg16/7g11/7dg11/5g11/dg155/dfffffdg53",
  "/dg41/dfffdg53/dg90/7g70/dg59/dg263/eg29/cg23/dg25/"]

/-- Packed bitset 85 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask85 : Nat := sunMask% [
  "g17/dffffffdfffdfdfffdg11/dg11/dfffffffdfffdfffffffdfffdfffffffdfffdg43/efffcg11/dg43/",
  "efffdg53/cfffffdg60/dg53/dg47/dg240/7g59/7g11/eg11/eg23/5g47/efffff5g17/5g10/d6g22/ddg",
  "34/dg12/dg65/7fffffffffefffffeg11/efffffeg31/7g11/7g22/7ffffffdfffffdg35/dg35/7ffff7g1",
  "7/5g10/dg11/eg12/dg16/dg36/5g239/7eg82/7g244/cfffffefffffeg11/cfffffcg35/eg31/dg11/5g2",
  "7/dg23/dg265/eg11/cg16/7g12/cg11/5g11/dg143/dg11/dfffffdg53/dg41/dfffdfdfffdg47/dg11/d",
  "g199/dfffffffffdg252/5g10/eg29/cg23/dg24/d"]

/-- Packed bitset 86 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask86 : Nat := sunMask% [
  "g30/dfffdg11/dg11/dfffffffdfffdg11/dg55/efffcg11/dg43/efffdg53/cfffffdg11/dg11/dg36/dg",
  "342/7ffff7g54/7g11/eg11/eg23/5g53/dg29/eg23/dg33/efffffefffffffdfffffdg65/efffefefffeg",
  "11/efefffeg31/7fffefffffeg24/7g12/dg27/efffffffdg15/dg65/eg17/eg41/effffffdg233/7fffff",
  "7g334/efffffeg11/cfffffcg35/eg31/dg11/dg27/dg23/dg277/cg41/5g11/dg143/dg11/dfffffdg53/",
  "5g47/dfffdg47/dg11/dfffffffdg165/dg25/dg155/7g11/eg23/eg35/7g11/eg22/7g22/dg17/cg23/dg",
  "24/d"]

/-- Packed bitset 87 in the quad geo3r02neg y certificate. -/
noncomputable def certificateQuadGeo3R02NegYMask87 : Nat := sunMask% [
  "g24/dfffdfdfffdfffffffffdfdg11/dg31/dfffdg33/5fffffffffeg13/dfdfffffffeg35/efffdg27/7g",
  "13/eg11/cfffffdg11/dfffffffffefdg87/7g23/eg23/eg131/efffff6fffefeg41/eg57/7f7g57/7f7ff",
  "fffffffeg31/efff5feg45/efefffdfeg47/efffdfcfffdfcfefffffffefffefffffffffdfefffffefffff",
  "ffcfcfffffeg53/efff7fefffffffefffffeg11/efffffeg31/7fffefffffeg24/7ffffffdg33/dfffffff",
  "dg15/dg39/eg11/6fdg11/eg11/cfffffeg11/dfffeg167/cg17/dg11/dg11/dg11/dg41/7ff7ff7ff7ef7",
  "g311/6fffffefffffffcfffffefffffeg11/cfffffcfffffffffeg11/7g13/eg27/7fffdf5fffffffffdg2",
  "5/dfdg21/5fdg255/efffff6fffef6fffffffffcg29/4fffffdfefff7f7fffffffffdg143/dfdg15/dg53/",
  "5g41/df7fdg21/7g29/7fdg147/eg215/efffffefffffeg27/eg11/eg31/eg23/eff7g10/eg29/cg21/dfd",
  "g25/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R02NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R02NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R02NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R02NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R02NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R02NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R02NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R02NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R02NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R02NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R02NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R02NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R02NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R02NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R02NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R02NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R02NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R02NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R02NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R02NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R02NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R02NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R02NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R02NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R02NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R02NegYMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R02NegYMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R02NegYMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R02NegYMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R02NegYMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R02NegYMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R02NegYMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R02NegYMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R02NegYMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R02NegYMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R02NegYMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R02NegYMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R02NegYMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R02NegYMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R02NegYMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R02NegYMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R02NegYMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R02NegYMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R02NegYMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R02NegYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R02NegYMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R02NegYMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R02NegYMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R02NegYMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R02NegYMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R02NegYMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R02NegYMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R02NegYMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R02NegYMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R02NegYMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R02NegYMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R02NegYMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R02NegYMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R02NegYMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R02NegYMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R02NegYMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R02NegYMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R02NegYMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R02NegYMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R02NegYMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R02NegYMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R02NegYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R02NegYMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R02NegYMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R02NegYMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R02NegYMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R02NegYMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R02NegYMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R02NegYMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R02NegYMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R02NegYMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R02NegYMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R02NegYMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R02NegYMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R02NegYMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R02NegYMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R02NegYMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R02NegYMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R02NegYMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R02NegYMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R02NegYMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R02NegYMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R02NegYMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [51540, 228148, 35157, 145129, 8193, 51630, 171, 20273, 28354, 365, 332, 141194, 93279, 27460,
    47114, 70215, 51723, 224042, 26020, 48320, 20368, 203200, 20586, 91152, 102562, 8415, 32720,
    104156, 81946, 95120, 109883, 29086, 39228, 145148, 51843, 74626, 52019, 135788, 244570, 611,
    240081, 198621, 193436, 74669, 253910, 198596, 240073, 185047, 135849, 94459, 70429, 20680,
    52108, 28525, 92376, 79616, 108782, 95851, 222167, 59388, 229177, 8996, 39560, 92536, 244785,
    59771, 48501, 9128, 91502, 110262, 173763, 218207, 76969, 110202, 92816, 151049, 218180, 896,
    48109, 49982, 77158, 228866, 47250, 70880, 26058, 26066, 76957, 85484, 27678, 91303, 118228,
    1192, 21386, 32369, 211918, 9575, 296846, 118961, 52249, 9521, 70682, 93407, 1626, 45786,
    48066, 203378, 52672, 1391, 75999, 70941, 28925, 247963, 31798, 96075, 116312, 1259, 2097,
    1777, 144469, 40061, 61309, 85799, 3318, 171974, 171996, 116411, 110425, 172245, 261086,
    76249, 23044, 266615, 131343, 271713, 172012, 40542, 2452, 182102, 185354, 116473, 253983,
    26627, 224245, 186026, 47370, 47671, 198867, 151844, 141269, 120668, 228383, 124077, 36761,
    254051, 213109, 36215, 266280, 53385, 286546, 206740, 199153, 274244, 120053, 240991, 2263,
    116416, 211239, 189983, 296849, 116437, 54470, 136604, 54495, 151509, 235038, 72641, 2427,
    146882, 287176, 260769, 53572, 152138, 100762, 199228, 110980, 22492, 53674, 217996, 185785,
    147543, 268084, 96332, 111328, 111016, 83595, 128992, 62328, 245472, 3998, 80743, 223074,
    50232, 41774, 208206, 77607, 63903, 120608, 296872, 49037, 82333, 166121, 232282, 253459,
    292571, 27624, 249830, 97691, 74998, 63616, 54206, 155389, 218978, 37852, 4754, 198861,
    218246, 252114, 4779, 175236, 87191, 207183, 11650, 96347, 100635, 32935, 257673, 146764,
    22277, 151918, 248684, 21794, 252223, 25894, 54278, 151955, 203522, 138313, 40069, 38970,
    71409, 75345, 237587, 217257, 40150, 62000, 104581, 157663, 119021, 22426, 253478, 231328,
    146964, 116916, 224554, 230922, 38834, 179234, 53682, 63088, 296894, 13195, 296909, 111503,
    34186, 2569, 252713, 3772, 186043, 87233, 96479, 93491, 248310, 224652, 3875, 193340, 240444,
    53924, 93713, 241963, 97317, 93755, 230522, 30500, 51364, 27888, 78125, 103408, 224800, 35359,
    157006, 221783, 12546, 248742, 169108, 23641, 156466, 97529, 96701, 168888, 245470, 112490,
    146502, 249913, 112557, 112620, 111955, 249859, 253838, 48709, 2912, 34392, 4542, 72353, 4561,
    174024, 29970, 232350, 179333, 118642, 232547, 54148, 5138, 60692, 167160, 138391, 185716,
    259296, 240143, 145761, 110578, 83532, 120689, 122422, 168998, 240231, 100567, 72000, 36979,
    86448, 30331, 93643, 137015, 93465, 214436, 192838, 122597, 141564, 117126, 48917, 94249,
    37422, 158341, 249386, 30376, 212631, 93695, 194260, 37459, 111522, 169620, 163926, 13307,
    199072, 189811, 29874, 191278, 62381, 217196, 107911, 105332, 224917, 249427, 26957, 22807,
    197670, 147673, 203653, 138813, 155353, 242232, 223630, 208337, 103027, 248761, 4460, 108641,
    72331, 97713, 41579, 27003, 185994, 60560, 230255, 185394, 71143, 237117, 86016, 93139, 2535,
    48864, 101804, 72138, 2688, 32983, 103516, 41091, 241277, 30691, 252286, 64074, 296914,
    237827, 34422, 296935, 64105, 296951, 236801, 296973, 241031, 214621, 225186, 199964, 105542,
    101105, 268805, 256699, 139327, 200087, 253597, 73193, 82098, 254191, 254207, 254223, 166242,
    254250, 205264, 263988, 152855, 14640]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [296991, 65438, 209095, 254426, 65591, 132779, 254474, 87901, 132796, 252816, 252844, 98719,
    296993, 49682, 203729, 203746, 93175, 5784, 293006, 139641, 297020, 65855, 78467, 285277,
    132945, 109286, 254569, 200727, 297026, 253887, 132982, 235287, 164452, 139723, 65953, 88016,
    91946, 157096, 98853, 251958, 148447, 254576, 231053, 203789, 6008, 170195, 56245, 170327,
    56272, 297048, 66388, 226133, 42720, 226147, 297065, 286141, 120121, 128526, 278354, 42804,
    226169, 93985, 85064, 42872, 283732, 133301, 6195, 42899, 42927, 245726, 276821, 193619,
    284915, 297084, 240882, 66538, 297099, 27994, 24298, 32635, 254697, 31124, 143322, 254714,
    192114, 186952, 249357, 254732, 66700, 201050, 15859, 229897, 265732, 254934, 126183, 136405,
    250680, 120959, 235439, 297119, 177264, 175031, 67081, 260695, 297122, 249027, 297147, 133708,
    297160, 38058, 246919, 78639, 238524, 34691, 277825, 126399, 286320, 226437, 252917, 117635,
    297176, 117655, 267329, 273439, 43959, 213211, 113584, 273622, 128623, 160945, 285298, 239692,
    92944, 252679, 255024, 16502, 67537, 182750, 238665, 297193, 269988, 16520, 140644, 283858,
    174462, 126658, 183880, 113911, 255100, 168240, 215431, 236856, 255105, 185365, 166025,
    235907, 287345, 67681, 215443, 189494, 16668, 89222, 249372, 215471, 79520, 290181, 222033,
    16811, 135679, 114147, 187497, 260103, 297212, 291178, 226933, 57448, 295193, 297217, 273656,
    57486, 297242, 297262, 297277, 255212, 57608, 153385, 187562, 256196, 255221, 28207, 89756,
    286891, 297287, 215615, 255251, 17017, 49858, 297307, 273025, 255293, 156620, 127053, 297313,
    255434, 255450, 255501, 255513, 297339, 149720, 157309, 255525, 227081, 227091, 149734,
    255557, 229167, 243369, 127129, 255628, 187853, 297349, 34840, 24790, 260292, 187902, 218085,
    215720, 255701, 119595, 286973, 68583, 253080, 8054, 255738, 35815, 252062, 31409, 255749,
    187999, 185263, 215857, 297368, 297380, 297396, 103771, 101887, 79550, 212803, 183133, 103824,
    213249, 18167, 58289, 297421, 108397, 38449, 162190, 171468, 223804, 162285, 190343, 188068,
    221219, 99268, 297438, 297447, 297458, 185310, 103975, 90667, 215985, 81717, 216017, 285126,
    106915, 255887, 101391, 153738, 255893, 190406, 213303, 297484, 239133, 45141, 99566, 297492,
    19392, 156175, 189673, 202952, 294456, 210829, 227826, 253157, 273357, 178627, 227863, 247804,
    185322, 156220, 227913, 99928, 150454, 74422, 297509, 255983, 297534, 19814, 253212, 25179,
    58783, 251854, 135242, 150592, 45551, 256003, 35076, 297540, 234872, 297565, 256021]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [35099, 81876, 35, 204283, 20121, 69965, 20168, 25424, 115792, 20196, 85105, 75905, 206320,
    123742, 94363, 92328, 73, 95883, 49453, 156684, 8504, 70009, 20958, 59939, 51787, 31745,
    80413, 39462, 76772, 287161, 52228, 70112, 405, 52221, 198529, 85470, 203306, 93010, 207105,
    91147, 28530, 224082, 145570, 192617, 224063, 35907, 145551, 27570, 131110, 9106, 142836,
    1052, 217679, 21369, 151143, 232067, 165494, 27711, 110316, 82462, 76007, 21285, 151082,
    21411, 83118, 131277, 131401, 4831, 10706, 188435, 116281, 46099, 181709, 263468, 203622,
    261602, 124941, 97351, 241981, 108883, 50025, 25942, 21246, 80232, 145614, 47715, 142677,
    52844, 1548, 192712, 36592, 1302, 96036, 21257, 59581, 35647, 204619, 39614, 85440, 26355,
    26087, 21551, 249777, 75160, 198897, 41197, 268311, 23146, 120486, 120512, 29049, 219443,
    231831, 156771, 60652, 45910, 23247, 71973, 128273, 230885, 23343, 142718, 131624, 34150,
    175638, 232234, 30317, 184563, 231296, 204802, 34214, 248352, 136975, 131828, 97232, 93671,
    13878, 2659, 48154, 40655, 55233, 199269, 36231, 183748, 249186, 87312, 37056, 62417, 229439,
    4109, 286573, 287463, 93886, 283581, 254266, 147843, 238067, 227360, 229061, 31527, 211719,
    99283, 297581, 247569, 184279, 196046, 221304, 118480]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [28316, 70033, 25298, 213929, 231902, 141214, 488, 93427, 211140, 28969, 52860, 55365, 157,
    82919, 116326, 116239, 165698, 70787, 1071, 120071, 21399, 237030, 223394, 60918, 21922,
    54723, 54885, 167310, 55926, 97206, 107885, 54070, 214547, 125012, 87548, 257347, 278981,
    219090, 231167]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [70033, 25298, 213929, 231902, 228207, 488, 93427, 211140, 28969, 95902, 152258, 157, 224147,
    82919, 224118, 165698, 70787, 131135, 120071, 237030, 49988, 60918, 3261, 21922, 249285,
    10685, 53112, 55926, 230761, 107885, 257183, 191516, 237844, 87548, 78354, 231167]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [20302, 28316, 198723, 25298, 213929, 141214, 231902, 196915, 93427, 28969, 75823, 211140,
    224068, 47409, 52860, 60504, 28554, 40413, 223394, 249285, 54885, 97206, 204840, 48962,
    218006, 257183, 263693, 152258, 125012, 237844, 64278, 87548, 219090, 231167]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [69875, 198723, 36382, 141214, 231902, 92337, 20753, 25507, 211140, 28316, 47409, 31720, 94592,
    52860, 70787, 166145, 223394, 54885, 97206, 125012, 191516, 87548, 259198, 278981, 219090,
    297598, 287313]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [81876, 35, 49897, 20119, 25298, 115792, 25424, 73, 207105, 94363, 123712, 27318, 224030, 85105,
    75905, 59048, 207912, 192617, 203158, 75823, 70009, 211140, 79171, 25770, 20224, 51737, 51451,
    91147, 20715, 70260, 79842, 123742, 228207, 25465, 92328, 31745, 240402, 20395, 214126, 488,
    80413, 95883, 39271, 25313, 26044, 231925, 156684, 39462, 85218, 8790, 93010, 95902, 35138,
    213929, 175174, 52228, 25402, 59111, 94433, 91182, 115981, 180807, 21085, 51799, 212067,
    28554, 282541, 93427, 75852, 51831, 228252, 20958, 142677, 25989, 77008, 248220, 142836,
    151143, 52938, 36592, 131135, 28589, 26103, 32910, 60076, 21369, 76106, 228225, 165494,
    109992, 27711, 203491, 85440, 21285, 9162, 48527, 94474, 145558, 116279, 36569, 108883,
    138220, 52477, 232067, 100340, 102657, 143747, 116075, 21411, 9106, 36485, 29106, 198897,
    243983, 60907, 3261, 192795, 128300, 173755, 231831, 10685, 71964, 188435, 230885, 230761,
    225020, 183748, 203622, 257183, 168496, 152258, 21201, 224157, 50029, 151102, 21246, 80232,
    71673, 145543, 59581, 39689, 91338, 103087, 21551, 96051, 237568, 198885, 137185, 41197,
    110479, 116821, 53189, 154883, 22319, 85662, 61295, 129894, 197000, 207390, 29049, 249285,
    228410, 156771, 86853, 60652, 157883, 36884, 122589, 100841, 117001, 175638, 62154, 124332,
    3584, 109596, 117114, 184849, 231296, 63153, 34214, 62204, 168486, 204840, 82024, 111516,
    136975, 158319, 240831, 287107, 279511, 116646, 86965, 55233, 199269, 23500, 23533, 55318,
    46365, 158617, 111637, 263693, 62417, 4109, 199283, 29895, 249513, 21646, 246335, 207012,
    29406, 51078, 175835, 280505, 54169, 117454, 230964, 97780, 30719, 191516, 237844, 158941,
    239535, 297613, 87548, 259119, 159482, 272507, 238067, 297621, 183810, 106461, 283649, 292736,
    88090, 200746, 257487, 284598, 66061, 144803, 200859, 129534, 88422, 170396, 197784, 248991,
    278412, 269790, 279654, 176773, 24307, 239973, 297645, 285928, 227360, 297651, 229061, 271407,
    212987, 178188, 247569, 245761, 284127, 134893, 24881, 119694, 69214, 297672, 69799, 183595]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [35099, 204283, 31673, 206989, 28969, 157, 206320, 69965, 59939, 181816, 224082, 145570, 224063,
    28530, 27570, 287161, 131173, 261602, 20196, 272314, 1052, 217679, 82919, 25942, 47715,
    165698, 70787, 1548, 76007, 131110, 39614, 52654, 85470, 60918, 131401, 83465, 86811, 4831,
    51204, 21922, 82294, 284258, 240147, 204802, 3722, 131828, 97232, 2659, 77553, 249186, 214374,
    81039, 229439, 286573, 225146, 93886, 284331, 215921, 184279]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [35099, 106, 8111, 92355, 27260, 35556, 31673, 204108, 206989, 157, 203180, 181816, 28277,
    95177, 77115, 9367, 198723, 131173, 31700, 21155, 55686, 20196, 32682, 151133, 116218, 82921,
    1429, 70787, 203366, 224166, 287161, 86811, 4831, 104639, 284258, 55823, 179258, 41653, 3722,
    131828, 34257, 97232, 77553, 249186, 214374, 63573, 13668, 23689, 225146, 284331, 282877,
    98878, 228114, 190534, 184833]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [35099, 204283, 92355, 106, 27260, 31673, 82205, 206989, 196915, 95177, 188276, 181816, 28277,
    272314, 224082, 9367, 198723, 52860, 27570, 59939, 131173, 35556, 77115, 224068, 151133,
    93368, 1548, 116806, 218702, 86811, 191175, 104639, 34257, 77553, 246265, 78921]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [35099, 204283, 196915, 198723, 59939, 69965, 198529, 28530, 287161, 224082, 47095, 272314,
    47409, 27570, 145570, 246265, 20196, 224063, 224068, 217679, 25942, 47715, 52860, 1548, 82462,
    39779, 92495, 131110, 60918, 4831, 32044, 266662, 184563, 204802, 131828, 97232, 2659, 249186,
    261602, 229439, 286573, 225146, 93886, 31527, 215921, 184279]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [81876, 38688, 49897, 115792, 20196, 47097, 85105, 94363, 25770, 75823, 224030, 59048, 123712,
    28387, 32256, 70028, 123742, 154538, 25333, 92328, 25313, 28316, 79842, 219204, 118936, 70009,
    20395, 213929, 272314, 25806, 52134, 51451, 198529, 207912, 26044, 20715, 20224, 104418,
    20302, 20958, 95883, 196915, 168646, 52095, 85279, 240400, 82888, 156684, 74792, 35192, 28552,
    25732, 95725, 59939, 59111, 91182, 35608, 224215, 224082, 150915, 198723, 52228, 27375,
    248220, 142677, 145543, 107485, 224068, 33190, 217679, 184083, 165494, 1168, 131110, 144996,
    123777, 21201, 36569, 52377, 52860, 1548, 27570, 48527, 108883, 21369, 59581, 92495, 21551,
    157883, 110362, 198640, 21347, 52410, 145364, 21246, 47409, 116056, 39779, 203491, 9197,
    230413, 110479, 53189, 197086, 41209, 173755, 231831, 188435, 245984, 76106, 1153, 21257,
    28870, 93550, 240203, 46243, 60504, 151829, 237568, 198885, 154861, 191175, 168932, 192794,
    285284, 136303, 2033, 259549, 191305, 146042, 61295, 85726, 151426, 158511, 108837, 91568,
    219443, 38994, 191215, 10685, 248697, 36884, 219588, 62070, 214408, 32044, 204840, 82024,
    248352, 276536, 203622, 12532, 132102, 135480, 46420, 124800, 156514, 73013, 249849, 219531,
    3055, 151102, 25694, 60126, 102657, 52844, 203366, 204619, 36485, 165821, 141325, 249781,
    248774, 26442, 142532, 155133, 100500, 252764, 297687, 242019, 129894, 248796, 217266, 249285,
    228408, 199212, 155273, 60652, 71973, 100591, 29301, 62039, 86360, 93117, 23354, 231494,
    62106, 297704, 175638, 71567, 184849, 3678, 3725, 228985, 168486, 104758, 13878, 287107,
    279511, 62299, 124373, 48154, 55233, 179124, 32965, 36231, 225020, 111637, 257183, 263693,
    13931, 246265, 128460, 12575, 47681, 151703, 297721, 21627, 33015, 156811, 256954, 152565,
    158136, 104893, 183770, 124553, 208594, 282855, 62914, 292833, 71620, 224989, 56106, 135385,
    143199, 139091, 297743, 290319, 181043, 239535, 297613, 64278, 175910, 87544, 256095, 148158,
    297747, 297761, 283604, 242563, 248938, 225821, 95679, 250220, 133057, 200756, 133108, 133150,
    273573, 172901, 265636, 246694, 279618, 6147, 42825, 248991, 297782, 154260, 297796, 153239,
    250656, 92058, 67061, 140450, 148928, 43743, 173085, 24501, 43783, 259954, 192381, 289658,
    161971, 243493, 101903, 99046, 273671, 115223, 297822, 259198, 282329, 189118, 217883, 212987,
    127512, 247569, 184279, 167897, 297839, 149988, 239836, 171587, 45358, 268248, 251693, 107314,
    107336, 115614, 183503]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [204283, 69875, 20119, 25298, 189169, 47603, 211140, 198495, 73, 150836, 25465, 80413, 85194,
    70112, 141214, 76708, 27318, 93010, 93325, 106, 25711, 9794, 31745, 228252, 76943, 115981,
    175174, 231925, 93427, 214126, 59168, 8934, 203645, 142836, 138220, 121693, 50029, 151143,
    100340, 36592, 9106, 28589, 219293, 180414, 184563, 2659, 158099, 111898, 40371, 184618,
    60013, 80232, 47715, 52477, 232067, 71673, 82462, 21411, 96051, 102738, 91206, 131349, 26155,
    100650, 26471, 154883, 265547, 259560, 95729, 29049, 230283, 266662, 109596, 54885, 231296,
    13801, 63153, 13822, 62204, 35713, 97206, 158319, 240831, 97232, 230710, 237813, 284812,
    40953, 158712, 175743, 147277, 112497, 132125, 112627, 46470, 76059, 91725, 213623, 287463,
    125012, 159703, 225802, 211451, 66443, 250439, 170396, 197786, 43124, 88645, 256488, 246981,
    295161, 297645, 219090, 215921, 154472, 227943, 188262]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [20119, 207105, 25298, 27260, 106, 25424, 25355, 73, 28277, 211140, 192617, 35556, 25465, 51799,
    8530, 36353, 82205, 47603, 236036, 85194, 115981, 25711, 93325, 228207, 228252, 79171, 204108,
    294, 80413, 95902, 36592, 150952, 180807, 70112, 75852, 31745, 95177, 396, 231925, 151143,
    93368, 9106, 28589, 93427, 219293, 21085, 27318, 59168, 175174, 224143, 151133, 142836,
    138220, 50029, 71673, 52938, 9367, 172621, 194376, 111898, 199381, 34413, 214126, 217488,
    121693, 109992, 27711, 91338, 21411, 96051, 263678, 168377, 77408, 151256, 198897, 154883,
    22319, 53235, 118333, 91549, 168097, 29049, 184563, 117108, 136975, 34257, 77553, 199269,
    158099, 175376, 40953, 40991, 224937, 111881, 147277, 156485, 213623, 13668, 297851, 284598,
    125739, 297859, 88645, 297884, 155721, 292168, 203914, 246981, 285732, 134893, 178246, 78921,
    297895, 285003, 247821, 193953, 227941, 36116, 211072, 69799]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [69875, 25287, 50, 27260, 25298, 25355, 35517, 211140, 189169, 106, 51799, 107449, 198495,
    150836, 28277, 35142, 47603, 92337, 231876, 141214, 236036, 82205, 35556, 217488, 150952, 294,
    175174, 31745, 102375, 396, 74585, 51810, 214127, 231925, 154513, 36592, 81, 25927, 138210,
    121693, 50029, 76113, 28589, 217127, 116145, 118333, 95729, 204755, 278067, 29068, 203645,
    111898, 245974, 9210, 9246, 109992, 96051, 120627, 151802, 131349, 26155, 53200, 26471, 22334,
    168097, 259560, 102790, 228347, 29650, 31846, 278021, 123179, 182114, 199232, 116615, 13801,
    92599, 55118, 112417, 158127, 40991, 171921, 37722, 91725, 213623, 199741, 93534, 111974,
    191988, 88645, 201250, 256488, 203914, 246981, 126328, 149053, 239763, 285732, 253632, 285003]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [69875, 25287, 27260, 25355, 73, 35507, 189169, 58951, 192685, 20464, 198495, 150836, 70112,
    35556, 25465, 141214, 92337, 32755, 236036, 163138, 85088, 231876, 35142, 104143, 20788, 8768,
    82205, 82740, 36382, 273750, 168021, 214127, 230877, 9794, 74766, 150952, 102375, 396, 95865,
    231925, 217125, 219293, 51810, 138220, 151143, 102738, 40008, 22334, 95729, 120512, 204755,
    11257, 166565, 184563, 278140, 199741, 60013, 145386, 47715, 36645, 91206, 104550, 26471,
    265547, 146790, 91549, 259560, 2145, 180414, 120498, 29049, 197089, 147013, 199551, 182114,
    276730, 13152, 117087, 199232, 54885, 211372, 116615, 13801, 35713, 97206, 230710, 266759,
    203645, 147277, 91725, 184618, 111972, 147360, 199381, 180305, 141790, 175934, 142962, 274084,
    205400, 197786, 43003, 6314, 256488, 183108, 297645, 188052, 219090, 297904, 287313, 45386,
    150410, 69568]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [69875, 94129, 47950, 240037, 20121, 115792, 73, 20196, 47097, 25465, 192685, 189169, 154041,
    25786, 49453, 228163, 76708, 25333, 92328, 405, 219204, 118940, 168021, 141214, 35138, 25507,
    92337, 51810, 38859, 80403, 70112, 52134, 70009, 198495, 31745, 32755, 115824, 157489, 28316,
    104143, 26309, 168646, 230877, 288617, 157568, 20958, 145364, 224213, 20238, 198529, 115981,
    157509, 32386, 198723, 39737, 36382, 245086, 144996, 59168, 231925, 249766, 222188, 85396,
    219253, 219293, 8934, 59111, 52410, 145614, 47409, 21369, 21347, 9246, 151143, 27570, 26087,
    9197, 102738, 214152, 33984, 217679, 155084, 27403, 47715, 145551, 52844, 1548, 110316,
    128308, 118253, 26442, 60504, 213120, 258776, 13822, 3678, 35713, 232145, 163909, 52689,
    100340, 52860, 1157, 27711, 39779, 204619, 131110, 21285, 151082, 36645, 145686, 240203,
    75160, 100500, 138277, 204979, 252764, 234920, 236565, 180414, 61417, 136313, 46062, 39941,
    251901, 120512, 11267, 166565, 278021, 214408, 13090, 62106, 184563, 117087, 71567, 211372,
    184863, 83646, 62204, 158076, 248352, 158319, 13878, 2659, 119900, 246133, 12575, 40968,
    158712, 105374, 33015, 147277, 104893, 183770, 46470, 174737, 105385, 184618, 263237, 13637,
    112673, 71636, 60013, 80232, 39899, 21257, 82462, 103087, 91206, 104550, 248772, 84924, 96280,
    71263, 137120, 237568, 131277, 223394, 198897, 131401, 192794, 22256, 26471, 207187, 85726,
    265547, 286532, 86193, 203543, 197000, 71830, 72612, 61397, 48757, 61426, 71386, 37223,
    151535, 123921, 199190, 32841, 40190, 229551, 224324, 249285, 91568, 228408, 228351, 231831,
    191211, 60652, 37332, 46099, 71973, 147013, 128273, 36904, 146304, 219588, 112100, 86004,
    254025, 30317, 137337, 109596, 54885, 13801, 97206, 3725, 228985, 168486, 261550, 62252,
    229401, 103280, 230710, 237813, 80010, 135484, 21627, 175743, 256955, 147288, 112497, 76059,
    97615, 147306, 111972, 231015, 269361, 192898, 21646, 276784, 77771, 95381, 111987, 83886,
    175835, 190638, 199878, 139101, 175863, 287463, 125012, 290342, 256682, 208757, 205186,
    175934, 87544, 297925, 259409, 169904, 246541, 252812, 154239, 248936, 225802, 282956, 95679,
    286302, 106438, 274084, 256735, 296188, 211451, 135898, 197259, 276810, 245556, 259752,
    246694, 245259, 250439, 42825, 197786, 88535, 43003, 113062, 297950, 267212, 133821, 149083,
    256774, 16275, 250902, 7045, 195342, 136459, 67471, 268565, 166004, 215420, 277000, 67666,
    278613, 73903, 34729, 218420, 161448, 275288, 292329, 44537, 173260, 256236, 164957, 24768,
    234184, 297645, 259198, 103955, 219090, 215921, 297598, 127582, 247569, 287313, 183403,
    253367, 297959, 150410, 253199]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [35099, 204283, 69965, 20168, 94363, 20270, 123742, 20464, 20340, 76943, 231902, 27380, 91182,
    48397, 21570, 20551, 129823, 8893, 35891, 8504, 92983, 71001, 192617, 35263, 76106, 192712,
    189854, 20753, 25942, 59581, 130544, 151467, 231296, 204802, 30430, 12658, 147250, 61806,
    231876, 25806, 1052, 145386, 116326, 232067, 31720, 94592, 1302, 35647, 76007, 21551, 223609,
    11149, 216389, 77490, 206071, 129344, 119134, 49602, 86853, 10706, 116281, 222407, 120108,
    74961, 83560, 230885, 23343, 143628, 175638, 222432, 34214, 97232, 263780, 93671, 111855,
    86066, 61789, 283565, 297977, 194699, 233124, 225821, 133938, 277020, 212019, 253008, 227179,
    278981, 243835, 107291, 221495, 19719]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [35099, 81876, 204283, 69965, 20168, 123742, 94363, 20340, 20270, 76943, 91182, 48397, 85105,
    25738, 8504, 71001, 104418, 25806, 25942, 192712, 36592, 59581, 21411, 40413, 231876, 36569,
    1052, 21246, 232067, 76106, 76007, 26355, 48527, 143768, 223609, 26155, 29049, 156771, 10685,
    10706, 188435, 157883, 74961, 29307, 23343, 175638, 231296, 204840, 82024, 97232, 111855,
    124800, 203645, 228442, 147250, 156811, 61806, 97780, 237844, 297977, 194699, 225821, 278981,
    231167, 268248, 210983, 19719]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [81876, 25287, 49897, 94363, 20464, 58951, 123742, 236036, 35556, 217035, 51451, 28344, 150836,
    91182, 28501, 36551, 32256, 123712, 82197, 28387, 51736, 25732, 8768, 290290, 20614, 82888,
    20270, 95865, 138220, 35891, 27375, 74792, 25806, 82740, 33190, 52357, 40413, 263780, 278140,
    231876, 50890, 232067, 142677, 217215, 192712, 26355, 36485, 46243, 53189, 197086, 136303,
    173832, 156910, 41209, 259560, 95729, 189925, 38994, 10685, 188435, 120108, 157883, 29301,
    199790, 213140, 131497, 175638, 13152, 189238, 158013, 116615, 54943, 62299, 40953, 266759,
    147218, 12658, 50306, 224989, 181043, 237846, 273573, 139938, 94861, 248977, 18367, 189118]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [204283, 20168, 198014, 58951, 8163, 20270, 74592, 20464, 82197, 51792, 20340, 138005, 92983,
    217035, 28344, 35556, 76943, 28501, 240913, 35891, 21570, 49947, 48397, 192771, 174821, 8768,
    118552, 35263, 192617, 20753, 25942, 192712, 278140, 231876, 28404, 82740, 70908, 232067,
    31720, 75135, 40413, 130544, 53502, 23343, 235046, 213146, 131497, 189238, 228971, 129988,
    263780, 93671, 12658, 147250, 1052, 145386, 39572, 26327, 116324, 94592, 217215, 1302, 35647,
    26355, 52661, 258729, 151367, 223609, 217226, 216314, 136303, 173832, 144627, 156910, 224733,
    216389, 10125, 249401, 231467, 206071, 189918, 10685, 10706, 120108, 60662, 74961, 29301,
    83560, 199477, 53720, 13152, 62157, 116615, 203645, 147218, 86066, 246398, 252556, 229645,
    237121, 137566, 73549, 170297, 279621, 248977, 220360, 80333, 220776, 140782, 243835]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [81876, 25298, 28277, 27260, 49897, 27237, 35556, 47095, 81, 224030, 27318, 106, 213929, 118936,
    171, 79171, 51451, 47112, 59048, 70215, 20368, 283, 95800, 51799, 51787, 47603, 277975, 20224,
    203180, 39224, 31745, 217488, 228207, 81946, 20807, 207912, 25914, 76822, 157526, 145233,
    204108, 70185, 39271, 59345, 79616, 219224, 36353, 188276, 154513, 95902, 175174, 82888,
    70289, 59388, 229177, 8431, 8527, 45768, 79842, 20395, 75999, 48527, 9095, 198523, 21201,
    151133, 217679, 9953, 93368, 104166, 29124, 198723, 27711, 145558, 150952, 38792, 93427,
    52228, 74738, 779, 224215, 52164, 751, 9210, 33190, 118228, 198800, 96051, 203404, 48534,
    263678, 52302, 216251, 130480, 241867, 123801, 103089, 32910, 104593, 8998, 1192, 9128,
    131135, 1573, 75083, 116806, 9193, 45784, 79930, 207125, 198640, 50029, 110055, 39549, 1168,
    203491, 123777, 48586, 116145, 28589, 3261, 25694, 70941, 109992, 77408, 142532, 192736,
    257673, 22256, 175270, 191323, 76231, 61295, 297687, 184350, 95273, 22201, 165821, 243981,
    146042, 196392, 60993, 135402, 224533, 286546, 199212, 228351, 131434, 131445, 47370, 257689,
    199009, 137120, 285284, 110479, 53200, 2033, 248684, 213109, 242029, 230435, 2131, 257721,
    199153, 276503, 194250, 45844, 231007, 168998, 72666, 131593, 102788, 189949, 29068, 191215,
    47669, 224394, 36884, 26720, 219588, 23316, 230887, 138584, 266662, 30331, 158028, 2602,
    237721, 297985, 54947, 102107, 279511, 248704, 193340, 224739, 240440, 87015, 236789, 103422,
    55401, 217196, 169412, 32548, 63482, 47681, 193697, 172621, 183770, 199721, 138813, 242232,
    213623, 27726, 252764, 254051, 3386, 138325, 154959, 22426, 35711, 116494, 156771, 10685,
    53666, 129929, 100675, 29696, 72705, 117108, 184603, 112289, 204842, 82024, 199636, 34233,
    105106, 172537, 211387, 34257, 103261, 72764, 249386, 77553, 55118, 105129, 244028, 47782,
    55233, 13895, 179124, 225020, 78125, 203620, 124941, 168496, 13390, 129008, 61647, 199115,
    40808, 152337, 26882, 117330, 81072, 30531, 165550, 63424, 163971, 144546, 236623, 132064,
    175376, 248742, 120589, 46422, 40991, 23643, 266459, 80016, 80796, 168888, 11547, 152567,
    112578, 199370, 154195, 204204, 147331, 265283, 199741, 48709, 136273, 13668, 96910, 41800,
    34413, 155389, 158841, 129114, 248796, 62068, 199496, 214408, 169561, 256637, 62106, 199834,
    163466, 36979, 214347, 199653, 103373, 175505, 83206, 206374, 243921, 138709, 40792, 96637,
    206590, 50272, 193351, 175567, 138781, 46399, 82032, 225082, 100981, 77726, 136338, 30557,
    237559, 167261, 171921, 256954, 48310, 40381, 253838, 207738, 282855, 93534, 62881, 277929,
    246335, 118631, 95405, 216374, 179341, 4619, 158484, 138887, 27003, 230964, 261668, 297743,
    97780, 191516, 296973, 269444, 103624, 159029, 245159, 284637, 273509, 87608, 41854, 231030,
    98017, 231366, 82127, 30798, 84043, 169727, 242354, 143249, 159138, 176020, 169751, 144141,
    298015, 257830, 98150, 248911, 257866, 256559, 257875, 159482, 221896, 298020, 236257, 296983,
    190053, 290376, 164284, 164298, 284843, 257939, 225766, 159838, 15035, 284865, 109403, 154241,
    148353, 159874, 200669, 176485, 170017, 132953, 106438, 159993, 182642, 65946, 233194, 88030,
    106465, 254576, 106557, 125564, 172901, 66137, 15425, 298034, 298059, 272665, 160331, 170362,
    135541, 262071, 93974, 262125, 298072, 279618, 128526, 298083, 298106, 94858, 298125, 278375,
    278412, 246764, 181284, 56498, 180511, 298140, 144833, 43089, 6330, 298146, 212325]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [211463, 254706, 207048, 298162, 198242, 176993, 298187, 193034, 192158, 140228, 6746, 258101,
    258122, 298198, 215286, 280980, 24388, 43530, 298215, 148723, 166343, 264407, 126151, 180846,
    193128, 298237, 66959, 258176, 250656, 262199, 277768, 258201, 92058, 155709, 67061, 297122,
    189454, 113451, 292168, 223565, 140493, 286018, 246981, 171200, 255776, 243519, 18062, 178019,
    99046, 167740, 273671, 298245, 298262, 298272, 297651, 229061, 190341, 285732, 188068, 298295,
    231142, 171549, 185310, 296014, 162497, 24881, 216017, 178246, 78921, 99498, 58598, 45143,
    298306, 99566, 99569, 58641, 69216, 69246, 218957, 171587, 298326, 107212, 245387, 285003,
    25067, 178627, 178640, 258677, 251693, 222914, 249667, 298344, 247821, 227941, 258716, 234758,
    203011, 153882, 253212, 47023, 203067, 276292, 211072, 153950, 217445, 298360, 228846, 128213,
    184833, 100195, 298376, 35830]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [51542, 94138, 228148, 207105, 94363, 92355, 192617, 82205, 231877, 198005, 93279, 211140,
    85105, 48369, 328, 219204, 51630, 25465, 141194, 51756, 488, 51737, 32720, 245963, 185047,
    80413, 20715, 74792, 8790, 206989, 123712, 104156, 156684, 193436, 59363, 28525, 28554, 32433,
    26044, 253508, 25738, 123742, 76935, 20958, 77115, 32676, 51831, 157508, 8614, 192771, 214126,
    8530, 59169, 228225, 228252, 109883, 115981, 52550, 102665, 91338, 60076, 77008, 52249, 95177,
    60013, 25972, 32812, 20884, 203378, 104512, 196991, 91301, 70776, 116342, 173763, 21551, 1213,
    77158, 59892, 85551, 38896, 180807, 91568, 224143, 92536, 76106, 143755, 21386, 9106, 76957,
    282541, 39737, 131173, 46083, 188435, 36569, 145668, 138220, 121693, 82921, 26050, 71673,
    93405, 52938, 198683, 116075, 1626, 60154, 47732, 198867, 258752, 218702, 198885, 198897,
    4840, 100635, 192795, 146000, 27769, 144469, 22319, 54278, 10667, 224245, 155273, 185785,
    179258, 117126, 231300, 158080, 199072, 40680, 182203, 194309, 199283, 163699, 49037, 224937,
    11517, 62802, 194376, 174024, 116218, 110362, 108883, 21369, 93053, 52477, 70680, 49982,
    145543, 36592, 96042, 21155, 218180, 76969, 9367, 72402, 60907, 60560, 151896, 259296, 145761,
    104639, 53189, 30036, 239921, 53235, 29197, 180637, 203522, 61309, 129894, 154896, 197002,
    206740, 171996, 11737, 110425, 11234, 29049, 27833, 253478, 231831, 231328, 217288, 230922,
    96332, 230265, 26763, 23354, 54699, 62154, 117064, 3584, 184849, 136114, 230761, 186043,
    240831, 96479, 116646, 22582, 248374, 23533, 62381, 112417, 112447, 40953, 224917, 263229,
    120608, 82333, 96701, 169442, 146502, 112557, 169150, 29406, 152679, 23689, 56086, 269342,
    122054, 87548, 230307, 284331, 182454, 254451, 297851, 297621, 285277, 298399, 139723, 283649,
    292736, 251958, 284598, 203789, 250334, 245556, 229804, 283732, 133301, 6195, 248991, 298404,
    6486, 143322, 283773, 207059, 202281, 281264, 101873, 38390, 68863, 99216, 298421, 247569,
    119694, 227510, 150043, 255887, 190406, 150116, 69214, 297476, 247804, 19582, 69490, 228035,
    297672, 69854]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [35, 20119, 8111, 31673, 20168, 70260, 91147, 70011, 118187, 145148, 181816, 203158, 228866,
    118543, 212067, 8588, 35138, 48320, 611, 25966, 223825, 92328, 70157, 51843, 515, 39462,
    60105, 59821, 21220, 151049, 142677, 70787, 157600, 123842, 268084, 22618, 3021, 55686,
    224069, 154772, 247963, 70880, 39689, 25989, 224166, 10948, 29506, 11722, 146964, 109596,
    83648, 111516, 122463, 189811, 230497, 203590, 55318, 223074, 249186, 4080, 21646, 51078,
    119274, 123498, 98878, 298433, 226133, 170459, 18917, 58783, 228114, 190534, 19957]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [35, 20119, 8111, 31673, 20168, 25361, 203189, 166041, 91147, 70011, 28331, 118187, 203158,
    32867, 515, 74618, 217072, 95818, 52095, 185677, 20241, 153972, 51843, 8588, 142677, 223825,
    168773, 100597, 157600, 224166, 222628, 123842, 191175, 203590, 13362, 55686, 294, 236036,
    224069, 59821, 21220, 247963, 70787, 39689, 76754, 11722, 224369, 102067, 183712, 83648,
    248363, 143814, 122463, 189811, 230497, 22618, 55318, 249186, 13918, 123476, 119274, 249722,
    123498, 132461, 170152, 170459, 109735, 18917, 234487, 190534]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [20168, 25361, 203189, 166041, 32867, 107449, 50, 74585, 28331, 70011, 272314, 20261, 234889,
    70384, 25355, 39180, 515, 95160, 28387, 48320, 95818, 222628, 51843, 52095, 59821, 52860,
    223839, 77125, 33655, 123842, 20241, 294, 258, 236036, 91152, 27375, 247963, 154354, 157600,
    224166, 11722, 123179, 203590, 185814, 13362, 55686, 224069, 21220, 142677, 171943, 36485,
    76754, 120044, 60504, 191175, 29506, 124077, 110874, 108837, 219441, 175445, 183712, 83648,
    248363, 143814, 122463, 23467, 230497, 13918, 124793, 11577, 77803, 249722, 123498, 132461,
    169915, 231057, 170459, 264324, 18457, 212465, 150678, 190534]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [35, 20119, 70260, 272314, 48320, 203158, 275734, 228866, 92328, 240402, 258, 95818, 203200,
    145148, 51843, 21121, 77121, 59939, 294, 27375, 85279, 21220, 151049, 142677, 52860, 191175,
    29506, 203590, 224069, 142836, 247963, 70880, 244785, 48501, 31798, 39560, 36485, 224227,
    151844, 124077, 36761, 189289, 157663, 108837, 146964, 296894, 3603, 158076, 111516, 122463,
    230497, 77607, 13918, 51078, 259119, 132982, 226133, 42927, 191105, 221219, 298448, 271407,
    109735, 234487, 58783, 256003, 36116, 19957]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [51540, 94138, 228148, 207105, 8111, 25573, 166041, 136955, 20261, 25361, 85105, 203189, 32867,
    48369, 107449, 50, 51630, 28404, 211140, 28331, 488, 109833, 294, 198005, 51756, 245963,
    123712, 217072, 163141, 144392, 206989, 25465, 52095, 70384, 253508, 32433, 59322, 28525,
    28552, 8530, 156684, 51737, 224069, 104156, 77121, 76935, 236036, 77115, 59169, 515, 26044,
    25738, 110202, 180807, 228282, 9917, 74593, 95818, 203378, 228252, 205976, 20241, 32711,
    32676, 151169, 77158, 120044, 222628, 60063, 9473, 153972, 51843, 60013, 247963, 102665,
    91336, 157600, 1209, 49828, 52550, 93064, 196991, 52199, 396, 59821, 145668, 1052, 154787,
    70776, 71673, 223825, 25972, 76754, 1626, 185677, 224166, 60154, 207813, 59876, 240488, 27833,
    96514, 27375, 51831, 224141, 21220, 138220, 121693, 9219, 3095, 21369, 76106, 116342, 198683,
    143755, 52522, 100597, 47732, 145499, 59892, 206715, 22319, 11722, 11737, 110425, 146176,
    11234, 10628, 10667, 224369, 10707, 230922, 123179, 179258, 158080, 63811, 23467, 22582,
    193478, 230497, 203590, 185814, 194309, 199283, 13362, 124793, 112447, 245974, 36569, 116218,
    93053, 52477, 1317, 96042, 171943, 21386, 9162, 1692, 21551, 168773, 9106, 9367, 38896, 93550,
    192822, 198861, 72402, 258752, 60506, 131798, 1958, 218702, 82471, 151896, 191175, 104639,
    53189, 136303, 30036, 239921, 120370, 53235, 29197, 180637, 110874, 197002, 95641, 224442,
    51200, 241381, 54677, 230265, 13131, 175453, 102927, 221759, 183712, 83648, 48926, 230761,
    91626, 12166, 143814, 199072, 124389, 21953, 86949, 181032, 182203, 175537, 13918, 78166,
    112417, 158790, 40955, 12532, 224917, 246132, 120608, 266298, 76305, 158445, 82333, 224937,
    49054, 86082, 146502, 203440, 93252, 112610, 96756, 256291, 83320, 286285, 199762, 169150,
    231346, 23689, 55686, 122054, 225088, 285329, 93156, 132461, 284331, 169915, 284850, 170152,
    284598, 298472, 56189, 231057, 139997, 56437, 248977, 170459, 125792, 284644, 186862, 140098,
    202281, 281264, 90339, 227295, 18457, 162412, 284960, 190406, 234487, 258661, 212465, 228035,
    150678]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [20168, 20119, 94363, 70011, 93271, 185047, 92355, 91147, 118187, 192617, 74618, 219204, 8790,
    123742, 95160, 76957, 193436, 74792, 123842, 35199, 91182, 20715, 8588, 240479, 26050, 1429,
    91301, 95928, 231798, 198897, 146000, 163699, 20504, 109952, 47293, 228225, 218180, 60169,
    54278, 29049, 29633, 231328, 117126, 129365, 228990, 96479, 122463, 116646, 62381, 55318,
    249186, 4078, 107911, 104263, 123498, 230307, 109735, 284951, 119694, 255887, 247804]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20085, 20168, 58987, 92355, 118187, 32238, 47965, 123591, 74618, 219204, 59195, 92304, 116003,
    74792, 95160, 27452, 36627, 20504, 60169, 93075, 231798, 35199, 25824, 47293, 91301, 76957,
    228869, 22455, 20958, 277997, 193436, 77369, 29426, 1429, 21140, 70698, 50136, 141341, 249267,
    165828, 34051, 29633, 79989, 83828, 81162, 104263, 123498, 221802, 230307, 229897, 106652,
    216775, 285064, 78903, 284951, 241542, 255887, 153784]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20085, 154323, 70028, 185047, 47965, 27460, 36627, 59195, 181591, 123591, 272314, 28387, 74585,
    171847, 203202, 193436, 224082, 21196, 231798, 35199, 228869, 27452, 20715, 25824, 59940,
    93075, 28476, 8443, 77369, 93384, 39531, 29426, 21401, 50136, 85551, 141341, 152027, 29623,
    284813, 83828, 13645, 200719, 216775, 101873, 241542, 273486]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [20168, 94363, 185047, 25355, 123591, 47965, 59363, 28387, 219204, 258, 32728, 95160, 76957,
    82205, 74585, 193436, 74792, 21196, 20715, 25824, 77369, 21401, 231798, 34051, 117126, 20958,
    80413, 277997, 228225, 218180, 50136, 85551, 80435, 141341, 165828, 110511, 110912, 231328,
    129365, 86490, 2615, 92599, 119216, 116646, 62381, 112557, 123498, 221802, 298491, 230307,
    73340, 298503, 133397, 216775, 101873, 99216, 210593, 268976, 18529, 119694, 255887]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [20085, 51540, 94138, 207105, 39180, 35517, 70028, 91148, 107449, 20261, 74585, 234889, 272314,
    166041, 50, 231877, 48383, 28404, 32867, 185047, 123591, 294, 206989, 51756, 28552, 28387,
    92698, 52095, 203189, 109833, 25363, 224082, 8614, 32433, 196967, 59169, 95827, 77115, 25824,
    104152, 27375, 231798, 27460, 20715, 31691, 144392, 28476, 32676, 51843, 50136, 77125, 9473,
    236036, 77369, 39735, 228869, 48735, 47732, 207813, 60063, 74593, 32711, 396, 121693, 70698,
    157600, 224166, 145499, 21196, 181591, 124389, 154787, 145364, 70680, 59692, 82457, 52522,
    185677, 198748, 47254, 131349, 151896, 191175, 27833, 29623, 119038, 230265, 123179, 179258,
    11957, 104735, 23467, 96510, 203590, 13362, 158798, 174936, 91724, 172625, 96756, 13645, 5138,
    97757, 141696, 245974, 116218, 138220, 1317, 116785, 223839, 1351, 47344, 143755, 171943,
    9162, 1692, 45973, 25972, 100597, 204140, 76754, 9367, 207152, 154378, 258729, 141341, 3131,
    40393, 60504, 218702, 205950, 1986, 173500, 4790, 96355, 61271, 120370, 53235, 29197, 11722,
    152027, 110912, 10645, 108837, 241381, 10667, 219441, 253478, 289021, 224554, 36922, 62037,
    172038, 175453, 63811, 22582, 261662, 13918, 13931, 12528, 224917, 132103, 263229, 194376,
    102462, 249918, 182239, 286285, 199762, 169150, 174026, 4582, 146693, 203669, 56086, 122054,
    266815, 132461, 108669, 298514, 200485, 297757, 73340, 169915, 148306, 176470, 164411, 200719,
    249657, 285523, 202303, 216775, 101873, 68671, 292431, 289698, 127353, 243675, 249747, 104056,
    228035, 297672, 298536, 154318, 115709, 120266, 150678, 273486]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [32256, 25573, 51630, 8530, 94363, 48320, 74792, 123712, 25738, 76935, 488, 20644, 224068,
    156684, 258, 26044, 193436, 1209, 203378, 241928, 25355, 32728, 153972, 36569, 224141, 71673,
    173763, 59892, 11234, 46083, 230922, 230497, 54031, 124793, 85105, 60013, 93053, 9694, 244785,
    116342, 218180, 21551, 21411, 1626, 253534, 77158, 59876, 38896, 206715, 100635, 224442,
    51200, 231328, 29650, 199072, 87302, 175537, 163699, 4138, 112417, 112447, 40955, 104871,
    82333, 224937, 112557, 145930, 83320, 284331, 284598, 15854, 264324, 202281, 281264, 241544]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [25573, 32242, 154323, 115790, 51630, 36627, 144400, 8528, 76935, 47965, 245963, 32361, 32238,
    123712, 203200, 488, 59195, 26044, 193235, 27452, 156684, 59821, 60377, 1209, 21326, 59940,
    153972, 8443, 36569, 224141, 151048, 39531, 93053, 9694, 171847, 230922, 124793, 20644,
    277997, 93384, 116342, 168773, 21411, 1626, 253534, 77158, 40437, 218969, 199461, 271275,
    51200, 231831, 29650, 175537, 4138, 54084, 284813, 112431, 266298, 82333, 224937, 62789,
    185530, 256291, 83320, 79739, 23967, 284850, 73345, 284598, 201062, 202281, 281264, 239763,
    241544, 253816]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [25270, 25573, 115790, 45689, 144400, 154323, 8528, 8111, 32242, 47965, 48320, 32361, 32238,
    123712, 203200, 36637, 193235, 194221, 59187, 79837, 93384, 241928, 151048, 39531, 9664, 9694,
    244785, 120627, 171847, 21326, 107478, 228898, 84980, 488, 153972, 8443, 51944, 224141,
    184083, 21121, 21411, 253534, 26108, 151359, 11650, 198080, 271275, 29650, 12250, 266298,
    185530, 83320, 75000, 97967, 23967, 274593, 73345, 204224, 266966, 298557, 239763, 156144,
    253816, 100146]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [32256, 32242, 115790, 144400, 94363, 48320, 74792, 32361, 59187, 25355, 203200, 91152, 156684,
    193436, 32238, 74697, 20644, 8443, 26044, 203366, 1209, 203388, 21326, 36569, 151048, 102734,
    173763, 171847, 108797, 61548, 228898, 163699, 85105, 102375, 21347, 244785, 21121, 70777,
    102657, 91338, 39779, 118253, 218180, 120627, 26108, 49988, 100635, 91568, 29650, 185785,
    166564, 13152, 199072, 97317, 104871, 224937, 112557, 41536, 191844, 266966, 284598, 281264,
    273979, 103776, 239763, 291255, 298567, 253816, 100144]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [51540, 25355, 94363, 32256, 20261, 82205, 25806, 70028, 93279, 85105, 50, 48383, 32867, 28331,
    107449, 231877, 123712, 28387, 328, 294, 74585, 272314, 48320, 141194, 258, 28354, 236036,
    59169, 198529, 51630, 224068, 185047, 26044, 52095, 8790, 20715, 156684, 193436, 74792, 28552,
    32728, 25732, 224082, 21551, 1626, 91152, 91182, 51843, 52550, 21386, 39779, 77125, 20958,
    36569, 21347, 173763, 26338, 76754, 138169, 27375, 245974, 121693, 21121, 52860, 110184, 1209,
    224166, 77158, 38896, 157663, 185785, 51831, 396, 110362, 116056, 171943, 203366, 36485,
    145499, 136746, 198885, 207183, 259296, 4840, 228383, 91549, 46083, 155273, 219441, 166564,
    230922, 117064, 199283, 128460, 104871, 108883, 26050, 244785, 59771, 93405, 145543, 1153,
    92495, 93550, 207152, 151335, 175236, 4790, 60560, 191175, 100635, 163805, 141269, 53189,
    259549, 29506, 129894, 253478, 192838, 117126, 94249, 3772, 93491, 278132, 62299, 13305,
    124389, 96510, 97317, 203590, 194309, 163699, 112447, 12532, 49037, 82333, 194376, 91724,
    174026, 5138, 4754, 138210, 145364, 102657, 218180, 60504, 102042, 218702, 1986, 151829,
    237568, 146754, 197557, 136303, 144469, 124077, 151955, 29197, 85726, 61309, 171974, 171996,
    253983, 246250, 108837, 241381, 37300, 26230, 289021, 231328, 224554, 230908, 157883, 36939,
    62039, 123179, 214436, 169376, 37422, 165863, 188472, 158080, 12164, 158328, 87233, 92599,
    199072, 116646, 22582, 54031, 32965, 248374, 3998, 261662, 87302, 175537, 111637, 13918,
    13931, 78166, 249513, 263204, 263229, 120608, 224937, 71580, 111898, 232302, 292571, 146502,
    203649, 112557, 112620, 13645, 199762, 97713, 152679, 146695, 77803, 26295, 237827, 14194,
    248883, 64632, 169915, 297851, 233139, 176470, 164411, 203746, 176558, 144798, 203789, 125731,
    240722, 6195, 194924, 248977, 193619, 297074, 15643, 298404, 200975, 264324, 297796, 170532,
    67081, 297147, 223044, 203914, 126280, 121005, 281264, 289698, 106798, 68863, 127470, 247557,
    247569, 298580, 298600, 135228, 297672, 256021]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [94138, 228148, 207105, 35517, 20196, 25424, 192617, 35157, 25333, 25465, 211140, 219204, 70009,
    80413, 32433, 8530, 203200, 77115, 28525, 85194, 275734, 206989, 214126, 196915, 8614, 224143,
    228252, 95725, 196991, 228866, 92328, 76957, 60076, 59939, 92816, 32676, 104156, 151049,
    48501, 76106, 203378, 22319, 54278, 230265, 224917, 52477, 31798, 71673, 142677, 49982, 52844,
    52938, 218207, 143755, 9106, 180807, 60907, 145761, 30036, 36761, 53235, 180637, 110425,
    29049, 10667, 71964, 96332, 296894, 122597, 184849, 231300, 230761, 96479, 62328, 112417,
    124800, 253457, 41073, 169150, 203669, 56086, 249722, 122054, 259119, 297747, 209128, 109234,
    284598, 85064, 143322, 283773, 191105, 185263, 221219, 271407, 134893, 297484, 19392, 282524,
    256003]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [94138, 207105, 35517, 192617, 211140, 166041, 25363, 25465, 234889, 219204, 76935, 51756,
    95818, 163141, 32433, 8530, 80413, 109833, 206989, 123591, 92698, 203189, 31691, 28525, 77115,
    32275, 196991, 28404, 488, 8614, 50136, 203378, 59892, 120044, 222628, 214126, 32676, 104156,
    224143, 102734, 52477, 76106, 228225, 49982, 25972, 70981, 47732, 180807, 231798, 104639,
    53235, 11722, 119038, 2615, 54936, 224917, 25824, 154787, 92536, 93053, 71673, 116342, 39900,
    143755, 52522, 1692, 9106, 76969, 141341, 151896, 30036, 26471, 54278, 120370, 110511, 110912,
    11234, 36922, 96332, 230265, 179258, 231300, 183712, 230761, 248363, 96479, 23467, 185814,
    112417, 158790, 62802, 41073, 169150, 4582, 203669, 56086, 122054, 159212, 216938, 132461,
    284331, 297757, 284598, 170459, 6486, 191105, 68671, 298612, 282524, 150678, 108554]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [94138, 20196, 35517, 32242, 91148, 79306, 25363, 234889, 203150, 203200, 51756, 32433, 115790,
    31691, 77115, 50136, 123591, 92698, 203189, 196967, 206989, 51958, 222628, 95725, 32676, 8614,
    26108, 59846, 28476, 104152, 77369, 70981, 203388, 120044, 181591, 53598, 230265, 20644,
    25824, 102375, 48735, 102734, 49983, 52522, 45973, 52777, 85416, 230413, 198748, 180807,
    59939, 269350, 53235, 231808, 119038, 169351, 2615, 141696, 154787, 48501, 84864, 82457, 1692,
    120627, 240203, 151896, 30036, 110511, 180639, 241253, 93441, 10667, 29650, 31846, 172038,
    32030, 13152, 188452, 122597, 116615, 63192, 30403, 229005, 23467, 62328, 158798, 263700,
    132103, 158127, 124800, 298634, 62802, 145930, 169150, 203669, 56086, 122054, 266815, 246419,
    216938, 132461, 297757, 172801, 284598, 170195, 85064, 42979, 43014, 202303, 68671, 298612,
    286354, 298649]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [228148, 35517, 20196, 32242, 25363, 35157, 28316, 211140, 31691, 234889, 79306, 203200, 244570,
    102375, 196967, 196915, 28525, 261501, 123591, 109883, 32275, 206989, 50136, 107485, 219204,
    183675, 95725, 20644, 104156, 151049, 48735, 142677, 49983, 236551, 9795, 92816, 203645,
    214127, 84864, 59939, 26155, 54278, 173918, 145930, 1391, 9664, 9246, 92536, 31798, 71673,
    52844, 52522, 9162, 240203, 246220, 32935, 180639, 241253, 206740, 204755, 146982, 29650,
    146273, 96332, 31846, 172038, 32030, 13152, 169351, 122597, 116615, 3725, 229005, 163926,
    111539, 62328, 80996, 111618, 158790, 158127, 124800, 147218, 253459, 245470, 79750, 203669,
    141696, 132461, 109234, 109269, 251958, 284598, 170195, 6089, 42825, 180713, 85064, 42927,
    194938, 33400, 137639, 143322, 88645, 272014, 140450, 173085, 292181, 17955, 202303, 68671,
    298612, 298649]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [81876, 51542, 25355, 94363, 50, 32242, 81, 74697, 224030, 27318, 154538, 25363, 123591, 115790,
    35517, 75909, 32867, 70215, 91148, 70028, 107449, 82205, 234887, 20238, 203170, 236036, 48320,
    25503, 294, 203200, 20261, 74585, 79306, 91182, 79666, 20644, 104152, 81950, 29086, 20715,
    102562, 136216, 190759, 20395, 272314, 92698, 52095, 198579, 185055, 154513, 245962, 79616,
    25927, 48438, 196967, 224082, 290290, 245974, 9210, 118253, 95273, 29124, 38929, 74746,
    222628, 95725, 52164, 85416, 173686, 9664, 49983, 228317, 77369, 1391, 203366, 203388, 136746,
    9913, 52261, 47254, 231286, 203333, 173763, 9717, 145499, 216251, 211919, 138233, 52357,
    52410, 3095, 75083, 145558, 26108, 198748, 168750, 1259, 59771, 25694, 1351, 104593, 102734,
    21121, 27707, 77125, 246012, 52672, 48735, 60026, 244785, 1464, 245984, 52377, 92495, 1363,
    39909, 100635, 141344, 151934, 85810, 173918, 194242, 53598, 241346, 119812, 224554, 109992,
    1548, 26066, 1317, 96036, 8998, 39549, 1168, 77396, 246220, 204970, 10850, 198830, 229485,
    191305, 223906, 33645, 129894, 123945, 241253, 102790, 191246, 119038, 29650, 1153, 26338,
    116056, 8990, 71225, 84864, 39558, 59581, 171943, 120627, 143614, 142877, 60738, 239935,
    158197, 222220, 207353, 93441, 30162, 61548, 131580, 87202, 131585, 108837, 253478, 276306,
    228898, 36939, 62037, 166727, 290727, 289054, 124332, 184603, 82024, 55037, 101804, 93491,
    253550, 124389, 49626, 12324, 138699, 246278, 263204, 132103, 151703, 109497, 136277, 74998,
    97713, 79750, 5138, 269342, 1529, 84926, 77408, 243981, 180639, 171996, 53661, 278077, 172305,
    131441, 191215, 219568, 31846, 96929, 172038, 26762, 123179, 34135, 80675, 172495, 55905,
    97111, 179092, 214436, 180289, 2615, 240171, 246111, 93695, 199653, 212557, 122456, 13307,
    111539, 48154, 48938, 117265, 158798, 155316, 47681, 14005, 96674, 80016, 194376, 231504,
    246016, 253838, 124826, 86772, 11577, 246335, 12827, 95389, 41536, 13645, 146693, 141696,
    11647, 246377, 32030, 104735, 199551, 229582, 54791, 124293, 41302, 216367, 41692, 12164,
    92599, 12250, 36231, 225012, 146357, 102993, 203620, 103408, 152258, 249437, 135480, 246156,
    152565, 154184, 199721, 112539, 124553, 105385, 199741, 192896, 63595, 108072, 224989, 12865,
    179333, 37852, 37865, 142329, 218608, 296935, 298660, 225165, 214621, 186190, 298675, 125109,
    23785, 175910, 200032, 97967, 253587, 82102, 166830, 41861, 218577, 94277, 231028, 175993,
    169747, 246419, 269501, 172719, 205247, 64632, 246437, 248177, 186363, 298690, 64946, 197129,
    298715, 256087, 254402, 200508, 169915, 246540, 148306, 291981, 223219, 246589, 191865,
    164405, 159874, 143292, 268611, 258848, 42585, 274625, 266966, 15330, 34605, 200841, 289266,
    222244, 15515, 289959, 246662, 130057, 170362, 246694, 245259, 125731, 139891, 246719, 297065,
    6089, 246730, 180713, 298734, 298745, 248977, 42979, 43014, 246746, 56473, 246764, 194938,
    298763, 15643, 137639, 239959, 43225, 207546, 207029, 133468, 33089, 56691, 15820, 43386,
    239973, 140211, 246825, 24341, 15881, 88668, 265336, 201310, 140450, 140479, 220610, 203912,
    201386, 285576, 274162, 177331, 164698, 244487, 247027, 298771, 278535, 256799, 288859,
    144900, 126478, 94962, 281017, 298788, 202303, 31409, 98971, 119660, 171252, 101903, 68671,
    90408, 247452, 290612, 202379, 290625, 18206, 289698, 270635, 18326, 202457, 174625, 298804,
    92214, 262819, 127437, 190343, 298612, 298816, 211748, 58517, 173374, 162414, 127582]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [247571, 103975, 90614, 247606, 192457, 157393, 99447, 239781, 50677, 290229, 221257, 35392,
    35419, 247679, 247686, 271412, 221316, 106982, 216789, 275589, 255918, 18979, 245387, 45344,
    298833, 247727, 19426, 247738, 104056, 227848, 247804, 247821, 127936, 107272, 298851, 91002,
    247830, 247850, 285018, 153882, 69627, 289803, 298878, 298888, 297672, 163029, 154318, 107420,
    298908, 100146, 184833, 100195, 203109]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [27260, 28277, 49897, 35157, 47095, 20196, 48383, 118936, 28331, 35556, 32256, 328, 197992,
    93279, 31691, 28387, 141194, 168021, 45735, 59169, 102375, 51451, 25612, 277975, 214127,
    82786, 241815, 70200, 51843, 47195, 91152, 20958, 198529, 217488, 79842, 193436, 36485,
    104166, 59423, 74792, 52522, 218182, 9398, 76788, 230413, 154603, 150952, 59939, 52860,
    110184, 165786, 76921, 276354, 261501, 51799, 51787, 33190, 39779, 116806, 45784, 184459,
    27375, 396, 28552, 217679, 138210, 203491, 50136, 157663, 145364, 118228, 9095, 165716,
    192744, 259549, 135860, 26720, 11882, 13152, 3762, 237737, 207147, 12532, 203645, 241984,
    21347, 48501, 93368, 151802, 207152, 252114, 143045, 237568, 143779, 4790, 141269, 2033,
    248684, 2084, 38946, 54311, 91549, 152136, 10169, 151575, 184342, 29068, 146273, 100591,
    54715, 124907, 75461, 30331, 116615, 2602, 204842, 278132, 62299, 193340, 144119, 224661,
    248160, 179124, 111618, 78186, 152281, 82323, 104902, 199370, 91724, 213623, 147360, 174026,
    203669, 214240, 26058, 102657, 240203, 60504, 173500, 191175, 285284, 136303, 146042, 241381,
    204755, 199212, 219443, 199790, 54757, 62154, 245443, 169351, 117064, 122597, 100859, 169376,
    3725, 103225, 63192, 55016, 279511, 53924, 276534, 248821, 141590, 55207, 105179, 97317,
    203590, 32965, 111052, 179286, 204884, 13386, 248742, 263229, 158127, 124800, 104871, 147218,
    193697, 138829, 154195, 147331, 282855, 62861, 56060, 41800, 138887, 26295, 108093, 245159,
    273509, 87608, 248883, 190650, 248911, 286594, 248007, 246473, 176402, 225766, 109234, 98765,
    109403, 298926, 109269, 170017, 250220, 233194, 133108, 172891, 267042, 160331, 66396, 262125,
    42825, 94858, 42841, 85064, 298125, 278375, 298929, 298946, 193619, 6330, 298970, 211463,
    198242, 6640, 15859, 297796, 250656, 250878, 149053, 251381, 82386, 17974, 58133, 119957,
    234332, 249104, 183156, 297822, 68863, 58420, 127476, 127512, 248492, 298981, 248201, 298306,
    99566, 298567, 156175, 104070, 171700, 299006, 298649, 228846, 298376]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [25287, 25270, 25806, 28316, 185, 106, 28354, 171, 231876, 198495, 58951, 59048, 92337, 20788,
    85105, 8527, 213929, 36374, 157526, 236913, 229236, 181591, 166487, 156684, 229177, 39656,
    107485, 592, 151133, 9246, 40046, 185785, 8431, 51958, 59388, 96246, 9953, 183675, 76754,
    277678, 248774, 207183, 286546, 199153, 197089, 157883, 96332, 54947, 249386, 55118, 299010,
    175174, 145543, 1192, 21386, 204619, 1626, 123777, 82984, 236551, 228383, 146754, 234920,
    10350, 206740, 95729, 104581, 94643, 246250, 155273, 231328, 219588, 117126, 248352, 34233,
    224739, 101814, 204869, 111637, 128460, 105332, 120589, 158136, 207738, 179358, 88016, 225841,
    6436, 193034, 103745, 161971, 299030, 185310, 251567, 167114]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [32238, 106, 25806, 79171, 231877, 175, 45689, 95800, 8527, 59187, 59099, 28476, 85105, 59048,
    27474, 20807, 51989, 59345, 151133, 45973, 181879, 224215, 71041, 180807, 93427, 213929,
    157526, 32361, 39271, 59846, 115978, 271067, 120044, 277678, 196991, 32690, 8431, 25824,
    156684, 229177, 151048, 40046, 185785, 144400, 96246, 9246, 9953, 70777, 20985, 223839, 28589,
    204140, 21326, 131137, 248774, 50221, 120513, 157883, 72066, 237723, 86587, 78166, 249513,
    23643, 31745, 228207, 175174, 51958, 145543, 75069, 1192, 1692, 27734, 76754, 123777, 70584,
    218702, 40453, 60560, 208130, 146754, 29197, 286546, 198080, 108623, 199009, 95500, 123122,
    199488, 100801, 22537, 103149, 230761, 112289, 54947, 34233, 87233, 55042, 55118, 101814,
    219690, 169412, 120589, 172621, 112557, 242232, 204204, 265283, 207738, 13609, 4638, 122054,
    269072, 299054, 159482, 299063, 108146, 299074, 191844, 172801, 203746, 299098, 193034, 67061,
    140493, 273979, 239763, 69216, 204058, 223498, 253816, 273486]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [40, 20085, 32238, 25470, 185, 106, 25270, 231876, 171, 28476, 33451, 28345, 36374, 32361,
    59099, 228207, 20807, 115978, 249181, 21326, 107485, 70967, 131034, 100313, 228869, 145147,
    144400, 36420, 151048, 9197, 236551, 131137, 1748, 110669, 32690, 51958, 229177, 96246, 45973,
    204140, 70584, 124151, 198987, 72598, 11722, 206746, 180286, 197089, 199008, 100801, 245122,
    219690, 4129, 249515, 104944, 3006, 4638, 63718, 299054, 175882, 108146, 132895, 191918,
    299114, 58178, 24857, 69216]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [40, 207114, 32238, 228154, 25270, 20450, 185, 28316, 231876, 58951, 36382, 92337, 222335,
    35142, 52064, 45689, 156686, 144400, 59099, 198495, 115978, 249181, 183675, 229236, 166487,
    39656, 100441, 163217, 21326, 107485, 96332, 32690, 51958, 151048, 145386, 9246, 75069, 52869,
    82984, 131034, 124151, 78057, 299010, 50890, 896, 52570, 207183, 179007, 228383, 234920,
    10350, 206740, 199152, 197089, 157883, 185394, 131497, 13146, 72076, 104758, 248352, 219690,
    4033, 111637, 4638, 299135, 225841, 191918, 161971, 299030, 262948, 44977, 24857]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [20085, 27260, 28277, 49897, 32238, 106, 48383, 35556, 283, 47603, 36637, 171, 28387, 45689,
    28476, 277975, 109833, 31691, 51756, 228207, 95792, 59187, 59048, 26020, 59099, 51451, 59334,
    236913, 25914, 51843, 8443, 47194, 59423, 144400, 217488, 79842, 51799, 115978, 229177, 51787,
    20807, 175174, 51958, 28552, 271067, 9473, 32690, 25824, 27375, 751, 32361, 396, 45973, 50136,
    28589, 150952, 263678, 277678, 151133, 217677, 48555, 59692, 70698, 52522, 27734, 151782,
    71041, 21196, 21326, 228869, 151048, 138210, 154787, 93368, 223839, 204140, 52302, 21333,
    213346, 110055, 70777, 131110, 1692, 76754, 9197, 207152, 218702, 21729, 4790, 189738, 208130,
    163805, 260763, 118302, 271522, 10169, 219441, 60662, 261534, 13050, 95490, 199488, 158515,
    13152, 75461, 75473, 55207, 13918, 78166, 130000, 169412, 219516, 193697, 249918, 204204,
    174026, 50890, 96246, 145364, 118228, 20985, 47344, 1192, 145452, 82457, 203491, 131135,
    116814, 116145, 31973, 154378, 3131, 60504, 124005, 248684, 199461, 175270, 61295, 198987,
    11722, 198080, 54399, 276503, 154959, 29633, 184350, 199009, 23316, 194096, 95241, 123122,
    111366, 100801, 22537, 299146, 91608, 86004, 72705, 83611, 214347, 157991, 62162, 105129,
    193340, 22582, 96510, 224661, 248821, 219690, 179124, 175505, 96547, 263229, 131985, 203649,
    265283, 207738, 207018, 111231, 292833, 56060, 41800, 4638, 122054, 269072, 291437, 141726,
    87482, 266815, 92635, 273509, 65010, 152868, 190053, 200485, 73340, 299074, 225766, 299165,
    191844, 200633, 176470, 179538, 298926, 203733, 170017, 289239, 259350, 207219, 170088,
    249657, 137579, 186699, 119297, 299114, 299169, 15857, 153198, 263284, 187208, 67061, 126365,
    82386, 58126, 273979, 196763, 292431, 249100, 197868, 99046, 239763, 68798, 180018, 183289,
    90646, 24857, 291255, 99566, 69216, 69251, 298567, 165333, 183403, 204058, 190442, 190448,
    196262, 299006, 253816, 258813, 228846, 273486]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [94138, 25470, 79171, 47095, 39180, 203150, 33451, 231877, 102375, 32256, 213929, 118936, 8563,
    31745, 39271, 8285, 82268, 224215, 203189, 77115, 91152, 51944, 48527, 131043, 276354, 85105,
    32711, 33190, 39531, 21347, 28746, 123777, 45784, 157663, 50221, 20958, 9128, 39779, 151896,
    213484, 137308, 157909, 146201, 199212, 224462, 144119, 97317, 168496, 78186, 248742, 120589,
    23643, 112557, 199370, 172625, 213623, 147331, 199759, 118642, 138887, 54226, 214240, 248007,
    225404, 254576, 160331, 198242, 193034, 273933, 298557, 103776, 299199, 157483]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [94138, 8111, 25573, 79171, 25470, 25270, 47095, 203150, 118936, 193235, 118604, 39271, 32433,
    8285, 109356, 203189, 77115, 82268, 36551, 231427, 194221, 123712, 32711, 51944, 33190, 59876,
    52777, 45784, 171847, 241928, 180286, 50221, 104930, 93384, 39531, 9128, 25972, 96051, 28746,
    60735, 151896, 104639, 72598, 146201, 30198, 10628, 124629, 163518, 197089, 29357, 199257,
    168496, 204886, 174936, 23643, 112506, 213623, 97650, 199759, 12966, 214240, 222238, 266902,
    204224, 132945, 299213, 160331, 198242, 298557, 103776, 299199, 156144, 171587, 150281,
    275688, 298536]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [94138, 8111, 25573, 79171, 25470, 25270, 33451, 28345, 8563, 616, 8285, 118604, 45735, 231427,
    203189, 36551, 92793, 36420, 194221, 214127, 91152, 32711, 77115, 118187, 188997, 145147,
    39676, 28746, 171847, 131034, 51944, 39531, 80266, 9129, 52777, 39814, 276354, 173777, 4835,
    10313, 155199, 22358, 241928, 50221, 30198, 104930, 82268, 21347, 118223, 76109, 59721,
    143755, 70953, 40453, 102776, 151896, 104639, 72598, 157663, 124629, 163518, 197089, 85979,
    235047, 29357, 144119, 97317, 138673, 4113, 204886, 78186, 154126, 174936, 199370, 254098,
    199759, 12966, 222238, 225404, 98274, 176402, 266902, 200524, 204224, 299213, 226009, 160331,
    186708, 171230, 103778, 299199, 206945, 273338, 150281, 275688, 19739, 118088]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [40, 20196, 8111, 25270, 25470, 118936, 28345, 197992, 33451, 32256, 36374, 77115, 45735,
    154603, 145147, 36420, 118604, 51944, 131034, 214127, 91152, 82268, 33190, 39779, 36485,
    155199, 248247, 29357, 105179, 77578, 92793, 93384, 59830, 9129, 70953, 45784, 173500, 1748,
    10313, 72598, 157663, 146201, 197089, 100591, 86448, 144119, 97317, 204886, 78186, 3006,
    12966, 248007, 198242, 280941, 251381, 103776, 249104, 299199]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [40, 20085, 49897, 27260, 28277, 8111, 32238, 185, 198454, 25270, 25470, 36637, 27291, 109835,
    287, 28476, 36374, 95792, 45735, 214127, 33451, 20807, 51944, 77115, 45689, 91152, 144400,
    31691, 79842, 8766, 616, 28554, 8443, 115978, 229177, 51799, 27371, 51958, 21326, 74792,
    92793, 32361, 9197, 241865, 21196, 145147, 39814, 154603, 131034, 32690, 51756, 48555, 145364,
    52522, 151782, 95994, 228869, 52277, 21333, 39676, 1130, 9129, 9136, 1692, 85625, 52777,
    168153, 93384, 80264, 249181, 118223, 9065, 59721, 45973, 204140, 76754, 21429, 896, 156499,
    21743, 4835, 40044, 155199, 157663, 189925, 146220, 199496, 158515, 157991, 29357, 144119,
    55207, 77578, 4113, 76070, 199759, 50890, 96246, 59830, 70880, 75069, 52730, 207720, 70698,
    131135, 131110, 27734, 50136, 28870, 116814, 70967, 100313, 31973, 3131, 151256, 26185,
    198991, 11722, 198080, 38970, 180286, 147513, 10169, 172024, 54561, 124629, 197089, 248697,
    100591, 217307, 116524, 100801, 86004, 245122, 214347, 75461, 105129, 207147, 40639, 40271,
    97317, 50233, 138673, 204886, 78186, 3006, 12966, 102192, 64034, 297743, 272405, 299219,
    290362, 175882, 73186, 248005, 152868, 65044, 214962, 125489, 226009, 200886, 194970, 203844,
    226294, 209565, 106607, 171230, 31453, 299199, 206945, 24857, 291255, 24897, 192468, 69216,
    299006, 299236, 253816, 157483, 19983, 258813]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [35157, 20450, 20196, 35556, 32256, 222167, 48383, 248212, 197992, 36485, 107485, 51787, 248247,
    13152, 138638, 105179, 217488, 228207, 396, 33190, 138210, 154787, 26058, 48527, 45786,
    136303, 171974, 110669, 104997, 13146, 182118, 75473, 193340, 224661, 41800, 103593, 137579,
    299114, 251381, 68798, 223901, 228846]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [171, 192610, 25573, 35556, 59154, 222169, 248220, 8285, 48369, 175174, 32711, 118187, 223825,
    28589, 51786, 47194, 224179, 183685, 235047, 13152, 138638, 217488, 228207, 100269, 21220,
    171974, 22358, 38984, 276503, 241928, 30198, 163518, 60662, 261534, 13050, 290512, 75473,
    193340, 224661, 175664, 175863, 160331, 299114, 15857, 68798, 228022, 228846]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [20450, 28834, 20196, 47967, 212068, 32256, 123615, 222169, 8285, 48369, 59154, 248212, 25579,
    223825, 51786, 32711, 21220, 70650, 235047, 138638, 217488, 47194, 100269, 198698, 120361,
    38897, 207152, 61322, 22358, 110669, 38984, 241928, 163518, 108857, 290512, 13146, 75473,
    175664, 207472, 130065, 299114, 273671, 223901]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [25257, 58951, 35157, 20450, 20196, 35556, 32256, 59006, 47967, 82810, 212068, 48369, 222169,
    192646, 59154, 36485, 100441, 107485, 70650, 248243, 105179, 199438, 45786, 236551, 206992,
    171974, 110669, 30198, 40577, 241422, 13146, 13152, 138638, 5121, 105537, 103593, 200374,
    223901]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [40, 27260, 228154, 35157, 58951, 25270, 198454, 20196, 25470, 20450, 231876, 185, 168021,
    27291, 35556, 31691, 192646, 85088, 33451, 45689, 8315, 36382, 82786, 141175, 32256, 214127,
    45735, 92337, 59099, 28480, 70097, 328, 70200, 396, 144400, 222167, 79842, 47195, 51989,
    91152, 52064, 21326, 156686, 74792, 21333, 33190, 154630, 131034, 180807, 145147, 80264,
    36485, 115978, 28552, 100441, 236551, 216870, 100313, 107485, 70650, 32690, 249181, 198633,
    27560, 144176, 9197, 25880, 896, 52570, 248247, 51818, 39676, 39572, 71063, 47409, 9065, 9129,
    9136, 151782, 54311, 157663, 29294, 152136, 146273, 13152, 207147, 203669, 9310, 121690,
    21362, 48501, 75069, 70967, 110184, 45786, 144469, 206992, 11722, 95729, 110669, 40577,
    199008, 11882, 217307, 13146, 3625, 169376, 199593, 78057, 86587, 299010, 141590, 111560,
    158599, 105179, 77578, 78186, 152281, 104944, 207206, 56060, 4638, 21347, 50890, 59830, 70880,
    20985, 207720, 207152, 60506, 141269, 285284, 26185, 52965, 237517, 110887, 171974, 206746,
    199152, 91549, 38970, 40094, 85667, 198836, 110859, 241381, 151575, 29068, 241422, 197089,
    100591, 13203, 122597, 199232, 3603, 53800, 87218, 3762, 278132, 144117, 55207, 97317, 32973,
    131911, 204869, 194418, 263693, 204884, 111974, 116702, 147360, 111987, 111231, 199766, 14017,
    3006, 64034, 290362, 175882, 103593, 248007, 108146, 93175, 191918, 229688, 220289, 85064,
    278375, 125915, 15675, 230568, 203844, 6640, 32650, 250922, 288452, 251381, 215852, 102514,
    202432, 299248, 297822, 262948, 171548, 248492, 99402, 24857, 248201, 192468, 181459, 19851,
    51420, 58899]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [69875, 207114, 47095, 230855, 277655, 198495, 48383, 141194, 198429, 204119, 35142, 154328,
    110143, 51799, 52860, 60006, 183679, 38919, 192744, 135860, 184459, 199438, 118936, 198529,
    203491, 3237, 138279, 207185, 146042, 247977, 30253, 117033, 184563, 204842, 279511, 62861,
    41800, 250220, 112949, 251545, 171563, 127606, 298649]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [20085, 28277, 49897, 207114, 32238, 8111, 154328, 48383, 8766, 217488, 20807, 77115, 48555,
    59844, 51799, 141194, 32361, 229177, 116814, 118936, 204140, 228869, 168153, 21743, 247977,
    248160, 51787, 51756, 51958, 145364, 76921, 52277, 192744, 2033, 135860, 118302, 180286,
    10169, 100801, 245122, 214347, 193340, 276534, 62861, 41800, 158484, 132895, 50447, 244148,
    31453, 118088]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [20085, 49897, 32238, 230855, 154328, 59201, 82810, 8766, 51756, 59006, 198429, 229177, 151126,
    204119, 59844, 224056, 51799, 212068, 48555, 80232, 1130, 116814, 77042, 168153, 70042,
    203260, 183679, 28582, 204140, 21743, 192744, 63902, 199438, 47151, 48050, 70698, 120645,
    32373, 52277, 230356, 53355, 180286, 10169, 82289, 71506, 100801, 48640, 214450, 77629,
    175664, 5121, 200092, 132895, 287793, 289340, 56733, 106607, 294112, 241566, 299236, 50731]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [69875, 20085, 20098, 207114, 230855, 35134, 277655, 70112, 35911, 141194, 35142, 154328,
    288622, 204119, 212068, 118936, 151126, 205887, 183679, 38919, 168153, 199438, 130963, 1130,
    92536, 118167, 52277, 135860, 100526, 53705, 32046, 62861, 292833, 41800, 250220, 106607,
    298649]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [69875, 40, 47950, 58951, 35556, 85088, 35507, 231876, 118936, 25786, 74566, 228163, 20224,
    74589, 51810, 168021, 141214, 39228, 198529, 79666, 92337, 51736, 141194, 198495, 287, 25507,
    214127, 74593, 32728, 82740, 258, 38859, 51723, 20464, 27375, 45768, 104156, 26309, 36382,
    189805, 39500, 70225, 79630, 129124, 104418, 74792, 129585, 245086, 95865, 8768, 163196,
    224098, 48350, 222628, 95725, 191004, 943, 154656, 29126, 198723, 21333, 59830, 47409, 218653,
    33613, 85551, 110143, 249766, 145435, 36696, 52377, 192712, 118167, 38919, 70880, 76113,
    145364, 1548, 183675, 9197, 1391, 218182, 110184, 59788, 102625, 245984, 8990, 204619, 145386,
    38769, 9246, 71072, 96036, 8998, 27707, 52860, 131110, 94510, 33290, 144176, 145941, 207152,
    249781, 46243, 156499, 83419, 96347, 100500, 136303, 207187, 234920, 11026, 222220, 54311,
    253678, 83532, 122445, 119812, 237606, 38994, 27850, 197089, 217996, 146273, 96332, 199790,
    130434, 13146, 116615, 13801, 35713, 199593, 54961, 186043, 248352, 261550, 163909, 72111,
    138933, 40812, 105276, 96637, 138982, 193359, 151635, 249792, 2860, 119931, 207425, 188499,
    77724, 105316, 218246, 151367, 167170, 26442, 138498, 198885, 207183, 246220, 185724, 138279,
    228383, 26471, 144469, 146042, 22334, 158511, 95729, 172245, 53022, 249401, 235730, 11158,
    135975, 54495, 110757, 163819, 146871, 182102, 120464, 120498, 198836, 119799, 247984, 10641,
    204755, 189340, 85923, 257693, 146964, 146260, 217286, 230908, 36904, 60662, 100591, 219568,
    213558, 199547, 36158, 131497, 13152, 13195, 117087, 199232, 199580, 213684, 86490, 3725,
    75526, 2635, 3799, 249875, 95655, 37479, 40297, 204910, 62562, 287198, 278109, 213740, 179155,
    120769, 37650, 216922, 111974, 116702, 192898, 147360, 71620, 4640, 79750, 27003, 240203,
    248772, 169209, 1703, 142532, 173500, 168918, 85726, 146790, 61397, 216389, 174874, 47650,
    206526, 296849, 75389, 189918, 10530, 217276, 11257, 199228, 151575, 10685, 29301, 26720,
    199477, 180289, 54943, 102419, 103280, 97367, 239491, 249820, 32537, 232491, 165550, 218140,
    141644, 184096, 152434, 249926, 123253, 12516, 95389, 111987, 197240, 13637, 14017, 174024,
    62939, 79739, 224702, 3185, 151158, 179007, 77899, 22256, 53262, 92574, 86193, 154896, 203541,
    71826, 213120, 199190, 229279, 23103, 39941, 228347, 23239, 54677, 4874, 212557, 207206,
    199762, 292833, 152638, 29970, 112673, 118642, 87361, 3006, 139101, 64034, 225090, 142340,
    296935, 175863, 285329, 64220, 199900, 141731, 239540, 299272, 230307, 284637, 253597, 230542,
    237147, 166830, 179358, 223722, 249987, 169699, 188545, 246427, 94780, 200192, 105881, 190650,
    132646, 145045, 299284, 42166, 65130, 299305, 5583, 214896, 299313, 5620, 218841, 299342,
    216566, 268861, 98486, 291463, 299358, 240648, 250128, 166961, 225694, 65824, 250220, 78452,
    78467, 42585, 286302, 225841, 248948, 207248, 217597, 191988, 292004, 125569, 231059, 112774,
    223002, 299368, 215075, 267026, 170362, 93974, 246694, 250399, 246719, 242805, 42720, 253611,
    42825, 42841, 250458, 295787, 248977, 42956, 125792, 269790, 297950, 144833, 250537, 258126,
    299387, 280969, 177138, 148553, 275815, 51512, 205503, 207562, 220430, 187080, 6809, 203896,
    298215, 24466, 166343, 250611, 195128, 292752, 292064, 299396, 299421, 6977, 250892, 160800,
    250902, 250922, 140542, 149095, 267329, 144006, 113618, 143399, 113634, 113678, 160926,
    252679, 126485, 56917, 218399, 177412, 135626, 16486, 299431, 135928, 187314, 251020]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [189476, 281563, 183932, 231786, 166025, 251167, 170963, 67810, 80333, 249372, 57159, 299447,
    226804, 79520, 57310, 299462, 220776, 211560, 16917, 260103, 299485, 252984, 130219, 121909,
    201755, 153436, 195649, 205663, 177571, 149349, 114552, 251205, 241222, 290466, 205703, 68154,
    251216, 251237, 190958, 130861, 279863, 128717, 259022, 238939, 251381, 202281, 252062,
    192381, 31409, 215842, 58133, 218437, 299495, 18048, 299506, 183108, 251400, 106703, 103824,
    252189, 18255, 188016, 99145, 31464, 18326, 299524, 99171, 267774, 251461, 106782, 299030,
    297822, 299547, 179998, 259198, 299556, 188068, 99254, 127476, 297598, 181421, 18669, 299582,
    251545, 185310, 103975, 287313, 251567, 299598, 299614, 49298, 251577, 127773, 216090, 79565,
    276466, 227629, 121334, 210759, 299620, 19093, 239180, 45219, 19200, 273298, 221435, 251589,
    213876, 255920, 299636, 251642, 135119, 178511, 167970, 299655, 107133, 19347, 287266, 47567,
    19378, 45503, 192563, 298649, 163040, 239894, 292554, 251859, 217445, 47061, 58899, 228850]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [51540, 39160, 207114, 47097, 35142, 59024, 35157, 28316, 35134, 20196, 82205, 51792, 25333,
    70326, 109883, 145148, 95120, 203200, 32755, 8319, 92332, 163138, 141175, 51843, 371, 36504,
    59388, 229177, 183633, 82886, 240073, 198583, 115824, 33451, 157509, 70112, 20958, 198550,
    74626, 28344, 230877, 116036, 33984, 28925, 107485, 47250, 28404, 59801, 9824, 228866, 8653,
    214152, 136583, 74766, 52844, 9398, 1192, 145451, 204119, 52410, 48501, 218207, 35891, 151082,
    253525, 129603, 211918, 35192, 111328, 151049, 100406, 217679, 92536, 70908, 60112, 217215,
    27570, 85440, 211205, 36645, 76949, 896, 11882, 166725, 214406, 13090, 194283, 213146, 182114,
    276730, 237117, 189238, 105042, 48902, 104758, 263780, 4460, 54206, 35263, 1157, 39560, 39689,
    198861, 131277, 199151, 40413, 216314, 151918, 196392, 207092, 54327, 231467, 40190, 258776,
    219611, 143628, 124907, 157976, 137337, 158013, 271291, 258872, 71567, 252713, 228985, 232145,
    93495, 119900, 72325, 74998, 50306, 4561, 175835, 64011, 50890, 155084, 39572, 244785, 91303,
    39899, 145551, 141242, 39779, 118253, 76969, 1626, 91206, 167160, 60487, 60504, 71263, 87191,
    237568, 144594, 77913, 248684, 259549, 110578, 172202, 75280, 22318, 151955, 297687, 123454,
    3318, 110623, 171996, 72612, 129952, 50950, 94636, 54413, 122314, 53502, 136313, 61426,
    189983, 203580, 243949, 40150, 40200, 261512, 146155, 146172, 146882, 287176, 116473, 260769,
    152138, 189925, 119021, 11234, 253993, 55760, 231831, 46099, 45910, 22492, 71973, 53674,
    112100, 86306, 251909, 53720, 228971, 30317, 54885, 117095, 97168, 48864, 97206, 2614, 96479,
    30376, 62252, 229005, 208234, 13623, 118631, 77771, 197622, 190638, 180305, 208406, 249297,
    252556, 237827, 64105, 231734, 141757, 105542, 141790, 252144, 299668, 278269, 98108, 81279,
    81295, 292743, 106469, 251958, 268679, 299690, 218329, 245259, 226127, 139938, 299099, 94861,
    220315, 85064, 262151, 197786, 252160, 43003, 197958, 267212, 238524, 252917, 267402, 170778,
    255068, 183880, 218403, 177451, 185365, 277000, 238713, 287345, 136171, 299705, 82708, 119439,
    287019, 253103, 103771, 115083, 38449, 115614, 253212, 153912]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [49897, 25257, 228148, 75783, 240037, 20121, 20188, 8163, 73, 25465, 211151, 213927, 165446,
    92983, 70009, 80403, 20168, 365, 171792, 115800, 118527, 28501, 85272, 110202, 217035, 76708,
    198698, 145129, 332, 31745, 21659, 25942, 52356, 9523, 31798, 218543, 1777, 124077, 144627,
    286532, 156910, 29225, 37223, 254025, 129988, 117126, 3772, 236594, 249386, 93671, 3875,
    12854, 72353, 153046, 170297, 67561]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [49897, 228148, 240037, 70028, 94363, 51630, 73, 51451, 32242, 32256, 31745, 70009, 365, 20586,
    231925, 145129, 185596, 91156, 171792, 33190, 25355, 47114, 396, 219588, 254025, 332, 70215,
    109992, 26066, 217125, 261086, 251901, 54839, 30331, 48320, 52357, 47312, 9523, 247963, 31798,
    118228, 27683, 36485, 252114, 29183, 53189, 144627, 286532, 135860, 85799, 236565, 41209,
    266280, 40474, 91549, 259560, 30084, 117126, 94249, 3772, 249386, 212631, 72353, 30691,
    142962, 5784, 197259, 299719, 137710, 73903]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [81876, 20188, 25270, 8163, 70028, 94363, 224056, 230855, 20389, 396, 25355, 47114, 216870,
    213927, 277655, 50, 75, 82786, 32242, 91152, 33190, 47312, 49983, 94592, 8975, 35280, 204970,
    144627, 219588, 206568, 9210, 60006, 52357, 109992, 59573, 95273, 120627, 53189, 2066, 131193,
    229485, 155170, 206992, 41209, 116855, 40474, 91549, 29294, 11225, 87202, 276306, 214436,
    116585, 3772, 29832, 138669, 55037, 117162, 237730, 131858, 29947, 246186, 122049, 214240,
    30691, 164126, 268805, 248883, 143888, 233194, 299732, 212357]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [81876, 75783, 25257, 20188, 8163, 32305, 52134, 20389, 165446, 230855, 211151, 224056, 277655,
    231286, 185596, 20407, 73, 213927, 82786, 85272, 110202, 144431, 32242, 31745, 150900, 91156,
    47312, 206342, 116324, 145612, 8975, 95273, 145500, 221592, 144627, 156910, 116585, 141680,
    70042, 20246, 118947, 52356, 198698, 9523, 1412, 224119, 59573, 21681, 2066, 83484, 229485,
    173832, 286532, 206992, 41209, 116855, 53385, 71942, 92863, 222439, 29832, 236594, 55037,
    117162, 131858, 71636, 11616, 214240, 215004, 170297, 299719, 99162, 28258, 47048]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [51540, 81876, 49897, 25270, 27260, 47097, 28316, 70028, 35142, 25355, 35157, 32242, 20196,
    94363, 109883, 107449, 35134, 32256, 154538, 81, 70200, 91182, 95120, 82205, 328, 236036,
    82786, 51843, 396, 203200, 20958, 48320, 91152, 50, 229177, 52064, 25927, 25313, 107485,
    33190, 9398, 95185, 26108, 74766, 79842, 9210, 203491, 95273, 21347, 52357, 52410, 59581,
    203366, 151049, 116056, 218207, 1192, 36645, 120627, 253525, 36815, 278021, 172383, 32044,
    237117, 214436, 258872, 29832, 13305, 217679, 48501, 25694, 60126, 49983, 145543, 173763,
    1153, 26066, 39560, 39779, 36485, 93550, 216291, 131277, 53189, 259549, 259560, 152138,
    241950, 253993, 110859, 191215, 11882, 86306, 194283, 62106, 124907, 182114, 75461, 104758,
    124373, 97713, 56065, 77803, 11647, 26295, 59771, 109992, 1464, 171943, 77125, 1626, 151802,
    252114, 237568, 40413, 198921, 285284, 2033, 248684, 158197, 151426, 77098, 204662, 135860,
    206992, 206740, 29294, 87202, 155273, 47671, 254005, 224554, 219588, 166725, 172038, 116524,
    143628, 158244, 117064, 122597, 41302, 48864, 3772, 55016, 232145, 278132, 41129, 72331,
    74998, 197622, 179341, 138887, 37865, 30691, 105542, 268805, 259089, 41854, 225329, 91826,
    248883, 91840, 93183, 233194, 292878, 15330, 225945, 248965, 186758, 299744, 220315, 85064,
    278375, 298946, 193619, 43089, 161971, 119957, 187999, 234339, 289712, 299771, 298295, 127582,
    297449, 210653, 247569, 294431, 135253, 297672, 100144, 228846, 100195, 298376, 297565]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [207114, 228148, 59024, 123712, 163138, 47114, 28344, 70326, 28525, 52134, 230877, 174821,
    92332, 70112, 145148, 82888, 47250, 294, 20586, 51451, 59388, 228866, 204119, 25333, 213929,
    76949, 76969, 217125, 896, 211918, 35192, 34073, 214408, 169561, 276730, 117126, 54206, 9523,
    22154, 52844, 21257, 27570, 77913, 30162, 189925, 119021, 47477, 47370, 231336, 157883,
    184563, 213372, 93491, 4460, 34392, 180305, 237827, 141790, 251958, 299690, 205400, 139911,
    226127, 262151, 197786, 298747, 43003, 259272, 223804, 297904, 167873, 253823]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [228148, 25806, 123591, 28277, 123712, 47114, 25363, 85105, 70326, 70215, 47250, 294, 20395,
    51451, 59388, 248220, 273750, 224030, 213929, 138210, 9664, 168364, 211918, 61548, 96929,
    169561, 117126, 9953, 70941, 21257, 84864, 1168, 27570, 52522, 118253, 76949, 145499, 168750,
    136746, 39909, 165716, 124013, 4790, 286546, 199153, 104581, 194242, 119021, 102790, 47362,
    231336, 157883, 184459, 91452, 31846, 30331, 71567, 204840, 92599, 249386, 93491, 237737,
    62299, 163926, 62861, 86772, 296914, 237827, 218608, 258848, 200737, 246630, 133108, 194742,
    205400, 66388, 279618, 298747, 42979, 202303, 299780, 299248, 298612, 212987, 248492, 58816]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [39160, 207114, 228148, 91148, 123591, 213929, 25363, 49926, 141175, 115790, 8315, 230877,
    224030, 20389, 204119, 198738, 76921, 294, 50890, 9664, 207720, 896, 124151, 31846, 96929,
    104593, 249181, 26338, 84864, 52730, 92495, 70953, 118253, 9136, 52869, 168750, 131034,
    136740, 154089, 95641, 11223, 48837, 62017, 191246, 204840, 93495, 29947, 62861, 86772, 55529,
    218608, 258848, 251960, 246630, 205400, 66279, 262125, 226127, 298745, 42979, 43014, 299732,
    202289, 98975, 299780, 234850, 184833]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [39160, 207114, 59024, 123591, 230855, 70326, 163138, 213929, 183633, 49926, 8319, 371, 230877,
    115790, 145148, 198550, 47250, 70112, 28344, 20389, 27570, 60141, 204119, 60006, 35891, 52730,
    207720, 896, 211918, 35192, 276730, 54206, 224056, 50890, 92536, 39899, 1351, 70953, 118253,
    52869, 190620, 131401, 77913, 154089, 151918, 11225, 40577, 219611, 71567, 91632, 55037,
    29947, 180305, 122049, 237827, 164126, 251951, 139390, 251960, 200737, 218329, 24248, 139911,
    226127, 299099, 262151, 42979, 299732, 299807, 183496]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [51542, 81876, 39160, 207114, 27260, 25270, 70028, 91148, 35142, 32690, 123591, 154530, 230855,
    32242, 35134, 81, 82205, 20196, 51652, 25355, 35157, 20389, 396, 70200, 49926, 32256, 224056,
    141175, 70097, 8319, 94363, 203200, 45689, 35911, 115790, 25927, 288622, 75909, 328, 277655,
    230877, 82786, 196896, 216870, 107485, 33190, 60141, 47254, 50, 91152, 9210, 95273, 144431,
    131034, 74766, 70650, 70112, 80264, 253525, 204119, 216255, 198738, 50890, 52410, 35891,
    85385, 120627, 77125, 896, 136740, 230356, 248247, 100406, 21347, 213346, 21362, 48501,
    173763, 217215, 59581, 1464, 171943, 52730, 207720, 203366, 118253, 36485, 52869, 204970,
    155144, 3237, 154093, 221695, 158172, 208033, 214272, 29294, 11882, 96929, 182118, 116569,
    179092, 258872, 29832, 179341, 64011, 54206, 37865, 122049, 104593, 60006, 9664, 92536, 59771,
    49983, 39558, 70953, 168750, 173725, 190620, 138519, 76178, 198921, 107605, 191171, 208130,
    10879, 100635, 141269, 128333, 116821, 53189, 151934, 259549, 229485, 158197, 77098, 204660,
    206992, 206740, 93441, 171996, 23130, 241950, 87202, 48837, 54581, 62017, 29660, 147521,
    276306, 146292, 53705, 80665, 229582, 158244, 157976, 181529, 105042, 184563, 100859, 41302,
    87218, 3625, 252713, 3818, 138669, 93495, 29947, 41129, 246186, 55529, 74998, 197622, 12865,
    180305, 4638, 56065, 146693, 199438, 30691, 218608, 299822, 299826, 251951, 175945, 225329,
    139390, 299847, 93175, 299135, 233194, 226127, 85064, 278375, 42979, 299732, 261422, 117690,
    144900, 202289, 262791, 211690, 211701, 135253, 163029]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [20098, 107449, 25313, 213927, 59024, 109883, 70326, 47097, 168390, 183633, 48320, 28344, 9398,
    32044, 371, 151049, 205887, 27570, 1192, 36645, 237117, 116585, 104758, 20188, 95120, 20958,
    60126, 145543, 116167, 10806, 237568, 77913, 11225, 152138, 276730, 158013, 29780, 3772,
    91632, 72325, 252144, 299099]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [228154, 107449, 25313, 236036, 203170, 47097, 28316, 48320, 25363, 109883, 77369, 79306,
    211919, 32044, 294, 151049, 60126, 154630, 31846, 124907, 62861, 52357, 249181, 1192, 9136,
    75083, 135860, 95641, 104653, 191246, 290727, 237117, 97111, 78057, 104758, 72331, 56060,
    138887, 186190, 258848, 191918, 225945, 298745, 43014, 193619, 238481, 298771, 17974, 154318,
    234850, 100146]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [8140, 228154, 20098, 107449, 198454, 203170, 145147, 258820, 77369, 20369, 212068, 25363,
    48320, 192646, 59099, 151126, 205887, 9129, 211919, 154630, 168157, 31846, 32046, 20188,
    52357, 249181, 1130, 75083, 52277, 218746, 223906, 168165, 104653, 100526, 10228, 216406,
    217307, 290727, 56060, 191918, 298771, 106607, 234273]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [20098, 198454, 211151, 59024, 20369, 109883, 168390, 47097, 123845, 258820, 178987, 77367,
    92390, 9129, 212068, 20188, 192646, 25662, 151126, 205887, 91317, 1192, 32046, 116585, 104758,
    72325, 70042, 28480, 33451, 95120, 375, 206342, 1130, 60126, 145543, 36645, 145500, 116167,
    185084, 218746, 77913, 152138, 10228, 191253, 216406, 276730, 124661, 158013, 208509, 29780,
    91632, 137580, 299099]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [81876, 39160, 20098, 207114, 75783, 8163, 20188, 47097, 32242, 35157, 206559, 45716, 184416,
    204292, 80365, 70028, 70042, 35142, 35134, 211151, 115790, 8319, 59024, 230855, 82205, 51652,
    396, 224056, 20389, 32256, 163138, 59490, 70326, 20369, 100273, 33451, 109883, 79837, 28344,
    375, 181803, 50, 27318, 723, 196896, 141175, 20781, 51792, 213927, 109795, 168390, 332, 82786,
    230877, 277655, 95120, 25662, 288622, 48501, 95273, 145500, 207984, 107485, 47254, 49549,
    85440, 60141, 76867, 116113, 79959, 81950, 205887, 151082, 36645, 203405, 144431, 131028,
    74766, 91156, 206342, 21362, 21681, 8975, 211918, 118686, 208033, 70112, 47312, 224119, 70953,
    168750, 116167, 116855, 35266, 144561, 54206, 92390, 151049, 100406, 60006, 52356, 27560,
    1253, 27679, 166508, 60126, 213641, 1464, 27570, 35891, 85385, 52730, 896, 35280, 80842,
    154089, 116817, 2066, 158196, 41209, 29294, 45910, 116916, 147013, 111328, 124661, 271291,
    258872, 48902, 54922, 104758, 138669, 117162, 131718, 204919, 269067, 213702, 136844, 105309,
    111178, 199755, 72325, 287537, 64011, 60026, 155084, 71063, 22154, 145612, 151143, 163275,
    75998, 49983, 39899, 145543, 217215, 71088, 1157, 59573, 1192, 145451, 156450, 71725, 10806,
    109558, 145990, 216312, 77913, 224420, 40008, 50033, 53189, 259549, 26183, 229485, 155170,
    77074, 77098, 206992, 54329, 85810, 138305, 206740, 152138, 91568, 212591, 37332, 22492,
    82000, 142702, 194283, 182114, 276730, 158244, 157976, 116585, 158013, 71567, 97168, 216367,
    91632, 55037, 199115, 193847, 40828, 206653, 129400, 236971, 163971, 165873, 180978, 299869,
    208309, 22026, 199341, 81134, 29947, 55504, 41129, 77771, 179208, 55529, 197622, 180305,
    49126, 13701, 11616, 146693, 199438, 242354, 139390, 264066, 98433, 291948, 209085, 287227,
    139702, 251960, 160126, 218329, 226127, 42717, 299099, 252160, 42979, 125810, 117559, 254782,
    166327, 201231, 144900, 189652, 299807, 211690, 299879, 213462, 202869, 181497, 216841,
    202896, 217919, 135224, 247923]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [51542, 25257, 75, 145148, 32305, 20246, 85272, 207125, 20196, 217068, 59801, 25333, 185596,
    150900, 31745, 51889, 20958, 116324, 35192, 144627, 156910, 29832, 141680, 198698, 39745,
    52844, 131277, 156975, 191253, 104735, 54885, 232145, 62252, 74998, 146561, 252144, 299668,
    81295, 56381, 262151, 197786, 115083, 38449, 153912, 47048]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [51542, 25270, 145148, 203200, 20246, 207125, 20196, 217068, 74626, 80264, 207720, 20958, 25927,
    35192, 29832, 25355, 9210, 52844, 228317, 131277, 198921, 75280, 171996, 54593, 147521,
    191253, 189238, 54885, 48864, 252713, 232145, 62252, 74998, 146561, 252144, 299668, 81295,
    143888, 233194, 24248, 56377, 85064, 262151, 197786, 299902, 18088, 38449, 47048]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [51542, 27260, 25270, 32662, 81, 32690, 20246, 85272, 45689, 95167, 25927, 80264, 74525, 20196,
    91148, 213346, 171939, 207720, 29832, 141680, 9210, 151126, 198921, 141269, 147521, 156975,
    191253, 29780, 74998, 63605, 214937, 233194, 85064, 28140]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [25257, 25270, 189166, 102335, 32690, 20246, 150900, 85272, 207125, 217068, 95167, 31827, 70559,
    271499, 80264, 228317, 156702, 144627, 74525, 39745, 116324, 207720, 76889, 75280, 156910,
    123638, 156975, 191253, 55042, 141680, 51889, 198698, 52801, 47715, 59765, 94592, 82462,
    45957, 21552, 288955, 131277, 198921, 54561, 147521, 232145, 257745, 4216, 50273, 50300,
    102141, 146648, 208638, 218586, 81295, 252563, 143922, 101871, 197784, 292033, 192294, 262791,
    47048, 157483]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (1,0,3) (0,-1,0) (1,0,1) R02.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (1,0,3) (0,-1,0) (1,0,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo3.R02.NegY

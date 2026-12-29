/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R07Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R07.NegX
/-- Packed bitset 0 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask0 : Nat := sunMask% [
  "g127/e7455865f1f0e54fff37f5002d51f0f5414627f3f025411825f309afcf8fadc9e0fd410465ff3f25c",
  "10affeba025c3fcffcdc025e111a7413fffffffcf44f44ff5f00f60fa1f6ff40ff0f0ff4ff5fff1f88fc8f",
  "99ff3f00f4fff8fe8f2ff41f4ffffff8f40fbfffbf0afc8f4ff46f00f66f58f60g128/e744c261f00fe9f8",
  "f231600aa9d8f6fdf4c635f0f331f11f61f3022f4f0f21f807f9f11731ff3f21c04afbeba221c006f54f42",
  "a1f00323501g127/e7444069f0f17351f2f1600069d0fff36665f1f1ff61411d61f2006f4f0f715910f941",
  "44f1ff2f6f404afbeba069c004ff4f4065e205e3601g128/7676afbfbaaf363fafbeba3ff73f2f3f366fff",
  "3f2f3633af3f322ffef2ff3fb36ff6f66f3ff2ff3632afbebaff3ebaffffff6f7676ffbebbfffffffe776e",
  "8f9f2840940fffffff41d5ff0f140c667fff10140b911f3900f4fbf014bc0f9ff9421ffff01408afbfba26",
  "3e2a4fd4fc0f1608f8bfc9fffffffc7ffc8c9ffc6f36ff251ef40097ff1f57f55f5fff8016f5801ff400f6",
  "f4f016f42f96f4731ff7f016f4afbefe021ff44fd6f6889efc1036f5fffffffe7766ffffff26372f27372f",
  "66b72f6f3726663f6f667763af3f2266f7f6f637a22fb732ff3ff6f637a2ffffff263f22ffffff36ff2236",
  "3f23fffffffefefc8c9faa889c8fa9bf8aa89d8f9ffcfcfaffaf989c89889fa8fffffff89c8fafbefaca9f",
  "fbffffffafbeba8e9c88cfdccc989e88d8bc89fffffffc7454069f1fffffffa116f040951f8f9c9c401f1f",
  "ffffff821f30ffffffff14901f9511fabffaffffffafbfbf021c114f56540f1610103455fffffffcf444f4",
  "5fc454544fffffff54d54fff5644555f4f545445ffffff5cf4f4ffffffdfd555565ff6f45445fffefe565c",
  "445f544454ff445f7f4dfffffffdffdf151f1f77777f31175f11953f1f15ff517f1f1115ff9f1f3f11fdff",
  "f1159ffff51f571ffff1155fffbfbf131d1f5f555f191f1f11359ffffffffd744f143f0f10350f3136ff50",
  "b5ff1f3f0f703f0f14360f903f2f10f4ffff348f1fb49f52fffff574cfffffff9abe8f5f744f343f0f98bf",
  "cffffffffc74c5fd9f9919948fb1168054d5cf1f1f87d89f8fffffff90fff05cf4f4ffffff3f94f05e1ff2",
  "f014f4bfffba121e825f54c45456c498bc89g12/273ff2c45ffff1f6f0889dff0f14f4409fff0014f1c21f",
  "f100f4f0f014f08f94faca9ffaf014f0afbeff021ef14f54f40116f1f0b4f1fffffffc744c265f48ffffff",
  "2377aa30d50fafdc8c645f0f205429a27f2afffffff0f4883fd599eedffef0550ceffeffafde896ff54f20",
  "5708347409ffffffff7c444f5f544fd46feffecc4ff5cf4ff4465f5f4f6f7e67cf7f746ff4f4ff54d44fd4",
  "544f5ff6fff444fffefe6f5c46efdffc5f7654dffccdfffffffdf555f59f1151951f73b73311959f1f9515",
  "77bf3f5dd55f919ffb11f5f1f3b7b3ffffff5b9ff3f19d11bfbfbb179df1fff7f7359f1ff9bdf1fffffffc",
  "744c045f4000f52f215650a8dd8g13/0ff40188ff2000f4f0f054f02ff632535ff3f45c00affefa9a5c01f",
  "fffff04562010fc01g10/55ffffff46df5ff7df4cc6df4f4fdf44f6df4f4fdf45cedf7447fff4f6dfcf5fd",
  "f5457dff7f6df44effffe46ff544fdf4666ff6756ff55fffffffc7c540f5f1000141fa99e98089d1f0f141",
  "4501f1f2f36f3ff1f3000f4fff014b02fb7324f1ff2f01cf0afbeba821c18cf545f137719g14/775504ff0",
  "0223e2f23f68010f70f0f1f0d401f0fffffff801f2f00f6f0ffffff0f9f10423ff2f81600affefacedeccc",
  "fdfcc445644103601ffffffff74444f3f000fb40fffb6080fbf0f6f36264f3f0f0f3401ffffff0ff4ffff3",
  "c80ffffffcfbffaff34f4afbeba0f3e004f74440f3600ff3f21g12/86ff00f1959ff59600009d0f0f940c5",
  "1df9ff0944f849f2200f4fff8b48f0f941f629ff3f09400afbebf0e9c044fd4440496009cbc8bg12/041f0",
  "00f142fffffff10950f6f1404401f2f40140f823f2011f5f1f03ff00f94504f1ff2fbf733ffbfbb035c606",
  "f7f6600160098bc89fffffffc746c4f5f6f00f42fa99ea800952g13/223623813f6800f4f0f014a04fd474",
  "62fff2f01420effefe029c6fff5464445e6598bca9"]

/-- Packed bitset 1 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask1 : Nat := sunMask% [
  "g127/e7455065f1f0254fff35f1002d51f0f5414627f3f025411825f308afcf8fadc980fd410425ff3f254",
  "10affeba025c1fcffcdc025611127411fffffffcf44f44ff4f00f40f21f6ff00ff0f0ff4ff5fff1f88fc8f",
  "91ff3f00f4fff0f48f0ff41f4ffffff0f40fbfffbf02fc0f4ff44f00f60f10f40g128/e7444261f00fa9f8",
  "f231600aa9d8f6f5f44621f0f331f11f21f2022f4f0f21f803f9f11731ff3f21400afbeba221c006f54f42",
  "21f00323401g127/e7444061f0f17151f2f160006950fff36265f1f1ff61401861f2006f4f0f715910f941",
  "04f1ff2f6f400afbeba061c004ff4f4061600163401g128/7676afbfba2f363fafbeba2ff73f2f3f366fff",
  "3f2f3633af3f322ff6f2ff3fb36ff6f66f3ff2ff3632afbebaff3e32ffffff6f7676bfbebbfffffffe766e",
  "0f1f0800140fffffff0095ff0f140c667fff001409911f3900f4f9f014980f9ff9421ffff01408afbfba22",
  "3e2a4f54fc0f1608f8bf89fffffffc7ff48c9ffc0f16ff2116f40097ff1f17f54f1fff0016f5801ff400f6",
  "f4f016f40f96f4531ff7f016f4afbefe021ff44f56f4889efc1036f5fffffffe7766ffffff26372f27372f",
  "26b72f2f3726663f2f263723af3f2266f7f6f637a22fb732ff3ff2f63722ffffff263f22ffffff263f2236",
  "3723fffffffcfcfc8c9f88889c8fa99f88889d8f8ffcfceaffaf889c89889fa8fffffff89c8fafbefaca9f",
  "fbffffffafbeba8a9c88cfdccc889e8898bc89fffffffc7454041f1fffffff2116f000951f8f9c9c401f1f",
  "ffffff801f30ffffffff14901f9511fa9ffaffffffafbebf021c114f54540f1610103411fffffffc7444f4",
  "5f4454544fffffff54d54fff5444545f4f545445ffffff54f4f4ffffff5fd555565ff6f45445fffefe565c",
  "445f544454ff445f7f45fffffffdffdf151f1f77777f31171f11951f1f15ff511f1f1115ff9f1f3f11f5ff",
  "f1159ffff51f531ffff1151fffbfbf131d1f5f555f111f1f11351ffffffffc744f143f0f10340f3136ff10",
  "b5ff1f3f0f503f0f10340f903f2f10f4ffff348f1fb41f52fffff4744fffffff9abc8f5f744f103f0f98bf",
  "8ffffffffc74c5fd9f9910148f31168054d5cf1f1f85d89f8fffffff90fff054f4f4ffffff1f94f0521ff2",
  "f014f0bffeba121c805f54c45456c498bc89g12/263ff2445ffff1f6f0889dff0f14f4401fff0014f1801f",
  "f100f4f0f014f00f94f0ca9ffaf014f0afbeff021cf14f54f40016f1f034f1fffffffc744c245f08ffffff",
  "23762a20d50fafdc8c605f0f205409a27f2afffffff0f4883fd519eedffef05408effeffafdc896ff44f20",
  "5608307409ffffffff74444f5f444f544fefdecc4fd54f4ff4444f5f4f6f7667cf5f744ff4f4ff54d44fd4",
  "544f5ff6fff444effefe4f5c44cfdffc4f5654dffccdfffffffdf555f59f1111951f33b73311951f1f9515",
  "73bf3f55d55f919ff111f5f1f3b7b3ffffff539ff3f19511bfbfbb139df1fff7f7119f1ff1b5f1fffffffc",
  "7444045f0000540f21560088dd8g13/0ff40180ff2000f4f0f054f02ff632535ff3f05400affefa025c01f",
  "fffff005600107401g10/55ffffff46df4ff7df4446df4f4fdf44f6df4f4fdf45c6df7446fff4f6dfcf4fd",
  "f5457dff7f6df44effffe46ff544fdf4466ff6756ff55fffffffc74540f1f1000141fa99e9800951f0f141",
  "4401f1f2f36f3ff1f3000f4fff014902fb6324f1ff2f014f0afbeba021c104f545f111711g13/d775504ff",
  "0022362f21f60000f70f0f1f05401f0fffffff801f2f00f6f0ffffff0f9f10421ff2f01600affebacedecc",
  "cfdfcc445644103601ffffffff74440f3f000f340fff36000fbf0f2f36264f3f0f0f3401ffffff0ff4ffff",
  "3480ffffffcfbffaff34f0afbeba0f3c004f74440f3600ff3f01g12/04ff00f1951ff1960000950f0f9404",
  "519f1ff0940f809f2000f4fff0948f0f941f429ff3f09400afbebf029c004fd44400960098bc89g12/041f",
  "000f140fffffff00950f0f1404401f0f00140f801f2011f5f1f01ff00f94104f1ff2f3f733bfbfbb021c00",
  "6f7f6600160098bc89fffffffc74644f5f6f00f42fa99ea800952g13/223623801f2000f4f0f014a04fd47",
  "462fff2f01420effefe021c2fff546444566598bca9"]

/-- Packed bitset 2 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask2 : Nat := sunMask% [
  "g132/efffffeg17/efffffffffbfffffbbg11/bg11/bfffffbg11/bffffbfeg15/bbg12/eeffffc9ff8fe9",
  "ffffdcff9fefffffffffbfd9ff9ffdfffffaffffffffafffffffdg18/bffbg17/ag145/efffeffeg14/aff",
  "bbfbffefffffefffffbffbfffbg17/bffffbffbfeg155/dfffdfefffdfdfff9g11/9fffff9g17/9g23/bff",
  "fffbg13/dfffdg139/efbfbfffbfffffffbfefffbfffffbfffbffbfffffbffffffffbfbg21/bfbbffbfbbg",
  "16/bbg19/a9f8ffffffffdffffffff9ffffffff99f9ffbfff9fffffbf9bfbfff9ff9fa9g11/bfbffffffff",
  "fdffdg30/efffffefffffddfffffffffdfffffffdfffdecfffdfefffffdfffffffffdg24/eg11/dffffdg2",
  "2/bfffbg13/bfffbg14/bg14/bffbffbg38/bg25/dfffffefffffffffdffffffddffddfdfffdfffffffddf",
  "dg75/9g11/dfbdffbfbg21/9fbfff9ff9fffffbg14/bfbg35/effeffeffffffffeg29/eg17/eg38/eg26/b",
  "dfdfdfffbfffdfffffffdffbdg27/dg21/bg37/dfbf9fffffffdg13/bf9fdfbf9g15/bf9fffbg23/bfbg13",
  "/dg257/eeg10/ebg12/dfddffffdfffdffffbfffbfffffffeffffffdff9fedg20/bffffdg12/9g138/d99f",
  "bfffffffddffffffffbfffffbffffffff9fffff9g16/db9g17/bg55/bg17/99fffffff9fffbg11/bdbdffb",
  "g11/bfbffbg13/dfff99g18/dfdfffffffcfdfffffffdfdfffdg10/efffdfffffffeffcfffdg31/dffffff",
  "fdfffddg20/bfffefffdfffffbfefffffffbf9g12/bffffffffbfffffbffbffbg13/bbffffbfefffdg33/b",
  "fbffbffdffdff9fffffbfffdg10/9fffffdg12/bfffdbg24/dfdg29/efcfffcg13/efffbfffbf8fdfbf9dg",
  "14/bfafffffffdfbg13/bfffbfbfeffffdg10/bg26/ddfffddffffefdffdffdfffffffffecfffffdg12/df",
  "ffffdg21/eg11/dfffeg31/dcffdfefdffdf9dfffddffdfeafff9fdfffbf8bfffffffffdf9g11/bfbbfbff",
  "fbg16/bbg12/efffefdeffefef9feffeg17/bbfbbf9fff9fffffffcdfag12/bg14/bfffffdg15/"]

/-- Packed bitset 3 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask3 : Nat := sunMask% [
  "g132/efffffeg17/efffffffffbfffffbg47/bg31/efffffc9ffafebfffffcg14/bfdfffbffdfffffag16/",
  "dg18/bffbg17/ag145/efffeg17/ag23/bg31/eg155/dfffffeg21/bfffffbg17/bg43/dg143/eg17/eg10",
  "2/edfeffffffffdg47/edg57/efffffeg29/eg47/eg39/bg17/bg104/dfffffeg16/ddfffffdg90/dg13/b",
  "g95/effeffeffffffffeg29/eg17/eg65/bdfffffffbg14/bg50/bg37/dfffbg23/bfdfffbg17/bg29/bg1",
  "3/dg257/eg11/ebg29/bg11/eg11/eg200/bfffffbg14/bg17/bg74/bg17/bffffffff9g16/dbdg16/bffb",
  "g13/dfffbg19/dfffffffffeg26/eg11/effeg43/dg41/efffffffffbg53/bfeg39/bg11/bfffffbg38/bg",
  "56/efdfffeg17/bfffffafdfffbg25/dg21/bg17/bg26/ddfffffffffefffffffdg16/dg12/dg39/dg36/e",
  "ffffeg11/ddffffeafffffdfffffeg10/dfdg16/bg20/bg17/efdeffefffdfeffeg17/bfffff9g11/effeg",
  "49/"]

/-- Packed bitset 4 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask4 : Nat := sunMask% [
  "g166/bfffffbbg23/bg22/bg44/bg29/dfffffag35/bg170/eg17/affffffffeg11/bffbg21/bffffbg188",
  "/bfffffbg17/bg23/bfffffbg161/bg11/bg11/bg12/bffffffffbfbg23/bfffbfbbg37/bdfbg32/bfff9f",
  "ffffbfbbfbffffff9fadg11/bfbg74/dfffdfcfffffeg15/dg64/bg21/bg14/bg17/bg67/dg15/dfffffff",
  "dfffffdfffdg98/dffdg41/bg14/bfbg35/eg44/eg17/eg65/bffffffffbg14/bdg113/bfbfffffbg15/bf",
  "bg27/bfbg284/bg15/dg13/bfffbfffffffefffffffff9feg21/bg292/bg17/bg26/bg17/bffbg39/dffff",
  "fffeg15/dg10/eg11/effefffdg79/bfffffffffbg14/bg17/bg16/bfffffbg41/bg11/bg20/bg23/bg56/",
  "eg27/bfafffbfbg45/bfbg57/dffdffdg29/dfffffdg175/eg11/eg20/bbffbfbfff9fffffffeffag27/bg",
  "21/"]

/-- Packed bitset 5 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask5 : Nat := sunMask% [
  "g132/eg33/bfffffbg47/bg31/efffffcbffaff9g20/bffffffffdfffffag16/dg18/bffbg163/efffeg17",
  "/affffffffefffffefffffbffbg21/bffffbffffeg155/dfffffefffffffffbg11/bfffffbg17/bg23/bff",
  "fffbg161/bfffbfffffffbfefffffffffbg21/bfbg29/bg38/a9faffffffffdg17/9dffffbg12/bfbfffdf",
  "fffa9g11/bfbg80/cfffffefffffdg74/bfffbg17/bg35/bg64/dfffffeg16/ddfffffdg90/9g11/dg35/d",
  "g23/bfbg35/effeffeffffffffeg29/eg17/eg65/bdfffffffbfffdg10/bg90/bfbg21/bfbfdfbfbg15/bf",
  "bg27/bfbg271/eg11/ebg29/bg11/eg11/eg314/bg17/bg26/bg17/bffbg37/dfffffffffeg15/dg10/eg1",
  "1/effefffdg65/bfffefffffffffbfefffffffbg49/bfffffbfeg39/bg11/bg44/bg56/efffffeg21/bfaf",
  "dfbfbg25/dfbg65/dg47/dg76/effffefdffffbffffdffffffafffffdfffffcbfffffffffdf9g51/efffef",
  "deffefff9feffeg17/bbfbff9g11/cdfeg27/bg21/"]

/-- Packed bitset 6 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask6 : Nat := sunMask% [
  "g259/dfffffbg23/9fffffdfffffag35/bg170/eg17/ag23/bg215/bfffffbg17/bg270/bg17/bg19/bdfb",
  "g32/bfffdfffffbfbffbffffff9fadg23/dffdg61/dfffffcfffffeg80/bg122/dg27/dfdfffdg98/dffdg",
  "28/bg12/bg52/eg44/eg17/eg38/eg26/bffffffffbg14/bdg115/bfffffbg17/bg29/bg272/eg11/bg12/",
  "dg16/bg11/effffffdffffeg215/9fffff9g17/bdg73/bg17/bdfffffff9fffbg13/bdg16/bffbg17/b9g2",
  "8/eg26/eg11/effeg191/bffbg18/dg10/bg48/dg31/eg29/afffffbdg16/ag29/bg17/bg39/dffdffdg29",
  "/dg83/dffdfffffffdfffffafffdfdfffbfag12/dg16/bfffbg16/bbg16/eg11/eg20/bfffbf9fffdfffff",
  "ffeffeg12/bg20/dg15/"]

/-- Packed bitset 7 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask7 : Nat := sunMask% [
  "g148/5fffdfffffdfffffff3fffde13ffff3ffffeg10/dff2fffff3ffff32fffebfffdf3g12/3fff7f3g25",
  "6/33fffffffbff2fffffaffffffeffff2fffff77feff32faf6f2g10/37fffff3feff26fffebefbff33fff6",
  "f7fafff3fbfffbg134/bg12/effff9ffffffeffff1ffffe9effff5ffffef4g10/94ffff5g17/9dfffff4ff",
  "fe5fffff37g136/bfbbff773ffffebfffff3ffffffeffff3fffffffff7ffafffeg11/7f6ff7ff2ffff32ff",
  "bebeffbfbbg14/bffbg14/9f6ffbd75fffffffffd7fffffeffff7ffff8174ff9df7ff9g17/adg11/bfffff",
  "3f7fffdefffff7g21/dfffefffffffffefffff7g15/8f6f7f8fff7f8f6f6fffffffffef6fbfff7f8ffffff",
  "fefefbfffffff7f7fffffeg27/73ffff7ffffbfaffffffffe3f6ffe777fff7f22g14/b732ff7ff6fefff2f",
  "fffffff3ff3fffffffefff2ffbffbg16/eefdffdffdffdg12/efffffffddfcg24/effdg14/effdfdffffff",
  "ffefffeg22/3g16/77ffffffffe3f7ffffffffe7f7g15/b733fefffag14/3fb3fff7f7ffbffaff7ff7g14/",
  "5ff6ffddg10/d57fffdffeffdffffe767ffffffffef6g11/777fefffeffff77fffefefffd77ff54f7fffff",
  "7ff7g17/9fbffffffffbf77fff9dbffffffffb7f3ffb17ffff7f3ffffdg11/53fff5ffffbffffffbg16/b9",
  "ffffbbg16/dff4ffbffbffbfffffffdg12/0ffcfe0ff8ff2ffcfcg11/cdffefffffdffeffffffffbff9fff",
  "fc5g26/dfffffddffffdg12/dfffffdg10/cfffefcf4feffffffffd4fefefffeg14/5ffffff4g28/7ff6fd",
  "dffffbf6g15/89ffffc56f7fffffffcf4f6ffffffff9ffefadffefcfffeffbefffb1fffffddf7fb17fffbb",
  "7g18/4bfffffffbf7efffddefffdcfefffffff8f66ffa7f7ag14/d5dbfedffef8ffeefffeffffdfdbfff55",
  "ff957fbfffffbg16/56ffdd7ffffefffffdfffffcfeffdf5fff7f7fffff76fff4fefffffffffe76ff5ff6f",
  "fff77fffefeff7f77g11/6g19/d9f33f9d51ffbf73fff95bfffddffffbf3ffffffffddffbf9fdf3g13/bdf",
  "f3f9fffbg20/dffffbbg17/7fe6fbf7bg11/ag16/6e7fffffffbf6g11/6b6fbfff7ffffb7fffefffb7fb7f",
  "fffffff77f6fbfff7g20/dfdfffffcfffffefffdffffedfcfffdfc7ffdff7fffff6ffffffffdff6ffdff7f",
  "effeefffffeg11/7fffff7fffff7g14/5ff7ff555ff9ff9fff9dbfffdffffb3f7fff37f7ff5f37fff7g10/",
  "b737fffff7f9fff7ffbfbffb1d1ffffd5ffb77g21/dfff3fbfffffff6fffff7ffffdffff81g10/85ffffff",
  "efbffffffff9ffbfa7ff3f8fff3fffeffffdfffffdffffc57f7fbbffbg14/7f46fff51ffff6g13/eff3f0g",
  "16/4g19/afffff6ffbfbeffffffff7677ff37f2ff3ff3g21/7g11/defffdefeffdfdg27/dc5fffdff7ffff",
  "7ffffeffffddd7fff657fff7f6g148/bffffeafff972g15/3623ffffeafffff3g17/2ffff23ffffffff9d7",
  "fff5477fffff7ffbfff"]

/-- Packed bitset 8 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask8 : Nat := sunMask% [
  "g148/dg17/bfffdf9bg20/dffbfffffbg14/dfbg284/bffefffffeg11/affffffffefffffbg35/bffbffff",
  "ffffbg386/bbffffbg11/bg11/bg12/bg34/bfffbfbbg32/dfeffbdfdg26/89fcff9g23/adg11/bg11/dg6",
  "4/dfffffcfffffeg80/bg21/bfeg30/bg23/bg40/dffdffdg20/dffdg27/dg17/dg65/bg32/bfffffbg14/",
  "bfbg80/eg17/eg54/dfbffffffffbffffffffbg14/bdg29/dg28/bdg22/dffdffffffffbg20/9ffdff9ffd",
  "fffffdg35/bffbfffffdg278/bffffffffeg14/8ffeffag23/eg26/dff9g26/dfffdg23/dfdg33/dg58/bf",
  "fbg21/bfbg14/bg17/bfffbg52/eg17/ag17/eg26/bg17/bffbg39/dfdfffffcg15/dg29/dg178/dg29/9g",
  "11/bg21/bfffffbg25/dg26/cfffff9g21/bf8g36/bffffffffbfbg15/bg43/efffdfffffdg29/dfffffdg",
  "181/bfffffeg21/bfebfffffbg23/bg14/bfffffdg15/"]

/-- Packed bitset 9 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask9 : Nat := sunMask% [
  "g148/5fffdfffffdfffffff3ffffe13ffff3g15/dffag10/32fffebg18/7g513/eg11/effff3g11/7fffff",
  "fdg10/bg23/bdfffff4fffe7g145/bbfffffffffebg12/effff3fffffffff7ffafffeg13/eg10/32fffebf",
  "ffbfbbg32/df6ffff77fffffffffdg11/7ffffc574ffddf7g20/edg17/7f7fffdffffff7g35/eg21/bf7ff",
  "fafffffaf6g21/afffffffefffbfffffff7g36/bfffffffffbg10/e3f6fff77ffff7f66g23/efefff2ffff",
  "ffff3ff3fffffffefff7g142/7g26/e7f7ffffffffeff7g18/bfefffag14/7ff3fff7fffffffeg47/eg37/",
  "efffefffffffffefeffff77ff76g28/dfbg10/77fff9g10/b7f3ffb17ffff7f3ffffdg11/dffffdffffbff",
  "ffffbg16/bg23/dff4ffbffbffbg20/0ffcff0ff8ff2ffcfdg12/dffefffffdffeffffffffbff9ffffddg2",
  "6/dg11/dg35/cf4fefffffffffdfefefffeg21/4g28/7ff6fffffffbfeg15/89ffffe56fffffffffcf5fef",
  "fffffff9ffefadg17/1g10/b37g24/6ffffffffbf7g11/cfffffffff8f66ffag23/efffffcffeffffeg15/",
  "9f7g24/56ffddfffffeg16/dfdfff7f7g10/4feg11/effdffffffff7fffeffff7f77g11/6g19/dfff7fff5",
  "7ffff77fffdfffffddg15/ddffffffff7g14/dffffdg24/dg26/efff7g29/ef7fffffffff7g13/eg11/7ff",
  "feg19/eg26/dg22/edfdfffdfcfffdg17/dfffffdffffeffeg164/dfffffbg23/eg11/ag29/8g23/cg24/7",
  "f56fff57ffff7g13/eff7f5g16/5g19/efffffefffffeg14/77f7g27/7g16/dfffffdfdg28/dffffdfffff",
  "ff7g16/7dffff7g155/eafffbg17/3633ffffeafffff3g17/affff23ffffffffdd7fff54fffffff7ffffff"]

/-- Packed bitset 10 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask10 : Nat := sunMask% [
  "g148/5g21/df13g23/2g10/32ffffbg281/3ffffffffbffeg17/2fffff7ffefffffag14/3ffffffffeffag",
  "20/bg174/7g11/7g23/7g29/7g145/bg29/3fffffffff7ffag20/7ff2ffff32ffbfbfffbffbg32/df6fffd",
  "f5g21/7ffff81f4ff9dg22/adg11/bg11/dg70/efffffeg23/eg56/bfffffffffbg10/e3f6fff7fffff7ff",
  "6g20/7ff7fefff2ffffffff3ff3fffffffeg146/3g26/e7f7g29/33fefffag23/7g26/5ff6ffdg23/dg16/",
  "eg14/77fefffeg11/efffff7ff5ff7g26/dfbg32/bg30/dffffbg23/bg23/dff4ffbffbffbg20/0ffcff0f",
  "f8fffffcg23/dffeffffffffbffffffff5g147/7g10/bg17/bg35/bg18/3ffffffff7ff3g34/bg23/8ff6f",
  "fafffag19/efffffcffeg20/bg26/57ffdf7g21/df5fff7f7ffffff6g17/6ff5ff6ffff77ffffffff7ff7g",
  "152/7ff6g35/7g23/6fffff7fffff7g50/dfdfffffeg14/edfffffdfffffdg23/dffffeffeg45/7ff7ff5f",
  "ffffffdfffbg11/3f7fffffffff5ff7g17/7fffff7fffff7ffffbfff1fffffff5fff7g28/bg23/ag11/bff",
  "fffffffbg11/bfbfff3fag23/eg24/7fc7ffff9g21/bf8g36/bffffffffbg11/7ff7ff3g47/dfffffdfdg2",
  "9/7fffdfffffff7g17/5g161/efffbg17/3f23fffffag23/2ffff23g14/5f77g12/"]

/-- Packed bitset 11 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask11 : Nat := sunMask% [
  "g148/5fffffffffdfffffff7fffdf57ffff7g15/dffeg20/df7g18/7g256/3ffffffffbff7fffffbg11/3f",
  "ffff7fffff3ffbg32/bffbff3ffffffffbg174/7g11/7g53/7fffff7g139/bbff7fbg11/3ffffffeffffbg",
  "12/bg17/eg16/beffbfbbg14/bg17/df6fffff5g21/7ffffcdf4ffddf7ffdg17/edg23/dg64/afff7fafff",
  "ffafff7g11/eg19/bg44/3g11/affffffffe7f6fff7f7fff7f22g17/efffffeg14/7ff3fffffffefffffff",
  "ffbg16/eefdffdffdffdg21/dfdg27/dg14/effdfdg35/7g17/7ffffffffe7f7ffffffffe7f7g20/efffag",
  "14/7fb3g14/7ff7g34/7ffffffefffffffe7f7ffffffffeg17/efffeg11/effff77ff7g29/dfbffffffffb",
  "ffffffffbfffffffff7f3ffbdfffff7f3g21/dg11/bg17/dfffffbg19/7ffffffffbg20/1ffdff1ffdff3f",
  "fdg35/bffbfffff5g147/7ff6g25/affffff7ff7fffffffefff7ffffffffbffffag12/bffffb3g10/b3fff",
  "ffbg28/bffefffffefffdg10/8ff6ffa7f7g15/dffffedg17/dg10/95g25/5fffdg23/df5fff7f7g24/eff",
  "dg14/eff7f77g40/7fffff7g36/7g68/7fe6g16/eg17/e7fffffffbg15/efbg17/bffbfffffffff7ffffff",
  "ff7g20/dfdfffffefffffffffdffffedfcfffdfc7ffdff7g14/dg44/7g133/dfff3fbg18/dffff81g10/af",
  "ffffffffbffffffffbffbfffffbg14/dg11/dfffffbffbg14/7f46ffff1g18/eff3fag36/ag10/beg14/3f",
  "ffff7g37/efffdfffffdfdg33/dg19/d7ffff5g161/eg21/7f67ffffebfffff7g17/bg14/bf7fff5f7g13/"]

/-- Packed bitset 12 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask12 : Nat := sunMask% [
  "g134/dfdg11/56ffff5g15/df13g11/effff9fffdffafffff3ffdf77fffffbffdf3fffffdeg34/0ff9ffff",
  "f8ff0g11/3ffffffff9fffffaffffffffafffff3ffffffffcff6ffffffffbffbfffff7g153/bfefffff6ff",
  "bffaffffffffb7f2fffff7ffebffffafffffb7fbfffff3ffbfffffeffefffbffffb7f3g155/dfff7fdffff",
  "fcfffff8fffffffff7f9fff7f9fff7g11/7f9fffffffff7g13/bg179/3g11/3fffffffff3ffafffffbff3f",
  "bfffffffff7ff3ffff77ffbfbaff3fbbg32/df6ffa9f0ffffffff9ffffffdfffff7ffff89f0bf99ffbffff",
  "fbff1fbfffdffffa1fffffdf6effbfbg12/eg25/dg15/eg19/dfff7fcfffefcfff6fcfff6fffff7fffff7f",
  "cfff6fffffefffff7fffff6g31/ebfaffffffffeff2fffffffff3f6ffe7fffff7ff7ffffffff7ff7ffff32",
  "ff3ff7fefff6ffffffff3ff3g37/effdffdffdefeg17/cffdffcdffeg17/effdg17/dffffffffeg28/7g12",
  "/efeffbfffffffff7f7fffffffff7ff6g16/73febffag14/3fbg33/5fc7feffeffffffffeg12/5f4g14/eg",
  "12/df77fedffeffdffffffffeffff77fffff6g26/5f7ffffffffbffdffbff3fffdfffffff5ffbg18/df9ff",
  "fffffff5fffff7g19/7g26/d7f4ffb3f2ff9fffff9g11/b7f0ffd3f0ff9fffffbffffff3f8fffffbffffff",
  "ffd7feffffffffbffbg284/bfffffaff8g14/aff2ffbfffbfffffffeffcfffffbbfefffffeffeeg10/bfff",
  "ff5g29/57ffdf7ffffffeg14/5f5fff7f7ffffff6ffffffff7fd7ffff76ff5ff6ffff77fffffeff5f77g15",
  "4/e7g11/6faffag17/a7g11/efffffeffffb6fbfff7ff7ff7fffffffb7fb7g37/edfdfffff4g15/dfffffd",
  "ffffedg10/effcfffdf7fffdffffedfeg45/dfffff9fbfffffdeffffbfffffffff9fdfffffffff9ffaffff",
  "ffffdffeffffbaff9ffeg10/bbff9fbfffffdg32/bffbffffff7fbff3ffffffffbff7ffffffffbg21/bfbf",
  "ff3ffff7ffffffbg38/7fc7ffff8g21/bf8fffbf8bg26/bffbff7ff7ffbffbff3fbfffffd7g28/67g16/ef",
  "ffdfffffdg14/7g10/efffdf7fffdff7ffdf6eg10/7fffff76g151/affafffffeefaff2g14/a3f23f93ffa",
  "f9fffffc1fa6ffdf76fffffffd5f77ffffffffbf7fffff77g12/"]

/-- Packed bitset 13 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask13 : Nat := sunMask% [
  "g172/bg89/aff9g20/bffffffffdfffffag14/bg20/bg162/bfffffffeg17/affffffffebffffefffffbff",
  "bfffffbg15/bffffbg176/bg11/bfffffbg17/bg23/bg179/bg11/bfffffffffbg13/bg21/bfbfffbg35/d",
  "feffa9faffffffffdg17/affaffb9g11/bfbffffffffa9g11/bfbg80/cfffffefffffcg72/bfbg21/bg35/",
  "bg64/dfffffeg17/efffffddg23/dg73/bg101/effeffeffffffffeg14/eg14/eg17/eg54/dg10/bffffff",
  "ffbfffdg10/bg90/bfbg23/bfffbfbg15/bfbg314/bfffffeg20/eg14/effeffffffffeg60/dg23/dg35/d",
  "g299/dfffffffeg15/dg10/eg11/effeg63/dfffff9g13/bfffffffff9g11/9g11/dg11/dg13/bg47/bg11",
  "/bg20/bg23/bg56/efffffag21/bfafffbfag27/bg11/bg107/dg178/affafffffeffeg17/affaff9g64/"]

/-- Packed bitset 14 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask14 : Nat := sunMask% [
  "g148/5g23/3g35/7g17/dg281/efffffag11/2ffffffffefffffag14/3ffffffffeffeg425/3g11/3fffff",
  "ffff3g11/7g11/7fffffff7fffbfbfff3g35/df6ffbdf5g21/7ffffebfeff99g11/1g10/a9fffffff6fffb",
  "g82/efffffefffffeg17/eg56/bg11/bfffffffff3f6fff7fffff7g11/7g11/3ffffeg12/3g157/7g17/bf",
  "ffffffff7f7g29/7ffebg53/5g29/5f6g14/eg14/7ffeg54/dg19/bg45/dg52/dffcfffffbg23/8fffffaf",
  "fdg14/cfffffbffffffffdffeg296/bffffffffeg17/7ffbg11/effcffffffffefffffeffeg47/5fffdf7g",
  "21/5f5fff7f7g15/7fdfffff7fff5fffffff7fffffffff5g281/dfdfffffeg15/dg10/edg10/effcg14/ef",
  "feg51/dfffffffdfffffbfffffffff9fdfffffffff9g11/dg11/9g13/bfff9g40/bg23/bg11/bg23/bg54/",
  "7fcfffff9g21/bf8fffbfag27/bg11/bfffff7g55/efffffffffdg25/efffffffffdg178/bffbfffffefff",
  "ff6g14/e3f2fffbffffbfffffe5g19/7fffffffffbfffffff7g13/"]

/-- Packed bitset 15 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask15 : Nat := sunMask% [
  "g134/dg13/7g23/3g33/df7g299/eg14/bff2ffffffffefffffag14/bffbffffffffeg179/efffffag11/b",
  "fffffbg221/3g11/3fffffffff3g11/7g11/7g11/bfbfff3g35/dfeffa9g10/bffffffdfffff7ffffeffef",
  "ff9g11/3g10/a1fffffdf6g92/efffffeg72/bg13/bfffffffff3g11/7g11/7g11/3g17/7g172/eg47/eg5",
  "4/5feffeg24/5f6g14/eg14/7ffedg53/dg16/bffbg33/dg11/dg53/7fffff3g23/7fafff3fag15/3feg15",
  "/7feg296/bfffffaffag17/3g14/effeffffffffeffffffffeg51/dg23/5f7fff7f7g15/7fffffff7fffdf",
  "ffffff7fffffffff5g280/effffffff6g15/dg10/edg10/effefffff7fffffffffdfeg51/9g13/bfffffff",
  "ff9g11/9g11/dg11/9g13/bfff9g64/bg35/bffffffff7g45/7g29/bfafffbfag27/bfffff7fffffbfffff",
  "7g101/dfffffdg172/affffffffeffaffeg14/effaffdfffff9g23/dg34/"]

/-- Packed bitset 16 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask16 : Nat := sunMask% [
  "g148/dg21/df9bg20/dffbfffffbg22/dg281/eg17/affffffffefffffeffffffffbfffffbg20/bg416/bg",
  "11/bg12/bffffffffbfbg21/bfbfffbffbg32/dfeffbdfdg26/8dfcffbdffbfffffbffbfffffdffffadg11",
  "/bg76/dfffffcfffffefffffeg74/bg21/bg31/bbg64/dffdffdg20/dffdffddg23/dg116/bfffffbg52/e",
  "g29/eg14/eg17/eg54/dg10/bffdfffffbg11/dffbg30/dg55/dfffffbg23/9fffff9g15/bfbg314/bg23/",
  "effeffbfffbfffffffeffeffffffbfeg26/dg29/dfffdg23/dfdg33/dg193/bg17/bg23/bffbg17/bg42/d",
  "fdfffffcg15/dg10/edg10/effefffdg65/dfffffffdfffffbfffffffff9fdfffffffffdg19/bfffdg13/b",
  "g11/dg35/bg20/bg11/bg23/bg56/cfffff9g21/bf8fffbfabg29/bffffffffbfffffbg95/dfffffdg178/",
  "bffbfffffeg20/abfabfbfffbfbfffffeffag27/bg21/"]

/-- Packed bitset 17 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask17 : Nat := sunMask% [
  "g158/dffdffffffffdffdfffffdg14/dffdg29/dffdg16/cg11/dfffffbg23/8fffffdfffff8fffffag29/",
  "ag11/bfffffcg131/effeg14/bffeg15/dfafffdffffeffbffffffffaffafff9fffffdg11/bfbffabfbfff",
  "dffffadfbg180/9g23/dfffffbg17/bfffffdg11/bg137/bg20/bg20/bffffffffbg29/bffbg14/bffbg10",
  "/effffffff9dfbg26/9dfbff9ffbffcfffffabfbffffffffadg11/bfbfffffffffdfffffffaffebg10/dg1",
  "7/dg15/dfffffff8fffdf8fffffafffffafffffffffdg19/ag17/dfffdg10/eg11/bg11/bg11/efffffeff",
  "fffbbg10/affffffbg23/bg10/affffffbfffffffeffffffffabf9ffbff9ffffffffbffffffdffffffffdf",
  "b9faffebfffffffabfaffffffffag18/bfbfffdffdfe9faffcfff9g44/bg13/bfffffffffbfbg12/bg14/b",
  "fbbffdffdg11/dg10/efffffeg32/effeffffffffeg17/eg17/effeg26/dffffffffbffffffff9ffffffff",
  "bg11/bff9dg10/dg18/dg11/bg16/b9fbfffbg10/dffffffffbffdfffffbg12/bffff9bfbffdffbffdffbf",
  "f9ffffffbfbg26/bbfbfffffffffbfbfffbg250/cfffffeg11/bg12/dffffdfffff8dffffag11/effffffd",
  "ffffeg29/bdffffeg131/dg11/bffbg15/dffdffbfbffdfffff9fffbf9fffbg13/bdffbffffffffbfbfffb",
  "ffbffffffffdfbg14/efffffeffebg16/bg17/adfffffff9fffbfafffffffffbfbdg16/affaffffffffedf",
  "affdfff9g20/dfffffffefffffffffdfffffdfefffdfeffffffdg14/dffdg19/effffffdffffeffeffefff",
  "dg158/9ffffb9g10/bg18/bg29/dfffffdfffffbg13/efffffafffffbg11/bfffbfffffbfag21/bfag12/b",
  "g10/bg15/bfffffbg16/effag11/efffffbfff9ffdfbdfbffedfeffefffbfbg12/9fffffdg13/bfffffaff",
  "ffffdfebfaffebg139/efffffbfffffeg23/ebffffe9g10/ag12/bg14/bfefffdfffffffefffffff"]

/-- Packed bitset 18 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask18 : Nat := sunMask% [
  "g265/bg23/9fffffdfffff8fffffag41/bfffffdg152/eg15/dfag11/bg11/afffdfffffdg23/dfffffdfb",
  "g384/bg101/bg20/dfbg32/bffbffcfffffaffbffffffffadg23/dfffffffag56/9fffff8fffffafffffbg",
  "74/bg89/bg32/dg27/dg25/eg30/dffffeg74/bg12/bg52/eg44/eg17/eg65/bffffffffbg11/bffbdg59/",
  "dfbg53/bfffffbfffffbg53/bg272/bg29/bg18/dg34/bdg151/bg32/9fffff9g17/bdg29/dg43/bg17/bd",
  "fffffff9fffbfbfffffffffbfbdg29/dfbffdfff9g28/eg17/eg65/effefffdg164/dg59/dfffffdg25/eg",
  "29/ag23/ag12/bg77/dffdfffffdffffeg18/dfffffdg26/dffffeffeg140/eg11/eg24/bffffedg23/bg2",
  "0/dfffffffefffffff"]

/-- Packed bitset 19 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask19 : Nat := sunMask% [
  "g170/dg23/dffdg32/dg274/bffeg15/dfafffdffffeffbg15/9fffffdg11/bfbfffffffffdffffadfbg38",
  "4/bg41/bg56/bffbg49/ddffffdfffffcg17/edg23/dfffffffeg14/dg41/9fffff8fffffag80/bg23/eg1",
  "1/bbg76/effdfffffdg24/dffdg58/effeg87/bg20/dffdg73/eg17/eg65/bffffffffbg11/bffbdg41/bg",
  "17/dfbfffbg10/dffffffffbffffffffbg20/bffdffbffdffbffdg305/dfffffeg11/bg17/dfffff9dffff",
  "ag18/dffffeg29/bdffffeg168/bg10/dfffff9g18/dg29/dg22/effeg17/bg17/bffffffffbg17/bg20/e",
  "g11/ag27/dfffffffeg17/efffdffffffffdg14/dffdg37/eg168/dg65/dg25/eg27/bfag36/bg10/bg15/",
  "bg37/eg12/dffffffffdg23/dfffffdg26/dffffeg186/bg23/bg20/dg15/"]

/-- Packed bitset 20 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask20 : Nat := sunMask% [
  "g161/dffffffffdffdg20/dffdg29/dg31/dfffffbg23/9fffffdfffffag35/bg11/bg155/bffeg17/afff",
  "fffffeg41/bffbffffffffbffbg384/bg41/bg38/bffbg37/bdfbg26/9dfbffbg23/adg23/dfffffffbg48",
  "/dfffffff9fffdf8fffffag15/dg19/bg44/bg23/eg12/bg17/bg23/bg43/dg15/dg11/dfeg54/dg53/bg3",
  "8/bg14/bfbg35/eg44/eg17/eg56/bffffffffbffffffffbg11/bffbdg58/b9fbg32/bg18/bfbffdffbfff",
  "fffff9g35/bbfbfffffffffbfbg272/bg12/dg11/dffffag18/dffffeg29/bdg148/bffbg21/bfbg14/bg1",
  "7/bfffbg14/bffbg10/bg41/bg17/bffffffffbg17/bg17/bffbg11/bg27/dfffffffefffffffffdfffffd",
  "g29/dg208/b9g10/bg48/dfffffdg25/eg27/bfag36/bg26/bg47/dffdffdg29/dfffffdg26/dg160/eg24",
  "/bfffff9g23/bg14/bfffffdg15/"]

/-- Packed bitset 21 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask21 : Nat := sunMask% [
  "g247/dg17/bg23/9fffffdfffff8g53/dg149/bffeg15/dfaffffffffeffbg15/dfffffdg13/bfffffffff",
  "dfffffdfbg180/9g29/bg23/dg11/bg239/bg22/bg26/bdfbffbfffffeg17/ag14/bfffffffffdfffffffa",
  "g14/dg17/dg23/9fffff8fffffag53/dg26/bg23/eg89/bbfffffff9ffffffffbg15/dff9fafffbg19/ag3",
  "2/bffefffbg83/bg20/dffdg11/dg16/eg44/eg17/eg47/dg17/9ffffffffbg11/bffbdg10/dg48/dfbg14",
  "/dffffffffbffffffffbg20/bffdffbffdffbg308/dg17/bg17/dfffffddffffbg18/dg35/dg184/9fffff",
  "9g18/dg29/dg26/bg16/bg17/bdfffffff9g15/bffdg29/dfbffdfff9g28/eg17/eg12/dg55/efffdg164/",
  "dg65/dg25/eg17/bg11/ag47/bg41/ag11/efffffbffffffdffffbfffdffffffffbg14/dfffffdg13/bg12",
  "/dffffag247/"]

/-- Packed bitset 22 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask22 : Nat := sunMask% [
  "g132/7f6ee6df4ef45f4e4d3f4af05f5ff71f0b101fff001f5aa01ffbf1ff8a881f8ff85f4e451f0a203f0",
  "a8fff6efd5f5fff1ffa001fdbf1g12/daff8fdffcef9afa8fbbfaff9efaffdafa9f9aff8fdefcef9bffff9",
  "af88f9ff99fdffdcfdefccffff8ffffffffdefccfbafaaf9bf9bg13/56ccf6ffeefe56cef5fecffc5fccf4",
  "77eefedecfff77eef67ffff756dcf45fcdfc56ccf556ccf47fccf456effc76ccff56ecf677fff7g132/500",
  "880f76e66540a013009f2ffffff76eef6984f00f158209999f91008003f2b2a545c5c555f5dffffff546c4",
  "cffffff102a00555d75g12/504800ffffff10fa03f048f21048fc10681898cf981048245559f39048001f4",
  "9fcf66e66104884ffffff5f6e4c544ccf106800115b35g12/d45f45ffffff501f01301ff1f41ff411ff111",
  "f5f041fff21191ff1503f28bf1f0a545f4512ff041f5f905cff4c545f4f98bf8a9b9fb9g12/584802ddcce",
  "c99ca8930fcf01048f41048f898cf881058221f59f11448f01f4908544d445049401f4c8ffffffff44cffd",
  "8ff883f7b37g12/564f4dff4f64575f55764ff4564ff4564ffcde5f44564f6cffffff766f66ff4f4cdecfc",
  "c574ff45f4fc4566f4c574f4ffe6f44575f75g12/da2cffd74fff128eff320cff120cff5a0cff1ag10/531",
  "dff120cff1f0fff564cff9f0cff1f0cfff77dff76efff132cff939dg14/dcc889ddccedffffffbfccf9dcf",
  "cfd9cc9999dcf8f9cc8ab9dd9f99cc8899fcf89dccccdfcd88f9fcf89dcfceddceccf9ce8a99dd9b9g13/0",
  "0880fdccfef00a13f008f0ffffffff0810ff4f00fff820f119f1fcf888ff2b2af44c44ffffffff0888f46c",
  "4cf55d5ff22a22f33bf3g12/500800d5cc761f2a01ffffff1209ff100f10184f0010f830111ff11008021f",
  "0908545cc4ffffff5f5df4ff7c6c54dc4fffffff111931g19/76e66766e677e6ef6766ef6776e76fe6f6eg",
  "12/766e667f6f6e777f77766e667f7ee6feff6f767efffeeeef777f77g12/5119f1f77ff7311bf53199f91",
  "f19f5333bf7197ff1337bf31519f13119f51f19f9g12/1f1bf1557dffddddff19f9f1f999f9g12/d04f11d",
  "54c64326a273168f01058fc544e54984f0010482f1159f59f59115f4fcc544c44115911ffc8a05c6c4cdc6",
  "c4ff06800115f3g13/502f70d56c64502a61f0a8f05028f458f870f86f60g20/2d68557d75f0f8605fa8ef",
  "ffffff55fc6f502860f93d71g12/5808f4dd6cf4100af9ffffff7008f41008f01f4fff1048ff11f9ff1008",
  "ff9f99faf44cf43119f91f48f0546cfcffffff1028f0333bf3g13/aaaaaf76fff322e23f32aff326afe322",
  "a327e6f66336b22f3fbff322b3a3f2f2a76ee66722a233f2ae276ee7effffff332a2f333ff3g13/89c88f5",
  "5c64f09e0ff01cf2fffffff05f10f85ff0fffffff1fdf1f01c00ff1d08f45c44f0fdf0ff1e8ff47c4dfcdc",
  "cff03c20f31d31g12/d44c55fdfc75d46f57f44cf5d54cf5f66ff7fffffff64c7dd57df5d54d55df4d5ddc",
  "ccdddcccfddf5cd5df6c7df66e7fd46c75d55d75g13/abebaf76f763f2e3333aaf2323aff3a3a723a6f323",
  "26e32333ffb362af27f6f7e766e763a2e323f2ab2766e7e777f7fbaaaba3f3b33g12/5f0c01f76e77fffff",
  "f310cf1100ff7104d515c4fcf366e23333ff3111d131f0ff9555d55ffffff1f0c85546c4dd45cff102c01g",
  "18/d24800dfccec384a493159f1104cf4135810184f001048f0115df1145f021f49087ffc641048009fc8c",
  "8546c4f556f4f337b339fd9b9g12/7e2afffffeffffffff362fff362fffffffff3e6fff36faffbffbff36a",
  "fff7f2bff766ffff62bffff6eff767efffffffff62aff3f7bg14/544c54f5fc74544ed5754cf6d76cf4546",
  "c74fffffff4fc74555df5545c747f6f7e564c54ddccdcff4dd4ffffffdcfcdf746d54555d75g12/500f04d",
  "f4ff4f22f2770fff4500ff6500f14595ff5504f24513ff5500f045f2f9cf44f44d9ff9d5fff84fcffcc55d",
  "f5f502f06511f37g12/72fa22f7fe66bafaab32fafa7ffef632fa723bff3376fe663bfbf332fa2a7fff6e7",
  "fff7732feff3ffbf3f6fe6e76fe6f32fa2a3bff33g12/d8a88affffff1a0a0bfa2af6g12/985f12984922f",
  "919f3f88a8e1f094a5c4c461888023f58825c7c4e5c4c4f58f86f9d99fb"]

/-- Packed bitset 23 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask23 : Nat := sunMask% [
  "g132/7f6e66df4ef45f4e453f0af05f5ff51f0a101fff001f4a201ffbf1ff8a881f0ff85f4e451f0a001f0",
  "a8fff6efd5f5fff1ffa001f1bf1g12/daff8fdffcef9afa8fbaf8ff9af8ff9af89f9aff8fdefcef9bf9ff9",
  "af88f9ff99fdffccfdefccffff8ffffffffdefccfbafaaf9bf9bg13/56ccf4ffeefe56cef5fecffc5fccf4",
  "76eef65ecfff76eef677fff756ccf45fcdfc56ccf556ccf45fccf456effc56ccff56ecf477fff7g132/500",
  "800f76e66100a013008f0ffffff766ef6184f00f048209999f91008003f2b2a544c54555d55ffffff546c4",
  "cffffff102800555d75g12/504800ffffff10fa01f048f01048f410481098cf881048201159f11048001f4",
  "9f8f66e66104800ffffff5f6c4c544c4f106800115931g12/545f45ffffff101f01301ff1f01ff411ff111",
  "f5f001fff21111ff1101f001f1f08545f4510ff001f1f90547f4c545f4f98bf88999fb9g12/504800ddcce",
  "c98ca8930f8f01048f41048f098cf881048201f59f11048f01f4908544c441048001f488ffffffff44cff9",
  "8ff883f7b33g12/564f45df4f64575f55764ff4564ff4564ff45e4f44564f64ffffff766f66ff4f4cdecfc",
  "c564ff45f4fc4566f4c564f4ff66f44575f75g12/520cffd74fff120eff320cff120cff120cff1ag10/131",
  "dff120cff1f0fff564cff1f0cff1f0cfff77dff766fff122cff131dg14/dcc889ddccedffffffbfc8f9dcf",
  "cfd9cc8999ccf8f9cc8a99dd9f99cc8899fcf89dccccd9cc88f9fcf89dceccddccccf9ce8899dd9b9g13/0",
  "0800fdccecf00a01f008f0ffffffff0810ff4f00fff820f119f1f8f888ff2b2af44c44ffffffff0880f46c",
  "4cf55d5ff22a22f33bf3g12/500800d54c641f0a01ffffff1008ff100f10184f0010f830111ff11008001f",
  "0908544c44ffffff5f4cf45f6c4c544c4fffffff111931g19/76e66766e67766ef6766ef6766e76fe6f66g",
  "12/766e667f6f6e777f77766e667f6ee676fe6f766efffeeeef777f77g12/5119f1f77ff7111bf13119f11",
  "f19f5333bf3195ff1337bf31119f11119f11f19f9g12/1f19f1557dfdddddff11f9f1f999f9g12/504f01d",
  "54c64326a233048f01048f4544c54184f0010482f1159f11f59115f4d4c544c44115911ff4880546c4c544",
  "c4ff06800115f3g13/502f60d56c64502a617028f05028f450f870f86f60g20/2968557d75f0f8605f28ef",
  "ffffff54fc6f502860f13971g12/5008f0d54cf4100af1ffffff1008f41008f01f4fff1048ff11f9ff1008",
  "ff9f89f8f44cf41119f11f08f0546cfcffffff1028f0333bf3g13/aaaaaf76fff322a23f22aff322af6322",
  "a327e6f66326a22f3fbff322a323f2b2a766e66322a233f2aa2766e7effffff322a2f333bf3g13/89c88f5",
  "5c64f01e0ff01cf0fffffff01f10f85ff0fffffff1fdf1f01c00ff1d08f45c44f0fcf0ff1c8ff47c4dfcdc",
  "cff03c00f11d31g12/d44c55f5fc75d44e55f44cf5d44cf5f66ff7fffffff44c75d55df5d44c55df4d5ddc",
  "ccdddcccfddf4cd5df6c5df66e7fd46c55d55d75g13/aaabaf76e763f2a33322af2322aff322a323a6f323",
  "26a32333bf3322af27f6f7e766e76322a323f2ab2766e7e777f7fbaaaba333b33g12/5f0c01f76e67fffff",
  "f300cf1100ff5100c115c4f4f326e23333ff3111d111f0ff9555d55ffffff1f0c81546c4d544cff102c01g",
  "18/504800dfccec104a013159f11048f4104810184f001048f01159f1104f001f49085ffc441048009fc88",
  "8546c4d544f4f337b339fd9b9g12/762affffeeffffffff362fff362fffffffff3e6fff36faffbfbbff362",
  "fff3f2bff766efff62affff6eff766efffffffff62aff3f3bg14/544c54d5fc74544e55744cf4544cf4544",
  "c54fffffff4fc74555df5544c547f6f7e544c54dcccdcff4cd4ffffffdcfcdf546c54555d75g12/500f04d",
  "f4ff4f22f2770fff4500ff4500f14595ff5504f24511ff5500f045f0f1cf44f44d9ff9d5fff84dcffcc555",
  "f5f502f04511f35g12/72fa22f7fe66bafaab32faf27ffef632fa323bff3376fe6633fbf332fa227fff6e7",
  "fff7732faff3ffbb376fe6e76fe6f32fa2233fb33g12/d8888affffff180a03fa2af2g12/184f12184822f",
  "919f3f8888a1f090a5c4c461808021f08825c6c4e5c4c4f18f80f9999bb"]

/-- Packed bitset 24 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask24 : Nat := sunMask% [
  "g140/dfffffdecfbfdefbffdfffff9fbfbfff8abffeaeg12/bf9ffaffffffbf9ebabf9e8ffffeg12/8bbff",
  "ffbg392/ddfbg13/8dffafffffff9ddfbg11/efffffffddg10/dfefefffffff8fffag33/efffffffff8dcf",
  "ff8fcg10/dcfffdddg10/ddfffffffff9dg12/efffcdcfff8g24/dg10/cdfcfffdffffcg12/dfcfffffeg1",
  "5/dfcefffffffefffeffdfdefdffcefefffffdffdg23/bbffffffbffeafbffffbbffefefffeffffffaabff",
  "efabg11/bfffaag11/abffeag10/effffffffbg19/dfcfffdg11/dg11/dfffffdfdffedfeg17/cffffffff",
  "fdfffffdfdfffffcfffdfdffeffcg22/dfffffffffadeffbfdcffbfddfffffeffbbg11/bfdffffffffbg13",
  "/dfffffdefffffdfffefffffffdffbbg18/dd8bfdddg10/dcfbfffffffcdf9ffddfcffcdcabg25/edfffff",
  "fffbfdfcfffdfcdffcfdfbfffffbg136/afffffffbfffafffffffbffffffeffbbbfffbbbeffbabg11/bfff",
  "aag22/effeg41/efefffffefffffefefffefffefffeg23/eg15/efefffffffefeg28/9g11/bfffbf9dffff",
  "fffffbbffff9ffffbfffffbdfdffffffffbfddg16/9ffffdfdfffdfdfff9fdfffbbg19/dfffffffbafefff",
  "ffcfbf8fcfefffedfbcff8ab8fcaffdg14/ceffffffb9ff9bfffffffffccffcfddfffffaag25/dfffffcff",
  "effffcfffdfcfffcfcfffdg25/deeg15/ceffffffffdfcfffcfdeeg20/ddfffdfffff89efffffffffabffe",
  "f89cffbfdg10/dfdffffffffbf9ffeg12/bfdcfefdfcfffffffffbfdffbbbg19/bbffffffbbbeaffffeffb",
  "bfefefffffffeffeefbffbbg12/bfbfeafffffffefefffffeeefffefefffffffbffbfbfbffbg16/8bffdff",
  "fffdfafff9ffbffffffffdf9fffdffag20/bfaag11/bff9f8fffffeg12/affbffbg14/dddffffdg10/dcff",
  "fddcg16/defffdfdg10/dddffffffffddefffffcg15/dg24/bfbfffffffbfbebfbfbffffbfffffffeffbaf",
  "ffebefebebbbg14/effffffbebebebfbefffffefefffffffafffebfbg19/cg19/b8dffff8dfdffcdfcfbff",
  "fffbg11/bfdg15/bfffcffffffffcg30/dfffffdfffffffcfffdfffffdg11/dffeffdffeg14/dfefffffff",
  "ffdfdeffffeeffffcfffffdg27/bg21/bfbfffffffffbfffffbefeffbg13/bg10/ebffffffefffffefffff",
  "ffffeffffbg21/dffffffffcdeg11/efefcfeg15/ddg22/ddedeffdfdefffffffcfedffcffdeg52/dg12/e",
  "g16/deg10/dfffffceg10/dfffffeeg150/bffe8ffffeg18/9affffaafffdfbg18/bffe9afffffffffccef",
  "ffcfffffdefbffffb"]

/-- Packed bitset 25 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask25 : Nat := sunMask% [
  "g147/edfffffffffdfffffbfbfffff9bffffbg15/9ffag10/baffbebffffeg13/bfffffbg392/dg16/bfff",
  "afffffff9fffbg11/efffffffdg23/9fffag33/efffffffff8fcfff8fcg15/dfdg21/dg13/efffefcfffag",
  "146/bg10/eag10/efffffeg47/eag39/dfeg15/dg17/dfdffedfeg17/dg23/dffffffffeg35/afeg17/eff",
  "fbg11/bg31/eg21/bg36/dg10/cdfdffddfcffedg28/eg11/dfefffdfffffcfffbfffffbg136/eg11/eg14",
  "/eg11/eg21/bg25/eg43/eg13/efffefffefffeg23/eg15/efefffffffefeg46/9dfffffffffbfffffbg13",
  "/dg11/dg16/bg12/dfffbfdfffbbg19/dffffffffafefffffdfffcfcffffffdffcff8ff8ffaffdg14/dfff",
  "fffffdg13/cdffcfddg32/dfffffcfffffffdfffdfffffefefffdg25/dfeg27/cfffcfdfeg25/dfffffafe",
  "fffffffffabffff89dffffdg10/dfdg10/9g22/dfcfffffffffbfdfffbbg30/eeg10/efefffffffeffeeg2",
  "3/efffffffefffffffeeefffefeg34/9fffdfffffffbfffbg11/dfdffffffeg22/beg14/bfbg18/effbg24",
  "/dg10/ddfffdddg16/dg28/dg23/dg37/eg17/efffffffeg23/eg15/efffffefeg55/afffffadfdffedfcg",
  "21/dg28/eg44/dfffdfffffdg17/dg49/dg68/eg29/efffffffefffffefffffffffeg26/dg24/eg47/efff",
  "ffeg70/dg12/eg17/eg16/eg11/dffffffeg153/eag23/baffffeafffffbg22/bbfffffffffcfefffcffff",
  "fdffffffff"]

/-- Packed bitset 26 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask26 : Nat := sunMask% [
  "g147/eeffffefbg10/bg30/afffffffffefeffffag18/bfffffbg507/eg15/8fcg15/ddg36/efffedcfffa",
  "g35/cffcffffffffeg36/dfcg12/efffffefdfffefffffffdg38/ag47/ag17/bg69/dg64/eg37/efffffdg",
  "11/eg46/dffffffdg11/dg28/dg12/cfbfffffffddfdffffffffdddg28/dffffffffbfdfcfffdfffffcfdf",
  "bg154/eg47/eg26/eg41/efefffffeg11/eg31/eg15/efefffffffefeg47/dg41/dg16/dffffffdg11/dg4",
  "1/cfffffeffffffdg10/dg18/dg22/cfffffdg39/effeffffefffffffffefeg30/eg16/eeg14/efffeg44/",
  "bffffbg30/bg34/bfffffbbg149/dfeg15/dfdg27/bfaeg14/df8g18/effbg77/dfdfffffffffdffffffcg",
  "15/dg37/eg17/eg16/bg14/effffffffbefeg11/eg55/efffff9dg49/cffffffffcg36/dfffffffcg47/ef",
  "ffffffffdfdeg16/dg106/efffffefffffffffeg35/cdg14/efcg42/dfdfffffdg14/eg56/dg30/eg10/df",
  "ffffdg11/dg160/e9ffffeg24/bg29/9g10/cg11/dffffffff"]

/-- Packed bitset 27 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask27 : Nat := sunMask% [
  "g147/edffffefbg10/bfffff9g24/afffffffffefefffeg19/bfffffbg507/eg11/efff8fcg15/dfdg11/d",
  "g23/efffcfefffag24/dg10/cffcffffffffeg14/cg23/dg12/efffffefffffefffffffdg38/affffffbff",
  "fffeg17/ag16/bag11/affffag39/dfefffdg23/dfffffffdffedfeg17/dg32/eg25/dfffffffffafeffff",
  "fdg11/efffbg11/bg37/dg11/dfffbg23/ddg14/bfffffffddf9ffdffcffcdfeg27/dg10/dfefffdfffffc",
  "fffbg142/eg11/eg14/eg11/efffeg43/eg43/efffffeg11/eg31/eg15/efefffffffefeg46/9dg29/dg11",
  "/dg16/bg12/dg10/bg19/dffffffffbfefffffcfbfffefffffedffdff8ffdffeffdg14/deg21/cfffdfddf",
  "fffffbg31/effeffffeg43/eg15/eg15/efffeg31/efefffffffffebffffag55/efffffffffbfffffbbg28",
  "/bfeaffffefffffefefffffffeffeffbg21/efffffffffefffffeeefffefefffffffbg26/9fffdfffffffb",
  "fff9ffbffffffffdf9g29/bag11/bffbfbg18/effbffbg14/dddg16/efffffeg16/dg19/dfffffffffdeg2",
  "1/dg37/eg17/eg31/eg23/eg11/eg22/eg20/efffffcdffffcffcg41/effffffffcg36/dfffffffdfffdg2",
  "3/dffeg26/dffeg16/dg68/eg37/efffffefffffffffeg35/eg17/cg42/dg16/dffdffcg56/dg12/eg17/e",
  "g16/eeg10/dffffffeg153/ecffffeg24/eafffdfbg23/afffffffffcfefffcfffffdfffffffb"]

/-- Packed bitset 28 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask28 : Nat := sunMask% [
  "g147/edg17/bg11/bg18/ag16/9g17/9bfffffbg507/efffffffff8dcfffcfcg15/ddg22/9dg16/efcfff8",
  "g157/eag16/eg30/eg17/bg69/dg11/dg43/cfffdfdffeg37/efffffdfffffdfffffeg47/eg17/dg28/dg1",
  "2/cfffffffffcdfdffffffffdddg27/edg10/dfcfffdfcdffcfdfbfffffbg148/eg47/eeg22/effeg41/ef",
  "efffffefffffefefffeg31/eg15/efefffffffefeg47/dg41/dg35/dg35/efffffcfffffcffffffdg10/db",
  "g17/dg22/ccffffdffffffag32/efffffffefffffefffefeg63/efffeg25/dfffffbg11/bbffff99dg15/d",
  "g12/9g22/dfdfffffffffbfdfffbbg151/bg15/dfdg29/beg14/bf9g18/effbg36/dfffdddg21/dg12/dfd",
  "ffffffffddffffffdg53/efffffffffbfffffffeg15/bbg14/eg79/adffff9dg49/cffffffffcg174/bg46",
  "/efffffffeg15/eg35/dfeg15/efeg15/ddg22/ddfffffffdeg13/eg56/dg30/eg16/dg11/dfffffeg154/",
  "e9ffffeg54/bg10/cdffffcfffffdffffffff"]

/-- Packed bitset 29 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask29 : Nat := sunMask% [
  "g147/eeg40/eeg16/eg60/effbfffffefffffbffdg14/bfffffaffcg32/effcffffffffbg389/dfecffeg1",
  "3/eg15/dddfffcfecg28/eeffeffcffefeg33/9bf8bfffffffebffff9ff9g11/bbfffffffcffabg23/bfcg",
  "11/9ff9bg31/bffbffbg11/dfdfffffffff9ffbg27/dfdfffddg48/efffffdffeg11/eg53/effcfffffcff",
  "eg48/bg53/dg47/dfeg10/cfbfffffffddfbffffffffddg13/bbg14/dcbfffdffbfefefffcfffffdfcbbg3",
  "2/9e9g15/9cbg22/e9g22/dfffffdffffdfdffffebg35/eg38/eg32/effeg41/efefffffeg11/efeg19/ef",
  "eeeg15/efefffffffefffffefffffefeg150/eg10/cfffffeffffffdg23/bg28/ceg10/c9g30/efafffbfa",
  "fffafffffffag45/ag19/afffafbfffbg145/abeabfffefffffeg15/bfffbfffffffabfbg15/bebffffffb",
  "g13/bffbffbg23/dffeffcdfcg14/9df9eg13/9fffff8ff8ag17/ag13/cdfeff8fffefffffbg28/dg38/df",
  "fdg15/ddg21/dfffffffdg28/bebbfffefafefffffbbg13/bbffbffffebefag14/bffafffffffefffeffff",
  "fffafffbg43/ebffffdddg12/bffffffff9bfdg26/cfdcffcdg35/dfeeffffcg18/eg14/dg25/deg10/eff",
  "fffcg81/bg17/bg12/eg11/eg27/dfffefcdedffdfffefffffffcfefefffffffdg47/dffdffcffdg30/efe",
  "fffffefffefefffffcffdg14/dg26/dffffffffcffcffdfffffeg155/efeeffffffeg25/dfdfffdfeeeg17",
  "/efffdfffcfceefffffffcfcffffffff"]

/-- Packed bitset 30 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask30 : Nat := sunMask% [
  "g207/eg543/eg13/eg15/ddffffeg31/efffeg41/9fffbfffffffefffffbg15/bfffffffeg27/bfcg11/bf",
  "ffbg157/eg11/eg53/eg60/bg53/dg47/dg12/cfbg19/ddg29/dffffffffbfffefffdfffffffdfbg32/dg1",
  "8/eg47/dfffffdffffdg82/eg35/eg41/efffffffeg11/eg41/efefffffffefffffeg169/cfffffeg59/cg",
  "45/efffffeg11/eg45/eg296/dg44/eg17/ag29/bg86/dg66/eg10/bg17/bffffffffeg14/bffeg11/eg55",
  "/ebg58/cfffffcdg35/dg41/dg156/eg45/cdg16/efefffffffffdg47/dg376/"]

/-- Packed bitset 31 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask31 : Nat := sunMask% [
  "g271/bg29/bg53/bg425/ddffffdg95/bg23/dg29/dg11/bg41/bg60/ddg184/bg53/dg60/dfbg50/dffff",
  "fdffbfffffffdfffffffdfbg50/bg48/dfffffdffffdg408/dg65/dg11/dg411/bg17/bg27/bg14/dffffb",
  "fffffffffbg67/dg18/dg30/dg37/bfffffffbbg17/bg26/bg23/bg73/dg35/ddg35/dg185/bg52/dg11/d",
  "g23/dg47/dg77/dg35/dfffffdg256/"]

/-- Packed bitset 32 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask32 : Nat := sunMask% [
  "g271/bg11/bg17/bg53/bg425/dfdfffdg77/dg17/bg23/dg29/dg11/dg102/dg185/bg53/dg47/dg12/df",
  "bg19/dg30/dffffffffbfffffffdfffffdfdg34/dg77/dg408/dg77/dg363/bg30/dg62/bg14/dg14/bg67",
  "/dg18/dg22/dfffffffdg37/bffffffffbg17/bg26/bg97/dg29/dfffffddg35/dg41/dg202/ddg28/dg47",
  "/dfffffdg71/dg35/dfffffdg256/"]

/-- Packed bitset 33 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask33 : Nat := sunMask% [
  "g148/eg40/eeg560/eg13/eg15/ddffffefeg29/efffefffffefeg36/abg13/9ffbg12/bfffffffeg27/bf",
  "cg11/bffbbg31/bffbffbg11/dfdg40/dfffffddg57/eg11/eg53/effefffffeffeg102/dg60/cfbg10/bg",
  "23/bbg14/ddbfffdffbfffefffdfffffffcbbg32/dg17/9cg23/eg29/dffffdffffffeg153/efffffffeg1",
  "1/eg21/efeg27/efffffeg169/cfffffeg59/ceg10/cbg32/efffffafffafffffffag65/afffafffffbg25",
  "9/dfffffcdfeg14/bdg16/9ffffffffeag17/bg19/afffefffffbg86/ddg65/efffffffffbbg17/bffffeb",
  "eg27/eg60/bffffddg22/bbg28/cffeffcdg203/bg17/bg12/eg11/eg27/dfffffefffffdfffeg67/dffff",
  "feg35/efffffefffefffffffcg17/dg35/cffeffdfffffeg250/"]

/-- Packed bitset 34 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask34 : Nat := sunMask% [
  "g147/eeg18/eg11/eg10/eefffffefffffffffeeefffeeg41/9ffffdeffafeaffbg11/afe9ffbg11/bffff",
  "feffeffffd9fffffeffffeeffffcfffffffffefffffbffbffbg380/9ffffffffafeaff8fcfffffffff8ecg",
  "10/efaffdfdfffceffffffdfffffefffffeg11/efffeeffff9ff9ff9g18/dg10/8ff8ffcdffffefffff9ff",
  "fbffffafffffabfffffffcffeeffff8bfeffcfffffeeffffbafcfffefffffff9ffbbffdg19/dfffffffffc",
  "f8ffffffbffffffffcdfeffffaffffffafffffbffeffefffdcefffdceffffcaffcd8fffffffffefffffff9",
  "bg20/dfdfffcfeeffdfdffecffffeeffffedffefeffefffefeeg17/efeffceffffffffcfcffeeffeg14/dg",
  "17/bdfffffffffafefffffffffeaeffffacfffbg11/bfdffffeg17/ceffffcffffffdffffeffffbfdfffbd",
  "dg16/dd9ffddceg10/dfbfffffffddd9ffdffbffcffabg19/efccfffde8fffff9bfcfcfffeeffffdfdfbfd",
  "ddg23/cffffdfdffffeg10/ccdfffffefffffffffddffffffcg10/ddg10/ccffffdg40/efffffefeffffff",
  "fffeg16/efffefffffffeffeeffffefffffeeg17/efeg41/eeeefffeeg11/efeffffeg15/efeeffffeefff",
  "fffffeeeefffefefefffffeg30/bg17/bdfbffbfffffbg14/bfffdfbfffffffffdfbg17/bfffdg17/dg16/",
  "df9ffffffffbeeaff9ecfbfffeffffcedef9ffaffdcfeffdddffffffdfffffcefffddg16/cffffefffffff",
  "bbfbdg24/efefeffeffefeg18/eg23/eg10/eeefffeeg39/bfffffeffffeeefffffffffeaffffafefbg13/",
  "bfffffeeffffffffbfffeg10/eefbfeeefffffffffbfffbfbfffbg25/beeaffbeeffffeeg15/beffefffff",
  "ffeefffffffeefefeeeffeeefffeeeefeeefefffffffbffbffbg18/9f9fffdfefffdg17/df9ag23/effffa",
  "affffcefffffaffdf8g18/bfffffbg25/eeffffeeg22/ecg10/dffdfffffdfffffffffcg22/dfdfffdfdg1",
  "6/bg12/effffaefbffbfffffbefaffffffffeffeffbffbffeffefffffefffffffffefaffffffffeffeg11/",
  "bg20/bdfffffeg15/eaffffccdfffcfffffeefeffffffffdffdg10/ddfffffffffcecffffffffefffffffd",
  "dg21/dfffffcffeffefdfffdfffffefffffdfdfffffffffeffeg22/eeffffceffffffffefffffeg11/dg52",
  "/efffffeg37/efffefeg63/ceefffffffffcfffefffffffdfffffffffefffefeffcedeffcfdg14/dffdffd",
  "dg17/dfdfffcffefeeffffefffffeg23/dg15/efeffeeffffdfffffcefcfffeg13/ddg138/ddffffffffaf",
  "ecffafeg15/9ffffffffeaf9fdfbfdffcefffdcefffeefffffdafffcfefffcfefffffff9fdfffdfffb"]

/-- Packed bitset 35 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask35 : Nat := sunMask% [
  "g147/eg31/eg11/efffffefffffffffefeg537/eg15/8fcg15/dfdfffcfffffffdg23/efffeg30/dg10/cf",
  "fcfffdffffefffffbfffbffffaffffffbg11/effff9bfeg14/befcfffefffffffdg38/effffffbg23/afff",
  "ffbfffffefffffefffffeffffeaffffag39/dfdfffdfffffdfdg14/edg13/eeg19/efffeg13/eg37/dffff",
  "fffffefefffffffffefeg21/bg24/dg12/dg11/dfffbg23/ddg14/bfffffffddf9ffdffffffffeg22/eg13",
  "/bfcfefffffffffdg158/eg26/efffefffffffefffeg11/eg19/eg43/eg17/eg31/efffffffffefefffffe",
  "fefffffeg30/bg17/bffbg23/bfffdg11/dfbg17/bg40/dg10/efffffcfbfffefffffedffdffaffdffeffd",
  "g14/defffdg17/cg45/effeffffeg18/eg34/eeg56/efefffffffffebffffafeg21/eg13/eg15/efeg47/e",
  "effffefffffeg15/bfffefffffffeg11/efefefffeefffffeeg19/bg20/dfffdfffffdg17/df9g29/bafff",
  "ffefffffbg29/bg56/dg10/dffdfffffdfffffffffdg22/dg24/bg12/effffbeffffbfffffbeg16/bfffff",
  "fffefffffeg182/dfffffffdfffdg11/dfdg12/eg28/eeg85/eg41/efeg63/cg11/cg11/dg18/dg22/dg10",
  "4/eg170/effcg20/bffffffffeaf9fdfbfffffefffddeg11/afffffffffdfefffffffffdfffffffb"]

/-- Packed bitset 36 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask36 : Nat := sunMask% [
  "g271/bg11/bg17/bg53/bg427/dfffdg95/bg53/dg11/dg36/dg54/dg10/dg208/bg24/dfffffdg22/bg23",
  "/ddg12/dfbg19/dfffbg26/dffffffffbfdg11/dfdg34/dg486/dfbg19/dg25/dg33/bg162/bffffbg17/b",
  "g33/bg139/bg24/dfffffdg62/bg29/bg56/dg10/dg18/dg22/dfffffffdg34/bffbffbfffffbg17/bg26/",
  "bg97/dg72/dg11/dg262/dg30/dfffffdg16/dg30/dg76/dg205/dg45/dfdffffffff"]

/-- Packed bitset 37 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask37 : Nat := sunMask% [
  "g753/dg29/dfffdfffffffdg58/dg13/dfffdg10/bffffffffbfffffbbg16/9bffffdg11/bg21/dg19/dff",
  "fffffffdfdg46/dfffffddfffffffffdf9g39/dfdfffdfffffdfdg53/dg11/dg111/dfffffdg23/dg22/dg",
  "26/bg41/bfffff9ffdg518/dg14/bfdfbg13/9ffbffdfffffffdg12/dffffddg195/bffffbg17/bg15/bg7",
  "3/bg83/bg18/dfdfffdfffffdg19/bg35/dffffffbg29/bg56/dg10/dffdfffffdfffffffffdg30/dg262/",
  "dg11/dg83/dg178/dg11/dg18/dfffffdg23/dg19/dg77/dg176/bg17/bfffffffffbfbfdfbg23/bg29/b"]

/-- Packed bitset 38 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask38 : Nat := sunMask% [
  "g147/eeg41/eg16/eg59/eeffbg11/afeg15/bfffffeg19/efffffefffffffffeg11/bg391/efffeg13/eg",
  "15/dfdfffcg31/efffeg41/9ff8ffefffffefffffbffffffffafffffbbfffffffcffeeg17/efffffafcfff",
  "efffffff9fffbg34/ag23/ag95/dffeg11/eg53/eg60/bg47/dfffffdg47/dg12/dfbg10/bffdfffffdg30",
  "/dffffffffbfdfefffffffffdfdfbg32/dfdg16/effffffeg17/cg22/dg54/eg38/efffeg29/efeg41/efe",
  "fffffeg11/eg25/eg15/efefffefefefffffeg169/cfbfffefffffeffffffaffdfffffdg37/eg13/bfbg29",
  "/effeffeg57/eg55/eg11/ebffffafeg15/bfffffeg25/efbfefeg15/bfffbg25/bfeaffffefffffeg15/b",
  "g11/eg19/efffffefeg13/bfffffbg30/dg19/bg24/eg17/affdg20/bfffffbg56/dg10/dffdg15/dg22/d",
  "g37/effffbeg10/bg17/bffffffffeg17/eg11/eg55/eg11/cg17/dffdg32/eg36/dfffffffdfffdg55/de",
  "g123/efffefeg63/efefffffffffdg30/dedg20/dg98/dg178/ecffffeg25/bfffdg24/dafffcfefffefef",
  "ffffffffdffffffff"]

/-- Packed bitset 39 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask39 : Nat := sunMask% [
  "g147/ecg15/9f9fffffffffdfbdffffffffbefbff9ff9ffffffffbffbff9ffffffffdfffffffffe89fffff",
  "bg147/efffefffffffeg27/efefffffdg17/cg15/efcg275/edffefffefcdcfcfdfcdg14/ddffffefefeff",
  "fffefffffffddffcg11/efefcdffefefeg31/cdfcdfefffffcdffdfdffdg12/dfffffffefffeffdfceg11/",
  "cfffffffcfffeg10/cg27/dffffffeaffffeffffddfffffcg28/dd8fffffffffdfdfffddg24/bg29/dffeg",
  "11/eg53/effcfffffcffeg30/dffffffefffffdffffdcg28/beg22/9efffffdg11/cffffbg23/dg12/cf9f",
  "ffffffddf9ffffffffddg12/eabffdfcdffffffffdf9fffdff9fffefffdfccffffca9ffffbbg19/dffffff",
  "df9bg14/dc9g22/ebbffffabg21/dcffddffffffeaffffffbg145/efefffffefefffefefffeg21/efeffff",
  "fffeg11/efffefefefffffefeg40/dffdfffdfdffddfdg33/dg16/dffdfffdg11/dfdg33/efffffcfffffc",
  "fffffedg29/dg11/bffffcfffffccffffcfffffc8fffffbg26/efffffafefafbbffffafeg28/bg10/bfffe",
  "ffbg16/afffaffbffbg19/dfffff9dff9fffffffbbg16/9dffff9fffffbffffff9ffbg17/bfdfdfdffffff",
  "fbfffbfbbffbg139/dfffffcdfeg14/bdfdg14/9fffffaffaeff9f9dfffffff9fffcff9ffffeg11/afffcf",
  "bbfbg36/dfdddfdg19/dfffdffffffffdfddfffffffddffdffddfdfffdfdg45/efffbfefefafefffabeg15",
  "/bbffffebefefffffefffffffbfffefffffffefffeg49/9fff9f8dffffddg14/bfffffffbfffbg23/dfcff",
  "cffcg167/efffffebg28/ebfffffbg11/bffffffefffefefffffffffefeg27/dfffffcdeddfdfffefffefd",
  "fefeg15/ddffdfefefeg13/ddfdg20/effddg41/cg10/9g11/bdfffffdg10/beg10/9dfffffdffffcdg10/",
  "afffffbg148/e9ffffeg24/bg10/efffffddg11/9ffffcfffffcdffffcfffffcffffffff"]

/-- Packed bitset 40 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask40 : Nat := sunMask% [
  "g147/ecg15/9fbg11/bdg14/9g11/bfffffbg19/9dg513/efffefffefefefefdfcg15/ddg22/ddffcg13/e",
  "fcfffffffeg31/edfcdfefffffcdffdg32/dfcg12/dfffffffdg14/dg34/eag16/eg30/eg74/eg74/dg40/",
  "eg11/cg71/dg28/dg12/efdfffffffddfdffffffffddg17/dfcfffffffffdg12/eg11/df9fffffbg19/dff",
  "ffffff9g71/dffddfffffffag152/efefffffefffffefefffeg49/efffffffefeg40/dffdfffffdffddg35",
  "/dg19/dfffdg11/dfdg33/efffffefffffcffffffdg29/dg22/ccffffcffffffeg32/efffffefefefbbfff",
  "fafeg28/bg17/bg20/afffffbg19/dfffff9dffdfffffffbbg22/dg12/9g24/dg15/bg150/dg17/dfdg29/",
  "bg12/dffbg20/cffbg40/dddfdg19/dfffdffffffffdfdffffffffddffdfffffdg59/efbg23/bbg22/bfff",
  "eg61/dfffdf8dffffddg14/bg35/dfdffcffcg174/bg35/bg11/bg52/dffffffdeddg11/dfefeg15/ddffd",
  "g19/ddfdg66/cg10/9g12/dfffffdg10/bg11/9dfffffdg16/ag160/eg41/dg23/cfffffcfffffdfffffff",
  "f"]

/-- Packed bitset 41 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask41 : Nat := sunMask% [
  "g148/eg15/dg11/dffdfffffffffeg22/dg20/dg517/efffefffffffdfcg15/ddffffefefeg14/dffdg13/",
  "efffffffefeg32/dfedfefffffddffdfdg23/eg21/dfffffffcg42/dfffffffaffffeg11/cg46/dg58/eg1",
  "1/eg62/eg129/bg23/dg12/efbfffffffdffbfffffffffdg12/eabg20/dffbfffefffdffeffffcf9g50/dc",
  "g23/eg29/dffffdffffffeg153/efffffffeg11/eg21/efeg27/efffffeg42/dffdffffffffddfdg50/dff",
  "ffffdg53/efffffcg59/ceg10/cbg32/efffffafffaffbffffag69/afffffbg259/dfffffcdfeg14/bdg16",
  "/9ffffffffeeg17/dg23/cffbg40/dddfdg19/dg24/dffdffdg64/bfffffbg17/bfffffeg89/9dffffddg1",
  "4/bfffffffbfffbg25/cffeffcg222/bg52/dfffffefffffdfffefffefdfefeg67/dg41/eg23/dg29/dg10",
  "/eg259/"]

/-- Packed bitset 42 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask42 : Nat := sunMask% [
  "g147/eeg598/edffefffffdddfffdfcdg14/ddg40/effdffeg35/ddfcffefffffcfffffdffdg50/cg14/cg",
  "35/ag119/dffeg11/eg53/effcfffffdffeg48/dg53/dg23/bg23/dg12/cfbfffffffddfdffffffffddg29",
  "/dffffffffbfffefffdffdffffdabg32/df9g15/dcg53/dffffdfffffffag152/efefffffeg11/eg43/eff",
  "fefefefffffeg49/dffffddg52/dffffffdg11/dg41/cfffffcffffffdg52/ceg11/ag32/efffffefffeff",
  "fffffeg45/eg19/efffeg272/dfeg15/dfdg42/effdg20/effbg40/dddg21/dg24/dffffffdg53/efffffe",
  "fefefffffbbg16/bbg26/efffffffeg59/cdffffddg52/cffcffcg222/bffffffefffffeg39/dfffffcded",
  "g10/efffefeg40/dfdg20/eg45/eg10/dg41/dg23/eg247/"]

/-- Packed bitset 43 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask43 : Nat := sunMask% [
  "g148/eg27/dfbdg14/9g37/9dg165/eg71/eg279/efffefffefefdfcg15/ddg23/dffdg13/efffffffffeg",
  "32/dfcdfefffffddffdfdg30/dfcg12/dg22/dg27/dfffffffaffffeffffdffffffeg28/dfcg71/dffeg11",
  "/eg62/dg153/dg12/efbfffffffdg12/dg17/dfcg18/9fffeg11/cfdg25/dffffffff9g15/dcg30/ag23/d",
  "ffddffffffeag152/efffffffffefffffffffeg57/eg42/dffdffffffffddfdg33/dg19/dfffdg165/efff",
  "ffffefafbbffffafeg28/bg38/efffffbg259/dfffffcdg16/bdg16/dg12/dfdg12/dg23/cffbg40/dddfd",
  "g19/dg24/dffdfffffdfffdg57/bfffffbg17/bg89/dfffbf9fffffdg15/bg35/dfdffcffcg275/dffffff",
  "dfddfdfffefffffdfefeg66/ddg41/eg23/dfffffdg22/9dfffffdffffdg11/ag247/"]

/-- Packed bitset 44 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask44 : Nat := sunMask% [
  "f24cf3fffffff1840af00402f8ce8ff20423fffffff00412f30412f46f66f22622f015e6f0f4f2fffffff2",
  "6623f26f22fffffff64456f00cf2ffffffff84f2ffffffff8486ffffffffc60fffa623ffc456ffa632ff84",
  "02ff9f2fff841fff8cc6fff492ff8f82ffd422ffee66fff4f2ffd4d6fff4f3ffa4f2g121/cf4f6fffffff1",
  "0412fa2412f0461ff20413ff0c12f44456f00413f22f32f00413f804def0f412f20492f26632fffffff004",
  "f2f6445ef004f2f00412f2f6f2fffffff3f62af6f622f2f6aff3f623fffffff2f632f2f623f2ff22f2f622",
  "fff7f7f3f633f2f7a2f2f6a2f6f666fffffff6f676f3fff3f6f66ef854f2g19/44ffff36413f34c82f0443",
  "6f04452f55f77f8440af04fc6fef636f24482f0452afffffff046f3f645f6f0f4f2f04406f024fffffffff",
  "1f48ff82c8ff266aff2e48ff224cff0249ff1359fff2feff1fd9ff024cff0f4dff326aff175bfffffffffa",
  "4fff664dff2fcfff0248ffaeffafffffff98cfaf88f8af8fe8ffa9c8bf89c8afaaefbff8c8fffaffaf8cf8",
  "afc8cfef8ff9afa8f8bf8ccaafaaebef88cfafefffff88cfaffffffff04f2fffffffff513ffffffffce8ff",
  "f0403ffcc8aff041affffffff2ff2ff0402ff04f7fff412ff0482ff6422ff2622ff04f2ff4456ff05f2ff0",
  "416f804f2ffffffff0f42f00442f04e4ff2f443f2044af406f6f00442f00f62fffffff115f7f0f45ff20cc",
  "6f4c567f2266ff00cf2f7f456f0f4f2fffffff244fffffffffbcc8ff6ff6ffacefff3551ff2440fff66fff",
  "3551ffacfaff2f40ffa44cff2fc1ff24f8ff2442ff2662ff355fff7c4fff244fffacc8ffc8efag13/c9e8a",
  "feeeaff62603f44f02f62632f546d6ff4f66f4060ff517d7fffffff606c3f456f2feffaaf406f2f74656f4",
  "06f2f44602g121/737f3fffffff7f722f62722f6672ffeafabf72726f62732f62f22f6af22f6272ffe27e6",
  "f6f733f627a2ff67f2fffffff637f2f66776f62ff2f63f62f337f3ffffffff0422f20622ff46aff31533f2",
  "0ff2ff0432f004a2f01f22f0062ff004e6f0f472fa9cbaf8ceeff66666f004f3fe4476f014f3ffffffff45",
  "fafffffff99daffffffff667aff3158bfffffff667fef0258aff0faaf4f5fef005cef0f5daff058af0ffea",
  "f227eafffffff655defa8dfef0058af006f2fffffff12c42f22622f0460ff284f3f004ffff4416f02402f0",
  "0f22f0044ff805c6f2f612ff0482f04426fffffff0f4f3f64556ff37f3fffffff004fafffffff9f55bf0ff",
  "5af04f6ffa8ccbf00fcaf0f45af0044afffffff0044ef444cff0f45af315dbf0446bf2266ff226faf6445e",
  "f004faf0044aff04f2fffffff10432f08f76f2463ffb8cbbf00432f00432f08436f22f3ff0843ff004f6f0",
  "ff32f20cf2fdccbafffffff404f2f6c476f004f2f00436fffcfafffffff1f402fffffff1f71ffafc8bf9fc",
  "8afffffff0f402f0ffa2f4f402f0f4c6f0ff1ff2f4c2f0f42ff2f622f8fcfafffffff0f4f2f0f402fef4f6",
  "fffffffd4656fc4c46fccecffe4447fcc446fd455ffc444efc4f66fc644ffd44d6fef676fe54c6fc6467fe",
  "6666fc44f6fffffffc4ff6fc4446f226f3fffffff14402f00422fa672ff20c2bf04482f404f2fffffff48f",
  "22f62627f115d7f9f513f20ca2f8ccebg20/0cf2f00406f224f2fffffff334f2f224f2f276fffa24f3f224",
  "f2f224f2ff2cf2f2aff3f324fff624f6f6fcf6f734f2f375f3f226f3f224f2f764f6fafcfaf624faf4ccff",
  "fffffff7e66ff4c4cffff66ff7c44ff4f4fff4c65ff4c44ff4cf6ff4c44ff4c5cff5fc5ff6c4cff4cc6ffe",
  "eeeffffffffec45ff4ccfff6e66fff04f7fffffff32ff6f004f6f8cf8ff20f07f00606f11517f444f6f00f",
  "66f22626f044c6f0f4fff204c6f05c26f22626f404fff6f456f104f7fff606fefffefffffff3f722f2ff32",
  "f2f72ff7f767f2ff32f2f732fffffff2ff22fff7a2fffffff2f7f2f2f7f2f2f7effaf762f2f7f2f6f776f2",
  "fff2faf72aff05f3fffffff10d0ffff503f267ffff8d8bf227b3f0851fffbd8bf00f23f01503f115f7f8f5",
  "13f20d8bf04523f22723f005fff64557f005f3f40f23ff04g16/240g10/d8fff04ffff0f9fff551fffff3f",
  "ff559ffffdcffff4ffff04ffffccafff3eefffccffff445fff05ffff140g122/015g15/29f02f0570ff215",
  "03g13/23722f01f22f01582f015c6f4f556f21da2f05522fffffff115f2f65556f255f3f81d02"]

/-- Packed bitset 45 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask45 : Nat := sunMask% [
  "f004f3fffffff10402f00402f8ce8ff20403fffffff00412f00412f44f66f22622f005c6f0f4f2fffffff2",
  "6623f22f22fffffff64456f004f2ffffffff84f2ffffffff8402ffffffffc60fffa623ffc456ffa632ff84",
  "02ff8f2fff841fff84c6fff412ff8f82ffc422ffe666fff4f2ffc456fff4f3ff84f2g121/4f4f6fffffff1",
  "0412f00412f0461ff20413ff0412f44456f00413f22f32f00413f004d6f0f412f20492f26632fffffff004",
  "f2f64456f004f2f00412f2f6f2fffffff3f622f2f622f2f62ff2f623fffffff2f632f2f623f2ff22f2f622",
  "fff7f7f2f633f2f7a2f2f622f6f666fffffff6f676f3fff3f6f666f044f2g19/04ffff24413f04402f0441",
  "2f04412f55f77f04402f04fc6f2f632f24482f04522fffffff044f3f645f6f0f4f2f04402f024fffffffff",
  "1f48ff0248ff266aff2248ff0248ff0249ff1359fff2faff1f59ff024cff0f49ff226aff175bfffffffff2",
  "4fff664dff0f4fff0248ffaaefafffffff98cfaf88f8af8ce8ffa8c8bf88c8afaaefbff8c8fff8ffaf88f8",
  "af88cfef8fd9afa8f8bf8ccaafaaebaf88cfafeeffff88cfaffffffff04f2fffffffff513ffffffffce8ff",
  "f0403ff8c8aff0412ffffffff0ff2ff0402ff04d7fff412ff0482ff4422ff2622ff04f2ff4456ff05f2ff0",
  "412f004f2ffffffff0f42f00442f0464ff2f443f00442f004f2f00442f00f62fffffff115d7f0f45ff204c",
  "2f44567f2266ff004f2f6f456f0f4f2fffffff244fffffffffbcc8ff2ff0ffacefff3551ff2440fff44fff",
  "3551ffacfaff2f40ff244cff2f41ff24f8ff2442ff2662ff355fff644fff244fffacc8ffc8efag13/c8e8a",
  "feeeaff60603f40f02f62632f44656ff4f66f4060ff517d7fffffff60683f446f2feffaaf406f2f64656f4",
  "06f2f40602g121/737f3fffffff7f722f62722f6672ffeafabf62722f62732f62722f62f22f6272ff627e6",
  "f6f733f627a2ff67f2fffffff627f2f66776f62ff2f62722f337f3ffffffff0422f00422ff462ff31533f0",
  "0ff2ff0432f00422f00f22f0042ff004e6f0f432fa8cbaf8ccaff66666f004f3f64476f004f3ffffffff05",
  "fafffffff98d8ffffffff267aff2058bfffffff667fef0058aff0faaf4f5fef005cef0f59aff058af0ffaa",
  "f227aafffffff645def88dfaf0058af004f2fffffff10402f22622f0460ff204f3f004ffff0412f00402f0",
  "0f22f0040ff005c6f0f412ff0482f04422fffffff0f4f3f64556ff37f3fffffff004fafffffff1f55bf0ff",
  "5af0474ffa8ccbf00f4af0f45af0044afffffff0044af444cff0f45af315dbf0446bf2266ff226faf6445e",
  "f004faf0044aff04f2fffffff10432f00f32f0463ffa8cbbf00432f00432f00432f22f3ff0043ff004f6f0",
  "ff32f204b2f8ccbafffffff004f2f64476f004f2f00432fffcfafffffff1f402fffffff1f71ffafc8bf8fc",
  "8afffffff0f402f0ff22f0f402f0f4c6f0ff1ff2f482f0f42ff2f622f8fcfafffffff0f4f2f0f402fcf4f6",
  "fffffffd4456fc4446fccecffe4447fc4446fc455ffc4446fc4f66fc444ffc44d6fef676fe44c6fc4467fe",
  "6666fc44f6fffffffc4ff6fc4446f226f3fffffff10402f00402f2672ff20403f00402f004f2fffffff00f",
  "22f22623f115d7f1f513f20482f8ccabg20/04f2f00402f224f2fffffff324f2f224f2f266fff224f3f224",
  "f2f224f2ff24f2f22ff3f224fff224f6f6f4f6f224f2f375f3f226f3f224f2f664f6fafcfaf224f2f4c4ff",
  "fffffff7e66ff4c44ffff64ff6c44ff4f4fff4c45ff4c44ff4cf6ff4c44ff4c5cff4f45ff6c4cff4c46ffe",
  "eeeffffffff6c45ff4c4fff6e66fff04f7fffffff32ff6f004f6f8cf8ff20f07f00406f11517f444f6f00f",
  "26f22626f004c6f0f4fff20486f04426f22626f004fff6f456f004f7fff406fefffefffffff3f722f2f732",
  "f2f72ff6f767f2ff32f2f732fffffff2ff22fff722fffffff2f7f2f2f7f2f2f72ff2f722f2f7f2f6f776f2",
  "fff2f2f722ff05f3fffffff1050ffff503f267ffff8d8bf22733f0051fff8d8bf00f23f00503f115d7f0f5",
  "13f20583f04523f22723f005fff64557f005f3f00f03ff04g16/040g10/d8fff04ffff0f1fff151fffff3f",
  "ff151ffff5cffff4ffff04ffffccafff262fffccffff445fff05ffff040g122/015g15/01f02f0570ff215",
  "03g13/23722f01f22f01502f015c6f4f556f21582f05522fffffff015f2f65556f015f3f01502"]

/-- Packed bitset 46 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask46 : Nat := sunMask% [
  "g134/ccdg11/5fffbf7ffffdg10/ae33fffffffff4ffff8fdefffffaff8fffffdf33ffeffffff7fbfff4de",
  "g145/7fffffafcfff3g13/dfffffffff6f6fffffffff6fffffefffffff5fff7f7g21/6f5g27/7feefffff2",
  "ff7feeff3ffaffffffffaffbffffffff2fffafff6fag10/3ffffffffbfeaafffffeg157/5fcdffe2caff7f",
  "feff6ff8ffefdeffdff9ff737bfff2ffff5fdfff5bffffff4ffff26fff575bfffffffffb5fff6g35/a8faf",
  "f9ffcffb9f9ff9fdabffbfffffafafffaffafcfffffcafffffffbaff8ffff9fdaaffbfbeffdg55/1fffcdb",
  "fff8f9fffffffff2ffefffff7ff4g11/54fffff436ffafbfff15g34/4feff2066ffffffff3fffffacffbfe",
  "effff626eaf20f6affffffff1fffffff7ff60efff5c76fffefefff1ffffffefeg39/eg23/7fffffffffefe",
  "fffefffffffefff7fffff7f7fffffffff7fffff7f6g33/ebfafffffeff73f3ffffffffeafbfffffffff7f7",
  "7fff7fff73ff7ffffffff27fff7f7f2ffffffff37fbg154/e7fffffff7ff7ffeffefffefeffeeg11/ef66g",
  "15/777fe77ffff77f6g44/4cf7feceeg21/cg10/75f77fef6g11/777fedeffffceffffefeeff5dfffff4f6",
  "g26/dfeg11/effbdf9ffffffffeeg11/efaffefffffecfcfffffffffcffffbffefffeg13/dg26/56cc7f62",
  "6aff5f6fff6bg11/df9ff626aff4ffa2f6fcffff0fcffff6bfff24fff55ca6g11/bg31/dfddff7ff7ff5g1",
  "1/ddfeffffffff6f66efffffff4f4feg11/ef757fff5557ffffffff77ffff7f45eg25/d7fffffdffffbf7f",
  "ffffffff9ddfffbdffffff7f7ff7ffffdfdfff99g12/dg16/5ffffff5f7g25/dffc7fffffff1ff5ffaff8f",
  "ffffaffffffff7ff3ff0ffa6fcfffef0ffc7ffff7ffefffff1ff2fffffag38/dfed7ff4f7ffdfefffe5fff",
  "fdfdffffcfdfff767efcff76fcfcfffd7fd7fff676fe54fffdf477g283/7eeeff6c4effffe6ff7fffffefd",
  "ffffdffff6e6fff6cf6ff7f6fff6efcffffc7ff7d5ffffcceg14/ef6g28/6ff7ff05ffffffcfff1fcfffcf",
  "efff9fdfffffffff0f66fff6f6ff4fc6fff5ffff04fffffcf6ffbfffff9dg37/7faffbffff77ffffffffbf",
  "fbbfag11/bff2ffffffag11/2fef7fffbf7effffffbfbfffbfefffeg26/6fcffff5ag15/efbbffaf9fffbf",
  "abff3fa3fff7g11/5f7ffadffff6fffffaffbff7ffffff5d7g32/76eg11/cfffffffffdfdg11/7g11/cfff",
  "fcffff56ffffdcefffffeffffdfffff6g153/affaffbffeffaffag14/6f722f1ff6af1fffff2fff6fff776",
  "fffffff9ff22fffffffff7fbf6ff76g12/"]

/-- Packed bitset 47 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask47 : Nat := sunMask% [
  "g134/dg17/bffffffdg10/beg11/6g16/9fffffdfffffeg12/eg153/bfcfffbg13/dg11/6g29/7g23/7g57",
  "/bg19/eg21/bfeg165/dffffff2g22/dffffff37ffff2g11/bffffff4ffff66g16/bg179/cg17/2g11/4g1",
  "1/54fffff5ffffafffff1g35/5ffffb16fffffffffbfffffbdg11/b6ffff9g11/1g11/1fffffd7g17/eg41",
  "/eg35/eg11/eg11/7g17/6g34/bg11/3g11/ag11/7ffffff7ffff7g11/37fffff7g10/7g179/eg17/eg18/",
  "7g58/5fffffeg23/cg18/7g11/7ffffdg24/7g28/dg16/bg36/dg11/dffffbg48/7fffff27fffdf7ffffbg",
  "17/bffffdg12/0g12/5ffff5dg165/d7fffffdffffbf7g15/bdffffff7ffff7g24/dg16/5ffffff7g39/bf",
  "ffffbg101/dffffffcffffdfefffffffffdffffffcfffff7ffffdg11/d7ffffff6ffff54fffff4g316/dg1",
  "1/cg11/eg17/cg53/0g11/3fffffcfffff9g11/0ffffff6ffff5ffffff5ffff04fffffcg10/9g40/bfffff",
  "ff7fffffffffbfffffbg37/7fffbf7g46/7ffffffdg16/efffffafffffbg12/7g22/7fffffafffff7g65/d",
  "g35/deffffdcg17/eg153/bg11/bg23/dfffffbg23/bg34/"]

/-- Packed bitset 48 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask48 : Nat := sunMask% [
  "g148/5g22/e77fffffffff6g13/aff9fffffdf33ffeffffff7fbg271/7ffffffff3ff7fefff3g11/affbff",
  "ffffff6fffafffffeg10/bg10/ebag163/5fcdfffbcafffffeff6fffffefdeg15/2ffff7g13/5ffff66g17",
  "/5fff6g41/dffcfffdffffdffeg11/effffffbfeg14/baffcfffffffeeffffbeffdg59/efffffag11/2ffe",
  "fffff7g14/76fffff636ffafbfff37g34/4fffff0g17/cfffffefffff7ffeff0ffag16/7fff9fffffcf7ff",
  "fefffff1g48/eg23/7fffffffffeg17/7fffffff7fffffffff7fffff7g35/ebfafffffefffbg10/eafbg33",
  "/ag17/bffbg154/effffffff7ff7ffeffffffefffffeg11/eff6g15/77ffeg54/4cf7ffceeg21/cg30/77f",
  "ffdfffffceg11/dfffffff6g26/dfeg11/effbdg10/eeg11/effffeg18/dfffffffeg17/dg26/76fd7f626",
  "eff5f6fffebg16/676eff4fffff6feg11/7bffff4ffffdeaeg11/bg37/7ff7g26/6f66efffffff6f6feg13",
  "/7f7fffff77ffffffff77ffff7ff7g27/7fffffdffffff7fffffffff9fdfffbdffffff7g46/5g34/dffeff",
  "ffffff7ff7ffaffffffffag14/4fffefefffeg13/effffffff6fffffbg40/ed7ffff7g23/dffff7fefffff",
  "6fffeg11/7fffff4fffff6f7g284/eeeff6f4fffffeeff7fffffefdfffffffffef6fff6effff7f6g11/dff",
  "f7f5ffffceeg14/eg30/efffff0g11/1fffffcfffff9g11/0ff6fff6f6fffffffff5ffff04fffffef6ffbf",
  "ffff9dg39/afffffff7g37/ag11/afff7fffff7fffffffbfbfffbg39/5ag15/efffffbf9fffffeg10/7g11",
  "/5g10/efffffaffbff7fffffffd7g32/7feg21/dfdg33/5fffffdfeg170/affafffffeg20/ef766fdfffaf",
  "bg13/77eg10/22fffffffff7fbfeff76g12/"]

/-- Packed bitset 49 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask49 : Nat := sunMask% [
  "g152/bffffffdg11/eg11/6g16/9fffffdfffffeffffff7g159/bfcg17/dg11/6g23/7fffff7g81/bg19/e",
  "g23/eg165/dfcffff3cg28/77ffff2g10/dbffffff4ffff66g16/b7g39/bfffffdg41/dg90/cdffff8g11/",
  "2g11/4g11/54fffff4ffffafffff17g34/5fffff06g16/cfffffeffffffeffff0g11/1g11/8fffffcfffff",
  "efffff9g72/7g23/eg11/7g52/bg11/bg11/ag35/bg197/efffffeg11/eg18/7ffff7fffff7g47/5dffffe",
  "g23/cg30/7ffffdg17/5g35/dg16/bdg11/eg11/eg11/cg11/dg53/7dffff27fffdf7ffffbg22/dg12/9g1",
  "2/5ffff5dg45/dfdfffffffffdg25/6g11/6g16/57ffffddg46/7fffffdffffff7g15/bdffffff7g46/5g5",
  "2/bg101/dfefffffffffdg25/7fffdg11/dfffffff6fffff4fffff4g287/efffff4fffffeg11/dg11/6fff",
  "feffffff6g11/cfffff5ffffccg52/0g11/1fffffcfffff9g11/0ffffff6ffff5ffffff5ffff04fffffcff",
  "ffbfffff9g40/bfffffff7g59/7fffffffffbg43/dg16/efffffbg11/3ffffff7g11/dg10/7fffffafffff",
  "7g41/7eg22/dg35/5fffffdcg207/dg64/"]

/-- Packed bitset 50 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask50 : Nat := sunMask% [
  "g148/5fffbffffffdg10/be33fffffffff4g13/aff9fffffff33g292/2ffffeeg14/affbffffffffafffff",
  "ff7g12/3ffffffffbfeag164/dg29/dffffffbfffff3ffffdfdg11/4ffff76fffdf7g10/bdg184/bg11/3f",
  "feg20/76fffff636ffbfbfff3g35/5fefff566g14/adffbfffffffeb7ebfa9ffag19/e9ffffff76g16/efe",
  "g39/eg23/7fffffffffefeg11/eg11/7g17/6g33/effafffffefff3g10/ebfbfffffffff7ff7fff7g16/37",
  "fffff7f6ffffffff3ffbg181/eg15/6g15/777feg54/5ff7fedeeg21/dg16/ef6g11/777fedffffffeffff",
  "fffefffdfffff4f6g26/dg17/dg47/dffffbg20/dg26/dffcffeffag23/9ffeffaffcfffffefdg12/bffff",
  "dfffdffeg44/dg11/dg11/ddg22/cf4feg14/57fffdf7g10/7ffffff4feg26/7g10/bf7g15/bdffffff7f7",
  "fffffffffdg17/dg16/5ffffff5f7g37/bff7g23/3ff9g23/efffffdff6g44/dffd7ffdf7ffdg18/dfdfff",
  "7f7ffcfff6fcfcg11/6f6fe54fffff6f7g289/edfffffffeg15/dg10/edg23/dfffffffeg45/7fffff55ff",
  "ffffcfff1fffffdfffff9fdfffffffff1ffefff6g11/5ffff14fffffefeffffffff9dg39/afffffff7ffff",
  "fffffbfffbfag11/bfffffffffeg11/afff7fffbf7fffffffbg38/7fcffff5ag18/bffbf9fffffabffffff",
  "fff7g11/5ffffbdg10/bffbff7ffffff5d7g32/77g22/dg35/57fffffeeg10/dfffffeg153/affafffffeg",
  "20/eff23fdfffaf9g13/776fffffff9ff22g16/76g12/"]

/-- Packed bitset 51 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask51 : Nat := sunMask% [
  "g123/ef6g21/e5ffffef3ffff7g12/ag10/3fffffdeffff9affffdffffe32g11/eg17/3g241/efeg11/e2f",
  "f6ff26fffffff3fef7fffffff6fe7ff6ffa3fefffeffff6eg10/3g10/eaag55/44ffff7ecf7fffefff44ff",
  "6fefffefffffffecdeef44fc6ffff7effffffffdf7ffffffff46efffeeg10/d7dfffc6cg11/c8fffacaff6",
  "6eeff2fcffff3efff06cg10/efeff3fdfffc7ffffffdffff6eeg16/cfff66g17/effeffffffff9ffff9ffb",
  "bfcffcffb9ffbffffeffffffbffffaffffffbfacfbaffcffeffff9bfeefcfffffeefaefbefceffeg34/1g2",
  "1/efefff4dfeg11/eff6f27ff4ffffffd5eff6dc6ffff26ffefafff6ffeff6g11/7ff7fecffeffffffff0f",
  "5fff0ffaf64f5ff2fff7f6af7ff60ffff6fff2ffcffafffffff75ff7ffff5ffeffdeffcff7feeffff66fff",
  "f7g17/e4cg10/ecfff6fffffefefffffffff66fffff6g16/efffffe4ffffffdfff76fffffcefffffffff77",
  "dfff7eg11/ddfffcceg15/cdfafffffffff7ff3ffffeff77fb3ffffffffcfefffffffff5ff7fffffff66ec",
  "7fffefffeffabf47eg15/55ff7g122/7ff7g10/6fffef7ff66f7ffffffff76ffff66f7ff7ff77feffeef6e",
  "ffffeffeeffff7ffe6ff6ffeff6g13/eeg10/7fff7ff7ff7g13/66e66ff6eeg15/6e76g28/7efefffeffee",
  "efffeffef66ffffeg18/cdg10/9dafffffffffefefff9ffbg11/effffbfffefbafffdfeffcfcefffddag14",
  "/bffbg20/ddffffeef6ffffffff6f5ff76ef2fd4e4fffccf3f76effff5c56f7ff22fdcfeef74d6fffdfd7f",
  "fff1aff7dd7ffcf2ffffffff5fcfff7g19/efeg13/7ff7efe7f6ffefeg15/6ff6efffffffeff6effffefff",
  "fffef7fffffffe6ffefffff6fefef77g17/7g11/7f7ff3bf77f77f7ffbbffff73fbff37f3bffffbfffffff",
  "fbbfbg11/bbf7fff7g13/77g16/77ff7fffffeg10/2ffffffff5ff7ffaffffffffaffffffff6ff6efaffae",
  "f6ff2ff6g11/6ffe6ffff6ffeffeeg19/1fff7fffcf7ffffffff7e5ffffcefffffffff7cf7ffffffff7d5f",
  "fffffeffffeefffd7fffffd6fffffefffcc6fffff7g26/7df7fffef7ffffffff5d1ffffffffe6f6ffa2efb",
  "ff6eg15/ecffffe2ff7fd5fdffffd1bffffffffceeg26/9fdf7g242/5dg10/affff20cfefecfdff31ff7fe",
  "2e2fff1d1ffffffffacfeef2ffb6f75fd7fffdfff66ceffffe26ffffffff6cfff6g35/affbffffffff7fff",
  "fffff7g14/effafffffag26/effeffefffffeg21/7g15/d77g19/4dd5ffffffffcdffff77ff7f55ff7ffff",
  "7fff7ddfffdf7ffeg23/55ff7ff6g17/6g17/7fffffffdg15/7g17/6fffffefefffffefffeg17/7g124/cf",
  "dg15/afffffcfffffafff3g17/3fffffafafdf2fdfffefffdfefffdfefffff2fffffffdfdfefeg11/9fff3"]

/-- Packed bitset 52 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask52 : Nat := sunMask% [
  "g173/bg17/efffffag11/3g11/eg274/2g14/3g11/eg11/efffefffffeg10/3g10/eaag55/7fffff7fff7f",
  "ffffffecffffefffefffffffeddeef74fc6fffffeffffffffdg10/e6eg35/c9fffbeaff7feeff6g11/cedg",
  "10/effff7fdfffc7ffffffdffff6eeg16/cfff66g29/9g13/cffb9ffbffffeg11/affffffbfedfffffeffe",
  "ffff9bfeefcfffffeeffefbeffeffeg34/3g21/efefffeg14/eff7f37ff6g11/6ff6ffff66ffefafff6ffe",
  "ff6g29/0f7fff0fffffff5ffffff7ffaf7fffeffffffff6ffcffeffffffff5ff7ffff7fffffdeffcff7ffe",
  "fffff6g35/effff6fffffffefffffffff66fffffeg16/efffffe4ffffffdfff77fffffcg10/7fdfff7eg34",
  "/effag17/efffffbg11/eg23/cg14/cg158/6ffffffff7ff7ffffffff76ffffeeffff7ff77feffeeg16/7f",
  "fe7ff6fffff6g13/eeg149/dfag11/eg27/efbafffffeffcfceffffdag17/bg38/6f5ff76efafffeefffdf",
  "f3ffffffffdddff7ff22fddfeff75d6fffdfdfffff9aff7dd7ffdf2ffffffff5fcfff7g35/7ff7effff6g2",
  "0/6ff6efffffffeff7eg11/ef7fffffffe7ffffffff6fefef77g29/7f7ffbbffff7ff7ffffffff73ffffbf",
  "fffffffbfffffffffbfbg11/bbg19/77g37/2ffffffff7ff7ffaffffffffag14/affaefeffaff6g11/6ffe",
  "6ffff6fffffeeg39/e5g18/7fffffffffddffffffefffffefffdffffffd7fffffefffcd6fffff7g404/aff",
  "ff20g10/31ff7fe2fffff9dfffffffffacffef3fff6f75ff7fffdffff6cfffffef6ffffffff7eg39/ag77/",
  "eg43/dg22/dddg20/55g71/7g17/7fffffffdg15/7g17/7fffffffefffffeg164/ag33/3fffffafffffffd",
  "fffffffdfefffdfeg15/dfefeg16/"]

/-- Packed bitset 53 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask53 : Nat := sunMask% [
  "g148/7ffffff7ffff7g23/7g23/77g29/7g385/55ffff7fff7g31/55fd7ffff7fffffffffdf7ffffffff57",
  "g16/dfdfffdg19/dfffffffff7ffffff3g22/7fdfffd7ffffffdg27/7g30/dg13/dfffdg26/bffdg13/dbf",
  "fffdffffffffbg44/5g45/7f77ff5ffffffdfffffdd7ffff77g14/7g14/7ffdg11/5f5fff5fffffdf5ffff",
  "ff7ffff7g15/dg11/7ff7ffff5fffffdffffff7ffffffff7g23/dg12/dfff7g17/77g29/5ffffffdg10/dg",
  "10/7fffff7g17/dg17/dg62/dg14/dg17/dg140/7fffffffff7f7ffffffff77g13/7ffffffff7g14/7ffff",
  "ff7g292/dg15/dffbg19/ddfffffddg12/dffffddg56/7ff7fff7f7g23/7g26/7ffffffff7g14/7g30/7g1",
  "0/77ffffbbffff73ffffbfffbg13/bg15/bfffff7g31/7fff7g25/7ff7ffbg29/7ff7ff7g11/7fff7ffff7",
  "g26/3fff7g16/5g18/7g35/7g10/d7fffff7g29/7g26/7f7fff7g23/dfffff7ff7fd5fdfffff5fffffffff",
  "dg28/dfdg244/dg17/ddfffffffff75ff7ff7g17/dg10/75ff7fffffffffdfffffff7ffffffff7g163/7g3",
  "2/ddfffff7ffff55g17/dg28/5dg23/7g17/7g23/7g178/dg57/bfbfdfbg23/3fffffffdg17/dfffb"]

/-- Packed bitset 54 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask54 : Nat := sunMask% [
  "g209/7g289/7ff77fffffff7fff7g40/7g68/7dffff7fff7ffffffffdg22/75fd7g14/dg11/7g37/dfffbd",
  "fff77ffff7g11/dg17/3fdfffd7ffffffdffff7g22/77g29/9ffffbfffbffffdfffdg26/bffdfffffdffff",
  "fffdbffffdffffffffbg44/dg27/dg19/77ff5g11/7ddfffff77ffffffff7fffff7g17/dg11/1fdfff1ffb",
  "ffdf5ffffff7ffbfffffbffffffffbffdg11/7ff7ffff7fffffdfffdff7ffffffff7g23/5g16/7g17/77g2",
  "9/5ffffffdffff7fffffdg10/7fffff7g98/dg14/dg168/7f7ffffffff77g10/7ff77fffffff7g14/7fff7",
  "ffffffff7g284/7fdfff7ffffdffdfffdff7ffffffffdfdff7ff73fddffff75d7fffdfdfffff5bff7ddfff",
  "df7ffffffff5g41/7ff7fff7f7g20/7ff7g26/7ffffffff7ffffffff7g24/7g11/7ffff3bff7f77f7fffff",
  "fff73ffffbg17/bbg14/bg67/5ff7g32/7ff7ff7g11/7ffffffff7g36/7g29/7g10/dg16/dfffffff7ffff",
  "fffffddffffff7g35/7g20/7f7fff7g23/dffffffff7ff5fdffffd5fffffffffdg275/5g17/dg10/75ff7f",
  "f7fffffdg11/dffff7fff7f75ff7fffffff77dfffffff7ffffffff7g40/bg20/7g100/dg22/dfdffffffff",
  "fdg10/55g17/dg35/7g17/7g17/7fffffffdg15/7g17/7g160/dg51/7g43/dg22/"]

/-- Packed bitset 55 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask55 : Nat := sunMask% [
  "g148/7g35/7ffffffefffffefffffffffe76g415/4fffff7ecf7fffefffffffffeg12/ddfff55fd7fffffe",
  "ffffffffdg10/46eg35/efffffefffefefff2fdfffffefff8edg10/effff7fdfffc7ffffffdfffffeg17/e",
  "fffe6g29/dg10/cffcffb9ffbg16/affffffbffdfffffeffeffff9bfeffcfffffffffefbefceffeg34/7g2",
  "7/eg14/eff7f37ff6g13/e6ffff66ffefafffffffff6g29/4f5fff4ffeffff5ffffff7ffefffffdg11/cff",
  "effffffff7ff7ffff5fffffdeffcff7ffefffff6g35/ecfff7fffffefefffffffff66fffffeg23/4ffffff",
  "dfff7ffffffcg10/77dfff7eg34/dffeg23/bg11/eg22/ecg14/cfeg156/6g11/7fffffffff6ffffeeffff",
  "fff7ffefffef7fffffeffeeffff7ffffff6g19/eg150/bg20/bg20/effafffdg11/dfag14/bffbg38/efdf",
  "ffeefefffeefffecfbfffeffffdfdfffffaffdcfefffddffffdfdfffffdefffddg16/cg39/7ff7efeff6ff",
  "efeg18/6g24/ef7fffffffe6g14/7g30/7g10/7g11/73ffffbg35/7fff7g13/77g37/3ffffffff7ff7ffbg",
  "17/eff6ffbffaef7ff3ff6g11/6ffe6ffff6fffffeeg40/5fffffeg12/7g10/dg17/7ffffff7fffffeffff",
  "c6fffff7g55/eff7ffe6effff6eg15/ecfffff7ff7fd5fdffffd5fffffffffcg287/efffffccfffeffdff7",
  "5ff7fe6effffdddffffffffecffefffffff75fd7fffdfffffceffffef6ffffffff6cg75/eg41/eg44/77g1",
  "9/cfdfffffffffcdffff7fffff55fffffff7fffffdfffdg53/7g17/7fffffffdg15/7g31/eg170/eg33/af",
  "bfdf3fdfffefffdfeg11/2fffffffffdfeg18/"]

/-- Packed bitset 56 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask56 : Nat := sunMask% [
  "fbg18/eefeffeefffbbffbg20/effeg13/bfefag11/bfbeffag26/ceg22/cg12/5g11/ef7ffffffffb6fff",
  "fdff7fffffbff9fffffd7f3ffeffffff7fbg141/4f7fffffff765ffffecffffeeg10/5dffffcffff7f6fff",
  "f7fffff7ff7ffcffff7f6ffff67ffff66f7fffffff777fff77g16/bfefbfffffff7fffffffff6fffefff3f",
  "ff7fffffffbg15/2fffefefffffff3g13/efag55/7fffff7fff7ff7fffffcffffffefeg13/75ff7fff6fef",
  "fffffff47fefffffffff7fff77ff6g14/66fffffffff5f4ffffbcfff766fff7fffff7fdg10/77ffff2ffff",
  "7fffff5fffffdf4ffff66g17/5fff77g16/beg10/ddffffbfffafdffffff9ffbfdg21/bffffffffcffefff",
  "ffaff8ffffffffefbaffefdcffeg20/37f7g26/7fffffcdffff8g11/3ffeff3ff7ff4g11/04fffff6f6ffa",
  "fffff05feff7g17/8ffaffffffff4fffff06ffff4efffffff7ff8fffffefffff7ef6ff0ffaffffffff5ff7",
  "fff6ffff8fffffcff7ffefffff0g23/55g10/effff7ffffffcefffffffff767ffffefffff77ffffcg11/6f",
  "fffffcfff75fffff46fffffffff7d5fff7g18/cffbg14/9g11/bffbffffffffag11/cg11/dg11/8g16/d8f",
  "fbg140/77f7fffffffff7fffffffff7eg10/76fffffeffff77ff6ffeff6g13/7f7ffff77ffff67f6g32/37",
  "f7g14/2efeff66g16/cg14/7ff3g12/6feff9fffffceffffeffeff4dffff7ff6g14/cffbfffffffddg11/e",
  "ffffbg12/eg11/cffafffffefdcffefffffaffdffffffffefbfffbg11/eg14/d6f6fffffff76fffff26f2f",
  "566ffff9ff3ffffffffdffff776f7fd5ff6f736fffddffffff6faff24ffff4g10/5f5fbg19/bf6feffffff",
  "fff7fff3fffaff7g22/7f6fefffffff7f6fefffffff3fffbf737ffff76fbfbfffff3b7fag20/37g10/7g11",
  "/77g10/37fffbfffffff7fffffffffbbg82/5fffffbg27/ef7fffef7fffff1fffff7g11/bg31/4f7ffffff",
  "fff6fffffff6g11/7g15/7fefffffefff7fffffff7fff6fefff4fffff6f7g392/04f7ffffffffeffff30ff",
  "fffcffff31ff7ff07ffff9g11/0ff6f376f6f74ff6f3f4ffff04fffffef6ffbfffff15g25/efffffff7f7f",
  "ff3fff6fff7g37/bfffffffff7fafffffffff7fffbfffbfbfffaf7fff6g33/5fbg11/bffffffff9g11/3ff",
  "3fff7fff55ffffdf5fbffffffff7ffbffbffbf55ffffffff7g14/3g17/3g17/3fffff9fffff7g11/7g17/1",
  "fffffdg11/dg142/df7g23/7g23/7f6fffff6g11/7fdf7feg19/df7fefffff6g12/"]

/-- Packed bitset 57 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask57 : Nat := sunMask% [
  "g122/ceg22/cg12/dg11/eg11/6ffffdg11/9fffffd7ffffeg150/4g17/cfffffeg11/dg11/6g29/7g41/e",
  "g27/3g11/bg15/afffeg23/eg63/7fff7ffffffffcffffffffeg13/75ff7fffefeffffffff57g11/7g22/e",
  "efffffffff5fcffffbcfff76ffff7g18/77ffff2ffff7fffff7fffffffcffff66g17/7g22/eg16/bg12/df",
  "fbg23/bffffffffcffffffffaffcg14/effdg23/bg29/7fffffcdffff8g11/3ffefffff7ff4g11/76fffff",
  "6ffffafffff17g22/8ffeffffffff4fffff0fffff4ffffffff7ffcfffffeffffffff6ff0ffaffffffff5ff",
  "7ffffffff8fffffcfffffefffff1g72/7g23/efff7fffffff7fffffffff7f7g262/77g21/7eg11/efffffe",
  "g11/eff6g20/7fffff6g53/6g23/cg14/7g20/dfffffeeg10/5g23/eg11/dg16/bg12/eg11/effbfffffef",
  "fcffefffffbffdg41/d6fffffffff76fffff26fff5f6ffff9ff3g15/efffdfff6f7feffffdg11/24ffff4g",
  "36/6feg13/7ffffff7g24/6fefffffff7f6feg13/777g40/37g10/7g12/7g15/bfffffff7fffffffffbg83",
  "/7fffffbg33/ef7g11/7g43/4g11/eg35/7fefffffeg11/7fffefffff4fffff6g394/05g10/effff30ffff",
  "fcffff31ff7ffcfffff9g11/0ff6f3f7f6f74ff6ffffffff05g10/bfffff9g40/bfffffff7g37/bg11/bff",
  "fffffff7fffffffbfbfffbg39/dg13/bffffffffbg11/3ff3fff7g11/dfbffffffff7fffffbffbf77g23/7",
  "g17/7g23/dg35/5fffffdg154/df7g47/7f6fffff6g17/eg42/"]

/-- Packed bitset 58 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask58 : Nat := sunMask% [
  "g209/7g301/7g113/7fffff7fff7ff7fffffdg22/75ff7g14/dg16/77ff7g27/dffffbdfff77ffff7g24/b",
  "ffff7g13/dffff7g18/dfff77g29/dffffbfffbffffffffdg26/bffffffffdffffffffbg13/bg60/7g11/d",
  "g20/7ff5g11/7ffffffff7ffffffff7dffff7g17/dg11/5fffff1fffff5ffffffff7ffbg14/7ff9ffbffff",
  "ffff5ff7g14/dff7ffffffff3g23/5dg15/7g17/77g17/dg11/7ffffffdffff7fffffdg10/7fdfff7g113/",
  "dg167/7g11/77g10/7fff7g26/7ffffffff7g50/3fffff7g17/dg53/7g155/7fffff3ffffdffffffdff7ff",
  "ffffffdg10/ddffff77fffffdffffffffbff7dffffdg10/5fdg39/7ffffff7g22/7g29/7g17/7g24/7g11/",
  "7g11/7g11/3ffffbg17/bbg82/5g35/7fffff7g11/7g75/7g35/7fffffffffdfffffff7g392/7dg15/31ff",
  "fffdffff75ff7ff3fffff9g11/9ffff3fff7f75ff7ffffffff7dfffffff7ffffffff3g40/3fff7g53/bg13",
  "/bfffbfbfffbg39/dg22/dg22/75g28/77g23/7g17/7g17/7g23/7g17/7g160/dg51/7g43/dfffffffff7g",
  "12/"]

/-- Packed bitset 59 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask59 : Nat := sunMask% [
  "g26/eeg28/effeg13/bfffag13/beffag26/cg23/cg24/eg16/dg11/dfffffdfffffeg167/ecffffeeg16/",
  "cffff7feffff7g11/cffff7ffffff6fffffeefffffffff77g34/7g17/7g27/eg13/3g13/eg63/7fff7ffff",
  "ffffcffffffefeg13/75ff7fffffeffffffffcg35/eg10/7feffffbcfff76ffff7g18/7fffff2ffff7ffff",
  "f7fffffdfdffff6eg40/eg11/dffffbg12/dg26/bffffffffcffffffffaffcg10/beffeg56/7fffffeffff",
  "fcg11/7ffefffff7ff4g11/7eg10/efffff7g23/8ffeffffffff4fffff0fffff4ffffffff7ffefffffefff",
  "fffff6ff0ffaffffffff5ff7ffffffffdfffffcfffffefffff3g23/5dg10/eg23/efffffefffff7fffffdg",
  "18/dfff77fffffcg10/7g288/eg11/efffffeffff77ff6ffeff6g13/7ffffff7fffffeg53/2g23/cg14/7g",
  "17/effdfffffeg11/7g143/dg10/76fffff2ffffdfeffffdff7g15/efffdfff6f7ffffffdg11/7dffffcg1",
  "0/5g27/eg13/7ffffff7g22/7fefefffffff7fffeg13/7fffffffeg34/7g11/7g11/7g16/bg17/bg83/5g3",
  "5/7fffff7fffff3g17/bg81/efffffeg11/7fffffffffcg400/1dg10/effff30fffffcffff75ff7ffeffff",
  "f9g11/0ff6f3fff6f75ff7f3ffffff5dg10/bfffffbg40/bg45/bg11/bg13/bfffbfbfffbg39/dg22/dg11",
  "/7ff7g37/77g23/3g17/3g23/bfffff7g29/7g160/dg51/7fffff6g13/dfffeg42/"]

/-- Packed bitset 60 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask60 : Nat := sunMask% [
  "g123/eg47/eg16/dg11/dfffffdfffffeg270/efffffffff7g17/3g27/efffffeg21/efag61/7fff7fffff",
  "fffcffffffefeg13/75ff7fffffeffffffffdg35/eefffffffff5fcffffbcfff7fefff7g24/2ffff7fffff",
  "dfffffffdffff6eg17/dfff7g18/eg16/bfffbfdffffffdffbg23/bffffffffcffffffffaffcffffffffef",
  "feffeg62/efffffcg11/7ffeff7ff7ff4g11/4cfffffff6ffefffff7g26/effffffff4fffff0g14/7ffeff",
  "fffeffffffff6ff0ffaffffffff5ff7ffffffffdfffffcff7ffefffff3g100/7g17/7fffff7g258/7g22/7",
  "g12/efffffeffff7fff7ffeff6g20/7ffffffff6g32/7g17/eefffffeg16/cg32/effdfffffeeg10/7dfff",
  "ffffeg14/cg11/dg16/bg12/eg11/effafffffeffcffefffffag29/eg14/defffffffff76fffff2efbfdfe",
  "ffff9ff3g15/efffdfff6f77ffffddffffffffaff6dffffdg10/dfdg23/efeg13/7g29/7fefeg11/eg13/7",
  "fffffffefffffffff7g24/7g11/7g28/bg18/bg82/5fffffbg27/efffffef7g11/7g43/cg11/eg19/7g17/",
  "efffffeg11/7fffffffffcfffffef7g392/5dg10/effff30g10/31ff7ffefffff9g11/0ff6f3fff6f75ff7",
  "fffdffff4cfffffef6ffffffffbg26/eg13/bg45/bg11/ag17/bfbfffbfffffeg33/dg53/dg22/7fffffff",
  "f7g14/7g17/7g41/7g17/7g160/dg51/7fffff6g17/eg19/dfffffffff6g12/"]

/-- Packed bitset 61 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask61 : Nat := sunMask% [
  "g148/1fffffffffd7f7ffffffffd613ffbf3ffff6g13/2ff9f9fffd632fffefffff6f3fffffffff7f3g259",
  "/7f62afffffff2feaff3g13/73ff6ff67f2fff2f6f7feg10/37faf7b3f2f6a2g13/6f67ffbfff3g139/5f4",
  "fffbfffffff6fff2fffff234fff035g10/3ffff5fdg11/5ffff36fff1g12/b4fff676fff2g23/d9ffaffff",
  "fff9ff8ffa9ffffcfffafaffffffdf8ffffffbfcfffeg10/9afa9f8bfcffeeffffbeff9ffafefffffcfffe",
  "g21/733fffffffffeag10/efaff37g10/3ff2fffefbg11/eff76a2fff622ffbeafff36faff76ffffbff2g2",
  "0/1f66ff5f5ffffffff2fffff21ffef55ffff05f46f01f66g16/5ffa9fdef5dff7ffbffff11ff6f7fffff8",
  "fff6g21/cfff7fffffafefffffffff3f7fffff7fff3f7fffffffff2f4g11/dfff3fffff2f7fffffefff3f5",
  "fff7f4fff2f5g30/bfffffffff3g10/63f3ff556ffff5f66g20/16c3f4d7f6fffffffd16f2f7567ff4fff2",
  "g141/76ff7f7fff6f76ffefffff777f6f67f7ffffffff6ff66feg13/773fefffag13/77ff2f6f7fffffffa",
  "g20/54f6ffdffffff6fff75ffff65ff6ff557g28/776fedffeffdffffffefefff4f7fe54fffff5f7g20/df",
  "affffffff7f7aff3dg10/777fff377dfff7faffffdg11/5dfff558ff3ffefffffefffffffff55dffbfdg21",
  "/5ff42f3ffbff2feaff2fffff0fcfffffd1ff0fe0af0ff2ff4fcg12/92fffc82f5fe6efffffff9fcf3f6fd",
  "5ffffff3g19/df5fff7fffff4fffffefffff5g11/4f6fefffffff4f4fefffffffff5fef775g11/efff77ef",
  "ef6f4fff675feg20/76f6fffffff2fefffffffff236f6f01ffff0d6fffffffff4f4g13/af21cf2g13/514f",
  "ffffffff235fbg19/5fd26fffffff3f73ffafffffffdfefffffff0f72ef0ffa6g19/affeef4f76fffffeef",
  "dfdfefffffff0f5f7g21/656ffddffffffdfff5g11/555fff777effff76fff4g11/7f6ff54d6fff6f7ffff",
  "ffff76f6g11/6g19/d5513ff553ffbf73ff31ffff155f3g13/79ffbf7fff7g13/b9dbbfddg23/7df3g21/e",
  "fefff7fffff6g17/7ffff7ef6fffff7fff7g13/6fff7f7fffff7fffefffffefeff77fffffffeg25/7dfdff",
  "fffeff7fffff6fffff6dfdffedfcff6fffff7g18/dfdffedfeg14/efffff7g23/77ff6f35dfff8ffdff31f",
  "fff816f7ff155fffffffff1f76fff6f6fffffffff5ffff14c6f8def6ffbfbfff14fff7f45ff375f7g23/af",
  "bfffffff7fffffffffbfffbfag11/afffafffffafffffffff7fafbf7fbfaf7fffffffbfbfffafffffffaff",
  "fag19/77d5ffff51ff6g11/637f3f4b51fffff9bfffffff4f7g11/53ff63d9bf4ffffffbffbfffffff6755",
  "ff435f3g26/7fdg15/5fffffdfdg11/7g21/5fffffdfffffffefffdfffffdf5fff7g154/af70ffag17/af7",
  "22fcff62f8f7g11/556fefda2faf722fffffffff5fefef55ffefdf7ffffff"]

/-- Packed bitset 62 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask62 : Nat := sunMask% [
  "g148/5g22/e33fffffffffeg13/2ffdfffffff33g286/2efffffffffeeg17/3ffffffffafff2fef7feg10/",
  "37fbf7f3faffaeg15/6g161/efffffffffefffffd7g11/7ffffdfdg11/5ffff76fffdg12/bdfffff6g150/",
  "bg27/3g11/7ffeg20/76f6ffff36ffbfbfff3g35/1f6fff5f7g14/affffff7ffffe7feffa5f6g20/adg11/",
  "bfffff1g48/eg23/7fffffffffefeg21/eg19/6g36/bfffffffff3g10/e3f3fff77ffff7f66g20/77f7fef",
  "ff6ffffffff3ff3g154/7g10/7g15/e7f7ffffffffeff76g15/773fefffag50/5ff6ffdg23/5f7g28/777f",
  "edffeg11/efffdf7ff54g28/dfbg15/dg25/bg21/dffffbg18/dg28/dff4ffbfffffbg20/1ffeff2ff8ff2",
  "ffefdg12/bffffdfffdff6ffffffffbfffffffddg26/dg11/dg11/dg23/cf4fefffffffff7feff77g16/7f",
  "fffff4g28/7ff7fffffffbg11/bfffffbdffffff7fffffffffdfdg15/bddg16/1g37/66fffffffbff7g20/",
  "eff2ff8ffb6g19/efffffcff6ffffffeg40/56ffdg11/7g11/5f5fff7f7fffff76fff4g11/7f6ff54f6fff",
  "ff7g290/dfffffffeg14/edg35/dffffeffeg45/7ff7ff5dffffffdfff1fffffdfffff1f5fffffffff5f76",
  "fff6g11/5fffff4fefffff6ffbfffff1dfffff7dg30/efbfffffff7fffffffffbfffbfag11/bfffffffffa",
  "g11/afbf7fbfag11/bfffbg32/7fdffff5bg18/bffbf9g16/7g11/5fffffdfbffffffffbg11/77g34/7g17",
  "/dfffffdfdg11/7g21/5g25/dg161/eg20/eff23ffffeafag21/2fbff22fffffffffdfffff5g14/"]

/-- Packed bitset 63 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask63 : Nat := sunMask% [
  "g148/5g12/7g10/13g23/afffffffffe32g525/eg11/efffffffff6fefff03dg15/5fdg11/dffff7eg17/e",
  "fffeg152/7g27/7g14/eg17/eff7ff6ffff66ffffafffffffff7g29/5f6fff5g16/efffff75ffffeffefff",
  "dfeg17/5ffedfffffdg11/7g36/cfff7fffffefefffffffff7g37/dfff7g17/7fdfff7g59/effbffdfffff",
  "fdfeg21/deg15/dfeg156/7ffffffffeff7fffffffff7ffff67f7ffffffffefffeg16/7ffefffeg19/eg43",
  "/eg16/7f7g29/7eg17/efffffffe7g29/dg17/dg11/7g18/dg11/dg28/dg31/5ff7fffffbfefffffffff7f",
  "effffff1ffdff0afdffeff5fdg12/defffdf6fffe6g10/cfff7ffdg32/7fffffeg27/eg23/ef7g23/7g30/",
  "7efffffffff6fefffffffff63ff7f27g34/6fef7g13/77eg35/d3ffffffff3ff3g12/efffffffcff6ef8ff",
  "aeg19/efffeffff6fffffeefdfdfeg33/e5ffffdg24/dffffffefffffffffdg13/efffcf6fffff7g165/eg",
  "11/eg25/6g23/efffff7fffff7fffffffffefeff7g52/6g11/effdg27/dg22/eg30/7fffffdfffffffdfff",
  "5fffff7ff7ff5f5fffffffffdffefffff7g17/effdff6ffffffff7fffffffdg68/eg86/7g15/7ff7ffff7g",
  "29/7fff7g25/dg33/7g17/7fffffdfdg33/5g13/efffffffffdfdg161/0g23/33ffffeag15/d5efffffeff",
  "ff22fffffffffdfeg18/"]

/-- Packed bitset 64 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask64 : Nat := sunMask% [
  "g148/5g23/33fffffffff6g13/affdfffffd733fffffffff7g276/2ffffffff7feeff3g14/bffffffff2ff",
  "f2fff7feg10/3ffffff7fffeaag165/4g11/6fff2fffffafdfff9fdg10/7ffff7fdg11/5ffff76g17/5fff",
  "67g29/bg10/dffcffb9ffffdfffbg10/affffffbfeg14/9affdfffffffeeffffbeg39/73g39/7ffeg20/77",
  "f6fff636ffffafff77g34/1f7fff5g17/dg14/eff5f7eg16/7fffdffeffdg11/3g48/eg33/eg17/7ffffff",
  "f7fffffffff7f7fff7g38/bfffffffffbg10/ebfbg11/eg39/bffbg153/76ffff7fff7f77ffeg11/eg11/6",
  "ff66g15/77ffefffeg50/dcffffdffffff6g16/ddg29/77efedffeffdffffffffefffdffff5g29/dfag11/",
  "efffdg25/bg45/dfdg29/4ff7fffff7feeffeg13/ddff6ff2ff4ff2ff6fcg12/9afffdf6fffe6g12/bf6ff",
  "dg28/7fff7g29/6fffefffffffef6feg11/ef7f7g15/77ffff7g30/77g21/bfffffbdg18/dg16/ddg16/7g",
  "37/2ffffffff7ff7ffag23/0ffa6g19/efffeffff6fffffeeg39/65g15/7g12/ddffffffeffff76fff4g11",
  "/7feff7cf6fff7f7g301/7g17/efffff6fffff7g18/dfffffdfeg14/eg30/7ffff35dffffffdff31ffffad",
  "fffff9ddfffffffff5ff6fff6f6fffffffff5ffff54fefffef6ffffffff35ffffffdg32/bg21/bg23/afff",
  "ffffff7fafff7fffff7fffffffffbfffbg39/5g23/ddg16/7g11/5g30/dg33/7g23/dfdg11/7g21/5fffff",
  "dfffffffeg173/eg20/eff22ffffeafaf7g11/57efffdfeffff22fffffffff5fffeg16/"]

/-- Packed bitset 65 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask65 : Nat := sunMask% [
  "g148/5fffffffffdg13/13ffff3ffffeg13/affdfffffff32fffeg19/3g499/7g13/efffffffffabefff23",
  "dg10/7ffff7fdg11/dfffffefff3g19/6fff2g146/bbfffffffffebg10/effff7g11/7ff2fffeg13/effff",
  "faffff72fffebg39/5f6fff5f7g14/edffff77ffff6df4ff65f6g17/dffedffff7g11/77g48/efffffffff",
  "bg11/3g11/ag23/6g11/7fffffff7g36/bfffffffffbg10/ebfbg11/eg24/bfeg23/efffbg142/7ff7f7ff",
  "feg17/67f7ffffffff6ff7ffeg15/bfefffag13/77ff7fff7g34/dffffffeffff5ffffedffefffd7g32/ef",
  "ffefffffffffefefffdf7ff54g28/dfbffffffff7f7ffffdg10/77ffff3ffffff7fbffffdg11/dffffffff",
  "fbg18/ddfffbg23/5ff4ff3ffbff2feg18/1ff4ff0ff0ff2ff4g14/dffffcfff5ff6g16/ddg26/dfffff7f",
  "ffff4g11/dg11/5g11/cf4fefffffffffdfefffdg23/4fff677feg20/7ff7fffffff2fefffffffffabffff",
  "09ffff2dg10/4f5g15/adcg15/77dfffffffff337g21/7ff66fffffff3f77g10/dfefffffff4ff6ff0ffe6",
  "g19/efffef4ff6fffffeeg13/3f7g24/56ffddg22/dfdffffffefffffffff4g13/effdffefffff7g23/6g1",
  "9/dfff7ff757ffff77fff5ffffdddg15/7dffff7fff7g14/ddfffdg24/7ff7g23/efff7fffff6g25/6ffff",
  "fffff7g13/eg11/7fffeg19/eg25/7dg22/6dfdfffdfcff7g24/dg28/7g23/77ff7f75dfff9ffdfff5ffff",
  "9dfffff7f7fffffffff5ff7fff7g11/dfffffdfff9fff7ffffffff7dffffffdff377g27/bg17/bg17/eg23",
  "/bfffffag23/ag26/dffff57g22/d5g16/7g11/dfffffdg28/77f7g26/7g17/dfffffdfdg11/7g21/dg13/",
  "efffffffffdfdfff7g157/ag23/32ffffeafff7g19/affff23fffffffffdfffff5fffffff7ffffff"]

/-- Packed bitset 66 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask66 : Nat := sunMask% [
  "f9fff9f9fff1f1fff3f5fffff1fff5fdfff1f1fff5f1fffff5fff5f5fff1f3fff1fffffffbfff3fffffff1",
  "fff1f9fffdfffff3f5fffdf1fff5fffff9f98af8f9eaf9g13/56644fd6340f34224f11b1ff15313f14f04g",
  "13/10200g13/92284ff0b00f55755f10284f162f2fffffff8c9cffccfcefdddfffa8fccfcb8e8f8f8ecff8",
  "8eff9d9d9fccdcff8a8cafffffff8f8ccfffffffccfdcf9a9ccf989e9fcccecf9b9dff8a8f8fcecfffccec",
  "ff66f6ff5555ff4c54fff644ff67e6ffc4c4ff5555ff4454ff4c44ffffffff666fffffffff44f7ffd644g1",
  "4/444eff474fffdd9f9ff5911f15f13fffffff15515f57119ff5535ff5f1ff55555f1f913f9d111fffffff",
  "15f95fffffff55f15ff7715f15911f55555f15f95f171f1ffabfffff9g10/55ffff45ffffa9ffff01ffff4",
  "dffffd1ffff45ffff81g10/01g10/4g11/09ffffc5ffff03fffff9fffec8fff9f0f8f44ffaffffffff66fe",
  "f465fcf040fcf448fffffffff262faf0c0fafffffff262fefffffff14ff8fb62fef1c8f8f464fcf84ffcf0",
  "60f8ffdcfcff5644fcdf47f5555ff45454f47f44f45464ff7f7ffffffff45444f4d44ffffffff45444ffff",
  "fff65f54fff4f4f5dc46f45444f5ddd7fcfcfcff9ffbff4242ff0f02ff575fff8686ff2242ff0226fffaaf",
  "ff5757ff4242ff8a9fffffffff4646ffffffff4f12ff2206ff8a8ag14/22f2feddfcfe45c4f6cf47f7f55f",
  "ffffffff6554fffffff74d4ff75555f65545f6c556fffffff7f544fffffff64f54ff6544f76f66fecdccf6",
  "c7c4fe65f4fafafaf8f080f0ff02f5f55ff0f486f4f001fff025f0f80ff1f111f0f00ff0f000fffffff0ff",
  "04fffffff6fff2fdf64ff9ffc8fcffccfff08cf1f0f0fcc8f8f8c888f44f46ffd55ffffffffceca8f44024",
  "f4484ff15111f04000f4c000fffffff54444fffffff24ff0fffffff158f0fffffff840f5f062f0f888f8fe",
  "f666f08f02fdfd5ff0af14fca008f08026f888ffffd391fffffff2a222fffffff08080fffffff0cfffffe4",
  "44f18812f5d5f5f6b2a6f0f0f0fabffaf84240f20f42f55f5fff8eacf46644fffffff44e4fff5f11f04a0g",
  "14/00200ffffffffcff8fd32f4ff0a80fc46d4fffffff46ef4feabfaff6622f6af23f7777ffeaeaef6222f",
  "f632a6fefa2ff7733bfe72f2fea2f2fffffff62222fffffff77f33ff3226f72a23f66666fffffff622f2f9",
  "ddffffd99ffb9f9ff55f5ff1151fffb99ff1113ff11b1ff351fff1711ff5f11ffffffff1f11ffffffff15f",
  "1ffd331ff1191ff5f55ff9999ff9b9fff989f8f84f42f00f03f5557ff00ff6f42000f01f24f1090ff1f11f",
  "f06000f4c444fffffff44444fffffff55f19f92006f10c00f444fff01084fffffff9d9fff84040f99f9bf5",
  "f55ff00f04f46444f080a4f0080ff151f1f8c889f08000fffffff00000g13/d200cffffffff5446f626b6f",
  "020f1f888fcf8420ffa2f26fddddff00c44f5a00ff00024f0080ff15115f04004f48084fffffff11f15fff",
  "ffff04f14fd3115f30804f66e6ef222bff222f6f898f8f85000f01f02f555fff03406f53020f011a5f4390",
  "ff15111fffffffcf888fffffff01000fffffff8ff9ffbf226f11800f454c4f111bdf430f0f8faf8f84f78f",
  "0ff12fddddff08434f42890f8003ff28f5ff15111fffffff4c454fffffff0f010fffffff44ff0f92014f32",
  "e32f44474f888fcffa8f8f988f8fd4445f9fff2f5555ff32666f52048f144e4fffffffff151f14040f1804",
  "0fffffff9f440fffffff94f58fb2044f10844fffffff140cff120f0fffffffc6008f00f02f5f57ff62626f",
  "42180f11135f0080ff15115ff4000f0901ffffffff22222fffffff26f32f9f00cf9a888f44446f00484f0f",
  "0f0f8ccf9fc54c5f04f83f555dff0648df46481f044aff14d8ff15593f15d91f2e6e3fffffff044f1fffff",
  "ff04f91f97485f14cd1f4f6c5f04485f0fff1g121/888f9f95131f00f23f5557ffffffff42065f20425fff",
  "ffff35531f2fa2ff080a1fffffff888a9fffffff8cfb9f9f025f54c65fffffff4c4e5f222f3fffffff84f0",
  "0f56f46f55d5ff88c8cf42f02f22f66f22a2ffffffff2622af0c100g19/8df98f92104g13/000c5f160f0f",
  "f88f8ff400fff8f8aff77ffff2404ff2100ff0024ff880fff5111fff8f8fff104ffffffff0012g10/10ff6",
  "984ff8a89ff4444ff0984fff4g124/88f8ffc889ff8f8aff555fff0404ff2220ff002fff08ffff7115ff40",
  "00ff8290ffffffff6676g10/10ffffffff0800ff44f4fff4c4ff28ff"]

/-- Packed bitset 67 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask67 : Nat := sunMask% [
  "f9fff9f9fff1f1fff3f5fffff1fff5f5fff1f1fff5f1fffff5fff5f1fff1f1fff1fffffff3fff3fffffff1",
  "fff1f9fffdfffff3f5fff5f1fff5fffff9f98af8f9caf9g13/54644f52200f10224f11b1ff15311f14f00g",
  "13/10200g13/92204ff0b00f55755f10284f122f0fffffff8c8cffccfcefdddfff88fccfca8c8f8f8ecff8",
  "8cff9d9d9fccdcff888c8fffffff8f8c8fffffffccfdcf9a9ccf989c9fcccccf999ddf8a8f8fcccfffcccc",
  "ff66f6ff5555ff4444fff644ff6666ff44c4ff5555ff4454ff4c44ffffffff666fffffffff44f5ffd644g1",
  "4/444cff464fff9d9f9ff5111f15f13fffffff15515f57111ff5135ff5f1ff55555f1f111f1d111fffffff",
  "15f11fffffff15f11ff7115f15911f55555f15f95f171f1ffabfffff1g10/55ffff45ffffa9ffff01ffff4",
  "dffff51ffff41ffff81g10/01g10/4g11/09ffff45ffff01fffff9fff8c8fff8f0f8f04ffaffffffff66fe",
  "f464fcf040fcf048fffffffff262faf0c0f8fffffff262fafffffff04ff8fb62fef148f8f444fcf04ffcf0",
  "60f8ffdcfcff5444f45f47f5555ff45454f47f44f45464f77f7ffffffff45444f4d44ffffffff45444ffff",
  "fff45f54fdf4f4f55c44f45444f555d5fcfcfcff9ffbff4202ff0f02ff575fff0606ff2202ff0226fffa8f",
  "ff5757ff4202ff8a9fffffffff4646ffffffff4f12ff2206ff8a8ag14/22f2fecdfcfe4544f64f47f7f55f",
  "ffffffff6554fffffff64d4ff75555f64545f6c554fffffff6f544fffffff64f54ff6544f76f66fecdccf6",
  "45c4f665f4fafafaf8f000f0ff02f5f55ff0f404f4f001fff025f0f80ff1f111f0f00ff0f000fffffff0ff",
  "00fffffff2fff2fdf44ff9ff88fcffccfff084f0f0f0f8c8f8f8c888f44f46f5555ffffffffce888f04024",
  "f0480ff15111f04000f0c000fffffff44444fffffff04ff0fffffff148f0fffffff040f5f060f0f888f8fe",
  "f666f08f02f5f55ff08f14f4a000f08024f088ffffd111fffffff2a222fffffff08000fffffff0cfffffe4",
  "44f18810f5d5f5f2a2a6f0f0f0faaffaf84200f00f02f55f5fff8e8cf46644fffffff44e4fff5f11f0420g",
  "14/00200ffffffffcff8f922f4ff0a00f44654fffffff466f4feaafafe6222f62f23f7777ffeaeaef6222f",
  "f62226f6fa2ff77333f662f2f6a2f2fffffff62222fffffff77f33ff2226f72a23f66666fffffff622f2f9",
  "99ffffd99ff99f9ff5555ff1151fffb99ff1113ff1191ff151fff1511ff1f11ffffffff1f11ffffffff15f",
  "1ff9311ff1191ff5f55ff9999ff9b9fff888f8f84f00f00f03f5555ff00ff4f42000f00f24f0090ff1f11f",
  "f04000f4c444fffffff44444fffffff15f11f92004f10800f444fff00084fffffff999fff84000f99f9bf5",
  "f55ff00f04f46444f00024f0080ff151f1f8c889f08000fffffff00000g13/92004ffffffff4444f222b6f",
  "020f1f888fcf8400ff22f26fddddff00404f4200ff00024f0080ff15115f04004f08004fffffff11f15fff",
  "ffff04f14f93115f10804f66666f222b7f222f6f898f8f85000f01f02f555fff01404f43000f01125f0190",
  "ff15111fffffff8f888fffffff01000fffffff8df9ffbf226f11800f45444f11195f030f0f8f8f8f84f10f",
  "0ff12fddddff00414f42010f0003ff00f1ff15111fffffff4c454fffffff0f010fffffff04ff0f92014f32",
  "a32f44454f888fcffa8f8f988f8fd4445f1fff2f5555ff32666f52040f10064fffffffff151f14040f1804",
  "0fffffff1f040fffffff14f50f92044f10840fffffff100cff120f0fffffff84000f00f02f5f55ff22626f",
  "42100f11135f0080ff15111ff4000f0801ffffffff22222fffffff26f32f9f004f98888f44444f00084f0f",
  "0f0f8ccf9fc44c5f04f83f555dff04485f46481f044aff04d8ff15591f15591f2e6a3fffffff044f1fffff",
  "ff04f91f96485f14c91f4f4c5f04485f0fff1g121/888f9f95131f00f23f5557ffffffff42021f00025fff",
  "ffff15131f2f22ff08021fffffff888a9fffffff8cfb9f9f025f54c65fffffff444e5f020f1fffffff84f0",
  "0f44f46f5555ff88c8cf42f00f22f26f22a2ffffffff26222f08100g19/8cf98f92104g13/00085f020f0f",
  "f88f8ff400fff8f8aff77ffff0404ff2100ff0024ff080fff5111fff8f8fff100ffffffff0010g10/10ff2",
  "104ff8889ff4444ff0184fff0g124/88f8ffc889ff8f8aff555fff0404ff2000ff002fff08ffff5111ff40",
  "00ff8010ffffffff6676g10/10ffffffff0800ff44f4fff4c4ff20ff"]

/-- Packed bitset 68 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask68 : Nat := sunMask% [
  "g147/66fffffeffff6ffffff7fffdf77ffdf64g14/defcg26/d775fffee7fff6f7fffffff9g25/bfff9f8f",
  "ffffffff9f9fffcfffff8fcfffffffff9g31/cfffffbfff8f8g130/5d7ff77f7bfffffff3ff3fffffbfff7",
  "ffdff5f3ff5dd7dffff3bf9d5f9fffffff9dffdg16/bfffffffff55fdff5fbdf775fdg129/5g17/7g11/5f",
  "ffffeg10/7ffafff4g41/cfcff7ffcfff5fbg128/77fffffffaff77fffffefffff3ffff3ff7fffeffff7ff",
  "7fffffffffeg11/efeg15/bg22/bbfbffffffff75fff6ff6ffff57g10/7fffffffff77f6ff7dd7ff75ffff",
  "6ddg40/ddffffd7efff7g10/9f7fff6ff33fff7fff0ffbfffff3ffff6fffffffff1ff33f0ff7ffafefbfff",
  "ffffbfffeg29/efffefefdfeg15/77f66fff77g11/aff774f4ff5c6ff75f77g20/dcfcg32/5ff5f77g16/e",
  "bfaafffffff8ffffffffaff9g12/dff9fffffffebffbg44/bfaef8fff9g13/63ff6g25/67g10/65g47/dff",
  "cfffffff47ff5g13/6ffa7ffff7g11/2ff772f6fffffff77b3g10/6f7g27/bbg10/eeefffffff6f2g10/dg",
  "11/5f7ff1f53ffffbbffffffff17f3ff35fffff7fbff5g11/bf9g16/bfbg15/dbbfffb9g131/7ffffbffbf",
  "ffffffafffffff7fff3f2f6fabefffffffffafffbf6feg29/bg11/ef6ffb6f6f2b2f3ffffffff537fff7f6",
  "6ffdffffffe6ffff32fff33f7ffbe2fff5b75ffdffdff96f5ffffffff9ffdg14/bbg10/7e7eff33bffff2f",
  "7g130/7fffff3g10/73g10/1ffff9f7fff7b37ffffffffddf5fffffffff9fdg14/bbg13/dfffbfdffbg10/",
  "dddg10/777ff3f77ffff3fff575f5fffffffff97ff15ff1f19ff5g26/bbg16/57g21/6ff62g16/ag14/1ff",
  "35ffdfe8f1g15/ag32/dfa4f9fff1ffffffffd7g10/55fff6feeffff7eff7f6fff77defff5df7f75ff5g14",
  "/ddfdg27/6f7fffffff6fff5g128/7ffff77ff7fffdg15/77ffdg20/dff5ffffffffdffdg32/dff5f77g10",
  "/9dfffffffefffddfff9fcafffffaffbbfffffbeag14/dddfdg27/bbg15/bafff9fcg29/42ffff32fffbff",
  "dfffe2fffd93ffffffafff5g10/d8fag15/bbg10/5e4ffbba6fff4g130/d9ffffbffbfff5fffffcfffff3g",
  "10/1effff7bfffffff9fff6f5g38/54f7fff6f5ffb8ff"]

/-- Packed bitset 69 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask69 : Nat := sunMask% [
  "g170/dg26/dg29/dg19/dg41/9fffffdfffff9g186/dg16/bg18/dfffffdfffffffbfffdg11/dg19/bffff",
  "fffffdfffffdfbg234/dfffffdfffffbg239/bg50/dg10/eg42/dfffffdfeg14/dg17/dg23/9fffff8ffff",
  "fag53/dg20/eg117/bffbfffffff9g24/dg59/bffffcfffbg14/bg89/dffdfffffffdfffdg16/eg111/dg1",
  "1/dffff9ffffffffbffffffff9fffffbdg10/dg30/bfbg15/dfbfffbg658/9fffff9dg29/bg17/dg22/eff",
  "ebg16/bg17/bfffffebfbg15/bg34/affffffbg77/dg37/efffdg182/dg47/dg25/eg17/bfffbfffffbg65",
  "/bg43/bffffffdffffffffdffffffffbg14/dg19/bg11/edffbfag247/"]

/-- Packed bitset 70 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask70 : Nat := sunMask% [
  "g147/6g30/e6g14/dffdg33/ee7fff6g509/7g11/5fffffeg13/ag53/cfff7fbg137/aff77g16/3ff7fffe",
  "ffff7g65/bffbg13/effeg16/7g16/ddffffdffffedg48/7eg20/effb3fffffffeffffffffbffff6ffffff",
  "fffdffbffcfffffefffbg45/efefffeg16/7fe6fff7g12/afffffffff5fffff5g23/ddg37/dg22/abfffff",
  "ffdg11/dg12/dg14/bg46/affefffbg13/e3g28/e7g10/e5g47/dg10/efff7g34/bfff72f6ffffffff7fbg",
  "12/7g39/eg34/5ffff9f5bffffbbffffffff97ffffb5fffff7g16/bf9g16/bfbg16/bbfffbbg136/bffbff",
  "fffffefffffff7fffbf2f7fafeg15/eg43/efffff6f6fef6f3g14/7feg11/efffffffff3fffffbfffff5ff",
  "fffdfffffdg11/9g17/bg11/7fffffffbg143/bg10/7bg10/1ffff9fffff7g11/dff5fffffffff9fdg14/b",
  "g18/bfdffbg28/bf7fffff7fffd75f5fffffffffdfff95ff3f99ff5g26/bg40/efff7g31/bfffffffffefb",
  "g51/7fffff7g20/7ffffeffefffffefffffffff7fffff7fffff5ff7g59/7g134/7ff7g20/7ffdg20/dff5f",
  "fffffffdffdg35/5ff7g19/effffdfff9fcafffffaffbbfffffbeg15/ddffdg45/afffffeg29/cfffff3ag",
  "10/efffff9bffffffag15/9fbg16/bg10/5fffffba6fff6g242/"]

/-- Packed bitset 71 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask71 : Nat := sunMask% [
  "g179/dg14/dffdg307/bffbfffffbfffffffffdfbfffdfffffffbffbg12/dg19/bfffffffffdfffffffbg2",
  "40/dfffffbg137/bg20/bg77/bffbg50/dg10/eg42/dfffffffeg14/dg17/eg23/9fffff8fffffag74/eg1",
  "7/bg11/eg89/abfffffffdg24/dffbg58/affefffbg13/ebg28/eg11/eg48/dg10/eg38/bg17/bg41/bg45",
  "/dffff9ffffffffbffffffff9ffbffbdfffffffbffdg30/bg19/bfffbg281/bfffffbg29/bg17/bg274/dg",
  "33/dg13/9fff9f9g30/bg40/eg38/bffffffffbg50/bg27/dffffeffeg17/efffdffffffffdg14/dffdg37",
  "/eg165/dg32/dffdg35/dg22/efffdfffffffafffffbfffbfffffbfag101/afffffbffffffdffffbg12/bg",
  "34/bg17/ag186/bg44/dffffffffdffffff"]

/-- Packed bitset 72 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask72 : Nat := sunMask% [
  "g159/eg18/eg18/dg26/dffffffeeg255/dg16/bffbg15/dffffddfffffffbffddg10/9dg19/bfffffffff",
  "dfffffffbg166/dg73/dfffffbg239/bfffffffffdg40/ddg81/effbffffffffdffffffffbg14/dffbffcg",
  "55/eg24/eg17/bffffcfdffdcffffdg23/ddg61/bfffffff9g11/dg12/dg14/bg49/efffbg13/ebg28/eg1",
  "1/eg48/dg10/eg20/bg17/bffffag12/bg52/eg22/dg11/dffff9fdbffffbbffffffff9fffffbdg10/dg11",
  "/bf9g16/bfbg16/bbfffbg137/bffbg19/bfbfffafeg59/efffffefffefffbg16/eg16/bbfffbbffffbeff",
  "fffbg10/dg11/9ffdg14/bg12/efffffbbg254/dddg45/9fffbf9dg29/bg40/efffbg31/bfffffffffbf9g",
  "51/dfffffbg51/dg229/dg20/dg11/dffdg35/dg13/9ffffffffeffffffffbffbfffffbffbbfffffbg16/d",
  "g49/eg35/dbffffbbffffffdfffefffff9bffffffbg15/dfbg16/bg10/deffffbag247/"]

/-- Packed bitset 73 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask73 : Nat := sunMask% [
  "g147/eedfffffcfffbeeff9bg10/df9dg14/9f8dg16/ddfffbcg10/a8cfffeg135/eg13/dfffffffffefef",
  "ffeg41/eg25/cfffefeg154/bbg28/bg11/bbg23/bg33/eg13/efffefffefafafefcfafffffffffbfbfbfd",
  "dffbfffffffafbfffffffffddffcfffffffffbfffefefffffffcfefefeg16/effdfffffefffffeffeefcdf",
  "ecg16/dg14/edfcfffffffffdffdg10/effcdfcfffffdg23/aaffdfffffde8fffffceffdffffffeg12/dg1",
  "5/dfcg17/9g22/efeg13/effeffffdg12/dg10/dg10/dfffffdg13/effffffffeffffffffdfffffffffddc",
  "g29/aafffffffffcffffffddfff8edg16/dffffff9g10/cdg11/effffdfffffdg10/cfcfffefag16/effff",
  "dg12/adfffffffddg10/ddffffddffdffffffffdfcdg21/ag11/8fdg19/bbfabfdfffff9ff9dfdfbfdffff",
  "ffff98g28/bfabg21/adffdddfffffaaffffefbg145/efebfffbfbffebafeg15/bfbg39/afffefeg39/9dd",
  "fffffbfffbd9fff9dg12/bg15/bf9g21/dfdfffdfdfffff9g141/bbfbbfdfdfffcdf9dfdffdcf8f8fdf8f8",
  "g15/bbffbfffffffad99bg14/bf9fffffffffdcdffffebefffefbg16/effdfffff9dfcffffffffbbffffbb",
  "g10/9dffffddg10/b9f9g15/bf9ffbffcg11/bg140/affbffdfffff8debffcffdcf8fffffb9g16/dfffdff",
  "fffffbff9dfffffffddffdffbf9dfbfeg11/efcffbefeg21/dg13/dfdddfdg19/ddffdg10/ddfffffffddf",
  "fdffffddfffdg33/ag17/ebffefffffffc9g11/dfddf99g10/eg11/efffeffffdff9ffdffcdfdfffffddg1",
  "9/effeffffffffaffaffcff8df9ffeffdg12/df99g34/9dfdffdffcg155/dfdfffffffffdffffffdg35/dd",
  "fffffffffddg24/dg25/efdffffffdeddfcffdefffffffefeg15/ddffdg19/cdfdg22/efdfffefeg16/aeg",
  "15/b8cfffffffffbg11/bfdfffffdfffffffffddg11/ddffff9dfffbdffffdfffffbag154/dfffffbg10/b",
  "9g11/bffffbg36/dfffffdfffffdffffffff"]

/-- Packed bitset 74 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask74 : Nat := sunMask% [
  "g147/efffffffdfffffeffdg13/ddg14/dfedg16/dg17/eefffeg394/bg41/bg58/eg23/bfffffcfefffff",
  "ffffbfffbfddg10/bg29/efefffffffcfefefeg137/afffffffffeg17/eg71/efeg13/effeffffdg34/dff",
  "fffdg13/eg17/dg41/bafffffffffeg11/ag18/dffffffbg10/dg17/dg18/efffefag16/eg17/adfffffff",
  "fdg29/dfcdg58/abfffffffdff9g74/ddfffffffaffffffbg145/efeg11/efeg61/efeg39/9fdfffffbfff",
  "ffffffbg31/9g29/dg148/bffbfffffffcfffffffffdf9f8fdf8f8g15/bbffbfffffffbf9fbg14/bg12/cf",
  "ffffffefffefbg16/eg11/cffffffffbbffffbbg16/ddg10/b9f9g15/bg19/bg143/bg10/ebffffffdffff",
  "ffff9g31/bdg14/bf9g18/cffbefeg35/dfdfdfdg19/ddffdg10/ddg16/ddg37/eg18/bg28/bg41/eg32/e",
  "ffffffffeffefffffedg20/dfddg34/ddfffffffeg157/dg52/ddg71/edg14/efeg15/ddffdg70/ag16/ba",
  "g10/bg30/dg17/9g10/dfffffbag154/dfffffbg10/bbg59/dfffffdffffffff"]

/-- Packed bitset 75 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask75 : Nat := sunMask% [
  "g147/eedg11/efffbg10/df9dg14/9g24/bg11/a9cfffeg149/dg11/eg71/cfffffeg273/efffefffefefd",
  "feg15/ddg22/ddffdg13/efffffffffefefefeg31/efffffddffdg16/dg15/dfcg12/dg10/effcffcfffff",
  "dg27/dffffffe8fffffffffdffffffeg28/dfcg40/eg36/dg10/dg101/cg11/8fdg71/cfffffeg34/bg39/",
  "dfeg22/ag11/8fdg25/dfffff9ffdg15/9cg28/bfeg23/dffddffffffeeffffefbg145/efeg11/efeg61/e",
  "g41/9ddfffffbffffd9fffbg31/dg21/dfdfffdg161/cfffdfdfffef9f9fdf8f8g29/9g16/bg20/efffefb",
  "g265/cdffffcffdef9fffffbdg16/dg23/ddffdffbffffbg15/cfffffeg37/dddfdg19/ddg32/dfffdg81/",
  "bg41/eg47/dff9ffffffffdg14/bbg35/dfdfffffcg410/9eg23/dfffffdg10/dg11/ddfffffdfffbdg10/",
  "bag247/"]

/-- Packed bitset 76 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask76 : Nat := sunMask% [
  "g147/eeg12/eff9bg12/bdg14/9g19/dffffbg11/b8cg153/dg11/eg45/eg301/efffffffefafafefcfaff",
  "fffffffbfbfffddg12/bfffffffffddffcfffffffffbfffefefffffffcg153/eag16/eg30/eg17/bg46/dg",
  "34/dg19/eg17/dfffffffffdfdg40/cfffffffdfff8fdg69/dfdg27/dg12/bdfffffffddg10/dg18/dfcg2",
  "2/ag11/9fdg25/dfffffdff9ffffbfdg40/ag22/bdffddffffffbaffffffbg145/efefffffffffefefeg57",
  "/efffefeg39/dfdfffffbg23/bg17/9g21/dfdfffdg155/dfffffcfffffffffcf8f8fdf8f8g29/9g16/bg1",
  "2/cfffffffefffffbg19/dfffffbg11/bbffffbbg16/dg12/9g17/bg175/bffffffcffffffffdg31/9g12/",
  "dffbf9g18/cffbg24/dg13/dfdddfdg19/ddffdg10/dg17/ddg59/eg25/bg23/efffefffffffbg57/df9ff",
  "fffdg15/bg34/ddfdffdffcg275/dfffffffedffffffefffffffefeg15/ddffdg19/cdfdg64/bbeg21/bff",
  "fffffdg22/ddffff9dfffffffffdfffffbag154/dfffffbg10/bbg11/bg41/dfffffdfffffdffffffff"]

/-- Packed bitset 77 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask77 : Nat := sunMask% [
  "g147/efdg28/ddg16/eg34/eeefffeg135/eg29/eg67/efffffeg279/bfffffdg11/bfffbfddg10/bg186/",
  "dffffffeg17/eg28/dg42/eg15/effeg28/dg30/eg59/befffffffffcfffffffdfff8fdg16/dg17/cg36/e",
  "fffefeg16/eg17/ag27/dg11/dfeg56/bffebfffffff9ffddfffffdg38/bfeg35/effffffbg145/efeffff",
  "bfbffffefeg61/efeg39/9fdfffffbfffff9fff9dg30/9g29/dg155/dfffcfffdfffffdf9f8fdf8f8g27/b",
  "d9g16/bg11/dcfffffefefffefbg25/dg11/bbg22/dg11/b9g17/bg160/bg11/8fefffffffdf9fffffb9g1",
  "6/dg11/bg18/bffdg15/efcfffefeg35/dfdfdfdg19/ddg32/dg37/eg44/ddfbg41/effdg29/effffffffe",
  "ffffffffedfdfffffdg14/ddg35/dfffffffcg283/eddg13/efeg15/ddffdg45/eg24/ag17/ag10/bg30/d",
  "g28/dfffffbeg160/bg10/b9g59/dfffffdffffffff"]

/-- Packed bitset 78 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask78 : Nat := sunMask% [
  "g19/7g17/7fff5fffffff7fffdf7fff5f7fff7g19/7fff5g19/7fff5g31/5f64fff776ff356f4f33f3ff1f",
  "713f97f04g13/b9ff8g14/3eafff3f81fffffff1ff85fb76f3g380/5g11/bg17/dfffff5fffff9g11/dg58",
  "/6g13/6ffff7ffff054fcf4fcfffffffff376faf4d4fffffffffafffefffffff1fffcfffffffffcf8fef4f",
  "ff8fffcf676g136/bfbaff777ffffebfffff7fff37f7fffebfff7777ffff72ffbeg13/eg10/32ffbebeffb",
  "fbag14/beg15/6df4ff7f57fffffffff75g15/7575ff65f4ff6dg12/dcffffffff7ffffff7f7ff77f6fffd",
  "dfffef7cfff7g16/eff1bf7ff7ffafe9fffff7ffff6f5fafe1ff3f715faf61ff2f6f1fffffffaff9dfffff",
  "ff6fff3fffe7ffbffd9feffffffffbdfbfffbg13/45f46fff77g10/daffffffff45fdff5575ff054f4g14/",
  "dfccfffffffafff8fffffff97cf0fffffff8f5f5f276f3g13/cdf8afdfffffdff9ffffffffcfffefffffff",
  "fdf9bg11/bfffffffeffaafffffffcffffffffeefdff9ffddfffffffaefefffbg13/65f4ff5ffffffffaff",
  "f776ffffffff45f5ffffffff05e0g14/adf88g20/7fa3fc56dffffffff67ef7g25/efeffff777ff676f6ff",
  "fe7ff7777g10/6f7g22/77ff7e76fffef7fe7eg11/eg16/9ffff55f7ff1f53fffbdbffffffff33f3ff357f",
  "fff753ff5g11/bfdbffffffff3ff3fff3f3ffffffffdfdfff9fdbffbbg16/4ff4ff5fdfff2fffffffd2ff0",
  "fff4ffff1ff5ff1ff0fc0ff4fff7fffffffffdddfffffff5ff5dfffeaffbfc00fcfcffffffe6g20/bffbf5",
  "fffff0ffffff75fff0b4f5f03cg15/cf4f5fffffffafdf8g14/bg12/4fff6f7f6f236f3g14/7f66fdfffff",
  "2fc4ffffffff237f7f09c5ff1579ffffffff495f5fffffffb9f9g15/3fb7f33c0ffe7e6ff3f7bff236f7g1",
  "3/dbf8bf57ffff2f48fff35afff35fdfffffff1f751g19/aff8cfffffff8ff9ffffe66ffbe04fffffff1f5",
  "bff6bef3g16/16ffddfffff63fffbdffff14ffffdfdfff7737ffffffffd4f5fffffffffd9cg11/5ff3e3ff",
  "f3e36fffffffffdfcffbeg15/dfff7ff557ff7f77fff75fff555f5fffffffff7dff557f5f5dff5ffffffff",
  "fdddfffffffdfffdff7f77f77ff7fffffff5ffffff77g15/e7f76fff77ffeff3g16/e7ffb7f77fffebefbf",
  "6fffffffffeffbeg10/37fffebffbfebefffffffaf7b6faf6f7g13/edfcbf77ffff2ffefffffeff25ffff3",
  "5fdfff5fd3f75fd1g13/adff9g16/eff77ff7feg149/41ff3fdg17/216f5ffffffff57fff2feffffdef9ff",
  "fffffa9ff9fffffff8fff9fffefffdfefdfffffff4f7f5f236f3g13/57f56f55d7ffdfcfffffffff77ff6f",
  "67eg15/4d5f5g19/cffdcff7f76g13/6f7f7f77ef7g21/7fffff6fffff52g10/e1ffff71ffffcfafff5g11",
  "/d9ag10/19ffffaffffe99fff54fffffa6fff6g149/cffff37ffff57ffff9effff77fffffcffffd7g35/cf",
  "fff54fffffdffffbeff"]

/-- Packed bitset 79 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask79 : Nat := sunMask% [
  "g145/7ff5g12/6f7ff7ff7ff57ffff7g15/dffeg31/7ffd7fffff7g380/dg29/dfffffdg17/dg83/7g17/7",
  "g199/bbff7f7fffffbfffff7fff3ff7ffffbg12/bg17/eg16/bffffffeg14/bg17/df6ff7ff7g26/7df5ff",
  "7dffff6g35/7ff6fffdfffffffcg32/eg23/3fff7fafffffafffbg76/7g11/affffffffe7ffff77f7g24/e",
  "g20/7ff6fffffffafff7f27ff3g13/cdfaafffffffdff9g12/effffffffdfdbg46/dfffdfffffffaefefff",
  "bg13/65f5g11/bfffff7ffffffff67f7ffffffff25f3g39/7ff7ffdfdffffffff67ff7g34/7fff7ff6ffff",
  "fff77f7g51/7g29/dffff75f7ff3ff7fffbfbffffffff37f3ff35fffff7fbg33/bg19/bfffbg16/7ff7ff7",
  "fffff7g20/7ff5ff5ff5ff7ff7g38/7g44/cg15/7fdg17/cfff7g43/6fff6feg18/7ff6fffffff6g12/3ff",
  "7f2bffff37g10/6fff7ffffffffbg17/bffff77fffff7ffff3fffff6fff7g136/1g11/bg15/dfffff7f3g1",
  "2/7g11/eg14/bfbfff7f76g38/5f7fffff7fffffffff7ff7g10/dff55ffff5fff7g31/77ff7fffffff5g23",
  "/e7f76g34/77fffffffbg15/eg31/bffb7fafff7g25/6ffefffffeffffffff7ffffffdfd7ffdff7g14/dg2",
  "2/7fff7g151/4fff7g20/7g16/eg18/dg38/7f67g17/7f56ffff7g15/7ff6ff7g68/7ff7g37/eg11/7g12/",
  "eg40/dfffffdfffffe6g176/7g53/5g15/"]

/-- Packed bitset 80 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask80 : Nat := sunMask% [
  "g147/edg15/bfbg11/beg14/9ffag14/bfbg17/9g399/bg114/efffffffff8dcfffcfeg11/efffddg22/9g",
  "17/efcfff8g146/bafffffffffebg16/eg31/eg11/affffbg41/effffdg33/edg19/eg23/efffdffffeffc",
  "g34/eg108/eg26/cdfdffffffff8deg16/dfcffffffffag11/dfcfffffffff8fdfffbfffbg16/abfdfffff",
  "dff9g36/bg34/9ffddfffffffaffffffbg28/bg14/eg11/effbg17/beg22/bffeg41/efefffffffffefefe",
  "g53/efffefffefeg41/dg47/dg29/dfffffdg27/dfdfffeg15/effffdffffffffcfeeg17/dffffffffdg13",
  "/ccffcfcffffffeeg20/bffbfdfffffcg11/8bcfff8fcg29/dfag14/bg12/cfffefffefffffbg17/efdfff",
  "ffbfdfffffffffbbffffbbg16/dg12/9g17/bffffffdfffffffffbg146/bg11/bg15/dfdg29/beg14/bfbf",
  "ffffbg12/effbg24/dg15/dddg15/ddffffddg13/dg60/eg41/efbg15/eg19/bg38/effffffffbg11/adff",
  "ffbffdg12/bg34/effffffffeg150/bg23/bg16/eg18/bg10/eg23/eg27/efdfffffdfeg15/efeg15/ddg2",
  "2/cg23/eg56/dg12/eg15/ddeg16/eg10/dffffffeg154/cg17/eg53/cfffffcfffffdffffffff"]

/-- Packed bitset 81 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask81 : Nat := sunMask% [
  "g37/7fff7g13/7fff7f7fff7g19/7fff7g19/7fff7g33/65fffffffffd7f7ffff3g11/3g15/dffag15/ebg",
  "18/7fff7f3g380/dg11/bg23/dg76/7g13/6fffffffff254fffffcg10/76fff7fdg21/3g19/4fffafffff7",
  "77g136/bfbbff777ffffebfffffffff37f7fffeg13/afffeg13/eg10/72ffbebg21/bg17/df6ffffd7ffff",
  "fffff75g21/75f7g17/dffffffff7g11/77f7fffddfffff7g33/afeg11/7fffffefffffffffbf7fff2f6g2",
  "9/eg59/dfffffffff45fdffffffff654f7g25/ag12/7dfffffffff8fffff377f3g133/7ff7g11/bg14/67f",
  "7ffffffff6ff7g39/7ffffff7fffffffff77ff7g27/effff77fff67ff6fffe7g41/77fffefeffffffff7eg",
  "34/7f7ff7f77fffbdfffffffff37f3fffffffff77g17/dfffffffffbffffffbfbg10/dfffffffffbbg16/5",
  "ff4ff7fffff2fffffffdfff4ffffffff1ffffffff0fc2ff4g14/dffffffff5ff7g10/d5ffffdg39/cfffff",
  "f75fff5fff7fdfcg29/dfeg27/4fff6f7f6g20/7ff6fffffff2fefffffffff237f7f09g16/4f5g10/9g17/",
  "bffff77dffff7efff3f7fff3b7f7g16/effffffff7f7eg56/efffffffeeg14/7f7fff7g20/9effddfffffe",
  "bfffbdg10/dfdg16/4g13/eg11/7ffbebfff7f7g12/effbg16/dfff7fff57ffff77fff75fff555f7g13/55",
  "7fff5fff7g43/dffffff77g19/efff7g23/eg15/bf7g13/eg11/7fffeg15/bfffffffff7g19/7fffff3g11",
  "/2fffff3dfdfffffffffdg17/dg178/51g22/71g16/6fefffffeg10/bg10/cfffffffeg15/cf7ffff77g16",
  "/7f56fffd7ffffeg10/7ff6ff7eg17/5g25/efffffeg15/7f7ff7ff7g46/5g12/eg16/deg16/eg11/dg160",
  "/efffff7g29/7g35/dfffff4g14/"]

/-- Packed bitset 82 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask82 : Nat := sunMask% [
  "g147/6g11/7f4ff7g11/7fc4g14/dffcg22/cg11/e7ff76g382/7g11/bg23/7g90/7ffff7fffff75fffffe",
  "g10/7ffaffdg14/eg27/cfffffffcfff6g136/bfbaff77fffffebfffffffff3ff7fffeg16/bg14/eg16/bg",
  "21/beg15/6ffeff7fdg11/7g21/7dffff6dg48/7cg23/3bfffffffffeffffff7ffff6f5g16/5ffffff9g10",
  "/ddg22/dg12/dg19/67f67fff77g11/affffffffe5g29/dfddg21/eg13/dg22/abfffffffdff9g36/bg34/",
  "dfffdfffffffaffefffbg13/eg29/45g10/67g47/dg10/6fff7g32/7f7ff776f6g23/7g33/effff7eg33/7",
  "7ffff1f5g15/37g11/7ffff7g11/bfdg29/dfffffdg142/bffbfffffff8fffffff7fff1f4f5f8fcg15/eff",
  "f7fffffffbfdfag27/cfffff7f6fff6f3g14/7f6ffffffff7ff4ffffffff337fff3bg16/5dg10/b9fdg15/",
  "bfbff7ff4fff7f7ffff7bff7f7g138/bg10/63g10/7ffffdg20/5g10/dcg14/bfbffffe7g12/dffbeg23/d",
  "7ff7f77fff77fffd75f5g13/55ff5fddff5g31/7g35/eg14/7g30/efbg51/7fafff7g16/efff7ffff6ffef",
  "ffffeff7fffff77g10/75fd5g37/7g179/77ffdg13/7ffffffdg11/dffdg33/7f5ff77g15/77f76f7fd7ff",
  "dfcfffffffff77ff7f77eg15/5dff5g45/7f7f77eg29/efffff72g10/eg13/ag15/ddag16/bfffffdffff5",
  "ffffffaefff6g149/cffff77g10/9eg53/cffff54fffffdffffbeff"]

/-- Packed bitset 83 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask83 : Nat := sunMask% [
  "g125/dg21/6f5ff6ffdfff7ffffdg11/4fc6g14/cfedg14/7fdfffffffff5fdffffee6ff6g244/ddfffff7",
  "ffffb7g10/bff9fffffffff7fffff5ffffddfdfffffbff9df9ffffffff9dfdg15/7fbfffffffff5fffffff",
  "9fff7g132/7g17/7ffff77fdfff7g19/bffdg29/7g11/7ffffffffdfffffbg122/9ffbff77f7ffbffaff57",
  "g10/67f3ff37f7fffeffff7g11/bg11/cg41/aff2fffffdfffff7feefeg15/e7f5fffffffffdffffdddfff",
  "dff7fedff7g10/eg17/dg16/7dffffff7fefffffff3f7feffa3fff5fffefff7ffffa3fff0f7fcfffffdf99",
  "ffcffcffcff8bg10/cg14/dffdg16/cfefffffaffcff9ffffffff6fe7fff7g10/efa9ff7ff5ff5cffff5fd",
  "fffffffffdf8fffffffffcdedg43/efffbfffffffbffabfffffff9ff9dffafb9f9bg11/dfdfffffffffbfa",
  "bg46/affefffbffbffbfffff7fb3ff3g14/7ff5ffffffff7g11/7g34/d7ff5g23/7g13/effb7fffffffefe",
  "ffff7fbfff72f6ffffffff7fbffffffefffff7g26/7ff7fffffffffeg23/bg10/5ffff9f5bfffbbbffffff",
  "ff97fffff5ffff97fbfffffbg10/9g16/3fbg10/dg10/bg132/7f7fbbffbfff5fffcffddffeff5f9f0f7f8",
  "fcg15/abfb3fffffff9c9d9g13/dbfbg10/cdffff6f6ffeff3ffdffffb7fffff6feffffffffdffcfffafaf",
  "fb3ffffbbffff97fdff9dfdffdffcffffffff99fdg14/d3g11/6fffffffbfff6g128/efbffffffffbfffff",
  "fff8f4bffffff5f9f0fffafffffdfddg11/ddfffffff9f9fdg13/dff95g15/8fcfffffeg25/bf7ffff37f9",
  "fd75f5g13/95ff3f99ff5fffffff9ffdbg14/3fd5g37/aeff3fffffffefff7ff3ff1fffffffcdffffbffff",
  "ffcfdaf8g42/cfdfffffd5fffff3ffffffff7ff7ffffffff7ffffeffefffffe5ffffffff7fffff7fdfff5f",
  "d7g32/7fddg10/dg12/7g140/7dg10/7fffff7ffdffffffff7dfffffffffdfff7fffffffffdfdg17/7g20/",
  "7g10/bffffffefeffffffffbfe8dffbfabfbaffffebag15/cdffdg45/aefffeg19/ag10/cf5fff3a3fffff",
  "7fff8fffff99ffffffaffffag11/dbg16/9g10/5fffff98dg246/"]

/-- Packed bitset 84 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask84 : Nat := sunMask% [
  "g178/e7g17/dg26/dffffffee7ffeg251/7fffff7g10/bffbg15/5ffffddfffffffbff9dfbffffffff9dg1",
  "9/bfffffffff5fffffffbfff7g132/7g17/7fffff7fffff7g73/dfffffbg128/77g10/77g11/7ffff7ff7f",
  "ffeffff7g23/eg41/effag33/7g11/dffffddg10/dg48/7g17/3fffeffaffff7g12/bffff3fffffffffdff",
  "bffcffefffffag69/7fe7g16/bfff7ff5ff5cffff5g13/afffffffffcg62/bfffffff9g11/dbg11/dg11/b",
  "ffbg49/efffbg14/3ff7g26/7g74/7g13/effb7g16/bfff72f6ffffffff7fbg12/7g39/eg23/bg10/5ffff",
  "9f5bffffbbffffffff97fffff5fffffffbfffffbg10/bg16/bfbg154/7fffffffbg19/bf2f7fafeg15/bff",
  "fbg39/efffff6f6fffff3g16/eg17/bg29/eg39/efffffffbfffeg130/bg17/9f5fffffffff9f1fffbg21/",
  "dfffffff9fbg19/dg15/bfdg31/bf7fffff7fffd75f5g13/9fff3f99ff5g26/bffdg37/efff3g31/bfffff",
  "ffffaf9g51/5fffff3g20/7g23/7fffff7ffffffff7g35/dg23/7g141/dg16/7ffdffffffff7g14/7g11/d",
  "g49/bffffffffeffffffffbffbfffffbffbg23/dfffdg45/ag24/ag10/dffffffbffffff7fffefffff9bff",
  "ffffeffffag12/bg16/bg10/5fffffbedg246/"]

/-- Packed bitset 85 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask85 : Nat := sunMask% [
  "g196/eg35/eeg740/bffag17/bffbg23/bg53/bg16/effeg59/eg59/ag18/bfffbg25/bg10/eg36/efffff",
  "ag16/eg17/abg40/eg56/bffebfffffffbffffffbffbfbbg73/effffffbg145/effffffffbffffbfeg103/",
  "bfffffffbfffffffffbg31/bg177/bbg10/eg11/bfbfffag17/bg11/bfbg16/bg20/eg22/eg11/efffffaf",
  "fbbffffbbg10/bg17/bbg17/bg19/bg132/eg19/ag11/bfffffag29/bfbg35/bfeg31/bffffffbffbg19/b",
  "fffbfbbg29/bg40/efffbg14/bffbfffffffeg15/bfbg57/bg25/effefffffeg368/eg92/ag17/ag59/bg1",
  "6/beg247/"]

/-- Packed bitset 86 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask86 : Nat := sunMask% [
  "g147/6ffff7g23/5fc6g17/dg16/dg16/ee7ff7g510/7ffff7g26/bffdg50/dg143/aff57g11/7ffffbfff",
  "fffeg16/bg11/dg41/bffeg13/effeg16/7g22/dffffedg31/dg16/7dg23/b3g21/ag18/dffffffbg28/dg",
  "16/efefffffag14/7feffff7g12/afffffffff5g29/ddfdg58/abfffffffdff9g36/bg46/affffffbg13/b",
  "g30/7g11/7g62/7g32/7fbffffafeg17/efffff7g39/eg34/5ffff9f5fffffbfffffffff97g30/9g29/dg1",
  "47/bbffbfffffffcg11/9f8fff8fcg15/abffbfffffffbd9fbg14/bg12/cfffff6f6fffff3g14/7feg11/c",
  "fffffafffbfffffbg11/dfdg15/9g17/bg11/7fffffffbg143/bffffffff9f7bffffffff9fbfffbg21/dff",
  "fffffbfbfdg17/dg15/bfdg31/bf7ffff37fffdfdfdg13/95ff3f99ff5g26/bfddg37/afff7g38/dfdef8g",
  "51/5fffff7g20/7ffffeffefffffefffffffff7g11/5fd7g34/ddg165/dg19/dg35/dg58/eg10/ecfffffe",
  "g10/eg15/ddffdg45/eg24/ag10/cffffffag10/eg13/eg34/bg10/5fffffbeg247/"]

/-- Packed bitset 87 in the quad geo6r07neg x certificate. -/
noncomputable def certificateQuadGeo6R07NegXMask87 : Nat := sunMask% [
  "g176/7fe7g53/7g728/bffbg14/77g10/77g16/7g65/bffag33/7g31/7g45/7fffffff7g16/affff7g12/b",
  "ffffbg11/bbfffffefffffag69/7fe7g16/bfffffffff7fffff7g13/ag68/bfffbfffffffbg11/bbg80/bf",
  "fbffbfffffffbbffbg26/7g74/7g16/b7g14/7fbffffbfeffffffff7fbg12/7g74/7ffffbf7fffffbfffff",
  "ffffb7fffff7ffffbg19/bg177/bbffffff7g15/bfbfffag17/bg49/7f6fffff7g34/bg29/eg47/bg132/e",
  "g19/bf7fffffffffbfffffag29/bfbg35/bfeg31/bf7ffffb7g21/b7ff3fbbff7g26/bg40/efff3g11/7ff",
  "3g26/bfbg51/7fffff3g20/7g23/7fffff7fffff7ff7g59/7g170/7g85/effffffffbffbfffffbffffffff",
  "eg92/ag12/7ffffbg16/bbffffffeffffag29/bg10/7fffffbeg247/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R07NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R07NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R07NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R07NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R07NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R07NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R07NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R07NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R07NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R07NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R07NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R07NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R07NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R07NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R07NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R07NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R07NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R07NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R07NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R07NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R07NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R07NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R07NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R07NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R07NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R07NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R07NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R07NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R07NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R07NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R07NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R07NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R07NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R07NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R07NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R07NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R07NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R07NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R07NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R07NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R07NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R07NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R07NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R07NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R07NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R07NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R07NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R07NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R07NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R07NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R07NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R07NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R07NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R07NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R07NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R07NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R07NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R07NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R07NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R07NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R07NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R07NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R07NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R07NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R07NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R07NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R07NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R07NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R07NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R07NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R07NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R07NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R07NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R07NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R07NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R07NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R07NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R07NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R07NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R07NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R07NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R07NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo6R07NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo6R07NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R07NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R07NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo6R07NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo6R07NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [27430, 75412, 34144, 29842, 22376, 54802, 214794, 54818, 75583, 143, 22452, 54564, 9365, 22581,
    113764, 230849, 246926, 119999, 30986, 48223, 40919, 80272, 104161, 83520, 75631, 22646,
    103761, 161550, 119904, 83108, 100725, 52728, 50223, 29917, 30999, 104143, 55078, 75713, 9399,
    63378, 89246, 203545, 52528, 246948, 55048, 242795, 102388, 160474, 9915, 129434, 215073,
    9663, 117805, 83420, 9833, 146669, 224027, 242876, 63653, 104207, 242963, 28348, 158962,
    243002, 120120, 170048, 263182, 50886, 270114, 242911, 80378, 98598, 23383, 131770, 242943,
    164755, 55846, 56046, 28035, 11119, 55884, 10265, 27875, 55816, 89564, 155465, 256867, 51136,
    40457, 10670, 257213, 54025, 23510, 175575, 240219, 41299, 211751, 50305, 112033, 104768,
    175469, 31604, 219671, 745, 64120, 163297, 31649, 64456, 104294, 56152, 24289, 120586, 231691,
    56020, 10287, 28435, 55435, 30080, 155169, 23408, 55299, 38545, 131618, 63787, 41249, 850,
    153996, 23182, 120193, 113800, 91047, 10044, 64534, 76625, 105077, 36127, 112249, 166095,
    65463, 99732, 11958, 166266, 160635, 136649, 211040, 211980, 120742, 93604, 165296, 3367,
    57690, 100598, 131914, 2485, 91956, 76576, 76710, 243763, 181434, 221590, 87048, 318231,
    42249, 220101, 56534, 87221, 109825, 336792, 109785, 11812, 43254, 104724, 43272, 66047,
    28381, 92514, 3249, 155221, 221534, 80642, 23959, 42037, 332942, 258606, 176755, 127749,
    143145, 120762, 235991, 2432, 1874, 120798, 12331, 65391, 236576, 262289, 243324, 134668,
    151995, 76973, 31733, 11238, 12386, 302077, 190234, 57139, 49941, 173257, 315131, 42375,
    36215, 166770, 86416, 132301, 190137, 161665, 189024, 13163, 243520, 58063, 25560, 111187,
    85463, 236262, 77547, 14447, 43818, 148285, 192359, 243603, 243391, 38110, 100050, 143265,
    201580, 77679, 325569, 106613, 25836, 112918, 305921, 153980, 24179, 219741, 92059, 251115,
    185864, 81097, 243253, 101137, 219982, 112350, 51397, 238020, 272820, 81146, 31842, 131383,
    170670, 56365, 4371, 243337, 120715, 170713, 243477, 41729, 42278, 25367, 200863, 137568,
    25417, 102951, 258745, 39023, 138470, 147528, 176863, 37400, 286904, 237122, 243788, 36288,
    93725, 83868, 51501, 39458, 191379, 243564, 14546, 243590, 243795, 90177, 92387, 224888,
    266819, 177497, 224107, 132440, 84257, 43543, 267644, 152217, 173573, 210229, 67006, 52065,
    78586, 4181, 121826, 265786, 93266, 43657, 50006, 67267, 84367, 66360, 105756, 177179, 333545,
    3096, 235723, 59061, 14021, 41996, 114971, 177480, 127966, 165116, 315139, 4845, 271261,
    52145, 40565, 197000, 33899, 112364, 65918, 134238, 11759, 32273, 144988, 138426, 226786,
    189008, 127862, 43315, 2772, 51982, 106114, 118231, 66878, 147995, 43833, 175740, 12663,
    119183, 258792, 230091, 90216, 260845, 25657, 83922, 135278, 253201, 106303, 260917, 271206,
    202542, 258838, 12673, 145555, 78413, 29192, 207500, 243670, 131448, 53197, 84300, 42747,
    13689, 138730, 66249, 166438, 302626, 114778, 25807, 320545, 14938, 82457, 123207, 166636,
    209828, 84006, 43752, 210897, 15138, 165126, 24222, 67562, 284397, 119152, 145944, 31991,
    272999, 2883, 114560, 122983, 249480, 165584, 15440, 243891, 105497, 52852, 112822, 42694,
    28593, 138704, 106539, 243830, 285229, 68861, 68888, 26007, 258913, 243925, 332959, 94275,
    227064, 156727, 241707, 163688, 307291, 318721, 156801, 100446, 243957, 69090, 148405, 275880,
    110429, 349313, 285361, 275912, 94431, 296941, 4949, 338130, 281818, 240470, 213825]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [156980, 342833, 244159, 352859, 139442, 15940, 271038, 244187, 244220, 353697, 154581, 285592,
    278052, 110536, 357729, 175899, 307739, 189973, 331992, 193015, 299435, 100481, 94652, 149228,
    240551, 44521, 244547, 353383, 149352, 272631, 338248, 208223, 244570, 49145, 332055, 160090,
    167750, 291460, 328292, 244597, 94835, 317570, 70701, 107727, 353447, 359245, 36695, 298117,
    295473, 247869, 32852, 309452, 327405, 228050, 340032, 345665, 59337, 128716, 336269, 184789,
    71001, 17356, 294182, 210344, 244811, 358098, 289421, 249784, 59507, 348591, 257771, 262001,
    244854, 305352, 359340, 149671, 291860, 59735, 270643, 123652, 324485, 354784, 228220, 224597,
    228232, 123732, 95476, 244905, 221999, 204614, 59914, 59972, 30609, 146529, 140364, 337550,
    275450, 153383, 299878, 363078, 146202, 358804, 299904, 351928, 363099, 212630, 17943, 287996,
    322008, 128899, 244940, 305774, 337906, 244995, 150207, 328473, 228593, 86606, 315635, 308061,
    143680, 158048, 328946, 245088, 268610, 245157, 179150, 303154, 259762, 60118, 168423, 84939,
    259818, 290331, 194003, 60296, 152447, 158182, 136361, 18504, 245376, 135649, 338052, 245416,
    201858, 264349, 248251, 223048, 282439, 60645, 60716, 146274, 158326, 212931, 96421, 261127,
    245593, 213003, 7998, 338903, 18952, 245635, 357073, 245669, 331370, 73071, 349701, 351202,
    152578, 245738, 245744, 73204, 329604, 174831, 301287, 261136, 359568, 179886, 264576, 134469,
    187592, 213139, 79731, 182648, 331700, 245791, 174871, 26869, 189697, 245816, 172384, 245855,
    245875, 301370, 303102, 312535, 213181, 19957, 269378, 20017, 298950, 134773, 293748, 356961,
    221724, 245952, 347314, 290126, 141760, 79894, 246009, 246025, 246035, 97347, 350351, 47347,
    299008, 358868, 169343, 151084, 20219, 246048, 214758, 62018, 231298, 274981, 191096, 205322,
    62231, 107906, 117161, 246185, 246198, 107954, 107978, 194519, 248507, 20467, 230479, 246256,
    20598, 310340, 326417, 214210, 338465, 205416, 97693, 360012, 108291, 103347, 97758, 97770,
    99898, 269661, 246412, 327022, 108512, 229588, 180671, 47449, 74456, 308475, 307066, 255439,
    246425, 302040, 246437, 246454, 246474, 354692, 205506, 229655, 355421, 246501, 21311, 260537,
    293181, 246531, 126491, 255541, 108820, 299162, 264921, 111467, 321918, 117527, 246618,
    334219, 288884, 349099, 322727, 133426, 325682, 266691, 21696, 361710, 199923, 319841, 208930,
    299275, 333286, 246636, 355501, 248557, 328654, 310452, 246668, 80051, 246677, 225638, 313316,
    246698, 208996, 200020, 181095, 246709, 246732, 109180, 360836, 341856, 352066, 109314,
    175288, 343819, 98255, 169873, 321962, 339788, 48115, 175353, 324194, 246864, 318877, 85281,
    136141]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [7, 75385, 90904, 82029, 50197, 30935, 102354, 34173, 75532, 230802, 90930, 22527, 9149, 48177,
    35298, 30959, 85298, 9353, 200154, 203528, 153139, 80539, 145392, 137151, 50758, 235477,
    129380, 91420, 98399, 214856, 28017, 100684, 9547, 30041, 27643, 240, 242675, 569, 136145,
    229979, 75849, 22999, 604, 9857, 31233, 55204, 164343, 196946, 164457, 80251, 242990, 317394,
    146432, 131369, 197391, 34843, 55028, 30057, 206936, 203619, 222165, 155273, 247045, 137273,
    28779, 136185, 131682, 37855, 111847, 120242, 818, 315090, 99610, 41290, 181347, 120380,
    63407, 1002, 203230, 10017, 91894, 219626, 63925, 100868, 153580, 112085, 221465, 265744,
    120543, 120433, 51121, 1262, 164725, 63828, 76268, 176358, 249213, 35387, 215281, 152746,
    166002, 242013, 65868, 41475, 196800, 341880, 106594, 80749, 321726, 28155, 50946, 38507,
    76349, 243011, 63847, 76140, 265268, 40350, 37348, 65142, 197288, 65744, 25134, 170576,
    188900, 328366, 195281, 127770, 133638, 196284, 92736, 271125, 247345, 185914, 165383, 153270,
    152007, 65445, 290999, 286871, 192280, 122258, 52592, 186268, 203369, 67348, 54535, 35613,
    34302, 55830, 38931, 24307, 89929, 28812, 137655, 65126, 159404, 183031, 32210, 247257, 66464,
    170547, 81132, 65267, 288957, 282964, 170635, 250294, 196621, 185922, 154296, 2693, 103563,
    78173, 219812, 191669, 260764, 51253, 247482, 128182, 191707, 122099, 250315, 138485, 67652,
    247509, 247540, 92323, 159460, 210191, 39417, 40520, 106073, 242361, 215789, 135201, 210638,
    240407, 14586, 93140, 93768, 3680, 67720, 4567, 177003, 14796, 173538, 78480, 66175, 122440,
    38064, 118356, 14837, 278620, 78561, 122634, 265438, 161720, 203809, 186065, 41950, 111630,
    81023, 171649, 238258, 251833, 53514, 90346, 68334, 210128, 247663, 67495, 77842, 4775,
    176748, 103635, 15576, 163656, 37477, 156902, 282847, 172953, 360474, 116826, 44553, 157169,
    331319, 216988, 94945, 212387, 135424, 323075, 259413, 123527, 208423, 212508, 289127, 270962,
    210510, 280477, 239085, 140470, 193752, 337665, 302850, 220911, 245046, 79356, 304381, 190907,
    248128, 158200, 248144, 248229, 96248, 179412, 358376, 269124, 18943, 248314, 316577, 8468,
    150770, 318510, 135790, 222109, 357595, 130770, 346139, 164184, 245771, 323966, 144676,
    363114, 277441, 179936, 205171, 125833]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26, 37195, 9110, 40328, 224837, 127064, 85351, 130021, 232516, 54928, 9503, 111534, 40301,
    214888, 48284, 164719, 729, 248672, 100744, 55787, 120423, 1508, 27897, 43098, 4501, 270140,
    83301, 101439, 31309, 37614, 1443, 10982, 83457, 271162, 128046, 153324, 42155, 266312,
    173208, 83812, 28536, 2744, 138550, 25846, 91142, 306231, 167742, 298291, 71886, 193913,
    96362, 270820, 205816, 39905, 286164, 169097, 333498, 248857]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [221764, 9110, 9133, 9086, 27481, 91487, 9178, 113746, 127064, 31087, 256230, 63182, 248672,
    206923, 120423, 120211, 48284, 151926, 54928, 217, 155091, 31309, 55787, 11008, 3525, 100744,
    37614, 76355, 1443, 270140, 103383, 164395, 38707, 98516, 76428, 275744, 147203, 43098,
    166078, 144945, 28536, 147186, 226808, 77002, 66678, 114470, 260779, 177018, 258866, 265421,
    77740, 298291, 193913, 60450, 270820, 205816, 249978, 46856, 73490]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [26, 9110, 27481, 9086, 224837, 256230, 63182, 54928, 27951, 48284, 50236, 23256, 214701, 221,
    55787, 37614, 23474, 729, 3525, 248672, 100744, 120733, 120599, 23673, 1443, 143132, 290402,
    4501, 270341, 22668, 164395, 38707, 101439, 80426, 76355, 103456, 83457, 271162, 156076,
    247097, 153324, 56342, 146452, 262147, 173208, 144945, 83812, 260779, 289156, 265421, 253349,
    171526, 122641, 320270, 77740, 85995, 4301, 210242, 261746, 174282, 167742, 71886, 278207,
    79483, 270820, 217948, 249978, 292253, 8686, 169097]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [221760, 37195, 9110, 91487, 40301, 31087, 202231, 127064, 9178, 63182, 111876, 130021, 75963,
    23203, 9503, 37839, 113746, 214888, 120423, 31309, 11008, 143132, 258193, 92814, 76753, 1644,
    38707, 101439, 98576, 76355, 76428, 23920, 43098, 120906, 24395, 266312, 28536, 147186,
    102937, 92980, 92290, 2744, 222555, 89032, 170885, 238241, 101389, 7057, 298291, 193913,
    252012, 305514, 72678, 96362, 249114, 205816, 39905, 46377, 361569, 319660, 73490]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [221764, 82034, 88381, 80209, 230802, 9133, 75476, 22527, 131574, 249168, 100633, 119868, 91487,
    27521, 91420, 63182, 35298, 9178, 113746, 89228, 200154, 343, 164229, 109559, 27643, 119826,
    54379, 22999, 217, 130260, 22703, 334, 242675, 242768, 38324, 27951, 119700, 197580, 80537,
    83152, 225995, 151926, 241971, 164339, 76225, 120211, 100744, 76319, 120143, 64445, 104279,
    22761, 153567, 197271, 242990, 206923, 38707, 76355, 64630, 31669, 64681, 164700, 197357,
    99957, 181391, 252643, 41290, 76079, 203619, 146832, 55498, 155091, 1331, 91894, 38507, 23061,
    57641, 249247, 164684, 63925, 170506, 91781, 76406, 35362, 240225, 86972, 82316, 23041, 1262,
    53035, 252588, 99683, 55951, 1484, 1615, 100868, 91931, 49883, 243240, 188883, 127626, 12274,
    247345, 56342, 3525, 56460, 30446, 121102, 166286, 242704, 290999, 115057, 35819, 58798,
    92411, 159519, 166843, 249349, 68703, 48882, 243398, 170885, 94034, 1002, 160495, 55712,
    91660, 170990, 321726, 64148, 127398, 10463, 76428, 103456, 137935, 3268, 43098, 137982,
    156076, 11556, 56694, 41567, 170576, 242013, 163114, 232779, 176784, 243463, 191669, 153593,
    87060, 247125, 43177, 11254, 50389, 221613, 215356, 43239, 252721, 269943, 242297, 12458,
    122004, 12477, 127651, 85619, 138410, 122063, 135155, 14295, 105153, 138485, 4406, 115204,
    248927, 138142, 177529, 249370, 263381, 51554, 25701, 118111, 223716, 129659, 253254, 130557,
    314577, 66176, 138957, 219874, 263102, 81457, 316403, 28678, 48435, 98531, 134929, 112085,
    144471, 155779, 11160, 89713, 238207, 248935, 14205, 243311, 224854, 271121, 92115, 25201,
    92143, 120674, 164976, 56464, 147313, 247451, 230866, 128154, 195334, 78221, 201462, 112201,
    109817, 51877, 240874, 12013, 176806, 122022, 92888, 176835, 66057, 88999, 286871, 202596,
    247509, 176883, 251081, 39417, 66836, 42487, 34564, 58403, 154207, 93811, 87554, 265406,
    93228, 138927, 114629, 191713, 37728, 243906, 14697, 211902, 253238, 177003, 4685, 78499,
    41887, 66983, 278620, 24712, 122493, 256355, 156358, 170811, 342094, 203809, 171601, 166507,
    111630, 77740, 81023, 34596, 249542, 159747, 237757, 256397, 331265, 319157, 238478, 342733,
    156965, 358837, 116077, 320719, 198456, 148648, 209469, 69882, 26133, 291357, 36623, 216829,
    339326, 209555, 294254, 95431, 249855, 249878, 149778, 271703, 157588, 6875, 280403, 7094,
    7142, 161488, 302818, 327329, 239259, 79356, 352418, 79625, 7878, 125042, 72904, 249978,
    361569, 18943, 8055, 213068, 290075, 264618, 255042, 337330, 277441, 333498, 199227, 218654,
    329085, 107843, 189772, 248473, 107903, 189794, 338987, 191527, 341828, 239872, 97779, 214573,
    53849, 169476, 308456, 126296, 47495, 30812, 362363, 344945, 250195, 260527, 126415, 47605,
    21397, 305173, 334697, 108890, 315022, 307209]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [7, 75385, 82029, 30935, 34173, 37839, 9086, 102354, 145392, 85351, 22668, 98399, 235477, 37855,
    28779, 109543, 75491, 9353, 34843, 48284, 621, 131682, 111876, 111847, 80296, 146432, 197391,
    219626, 120380, 50758, 137151, 229979, 63407, 256230, 153580, 127470, 131369, 153270, 147186,
    52592, 240407, 93768, 103628, 106594, 164395, 84049, 120543, 28155, 41193, 63847, 76140,
    76268, 64210, 147203, 176380, 311030, 80841, 12129, 170635, 120906, 147130, 144945, 133717,
    260764, 152007, 191707, 122099, 25547, 215755, 14352, 40520, 242361, 14586, 93140, 129531,
    313060, 265421, 114741, 89032, 303462, 354456, 205816, 250405, 298857, 266560, 125833]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [37839, 34188, 9086, 164267, 64, 9275, 22401, 127238, 9204, 22668, 9353, 40335, 103383, 111876,
    23204, 85312, 80252, 48284, 28779, 49529, 34207, 75912, 104191, 41193, 693, 28163, 23101,
    31421, 534, 98583, 63821, 163429, 137324, 164395, 236167, 621, 1644, 130302, 1203, 55633,
    222232, 247064, 81041, 221479, 52785, 805, 232548, 173471, 260711, 10544, 64355, 790, 86853,
    164862, 311030, 12979, 256918, 133717, 128142, 247164, 121242, 181522, 122099, 115190, 78393,
    89032, 120013, 243081, 101084, 55969, 109724, 100816, 51020, 232154, 235672, 237117, 2235,
    154210, 102592, 80841, 207201, 120906, 196285, 215464, 51227, 196807, 54459, 53144, 262672,
    105980, 66627, 263276, 226808, 40502, 93698, 250320, 176919, 185752, 2872, 3825, 42545,
    129530, 12719, 68137, 213815, 265421, 118375, 67131, 161821, 100427, 162775, 216397, 330399,
    272288, 148638, 201349, 225256, 6262, 95406, 264230, 193470, 326059, 359041, 300570, 342540,
    278225, 220900, 298857, 354567, 292503, 110767, 252223, 279224, 210564, 250714]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [75385, 27481, 9086, 109543, 119937, 235477, 34843, 102354, 127238, 64, 48249, 163383, 54928,
    158884, 103383, 23204, 214999, 52956, 9547, 48284, 63477, 28779, 131682, 75912, 22668, 98583,
    28163, 120380, 197391, 31421, 146432, 185215, 164001, 98486, 23101, 63407, 285117, 250774,
    76349, 41193, 63821, 103628, 22471, 621, 260711, 120543, 127409, 30165, 137324, 153270,
    128142, 247164, 185607, 226808, 222359, 272916, 2814, 52592, 186269, 106594, 76596, 41105,
    10544, 1669, 83331, 237117, 51720, 185849, 311030, 80841, 12129, 133638, 31727, 215464, 51227,
    133717, 173471, 81301, 101053, 121242, 102968, 66627, 250490, 94159, 207257, 40502, 106059,
    260779, 176919, 129531, 12719, 68137, 43630, 265421, 114741, 38080, 248729, 84351, 186081,
    78832, 139039, 69270, 149156, 225256, 95406, 71886, 350228, 8468, 150819, 354567, 292503,
    255240, 113978, 250662, 342067, 316307]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [75385, 30935, 37839, 109543, 102354, 22401, 9275, 164267, 34843, 145392, 163383, 85351, 40335,
    202231, 34207, 98399, 37855, 111876, 28779, 31062, 197391, 9353, 151949, 9809, 28163, 137324,
    196746, 63407, 146432, 55633, 221479, 163429, 240407, 27969, 621, 1644, 120543, 153580,
    127470, 251648, 250441, 120906, 190111, 147186, 128142, 247482, 122099, 103628, 87636, 89032,
    160924, 260711, 28155, 55969, 31309, 49893, 51020, 237117, 76140, 2235, 101450, 247249, 93564,
    176380, 164888, 12129, 247087, 53314, 134178, 147130, 131975, 56622, 11935, 311895, 11377,
    262672, 89677, 263276, 77002, 241296, 14586, 177606, 48622, 129530, 173538, 177018, 67131,
    238241, 42916, 321853, 69270, 342341, 225256, 95406, 359041, 210510, 250981, 96097, 205816,
    158397, 250405, 250047, 265603, 150819, 19731, 266560, 248426, 180363, 328570, 20917, 357867,
    199803, 299209]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [221764, 75385, 90904, 9086, 80209, 88381, 230802, 9133, 102354, 34173, 27481, 63182, 22527,
    221444, 235477, 35298, 27643, 200154, 34843, 113746, 22999, 85298, 30003, 145392, 137151,
    80537, 54928, 9547, 221, 100633, 130260, 242675, 27951, 31052, 103383, 48284, 63477, 80296,
    22668, 104212, 76319, 100744, 285117, 197391, 242990, 258387, 146432, 202245, 86646, 164339,
    41193, 131369, 28779, 41290, 98486, 197271, 111847, 55787, 315090, 120211, 131682, 64681,
    164395, 256230, 38707, 76355, 23256, 76406, 263230, 23061, 63407, 120543, 98516, 37614, 64630,
    164001, 76079, 120380, 23673, 91894, 50946, 170506, 153580, 63821, 53035, 265744, 80749,
    23041, 38507, 1262, 76264, 23920, 105090, 243240, 206341, 3525, 247164, 222359, 2814, 52592,
    14586, 333735, 103628, 270341, 341880, 106594, 54535, 127409, 100920, 104423, 76349, 30165,
    164725, 91931, 63847, 37348, 65142, 80841, 271121, 251148, 185918, 185922, 165383, 130461,
    133717, 153270, 49929, 81301, 38006, 320530, 183548, 166286, 121242, 156099, 191707, 147821,
    25547, 14295, 138485, 176893, 251081, 4406, 237195, 267398, 176919, 253254, 253323, 263102,
    243398, 186065, 320270, 67348, 226155, 91660, 170990, 154157, 83331, 103456, 64854, 190082,
    52829, 89713, 119072, 137655, 160616, 183031, 102798, 196987, 287336, 43098, 336157, 311030,
    170576, 242013, 12129, 127624, 128046, 196621, 133638, 196284, 247345, 56342, 144945, 137701,
    51253, 128154, 195330, 65522, 191602, 11365, 121150, 11935, 112201, 269943, 38020, 11381,
    42391, 12477, 240874, 56627, 177251, 128182, 102968, 185607, 57216, 132383, 88999, 286871,
    66719, 14352, 260779, 39417, 40520, 242361, 66836, 115204, 58271, 35819, 215789, 148271,
    98954, 88522, 129531, 78421, 24657, 24680, 111309, 78499, 290951, 66983, 265421, 114741,
    118133, 273023, 122634, 78644, 248729, 170885, 84351, 77740, 106670, 81023, 200961, 15588,
    159747, 184298, 15616, 256389, 78832, 139039, 101872, 250342, 300426, 69436, 339851, 111378,
    36623, 360474, 174282, 44553, 309966, 289127, 149684, 123632, 88611, 124005, 326070, 30638,
    71781, 71886, 303462, 340564, 326337, 337665, 225492, 248144, 60450, 259929, 251413, 96456,
    249978, 18943, 240664, 316577, 8468, 150770, 318510, 46856, 222099, 73196, 323966, 347608,
    311693, 73490, 189772, 248473, 320075, 251429, 189794, 20431, 341828, 250896, 62505, 288811,
    339600, 108890, 324165, 299209, 21579, 316307, 40175]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7, 26, 9110, 30935, 28017, 37278, 119937, 196946, 164457, 40818, 48249, 23233, 37855, 30041,
    90930, 258499, 23474, 203619, 214701, 229979, 155273, 10017, 4501, 247632, 203528, 185215,
    28155, 215102, 266923, 30057, 76140, 176358, 197288, 170635, 247097, 290402, 65868, 262147,
    134181, 154296, 2693, 196800, 272916, 31780, 135201, 186269, 14796, 66175, 66176, 122440,
    278620, 203809, 111630, 238258, 198425, 280477, 146214, 278207, 343190, 341309, 302850,
    260020, 19492, 8686, 133156, 125833]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26, 75476, 91487, 119937, 89228, 9178, 40818, 27521, 37278, 64, 334, 465, 48249, 52956, 37254,
    343, 89389, 109559, 28163, 100652, 63860, 275744, 234848, 206923, 203619, 146832, 120143,
    260711, 185215, 98583, 155273, 252580, 181391, 104279, 76892, 31295, 76596, 28155, 197357,
    80793, 76428, 91781, 3268, 260799, 41567, 195323, 247097, 92115, 155757, 31727, 290402,
    221613, 12452, 122004, 272916, 251787, 135201, 186269, 3718, 12719, 66176, 278620, 203809,
    165043, 111630, 225256, 95406, 260020, 135790, 19492, 320351, 292503, 251573, 342067, 334697,
    130940]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 9110, 75476, 127267, 119937, 28017, 37278, 258499, 64, 465, 52956, 30041, 54970, 37254,
    343, 28163, 48249, 91496, 40818, 214701, 100652, 117774, 134075, 63860, 63251, 196774, 23233,
    160534, 266923, 98583, 146832, 234848, 76892, 275274, 260711, 76596, 127396, 28155, 120616,
    80793, 76428, 48377, 64198, 247097, 31727, 290402, 65868, 12349, 153758, 137830, 12452,
    122004, 272916, 31780, 176623, 57365, 12719, 4046, 138973, 253357, 165043, 89087, 300690,
    280469, 278207, 302850, 315754, 260020, 19492, 125833, 352956, 201146, 251573, 342067]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [7, 82029, 75476, 30935, 91487, 89228, 9178, 127064, 28017, 119937, 9353, 196946, 155091,
    151926, 241971, 206923, 90930, 37855, 146832, 203619, 240, 30041, 80251, 120143, 252588,
    275744, 153567, 65868, 343, 229979, 185215, 28155, 197357, 155273, 219626, 76428, 91781,
    76140, 197288, 170635, 166078, 247097, 31727, 48427, 154296, 258735, 191669, 260764, 122099,
    67652, 210191, 31780, 251683, 135201, 240407, 93768, 186268, 14796, 258866, 278620, 203809,
    165043, 111630, 339326, 278207, 302850, 135790, 8686, 179936, 125833]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 221760, 75385, 9110, 82029, 30935, 9133, 102354, 34173, 37839, 91487, 75532, 127064, 202231,
    90930, 249168, 145392, 50758, 109543, 22703, 91420, 9178, 63182, 113746, 9353, 89228, 37855,
    34843, 9149, 27643, 229979, 137151, 31087, 38324, 75553, 151926, 80251, 111876, 242675,
    206923, 818, 130021, 10133, 27969, 621, 151949, 98399, 196946, 146432, 129380, 63407, 64210,
    222165, 91894, 11008, 203619, 197391, 242982, 155091, 196746, 109559, 120433, 28779, 111847,
    50999, 164700, 120543, 31309, 76225, 120242, 84049, 38707, 51121, 155273, 10463, 98531,
    153580, 238241, 243081, 197357, 49893, 243071, 76428, 100868, 112085, 127470, 38931, 159057,
    2258, 11556, 137375, 258193, 185914, 247369, 147186, 247482, 290999, 57322, 4406, 118217,
    68703, 278620, 48882, 161720, 170885, 42916, 1644, 28155, 55969, 104423, 34302, 55830, 164725,
    103456, 76140, 23920, 64761, 65028, 137935, 32210, 147203, 137982, 336157, 176380, 170561,
    65744, 219988, 248931, 170576, 188900, 14205, 170635, 120906, 211350, 250294, 92115, 247345,
    163313, 92143, 120821, 185922, 147130, 48427, 30107, 154296, 2081, 2693, 57833, 177226, 42194,
    191669, 260764, 152007, 251768, 275844, 14240, 25533, 122099, 77002, 115084, 247509, 36260,
    39417, 240407, 93140, 67720, 58798, 118256, 147973, 253410, 118111, 127872, 173538, 177018,
    211997, 122493, 42835, 165801, 89032, 203809, 111630, 77740, 15501, 251833, 123265, 118408,
    115879, 148492, 15954, 333847, 251935, 36623, 94692, 59182, 94945, 7057, 210510, 298291,
    280481, 360577, 268495, 220911, 193913, 190907, 252012, 72678, 228788, 60973, 205816, 39905,
    361569, 250405, 252117, 213068, 250063, 290019, 363127, 294442, 315831, 135790, 222109,
    288356, 255042, 277441, 19902, 266568, 252170, 252182, 125833, 73490]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [37195, 27463, 230802, 35298, 30959, 203528, 200154, 28017, 22999, 214888, 9503, 91450, 240,
    48342, 40301, 23203, 86303, 75963, 120423, 315090, 30041, 86797, 41290, 127166, 80749, 265744,
    136185, 215281, 166002, 242013, 251776, 1002, 63925, 56679, 1262, 219638, 65126, 159404,
    197288, 65267, 24395, 57741, 2027, 65400, 165383, 65445, 56460, 250315, 252355, 92980, 92290,
    13343, 37704, 93768, 3680, 66175, 118356, 81023, 203477, 82909, 302850, 125042, 349270, 46377,
    248314, 83039, 19741, 179936]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [82034, 148, 75476, 35298, 200154, 40335, 30959, 80346, 54379, 127166, 22999, 235931, 86303,
    82199, 217, 334, 27951, 41290, 120211, 144013, 23203, 164339, 10015, 164684, 35362, 242013,
    51447, 43304, 94034, 160924, 55712, 321726, 63925, 1262, 91781, 80610, 56692, 133653, 56342,
    57758, 82416, 164976, 49922, 65445, 56460, 251674, 215755, 115057, 92290, 98878, 93768,
    177003, 201714, 67131, 170811, 81023, 41982, 265468, 342341, 291357, 361648, 264148, 273621,
    298320, 79356, 136842, 354460, 96097, 125042, 83039, 250047, 265603, 19731, 333498]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [82034, 9086, 230802, 35298, 75491, 200154, 30959, 22527, 40301, 235477, 85351, 80537, 22999,
    217, 164339, 100744, 41290, 120211, 256230, 80749, 265744, 242013, 106594, 94034, 240, 50946,
    38507, 219626, 1262, 30057, 53035, 91781, 219638, 63847, 43098, 127770, 56342, 65445, 56460,
    191707, 250315, 92980, 215755, 43304, 52592, 93768, 3680, 253238, 177003, 66175, 118356,
    114741, 165848, 81023, 291357, 337665, 302850, 79356, 354456, 248314, 316577, 333498, 179936]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [37195, 27463, 82034, 75453, 30959, 80346, 50794, 203528, 91450, 214888, 27951, 27680, 23203,
    86303, 144013, 240, 315090, 219543, 127166, 104493, 166002, 51447, 43304, 94034, 75776, 10015,
    160924, 51152, 63925, 56679, 30057, 80610, 56692, 144148, 207201, 128011, 57741, 57758, 2027,
    82416, 2600, 164976, 65445, 56460, 115027, 250315, 252355, 135155, 215755, 92290, 101695,
    155330, 93768, 66175, 201714, 67131, 339816, 203477, 342496, 145155, 354460, 214405, 83039,
    179936]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [230802, 27438, 235623, 219405, 34188, 214798, 143, 154, 75543, 126993, 164229, 163215, 63182,
    127238, 242795, 48223, 209086, 54928, 217, 63219, 9353, 34765, 63243, 85312, 9275, 161550,
    40335, 63265, 34207, 75631, 204, 30986, 23204, 242679, 104142, 55078, 53939, 34779, 76087,
    89246, 80252, 63378, 127288, 22742, 99635, 252543, 109559, 38375, 197618, 143044, 240168,
    49529, 120065, 136630, 252569, 252596, 236549, 144393, 252671, 28035, 27875, 222232, 175634,
    27969, 257825, 63596, 84049, 175469, 51183, 242943, 241981, 75935, 534, 9833, 56150, 120112,
    64726, 127396, 38488, 55633, 55820, 114162, 1484, 31333, 23076, 41094, 86891, 252643, 28163,
    219543, 11035, 303600, 235672, 89433, 249262, 164700, 101084, 77179, 10115, 111554, 173196,
    137254, 23722, 55700, 76225, 81041, 117874, 250445, 31617, 64383, 693, 252636, 155517, 206028,
    176323, 182996, 86020, 86035, 82501, 111579, 237117, 64355, 127475, 196746, 197391, 38545,
    127540, 91047, 63931, 23687, 221479, 120457, 219563, 31476, 83728, 1060, 232154, 144744,
    260711, 109724, 160924, 38579, 288954, 127745, 144305, 197905, 166157, 185535, 92514, 85448,
    170428, 35883, 82520, 89478, 173721, 207076, 12122, 136647, 221966, 127742, 252963, 252988,
    243311, 195323, 145391, 92115, 36166, 2485, 78112, 185918, 28524, 2672, 91987, 165420, 215515,
    247434, 173457, 24473, 121427, 29047, 252838, 54459, 185574, 43274, 181532, 260878, 1203,
    11440, 3268, 111161, 171033, 92059, 203322, 226244, 318959, 166009, 133702, 56694, 165310,
    211798, 173740, 98563, 128078, 2505, 171196, 162724, 2627, 263436, 2693, 57798, 80682, 133741,
    54107, 65463, 87062, 114400, 247151, 11254, 82624, 202588, 105068, 57149, 114260, 215361,
    43239, 101243, 12495, 252848, 51902, 119597, 83852, 105980, 176835, 66627, 66057, 252870,
    101248, 185966, 40502, 250334, 42483, 58269, 35819, 186058, 134267, 24645, 24716, 253126,
    175440, 146059, 12836, 300151, 31827, 64800, 156026, 164020, 219741, 102427, 156076, 117958,
    263310, 25136, 196285, 243437, 171262, 78173, 336792, 121102, 41716, 50389, 241211, 243865,
    186149, 162763, 159218, 135180, 31935, 253017, 105224, 263367, 176893, 128300, 115190, 106071,
    132016, 248927, 114541, 250837, 93111, 253030, 68590, 181776, 252937, 57511, 3936, 15487,
    118111, 253238, 243670, 253301, 88544, 130557, 230125, 42732, 119767, 106443, 249421, 68137,
    253334, 3022, 213815, 13699, 129545, 106539, 90310, 118139, 177049, 253094, 80977, 12786,
    13854, 43657, 143265, 173963, 166542, 238241, 185397, 243736, 106661, 32082, 15534, 3152,
    173666, 77089, 138380, 251730, 92004, 240874, 202513, 66647, 279304, 115083, 138485, 188726,
    307538, 92323, 58190, 184931, 251083, 261907, 250818, 243554, 66878, 118256, 122288, 92387,
    43833, 253196, 253398, 128426, 138868, 154335, 67996, 253205, 132465, 138632, 261509, 243906,
    78393, 156312, 129659, 253254, 48822, 253430, 122478, 156578, 145712, 81490, 83977, 78670,
    87350, 42948, 15501, 4211, 53514, 90365, 202734, 13989, 68405, 191793, 173310, 186107, 135332,
    106825, 145733, 39701, 40544, 39716, 66405, 49965, 105839, 57560, 32116, 29413, 160694,
    203722, 84223, 119128, 251624, 101317, 37434, 38052, 177529, 58998, 53182, 68106, 129530,
    81486, 93266, 50006, 105741, 186081, 15041, 68463, 156008, 85716, 165118, 153632, 34596,
    68946, 154455, 253465, 238324, 216228, 253513, 69071, 100446, 258976, 328714, 177780, 344007,
    81650, 253583, 249611, 253600, 34050, 202759, 253621, 69457, 216397]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [342833, 116077, 352859, 139418, 340738, 360540, 161372, 263625, 257256, 198458, 154581, 44072,
    53551, 167095, 192694, 253695, 210290, 197075, 259101, 269964, 44110, 198482, 237430, 69827,
    253718, 183077, 358148, 357729, 306447, 300779, 323460, 349956, 315303, 257412, 16342, 52236,
    315320, 250581, 116424, 259252, 253829, 361792, 207957, 253849, 139631, 171866, 182067,
    224545, 5490, 318273, 351638, 253871, 307761, 253872, 294071, 233362, 90647, 172940, 216747,
    361959, 356853, 216782, 212261, 253930, 202191, 266777, 149192, 294120, 225256, 182179, 94652,
    344055, 113226, 119539, 186569, 360474, 118635, 116824, 336485, 320805, 84571, 298119, 363148,
    356042, 139992, 130579, 254115, 228050, 189405, 134382, 295499, 249750, 32894, 345067, 340527,
    146099, 254181, 254197, 337977, 341224, 298213, 300288, 242643, 17356, 345074, 299742, 233542,
    59450, 285762, 254236, 212467, 285806, 337010, 247932, 254256, 254272, 362472, 284663, 44889,
    259413, 193354, 327928, 324485, 280299, 289481, 309069, 254344, 71563, 193470, 71582, 225291,
    38243, 53641, 157612, 259477, 161463, 71700, 254374, 359043, 209739, 193695, 167948, 71886,
    298312, 174465, 45640, 26432, 254410, 346027, 342540, 254430, 212667, 347790, 270036, 244949,
    174515, 72135, 280648, 336420, 124264, 99321, 95698, 72415, 161505, 217742, 254537, 245123,
    254553, 132940, 289769, 355991, 326756, 150262, 343022, 79437, 168479, 187340, 79483, 18388,
    250981, 344863, 338285, 254611, 245390, 245418, 254665, 305812, 182538, 182555, 254678,
    204824, 96172, 309495, 351963, 254714, 286096, 60631, 239298, 254732, 356791, 310635, 254790,
    254809, 284484, 249994, 61033, 61166, 230326, 202966, 234184, 254853, 352327, 277262, 199081,
    184080, 96652, 33065, 125177, 279312, 228948, 96800, 305605, 278262, 298781, 254934, 125338,
    33111, 73128, 254948, 46865, 205056, 73180, 316632, 229101, 248348, 286241, 255068, 176080,
    153425, 145469, 277441, 205155, 317035, 311355, 317207, 141675, 61550, 73547, 304593, 8854,
    136425, 160889, 305994, 33201, 34092, 255178, 33262, 255193, 61883, 354638, 141852, 195956,
    73859, 250623, 73918, 187989, 188007, 333169, 251429, 107906, 110794, 239716, 110803, 113359,
    341584, 308353, 117176, 197493, 151204, 326215, 352758, 340619, 326238, 307016, 255270,
    250652, 62396, 286531, 326967, 33349, 205416, 196037, 321279, 97731, 205876, 255397, 338488,
    319809, 262958, 308504, 305173, 255541, 143932, 108834, 129825, 47636, 255583, 21467, 255584,
    255609, 224791, 265039, 359676, 356419, 250736, 110996, 305210, 52448, 255711, 74813, 299275,
    299287, 255728, 255760, 255779, 281360, 255811, 255861, 142699, 195048, 188397, 255987, 40726,
    29736, 181195, 358285, 331231, 88296, 49372, 75114, 256009, 256031, 21928, 301597, 195130,
    126745, 339703, 129278, 117675, 75225, 278456, 126851, 151884, 205622, 75276, 256118, 88335,
    357831, 29765, 256154, 49438, 256195, 256218]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [12, 82034, 75412, 52899, 88381, 34144, 40258, 64, 9133, 75476, 9235, 54802, 28097, 91487, 9365,
    9178, 54379, 130260, 200154, 119826, 89228, 203545, 9541, 22703, 85836, 83317, 23001, 129415,
    258499, 27951, 137166, 119700, 63435, 52528, 104213, 55048, 33851, 37224, 153567, 82199,
    257845, 120211, 249276, 334, 82115, 63661, 242990, 257047, 76293, 38324, 83284, 10011, 170990,
    249168, 22611, 249247, 183520, 279009, 64445, 137324, 275111, 235655, 103383, 28373, 197357,
    64630, 55676, 35362, 64306, 989, 279728, 23061, 130302, 98583, 53035, 91420, 82316, 55951,
    23041, 63779, 247064, 76428, 134929, 76253, 49883, 38457, 51227, 91660, 120501, 38443, 11424,
    11160, 42020, 138367, 78042, 81175, 232779, 56365, 42443, 166507, 285229, 48435, 224962,
    226155, 57641, 109634, 76442, 1262, 56046, 91781, 98634, 137982, 65137, 2258, 164899, 272820,
    256246, 127626, 92103, 12274, 251710, 155757, 56342, 25201, 164976, 25283, 258735, 243540,
    43304, 93698, 115204, 138142, 118231, 243603, 92411, 88537, 114629, 53500, 263102, 316403,
    14961, 94034, 106613, 243081, 160495, 55712, 64148, 51136, 252588, 137935, 311030, 211301,
    78009, 238207, 248935, 188883, 306106, 146592, 28938, 57787, 188938, 57833, 153775, 215697,
    134632, 56464, 284323, 192246, 253180, 207257, 147839, 242704, 147366, 143322, 210171, 93045,
    290871, 85463, 290604, 4406, 145944, 176580, 99683, 2883, 48734, 166815, 159519, 52022,
    215879, 138927, 263381, 152217, 25701, 122399, 177003, 42668, 136277, 171473, 32448, 138957,
    249395, 147404, 127892, 78554, 106490, 118375, 78561, 48882, 191763, 67267, 77708, 285204,
    275367, 251818, 173977, 41982, 68888, 210128, 77829, 181879, 300261, 105861, 332959, 106916,
    156727, 68972, 241707, 256389, 100103, 162820, 349313, 257669, 250966, 362985, 308903, 206646,
    256425, 16056, 69882, 238622, 267940, 174242, 209555, 116814, 193131, 189331, 274846, 256620,
    283236, 154769, 294254, 328861, 257776, 359288, 140337, 299800, 7142, 259577, 161488, 322008,
    17955, 124117, 302818, 26500, 337585, 298484, 360632, 144370, 315754, 72904, 8055, 168866,
    221095, 79711, 264576, 26871, 337330, 340600, 301370, 292503, 131564, 256816, 360766, 136443,
    304637, 260210, 317945]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [221764, 29842, 54818, 9281, 27521, 131574, 83108, 75738, 75713, 117805, 113746, 242768, 9399,
    31421, 243002, 206316, 119868, 28439, 153996, 232548, 226014, 76319, 243100, 28779, 41290,
    240219, 75912, 257203, 790, 23182, 230849, 38290, 22668, 24289, 28078, 76406, 55435, 52728,
    30999, 83520, 83152, 27643, 38390, 76355, 10287, 82173, 130404, 256918, 232400, 185505, 35937,
    133717, 290999, 84257, 135320, 113764, 155091, 1644, 36127, 38707, 91894, 131770, 103951,
    103456, 30336, 65078, 243240, 120742, 207201, 100598, 120762, 170670, 25181, 31727, 4371,
    134668, 65952, 176806, 144988, 115057, 188827, 235083, 37637, 213755, 185752, 93831, 93228,
    53486, 53189, 67131, 161821, 67196, 86462, 100427, 329332, 237757, 161875, 227124, 353697,
    53557, 224114, 171910, 251339, 123654, 324254, 7165, 261102, 351928, 240925, 280602, 26495,
    343256, 195814, 327329, 261127, 250010, 7990, 73204]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [29834, 221764, 257020, 37554, 164250, 22374, 82069, 163388, 131574, 119937, 145403, 127107,
    28016, 158883, 63298, 48237, 63251, 75738, 113780, 33639, 9401, 219421, 111535, 790, 50414,
    206316, 31421, 120379, 75912, 22658, 275219, 1644, 91465, 170153, 257338, 1374, 120628,
    104957, 83330, 120486, 156552, 109915, 130404, 147077, 303630, 56748, 211350, 68480, 39465,
    93831, 152167, 127348, 3225, 1029, 76809, 1442, 88927, 104241, 30336, 64819, 249286, 219757,
    261801, 92633, 170546, 189928, 80891, 41592, 225858, 256918, 307388, 2016, 128127, 163232,
    183216, 153004, 283085, 163555, 57204, 122907, 37684, 188827, 176908, 52603, 238121, 266951,
    58417, 118329, 123026, 53197, 67087, 257648, 67131, 100427, 161875, 148368, 257242, 363153,
    322088, 355652, 224114, 253983, 257193, 149774, 283378, 363176, 128834, 7128, 183719, 358434,
    280602, 26495, 26578, 349265, 250010, 7990, 320231]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [221764, 22374, 54818, 82069, 222132, 163388, 131574, 119937, 48249, 83108, 48237, 127107,
    113746, 63251, 113780, 243002, 63298, 31421, 119888, 28439, 240219, 76319, 275219, 790, 50414,
    263225, 243100, 75912, 164001, 257203, 28779, 214368, 231727, 22668, 28078, 76406, 119855,
    27643, 120628, 104957, 76355, 131122, 243240, 130404, 56748, 256918, 289145, 68480, 128127,
    133717, 135320, 48284, 127348, 38707, 3225, 321712, 10544, 112241, 88927, 170375, 10879,
    164779, 64819, 236810, 261801, 260799, 170546, 166032, 225858, 57690, 165343, 258192, 31727,
    2016, 35746, 56899, 153270, 183216, 121068, 115057, 67689, 188827, 185700, 181597, 303757,
    176908, 52603, 93831, 266951, 115276, 93228, 118329, 106516, 185376, 201598, 86462, 161875,
    148368, 139082, 348202, 189236, 257242, 322088, 53557, 220484, 171910, 294129, 45168, 123654,
    210027, 257193, 259616, 280602, 288190, 315000, 150819]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [29834, 221760, 257020, 37554, 164250, 29842, 22374, 37839, 127107, 63298, 28016, 158883,
    145403, 113746, 63251, 75738, 113780, 219421, 33639, 9401, 665, 119868, 111535, 206316, 83153,
    76319, 1644, 76406, 83520, 1144, 104241, 257203, 31642, 120379, 91465, 27643, 34802, 85330,
    3225, 30336, 156552, 249286, 243240, 80891, 207201, 211350, 210703, 22808, 155091, 36127,
    64280, 38707, 1029, 76809, 1442, 64819, 51366, 219757, 242226, 170546, 64919, 215979, 147077,
    225858, 53314, 4371, 134668, 153004, 163555, 57204, 122907, 37684, 213755, 52603, 238121,
    165584, 265406, 171421, 118329, 156334, 53197, 67131, 170805, 100427, 328189, 103046, 257242,
    259057, 331925, 363153, 224114, 207870, 253983, 85774, 254297, 257193, 123940, 358434, 26495,
    343003, 327329, 26578, 261127, 250010, 7990, 363185, 258374]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 221764, 75412, 88371, 257020, 34144, 29834, 40258, 50686, 22374, 34172, 164250, 9133,
    22363, 105, 48237, 54802, 82069, 91465, 54907, 75593, 130260, 200154, 63251, 145403, 219464,
    9262, 28016, 201528, 54913, 202224, 118883, 31108, 103434, 31191, 111535, 127107, 83317,
    146669, 236757, 129415, 48265, 9401, 9541, 257047, 144818, 235655, 257845, 75738, 10011,
    249168, 83114, 38324, 63298, 23036, 152853, 41038, 170153, 303368, 23001, 258499, 334, 153107,
    64630, 184877, 83432, 100664, 275219, 127348, 120432, 28744, 112069, 50964, 64306, 55424, 299,
    82316, 56109, 55913, 28425, 309378, 104363, 89125, 120486, 35700, 83153, 1374, 104957, 113795,
    49883, 92044, 321447, 206341, 131889, 159208, 343845, 209173, 163232, 176700, 103385, 134581,
    51291, 36127, 57641, 49582, 1049, 88927, 83330, 134929, 144861, 23468, 30204, 63821, 159056,
    89641, 183031, 189928, 248935, 39192, 89769, 56319, 211350, 12274, 289145, 166728, 15288,
    37684, 118204, 78304, 2883, 202683, 166815, 114629, 257638, 147400, 66217, 257648, 13941,
    120628, 3225, 28381, 51136, 76809, 1442, 82351, 98541, 76442, 35568, 1507, 183180, 137935,
    261801, 112363, 92633, 155247, 257583, 185488, 303630, 53311, 100372, 307388, 188923, 155549,
    43139, 2016, 128127, 226382, 56899, 153775, 185550, 134632, 137545, 235689, 132313, 153004,
    122907, 122917, 231485, 34995, 153199, 289249, 243540, 247556, 188827, 231772, 4406, 39455,
    122216, 181597, 52603, 3691, 226446, 287315, 93802, 66904, 266951, 13544, 58980, 215879,
    119222, 260917, 152167, 29187, 136277, 13638, 24657, 173582, 122448, 138730, 78554, 200400,
    122493, 191759, 308877, 339798, 256955, 170907, 166482, 13924, 278863, 100427, 203910, 106916,
    177670, 350954, 191394, 287444, 257242, 16035, 355652, 224112, 317528, 16599, 287599, 220484,
    201830, 253983, 361445, 208183, 111419, 116814, 287686, 327686, 116845, 345502, 251339,
    263036, 257751, 257770, 44929, 302710, 6454, 256637, 59865, 359288, 283378, 135547, 322429,
    183719, 358434, 26495, 283477, 153396, 124291, 298484, 26578, 314998, 136361, 144370, 18836,
    236962, 349265, 229050, 218165, 19869, 19884]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [22271, 75453, 37554, 75491, 91354, 203545, 119826, 91371, 27951, 75476, 143036, 179, 31421,
    120211, 9178, 127064, 113770, 9365, 37224, 10133, 52528, 257338, 83284, 64210, 54379, 219421,
    98462, 55048, 22658, 226155, 1262, 34312, 78042, 302589, 270324, 285229, 173977, 205712,
    256425, 358080]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [38271, 22271, 22276, 91354, 91371, 75453, 119826, 37554, 10133, 134199, 55000, 83284, 104493,
    77682, 219421, 55049, 1464, 188687, 159117, 302589, 106378, 111301, 170805, 172018, 316912,
    187465]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38271, 22271, 91354, 91371, 40833, 22440, 75453, 203545, 119826, 52542, 55113, 85331, 119922,
    55000, 83284, 214368, 35306, 31421, 1262, 28779, 165357, 159117, 159270, 111301, 130102,
    106490, 171644, 173977, 187465]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [9117, 75453, 37554, 75476, 37839, 27904, 9178, 143036, 120211, 127064, 10133, 126982, 40946,
    276146, 50829, 226155, 176358, 113764, 257338, 104335, 55049, 243081, 104493, 64210, 127582,
    65174, 90989, 3495, 170805, 156655, 77682, 105724, 54379, 219421, 89529, 55951, 63779, 188687,
    35362, 31642, 53314, 302589, 37704, 122236, 106378, 77633, 285229, 205712, 330658, 150132,
    140693, 234019, 301287, 297450]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [12, 221764, 88381, 34144, 22374, 102342, 75491, 54802, 9133, 248672, 91371, 48249, 48237,
    82069, 130260, 35306, 104127, 163388, 9235, 9262, 63251, 179, 119888, 83108, 200154, 203545,
    222132, 52542, 119937, 119826, 63298, 83317, 258499, 127107, 129415, 23001, 113780, 202224,
    31421, 9541, 54901, 118883, 37224, 203560, 236757, 144818, 242990, 22658, 257845, 119855,
    249168, 103434, 83284, 28381, 64630, 28744, 263225, 75912, 263168, 41038, 215019, 257339,
    37946, 104466, 91420, 170153, 275219, 120432, 1244, 164725, 63821, 28078, 120486, 213701,
    28779, 231727, 103385, 91660, 120628, 50414, 86941, 214368, 85331, 321712, 104957, 130284,
    98583, 23041, 247064, 1262, 30204, 49883, 120501, 183031, 43098, 57641, 249247, 131122, 1442,
    83330, 112069, 1507, 127471, 114199, 35892, 206341, 109915, 78042, 289145, 176784, 262172,
    137545, 39455, 98954, 166507, 160495, 1049, 109707, 51022, 82351, 88927, 134929, 170375,
    10879, 251119, 137655, 185865, 321447, 89641, 138367, 119108, 261801, 92633, 271165, 260799,
    104626, 303630, 56748, 256918, 56319, 92103, 271121, 165357, 134669, 128127, 192168, 272916,
    39465, 134254, 291009, 181597, 138142, 101280, 232876, 58417, 13638, 159270, 24657, 118329,
    111301, 147404, 130102, 67087, 257648, 122493, 191759, 122634, 106613, 1374, 127348, 130302,
    164680, 38507, 76349, 23877, 55692, 76127, 11117, 185849, 161081, 28827, 311030, 119749,
    211301, 266051, 156089, 2326, 166032, 155247, 53311, 225858, 127624, 282964, 100372, 307388,
    155549, 2016, 2033, 262293, 51227, 2588, 164976, 56899, 153775, 183216, 121068, 284515, 77469,
    283085, 284327, 226786, 147821, 105150, 253180, 57204, 15288, 207257, 258763, 153199, 289249,
    190263, 242349, 243542, 43304, 112659, 31991, 43390, 176908, 2814, 122246, 52603, 186269,
    92411, 88537, 93802, 90192, 48734, 266951, 202683, 84249, 67884, 128488, 152167, 138927,
    257910, 152217, 122399, 253229, 78421, 68770, 173582, 210122, 249395, 53500, 41879, 106490,
    303814, 118375, 253357, 177402, 243718, 42854, 316403, 203369, 114815, 36458, 190318, 14938,
    270324, 256955, 152262, 247633, 201598, 94034, 275365, 278863, 173977, 68972, 257097, 161875,
    148368, 177700, 356765, 161938, 186351, 267762, 192599, 285483, 358837, 308903, 189236, 43992,
    257242, 107203, 355652, 317528, 69906, 346245, 331968, 225943, 302251, 159959, 70175, 210320,
    319375, 157098, 70241, 351745, 220484, 171910, 201830, 263906, 100481, 332004, 198729, 116814,
    167528, 189331, 353084, 178803, 274838, 6243, 360293, 211210, 257770, 154769, 45168, 256637,
    26354, 45357, 257193, 358557, 258060, 7128, 135547, 259577, 259616, 322429, 183719, 124117,
    360577, 150041, 26500, 153396, 45857, 298484, 228719, 245358, 316722, 187465, 96141, 315754,
    292366, 145484, 320351]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [75412, 75476, 63135, 64, 54379, 22440, 119999, 91487, 54818, 40833, 9365, 9178, 243002, 119922,
    137166, 243100, 89228, 27951, 76319, 23101, 334, 164001, 35362, 257203, 48321, 120211, 64445,
    129451, 28439, 790, 249276, 56231, 76355, 53035, 91781, 64306, 243240, 2258, 290467, 133717,
    53360, 159483, 115204, 303757, 114629, 132153, 82457, 131574, 48435, 320519, 38707, 185215,
    170990, 98598, 76428, 76442, 48377, 279009, 1736, 160616, 3403, 57690, 251710, 31727, 251725,
    146592, 137701, 57833, 153270, 56464, 94159, 57216, 36224, 319141, 147366, 185700, 42443,
    122236, 243603, 2883, 166815, 115276, 24678, 106516, 263102, 89858, 86462, 285229, 197024,
    256389, 227077, 348558, 250966, 69453, 259038, 256425, 16056, 346805, 267940, 154674, 359288,
    299800, 193555, 221693, 280602, 262490, 8055, 337330, 301370]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [38271, 22271, 91354, 257020, 22440, 22363, 29834, 146669, 50686, 40833, 201528, 153107, 55113,
    119922, 75738, 120032, 152853, 303368, 91465, 54913, 31108, 55000, 55049, 334, 54632, 113795,
    249276, 165343, 25860, 100664, 23233, 131889, 185488, 188900, 30228, 159117, 134632, 2883,
    114629, 136277, 339798, 132153, 171644, 105724, 6454, 359288, 124291]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [38271, 90896, 91354, 75476, 22363, 64, 40833, 63135, 37278, 76319, 153107, 243100, 54913,
    235932, 31108, 334, 63283, 120032, 263241, 91870, 34883, 152853, 34437, 279011, 249276,
    131682, 119922, 55113, 275274, 91677, 120616, 251725, 159483, 89228, 27951, 1002, 10544,
    23233, 28439, 30228, 3403, 57690, 173751, 31727, 133717, 53360, 56464, 260773, 272992, 210638,
    110253, 106516, 171644, 82457, 59812, 311442, 324954, 262490, 182637]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [75412, 40258, 50686, 257020, 91354, 164250, 75593, 54379, 9178, 22703, 22363, 131574, 257047,
    75738, 54913, 31108, 111535, 27951, 137166, 9365, 120211, 55113, 303368, 91465, 152853, 23233,
    35362, 83432, 92044, 55048, 334, 40408, 113795, 184877, 64306, 64210, 35700, 2258, 189928,
    165343, 235689, 115204, 114629, 230744, 25860, 13941, 100664, 38324, 89228, 299, 51291, 23383,
    76442, 279728, 156552, 161242, 131889, 249075, 57832, 134632, 163555, 122907, 4498, 2883,
    166815, 58980, 136277, 66217, 78554, 339798, 77708, 270140, 285229, 106916, 259038, 244237,
    363153, 16035, 256425, 107253, 253983, 111419, 327686, 44929, 249871, 359288, 283378, 358434,
    124291, 26578, 349265]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 221764, 75412, 257020, 34144, 40258, 29834, 37839, 126982, 22374, 127064, 37554, 9133,
    75476, 164250, 54379, 113764, 75593, 9178, 28097, 27951, 127107, 28016, 52528, 119868, 145403,
    75738, 54913, 9401, 22703, 158883, 38324, 86772, 129415, 111535, 33639, 299, 113780, 83520,
    219421, 55048, 117774, 131653, 10011, 303368, 120211, 334, 257047, 257338, 23468, 246918,
    91465, 235655, 10133, 89529, 173137, 206316, 76293, 120379, 22728, 130302, 113795, 104241,
    64210, 257845, 226155, 127348, 223589, 184877, 35362, 176358, 31642, 763, 279728, 83153, 1644,
    23041, 134929, 112069, 183862, 175437, 232779, 82316, 36127, 225845, 3225, 23658, 1029,
    120433, 28425, 164684, 35568, 34312, 91816, 30336, 287251, 131889, 188883, 39192, 215979,
    207201, 211350, 234872, 243081, 1049, 100816, 63779, 76809, 120501, 253158, 183031, 98660,
    257583, 183261, 225858, 252807, 165343, 2432, 209173, 134178, 163232, 283085, 163555, 57204,
    243540, 210689, 37684, 118204, 39465, 135201, 3691, 243603, 106285, 114629, 257638, 32448,
    147400, 66217, 285229, 55712, 76442, 64819, 156552, 51366, 249286, 219757, 242236, 170546,
    104626, 248935, 285174, 53314, 299538, 258192, 121309, 128127, 56899, 153004, 12557, 275846,
    192246, 122907, 93045, 295128, 290604, 247556, 232824, 4406, 39455, 58214, 37704, 122236,
    213755, 52603, 57431, 238121, 159519, 83922, 215879, 175782, 260917, 152167, 263381, 177003,
    42668, 136277, 106378, 53197, 67018, 138730, 78554, 257648, 122493, 77633, 170805, 105649,
    166482, 285204, 156468, 278855, 100427, 250852, 106916, 205712, 328189, 257669, 69383, 191392,
    257242, 107203, 259057, 331925, 363153, 287599, 278088, 253983, 208183, 111419, 167615,
    130603, 298147, 320221, 359607, 274846, 294254, 204555, 257776, 257193, 348408, 320926,
    123940, 283378, 182411, 17943, 358434, 26495, 337585, 150132, 124291, 72256, 26578, 18506,
    360632, 234019, 249114, 154869, 250010, 320231, 229050, 360795, 301287, 297450]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [82034, 22863, 203545, 119929, 9365, 119700, 50794, 22808, 235931, 82199, 665, 54802, 249168,
    105077, 10463, 127320, 27643, 146732, 64445, 131905, 137151, 89228, 34802, 164457, 249247,
    258177, 22508, 103434, 120543, 112241, 55951, 1262, 80891, 78042, 127626, 251710, 43304,
    93698, 115204, 31991, 14961, 242990, 57641, 56046, 76406, 11424, 11160, 89619, 164899, 232606,
    289145, 134668, 110012, 34994, 165584, 265406, 138927, 127892, 266118, 256389, 107027, 319326,
    224114, 209555, 85774, 241390, 283236, 233609, 7142, 281955, 288185, 327355, 146639, 7990,
    168773, 306833, 363185, 337330]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [50686, 9117, 34172, 75453, 202224, 54802, 31108, 50794, 54907, 143036, 48237, 137151, 27904,
    22808, 40946, 119929, 31191, 127300, 181305, 230664, 127320, 276146, 309630, 131905, 100664,
    103434, 22607, 146732, 170153, 28744, 33687, 321447, 90989, 118883, 63738, 80392, 120543,
    103913, 49580, 83330, 55692, 104335, 83432, 109915, 156655, 105724, 105, 57641, 55913, 104957,
    104363, 127582, 89460, 185488, 261276, 185550, 251674, 110012, 34995, 43304, 66904, 266118,
    175620, 323399, 13924, 224112, 361445, 330658, 195809, 306833, 286265]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [50686, 82034, 88381, 34172, 75453, 203545, 119826, 202224, 54802, 9365, 31108, 54907, 119700,
    249168, 23001, 48237, 200154, 50964, 63298, 28744, 50414, 120486, 22808, 103434, 118883,
    242990, 170153, 275219, 28381, 83330, 1262, 83432, 109915, 78042, 56748, 93698, 115204,
    143378, 103383, 57641, 104957, 104363, 159056, 189928, 80891, 306106, 155757, 2016, 185550,
    34995, 58980, 171473, 106490, 191759, 13924, 107027, 224112, 317528, 361445, 327686, 263036,
    257751, 363176, 7990]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [82034, 34172, 49471, 75453, 22863, 151919, 50794, 143036, 119929, 48229, 82199, 665, 27904,
    22808, 31108, 54907, 276146, 181305, 27643, 230664, 131905, 137151, 127166, 127320, 236167,
    170153, 164457, 105077, 103913, 49580, 263199, 103434, 22607, 146732, 80392, 120543, 55913,
    83330, 258177, 261276, 43304, 300635, 105724, 105, 242990, 151949, 76753, 104335, 76406,
    127582, 11424, 159056, 2338, 258097, 165357, 120990, 134668, 226536, 110012, 243787, 15366,
    48734, 66904, 265406, 138666, 287287, 265418, 266118, 122764, 107027, 265468, 361445, 193137,
    85774, 256589, 357399, 328610, 233609, 298322, 330658, 195809, 288185, 146639, 306833, 258474,
    363185]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [221764, 230802, 88381, 34144, 9123, 64, 75476, 54818, 129, 131574, 119937, 40905, 48249, 83150,
    91420, 83108, 27951, 52542, 242675, 22668, 48284, 343, 130260, 22646, 103761, 75912, 23101,
    23204, 22999, 54928, 80537, 103383, 242990, 243002, 252596, 111056, 104207, 100744, 9833, 465,
    37224, 76319, 120120, 86646, 85331, 257339, 33654, 263168, 275274, 302230, 48435, 83301, 1002,
    252682, 109724, 63931, 55816, 76428, 63987, 91931, 164738, 790, 52785, 49883, 23061, 38545,
    31669, 50305, 197271, 175469, 53035, 76253, 164001, 161231, 28779, 34270, 28439, 173241,
    153567, 84090, 48321, 184620, 243100, 23739, 28163, 249276, 57641, 10190, 321712, 10544,
    28381, 38486, 24281, 76355, 11117, 63821, 144744, 202245, 134581, 64630, 103456, 209126,
    160491, 38707, 170990, 64148, 222232, 33675, 91692, 181391, 146832, 38441, 246998, 226155,
    98583, 55830, 91781, 127396, 98598, 260711, 170506, 91660, 76596, 10265, 35883, 161081,
    206341, 183031, 127778, 11254, 78221, 247154, 183548, 12417, 200863, 38020, 121242, 164779,
    243240, 89713, 37348, 164862, 104606, 311030, 118915, 119749, 93590, 170547, 81146, 238207,
    78016, 1824, 163114, 256918, 101518, 57690, 195323, 251710, 235991, 56342, 31727, 176771,
    222510, 137701, 51788, 153270, 200821, 43175, 173471, 86403, 315131, 165534, 269943, 276330,
    166264, 258630, 42391, 252774, 86416, 297684, 184931, 118231, 43445, 214109, 148285, 99683,
    258666, 186269, 43857, 68703, 78421, 144758, 41887, 13699, 24716, 106516, 118139, 340120,
    122565, 81488, 342094, 12784, 67267, 166507, 94034, 66346, 87350, 86462, 173977, 171704,
    278747, 114937, 93376, 166589, 51720, 164020, 297336, 321447, 32210, 226244, 80841, 185900,
    78042, 81175, 81198, 28916, 82590, 127624, 127742, 261409, 170670, 25181, 2434, 155757, 41467,
    267408, 53342, 82402, 120827, 28954, 35746, 243324, 133717, 258889, 57833, 78173, 258735,
    147313, 11238, 38652, 252838, 121150, 104724, 43272, 85619, 42424, 147821, 185607, 250490,
    94159, 57216, 135155, 135180, 135028, 14295, 147839, 226859, 105153, 101248, 115057, 67689,
    112453, 42476, 115204, 52578, 37637, 272916, 36320, 138142, 119128, 238107, 357033, 43461,
    14614, 92411, 88537, 93811, 84249, 67884, 3825, 159519, 83950, 49716, 84265, 93228, 156251,
    152209, 25701, 243906, 114649, 210009, 216075, 253238, 223716, 181793, 12719, 106389, 53500,
    147404, 191759, 256355, 156358, 177402, 211382, 67153, 248729, 211830, 170885, 82457, 175440,
    211397, 325577, 185397, 106613, 271225, 251832, 177179, 288954, 137352, 98563, 90982, 165357,
    163480, 28524, 48652, 65931, 258905, 130480, 247151, 112201, 53435, 156099, 128182, 176835,
    132347, 253180, 207257, 147853, 258763, 147366, 13320, 85640, 32344, 186219, 104028, 237195,
    122236, 270945, 303757, 66878, 224888, 13505, 258800, 68593, 130081, 138885, 235830, 37728,
    3912, 249507, 68678, 159270, 111322, 265421, 137884, 316403, 68284, 165043, 138760, 43098,
    25239, 181538, 101280, 2872, 67819, 258794, 68586, 253205, 207485, 26007, 68917, 34596,
    332951, 68972, 253469, 329332, 159747, 160769, 256389, 227077, 257097, 258940, 139039, 253505,
    161875, 15644, 78874, 69090, 340438, 207597, 139082, 238424, 328672, 249571, 106992, 340799,
    259011, 69334, 249609, 262782, 338130, 209411, 307620, 358837, 202272, 227261, 119342, 210922,
    360483, 5094, 296520, 43992, 139450, 249643, 349379, 206646, 259043, 287473, 244248, 5194,
    69771, 221899, 148665, 204144, 259116, 16146, 192750, 263680, 358148, 69906]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [178205, 211523, 244333, 211155, 304084, 295028, 297927, 257412, 49082, 182023, 259252, 291218,
    148921, 259264, 263726, 16374, 5463, 356654, 5490, 16437, 84544, 352913, 216692, 157098,
    192933, 351745, 90647, 350376, 167362, 275761, 30586, 267940, 171910, 216774, 275392, 52262,
    119661, 320796, 287620, 116760, 209534, 36623, 225256, 94609, 208179, 116814, 81666, 214685,
    167528, 360474, 299641, 107596, 186580, 174282, 210344, 6243, 140145, 259413, 262001, 123538,
    259433, 248000, 363215, 6372, 95406, 71432, 284267, 305385, 88621, 321748, 328861, 71547,
    193470, 95493, 149778, 345140, 299800, 17712, 157588, 299839, 149870, 45506, 350628, 134709,
    132814, 259548, 135547, 305436, 316502, 228401, 345182, 71886, 259577, 259616, 193742, 183719,
    157803, 259683, 206850, 221693, 187094, 280602, 348778, 150124, 327220, 344119, 356203,
    254474, 327329, 245046, 245066, 290534, 187187, 212755, 317696, 202894, 250981, 163872,
    245358, 262488, 228722, 314567, 259868, 354456, 259873, 18668, 233950, 96145, 233961, 190942,
    196687, 158257, 223052, 335019, 158326, 259939, 60761, 79629, 212931, 217914, 72833, 326157,
    141130, 315734, 350228, 249929, 201305, 60927, 256746, 259989, 39899, 338901, 310186, 304564,
    8055, 351837, 150732, 19396, 46856, 312498, 239550, 150786, 73196, 317848, 46912, 73220,
    19574, 358239, 260144, 260172, 213131, 292388, 286241, 303681, 354567, 290075, 205132, 325865,
    176080, 19868, 266796, 145484, 333498, 303102, 179997, 292503, 141675, 26911, 269378, 199227,
    248454, 218654, 362185, 250623, 352151, 151165, 246172, 255259, 113359, 239732, 229402,
    333188, 79997, 296196, 260399, 237554, 234449, 201160, 260421, 348436, 260442, 252223, 358055,
    234568, 97693, 326995, 264810, 318049, 188274, 251459, 342067, 62505, 338488, 288669, 53849,
    169423, 119552, 229588, 260460, 223310, 260467, 117384, 47449, 21145, 279599, 21166, 319795,
    37071, 74471, 194739, 281296, 30812, 267208, 108599, 279224, 210564, 88194, 260483, 260502,
    361851, 272220, 269746, 246501, 260527, 175152, 74626, 113990, 260552, 325256, 21397, 255541,
    264923, 288811, 110978, 335470, 136013, 130940, 180871, 316307, 196931, 240990, 331176,
    199833, 237154, 74753, 296328, 74784, 40203, 206174, 337657, 278665, 265091, 195012, 252258,
    255849, 208967, 301940, 248871, 111809, 316341, 343803, 195090, 75098, 98129, 312633, 355281]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [9086, 90904, 27430, 214794, 27481, 22376, 37278, 54873, 30986, 48223, 40818, 100633, 22527,
    75583, 179, 30999, 85298, 9204, 232001, 119999, 9547, 158884, 22728, 246926, 31052, 113746,
    75713, 161550, 230849, 99635, 55078, 100725, 119826, 63251, 86772, 27643, 258499, 85521,
    113764, 242795, 54564, 52956, 104143, 117774, 270114, 246950, 119922, 63477, 282388, 285117,
    146432, 196774, 9599, 200154, 104212, 260697, 120065, 63889, 63860, 50330, 134129, 534,
    170048, 120586, 41193, 80793, 89389, 41168, 54535, 127409, 131768, 76406, 257213, 64120,
    131682, 131626, 164395, 164339, 31295, 36127, 1650, 120616, 56046, 55884, 153996, 86972,
    80739, 105076, 37614, 76349, 276314, 23182, 214368, 91870, 120380, 64456, 234848, 91504,
    243011, 134929, 10670, 219671, 33862, 86941, 11035, 991, 35649, 98486, 127968, 112249, 130302,
    87371, 50954, 1262, 1615, 48377, 243039, 55435, 41290, 166286, 253323, 185215, 55787, 40457,
    38507, 131122, 30165, 83331, 1484, 56020, 104568, 76079, 64435, 64854, 92059, 155221, 85589,
    336157, 76892, 114364, 176493, 82617, 109825, 247449, 11958, 138057, 222359, 111187, 122123,
    160641, 14586, 192359, 211332, 33765, 177529, 201391, 146007, 66969, 66983, 106539, 263102,
    39095, 270341, 172840, 173601, 122765, 41105, 98516, 160534, 10228, 219945, 161270, 119072,
    33899, 160616, 104825, 138380, 238020, 260799, 117915, 41571, 120762, 247097, 92771, 262168,
    132245, 243477, 39288, 12386, 128154, 81301, 203328, 50389, 260822, 101602, 38702, 12477,
    144716, 58063, 247557, 260773, 14447, 83868, 39481, 2814, 148271, 110143, 243603, 177350,
    260889, 128414, 284420, 177497, 25659, 249349, 224988, 42579, 202542, 121722, 258838, 106320,
    359015, 24657, 243670, 111309, 88544, 38910, 66249, 114741, 122634, 320545, 143265, 171623,
    84351, 132533, 305921, 200961, 127348, 164725, 185864, 81097, 1758, 196987, 287336, 211301,
    272820, 206422, 262137, 41609, 252968, 243311, 247345, 290402, 12349, 31888, 120715, 11812,
    41737, 42278, 57139, 127806, 101053, 240874, 202513, 81367, 66625, 159439, 132383, 234920,
    286871, 106059, 77547, 176893, 251081, 243788, 235083, 185700, 39417, 40520, 2772, 35819,
    251787, 291009, 14546, 52592, 98954, 88522, 3718, 32392, 165584, 91093, 262699, 260835,
    166843, 43572, 111688, 129531, 24680, 43630, 4125, 106488, 68154, 118929, 25807, 78609,
    175810, 14915, 14938, 89087, 89858, 270166, 320270, 77740, 156670, 154415, 163688, 330262,
    300426, 69113, 227124, 69436, 139314, 244118, 43982, 338167, 111378, 317507, 16056, 261007,
    278052, 116319, 334406, 244373, 348279, 5364, 253825, 167235, 261013, 163757, 184414, 241015,
    356852, 278533, 94590, 299435, 100481, 149156, 100144, 344055, 79049, 193131, 110678, 240551,
    44521, 6190, 123654, 249855, 244909, 349486, 276757, 220653, 280325, 309979, 235279, 45441,
    276957, 30638, 71781, 209739, 161488, 26432, 240925, 168168, 326337, 302850, 221710, 99325,
    158182, 352418, 315754, 261125, 96456, 18943, 324605, 150770, 19492, 150819, 360518, 174871,
    347608, 337330, 19918, 183733, 311693, 294970, 255240, 208715, 62231, 189794, 251573, 239872,
    342988, 97770, 261205, 97841, 288722, 27097, 255439, 126296, 261242, 344945, 261687, 310978,
    357442, 342951, 188341, 248570, 80075, 286685, 208996, 200057]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [22271, 26, 80209, 27506, 29842, 102354, 55048, 40807, 52728, 118901, 805, 83241, 27801, 248672,
    75631, 100652, 55113, 134075, 129434, 83450, 48461, 136917, 265744, 214926, 214999, 120543,
    1124, 48389, 131448, 290951, 138730, 91496, 28035, 55742, 155465, 63787, 91047, 190234,
    205666, 166826, 87554, 122361, 14697, 253254, 4046, 253357, 1639, 164656, 23233, 100920,
    80426, 219594, 1443, 144860, 266923, 55566, 52829, 82553, 42037, 251148, 243763, 65868,
    185922, 165383, 109785, 341793, 136955, 94203, 297634, 68031, 106303, 51555, 220280, 67348,
    66373, 70143, 257441, 139631, 330652, 157929, 8468, 145695, 189680, 108890, 299209, 288884]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [82034, 235477, 127238, 54802, 48237, 54901, 38338, 40807, 34767, 127107, 53932, 9365, 127288,
    203545, 76005, 23687, 38375, 83284, 27969, 136630, 49529, 214926, 184820, 252580, 261455,
    120399, 40833, 144818, 109559, 33836, 225681, 262245, 134075, 63787, 170375, 908, 176323,
    158962, 28035, 48389, 91047, 247064, 219594, 1073, 185964, 131448, 55712, 164656, 1124, 1203,
    41242, 1060, 30180, 163429, 31649, 104279, 25103, 2588, 190234, 136955, 122361, 3936, 253254,
    253357, 22742, 127540, 1669, 34856, 249247, 10442, 81041, 88927, 23714, 252643, 262659, 55566,
    261465, 185849, 12058, 82553, 93489, 98655, 252988, 1874, 51227, 154303, 185574, 127651,
    231470, 105949, 40502, 85463, 134267, 93111, 110105, 115276, 231819, 68770, 156578, 35017,
    122693, 176700, 285229, 106694, 300151, 156510, 139041, 258976, 279942, 352859, 161372,
    253676, 110507, 250569, 155361, 325985, 192959, 330652, 355536, 174572, 18516, 214320, 317767,
    282069, 145695, 229101, 311355, 246112, 246317, 250662, 338465, 201146, 199530, 320170,
    202104, 113629, 275679]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [22271, 26, 80209, 27506, 54901, 27676, 48237, 40807, 53932, 34767, 40919, 805, 83241, 201528,
    55113, 27969, 83450, 40833, 214926, 134075, 48461, 265744, 91496, 1124, 48389, 252580, 131448,
    290951, 22742, 38338, 55742, 136917, 23439, 38658, 205666, 122361, 4046, 131469, 253357,
    101079, 164656, 34856, 249247, 1060, 10442, 219594, 1073, 81041, 88927, 144860, 266923,
    143111, 55765, 76264, 55566, 261465, 34538, 12058, 82553, 89476, 98655, 252988, 251148, 12332,
    65868, 185922, 165383, 184234, 185574, 100017, 341793, 136955, 198278, 297634, 148034, 119202,
    115276, 176700, 257280, 250569, 70143, 257441, 139631, 227425, 325985, 192959, 204583, 330652,
    174572, 145695, 27118, 242577, 194708, 224760, 255625, 299209, 197558]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [82034, 80209, 75412, 29842, 235477, 127238, 55048, 54802, 27521, 52728, 91487, 63182, 9365,
    334, 89228, 9399, 34843, 83152, 805, 83284, 75631, 129434, 55712, 55498, 50223, 28348, 158962,
    206923, 63787, 136917, 261705, 109559, 120543, 28035, 51136, 91047, 23383, 81041, 144860,
    252580, 31649, 104279, 65142, 42037, 332942, 1874, 243763, 51227, 190234, 43239, 103628,
    132429, 87554, 253254, 186081, 236698, 249247, 10287, 76264, 850, 131369, 25103, 185849,
    98655, 92115, 215464, 56365, 4371, 57877, 127651, 161665, 192246, 25560, 85463, 39458, 93111,
    90177, 25675, 14697, 115367, 84310, 243398, 123207, 67348, 156510, 352859, 16076, 253676,
    257280, 110507, 209469, 209555, 244527, 351928, 342540, 312360, 228593, 18516, 60420, 8468,
    145695, 320351, 320075, 205336, 113978, 246317, 250662, 338465, 334697, 108890, 299209,
    108946, 288884]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [219405, 90896, 54802, 214798, 37278, 63135, 164237, 127238, 75543, 48237, 48223, 131340, 40818,
    158884, 82069, 85312, 249168, 248672, 169956, 75583, 119888, 144818, 119855, 154, 127107,
    9235, 40833, 34207, 163388, 55078, 161550, 258499, 179, 63298, 63251, 235932, 80252, 113780,
    9353, 119826, 91371, 38375, 203545, 127288, 85521, 1507, 242803, 22742, 261781, 104191,
    146708, 136630, 51022, 119576, 89433, 200154, 49529, 261772, 83284, 120065, 184820, 263225,
    144385, 275219, 80781, 23041, 50414, 86941, 176323, 204, 241981, 130284, 261455, 54901, 52948,
    63860, 206994, 120628, 112106, 23722, 64355, 257203, 214242, 534, 120032, 120586, 219543,
    91870, 119922, 104925, 1203, 30165, 88685, 252643, 41356, 214368, 164700, 83728, 27861, 41193,
    1060, 131122, 37946, 170375, 221479, 163429, 279011, 86020, 86035, 23321, 56099, 185215,
    111579, 76349, 88927, 232154, 235672, 10228, 89389, 35892, 89641, 65213, 41038, 105076,
    129451, 1669, 10115, 91047, 82351, 81041, 48377, 164725, 252580, 196746, 131682, 261465,
    170428, 89476, 138367, 261801, 260799, 165259, 3321, 154303, 41664, 42181, 185574, 203328,
    127825, 262672, 98890, 106103, 93111, 4577, 88522, 249395, 106539, 186081, 106694, 28726,
    1650, 41105, 130302, 120432, 249247, 183520, 120616, 247064, 1262, 31333, 55419, 236810,
    28827, 114364, 138380, 318959, 98655, 276287, 207076, 221966, 56748, 56319, 289145, 234977,
    2545, 12349, 2588, 65436, 128127, 56464, 318231, 114400, 64966, 38987, 185585, 101053, 114260,
    53386, 240874, 175724, 78267, 66647, 226808, 15288, 279304, 58088, 101658, 138068, 190263,
    250334, 291009, 13409, 134267, 232876, 177322, 118256, 4628, 3936, 253229, 13613, 88544,
    138308, 145712, 106500, 257648, 293988, 122520, 171583, 114815, 89033, 39095, 256955, 132153,
    172840, 256375, 93325, 122693, 285204, 78683, 106647, 257394, 127540, 127348, 1124, 89541,
    50954, 38507, 137254, 64819, 51397, 156076, 117915, 207380, 12246, 100372, 243311, 196285,
    251725, 2016, 243437, 51431, 51227, 134669, 80682, 91987, 185550, 251730, 109824, 98697,
    11812, 81301, 92004, 202588, 57149, 101602, 147788, 127651, 136955, 12045, 131989, 105915,
    81367, 66625, 66057, 192268, 132375, 40502, 256293, 128262, 13348, 185700, 84195, 248927,
    110059, 58269, 43390, 2789, 51982, 160641, 251624, 183298, 98954, 66133, 93802, 266951,
    170782, 115276, 106282, 138927, 148113, 68770, 24657, 24678, 111309, 211916, 210122, 42734,
    68137, 156578, 106490, 118375, 48877, 42817, 81486, 177642, 203369, 14942, 143265, 166542,
    89858, 211624, 42948, 148212, 211411, 348558, 148368, 296750, 258976, 320650, 207667, 262605,
    334752, 356765, 253621, 186443, 282848, 15821, 94498, 279942, 253647, 189236, 338163, 139418,
    161372, 257256, 53551, 253676, 346841, 259231, 279363, 300779, 16342, 155361, 262401, 182067,
    184414, 107406, 319375, 359663, 241013, 220484, 70349, 91230, 201830, 208150, 100481, 119537,
    110678, 44521, 263988, 94727, 44889, 193555, 358557, 217356, 212667, 72135, 332490, 349068,
    294350, 153070, 346091, 356791, 315754, 289895, 214320, 317767, 254948, 150819, 331807,
    360518, 272039, 320351, 354160, 183733, 199236, 255240, 349733, 103306, 342928, 110768,
    137083, 36924, 248484, 307002, 260300, 246238, 347140, 250662, 338465, 362441, 282906, 97670,
    33395, 251573, 74323, 142180, 357217, 199530, 313680, 332284, 320170, 342663, 339620, 255625,
    318445, 151665, 151707, 342034, 279232, 305210, 352051, 213606, 80075, 266810, 246698, 109164,
    113629, 275679, 345456]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [27430, 27481, 9086, 127020, 54873, 113746, 38338, 33836, 9204, 63329, 34765, 9365, 270114,
    113764, 242795, 109559, 112085, 10017, 80793, 63283, 197256, 41242, 282388, 30180, 23687,
    33862, 120367, 91504, 104234, 55285, 112249, 48389, 37614, 63787, 243011, 76406, 219671,
    181335, 120380, 98486, 262168, 122032, 53932, 260697, 55700, 34856, 127409, 40457, 1484,
    55885, 197403, 109765, 119072, 92115, 260822, 12013, 105258, 58273, 122361, 121722, 111688,
    68154, 270208, 185376, 43657, 13918, 34883, 164395, 27875, 160534, 1611, 25103, 185864,
    196199, 160616, 287336, 1853, 120762, 1874, 248769, 120715, 33723, 144716, 234920, 185966,
    185974, 200233, 147606, 58297, 14546, 128362, 202542, 231819, 159608, 41898, 122634, 105724,
    227124, 78902, 279897, 139291, 36569, 111378, 16056, 171847, 348279, 5364, 253825, 233357,
    192959, 154674, 227698, 282958, 149156, 254302, 123654, 54269, 209739, 99325, 310635, 335783,
    337330, 205155, 229175, 33316, 205416, 229548, 332266, 278572, 50593]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [38271, 90924, 54873, 82215, 91354, 22363, 34188, 63152, 126993, 34765, 127020, 38338, 222132,
    104127, 9262, 9275, 129415, 230844, 63283, 55113, 127471, 119885, 40335, 202224, 33836,
    120486, 197403, 34883, 104142, 146727, 143044, 30180, 263241, 92115, 137545, 63227, 53932,
    224970, 56124, 10840, 89753, 3403, 262172, 11912, 12481, 272992, 109559, 89228, 101084, 77179,
    104957, 23233, 111554, 41242, 1170, 56672, 55885, 10879, 41170, 211798, 173751, 263436, 33723,
    133731, 65463, 54459, 38821, 109793, 138410, 257862, 112659, 43375, 134254, 147606, 129659,
    29187, 191973, 118329, 119767, 90310, 270208, 43657, 36458, 305915, 171644, 12836, 26354,
    6597, 59812, 261333, 257193, 262185, 258060, 209739, 26500, 99321, 248348, 205155, 229175,
    345426, 50593, 221323, 331231]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [38271, 90924, 9086, 54873, 29878, 22363, 127020, 196774, 63329, 63283, 232003, 9262, 38338,
    100725, 201528, 119885, 33836, 55113, 34883, 146727, 127471, 120367, 197403, 202224, 48389,
    127409, 80793, 276314, 263241, 98486, 113764, 53932, 10150, 56124, 10840, 41242, 243011,
    109765, 262172, 236190, 12481, 54513, 77529, 340232, 68154, 38310, 164395, 34856, 23233,
    10017, 111552, 56672, 30180, 160534, 55885, 136185, 211798, 120762, 173751, 262214, 28978,
    33723, 185326, 39342, 57199, 48713, 122032, 144716, 105258, 185998, 134254, 147606, 58273,
    267577, 176954, 78366, 122361, 121722, 111688, 191973, 159608, 270208, 173221, 305915, 171644,
    12836, 25873, 254302, 261333, 258060, 45668, 157940, 220881, 99325, 270252, 319576, 293202,
    345426, 21656, 169591, 278572, 50593]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [27438, 9086, 34188, 127020, 163215, 54873, 82215, 113746, 126993, 104127, 38338, 222132, 63182,
    9262, 129415, 9365, 34765, 252541, 113764, 242795, 9275, 104142, 89228, 202224, 197618,
    127471, 40335, 109559, 63283, 101084, 104957, 109642, 30180, 120486, 93535, 143044, 77179,
    112249, 28035, 33862, 213701, 262172, 104234, 55700, 56231, 127409, 55633, 1484, 64383,
    109765, 223579, 282539, 92115, 263436, 11912, 12481, 12013, 83868, 68154, 270208, 43657,
    12836, 34883, 1374, 160924, 27875, 111554, 55692, 23687, 64445, 41168, 3268, 160616, 156089,
    78009, 211798, 1874, 248769, 25201, 121068, 133741, 54459, 105150, 58063, 185966, 105258,
    134254, 114541, 256335, 202542, 122399, 129659, 159608, 119767, 41898, 294867, 114756, 122634,
    190318, 152262, 275365, 238324, 78902, 69457, 355652, 256425, 16056, 167142, 323460, 210320,
    294071, 154674, 266777, 198729, 116824, 327932, 289481, 26354, 6597, 38241, 262185, 209739,
    298312, 26432, 26500, 99321, 310635, 337330, 205155, 347516, 240027, 221323]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [22271, 27506, 90904, 9086, 37278, 27481, 63135, 54873, 54901, 179, 9204, 232003, 48237, 40818,
    75583, 40807, 119855, 144818, 31023, 158884, 53932, 38338, 34767, 258499, 63265, 100725,
    91371, 113764, 163388, 225681, 85298, 127288, 127107, 52956, 85521, 257559, 63251, 201528,
    242813, 9665, 163407, 214926, 136630, 40833, 197256, 260697, 83284, 120065, 176323, 50330,
    248672, 282388, 27969, 119922, 262245, 63889, 275219, 119576, 63860, 88404, 55566, 203545,
    134075, 243011, 112106, 23714, 237728, 184877, 41346, 91870, 22742, 80781, 262535, 219671,
    33862, 86941, 11035, 206994, 76349, 55885, 221479, 86962, 214368, 257540, 89389, 131682,
    131626, 48389, 120586, 230683, 41193, 170375, 252580, 120367, 64435, 279050, 31391, 91504,
    54535, 80739, 185215, 127409, 37614, 10838, 82351, 83331, 48377, 1095, 276314, 120380, 31649,
    127825, 164395, 31295, 10150, 1650, 56099, 129451, 56124, 10017, 40457, 183520, 80793, 1170,
    1073, 202557, 88927, 1611, 37946, 164725, 10228, 210051, 82617, 2710, 173813, 202513, 175724,
    111187, 200233, 177529, 122361, 131549, 131469, 68154, 176654, 293988, 1124, 34856, 249247,
    50954, 41242, 30165, 81041, 160534, 1484, 81059, 64854, 261465, 2223, 93489, 89476, 93535,
    287336, 207031, 262266, 76903, 98554, 262137, 137434, 144893, 88904, 262214, 243337, 262168,
    154303, 128127, 243477, 87189, 11812, 50385, 101602, 136955, 48713, 105949, 118168, 81367,
    122032, 78267, 58063, 105258, 98890, 181583, 177350, 170782, 119202, 146007, 202542, 121722,
    3936, 111688, 48799, 68770, 24657, 111309, 88544, 159608, 156578, 145712, 106488, 114741,
    42776, 42817, 146038, 183671, 105760, 28726, 75884, 41105, 112249, 1669, 1060, 131122, 30180,
    236810, 119072, 12058, 82520, 185864, 82553, 219982, 196199, 160616, 102798, 85589, 41515,
    114364, 98655, 66484, 41609, 258106, 12246, 65330, 131376, 120762, 251148, 290402, 12349,
    266708, 2588, 152106, 120715, 25309, 81301, 185574, 65522, 203328, 263258, 11902, 101053,
    99663, 147788, 127651, 12045, 67636, 66625, 192268, 251059, 15288, 144716, 132383, 57261,
    234920, 31935, 185974, 115141, 284420, 198278, 33765, 115276, 201391, 326530, 148062, 84273,
    231819, 284433, 156319, 24645, 24678, 38910, 166412, 41898, 338088, 171583, 78631, 89033,
    14942, 14955, 166972, 24771, 39095, 132153, 172840, 89858, 13918, 93325, 122693, 132533,
    78683, 211616, 176700, 77740, 25873, 200961, 138813, 340766, 235145, 258976, 340913, 78902,
    207667, 262368, 262605, 334752, 257280, 261007, 192731, 250569, 279363, 52214, 171847, 340334,
    253825, 262401, 233357, 182067, 184414, 209856, 304159, 192959, 241013, 107511, 349486,
    309979, 329063, 54269, 276957, 133887, 124033, 182431, 45668, 301124, 150008, 212667, 352380,
    362235, 168168, 295662, 345193, 99325, 174572, 270252, 18516, 349068, 294350, 96220, 153070,
    346091, 310128, 337249, 218108, 26775, 145695, 318396, 150819, 125517, 229101, 19711, 8756,
    305689, 143781, 294970, 255240, 110768, 110794, 189794, 199350, 307002, 255282, 260300,
    239789, 97845, 288722, 242577, 224760, 344945, 62717, 310978, 151453, 199693, 313680, 332266,
    255625, 342951, 318445, 231974, 21588, 342034, 279232, 318663, 352051, 278572, 173030, 80075,
    328148, 40691, 50593, 195048, 255958, 109164, 113629, 275679, 319936]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [37301, 214794, 27643, 27555, 22728, 246918, 22424, 48223, 100633, 314609, 30999, 22527, 119826,
    206983, 55113, 9599, 200154, 38375, 197579, 164593, 242787, 9416, 170052, 10103, 143055,
    56020, 161550, 145491, 164339, 55787, 131768, 263241, 120399, 205666, 101079, 127968, 164656,
    87371, 23905, 99954, 153996, 64120, 35649, 41168, 33899, 209152, 39288, 12386, 38658, 166288,
    92851, 57199, 138057, 224988, 253323, 137890, 86772, 23233, 104458, 38507, 219594, 144860,
    64198, 143111, 55668, 55765, 76264, 265744, 41290, 161270, 170428, 98770, 1758, 243311,
    176493, 303287, 24451, 131177, 260822, 11958, 341793, 240392, 185998, 234950, 224354, 297634,
    148034, 297739, 154365, 129531, 78586, 305921, 139041, 69113, 192521, 262355, 16056, 244373,
    167235, 261333, 289597, 278212, 179255, 150770, 338517, 194708, 261242, 97928, 299209]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [38271, 219405, 54802, 29880, 169956, 48223, 131340, 22363, 75543, 63283, 85312, 119826, 144385,
    261781, 82069, 119888, 9235, 206983, 184820, 63298, 86035, 214798, 200154, 202224, 10105,
    1203, 279011, 263241, 35649, 109824, 98697, 205666, 236190, 77529, 34883, 120628, 155458,
    143111, 1314, 88685, 120399, 197403, 236835, 1853, 209152, 2545, 303287, 28978, 164976, 41664,
    42181, 202588, 57149, 53386, 262672, 54527, 57199, 25536, 224095, 59023, 249395, 305915,
    106647, 261333, 289597, 7288, 272039, 320170, 293202, 266810, 246698]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [219405, 22363, 37301, 27555, 246918, 22424, 29880, 30999, 100633, 49529, 22527, 82069, 75543,
    119826, 9684, 144385, 206983, 184820, 85326, 55113, 146708, 86035, 9416, 197579, 164339,
    55787, 23905, 22794, 38375, 185091, 143111, 279011, 263241, 205666, 10105, 145491, 164656,
    155458, 236618, 1314, 99954, 164593, 35649, 41168, 35892, 89641, 209152, 25206, 236190,
    138057, 23801, 253323, 101079, 51106, 236698, 23233, 104458, 219594, 112066, 55765, 120399,
    33878, 173696, 11499, 28831, 276287, 236835, 145914, 303287, 41664, 42181, 39288, 92263,
    263355, 54527, 92851, 57199, 185998, 191946, 13544, 224988, 68647, 59023, 137890, 122634,
    305921, 139041, 69113, 192521, 16056, 175900, 155361, 167235, 198601, 201814, 261333, 289597,
    354934, 168157, 73345, 320170, 299209, 47919]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [219405, 54802, 214798, 113746, 27643, 63283, 169956, 48223, 22527, 75543, 85326, 100633,
    119826, 49529, 82069, 307421, 144385, 9416, 206983, 119888, 146708, 184820, 86035, 31052,
    242787, 75713, 164339, 55285, 38375, 55700, 153996, 279011, 41168, 200154, 161550, 34883,
    164656, 55787, 63787, 41290, 120399, 35649, 170428, 89641, 276287, 176493, 205666, 253323,
    258586, 266979, 120628, 10115, 83728, 1203, 91047, 219594, 143111, 55668, 88685, 64120,
    256872, 262659, 28827, 138367, 165259, 1853, 207380, 243311, 303287, 164976, 41664, 42181,
    98697, 39288, 12386, 202588, 260822, 166286, 57199, 185998, 13544, 249395, 106539, 175810,
    185376, 305921, 139041, 69113, 16056, 257264, 348279, 5364, 155361, 289597, 179255, 337330,
    320170, 266810, 246698, 345456]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [75412, 9086, 82034, 27430, 54802, 214798, 22376, 30986, 127238, 48223, 9178, 75583, 9204,
    63182, 161550, 113764, 30999, 31421, 119826, 55048, 34207, 230849, 38375, 334, 83520, 127288,
    246926, 9365, 258499, 242795, 203545, 55078, 83152, 27643, 113746, 89228, 109559, 104143,
    22742, 246950, 83284, 22761, 82199, 236549, 80378, 63787, 55498, 41168, 200154, 49529, 104234,
    176323, 217, 119700, 41193, 131770, 252588, 240219, 164395, 184820, 51136, 91047, 76341,
    120211, 206923, 164700, 134929, 214368, 262659, 104279, 27969, 24289, 51022, 56046, 48478,
    83389, 23182, 232548, 137324, 279048, 127540, 55951, 81041, 76406, 257213, 252643, 64120,
    181335, 120380, 130302, 1203, 23041, 249247, 247064, 131122, 89564, 64355, 163429, 693, 55712,
    112249, 28035, 38507, 30165, 235672, 237117, 23687, 112085, 35362, 41290, 190234, 166286,
    77679, 1669, 1484, 76079, 64854, 232779, 131936, 2588, 3525, 30446, 128142, 82624, 42278,
    185574, 206370, 181532, 92888, 226808, 222359, 185964, 85463, 83868, 160641, 43657, 171601,
    93325, 111622, 285229, 10287, 159378, 11160, 185849, 92059, 251115, 211301, 272820, 156076,
    188883, 100598, 92115, 35937, 91956, 215464, 51431, 51227, 4371, 134668, 262168, 154303,
    56460, 56464, 184920, 33939, 262672, 66627, 192246, 58063, 40502, 138485, 237122, 14447,
    248927, 35819, 51982, 93111, 135278, 29178, 202542, 3936, 106339, 253254, 66983, 106488,
    106539, 263102, 171583, 185376, 320545, 14938, 89087, 132533, 42948, 320270, 77740, 41982,
    186081, 156510, 1262, 144471, 25103, 64800, 3268, 185864, 154210, 114364, 318959, 98655,
    252988, 243311, 1874, 248769, 164976, 120715, 243477, 109825, 11812, 128154, 92004, 50389,
    12013, 127651, 66057, 78281, 176893, 251081, 128300, 260773, 235083, 176919, 256335, 3718,
    253030, 48734, 68567, 284420, 25659, 177529, 25682, 68631, 122399, 145555, 177003, 129659,
    88544, 78499, 156578, 4125, 127892, 294867, 38110, 122634, 154415, 253453, 243925, 238324,
    340766, 69055, 296750, 258976, 227124, 162820, 250966, 209392, 262796, 107091, 312014, 240470,
    189236, 256425, 16056, 253676, 110507, 250569, 26133, 361959, 193015, 253930, 299435, 209555,
    193131, 327681, 285825, 358004, 249805, 59735, 123654, 210027, 287837, 309979, 249878, 324246,
    235279, 262805, 45441, 7142, 161488, 342540, 240925, 244940, 302818, 88650, 124161, 72135,
    99321, 284698, 158182, 18516, 352418, 361783, 268884, 356791, 315754, 261125, 245613, 249972,
    61033, 73071, 213068, 254948, 150770, 331807, 229101, 359568, 125664, 275590, 337330, 205155,
    320351, 311355, 329085, 223186, 191098, 255240, 246112, 205336, 110768, 107906, 137083,
    205353, 338987, 246317, 250662, 338465, 205416, 229548, 97770, 97779, 108512, 86767, 261205,
    74456, 279210, 362363, 246454, 262922, 194805, 357680, 250714, 357442, 263058, 213441, 363227,
    21369, 308504, 305173, 151707, 213554, 265039, 356419, 334219, 47791, 299287, 333286, 312605,
    255760, 255779, 169591, 74903, 169622, 286685, 202104, 109164, 265209]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [80209, 90896, 29842, 27481, 119999, 37278, 100633, 52728, 22527, 40818, 119868, 100725, 91487,
    158884, 9399, 52956, 38324, 75713, 9547, 129434, 50223, 27521, 146432, 151926, 63860, 104191,
    91870, 54564, 270114, 197357, 131682, 119922, 75631, 241971, 164339, 243011, 85521, 91504,
    28348, 63485, 534, 170048, 80793, 805, 153996, 131618, 98486, 158962, 282388, 285117, 36127,
    185215, 23383, 850, 219671, 155091, 250774, 56099, 50946, 76225, 83331, 48377, 56020, 10228,
    55435, 275744, 64445, 41567, 120762, 33754, 302077, 221613, 11958, 132301, 161665, 25560,
    111187, 130557, 80739, 127409, 40457, 55884, 10670, 240225, 991, 181468, 119072, 81097, 33899,
    137982, 238020, 81132, 284397, 131804, 131914, 25201, 65918, 92771, 81301, 41737, 101053,
    101602, 2814, 52592, 98954, 243603, 90177, 128414, 260845, 166843, 201391, 25675, 121722,
    29192, 129531, 278620, 114741, 243398, 203369, 123207, 67348, 78832, 156965, 275789, 100481,
    149156, 244527, 208483, 244909, 280325, 280403, 351928, 326337, 302850, 221710, 228593,
    135649, 338052, 282069, 331370, 150819, 360518, 174871, 311693, 103306, 189794, 20728, 251573,
    278344, 246474, 344945, 250195, 111467]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [219405, 90896, 34188, 29842, 27481, 131340, 48237, 75543, 91487, 119855, 163215, 154, 119999,
    54901, 34765, 75713, 82069, 163388, 252541, 9353, 85312, 22703, 83317, 9541, 119888, 127107,
    80252, 38324, 40335, 136630, 143044, 119922, 204, 9235, 126993, 63860, 275219, 120065, 104191,
    50414, 263225, 257845, 182996, 534, 144393, 101084, 10442, 214242, 219543, 91870, 223579,
    63298, 185215, 83728, 170375, 28078, 23722, 850, 86035, 113780, 56099, 77179, 252671, 1060,
    10228, 221479, 196746, 131682, 82520, 28827, 263436, 128127, 241237, 253019, 243603, 130557,
    68154, 285204, 63251, 241981, 120628, 111554, 55633, 76225, 88927, 48377, 51183, 64445, 82501,
    64819, 137982, 78009, 81210, 25201, 80682, 183216, 165420, 121068, 114400, 121102, 64966,
    247451, 101053, 101602, 53144, 12495, 50648, 78267, 211322, 290604, 176908, 134267, 98954,
    266951, 115276, 67996, 25743, 48822, 24678, 138308, 253349, 191763, 256375, 166542, 275367,
    257394, 348202, 331416, 161372, 257256, 53551, 257264, 69882, 198729, 327928, 289481, 26354,
    38243, 26500, 310635, 150819, 349733, 103306, 234414, 251573, 199530, 130219, 332284, 320170,
    240027, 188341, 275679, 345456, 47918]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [90904, 27481, 54873, 48237, 75543, 100633, 54901, 119855, 22527, 40818, 119999, 34765, 38338,
    37278, 40833, 158884, 75713, 204, 9235, 85312, 52948, 127107, 270114, 136630, 41242, 54564,
    63485, 120065, 104191, 89389, 119922, 85521, 144385, 120032, 241981, 80793, 91870, 50330,
    282388, 534, 164339, 63860, 170375, 153996, 214242, 91504, 170048, 185215, 10442, 243011,
    48377, 261455, 55435, 86035, 131682, 64456, 119888, 28726, 80739, 1650, 56099, 120628, 48389,
    50954, 1060, 30180, 10228, 23714, 41346, 98486, 119072, 82615, 81301, 302077, 101602, 221613,
    11958, 53405, 111187, 122123, 128414, 231819, 172840, 63251, 113780, 155091, 36127, 127348,
    10115, 83728, 127409, 40457, 1611, 232154, 51183, 219671, 64435, 64819, 261465, 81097, 138380,
    238020, 117915, 100372, 120762, 176493, 12349, 91987, 101053, 50648, 161665, 78267, 234920,
    267398, 134267, 98954, 202683, 262699, 33765, 115276, 201391, 121722, 111688, 68770, 24657,
    138308, 114741, 253349, 270208, 203369, 14915, 89858, 122693, 285204, 257394, 305921, 106694,
    244094, 94498, 331416, 338167, 53551, 257264, 253695, 278533, 100481, 149156, 244527, 110678,
    254302, 244909, 133887, 221710, 282069, 324605, 150819, 360518, 354160, 183733, 349733,
    103306, 189794, 304792, 251573, 199530, 97841, 318125, 263087, 320170, 246698, 113629, 275679]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [34188, 29842, 100633, 22401, 119999, 91487, 164267, 34765, 22527, 52728, 75713, 154, 204,
    50223, 85312, 9275, 22471, 242768, 80252, 9399, 22703, 38324, 119868, 40335, 54564, 129434,
    9569, 27521, 182996, 75631, 104191, 243011, 219543, 534, 144393, 151926, 63722, 82316, 1644,
    221479, 28078, 153996, 30080, 203619, 170048, 241981, 36127, 197357, 55633, 23714, 850, 10670,
    240229, 64445, 12274, 51877, 48882, 243081, 84049, 104768, 56099, 101084, 252671, 83728, 1060,
    219671, 55435, 86035, 42020, 121102, 221613, 53144, 11958, 236893, 132301, 290999, 211322,
    243603, 185752, 256339, 115276, 115389, 161821, 81023, 77179, 55969, 91894, 76225, 98531,
    232154, 117874, 989, 137935, 98634, 236810, 33899, 137982, 102592, 284397, 120762, 131914,
    57787, 65918, 263436, 80682, 165420, 153593, 87221, 65488, 109817, 92265, 162763, 161665,
    25560, 242704, 286871, 114541, 134267, 67996, 29192, 130557, 66176, 213815, 100050, 191763,
    123207, 305921, 237757, 216397, 320719, 353697, 253695, 201349, 204188, 69882, 244527, 294254,
    208483, 228234, 244909, 289481, 359288, 38243, 351928, 300570, 278225, 228593, 310635, 245635,
    354160, 301370, 231298, 180657, 169476, 278344, 250195, 111467, 246698, 301571]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [221760, 40258, 82034, 9133, 37839, 30959, 9178, 129, 126993, 63152, 113764, 249168, 119868,
    52728, 9353, 40905, 63243, 75631, 31062, 27925, 40335, 28097, 63265, 27643, 22703, 27951,
    52528, 9522, 88416, 89228, 85836, 246918, 127192, 246948, 86772, 37648, 88728, 129434, 9569,
    146669, 665, 214999, 267250, 214929, 134129, 164427, 109615, 257047, 236167, 155091, 242943,
    258387, 85330, 241981, 27969, 242853, 30029, 50886, 82199, 51094, 164457, 155465, 40457,
    100816, 55633, 104459, 164684, 84049, 164700, 101084, 98541, 232154, 235672, 219543, 112241,
    86891, 263199, 48435, 1644, 160924, 160495, 105077, 1060, 51020, 252588, 250441, 236075,
    127370, 252643, 35320, 263212, 104279, 112006, 170990, 55951, 1144, 76225, 56046, 209821,
    35700, 76442, 99957, 64396, 144013, 219563, 243081, 82316, 225845, 262537, 56089, 1533, 76406,
    86853, 64306, 64090, 279728, 197391, 222184, 309304, 64445, 36127, 127968, 38731, 247064,
    196746, 112085, 103456, 117874, 165148, 11440, 101450, 164899, 98660, 76696, 56692, 12979,
    188883, 93604, 252963, 236212, 137434, 147101, 2432, 221970, 243763, 263436, 226536, 164976,
    247451, 201462, 171291, 12458, 235700, 92265, 51877, 137935, 11424, 156026, 65074, 137982,
    81146, 258606, 65263, 211040, 28006, 12181, 328366, 207201, 258097, 120906, 211350, 53314,
    251710, 235991, 165357, 92143, 76576, 247369, 243324, 134178, 134668, 3525, 49922, 151995,
    191669, 56460, 56518, 87048, 247434, 41697, 136232, 128142, 54459, 121513, 195334, 38821,
    260822, 215356, 242297, 262672, 12013, 166770, 12497, 58697, 87462, 176806, 251768, 92908,
    135155, 290999, 77002, 263295, 4406, 250818, 40535, 143378, 243603, 48720, 38052, 43543,
    260917, 319953, 110222, 112787, 118111, 287287, 53486, 138730, 161821, 263102, 263408, 48882,
    166482, 251818, 85448, 11160, 138380, 100976, 210051, 173721, 24378, 41592, 247339, 247345,
    12331, 145551, 54429, 166751, 28938, 2693, 177226, 165420, 137758, 11759, 92223, 51833, 87060,
    147313, 247149, 101177, 230876, 11365, 119597, 133692, 85619, 137568, 222293, 25417, 77484,
    89677, 250490, 234927, 122115, 93038, 241296, 128262, 34994, 155922, 181733, 112651, 43304,
    290604, 37684, 4432, 250320, 230912, 115204, 42487, 155953, 118217, 143373, 14528, 14546,
    185752, 14669, 3760, 258792, 165584, 165611, 159519, 25657, 177573, 67996, 265406, 163638,
    263381, 191713, 243891, 134279, 171421, 177376, 177007, 42694, 263402, 4725, 290682, 48822,
    53197, 138957, 318962, 105539, 115389, 119786, 68803, 215580, 67161, 308877, 171561, 67196,
    80977, 207308, 316365, 68284, 166513, 272494, 238241, 111622, 25836, 191788, 122764, 12836,
    285229, 257075, 101037, 91956, 162730, 32252, 185535, 28536, 104707, 242704, 111187, 240844,
    247509, 176557, 243540, 232824, 42476, 300621, 181748, 122288, 101317, 206460, 51543, 13580,
    68668, 4013, 253410, 42668, 129672, 253430, 53500, 41879, 122478, 238226, 211997, 258866,
    112886, 340120, 67131, 165028, 123250, 249148, 263488, 106740, 211411, 171104, 316216, 240277,
    48696, 326523, 311895, 118256, 287315, 36407, 59054, 159589, 122493, 34006, 240436, 221628,
    305032, 100427, 243925, 162775, 106916, 253465, 197051, 69149, 238401, 192550, 352846, 203972,
    177780, 250357, 344007, 81650, 184732, 159854, 275912, 267003, 300670, 350954, 4949, 319326,
    207736, 34050, 148520, 148536, 263552, 191419, 242734, 116077, 15925, 249647, 116119, 331925,
    148638, 198456, 69714, 265501, 315269, 261327, 355677, 198482, 337710, 224114, 263674, 263680,
    238622]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [167142, 207870, 263701, 70025, 70047, 207879, 5290, 16271, 206510, 306456, 16340, 334406,
    250581, 116424, 70132, 116500, 356654, 263805, 294071, 263814, 304148, 263824, 192964, 263871,
    214009, 252489, 333847, 174242, 36579, 339311, 253983, 44510, 209555, 116824, 299643, 263945,
    360982, 193176, 82831, 315473, 295473, 356042, 59215, 178686, 79186, 264044, 298147, 140005,
    152332, 345665, 32894, 329165, 264124, 254156, 264144, 285739, 337979, 17329, 162956, 354860,
    206227, 103199, 211197, 345502, 249784, 247939, 71262, 140216, 123611, 349463, 270962, 264220,
    157447, 294254, 208449, 291860, 345133, 258031, 348730, 6454, 254328, 280299, 26318, 264230,
    254344, 257776, 264255, 324254, 340219, 301011, 6875, 71658, 6947, 225341, 323672, 341284,
    351501, 123940, 302294, 17810, 318688, 71813, 320112, 71845, 280481, 140501, 193752, 17924,
    212630, 17943, 17955, 290716, 124135, 276999, 154831, 281955, 26514, 284941, 337585, 244949,
    239213, 280627, 145155, 150132, 91304, 256701, 193913, 26578, 217701, 86606, 264300, 152953,
    135649, 310097, 245416, 352418, 248176, 152474, 360632, 96097, 72678, 320416, 79578, 351111,
    81883, 232052, 154869, 250010, 7990, 61003, 319660, 344327, 18943, 271997, 250407, 61138,
    35172, 335046, 260059, 363243, 312452, 150613, 264357, 350670, 19188, 183458, 332173, 8317,
    264392, 264426, 264432, 264479, 228948, 19375, 264517, 250047, 125338, 213068, 363127, 313668,
    317848, 363259, 229101, 179868, 260144, 264576, 335881, 288356, 347088, 272062, 255007,
    301308, 213167, 19781, 255033, 264618, 145484, 337330, 277441, 150952, 264687, 312535, 332763,
    258374, 292488, 245925, 49237, 172785, 361038, 288967, 125879, 62062, 329085, 299059, 264757,
    107802, 352284, 62092, 136473, 246112, 180270, 239716, 229402, 361062, 33316, 107976, 248505,
    255326, 205398, 338987, 341828, 260399, 326365, 143889, 201149, 260421, 260442, 36985, 74318,
    264810, 142173, 318063, 288562, 264819, 108291, 196537, 108332, 74372, 182860, 288669, 53849,
    296829, 117345, 308456, 260467, 250698, 270088, 239945, 74539, 260502, 142359, 250714, 113502,
    151426, 264867, 119686, 205538, 357867, 224776, 21389, 264883, 108834, 264921, 180883, 151707,
    315022, 213554, 118811, 250736, 260613, 47743, 307209, 265081, 325682, 361688, 334241, 21732,
    200747, 194967, 47836, 265101, 181083, 208996, 265145, 142732, 40715, 49358, 265168, 33425,
    316116, 114031, 338574, 47872, 21859, 30873, 265209, 49364, 109258]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [27463, 75412, 9110, 37554, 49471, 30935, 27438, 29842, 54802, 164267, 230849, 75583, 83108,
    75553, 214794, 22376, 50794, 63182, 80346, 91487, 105, 127112, 91420, 127320, 30986, 54818,
    113746, 63346, 127166, 202231, 172800, 225995, 203545, 63407, 145392, 75532, 98399, 22646,
    50223, 91450, 83520, 22581, 38324, 83152, 137151, 235931, 134872, 75776, 130021, 86303, 99554,
    63378, 134592, 242679, 146732, 104493, 85872, 553, 89246, 242963, 83420, 50999, 23041, 231691,
    9809, 117805, 50841, 188631, 80378, 76428, 153996, 23182, 35649, 276146, 10015, 31309, 49893,
    98598, 89564, 76460, 185164, 85401, 197271, 9365, 31087, 104768, 63787, 23383, 55816, 10044,
    100911, 38527, 257540, 155517, 243104, 109567, 24289, 1049, 131768, 34302, 10463, 100868,
    91781, 10287, 251652, 265289, 211751, 40426, 242787, 91049, 51152, 56020, 248707, 219577,
    206316, 240219, 38975, 57833, 336792, 98696, 42545, 106613, 251602, 127707, 1294, 176347,
    64210, 28779, 100598, 1952, 2027, 120821, 243337, 43177, 56534, 101605, 258547, 236013, 81358,
    147528, 127862, 98878, 122983, 32441, 106303, 67265, 63877, 89581, 41200, 55884, 127470,
    164010, 93489, 238272, 100275, 80642, 247276, 109904, 2326, 248935, 80891, 134216, 57690,
    250294, 120762, 258193, 35937, 120674, 147130, 50450, 151970, 56464, 249092, 252329, 121102,
    64968, 221613, 36215, 122004, 132301, 247482, 251674, 243520, 236262, 238108, 83723, 175740,
    128462, 43520, 67971, 267644, 138666, 101329, 51554, 105497, 119257, 211902, 13689, 201714,
    66249, 4181, 67116, 147724, 42835, 170885, 197357, 153580, 23920, 64761, 80610, 265340, 98634,
    35719, 112364, 164888, 242226, 170576, 236630, 121289, 196621, 170670, 232779, 65400, 185914,
    30107, 42194, 251730, 65463, 87221, 56622, 25367, 11958, 43272, 241616, 132334, 118187, 92290,
    57322, 51908, 176883, 237122, 36288, 145944, 159482, 51982, 155330, 93140, 192359, 67720,
    51993, 90216, 13493, 183334, 260845, 177497, 88757, 106285, 253201, 165653, 114629, 25701,
    48622, 301671, 127872, 4685, 29192, 173538, 28593, 177018, 42707, 243692, 241374, 249434,
    265418, 207513, 166438, 177402, 156420, 32537, 123207, 332951, 139221, 94450, 297845, 272288,
    348261, 36623, 59182, 94945, 247869, 59337, 244759, 71031, 157518, 17652, 17679, 335362,
    328344, 222965, 290614, 59972, 354013, 363078, 298320, 299904, 209920, 239117, 140664, 333096,
    303508, 244995, 196323, 354460, 18749, 363272, 7933, 125019, 351766, 295878, 214405, 245669,
    252117, 199029, 223101, 346502, 265587, 223136, 168773, 265603, 158609, 73204, 47011, 245836,
    190983, 245875, 49207, 208731, 117161, 246185, 191135, 180363, 308388, 240730, 99898, 180657,
    108540, 361123, 218982, 208878, 265702, 261687, 118769, 151453, 246531, 363287, 299209, 21579,
    111467, 353643, 109023, 136051, 266691, 21680, 255711, 181108, 265155, 275672]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [7, 75385, 82029, 34173, 102354, 9149, 75453, 34843, 151919, 217, 75713, 196946, 127, 54564,
    48223, 50758, 40919, 40946, 146432, 161550, 80251, 190033, 213691, 222132, 55078, 86824,
    151949, 113800, 64239, 64120, 22452, 23203, 222165, 38931, 257213, 155169, 86036, 57758,
    35557, 134926, 53999, 104423, 56679, 76140, 154296, 2081, 260764, 152007, 189024, 215755,
    101695, 93768, 52852, 290699, 238143, 114707, 265786, 251833, 78921, 94692, 186753, 210510,
    245593, 245888, 19957]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [34188, 40774, 80218, 75453, 75476, 230802, 34207, 109578, 235655, 54379, 222132, 219421, 55048,
    151919, 75702, 119929, 134929, 257036, 217, 131689, 49529, 151949, 83300, 221479, 31617,
    120211, 299, 86824, 222232, 31642, 86355, 80489, 55712, 1029, 183862, 35362, 241153, 134648,
    34312, 91816, 120854, 85463, 226923, 34564, 3691, 211333, 215879, 37255, 76753, 53999, 64534,
    30336, 104626, 36162, 232987, 222510, 188805, 87209, 284180, 252355, 93045, 247556, 122947,
    266111, 14614, 185732, 2883, 132079, 138927, 213815, 13699, 118139, 282510, 13897, 349313,
    320662, 69895, 192779, 94692, 149829, 7142, 259561, 295686, 245032, 202966, 306833, 258401,
    239982, 108719, 118796, 129133, 329315, 319132, 313563]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [7, 75385, 82029, 102354, 75476, 9149, 235655, 54379, 163383, 34843, 196946, 30999, 75713,
    50758, 54564, 104143, 224027, 217, 34207, 48223, 55078, 222165, 120211, 40919, 23203, 299,
    221479, 31617, 257213, 242982, 151949, 113800, 175469, 53035, 38931, 155169, 22452, 120242,
    55712, 53999, 76140, 34312, 91816, 51397, 104626, 2081, 152007, 189024, 39417, 66878, 34564,
    213815, 265786, 94692, 361648, 336964, 245032, 245593, 158397, 245635, 245888, 19957]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [7, 82029, 75476, 75453, 9149, 48160, 127, 235655, 151919, 219411, 54379, 34843, 196946, 119929,
    50758, 131689, 222132, 40946, 86824, 34207, 49529, 37234, 222165, 151949, 213691, 242822, 303,
    35557, 222232, 56679, 31617, 64120, 31642, 23203, 80489, 1029, 63925, 38931, 35362, 257845,
    86036, 211333, 104150, 83300, 28704, 53999, 100860, 104423, 932, 241153, 134648, 34312,
    164877, 238020, 272820, 153309, 66530, 36162, 232987, 222510, 154296, 2081, 260764, 152007,
    188805, 252355, 101695, 14614, 223431, 132079, 48772, 37450, 290699, 238143, 13699, 68195,
    282510, 251833, 177891, 269969, 116224, 113152, 94692, 149829, 309133, 301097, 288185, 95774,
    8268, 306833, 245916]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [12, 75412, 230802, 27438, 29834, 37554, 49471, 75476, 126982, 34188, 163215, 164250, 105,
    54379, 75532, 22808, 50794, 221444, 151919, 219421, 214798, 127166, 85312, 9275, 30986,
    222157, 111535, 235655, 127320, 109578, 164311, 34207, 83520, 119929, 252543, 137151, 236,
    55048, 242795, 22744, 534, 257036, 240168, 137209, 146732, 287225, 75702, 242679, 33639,
    38324, 235931, 299, 49529, 131589, 173196, 99635, 131653, 34802, 257338, 134929, 117805, 9728,
    151949, 222232, 80252, 31617, 35362, 91714, 175437, 173137, 31642, 22728, 41278, 155489,
    11035, 120379, 86035, 83300, 252671, 1029, 251612, 89564, 1484, 64355, 196366, 64210, 134648,
    10011, 226155, 221479, 183862, 23722, 120211, 127475, 165310, 144931, 131905, 92767, 133726,
    77179, 222026, 113795, 34302, 55820, 257845, 252636, 206316, 242236, 248935, 209234, 147236,
    92736, 165343, 145391, 162719, 197982, 56464, 51908, 34564, 14614, 215879, 106285, 41094,
    76753, 134581, 234872, 55712, 64280, 53999, 89529, 103913, 1049, 1203, 28425, 114162, 91932,
    258177, 64761, 184626, 89619, 39192, 2338, 257583, 247322, 28905, 121933, 121289, 232779,
    299538, 36166, 83510, 222510, 35749, 120990, 28524, 151970, 163555, 93045, 236262, 210703,
    247556, 176883, 32344, 43397, 266111, 3691, 175782, 42545, 13699, 66247, 207513, 105649,
    146059, 120543, 23658, 237117, 37588, 53035, 38603, 30336, 164020, 164814, 3268, 253158,
    247276, 170546, 252807, 243311, 25198, 249075, 146592, 215464, 165373, 134238, 56899, 284180,
    153004, 284323, 176843, 122907, 114438, 110012, 263367, 103611, 93725, 84223, 248927, 213755,
    155330, 307490, 257626, 128426, 177497, 177529, 128477, 14677, 253205, 138666, 165653, 93962,
    106306, 243906, 118329, 42732, 67018, 156578, 249438, 265418, 118139, 67117, 177049, 232952,
    293988, 77633, 82658, 82678, 12786, 32065, 175440, 156468, 278855, 42948, 106661, 41982,
    115471, 328189, 349313, 320662, 69270, 265468, 275963, 299572, 69895, 208179, 113226, 244527,
    193137, 85774, 167615, 244727, 189405, 298213, 300925, 274846, 254297, 363213, 357399, 210016,
    233609, 17679, 335362, 182411, 298322, 304349, 342540, 145110, 26495, 322444, 140682, 124251,
    124291, 288185, 250981, 325022, 351766, 353139, 359316, 8185, 168773, 306833, 19477, 258409,
    35446, 266298, 39965, 187647, 19808, 205153, 317035, 153860, 292462, 297450]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [27463, 30935, 29842, 203545, 217, 130021, 83152, 54802, 91487, 202231, 225995, 37219, 22646,
    161550, 113746, 119700, 120143, 91450, 185164, 91420, 83114, 86303, 80489, 49893, 35669,
    63182, 188631, 276146, 80378, 28704, 23041, 249247, 76428, 153996, 23182, 265289, 9365, 38290,
    80392, 104493, 10463, 164010, 76460, 693, 109904, 134216, 195323, 86320, 38527, 34312, 91816,
    77229, 176391, 80891, 120762, 258193, 35937, 147128, 30107, 56920, 105980, 66057, 36260,
    185732, 132422, 25701, 243692, 14961, 263967, 359607, 351863, 71167, 291778, 267107, 17648,
    7142, 175510, 327329, 363272, 172318, 336351, 248426]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [257020, 34172, 22338, 75595, 217, 75453, 54913, 54928, 181305, 54907, 161550, 22863, 48223,
    83153, 22374, 27904, 55078, 276146, 196953, 91465, 129415, 51183, 223612, 63182, 22607, 80489,
    111554, 23041, 693, 31361, 78076, 252988, 35819, 83114, 75738, 80392, 303368, 38527, 55304,
    127582, 195323, 115190, 38045, 300635, 156458, 51152, 23468, 35568, 41200, 23687, 104335,
    287251, 146894, 176391, 131889, 173772, 78173, 163232, 105980, 66057, 147895, 15366, 39465,
    148297, 57431, 132422, 49716, 119241, 223449, 135308, 88544, 67097, 175620, 243736, 105724,
    50021, 257669, 328714, 107027, 321465, 257256, 107203, 291324, 361445, 111419, 344055, 118635,
    256589, 359607, 146093, 17356, 291778, 178825, 195768, 330658, 73180]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [257020, 29842, 164229, 217, 203545, 91487, 9365, 104142, 83153, 54928, 161550, 119700, 22863,
    48223, 55078, 22374, 113746, 120143, 10463, 91420, 196953, 76428, 51183, 22607, 111554, 23041,
    249247, 120501, 78066, 252988, 35819, 63182, 129415, 80392, 35568, 11070, 693, 55304, 305255,
    170134, 225858, 195323, 115190, 75738, 242990, 120112, 109724, 34312, 91816, 64800, 80891,
    100294, 39174, 120762, 25241, 78173, 105980, 66057, 93698, 238121, 49716, 25701, 243670,
    42707, 119767, 14961, 87350, 107203, 253930, 344055, 359607, 146093, 59337, 299688, 204555,
    316889, 17652, 195768, 7142, 327329, 73180, 354567]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [27463, 30935, 29842, 75595, 22779, 91487, 130027, 202231, 83153, 225995, 22863, 22607, 37219,
    113746, 91450, 22646, 104142, 120143, 22374, 83114, 54928, 276146, 28704, 80489, 35669, 31361,
    63182, 75738, 86289, 111554, 249247, 232138, 23731, 38527, 55304, 127582, 265289, 31756,
    188631, 80392, 63877, 223589, 10463, 164010, 34491, 303368, 101156, 134216, 295137, 38045,
    104493, 35568, 213685, 257540, 77229, 53080, 80891, 131889, 100294, 258193, 35937, 147128,
    30107, 223409, 66061, 98864, 36260, 15366, 14603, 185732, 132422, 138899, 119241, 42579,
    223449, 119767, 12764, 243736, 300151, 32704, 291324, 361445, 356016, 256589, 359607, 146093,
    291778, 178825, 267107, 225306, 149829, 330658, 175510, 141085, 336351, 248426, 240947]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [230802, 75412, 34144, 27438, 29842, 34188, 75476, 54802, 164267, 230849, 54818, 30986, 63182,
    91487, 217, 91420, 235655, 54379, 113746, 203545, 34207, 22581, 27521, 235931, 83152, 55048,
    83520, 161550, 33639, 85312, 9275, 334, 38324, 109559, 38290, 299, 9365, 252544, 231393,
    225995, 249247, 49529, 242963, 252598, 120143, 22761, 144393, 131589, 9817, 117805, 119700,
    534, 80378, 134929, 23182, 10648, 260711, 130302, 23041, 29974, 38707, 23383, 64630, 31617,
    76460, 28163, 120501, 111836, 63787, 222232, 131770, 76428, 240229, 153996, 91816, 242787,
    10011, 252671, 35362, 10670, 64534, 240219, 34312, 55498, 226155, 55712, 51136, 91047, 1484,
    693, 120211, 206316, 41094, 104768, 64148, 91781, 11070, 64355, 145509, 89564, 237117, 221479,
    80891, 78042, 39174, 232779, 258547, 166286, 260878, 185964, 213755, 3691, 170885, 132533,
    127398, 28035, 10463, 114162, 137324, 219757, 248935, 165296, 100598, 120762, 170670, 243337,
    57833, 43177, 56534, 11812, 56571, 243177, 240874, 266396, 132301, 92888, 147528, 197989,
    93045, 85463, 35819, 42545, 316403, 25807, 12786, 191763, 67267, 94034, 136672, 109634, 53035,
    243240, 33899, 242226, 266406, 249450, 195323, 35937, 25201, 146592, 165373, 4371, 30107,
    56464, 121102, 38652, 121943, 11274, 50389, 221613, 12417, 42375, 42391, 56655, 275844,
    144988, 105980, 66057, 243520, 13187, 127862, 40502, 138485, 290871, 236262, 176883, 237122,
    84223, 248927, 51982, 34564, 2883, 128462, 43520, 249370, 110203, 215879, 114629, 109952,
    53182, 25701, 213815, 249438, 302626, 106531, 294867, 265786, 77708, 123207, 14961, 41982,
    55700, 98634, 3268, 196988, 65635, 104626, 247314, 101518, 145391, 92115, 36162, 82416,
    215464, 56365, 188938, 147130, 65943, 65463, 87221, 121485, 147330, 202498, 53144, 38869,
    109817, 43274, 138410, 132334, 162763, 284323, 176843, 336467, 251083, 32344, 231772, 93140,
    192359, 256335, 175740, 68567, 83913, 3825, 128426, 252937, 138632, 165653, 138927, 152217,
    243906, 48622, 129659, 29192, 253254, 219874, 127892, 166438, 232185, 67117, 82658, 78644,
    32537, 13897, 66340, 171677, 156510, 332951, 241707, 238324, 256397, 238478, 349313, 342733,
    265468, 250966, 321465, 272288, 353697, 201349, 204188, 148706, 69882, 44194, 342341, 216782,
    253930, 36623, 221649, 113226, 85774, 342113, 228050, 268093, 59337, 336964, 212467, 6119,
    45097, 95406, 228234, 359288, 140337, 17652, 17679, 38243, 354381, 290614, 363078, 7142,
    342540, 26495, 26500, 266506, 327329, 86739, 250981, 295781, 245390, 304462, 184456, 33029,
    72904, 72917, 249994, 335783, 158397, 348817, 353139, 245669, 8055, 83035, 265638, 19477,
    46865, 73180, 26869, 47011, 317035, 301370, 189772, 74008, 117176, 108039, 188190, 342620,
    20622, 274290, 234546, 33395, 328570, 231602, 292787, 97758, 97779, 199554, 214573, 266585,
    108512, 180657, 126283, 74525, 210564, 203116, 47605, 299162, 143932, 129825, 199797, 111467,
    266691, 361710, 208938, 299287, 255760, 255779, 169591, 246698, 255882, 296360, 40726, 75114]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [75385, 30935, 37554, 88381, 40919, 148, 98399, 75583, 55078, 63407, 202231, 104143, 48223,
    37855, 54564, 75713, 30999, 119826, 127166, 214794, 50223, 105, 9663, 163383, 200154, 22508,
    86303, 28435, 22646, 22999, 164389, 104493, 50305, 120120, 185072, 858, 257203, 197271, 9399,
    10287, 23408, 86355, 31309, 76355, 100868, 41290, 318231, 87636, 170048, 49893, 91894, 38507,
    98598, 175469, 127470, 76140, 64712, 30336, 80642, 250294, 190111, 120674, 101605, 118067,
    25367, 115057, 66249, 118139, 121826, 106613, 177179, 242982, 104191, 50999, 55599, 113800,
    231691, 34302, 55816, 56020, 153580, 41200, 55884, 2174, 93489, 247249, 238207, 247087,
    128011, 151970, 161640, 249092, 64968, 131186, 184920, 250812, 56622, 112201, 122004, 104724,
    247482, 241616, 161665, 189024, 58063, 88999, 145944, 39417, 155330, 148285, 177606, 301671,
    177018, 13689, 177402, 42835, 100050, 325569, 238258, 305921, 94275, 69270, 52284, 348591,
    270643, 123652, 298322, 244995, 214405, 245635, 168773, 73204, 35446, 96910, 19731, 248426,
    19957, 107906, 246185, 191135, 180363, 240730, 246531, 200020, 265155, 316341, 275672, 360836]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [12, 88381, 37554, 29834, 164229, 75532, 48223, 163215, 22808, 130260, 104142, 111535, 55078,
    127238, 129415, 200154, 100744, 22508, 242679, 119929, 54928, 252543, 258499, 146732, 31642,
    22999, 86035, 219421, 80252, 131653, 183862, 858, 257203, 41290, 120379, 170134, 236, 23204,
    120120, 23722, 41278, 250421, 91714, 82501, 222157, 127320, 76319, 49893, 121281, 85872,
    56150, 1029, 81041, 173196, 257845, 30336, 211301, 156076, 102592, 114438, 247556, 115190,
    119767, 64280, 77179, 53999, 28373, 89529, 111554, 109724, 111579, 34302, 164814, 272820,
    64919, 257583, 78066, 127626, 128011, 252988, 299538, 2485, 153775, 151970, 197982, 284180,
    153004, 66627, 163555, 66655, 93698, 155330, 307490, 177497, 106285, 42732, 13699, 118139,
    177049, 232952, 77633, 170805, 105649, 166507, 106661, 328189, 69270, 161372, 269964, 87777,
    291393, 254297, 316889, 193470, 335362, 298322, 320998, 18529, 310635, 254934, 168773, 306833,
    172318, 286241, 96910, 354567, 187647, 190983, 297450]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [29834, 88381, 64, 154, 22527, 164229, 75583, 127238, 48223, 55078, 75713, 104143, 130260, 9281,
    127288, 63219, 30999, 119826, 242679, 131574, 28439, 50223, 80252, 258499, 120065, 100744,
    200154, 23204, 22999, 111554, 81041, 197271, 9399, 164395, 30080, 31642, 64681, 50305, 103383,
    243002, 120120, 83420, 9833, 82501, 318231, 111876, 48284, 76319, 28381, 31309, 98583, 1203,
    10287, 850, 257203, 41290, 256867, 84257, 170048, 57641, 24289, 109724, 91894, 31333, 23722,
    49883, 64712, 30336, 164862, 51377, 80642, 211301, 156076, 102592, 127626, 173471, 87209,
    65488, 118067, 25367, 104724, 121242, 181522, 83852, 153004, 115057, 122947, 52022, 29178,
    93228, 118139, 177049, 135320, 13854, 166507, 106613, 243830, 242990, 104191, 1002, 91660,
    175469, 55820, 11119, 55884, 236609, 23061, 154210, 272820, 238207, 78066, 127742, 243311,
    56342, 2485, 120674, 133717, 65952, 11238, 252838, 184920, 315131, 269943, 122004, 243358,
    66627, 66647, 58063, 93698, 115190, 235083, 93111, 177497, 253205, 68137, 118375, 156358,
    81486, 100050, 106661, 86462, 114868, 305921, 186081, 177179, 206646, 110536, 52284, 193131,
    189331, 123654, 289481, 193470, 210510, 261102, 195814, 212931, 310635, 245552, 350228,
    125042, 245635, 254934, 73204, 286241, 19731, 292503, 107903, 110767, 107906, 269661, 279224,
    329315, 246531, 305173, 328167, 111485, 200020, 316341, 360836]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [29834, 49471, 37554, 30935, 50794, 22808, 219421, 75532, 151919, 75583, 63407, 83108, 148, 105,
    75776, 111535, 202231, 127166, 214798, 252543, 104493, 222157, 137151, 76753, 50223, 22646,
    146732, 86303, 164389, 75702, 127320, 120013, 31309, 242679, 276146, 250421, 120379, 236,
    85872, 188631, 51152, 183862, 91714, 155489, 31642, 40494, 243002, 170048, 24289, 100911,
    40426, 86355, 122004, 100334, 181522, 247556, 185732, 77633, 50999, 80489, 120543, 1029,
    55820, 56020, 23722, 176347, 214089, 80642, 109904, 134216, 147236, 121289, 87209, 83852,
    109859, 14614, 66249, 118139, 177049, 83300, 100860, 49893, 34302, 173196, 31329, 153580,
    41200, 55884, 127470, 38527, 30336, 2174, 164814, 155854, 257583, 2485, 120674, 151970,
    165449, 64968, 101605, 25367, 243358, 247482, 241616, 284180, 25536, 51908, 39458, 155330,
    266111, 51993, 122983, 177497, 106285, 253205, 106303, 138666, 301671, 28593, 177018, 42707,
    42732, 13699, 265418, 207513, 114738, 81486, 42835, 106661, 238258, 328189, 320662, 69270,
    94450, 154571, 69895, 348261, 263967, 94692, 244727, 71031, 266873, 335362, 213926, 298322,
    295686, 244995, 351766, 168773, 306833, 258401, 172318, 35446, 96910, 190983, 248426, 246185,
    196037, 108540, 361123, 108719, 118769, 118796, 329315, 246531, 319132, 296908, 265155,
    113570, 360836]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [27463, 80218, 40774, 30935, 37562, 49471, 75453, 75476, 29842, 54802, 33520, 80346, 22376,
    48160, 219421, 119929, 214798, 83108, 235655, 113746, 164267, 222132, 75532, 22779, 151919,
    119885, 105, 127166, 50794, 104108, 202231, 34207, 83520, 54379, 137151, 22646, 127320, 303,
    91487, 34842, 63178, 109578, 225995, 53927, 55048, 75702, 172800, 50223, 130021, 120143,
    86289, 134872, 104493, 91450, 534, 49893, 242822, 151949, 257036, 37219, 240169, 146732,
    155202, 120013, 222232, 33562, 63407, 9817, 197257, 131689, 22581, 137182, 276146, 23182,
    31642, 243104, 75776, 242679, 49529, 185091, 63787, 76428, 31617, 91714, 240225, 40426, 86355,
    117805, 188631, 86824, 83300, 76753, 28704, 53999, 51152, 89564, 231382, 38527, 85872, 80489,
    23383, 10463, 10287, 145527, 183862, 196366, 35362, 219683, 185164, 10711, 206316, 257540,
    50999, 86320, 10015, 234872, 3225, 100860, 91743, 64210, 134648, 265289, 147232, 42545,
    138891, 80392, 226155, 1029, 1049, 34302, 127470, 38603, 83538, 1294, 164010, 23722, 257845,
    80610, 242236, 153309, 24005, 186135, 50450, 120854, 57833, 56464, 81358, 242334, 226859,
    98864, 12645, 51908, 3691, 14614, 106285, 101343, 89529, 10044, 219577, 82226, 241153, 64761,
    100275, 80642, 78016, 314642, 87179, 80891, 134216, 90015, 236630, 66530, 121289, 131905,
    162719, 258193, 35937, 215687, 100313, 87393, 128111, 56920, 151970, 188805, 252329, 98696,
    258547, 262326, 43272, 100332, 132301, 284180, 144988, 147820, 66061, 243520, 105213, 263365,
    36260, 316770, 247556, 32344, 101718, 185732, 211333, 132422, 67971, 253205, 138666, 165653,
    177018, 243692, 13699, 249438, 265418, 207513, 114738, 232185, 12764, 278596, 284864, 13897,
    192371, 63877, 251602, 131768, 41200, 55884, 127707, 30336, 164888, 247276, 238179, 104626,
    224330, 30361, 83784, 131098, 250294, 232779, 36162, 232987, 262214, 76710, 222510, 185918,
    30107, 42194, 260764, 223409, 121084, 43177, 165449, 87221, 76726, 121102, 64968, 101605,
    236013, 175698, 165507, 36215, 243358, 247482, 241616, 176843, 98731, 106046, 250912, 236262,
    36288, 106081, 106103, 92370, 51983, 155330, 266111, 307490, 177497, 132079, 88757, 14677,
    138632, 93962, 301671, 129659, 119767, 13689, 213815, 118139, 86380, 258586, 266979, 282510,
    175679, 114794, 156420, 240862, 32541, 89059, 225184, 93384, 203894, 349313, 320662, 69270,
    139221, 177891, 205743, 94450, 160987, 272288, 69895, 192777, 327668, 159994, 139702, 211560,
    149051, 85774, 94692, 301717, 327196, 319985, 284246, 146099, 71001, 299688, 71167, 143526,
    291778, 178825, 254297, 267107, 189477, 289432, 270186, 335362, 149829, 182411, 259561,
    301097, 299904, 304349, 140664, 333096, 295686, 244995, 288185, 245032, 196323, 354460,
    363272, 125019, 351766, 295878, 214405, 346738, 252117, 359316, 280820, 361165, 168773,
    306833, 19477, 73204, 125517, 39965, 347077, 336351, 190983, 245875, 218292, 49207, 248426,
    200610, 355800, 107892, 246185, 336747, 316295, 180363, 180657, 108540, 278321, 343612,
    108719, 118769, 246501, 118796, 151453, 329315, 74654, 319132, 294668, 21579, 111467, 329710,
    353643, 313563, 109023, 136051, 266691]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [9110, 230849, 145392, 27438, 127, 75583, 50758, 127112, 63346, 23203, 40946, 91420, 85364,
    196946, 49904, 75553, 99554, 76196, 37234, 80378, 98399, 83241, 256885, 153996, 290772, 86036,
    242787, 38324, 391, 24289, 231691, 38975, 9365, 83152, 37255, 83420, 553, 104768, 215156,
    38931, 184874, 114105, 197271, 101695, 119241, 290697, 67265, 106613, 91049, 64488, 55830,
    82357, 176347, 215191, 129506, 170576, 120885, 25161, 170670, 56534, 252355, 57322, 106303,
    25701, 135291, 166412, 67116, 170885, 269969, 291561, 17679, 303508, 335751, 18749, 141085,
    19230, 361294, 245916, 208731, 239982, 21680]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [37175, 12, 75412, 22321, 30986, 85312, 34188, 29834, 164250, 169956, 163215, 230802, 252543,
    111535, 64355, 85380, 31361, 126982, 391, 252636, 120379, 75457, 113795, 221479, 175437,
    22863, 83153, 553, 80603, 170546, 119241, 24104, 105591, 242047, 106661, 159692, 250981,
    283686, 141085, 353139, 308219, 153860, 240947]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [29834, 34188, 230849, 75412, 100626, 230802, 27438, 30986, 75583, 91420, 98399, 85312, 63346,
    111535, 99554, 252543, 155489, 242795, 38324, 83152, 131589, 55712, 231691, 221479, 76460,
    153996, 120211, 120379, 34312, 91816, 248935, 104768, 24289, 56020, 176347, 252628, 109859,
    159482, 215879, 119241, 25701, 67265, 553, 41094, 64148, 23041, 134929, 31329, 175437, 240219,
    121933, 120762, 170670, 137441, 146592, 56534, 136932, 25536, 85463, 57322, 176883, 34564,
    260845, 114629, 135291, 29192, 290697, 105591, 106531, 67117, 177402, 106661, 332951, 244727,
    244803, 250890, 17679, 250981, 141085, 353139, 213093, 208731, 97573, 129133, 246531, 265020,
    265039]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [37175, 75412, 100626, 22321, 230802, 230849, 34188, 75583, 127, 40946, 23203, 75457, 196946,
    252543, 63346, 111535, 290772, 98399, 37234, 85380, 49904, 391, 85364, 120379, 22863, 261608,
    113795, 82357, 38931, 41401, 184874, 257360, 38975, 109859, 101695, 119241, 225686, 553,
    24289, 91049, 120400, 23858, 231691, 31329, 35568, 104335, 175437, 252628, 129506, 80603,
    109900, 155700, 56534, 109778, 136940, 25536, 57322, 163608, 135291, 24104, 241374, 68137,
    67116, 177402, 320440, 141085, 308219, 73231, 266298, 267292, 240947, 208731, 262958, 265020,
    305247]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,7,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,5,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,7,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,5,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,3,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,3,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,1,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,3,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,1,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,1,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,7,3) (0,1,1) R07.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,5,1) (0,1,1) R07.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,7,1) (0,1,1) R07.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,5,3) (0,1,1) R07.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,3,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,3,7) (0,1,1) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,1,5) (0,1,1) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,3,5) (0,1,1) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,1,7) (0,1,1) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,1,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (3,3,5) (-2,1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-1,-1) (0,1,1) R07.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-3,-3) (0,1,1) R07.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-1,-3) (0,1,1) R07.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-3,-1) (0,1,1) R07.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,-1,-1) (0,1,1) R07.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-5,-5) (0,1,1) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-7,-7) (0,1,1) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-5,-7) (0,1,1) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-7,-5) (0,1,1) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,-3,-3) (0,1,1) R07.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-1,-5) (0,1,1) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-3,-7) (0,1,1) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-1,-7) (0,1,1) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-3,-5) (0,1,1) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,-1,-3) (0,1,1) R07.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-5,-1) (0,1,1) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-7,-3) (0,1,1) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-5,-3) (0,1,1) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-7,-1) (0,1,1) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,-3,-1) (0,1,1) R07.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (3,3,5) (-2,-1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,7,-1) (0,1,1) R07.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,5,-3) (0,1,1) R07.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,7,-3) (0,1,1) R07.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,5,-1) (0,1,1) R07.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,3,-1) (0,1,1) R07.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,3,-5) (0,1,1) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,1,-7) (0,1,1) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,3,-7) (0,1,1) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,1,-5) (0,1,1) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,1,-3) (0,1,1) R07.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,7,-5) (0,1,1) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,5,-7) (0,1,1) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,7,-7) (0,1,1) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,5,-5) (0,1,1) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,3,-3) (0,1,1) R07.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,3,-1) (0,1,1) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,1,-3) (0,1,1) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,3,-3) (0,1,1) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,1,-1) (0,1,1) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,1,-1) (0,1,1) R07.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (3,3,5) (-2,1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-1,7) (0,1,1) R07.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-3,5) (0,1,1) R07.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-1,5) (0,1,1) R07.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-3,7) (0,1,1) R07.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,-1,3) (0,1,1) R07.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-5,3) (0,1,1) R07.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-7,1) (0,1,1) R07.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-5,1) (0,1,1) R07.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-7,3) (0,1,1) R07.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,-3,1) (0,1,1) R07.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-1,3) (0,1,1) R07.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-3,1) (0,1,1) R07.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-1,1) (0,1,1) R07.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-3,3) (0,1,1) R07.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,-1,1) (0,1,1) R07.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-5,7) (0,1,1) R07.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-7,5) (0,1,1) R07.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-5,5) (0,1,1) R07.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (3,3,5) (-8,-7,7) (0,1,1) R07.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (3,3,5) (-4,-3,3) (0,1,1) R07.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (3,3,5) (-2,-1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,0,0) (0,1,1) R07.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,0,0) (0,1,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo6.R07.NegX

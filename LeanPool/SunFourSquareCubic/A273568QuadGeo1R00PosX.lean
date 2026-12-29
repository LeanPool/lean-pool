/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R00Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R00.PosX
/-- Packed bitset 0 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask0 : Nat := sunMask% [
  "ef9c8f8ffffffffdcfbfbbfffffccf8fbfff8fbc8fffffff8f98afffdcdf8f988fffffff8fdbcf8ff8cf8f",
  "9fcfffbaafff988f8f988faf8cbf8fffffafa98f9fb9fffffccf8f8fff8faccf8f888f8f88afcfcfdf8f98",
  "8fff9f9f8fcd8fcff88f8fffcfcf8c8fdff88f8fa88fafce9fffff9faffbbf9ff9fffffcdfffcfff8fecff",
  "afeebfcfcfbfcfccdf8fc8ff9fd99fffffff8ff89f8fcfdfcfc8bfffc89fffffffaf8cef8fffefffffff9f",
  "99fffffcef8f8fffffffff8f88efdfecffefdcef8f88ff9f9dff8fc9effffcefffffffdf9fffbfafff8f88",
  "efbfff9f9fff9fbfb99g10/ddf9fbfff9fbd9f9fd99f9f99bfdfdfff9f999fffffff9fd99fdff99f9f9fdf",
  "df99ff9f999fbf999fff8c8fffff8fffafafdf99fffffccfdf8fffdfaccfdf889fdf88bfffffffdfcccfdf",
  "b99fdfc98fffffffdf8fcfdf888fdf898g115/af8c8f8fffafafadcfbfbffffffccf8f8fffffffffafaeff",
  "cf8cafcfcecf8f8c9f9f9f9fafcd8fffffff8f8feg13/8f8c8fff8fff8fff8fafef8fff9fffffffcf8f8ff",
  "fffffff8fcf8f8f8fafdfdfdf9f9f9fbf9f9fffcf8fafff8f8f8fcfcf8f8f9f8f8fdfcfcfaf8f9fefffbfe",
  "ffddfff99fffffedfaf8fffafbc9fbf889faf88bfffffffaf889fbf999fafd9ffafff9faf8fdfffbd9fbfd",
  "89faf8f9fef8c8f9fff8fafad8f9f99fffffccfafafff8fafffcfcccfcfccefcfcccfffffffbf9b9f8fc98",
  "fffffff8f8fcfdfb99f9fff8f8f8e8fffffdf8fffcfafafcfff9fffffffcf8f8fff8fbfff8f8fff8f8fefe",
  "fefcf8f8fcf9fffdf8fcfcf8fffff9fffefcfafcf9f9fcf8f8fcfaf8c8f8fff8fafa9cfdfddfffffccffff",
  "fff8fecff8f889f8f88afcfcccf8f988f9f99ff9fc98f8ff8ffaf8fcfefcccf9f888fcfcccfbffc8fcfffc",
  "fafa98g10/ccf9f9fff8fac8fffffff8f88ffefeccf8fa88fbfbbbfffffffcffccf8f8fcfcf88ff9f98ff8",
  "fc88faf8cffffffffafa9ff9f99fffffcff8f8fffafaeffffffff8f88ffcffcffff88ff9ff9ff9fc9ffcff",
  "8ff9f9fffdff9ff9f88ffafaaffbfbddfffffffbfb9df9fb9fffffddf9fbfff9fbddf9fb9df9ff9ffdffdd",
  "f9fb9ffffffff9ff9ff9ff9ff9fbfdfdffdffffffff9fb9dfefdfcfcfffcfefedcg10/dcfcfcfffdffddfc",
  "fcdcfefcfefffffffcffccfffddffcfcdcfcffccfffffffcfcecfdfcccfcfcccfefedcfcfffcffffdcg10/",
  "dffffffffdffddfcfeccfcfecefeffeefdfeccfdffddfcfedcfcffecfcfefffcfeccfdffccfcffccfafcc8",
  "fffff8fafa98f9fdbfffffddf8f8fff8fac8f9f999f8fa8afdffddf8f888f9f999f8fcf8f9ff99faf8fcfc",
  "ff88f9ffa8fffffffaf8e8f8g11/9fdbfffffcff8f8fff8fac8f8f8c8f8f88afcfccef8fac8fdfdddfffff",
  "ff8ff88f9f8fcfcf888f9ffa8f8f889f"]

/-- Packed bitset 1 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask1 : Nat := sunMask% [
  "4f216f88fba8f08b216851f10c0320ffffff00012010512f000120ffffff000fa46811214f45e5aa0f2202",
  "2f34644df408ff284647648f21ef0002a4ffffff689fa12622a2ffffff0020afffffff0f00a8ffffff000f",
  "a0f018a06666f78100af062fb07c4cf408f0bff644e4ff3b7b0f4aa82fab6b6f3a2b4fcc6cffffff2ff828",
  "0f182f5f1ffbffffff2f2faa4f182a4f4c7dff5dfd0f2f787fdffdfff8a84f4c6c9ffbf933f33fffffff79",
  "f33135ff31ffffff15f33133f33311f33g13/71fb3155f775f1f335ffffff77ffff59f3317ff7ff2f22602",
  "00f22f18b21681221240220ffffffb8aeaa20122028022fffffff311fb1601220ecfeede446642f3f30744",
  "ef429f22066f66c0faf6004af2044cf6f689f2504afa0ffffff888fa85fdf6f008f20ffffff02cfa062bfa",
  "2cecfeda2aff202af7066eff60fff2046cf6dg110/7971ffffff519971fd197177bf73g12/131d71111971",
  "ffffff191ff1f999fd555d75b11b71133f71f5ddf5fffffff77f751f22620f2af2fff9f3ffffff0f002aff",
  "ffff2f00a28f102f0f80f2ffffff0f0fa24f566f4f44678f80222f2ff2ff5dff4ff5f64f4467g110/2f619",
  "11331f0a9216c31291d113g13/111131g12/10ffa544d4f5444465fffffff22f316c4cf508f821ffffff0f",
  "f0652f0263ffffff6a106ff64665g12/021171020871ffffff8b8fe95210654f446f820067022f71f6fcf7",
  "0ff0f146456d2f3362ffffff22bb23eaff2fa63223ffffff223f63223222a2b223ffffff223faa623a2276",
  "7667e336222aff32eefefeaaffaa6676678ff8e9052b290189f9ffffff050029g12/23512911f229ffffff",
  "454fed47902945467d891469032f396f6efff9f429efeeef7f20606002206089216a10a1eca8a8ffffff60",
  "0060e27222600828ffffff680fa8623a63644565e000a4622f30f54cf468f0206645645f3379ffffff5199",
  "39f999b955113bfffffff9d9fd7333fbd99db9ffffff711fb9ffffff5d557ddf1139ffffff75fdfdd9f13d",
  "57557d6f216131036360a9636811e1ada9e9ffffff2405612a1163200161ffffffa88fe9eabbeb744775a1",
  "0161222f75644df5a8f9ebeedded2f20742422242faf21fc3f2f2f6028g12/2670212cf228g12/75f1b174",
  "6465a4f120262f30646cff2ff4206664641f3f75ffffff038b616a506f060260ffffff022f60fffffff331",
  "71ffffff02ffe0465764g12/022f706e4cf40af060666ff6g108/"]

/-- Packed bitset 2 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask2 : Nat := sunMask% [
  "f216f88fba8f08b216851f1040320ffffff00012010512f000120ffffff000fa46011214f4565a20f22022",
  "f34644df408ff204647640f21ef0002a4ffffff681fa12622a2ffffff0020afffffff0f00a0ffffff000fa",
  "0f010a06666f78100af062fb0744cf408f0bff644e4ff3b7b0f4a282fab6b6f3a2b4f4c6cffffff2ff8280",
  "f182f1f1ffbffffff2f2faa4f182a4f4c7dff5dfd0f2f787f5ffdfff8a84f4c6c9ffbf933f33fffffff79f",
  "33135ff31ffffff15f33133f33311f33g13/71f33155f775f1f335ffffff77ffff19f33177f7772f226020",
  "0f22f18b21681221240220ffffffb8aeaa20122020022fffffff311fb1601220ecfeede446642f3f30744e",
  "f429f22066f6640faf6004af2044cf6f689f2504af20ffffff888fa85fdf6f008f20ffffff02cfa062bf22",
  "cecfeda2aff202af7066eff60fff2046cf65g110/7971ffffff1199717d1971373f73g12/131d71111971f",
  "fffff111ff1f999fd555d75b11b71133f71f55df5fffffff77f751f22620f22f2fff9f3ffffff0f0022fff",
  "fff2f00220f102f0f00f2ffffff0f0fa24f566f4f44678f00222f2ff27f5dff4ff5f64f4467g110/2f6111",
  "1331f0a9216c312115113g13/111131g12/10ffa54454f5444465fffffff22f31644cf508f021ffffff0ff",
  "0652f0263ffffff6a106ff64665g12/021171020071ffffff8b8fe95210654f446f820067022f71f6fcf70",
  "ff0f14645652f3362ffffff22bb236aff2f263223ffffff223f63223222223223ffffff223fa2623222767",
  "667a3362222ff32eefefeaaffaa6676678ff8e90523290189f9ffffff050029g12/23512911f229ffffff4",
  "54fed47102945467d811469032f39676efff9f429efeeef7f20606002206089216a1021eca8a8ffffff600",
  "060627222600020ffffff600fa0623263644565e00024622f30f54cf468f0206645645f3379ffffff51993",
  "9f999b955113bfffffff9d9fd7333fbd99db9ffffff711fb9ffffff55557ddf1139ffffff75fdfd59f13d5",
  "7557d2f216131036320a963681161ada9e9ffffff240561221163200161ffffffa88fe9eabbeb744775a10",
  "161222f75644df5a8f9ebeedded2f20742422242faf21fc3f2f2f6020g12/26702124f220g12/75f131746",
  "465a4f120262f30646cff2ff4206664641f3f75ffffff038b616a506f060260ffffff022f60fffffff3317",
  "1ffffff02ffe0465764g12/022f70664cf40af060666ff6g108/"]

/-- Packed bitset 3 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask3 : Nat := sunMask% [
  "5ff1fffffffff5dfff7959fffdafffffffff01g11/dbfffffffff4f0fff69f9ff4f45ffefefffffffff6f4",
  "dfff9ffff6747ffcf65g14/7ddffdf6effeffffff4465g10/77fcffffff4fcffcf5fffd6677ffc5cfff46f",
  "ffc7f6ffefcfdfff655fcg12/3g16/effffff2ffdfd2ffdg14/6fffff5ffdfe4ffdfdfffffd0fffff7ffff",
  "dfffffc4ffdfcdffbg15/9f7fdf5g10/15f7ff73f7fff5f3g14/71fbff5ff7fdf1fffdffffff7ffffff9ff",
  "fd7ff7g110/0faffeffffff75dffff99ffdfdbfffffffff8f8ffdg18/5fdffd6ffffecfcffda3efff03aff",
  "f7g137/73g11/7bg22/57g16/9fdfd575dffb3bfff333g23/33g22/0ffeffffff2f27ffef9bffffbbfefff",
  "fff4f0ffe7ff7ffff47ffffffff2f2ffefffffffff7fe5fdg113/ag10/1fffd7f31fdff3g15/7f31g14/5f",
  "fffdcff5fd4767fffffffffa2ffdff6dfdg12/0ff3g15/b13ffff4g15/2253fff63bfdffffffdf8ffd5af3",
  "fdffffffff8fffaaaffdfffffffff3fd66c7fd3f37g22/3fffffffff667fff22f7fff2b7ffffffff6fffff",
  "eaffff7677fff3bfffafffffeffffffaffff6677ffbg11/bdfffdfffffffddg22/9fffdffffffdfdffddff",
  "9fdfffffddfdffdg13/9fdfdfffffffff1fefffffff9dfff7b15fdfdg10/6005fde273fef13bffffffff6f",
  "0ffc62fbff7755fde18ffdeaaffeff4dfef9ffff764ffc5ff3fffffffff9dffdf9ddfdf51g10/9dffd7333",
  "fffbbffdffffffff9ffdffffffdf57ffffbfffffffff7ffffdf9f1fd7777ff7f3fffffffff71ffff7bffff",
  "fdbfffffffff351fffbbdffff13g11/9fffffffff7f5fffb3bfff333fffff5ffff9ffffffdfffefadfefff",
  "fffbffffdfdbg22/efdfffcfffcg13/dfdfdfeedfdbdfffdg15/dfceeedfcg12/77ffff7f7ffffe6ffefff",
  "fff777g21/6ffffee6fffeg13/66ffeef6ffeg120/"]

/-- Packed bitset 4 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask4 : Nat := sunMask% [
  "g108/cf6g15/7g34/eg13/7fffdg12/cffffdg30/bg53/dffdfedffffdg23/cg222/2feg23/bg39/effffe",
  "efeffffbefff67g156/bg22/7g17/dfdfdg12/7f3g47/4g15/eg31/dfffffffffeg144/dfffd7ff3ffff3g",
  "15/7ff1g20/cff5fd4f77g10/3ffdg18/8g18/bffffff4g15/eg23/dbfffdg29/dffffff3f37g22/3g15/2",
  "ff7fff7f7g15/bg16/eg35/bg13/dg22/bg21/dfffffdg21/dfdfffffffff5g15/bg25/3fffbfbg15/7fbf",
  "f77f5fffbg17/bg23/9dffdffffffff1g22/bg22/dfdfffffbg16/bfdfdg116/adg41/dfffffffeg17/dff",
  "effdg23/cg24/7g47/e7g17/76g129/"]

/-- Packed bitset 5 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask5 : Nat := sunMask% [
  "g110/e5g33/7g29/7g12/cg16/eg22/bg53/5ffdff4g38/bg15/bf7g14/5ff7ff7ff7fff5fbg15/1fbff7f",
  "f7fff9g17/bg120/eg10/ddg21/dfdg27/6g17/cfeg178/5g17/dfdff57ddffffffffbfbg250/dffff7ff3",
  "g20/7fb1g23/7ff4fe7fffffffffeag40/bg24/dffffebg15/7ag16/afbg23/b7g32/77ffff37f7fff2b7g",
  "14/eaffff77f7ffffffffag35/bg36/9g49/dg11/5g10/dfff7bf7g14/77d7fff7f3fff3bbg14/73fbff77",
  "d5fffb9g16/bg23/9g23/dffff7fb3fffbg22/dfffffffbg16/bf3g118/adg41/dfffeg17/dffffffeffff",
  "dg46/7g47/e6g148/"]

/-- Packed bitset 6 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask6 : Nat := sunMask% [
  "g108/cfffeg13/6g29/efafabffffffcf8fb9ffffe8f7g10/effff8fffffffbfffff7dg11/dfbdafeffbff",
  "ffffcfcdg22/bffbffffffffafaedffdbbdfdg11/aff8g11/ccfcfecg216/afffe2f7ff37efefeffbffffb",
  "fbfbg31/bfefaaefffa2efefefffffffe7fffag12/efeg116/5g42/33bbf3ffffff9f9ffdg18/57bff1g13",
  "/7ffffffff77g11/bffffffffdfbg19/3ffff3ffffff1fdfffdfff7fffdff7g23/77ffff7g121/dfff96ff",
  "bff9g35/1ffff5dff7f54df7f7g11/1g11/5ffffffafffffffbff7ffffff6fffffffcg21/afaffbffffff9",
  "f9ff9fffff5g13/7fff5g11/177dffd3fff7fffffffabfbafffffffafb3g21/7b32g16/b2g13/6g17/6fff",
  "efbfffe9fffbfdbfeffbffffffffddeg19/bbfffbffffffffcfeffffde9fdg15/9g130/7ffffffff9ddb9f",
  "fffffff9g22/bffbbg18/dddg24/dfd57ddfdg108/effffcfdf3ffafffefffff6faff1eg19/2fff6g16/7f",
  "d75f5fffffffff7fff8g11/af7fdecg18/7fffffefeg22/7g16/efff7g31/77effeg108/"]

/-- Packed bitset 7 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask7 : Nat := sunMask% [
  "g108/eg17/7g29/eg11/efag21/eg12/bfffff7g70/dffdg19/dg11/dcffffcg216/afffefffffffefffef",
  "ffffffffbfbg33/effeeffff6g12/eg179/73fbf7g30/7fbff7g247/dfffdfffbg38/5ffffddff7fdg17/d",
  "g18/ag25/dg21/eg11/df9ffdfffff5g29/577dffd3fff7g21/bg22/7ff3g16/bg14/6g17/6fffefbfffef",
  "ffffffbfeg11/dfeg20/bg12/dffffffdfdg148/7ffffffff9ddbdffffffff9g22/bffbg46/dfd57ddfdg1",
  "60/6g16/7g15/7g15/ef7fdfeg18/7g47/eg35/77effeg108/"]

/-- Packed bitset 8 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask8 : Nat := sunMask% [
  "g156/efffefffffffefaffffffffeg101/edffdg31/ddfffecg216/afffefffffffefeg47/effeeffffeg3",
  "2/eg116/dg42/bbg10/9f9ffdg18/dfbffdg84/dg162/dfffdg47/ddffffdg17/dg11/dffffffag17/eg29",
  "/bg11/9f9ffdg23/dg11/dffdffdbg105/efbfffedg43/bg12/cffffffdfdg17/dg139/dddbdg31/bg51/d",
  "dfddfdg124/eg35/eg121/eg37/effeg108/"]

/-- Packed bitset 9 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask9 : Nat := sunMask% [
  "g108/efffeg13/6g29/efafag18/8g12/effff8fffffffbffffffdg20/bg48/dffdfbdg16/ag11/dcfffec",
  "g216/afffefffffffffeffffbg46/effff6efefefffffffeffffeg12/efeg159/73bbg32/7fbff3g247/df",
  "ff9fffbg44/dff7f54df7f7g11/1g11/5ffffffag47/efag20/5g13/7fff5g11/1ffdffdbfff7g44/7bf3g",
  "16/bg14/6g17/efffeg50/bg19/df9fdg15/9g130/7ffffffff9ddb9g31/bffbg19/dddg26/ddfddfdg108",
  "/eg11/afffeg31/6fff6g16/7ff75f5g29/deg67/eg37/effeg108/"]

/-- Packed bitset 10 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask10 : Nat := sunMask% [
  "g156/eg11/efag21/eg12/bg24/eg11/cg35/afffdffdg16/affdg11/ddfcffcg216/afffeeffffffefefe",
  "fffffffffbfbg37/effffeg12/eg19/eg116/dg43/bg10/9f9ffdg20/bg49/bg37/dg162/dfffdg42/9fff",
  "fddffffdg17/dg18/ag25/dg21/bg11/9f9ffdfffffdg32/dffdbg11/bbffafffffffffbg57/eg21/efbff",
  "fedffffffbg13/dfeg19/bbg12/dffffffdfdg157/dddfdffffffff9g22/bg49/dfddfddfdg242/eg39/eg",
  "37/effeg108/"]

/-- Packed bitset 11 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask11 : Nat := sunMask% [
  "g108/cf71g14/7ffff7ffbfffffffff5777g10/abg15/7f9f5ffffffcfcfff46fff5ffffff5eg14/7fffff",
  "ffbfffffffffbg25/7g17/5ffdfe4fff7g12/cfffffffffdfcffffffdffbg15/bfb37ffffbfffffff5ff7f",
  "d3ff337f3fb3g13/71fb357ff775fdfffdg12/5bfff5g114/0fffeffffffffddffffbffffffbfbfffffffd",
  "ddfff7fffff6aaf36g12/6fbfa6cfcfedeeeffe8eaffcffffff5g132/9ddfdg24/3fff77777ff7g13/df9f",
  "d7f7ffffddffd3f3ff7g247/dfbbd7ffb3fff7g15/5ff335g18/ddf7f54f6765fffffffe6ff5ffffff5eff",
  "f5ffffff8fff6g13/7fffffff4g15/cffffdeeag15/53ff65efefffdfdfff06fff5ffffffdffff5ffffffa",
  "f736g31/777ff72ff336e2b337g12/63bb267777ffffffff2ffffeg44/8feg20/bffeg15/bf6def4ffdefd",
  "fef2fag12/5fdg118/7ffffffff9dbbdffffbg14/ddffd7ff3fffbffbg19/dfdffddfdffdg12/dbf3fdg11",
  "4/effdffffffffbg13/efeg16/9efeeffeeg13/dffffffedeffdffffbfbg14/eg24/7fffffff7g39/e7777",
  "eg144/"]

/-- Packed bitset 12 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask12 : Nat := sunMask% [
  "g110/73g33/77g12/bg15/7fbg10/eg16/eg22/bg53/7fffff6g28/efffffffffbg32/7ff7ff3ff7fff7fb",
  "g15/3fbff7ff7g20/7bg184/6g17/eeefffffffff7g167/777g18/bff7f7fffffffff3f7g252/bff7ffbff",
  "ff7g15/7ff3g23/7ff6f67g10/eg47/6g21/eeg16/7bg16/ag25/77g32/777fff3ff7ffe2f7g14/ebffff7",
  "7f7ffffffff2g72/bg34/bg173/7ff3fffbg47/bfbg142/eg47/eg26/eg24/7g48/77g147/"]

/-- Packed bitset 13 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask13 : Nat := sunMask% [
  "g108/eg17/7g31/eg16/7g16/eg35/bg59/eg16/eg60/3ff7bff3fb3g14/3ff3f7ff7f7g23/7g114/eg65/",
  "efffefefefefffffffeg144/bg28/3ffff777g34/3ffff7g249/bfffffbg20/7ff3f7g24/6ff7f7g11/7g1",
  "1/7ffffffeg17/7g29/efeg16/bff6g13/67fff7g11/7g48/7ff7bff3ff3g13/e3ff2g13/6g72/bg34/bg1",
  "73/7ff7fffbffbg163/eg44/befefffeg31/bg89/e7ff7g145/"]

/-- Packed bitset 14 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask14 : Nat := sunMask% [
  "g111/3g46/eg16/7g112/eg38/bg38/3ff7fff7fbg15/3ffff7ff7g20/7g119/eg49/eg15/efffffffefff",
  "ffffffefeg142/bg28/3ffffff77g33/3f7g252/bfffffbg20/7ff3g26/7ff7g20/7g11/eg49/eg15/73g1",
  "6/27g25/3g38/7ff7fff3f3g14/63ffff7f77ffffffff6ffffeg67/bg24/7fffffffff3g173/7ff7fffbg4",
  "9/7g190/eg51/7g48/77g147/"]

/-- Packed bitset 15 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask15 : Nat := sunMask% [
  "g108/cg17/7g31/ag16/7fffdg12/cffffdg30/bg53/dffdffdg16/cg11/cg25/bg22/7ff7fff7fbg15/1f",
  "bff7ff7fdg19/bfffdg114/2g18/bffffffbg39/effffeefefffffffffeg144/bg28/3fffff777g16/dfdf",
  "dg12/7f3g250/dfbfd7ffbg20/7ff3fdg21/7ff4ff7g13/dg18/8g25/cg15/effffdefag15/dbfffdg17/d",
  "g11/dffffffbg41/2ff7fff3b3g14/ebfbg14/6g49/dg22/bg21/dfffffdg151/9dffdg24/7ff7fffbg22/",
  "dfdg22/bfffdg114/eg11/bg32/dffeg26/dg25/eg24/7g47/e7g148/"]

/-- Packed bitset 16 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask16 : Nat := sunMask% [
  "g126/7ffff7f7fff7g30/7f7ffffffff7g31/77ff7ffbfff9fdffdbfbg11/dg17/bg17/bfffdffdg16/bg1",
  "4/ddfddfdg216/bfff7737ff3777ff7fffffffffbfbg38/bfff7fffffffbffff77ff7g11/b7g118/75ffff",
  "ff73fbfffffbfff7ff77g12/3f7ff751fbf7ffffffdf9ffdf9f9fdfffffffbffff773f77g22/773f7ff7g1",
  "4/5f3g13/bfffbf1ffff7ffffffdfdfffdg34/77f7ff7g121/dfdfd7ff3g20/7ff3g14/5ffffdddf5fdg17",
  "/dfffffffbfbffffffff9ffff53f7f77ffffff7bff7fffdg15/777f779bfffdffffffdf9ffddbfff5g29/5",
  "57dffdbfb37fffffff37fb3ffbffbff73f3g13/3ff3fff7f33g14/bfbfffffffffbbfffffff3g13/7f7fff",
  "bff9fd9dfbfdbfbbfffffffffddg18/bbf99ffbdffffffdfdffdfff9fdg25/bfdbdfffffffff17ff5f77g1",
  "0/bg21/7f37f75fbffffffff7ffffffffbg29/1fff7fdfffff77fffffff55ddfdfffffff51fbg19/dbffbd",
  "g26/bg16/bfdbd575dfdffbf7f755ffff1bf7ffffffffdbg15/bfbfff75ff7fffffffff9g21/773f7g15/d",
  "ffffffdfdf5777ffffff5g10/7g14/77777fdf77dg13/df7f5g13/7ff77g11/5f77df5g13/3fb777ffb7ff",
  "fbf77g19/3fb77g17/7g12/777f77g12/777ff7g108/"]

/-- Packed bitset 17 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask17 : Nat := sunMask% [
  "g126/7g41/7g42/77fffffbg23/dg35/bfffdg19/bg14/ddfdffdg216/bffff7g20/bfbg56/7g135/5g22/",
  "7g19/73fff7ffffffdf9ffdg18/773ff7g22/77g20/7f3g19/bg17/dg35/7ffff7g121/dfffdg47/dg23/d",
  "g18/bg17/7g29/bg11/df9ffdfffffdg29/757dffdbfff7fffffffbffbbfffffffff3g22/7f7g17/bg32/7",
  "f7g223/7ffffffffddffdffffffff5g74/dd75ffdg234/7fff7g26/7g36/7g15/777g111/"]

/-- Packed bitset 18 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask18 : Nat := sunMask% [
  "5ff4g10/19ff5f59ffcf44ff6f66ff6f7g11/89ff7f53ffcf89ff4f08ff4f44ffefa2ffcf00ff4f40ffff1",
  "g11/018g14/b199ff645ffff02cff656dfffcccfffcdeffb51dffa89fff2008ff644cff280aff2029ff640",
  "cff6g10/10f4bfffffff33f7bf19f59f44fcff60f79ff4f6df22f6ffffffffdffddf88ffbf00f49f44f4df",
  "d5f5df00f59f0cf6ff00fcbfffffff88f98ffffffff5ffdf19f59f4cfdef64f38f64f7df22f3eff4f9aff9",
  "f1df88f98f11f59f54f5cff0f1cf00f18f26ffef00ffafffffffccfcefffffff7575dfffffff6444ef6646",
  "cf7456dffffffff445efdddddfcccdcf6666ef4ff4efc4c4cf4f44cf4444cf4454efffffff040fafffffff",
  "333fbf3b7fbf444fef600f9f645fdffffffff88fafffffffcccfcf060f8g13/000f8f8ccfcf003faffffff",
  "f1f139g10/19f9f119fff55ffff539fff57df1f19dfff11bf5f5fdfbf9b9f1f119f7f55ff9fd19fbf33bf1",
  "f51ff1f11bffffffff8f88fffffff31f19f19f19f46f4ef70f28f64f6dffffffff4f5ef99f9dfccfddf00f",
  "08f44f4cf90f08f2ff2af04f0ff02f0affffffff232afffffff7777ff3fb3bf6666ef7333bf667eff2262f",
  "ff223af3b73ffaaabaf2222ef7666efa6a2ff2222af2673ff26f2bfffffff5f3fffffffff3f119f5f55df4",
  "fc4ef6f028f7f56df0f00cfff01ff5f5fdf8f89af0f008f4f57ff8fa08f0f00ff0f40cf1f5fbffffffffaa",
  "aafffffff3333ff3f33bf6666ef6766efeefeff2226eff2f3afffffffeeefef2f23af6fe6efafa2afaaaaa",
  "ffffbff2622bfffffff4f4fcfffffff333fdf9b9fdf464fff720fcfffffff034fcff60fff3f5fdf8a8fcf2",
  "2ffef464fcfffffff030fdfffffff028fffffffff10308g25/60228f6676ff1131dff0a1bf5971df88a98f",
  "40288f6666ef80a28f00309fffffff88afag19/3111ff1f119fffffff7557df7557dffffffff11fbf3951f",
  "f99999f119f9fffffff9f919f33bbbf3773ffd755ffffffff80f08fffffff31119f19159f666fef6222af6",
  "656df0000cff101af19f1df8c8f8f0000cf4445cf81c18f0f048f0540cf0008afffffff10f18fffffff313",
  "39f99bfdf76f7eff0a38f7477df1021eff0f1af197bdff9ad8fffffff546fcf90a18f1f6f8f1461cf902fa",
  "g116/888dffffffff999fff999dfffcceffffffffcdedff888cffaf9eff9d9dff8f9cff888cffccceff9f9",
  "fffffffffccacffffcefffffff444ccfffffff7555df5d77df5d55ff6446cfe476dff444cffcedef5d55df",
  "ccddcf6666efffffffc4c4cffccccfc44ccg13/e4c88ffffffff1519fd951bfc464efe0f28fe456dfd971d",
  "ff04fafff51dfcccdffffffffe666efc0c08fc0408fccc8cfc042afffffff"]

/-- Packed bitset 19 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask19 : Nat := sunMask% [
  "fff7g11/bfffffbg14/7g17/7ff3g14/7f7g15/7fffffff7g11/63g33/77g11/effffb73fffffffff7g12/",
  "effff2fffffffag17/effffffffbbfffffbffff66feffeffffff7g28/33ffff6ffeffffffff63ffff3g20/",
  "bg20/7g11/7ff7ff77f3fff7fbg15/bffff7ff7ffffffff7g11/7g121/eg21/e6eg22/eeg15/eg17/eeeff",
  "feg149/77f7g21/7f7ffbbfbffffffffbfffff77f7fffbffff3ffffffffbff3ff3g227/bfffffffffbfbff",
  "ff73ff7777g14/3777fffbg16/2fffff6ff6ffffffffabeffffffbff7f7g11/6g10/bg11/66fffffefffff",
  "ffffbffffff6efff3g11/23g16/23g10/7g14/3g26/efffff7ff7ff3ff3fffff3ff7ff7ffffffff6fffff6",
  "ff6ffffffff2g11/bg29/7f7g15/7ff7fffffffffbffff7b73fffffffffbg10/bfffff3bffff3ffbfffff7",
  "g11/eg20/efefffefefffffffffbffbffffebffbg11/ag11/bfffffafefffaffaffbg30/bg12/effff777f",
  "f3773fff2f7ff3b7bg16/6fffbfffff7fffff3ffbffbg121/eafffffffffbfbfffbfbffffeg18/bfffffff",
  "ffbfbg16/eefffbg13/ag32/7f77ff7f77g10/7ffff77fffffffff7f77fffffffff77g24/eg16/eg21/ef6",
  "g17/7fffff6fffff7g15/ef6fffefefffef6fffefffffff7fffffffff"]

/-- Packed bitset 20 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask20 : Nat := sunMask% [
  "g110/7g35/7g17/7g23/eg12/bg86/effeg14/bg53/7ff7g32/7ff7g20/7g389/bffbg14/7ff7g20/3ff3g",
  "227/bg16/73g20/3f77g20/7fffff6ff6ffffffffaffffffffbg16/7g51/7g11/7g17/6g11/7g14/7g32/7",
  "ff7ff7ff7ffffffff7ff7ffffffff6fffff7ff7ffffffff6g197/eg17/eg61/77ff3f77g10/7g17/6fffbf",
  "ffff7fffffbffbffbg245/7f7g17/7fffff7fffffffff7ff7g10/7g83/7g11/7g15/ef6fffefeg27/"]

/-- Packed bitset 21 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask21 : Nat := sunMask% [
  "g110/7g52/b73fffffffff7g12/effff6g94/effeg35/bg38/7ff3g21/bffff7ff7ffffffff7g11/7g185/",
  "eg17/eeeg201/7g11/3g252/bfbffff7bg20/7ff7g26/6ff6ffffffffafefffffffff7g13/7g51/bg11/63",
  "g16/2g11/7g14/3g38/7ff3g11/7ffffffff6fffff6ff7ffffffff6g41/7f7g15/7ff7g15/b7bg26/3g168",
  "/777ff3ff7fffffffffbg173/bg41/bg18/eeg50/7f7g35/77fffffffff77g111/ef6fffeg29/"]

/-- Packed bitset 22 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask22 : Nat := sunMask% [
  "g110/7g52/b7g10/7g12/effffefffffffeg86/effeg74/7ff7g21/bffff7ff7ffffffff7g11/7g204/eg1",
  "85/bfbg14/7ff7g17/bff7ff3g237/bfbffff7g21/7ff7g20/7fffff6ff6ffffffffeffffffffbff7f7g11",
  "/7g10/bg52/63g16/6g11/7g53/7ff7g11/7ffffffff6fffff6ff7ffffffff6g43/7g34/b73fffffffffbg",
  "25/bg159/777ff7ff7fffffffffb7g17/7g156/bg77/bg32/7f7g17/7g17/77fffffffff77g111/ef6fffe",
  "fefffef7fffeg17/"]

/-- Packed bitset 23 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask23 : Nat := sunMask% [
  "g110/73g33/77g16/b73fffffffff7g12/effff6g34/bg53/7fffff6ffeffffffff6g26/bg32/7ff7ff7ff",
  "3fff7g17/bffff7ff7g20/7g168/eg16/eg17/eeg179/7ffffbbfbg14/77g263/bffffff73g20/3ff7g26/",
  "6ff6ffffffffag72/effff3g11/63g16/ag26/7g32/7fffff3ff7fffff7ff7ff7ffffffffefffff7ff6fff",
  "fffff2g11/bg66/bfbg26/bg68/bg104/3ff3ffffffffbbg18/7g21/bg122/eg70/eeg50/7f77g32/7f77f",
  "ffffffff77g89/7g21/ef6fffefeg27/"]

/-- Packed bitset 24 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask24 : Nat := sunMask% [
  "g110/6g35/7g28/e6fefffffffffeaeffefbfffff3g15/eg11/bffff7g53/eefefffffffff2f7ff7g53/7f",
  "f7g27/bffff77f7fffffffffbg10/7g78/66ffffffeg22/77fffffffff7g35/7g214/77f7g26/66ffff66f",
  "6fffbfeafeffbffffffff7ff3g131/bff7g17/7fffff7g23/6fffefeff7ffffffef7ff3fffff3ff7g12/be",
  "g10/bfbffff7g21/7f77g20/6f6fefeffeefffeabfebfffffffbff7f77g10/7g10/bg28/77g10/7g11/73g",
  "16/7g11/7g156/7f7g15/b73fffffffff3g13/bbffbfbfffff3ffff77fffffffffag53/bg10/eeeg10/bfb",
  "ffeg61/77ffff77fffffffffb7g15/7f6feffffbef7f7fff7ff3g137/bg54/efffefeffffbg11/bg16/6g1",
  "5/7f7g17/77ffff77ffffffff7ff7g10/6fefffffffffeeeg26/6eg34/7f7ffff77g10/77g14/ef67efefe",
  "fefe677g11/7ffffffff"]

/-- Packed bitset 25 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask25 : Nat := sunMask% [
  "g110/6g77/eafffefffffff7g15/eg70/effeg104/7ff7g20/7g431/7ff3g226/eg12/bffff7g21/7f77g2",
  "0/7fffefeffeefffffffeffffffffbff7f77g10/7g51/7g11/77g16/7g11/7g176/3g23/bg11/3fffff7g7",
  "4/eg14/bffeg61/77ffff77g10/7g19/effffbff7f7ffffff7g137/bg77/bg16/eg15/7f7g17/7fffff7ff",
  "fffffff7ff7g10/7g147/"]

/-- Packed bitset 26 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask26 : Nat := sunMask% [
  "g110/eg77/eag170/7ff7g32/7ff7g20/7g410/7g23/3g226/eg12/bg26/7f77g20/7ffffffffeg17/bg16",
  "/7g51/7g11/7g17/7g11/7g293/eg14/bffeg61/77ffff77g10/7g17/6ffffffbff7f7ffffff3g196/efff",
  "fffbg11/bg16/eg15/7g19/7fffff77ffffffff7ff7g10/7g41/eg41/7g11/7g15/ef6fffefefffef7g21/"]

/-- Packed bitset 27 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask27 : Nat := sunMask% [
  "fff4g14/7ffbg14/eg13/9dfffffbffefcfffffffff6fc7ffefe6ffefdfff7fd9ffff9g11/c1g46/ddffff",
  "d3ffffcfffff93ffffd4ffff88g11/bg26/3g29/3ff7g11/dffefffff7ff4ff7ff5fffff5ff2fffff3ffff",
  "fbffcg11/9g14/7ff5g14/6ff7ff7ff3fffff9fffff9g11/dff7ff5fffff5ffffffff7fffff6g121/8ffff",
  "fffff7g23/7fdg11/9g11/dfff7fag15/7f9fffffffff7fbg129/3g38/7ffbg11/6fffff6ff4ffbff6ffeg",
  "11/2ff6g10/bg39/7fffffffbfffbfffffffefff6fafff7fefffafafff2fffff3fffff6g121/aag14/7fb3",
  "g20/7fb7g14/efffffefa3ff6fe6ffffffffefbffffffbg32/bf9g21/3fdfffff9fff3fffffffcfff7g17/",
  "2f9fffffffff2f9g11/b7g32/6ff7ff3fb7ffffb7ff7ff7ffefffffefefff7fe7ffafa7ffag11/afag21/b",
  "g25/dg11/dfffbffbffffdfffff9fffffffffbfbfffbfbfffbffbffffddg11/0g14/7f95g14/6fd6fffff3",
  "ffff91ff7ff1ffffcfff6fa2ff7fd5fffff1ff6f9fff7fd9ff6feg12/3ffffffffbfffffbg23/3fb3fffff",
  "dff3ffbg14/7fffffbfb1ff3fffff3ff9ffbfbg119/acg16/bg24/dfffffdfffffdg11/cffffecg23/cg10",
  "/ddffffffff7fffff7ff7g14/efffffffd5fffffdff7ff5ffefdfffefe7g16/dfffffddg16/c9g32/effff",
  "ffff5ffffdfffffd1ffefeg15/efc1ffffdfffffddffeff3ffffffff"]

/-- Packed bitset 28 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask28 : Nat := sunMask% [
  "fffeg17/bg14/eg13/9fffffffffefdfffffffffefdfffefffffefdg11/9g11/cg47/dg17/bbg11/bg38/b",
  "g29/bg41/ag11/bg229/cg47/dg11/dfffffeg17/dg201/eg11/eg241/aeg16/bbg22/bg23/abg16/bffff",
  "ffbg34/9g21/bfdfffff9g11/dg21/bg11/bf9g51/bg41/ag11/bg122/eg16/9g15/effeg10/9bg10/dfff",
  "ffeeffffdffffffbffef9ffffffbg32/bg25/bbg32/bffbffbffffffffbg124/eeg65/effffeg24/eg10/d",
  "g59/dfffffeg17/dg23/cg47/dfffffdfffefeg15/effbffffdg12/bffffffff"]

/-- Packed bitset 29 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask29 : Nat := sunMask% [
  "fff5g17/bg28/bg21/7g17/7ffdffffbg11/c1g46/ddg17/3g10/8g39/bg53/7ffcff7g11/6fffff7fffff",
  "fffcg11/bg17/7g14/7ff7ff7ff7fffffbg20/7ff7g20/7g121/cg33/7fdg27/7g29/7g191/7ffdg20/3g2",
  "29/ag15/7ff3g20/7fb7g23/7ff6fe6ffffffffefbg63/bfdfffff9g15/7g17/ag11/2f9g12/7g32/7ff7f",
  "f3ff7fffff7g20/7ff7ffffffffag11/ag23/bg55/9fffffffffbfbfffbfbg12/dg11/4g17/7g16/d7ffff",
  "f3ffffb9g16/baffffd5ffffffffefffffffddffefeg12/7g38/3fb3fffffdg26/bfbfffffffff7ffdffbg",
  "121/acg41/dg23/dffffecg23/cg26/7ff7g47/7g40/eg75/efeg15/eg11/"]

/-- Packed bitset 30 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask30 : Nat := sunMask% [
  "fff7g17/bg35/bg14/7g37/eg59/eg17/eag38/3g53/7g17/2fffff3g38/7g14/7ff7g32/7ff7g20/7g121",
  "/eg264/7ffbg20/7g20/bff7g226/eg18/bg20/7ff7g14/eg11/6ff7ffffffffeffffffffbg56/3g11/3g1",
  "1/7g17/3g11/3g14/7g32/7ff7ff3ff7fffff7ff7ff7g14/7ff7ffffffffag11/bg122/6g17/7g14/eff6f",
  "ffff3fffff7g23/7fffffbffeffffffffbg17/7g41/3ffffffff3g23/bffbff7fffff3ffbg124/eeg70/eg",
  "45/7fffff7ff7g23/7ffffffff7ff7g52/eg42/7g11/7ffefeg15/efeg18/7ffffffff"]

/-- Packed bitset 31 in the quad geo1r00pos x certificate. -/
noncomputable def certificateQuadGeo1R00PosXMask31 : Nat := sunMask% [
  "g21/bg28/9fffffffffefcfffffffffefcfffefffffeg13/bg11/cg47/dg11/dg57/bg29/bg41/ag26/bg3",
  "2/eg14/bg166/8g59/dg23/bg239/bg47/bg23/efffffffffag133/ag17/bbg22/bg24/bffefefffffffff",
  "efbg41/9g21/bfdfffff9g11/cg21/ag11/bf9g11/bg39/bfbfffffbfffffffffeg17/efffffag11/bfbg1",
  "20/ag16/9g15/effeg10/9bg10/cffffffeffffdg11/bg11/eg12/bg38/bfbbg32/bg139/ag71/eg24/eg1",
  "18/eg57/efeg15/eg29/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R00PosXMask0
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := (sunMask% ["g2160/"])
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := certificateQuadGeo1R00PosXMask1
private noncomputable def m6c0 : Nat := certificateQuadGeo1R00PosXMask2
private noncomputable def m7 : Nat := certificateQuadGeo1R00PosXMask3
private noncomputable def m8 : Nat := (sunMask% ["g2160/"])
private noncomputable def m9 : Nat := certificateQuadGeo1R00PosXMask4
private noncomputable def m10 : Nat := certificateQuadGeo1R00PosXMask5
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := certificateQuadGeo1R00PosXMask6
private noncomputable def m13 : Nat := certificateQuadGeo1R00PosXMask7
private noncomputable def m14 : Nat := certificateQuadGeo1R00PosXMask8
private noncomputable def m15 : Nat := certificateQuadGeo1R00PosXMask9
private noncomputable def m16 : Nat := certificateQuadGeo1R00PosXMask10
private noncomputable def m17 : Nat := certificateQuadGeo1R00PosXMask11
private noncomputable def m18 : Nat := certificateQuadGeo1R00PosXMask12
private noncomputable def m19 : Nat := certificateQuadGeo1R00PosXMask13
private noncomputable def m20 : Nat := certificateQuadGeo1R00PosXMask14
private noncomputable def m21 : Nat := certificateQuadGeo1R00PosXMask15
private noncomputable def m22 : Nat := certificateQuadGeo1R00PosXMask16
private noncomputable def m23 : Nat := (sunMask% ["g2160/"])
private noncomputable def m24 : Nat := certificateQuadGeo1R00PosXMask17
private noncomputable def m25 : Nat := (sunMask% ["g2160/"])
private noncomputable def m26 : Nat := (sunMask% ["g2160/"])
private noncomputable def m27 : Nat := certificateQuadGeo1R00PosXMask18
private noncomputable def m28 : Nat := (sunMask% ["g2160/"])
private noncomputable def m29 : Nat := certificateQuadGeo1R00PosXMask19
private noncomputable def m30 : Nat := certificateQuadGeo1R00PosXMask20
private noncomputable def m31 : Nat := certificateQuadGeo1R00PosXMask21
private noncomputable def m32 : Nat := certificateQuadGeo1R00PosXMask22
private noncomputable def m33 : Nat := certificateQuadGeo1R00PosXMask23
private noncomputable def m34 : Nat := certificateQuadGeo1R00PosXMask24
private noncomputable def m35 : Nat := (sunMask% ["g2160/"])
private noncomputable def m36 : Nat := certificateQuadGeo1R00PosXMask25
private noncomputable def m37 : Nat := (sunMask% ["g2160/"])
private noncomputable def m38 : Nat := certificateQuadGeo1R00PosXMask26
private noncomputable def m39 : Nat := certificateQuadGeo1R00PosXMask27
private noncomputable def m40 : Nat := certificateQuadGeo1R00PosXMask28
private noncomputable def m41 : Nat := certificateQuadGeo1R00PosXMask29
private noncomputable def m42 : Nat := certificateQuadGeo1R00PosXMask30
private noncomputable def m43 : Nat := certificateQuadGeo1R00PosXMask31
private noncomputable def m44 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [9, 28, 45, 50, 74, 84, 102, 116, 136, 153, 166, 181, 203, 215, 224, 248, 268, 276, 289, 308,
    325, 341, 353, 381, 390, 410, 424, 445, 460, 479, 481, 510, 512, 539, 551, 564, 591, 600, 618,
    627, 650, 657, 677, 702, 716, 732, 738, 752, 776, 785, 807, 827, 847, 856, 869, 893, 905, 913,
    928, 959, 974, 979, 995, 1017, 1036, 1042, 1065, 1074, 1097, 1111, 1121, 1136, 1167, 1169,
    1198, 1214, 1229, 1237, 1249, 1274, 1294, 1301, 1324, 1332, 1358, 1365, 1389, 1403, 1410,
    1430, 1445, 1463, 1483, 1501, 1512, 1524, 1542, 1565, 1571, 1587, 1613, 1616, 1642, 1651,
    1668, 1685, 1703, 1714, 1730, 1754, 1771, 1788, 1796, 1821, 1835, 1851, 1868, 1885, 1898,
    1904, 1924, 1951, 1955, 1977, 1996, 2005, 2020, 2046, 2059, 2077, 2089, 2102, 2112, 2142,
    2153, 2168, 2190, 2195, 2220, 2238, 2247, 2261, 2278, 2296, 2312, 2333, 2340, 2366, 2379,
    2388, 2412, 2418, 2445, 2460, 2467, 2482, 2497, 2519, 2542, 2553, 2566, 2587, 2594, 2616,
    2629, 2644, 2657, 2685, 2701, 2718, 2725, 2744, 2762, 2780, 2797, 2808, 2824, 2838, 2863,
    2874, 2881, 2897, 2917, 2937, 2950, 2968, 2976, 3006, 3023, 3031, 3055, 3059, 3079, 3090,
    3109, 3123, 3137, 3153, 3173, 3189, 3206, 3216, 3246, 3256, 3278, 3282, 3302, 3318, 3329,
    3351, 3360, 3377, 3396, 3420, 3431, 3453, 3463, 3478, 3502, 3507, 3533, 3536, 3555, 3571,
    3591, 3610, 3626, 3639, 3653, 3674, 3688, 3708, 3720, 3739, 3755, 3763, 3791, 3802, 3810,
    3836, 3849, 3858, 3876, 3896, 3918, 3930, 3945, 3961, 3975, 3997, 4004, 4018, 4032, 4057,
    4067, 4080, 4103, 4127, 4131, 4157, 4175, 4179, 4206, 4221, 4233, 4248, 4260, 4283, 4302,
    4314, 4323, 4339, 4365, 4372, 4389, 4411, 4425, 4445, 4449, 4473, 4489, 4499, 4517, 4531,
    4544, 4565, 4591, 4593, 4611, 4629, 4643, 4666, 4678, 4693, 4709, 4721, 4742, 4753, 4772,
    4785, 4802, 4817, 4847, 4849, 4879, 4884, 4911, 4912, 4938, 4946, 4973, 4977, 4993, 5021,
    5024, 5040, 5069, 5087, 5091, 5109, 5126, 5139, 5162, 5174, 5194, 5210, 5224, 5242, 5248,
    5279, 5286, 5303, 5317, 5336, 5347, 5362, 5379, 5405, 5413, 5426, 5445, 5469, 5484]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [5494]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5494]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [5494]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [5494]
private theorem eq5 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [5517, 5521, 5543, 5567, 54, 5577, 5595, 5615, 5626, 136, 5640, 5653, 5670, 215, 5695, 5703,
    5712, 5735, 5755, 5761, 5789, 5802, 5819, 979, 5832, 5850, 5866, 5877, 5888, 5909, 5920, 1294,
    5940, 5961, 5982, 5991, 6012, 6019, 6038, 6058, 6074, 974, 1587, 6086, 6103, 6124, 6143, 6152,
    6173, 6183, 6203, 6213, 6228, 6252, 6270, 6274, 6301, 6311, 6329, 6339, 6354, 6376, 1214,
    6394, 6408, 6418, 6441, 6453, 6465, 6489, 6510, 6512, 6538, 6548, 856, 6563, 6580, 6605, 6610,
    6629, 6648, 6660, 6680, 6690, 6712, 6730, 6740, 6756, 6770, 716, 6797, 6802, 1167, 6830, 6832,
    6854, 752, 6869, 6885, 6911, 559, 6916, 6933, 6944, 6969, 6985, 6998, 7018, 7025, 7052, 7067,
    7081, 7097, 7106, 7122, 7144, 7162, 7174, 7199, 7201, 7228, 7246, 7258, 7271, 7280, 7304,
    7315, 7331, 7346, 7364, 7384, 7400, 7423, 7439, 7446, 7465, 7474, 7492, 7518, 7532, 7547,
    7552, 7575, 7596, 7603, 7630, 7639, 7651, 7669, 2460, 7695, 7703, 7723, 7741, 7753, 7764,
    7786, 7806, 7810, 7824, 7842, 7867, 7872, 7896, 7909, 7924, 7942, 7964, 7976, 7996, 8005,
    8029, 8041, 8062, 8065, 8086, 8111, 8118, 8128, 8145, 8166, 2897, 8189, 8199, 8221, 3302,
    8225, 8253, 8260, 8277, 8290, 8306, 8323, 8350, 8364, 8383, 8396, 8406, 8416, 8432, 8461,
    8464, 8491, 8501, 8516, 8539, 8556, 8573, 8590, 8594, 8612, 8633, 8650, 8671, 8685, 8696,
    8704, 8728, 8740, 8765, 3248, 8775, 8785, 8809, 8818, 8840, 8860, 8872, 8886, 8897, 2950,
    8919, 8941, 8948, 8975, 8983, 9007, 9008, 9029, 9045, 9059, 9083, 9089, 9105, 9124, 9137,
    9153, 9172, 9184, 9204, 9231, 2093, 9240, 9260, 9275, 9294, 9298, 9325, 9330, 2220, 9350,
    9365, 9384, 9399, 9414, 9433, 2238, 9452, 9471, 9480, 9496, 9506, 9523, 9550, 9561, 9580,
    9596, 9603, 9631, 9635, 9650, 9665, 9687, 9708, 9724, 9733, 9747, 9768, 9787, 9793, 9817,
    9831, 9855, 9869, 9885, 9899, 9909, 9920, 9945, 9965, 9976, 9988, 10009, 10025, 10037, 10060,
    10065, 10088, 10096, 10117, 10137, 10150, 10172, 10178, 10207, 10212, 10227, 10244, 10271,
    10280, 10294, 10308, 10323, 10346, 3808, 10363, 10381, 10387, 10402, 10424, 10442, 10453,
    10475, 10481, 10511, 10517, 10542, 10547, 10567, 10591, 10596, 10608, 10629, 10644, 10662,
    10680, 10695, 10704, 10726, 10744, 10755, 10773, 10793, 10812, 10831, 10845, 10856, 10877,
    10880, 10904, 10925, 10935, 10948, 10966, 4565, 10977, 10999, 11020, 11037, 11046, 11057,
    11087, 11089, 11111, 11131, 11138, 11167, 11172, 11192, 11201, 11223, 11244, 11261, 11267,
    11283, 11301, 11316, 11332, 11348, 11374, 11382, 11406, 11412, 11424, 11448, 11470, 11476,
    11496, 11509, 11521, 11545, 11552, 11571, 11598, 11603, 11626, 11636, 11663, 11674, 11682,
    11698, 11717, 11732, 11750, 11767, 11787, 11802, 11815, 11829, 11850, 11862, 11884, 11902,
    11918, 11927, 11946, 11956, 11974, 11990, 12013, 12018, 12036, 12061, 12077, 12095, 12104,
    12114, 12133, 5303, 12157, 12173, 12189, 12199, 12208, 12227, 12241, 12265, 12274, 12293,
    12312]
private theorem eq6c0 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (2, -1, -1) (0, 1, 1) c6c0
  = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [12334, 12351, 5426, 12355, 12378, 12396, 12401, 5484, 12424, 12447, 12452, 12474, 12482, 12504,
    12521, 12541, 12552, 12563, 12576, 12597, 12615, 12627, 12641, 12663, 12685, 12701, 12719,
    12727, 12750, 12755, 12772, 12787, 12801, 12823, 12840, 12855, 12868, 12891, 12909, 12912,
    12930, 12945, 12965, 12980, 12993, 13012, 13025, 13052, 13057, 13082, 13092, 13112, 13123,
    13137, 13152, 13171, 13194, 13212, 13229, 13241, 13252, 13274, 13283, 13296, 13321, 13328,
    13349, 13373, 13386, 13397, 13419, 13431, 13441, 13462, 13482, 13488, 13511]
private theorem eq6c450 : m6c0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [13520, 13536, 13559, 13581, 13587, 13605, 13631, 353, 13642, 13648, 13670, 13694, 13704, 13726,
    13729, 13755, 13774, 13779, 13798, 13809, 13828, 13846, 13863, 13881, 84, 13891, 13905, 893,
    13921, 13949, 13967, 13980, 13996, 14005, 14016, 14047, 14059, 905, 14077, 14095, 14097, 807,
    14115, 14132, 14159, 14163, 14185, 14207, 14218, 14232, 14244, 847, 564, 14264, 14273, 14292,
    14310, 14324, 14344, 14356, 14380, 422, 14393, 14412, 14424, 14432, 14461, 14476, 14490,
    14509, 14514, 14536, 14547, 14562, 14579, 14595, 14620, 14634, 14654, 14669, 14686, 14690,
    1821, 14719, 14721, 14745, 14764, 14782, 14789, 14815, 14827, 14839, 14863, 14868, 14891,
    14902, 14920, 2246, 3023, 14941, 14955, 14964, 14981, 15003, 15012, 2388, 15026, 15055, 15057,
    15082, 15093, 15111, 15123, 15144, 15164, 15177, 15186, 15212, 15231, 15242, 15249, 15272,
    2059, 15294, 15297, 15319, 2199, 15335, 15348, 15366, 15381, 15407, 15423, 15429, 15443,
    15470, 15472, 15493, 15510, 15533, 1136, 15548, 15567, 15576, 15595, 15602, 1730, 15631,
    15646, 15650, 15672, 15686, 15711, 15712, 15733, 15752, 15762, 15785, 15795, 15814, 15838,
    15844, 15857, 15882, 15901, 15909, 15921, 15937, 15953, 2976, 15979, 15996, 16002, 16029,
    16042, 16054, 16076, 16090, 16104, 16116, 16135, 16151, 16170, 16184, 16197, 16219, 16227,
    16241, 16256, 16277, 16292, 16310, 16333, 4248, 16339, 16366, 16378, 16399, 16404, 16423,
    16444, 16460, 4785, 16479, 16485, 16500, 16520, 16536, 16557, 16561, 16591, 16602, 16608,
    16626, 16653, 16670, 16677, 16690, 16716, 16721, 16738, 16763, 16782, 16791, 16800, 16818,
    16840, 16856, 16867, 16887, 16904, 16918, 16943, 16944, 16969, 16987, 16999, 17009, 17036,
    17050, 17062]
private theorem eq7 : m6 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [5494]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [17079, 17102, 17118, 17135, 17148, 17161, 17180, 17193, 17211, 17231, 17240, 308, 17255, 17271,
    17290, 17309, 17320, 17332, 17355, 324, 17365, 17380, 17395, 17410, 17428, 17443, 17460,
    17479, 17499, 17516, 17529, 17538, 17557, 17568, 17596, 17605, 17630, 17639, 17656, 17667,
    17681, 17708, 17719, 17734, 17749, 17760, 17783, 17792, 17811, 17833, 17851, 17869, 17872,
    17899, 17913, 17934, 17941, 17956, 17969, 17987, 18006, 18018, 18035, 18049, 18077, 18094,
    18108, 18114, 18128, 18147, 18160, 18183, 18192, 18222, 18228, 18246, 18269, 18275, 18302,
    18313, 18330, 18337, 18353, 18368, 18399, 18404, 18422, 18436, 18454, 18466, 18484, 18508,
    18516, 18533, 18555, 18571, 18583, 18601, 18612, 18625, 18655, 18658]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [28, 17135, 18676, 17148, 17102, 17118, 18703, 18715, 18734, 17180, 17211, 17320, 308, 18738,
    18762, 17271, 18770, 18799, 17410, 18805, 17557, 17605, 17355, 18826, 17568, 18835, 17681,
    18859, 18871, 17538, 18880, 18911, 732, 18035, 18924, 17719, 17969, 1169, 18934, 18018, 18947,
    18971, 17792, 18977, 19004, 17667, 18147, 17872, 18222, 19022, 19030, 19048, 18049, 19061,
    19086, 19096, 17851, 18128, 19109, 18183, 19134, 18192, 19144, 3189, 18269, 19152, 19176,
    19189, 19209, 19221, 19235, 18436, 18450, 19249, 19264, 18466, 19294, 18555, 19300, 18583,
    18601, 18612, 19319, 19335, 19348]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -1, -3) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5494]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -3, -1) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [19362, 17135, 13536, 17138, 19387, 19407, 17079, 18687, 17180, 17161, 17193, 13605, 17255,
    19418, 17271, 13846, 17290, 13726, 13642, 19436, 17516, 19449, 19464, 17211, 13649, 14059,
    19477, 19497, 13774, 19513, 308, 19534, 17941, 324, 13813, 17443, 19544, 13970, 19557, 17365,
    19573, 17395, 19589, 17479, 19613, 19627, 19640, 19661, 19668, 17499, 18947, 19689, 19702,
    17355, 19712, 19736, 17568, 19759, 19770, 19783, 19793, 19822, 18859, 17529, 14155, 15510,
    15533, 19833, 19853, 19864, 17656, 14432, 19878, 14163, 14005, 19890, 17760, 14356, 19911,
    17783, 19922, 19937, 18018, 17557, 19964, 19971, 19986, 15026, 18094, 20008, 15646, 17851,
    18128, 15212, 20023, 20047, 3019, 20058, 20073, 18049, 20086, 18077, 20107, 15567, 20124,
    20135, 20157, 20164, 20189, 20198, 17811, 17833, 20221, 15186, 20235, 20252, 20260, 20280,
    18160, 20298, 20312, 20320, 18181, 20342, 20360, 20379, 20393, 17899, 2199, 15844, 20410,
    20423, 17681, 2246, 18330, 20437, 20454, 20466, 17934, 14931, 17969, 422, 20480, 20511, 20519,
    20535, 20545, 20561, 20576, 18108, 20604, 20613, 19109, 15686, 20632, 20649, 20666, 20685,
    20695, 20711, 20722, 20737, 2597, 20752, 20769, 20788, 20808, 20821, 20838, 15805, 20857,
    15838, 20873, 2191, 20891, 20900, 20919, 20939, 20952, 20974, 18313, 19152, 20983, 21004,
    21014, 18353, 21026, 21050, 21058, 21086, 21102, 21117, 21128, 16002, 16042, 21144, 21159,
    18422, 21181, 21184, 21205, 16227, 16241, 21228, 18436, 18454, 21245, 16423, 21261, 21265,
    21293, 21306, 21322, 21328, 21348, 21360, 21383, 21395, 5162, 21412, 18571, 16626, 18591,
    21430, 21440, 21469, 21486, 21492, 21511, 18658]
private theorem eq12 : m6 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (4, -3, -3) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [13581, 21527, 18703, 13559, 353, 13704, 21549, 21554, 17708, 13729, 17338, 17719, 14380, 14244,
    21579, 17596, 21589, 21609, 17380, 14016, 21628, 21636, 381, 905, 21655, 15055, 21674, 2976,
    21684, 14490, 14273, 17987, 21699, 2388, 21725, 21742, 21755, 18996, 15111, 21766, 15752,
    21779, 18275, 21793, 21822, 21831, 21855, 18404, 21870, 21875, 21889]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [2, 18714, 13581, 21527, 13559, 21908, 21554, 21549, 17338, 21929, 21946, 13704, 14380, 17719,
    21960, 21975, 21989, 22000, 22018, 22038, 22048, 22070, 21684, 22086, 22106, 22118, 22137,
    22159, 22167, 21725, 21742, 19077, 22188, 22196, 22210, 21831, 22237, 22253, 22263, 22277]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [17118, 18714, 13559, 18703, 22293, 21929, 21549, 22314, 17708, 13704, 14380, 21628, 22038,
    18006, 22327, 15055, 22349, 21674, 2976, 21684, 22159, 442, 21727, 22366, 19004, 17667, 15111,
    21766, 18283, 22373, 22397, 21793, 21831, 22237, 22263, 22415]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [2, 13581, 22419, 21527, 353, 13559, 21554, 21549, 17338, 21960, 21946, 86, 21975, 22447, 17596,
    21989, 22000, 13729, 22449, 22048, 15055, 22468, 21684, 22086, 21609, 14273, 17380, 22137,
    22486, 22167, 21699, 22510, 21755, 15752, 22519, 21822, 21870, 22253, 22534, 5413]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [19362, 17135, 13536, 17148, 18703, 13559, 17118, 17102, 13581, 17180, 13605, 13694, 17255,
    22553, 17410, 353, 17271, 17211, 18805, 13704, 84, 19449, 18770, 13881, 13846, 17516, 17365,
    308, 17708, 22564, 13729, 17309, 13774, 19573, 17355, 833, 21579, 17538, 22038, 19770, 18859,
    21628, 478, 21636, 18006, 22588, 14095, 22602, 17568, 22613, 19783, 13755, 14931, 18934,
    14380, 18880, 22624, 17557, 19864, 14356, 17667, 15111, 18128, 22647, 18018, 14509, 14005,
    18947, 22669, 22672, 15003, 22696, 22713, 17851, 17681, 17969, 15510, 14163, 22731, 18911,
    422, 20480, 22736, 18035, 19890, 18049, 22760, 1445, 14721, 19004, 22777, 19109, 18147, 15686,
    15186, 15212, 22791, 19134, 17872, 2191, 2199, 19853, 14393, 22810, 19911, 15026, 15055,
    22820, 20008, 20576, 22838, 22853, 20320, 2059, 15838, 18222, 2834, 22879, 22888, 15407,
    19030, 18337, 15493, 17934, 19689, 18094, 22911, 22912, 20164, 20545, 20561, 20198, 22934,
    15733, 20666, 22951, 22971, 22988, 23005, 23013, 20752, 1924, 23030, 23043, 23058, 20788,
    20023, 18183, 20857, 23084, 20342, 23089, 3189, 15366, 18269, 15381, 18283, 15857, 15901,
    18330, 22196, 23104, 19176, 23131, 21831, 3402, 3416, 21102, 16042, 18404, 19221, 16170,
    23142, 23162, 23168, 19235, 18436, 18450, 23195, 19264, 16520, 23213, 23219, 18555, 23237,
    16626, 19300, 18583, 18612, 23253, 16761, 23264, 23287, 23303, 23320, 23331, 23348, 21492,
    19319, 23374, 23383, 23398, 16887, 23414, 23427, 23452, 23460, 17036, 17050, 23479, 22415,
    18658]
private theorem eq17 : m6 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (4, -1, -3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [23490, 13520, 13587, 23508, 18734, 13891, 18738, 13980, 23529, 1169, 14424, 18799, 13726,
    17719, 18762, 14232, 14159, 18826, 23545, 13967, 23562, 23577, 14310, 14782, 15082, 19022,
    14059, 23598, 14955, 23600, 23617, 23633, 14412, 14432, 18108, 23659, 23671, 19144, 23680,
    19209, 16500, 16653, 18601, 23700, 18655, 16918, 19348]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [23490, 18687, 23508, 17193, 13891, 23529, 23717, 13970, 23730, 19497, 23757, 19407, 18714,
    19464, 23562, 17499, 18762, 13642, 14059, 13726, 17941, 17529, 23577, 23769, 23777, 17833,
    23793, 22314, 381, 19544, 14155, 23810, 17760, 19878, 21674, 17443, 19557, 17395, 23600,
    19793, 15567, 20157, 2497, 18108, 20312, 23824, 17899, 20974, 20454, 22373, 23844, 16500,
    23863, 23874, 23893, 16918, 23906]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [23490, 13520, 13587, 23508, 17193, 13631, 18738, 18714, 23757, 19407, 13891, 18762, 23529,
    19544, 19878, 18799, 23929, 17760, 23777, 23936, 23793, 22314, 19613, 23964, 14159, 17395,
    1120, 23562, 23969, 19822, 14115, 23577, 23995, 23600, 23633, 14412, 15567, 24001, 23671,
    24017, 19022, 24033, 24052, 24066, 23680, 24081, 24111, 23844, 16500, 16653, 23874, 19348]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [13520, 13587, 19407, 17079, 17193, 13642, 17290, 19464, 13970, 17479, 13891, 19544, 17499,
    13809, 17529, 14694, 13726, 14059, 17443, 19557, 17760, 18971, 20047, 17941, 19613, 19822,
    14155, 17395, 14344, 17833, 17899, 14232, 14273, 14959, 20073, 14412, 1136, 14432, 24116,
    18077, 19986, 15567, 15646, 20189, 18108, 14782, 15082, 15231, 15795, 15844, 18302, 20454,
    2976, 24138, 18353, 16227, 16241, 16256, 23844, 16500, 16557, 16653, 16721, 18655, 16918]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [24147, 17135, 13538, 13581, 21527, 17079, 17161, 17180, 17410, 13779, 17231, 13726, 166, 17290,
    21554, 17941, 24174, 17240, 13729, 17211, 13648, 353, 17332, 304, 13774, 13830, 13809, 13642,
    17956, 19497, 324, 19544, 13935, 17355, 17380, 24191, 21549, 19627, 14016, 24202, 24208,
    14059, 17479, 19759, 24239, 24246, 17499, 13970, 17460, 17568, 14356, 17656, 21589, 17428,
    17719, 19712, 17734, 17605, 21609, 17443, 14941, 17987, 17557, 24260, 17760, 17783, 14690,
    14490, 14273, 19736, 19640, 14185, 24285, 24303, 19971, 17833, 18128, 24318, 24323, 24351,
    14324, 24363, 14432, 18049, 22468, 15123, 20235, 13755, 17969, 22447, 14959, 24374, 20124,
    21755, 15055, 24389, 1821, 24404, 15646, 24427, 24444, 24450, 20221, 15144, 17869, 24465,
    15186, 20685, 24485, 18181, 24498, 15348, 21014, 3019, 19937, 23598, 24526, 18018, 24534,
    24559, 20535, 20545, 24575, 18108, 24590, 15231, 15242, 24597, 24611, 20298, 24630, 20752,
    2637, 24643, 24665, 24686, 15805, 15838, 24702, 17899, 17913, 20891, 15366, 24710, 20939,
    14868, 15909, 24732, 24745, 24756, 24774, 17681, 18337, 20454, 24791, 24805, 24824, 2310,
    24842, 17934, 16277, 18454, 16399, 24849, 16479, 24873, 5162, 24895, 24908, 18484, 16561,
    16602, 24914, 24935, 24945, 5338, 24962, 18571, 16677, 24983, 18583, 5413, 18612, 23259,
    24996, 25011, 25027, 25055, 25061, 16840, 18655, 25085, 16887, 25096, 16941, 16944, 16999,
    25111, 25124]
private theorem eq22 : m6 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (4, -3, -1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [5494]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [13559, 19387, 25146, 22419, 17138, 19362, 17271, 25156, 17255, 25174, 22086, 19513, 25184,
    13846, 19573, 17365, 19407, 19689, 19464, 19793, 25215, 19922, 21975, 25227, 19589, 25232,
    25261, 20135, 20010, 15650, 20320, 17516, 19449, 19477, 422, 22000, 14005, 22486, 25268,
    19878, 22510, 25295, 25304, 25322, 15212, 20709, 25332, 20821, 25357, 15472, 20983, 21684,
    25371, 16626, 21492, 16856, 16867, 25387]
private theorem eq24 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [5494]
private theorem eq25 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [5494]
private theorem eq26 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [28, 17102, 13559, 17148, 25407, 25416, 84, 13881, 5618, 18805, 116, 25427, 25440, 25467, 13631,
    13891, 25485, 13846, 25495, 13694, 308, 5761, 25515, 5789, 13704, 25533, 25548, 18738, 25556,
    25580, 17719, 25590, 25603, 6074, 6301, 25617, 25641, 460, 25650, 25676, 25689, 6797, 18035,
    25696, 25717, 18911, 25731, 25746, 25772, 422, 25788, 25793, 14097, 25808, 6441, 732, 25833,
    6058, 13967, 14955, 25842, 18006, 25865, 25877, 14931, 25895, 1169, 847, 14356, 14115, 18871,
    893, 25910, 15510, 14380, 25934, 25941, 618, 25963, 18826, 1571, 25983, 25984, 5961, 26014,
    26031, 26047, 26062, 959, 752, 1190, 26076, 1307, 19783, 23598, 5909, 26083, 1324, 26099,
    26118, 26129, 2379, 7596, 22911, 26156, 26175, 26179, 26207, 26219, 26227, 26253, 15003,
    26271, 9007, 15055, 26276, 26295, 8277, 1463, 26317, 26333, 26350, 1835, 26360, 26371, 26396,
    26400, 26424, 7766, 26443, 26450, 23659, 26467, 15711, 26489, 19134, 8590, 2153, 2834, 14839,
    14863, 26510, 26525, 8967, 7162, 26542, 15595, 26545, 26568, 26577, 2450, 7346, 26606, 14721,
    26615, 2497, 26633, 26640, 26656, 15111, 19109, 26681, 7867, 7896, 26697, 26717, 26731, 9231,
    26739, 2059, 26766, 17872, 26779, 26797, 26809, 15838, 2808, 3167, 26829, 9298, 26836, 8728,
    3189, 26862, 26870, 26892, 15366, 9346, 18275, 8789, 15857, 26896, 26923, 14889, 26934, 26944,
    2917, 2238, 26966, 26976, 3023, 19086, 26996, 27017, 27030, 27053, 27065, 14789, 23671, 27074,
    27090, 27115, 27131, 2566, 27141, 27165, 8539, 27179, 2685, 20857, 27188, 15294, 27206, 27224,
    8718, 2874, 27241, 2881, 27256, 27278, 8860, 27281, 27297, 15472, 27325, 19176, 27336, 27357,
    8227, 27367, 9105, 27382, 27406, 27419, 27429, 27440, 27461, 23043, 27476, 27489, 8145, 15470,
    27511, 27528, 3302, 27545, 27565, 27576, 27591, 27604, 27619, 3329, 21831, 27639, 27658, 9877,
    27676, 27684, 27708, 9965, 27717, 27730, 27759, 27773, 10065, 27779, 27792, 27819, 27829,
    27842, 3608, 27865, 27883, 16054, 10150, 19209, 16066, 27892, 16104, 27909, 27930, 27946,
    27962, 27978, 27999, 28013, 10442, 28027, 28044, 28059, 28077, 28094, 28101, 28114, 28137,
    28145, 28161, 4018, 28183, 28194, 28210, 28225, 28255, 28256, 4157, 16292, 10726, 28278,
    28289, 28306, 28335, 28343, 28353, 4323, 28371, 23195, 28390, 28414, 28420, 4567, 28444,
    10991, 28463, 4611, 28464, 28490, 28508, 28523, 28536, 28548, 28564, 28590, 28601, 19249,
    28622, 28633, 28652, 28670, 28680, 28695, 4810, 4825, 28712, 28735, 28737, 28761, 11829,
    28772, 28792, 28805, 28826, 11902, 28847, 5087, 28859, 28876, 16520, 16536, 16557, 28883,
    5194, 28896, 28923, 28932, 16602, 5242, 28952, 28962, 12157, 28985, 29006, 23219, 29013,
    29024, 29045, 29063, 16626, 16653, 29085, 12265, 29100, 29107, 29124, 29145, 29161, 29170,
    29193, 29212, 29225, 29235, 29260, 29273, 12823, 16800, 29289, 19319, 29307, 29318, 29339,
    29359, 29371, 16818, 29382, 29400, 29417, 29432, 23374, 29447, 12980, 13012, 29469, 29472,
    29493, 29519, 29531, 29540, 16943, 29552, 13373, 29568, 16969, 29596, 29601, 29630, 29638,
    29649, 29671, 29694, 17062]
private theorem eq27 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private noncomputable def c28 : List Nat := [5494]
private theorem eq28 : m27 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (4, 3, -1) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [23490, 13520, 18703, 5567, 23508, 13536, 17118, 54, 29703, 29714, 17271, 23793, 18770, 13755,
    18799, 5712, 215, 29732, 29756, 29774, 23757, 29777, 18734, 5642, 23964, 13798, 29803, 29809,
    29831, 224, 18762, 29849, 5653, 6270, 6376, 17410, 14159, 29858, 6408, 22588, 17605, 6173,
    19878, 29879, 6730, 22647, 14163, 23633, 22669, 7228, 979, 29900, 23545, 17538, 974, 23562,
    23577, 22038, 18880, 18147, 29916, 18859, 5817, 29923, 17735, 23617, 29937, 14562, 7018,
    18094, 7258, 29953, 20008, 20198, 7465, 29968, 29990, 30007, 15672, 30026, 30040, 18222,
    30057, 2191, 2199, 30075, 8809, 30083, 2897, 9603, 18337, 8941, 30101, 13949, 30117, 14509,
    22760, 30129, 30159, 17792, 30163, 20164, 30191, 20561, 19004, 15186, 14815, 30193, 30220,
    30231, 30252, 8029, 19144, 30263, 30279, 30289, 30317, 22879, 30322, 8118, 30346, 14476,
    30353, 15901, 15407, 30373, 19030, 30387, 30401, 30416, 30443, 24052, 23131, 30459, 8199,
    10060, 30469, 30494, 30498, 30521, 30538, 16170, 30555, 11956, 16491, 23213, 18466, 18555,
    23237, 30573, 30587, 30603, 12396, 12787, 30614, 12993, 30634, 30643, 30656, 13082, 13229,
    30676, 30689, 17009, 17036]
private theorem eq29 : m27 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (4, 1, -3) (0, 1, 1) c29 =
  m29 := by decide +kernel
private noncomputable def c30 : List Nat :=
  [45, 18715, 25147, 30706, 17135, 30733, 6802, 5521, 14412, 22731, 30747, 30753, 6143, 30772,
    23777, 30784, 14232, 30800, 30828, 30847, 677, 2725, 30856, 17681, 30873, 13905, 869, 1167,
    30880, 30896, 14424, 24001, 30921, 18977, 30942, 30949, 30960, 2102, 3173, 3763, 3808, 10363,
    19221, 30984, 30995, 31009]
private theorem eq30 : m29 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, 3, -5) (0, 1, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [18714, 17180, 30706, 19362, 17135, 5753, 22731, 31024, 14412, 5521, 22553, 17309, 22564, 856,
    17568, 6143, 31044, 23777, 23969, 5703, 31068, 1120, 23929, 30828, 20480, 23936, 30856, 136,
    6740, 31082, 18934, 5940, 18018, 22613, 6998, 24001, 30921, 31098, 30960, 31112, 31131, 31138,
    17681, 30873, 31157, 31183, 3763, 19221, 31192, 12208, 18612, 23253, 31201, 31225, 23414,
    17050]
private theorem eq31 : m29 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, 1, -7) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [31241, 18715, 30706, 17135, 19362, 19459, 5753, 22731, 31024, 5521, 31253, 22564, 31272, 30753,
    17568, 31282, 31296, 23969, 30772, 30747, 677, 1120, 23929, 23936, 2725, 136, 31312, 31068,
    31343, 31082, 31357, 30847, 30896, 31363, 31390, 18977, 17826, 31098, 30960, 31138, 17681,
    19221, 31392, 31409, 31436, 31455]
private theorem eq32 : m29 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, 3, -7) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [18715, 17180, 17135, 13726, 17320, 5753, 31457, 6802, 22731, 14412, 5521, 22553, 17309, 22564,
    856, 14310, 17568, 6143, 30747, 6969, 7492, 136, 5703, 14424, 6998, 14782, 7474, 13905, 14232,
    6740, 1167, 31082, 18934, 5940, 7271, 30921, 18977, 15082, 18128, 30960, 8612, 8065, 31131,
    3248, 3763, 3808, 19221, 12208, 19300, 30995, 18612, 23452, 17050, 31481]
private theorem eq33 : m29 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, 1, -5) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [23490, 5521, 18703, 31489, 31241, 18715, 30706, 17118, 23508, 30733, 17271, 54, 17135, 23793,
    18799, 29701, 18770, 23757, 31516, 17410, 23730, 19459, 23964, 31253, 18734, 31533, 31539,
    31554, 31272, 31578, 31585, 513, 5653, 31068, 31615, 31623, 31641, 31662, 29858, 6394, 30747,
    13798, 31665, 17605, 6376, 29809, 31683, 31701, 30753, 19878, 31720, 19048, 14562, 18762,
    31738, 869, 14159, 29900, 30800, 17538, 23577, 17735, 31757, 29937, 31772, 30942, 7095, 31789,
    31043, 31795, 22038, 14509, 31809, 31833, 23617, 23633, 31849, 30163, 18977, 31856, 17826,
    31876, 29968, 2077, 31138, 31896, 17681, 31912, 30101, 31934, 1253, 30880, 31945, 738, 31959,
    31970, 31998, 32008, 20008, 32030, 32045, 32060, 9496, 32073, 32093, 19004, 7071, 32097,
    23013, 32118, 32138, 30193, 30960, 32157, 32172, 19144, 30279, 2191, 30317, 9325, 3173, 30346,
    32186, 32194, 8809, 30083, 14897, 19030, 30387, 32211, 32232, 30873, 32252, 30416, 24052,
    32258, 32283, 30469, 32301, 32316, 4977, 30984, 32324, 32350, 32366, 31409, 32376, 23213,
    12199, 18555, 31455, 30634, 32395, 30656, 32406, 32416, 32446, 32453, 17036, 23479]
private theorem eq34 : m27 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (4, 3, -3) (0, 1, 1) c34 =
  m34 := by decide +kernel
private noncomputable def c35 : List Nat := [5494]
private theorem eq35 : m34 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, 7, -5) (0, 1, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [5536, 32469, 5567, 5642, 13536, 32492, 215, 6408, 30772, 979, 17395, 32509, 32520, 29849, 5817,
    1120, 30847, 22669, 7465, 18147, 32535, 21579, 23929, 18880, 22588, 31357, 19853, 23969,
    31363, 15186, 8029, 30289, 22879, 32556, 19221, 31392, 32574, 30614, 31436, 12993, 32577,
    30689, 17009]
private theorem eq36 : m34 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, 5, -7) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [5494]
private theorem eq37 : m34 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, 7, -7) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [45, 13520, 5567, 25147, 29777, 13536, 5642, 32592, 6408, 32615, 215, 14232, 979, 32627, 5817,
    32655, 30847, 18077, 974, 18147, 15186, 32664, 8029, 9259, 23131, 12993, 17009]
private theorem eq38 : m34 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, 5, -5) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [45, 13520, 18676, 32680, 5559, 5521, 50, 18715, 13536, 215, 325, 30733, 13905, 18799, 18734,
    5695, 13726, 30747, 6802, 14310, 716, 14232, 1074, 32703, 14005, 6143, 14412, 979, 1136, 5817,
    14016, 6173, 14424, 5670, 1294, 410, 31808, 30896, 677, 657, 29881, 136, 14159, 974, 14163,
    15533, 15548, 928, 14815, 3137, 32719, 32731, 1167, 5832, 5866, 5920, 1111, 14509, 29951,
    14562, 18077, 15012, 7258, 14654, 19061, 7635, 32736, 7671, 1771, 14719, 32767, 20198, 29968,
    32778, 7492, 8029, 32784, 19144, 2102, 2195, 9325, 3248, 9603, 30459, 32810, 14244, 6830,
    5877, 24526, 14579, 32818, 32843, 14634, 7651, 32862, 7304, 7695, 32871, 32891, 9496, 18977,
    32900, 15082, 32920, 7474, 32930, 32951, 15686, 15164, 8062, 9294, 18236, 32968, 8111, 3173,
    32180, 32194, 2261, 32988, 8199, 32995, 9976, 3571, 16042, 3626, 33010, 3763, 3808, 10363,
    16170, 16184, 33038, 4206, 10744, 4221, 4248, 4260, 33050, 33060, 33083, 10935, 4499, 4544,
    33096, 11020, 33106, 11927, 5040, 11956, 16485, 33135, 33148, 33152, 12061, 12077, 16608,
    33171, 30995, 16716, 16999, 17036, 17050, 33187, 13419, 33204]
private theorem eq39 : m27 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (4, 1, -1) (0, 1, 1) c39 =
  m39 := by decide +kernel
private noncomputable def c40 : List Nat :=
  [9, 25158, 18703, 25147, 102, 268, 29831, 479, 591, 18762, 33216, 29809, 539, 33246, 32627,
    31539, 166, 33261, 1229, 856, 390, 510, 702, 23633, 32030, 2190, 31912, 33277, 33287, 29858,
    31720, 5850, 1036, 30800, 1121, 23577, 22624, 22760, 33297, 17792, 18924, 1851, 32664, 32252,
    33324, 2976, 3639, 33343, 33352, 33375, 33383, 12396]
private theorem eq40 : m39 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, 3, -1) (0, 1, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [5517, 18703, 13755, 17118, 5615, 29831, 33400, 13774, 18770, 33411, 5642, 29756, 17355, 18762,
    6648, 33434, 17271, 29777, 29858, 6408, 33216, 17538, 6213, 6998, 6740, 6270, 6730, 7364,
    8065, 22879, 17211, 5653, 30101, 13980, 5850, 5902, 23577, 22760, 7174, 33452, 17792, 18924,
    14782, 19004, 7465, 18147, 30220, 30279, 30289, 2191, 8118, 2897, 10831, 33459, 33481, 16500,
    33497, 18466, 19294, 30587, 12396, 12801, 12868, 17009, 23479, 33513]
private theorem eq41 : m39 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, 1, -3) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [23490, 23508, 18703, 23793, 23757, 29756, 17410, 33421, 25147, 591, 5642, 6408, 19878, 33216,
    32615, 31516, 30800, 17538, 539, 31457, 31539, 29831, 33277, 6270, 23633, 30942, 30231, 2725,
    32252, 5653, 1229, 30101, 29858, 33522, 29900, 23577, 22760, 30159, 17792, 32664, 30220,
    30960, 30856, 30317, 2897, 30401, 33324, 24052, 33547, 33343, 33352, 33361, 12396, 33554,
    17009, 23479, 33513]
private theorem eq42 : m39 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, 3, -3) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [9, 25158, 25147, 5517, 13809, 268, 5615, 5642, 13755, 479, 6213, 33216, 13774, 33400, 539,
    31516, 13779, 33261, 1229, 14132, 13980, 33568, 390, 6270, 6610, 23633, 8065, 856, 6740, 995,
    827, 1036, 30800, 33597, 22118, 2342, 7174, 1651, 15576, 7280, 32030, 33606, 2190, 2897,
    33324, 3533, 3639, 33352, 33375, 33628, 12351, 33634, 12396]
private theorem eq43 : m39 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (8, 1, -1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [5494]
private theorem eq44 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (2, -1, 1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (0,1,3) (4,3,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (0,1,3) (4,1,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (0,1,3) (4,3,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (0,1,3) (4,1,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done1 : Certified 17 19 dirs17 dirs19 (0,1,3) (2,1,1) (0,1,1) R00.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-1,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-3,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-1,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-3,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (0,1,3) (4,-1,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-5,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-7,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-5,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-7,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (0,1,3) (4,-3,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-1,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-3,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-1,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-3,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (0,1,3) (4,-1,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-5,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-7,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-5,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,-7,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 19 dirs17 dirs19 (0,1,3) (4,-3,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 17 19 dirs17 dirs19 (0,1,3) (2,-1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done28 : Certified 17 19 dirs17 dirs19 (0,1,3) (4,3,-1) (0,1,1) R00.union m27 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done30 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,3,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,1,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,3,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,1,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq33
    sp33
private theorem done29 : Certified 17 19 dirs17 dirs19 (0,1,3) (4,1,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,7,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,5,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,7,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,5,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done34 : Certified 17 19 dirs17 dirs19 (0,1,3) (4,3,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done40 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,3,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,1,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,3,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 19 dirs17 dirs19 (0,1,3) (8,1,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done39 : Certified 17 19 dirs17 dirs19 (0,1,3) (4,1,-1) (0,1,1) R00.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq39 done40 done41
    done42 done43
private theorem done27 : Certified 17 19 dirs17 dirs19 (0,1,3) (2,1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done34 done39
private theorem done44 : Certified 17 19 dirs17 dirs19 (0,1,3) (2,-1,1) (0,1,1) R00.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done0 : Certified 17 19 dirs17 dirs19 (0,1,3) (1,0,0) (0,1,1) R00.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done44

theorem complete : Certified 17 19 dirs17 dirs19 (0,1,3) (1,0,0) (0,1,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo1.R00.PosX

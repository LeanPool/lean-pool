/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R09Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R09.NegZ
/-- Packed bitset 0 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask0 : Nat := sunMask% [
  "89898fffffff8289ffffffffd5575fff010fffffffff9d5f91599fb33fff889f8f81810f84014fffffffff",
  "490fd2410f80110ff88f8fffffff444c4g13/91131fffffff888f8f1fff1ff19f9f111f1f988a8f23a22f1",
  "ff1ffffffff0ff00f40400ffffffff0800f88f88ffcfceffafaaffffffffdffdffff88f8ffaaffff99f99f",
  "99f99ffdf9ff8cf89f88fccfcffffffff9ff98feafaaf8af89ffdfccf40121f66667g13/91139fff2f9ff8",
  "ca9f9f1b1f999bbf111f1f8a8a9f11821f04221fffffff2f623fffffff80225ff0831f062f0fceffdf068f",
  "4fffffffb73f3fff0f4f2e0f0f1f1fff17ff9f171f1f8f8fff1f9f1f662fffffffff4f4f8feecf8f874f0f",
  "f68f0f51117f4f44ef008a6fffffff9f137fffff6f00486f1f19ff9999ff111f7fffffff41807f04006fff",
  "ffff0f616fc8c8ef800f6ff0816f00004fffffff8188ffffffffd11f5fff0f4f00005f1f195f5511ff111f",
  "5f8c88cf23a26f8e8acfffffff3f626fc0404f84004ff1915f9080ff55fd5g13/91931fff800f22a22f1fb",
  "d1f1193df33bf3f9ff88f01801f26a2ffffffff0fc88f44c44ffffffff4900f880f3fcc5c6f8f8d2ffffff",
  "f9f173fff446fc8862fffffff999dbfb91f7f888ceffdc46fac0fefffffff8f4f2fec462f88042ff8842f7",
  "7333ffffffff7bb3fffffffff333fffaaaff6222f7f3b3f7737bfffbfbffeaeaf6fe22f66222fffffff7f7",
  "b3feeeeafe6222ffea32ff1081f54fc5f44ed5fffffffbb1b1fff4a1fffffff1f195ff1199f111f5fc8889",
  "f01a8g14/2fea3f40489f85081ff08cffffffff45ff4f22ff2g17/0ff0ff0f1fff1f55ffdf33ff3f88ff8f",
  "21ff0f15ff1fffffff4fff0fe2fffff0ff0ff8ff8ff242fff446ffc48affffffffd1f3ffff02ff42f2ff5f",
  "1fff5913ff519ffffcfaff43ffffc407ffffffff5f42ffff42ffe002ffffffffa2f22fcc444f00c84fffff",
  "fff3f33fff602f00cf8f1f591f11519f115f1f8fc8cf03c08f04c00fffffff0f400g14/0c20f03084fffff",
  "ff44cd4fffffff91131fff008f11f31f1f195f1f119f999f9fc8888ff1800f8c888g13/4f400fc0004ff19",
  "15f1f511f5f555f1fd91fffffff9f531fff71ffff511f5f591f1f51df1fff1f9ff99fffdfff1f511ffffff",
  "f1f511f5f719fbf733ffff11ff00cff4444ff11bdffffffff93f7ffff04ff000cff9f9dff1f15ff111fff9",
  "89cff1184g20/404fff9f44fff0c4ff48440ff5555fffc80g15/400f10cfff1f7d1f53f19f935f1f8fc8ef",
  "07cf0g13/1f441f44400f82500ff0f0g110/454fcfcccfcf44ef4ffffffff55f5fff4fcfcccfcfdfdfdf55",
  "5fdf555f5fcccfcf65cf4f444fffffffff4f4f4f445f5fe67fefffcf5f"]

/-- Packed bitset 1 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask1 : Nat := sunMask% [
  "89898fffffff8289ffffffffd5575fff010fffffffff1d5f91519fb33fff889f8f81810f84014fffffffff",
  "410fd2410f80110ff88f8fffffff44444g13/91131fffffff888f8f1fff1ff11f9f111f1f988a8f23a22f1",
  "ff1ffffffff0ff00f40400ffffffff0800f88f88ffcfceffafaaffffffffdffdffff88f8ffaaffff99f99f",
  "99f99ffdf9ff8cf89f88fccfcffffffff9ff98feafaaf8af89ffdfccf40121f66667g13/91139fff2f9ff8",
  "ca9f1f1b1f999bbf111f1f8a8a9f11821f04221fffffff2f623fffffff80225ff0831f062f0fceffdf068f",
  "4fffffffb73f3fff0f4f260f0f1f1fff17ff9f171f1f8f8fff1f9f1f662fffffffff4f4f8feecf8f874f0f",
  "f68f0f51117f4f446f008a6fffffff9f137fffff6f00406f1f19ff9999ff111f7fffffff41807f04006fff",
  "ffff0f616fc8c8ef800f6ff0816f00004fffffff0188ffffffffd11f5fff0f4f00005f1f195f5511ff111f",
  "5f8c88cf23a26f8e8acfffffff3f626f40404f84004ff1915f1080ff55f55g13/91931fff800f22a22f1fb",
  "d1f1193df33bf3f9ff88f01801f26a2ffffffff0fc08f44c44ffffffff4900f880f3fcc546f8f8d2ffffff",
  "f9f173fff446fc8062fffffff999dbfb91f7f888ceffdc46fac0fefffffff8f4f2fec462f88042ff8842f7",
  "7333ffffffff7bb3fffffffff333fffaaaff6222f7f3b3f7737bfffbfbffeaeaf67e22f66222fffffff7f7",
  "33feeeeafe6222ff6a32ff1081f54fc5f44ed5fffffffb31b1fff4a1fffffff1f195ff1199f111f5fc8889",
  "f01a8g14/2f6a3f40489f85081ff08cffffffff45ff4f22ff2g17/0ff0ff0f1fff1f55ffdf33ff3f88ff8f",
  "21ff0f15ff1fffffff4fff0f62fffff0ff0ff8ff8ff242fff446ff448affffffffd1f3ffff02ff42f2ff5f",
  "1fff5113ff511ffffcfaff43ffff4407ffffffff5f42ffff42ffe002ffffffff22f22f44444f00c84fffff",
  "fff3733fff602f004f8f1f591f11519f115f1f8fc8cf03c08f04400fffffff0f400g14/0c20f03004fffff",
  "ff44cd4fffffff91131fff008f11f31f1f195f1f119f999f9fc8888ff1800f8c888g13/4f400fc0004ff19",
  "15f1f511f5f555f1fd91fffffff9f531fff71ffff511f5f591f1f51df1fff1f9ff99fffdfff1f511ffffff",
  "f1f511f5f719fbf733ffff11ff004ff4444ff11bdffffffff93f7ffff04ff0004ff9f9dff1f15ff111fff9",
  "89cff1184g20/404fff9f44fff0c4ff40440ff5555fffc80g15/400f104fff1f7d1f53f19f135f1f8fc8ef",
  "07cf0g13/1f441f44400f82500ff0f0g110/454f4fcccfcf44ef4ffffffff55f5fff4fcfcccfcfdfdfdf55",
  "5fdf555f5fcccfcf65cf4f444fffffffff4f4f4f445f5fe67fefffcf5f"]

/-- Packed bitset 2 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask2 : Nat := sunMask% [
  "ebbg22/77g22/bg10/eabffff3ffffeg15/efff6fffeag35/33g11/afff3ffffff3bfffffffffbbaffff3a",
  "g23/eg10/3bfffafffeg28/bfffffaeffffbg14/bffeeffbffffeg15/effffffffafaffffffffeg37/eaff",
  "fffbffbg11/effeffbfffffag25/aeffffffffbeafeg20/7g11/effeg25/3fffff7g13/6fefffffffffeg2",
  "1/efeg23/6eef7g23/7fffff6fffeg16/eg12/efffag35/22ff3ffbff7f3fffffffffafefffafafffag13/",
  "efffff76ffffafffffbfffbeag21/bffffffffbfffebaefbfffffbbbfffffffffbfffefabffffeg11/efef",
  "fffeeefffffffffebfeg151/7ffbg15/eafef6fffffefffefffffffff7ffffeeeffefaag10/bg23/bg15/b",
  "g77/eg24/effefffffff77g10/aaffffbg43/eg36/6ff7g23/efffffeg13/6g22/affefffffffffeg22/7e",
  "feffffbfff3g17/bg40/efffefffffffffeg46/befeffbffffefffeg19/efeffffbg113/beg22/3g11/72f",
  "ffbfffff3f3fffffffffbfbffff7eg23/efffffeefff7fffffbg47/3g10/bg25/7g16/3g220/"]

/-- Packed bitset 3 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask3 : Nat := sunMask% [
  "fbbg22/77g34/bbffff3g65/7bg15/7ffffff7bg16/7g40/eg38/afffffbg14/bffffffbffffeg26/affff",
  "ffffeg37/eeg32/eg25/eeg74/3fffff7g13/6fefffffffffeg47/7fff7g23/7fffff6g33/efffbg35/22f",
  "f3ffbff7f3fffffffffafffffafffffag13/eg11/afffffbg261/7ffbg16/bfefffffffeg25/eag10/bg23",
  "/bg15/bg105/efffffff77g10/eag48/eg36/eff7g29/eg13/6g22/ag36/effffffbfff3g17/bg40/efffe",
  "g67/eg30/bg137/3g12/2g11/3fffffffffbffffff7eg29/eefff7fffffbg47/bg10/bg25/7g16/3g220/"]

/-- Packed bitset 4 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask4 : Nat := sunMask% [
  "fbbg22/77g34/bfffff7g24/7ffffbg52/7fffffffbg16/7g40/eg38/afffffbg14/bg11/eg26/afffffff",
  "feg71/ag25/ag81/7g25/eg47/7fff7g29/6g73/66ff7fffff7f7g41/7fffffeg267/7ffbg26/eg25/aag1",
  "0/bg23/bg129/77g10/aeg48/eg36/eff7g29/eg13/6g22/bg47/7g58/eg71/eg30/bg137/3g12/2g11/3f",
  "ffffffffbffffff7eg29/eefff7fffffbg47/3g10/bg25/7g16/bg220/"]

/-- Packed bitset 5 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask5 : Nat := sunMask% [
  "fbbg22/77g34/bbffff3g29/bg35/33g11/ag10/3bg10/baffff3ag34/3bfffeg32/bfffffafffffbg14/b",
  "ffefffbg31/affffffffeg37/eeg58/eeffffffffbeag69/7g13/6g11/eg119/bg35/22ffbffbffff3ffff",
  "fffffefefffffafffbg13/eg11/afffffbg264/bg15/eag36/ag10/bg23/bg15/bg114/7g10/eeg48/eg36",
  "/7g46/6g22/ag43/bfff3g17/bg102/eg35/eg118/beg22/3g12/2fffbfffffbf3g16/7eg29/eefff7ffff",
  "fbg47/bg10/bg25/7g16/3g220/"]

/-- Packed bitset 6 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask6 : Nat := sunMask% [
  "fbbg22/77g22/bg11/bbffff3g29/bg52/7ffffffbbg10/baffff3eg23/eg10/bbfffag44/bg14/bg11/eg",
  "26/affffffffeg71/ag25/aeg33/7g60/6g11/eg21/efeg27/7g29/6g37/ag39/7fffffff3fffffffffeff",
  "fffffefffag20/6ffffafffffbg261/7ffbg15/eafffffffffeg13/7fffffffffeffag10/bg23/bg93/eg3",
  "6/7g10/eeg48/eg39/7g29/eg13/6g22/ag43/bfff3g17/bg40/eg13/eg47/efffffffffeg168/3g24/3ff",
  "fffffffbfbffff7eg23/efffffeefff7fffffbg47/bg10/bg25/7g16/bg220/"]

/-- Packed bitset 7 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask7 : Nat := sunMask% [
  "f9fbg11/dffffffffd5g19/dfffbfbg14/d5ffffdg20/9fff9f9fff9g41/99fff5ffffffb9g15/67eg15/c",
  "fffffff6g15/8ffdg11/eg23/efffffbfffffdg14/cfffffcg11/dffffffffbfffffafffffcffcfdg41/df",
  "ffbfdbg14/dfffff8g23/9faffffffbfff62g11/dg10/7g11/e1g29/dffff6g12/4fffffcfffffcg11/55f",
  "fffffffefceg10/5g11/4cff5fffffffddg14/5fdfff6g19/dfffdg13/45ffffffffefcfffffffffdf5g11",
  "/44ff5fffff7f5g15/efffffcg19/66ffffeffffff5g110/cf1g21/9f1g11/9g29/dfffag11/cf7fffff7f",
  "ffaf9g35/7g15/7ffbg20/6fefff66g12/7fffffffffefaafffeffffff39g11/dg10/bg15/7f7bffff39g4",
  "1/9ffffe9g45/effff5fffff77g22/57g17/eg18/67g10/efffffffffdg14/eff5f7fff7f7g15/5fffffcg",
  "11/df7fffffeaffefag10/3g13/dg33/5f7g15/7g37/7ff6b6fffffffffefeg22/bg34/eeg29/bg137/7g1",
  "1/30cffdfdfffff15g15/7eg22/b4fffdfccfff7fffff97g11/dg23/dfffff7fff73g16/dg19/5fffff5ff",
  "fdfdg117/cdcfffffffffeg12/ddg10/ccfffffdfff7ddg15/6feffffeg10/cffffffcdfffeeg10/"]

/-- Packed bitset 8 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask8 : Nat := sunMask% [
  "fbfbg45/bg17/7g29/bg52/7g24/7g24/eg15/eg38/efffffbg26/eg26/affffffffeg47/bg23/ag60/7g1",
  "1/eg96/7g11/7g33/6g37/eg35/66ff7fffff7f7g41/7eg272/7ffbg26/eg26/ag10/bbg22/bg18/bffff3",
  "g48/bg45/eg10/77g60/eg36/eff7fffff7g23/eg13/7fffffffffeg12/bg47/7g58/efeg69/eg30/bg137",
  "/7g11/72eg10/3g17/eg23/6ffffffefff7fffffbg47/3g36/7fffff7g231/"]

/-- Packed bitset 9 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask9 : Nat := sunMask% [
  "g51/bg20/dg20/9g56/7g25/eg15/efffffffeg15/cffdg35/eg11/dg20/dg11/dffffffffbfffffafffff",
  "fffcg50/bg20/9g32/bffffeg35/bg53/eg18/dg496/eg30/ag11/dg22/bg15/7ffffffff9g41/9fffffdg",
  "118/eg36/eff5g29/dg23/eg116/7ffffeg252/eg59/eg104/dg119/cfeg35/eg45/cg11/eg11/"]

/-- Packed bitset 10 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask10 : Nat := sunMask% [
  "fbfbg21/7g23/bg17/7g29/bfbg50/7ffffffbbg16/7eg23/eg15/ag14/eg56/eg26/affffffffeg47/bg2",
  "3/ag23/bfag34/7g60/eg11/eg21/efeeg10/7g45/eg37/eg39/7fffff7f7g21/eg19/66ffffeg117/efbg",
  "21/bf3g45/ag11/efffffff7fffafbg95/7g12/afffeffffffbg23/bg23/3g106/7g41/eg18/eg39/7f7ff",
  "fff7g21/eg13/7g11/bg10/bg47/7g58/efeg11/eg57/eg168/7g41/7eg23/efffffeefff7fffffbg42/7f",
  "fff3g36/7g237/"]

/-- Packed bitset 11 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask11 : Nat := sunMask% [
  "g99/bg46/bfff7g25/eg15/efffffffeg15/eg14/eg23/eg32/eg26/affffffffeg47/bg23/ag23/bfbfff",
  "fffbg88/eg35/eeg56/eg251/eg23/bfbg11/bg33/ag11/eg11/afbg108/ag34/bg72/bg118/eg11/eg24/",
  "eff7fffff7g23/eg25/bg117/efefffffffffefeg57/eg182/eg59/eg226/efffffffffeg35/7g19/eg15/",
  "eg11/eg11/"]

/-- Packed bitset 12 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask12 : Nat := sunMask% [
  "g34/eg25/eeffffffffefeg13/efefffefefeeg35/33g22/3bfff737ffffbaafff3ag18/3ff6fe6fffffff",
  "ff3bfffabffeg11/eg16/eg11/bg14/bffaefabffefeffeffffffffbffbffeffefffbfaffffffefeg44/b7",
  "fffbfff3fffffefffff7fef7f2fff7g21/a2ffffff7fafafefffffffaebf6ffffffff7ff7fffff7fffffff",
  "bfffffb7fffff7g10/3fff7f6g11/efefefeeffefbfeg117/beafefffffffbfbg27/bf7f7fffbfff377fff",
  "eeefefafbfffafffefffffffbfe26fefe66fa622ffffbf7fbfag21/bffffffffaefffffffbfffffbfbfffb",
  "bffffbffbeffbffffaffeffffffffafeaefeeeeeg13/efafffffffffbfbf7fffffffff3f7fff7g29/effff",
  "fef7fag17/efefffaf2fffffbf7g15/bg11/3g17/7bfff73g11/bfff6fffff6ff2g10/7bffeefeffef72g1",
  "0/bg13/7fffffffffbfffffff7fffffffbg11/bfffffefbaffag17/affe7feffeg10/bg15/aeff6g17/7g1",
  "4/7ffffb3ffffeeffefafffeg17/7g14/affffffeg11/ag17/76g10/7fffff3fff7ffffffffaffffffffef",
  "f7g10/6ag10/3g10/ag31/a7fffffffbffbffb3ffff73g10/bbffff2g11/affa7g14/6ff7fffbg11/eg18/",
  "eeg10/bffffbfffffffffefeaefffafefeffaeg13/6fe6efefa3ffffbg112/aafffffffff3fbfffffffffb",
  "3ffffffbfffffffffbfffffbfffffb7ffffffbffff7eg21/6eefffbfe6fff6fffffbg40/bffffffbffffbf",
  "ffffbfffffbg17/bg12/bfffffbg220/"]

/-- Packed bitset 13 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask13 : Nat := sunMask% [
  "g60/eeg34/eeg35/33g22/3bg11/aafff3g35/3bg36/eg11/bg14/bffag35/affffffffeg44/bg26/3g25/",
  "eeffffffffafafffffffffeg59/7g11/efeg11/eg119/ag39/bfffffffbfffffffffefefffffbfffbg13/e",
  "g11/aeffffbg264/bg16/bg12/7g23/ag10/bg23/bg15/bg17/effeg93/7g10/eeg48/eg30/6g16/7g12/e",
  "g11/7g10/6g22/ag40/bffbffb3g17/bg102/efffffag29/eg118/befffffffff7g11/bbg16/bfffffbg19",
  "/eg29/eefffffffffbg47/bg10/bg42/bg220/"]

/-- Packed bitset 14 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask14 : Nat := sunMask% [
  "g157/3bg10/baffff3ag23/eg10/bbfffag44/bg14/bffaffffffffeg20/efffffaffffffffeg59/efffff",
  "ffefff2g25/aag10/ag22/7g60/effffeffffffeg119/ag41/7fffffbfffffffffefefffffbfffag13/eff",
  "fffe6ffffafffffbfffffag21/bffffffffbg14/bfbfffffffffbffbfffbffffeg11/efeffffeeeg14/efb",
  "g23/3g45/ag23/afbfffffbg29/bg18/bffffbg11/bg23/7g12/ag10/bg23/bg33/effeg56/eg36/7g10/e",
  "eg48/eg30/7g10/7fffff7g21/eg13/7g11/bg10/ag43/bfff3g17/bg54/eg47/efffffffffeg23/efeg11",
  "8/befffffffff7g12/3ffffffbg15/bg13/bffff7eg23/efffffeefff7fffffbg47/bg10/bg42/bg220/"]

/-- Packed bitset 15 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask15 : Nat := sunMask% [
  "g70/eg17/efffffffeg36/77g27/77ffffffefffffeg34/7fffffbffeg55/bfffffbbg29/bffffffffefeg",
  "44/b7fffffff3g11/7fff7g28/7ffffff7fafafeg43/bg17/3g17/efefefffffffffeg117/bfafeg37/bff",
  "f7fffbfff3g11/afbg17/e76fffffffafb7ffffbf7g109/efag13/7fffffffff3g35/efffffff7g25/af2g",
  "54/bfff77g11/bfff6g29/ef73g10/bg23/bg15/bg11/bffffffffbffag17/eg19/bg37/7g14/7fffff3g3",
  "2/7g14/bffffffeg30/7g16/3fff7ffffffffbg22/7g11/7g51/bffbffbg17/bg75/eg10/bg16/ebffffaf",
  "eg27/eg118/bafffffffff7g11/b3g22/bfffffb7g11/7eg27/bfe7fff7fffffbg40/bffffffbffffbffff",
  "fbfffffbg36/bg220/"]

/-- Packed bitset 16 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask16 : Nat := sunMask% [
  "g170/eeffffeg21/efe7g74/bg11/eg35/eg44/bg14/eg11/3g26/eg10/ag83/eg11/eg119/ag47/bfffff",
  "ffffefefffffbfffag13/eeffeff6ffffbeffffbfffffag30/ag16/bg33/efeeffefeeg14/efag23/3g35/",
  "efffffffffag17/efefffafag35/3g17/7bfff77g11/bg36/ag10/bg23/bg33/effeg20/effeg16/bg52/7",
  "g10/eg49/eg30/6g10/7fffff7g12/ag22/7g11/bg54/bg26/ag97/efffffeg29/eg118/bafffffffff7g1",
  "2/3g22/bg18/7eg21/efffffbfeefff7fffffbg47/bg10/bg42/bg220/"]

/-- Packed bitset 17 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask17 : Nat := sunMask% [
  "g27/7fffff7g80/666eg39/3bfffffffffbaaefff3ag18/7ffeee6fffffffffae6ffaffffffffefffffeg1",
  "7/bg14/bg11/bffaffffffffeg20/effaffafffffeffeabfff76eeg14/b3b3g20/bbbfffffffffeeefffff",
  "afff26g22/aaaefff2e3ffffaffffefffff7eg10/7g23/7g12/efffffbffffeg12/effffeffffffeffff6e",
  "fffffffffef6efff6eeffffffffbf37g21/bbg16/3bfffa6g10/efe7ffeeefffaaaffff2effffeabffffff",
  "fff7eg17/bg11/7fffffbfffffffffeefefff7bfffaeg12/e6ffee66fffeaffff7fffffaabg20/bbfbffff",
  "fbg14/bbbg33/efefffeeeg10/effffaaafffeefeffefefffffffffbf37fffff7g14/bbbfffffffffaafff",
  "fffefffag17/ee66ffafaffffaf6g28/3fffffbbg16/bg11/aeg22/7g12/afffee3fffbaffffefefff7g11",
  "/bbbfffffbg15/b3fffffffffeeeefff3ag15/effeffff7fffffbbffffeeg15/6g35/7g11/efffff7ffffb",
  "7g23/eg11/aebfff66efff6fefffffffff3f3fffff7g10/7ffffb7g10/eg10/e6g12/7g10/bbfffffffffa",
  "ffbffeg26/3g29/effffffffag35/afefffffffffefeg11/7g21/bg11/efefffffefffag23/efeg118/baf",
  "ffffffff77g11/7ffffffbg15/bg11/bfbffff3ag21/efefffbfeefff3e6fffbfffff77g24/7g10/7ffff3",
  "g10/bg25/77fffff7fffffffff3f3g123/7g35/77g16/7fffff7g12/7fffff7g15/"]

/-- Packed bitset 18 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask18 : Nat := sunMask% [
  "g157/bbg10/baffff3eg23/eg10/bffffag14/eg17/bg26/bffaffffffffeg20/efffffaffffffffeg47/b",
  "g11/efffffffefff2g23/bfaeg33/7g60/effffeffffffeg23/eeg51/7ffffeg23/effffff7ffffffag29/",
  "bg11/7fffffbfffffffffeg11/ag19/e6ffffag10/aabg20/bbfffffffbg14/bbbg33/efeffffeeg10/eff",
  "ffefbg21/bf3g33/ag11/ag23/afbg59/bg11/aeg22/7g12/afffeffffffbg23/bg23/3fffffffffeffeg9",
  "3/7g11/eg48/eg30/7g10/7fffff7g21/eg13/7g11/bg12/bg59/eg44/efeg11/eg45/efefffffffffeg23",
  "/efeg129/7g12/7ffffffbg27/bfbffff7eg23/efffffeefff7fffffbg42/7ffff3g10/bg25/7g16/bg220",
  "/"]

/-- Packed bitset 19 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask19 : Nat := sunMask% [
  "g157/bbg16/7eg23/eg15/eg14/eg56/eg20/efffffafffffeffeg47/bg19/efffag23/afaefffffbg27/7",
  "g47/eg12/effffeffffffeg23/eeg10/7g40/7g16/efefffffffffabbffff3g113/eeg46/bbg33/efeffff",
  "eeg10/effffeg23/bf3g45/ag19/7fffafbg59/bg35/7g12/afffff3g28/bg23/3g106/7g23/7g36/eg12/",
  "eg28/7fffff7g21/eg13/7g11/bg117/efeg11/eg57/eg168/7g41/7eg23/efffffeefff7g53/3g274/"]

/-- Packed bitset 20 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask20 : Nat := sunMask% [
  "g175/7eg21/efeg75/bg11/eg35/eg47/bfbg17/efff3g25/eefff3g18/eg53/bg17/eg11/eg118/eabfff",
  "ffffff7g36/bg17/bfffag17/eee7g15/aabg29/bg15/bbg33/efefffeeeg15/efag21/bf3g45/ag23/afa",
  "g35/3g23/bg11/bg23/7g12/afffeffffffbg23/bg23/3g33/effeg33/6g35/7g22/bg37/eg12/eg17/7g1",
  "0/7fffff7g35/7g11/bfffffffffeffbg29/bg88/eg11/7g41/eg27/efeg118/bafffffffff77g48/bffff",
  "7eg21/efffffbfeefff7fffffbg47/bg10/bg42/bg161/77g35/7g21/"]

/-- Packed bitset 21 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask21 : Nat := sunMask% [
  "g114/eeeeg57/7eg18/7ffefeg10/ef6g110/eeffff76feg15/3b7g20/bfbg17/efff36g22/abaefffaf3f",
  "ffffffffeffffffeg10/7g47/eg12/eg11/eg15/efffffffefffffffffbf3g40/7fffff6g10/efefffffff",
  "ffabaffffag113/eeg46/bbg33/efefffefeg15/eeffffeefeg14/bf37g20/bfbg21/ag23/afbffffafeg5",
  "2/bg35/7g12/bfffff3fffffffffefeg15/bbg22/b3g16/3eg88/7g17/7ffffb7g35/eeffff66efffffeff",
  "fffffff3g18/7ffffb7g22/7g12/7g10/bbfffffffffefffffeg115/eg11/7g256/3eg21/efffffffeefff",
  "bf6fffffffff7g41/3g37/7fffff7fffffffffbf3g160/7g35/7g21/"]

/-- Packed bitset 22 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask22 : Nat := sunMask% [
  "4ff5fd4ff1f58ff9ff1ffffd3ff3g11/7f74fffff2ff1ff2ffff7ffffff8ff3f51ffff5fffffdfffff51ff",
  "1ff8ff9fdaff3f7ffffffcaa8fcffffff9bb9fd33b1f5fffffff236f6ffffff0721f4222ff6ffffff8662f",
  "cfffffffffefc46fff42222f6bbbbff2af6f6467cffc228ffaaaafff33dff333bfffffffff22effca2fff1",
  "329ff022fffffffffa26aff566ffffffeff577fff3228ffaba8ff22faff46e4fe42a8fc8ba8ff57f5fd33b",
  "1g14/42affcf3a1ff82affcffffff82e2fe16affcfffffe46efff4aa0ff8bacfcfaf2fefffffffaa8fffee",
  "cfff331fff3f9fffffffff2f7fffag12/2g10/a62fff62ffffffefffeeffff22ffffbecfff2f2ff4f64fc4",
  "324f49bacfff7fdf53335f5fffffff326f6f3fff4ffffff03aff4ffffff976ef4372ff4fffefecf6ff4fff",
"fff8bacfc23fef6g108/4667fc5221f48aa9fffb35f53331f7fffffff227f6c32ff6f321f4126ff4g23/quadGeo1R09NegZ_c4",
  "66ff42221f4aba9fc22f3ff4674fc42f0f48fbfff9bb9fd3331f5fffffff236f7ffffff8bb9fc023ffcfff",
  "fffa672f4177ff4fffffe467ff42232f68bbffc22f2f6d77ffdc3f0f68ba9ffb33ff7f3f1f5fffffff326f",
  "6c7fff4ababffa72ff6ffffff8763f4b7aff4fffefcd77ff58bfcfc8fa8ffa3f2f6476fff56ffff9eafffb",
  "73fffbfbg10/e2fff46afff072fff06afffffffffa66ffff62g10/66fff062fff9fbg21/afafff173ff5g1",
  "3/62ff6462ff4676fffa62ff6ffffff97fff5162ff6fffffd666ffcffffffcfaffebffffff676fff230fff",
  "efcff1331ff3339fffffffff2b6ff423fff233fff023fffffffff93f3ff163fffffffff467fffffffff8bb",
  "8ff33ffff577ffd533ff59bb9ff1331f533b1f5ffffffffbfff533ff7f331f59fbffdffffff9373ff9fbff",
  "dfffffdg18/33f3f7deecfc5238f4deecffb33ff7333df5fffffff22ef652aff4172dfc5f3ff4ffffff92f",
  "af4162ff4fffffdd77ff5g12/32fafe4764fc7331f58fafff3339f5333ff5fffffff337f74f2ffcffffff8",
  "aaffcffffff9662f4162ff4fffffc466ff4deecfcfffffff2f2f6g12/8bb8ff13bff5f7b3f7fffffffaaef",
  "e42aff4ffffff02aff4ffffff82e2f4fffffffffefc46fff402a0f48baafc22f2f6fe66fd4222f4ffffff1",
  "3f3f53333f5fffffff227f6522ff443a3f5022ff4ffffff82e2f47f2ff6fffefd566ff44666f48bbafc2ff",
  "af6fe64fcfe66f6faa8fffb31f5fb33f7fffffffa2ff6fb2ff4fb23f6fe2ff4fffffffb73fffe2ff4fffef",
  "cfe6ff4faa0f4fba8fcfaf2f74f64fc4a20fc8af8fffb3ff5g13/a26f6ff2ff4dfedff0a2ff4ffffff8b6a",
  "f4feaff4fffefc4f6ff62a22f6abaafe2af2f6"]

/-- Packed bitset 23 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask23 : Nat := sunMask% [
  "dffffdg12/bg29/bffbg17/7f79ffffdg11/79ffbg13/7g18/dfbg27/1ffff7g14/eg15/effff7afaff7bg",
  "10/7cffdfffffefffffefffffdg17/effcffffffff9g20/dg11/dfffffbffbfffffefffffeffcg17/dffff",
  "fffbbg14/efeg27/9faffdffffffefefffffffff8ffffdfffbg11/cfffffdg58/ag17/affffffcfffff7ff",
  "fffdffdffdfdffeefffffdfffffdfdg17/dg26/efffffffffcfeffdfffffffffefdfffeg218/effffddffd",
  "f7fffffffffdffbff5fdfffffffffeffffffff9ffdfdg15/7ffbffffdffffffcffff5bff6f7affffdfff7f",
  "7ffffffdff8f7fffdffbfbffffff3f7g12/cffff7bg19/eff7ffeff7ffffffdg11/8ffcfffffbg20/bffff",
  "fbfbg15/7fbg29/eg15/9fffffdg25/efff1g19/aff75ffff57g22/7ffaff7ffffff7feg24/7g11/efffff",
  "fffbffbg10/beff4fffff3g23/dg11/5g11/ag22/5g15/3g23/7f5g23/dg30/dfeffdffffffffeffffffff",
  "f7ffff5g11/7dg29/dfeffdg11/dg144/3fbfffffb3g10/beffcg26/7g14/dfffffafbffffffefffff3g11",
  "2/effdffeg11/bfffffbg11/efffffeg29/ag11/effdffaffdfffffdffffffefefffefffffeg25/efffffe",
  "ff7g20/eff7g12/6feff7efeff7eg11/"]

/-- Packed bitset 24 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask24 : Nat := sunMask% [
  "g72/dg53/dg65/eg11/bg11/cffdg35/effcffffffff9g20/dg11/dffffffffbfffffeffffffffcg17/dg5",
  "3/9g11/eg11/8ffffffffbg434/eg23/bg47/bg11/eg11/bg110/eg50/7g107/7g68/7g20/bg14/eff5g41",
  "/5g11/ag353/3g20/effcg56/eg332/"]

/-- Packed bitset 25 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask25 : Nat := sunMask% [
  "dg70/79g16/79g16/7g18/dg65/effff7ffffffbg11/dg41/dffffffff9g20/dg11/dfffffbffbg14/cg17",
  "/dg53/9ffffdffffffeg11/8ffffdfffbg107/7g337/7g57/7ffbg17/bffff7bffffffff7f7fffffffff8f",
  "ffffdg26/cg41/dg41/bg23/7g47/9fffffdg29/9g22/77ffff7g29/7g33/7g11/effffffffbg14/effcg4",
  "1/5g11/ag38/7g25/dg95/7g192/3ffffffff7g11/effcg26/7g14/dfffffbffffffffeg211/dfffffdg53",
  "/7g23/7g17/7fffff7g12/"]

/-- Packed bitset 26 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask26 : Nat := sunMask% [
  "dg17/bg29/bg23/9g17/dg35/dfbg47/eg15/efffffffeg15/cffdg11/eg23/eg11/9g20/dg11/dg14/eff",
  "fffeffcg71/9g11/efefffffffff8ffffffffbg94/effffffefffff7g16/eefffffdg62/cfeg18/eg218/e",
  "g23/bff7g11/effffffffbg23/bg11/effffffff6ffbffffffff7g22/bg78/eg34/bg15/7fbg45/dg59/5f",
  "ffff7g62/7g11/eg22/beffdfffff7g23/dg11/dg11/eg62/7g58/eg11/eg219/3fbffffff7g11/effcg56",
  "/eg118/eg17/bfffffbg11/efffffeg41/eg129/"]

/-- Packed bitset 27 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask27 : Nat := sunMask% [
  "dg17/bg29/bg22/79ffffdg11/79g16/7g18/dg29/9g35/effff7bffff7bg10/7g150/eg34/dffffffeg11",
  "/8ffffdfffbg17/dg89/7g374/bg20/7ffbg17/bffff7bffffffff7f7g15/dg31/7g23/7fffff7g72/7g47",
  "/dg59/5ffff57g22/7fffff7ffffff7g26/7g11/eg23/effcfffff3g23/dg11/5g11/ag64/dg23/dg107/d",
  "g156/3g20/effcg26/7g14/dfffffbffffffffefffff3g211/dg53/7g23/7g17/7g18/"]

/-- Packed bitset 28 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask28 : Nat := sunMask% [
  "dg10/7bfffffbg23/dfffffbg22/7fffff7g11/79g11/bffff7g18/dffdg17/6ffffffff9ff1g17/6g14/e",
  "ffff7ffffffbfffffbffff7dffdg17/dg20/dffffffff9g32/5fffffbffbffbg23/cffeffdg23/eg41/cff",
  "fffefffff8ffffdfffag17/dfffff9g77/dfffff7g224/dffdfddffffffffdg31/dg30/dg14/dffeffffff",
  "ff5ffdff9f79ffffffff9g17/7f7ffffff9ff9fdg36/bffbf7bffffffff3f7ffffffdff9ffdffdg26/dfff",
  "ffbg22/7g12/dg41/bg23/7fffff3g41/8fffffdg23/bfffff1g22/77ffff5g29/7ffffff7g11/dg14/7g1",
  "1/eg23/effdfffff3g20/7g14/5g11/ag17/dffff5ffffff5ff9g20/5g10/dg51/bf7dffdg11/cg26/5fff",
  "f53g28/7ffffffdffff7g12/bffag122/dff9ff3g20/effcg26/7g14/5fffffaffffffffeffbg116/dffff",
  "fff7fff9g25/7fffffffff3g17/7fffffff7g11/7fffff7fffdfdfffff7fff7fffffefffffeg23/6f7ffff",
  "f7g23/7g17/7fffffffffefffff6ff"]

/-- Packed bitset 29 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask29 : Nat := sunMask% [
  "g11/7ffffffbg29/bg22/7g17/7g17/7g18/dg29/9g35/effff7ffffffbg53/dg41/dg107/cg11/9ffffdg",
  "21/dfffffdg77/dfffff7g329/7ffdff9f7dg35/9ff9fdg51/3f7ffffffdff9fffffdg26/dfffffbg22/7g",
  "12/dg41/bg23/7g53/dg29/1g22/77ffff7g29/7g18/dg14/7g11/eg23/effdfffffbg35/5g11/ag64/dg2",
  "88/3g20/effcg26/7g14/dg14/eg217/dg47/7fffff7g23/7g17/7g18/"]

/-- Packed bitset 30 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask30 : Nat := sunMask% [
  "g12/bfffffbg29/bg22/7g17/7bg11/bg53/dg35/eg173/eg41/cfffffeg32/dfffffdg77/dfffff7g329/",
  "7ffdff9ff9g26/7ffffffff9ff9fdg36/bg14/3f7ffffffdffbffdg29/dfffffbg35/dg41/bg23/7fffffb",
  "g47/dg29/1g23/7ffff5g63/7g11/eg23/effffffffbg20/7g14/5g11/ag64/dg51/bg17/dg89/bg122/df",
  "fdff3g20/effcg26/7g14/dfffffag11/bg164/bg47/dfdg77/7g17/7g18/"]

/-- Packed bitset 31 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask31 : Nat := sunMask% [
  "g11/7bfffffbg29/bg22/7g17/79g16/7g48/dg35/eg173/eg41/cfffffeg14/bg17/dfffff9g83/7g224/",
  "dffffddffffffffdg31/dg30/dg26/5ffdff9f79ffffffff9g17/7f7ffffff9ff9fdg36/bffbf7bfffffff",
  "f3f7fffffffffbfffffdg55/7g54/bg23/7g47/dg35/1g22/77ffff5g36/7g26/7g11/eg23/effffffff3g",
  "35/5g11/ag64/dg53/7g105/bg122/dfffff3g20/effcg26/7g20/affffffffeg127/7fffdg25/7g27/7g2",
  "5/7fffffdfffff7g47/7g23/7g17/7g18/"]

/-- Packed bitset 32 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask32 : Nat := sunMask% [
  "g12/bfffffbg52/7g17/7bg11/bffff7g39/6ffffffffdffdg17/6g14/eg143/cffeg68/cfffffeg32/dff",
  "fffdg83/7g229/dfffffffffdg31/dg48/effffffff7ffdff9ff9ffffffffdg17/7ffffffffdffdg38/bff",
  "bffbffffffffbg152/7g53/dg29/1g28/5g63/7g11/eg23/eg29/7g14/5g11/ag22/dffffff5g23/5g10/d",
  "g69/eg26/5g185/dffdg23/effdg26/7g14/dfffffeffffffffeg185/7g19/7fffff7fffffdfffff7g15/e",
  "g23/6fffffff7g23/7g17/7fffffffffefffff7ff"]

/-- Packed bitset 33 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask33 : Nat := sunMask% [
  "dff7fffffff7dffdffbffffffff7g20/bg20/3f59ffff5g11/5dffdff9ffbfdbffbf7fffffffeecfcfffff",
  "fdffdfdg17/effffffcfeffcg13/6e6g14/6ffff666e6f6ffffffeef6f6g108/46ffff56ecfcffecff77fd",
  "fdf3b3g14/6feffcf7ag16/2e2fef6effcg12/6ee6ff8baefffaf2feffffffffecffffecfff3b9fff3g42/",
  "e2fffeag11/effffeefffffeefff3f3ffffffffc7fcf6dfeefff7fdf5b335g19/4g19/77ff7f72ff6fffff",
  "fcfefffffffff8baefcf3fef6g108/eeefffdffdfddfedfffbbffdg14/efffcfaffefbaffcg30/cfeffcee",
  "edfcbfbbffefffffe67fffe6fef7ffffffbbffffb737f7ffffffffbeffffffffabbg16/676f7b77fffffff",
  "ffef7ff7e676f7abbfffaaf6f7g19/bbffffff3f7ffffffffaefefffff6fbag16/7fff6f7fff6ffffffff7",
  "g12/bfff3f2f6ffffff56ffffdffffff77fffffbg15/7fbfffff3g16/6effff76g11/6fff466g29/effff7",
  "3ff5g14/affe5faff4f76g16/7fff5162ff6ffffff7f6fffffffffdfaffebffffff676fff67cfffffcffdf",
  "bfff33f9g10/bfffcf7fffa37g21/d67fffffffff5f7fffffffffbbbfffb3ffffd7ffffdffff7ffffffb3f",
  "3f7g18/dffffffbfffdg13/3f3ff9ffffdg24/b3ffffdfecff5ffcf4dfefffbf7ff77f7df5fffffffffefe",
  "7feff49feffcg15/bf49feffcffffffff7ffdg12/bg125/dffeff13bff5f7f3f7g12/cfag22/3e7fcg17/7",
  "47eff4fbeafcf3f2f6fef6fff6fef4ffffff13fbfdg18/5ffff4c3fff5g15/afc7ffff6g11/546f6f4cffe",
  "feaffaf6fe6efffeeef6ffecffff77f7ff7ff7ffffffffefffffeffeff6ff7g14/77fffe6ff7ffffffff6f",
  "fcfee4f4ffeefcfef6f77f7fffdffdffdffdg25/eff7ff4dg19/7ff6fefff4ffffff5f7ff6g11/effffff"]

/-- Packed bitset 34 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask34 : Nat := sunMask% [
  "g18/bg29/bg23/bg23/bg79/eg15/efffffefeg123/eg25/bbg14/efeg51/afbffffffbg22/bg65/eg12/e",
  "fffff7g16/eeg68/efefffffffffeffffffffeg112/eg35/efffefefffffbg33/efefffefeg15/eg23/bfb",
  "7g10/beffffffffbfbg21/bg11/effffffffeffafbffffff7g22/bffffffbg10/ag11/bg54/bg28/bg23/b",
  "g168/eg11/eg11/bg10/bg59/bg119/eg11/efffbfffff7g19/efffbg23/bg161/3fbffffff3g14/eg47/e",
  "ffffffffefffff3g326/"]

/-- Packed bitset 35 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask35 : Nat := sunMask% [
  "dg10/7dfffffbg29/bg22/79ffff5g11/7dfffff9ffffdfffff7g18/dg29/cg35/efffffeg152/bg14/eg3",
  "4/dg27/bg17/dfffff9g83/7ffffffffdffdffdffffffffdfffffdg19/dg36/dg11/dffffdg126/dg40/dg",
  "30/cfffffefffffbg35/bg23/bg23/bg23/bffffffff7g29/bg43/7fffff7g72/7g47/5g59/5ffff5g23/7",
  "5ffff7ffffff7g26/7g11/effffffffbff9g14/cfffffag23/dg11/5g11/bg22/7g41/dg23/dg30/dg17/b",
  "g23/7fffffbg23/9ffffdg150/dfffff3ffffffffbg14/cg26/7g20/6ffffffffefffff3g119/efffffcg5",
  "3/7g29/efdg53/5g23/7fffffdg11/7g18/"]

/-- Packed bitset 36 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask36 : Nat := sunMask% [
  "g18/bg29/bg20/7ffbg23/bg18/eeefeg56/eg15/effffeefe6fefffffffef6feg109/effff76eeffffeef",
  "f7ffffff3bg15/7ffffff7ag17/e6fff6g22/bbaefffaf7g11/effffeeffffbffff7g43/6fffebg11/eg11",
  "/eefffbf7ffffffffe7fefeffeeffffffffbb3g40/77ffff7affeffffffefefffffffffabaffffbfffeg10",
  "9/eeg11/efffffbg29/effeg30/efefffefeffebfbfffffffffeeffffeefeg14/bf3g21/abbg17/76ffbf7",
  "g21/afbffffafeg22/bg29/ag20/efffffeffffffff7g18/6fefffffff6g18/bg23/3g16/7g24/6g87/bg3",
  "6/efffff6fefffffeffffffff73g18/7ffffb7g22/77g22/bbg58/bg60/eg11/efffbf7fffff7g15/7ffff",
  "fbfeffeg17/eg14/7g147/3fbffff7g41/7e7g20/6fefffffeefffbf6fffffffff7g41/3g40/7ff7g190/7",
  "g17/7g21/"]

/-- Packed bitset 37 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask37 : Nat := sunMask% [
  "g48/bg23/bg23/bfffffbffff7fffffffeeeg59/7g14/efffffefe6fffffffffef6g117/eefffffeefffff",
  "ffffbbg17/eg47/efffffeefffafeg16/eeffffbffffbg42/efffffbg11/eg11/eefffff7fffffffff7g15",
  "/7bb3g20/7g25/73g21/bbbffffbfff7g108/eeeg17/bg29/eg33/efefffefefffbfbfffffffffee7fffee",
  "feg14/bf3g21/abbg18/effbf7fffffffffef7fffffffffafbfffbafeg73/7g14/7g18/7f7fffffff6g18/",
  "bg23/3g23/6g11/7fffff6g35/bg23/afffffeg21/bfag11/eg11/afffbffffff67ffff6fefffffeffffff",
  "ff3bg16/ef7fffa37g22/77fffffffff7g11/bbbg10/7g70/bg29/bbffffffeffffffeffffefffff7ff7ff",
  "7g15/7feff7bfeg21/bfeg11/7g147/7g23/eg26/7g20/6ffffffffefffff6g111/e6ffffeeeg16/7g17/e",
  "fffff6ff7g14/77ffff7g11/6fffffefffffeefffef6f7g68/7ff7g12/7f7g21/"]

/-- Packed bitset 38 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask38 : Nat := sunMask% [
  "7fffff7fffffbfffff3fffff3g17/7fffff7g22/7fffffdfffffdfffff73fffffbffffdbffff7g39/6feg2",
  "7/6g13/deffffefff7g11/7feg120/8ffcfffffdfdbffdg14/effffeg29/cffffffcg22/eg15/cfffff5g4",
  "7/7g11/eg23/7ffdff7ffdffdfd9g10/5bffdg19/5g23/7g12/dg11/bg10/7g108/cg11/9ffffffffdfdg2",
  "7/dfcg29/ceffffebfffffbffffdfffffffff7ffdffdff9fffff9ffdffbg14/7ffffffffdffdg20/dg17/b",
  "fffffbg34/7g17/7g29/7g17/7g60/6fffff7g47/dg29/5ffff5g17/6fffff47g22/7g11/d7g17/bffffff",
  "ff7g11/effffffffbffdg11/effffffff6g20/7ffdg11/5g11/8g11/5g17/1ffdfdg18/5ffff7fffffdg18",
  "/dffffdfffffdg18/bffff7ffffff7ffefefffeffbffff77ffdg13/e5ffff47ffffeg17/edffffcg11/7g1",
  "7/edg10/dfffffffffdfdg18/cffffcg23/edffffcfffffcffffffdg16/eg12/dfffff3ffff7g15/efecff",
  "ffcg21/7f6fffffffffefc5ffff73ffff7fffefcag116/7fffffefefffdg25/6fffff4fff7f7g15/7g13/c",
  "fffff6fffff7fffefcfff7f7fffffffffcfffffcfffffff7g15/6f7fffff7fffdg17/ef7fffffffffeffff",
  "fff7fffffffffefffff7f7"]

/-- Packed bitset 39 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask39 : Nat := sunMask% [
  "g12/bfffffbg52/7fffffdg11/7bg16/7g84/eg143/cffcfffffdfdg18/eg41/cg38/dfffffdg83/7g230/",
  "9ffffffffdfdg29/dg30/efffffbfffffbg14/7ffdffdff9fffff9ffdg17/7ffffffffdffdg20/dg17/bff",
  "fffbg82/7g17/7g60/7fffff7g47/dg34/5g17/7fffff5g23/7g12/7g26/7g11/eg23/effffffff6g23/dg",
  "11/5g11/ag11/dg17/dffdg20/dg10/dg18/dffffdg29/7g18/bffff7g18/7ffff57g23/dffffdg150/dff",
  "fff3g20/effcg26/7g20/3ffffffffefdg123/efffffdg25/7fffffffff7g17/7g29/efdfffff7g23/7g23",
  "/7g23/7g17/7g15/7ff"]

/-- Packed bitset 40 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask40 : Nat := sunMask% [
  "ffffff7fffffbfffff3g23/7fffff7g22/7g17/7bg11/bg44/7g29/7g161/dg107/dfffff5g83/7g230/bf",
  "fffffffdfdg29/dg30/efffffbfffffbg20/dffbfffffbffdg17/7g11/dg38/bfffffbg161/7fffff7g106",
  "/dg63/7g11/eg23/effffffff7g20/7g14/7g11/ag11/7g17/7ffffdg18/7g10/dg69/efffffff7g18/7ff",
  "ff57g40/7g165/efffffffdg51/eg157/7fffffdfff7g17/7g19/7fffffffffefffffff7fffffffffeffff",
  "feg23/ef7fffff7g23/7g17/7fffffffffeffffffff"]

/-- Packed bitset 41 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask41 : Nat := sunMask% [
  "g12/bg11/bg46/7g17/7bg11/bffff7g39/7g29/7g161/dfffffdfdbg98/cfffff5g83/7g11/dg13/dbg22",
  "/dg180/bg10/dg29/cg30/effffebg26/dffbffffffffdffbg14/7g91/7g17/7g47/7g60/7fffff7g161/b",
  "g20/eg32/6g35/7g11/eg32/dg25/7fffffdg48/bffff7ffffff7ffefeg11/7g17/e7ffff47ffffeg17/eg",
  "17/7g149/7g18/eg26/7feg17/73ffff7fffeffag154/7fffffeg21/7g19/efffffffffefffff7f7ffffff",
  "fffdfffffdg31/7g23/7g17/7g17/7"]

/-- Packed bitset 42 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask42 : Nat := sunMask% [
  "7fffff7fffffbfffff7g23/7g28/7g17/73g11/bg44/7g29/7g35/7g122/bffdfffffdfdg189/7g239/dg6",
  "2/efffffbg26/dffbg26/7g91/7g17/7g108/7fffff7g182/eg32/6g20/7g26/eg11/7g17/7ffdg20/7g59",
  "/bffff7g15/efffffff7g17/e7ffff57ffffeg35/7g17/eg21/dfdg47/eg59/7g17/efffffdg23/eg17/77",
  "ffff7fffeffeg128/dg25/6fffff5fff7g17/7g19/efffffffffefffff7f7fffffffffdfffffcg53/ef7g1",
  "7/7fffffffffefffffff7"]

/-- Packed bitset 43 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask43 : Nat := sunMask% [
  "cfedecefececefeefecfececffecfdcffcecffffffffeceefffdfddffffddffffdffececefececcfecfcff",
  "eeedeffceccfefeccfeeecf66f44ceeccc4f6c654664c44664f546f444g18/57f55fdffddd66ef6656f446",
  "df75f5ce664566ef4fffffff4ef644dbbf99dffffddffffddbbf9f9bbff9dfffddffffff9bff99bbbf99ff",
  "fffd9fbf999bbf99fbbfddbfbff9dffffdbbff9d9bbf99ffffdda2f32312fa004eff6442f20802f6f102ff",
  "c0ffffff86f248a6f30002ff2093f35142f20016f2008ff2f3c6f64f22f20c47f64f0af202f3af20f2bf20",
  "feef6fffaf20f2aff1feff65fffffff6eff8f2ff20ffef20f3bff1fabf20f2af60ffbff1feefedfaefacf3",
  "af22feff6f8f2ff19aaf004e6f6f422ff08a2ff32ffff2fffffff66f4ce22f0146ef44f33f1122afa2faaf",
  "aeff2ff0c66f6532ef0c0f2f088a2ff0f229eff2ff6f5ff57f6222ff133g15/8b6f6faea9ef0268ff577f7",
  "f02a16f02286f4f61ffce646fe6e56f0730ef0a3f6ffaa9f89aa888ceeceefaa9888aecf98bf8c8ffffffa",
  "ae888aaab88bbfbb9fffffffab988ffffff8fa8f9ceeccdeeeccc8ba8a8ffffffa22f2222f6226e666eeaa",
  "eea3f37fb62ff62ffffffa267aea62722aaeeaaf3373366f666afaeae2f26f2ffffff2fe6fe2f2636aaeea",
  "a8363f282a2f26e6ef6c222f60226f3f2f3f2ffffff8262faa227f20262fff3b7f70af2f20f22f34f66f6c",
  "76ef722e2feffffff0b23f2822f8f0aa0ff5f757f42600f0236ff02f04fffffffa2600fa2212f13f15f137",
  "15f02f00f07f04f0fa1ffc6647f22e22ff3311f0a220f8aa98cffffffceececcaa88cffffffaafafefffff",
  "f8ae88caaa9fcffffff9fb99d9bb99d9fb9fd8fa8fcefeeefaaeafe9bb99d8aaa9dc27f0f42b0004e74654",
  "2300042f4f162f040ffffffd7755df3315152700157f11142ff005f31136f72f6c67c6563f00c433f084e7",
  "6448f23f08fbff84f64f46f22f20f24ff2ff2f2ffffff8f60f8afbbf80f61f01f35f19fa8ff0f24f04f28f",
  "4df75ffffeffe0f20f00f22f8ff33738fa0104f65644f6f002f26f34ff444ffffffaf6008afa9880f60001",
  "f71910fa128ffffffcfa8f8cf6455ffffff0f28080f230f82210102af004e6464462200f224f10bf040fff",
  "fffa2622aff23220264201f311146ff000224022f61f0ce664532e00c1320000af20182a50002a0026ef66",
  "64fa00842f4f1g12/82e00fa2f10222e00013b31942a4088ae8c8fffffff6e44522f00c03a000fee654822",
  "10003b01ffffffff22040ffffff02f048ffffff826f1ca22100866000133f178aa8a80220028ff0f0c6f44",
  "522e00c0330420a2210g108/933f999bbf99ff7f77533ff1173ff39fff55g10/99b33f11137f93133f51fb",
  "bf1f13bf111f3ff1d77f5533ff1f333f11df7f55"]

/-- Packed bitset 44 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask44 : Nat := sunMask% [
  "cfedecefececefeefecfececffecfdcffcecffffffffeceefffdfddffffddffffdffececefececcfecfcff",
  "eeedeffceccfefeccfeeecf66f44ceeccc4f64654664444664f546f444g18/57755fdffddd66ef6656f446",
  "5f75f5c6664566ef4fffffff4ef6449bbf99dffffddffffddbbf9f9bbff9dfffddffffff9bff99bbbf99ff",
  "fffd9fbf999bbf99fbbfddbfbff9dffffdbbff9d9bbf99ffffdda2f32312f2004ef76442f20002f6f102ff",
  "40ffffff82f248a2f30002ff2013f35102f20012f2000ff2f3c6f64f22f20c47f64f0af202f3af20f2bf20",
  "feef6fffaf20f2aff1f6ff65fffffff2eff8f2ff20ffef20f3bff1f2bf20f2af60ffbff1feefedf2ef2cf3",
  "af22feff6f8f2ff112af004e6f6f422ff0022ff32ffff2fffffff66f4ca22f01466f44f33f1122af22faaf",
  "aeff2ff0c66f6532ef0c0f2f000a2ff0f2216ff2ff6f5ff57f6222ff133g15/836f6faaa9ef0260ff577f7",
  "f02a16f02206f0f21ffc6646f66e56f03306f0a3f6ffaa9f89aa888ceeceefaa9888aacf98bf8c8ffffffa",
  "ae888aaab88bbfbb9fffffffab988ffffff8fa8f9ceeccdeeeccc8ba8a8ffffffa2272222f6226e6666eaa",
  "eea3f37f322ff62ffffffa2672ea22722aaeeaaf3373366f666afaeae2f26f2ffffff2fe6fe2f2636aaaea",
  "a8323f202a2f26e66f64222f60226f3f2f3f2ffffff8262faa223f20262fff337f702f2f20f22f34f66f6c",
  "766f722e2feffffff0b23f2822f0f02a0ff5f757f42200f0236ff02f04fffffffa2600fa2212f13715f133",
  "15f02b00f03f04f0f21ffc6647f22e22ff3311f0a220f8aa98cffffffceececcaa88cffffffaafafefffff",
  "f8ae88caaa9fcffffff9bb99d9bb99d9bb9fd8fa8fcefeeefaaeafe9bb99d8aaa9dc23f0f42b0004e74654",
  "2300042f4f162f040ffffffd7755df3315152700153f11142bf005f31136f32f6c6746563f00c433f004e7",
  "6448f23f00fbff04f64f46f22f20f24ff2ff2f2ffffff8f60f8afbbf80f61f01f35f19fa8ff0f24f00f20f",
  "4df75ffffeffe0f20f00f22f0ff33730fa0104f65644f2f002f26f34ff444ffffffaf6008afa9880f60001",
  "f31110fa120ffffff8fa8f8cf6455ffffff0f20000f230f82210102af004e6464422200f224f103f040fff",
  "fffa2622aff23220264201f311102ff000224022f21f0c6664532e00c1320000af20182a10002a0026ef66",
  "64fa00002f4f1g12/82e00fa2f10222e00013b31102a4008aa8c8fffffff6e44522f00c03a000fee654822",
  "10003b01ffffffff22040ffffff02f040ffffff826f1ca22100026000133f178aa8a80220020ff0f0c6f44",
  "522e00c0330420a2210g108/933f119bbf997f7f77533ff1133ff31fff55g10/99b33f11137f13133f51f3",
  "bf1f133f111f3ff1d77f5533ff1f333f115f7f55"]

/-- Packed bitset 45 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask45 : Nat := sunMask% [
  "ffefeg29/eg35/efffffffeg11/efffefefeg15/efffeg14/77g27/77g12/ef6fffffffff7fffff777f7ff",
  "f7g10/77ffbbg46/bbfffffffffbfffffbbg10/bg29/affbef7fff6fffffeg17/efffffffbff37fffffef2",
  "fffffbfffff6ff76g19/7ff76ffff7ffffff6fffafeg29/7g17/6fffefefffffffffbf7g23/efffag11/bg",
  "41/7ffffb3ffff7fffffbbffff3bg16/77g11/3ffffbbfffffabefffffff7ff7g30/7fafag15/6ff76ffff",
  "fff6ff7fffff77feff76fffb3ffffbf7fffabffffffffeg18/bfbeg32/bfbg20/efefeffbbbffffffffaba",
  "fffffff7ffff77fffffffbf3fffffff7fffffffff77ffbf2fffabefffff777fffff7fffffffaf77g14/af2",
  "7fffbeg29/3g17/73fff76g10/7b7g21/7g19/3ffabg13/7fffffffff7g16/bfffffe7ffffb3ffffb3f3ff",
  "a3f3ffffffffaffffff7f7ffeff7fff7fffffbb7g14/efffeg25/bfffffefeg15/bfbfffffffffeg25/bff",
  "febffff67ffffeg12/3fffff7g17/3ffff73ffff77g16/6g18/7g12/efffeg26/bffffffffbf73ffag11/7",
  "f77ffbffbffffffff6f7fffff7g17/efffffbbffefeffffff7ffffffffbf3ffffff7efffffffff737fafef",
  "ffafefff3f73ffffaf6fffffffefffffff7f7fffffffffabffffb37g109/bbafffffeg16/bg22/bfffffbg",
  "12/bag27/bfafffffffffabfbg38/bfffffebffffafefffbfffffabebffffffffag17/abfbfffbfbg126/7",
  "ffffffff77fffffff7g14/77f7ff77ffff77f7g13/7f7ffff77fff7fff7ff77fffffff7f"]

/-- Packed bitset 46 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask46 : Nat := sunMask% [
  "g70/efffffffeg15/efeg17/efffeg14/77g27/77g12/efefffffffff7fffff77g21/bg58/bfffffbg41/e",
  "g44/b7fffffff3g11/7fff7g28/7g10/ag49/eg41/efffeg165/ag17/eg23/efffeffff3ffffff7fffag31",
  "/eg55/efefeg13/afag13/7fffffffff3g43/7fffffffeg17/af2g53/7bfff7g11/7b7g44/ag41/bg11/bf",
  "fffffff3ffag20/7ffeg13/bg15/efffeg31/eg29/eg143/eg26/bffffffffbf7bffbg17/bg11/6f7fffff",
  "7g27/efeg17/bfffffffeg13/efefffffffff7ff3ffffafeg27/abg117/bafffffeg39/bfffffbg13/ag27",
  "/bfag10/bg40/bffffffbffffbfffffbfffffbg30/bfffffbg220/"]

/-- Packed bitset 47 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask47 : Nat := sunMask% [
  "ffefeg29/eg35/eg23/efeg17/efffeg43/77g12/efeg16/7ff7g77/bg47/efffff7g38/b7fffffff3g15/",
  "7g35/7fffafeg29/7g17/7g17/7g23/efffeg119/abeg41/7fefag19/6g19/eff76ffffbffffbf7fffabg2",
  "9/beg55/efefeg13/efafffffff7fffff7fffffffbf3fffffff7g13/bfbfffbfffffff7f7g31/afag35/3g",
  "17/7ffff7g11/7b7g44/ebg53/3fffff7f7fff3g19/7ffeff7fffffffffbbg19/eg31/eg59/ebg23/bg23/",
  "bffff73g58/eg26/bffffffffbffbffag11/7ff7g46/bbffefeg17/3fffffffefffffffff7fffefeffffff",
  "fff7f77ffffaf6g27/abffffbf7g110/bafffffeg16/bg22/bfffffbg12/bag27/bfeg10/bg40/bffffffb",
  "ffffbfffffbg35/bbfbfffbg220/"]

/-- Packed bitset 48 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask48 : Nat := sunMask% [
  "ffeg75/eg11/efffefefeg118/bg47/bbfffffffffbfffffbg51/eg23/eg10/37g22/76g28/7ffffffeg21",
  "9/eg12/7g32/ag17/6ff76fffffff6ff7ffffffffefffeffff3ffffff7g70/bg38/afafffffff7ffff77ff",
  "fffffbg19/77ffbf2fffebfffffff77g13/ef77g14/af27fffbg53/7g11/7b7g44/abg40/bffffff7ffffb",
  "3ffffb3f3ffa7f3g20/effffff7fffffbbg51/efeg27/eg25/bg144/bffffffffbf73ffbg11/7ff7ffbg11",
  "/6f7g23/efffffbg21/bfbg43/7g27/bfffffbf7g109/bbafffffeg39/bfffffbg41/bfafffffffffag41/",
  "bfffffebffffbg11/affbffffffffeg17/abfffffbg220/"]

/-- Packed bitset 49 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask49 : Nat := sunMask% [
  "ffefeg29/eg55/efffefeg231/efffffefffffeg17/eg11/7g23/6g23/7g11/eg153/7fffff3g10/bbffff",
  "fbg29/3ffffbbffffffbefffffff7ff7g30/7feg17/6fff6g19/efff6ffffbffffff7g109/efafffffff7g",
  "15/3fffffff7g15/2fffebefffff777g31/ef27fffbg30/3g22/7g12/b7g44/ebg23/7g22/effffff3ffff",
  "f3fbffe7g22/eff7fff7fffffbg20/eg31/efeg17/bg39/ebfffff7g17/3fffff7g22/73ffff7g36/7g54/",
  "73g16/77g40/efffffbbg22/3ffffff7g10/7g23/bf7g27/bbffffbf7g110/bafffffeg59/ag29/bg12/bg",
  "44/ebg16/eg29/ebfffffbg128/7ffffffff77fffffff7g14/77f7ff77ffff77g27/7fff7ff77fffffff7f"]

/-- Packed bitset 50 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask50 : Nat := sunMask% [
  "efefefffefeefffeffefefeeg46/efefeffeffffffffeeefeffeefefefeg13/eeeeeeffffffe666eeg30/7",
  "7g11/7ef6g13/ef666f6fef6ffffffffef666g108/eaffef76fe66feff6fe6fe6e33f7f3g12/b7f77ba6ff",
  "6633ffffbbfffbf3f66236ffe2g12/6ff66feffeeffaf666fbafeff7ff6effffefffbffbf7g17/7g18/bff",
  "fffbf6efebffaffffffffefefffffeeffefeffeff6ffffffffeefe6feffeff62ffabb3ff3g14/7f7fe22f6",
  "7f7g11/3aff2feafeeffffffefefefffefeeafafeffaaff2fabfeff7ff7ffffffff2a6g20/bbff7faeafef",
  "33ffff77fffff7f76faeafeg13/efe76ffffeeffabf6ffaag10/efefffaafeabbfffbg12/bffffbeeefeeb",
  "bg28/efeeefefeeeebbbfffffffffeeafffeefe66fef66ffafefabf37fbg12/bb77ffaf2f66bbfffffbf77",
  "3fff6f6afafeeg18/afaefffaeeeag19/eaefeff37f3g13/777fff62ff6f77fffffb7f7fffff2fffff3fff",
  "fffff7g17/a7f2eabfffeefefffff77ff2766g20/3f77fea3ffff3fffff7777ff3f67g13/eff67feff66ff",
  "ffffffabeg15/efeeffaaefeg18/bbfffffeeg11/bffffbbfffbfbg11/eeefffffffbbbffffbbfffeaffff",
  "f6fefe7ef6fff23efb73f7f3g13/77fffff7ff773ffff77f7f3ffffffff3ff3ffffffff7g10/bbffffef6f",
  "6efffffeffffeffffffeff6fag18/bff7fffffffebffffffff7f7fffeffaffffag27/7faffbfffefeef6ff",
  "ff6fef6f6a3f37f3g12/bf77ffafaffe7f7fff7f77f7ffa76ag14/6f7fffffffefafffffb77fefafef6fef",
  "ef7fffefef2fffff37g16/77ffff2fefbg17/2f6fefffffffef66ef7fe6efffaeeffff6efeaafef6eee667",
  "ff77fefaf6e7bf7g26/b7ffff7ff77ff3a66eaeefeg13/6ff66fbfaeeffef676faffeff7ff7ffffffff266",
  "6eg18/b37f7fa3ff76b77fff37ff77fbeeee2f6fe6fffffffff77f6fe66fabfefffae6f6g109/bbg13/7ff",
  "ffffff77ff7g18/b33f7f337fffb33ffffbbf7ff7fff7ffffffff7fffffffffbbbfffffff77"]

/-- Packed bitset 51 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask51 : Nat := sunMask% [
  "g96/eg17/eefeg58/ef7g16/77f6fef7ffffffffef67g109/eeffff76feg15/7f7g14/bg17/bbg37/efffa",
  "ffffffag65/bf7g27/eg17/eg35/7ffffbbg16/3ag29/affffbbg112/aag10/efeg74/efeeffffbfffffff",
  "ffeeafffeefe7fffff7fffffffbf37g20/bfbg45/afaefffaeeg28/3g17/7ffff73g11/bg23/7g17/b7ffe",
  "bfffffffeg39/bg17/3g19/7ffeff6fffffffffabeg15/eg28/bg61/bfffeafffff6fefffefefffffffff3",
  "f7g16/7fffff7g35/7g11/bfffffffffefffffeg35/bg71/efeeffffff7fffffffff77g40/ef7g27/effff",
  "ff77g110/aafff6eeeff7g12/bf7g39/3ag21/6fffffbfeefffef6fffag40/bffffffbg10/bg35/abfefff",
  "afeg126/7g32/77f7g33/7g19/7f"]

/-- Packed bitset 52 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask52 : Nat := sunMask% [
  "eg14/eg56/eg14/efffffeffeg18/eeeg58/eg21/6feg10/ef6g111/effff76feg14/33f7g14/b7ffffbg2",
  "4/6g25/efffaf7g27/7g17/7g24/bg46/efffffeg11/b3g17/7ffffbbg16/7affffeag11/efffffefffffa",
  "ffffaag124/eg70/efefffefefffffbfffffffffeeefffeefeg14/bf37g20/bfbg21/afag21/afaefffaee",
  "g29/7g15/77fffff3g35/7g17/a7fffffffffefeg33/3fffffbbg16/3g16/eff6fffff6g56/bg29/bfbg11",
  "/eg17/bffffefffff6fefffefeffffffff73g17/77fffff7g23/3g11/7g10/bbfffffffffefffffeg35/bg",
  "29/ag59/7f7g15/bg53/eg119/eeeg24/7g39/3afffaeeg15/6fffffffeefffef6fffefffff7g34/bfffff",
  "f3g37/7ff6ff6ffeffefffaf6g159/77g22/7g12/7g21/"]

/-- Packed bitset 53 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask53 : Nat := sunMask% [
  "ffefffffffeg79/efffefefeg16/efeeg43/77g11/7ef6g32/ef66g110/affef76ff6ffeffeffffffff7g1",
  "7/7ff7fffffff73fffffbffffffff6g19/7fff6fffffeffaff6g122/effeg27/7ffffb2feff7g11/7ag29/",
  "afeffbbfffffbfefffff7g37/efag39/efff6ffffeefffff6g14/efeg81/bbfffffffffeeaffffefeg16/3",
  "7g15/bf7ffff6ffffbfffffff77g31/efaefffaeeg28/37g22/2g11/b7g41/7g11/eg33/bffffebfffff3f",
  "ffff7fffff7g22/eff6fffffffffbg20/eg33/eg17/bg39/eafffff6fffffeg11/3g17/7g10/73ffff77g4",
  "1/effffeg44/7g17/7g46/bfffffeeg16/3g17/7g15/7f77ffffaf6g27/afffffb77g110/aaffffeeeg58/",
  "ag24/effffbeg56/ebg18/efeg25/ebfefffaeeg135/7g23/77f7f777ffff77g43/7f"]

/-- Packed bitset 54 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask54 : Nat := sunMask% [
  "efffffffeffefffeffefeg51/efeg15/effeffefeg16/eeefeffffffe767feg44/ef7g32/ef67eg114/76f",
  "f7ffefffff6ff7f77fff7g17/bf7ff77g16/73feg29/aff77g115/efffffefffff62g23/7f7ffb2f7g15/a",
  "ffffeag17/efffffaffffaag23/a7g26/efag21/efag24/effffff7g14/efefffeaffag74/bfffffffffef",
  "efffeefefffefefffeffffff37g15/b77ffef6f7g43/efaefffaeeg21/efffefff7fbg20/6ff6g17/bg33/",
  "7f3ffffffeffeg33/3f7fffbg78/effeg26/eg23/bg23/bg16/6fffffefefffffffff3f7f3g13/77fffff7",
  "ff7g20/bg23/bfffffffffefffffeffffeffffffeff7fag21/7g26/eg34/affffffffeeffffffffef6f7af",
  "f7ff3g14/77g23/77g25/efefffffff7fefeg15/efeffffff7g17/7g26/efeg23/effffff6ffefefff6eee",
  "76ffffffefef7eg44/a77feeeg15/efffffffbeg15/7ff7ffffffff6ff7g23/7fe3ff7g16/effeg23/ebfe",
  "fffaf6g159/33f7g44/bbffffffff7"]

/-- Packed bitset 55 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask55 : Nat := sunMask% [
  "fffdecffffecfffffefffffffffdfdffffeg30/dfffdg13/cfffffffffdeeg232/ebffffcfffffeg12/dg1",
  "6/79g16/ddffff4g23/ccffffcfffffeg111/bfffffffdg33/7fffff3fffffffdfff3g35/3ffffbbffffff",
  "bg11/7g36/eg16/76fffffffffe7g12/effffbefffff7fffffffffebf8fffffefffffffffdfffffffbffff",
  "fffffbf9g11/bfffffffff9g28/efefffffffffaf7ff7f77g16/7g16/77ffff2f7ffbeffff7377g15/67g1",
  "6/27fffbffffffe3faf7f3fffffffefffffff3b7g21/3fffff3f7fff7b7fffff3g10/e7fefffffffffbfef",
  "ffffffbf3g11/5g39/7f7fff3f7fff7fffff7g13/dfffffffffbfbfff7fffffbf3g17/decg15/bfeffffff",
  "fff9fffbaffeg11/dffffdg12/cg13/bbbdfffbg10/7fffcfffffdfffffff3fff9f3fffag13/7fffff3fff",
  "bfffff9g25/bfffdf7g18/bg17/35g16/73ffffbfffff7dffff35f9g14/6g23/afffffff7bffbd7bg14/3f",
  "fbfff7g10/7ffbffffffff75g23/dg16/bfffffb77g111/bdg23/dfdg19/bfffffbfffffffffdfffdg21/b",
  "f9fdffbg12/bfcffbbg23/bfeg13/baffeffffffffbffffffbg13/cg13/bbffffbabg112/bfd9ffbfd9fff",
  "f7ffffffff73ffbffff7g12/9f33f7ff37ffbf73f59g14/7ff9fffffffbffdff33fdfffff7f"]

/-- Packed bitset 56 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask56 : Nat := sunMask% [
  "g34/eg59/eg239/eg35/7g23/6g35/eg220/bg11/7g53/76g10/7g12/effffbffffff7g70/bg40/affffff",
  "f7g33/77ffff2ffffbfffff7777g15/77g16/27fffbffffffeg23/bg22/7g11/7b7fffff3g35/7g51/7fff",
  "ff3f7fff7fffff7g29/7fffffbf7g35/bg11/bffffeg53/bg155/73g16/77g40/eg13/7g22/7g23/7g47/7",
  "7g111/bg46/bg48/bg12/bg45/bg19/bg27/bfffffbg128/7ffffffff7ffffffff7g14/3ff7ff3fffff7ff",
  "7g32/3ffffffff7f"]

/-- Packed bitset 57 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask57 : Nat := sunMask% [
  "g10/eeg22/eg48/eg10/eg239/eg36/bg22/6g29/efffffeg153/7fffff3g11/bg35/3ffffbbg18/7g36/e",
  "g28/7g12/efffffefffff7g18/eg17/bg11/bg62/efffffff7g16/7g16/77ffff2ffffbffffff777g33/27",
  "fffbffffffeg23/b7g34/b7g31/efffffffff7g57/3g11/7g29/7fffffbf7g18/eeg31/baffeg29/eg35/e",
  "g13/3fffbf7g17/7fffff3fffffffffbg31/7g54/77ffffbg11/77g40/ag13/7g15/7ffbfff7g10/7ffbff",
  "ffffff7g48/77g111/bg46/bg48/bg58/bfffeg29/eg13/bfffffbeg113/bg13/7ffffffff7bffbffff7g1",
  "4/33f7ff37fffff3g17/7ffbg13/33fffffff7f"]

/-- Packed bitset 58 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask58 : Nat := sunMask% [
  "fffdfefffffdg53/dfffdg13/cfffffffffdeeg238/cg36/9g22/4g23/dg11/eg119/dg39/bg11/bg35/bf",
  "fffbbg55/eg16/7g10/eg13/eg21/ebfafffffeg17/bg11/bg11/bfffffffffdg28/eg11/effffff7g17/7",
  "g16/77ffff2ffffbffffff37g16/77g16/27fffbffffffeffefff3fffffffefffffff7b7g34/b7fffff3g1",
  "1/7g11/bfefffffffff3g11/dg39/7fffff3f7fffffffff7g25/bfff7fffffbf7g226/bg17/37g16/73fff",
  "fbg11/37f9g14/eg23/ag13/7g18/bfff7g13/bg170/bdg45/bfffffbfffffffffdfffdg41/bfeffbbg40/",
  "affeffffffffbffffffbg13/cg13/bbffffbfbg114/dbg10/7ffffffff7fffbffff7g12/9f3ff7ff3fffbf",
  "ffff9g17/dfffffffbffdff3g10/"]

/-- Packed bitset 59 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask59 : Nat := sunMask% [
  "fffdfeffffeeg15/dg41/dg13/efffffffffdeg234/bffffcg36/bg22/4g23/dfffffcfffffeg119/dg39/",
  "bfffffffdfffbg35/bffffbbg55/eg27/e7g12/efffffeg24/efffffffffdfffffffbg23/bg50/ef7fffff",
  "7g16/7g16/77ffff2ffffbffffff377g33/27fffbffffffe7fag11/efffffff7b7g27/7f7ffffb7g16/e7f",
  "eg11/efffffffff7g11/dg39/7fffff3f7fffffffff7g23/bfffff7fffffbf7g135/3fffbfffffbg13/7ff",
  "fff3fffbfffffbg31/7g36/35g16/77ffffbffffffdffff37fbg14/eg23/afffffff7bffff7g18/bfff7g1",
  "3/bfffffffff7g47/77g111/bdg45/bg19/dg43/eg44/affeffffffffbg20/eg13/bbffffbag113/bfdbg1",
  "0/7ffffffff7bffbffff7g14/33f7ff3fffbffffdbg14/7ffbfffffffbffdff33fffffffff"]

/-- Packed bitset 60 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask60 : Nat := sunMask% [
  "fffffeffeeeefffeg17/eeg33/eefeffeg18/eefffefeffffeeeffeffefefeeefffeeg14/7f77g20/7ff7f",
  "ffffffffef6eg31/ef66eg112/e3f6ff6ffeffefffffeff6fff7f6ffe7g11/bf7ff67f3ff3g11/23ffffeg",
  "14/bffaff7ff6ffaff23g110/efffffff7ffeffefff2ffffeg17/77f7ffb2f2ff7ff7fffbf3fffafbfffaf",
  "ag14/befafff2f2ffa3fffffbfeg15/ag29/afeg21/bg24/eefffffeg14/efefeffafeafffffffbfffbg61",
  "/bbfbbffffffffef6ffefeeg16/7fffaff6ffffffffb77bfff6f2ffbffbfff373g33/26bffaeeafffe7f2g",
  "14/bff6f726fff6f7f7g14/2ff2f77fffffb7f7fffff3fffeg16/eefeffffffff77f3fffffffffeg21/3f7",
  "fffffffffbf7fffbfffff3fffffff7g11/eg21/3fffffbf7ffffafeg11/eeffeffefffffffffeg12/bfffa",
  "ffeg14/bfffffbg17/eeffffbfbfffffbfffff6ff6ff67feffefff3ff2f2fff3f2ff63fffffff77f7ff77f",
  "77f3ff3fffff33ffffaaffbg16/bffaef33f6afe7f67ffaffbg14/2ff3ff26g16/77ffffbfffff7fffff37",
  "f3ffaeffffaeg28/2ffbfff773ffef7fffffffff6f6aff6ff3fff667ffffffff77g10/7f7fffffffffe7g2",
  "8/eefaff776fffafe3f6ffe6fffeffffaffaf6bef3fffeeffffffff7ffbbg10/bg12/2ffffag17/bff7afa",
  "2fefea3ffbffff7ff77g10/7g26/3ff37f7ff7fffbf3fffbf3g20/bffbff7ff77fffffffff7fff7fe7ffff",
  "fffffef6g10/77g11/7ff3ff7ff7ff7fffff7fffeeefffeeeg14/beefff3f67ffae67g111/bffbg19/7bff",
  "3ffff77g13/33f3ff37fbfffbg34/33ff3ff7fff"]

/-- Packed bitset 61 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask61 : Nat := sunMask% [
  "g10/eeg82/eg20/efeeefffeeg38/7g14/6eg31/ef66g113/eff6ffeffeffffffffeff6g21/bfffffff3g1",
  "4/6bg25/7ffeffaffeg122/effefff6ffffeg18/7f7ffb2f6fffffffffbf7g27/efefff2feffbbfffffffe",
  "g15/eg31/eg46/eefffffeg14/efeffffafeeg73/bbg11/ef7ffefeg17/7g16/77ffff6f7ffbffffff377g",
  "33/26fffaeefffff7g16/bffef736g25/ef7ffffffb7fffffffbg21/efefffffffff7g11/eg39/bfffff3g",
  "41/7fffffbf7g18/efffeffeg26/affeg44/bg16/6g17/2fffbg19/7fffff3fffffffffbg37/eg24/2g23/",
  "77ffffbg11/77g40/affffff77fffef7fffffffff6f6eff7ffbg14/7g11/7g41/effffff77g111/bg46/bg",
  "78/efeg26/bg19/eeg26/bfefffaeeg112/bg22/7bffbg19/33f7ff37fffffbg34/33fffffffff"]

/-- Packed bitset 62 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask62 : Nat := sunMask% [
  "ffffffffeffffffeg53/effffeg18/effffeffffffeffffeffffefefefffeg54/7eg31/ef6feg115/6ff7f",
  "feg15/7g17/bf7ff77g16/73g25/7ff7ffaff73g121/effffff2ffffeg17/77f7ffb2f7g21/ag17/efffff",
  "2f7ffa3g23/ag29/ag23/bg24/eg21/efeffffaffag74/bffbffffffffef7ffefeg17/7g16/77ffffff7g4",
  "5/26fffaeefffff7g19/ef7f6g22/6ff6g17/bg33/7f3fffffffffeg35/7fffbg47/7g30/effeg26/affeg",
  "20/bg23/bg16/6fff7feg11/2fff3g13/77ffff77ff7g20/bg23/3ffbfe7ff7g23/bg83/bfff77fffef7ff",
  "fffffff6f7aff7ffbg14/77g23/7g28/effaff7f7ffffffff7fff6ffffffffaffaf7beg15/7fffbg23/2g2",
  "5/7aff2fefef3fffffff7ff77g58/7g26/7ff77fffffffff7fff7fe7g35/7ff3ff7g16/eg23/efffbfefff",
  "af6g159/33f7g44/33fffff7fff"]

/-- Packed bitset 63 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask63 : Nat := sunMask% [
  "g10/eg23/eg59/eg234/bg41/bfffffff3g14/7bg19/bfffff7fffffbg132/bg25/7fffbf7fffffffffbf7",
  "g33/bffffbbg23/eg31/eg47/efffffeg21/afeeg86/ef7g22/7g16/77ffffff7ffbffffff377g33/affff",
  "bffffffe7fag17/ef7f7fffff7g19/af7fffffff7g31/efffffffff7g57/3g41/7fffffbf7g135/3fffbg1",
  "9/7fffff3fffffffffbg62/2fffff37g16/77ffffbfffff7fffff37fbg38/2ffffff77bffff7g15/7ffbff",
  "f77fffffffff7g11/7g47/777g21/ag50/eg26/ag11/bg46/bg78/eg28/bg47/bfffffbeg113/bffbg19/7",
  "bfffffff7g14/33f7ff37g40/3ffffff7fff"]

/-- Packed bitset 64 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask64 : Nat := sunMask% [
  "g15/eg17/eg35/eg23/eg11/effffeffefefefefffeg55/eg31/ef6feg337/effffff2g22/77ffffb2g23/",
  "ag17/efffff2ffffa3g23/eg78/eg21/efefefffffag73/bfffbffffffffeffffefeg21/ag12/7g53/aeff",
  "faeefffff7f6g17/6fffffffeg18/eff6g21/eg29/7f3fffffffffeg21/bg65/3fffffbf7g117/6fff7g31",
  "/7fffff7fff7g17/ag23/efffffafefff7g20/2ff3g20/7fffffbg23/ag29/2ffbfff7f7g14/6ffaffffff",
  "fffeg10/77g23/7g28/effaff7g14/effffffffag26/bg23/ag26/affbfefeg51/bg61/7fff7feg10/eg28",
  "/3g19/effffeeg16/eefffbfeg166/3g53/7fff"]

/-- Packed bitset 65 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask65 : Nat := sunMask% [
  "6ff7766f6676afeebb6f6f323f66b3ffeefeffffff2f6f3f2f6f3g15/66b22f6fffffffff2f667f2f66bf2",
  "f663a2ff636666776feeefeafaebf6f26f2666ef6fafebag32/6632373fbfffffff6f2e7fa226323326322",
  "af632f66f766e6f76aaafbaff2f72222fbafaaffaffffffaf2f32f22f32g14/6ffa362fbfffffff7f6f7f2",
  "22f32232f32666f76feeffffeeeffbaaebfffeebbbaaebbffeeffffffffbaaefbbaafbbg14/eebbfeaebg1",
  "3/baaebfffeeffbaaebb77e7f67fe676bbaefa7fa772b2a6b2faaebaffffff76e6f7g20/e636g14/eeffb2",
  "b63277e6f632a632ffffff66f776aaafbaff2f322227f2g12/2a2732fa2f33g14/67b2262fbfffffffafaf",
  "ff666776232f3f622732666777ffffffaaffbb6f2633fffffffabfbbffffff2266f3222f33g14/7e33a62e",
  "bg19/27f6336e6f77g12/aaaebaefaebafffffffbbfbbffffffafafbaeeeffeg15/efeaeafbfffffffafae",
  "ffaeaebaafaebaffffff6e677f6e6effaaafbfefeebf3f37bffabfbfffffff2a263f2a2f3g15/76ff2f2eb",
  "fffffff2f267fffffff2f26bfaaaebfe6f776ffffffaaaebaefa636e2a6bafaaebaffffffeeaebfaf2f3g1",
  "7/32a6febfffffffbf3g15/af2632ffffff6666ffeaaebfefaebf6226bffbaebfffffff6f267f733g18/63",
  "f6f6ebfffffff6f267fff263f63263f62263ffeeffeffeefeffffffffaffabaaffafaaefafffffffaafffb",
  "aaffag17/bbeaeffffffffbfaeffbeaefabbaffbbfaefa667f7f66767ffefeffffffff2236bg13/66767f2",
  "27f3g16/63fb73fffffffff3f3f7f26363f233f7f223e3fe7ff76ffff76afffbbeffe32a3feb2fbfebafff",
  "fffb3ff36fbffbag16/bfeffebfffffffaffe7fffffffaffe3fa3ff32f6e776f6f676aaeeba6f6672f266b",
  "2faeebaffffff2266b6226fb2g14/e672266ebfffffff2f767fbbffbbabeffaf26f7266e77666e676aaafb",
  "a6fa6f262aebffaeebeffffff22a632g20/e6b226eebfffffff3fae7f22a632f7ef762aa6b366677666667",
  "6bbbfbb6f2f326666feg12/aaaebag20/6732aeaebfffffff6f267f22673ff3263222263ffeffffeefefff",
  "ffebfeffeffaafebffafebfffffffbfffbfbbffbg16/ebfaefebfffffffaffeffaafebfabfeffaafefffff",
  "fff6666f6bbffbb6fe6b2766ef6fefefeg13/a6fb3g14/66bf266ebfffffff2f66ff3266bfabeefa2266b6",
  "ffffff7777ffbbbfbbffffff33f7bg13/bbbffb333f3g15/7733f77fffffffff3f377ff3b7333337f377f7",
  "77"]

/-- Packed bitset 66 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask66 : Nat := sunMask% [
  "6ff7ff6f6ef7ffeeff6f6fb33f7ffbg16/bfff6g17/66bb3f6fffffffff7f66ff6f76ffafeffbbff6b7666",
  "ffffeeefeffffff6f66g46/6f7g13/6f6e7fef6f7fffeefe7ef676g109/eeffffeeefffeeeffffeeffbbbf",
  "fbg12/baaffbbeaffbg14/eefbfeg18/eeffffeeffbaaeg10/eefeffeeff7fbff3f3bfbg13/76eff7g20/e",
  "636g14/eefffff676ffeeff3af63fffffffe6ff76feefffff2ff2b33g16/a6f32fa2f73g14/efbaf62fbff",
  "fffffefefffffffffabafbffa2ff2g121/eefffffafbag24/eeeffeg30/efefffefeffebfbfbbffffff6e6",
  "f7f6efefffeefffeffeff3f3fbg13/2a2fffafaf7g19/3f2fbfffffff6f667fffffffafafbfbaeebff6g18",
  "/aef6f7fffbg13/effffff2g20/2f6g12/7g17/26f2ffffffe6g14/bffbbfbg15/ef7ffbbg18/73fffeg12",
  "/77fffe7fffbbfbffffffffeeg17/affafffffbg13/eafffbebg21/beag11/eeffffffffbfaffbbfbffbf6",
  "7ffff67efffefeffffffff733fbg13/e7ffffe67g22/73fffffffff7f7g10/bbfff7affbfe7ff7fffff7ef",
  "fffffeffe32g18/b3fff7fbfffag16/bfffffbg11/7fffffffeffeffbbff3affeffffffe7fffefff7f6f72",
  "ff7g15/3feff6bfeff2g15/77g15/767fffffffbffffaff6f7fefefffeeeffefeefffefaffafbbfbg13/ee",
  "afbag20/eefabfefbg15/eefeffeffefaaebbeeeg15/6f2f7e7f7g15/aaafbg21/673efeag12/77f6f677f",
  "ffaebe3a363ffefffffeg13/effffffbg13/bfffbfbbg19/ebfbfffbg13/effeffabfeffbbg119/77g39/b",
  "33f7g15/7737f7g10/7f77ffffffffbbbffbfff777"]

/-- Packed bitset 67 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask67 : Nat := sunMask% [
  "eg10/7fffeg53/6ffbg14/efffffeffeg18/eeefeffffffffeeg46/6g15/effeffef6g10/ef6f6g109/eff",
  "fffefeffffeeffffeeffbbbg15/bbfffffeag17/eefffeg18/eeffffeefffaeeg11/efeffeeffffbffff3b",
  "g16/7g24/e6feg14/eefffffefeffeefffaf6fffffffff7fff6ffefffff2ffebb3g20/7g25/7afffffffff",
  "efefffffffffefeffffbeff6g121/effffffaffeg24/eeeffeg30/efefffefeffeg12/eeefffeefeffffef",
  "fffffeffbf3g21/afeg21/bf2g21/efeffffaeeg22/affeg26/2g20/6g14/7g18/6f6fffffff6g17/bbg22",
  "/bbg18/7g22/e7g34/affeg25/eg22/bfbg11/eg22/efffff67efffefeffffffff73g17/7ffffff7g22/73",
  "g11/7g21/eg10/efffffffffefeg18/bffff7fffffeg53/effeffffffeffffefffff6ffeff7g15/3ffff7g",
  "38/7g17/eg129/7faffeg18/bbg24/e7fefeeg15/6ffffffffefefaf6fffefffffeg13/eg20/bffffffbg1",
  "9/eg20/effeffeffeg123/77g40/77g17/7ffff7g12/7g20/7"]

/-- Packed bitset 68 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask68 : Nat := sunMask% [
  "efffffeg65/bg29/bg12/eeefeffffffff67g46/6g15/6fffffef6g10/ef6feg132/bfbg15/bfbg57/bbg1",
  "8/eeffffbffff3g42/e7feg14/effffffefefffffffaf6fffffffff7g12/3fffb3g17/bg30/bg28/bg126/",
  "efffffaffeg60/efefffefeg15/6f7fff6efeg11/eff3f3g21/ag23/bg11/6f7fffffffffefffffbafefff",
  "7g21/7f7g24/7g35/7g18/7f7fffffff6g18/bg23/bg23/eg17/eg35/effeg20/eg27/bfeg11/eg11/efff",
  "bfffffff7ffff6fefffffeffffffff733g15/e7ffffef7g23/bfffffffff7g65/b7fff7g54/bbffffffeff",
  "ffffeffffefffff6ff6ff7g15/3feff7bfeffeg32/7g147/7faffeg18/ag25/e7feffag15/7ffffffffeff",
  "bff6fffffffffeg88/efffffbg121/7g59/7g15/7f7g21/"]

/-- Packed bitset 69 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask69 : Nat := sunMask% [
  "efffffffeffffffeffefeg48/effffeg11/eeffeffeffffeffffffeffff6ffffeeefeffffff6fe7g46/6g1",
  "5/ef6effefefffffffff7ef6feg236/bffbf3bg16/7g25/7g33/bf7fffffffff6fffefeffffff2ffebbg18",
  "/7ffffb2g17/effefeafffffffffefefffffffffefeffffa2ffeg121/effffffaffag60/efeg21/ef6fffe",
  "efefffefffffffeffff3g16/b7fffeg25/ag21/efeffffaeeg22/eefef7fffbg20/6g20/bg14/7g18/6f2f",
  "fffffeg18/bg23/bg19/7g17/7g40/effeg20/bfffffbg23/ag11/eeg22/7ffff6fffffefeffffffff73g1",
  "7/7ffffff7g23/bg11/7g21/eg17/effefbg18/bffff7fffffbg48/bffffbffeffffffeffffffff7f6ffaf",
  "f7g15/bffff7g21/7g16/7eg13/eff7g111/efeg15/6feffe7g43/e7fefeag12/7g11/efeg13/eg13/eg26",
  "/bbg19/effbg17/effeffeffeffbbg160/bb3g17/7g39/"]

/-- Packed bitset 70 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask70 : Nat := sunMask% [
  "6fffff6ffeffffeeff7f6g29/7g17/6fffbfeg11/6g11/efffbfffff6f6ffffeeefefffffffff7g46/6g15",
  "/eg18/ef6feg230/eeffffbff7f3bg16/6eff7g20/e7f6g14/eg16/af6fffffffff7g12/3fffbbg18/7g29",
  "/bg28/b3g125/efffffaffeg60/efeg21/6f6fff6efeg14/7f3g15/6f2fffeg25/afffffffffef6fffffff",
  "ffefeffffaeeg25/7f7g24/7g35/7g18/7f7ffffffe6g17/bg43/7g58/effeg20/eg29/eg11/eg23/7ffff",
  "6fefffffeffffffff733g15/e7ffffef7g23/bg11/7g16/eg25/eg20/bffff7g54/bfffffffeg11/efffff",
  "6ff6ff7g15/3feff7ffeff6g32/7g17/7g10/eeffeffffffffaffeffbg15/efag24/effbfeg23/efffffae",
  "g20/7faffeg18/aeg24/e7fefeag24/effbfb6fffffffffeg13/eg26/bg20/eg26/effeg124/7g41/bg17/",
  "7g39/"]

/-- Packed bitset 71 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask71 : Nat := sunMask% [
  "6fffff6fffffafffff7fffffbg17/6g41/2fffff3g11/afffff6ff7fffefefefffffffff7g47/6g14/efff",
  "fff7g11/ef6feg120/bg11/bg18/bg46/bbg31/eff7ff7f6bbg43/7f6g18/bg12/6f6feffffff7g17/bbg1",
  "7/bg40/bg18/3g125/bfefffffeg47/eg14/afffffbg17/6ff7ff6efeffabg10/bg17/efffff6g20/eg26/",
  "efffffaafeg25/7fbg79/7f7ffffff66fffffbg11/bg16/6fffff7g82/ebg18/bg40/bg17/bg12/6feffff",
  "feffffffffbbg22/6g20/7g14/3g11/eg54/7fff7g54/b3fff7g15/efffffff6g18/7ffff77ffff6g53/6f",
  "ffffffefeg11/efefbg16/eg47/bbg13/eg25/6g18/eg28/eg12/7fffff7ffffffffeffeff6g26/bbg47/e",
  "g22/eg24/bg39/7g15/7g21/3fffffffefff2f6ffffffff7fffffbg71/7g23/"]

/-- Packed bitset 72 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask72 : Nat := sunMask% [
  "6fffff6fffffbfffff7fffffbg17/6g47/3g11/ag74/7g35/7g122/bg11/bg66/bg31/efffffffffbg43/7",
  "g35/7g26/bbg17/bg40/bg18/bg125/bg70/afffffbg17/6fffff6efeffbg11/bg23/eg20/eg26/efffffa",
  "bg27/7g81/7f7fffffff6g34/7g88/eg60/bg17/bg12/6fefffffeffffffffbbg22/eg35/3g11/eg54/7ff",
  "f7g54/bbfff7g23/6g18/7ffff7fffffeg53/efffffffeg15/efbg16/eg88/6g18/eg28/eg12/7fffff7ff",
  "ffffffeffeff7g123/bg39/7g15/7g21/bg11/bf7g110/"]

/-- Packed bitset 73 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask73 : Nat := sunMask% [
  "7fffff7fffffbfffff7g71/3g11/bg74/7g35/7g122/bg110/eff7g50/7g35/7g302/eg29/7fffffbg118/",
  "7g81/7f7g42/7fffff7g161/bg20/eg32/6g20/7g26/eg58/7g54/bffff7g15/efffffff7g18/7ffff77ff",
  "ffeg53/eg131/7g47/eg18/7g11/eg182/7g29/efffff7g110/"]

/-- Packed bitset 74 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask74 : Nat := sunMask% [
  "6fffff6g11/7g23/7g41/6fffff7g11/efffff7g20/7g47/7g21/7g13/7g233/eff7ffff7g45/7feg18/bg",
  "12/ef6feg24/bg59/bg18/bg196/ag23/6fffff6efeffbbg10/bg23/eg47/eg34/7g81/7f7ffffff66ffff",
  "fbg28/7g88/eg91/6fefffffeffffffffbg23/eg35/3g11/eg54/7fff7g54/bbg27/6g18/7ffff7fffff6g",
  "53/6fffffffeg13/efeg81/eg25/6g47/eg12/7fffff7ffffffffeffeff6g123/bg39/7g15/7g21/3g11/b",
  "f7g14/bg71/7g23/"]

/-- Packed bitset 75 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask75 : Nat := sunMask% [
  "7fffff7g11/7g71/7g17/7g68/7g35/7g233/eff7ffff6bg44/7g35/7feffffff7g17/bg59/bg18/bg125/",
  "bg55/eg14/ag29/7g17/bg23/7g82/7g81/7f7g42/7fffff7g82/eg91/7fffffffeg53/7g14/bg11/eg54/",
  "7fff7g54/bbg19/efffffff6g18/7ffff7fffff6g53/6g21/efeg66/bbg39/6g47/eg18/7ffffffffeffeg",
  "126/bg39/7g15/7g21/bg11/bf7g110/"]

/-- Packed bitset 76 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask76 : Nat := sunMask% [
  "efffffeffefffffeffeg50/effeg17/effeg14/ef6ffefeeefeffeeg52/6ffeg24/7f6ffefef6feg331/6f",
  "ffefefffeff2ffe2bfffeg13/e6ffffb2g17/effeaeag17/effe6f6ffffa2ffeg13/effffefag22/ee6ffa",
  "fag21/aeag22/7fefffeg17/eeefeffaffag48/bfbg33/ef6fff6e6efffeffffefffff7g19/2fffeg23/ef",
  "ag21/efeefffaeeffeff7f6g17/6e6effeg18/ef6g21/ag31/e6f2ffffff66feg14/62g19/6fffbg19/6ff",
  "eg24/7f7fffbffffffeg17/effeffaffeg14/afffffbffeg20/ag17/eeg14/ef7fffe6fffffefeffffffff",
  "e23g16/7f6ffe77g18/effffbg15/effeffff7ffffe3eg20/effff3a7g17/7fff7fffffbg18/eg34/bfff7",
  "f6ffffffffeffe6f6ff2ff6ffbg14/66f7g20/e7g26/efeffeff7g10/7eff6ffefffefaffaf7bg16/6aefb",
  "g21/ef2aeeg22/7eff7feaef3efeffe666ef6ffffff6f6ffeefeffeg13/eaeg22/6ffeaeag22/776f6g12/",
  "eeg41/bg19/effag23/effeg14/7ffff7ffffff7ffff377g23/b7ff3g15/7g33/bf7g10/7g15/3g23/bf3g",
  "17/7ffbg24/7f7fffffffff"]

/-- Packed bitset 77 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask77 : Nat := sunMask% [
  "fffffffffefffffeg77/eg16/effffeeefefffeg52/6g29/effffef6feg331/6fffffeffffff2ffffbg17/",
  "e6ffffb2g17/efffffag17/efffff6ffffa2g23/ag23/efffffag23/bg24/eg21/eeeffffaffag86/effff",
  "efefffeg30/6g29/ag23/eefffaeefffff7g19/7f7eg23/6g54/6f2fffffffffeg35/6fffbg47/7f7g10/e",
  "g17/effeg20/afffffbg23/ag40/6fffffefefffffffff2g17/7f7g28/bg23/7ffffe3eg25/3g23/7fffff",
  "bg53/bfff7g10/efffff6ff2ff6ffbg14/66f7g21/7g28/effeff7g10/7eff6ffefffffaffaf7bg16/6aef",
  "bg26/eg22/7eff7fefef3fffffff7fff7g62/bg22/7fff7g13/eg41/bg19/eg29/eg166/3g17/7g39/"]

/-- Packed bitset 78 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask78 : Nat := sunMask% [
  "efffffeffefffffeg92/ef6ffffeeefefffeg52/6g34/ef6feg331/7g12/3fffbg19/7g29/bg21/7f7ffff",
  "b3g23/ag22/effffafag21/beag22/7fefffeg19/eg92/ef6fff6efeffffffffeg25/2fffeg25/ag21/efe",
  "ffffaeeg25/7g26/6g54/6f3ffffff66g16/eeg71/7f7g10/eg17/effeg20/eg29/eg35/7ffff6fffffffe",
  "ffffffffeeg17/7ffffef7g18/effffbg23/7ffffe3eg20/effffbg23/7fffffbg53/bg14/efffff6ff2ff",
  "eg17/eff7g56/7g14/effffffefbffaffbg16/ebffbg21/effbg31/befbg18/7f7g47/7fffffbg22/777g2",
  "32/7g15/bg25/3g17/7g27/7f7fffffffff"]

/-- Packed bitset 79 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask79 : Nat := sunMask% [
  "fffffffffefffffeg77/eg16/effefefefeffeeg55/eg26/6ffffef6feg337/effffff2g22/e6ffffb2g23",
  "/ag17/efffff6ffffa2g23/ag23/efffffag23/bg24/eg21/efefefffffag86/effffefeg34/6g29/ag23/",
  "eefffaeefffff7g19/7g26/eg54/7f3g45/7g51/7f7fffbg119/6fffffeg35/7g24/bg28/ebg26/3g29/bg",
  "53/bfffff7ffffffffefffff6ff2g20/6eg52/efffff7g10/7fff6ffffffffbffag19/6fffbg49/7fff7fe",
  "fef7fffffff7fff7g62/bg22/7fff7g272/3g20/bg36/"]

/-- Packed bitset 80 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask80 : Nat := sunMask% [
  "6fffff6ff6fffffeff6g71/7fffff7ff7ffefffff6feffefeeefffffeg52/66g32/6ef6feffffff7fffffb",
  "fffffffbg69/7g11/7g113/7feffeffffffbbaeff7fbff7g19/7fff7g21/7feg31/ae6f2fffffffff7g10/",
  "3ffbg20/7g26/bffbg21/777fff7b7ffbeg12/bffffff2g47/7efffeaeg20/e7feffeeg17/baeffffag53/",
  "ag21/efefffffffff7f6fff7e6eg10/eg23/3fff7g25/ag23/effffaeeg25/7g26/6g22/efeg29/6f3ffff",
  "ff66fffffbffffeg77/eg13/effeg14/effag29/eg17/bffeeg19/bffffffffeefb6f7fff76fefffffeg27",
  "/7ffffff7g18/6g21/73fff6f7fff7e7eg20/effff3g19/7fff7g27/eg26/abfffbffefffffffffbfeffff",
  "f6ff2g20/7ff7ff6ff6g14/eeg25/bffffffff7ff2fffffffffefffbffffefbffag19/7bff3g21/eg20/b3",
  "bff3ffffffaffeff6f6fff6f66feffffffef6ff6g44/effeffeeg14/7f7fffff66ff7f77g122/bbg39/7g1",
  "5/7g20/337g10/bf7g10/7fffbfbg53/7ffbg20/bfff7f7fffffffff"]

/-- Packed bitset 81 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask81 : Nat := sunMask% [
  "6fffff7ffffffffeff7g71/7fffff7ff7ffffffff6feg12/eg52/67g32/7ef6feg229/baeffffbff7g45/7",
  "feg31/af6feg20/3g23/7g29/bg21/77fffffb7fffeg12/bffffffag48/eg26/e7g24/efffffag53/bg33/",
  "7f6fff7f7g35/3g53/eg32/7g26/6g54/6f3ffffff77fffffbg96/eg17/effag50/eg32/bff7fff77fffff",
  "ffeg34/7g40/73fff6f7fff7e7eg20/effffbg19/7fff7g54/bbfffbffeg11/efffff6ff2g23/7ff6ff6g5",
  "0/7ff2g18/efbffag20/bffbg21/eg35/effefeg15/ef6ffeg44/effeffeg15/7f7fffff76ff7f77g122/b",
  "bg39/7g15/7g20/337g10/bf7g10/7fffbg55/7g27/7f7fffffffff"]

/-- Packed bitset 82 in the quad geo1r09neg z certificate. -/
noncomputable def certificateQuadGeo1R09NegZMask82 : Nat := sunMask% [
  "7fffff7g11/7g71/7fffff7g11/7g68/7g35/7g230/bbfeff7ffff7g45/7g35/7f6fffffffff7g13/bg47/",
  "bg24/77fffffbg17/bg55/eg51/bfeg92/7fffff7g124/7g81/7f7g96/eg34/ag29/eg17/bg23/bg11/bff",
  "ffff77fffffffeg53/7g21/7ffff6g34/bg19/7fff7g54/bbg27/2g23/7fffff6g53/2g23/ag23/bg42/bb",
  "g39/6g47/eg18/7ffffffff6fffff7g122/bbg39/7g15/7g20/33g11/bf7g14/bg83/7g11/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R09NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R09NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R09NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R09NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R09NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R09NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R09NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R09NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R09NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R09NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R09NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R09NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R09NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R09NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R09NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R09NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R09NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R09NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R09NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R09NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R09NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R09NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R09NegZMask22
private noncomputable def m23 : Nat := certificateQuadGeo1R09NegZMask23
private noncomputable def m24 : Nat := certificateQuadGeo1R09NegZMask24
private noncomputable def m25 : Nat := certificateQuadGeo1R09NegZMask25
private noncomputable def m26 : Nat := certificateQuadGeo1R09NegZMask26
private noncomputable def m27 : Nat := certificateQuadGeo1R09NegZMask27
private noncomputable def m28 : Nat := certificateQuadGeo1R09NegZMask28
private noncomputable def m29 : Nat := certificateQuadGeo1R09NegZMask29
private noncomputable def m30 : Nat := certificateQuadGeo1R09NegZMask30
private noncomputable def m31 : Nat := certificateQuadGeo1R09NegZMask31
private noncomputable def m32 : Nat := certificateQuadGeo1R09NegZMask32
private noncomputable def m33 : Nat := certificateQuadGeo1R09NegZMask33
private noncomputable def m34 : Nat := certificateQuadGeo1R09NegZMask34
private noncomputable def m35 : Nat := certificateQuadGeo1R09NegZMask35
private noncomputable def m36 : Nat := certificateQuadGeo1R09NegZMask36
private noncomputable def m37 : Nat := certificateQuadGeo1R09NegZMask37
private noncomputable def m38 : Nat := certificateQuadGeo1R09NegZMask38
private noncomputable def m39 : Nat := certificateQuadGeo1R09NegZMask39
private noncomputable def m40 : Nat := certificateQuadGeo1R09NegZMask40
private noncomputable def m41 : Nat := certificateQuadGeo1R09NegZMask41
private noncomputable def m42 : Nat := certificateQuadGeo1R09NegZMask42
private noncomputable def m43 : Nat := certificateQuadGeo1R09NegZMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo1R09NegZMask44
private noncomputable def m44 : Nat := certificateQuadGeo1R09NegZMask45
private noncomputable def m45 : Nat := certificateQuadGeo1R09NegZMask46
private noncomputable def m46 : Nat := certificateQuadGeo1R09NegZMask47
private noncomputable def m47 : Nat := certificateQuadGeo1R09NegZMask48
private noncomputable def m48 : Nat := certificateQuadGeo1R09NegZMask49
private noncomputable def m49 : Nat := certificateQuadGeo1R09NegZMask50
private noncomputable def m50 : Nat := certificateQuadGeo1R09NegZMask51
private noncomputable def m51 : Nat := certificateQuadGeo1R09NegZMask52
private noncomputable def m52 : Nat := certificateQuadGeo1R09NegZMask53
private noncomputable def m53 : Nat := certificateQuadGeo1R09NegZMask54
private noncomputable def m54 : Nat := certificateQuadGeo1R09NegZMask55
private noncomputable def m55 : Nat := certificateQuadGeo1R09NegZMask56
private noncomputable def m56 : Nat := certificateQuadGeo1R09NegZMask57
private noncomputable def m57 : Nat := certificateQuadGeo1R09NegZMask58
private noncomputable def m58 : Nat := certificateQuadGeo1R09NegZMask59
private noncomputable def m59 : Nat := certificateQuadGeo1R09NegZMask60
private noncomputable def m60 : Nat := certificateQuadGeo1R09NegZMask61
private noncomputable def m61 : Nat := certificateQuadGeo1R09NegZMask62
private noncomputable def m62 : Nat := certificateQuadGeo1R09NegZMask63
private noncomputable def m63 : Nat := certificateQuadGeo1R09NegZMask64
private noncomputable def m64 : Nat := certificateQuadGeo1R09NegZMask65
private noncomputable def m65 : Nat := certificateQuadGeo1R09NegZMask66
private noncomputable def m66 : Nat := certificateQuadGeo1R09NegZMask67
private noncomputable def m67 : Nat := certificateQuadGeo1R09NegZMask68
private noncomputable def m68 : Nat := certificateQuadGeo1R09NegZMask69
private noncomputable def m69 : Nat := certificateQuadGeo1R09NegZMask70
private noncomputable def m70 : Nat := certificateQuadGeo1R09NegZMask71
private noncomputable def m71 : Nat := certificateQuadGeo1R09NegZMask72
private noncomputable def m72 : Nat := certificateQuadGeo1R09NegZMask73
private noncomputable def m73 : Nat := certificateQuadGeo1R09NegZMask74
private noncomputable def m74 : Nat := certificateQuadGeo1R09NegZMask75
private noncomputable def m75 : Nat := certificateQuadGeo1R09NegZMask76
private noncomputable def m76 : Nat := certificateQuadGeo1R09NegZMask77
private noncomputable def m77 : Nat := certificateQuadGeo1R09NegZMask78
private noncomputable def m78 : Nat := certificateQuadGeo1R09NegZMask79
private noncomputable def m79 : Nat := (sunMask% ["g2160/"])
private noncomputable def m80 : Nat := certificateQuadGeo1R09NegZMask80
private noncomputable def m81 : Nat := certificateQuadGeo1R09NegZMask81
private noncomputable def m82 : Nat := certificateQuadGeo1R09NegZMask82
private noncomputable def m83 : Nat := (sunMask% ["g2160/"])
private noncomputable def m84 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 19393, 60429, 55380, 25410, 150012, 18785, 94621, 77904, 25459, 85629, 31510, 17942,
    121247, 29805, 187361, 134184, 72005, 59564, 306, 84963, 153721, 140, 22570, 157465, 13706,
    29779, 150018, 19812, 850, 67916, 47152, 30099, 72299, 33281, 5928, 33599, 19584, 1210, 5965,
    148447, 22578, 19660, 49412, 39777, 24328, 39106, 501, 25263, 122778, 72364, 67772, 77881,
    130830, 55810, 81225, 140703, 168987, 81888, 78913, 25928, 166366, 6595, 158016, 110350,
    22436, 34556, 101315, 72148, 101487, 61200, 154538, 6582, 6640, 90127, 23791, 55514, 85022,
    80699, 80231, 90802, 164693, 153221, 95227, 1243, 50936, 96541, 166502, 6502, 34190, 186097,
    134288, 147813, 60598, 103521, 82140, 101516, 66169, 26257, 162949, 22715, 176735, 111742,
    97997, 199069, 41000, 19088, 102156, 131255, 26652, 40268, 103793, 73159, 153910, 53048,
    50457, 31992, 180230, 35050, 77190, 140259, 203362, 26286, 108915, 32848, 111756, 2448, 8308,
    7725, 7419, 32067, 178479, 70878, 27067, 144449, 32933, 122237, 66154, 115571, 21780, 119664,
    36469, 119882, 149583, 20817, 57329, 71854, 119949, 63593, 63620, 179380, 164787, 30365,
    73489, 41953, 120004, 8873, 98475, 96589, 118128, 49616, 8237, 105397, 96867, 86610, 56237,
    154329, 154339, 86549, 164719, 98065, 77226, 68755, 191294, 98207, 168852, 147973, 23015,
    9559, 68004, 9165, 158383, 141884, 92869, 155777, 79384, 96365, 148506, 2706, 164780, 24023,
    19146, 92889, 54958, 2197, 63679, 164732, 15334, 101609, 126160, 158766, 150851, 85082, 22890,
    162583, 47567, 97797, 139412, 150640, 59830, 49951, 103349, 56943, 139426, 57409, 63759,
    77458, 184876, 134541, 2933, 36600, 53618, 30418, 175970, 78467, 168952, 40476, 165676,
    166386, 193275, 15662, 15129, 66325, 57090, 128154, 63569, 79451, 53408, 155887, 31127, 8726,
    85679, 2216, 101899, 105762, 162317, 24812, 87766, 155729, 21685, 35664, 2322, 129607, 77088,
    137537, 118207, 47134, 61565, 166718, 73639, 71429, 3315, 127241, 142138, 221921, 170852,
    184905, 87941, 116145, 204899, 87994, 166402, 191376, 99235, 27690, 31153, 120227, 110721,
    190758, 146358, 94938, 206990, 27817, 183871, 185000, 185013, 209177, 71292, 186242, 215170,
    10141, 217127, 99654, 126445, 128299, 175832, 164937, 213873, 175015, 106575, 192536, 183741,
    91882, 48353, 83115, 185091, 33335, 106627, 33354, 156180, 213732, 3899, 184501, 185141,
    185161, 176886, 185182, 85281, 86870, 192238, 88627, 160135, 33068, 142594, 191553, 58141,
    174526, 205629, 4408, 211121, 174539, 123459, 145230, 77612, 93903, 184697, 188141, 135486,
    116966, 185270, 11095, 11107, 185295, 52208, 102874, 163806, 54322, 58203, 99887, 11215,
    148218, 117102, 107134, 19255, 149381, 177719, 16405, 185369, 164982, 58278, 142733, 60318,
    128964, 179772, 112885, 100002, 118473, 185427, 185445, 185500, 185509, 48688, 122097, 89114,
    4904, 161751, 156658, 24871, 4914, 143981, 185536, 167380, 154837, 78884, 94296, 37624,
    211400, 107527, 185561, 37644, 177816, 4992, 5017, 96676, 173708, 84004, 194104, 121674,
    23850, 11970, 175215, 96497, 92113, 184597, 180182, 48825, 165046, 205366, 117390, 103007,
    25365, 159331, 28979, 165190, 188693, 164208, 208888, 173754, 192277, 84167, 24985, 185692,
    161442, 84244, 45003, 58938, 100695, 86977, 75739, 129267, 113267, 140931, 79795, 75866,
    16736, 200388, 16757, 185696, 113477, 200071, 121123, 217683, 21442, 68338, 164374, 143341,
    152589, 212808, 200813, 108236]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [168781, 45369, 103111, 141451, 162426, 160944, 89697, 121515, 12918, 108348, 70415, 117745,
    45472, 89777, 50255, 147674, 166329, 68436, 108461, 30660, 162562, 23406, 185916, 49031,
    124600, 153532, 13330, 136817, 121708, 199620, 89917, 180963, 104547, 153100, 185955, 214878,
    182963, 191732, 202244]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [23492, 25399, 55392, 18689, 5505, 13557, 5540, 49169, 71887, 18754, 30778, 23749, 60445,
    134847, 134197, 130517, 50899, 209, 52483, 32518, 17308, 50855, 31677, 19463, 54184, 111218,
    33966, 13741, 46064, 25554, 55745, 5614, 33789, 29766, 55741, 71919, 52823, 5804, 59678,
    95238, 101250, 19443, 55770, 90752, 17476, 17646, 52535, 17269, 120842, 61882, 26048, 62530,
    13907, 38857, 21571, 122148, 50536, 6814, 59551, 33891, 92325, 34629, 25598, 87154, 103750,
    155338, 17447, 97681, 105213, 38883, 819, 34521, 46490, 111256, 166421, 56540, 131378, 52649,
    165455, 55598, 158070, 2956, 78148, 70919, 76874, 25844, 26074, 47174, 34391, 14370, 79997,
    141700, 92484, 154640, 154661, 63008, 115539, 130540, 110637, 108984, 19997, 126931, 62104,
    161129, 47796, 76982, 34897, 66286, 14791, 2041, 126053, 68981, 53561, 179536, 23088, 142020,
    162182, 73803, 155654, 56954, 155717, 77473, 36576, 2901, 77529, 921, 61309, 25891, 945,
    67676, 49711, 183457, 1314, 101998, 91607, 67835, 57006, 207586, 193400, 95523, 46876, 1508,
    120039, 77235, 153873, 22771, 17675, 148015, 15081, 115243, 18120, 40683, 90168, 78440,
    112245, 137474, 112276, 36497, 95564, 79400, 41222, 186731, 42161, 85785, 63601, 159560, 2828,
    127937, 64142, 104829, 143803, 141209, 159639, 68081, 14847, 73519, 166132, 102370, 163088,
    109167, 170834, 2263, 15501, 73919, 61590, 98532, 55073, 42460, 165236, 146208, 223210, 88071,
    193093, 128587, 137943, 116298, 64764, 186512, 121016, 106423, 217097, 182028, 114964, 163968,
    179844, 201103, 179864, 147146, 162637, 100364, 220106, 141561, 79766, 200197, 155237, 75697,
    37995, 192253, 130241, 152412, 108368, 52777, 45527, 117905, 32451, 13398, 13421]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [46004, 17178, 29748, 76474, 38715, 46751, 130983, 59577, 21601, 124990, 121760, 165348, 5687,
    150185, 23928, 155034, 101359, 46626, 30790, 19910, 14977, 102327, 105594, 73079, 5527, 84986,
    49719, 167863, 15008, 63168, 41641, 32016, 164744, 169016, 32050, 23948, 73305, 91375, 98763,
    2851, 80565, 47658, 51978, 180392, 93514, 5195, 16895, 13285]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R09.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo1R09NegZ_c4` for the quad geo1r09neg z case. -/
noncomputable def quadGeo1R09NegZ_c4 : List Nat :=
  [46004, 13525, 49239, 110619, 30725, 62763, 29748, 134738, 38715, 59577, 49371, 46751, 150185,
    1130, 76583, 13893, 5687, 23928, 155034, 51108, 130983, 14977, 165348, 51446, 102327, 73079,
    5527, 84986, 49719, 101424, 15008, 63168, 164748, 97774, 169016, 72407, 32050, 23948, 2053,
    55570, 98763, 80565, 8159, 47658, 42721, 180392, 93514, 105091, 164448, 215412]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, 5, -8) (1, 1, 0)
  quadGeo1R09NegZ_c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [46010, 13525, 17178, 134748, 33675, 55426, 29748, 76474, 59577, 181601, 38715, 29843, 136095,
    19910, 97747, 102327, 62769, 155499, 51273, 63168, 40614, 169016, 32050, 98757, 2851, 63823,
    106246, 3593, 95422, 191805, 93514, 5195, 13285, 200714]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [17076, 46004, 13525, 134748, 29748, 49371, 46751, 76583, 29843, 5757, 46540, 136095, 5687,
    155034, 101359, 52905, 14977, 97747, 5527, 62769, 31568, 19910, 40614, 121901, 148742, 150842,
    73079, 23113, 3593, 42721, 93514, 16508, 5195, 215412, 60386, 13285, 85509]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [13525, 17112, 5505, 46004, 13557, 5527, 49169, 110619, 134197, 130517, 32518, 60445, 136072,
    33752, 209, 18754, 23749, 49239, 46064, 52483, 31568, 55745, 31677, 134253, 33891, 5739,
    25554, 29766, 55731, 55770, 13741, 111218, 30778, 71919, 5757, 62769, 327, 39287, 59551,
    155034, 29748, 52823, 17447, 59678, 49371, 416, 13893, 46507, 76583, 130913, 25827, 103306,
    17269, 49711, 122148, 14389, 6795, 31917, 67672, 30830, 140072, 101455, 87154, 1130, 34391,
    101363, 101424, 26048, 155338, 52649, 61807, 46540, 29868, 164687, 50536, 134318, 6814,
    109285, 56507, 55598, 114225, 163088, 73870, 155716, 2901, 183786, 158070, 77529, 6044,
    150083, 945, 25844, 568, 52535, 92486, 1314, 63008, 108984, 67835, 143635, 98568, 7616, 98595,
    87396, 161129, 97774, 76982, 153873, 7776, 66286, 18120, 2018, 95812, 9225, 126053, 2053,
    121901, 21676, 51231, 55570, 67287, 15299, 173594, 54990, 95350, 68081, 49902, 155072, 77477,
    73079, 15501, 61588, 24070, 97041, 46490, 103750, 7522, 174793, 115539, 167863, 57006, 29957,
    60900, 14640, 26148, 165367, 98024, 207586, 95523, 56684, 115243, 14791, 23938, 73169, 148742,
    94811, 95568, 9315, 127937, 41368, 158319, 73803, 9371, 73518, 137339, 166132, 18290, 20425,
    109159, 91719, 73919, 98532, 153389, 222944, 184981, 137943, 42721, 180392, 69927, 196713,
    156097, 121016, 83043, 182028, 196029, 10847, 179890, 189085, 116826, 206647, 213940, 28410,
    186480, 146778, 186053, 127213, 175103, 171343, 112813, 104952, 130049, 16448, 133080, 48641,
    185575, 16508, 165030, 37893, 201103, 165333, 100364, 220106, 141561, 107877, 37995, 152463,
    221508, 45527, 220201, 85509, 117905, 38628, 13417, 59515]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [23492, 18689, 5540, 71887, 5699, 38715, 134738, 50855, 5614, 33966, 50899, 17308, 46751, 90752,
    25598, 150298, 165348, 51446, 165455, 97681, 34629, 76874, 66025, 47174, 60486, 39236, 51108,
    141700, 183457, 101998, 15008, 77235, 32050, 22771, 148015, 98763, 64142, 143803, 15917, 8159,
    47658, 36576, 57288, 128587, 116298, 179844, 164448, 52777, 32451]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [43, 46031, 18677, 52, 134738, 18689, 38715, 5699, 49332, 153159, 13623, 183774, 71887, 76543,
    25598, 54673, 39456, 81760, 55711, 921, 59845, 76874, 95636, 158179, 165356, 36576, 145079,
    49465, 13982, 150298, 40146, 20014, 103966, 15834, 51446, 53574, 153363, 112109, 51978, 57288,
    80850, 4711, 21257]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [23492, 17076, 71887, 5540, 134748, 50855, 5614, 33966, 50899, 76543, 183770, 46749, 76677,
    29843, 25598, 185997, 19876, 56540, 126931, 63031, 82313, 34629, 47174, 14370, 17646, 87236,
    141700, 101998, 148015, 40675, 2041, 8078, 64142, 116298, 114964, 215078, 108353, 52777,
    129401, 13398]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [23492, 43, 18677, 52, 134748, 153159, 71376, 33966, 5614, 76543, 71887, 183774, 158179, 39456,
    76677, 55711, 25594, 66997, 22429, 921, 46749, 183457, 56540, 63268, 103966, 146091, 82313,
    64142, 165455, 116298, 186024, 53072]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [23492, 17076, 55396, 33675, 13557, 5540, 49169, 71887, 101214, 30778, 13692, 38806, 23749,
    33779, 50899, 32518, 55731, 55745, 19463, 29766, 13741, 29843, 19443, 33966, 144095, 5614,
    50855, 21571, 92304, 5739, 22044, 25878, 1152, 95238, 46507, 181601, 13907, 52823, 136095,
    81857, 327, 34129, 52905, 46626, 17646, 19910, 171089, 6814, 61360, 166421, 87236, 92325,
    24348, 38883, 101293, 111256, 79997, 174765, 34521, 71710, 47174, 122148, 61182, 185997,
    76677, 183465, 33891, 14483, 78148, 25598, 29868, 38973, 26074, 141189, 103750, 56540, 149529,
    62104, 51273, 20012, 131378, 40614, 47796, 115243, 23074, 155798, 97681, 34629, 25891, 34454,
    164687, 76866, 34391, 149508, 154661, 101998, 91607, 110768, 126931, 124974, 97747, 198136,
    120942, 76982, 145836, 153865, 34897, 148015, 66286, 51660, 9225, 63551, 42165, 63601, 23088,
    73519, 66567, 36576, 2901, 124299, 2956, 67473, 32987, 55098, 67676, 49711, 61786, 207586,
    1508, 98100, 78975, 153873, 122902, 63031, 34967, 78442, 95321, 22978, 23001, 77381, 140409,
    82278, 50595, 23060, 112276, 41222, 101822, 186731, 148750, 159560, 161878, 127937, 64142,
    104829, 77129, 141209, 171159, 98830, 41463, 102370, 41500, 155066, 109167, 170834, 63823,
    47141, 23113, 73919, 153389, 54504, 48165, 42460, 66648, 57679, 219843, 157657, 88071, 3593,
    116298, 99330, 161691, 180394, 221023, 158617, 186512, 186259, 134602, 116509, 83090, 138228,
    70170, 32322, 214024, 5195, 147146, 133418, 44736, 220077, 133527, 103045, 117469, 155237,
    124561, 37995, 30602, 94535, 80129, 141005, 152463, 182770, 29269, 38396, 183708, 45527,
    118758, 108819]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [13525, 17178, 5505, 46010, 18689, 134748, 55426, 209, 111222, 60435, 71919, 17476, 62530,
    17308, 25555, 84987, 5757, 61242, 134847, 953, 66025, 50536, 34866, 26211, 52649, 68981,
    55598, 73803, 77473, 9469, 130517, 46490, 25844, 14370, 121713, 128267, 193400, 161129, 95523,
    163050, 46876, 77235, 98757, 179536, 142020, 2851, 64261, 69381, 137411, 2263, 77529, 142278,
    191805, 182028, 93514, 62197, 110995, 147119, 123798, 147171, 100364, 220106, 79766, 170283,
    32451]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [13525, 5505, 134748, 209, 46064, 111218, 60435, 71919, 31568, 29748, 31677, 52483, 103306,
    76583, 130913, 52535, 54184, 17447, 49371, 25554, 5757, 76543, 50536, 130517, 46540, 46603,
    26211, 52649, 126053, 95564, 55598, 73803, 77473, 150083, 46490, 14370, 1314, 174793, 115539,
    161129, 95523, 40675, 68981, 41368, 2263, 61590, 8960, 77529, 182028, 16508, 148846, 165333,
    220106, 79766, 192253, 60386]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [17178, 21528, 46010, 13610, 17190, 13776, 111222, 103306, 61070, 39250, 21945, 5780, 66033,
    17308, 134847, 72187, 19494, 33254, 84987, 120842, 136954, 25555, 66025, 30790, 54095, 110627,
    19997, 163050, 9469, 180221, 34644, 71563, 47704, 25844, 34196, 154641, 174793, 78354, 34866,
    46899, 77235, 136160, 128457, 68981, 98757, 179536, 41919, 9356, 69381, 106202, 94967, 62197,
    145720, 110995, 147119, 96218, 222213, 147171, 100364, 208167, 192158, 133825, 157201, 221890]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [13525, 5505, 17190, 134748, 103306, 111218, 13776, 60435, 31568, 71919, 33254, 76583, 29748,
    52483, 61062, 52535, 39377, 5780, 76543, 134847, 5757, 150083, 136954, 84987, 49371, 23997,
    139298, 30845, 1314, 154641, 174793, 26211, 68981, 77477, 46540, 97554, 17405, 19928, 14250,
    47704, 60665, 54095, 31300, 68798, 161129, 34866, 46899, 197930, 98757, 41919, 73803, 69381,
    9469, 110923, 94967, 128587, 30536, 27992, 184773, 110995, 96218, 165333, 100364, 85753,
    200381, 60386, 221890]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [23492, 13525, 17076, 5505, 49183, 71887, 134748, 60435, 23749, 111218, 32518, 101214, 54184,
    52483, 97297, 30778, 103306, 31568, 33789, 71919, 29748, 61062, 33966, 5614, 29843, 46603,
    76583, 52823, 62769, 5757, 105167, 46507, 181601, 136095, 35029, 30826, 122148, 183770, 49371,
    52535, 30845, 25550, 1152, 136443, 134318, 134253, 76543, 25594, 47174, 63007, 50536, 101424,
    56540, 1314, 47796, 150083, 46540, 24348, 17405, 19928, 22044, 72316, 171089, 87236, 174764,
    76677, 19876, 149508, 67835, 161129, 26211, 40614, 146095, 155635, 29868, 34454, 14250, 97669,
    26074, 49711, 96068, 193255, 15541, 185997, 183457, 154641, 174793, 101998, 7380, 153865,
    52649, 51660, 81326, 126053, 95564, 126083, 82313, 135196, 73534, 47100, 41481, 77477, 77528,
    25891, 79123, 31300, 108984, 91605, 46918, 15625, 34897, 18120, 73169, 125979, 9593, 9225,
    122165, 121901, 101822, 42165, 41876, 67287, 90667, 8078, 99079, 95582, 64142, 150842, 41360,
    95350, 164800, 85174, 141930, 119990, 73803, 73518, 114249, 18290, 41500, 56919, 183786,
    191975, 61588, 153391, 8960, 99251, 82922, 116298, 180394, 10257, 134602, 30536, 219867,
    71493, 186016, 120336, 163969, 94349, 179349, 37893, 215078, 165333, 220077, 180693, 107877,
    85753, 125206, 206010, 221508, 29269, 38388, 108353, 52775, 45527, 219372, 220201, 70533,
    60394, 165872, 183299, 204772, 140315, 212318]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [13557, 50899, 55745, 18754, 130517, 13741, 29766, 5739, 25554, 95238, 5540, 209, 46064, 55731,
    101359, 130913, 50855, 31677, 327, 17447, 155034, 52905, 17646, 14271, 103750, 6814, 33891,
    92325, 164687, 38973, 34391, 46749, 115293, 68981, 95698, 2901, 38806, 34521, 46490, 67676,
    127227, 19910, 115539, 110768, 126931, 57006, 207586, 95523, 131378, 76982, 153873, 66286,
    2041, 41222, 63601, 119707, 104829, 159639, 73079, 32987, 184981, 27785, 137943, 42721, 83043,
    182028, 165030, 201103, 220106, 37995, 152463, 215412, 85509]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [17112, 13557, 52, 153159, 5527, 55745, 110619, 130517, 13741, 136072, 29766, 46064, 17447,
    5739, 130913, 33891, 327, 14270, 55731, 31677, 140064, 101455, 59551, 209, 19559, 92325,
    31917, 164687, 13982, 55975, 34391, 60665, 103750, 6814, 145020, 109285, 95698, 56507, 2901,
    120147, 17269, 6044, 54673, 46490, 155034, 18016, 46749, 127219, 49718, 111256, 115539, 57006,
    207586, 95523, 76982, 2041, 94811, 127937, 61807, 64218, 102370, 8185, 27787, 137943, 201103,
    220106, 37995, 5421, 85509]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [33675, 13557, 49293, 50899, 29766, 13784, 13741, 13692, 5739, 84987, 33254, 55731, 95238,
    50855, 81185, 34391, 23997, 34406, 127227, 52905, 34866, 97554, 945, 164687, 38973, 55975,
    46749, 60665, 17646, 119579, 103750, 51273, 20012, 131378, 153873, 32657, 180285, 2901, 38806,
    327, 14483, 25611, 54673, 47704, 71710, 139298, 6814, 39377, 54095, 68798, 110768, 126931,
    207586, 124974, 76982, 78317, 115243, 63601, 197930, 127937, 171159, 102370, 110500, 36576,
    63823, 47141, 9461, 181907, 213852, 27992, 165030, 16650, 183708, 108608]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [17112, 52, 153159, 5527, 158130, 17269, 136072, 81185, 101359, 168430, 13784, 5766, 39247,
    101407, 130913, 19559, 127227, 55882, 101455, 70889, 31917, 97554, 945, 13982, 55975, 60665,
    52905, 145777, 68798, 51273, 20012, 32657, 95698, 20925, 120147, 38806, 6044, 14483, 54673,
    46490, 47704, 155034, 18016, 46749, 49718, 6814, 50471, 26242, 163068, 136160, 197930, 51843,
    82348, 153363, 82497, 137943, 122395, 27992, 109935, 16650, 5421, 152716, 108608]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [13525, 17112, 5527, 52, 46030, 61762, 13577, 94621, 88, 60445, 17418, 17269, 103306, 22555,
    153159, 52483, 157467, 183770, 134197, 13893, 110457, 223, 136072, 61113, 31568, 14061, 61002,
    55723, 71937, 306, 134235, 25542, 134253, 17434, 81760, 70713, 101359, 166352, 31326, 150091,
    32811, 54673, 134789, 13982, 35029, 54580, 127219, 144188, 127920, 95636, 568, 76583, 17501,
    49332, 114798, 53288, 25594, 19928, 39407, 25891, 25715, 170715, 101455, 39608, 47166, 134296,
    5860, 79123, 155034, 148447, 101382, 34316, 174764, 1222, 31917, 39106, 17405, 29864, 6612,
    130913, 49718, 61893, 97669, 149007, 5965, 14270, 101424, 154536, 6502, 134258, 6734, 46490,
    1130, 63007, 131034, 185997, 19808, 147821, 46749, 54517, 96068, 14277, 6044, 145002, 80778,
    15662, 144470, 40289, 70889, 101665, 111638, 110637, 118153, 26265, 62138, 2466, 150492,
    102134, 19088, 101775, 131251, 98121, 181701, 66143, 72644, 52649, 153890, 96285, 73094,
    23118, 60591, 20092, 2349, 31992, 175440, 167859, 35050, 154316, 96312, 126925, 14640, 155560,
    129567, 34854, 105318, 122657, 193275, 102198, 73169, 66154, 188274, 203773, 122165, 21666,
    20366, 32711, 73760, 36553, 140817, 131462, 90667, 41360, 95350, 63707, 165455, 162585, 90987,
    56507, 41518, 60091, 137387, 73592, 153352, 8185, 134533, 183786, 110784, 22198, 91719, 57288,
    51547, 32256, 95869, 23125, 78471, 24070, 168952, 149514, 29947, 61412, 56237, 114067, 54398,
    32848, 150452, 129547, 211908, 2462, 98065, 77226, 31868, 20254, 77966, 9531, 168533, 148039,
    47844, 150557, 41717, 8352, 135863, 7952, 111816, 183485, 166650, 15299, 2800, 161878, 2197,
    51843, 95698, 68081, 47541, 121381, 158319, 119990, 64193, 47598, 131592, 57409, 61588,
    153391, 22692, 98550, 141740, 61992, 154339, 177277, 54876, 68814, 159493, 162274, 161153,
    164728, 2840, 73518, 51934, 73870, 149607, 53658, 197182, 145106, 96441, 146158, 161911,
    186417, 192442, 128252, 194254, 204136, 128557, 213478, 206976, 189906, 193558, 156097, 64789,
    93437, 196504, 48226, 153402, 183964, 204632, 197357, 205715, 126445, 169393, 175832, 106549,
    30536, 175023, 106575, 180454, 132478, 116518, 43195, 123266, 119325, 138228, 186024, 3899,
    184019, 184032, 184063, 145549, 182106, 186757, 16260, 132595, 180502, 36762, 43418, 205747,
    163592, 209924, 80850, 160162, 10888, 185210, 88698, 112850, 77627, 211304, 37061, 16448,
    176899, 125708, 4771, 4797, 125694, 184144, 154807, 112929, 205317, 92031, 196230, 163969,
    5017, 220370, 184195, 133319, 216737, 180182, 160712, 89290, 182502, 172965, 172990, 29032,
    23247, 216025, 173769, 167465, 173066, 205903, 107877, 75630, 30571, 125591, 217931, 205946,
    75739, 184282, 177938, 89601, 165121, 140587, 12546, 156956, 202654, 133781, 164422, 206010,
    206026, 201970, 216144, 152716, 218483, 196371, 220724, 76149, 76199, 165962, 197103, 181046,
    206475, 204738, 184348, 220201, 70533, 147727, 23406, 16895, 13100, 60394, 215128, 214461,
    153506, 65752, 174397, 101049, 121708, 124126, 76333, 101082, 84892, 211623, 168332, 192092,
    175433, 168801, 23904, 153560]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -1, -2) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [43, 5505, 18677, 50274, 22429, 46004, 49169, 134738, 111218, 187361, 80194, 29779, 17447, 5699,
    49258, 150012, 55711, 59551, 19397, 71919, 13706, 31677, 13929, 33392, 110619, 158179, 19683,
    31510, 150068, 130830, 416, 18754, 30099, 15516, 34047, 30845, 62769, 59845, 46540, 6640,
    110342, 52535, 186097, 59678, 49371, 6029, 19632, 30830, 53369, 153221, 23977, 1309, 67772,
    144833, 39456, 134318, 17658, 6810, 79384, 29748, 60486, 1280, 1210, 97628, 105429, 153363,
    145079, 36600, 8237, 5928, 66997, 33599, 19631, 61077, 136443, 34227, 1314, 108984, 96867,
    26534, 7545, 180230, 82140, 57006, 68865, 162949, 126949, 8285, 111756, 126994, 101743, 50493,
    7419, 162902, 40268, 115661, 109016, 146091, 128154, 9225, 54950, 80817, 85679, 112109, 2901,
    79043, 3000, 46720, 34454, 25214, 72102, 49711, 50471, 7522, 114022, 174793, 63251, 103521,
    70843, 67835, 29957, 60900, 86610, 140749, 165367, 98595, 87396, 34844, 154329, 1728, 1765,
    17781, 129569, 199069, 86549, 20014, 97774, 98089, 72415, 86166, 86009, 72749, 118872, 56684,
    129943, 18120, 14791, 15129, 32933, 23938, 7089, 56323, 122237, 41652, 143736, 200134, 9031,
    141237, 164853, 2053, 17880, 105983, 95568, 22890, 77458, 51497, 82497, 21685, 2322, 97041,
    110906, 87995, 191367, 191376, 151117, 209086, 119305, 209761, 181680, 71292, 53830, 196029,
    43286, 213533, 163542, 151479, 125515, 215559, 10843, 151742, 142622, 194603, 205629, 206647,
    142733, 104952, 99953, 21257, 179772, 187329, 80945, 194104, 195316, 123763, 16586, 176506,
    184847, 133470, 205134, 144307, 181146, 38186, 154853, 65125, 12607, 221508, 135575, 179237,
    124456, 180963, 13417, 59515]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 33654, 13557, 13741, 46064, 13623, 33664, 327, 76543, 38715, 141148, 49465, 84963, 71935,
    2982, 26048, 109285, 25454, 23749, 921, 1243, 30808, 187406, 26120, 141745, 2018, 15834,
    79457, 155716, 20037, 98532, 24048, 127166, 174549, 48641]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [33654, 33664, 25454, 13623, 61860, 33752, 141148, 19408, 50880, 78120, 101396, 33726, 71935,
    150037, 6526, 17698, 95472, 39036, 141745, 17518, 49465, 97690, 150185, 17378, 945, 96851,
    30808, 66025, 39016, 39147, 175519, 39161, 103653, 207586, 7054, 17809, 72879, 159598, 79457,
    183499, 98532, 53632, 64653, 143376, 216199, 193029]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 13557, 5614, 32518, 76543, 141148, 95451, 25452, 101396, 153721, 33752, 23749, 23791,
    53618, 2982, 85629, 30808, 175519, 52823, 6526, 109285, 24812, 71935, 67916, 1243, 26074,
    66025, 34391, 72316, 55810, 19660, 187406, 26120, 103966, 2018, 57329, 79457, 2174, 64142,
    85082, 155716, 98532, 24048, 117179, 216199]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [33654, 18716, 13557, 158130, 33664, 25452, 76543, 141148, 19408, 17698, 71935, 49465, 2982,
    23723, 78120, 175519, 115478, 39708, 174103, 24142, 97690, 49662, 90521, 22155, 51122, 17809,
    19115, 155716, 24048, 64653, 117179, 95172, 143376, 216199]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 33654, 50274, 18716, 5505, 22429, 49169, 33664, 134748, 141148, 71921, 33789, 19397, 49258,
    118845, 19408, 61860, 59551, 110619, 97320, 153175, 13929, 33392, 115478, 76623, 29748, 17698,
    150037, 67772, 144833, 167900, 6640, 186097, 15518, 19632, 34047, 71819, 150068, 61077,
    136443, 134318, 153221, 31510, 97690, 22046, 30830, 51122, 150012, 78120, 59845, 49662, 46540,
    153260, 6029, 39147, 18016, 39708, 30845, 126949, 109285, 79388, 153361, 79041, 13956, 19631,
    90521, 150143, 180226, 8285, 126994, 130156, 86551, 20192, 26430, 115637, 67051, 9212, 81334,
    9229, 35503, 2680, 3000, 8197, 8961, 24142, 95225, 54652, 55448, 96851, 72102, 33599, 39016,
    49711, 53369, 34227, 50471, 61396, 114022, 174793, 105256, 26534, 7545, 103521, 56576, 57006,
    60900, 9484, 87396, 1728, 1765, 129569, 199069, 47313, 20014, 97774, 86009, 17809, 118872,
    129943, 18130, 169036, 15129, 40283, 128418, 23948, 7089, 52855, 41652, 41054, 73188, 200134,
    141237, 145406, 2053, 53401, 105983, 51243, 188173, 145079, 171535, 32976, 3011, 64653,
    151117, 175817, 221380, 151282, 104576, 151305, 206716, 163542, 151479, 10843, 33070, 194603,
    168641, 142733, 104952, 99953, 123589, 21257, 151885, 158911, 194104, 120542, 208151, 12370,
    100764, 152432, 154853, 65125, 143376, 135575, 89722, 29419, 124456, 180967, 202829, 25107,
    216199, 182964, 191732]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [17178, 46004, 29779, 17447, 134168, 46245, 49465, 111218, 31677, 17952, 71919, 187361, 80194,
    1210, 34022, 33726, 67638, 39036, 115661, 2095, 150185, 56029, 17378, 34454, 30808, 1280,
    6010, 23567, 59619, 6546, 23977, 144980, 141745, 72749, 56684, 146091, 79457, 2901, 36600,
    191376, 180042, 221527]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [158130, 46004, 46245, 29779, 17447, 49465, 31677, 134168, 17952, 62411, 141529, 80687, 1210,
    34030, 153769, 126845, 33704, 33726, 150185, 136973, 79107, 59617, 56029, 67917, 17378, 1280,
    6010, 23567, 54073, 5946, 39036, 110188, 55853, 6546, 22502, 26361, 162511, 82146, 112189,
    57405, 174918, 120227, 221527, 167535, 156928, 108697]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [158130, 29779, 17447, 49465, 31677, 76543, 33704, 187361, 62411, 1210, 22155, 1280, 39036,
    165618, 136973, 19799, 109016, 161209, 93009, 36600, 18728, 67917, 34454, 101548, 23567,
    54073, 5946, 191057, 22502, 3038, 26361, 32933, 146091, 186686, 129957, 155716, 169434,
    142622, 74275, 187329, 95172, 171430, 38186, 183676]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [158130, 31464, 134168, 33726, 134994, 33704, 178, 76543, 62411, 141529, 17952, 80687, 165618,
    22153, 34030, 153769, 150245, 18790, 13784, 54073, 79107, 59617, 19799, 57405, 17378, 101548,
    23567, 5946, 15541, 6546, 122653, 22502, 189716, 136168, 59961, 15270, 146091, 30042, 69007,
    186686, 106013, 24778, 51497, 51533, 35681, 221527, 108697, 191869]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [5505, 158130, 49183, 23723, 111218, 33789, 134748, 5614, 77912, 19393, 22570, 59570, 33966,
    19559, 25452, 121247, 85629, 13842, 13784, 29847, 17698, 31510, 62769, 76543, 95451, 26074,
    167900, 49662, 34556, 72316, 136443, 17757, 186097, 29748, 22155, 31813, 49371, 18016, 55882,
    60665, 136095, 52535, 153221, 55975, 95250, 1152, 34454, 91325, 66997, 50936, 134318, 110342,
    15541, 87236, 31300, 24580, 30113, 50536, 65998, 19876, 61392, 108984, 66161, 113861, 130156,
    191874, 161129, 40258, 46985, 78001, 15222, 57056, 79384, 99079, 153363, 93009, 174103, 2982,
    35664, 46540, 22044, 49711, 50471, 56540, 26242, 94842, 7545, 8995, 91262, 102085, 79256,
    101743, 41000, 180250, 19115, 169038, 122237, 41652, 162789, 143734, 112203, 24599, 91734,
    15278, 146091, 105983, 8637, 161209, 54958, 72985, 64142, 172005, 22890, 20925, 18290, 137537,
    47134, 193431, 20425, 82497, 35709, 22674, 114022, 174793, 67835, 82140, 140749, 165367,
    87396, 154329, 20014, 46876, 124194, 174810, 15625, 32067, 15129, 54880, 73188, 141237,
    114863, 105867, 19146, 118910, 82313, 150861, 192420, 47567, 41454, 87032, 136838, 155716,
    51497, 120147, 27520, 42274, 61606, 159086, 187493, 151117, 175815, 132198, 71292, 16092,
    181267, 151282, 120336, 21215, 184512, 165910, 106771, 163542, 91017, 91037, 192331, 142622,
    205629, 74275, 206647, 142733, 151885, 180585, 211815, 187329, 117179, 100164, 187303, 184563,
    100230, 187010, 184597, 191240, 165333, 176506, 160745, 198073, 205134, 16650, 139752, 219266,
    90863, 110446, 181146, 171428, 38186, 202201, 154866, 133758, 108038, 59240, 214576, 221508,
    192932, 144067, 89722, 200283, 29403, 29419, 219372, 12995, 173367, 32385, 209009, 118944,
    50790, 165872, 183299, 136831, 180963, 216199]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [23492, 43, 13586, 50274, 18677, 22429, 55380, 23749, 13557, 153721, 187361, 150012, 59551,
    32518, 17447, 71376, 144833, 52823, 71887, 30099, 1280, 46507, 30845, 39456, 23791, 71919,
    850, 1210, 97628, 76677, 1314, 57006, 131152, 145020, 55711, 31677, 25214, 60486, 15518,
    19584, 183457, 96867, 26534, 26120, 180230, 162902, 56323, 128154, 57329, 2053, 32166, 95568,
    3000, 8961, 110906, 87995, 191367, 191376, 116298, 53830, 220106, 158485, 37987, 143376,
    147628, 13417]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [33654, 43, 50274, 22429, 19408, 49258, 59551, 17447, 187361, 71935, 31557, 13929, 71919, 55711,
    134994, 141138, 31677, 19683, 97690, 62411, 67772, 150068, 115478, 110619, 17514, 6088, 34047,
    144833, 101225, 19799, 35503, 18754, 29779, 30099, 13956, 1280, 1210, 6029, 19631, 39147,
    30830, 90521, 34227, 126949, 109016, 9202, 24142, 97320, 153260, 15518, 61077, 6640, 51122,
    26534, 180230, 57006, 22502, 8285, 1728, 47313, 129943, 40283, 56323, 3000, 32976, 8197, 8961,
    110906, 191376, 64653, 221380, 169434, 194603, 168641, 99953, 37987, 154853, 143376, 219547,
    135575, 62363, 124456, 111208]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [23492, 13586, 55380, 21962, 30778, 18785, 17076, 31059, 153721, 71887, 187361, 50803, 81185,
    30099, 101225, 168430, 97297, 13929, 39247, 22576, 122148, 189682, 85022, 110619, 97554,
    33281, 47704, 67772, 46507, 52823, 23791, 183457, 24348, 30826, 183410, 80231, 150143, 51122,
    105397, 14726, 64016, 95582, 9445, 95227, 72299, 56033, 15518, 68798, 148358, 180230, 34897,
    136168, 148015, 21764, 47401, 15208, 57329, 145958, 127936, 73475, 85679, 55598, 73489, 73534,
    47102, 41481, 15461, 3000, 8960, 64347, 166402, 191376, 116298, 136646, 163336, 184659, 77760,
    49031, 221888, 124600, 16948, 62363, 101123, 111208]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [23492, 50274, 22429, 21962, 59551, 50803, 17076, 31557, 31059, 130767, 81185, 135039, 39247,
    153769, 46188, 17514, 13734, 25525, 6260, 81663, 85022, 22578, 168430, 183410, 13956, 153260,
    30830, 21998, 148974, 72346, 183457, 34866, 115637, 98133, 110619, 97320, 71921, 95225, 72102,
    47704, 56033, 39147, 122148, 149275, 19799, 51122, 164831, 40034, 26534, 70842, 14726, 136168,
    47830, 35503, 97297, 15518, 5946, 145777, 68798, 180230, 56590, 47313, 97774, 1523, 129943,
    40283, 59926, 2680, 35580, 189729, 145958, 127936, 22867, 141916, 73475, 73534, 9378, 27263,
    15897, 128174, 131818, 24778, 15461, 2311, 221380, 136218, 116298, 153410, 189357, 120601,
    135575, 184659, 174372, 62363, 124456, 111208]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [43, 33654, 21962, 5505, 22429, 158130, 134748, 134994, 30734, 31557, 33779, 46083, 141138,
    76543, 59551, 17698, 71921, 33704, 17514, 97320, 19408, 115478, 47704, 34047, 76623, 150220,
    165618, 59617, 29748, 62411, 101225, 167900, 150068, 19632, 30830, 22153, 61077, 153769,
    136443, 15541, 13784, 15518, 90521, 134318, 139275, 153221, 153260, 6088, 21619, 19799, 51122,
    6746, 101548, 13956, 26074, 54073, 23575, 22044, 18016, 53369, 79107, 19876, 126949, 125962,
    153363, 97690, 49662, 14157, 66997, 55975, 6029, 39147, 6987, 61392, 114022, 67817, 26534,
    180226, 8285, 1728, 189716, 35746, 96987, 15129, 59788, 106013, 15461, 51533, 35681, 71074,
    95225, 72102, 33599, 5946, 61257, 174793, 105813, 164831, 94842, 70842, 56590, 22502, 77945,
    8995, 9484, 15044, 91262, 92426, 140749, 80270, 154329, 1765, 130156, 191874, 15625, 136168,
    18998, 129943, 115637, 180250, 40283, 128418, 23948, 7089, 56323, 15208, 143736, 112203,
    109285, 9229, 35503, 79388, 157506, 2713, 105983, 136182, 32166, 73409, 115707, 18210, 129957,
    24778, 193431, 51497, 174103, 55073, 8197, 54453, 24142, 169134, 61606, 187493, 64653, 151117,
    175815, 221380, 104576, 106700, 123337, 91017, 10843, 161302, 194603, 168641, 205629, 191577,
    74275, 179484, 195688, 99953, 151885, 180595, 117179, 48885, 78079, 12370, 120601, 143376,
    62363, 124456]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [50274, 33664, 19397, 49183, 18716, 17447, 186097, 31813, 81779, 72346, 33392, 31300, 59845,
    67772, 32933, 93009, 2982, 8961, 34454, 39016, 39708, 150143, 7545, 57006, 26430, 169036,
    67051, 41652, 73188, 59926, 144853, 57056, 141237, 9212, 161209, 36302, 151282, 163542,
    141597, 33070, 142733, 180585, 171428, 38186, 135575, 89722, 29419]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [50274, 32681, 33664, 19397, 18716, 50803, 49183, 5652, 59596, 46188, 72346, 49632, 33392, 178,
    18790, 23567, 67772, 30845, 6546, 131106, 150012, 54652, 59845, 150037, 39089, 30113, 39016,
    5973, 39708, 57006, 56383, 26430, 7077, 169036, 67051, 35263, 41652, 59926, 59961, 8476, 9212,
    81334, 53401, 57405, 171535, 151282, 33070, 116868, 37921, 75901, 167488, 135575, 29419,
    108697, 191869, 101184]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32681, 19393, 49183, 5652, 50803, 186097, 49632, 59596, 97289, 46188, 6260, 31813, 33966,
    13734, 168493, 31300, 91325, 5973, 131106, 57056, 63893, 50351, 81185, 34454, 30113, 49683,
    14506, 72316, 129919, 39708, 6168, 7545, 101564, 125480, 97778, 7424, 169038, 32933, 54880,
    59926, 59961, 81334, 118910, 161209, 189729, 54958, 93009, 27520, 159086, 163542, 141597,
    116619, 91037, 171428, 133758, 135575, 191869]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [32681, 19397, 18716, 18790, 46188, 50803, 49632, 59596, 19524, 17251, 97289, 6260, 5652, 17282,
    168493, 68498, 129919, 134216, 178, 52816, 131106, 7077, 18754, 54652, 81199, 150037, 39089,
    30113, 67773, 49683, 14506, 72316, 39708, 101564, 57006, 7302, 191294, 32933, 35263, 166672,
    59926, 131672, 59961, 141237, 63893, 150576, 57381, 51799, 189729, 48092, 68175, 141597,
    116619, 167488, 171428, 135575, 191869]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [17076, 55380, 46030, 61762, 49293, 103306, 111218, 50803, 33789, 17942, 38806, 97297, 61860,
    13784, 101214, 25452, 32482, 180221, 61006, 86124, 5766, 84963, 31568, 72187, 144095, 134847,
    31326, 29779, 5780, 29843, 61062, 33254, 150091, 97554, 79038, 78120, 34556, 39287, 6640,
    14483, 67916, 17405, 54803, 5860, 149007, 79123, 6126, 46507, 6260, 53367, 79106, 185997,
    87236, 25550, 47704, 71710, 17595, 30826, 130550, 25928, 25878, 6612, 110342, 51029, 60871,
    25713, 96056, 52823, 24197, 34613, 78859, 23791, 50390, 168430, 136095, 181601, 80215, 147813,
    127227, 65925, 141680, 39777, 178407, 101293, 81888, 34078, 52905, 53124, 24348, 14250,
    101407, 105397, 110627, 105277, 122805, 207586, 118872, 20609, 122902, 144470, 145288, 68798,
    119724, 145803, 26120, 67835, 126931, 90487, 1474, 86551, 34866, 7725, 86009, 136160, 72793,
    7807, 46985, 70889, 149508, 67817, 148358, 111925, 49772, 66009, 51273, 35066, 111742, 7302,
    126987, 51613, 47318, 164719, 96998, 40614, 159432, 120942, 148377, 7401, 72776, 18120, 51660,
    122237, 54880, 150557, 20684, 118172, 202930, 20028, 63521, 125860, 9229, 175592, 2706,
    164780, 64049, 148742, 161153, 186651, 90667, 206526, 131644, 176866, 21005, 181662, 154641,
    56601, 165367, 7656, 54842, 86573, 76911, 26305, 113861, 98024, 129574, 96987, 81210, 145836,
    78975, 31868, 180254, 191294, 90099, 162789, 161844, 137310, 57056, 164853, 9071, 139337,
    119664, 112027, 27441, 141884, 52569, 20825, 81326, 32657, 61534, 166080, 92889, 189729, 8078,
    77088, 8719, 30315, 41980, 47102, 60090, 102406, 114262, 114281, 136607, 32550, 166700,
    155716, 140835, 181012, 124299, 61565, 22187, 9445, 8960, 77528, 51248, 95505, 143696, 59916,
    98100, 148015, 63857, 148017, 148035, 36393, 122694, 23001, 158383, 36015, 126022, 145929,
    8591, 64016, 41222, 105727, 53408, 30860, 47519, 24693, 63679, 197151, 64134, 15334, 77129,
    126160, 85082, 22882, 119990, 115919, 73534, 8768, 24046, 114249, 87820, 98885, 105762, 93009,
    134533, 120147, 36275, 170834, 47141, 55043, 91719, 57288, 87766, 77508, 32256, 42066, 7592,
    81285, 95321, 110816, 149583, 150404, 63569, 64039, 8682, 197930, 26883, 31140, 59830, 47598,
    111871, 54461, 149628, 123014, 216574, 215490, 42302, 131912, 171230, 127989, 131974, 143832,
    181782, 22212, 180357, 178215, 181798, 181811, 27558, 146197, 120170, 204123, 57679, 114883,
    168579, 9903, 87994, 181907, 161911, 191110, 204273, 175815, 143846, 127293, 174004, 106270,
    181941, 132225, 120227, 181955, 52063, 206990, 94967, 116317, 213496, 213852, 189933, 163336,
    116340, 66727, 64789, 159930, 128632, 83014, 48219, 127489, 181996, 16084, 48267, 182006,
    134583, 213726, 192514, 134602, 48297, 106549, 122395, 27992, 99678, 83090, 158324, 184019,
    71320, 120336, 146558, 21215, 181062, 10527, 182106, 36645, 16224, 196512, 149477, 57950,
    55255, 48400, 191511, 179599, 95027, 142488, 10669, 126482, 220429, 166472, 146633, 178730,
    126512, 182133, 221869, 182153, 178755, 88622, 175658, 28287, 134936, 186045, 4261, 10847,
    33068, 178804, 28377, 186082, 156465, 200162, 213361, 79709, 182275, 62732, 104252, 107273,
    180587, 180595, 188772, 185465, 180042, 194703, 37241, 157880, 37304, 124341, 121908, 212066,
    176629, 75035, 44241, 212471, 129016, 182335, 107428, 182378, 175165, 139600, 37551, 58574,
    179817, 179836, 143971, 37605, 44573, 133181, 177093, 177816, 37784, 182431, 100230, 149062,
    84004, 110430]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [194104, 182474, 96218, 138762, 148612, 28943, 171390, 33143, 156768, 133418, 222213, 180693,
    81081, 205134, 25365, 78656, 165190, 191127, 156810, 182489, 182502, 173754, 206421, 103045,
    109935, 84175, 16650, 58851, 182528, 118605, 19296, 5363, 182561, 182591, 182601, 158007,
    182620, 125206, 140968, 200381, 80480, 181146, 48950, 180812, 123944, 133758, 154579, 60342,
    114541, 12607, 147518, 177998, 108068, 122519, 59104, 182767, 182789, 12690, 45280, 182812,
    140650, 200813, 120659, 45369, 214958, 129337, 29223, 38396, 103111, 133888, 182832, 52990,
    215940, 38503, 183229, 76149, 216173, 129852, 204721, 165966, 143520, 206473, 204738, 157201,
    182848, 216187, 182874, 183725, 201138, 49031, 153516, 175411, 198644, 70594, 16956, 204772,
    71344, 193005, 186434, 89917, 181228, 168312, 62499, 182925, 104547, 62520, 214445, 90014,
    140315, 108846, 182963, 38680, 67558]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [23492, 16, 49169, 60429, 17190, 13610, 21528, 55396, 13692, 33765, 77912, 18785, 21912, 187361,
    71887, 5614, 134184, 31556, 59564, 76543, 31510, 136954, 55745, 19494, 135016, 94621, 22570,
    19443, 157465, 33966, 25555, 84987, 29825, 136417, 54580, 148467, 19660, 19812, 95283, 81857,
    167848, 80231, 209815, 54095, 13741, 72013, 154538, 166421, 183465, 77920, 34744, 122148,
    128353, 80699, 90127, 153221, 71563, 49412, 17646, 39377, 85022, 34454, 68693, 29927, 61200,
    5965, 34129, 136443, 46899, 78148, 81199, 97584, 1261, 38973, 22044, 130830, 42081, 20012,
    46887, 148686, 77226, 1508, 81259, 7419, 69381, 77477, 98475, 92325, 34629, 61309, 25594,
    25891, 1152, 34323, 34644, 53230, 1569, 26074, 47174, 50936, 77881, 148447, 53048, 61396,
    128267, 66169, 97747, 198136, 72547, 63209, 178479, 162940, 141248, 146095, 166638, 51410,
    105983, 186731, 159639, 36576, 2956, 23113, 47166, 992, 25611, 34521, 72148, 60889, 54120,
    50457, 124189, 56540, 39904, 96867, 61786, 110768, 101516, 63289, 26257, 119757, 124974, 7380,
    55565, 153865, 166386, 34897, 145872, 149974, 128457, 131255, 135326, 144449, 105493, 66154,
    181360, 146013, 24633, 8505, 129607, 24650, 155777, 121887, 2041, 52683, 53510, 148735,
    155885, 161878, 98757, 69009, 23088, 8734, 91377, 119222, 105946, 73489, 15380, 102370, 97797,
    49951, 47134, 102476, 66567, 162317, 79043, 98498, 24812, 32987, 27520, 106043, 55098, 54504,
    157629, 172125, 128587, 116298, 180394, 221023, 159116, 206499, 211214, 172306, 3899, 4992,
    164075, 148848, 166038, 166054, 147171, 100364, 181254, 188721, 117469, 147363, 75589, 187083,
    75733, 152419, 212808, 170696, 29269, 79866, 183708, 208306, 89809, 221890, 100957, 23437,
    198805, 209475, 104536, 53176]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [5540, 31495, 33675, 55741, 25410, 54250, 166502, 50899, 23749, 30778, 327, 589, 22549, 164687,
    46426, 140703, 97581, 6814, 61360, 111248, 50870, 13907, 153721, 5739, 850, 53099, 38883,
    108945, 66033, 6717, 13706, 34406, 66025, 95238, 30790, 115243, 119196, 21945, 121247, 29805,
    33891, 39048, 134288, 67588, 19584, 18005, 79183, 46768, 95669, 137161, 47796, 76982, 40235,
    77235, 153873, 76735, 34967, 82278, 98747, 78460, 105919, 36600, 73919, 49616, 66648, 106202,
    27817, 129649, 186512, 175015, 83115, 147119, 180182, 147146, 124561, 86977, 94537, 141005,
    16736, 214878]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [19393, 5540, 33675, 134748, 25410, 166502, 50899, 23749, 60435, 62769, 23997, 140703, 30778,
    6582, 6814, 6717, 153721, 5739, 5757, 850, 30099, 60665, 15541, 121247, 29805, 13706, 24328,
    34406, 49365, 26211, 122990, 127791, 119196, 327, 19928, 134288, 30790, 14973, 54128, 54709,
    46876, 104769, 47796, 54876, 153873, 15662, 34967, 141860, 60044, 98747, 180285, 2197, 36600,
    73919, 78467, 27817, 175015, 96497, 184597, 147146, 208888, 129267, 65342, 124600, 183299,
    202430, 13330, 214878]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [5540, 31495, 33675, 140024, 13537, 17313, 141653, 49159, 50899, 54250, 13812, 589, 46426,
    22549, 97581, 850, 874, 155399, 108945, 46768, 97650, 66025, 5949, 14506, 30790, 111248,
    47220, 47362, 119196, 69303, 19431, 46448, 52893, 72109, 67588, 17729, 34782, 19584, 1210,
    18005, 85836, 14973, 95669, 137161, 39956, 104769, 144376, 40235, 76735, 34967, 113882,
    137477, 60044, 17887, 98747, 78460, 40858, 36600, 69597, 106202, 198909, 129649, 11895,
    148301, 84223, 125601, 94537, 65342, 13330, 214878]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [31247, 19393, 140024, 13537, 49159, 17313, 23749, 141653, 50899, 46426, 55781, 158130, 97581,
    19431, 874, 155399, 14506, 60665, 177285, 47362, 134288, 24521, 47220, 98747, 119196, 19547,
    46448, 72109, 50417, 17729, 34782, 18005, 31300, 14973, 137161, 39956, 104769, 76964, 40235,
    98979, 76735, 137477, 27147, 60044, 73351, 78452, 69343, 56919, 102424, 24070, 69597, 198224,
    27817, 199143, 129649, 196726, 11895, 133350, 147376, 148301, 84223, 65342, 100800, 147596,
    206046, 220114, 124600, 183299]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [23492, 5527, 55396, 19393, 21962, 18785, 60435, 25420, 71887, 77912, 94621, 187361, 134748,
    158130, 130747, 62769, 150028, 17698, 59564, 5614, 59598, 155349, 52483, 136954, 76543,
    121245, 70713, 22578, 60665, 153756, 39474, 39247, 72021, 54673, 23997, 122148, 157467, 46576,
    80231, 81663, 34129, 49412, 80699, 33966, 34406, 29868, 22436, 46490, 50936, 17646, 183457,
    81185, 47174, 154538, 166366, 68622, 136443, 15541, 25594, 1243, 1152, 34454, 19928, 19714,
    53230, 49365, 30113, 34277, 87212, 54095, 85022, 31300, 66169, 34629, 25891, 46540, 5965,
    113762, 61392, 63211, 19812, 33281, 72316, 134318, 153221, 19876, 20092, 22674, 122244,
    180230, 22053, 128372, 46899, 77226, 14726, 110654, 34897, 73169, 78001, 72985, 49662, 26074,
    22044, 53048, 174793, 31992, 82140, 101516, 168882, 20012, 46876, 148686, 104769, 7380, 81259,
    102134, 61443, 18998, 103793, 181701, 112203, 80002, 141860, 174867, 52683, 105983, 73760,
    154390, 140819, 135196, 8734, 192420, 64193, 118207, 77477, 22198, 78467, 47166, 56033, 49711,
    56540, 26211, 144380, 54876, 40204, 26652, 99014, 103968, 59946, 168533, 213380, 162995,
    203773, 21780, 168852, 121858, 70988, 181360, 36469, 68004, 27147, 24633, 60044, 20802,
    153292, 24650, 155777, 121887, 36079, 14811, 36553, 161209, 67287, 125880, 180285, 95582,
    119222, 73489, 137537, 41500, 56919, 87837, 24731, 47134, 180300, 51497, 183786, 191975,
    166718, 73935, 24048, 95869, 32987, 27520, 35664, 78481, 24070, 202952, 202968, 159717, 42460,
    212424, 184905, 159756, 122050, 42488, 204899, 210504, 69789, 10095, 116298, 136646, 180394,
    221023, 196726, 171749, 10259, 183347, 213873, 198283, 196004, 181520, 83761, 142878, 221297,
    160516, 180681, 165333, 94470, 117469, 18562, 75622, 84223, 185692, 113265, 152470, 84383,
    206569, 181177, 126719, 168781, 29269, 160962, 185847, 200283, 210850, 147672, 70533, 165872,
    124600, 183299, 221373, 108608, 104500, 180963, 104536, 118754, 214878]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [16, 60429, 153146, 21528, 5519, 49169, 52, 25459, 150012, 21912, 31510, 13692, 23749, 22570,
    39499, 140703, 52535, 72013, 19494, 84987, 30099, 6582, 19660, 19559, 134253, 136417, 95227,
    78148, 14271, 6814, 39377, 27067, 24328, 134288, 97669, 6502, 101424, 122894, 110768, 145872,
    15662, 166638, 79384, 26849, 159639, 41481, 306, 92325, 32812, 25611, 34521, 55975, 209815,
    54120, 125797, 61969, 198136, 153873, 144449, 66154, 146095, 126083, 2197, 2840, 87671, 91377,
    105946, 87032, 18290, 139426, 69381, 36576, 23113, 49616, 54504, 192502, 175832, 175015, 3899,
    184597, 188721, 75739, 220201, 221890, 185955]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [13525, 16, 60429, 5505, 49183, 17112, 52, 150012, 153159, 23749, 31510, 17269, 183770, 19559,
    158, 134253, 35029, 52535, 136417, 6044, 30099, 101424, 71919, 95227, 72299, 134288, 63007,
    39377, 101998, 306, 78148, 24328, 97669, 18016, 14506, 183410, 161129, 27067, 79384, 95698,
    41481, 55008, 174103, 51197, 52893, 55975, 166420, 61969, 15625, 15662, 144449, 66154, 146091,
    2197, 51843, 2840, 20925, 87032, 18290, 48033, 155694, 149607, 57409, 153363, 15461, 61588,
    2311, 168954, 191376, 190758, 94947, 93437, 175015, 3899, 134619, 184597, 29032, 75739,
    204068, 152716, 220201, 221888]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 60429, 21528, 49159, 31247, 49169, 13537, 33765, 13692, 31510, 23749, 25555, 17269, 55781,
    135020, 38846, 72013, 19494, 19547, 150034, 72109, 46426, 61309, 874, 34744, 14506, 81857,
    29825, 52893, 155399, 18016, 39406, 19660, 167848, 183414, 136417, 32812, 24521, 6502, 209815,
    60889, 92476, 125797, 178479, 63031, 68025, 159639, 96098, 78148, 25611, 34644, 68693, 17729,
    54120, 178441, 198136, 145872, 35966, 137477, 8505, 129607, 145913, 124263, 146095, 73351,
    98747, 27215, 82414, 47527, 92240, 20925, 91377, 8767, 41481, 48033, 55008, 155694, 102476,
    66529, 63759, 69381, 2311, 106043, 35709, 54504, 209523, 130313, 198224, 211214, 3899, 133350,
    148848, 152260, 75432, 107759, 188721, 147363, 187083, 213704, 147596, 184629, 139866, 108533,
    23436]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [153146, 31247, 17110, 49159, 5519, 13537, 54250, 153159, 46188, 140045, 17269, 19507, 134994,
    55781, 25555, 55472, 33704, 5723, 19559, 38846, 21931, 39687, 15518, 95227, 39406, 189682,
    183414, 52535, 19547, 874, 104645, 101487, 149273, 39228, 19494, 6044, 76852, 52893, 34744,
    155399, 97669, 136417, 80687, 63101, 150034, 25611, 46448, 55975, 54120, 122894, 40382,
    145872, 7107, 21764, 131674, 73266, 36117, 159639, 55008, 73662, 134789, 13956, 77885, 18016,
    14506, 19797, 137161, 94842, 40235, 69134, 105861, 9074, 129814, 68025, 145913, 180314, 15278,
    146091, 26720, 27215, 35566, 47494, 51843, 2840, 20925, 14852, 79507, 48033, 146019, 15928,
    66529, 47678, 2311, 35709, 168954, 57470, 218300, 71649, 151117, 189892, 110719, 198224,
    163431, 142349, 216912, 133350, 107759, 136559, 133461, 75517, 187083, 167535, 180832, 213704,
    65417, 144067, 29473, 23436, 13440]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [134828, 49169, 60429, 21528, 17190, 13610, 13586, 55396, 49159, 13537, 140024, 158130, 13692,
    33765, 18785, 59564, 140045, 135020, 17313, 19494, 17251, 13671, 23533, 59598, 19547, 55745,
    126866, 55781, 31556, 50358, 5723, 134994, 77920, 54250, 13812, 136954, 22570, 25555, 29825,
    97650, 72013, 153746, 46426, 111430, 18005, 154538, 46350, 22153, 81857, 54095, 14506, 124690,
    25244, 148467, 79164, 209815, 39669, 61309, 874, 33533, 38973, 113776, 95283, 697, 79150,
    19812, 34744, 54514, 34277, 97581, 25891, 992, 50417, 29927, 17729, 22044, 111441, 24302,
    49412, 24236, 113762, 46448, 72109, 155399, 137023, 159371, 72224, 46661, 177285, 150606,
    9074, 36117, 63559, 186731, 47166, 32812, 25611, 53230, 34782, 24521, 77885, 34129, 47220,
    112130, 39956, 136588, 20012, 46899, 97747, 24428, 113882, 40701, 67953, 46713, 68904, 60001,
    145406, 32137, 41194, 146095, 51420, 17887, 102242, 98747, 119196, 69303, 159639, 90987,
    119222, 102424, 34629, 81199, 134277, 1174, 34454, 34644, 68693, 52893, 67588, 54120, 14973,
    50457, 87439, 137161, 80743, 98584, 53108, 34804, 78190, 136028, 148686, 144376, 76964, 1508,
    166386, 40235, 145872, 76735, 128457, 135326, 63209, 114154, 66301, 63893, 111996, 115694,
    47449, 35966, 32125, 137477, 146013, 60044, 47457, 24650, 155777, 51772, 8602, 115880, 162136,
    78460, 27215, 125880, 161878, 47527, 17916, 92240, 20925, 73489, 69343, 87837, 93143, 102476,
    142103, 216888, 172125, 129649, 196726, 73996, 177578, 149753, 209293, 205288, 163683, 186277,
    168640, 90326, 213595, 94204, 160516, 94254, 123723, 11895, 217896, 188825, 148848, 44826,
    75502, 181254, 188721, 147280, 147363, 75589, 147376, 187083, 212808, 68391, 65342, 124940,
    12790, 100800, 31200, 127308, 104464, 45472, 206046, 100957, 220114]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 23492, 46387, 31495, 33675, 17235, 5614, 77912, 54580, 80691, 90127, 80231, 71887, 19443,
    13741, 78148, 81916, 136443, 145731, 1261, 108945, 77226, 33966, 34323, 71563, 1569, 26074,
    5949, 1202, 130830, 61396, 66169, 198136, 149974, 101780, 8505, 129607, 148735, 155885,
    126146, 8734, 47134, 69597, 117469]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [23492, 21962, 77912, 17698, 5614, 13653, 54580, 80691, 80231, 71887, 155351, 157467, 145731,
    26074, 148345, 136443, 52535, 78148, 34323, 14140, 108945, 61396, 66169, 7380, 153865, 68025,
    25420, 33966, 1261, 56033, 82140, 198136, 51324, 98979, 9531, 168533, 80002, 27147, 8505,
    105983, 8734, 48033, 47134, 64457, 69597, 215242, 133350, 117469, 199914, 65417, 206603,
    89809, 32589, 139866, 183299]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [31495, 50296, 46387, 114681, 17235, 19443, 13653, 34706, 80231, 113810, 6375, 33747, 39080,
    13993, 71887, 67579, 145731, 46436, 1261, 1569, 108945, 76890, 140326, 80707, 55536, 67748,
    149974, 9525, 68025, 155885, 22549, 46268, 33962, 976, 71563, 114814, 54658, 40409, 95522,
    149015, 178514, 51324, 98979, 104682, 101780, 53331, 72838, 82178, 110848, 47068, 129814,
    30238, 148735, 111591, 48033, 64457, 69599, 215242, 4992, 164203, 199914, 103135, 219634]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [54031, 21962, 50296, 77904, 17235, 13653, 80231, 6375, 33747, 67579, 145731, 14140, 136443,
    34706, 148345, 108945, 61392, 66169, 53331, 68025, 33962, 25594, 976, 19928, 56033, 13956,
    39080, 114814, 54658, 85836, 122223, 95522, 51324, 98979, 104682, 101780, 9531, 168533,
    129814, 148058, 8505, 105983, 80350, 111591, 48033, 64457, 218300, 69599, 215242, 146717,
    132748, 117469, 199914, 65417, 219634, 139866]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [134828, 23492, 21962, 13537, 49159, 19393, 18785, 13671, 77912, 17269, 25420, 33704, 31058,
    5723, 19511, 54250, 158130, 140045, 134994, 21931, 19494, 31255, 19547, 13653, 155351, 55781,
    135020, 25555, 46188, 38846, 24236, 39474, 136954, 50857, 148345, 77896, 134789, 19782, 19812,
    34744, 39247, 80691, 155438, 49365, 50936, 31657, 6100, 6452, 189682, 34277, 103292, 80231,
    131124, 54095, 157467, 52893, 39406, 39228, 76852, 19928, 33533, 137023, 54073, 52535, 66169,
    33966, 874, 46448, 19714, 53230, 155399, 50417, 30113, 14506, 136443, 19797, 85022, 61392,
    40382, 25611, 13956, 24521, 111631, 122863, 128320, 63153, 161800, 82140, 95522, 76964, 53331,
    70988, 32121, 159639, 39687, 49662, 80687, 81185, 63101, 150034, 56033, 17729, 77885, 20092,
    92476, 54120, 60600, 71724, 39956, 111678, 128372, 97747, 1842, 119767, 145872, 15081, 63209,
    7107, 98247, 7881, 131672, 41717, 140761, 115694, 73266, 148058, 68004, 68025, 60044, 56820,
    124263, 61961, 36117, 105983, 27215, 72985, 69303, 192420, 55008, 93143, 47152, 47174, 148686,
    144380, 40235, 102134, 51324, 98979, 104682, 128457, 98696, 56688, 168533, 80002, 82178,
    73225, 68904, 9074, 129814, 22834, 115785, 135681, 137477, 145913, 20802, 26720, 20853, 30216,
    20879, 131791, 47494, 164900, 180285, 20925, 91377, 119222, 14852, 176791, 48033, 146019,
    102476, 131593, 66529, 63759, 9632, 189585, 57470, 69501, 64457, 218300, 123086, 168876,
    57580, 184905, 159756, 122050, 42488, 220148, 121439, 209523, 130313, 210504, 110719, 128220,
    102639, 151181, 180394, 204200, 142319, 163431, 142349, 196726, 138102, 221297, 160516,
    189208, 185509, 180639, 146979, 53948, 107479, 133350, 148848, 180681, 107759, 136559, 133461,
    117469, 147363, 187083, 59017, 189419, 195713, 193362, 126719, 199914, 213704, 124940, 206444,
    12790, 100800, 65417, 89809, 147674, 139866, 89893, 183299, 23436, 157340]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [49169, 5527, 55396, 13586, 21528, 13692, 59564, 33765, 13812, 17698, 29825, 59598, 5614,
    126866, 26074, 49412, 6502, 22570, 19955, 34129, 81857, 72109, 154538, 97581, 119196, 70713,
    61309, 25891, 34454, 18005, 159371, 24302, 697, 7380, 79507, 34629, 25594, 15516, 72316,
    148447, 153746, 67427, 53048, 125797, 101516, 20012, 46899, 76735, 63031, 162995, 35966,
    14811, 51420, 98747, 161878, 92240, 79496, 69599, 215242, 129649, 122756, 28974, 168781,
    65342, 147596, 32589, 220114]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [153146, 55396, 5527, 5519, 17110, 62769, 17698, 13814, 61230, 5614, 153159, 15518, 19559,
    54673, 97669, 528, 13858, 46540, 149273, 35171, 70713, 6044, 25891, 34454, 26074, 159371,
    17602, 46576, 92846, 41353, 79507, 64312, 25594, 136561, 154538, 72316, 39595, 51122, 56540,
    20012, 145628, 21780, 15278, 14811, 140819, 125880, 79496, 189892, 43114, 114912, 209559,
    44230, 75517, 167535, 212771, 59127, 12747, 168781, 81438, 29473]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [13586, 13610, 55396, 17190, 140024, 13692, 59564, 50296, 21528, 33765, 17313, 31556, 5660,
    59598, 29825, 13812, 92069, 22570, 94662, 81857, 6375, 126866, 19955, 122223, 149273, 39669,
    46081, 13858, 18005, 34129, 97581, 145731, 77920, 134250, 61309, 34454, 72109, 1275, 29927,
    136563, 159371, 24302, 177285, 140730, 25302, 17870, 2099, 41353, 79507, 70713, 34706, 153215,
    22649, 15516, 1592, 14973, 87439, 20012, 1799, 46899, 166386, 76735, 113882, 47435, 94863,
    82269, 35966, 51420, 63559, 98747, 186731, 161878, 119196, 134465, 102424, 64312, 216888,
    129649, 221264, 109910, 168781, 65342, 220114]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [13525, 18716, 17162, 17110, 5519, 50296, 29721, 153159, 13812, 46081, 29825, 33765, 22028,
    13858, 29731, 25504, 134250, 46540, 1275, 15518, 97581, 17602, 67427, 149273, 140730, 35171,
    25302, 94863, 2099, 41353, 79507, 34706, 76739, 67773, 136561, 18005, 72316, 39595, 51122,
    62129, 1799, 14811, 186731, 140819, 125880, 79496, 110878, 191780, 129649, 122756, 114916,
    156562, 209559, 221264, 44230, 147305, 109910, 167535, 216776, 143471, 81438, 147711]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [23492, 19393, 17110, 5519, 17076, 153146, 21962, 29721, 17269, 77904, 153159, 13691, 50803,
    33779, 59551, 97297, 154605, 46188, 121245, 19507, 31059, 134738, 134188, 62769, 33962, 14061,
    61002, 134994, 25542, 19559, 33254, 21931, 517, 6260, 166352, 30826, 127219, 101359, 46540,
    63101, 5841, 5860, 47174, 68622, 78120, 19762, 161566, 54673, 134789, 46490, 47704, 6612,
    47152, 81185, 189682, 70751, 134318, 183410, 50936, 77885, 61882, 757, 52535, 72161, 39228,
    87238, 14483, 55975, 49683, 72316, 130851, 31300, 34406, 39331, 6635, 15541, 51122, 51197,
    79030, 30113, 15518, 5946, 18016, 65971, 85022, 61893, 62940, 128457, 80787, 191294, 15131,
    70889, 47830, 1275, 6088, 1608, 70842, 180230, 90487, 113938, 86549, 148480, 46876, 34866,
    96804, 14726, 40204, 40235, 20186, 159441, 40283, 1152, 14506, 60600, 39956, 49772, 148377,
    57047, 119767, 155052, 101775, 136168, 18998, 21764, 144468, 31994, 68798, 110627, 94842,
    128372, 86210, 31868, 72793, 180250, 59788, 35303, 15208, 59926, 59946, 168535, 47844, 150557,
    159493, 135863, 7952, 92846, 47519, 180275, 72985, 87710, 92969, 48033, 14899, 134492, 24778,
    153363, 8912, 161587, 79041, 47678, 174795, 49542, 91335, 145422, 149015, 27008, 41717, 63893,
    109029, 47435, 109218, 148058, 141860, 22785, 174867, 145913, 20810, 35462, 15278, 81326,
    26720, 9229, 105983, 162136, 73774, 36553, 164900, 127936, 64142, 53608, 118179, 26883, 20925,
    79496, 14852, 73803, 18259, 27263, 55008, 24723, 8873, 111867, 136838, 180300, 73048, 15461,
    22198, 95869, 23125, 118128, 2311, 54453, 9469, 9531, 21780, 121862, 70990, 127730, 26698,
    22834, 115785, 141884, 180314, 50605, 141255, 146091, 14811, 30216, 64049, 105725, 63620,
    57370, 41286, 140819, 20879, 67287, 90667, 189729, 164728, 134975, 73534, 92991, 105762,
    19156, 174103, 51533, 35681, 149628, 169134, 61606, 171230, 42341, 217229, 163200, 64459,
    184919, 71649, 136633, 151117, 189892, 9998, 10013, 132177, 156075, 190759, 116298, 169255,
    213848, 189933, 180392, 180403, 178647, 93437, 48226, 27949, 10259, 99654, 134602, 180437,
    57837, 83071, 91882, 121290, 119325, 201463, 83147, 132505, 22536, 134619, 48379, 128985,
    91170, 83761, 221297, 160516, 114480, 182335, 152060, 185509, 206812, 180625, 11828, 133165,
    37624, 161400, 133181, 44596, 62323, 157936, 84134, 180681, 123763, 165333, 81056, 207083,
    200791, 118573, 75517, 165190, 107802, 148422, 155201, 48854, 177033, 187924, 138846, 140909,
    182627, 180762, 184280, 12494, 48989, 206567, 180832, 201105, 133781, 115186, 193362, 114551,
    148647, 68338, 12690, 175328, 154997, 180895, 153655, 126733, 213704, 129353, 127668, 192913,
    185771, 38396, 103111, 204068, 65417, 192932, 194160, 200437, 220724, 12918, 206921, 196770,
    133958, 29473, 89873, 89893, 118944, 164545, 180908, 103157, 60386, 134039, 147733, 23436,
    221373, 136817, 212177, 171511, 62363, 50259, 180963, 153035, 175435, 113698]
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -1, -2) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [158130, 55380, 52, 5527, 111218, 94621, 5614, 60435, 46083, 103306, 29843, 13784, 17698,
    183770, 6044, 35031, 49332, 52483, 13734, 32811, 21998, 60665, 22014, 39247, 61222, 76543,
    13956, 136443, 87176, 56080, 166420, 70713, 25594, 26074, 168430, 136095, 63007, 31843, 76648,
    97554, 17405, 97669, 39721, 170715, 134258, 23791, 81793, 183457, 19876, 98249, 49662, 56033,
    46749, 34277, 101424, 25891, 29868, 34454, 46448, 49365, 79123, 122148, 20092, 61392, 114022,
    82140, 98133, 66154, 54880, 90099, 131674, 87766, 5965, 46787, 149508, 22674, 39881, 154641,
    145777, 122244, 67835, 26199, 15625, 188274, 63857, 112203, 203773, 115934, 73266, 202930,
    140409, 27459, 20028, 32657, 64016, 161153, 176143, 8682, 145958, 137531, 119990, 87837,
    48082, 57288, 78467, 168954, 19928, 149007, 80231, 56540, 115613, 124194, 1523, 54876, 102134,
    73169, 85909, 57056, 24599, 68004, 60044, 153292, 61961, 183485, 154390, 161209, 2800, 54958,
    30860, 169059, 135587, 51843, 15358, 41391, 95698, 192420, 64193, 47970, 155694, 93009, 51497,
    120147, 86833, 9445, 24048, 32256, 90828, 35664, 9926, 197240, 175815, 189006, 55175, 10095,
    94947, 116317, 183892, 109487, 91846, 221403, 194498, 169393, 106549, 216991, 193298, 181520,
    196925, 11605, 181102, 196207, 182378, 179934, 167406, 177093, 96216, 148879, 205134, 24973,
    18562, 16650, 177896, 140469, 133611, 89474, 113265, 181324, 78048, 181146, 133758, 189357,
    147518, 122519, 200071, 84441, 206010, 191648, 89722, 173367, 13033, 220201, 183299, 193005,
    76333, 216199]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [13525, 49183, 13577, 97289, 18785, 134253, 187361, 71887, 24348, 13982, 46576, 186097, 134296,
    154620, 105167, 139308, 185997, 61062, 52893, 14270, 31510, 34629, 67916, 155034, 148447,
    46507, 49412, 52823, 87212, 153221, 40289, 29779, 31568, 95227, 19808, 154536, 105397, 108984,
    148358, 77226, 2197, 22890, 47102, 306, 31917, 33281, 49711, 131034, 145288, 2349, 7401,
    32067, 161844, 79384, 166650, 125880, 197930, 95350, 158438, 85679, 82348, 56507, 47134,
    57409, 23118, 61588, 77508, 78481, 222422, 198224, 71292, 205715, 175015, 3899, 71320, 171390,
    107759, 217931, 75739, 221508, 77760, 124600, 16956, 168801]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [13525, 49183, 13577, 5652, 31557, 97289, 134253, 223, 136072, 97320, 60698, 33704, 13893,
    71921, 134296, 130767, 148447, 130913, 186097, 25844, 168493, 33891, 108872, 154620, 167900,
    39348, 185997, 59596, 39147, 55876, 87212, 125769, 135229, 31510, 134235, 31568, 95225, 34360,
    67917, 13968, 72102, 155038, 91587, 149273, 39595, 131106, 49751, 2197, 73449, 159639, 61306,
    154536, 62809, 101382, 19799, 131034, 101455, 7545, 77226, 32067, 72644, 59961, 79384, 41353,
    95350, 68081, 73475, 56507, 146019, 64312, 87074, 134810, 61588, 77508, 71074, 216817, 221380,
    190631, 198224, 168357, 175015, 160712, 170202, 217931, 75739, 170282, 12546, 120601, 184659,
    168801, 124501]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [13525, 17162, 49183, 97289, 38806, 18785, 158, 5723, 33704, 39687, 54250, 101214, 24348,
    136954, 52893, 46576, 22323, 22163, 19547, 61062, 31568, 34744, 6452, 168493, 153221, 29779,
    62855, 95227, 67916, 874, 53230, 39406, 52823, 53124, 149273, 185997, 19812, 178407, 171669,
    39595, 87212, 49751, 41353, 22882, 159639, 66529, 42066, 38846, 154538, 181609, 19797, 101455,
    145288, 148358, 111925, 7401, 125880, 47102, 78481, 57470, 190631, 134864, 128220, 222422,
    198224, 221023, 168357, 198283, 71320, 133350, 5234, 136559, 133461, 170282, 167535, 179442,
    81438, 45496, 13081, 16956]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [13525, 17162, 13577, 31557, 97289, 30734, 97320, 54250, 33704, 60698, 5723, 31606, 154620,
    139308, 52823, 39348, 22163, 168493, 59596, 19547, 31568, 55876, 6452, 185997, 13858, 61062,
    62855, 39147, 167900, 149273, 135229, 29779, 38846, 22028, 19808, 34360, 67917, 13968, 155034,
    136561, 62809, 171065, 103292, 39595, 21734, 128155, 54261, 2197, 41353, 73449, 159639, 8760,
    47614, 77508, 23575, 67773, 154536, 19797, 131034, 101455, 145288, 111925, 47303, 7401, 72644,
    150541, 59961, 57381, 197941, 197151, 163154, 8739, 73475, 56513, 115725, 137387, 61588,
    73662, 221380, 128220, 198224, 168357, 218938, 217931, 113263, 78234, 170282, 120601, 179234,
    45496, 13081, 16956, 168801, 124501]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [33654, 13525, 13577, 158130, 52, 94621, 5527, 50351, 30734, 46083, 60445, 60698, 97289, 97320,
    223, 31557, 61113, 13893, 5723, 17698, 183770, 29847, 33704, 5652, 76623, 134233, 130767,
    76583, 71921, 31464, 154610, 59596, 49332, 167900, 52483, 153769, 6168, 136443, 33891, 95225,
    168493, 13784, 68498, 23575, 134268, 22028, 6044, 101548, 25844, 153256, 5973, 35031, 55876,
    170715, 19799, 178, 76543, 49662, 25594, 24347, 39147, 155038, 62809, 125769, 131034, 70713,
    61306, 32811, 97669, 26074, 5965, 67773, 79123, 46749, 91587, 39595, 131106, 101455, 20092,
    61392, 21734, 101517, 47313, 91629, 7424, 105318, 7077, 51350, 131674, 115725, 90685, 137387,
    47614, 73592, 51497, 48092, 68175, 78471, 168954, 34360, 67917, 150091, 25891, 6746, 14277,
    13956, 22044, 136561, 149514, 22674, 114022, 145777, 164831, 39898, 63247, 111638, 167859,
    135229, 98044, 32890, 1539, 23648, 17827, 115637, 98133, 72644, 15150, 122273, 150541, 59961,
    112203, 203773, 150576, 122165, 2713, 161153, 166650, 57381, 2800, 64312, 110500, 115729,
    57288, 32976, 8193, 175815, 221380, 104576, 168357, 196967, 170202, 171640, 177137, 12462,
    120601, 206010, 71355, 191869, 168801, 124501]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [49632, 55717, 165618, 22429, 168430, 136095, 141138, 31568, 207646, 63007, 134533, 148447,
    60665, 101382, 2466, 71074, 46113, 25525, 34454, 134296, 147821, 54073, 101424, 39608, 19876,
    7545, 154390, 51799, 161209, 54958, 146019, 57409, 55175, 125591, 177938, 12546, 13166]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [43, 19408, 18716, 90, 49632, 29748, 103306, 55717, 165618, 52816, 18790, 19524, 141138, 148447,
    39708, 20482, 63007, 35263, 22429, 49273, 80274, 19631, 6987, 19876, 62150, 15654, 109285,
    9600, 87761, 125591, 177938]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [49632, 6245, 17162, 18790, 101214, 49273, 168430, 136095, 22429, 46113, 62855, 63007, 60665,
    17602, 103707, 2466, 46448, 108900, 19876, 122244, 164711, 175467, 15081, 51799, 161209,
    86833, 90828, 55175, 181146]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [19524, 19408, 6245, 49632, 17162, 29748, 101214, 165618, 168430, 52816, 22429, 18790, 62855,
    46113, 141138, 49273, 19631, 136012, 17602, 20490, 26232, 207646, 85979, 108900, 103707,
    101382, 39608, 96866, 56590, 62150, 90082, 109285, 9600, 42055, 87761, 85210, 132225, 13166,
    13398]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [13525, 158130, 13537, 49159, 5527, 17162, 111218, 97289, 187361, 54250, 46113, 5614, 33946,
    33704, 38806, 19547, 13734, 5723, 31263, 29843, 86124, 60665, 134250, 528, 13858, 29731,
    38846, 39687, 52893, 49365, 54073, 136443, 39247, 6452, 168493, 136561, 17602, 22323, 54095,
    13784, 62809, 39406, 168430, 136095, 24197, 53124, 149273, 874, 150034, 34556, 19797, 61392,
    40382, 82140, 101214, 29779, 5766, 62855, 22028, 97554, 46448, 155399, 13956, 67773, 79123,
    39721, 34277, 39865, 23791, 22163, 39595, 155438, 175536, 81506, 20092, 63247, 135229, 25302,
    7107, 98247, 54880, 131674, 59961, 41353, 159639, 19812, 61306, 19928, 56033, 103292, 34208,
    92476, 149508, 49751, 67835, 19127, 64016, 53539, 69303, 98411, 80687, 6051, 80231, 56540,
    145288, 111925, 177256, 47303, 7401, 15081, 7881, 145894, 51350, 56688, 164849, 128155, 8591,
    36532, 161209, 186651, 35566, 54958, 30860, 164894, 47494, 197151, 15358, 192420, 8749,
    126108, 131542, 79507, 8768, 102350, 64193, 47102, 87837, 155694, 131593, 85254, 155716,
    77477, 168566, 21005, 9445, 24048, 3287, 32256, 90828, 73662, 77528, 110878, 116062, 69501,
    123086, 175815, 127293, 189006, 128220, 198224, 183892, 142319, 163431, 70042, 196734, 194498,
    146466, 43114, 166870, 114912, 168357, 122395, 71320, 144631, 133350, 96216, 136559, 133461,
    218938, 18562, 100726, 181146, 133758, 156956, 147518, 189419, 122519, 223188, 100800, 81438,
    206459, 181187, 18644, 173401, 183299, 175411, 16956, 67558]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [134828, 13671, 55380, 140045, 17698, 25555, 185997, 147813, 137023, 24236, 150541, 70713,
    50857, 61062, 25891, 178407, 36117, 148742, 77088, 22882, 66529, 6044, 25594, 17405, 34454,
    53230, 171669, 77896, 111631, 26120, 59740, 40671, 7910, 161844, 112203, 54261, 197941, 2099,
    51843, 85891, 119990, 57474, 64392, 69768, 138102, 5234, 13019]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [13671, 31557, 55380, 50351, 183770, 22429, 46083, 49332, 91569, 30734, 17698, 25504, 76543,
    67917, 35031, 55876, 39348, 17514, 60698, 68498, 31917, 6245, 13968, 26074, 149947, 87178,
    131034, 68748, 150541, 119990, 59596, 70713, 61062, 6044, 17405, 134258, 191755, 112203,
    122165, 54261, 2800, 197941, 51843, 73449, 54990, 41391, 85891, 115725, 47970, 120147, 168954,
    57474, 196004, 193639, 166918, 196925, 148885, 89474, 113263, 120601, 220201, 168801]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [134828, 18716, 13671, 50296, 55380, 91569, 13814, 140045, 135020, 25555, 22429, 25504, 131055,
    178407, 87178, 131034, 54120, 150541, 50857, 22131, 141680, 24236, 185997, 110361, 148742,
    66529, 63759, 61062, 53230, 24521, 77896, 111631, 59740, 51273, 191755, 15788, 54261, 135182,
    77096, 2099, 105746, 119990, 69768, 134899, 156562, 5234, 109910, 147711, 25089]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [5489]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [13525, 18716, 49159, 5527, 18790, 30734, 97289, 17162, 31464, 33704, 61860, 46113, 22429,
    31557, 33946, 5723, 70705, 19547, 178, 31263, 13784, 59596, 134250, 29847, 13858, 134233,
    76623, 71937, 60698, 49332, 60665, 86124, 6168, 103707, 168430, 53307, 108900, 91569, 183770,
    55876, 85979, 105167, 17602, 153769, 53288, 68498, 130767, 67917, 34379, 54073, 76543, 34360,
    6452, 94711, 168493, 175536, 34208, 29779, 5757, 6044, 56190, 5973, 149947, 39348, 101214,
    32811, 150034, 46448, 153256, 67773, 155438, 101455, 60881, 102008, 63289, 26232, 7424, 25302,
    62855, 101520, 31917, 19808, 874, 97554, 49672, 56033, 136561, 149273, 39898, 122244, 1472,
    135803, 7401, 7077, 98133, 72644, 66154, 166672, 81285, 150541, 131674, 128155, 54261, 197941,
    47494, 41353, 69044, 115725, 155707, 90833, 184876, 38846, 1222, 130794, 19928, 13968, 13956,
    22046, 67694, 134268, 22163, 19797, 131034, 145288, 135229, 59740, 47303, 40220, 51350, 59961,
    112203, 150576, 109239, 110859, 122165, 36088, 164894, 99126, 47930, 15358, 54990, 8739, 3245,
    85891, 73475, 79507, 80358, 95828, 110500, 42055, 36607, 48092, 68175, 27358, 90828, 123014,
    106155, 197244, 130443, 221380, 120227, 128220, 183892, 114912, 207970, 168357, 121048,
    196000, 196967, 166918, 159175, 149341, 196579, 117531, 33641, 181146, 189419, 206010, 100800,
    89741, 206459, 174326, 136409, 175411, 45783, 71355, 76333, 173463, 13398, 191869, 168801,
    67558]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [19524, 158130, 528, 21998, 46083, 49273, 2466, 17698, 31568, 61316, 35031, 22323, 25844,
    136443, 54095, 20092, 61392, 175467, 98247, 131507, 168954, 49662, 150091, 101548, 46749,
    136095, 63007, 103292, 149508, 63247, 167859, 15081, 56688, 8682, 51843, 192420, 158305,
    47102, 193431, 24048, 32976, 57474, 220811, 175815, 136218, 198224, 215650, 193639, 190169,
    196925, 11605, 133611, 12462, 147518, 120601, 200347, 220201]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [33654, 19524, 49632, 165618, 52483, 154610, 167900, 46083, 207646, 158130, 29748, 154937,
    17698, 71921, 25844, 35031, 19631, 155038, 47313, 73592, 168954, 13893, 97320, 92139, 49273,
    61316, 101548, 23575, 46749, 136095, 61392, 167859, 96866, 90082, 36353, 2713, 153299, 32976,
    220811, 175815, 160490, 207512, 169928, 196925, 120601]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [5489]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [5489]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,7,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,5,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,7,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,5,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,3,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,3,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,1,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,3,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,1,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,1,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,7,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,5,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,7,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,5,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,3,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,3,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,1,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,3,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,1,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,1,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-1,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-3,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-1,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-3,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-1,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-5,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-7,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-5,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-7,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-3,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-1,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-3,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-1,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-3,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-1,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-5,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-7,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-5,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-7,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-3,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,7,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,5,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,7,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,5,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,3,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,3,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,1,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,3,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,1,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,1,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (4,1,2) (-5,7,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (4,1,2) (-5,5,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (4,1,2) (-7,7,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (4,1,2) (-7,5,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,3,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (4,1,2) (-5,3,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (4,1,2) (-5,1,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (4,1,2) (-7,3,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (4,1,2) (-7,1,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,1,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-1,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-3,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-1,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-3,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-1,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-5,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-7,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-5,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-7,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-3,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (4,1,2) (-5,-1,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (4,1,2) (-5,-3,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (4,1,2) (-7,-1,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (4,1,2) (-7,-3,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-1,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (4,1,2) (-5,-5,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (4,1,2) (-5,-7,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (4,1,2) (-7,-5,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (4,1,2) (-7,-7,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-3,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (4,1,2) (0,0,-1) (1,1,0) R09.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (4,1,2) (0,0,-1) (1,1,0) R09.union 0 :=
  done0

end Sun273568.Quad.Geo1.R09.NegZ

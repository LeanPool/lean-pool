/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R03Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R03.NegX
/-- Packed bitset 0 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask0 : Nat := sunMask% [
  "bbbf33bb3f3fff7f77bbffffff7ff7bbbfbbfb3f3bbbff33bb3fbffbfff3ffffffbbbfbfbb3f33ff7f77bb",
  "3f33ffffffbb7f3fbf3fb3b19f17b11f15f3ff37b11ffff55f55bbbfbff73f15f13f35bf1fb5g12/b99f9d",
  "b31f37f51f17b99f55b19f3db17f15g222/b99f119f9f5591bf979f9ffff5dff5999ff9f9bf9fb3bf33d19",
  "fb1d1fff9fffffff99fdffffffff1df11f9bf11999f7191df15d9bf91b3bf33f17f15913f13913fffd77fd",
  "599bfd9f9ff31913f3f913fbfd1fff1ffffff99bffd913f7ff13f119bff1191bf31ffffff9f3f91f1ff11f",
  "73ff7f13f13f15ffff77f77f99f99f13f11ff1f31f11fb1f3fff3fffffff99f9ff15f33f33f33ff1f11f19",
  "f31f15f15f91f9191ff5599bf9d91bf13f19fffd5df5f9d9fb9f1bff1ffffff919fb9f5fff1ffffff9f9f9",
  "dd19f33f19f119d9ff1919f3191dff5dddfd5f1df5f99dfff917f1f915fffd55f7fdfdf9fff7f1f915f7ff",
  "17fbfd1g10/99dfffd55ffff17f1fdd5f9f91df3f9f7f1fffffff979f15931f159f3f93b33fffd75f559b9",
  "f99f77f5fd75ff5b31fb1f7fff5ffffffdb9fddd7fff7f39f119b1f51939f31b3ff37bbbffb919f13f1ff5",
  "7d13f13911ffff55f579d9f9bf57f57b33f3791ffbfd1fff3ffffff999f9fff1f33f11f1bffffff919f339",
  "15f17999f9b939f3f9fff1fffffff911ffff55f5f999f9ff13f1fd91f7fb9ffbfdg11/9f9f9f911f3ff99f",
  "9f991f1fffffff99dfffb91f9fd5df75d55ff5f57ff7ffffffd77ff5dddffdf57f75fddffdd55ff5d5fff5",
  "ffffffdddffddf5f77fd5f75dd5f75d5dff5d55f7fdd5ff5ffffff999fbddfbfbbf9ffffdfdffd999fb9f9",
  "bff9999ff9999fb9d9fffbffffff9ffffdf99fbbf99fb99d9fb9999fb999dfbdddfffd9ffff1911f17d57f",
  "57991fffd57f55999fdbf13f11d71f31911fb1d1fff1ffffff9f9f9dfffffff11f35ffffff919f31ffffff",
  "9d1f91919f15931ff5ffffff913fffd55f759d9ffdf13f15911f35951fb5d1g10/bbbfbffffffff11f3599",
  "1f9fb19f75915f1599ff959f9f119f1f359fbf9f9f1fffdf5ff59f9f9bffff319f1f339f9fb1dffff1ffff",
  "ff9f9f9d9f1f33ff1f11ff1ffb9fdf31ff5f15bf9f99919f11911f1591bf13ffffffd55f55dddfdff17f11",
  "911f31915ff1d1fff1ffffffdd9f9d911f33f11f91f91f1191bf3f935f15bb3fb3f7ff77f7ff77f7ff77f7",
  "7g16/77f77f77f77f77ff7f7g17/77f77ffffffff7f77f7ff77ffffffff7fffffffff911f15ffffffb31ff",
  "fd55ff5999f99f33f11b91fb1b33fb3d1fff1ffffffdbffbdffffffff5f11991f11919f3199ff9db91f91"]

/-- Packed bitset 1 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask1 : Nat := sunMask% [
  "g116/e9fbbbfbfff9fbf9fbfbf99bedf9ffffff8deaffeeeeffeeeafb98e8fdddfdfdffffffdcecff88f8f",
  "9a8f8ff88e8f9g13/2222ef6222effa32effb33fffabaef22f6efb2a2efb33fff2222ef2222ff7666ef6ee",
  "6ffbafaff333fff2222ef2a3aeg13/8f88affffffccffccfae8889aa988ffffffcdefcebaaaabc8a8a8aaa",
  "aaeeeeeeeddfddff8f98f88a888a8a98888a8a8g15/76fa2ffab8ffbf9fff54d9af9c980f3092bfb2b62f7",
  "fbc4f56daffbaf44f5cdcffd4f88f98f00f10960f1f900f1f9g14/a8a8afaaea8faf88ffa8889fa9aa8faf",
  "888fabfeafaaaaffa8b88fa88ccfefcccfedcf8fa88f8fa888afbff8g19/6ff8822ffaf11f399faf0889ef",
  "98811f1990ffe8be6f6eeffffff10f28c56fdfcccfccf88fe8f00f0a820f08a60ffa8g13/a2f08ffffffc8",
  "fb08fa2088dead9ag12/6b223a6a222ac82f0c5f644e7fff7fc8a88f4c2f086820f848a02cg13/07ff8f26",
  "22ff1e308fae888faef88f0e00af76e4efffffff06f28f0640cf4654cf47f4ff9f99ff06008f26a2bf0e02",
  "8g121/8ecfa766efe10a7f8fffcf8daadf81024f8112efaffffffd8aff8ffffff5464fcffffff98acff102",
  "6f9g25/02108322f2a14a308fb3919ffffff10f00811fa0ab232aa50f12891313ddcefce546c4ff8e88f54",
  "644c3020085fe46cg13/0a42cf22a2e40af2ffa222edfa9af50202e412a3ffffffff025fc4062fcccececf",
  "c6c6fc8a8bff0602c70202cc0a02cg13/6210826f32af4a349fe21899ea988042108153f1b26f72b446328",
  "f4214cffffff446d5f9db99f0427082465080cb128g13/4646e6666ee44ef7efff46effffff55757ff56e6",
  "e66767ecceceef4646e6f64ee446cefcefceff464feffffff5df57g14/1f9f9a22aeac4ef4cfb39199bb99",
  "98828f899aa8bffffffe0282890288cc46cfce4ec6f88a8afff2808b1391980a928g14/eccfffffff6fef5",
  "cff7c4cdfefcccfecee4f6e4e6f6e6e5ffc6cfffcfc4ffc4fffffffcffcff4f6f4cff6eee4fec7cg13/222",
  "fab3f33ba6a32afa222abbafefb37b3ba32a2aa26a2ae2626ab7333fe6666eee6e6faaabafa2222fee6e6e",
  "b2a2aag13/7204836232a66e76efe204c9ea98846a008072a0af7a22ec620388fe88cdfffdd4e6c4f8ea98",
  "f17331977311906a028g13/2a00922222b46e74dfe3009babbab8aa889072a0ba2622b4f756d0ba40d666e",
  "6f466c4fffffff56644d66f44f02a029ffffff"]

/-- Packed bitset 2 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask2 : Nat := sunMask% [
  "g116/e9fbbbfbfff9fbf9fbfbf99bedf9ffffff8deaffeeeeffeeeafb98e8fdddfdfdffffffdcecff88f8f",
  "9a8f8ff88e8f9g13/2222ef2222effa32eff333fffabaef22f6ef32a2ef333fff2222ef2222ff7666ef66e",
  "6ffbafaff333fff2222ef2a32eg13/8f88affffffccffccfae8889aa988ffffffcdefcebaaaabc8a8a8aaa",
  "aaeeeeeeeddfddff8f98f88a888a8a98888a8a8g15/76f22ff2b8ffbf9fff54d9af9c900f30923fb2b22f7",
  "fb44f56daffbaf44f54d4ffd4f88f98f00f10920f1f900f1f9g14/a8a8afaaea8faf88ffa8889fa9aa8faf",
  "888fabfeafaaaaffa8b88fa88ccfefcccfedcf8fa88f8fa888afbff8g19/2ff8822ffaf11f399faf0889ef",
  "98811f1990ffe8b66f6eeffffff10f28c56f5fcccfccf88fe8f00f0a820f08a20ffa8g13/a2f08ffffff48",
  "f308fa2008dead9ag12/6b223a6a222a482f0c5f644e7fff7fc8a88f4c2f086820f848a02cg13/07ff8f26",
  "22ff1e308fae888faef88f0600af76e4efffffff06f28f0640cf4654cf47f4ff9f99ff06008f2622bf0e02",
  "8g121/8ecfa7666fe10a7f8fff4f89aadf81024f8112efaffffffd8aff8ffffff5464fcffffff98acff102",
  "6f9g25/02108322f2a10a308fb3119ffffff10f00811fa0a32322a50f12811313ddcefce546c4ff8e88f54",
  "644c3020085fe46cg13/0242cf2222e40af2ffa222edfa9af50202e412a3ffffffff025fc4062fcccececf",
  "46c6fc8a8bff0602c70202c40a02cg13/6210826f32af4a349fe21099ea988042108153f1b26f72b446328",
  "f4214cffffff446d5f9db99f04270824650804b128g13/4646e66666e44ef7efff46effffff55757ff56e6",
  "e66767ecceceef4646e6f646e446c6fcefceff464feffffff55f57g14/1f9f9a22a6ac4ef4cfb39199bb99",
  "98028f899aa8bffffffe0282890280cc46cfce46c6f88a8afff2808b1391980a928g14/eccfffffff6fef5",
  "cff7c4cdfefcccfecee4f6e4e6f6e6e5ffc6cfffcfc4ffc4fffffffcffcff4f6f4cff6e6e4fec7cg13/222",
  "fab3f33ba2a32afa222abbafefb3733ba32a2aa2622ae2626ab7333fe6666ee66e6faaabafa2222fe6666e",
  "b2a22ag13/7204836232a66e76efe204c9ea988062008072a0af7222e4620388fe88cdfffdd466c4f8ea98",
  "f17331937311906a028g13/2200922222b46e74dfe3009babbab8aa889072a0b22622b4f756d03240d6666",
  "6f466c4fffffff56644d66f44f02a029ffffff"]

/-- Packed bitset 3 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask3 : Nat := sunMask% [
  "g117/bfffffffff9fbg23/bg11/bfff9f9fdfdfdfdfffffffdfdfffff9fdfffffffbg236/6ff3ffabg21/7",
  "89fbfbeff7f7fff5f76dfffbeg11/6ffdf98ffff1fff1f9f9f3fffbg16/b8fffffag22/88g10/aaffffb8f",
  "fffbeffffccffffefffff8ffffff8fffff8g23/8fffffff5f7g17/59dffffcbfff7fefffffff5ffcff7fdf",
  "ffdffcfffffaffff1f8f7ffcef3ffeag16/4ffffffffdg31/77ffff7eg10/5fffffffffdfddffffffffdfd",
  "fffff7g235/bf7fffefff7g25/afffffffdfff8fffffff7f5fcfffffffdfffffff7f9g27/bcaf7ff2afffb",
  "g17/7abffffcaf3f3aafffffff1f13ffdffcefffd4ffdf98ffff5fefffffffff76eg16/7cfffffff5g35/5",
  "f7fcf5f7fcfdfdecfdfdeffffdfffff5fcf5fdecg21/bf8f7ffaaf5f3g17/d98ffffdbf7f7bbf5f3b9f5f1",
  "ccfffffff5ffdffdf99ffff7f9f5fdccfff3fag16/7effffeef7g26/eef7ff7effffeeg10/eef7ffffffff",
  "eg17/7g16/bfbfffffffdg19/df9fbfbebfffffff9fba8f9f98cfdfdfcfdfdeffffbaffff9f8f9f999fbfb",
  "eag16/cg28/deg11/efffff6g11/7g10/dg12/efffff7g20/3fffff7f3g27/7fffff3f3fff7f3fff7f7g11",
  "/bfffff3fffffffff3f3g18/c8fffffbg21/d8affffcffffbaefffbb8fff9ceffffddfffdcffff98ffffbf",
  "9fff999fffbeag16/09fbffabf7f7g17/d89fffffbf3f72bffffeffbfdadf7ff6ff7ffeg20/3f77fffffff"]

/-- Packed bitset 4 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask4 : Nat := sunMask% [
  "g169/bfffffdfdfffffffffdfdfffff9fffffffffbg242/bbg23/9fbfbfffff7fffdfffdg16/7ffff9bfff",
  "fbfffbfbfbg238/7g40/77g16/5fffffffffdfdg253/bfffffffff7g25/bfffffffdfffdfffffff7fdfdff",
  "fffffdfffffffffdg29/bffff7bfffbg39/3fbfffdfffffffddffdf9bffffdg12/7g126/dffffbffffbg24",
  "/dff7f7fffdffbdf7f7fffffffff7g15/df7fffffffbg18/7ffffffff7g29/7ff7g20/7g26/7g48/bg13/d",
  "ffb9g27/df9g11/bg16/dg28/dg30/7g10/dg18/7g233/b9fbffbbf7f7g19/9fffffff7ff7ffffffffbfff",
  "ff7fffff7g34/"]

/-- Packed bitset 5 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask5 : Nat := sunMask% [
  "g169/dfffffdg11/dg17/bg236/effbffabg22/89fffffff7fffffdffedffffeg11/6ffdffeffffffff1ff",
  "fbg23/8fffffag22/a9g16/b8fffffeffffccffffeg12/8g136/4ffffffffdg38/eg20/dg11/dg243/bfff",
  "ffeg29/afffffffdfff8g11/cfffffffdfffffffff9g245/effffeef5g29/7fffff5fffdf5ffecfffffff7",
  "g17/7ffedfffffeg16/7effffeef7g26/eef7fffeffffeeg40/7g48/bffffeg17/eeg10/eg12/8g11/bg16",
  "/dg47/eg35/eg26/bfffff7g29/7g11/7fffff7g158/09fbffebf7g20/a9fffffbf7ffefffffeffbffedf7",
  "fffff7ffeg20/bg10/"]

/-- Packed bitset 6 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask6 : Nat := sunMask% [
  "g119/bfbfbg68/bffbfbbbfffffbg129/bg36/bbbbbbg25/bfbbfffffbbbbbbbbfbfbbg17/7fffffbbg19/",
  "9ffb9fbfbfffbf7g24/7ffffdbffffbfffbfbg238/bf7g38/bf3bg26/9b9bfffffbffbbbfffbfbbg20/bfb",
  "3g20/1f9g33/5fffff9f99ffffbbffbfbbffff3g127/bffffffdff7g14/b9fdfff3g45/dg26/bff9ffffbb",
  "g19/bfbb9ffffffbbbbbbg22/dffdfddffffdddbbbbbbg26/bbffdg25/bg30/dffdff9g11/bfffff7g126/",
  "7fffffffdg18/5g11/7g23/5ffffdg21/7g80/7ff7g11/ddfffffff7g20/dg11/7g16/dg60/7g125/7fffb",
  "f3ff7ff7g14/7bfbfb7bffff7bfbg23/7fffffbfbfffbff7bf3ff7g21/9fbfbfff7f7g17/9f9fffffff3fb",
  "fbg19/7fdg32/"]

/-- Packed bitset 7 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask7 : Nat := sunMask% [
  "g119/bfbfbg71/bfbfffffffbg129/bg77/bfffffffbffbg17/7fffffbbg19/dfff9fbfbfffff7g24/7fff",
  "fdbffffbfffbfbg238/bf7g38/bf3bg26/db9bffffffffbbbg51/5fdg33/5fffffdfddg144/bfffffffff7",
  "g15/dfdfff3g45/dg352/7g26/5g11/7g23/5g26/7g83/7g12/dg28/dg28/dg60/7g234/dfbfffff7f7g19",
  "/9fffffff3fffbg19/7g34/"]

/-- Packed bitset 8 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask8 : Nat := sunMask% [
  "g119/bfbg70/bffbfbbbfffffbg129/bg36/bbbbbbg34/bbbbbbbbfbfbbg17/7fffffbbg25/bfbfffff7g2",
  "4/7ffffdbffffbfffbfbg238/bg40/bfbbg26/9fdbffffffffbbbfffbfbbg44/5fdg33/5fffffdfddg144/",
  "bffffffdg17/b9fdfff7g72/bffbfffffbg19/bg10/bbbbbbg22/dffdfddfffffdfbbbbbbg238/7fffffff",
  "dg18/5g35/5ffffdg21/7g80/7ff7g11/dffffffff7g110/7g236/bfffff7g29/3fffbg19/7g34/"]

/-- Packed bitset 9 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask9 : Nat := sunMask% [
  "g119/bfbg83/bg129/bg36/bbbbbbg35/bbbbbbbfbffbg17/7fffffbbg25/bfbfffff7g24/7ffffdbffffb",
  "fffbfbg238/bg40/bf3bg26/9fdbffffffffbfbfffbfbbg44/5fdg33/5fffffdfddg144/bg24/b9fdfff3g",
  "72/bffbffffbbg19/bfbffffffffbbbbbbg25/dfdffffffffbbbbbbg246/dg18/5g35/5g26/7g80/7ff7g2",
  "0/7g32/7g77/7g129/bffff7g23/7bffff7bg46/7g23/bfffff7g19/bfffffffff3fffbg54/"]

/-- Packed bitset 10 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask10 : Nat := sunMask% [
  "g119/bfbg70/bffbfbfbfffffbg129/bg70/bffffffbfbfbbbfbffbg17/7fffffbbg19/dffbbfbfbfffff7",
  "g24/7ffffdbffffbfffbfbg240/7g38/bfbg27/df9bffffffffbfbg27/bff3g20/5g35/5fffffdf9bffffb",
  "fffbfbbffff7g127/bfffffffff7g14/bdfffff3g398/7fffffffdg18/5g35/5ffffdg21/7g80/7ff7g20/",
  "7g110/7g234/9fbfffff7f7g27/3fffbg19/7g34/"]

/-- Packed bitset 11 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask11 : Nat := sunMask% [
  "g119/bfbfbg14/9bfdfbg21/bfbbbg17/dfdffbff9fbfffffffbg25/bbg16/bbg11/bffffbffffffbffffb",
  "g18/bg10/bbffffbg19/bg36/bbbbbbfbbfbbbbfbg22/bffbbbbbbbfbg26/bbg13/bfffbf9fbf9fbfbbfff",
  "fffffdfffdg21/d9ffffbfffbfbfbg246/dg11/dffdg45/dfdg14/ddfdg45/dfdg15/dg17/dfffffdfddff",
  "ffdg11/dg127/bg11/dffffffdffdf9b9ffffbbg11/bfffbg19/dffffbffff9g26/bfbbffbfbbffffdg13/",
  "bbfbfbffffffbbbbbbfffffffbfbg11/dfffdf99ffffdffbbbbbbg30/dg56/dfffffdfffffdg31/dfffbbf",
  "ffffddg15/bffffffbg11/bdfffbg25/dfffffffdf9fdg24/dg18/dg16/dg18/dg22/ddg21/dg22/ddfdfd",
  "fdg13/dfffdg27/dfdffffffddfdfdg16/dg11/dfffffffdffffffffdg14/dffffdg21/dfffffffdffffff",
  "dg127/bfffffbg29/bfffffbfffffbg23/bfffffbfffffbg26/dfbfffbdg12/bfbfbfbfbf9fffffffbfbfb",
  "fffffdfbg46/"]

/-- Packed bitset 12 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask12 : Nat := sunMask% [
  "g119/bfbg65/dfdg15/bg129/bg36/bbbbbbg35/bbbbbbbfbg26/bbg25/bfbg35/d9ffffbfffbfbg309/df",
  "dg15/dfdg45/dfdg33/dfffffdfddg16/dg127/bg25/9fffffbg72/bffbffbfbbg19/bfbffffffffbbbbbb",
  "g21/dfffdf9bfffffffbbbbbbg142/dg74/dfdg454/bg29/bfffffbg41/bg28/bg25/bfffffffffbfffbg5",
  "4/"]

/-- Packed bitset 13 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask13 : Nat := sunMask% [
  "g119/bfbfbg28/eg14/bffeg18/efffffbfbfbfffffbfbfbg125/ag32/efeefffffff9ffbdffefeeffeeee",
  "fffffffdf9bffdfff8f9f9abfbfffbg19/bffabfffbg15/dff09fbfbeffff7fffdffedffffeffdf7edffff",
  "6ffdf9bffff3fbf9f9fbg20/eff8ffffeaffefcg15/efa8ffeffeg10/b8ffeffeffffecffefefffeffffff",
  "ff8g134/6f5ffffffff9fb9g27/6efffb7f3fffffffff6cfffffffffdffbffdfffffd6dg22/7ff8f37b3ff",
  "1e32g14/5f51bg13/1ff28f5f55df5e56df5fffffdf9bff5f0f8fbeaabf3f2fag125/bff6efef9f7g15/56",
  "4fffbeefafffffff9fffcfffffffd6cfcfffffffdeefff5f6fdg350/6f7fffeeeefdeg16/57d7ffffffff7",
  "fefefdffeeffffffff6ffef5fdeffffcfff5fcg12/7g21/6eeaffef4g15/6ffag14/7f38ffefccff6fffff",
  "ff6fffeefffffcf8g11/bg14/efdfffffffffeg17/edffffeffeg10/eefffdfeffffeg10/dg12/eg21/7ff",
  "af3fb3bf7e32g14/77f3bfffffff7eeeef3fffaf7ff7ff7666effffffffebbff7f3ffff6e6ff3f3eeg122/",
  "eff9fbeeebf7f74g15/eca9ffeeebf76eefff7f6fffe56df76efff77dcffffffff7f6fffffffffbfeeffff",
  "fff"]

/-- Packed bitset 14 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask14 : Nat := sunMask% [
  "g119/bg47/bg27/bfbfffffffbfffbg125/eg43/dfffdffffeeffffeefffffffdfffffdfffefdffeg26/bf",
  "febg19/dff89fffffffff7fffdffedffffeffdffedffff6ffdfbfffff3fff9fbfbg23/8fffffaffffcg17/",
  "a8g16/b8fffffeffffecffffeg12/cg136/5ffffffff9fb9g32/bffbg20/dffbffdfffffdg27/8fffffff1",
  "f32g14/7f79g14/1ff28f5f75ff5ff6dfffffffdfbbff5f3f8fbfbabf3f3fag125/bfffffeg19/7fffffff",
  "ffbg11/eg11/eg13/7f7g354/7fffffeeg19/7g11/7fffeffffeeg11/ef7ffeffffffff7g14/7g29/eg18/",
  "bg22/eeg10/eg12/8g11/bg16/dg83/eg26/bfffffffbg15/7g11/7g11/7g19/bfff7f3fffffffff3f3g12",
  "7/9fbffebf7f75g17/a9fffffbf7ffefffff6ffff76ff7fffff7ffcg20/bg10/"]

/-- Packed bitset 15 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask15 : Nat := sunMask% [
  "g119/bfbg73/bfbfffffffbfbfbg235/bfffbfffbg15/dffbbfffffffff7g15/dfffdffff7ffffdbffffbg",
  "31/9fffffbffffdg17/b9g29/dg17/dg136/5ffffffffbfb9g56/dffbg38/3ff7ff3f33g14/5g29/5ff7ff",
  "5fffffdf9bffffbfffffffff7f3g127/bg25/dfffffbfffbg19/dfffdfffffffdfffffffffdg352/7g26/5",
  "g11/7g23/5g26/7g450/9fbfffbf7f75g17/b9fffffbf7g17/7fffff7g23/bg10/"]

/-- Packed bitset 16 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask16 : Nat := sunMask% [
  "g121/bg73/bfffffffffbg129/bg43/bffbg30/bfffffffbg23/bffbbfffbg15/dffb9fbfbfffff7fffdff",
  "fdg16/7ffffdbffffbfffbfbg25/9fffffbffffdg17/b9g17/dg11/dg17/dg136/5ffffffffbfb9g46/dff",
  "fffffffdffbg38/7ff7ff7ff7g14/5fdg15/dg11/5f57ff5fffffdfdg17/7g127/bfffffffff7g15/dfdff",
  "fbfffbfffffff9fffdfffffffffdfdfffffffdfffffffffdg352/7g26/5g11/7g23/5g26/7g66/dg29/dg2",
  "8/dg28/dg295/9fbfffbf7f75g16/db9fffffff7g17/7fffff7g34/"]

/-- Packed bitset 17 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask17 : Nat := sunMask% [
  "g119/bfbg73/bfbfffffffbfbfbg125/eg59/efffffffdfffffdg35/bffebg22/cg10/7g15/dffedffff6f",
  "fdfffffff3fbg29/8ffffeaffffcg17/a8fffffeg22/ecffffeg12/eg136/5ffffffff9fb9g56/dffbffdg",
  "33/8fffffff1f3ag17/9g26/5ff6ffffffffdfbbffdf3f8fffffff3f3fag125/bfffffeg25/bfffbg23/eg",
  "13/7f7g354/7fffffeeg31/7fffeg17/ef7ffeffffffff7g14/7g29/cg18/ag34/eg24/bg53/eg71/afbff",
  "bbffffag17/bbg40/bffff3fffffffffbf3eeg125/9fbffebf7f74g17/a9fffffbf7ffeg14/7fffff7ffef",
  "fffffff7f7fffffffffbffefffffff"]

/-- Packed bitset 18 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask18 : Nat := sunMask% [
  "fffff8f55f46f67f26f35f22f05f40ffdf88ff7f08fffffff55fdef05f00f07ff0f45fcff0ff00f1df3bf4",
  "7ffcfffffff95f51f0ff00fffff0f95f00fffffffb5f22f95f55ffdf88ff7f0ffadf88fffffff87f00f85f",
  "00fcdfdcfffffff9df39f87ff0f85f00fa7f62f85f00g113/6f1ff10f27f22f35f22ffffffffdfcdff7f19",
  "faff88f45fdef05f04f27f32f67f66fffffff0df28f07ff0f0ff0ff85f40f15f11fffff8f1ff00f2ffa2ff",
  "fffff4dfc0ffdf8cffff08fffffff6dfcff8df89fbffaaf4df44ffff00f0df68f0fff1f0dff0fafff2f0df",
  "02fffffaf15f88f27faaf75faaff5ff8ffdf8fff7fa8fadf88f6dfcef05f88f07f98f47fccfcffeff0dfa8",
  "f07ff8f15f99f85fc8f27faafffff0f1fff4f2ff26f7ff66f1ffc0ffff88ffff19ffff89feffe6f8ff00f0",
  "ff02f4ff4ff0ff00f2ff2afffff0ffff00f8ff40g11/2f17f03f37f33fbffaaf07fc2ffff8ag14/7fc6f0f",
  "f02fffffff47f46f0ff02f0ff3af47ff2f07f02ffff5ff07f02fffff1f15ff8ff7f62f37f26fadfc8ffdf9",
  "8ffff0ffadfe8fffffff0ff00f05f08f65f44f0fff0f0df28f07ff0f07f00f85fc0f45ffffffff0fddf88f",
  "f7f22f35f22f8dfc8ffdfccff7f08fffffff67fe6f05f10f15f40f65f45f1ff08ffdf28f07ffff45ff0f8f",
  "f40f25f02fffff2fffffbff7ff6f77ff6g11/aff7ffefafffaf7fff7f27ff2f27ff2f67ff6f2fff2f2fffb",
  "f2fff2f27ff2fa7ff2fefffefffff2ff7fe2f2ff62f37f22f37f73ffffbaffffaafeffeef67fe7faffaaf3",
  "7f22fffffffaff22f2ff2af27ff2f2fff2fa7f62f27faafffff8f3df00g13/27fe2ffdf88ff7f19fadf88f",
  "55fd7f05f00f07f08f45f44f8ff8cf0df38f07ff0f05f00fffffff05f00fffff0f95ff0fa7f22ff5f33fa5",
  "f69ffdfaaff7ff8fadfa8fc5fe6f85ff0f85f20fffffff8ff2ffadf28fc7ff2fc5f64f8dfecf8dfa8fffff",
  "2f77f72feffeaf77ff2f67f62ffffeaff7f6ffeffeaf6ffe6f67f66f67ff2fffffff6ff62f6ff6ef67ff3f",
  "ffffffe7f62f77f73g20/dfeefaffc8ffdf8fffff88fadf88fcdfcefffffff8df8afcdfcffffffff8dfa8f",
  "ffffef9df89faffebfbffbbfffffcf55f65ff7f77f75f66f45f44ffffeeff7f4ffeffeef5dff7f45f44fcd",
  "fccf67f66fffffff4dfecfffffff6ff44ff5f4cfddfcdfffff0f17ff2fbffbbf35f22f45f64ffffffff7f2",
  "8fffffff45fe6fffffff15f28f45f64f0ff20f0df28f17ffff45f64f85f60g119/0f1df00f2ff62f35f2ff",
  "05ff0ffffaaff7f08fadf88f67fe6f45f4ff05f08f45f44f0ff40f0dffff47ff1f25f04f8ff44ffffff"]

/-- Packed bitset 19 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask19 : Nat := sunMask% [
  "g119/bg28/afffffeffffffffeffaafaffaeg19/afffbfffffffbfffbffffeg119/7eg28/dffffffcf5fff",
  "ff5ff77f7ff7ef7ff66fffffffdffeff5g14/7ff5ff7g11/e3fbffebg22/cdfffffff7ffeffdffe9ffffaf",
  "fdff65ffff6ffdffeff1fff9g13/9ff0g11/c8fbffeaffffeg17/a8fbfff8fffffff9ffb8fdfffcfdfffdf",
  "fffefffffaff9fff8g11/eg17/cfefffeg23/bfffff9fefffefafff8feg11/eg15/8fffffffag20/4ffbff",
  "bffbffbg29/eff9ff3ffffffffcg11/dffbffcg17/cff0g12/8fffffff3ffag17/bffbffe9fffffff0ff20",
  "f0ff6cf6ff64fffffffdffbff0fff8fffffffafffafdg123/bfffffeg25/bfffafffffffafffafffffff6f",
  "ffeg13/6fffbg13/eg338/7efeffeeg22/efffffeef6fff6f6ff66g13/6ff6ffeffeff6g11/eff6effff7g",
  "23/eg18/8g19/affaefdg11/cfffffffffefffffffbfffbfbffbg48/efffff7fffff6g11/6g47/afbffbbf",
  "fff2g18/bfffffffeffe6g10/6eg16/affbg11/aff6g126/1fbffebf3ff2g17/a9ffffebf7ffe7ffffeff1",
  "ff2df5fff5f7ffeffffffff7g11/bffefffffff"]

/-- Packed bitset 20 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask20 : Nat := sunMask% [
  "g154/effffffffeffbafaffbeg19/afffbg136/7eg35/eg22/6eg10/eg17/7g17/efffffeg32/7fffffdg1",
  "1/dff77ffff7ffdffeff1fffbg13/dff0g41/bbfffffafffffffdffb8fffffefdfffdffffeg12/ag136/ef",
  "fffffffbg32/effbff3ffffffffeg17/eg20/3g234/eg25/bfffafffffffafffafffffffeg374/7efeffee",
  "g28/eef6fff6feff76g13/7ff7ffeffeff6g20/7g42/9g19/effbeg13/efffffffffeg11/bffffbg54/7g1",
  "7/6g53/bg23/bg40/eg17/7g128/bffebg22/bbffffebf7fff7fffffffbffbff7fff7f7ffeffffffff7g11",
  "/bg10/"]

/-- Packed bitset 21 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask21 : Nat := sunMask% [
  "g119/bg77/bfffffffbfffbg125/eg37/dg15/effffeefffffffdfffffdg35/bffebg22/cg23/effdffe7f",
  "fff7ffdfffffffffbg29/8fbffeaffffeg17/aafbfffeg17/efdfffdffffefffffbffffffag11/eg124/5f",
  "fffffffbffbg44/dg11/dffbffdg33/8fffffffbffag17/bffbffebg22/6ffffffffdffbffdfff8fffffff",
  "bfffag125/bfffffeg25/bfffag394/7effffeeg28/eefffff6g22/6g53/eg18/ag22/eeg35/bg53/eg23/",
  "6g47/afbffbbffff2g18/bg11/7g10/7g17/bg14/bg129/9fbfffbffff6g17/a9ffffebfffff7g10/effff",
  "ff7ffffeg20/bffefffffff"]

/-- Packed bitset 22 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask22 : Nat := sunMask% [
  "g119/bg47/bg25/bfffbg11/bg125/eg35/eg17/effffeeg10/eg38/bffebg22/ddfffffff7fffffdfffdf",
  "ffffffdffedffff6ffdffeff1fff9g29/8fffffag22/b9fffffefffffffdffb8fffffefdfffdffffefffff",
  "affdfff8g136/5ffffffffbg32/eff9ffbffffffffdg11/dffbffdg249/bfffffeg25/bfffafffffffbfff",
  "eg11/eg13/7fffbg352/7effffeeg28/eef7fffefffffeg13/7ff7fffffeff7g14/7g48/9g23/eg23/eg11",
  "/bg53/eg11/eg11/eg49/bg38/eg11/7g17/effbg141/9fbffebf7g20/b9fffffbf7g15/df7fffff7ffeff",
  "ffffff7g11/bg10/"]

/-- Packed bitset 23 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask23 : Nat := sunMask% [
  "g148/ag17/aag29/bg11/bffffeg119/7g29/dffffffcfdfffffdffffffff7effffe6fffffffdfffffdg14",
  "/7g17/efffffeg38/dffffffffeffffff7ffff7ffdffeffdg20/ag17/eaffffeg17/aafffffag10/bbffff",
  "fefffffdffffeg12/ag11/eg124/eg11/bg35/bg47/7g23/ag17/bfffffebfffffffdffaffffffeffffeff",
  "ffffffdfffffdfffag143/eg29/ag11/eg382/7fffffeeg22/efffffeefffff6ffffeeg16/7fffffeg17/e",
  "effff7g42/8g22/beg35/bffffbg54/7g17/6g52/bbffffbg18/bg40/eg150/bffff6g17/a9g11/7ffffef",
  "ffffaffffff5ffffeg31/"]

/-- Packed bitset 24 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask24 : Nat := sunMask% [
  "fffffefffffffeffaef7g20/8ffffffff5ffdffcffbafdfffefffffffdff7ffdfffffcfffeg10/7bfdff1b",
  "g10/4cg31/affeeg10/3ef8ffdcfcffdcfffffffdff7ff8fffcg10/7fffff2eg113/effff3afaffaag25/e",
  "ffeefefffefbffbffaffbefeff6efffffffeffeffefffffaff2ffaff7ag16/c9faffaag22/89fffffff6ff",
  "cffcfffdffffbefcffccffff6ef4ff6ff0fff9f0fff8fafffaf8ff0afffffefffff8feffaaf7g20/a9feff",
  "eff6ffcefcffb8feffbef5ffddfcffefffffeff4fff8f5ff99fffffffefffafffffefffffefffffff7g21/",
  "dfffffbfefffef8fff8fcfffff5fffff4fffff6fffffffff8fffff8fafffag16/4ffffffffbg32/eff0ff3",
  "ffffffffcfffff5fffff4ff7ff4fffff0ff0ffffffff8ff0g119/afffffag23/ag11/efffff7g17/efffff",
  "6g17/6fffff3g12/bfffffef7g23/efffafffffff6fffafffffff7fffefffffff6g27/eg10/effeffeg26/",
  "effeff6ffeffbffbffbffbffffffffeff6ffffffff6g11/efffffaffag122/affaag23/9fbfffbfdfffff9",
  "fff9f8fffcfffffffcffeffffffffcfffafefffcfffffef8ffa8fffffeffff7afeffeeg22/effeffeef6ff",
  "eefefffefefffeg13/6ff6ff6fffbg10/7bffff7g41/c9faffeaffffdffffffffaffbefeg11/effeffffff",
  "ef9ff89faffebfbffbbfffffeffffedg28/cffffffeg10/7eg10/7eg10/eg11/6fffff7fffffcdg11/bfbf",
  "ffbf3g20/ebfffffff6ffeffffffffbfffff7ff7ffffffff6ffeff3fffff6ff6ffeff6bg124/09faffebg2",
  "2/89ffffebf6ffeff6ff7ff9ffbdf6ff6ff4ffeffffffff4g11/aff6fffffff"]

/-- Packed bitset 25 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask25 : Nat := sunMask% [
  "g40/bg18/bg16/7g23/7ffffffbg85/bg14/7g233/dg38/7g29/7ff7ffbfffbfbfffbfffffffbffbbg19/7",
  "g20/bbfffffff7fffffffffbg29/bfffffbg31/7g27/bg31/7fffffffffbfffffbfbg20/dffffffffbg35/",
  "3g26/7ffffffffbffbg288/bg281/bg41/bg29/bg28/7g68/7ff7g65/dg50/bfffffbffffffffbg126/bg2",
  "3/bg184/5g29/9bfffffbf7fffff7g14/7g26/bg10/"]

/-- Packed bitset 26 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask26 : Nat := sunMask% [
  "g17/ef7g20/effffffff5fffffdfffefdfffeg19/dfffeg10/7g18/dg49/dfffdfdfffdfffffffdfffff9f",
  "ffdg244/effbffabg22/89fffffff7ffcffdfffdffffbffdffcdffff6ffdffeff1fff9f1fffbg23/8fffff",
  "ag22/a9g10/dffdffb8ffffbefdffddffffefffffeffffff8fdfff9g23/eg35/bfffffefffffffdg27/8ff",
  "fffefbg20/4ffffffffbg35/9ffbg20/dfffffdfffffdff5g240/bfffffeg29/ag11/ag11/eg268/eeg23/",
  "dg13/dfffdfdfffcg29/cg22/7effffeeg22/efffffeefffffefffffeg22/eff7g14/7g48/9fbffeaffffd",
  "ffffffffbffbeg16/effffffefffffffbfffbg53/eg11/eg61/bg35/7g35/3g140/0bfbffebg22/abffffe",
  "bf7ffeffffffff9ffbffffffff7ffeffffffff7g11/bg10/"]

/-- Packed bitset 27 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask27 : Nat := sunMask% [
  "g19/7g20/dffffffffdfffffdfffffdg11/dff7ffffffffdg14/7g74/dg11/dfffff9g248/dffbg26/9fff",
  "fffff7fffffdg20/7ffdfffff9fffbf9fffbfbg21/bfffffff7g20/bbfffffff7fffffdfffbfffffffdfff",
  "ffdg15/bf5fffbg31/7g27/bg13/dg11/dg15/bfffffffbg20/dg44/5g17/7fffffdfffffdfffff5ff5g24",
  "0/bfffffff7g39/bg97/7g11/bg14/7g188/dfffffdfffffdg11/dg44/7g89/7g47/dbfbfffbg13/bg29/9",
  "ffdbfbg50/dg29/7g29/7g20/bg71/bfffff7g134/1bg28/9bfffffbf7g11/9ffffffff7g14/dg11/bg10/"]

/-- Packed bitset 28 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask28 : Nat := sunMask% [
  "g13/efffef7g29/7fffffefffeg25/efffeg10/7g17/ddg34/eg11/beg11/dg13/afffdg136/7eg35/efff",
  "ffeg16/6eg10/eg11/efffff7g17/efffffeg32/7ffeffffffdg10/edffff6fffffeff3fff9fbfffbfffff",
  "ffbff0g41/bbg13/effb8g11/dfeffefffffeffefff8ffffbbg23/eg35/bfefffefafff8g13/efffffefff",
  "ffffff8fffffffbg20/effffffffbg32/effbff3g20/eg11/effeg11/3g234/eg29/efffffffefffag382/",
  "7efeffeeg28/eefffffefefffeg19/effeff6g20/7g42/dffffeeg49/bfffffbffbg48/eg11/eg11/eg53/",
  "bg23/bg40/eg11/efffff7g125/cffbffebg22/bbffffebf7ffeg23/eg20/bg10/"]

/-- Packed bitset 29 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask29 : Nat := sunMask% [
  "g118/7g27/7f7fffffeafffffffe7f22fe7f22fefffeg13/efffbg10/7bg124/5fffffeeg14/dfffffff5d",
  "fffffcfdffdeff7f77ff7f7fff7f66fffffffdffeffd7g13/7g24/efffffffdffd6g25/dffdffffffeg10/",
  "3ffdfffffdg17/dff1g24/eg16/bbffff9afeffcefcff88fefffefffffdfeffeffffffffefffag134/7feg",
  "12/bg28/eeffff33fffffffe7f6ffeffa6fffffffe7ffag14/7f3g17/effffffefefffeg10/bfffffebfff",
  "ffffeffaafffffafefffeg13/efffag28/efffffefffdg11/dfffff7f7dfffffffeffeffe5f5dffff6ffe5",
  "f6dffff6efffffffeg14/7ffedfcg18/eg29/affffffff7ffefffffaff7g32/bg338/7f7ffeffeefffffef",
  "e7f66g10/7fffffeefefff7fe7f66ff7ff7g10/77feffeffeg18/7f7g29/eag11/9g10/deg10/baffffeff",
  "ffffffddg20/bffffbg21/dff6fc5ff6g23/7fc7ffffefffffffff6fffffffdg24/dg11/7ffffffffbffff",
  "fbff5f7g12/9g11/eg10/6eg11/bffdfefff7g13/7bg122/dffffffffbffdffffdfff7ffffffff7f3fffdf",
  "fbfffff7fddfdfffffbbfffff7ffff73ffffffff7g21/"]

/-- Packed bitset 30 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask30 : Nat := sunMask% [
  "g163/effaag29/bg11/bg124/5g29/dffffffcfdffdg15/7fe6fffffffdfffffdg14/7g83/7ffdfffffdg1",
  "7/dff9g41/bfffffdag10/bbg11/dffffeg12/ag134/7feg48/bffffffff7g20/ag14/7f7g41/bfffffebg",
  "10/affffffffeg17/efffag143/eg29/ag11/effffffff7g32/bg479/9g10/dg27/dg20/bffffbg21/dg32",
  "/7g17/6fffffffdg24/dg20/bg23/9g38/dg19/7g123/dffffffffbffdg19/bg12/7g17/7g36/"]

/-- Packed bitset 31 in the quad geo1r03neg x certificate. -/
noncomputable def certificateQuadGeo1R03NegXMask31 : Nat := sunMask% [
  "g163/effbefffffffefffeg13/efffbg136/7g36/eg22/76g28/7g24/eg58/7g29/1g24/eg16/bbffffdaf",
  "fffdffeffb8g11/dfeg11/efffag184/3g47/3g24/eg16/bffffffbfffffffefffafffffffefffeg13/eff",
  "fag143/eg29/ag11/eg382/7ffefffefffffeg23/efffff7feff76g16/7ffefffffeg20/7g42/dg10/dg53",
  "/bg24/6g29/7g17/6g53/bg23/bg58/7g132/bg22/bffffffbfffff7g17/7ffff7g31/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R03NegXMask0
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := (sunMask% ["g2160/"])
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := certificateQuadGeo1R03NegXMask1
private noncomputable def m6c0 : Nat := certificateQuadGeo1R03NegXMask2
private noncomputable def m7 : Nat := certificateQuadGeo1R03NegXMask3
private noncomputable def m8 : Nat := (sunMask% ["g2160/"])
private noncomputable def m9 : Nat := certificateQuadGeo1R03NegXMask4
private noncomputable def m10 : Nat := (sunMask% ["g2160/"])
private noncomputable def m11 : Nat := certificateQuadGeo1R03NegXMask5
private noncomputable def m12 : Nat := certificateQuadGeo1R03NegXMask6
private noncomputable def m13 : Nat := certificateQuadGeo1R03NegXMask7
private noncomputable def m14 : Nat := certificateQuadGeo1R03NegXMask8
private noncomputable def m15 : Nat := certificateQuadGeo1R03NegXMask9
private noncomputable def m16 : Nat := certificateQuadGeo1R03NegXMask10
private noncomputable def m17 : Nat := certificateQuadGeo1R03NegXMask11
private noncomputable def m18 : Nat := (sunMask% ["g2160/"])
private noncomputable def m19 : Nat := certificateQuadGeo1R03NegXMask12
private noncomputable def m20 : Nat := (sunMask% ["g2160/"])
private noncomputable def m21 : Nat := (sunMask% ["g2160/"])
private noncomputable def m22 : Nat := certificateQuadGeo1R03NegXMask13
private noncomputable def m23 : Nat := certificateQuadGeo1R03NegXMask14
private noncomputable def m24 : Nat := certificateQuadGeo1R03NegXMask15
private noncomputable def m25 : Nat := certificateQuadGeo1R03NegXMask16
private noncomputable def m26 : Nat := certificateQuadGeo1R03NegXMask17
private noncomputable def m27 : Nat := (sunMask% ["g2160/"])
private noncomputable def m28 : Nat := certificateQuadGeo1R03NegXMask18
private noncomputable def m29 : Nat := (sunMask% ["g2160/"])
private noncomputable def m30 : Nat := certificateQuadGeo1R03NegXMask19
private noncomputable def m31 : Nat := certificateQuadGeo1R03NegXMask20
private noncomputable def m32 : Nat := certificateQuadGeo1R03NegXMask21
private noncomputable def m33 : Nat := certificateQuadGeo1R03NegXMask22
private noncomputable def m34 : Nat := certificateQuadGeo1R03NegXMask23
private noncomputable def m35 : Nat := certificateQuadGeo1R03NegXMask24
private noncomputable def m36 : Nat := certificateQuadGeo1R03NegXMask25
private noncomputable def m37 : Nat := certificateQuadGeo1R03NegXMask26
private noncomputable def m38 : Nat := certificateQuadGeo1R03NegXMask27
private noncomputable def m39 : Nat := certificateQuadGeo1R03NegXMask28
private noncomputable def m40 : Nat := certificateQuadGeo1R03NegXMask29
private noncomputable def m41 : Nat := (sunMask% ["g2160/"])
private noncomputable def m42 : Nat := certificateQuadGeo1R03NegXMask30
private noncomputable def m43 : Nat := certificateQuadGeo1R03NegXMask31
private noncomputable def m44 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [24154, 45999, 161531, 17111, 17154, 158142, 117, 13771, 76445, 13843, 62533, 25193, 29717,
    13717, 49251, 46262, 372, 67569, 130759, 77862, 135002, 17439, 134202, 19752, 25252, 52897,
    24232, 101417, 162171, 72135, 453, 113785, 399, 411, 86703, 34015, 168420, 199040, 135041,
    34150, 140717, 92077, 92202, 130869, 17663, 31908, 24324, 939, 97558, 51194, 13960, 1050,
    80535, 97534, 125790, 68777, 97640, 76844, 23580, 130129, 19836, 55998, 208719, 177215,
    164692, 87244, 150182, 5947, 62675, 25896, 18009, 105243, 49271, 22121, 33268, 31726, 15513,
    145863, 191941, 87088, 191883, 50482, 54873, 35823, 19099, 1556, 14934, 5822, 34344, 78945,
    80290, 35080, 35119, 51590, 85881, 40173, 79198, 102109, 14708, 164836, 35805, 82044, 179373,
    87403, 50573, 40653, 35200, 63078, 98230, 67233, 8349, 112217, 8387, 147939, 77072, 63478,
    112250, 66370, 131743, 176065, 77100, 119212, 26853, 51887, 162584, 73528, 64175, 27261,
    27494, 8150, 157561, 91707, 136601, 8889, 136845, 80584, 40132, 34861, 126963, 27362, 61450,
    162899, 95546, 137464, 63396, 161869, 174649, 135868, 120052, 68902, 9112, 141868, 68925,
    92874, 63949, 2656, 153814, 165416, 8566, 115959, 17900, 72976, 53577, 69015, 137528, 141277,
    101856, 131855, 41427, 85903, 14832, 179514, 69053, 20957, 51951, 24040, 68584, 128166,
    102381, 56896, 128182, 19159, 104695, 153364, 20428, 93018, 42042, 15966, 110785, 161240,
    36313, 41604, 32265, 71077, 184652, 3020, 18133, 162984, 60728, 87530, 109252, 114184, 140401,
    51380, 159027, 77394, 137501, 154964, 87120, 2109, 82318, 59822, 40930, 41572, 174925, 93029,
    8932, 98539, 86835, 153380, 137235, 184517, 149467, 106766, 171314, 10603, 106843, 43349,
    208720, 187292, 188337, 3974, 74085, 171795, 166982, 165772, 43558, 160064, 81754, 201313,
    151645, 107049, 193754, 126602, 138430, 136894, 195277, 126650, 178872, 11043, 189124, 169659,
    185292, 102867, 107113, 151781, 112781, 158479, 208747, 138562, 99901, 206389, 208757, 50148,
    176293, 88925, 99938, 151839, 16424, 208778, 170769, 100075, 169913, 110400, 208789, 11555,
    94224, 83808, 208806, 21367, 95132, 129040, 37516, 83883, 201083, 94277, 48728, 145690,
    208816, 81023, 44548, 208841, 138647, 142996, 86971, 85588, 37678, 84129, 134660, 96607,
    111344, 147164, 204036, 162112, 94445, 147255, 100475, 208856, 175248, 208872, 208893, 147375,
    159233, 208907, 208918, 107857, 173096, 147390, 175327, 147407, 196271, 48896, 192246, 170897,
    100660, 86484, 118610, 208942, 18623, 140969, 187980, 208959, 113348, 208964, 12481, 208978,
    140221, 68260, 208992, 190376, 154210, 206861, 160874, 108117, 45260, 114592, 59161, 192877,
    182820, 152598, 12728, 114637, 113560, 78248, 89805, 196745, 171501, 196699, 117795, 209021,
    182850, 136803, 29549, 209032, 30698, 153533, 173819, 183243]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [5493]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5493]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [5493]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [5493]
private theorem eq5 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [17095, 136494, 5564, 17120, 46026, 13592, 5625, 110610, 17261, 33681, 17419, 29713, 190,
    134778, 153580, 46168, 55702, 59543, 32601, 362, 19427, 19496, 65872, 68669, 21572, 141677,
    68520, 130759, 55771, 50305, 46178, 13962, 973, 68695, 14231, 80677, 816, 129883, 55482,
    134787, 59862, 1122, 19593, 150090, 39129, 34586, 52813, 165643, 155386, 14529, 144196, 90018,
    161562, 68777, 51019, 5827, 164678, 23927, 49404, 140688, 148964, 150221, 147804, 97609,
    177215, 145746, 39871, 72037, 6112, 34015, 32646, 22745, 67433, 134310, 46663, 17663, 150303,
    67601, 1211, 65957, 6927, 154487, 77902, 141703, 25638, 155374, 90793, 81825, 155434, 175542,
    39113, 33294, 72238, 80516, 23779, 168478, 67641, 32632, 39383, 29869, 38950, 14986, 71839,
    40368, 40031, 111642, 92610, 1390, 103523, 177250, 121778, 150359, 62143, 98034, 20149, 72400,
    134371, 194320, 102140, 175444, 63243, 59685, 20098, 7206, 206254, 47252, 47275, 56570,
    144995, 149861, 50407, 46816, 167998, 56472, 102122, 105639, 15077, 66274, 73149, 178464,
    32929, 92775, 40403, 15011, 115601, 114049, 56990, 57016, 126920, 22707, 98560, 108917, 54396,
    46834, 90128, 46937, 26365, 55567, 34896, 102158, 119064, 98681, 87519, 153949, 27106, 2514,
    9573, 8564, 126062, 85167, 184888, 137320, 92898, 186682, 206518, 26505, 103910, 41604, 18085,
    21732, 165203, 51590, 102087, 40983, 7817, 178199, 102204, 166453, 72836, 127736, 119854,
    68008, 105683, 118887, 110659, 22857, 153293, 150781, 131743, 121899, 166127, 32789, 82412,
    67295, 135090, 8127, 80822, 121366, 101619, 22523, 9362, 26914, 68584, 157565, 136605, 40872,
    150700, 174904, 51495, 142041, 2231, 183492, 2256, 69091, 8926, 98501, 62114, 103803, 135337,
    63871, 135145, 69124, 131706, 59987, 9050, 131410, 67470, 192412, 73287, 95327, 63497, 68017,
    150741, 9169, 144743, 56882, 148511, 102246, 57352, 173559, 105715, 8630, 120960, 80046,
    77438, 68065, 157549, 64147, 40821, 3223, 209054, 82340, 56896, 118192, 27271, 85235, 101965,
    69375, 136844, 183819, 14925, 63817, 57268, 87786, 153380, 15745, 109094, 176119, 53495,
    55569, 96288, 64086, 42163, 161157, 2198, 32963, 145946, 24750, 57447, 95365, 82674, 171733,
    137654, 165216, 195878, 171236, 157601, 209068, 9809, 137755, 206288, 161248, 82829, 3419,
    163289, 159839, 159842, 191423, 142235, 173989, 66695, 9942, 192433, 88043, 209085, 127291,
    197267, 209091, 143862, 209113, 146334, 193543, 42657, 3558, 137936, 209127, 209141, 18388,
    184995, 208350, 116324, 183900, 187664, 93413, 138023, 209163, 209181, 209186, 176013, 155097,
    43043, 104126, 127508, 205696, 132377, 199223, 209201, 155108, 123244, 209217, 3766, 110553,
    209233, 97151, 88368, 183558, 156183, 192548, 3852, 110231, 33360, 106666, 163496, 73978,
    142387, 135437, 209262, 146576, 88462, 74003, 203181, 172409, 176178, 43426, 209265, 3976,
    112651, 209291, 166982, 203821, 180564, 90304, 125534, 74196, 52702, 132673, 28332, 88654,
    209296, 190590, 74499, 129712, 174337, 21234, 173671, 44077, 80074, 185387, 209320, 44125,
    118920, 183086, 205020, 209329, 196137, 209349, 156670, 162029, 75227, 160625, 107531, 153484,
    122120, 161644, 147047, 186996, 138667, 125375, 172748, 5114, 174576, 190283, 172816, 143063,
    177837, 147079, 180059, 117272, 85360, 89278, 189223, 119134, 53961, 149073, 136852, 117329,
    107733, 147164, 204036, 192789, 147247, 175252, 94469, 104320, 209367, 114511, 147390, 156828,
    118607, 190356]
private theorem eq6c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1)
  c6c0 = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [176933, 159253, 129198, 175327, 189303, 145349, 100597, 118610, 92161, 85466, 170925, 111107,
    209383, 199865, 130407, 155280, 111146, 179143, 201306, 209403, 25048, 170692, 113560, 152633,
    143382, 206025, 65411, 143404, 167626, 209413, 154162, 78731, 76122, 209429, 31223, 52785,
    79889, 174322, 108445, 162565, 13069, 209444, 173395, 197641, 104495, 209464, 202732, 207027,
    134713, 45693, 195344, 201165, 65753, 192169, 209476, 209491, 153056, 154924, 203824, 193016,
    84929, 195742, 89982, 59475, 13483, 108821]
private theorem eq6c450 : m6c0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [134824, 33651, 17197, 13600, 18708, 18702, 17154, 158142, 5522, 19582, 372, 38744, 49251,
    46240, 62535, 153168, 77924, 121237, 59568, 145735, 76426, 21933, 5762, 33757, 25896, 46089,
    68510, 54813, 13912, 6835, 67016, 571, 6191, 1070, 25686, 136446, 49656, 125754, 39269,
    101267, 131026, 17968, 196804, 31624, 6174, 150044, 33521, 14251, 23580, 14375, 34673, 49429,
    92202, 178421, 81208, 125301, 101391, 40620, 90159, 32141, 24656, 115957, 111519, 70783,
    53220, 112136, 70832, 14670, 35080, 26157, 165678, 7621, 80740, 149883, 79329, 124616, 35165,
    98082, 119786, 53339, 122751, 145437, 85216, 82171, 77072, 146077, 57120, 119907, 9376, 79547,
    15922, 1232, 24326, 1310, 5964, 40351, 40417, 137165, 118158, 7241, 53107, 98144, 26470,
    15168, 179532, 159468, 8397, 141611, 1882, 67081, 129606, 56850, 19121, 73349, 154273, 23085,
    63543, 41230, 54932, 79532, 105953, 209518, 53681, 145478, 69613, 112331, 114317, 69689,
    168585, 193473, 209529, 106766, 142428, 90997, 171897, 169530, 43501, 28188, 179640, 209547,
    167213, 209557, 209571, 190846, 44493, 83932, 196212, 81048, 95619, 75647, 160878, 121499,
    154526, 196329, 127659, 202037, 31429, 139054, 175406]
private theorem eq7 : m6 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [5493]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [24155, 55391, 53, 31490, 22427, 33679, 53196, 103668, 31462, 17764, 46228, 33849, 137002,
    51178, 103288, 87231, 21944, 55801, 187268, 101287, 255, 34354, 6075, 113730, 139300, 157471,
    81821, 76875, 54075, 65907, 34225, 67803, 150417, 40484, 90587, 90919, 40009, 56037, 1584,
    126851, 111527, 80641, 203501, 96633, 114101, 18132, 122233, 91674, 87647, 135154, 73333,
    66460, 42157, 79447, 150785, 131571, 114714, 91923, 209595, 161659, 149069, 190421, 209600,
    209623, 166072]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [5493]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -1, -3) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [45999, 50300, 55391, 53, 31490, 46155, 66079, 81821, 208719, 31462, 17276, 171072, 34354,
    32813, 1182, 130967, 25252, 34225, 103288, 56173, 49477, 13972, 25841, 54075, 14301, 113730,
    6279, 190519, 115542, 54726, 26663, 150531, 135154, 51178, 97558, 54677, 1584, 71532, 40484,
    90587, 90919, 127816, 114101, 164751, 82045, 91674, 90599, 199821, 87913, 163233, 151086,
    180486, 141628, 88547, 165772, 177641, 107451, 197524, 123858, 209600, 174374]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -3, -1) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [24155, 25140, 17116, 5515, 18708, 53, 5522, 22427, 52471, 158142, 33679, 161530, 18673, 38744,
    25182, 103668, 22094, 50809, 24171, 121237, 80201, 145735, 153738, 101337, 59558, 251, 29773,
    31574, 65900, 49251, 141140, 21566, 135002, 25745, 101287, 68496, 55801, 978, 187268, 148949,
    139300, 34354, 76875, 55493, 80166, 23761, 103738, 137041, 5700, 121754, 56037, 25258, 125300,
    6174, 51084, 196804, 24382, 105226, 39765, 22611, 191268, 6583, 111527, 171072, 26016, 67803,
    203501, 119748, 144464, 19539, 81821, 1232, 5862, 25686, 52916, 150240, 131026, 34784, 9474,
    14670, 165678, 90587, 96633, 72568, 162501, 17865, 90159, 168397, 9132, 114184, 73520, 131571,
    104717, 76525, 49656, 1039, 134298, 150417, 119741, 154355, 24472, 7904, 122277, 125318,
    85216, 7937, 141611, 82226, 95743, 42121, 207832, 73333, 19121, 32671, 26753, 87567, 36150,
    150785, 131797, 158389, 131526, 131548, 9380, 91769, 15922, 149601, 154630, 49960, 96577,
    171897, 93658, 167882, 163657, 58075, 132733, 90725, 109708, 142772, 94224, 122437, 184568,
    194057, 81401, 148620, 209646, 23257, 196329, 166072, 174393]
private theorem eq12 : m6 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-4, -3, -3) (0, 1, 1) c12
  = m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [50300, 55391, 78100, 134824, 31490, 30106, 1848, 19582, 849, 97588, 178417, 90767, 80641,
    19051, 33849, 150044, 101267, 65907, 35165, 92402, 113911, 8548, 2060]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [55391, 78100, 54023, 135011, 97588, 34760, 55409, 33849, 29832, 86131, 136965, 20494, 56140,
    127449, 269, 72088, 571, 65907, 80641, 178417, 92402, 18124, 67238, 113911, 8548, 86642,
    161659, 32359, 192831, 209652, 166280]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [78100, 79092, 31488, 54023, 19582, 97596, 86131, 174404, 55409, 33849, 61112, 31339, 150044,
    136965, 20494, 119077, 80641, 127449, 269, 17439, 97423, 65907, 35165, 92402, 18124, 35879,
    67238, 8548, 121879, 2060, 26813, 90966, 31900, 86642, 112936, 32359]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [50300, 55391, 31490, 33881, 1848, 23505, 19582, 13912, 849, 101267, 90767, 34760, 115472,
    113730, 49495, 178417, 26157, 7685, 18124, 20756, 113911, 2062, 36226, 36254, 10610, 112936,
    5045, 192831, 166280]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [24155, 0, 53, 33679, 22427, 25182, 62533, 153168, 101337, 53196, 78100, 52471, 114675, 103668,
    123, 24171, 22094, 80201, 79092, 31666, 31574, 251, 65900, 121237, 61112, 153738, 13709,
    145735, 19582, 137002, 187268, 17439, 62779, 5749, 55801, 33849, 125754, 25745, 135002, 19539,
    34354, 62688, 80166, 49437, 26016, 26035, 51178, 76875, 50421, 51084, 79201, 54194, 21944,
    68496, 101267, 34225, 111527, 52916, 145822, 150044, 24382, 31624, 80641, 131205, 154309,
    34800, 90919, 5700, 97596, 56037, 39196, 22611, 191268, 203501, 14670, 150417, 40484, 149883,
    92451, 35165, 90159, 24656, 71404, 78156, 81634, 196804, 1310, 165678, 20532, 86220, 92402,
    41666, 162791, 7904, 125318, 85216, 82226, 140110, 63949, 119685, 150408, 2060, 19121, 154273,
    66460, 42157, 125082, 166086, 178489, 79449, 87056, 110673, 73528, 131571, 9376, 155843,
    27494, 73880, 149601, 114714, 154630, 191983, 134550, 27510, 209676, 43351, 156261, 148626,
    52087, 127524, 88579, 80854, 179640, 130498, 112936, 94224, 209687, 37477, 37594, 32342,
    209710, 194059, 5136, 75428, 44708, 209718, 194948]
private theorem eq17 : m6 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-4, -1, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [5493]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [5515, 5522, 54023, 17116, 158142, 49177, 55409, 33757, 46149, 31488, 86131, 174404, 121754,
    134193, 6853, 119077, 96633, 128387, 978, 25686, 136965, 150240, 9474, 122277, 73333, 73750,
    26813, 131797, 131548, 91769, 127449, 86642, 122437, 23257]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [5493]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [5493]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [134824, 18708, 50300, 25140, 31490, 55391, 158142, 53, 17197, 5522, 23505, 19582, 49251,
    157457, 255, 38744, 31462, 49226, 121754, 76426, 145735, 68510, 21566, 5762, 81821, 33521,
    24171, 119529, 5700, 70783, 6490, 67803, 849, 49656, 17456, 131085, 154952, 101267, 171072,
    19051, 14251, 17574, 90767, 131026, 54677, 25701, 113730, 126851, 31624, 571, 34354, 1039,
    134298, 71532, 530, 39765, 25258, 17764, 56173, 114035, 145437, 34568, 13972, 23563, 110316,
    178421, 103288, 7007, 144986, 1658, 59715, 110777, 203501, 82045, 162501, 90159, 114184,
    87567, 140367, 32813, 47698, 54075, 1584, 25686, 6583, 190519, 124708, 92626, 7241, 34784,
    191940, 80740, 90587, 164710, 17865, 15168, 9132, 135154, 32141, 143773, 1960, 32671, 51419,
    79447, 197921, 105732, 1232, 6166, 101672, 22677, 101997, 111910, 105266, 97915, 150417, 7621,
    8317, 96633, 114101, 149898, 15090, 26663, 24472, 41666, 150531, 159468, 141611, 73243, 73268,
    32127, 90599, 113911, 2062, 61504, 2717, 61526, 150785, 91221, 150821, 64116, 131517, 26847,
    47946, 126144, 41330, 32187, 141914, 126098, 174082, 193444, 69451, 114317, 209740, 209747,
    121000, 99174, 116162, 192309, 18373, 209766, 146375, 159922, 180486, 176147, 176206, 169530,
    28152, 43501, 88547, 165772, 88579, 83379, 209784, 93727, 209792, 209557, 120358, 209595,
    187120, 58530, 197524, 66804, 121499, 168190, 196329, 209600, 209623, 166072, 164525, 133970,
    184340, 174374, 206071]
private theorem eq22 : m6 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-4, -3, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [33651, 13600, 25162, 77924, 76473, 25424, 21933, 33757, 66079, 17276, 23754, 13912, 25841,
    23580, 130945, 125301, 6191, 101391, 46089, 76860, 49477, 30811, 30918, 145620, 150044,
    105202, 25221, 1310, 5964, 40351, 26106, 7539, 118158, 54726, 86075, 85216, 8397, 155543,
    56850, 19121, 2765, 57410, 112331, 146224, 137821, 191818, 154034, 94011, 107451, 133193,
    37643, 127659]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [24155, 22427, 5513, 17171, 18673, 17116, 121237, 33881, 135002, 76473, 23754, 25182, 187268,
    139300, 101337, 125300, 51084, 46089, 13912, 25841, 25221, 105226, 26157, 71997, 24382, 49495,
    9474, 86075, 137465, 85216, 207832, 36522, 131571, 10610, 133193, 37643, 194057, 28999,
    174393]
private theorem eq24 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [24155, 22427, 78100, 33651, 17116, 121237, 101337, 25182, 46228, 103668, 135002, 30106, 187268,
    139300, 51084, 92202, 1070, 125300, 46089, 97588, 31042, 105226, 103738, 26157, 159430, 13912,
    71997, 55801, 150044, 56037, 24382, 9474, 86075, 26470, 122277, 85216, 19121, 73520, 131571,
    15922, 163657, 167213, 130498, 142772, 194059, 45464]
private theorem eq25 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [33651, 5513, 13600, 17116, 17171, 25162, 23719, 25424, 76473, 67618, 33757, 105202, 17276,
    13912, 25841, 23580, 137465, 118836, 46089, 23754, 59568, 72014, 30811, 25221, 49546, 128388,
    145620, 148044, 76860, 1310, 26106, 7539, 101713, 86075, 9028, 155543, 60017, 72943, 8045,
    57410, 10610, 107451, 133193, 37643, 194057, 110065, 152869]
private theorem eq26 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [5493]
private theorem eq27 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [45999, 134824, 46044, 23505, 55391, 158142, 33681, 76426, 29713, 19582, 23741, 59568, 5727,
    33757, 76490, 25424, 46089, 110610, 31462, 29796, 19496, 176, 141679, 32525, 19601, 173533,
    171928, 130707, 72070, 6279, 140327, 31624, 161578, 25252, 14100, 113730, 55502, 39269,
    187279, 141511, 101534, 22016, 33268, 49477, 144944, 140092, 168489, 34384, 6218, 399, 208719,
    24220, 209808, 87244, 22666, 31748, 76657, 17968, 34569, 14251, 24176, 29869, 111562, 66079,
    15513, 14375, 39113, 76844, 39129, 164676, 155403, 25841, 894, 1310, 5964, 1584, 150088,
    47698, 70783, 1232, 92361, 96850, 13962, 973, 137017, 1568, 23580, 14454, 168508, 77197,
    147825, 154309, 7621, 149863, 50407, 46816, 62114, 7051, 7809, 119172, 40672, 166453, 24472,
    72661, 15168, 40313, 35265, 9520, 135145, 200137, 20647, 159468, 69137, 35399, 2514, 114184,
    77380, 8564, 115957, 41460, 51951, 98327, 26914, 139433, 92235, 53043, 104662, 61403, 92498,
    14550, 67811, 63107, 40434, 148367, 47275, 18085, 177250, 180237, 56591, 35111, 155553,
    155581, 46834, 154673, 62143, 79329, 176053, 78300, 194320, 119786, 41019, 7447, 61450, 67025,
    105368, 49810, 98681, 26663, 72836, 47412, 129597, 162994, 155543, 7969, 140765, 72897,
    161179, 20292, 119671, 79361, 27434, 159027, 2656, 150781, 24656, 155069, 174082, 104695,
    57410, 94844, 155495, 206254, 92643, 204212, 35080, 193399, 30156, 32868, 167996, 120038,
    119762, 137295, 56289, 73195, 63396, 150531, 7937, 73243, 155530, 127736, 73298, 165404,
    51404, 164901, 2109, 82314, 197921, 91221, 126144, 82340, 73494, 87031, 157561, 8889, 22677,
    7241, 191323, 144382, 164836, 98240, 169051, 115574, 8695, 95575, 41330, 69283, 27238, 131526,
    180143, 66537, 203722, 110870, 209830, 92259, 193444, 145468, 159670, 57464, 150981, 57477,
    165216, 209855, 195878, 171236, 165830, 109454, 209068, 69613, 209865, 114317, 3352, 209887,
    48203, 190721, 57670, 106183, 186239, 168585, 209901, 209907, 204918, 189978, 171604, 138084,
    10209, 146420, 67119, 99605, 194525, 146514, 177545, 141628, 10544, 197883, 48392, 201500,
    74043, 193689, 125518, 209928, 169530, 48453, 106988, 160042, 165772, 201313, 186491, 4494,
    93878, 161607, 43825, 132870, 175059, 209944, 104898, 85574, 146859, 187193, 209964, 209979,
    138514, 205781, 74550, 209987, 44005, 210012, 99901, 210031, 107175, 209557, 151958, 74912,
    11555, 161994, 187120, 210033, 210056, 210072, 157898, 210090, 169974, 188187, 44368, 107418,
    107451, 122454, 204001, 44548, 197524, 161657, 133193, 196212, 192062, 147286, 170129, 100475,
    175252, 140465, 44970, 210102, 75625, 16695, 179439, 12431, 201729, 113363, 210118, 210131,
    110024, 12518, 210151, 183272, 206175, 138946, 193897, 66784, 113444, 193368, 206874, 175332,
    152598, 209403, 210167, 152609, 113562, 202037, 210188, 210204, 171501, 170929, 141461,
    152830, 209444, 173395, 205497, 198972, 152939, 175406]
private theorem eq28 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-2, -1, 1) (0, 1, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat := [5493]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-4, -1, 3) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [33651, 17171, 17120, 5564, 31490, 25140, 50300, 18708, 5522, 136494, 38856, 76473, 46178,
    145735, 65872, 49251, 72014, 21566, 38744, 17419, 17276, 126877, 130759, 68510, 32601, 14260,
    61034, 90018, 101267, 127760, 118836, 5625, 119580, 153580, 17456, 150221, 167837, 55702,
    108892, 23719, 105202, 126851, 155374, 81656, 147804, 134778, 816, 459, 39773, 67618, 168478,
    14231, 33521, 165643, 902, 23563, 54075, 25686, 110316, 97472, 101672, 9573, 1952, 34354,
    33294, 76860, 5827, 13972, 1211, 122769, 190519, 144986, 40403, 124708, 63237, 108979, 15011,
    105270, 92626, 1390, 110777, 97915, 34784, 54726, 90128, 8317, 124210, 131160, 72435, 1824,
    128388, 122749, 87519, 112175, 148044, 176119, 135154, 32141, 22861, 180308, 102407, 849,
    51019, 134859, 111519, 5927, 25221, 111910, 40421, 98034, 114101, 40620, 149898, 103404,
    136170, 82045, 17865, 135337, 41666, 82171, 15761, 131420, 9132, 87805, 68008, 24624, 119877,
    61804, 96090, 101887, 118192, 27271, 169104, 95365, 210222, 210228, 171733, 177351, 87913,
    206288, 181866, 142173, 121000, 210249, 206690, 99511, 109534, 184088, 165548, 191532, 83257,
    43501, 169546, 193216, 88557, 120358, 24866, 168718, 147047, 37643, 159338, 164239, 186351,
    104322, 209367, 114511, 176929, 38231, 144656, 76042, 143256, 65152, 121499, 168190, 196329,
    110065, 209600, 191697, 167817, 153513]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-4, -3, 1) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [18702, 53, 372, 23794, 18775, 55693, 101336, 77911, 46518, 21660, 53195, 25464, 31265, 62947,
    72223, 39561, 85001, 97640, 24352, 119480, 139266, 103288, 97507, 19593, 207632, 153775,
    171072, 14561, 101713, 105313, 32915, 67937, 98908, 46297, 150182, 53231, 62919, 23927, 39415,
    19784, 19699, 61250, 87318, 96870, 54827, 54714, 98560, 46915, 46937, 92701, 143719, 123055,
    210257, 210275, 57994, 197471, 23228, 210300, 199900, 210315, 174374, 129798]
private theorem eq31 : m30 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -5, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [5513, 17197, 49214, 17103, 53, 49226, 59543, 21973, 131085, 17574, 21572, 24171, 154952, 85001,
    9028, 19593, 130945, 153775, 90797, 171072, 14986, 92610, 49546, 101713, 134371, 150050,
    54677, 34739, 30811, 1122, 103288, 94731, 54827, 54714, 103523, 109175, 203501, 98560, 80740,
    90587, 96633, 119064, 53333, 137465, 92701, 199821, 210257, 57994, 209329, 170925, 199900,
    155280]
private theorem eq32 : m30 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -7, 1) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [18702, 17197, 17103, 53, 13592, 59543, 372, 18775, 49226, 101336, 21933, 23794, 21572, 21660,
    97507, 46230, 39561, 154952, 19593, 22745, 90797, 171072, 19784, 80740, 53333, 14529, 103288,
    14561, 54827, 54714, 26106, 98560, 46937, 134371, 119064, 56850, 199821, 209595, 209329,
    123858, 23228, 170925, 155280, 174374]
private theorem eq33 : m30 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -5, 1) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [32474, 17197, 49214, 33808, 53, 46230, 55693, 53195, 110461, 149848, 24352, 85001, 150050,
    34125, 62869, 9028, 144963, 55771, 56046, 62919, 72223, 92610, 49546, 41045, 20740, 46297,
    34739, 53231, 24373, 19593, 46343, 171072, 19699, 61250, 94731, 87318, 14561, 96870, 87342,
    54827, 54714, 158499, 49788, 109175, 101713, 40498, 191872, 96633, 91340, 46915, 103940,
    46937, 134370, 105313, 53333, 137465, 92701, 67937, 148051, 187556, 210257, 97125, 157636,
    151380, 210275, 57994, 110056, 199900, 210315]
private theorem eq34 : m30 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -7, 3) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [33651, 13592, 31490, 18702, 18708, 5522, 38856, 50891, 65872, 145735, 372, 25526, 77862, 5625,
    38744, 101336, 49251, 130759, 25464, 17276, 68510, 153580, 101267, 90018, 150221, 153153,
    150044, 39561, 24352, 21660, 125301, 119480, 49656, 155374, 97507, 46518, 13999, 85631, 14301,
    14529, 25686, 168420, 130231, 92202, 101391, 97558, 1073, 111495, 46297, 68777, 80677, 97640,
    18878, 130817, 72135, 113785, 25896, 51019, 33294, 111519, 23927, 34673, 39037, 105243, 19784,
    67016, 61195, 14990, 101672, 59703, 108979, 135202, 137165, 115615, 162592, 98560, 80740,
    46937, 32141, 199820, 101887, 816, 5906, 1122, 19593, 149509, 92783, 124708, 63243, 7177,
    112136, 92626, 165203, 54726, 54396, 114082, 72400, 67649, 32777, 179532, 8387, 202928, 9114,
    68008, 135699, 61804, 47590, 98908, 79547, 5827, 54075, 18009, 148440, 40417, 29952, 14670,
    53107, 79198, 121778, 20149, 40620, 27362, 145649, 102140, 81957, 121821, 135337, 41666,
    148044, 130587, 82171, 135868, 131684, 178140, 1882, 77072, 113991, 118192, 102407, 109417,
    210334, 210336, 157601, 203017, 198048, 112331, 209747, 99447, 42925, 210361, 155097, 171265,
    123212, 146435, 43501, 186863, 177641, 176682, 55348, 151931, 37214, 209571, 196149, 156670,
    107468, 92102, 154108, 86971, 210380, 123858, 152322, 23228, 104322, 75647, 114592, 121499,
    168190, 59161, 196329, 210385, 210405, 209600, 114668, 13215, 207027, 134058, 103210, 129798,
    173819]
private theorem eq35 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-4, -1, 1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [24154, 61765, 54025, 17154, 17111, 46262, 31265, 77911, 50300, 54249, 62675, 19752, 139281,
    199040, 72014, 453, 24243, 92077, 20061, 62919, 111455, 162175, 126849, 31346, 18048, 68695,
    842, 1050, 19639, 81800, 125790, 191883, 105313, 76445, 902, 150182, 31908, 34354, 24324,
    134863, 51194, 62947, 196642, 35805, 67233, 147929, 109252, 121870, 119854, 109142, 103354,
    19159, 94224, 175874, 95132, 178258, 173770, 114511, 185711, 12680]
private theorem eq36 : m35 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -1, 3) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [17197, 17095, 17154, 5564, 50300, 17419, 46155, 72014, 21572, 77924, 81821, 118836, 147804,
    22745, 136494, 101206, 55702, 68695, 23794, 21933, 24243, 168478, 134778, 139266, 61034,
    34354, 22121, 78848, 96958, 90128, 164710, 122749, 119854, 135154, 9573, 56850, 33521, 25221,
    135223, 34784, 22900, 81200, 72435, 164751, 119064, 82045, 56677, 87519, 112175, 69124,
    192412, 24624, 22861, 56896, 103354, 209518, 116093, 9809, 71108, 73978, 180486, 191532,
    88557, 107113, 11173, 129712, 112787, 114511, 127659, 209464]
private theorem eq37 : m35 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -3, 1) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [24154, 17095, 54025, 17154, 17419, 46155, 46262, 199040, 21951, 62675, 24243, 5564, 153168,
    21572, 453, 101206, 21933, 77924, 68695, 134778, 939, 1070, 150057, 22121, 1050, 62947,
    119854, 54813, 119506, 22707, 81208, 119064, 82044, 103803, 87519, 14786, 67233, 147939,
    68925, 56896, 27271, 103354, 124857, 107113, 11173, 129712, 94224, 83808, 95132, 94469,
    114511, 209383, 182850, 13292]
private theorem eq38 : m35 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -1, 1) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [61765, 25140, 17111, 50300, 5564, 31265, 23794, 76473, 72014, 17419, 126877, 167837, 18775,
    77911, 119580, 136494, 54249, 101206, 81821, 127760, 62947, 165643, 62675, 55702, 32601,
    62919, 453, 147804, 55693, 61034, 22587, 90527, 126849, 168478, 96958, 105313, 150182, 97547,
    1211, 72223, 24243, 139266, 78848, 92077, 61250, 97915, 90128, 164710, 122749, 62705, 135154,
    103354, 134778, 902, 34354, 77179, 105202, 25221, 162175, 15011, 105266, 196642, 68752, 82045,
    87519, 137464, 92701, 176119, 192412, 143719, 24624, 180308, 9573, 149576, 51929, 210222,
    3424, 176039, 206690, 191532, 57994, 88557, 94224, 159338, 114511, 199900, 153650, 210315,
    167657]
private theorem eq39 : m35 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -3, 3) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [17171, 17120, 32474, 49214, 31490, 25140, 53, 50300, 136494, 21566, 25447, 97302, 33808, 23794,
    65872, 72014, 61008, 126877, 196, 372, 38744, 53195, 86542, 78262, 17276, 55693, 55659, 76473,
    18775, 31265, 118836, 17342, 39836, 134778, 1061, 17456, 108892, 32646, 23624, 119580, 17419,
    105202, 66022, 81656, 167837, 5700, 145735, 14181, 24352, 77911, 68520, 46297, 150182, 62919,
    62947, 165643, 31834, 49444, 126849, 139266, 19784, 19699, 34825, 902, 33294, 76860, 49360,
    23557, 54075, 149848, 14561, 108979, 105266, 63165, 53458, 67937, 97640, 34328, 70730, 24373,
    25221, 19593, 72223, 85001, 101417, 61250, 40403, 87318, 124708, 33298, 92626, 101713, 131304,
    3035, 1824, 46915, 46937, 105313, 162899, 53333, 25316, 122749, 66059, 148044, 92701, 41708,
    68902, 131420, 20740, 146074, 180308, 9573, 1960, 53577, 118188, 131560, 49271, 849, 34354,
    993, 5827, 46485, 53231, 5927, 49788, 59730, 97915, 34784, 26575, 90128, 131160, 98034, 91336,
    72435, 103940, 90069, 110653, 159393, 149898, 82045, 124474, 17865, 41045, 139368, 159503,
    78429, 118768, 135154, 141868, 143719, 24624, 98756, 2198, 73787, 26847, 141277, 150858,
    98788, 92916, 141206, 91382, 101887, 47105, 49946, 102407, 94882, 210222, 200949, 123055,
    159687, 106100, 177351, 155978, 87911, 97125, 181866, 3424, 145204, 194373, 10167, 43030,
    210275, 57994, 88557, 128786, 43754, 161722, 138469, 104162, 169671, 210427, 210437, 181101,
    142960, 144656, 38245, 199900, 168190, 196329, 210315, 209600, 152739, 65608, 143521]
private theorem eq40 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-4, -3, 3) (0, 1, 1) c40
  = m40 := by decide +kernel
private noncomputable def c41 : List Nat := [5493]
private theorem eq41 : m40 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -5, 7) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [19363, 5564, 17111, 18708, 46230, 110144, 49251, 23719, 46178, 121754, 55771, 90627, 13972,
    5627, 32601, 32485, 34739, 56046, 1209, 34125, 15011, 87342, 158499, 144963, 5522, 151, 6075,
    25686, 50529, 171072, 101997, 63237, 49546, 110777, 191872, 66188, 9028, 176119, 15761, 32141,
    121331, 210234, 171739, 210455, 120358, 114472, 110056, 121499]
private theorem eq42 : m40 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -7, 5) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [33651, 153137, 17111, 18708, 5564, 61765, 68510, 101336, 32601, 5625, 23719, 5635, 155374,
    46178, 92077, 96958, 32915, 176119, 153580, 1211, 25686, 119480, 50529, 135202, 8456, 32141,
    103354, 171739, 120358, 37212, 197471, 138606, 185539]
private theorem eq43 : m40 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -5, 5) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [5493]
private theorem eq44 : m40 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-8, -7, 7) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R03.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (1,2,4) (-4,3,3) (0,1,1) R03.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (1,2,4) (-4,1,1) (0,1,1) R03.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (1,2,4) (-4,3,1) (0,1,1) R03.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (1,2,4) (-4,1,3) (0,1,1) R03.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done1 : Certified 17 19 dirs17 dirs19 (1,2,4) (-2,1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-1,-1) (0,1,1) R03.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-3,-3) (0,1,1) R03.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-1,-3) (0,1,1) R03.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-3,-1) (0,1,1) R03.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (1,2,4) (-4,-1,-1) (0,1,1) R03.union m6 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-5,-5) (0,1,1) R03.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-7,-7) (0,1,1) R03.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-5,-7) (0,1,1) R03.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-7,-5) (0,1,1) R03.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (1,2,4) (-4,-3,-3) (0,1,1) R03.union m6 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-1,-5) (0,1,1) R03.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-3,-7) (0,1,1) R03.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-1,-7) (0,1,1) R03.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-3,-5) (0,1,1) R03.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (1,2,4) (-4,-1,-3) (0,1,1) R03.union m6 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-5,-1) (0,1,1) R03.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-7,-3) (0,1,1) R03.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-5,-3) (0,1,1) R03.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-7,-1) (0,1,1) R03.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 19 dirs17 dirs19 (1,2,4) (-4,-3,-1) (0,1,1) R03.union m6 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 17 19 dirs17 dirs19 (1,2,4) (-2,-1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done27 : Certified 17 19 dirs17 dirs19 (1,2,4) (-2,1,-1) (0,1,1) R03.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done29 : Certified 17 19 dirs17 dirs19 (1,2,4) (-4,-1,3) (0,1,1) R03.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done31 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-5,3) (0,1,1) R03.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-7,1) (0,1,1) R03.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-5,1) (0,1,1) R03.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-7,3) (0,1,1) R03.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 19 dirs17 dirs19 (1,2,4) (-4,-3,1) (0,1,1) R03.union m28 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-1,3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-3,1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-1,1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-3,3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 19 dirs17 dirs19 (1,2,4) (-4,-1,1) (0,1,1) R03.union m28 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-5,7) (0,1,1) R03.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-7,5) (0,1,1) R03.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-5,5) (0,1,1) R03.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 19 dirs17 dirs19 (1,2,4) (-8,-7,7) (0,1,1) R03.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 19 dirs17 dirs19 (1,2,4) (-4,-3,3) (0,1,1) R03.union m28 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done28 : Certified 17 19 dirs17 dirs19 (1,2,4) (-2,-1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done35 done40
private theorem done0 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,0,0) (0,1,1) R03.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done28

theorem complete : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,0,0) (0,1,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo1.R03.NegX

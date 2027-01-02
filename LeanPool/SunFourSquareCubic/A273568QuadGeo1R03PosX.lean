/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R03Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R03.PosX
/-- Packed bitset 0 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask0 : Nat := sunMask% [
  "2ff82022fea20ffca8aafabb15f935f8f8301bf931g13/7ff6660fa28fbfbbb00fd2888f8aff4fc6450f83",
  "262fab6f0ff205ff46c14fc229ff4a034f4311ffd3514f03036f120g12/34f12414f038beffae36ff223ef",
  "222f4f020f4f0f0f6ffa2b6ff205ff5751ff7333ff7b3ffffff11f93511f13133f131g12/31f335ffffffb",
  "bfbbb15f5311df131f1ffff73f3337ff3b7fffffffff664f0f422fff4a0f2f233f1f935fffffff2f3a2g13",
  "/0f124f0f028f6f262f2f72af8f022f0f020f0f030f6f6e6f8ffa8fff0f8f8f5fffff6faf0f0f9f9f9fdf0",
  "f1f8f2f1f8g19/0f0f8f2f2faf0f5f8f8f2f8f1f0f8f0f0f8fff2faf0fff98fffe800f4e24ff4e0a1f0711",
  "9f97500f07412f37g13/21f36400f068f6f67e00f5644cf060f0f06050f87022f2e280ffe0cffffcf8ffaa",
  "afffa2a0ff31ffffffe2ff3282ff60g12/a0ff24ffffffa2ff3295ff319fff31f0ffa0f0ff30f7ffff82ff",
  "60fff6acf1f5b7fffeaefff4bffdfdf5fbfdbff6f5e4g13/0f5a4f5f5fdf2f6b7f0f5e4faf7aff2fea7f8f",
  "cbcf2f6a6ffffacfffceffffeeafffce8g13/8f9f8fffbeag13/cfdecf8f8e8fafaeafaffeaf8f8e8f9f9f",
  "9fcfcfffafafaf8ffef9ff131cff4368ff4f1ecfcfdg12/82f1f0g12/b1f13581f038a2f232a2ff3f88f03",
  "0f0f030dff030aafabac0ff30g111/070f5f476fff6b2f4f475fffffff0f030f2f132g13/1f135f0f4f8f2",
  "f232f1f530f8f070f1ff3ff0f030f2ffb3f0ffff5ff57513f7379ffdb973f13113f93d1ff1b133f131g12/",
  "7fff7dffffff33f33377f5759bf9b9fbf13353f331ffffff9fff311ff03313f4338fffbb21f03711fd7745",
  "f47f03f13bg12/61f17789f8bb23f23345f5f7fffffff9f8ff73f23323f3b381ffb3g114/40f4626ff6a26",
  "0f43573fb374ff030f2f320g12/72f32640f1a8eafeaa62f732fffffff0f02050f03062f2afffffff0ff4a",
  "042f4a20ff4b0f0f0bf19f9bf10f8b0g18/24f5a432f2ab22f6a250fda008f0b2f8f1a050f0b066f6e680f",
  "fa0g108/1ff13911f53b1ff5b9b9fbb911f93dddfdfdg24/15f139b3f33b31f73939f139f1ff3fffffff33",
  "ffbb99ff394ff464ffffff4ff4e46cf4f5f5fd75g24/74f764ffffff66f66644ff6c4cff64f6f6f4dcfcfc",
  "77f7f7ccffec"]

/-- Packed bitset 1 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask1 : Nat := sunMask% [
  "g228/3ff7fffffffff5fff577f7f7fff9g14/37f3f7ffffffbffbfb55fffffdfdg14/7ffff7g121/9f5fff",
  "ffffff2f2fff9fbfff6f5fff3f1g21/1f5fff3f3fff1fffff9fafff7f4fff0fffffff3fff0g10/5ff5f7cf",
  "fcfca1f0f139fff564f5f493f3g20/11f1f9fff6fe11ffff4dfcfff2f0f0ffffff22f2f280fff6fffffffa",
  "fffbbffff6f0fff1g12/9g17/b7g11/2fff295ffff9ffff3f2fff0f0fff0f7ffff92g11/1fffffffffefff",
  "ffffdfff5g25/5fff4f5fffdf3g11/bfffff3fff7f9fffff3fff6g15/efafffdfcg13/dfdfcfffbg15/dfd",
  "fcf9f9f9g25/dfcfffbfbfbfbg10/cff4ffcff4f5eefcfdg13/3f1g14/bdf1f5ffffffa2f2f2f3ffff89f8",
  "f3fff0f1fff0f0g129/cfefffefefffdg11/dfdfff9g17/bfffffdfdg15/8g11/8fbfffffbg12/57fff79f",
  "fdfd73f1ff13f9fd7ff5f5bbf9g19/dg12/77ffff9ff9fbfbfbfbf3f3f5ffffff9ffff3ffffff13f4f38ff",
  "fff31f5f719fdf745f5ffd7g16/65g10/23f6f355g11/bfcfff3f6f3f3f7ffa7fff3g114/ccfdfe6ff7fe6",
  "cf5fdffffffcffdfcf7f7g14/76f7fef5f5ffeeffffe7g11/6f5fcf4fffeg19/afcfaeffffeffffff99f9f",
  "fdcfdfcg21/dfcbbfbfbfffffedffffffbfafafaf9f8ffffffeeffff88fffag114/d9fdfb9ffdfff9fff99",
  "9fdfdddfdfdg24/9dfdf9bbffffb9g11/bg17/9fffbg15/dfdfffffffdfdfdg25/cg10/eefeffefffffddf",
  "ffffffffcfffcfcfffffffcfffe"]

/-- Packed bitset 2 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask2 : Nat := sunMask% [
  "g246/7ffff7g18/3ffbffffffffbffbg153/bg19/bfffefffff3g23/bfffff3fbfff3fffffffafffffffff",
  "bg11/2g28/bffffff6fff6f7g23/bfbfbfffefff3ffffeffefffffaf2g12/a2fffefffffffbfffbg24/bg1",
  "7/bg12/3fffff7fffffffffbf3fff3fbfffbffffffb3g11/3g51/efffffff3g17/3fffffbg25/eg25/eg23",
  "/efbfbfbg37/bg13/eg27/3g16/bffbffffffffa2fafff7ffffeffafffffefbfffbfbg235/7fff7g12/37g",
  "10/bbg35/7g11/bfffbfbg10/bffffbfffffff3fff3g12/3fffff77fffff7g16/7g11/33g27/bffffffb7f",
  "ffbg115/efffeg23/ef7g47/6fffeg25/afefag12/bffbg32/bffbfbg15/afafafbfag12/eefffeg115/bf",
  "ffbg12/bg40/bbbfffffbg100/effeg37/e"]

/-- Packed bitset 3 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask3 : Nat := sunMask% [
  "g231/7g13/dfffff7g33/bfb7g152/5g21/eg37/7g11/efffffcfffeg33/cffffffb9fffdfcfff4dg32/6f",
  "e99ffffcffefffefefcg12/89fffeg11/bfffff6g18/dg30/afff29dffffdffffbfffffdfbfff1ffffffbb",
  "g29/dfffdg89/afffffdg13/dfffcg19/dfffcg43/bg19/5f7g37/dfff5ffffffeef7feffffffdffdfffff",
  "dfdfff5f7g239/7fffffdffffffbbfffffffffdg23/dg12/7fffffdg12/bfff7ffffffdffff3g223/efdff",
  "fff7g14/cffffdg30/efffffeg12/efffdfeg23/afdfafffffeffffffdffdffdefffeg36/dffffffffafaf",
  "ffdg15/bg121/dfbfffdffffffff9dfdfdddfffdg31/bffffbg30/9fffbg15/dg11/dg38/effeffffffffd",
  "g28/e"]

/-- Packed bitset 4 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask4 : Nat := sunMask% [
  "g241/7fff57ffff7g18/3ffbffffffffbffbff5g28/7g121/dfdg15/dg11/7g23/5fffff7fffffdg13/dg1",
  "5/4g16/cffefcffffffbbfff7f4fff4f7g22/dbfbf9fffefe99ffffdffffffffaf0fffffffafafb88fffeg",
  "11/bbffff6g18/9g17/bg12/2fff29dffffdffffff3fff3fbfff3f7ffff92g11/5g17/dfff5g25/dfff4fd",
  "fffdf7g17/7g15/6g15/efefffffcg13/dfffcg19/dfffcf9fbf9g31/bfbfbfbg16/cffdf7g19/3g16/bff",
  "9f5ffffffa2fbfafffffffff9f3fffdf1fffdf5g235/7fff7dffffdffffff13fffdffffffbbg21/dg12/7f",
  "ffffdffffbfbfffbfbfff5ffffffdffffbfffffff3fdf39g11/1ffdff55ffffd7g29/3fff35dg21/3f3fff",
  "fb7fffbg115/cfdfefffffeg12/dffffcf7g16/7ffffef5fdg21/6fffcg25/afcfaeffffeffffffdffdffd",
  "efffcg21/dfcfbfbfbfffffedffffffffbfbfefdfcg12/8afffag117/dfb9ffdffffffffbbffffddg28/df",
  "fdfbbbffffbg30/dg19/dg11/dg38/effeffffffffdg10/efffffdg11/e"]

/-- Packed bitset 5 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask5 : Nat := sunMask% [
  "g251/7g18/7ffff7ffffffbffbg167/bfffffbg41/bg11/ag45/bfbf3bfffffeefff6g33/efffbg11/efef",
  "eg12/abfffeg11/bfffffffbfff3g43/ag10/bffffbfefffefbfffbffffffbbg71/bg75/eg23/eg107/7ff",
  "ffffeefeg11/efffffeg139/eg81/eg20/7ffff7fffffffbfbffbffbg50/bffbfffffffffbfbg13/3g234/",
  "7g100/ag12/bffbg53/afag19/bfffeg119/bfffffffbfffbbg41/bbg35/bfffbg93/eg13/e"]

/-- Packed bitset 6 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask6 : Nat := sunMask% [
  "7ffff53ffffbfffdfdffffff9ffdfdg33/bfffffbfb1ffffddff9g13/3fffbf7fffff3g111/5751fff33ff",
  "f7bfffffffdffffdd7f5f5fffffdg28/bbg29/7fffffffff77ff3fffbfffdbffffffffdfdg12/eeg19/df9",
  "faf7f3effffffff9f9fag19/9ffeag108/dg16/eg12/d5fcf6d7g23/9fafaffffff99g23/bfaf289fffadf",
  "fffdffffabffffbeg18/dfff6eg25/bffb2bfff37dfffbbfffffffbff31g10/6ffffffdfffffffffeeffff",
  "ffffdfffdg31/df5fdfff7g29/6f6ffffeeg10/effffffdg13/dfffcffffeeg19/9fbfffbfaeefbg19/eff",
  "fbfbfffbffeg18/7g18/d7fff4g24/effffeefff7g17/77ffffffe7ff7g112/d75fdfff7fffeb6g13/dff7",
  "fffff76g19/bfdf9g10/35f9f8fefffffffffe77ffffbffbg334/cfffeg19/dff4fdf7ff6g25/effeefeff",
  "f77g19/7f6eg11/bbefffbfffffbeg15/efeg25/bfafbefffefffffafeffafafffffffbfabbffffeg121/1",
  "fff3bfff5bfffffff99fdbdddfffdg25/5f539fbffff3fff3ff9fdbbg13/bffbbf9ff7bfff7g11/4eg10/d",
  "g48/7fcffffefffffffffcfffff7f7ffffee"]

/-- Packed bitset 7 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask7 : Nat := sunMask% [
  "g231/7g13/ddffdf5g65/7g239/eg13/dfdf6dg24/9fbfbffffffb9g23/bfaf289fffag11/bfffffeg54/b",
  "g10/bfffffffbfff3g41/dg31/dfffdg35/6fffffeg17/dg13/dfffcg25/dfbg35/bg80/eg22/7ffffffeg",
  "551/cg23/dffcfdg36/eg26/6g25/eg15/efeg25/bfffbg15/bfbg138/dffffbfffdffffffff99fdfdddff",
  "fdg25/dfdf9ffffffbffffffffdg15/bfffbfdfffbg15/5g11/dg50/dg20/7f7fffffe"]

/-- Packed bitset 8 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask8 : Nat := sunMask% [
  "g226/bbg12/dffffdg11/dg299/eg13/dfcffdg24/9fbfbffffff99g23/bfbffdffffag10/abffffbeg22/",
  "eg31/bfffbfdfffbg11/bbg27/eeg44/dfdfdg33/efeg16/effffffdg17/dfffffeg31/bg19/efffbfbfff",
  "bg40/dffffdg616/eg19/dffcffffffeg58/eg18/bfffffbeg15/eg27/bfafbg10/affffbfbg138/dfffff",
  "fffdbfffffffbbffbfddfffdg25/dfdb9ffffffbfffbffffdg15/bfffffffffbg15/dg62/dg28/e"]

/-- Packed bitset 9 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask9 : Nat := sunMask% [
  "g219/7f5fff7f33ff7f3ffffff77fff557fff5fffffdg12/77f7g14/1g18/3f3fffffff7g121/dfdfffffe",
  "fefffffffdfdfffdfffdfffffdg19/dfffdfffffffdg17/ef6fcfff6fefcfffd9ffff9fffefecff6f8ffff",
  "ff99fbf5f4fff4dg17/e5fff4dbfbf9ffffff99ffffdffbfbg13/afafac8fff8dffffdfffffaaffff2g13/",
  "6fffeeffff6g13/7fff7g12/bfffffdg12/3fff0f7ffff82fff0fffffdf5f5f7g13/dfdf5g31/df5fdg31/",
  "6f7feg15/efafffff8g13/cfffcfffffeg13/cfffcf9fbf9fffffffbg19/efffbfafafag16/8ffff3g19/7",
  "g17/7fff5g12/abffffdffffbg11/4fffffac5g220/5ffff5f7fff7dg12/3fffd5ffff5fffffdg12/7ffff",
  "dg12/7fffffdffffbfffffff3g10/dffff1fff7f7f3f5f39ffffbffffff19fdff77ffffdg23/d9f9ffffff",
  "ff5dg17/3f3f3f3f3f3b1fff3g115/cfcfeg18/5ffffcf6fffdg12/77f7g14/6g18/6f6fcf6f6g13/9fbfc",
  "fffffffafffffffffdfffffffcg21/dfcfbfbfbg15/bfbg19/bfff9g117/dfb9ffdffffffffbbfbffddfff",
  "dg24/ddf9f9ffffffbffffffffdg15/bfffbf9fff95ff7f7ffffff7ffdg11/df7g24/7ff7f6g12/7fffffd",
  "g16/efff7f7effffe"]

/-- Packed bitset 10 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask10 : Nat := sunMask% [
  "g228/7ff7f7fffffff7fff5g24/77f7g43/7g237/efcfffffffbfbfff5fffcg27/bf9g31/afafff8fffeg1",
  "1/abffff6g37/7g22/dg18/7ffff92fffefffffff5f5f7g13/dfdfdg31/df5fdg31/7f7feg15/efafffffc",
  "g13/dfffcg19/cfffcfdfbf9g31/bfbfbfag16/eg42/7fff5g18/dffffbg17/ag229/7fff7dg46/dg18/df",
  "fffbg18/dffffbfffffff3f5f39g11/19fdff77ffffdg23/ddfdg33/3f7ffb7fffbg115/cfdfeg18/dffff",
  "cf6g16/7g42/6f7g15/bfcfffffffefffffffffdfffffffcg21/dfcfffbfbg15/bfbg19/bfffbg117/dfb9",
  "ffdffffffffbbfbffddg28/dff9fbg37/dg16/7ffdg11/df7g24/7g23/dg20/7f7fffffe"]

/-- Packed bitset 11 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask11 : Nat := sunMask% [
  "g227/33ff7f3g11/dg11/dg59/7g237/ef8fffffffbfbfff5fffdg25/bfbf9fffffff9g23/bfbfff9fffag",
  "11/abffff2g54/bfffffdg12/bfff1f7ffffb3fffeg61/df5fdg31/7f7feg17/afffff8g13/dfffdfffffe",
  "g31/bg19/efffbfbfffbg21/bg54/ag22/7fffffed5g574/dg10/dg30/eg20/efdf7f6g25/bfffffffffdg",
  "33/bfbfbg15/bfbg144/bffdfffffffffbffffddfffdg25/dfdfdffffffbffffffffdg15/bfffffdg16/7f",
  "fdg62/dg29/"]

/-- Packed bitset 12 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask12 : Nat := sunMask% [
  "g219/7fdfff7f37ff7f3ffffff77fff5g71/7g227/dfffefffffef8fffffffbfbfff5fffcg27/bf9g15/bg",
  "15/bfafff9fffcdg10/baffff2g60/dg18/7ffff92fffafffffff5f5f7g49/df5fdg31/7f7g17/efbfffff",
  "8g13/dfffcg61/bfbfffag21/bg60/dg22/eg222/7ffff7f7fff7g23/dg47/bg23/9fff7f7f3f5f3bffffb",
  "ffffff1bfdg32/dff9g33/3f7f7f7g119/dfdg20/dg66/7f7g13/dfbfcfffffffbfffffffffdfffffffdg2",
  "7/bfbg15/bfbg141/dffbffdfffffffffbfbfffdfffdg25/dfdf9g15/dg15/bfffffdfffd5g11/7ffdg62/",
  "dg29/"]

/-- Packed bitset 13 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask13 : Nat := sunMask% [
  "g228/3ff7g13/dd7fff5g36/5g28/7g239/cffffffbbfffff4fff4dg23/dbfbf9ffffff99g23/afafac9ff",
  "fag11/bbffff6g54/bfffffdg12/3fff1f7ffffb3fff6g25/dfffdg31/df5fdg31/7f7feg15/efafffffdg",
  "13/cfffcg57/efffbfbfbfbg16/8ffff7g19/7g34/abg21/7g559/efdfeg18/dffffcf6g34/eg18/6fffff",
  "7f7g15/bfcfffffffefffffffffdfffffffeg25/bfbfbg15/bfbg141/dfbbffdffffffffbbffffddfffdg2",
  "5/dfdf9ffffffbffffffffdg21/dfffbg12/7ffdg11/dg50/dg20/7f7fffffe"]

/-- Packed bitset 14 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask14 : Nat := sunMask% [
  "304f90f04c8031f8d0fa6ba236faa2ffffff3049903468c0744c803d48c03d599378489affffff315890b4",
  "4c807fdbf1f2688f305aecg108/335b99f355913375d1fb5f9f77f7d533ff93fbd9993771d137f5913f51f",
  "f3773b3fbd9dbffffffffddddb379b13b51f13f7191g114/315b9ff1fc8f22e2eff8408f20f08f20ff8f30",
  "499f2460cfafef8f2d48cf35f19f60c08fffffff29d0ffa0498f3b51ff6f608fa052cf20ea80ffeeea68e2",
  "c8ffffff20f28ff0ff803573952466e1a8ee982cf2c07773916f66c6ffffff217294b062807f7ff5aaea88",
  "2072dc225a82fff48a20f0c2f8408220f08efffffffceddea460faffffff2e68c2fdd9fbf0f082ffffff6f",
  "50b2a040823b51f326f0862252cae44fcff5f5d5e4f4c4fc44c4f4f4ccfddfddf445d6e464c4f575dfec44",
  "c4f555d5f555d7ffffffe554dfe464e4fffdfdf664cfffffff224a80f04c902060c0fff0f1fffffff8cf88",
  "7ff5d43470c0204480bcccf8b5d191g12/a9d898ffffff3b51ff33f3912056c8f55a90f444df6460d1fe44",
  "d4ffffff244f90ffffff3668d0f555992cf0d03ff1916450d2ffffff255090a6f6b23fd1f1f66090ffffff",
  "64ced4f044802064f0f8c48020f0a020ff803061902560c02644f0ffffff3551916041a2ffffffe9f898af",
  "40803b51f1ffffff2052c8g108/204e90f54fd46c64dcf8449020f590ffffff30c5902c64d22044906cf4d",
  "4fffffff444ffffffff615c98a8cc98bb55f12264903056d8755fd5f15591337ff3f951ff39f1f3315f917",
  "555dd35f9d1f9dd9fffffffbd7195f15193ffffff315191ffffff3b51f13371913773fbfffffff8448f286",
  "4c0f8f581f8f580284f907f45903d75d12944a02c44c03f7fb36a4492fffffffb76b2be66a23b55f12ae6a",
  "22856c8fffffff054c83068c8fa6088ffffffb04f88f263bb35ffd9305f883f4fc8b55199704c8g13/b04f",
  "883b51f9f260883052c8284a82f8f4802860c0fb62a228f090a8cf88f8f1983d71d1284580ac40e03d5191",
  "7e54c6ffffffafd898a840807f51f12a60812852c8fffffff1779f3171d1f9fb9d39f9f1317ff175f7d575",
  "71d1ffffff3d71d135719g19/b17fb13b71f13371b13573f9fffffff8cc88aae8c8f8c888aaf898a8cf88b",
  "8c998ade8c8a8cc88aeffc8bfd9b9e9c98afffffffddcdcg12/aaef88a8dac87f4e80ff76af6f60cfff409",
  "0ffffffef4f817f45f47f73d16f46806f4fc07f59d16f408fffffff7f5090ff62a2ffd9f96f62a06f7ac8"]

/-- Packed bitset 15 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask15 : Nat := sunMask% [
  "304f90f04c8031f8d0fa6ba236faa2ffffff3049903468c0744c803d48c035599370489affffff315890b4",
  "4c807f5bf1f2688f305aecg108/335b91f355913375d1fb5f9f77f7d533ff93fbd9993771d137f5913f51f",
  "f3773b3fbd9dbffffffffddddb371b13b51f13f7191g114/315b9ff1f48f2262eff8408f20f08f20ff8f30",
  "419f2460cfafef8f2d40cf35f19f60408fffffff2150ffa0418f3b51ff6f608f2052cf206a80ffeeea6062",
  "c8ffffff20f28ff0ff803573952466e1a8ee982cf2c07773916f66c6ffffff217294b062807f77f5aaea88",
  "2072dc225a82fff48220f0c2f8408220f08efffffffcedde2460faffffff2e60c2fdd9fbf0f082ffffff6f",
  "50b2a040823b51f326f0862252cae44fcff5f5d5e4f4c4fc44c4f4f4ccfddfddf445d6e464c4f575dfec44",
  "c4f555d5f555d7ffffffe554dfe464e4fffdfdf664cfffffff224a80f044902060c0fff0f1fffffff8cf88",
  "7ff5d43470c0204480bcccf8355191g12/a9d898ffffff3b51ff33f3912056c8f55a90f444df6460d1fe44",
  "d4ffffff244f90ffffff3660d0f555992cf0d03ff1916450d2ffffff255090a6f6b23f51f1f66090ffffff",
  "644ed4f044802064f0f8448020f0a020ff803061902560c02644f0ffffff3551916041a2ffffffe9f898af",
  "40803b51f1ffffff2052c8g108/204e90f54fd46464dcf8449020f590ffffff3045902464d22044906cf4d",
  "4fffffff444ffffffff615498a8cc983b55f12264903056d8755fd5f15591337ff3f951ff31f1f3315f917",
  "555dd35f1d1f9dd9fffffff357195f15193ffffff315191ffffff3b51f13371913773fbfffffff8448f286",
  "4c0f8f581f8f580284f907f45903d75d12944a02c44c03f7fb36a4492fffffffb76b2be66a23b55f12a66a",
  "22856c8fffffff054c83060c8fa6088ffffff304f88f263bb35ffd9305f883f4fc835519970448g13/b04f",
  "883b51f9f260883052c8284a82f8f4802860c0fb62a228f090a8cf88f8f1983d71d12845802c40e03d5191",
  "7e54c6ffffffafd898a840807f51f12a60812852c8fffffff1779f3171d1f9fb9d31f1f1317ff17577d575",
  "71d1ffffff3d71d135719g19/b17fb13b71f13371b13573f9fffffff8cc88aae8c8f8c888aaf898a8cf88b",
  "8c998ade8c8a8cc88aeffc8bfd9b9e9c98afffffffddcdcg12/aaef88a8dac87f4e80ff76af6f60cfff409",
  "0ffffff6f4f817f45f47f73d16f46806f4fc07f51d16f408fffffff7f5090ff62a2ffd9f96f62a06f72c8"]

/-- Packed bitset 16 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask16 : Nat := sunMask% [
  "g23/efffef6fffffffffdf7ff6ef6ff5efcff4dfeffffffffcefeg14/4eg10/6dffff5g115/ddg33/ddfff",
  "ffddffffddg14/dfdfffffffffdfddg15/dfdg227/6ffeffeg13/6fefffffffef7fff7ff7ff7feeefefeg4",
  "2/effff6fffef7fff7g50/7ffffddg17/5g20/7f7g117/6fffcfeg19/ceffcfffdffff7ffdf46ffefcfdfc",
  "fdfdfdg17/dg17/5f4fffef5ffddffcfdg11/defffffff66g11/6fdcf57fddg13/cdfdfffffffff5fdff6g",
  "12/6ffcfffffff5fff5fffdg12/dff7fff7f7fffffffdd7fffdd7ff7ffdffffffffddfdg16/ddffdg137/c",
  "fdg14/6g11/7ffffff6effffcfdffcffdg23/dfffdg11/6ffff4dfdfffffd5fffddg18/7ffffddfffddfff",
  "fdd5g15/ddfffdfdfffffffffdff5g46/dffefff6fefffeffffd7ffffddfdfffefdffdg11/dg14/eg15/ef",
  "cffdeffffffffdfdg20/55fddf7ffffffffddfddffdffdg10/dffdg15/5g16/ddfdg10/cdg14/efefffccf",
  "dffffddffffddffffffffc4dfffffddg21/6eg30/dg11/dffffff7f57ffdffffd7ff7dddg13/dfdg21/77g",
  "11/7ff7f5g12/ddg12/dg16/ddffffddffddfdg14/dffdg42/4fffeeg21/4fedfffdf7ff7ff5ff4eecffff",
  "effffdfdffceefffffffff5ff5ff6eefffffffff6fe6ff7fef"]

/-- Packed bitset 17 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask17 : Nat := sunMask% [
  "g220/ddg33/ddg11/ddg45/dfdg227/7g19/7g11/7fff7fffff7g55/7g60/7ffffdg18/7g20/7f7g117/7g",
  "25/dfffdffffffff7ffdfe6g10/dfffdg35/df4g27/efffffff77g11/6ffeg37/6g12/6ffcg11/dfffdg12",
  "/dff7g24/7g11/ddfdg20/dg173/7fffffffdg45/7g13/d7fffddg18/7ffffdffffddfffffd7g15/dg85/7",
  "fffffdfffffffdg47/dg121/ddg14/efffffddffffffddfffffdfffffffff5fffffffdg22/eg30/dg11/df",
  "fffff7f5fffdffffd7ff7fddg13/dfdg21/77g11/7ff7f5g13/dg12/dg23/dffdffdg163/"]

/-- Packed bitset 18 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask18 : Nat := sunMask% [
  "g218/7ffdfff5b3fff5f1fffffff7fff7fffffbfbfdbdfffffffffdfdff77ffffffbbg14/dffdf37g12/7f",
  "7g225/eb8fffeeffff6e8fffffff9ffbff1ffb8f5f7b5fffffffceffdfcffeff7f7b9g15/7bdff6eefffff",
  "fffbeffff1fffcff5ffaffffabffffe2fffff7f3ffbg27/7ff7g20/5fbffb5fbffffffff7fff6f25ffafff",
  "ffff5f5f7fff4fcfffffff5fdfdg19/dfdfffc46f5fd55fdg14/55ffff6efffffffff767g11/eb9fffebbf",
  "ffff9g13/9ffa9fff7fffffffffcfeeffcfefdfdffb9g31/3f7fbf0fff9ff5fb0g11/bfffffcffffffffef",
  "bag19/cfff5fffffbg14/5ffdf6g12/6ff2g224/7ff5f5fff7fffdfffffff5g13/9fdbdfffffffdfdfffdf",
  "ffdg21/db9fbffbg18/9ff7ff7f3f5b3fffffbfffffffbfdf7f75ffff7f5g22/7dbg16/7bg14/377f3f77f",
  "fbg115/df5ffffffecffffecffffffff4feef6f7fffffffffcffedff4fecg25/65feffffffff7f7fff47ff",
  "cffdffafafcabffffeafffffffdfdfff9dff8g13/cddedfedeecffffbbg16/bbfaffbg14/8fff8g115/afc",
  "bffffffcfffffdfbffbff9ffbcf8fdfcg21/dfdg14/ddfdg13/bfffefcfffcff5ef0fffffffffdfffffffc",
  "ffffffff4fa9fff5f6g14/7fe4ff7ffbg14/5fbdg14/77f2fffff8"]

/-- Packed bitset 19 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask19 : Nat := sunMask% [
  "g221/dg31/bfdg25/bg17/dg245/afffeg15/bfffffbfffag19/efffff7fffbg32/effff3fffefffffafff",
  "ffbg44/7g23/7ffffb7g14/6f27ffafffffffffdf7g13/7g29/c6efdfd7dfdg15/dffff6eg10/6g14/bg25",
  "/9fff9g19/cfffdfdfff9g37/0fffbfffff1g17/cg56/7ffff6g12/6ff6g233/7g11/5g13/9g17/dfffdg2",
  "3/9fbg21/bfffff7fffdf3g17/7fffffffffdg23/dg43/bg221/efefcg21/9fffbg21/efffffffbg19/ag1",
  "39/dg15/bfffffbfffff9fdg63/dfffffffff4g17/dg15/dg19/cff7g17/7ffdg14/7ff6ffffff"]

/-- Packed bitset 20 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask20 : Nat := sunMask% [
  "g221/dfff5f3g13/7fff7g27/7fffffffbg35/7g227/8fffffffff6f8fffffff9fffff5fffcg19/cfffff7",
  "f7f9g15/7g15/bfffff1fffcfffffafffffbfffff2g41/7g37/7fff6f2fffafffffff5f5f7fffefeg43/df",
  "5fdg15/7g15/7e7g11/efffffffbfffff9g13/dfffdg19/cfffdfdfff9g31/bfffff8fff9fffff0g11/bg3",
  "7/dfff5g38/eff6g227/5fffff7g47/dg23/bg23/9fffff7f3f5f3fffffbfffffffbfdg35/dg17/7g15/3f",
  "7f7f7fffbg115/df5g22/effeg20/effeg37/7f7g17/dfffffffbfffffffffdfffffffdg21/efdfffffbg1",
  "7/bg23/dg117/dg15/bfffffdg31/dg17/dg15/bfffffdg19/dg92/"]

/-- Packed bitset 21 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask21 : Nat := sunMask% [
  "g225/dbbg52/bbg273/6eeg17/eg19/effeff7f7g17/7g16/effff7fffeff5ffaffffbbfffffag38/7g25/",
  "bg18/ef27ffafffffffff5fffff6fefffffff7g23/dg11/d55g17/5g16/67g19/bfffffbg13/9fffbg19/c",
  "fffffdfffbg37/0fffbff5fbag11/bg14/efbbg19/cfffffffffbg32/6ffeg305/bg23/bfffffffffdbbff",
  "fffbg14/dg30/dbg16/7g17/7fffffffbg233/bg13/ddffbg19/edfffffffbbg37/eg121/dfffffffeg10/",
  "bffbffbeg45/dg19/efcfffeff5ffeg26/7feg24/eg38/7ffeffffff"]

/-- Packed bitset 22 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask22 : Nat := sunMask% [
  "g221/dg19/7fff7fffffffbfdg17/7g27/3g15/7g227/8fffefffff6fcfffffffbfffff5fffcf7f7g15/df",
  "ffff7f7f9g15/7fffffefffffffffbfffff1fffefffffefffffbfffff6g67/bg11/7fff6f2fffafffffff5",
  "f5f7fffffefffffff5fdfdg31/df5fdg15/7ffffeg10/7e7g13/bfffefbfffffdg13/dfffdg19/dfffdfdf",
  "ff9g31/bfffbf9fffbfffff1g49/dfff5g25/6g12/eff2g229/7fff7g25/bg21/dg23/bfbg21/bfffff7f3",
  "f5f3g13/bfdf7fffffff7g25/dg17/7g15/3f7f3f7fffbg115/df5g22/effef6f7g16/effeg25/6g11/7f7",
  "g13/efafcfbfffffefffffffdfdfffdfffdg23/cfffffbg17/bfeg17/afffag115/bfdg15/bfffffdg31/d",
  "g39/dfffffffff4fffffffffdg43/4g39/7f6fffffe"]

/-- Packed bitset 23 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask23 : Nat := sunMask% [
  "g218/dg14/bg19/bfdbbg10/bbg10/bbg14/dffffbg241/ebaffffffffe6eag10/affbffaafff7f7ffffff",
  "faefbbfefeeeffffbbg15/7bg15/effff37ffeff5ffaffffbbf2ffeag11/eg26/7g23/5fbff84fag12/6f2",
  "7ffag110/7ffbfffffffe6ffbg13/9fffbg13/a6ffbfcfffffdfffbg37/07ffbff5ffbfddfffffeffbffff",
  "fefffffff76ffag19/dg24/5ffff6g12/6ffeffffffffdffefdddfffe66feffffe6f6f7e6fffffffff5f7f",
  "fffffff6eg29/dffffceeg14/67ffeg122/7ffffffff7g13/bffbbffffffff7fb3fdg26/bff9ffbg18/bff",
  "dffffffdfbfffffbg11/7ffdffffffdg23/dg16/dg26/bfffffff9g17/efffefbfffafffffbfffffffdfff",
  "ffdg29/eg15/ef8fffeg111/efffffdffff67fffffffffef7fff9cffffff7g15/e56ffffffbg21/66bg136",
  "/dfffffffefffffffeffbefbffbefbfdfffffffff8febg28/dg19/efcfffeff7efaffffffff7ffffffffef",
  "fffffff6fabfffdf7ffffffff6febffffeefffffbg14/7dbg15/6ff6ff7fff"]

/-- Packed bitset 24 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask24 : Nat := sunMask% [
  "g253/bfdbbg10/bbg10/bbg14/dg284/7g61/77fffff7ffag23/eg26/7g23/5fbg20/2fffag110/7g28/df",
  "ffbg14/effbfffffffdfffbg37/07ffbff7g20/efffffff77ffag44/5ffff6g12/6ffeg15/dg15/7g60/dg",
  "166/bg14/bg29/bffdg31/dfbg17/7fffffffffdg23/dg16/dg26/bg35/bfffffbfffffffdfffffdg47/9g",
  "121/dg15/efffffddg23/5fffffffbg160/dg15/effbfffffbeg13/cfebg48/efffffffffefag28/effffd",
  "f7g10/eg12/bg16/bg18/6ffffff"]

/-- Packed bitset 25 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask25 : Nat := sunMask% [
  "g268/bbg10/bbg14/dffffbg253/6eeg10/effffffeg13/eeffffeffeg22/7g16/effff7ffffff5ffaffff",
  "bbf3ffeag11/eg26/7g23/7fbffa6fag12/ef27ffag125/bg13/9fffbg17/bfefffffdfffbg37/0fffbff5",
  "ffbg11/bfffffeg11/ag44/5ffff6g12/6ffeg304/bffbffbg18/bfffffffffdfbfffffbg14/dg30/dg43/",
  "bg247/ddg22/edfffffffbg160/dfffffffeg10/bffbffbeg45/dg19/efcfffeff7ffag17/effffffff7fe",
  "g24/efffffbg16/bg15/7ffeff7fff"]

/-- Packed bitset 26 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask26 : Nat := sunMask% [
  "g268/bbg10/bbg14/dg353/7ffag23/eg26/7g23/7fbffecfeg14/2fffag139/dfffbg17/bfffffffdfffb",
  "g37/0fffbff7g28/77ffag19/dg24/dffff6g12/6g18/dg15/7fff7g56/dg179/7fbg29/bg36/bg17/7g33",
  "/dg16/dg26/bg247/ddg23/5fffffffbg160/dg18/bfffffbeg65/efcfffeff7ffag26/7feg30/bg16/bg1",
  "5/7ff6ff7fff"]

/-- Packed bitset 27 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask27 : Nat := sunMask% [
  "g253/bfdbg11/bg11/bbg14/dg246/efeg29/efffff7fffffffeeffffeg42/effff7fffeff7ffaffffbbg1",
  "7/eg26/7g23/5fbg18/6f2fffag139/9fffbg13/afffbfefffffdfffbg37/0fffbff7g20/effffffffeffa",
  "g44/5ffff6g12/6ffeg259/bg17/dg26/bg34/dfbg17/7fffffffffdg23/dg16/dg26/bg225/dg15/effff",
  "f9cg23/dfffffffbg21/eg138/dg18/bffbffbffbfdg70/7efag17/effffffff6fabfffdf7ffffffffefef",
  "fffffefffffbg14/7fbg15/7ff6ff7fff"]

/-- Packed bitset 28 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask28 : Nat := sunMask% [
  "g216/7ffffdg13/bfffff7fff733fff3fbfdg14/3f7g10/bg13/dfdg15/df1g114/7ffffff9fcfffffffff",
  "8fcff64fcfff8fffff0edff7f7fffffffff6d6dfff5fdff71g10/effefffbfdfffbfdff6f6cffe0feff28f",
  "ff0ffeffag12/2efefff0fff0f5ffff646ff5ffffff2efffff77ff96f6effffffff6f7effbfeef0ff7ff5a",
  "feffaa0fefe3ffffbfffffbfffffffdfff3g13/dfffff77fffffffff3f7g10/1fff3ffffff7f7ffff3fff3",
  "fbfff33ffff7b37fffedfffff5fff7fffffffdfff5f4fefcg12/e46ff4ffffffec6ffdf57ffdf57fffffff",
  "ffeffeffe6eefcffffffff6effffffff6bfffaffeefefffffffffcfffffffff9eff8fffdff757ffcffffff",
  "fdedfcf5fdf9g25/b7dff7ffff9e17ffafdfff1fffcfffffffffefcfcg19/66ffcffffff3ffdfdffffff64",
  "7ef2ffffff6f7cf1a6fef2fffdffff6cf4g229/7fff7fffffffbfff377fff5ffffffbbffff7f7ff7g11/dg",
  "23/9bbfff9fb7ff1ffffffbf7ffbfdfff7f1fdf3fffffff9fdff3dfdf375fffff5fffffdg17/dfdfff1fff",
  "3ffffff7ffdf3g11/3ffffffb7fffbfffffffcecfffffffffdfdf5fcfdf46e6ff7ffedff7d7ff5ffffff6c",
  "6ffeffffff6f6ef6ffffffff7efefeeef6ff7df56feefeecfefefffffffcfdfefffffffefdfcffffffff6f",
  "fcf6efff77fffdffffff7f6ffff57dg21/6effcff7g15/effffafafcfag12/acfcf9b8fff9fffffffdfffd",
  "fffffffffdfdfffff9fffefefffffffffefaaafcf8ffffffeffffdaafffag115/dfdfffffffff9ffffbffd",
  "fbbbfffbf9fdfffdg16/bffdfbf9g45/4fffeg11/dfdg14/edffff7ff5ffffffff6ffdff7dfdff6eg10/7e",
  "f4ffeef6fffdfdef6ef6ef7efe"]

/-- Packed bitset 29 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask29 : Nat := sunMask% [
  "g221/dg19/7fff77ffffffbfdg14/7g12/bg13/dg19/7g222/affff8fffffeg12/3ffffff4fffcf7g16/2f",
  "fffff7fff96ffeffffffff7ffffffffef9ffffffafffffb0fffeg11/bfffffffdfff3g30/bg12/3fff3g13",
  "/3fffbg11/7b3g11/5g17/5fffdg25/cfffdfdfffdf7g45/afffefeg19/dfffcg19/dfffcfdfff9g35/bf1",
  "fffffffff1g13/efffdg42/e6fffafffffffffdfbf6fffbg11/6g229/7fff7fffffffbfff3g13/bg21/dg2",
  "3/bfbfffbg12/bffffbfffff7f3fdf3g12/3dfdf7f5fffff7g29/3fff3ffffff7g23/b7fffbg115/cfdfef",
  "ffffffefffdg11/cf6g16/7ffffff5g23/6fffcg18/effffafafcfag13/dfdfffcfffdg21/dfdfffffbg17",
  "/bfafff8g12/bafffag117/dfffffffff9ffffbg38/dfbfbg45/4g63/eg13/7fffffeffffffeffef6fffff",
  "e"]

/-- Packed bitset 30 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask30 : Nat := sunMask% [
  "g221/dg31/bfdg27/bg15/dg245/2fffffeg23/af7g17/efffffffffbg32/effff2fffefffffbfffffbg44",
  "/7g23/7ffff7g15/7f37g116/afffffeg19/9fff8g19/dfffcfdfff9g37/1fffafffff1g17/eg43/eg12/7",
  "ffff6fffeffffffff6ff6g259/bg75/7fffdfbg17/7g33/dg43/bg115/cfffeg11/effffffff6ffcf7g18/",
  "6g28/6fffdg23/afefcfeg19/8g25/dfffffffbg17/bfffffeg135/dg19/bfbfffbf9fdg27/bg45/4g33/d",
  "g19/dfffffdffeeg10/7ffdffeffeffffffff7ff6ff7ffe"]

/-- Packed bitset 31 in the quad geo1r03pos x certificate. -/
noncomputable def certificateQuadGeo1R03PosXMask31 : Nat := sunMask% [
  "ffffff66f776f6f6ee77f7f766f66f6ef66777f77fffffff66f66fffffffeefeeefffeeff6f6e6ffffffee",
  "f66666f666ffffff66f776ffffffa2ff32f2f2a6f7f3b3a2ff2bb2f222ffffffb3fff3a2f22affffffaafa",
  "aaf2ff2ff2f2a2eefef6ffffffa2f2a2ffffffa2f336ffffffafffaaf6ffae3fff3366ff3b26ff2277ff3f",
  "37ff3b26ffaa66fff6fefffbf6ff2ff6ffa26efffeffffffa6ff22ffffff66ff32fffffff3f3b3fff3b7f7",
  "f3b3fff3bbfbfbfbfbf3bff3ffb3fbf3bbfffffffffbbbfffffff3f3f3fffff7f3f3b7g13/3f3b3ffffffe",
  "ff322fff2b6bff3b3aff22bfff222bff33fbfff3baff22afff666effabfaff22ffff2a2effef6aff222aff",
  "222ffffffaff33fffffffe3f36afaffeef7f373a2f26ba2f362b3f37fbfff73aafaeag12/a2f26ff2f2ffe",
  "efeffa2f2e3baf2e2ffffffa2f372ffffffaaffaaf2ffa677ff732fff2b22ff2233ff3ff3ff3b36ff2a66f",
  "f6ebaffaa22ff3ff3ffb36ffff622ff2a22ff22ffffff22ff3ffffffff3ffb2f6fffe3fffbf66ffeffffff",
  "f33ffffbbffbb22ffaa66ffe6aaffae22ffaff2ffa26efff6a2ffaf22ffa2g19/2f3f2f2f2f777f7f722ff",
  "fb33f2f233f7ff33fff333f3fb66f6f6aafafafffffff2f2f26efeff22faf366f6f6ffffff22fff3ffffff",
  "66ff7ff2ffb637ff3bf2ffbb62ff3233ff3f33ff3366ff7e7fff76aaffbaf2fffff6fff66effffafffbaaa",
  "ffbaffffff26ffb2g13/2ffa6f7ff33f6fffff2ff2ffffffff3ff33f2ff2bf6ff76faffaef2ff2ff6ffe6f",
  "efff6f3ff33f2ff22fffffff3ff73fffffffaf32afaf2ae7ff33b6af22f6af22ffbfbbffbff3b7bf33b6ef",
  "66eeafafe6aff2ffeffeeg12/6ef66fffffff6afb3fffffff22ff22f6f6ee77f33f22f22b76f66633f33f3",
  "3ff3366f66e66fe66aafaaa66f67ff2f2a27efef662f222f2f226ffffff2af332ffffff22fb22f2f2ae37f",
  "3b322f22b22fb2277ff7f73ff336af22a66fe67ffffff22f22ff6f7ee6efef622f26232f222ffffff26f33",
  "2ffffff33f333f3f3b7fffffff3f37b33fb3373ff3f33fff333f33bf7f777bbfbbb77f77ff3f3bf7ffff73",
  "3f33333fb33g18/33f37bf3f3ff3ff37f33f37bbffffb33f3ffffffff33f37f77f77ffbfbfbfffffff7f3f",
  "b7fffff33f37fbbfbfbffffffbbfffbfffffff2f3a2f2f2b677f3bfaafaaffffffff3f3bfb3ffb3b3f3bb6",
  "6f6e6aefafa22f2affffaa3fefefe62f2a222faa6ffffff66f7f6ffffff6ef76efef6ef7ff77f7ff77f7ef",
  "66e7ff77fffffff6ef66eeff66eeefeef6ef66ffef6ee6ffeff6ef66e7ff7ffffffff6ef77effffff22f33",
  "2f6f6f637f33322f23b22f2fabbfbbfffffff2ffa3a77f777bffaba22f2fff2f2b66efef622f232faf232f",
  "fffff2af332ffffffaffbaffffaaebffbbbbffaafffffffbffbbfbfffbbaffeaaeffeffffffffbffbbffff",
  "aaaffffffaffaabaffag11/bba"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2160/"])
private noncomputable def m2 : Nat := certificateQuadGeo1R03PosXMask0
private noncomputable def m3 : Nat := certificateQuadGeo1R03PosXMask1
private noncomputable def m4 : Nat := certificateQuadGeo1R03PosXMask2
private noncomputable def m5 : Nat := certificateQuadGeo1R03PosXMask3
private noncomputable def m6 : Nat := certificateQuadGeo1R03PosXMask4
private noncomputable def m7 : Nat := certificateQuadGeo1R03PosXMask5
private noncomputable def m8 : Nat := certificateQuadGeo1R03PosXMask6
private noncomputable def m9 : Nat := certificateQuadGeo1R03PosXMask7
private noncomputable def m10 : Nat := (sunMask% ["g2160/"])
private noncomputable def m11 : Nat := certificateQuadGeo1R03PosXMask8
private noncomputable def m12 : Nat := (sunMask% ["g2160/"])
private noncomputable def m13 : Nat := certificateQuadGeo1R03PosXMask9
private noncomputable def m14 : Nat := certificateQuadGeo1R03PosXMask10
private noncomputable def m15 : Nat := certificateQuadGeo1R03PosXMask11
private noncomputable def m16 : Nat := certificateQuadGeo1R03PosXMask12
private noncomputable def m17 : Nat := certificateQuadGeo1R03PosXMask13
private noncomputable def m18 : Nat := (sunMask% ["g2160/"])
private noncomputable def m19 : Nat := certificateQuadGeo1R03PosXMask14
private noncomputable def m19c0 : Nat := certificateQuadGeo1R03PosXMask15
private noncomputable def m20 : Nat := certificateQuadGeo1R03PosXMask16
private noncomputable def m21 : Nat := (sunMask% ["g2160/"])
private noncomputable def m22 : Nat := (sunMask% ["g2160/"])
private noncomputable def m23 : Nat := certificateQuadGeo1R03PosXMask17
private noncomputable def m24 : Nat := (sunMask% ["g2160/"])
private noncomputable def m25 : Nat := certificateQuadGeo1R03PosXMask18
private noncomputable def m26 : Nat := certificateQuadGeo1R03PosXMask19
private noncomputable def m27 : Nat := certificateQuadGeo1R03PosXMask20
private noncomputable def m28 : Nat := certificateQuadGeo1R03PosXMask21
private noncomputable def m29 : Nat := certificateQuadGeo1R03PosXMask22
private noncomputable def m30 : Nat := certificateQuadGeo1R03PosXMask23
private noncomputable def m31 : Nat := certificateQuadGeo1R03PosXMask24
private noncomputable def m32 : Nat := certificateQuadGeo1R03PosXMask25
private noncomputable def m33 : Nat := certificateQuadGeo1R03PosXMask26
private noncomputable def m34 : Nat := certificateQuadGeo1R03PosXMask27
private noncomputable def m35 : Nat := certificateQuadGeo1R03PosXMask28
private noncomputable def m36 : Nat := (sunMask% ["g2160/"])
private noncomputable def m37 : Nat := certificateQuadGeo1R03PosXMask29
private noncomputable def m38 : Nat := certificateQuadGeo1R03PosXMask30
private noncomputable def m39 : Nat := (sunMask% ["g2160/"])
private noncomputable def m40 : Nat := certificateQuadGeo1R03PosXMask31
private noncomputable def m41 : Nat := (sunMask% ["g2160/"])
private noncomputable def m42 : Nat := (sunMask% ["g2160/"])
private noncomputable def m43 : Nat := (sunMask% ["g2160/"])
private noncomputable def m44 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [5502]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 20 m1 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c2 : List Nat :=
  [33656, 30707, 19391, 22421, 19368, 38725, 5575, 94609, 31506, 61019, 46122, 94635, 61866,
    38745, 38768, 50901, 130519, 5720, 187346, 81679, 62856, 61045, 31576, 141658, 31736, 68668,
    97536, 51170, 91324, 38970, 54617, 90892, 33976, 144925, 24262, 46377, 78923, 111536, 34699,
    62695, 136560, 121716, 136961, 95654, 101223, 94650, 19693, 87210, 56166, 34219, 207111,
    15525, 6881, 105171, 46633, 596, 54370, 90539, 130981, 168454, 61899, 31339, 153205, 19730,
    34645, 145330, 34760, 39079, 538, 62838, 24301, 68632, 6455, 52843, 18942, 6631, 150108, 1138,
    6991, 915, 66017, 129904, 195421, 6852, 71512, 150152, 79200, 17979, 50912, 147811, 47173,
    496, 6002, 114813, 175505, 167888, 40343, 96884, 95525, 86222, 26379, 26414, 26625, 187452,
    30955, 49817, 191929, 51557, 111628, 187422, 111650, 66165, 140257, 103386, 150416, 40102,
    7284, 102042, 26564, 40965, 34864, 32879, 56249, 101733, 163058, 30181, 178328, 20571, 87019,
    32058, 41025, 32091, 77022, 29996, 35224, 85045, 139322, 78009, 30028, 67210, 49850, 143738,
    105653, 22959, 63978, 41455, 82435, 166664, 82478, 66550, 168347, 128400, 39967, 26261, 7588,
    15041, 14672, 111577, 105604, 167946, 32854, 76808, 80267, 171966, 1773, 86052, 2452, 130148,
    53149, 135298, 114128, 153877, 166530, 76734, 34918, 63303, 76817, 34992, 105497, 115679,
    35270, 202142, 15244, 120959, 36427, 36454, 98722, 19126, 85148, 73371, 115820, 99071, 98820,
    41554, 131621, 136105, 30424, 24822, 181649, 124721, 15612, 57039, 154351, 14688, 141809,
    127745, 26342, 135831, 174800, 137115, 112173, 9514, 72869, 111776, 115769, 120087, 168558,
    78445, 47886, 181369, 95326, 145051, 66363, 112265, 35474, 36099, 64021, 20877, 20941, 102329,
    155669, 91696, 85236, 153331, 36255, 69084, 2966, 166710, 134418, 178543, 148023, 148703,
    41746, 22980, 52561, 171700, 36182, 105766, 98949, 86028, 169131, 64346, 207129, 116013,
    207148, 27557, 69580, 145167, 156001, 87931, 170856, 66646, 184901, 21076, 82837, 57699,
    207167, 104075, 71122, 202861, 127037, 205681, 207179, 207195, 19201, 178678, 104105, 146419,
    204618, 207209, 166893, 99656, 70139, 10344, 185097, 182045, 55200, 57873, 168015, 99723,
    3914, 73989, 123322, 138249, 182110, 207220, 188385, 206765, 138397, 74220, 58083, 37023,
    207247, 167098, 116808, 16345, 178790, 4329, 132765, 207251, 88694, 205770, 163753, 117032,
    202145, 85328, 173870, 21235, 60292, 130069, 169852, 174545, 100033, 100087, 11456, 94104,
    48655, 21275, 204420, 121914, 196122, 207277, 168689, 37395, 94249, 118508, 152091, 77648,
    75136, 37567, 44506, 144011, 140303, 152194, 95160, 44630, 100232, 207293, 83985, 118520,
    197546, 194840, 16518, 204021, 182476, 133328, 75558, 207302, 58832, 205402, 170171, 199404,
    117462, 155235, 138827, 91300, 113171, 5349, 129244, 58918, 89478, 50762, 107941, 30607,
    84283, 110440, 173204, 200246, 5447, 154863, 207322, 65039, 180828, 126683, 60364, 196289,
    183054, 139767, 38304, 205987, 207332, 207358, 192064, 179113, 149921, 111149, 175681, 84531,
    168769, 201959, 65390, 141455, 168202, 203439, 154151, 207362, 186511, 139855, 70414, 207382,
    164574, 13179, 117897, 207399, 191723, 108615, 100996, 16958, 200705, 164647, 70636, 60408,
    17034, 207421, 207428]
private theorem eq2 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (2, -1, -1) (0, 1, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [13524, 140025, 17121, 17157, 136489, 33772, 38845, 46179, 141535, 76455, 80629, 55721, 25180,
    61162, 49282, 46247, 50808, 52495, 32815, 1194, 97695, 34707, 34503, 6428, 195200, 18774,
    14134, 46078, 78112, 34456, 18884, 61925, 26008, 149281, 6536, 76569, 70914, 46459, 38881,
    30115, 153596, 50954, 31703, 51110, 1221, 24350, 122794, 158040, 67684, 191060, 71698, 129872,
    52559, 136979, 49729, 105439, 86758, 96277, 109174, 15071, 98028, 40522, 144102, 7356, 131390,
    99023, 70809, 49595, 131648, 9041, 137349, 155828, 63751, 8162, 73634, 22641, 187398, 128508,
    96871, 112155, 7581, 40082, 26150, 130423, 46859, 91340, 81929, 154354, 166564, 154270, 23944,
    121551, 34949, 35310, 86811, 153800, 150566, 159469, 145393, 15799, 102241, 125074, 63596,
    163028, 15876, 15399, 150656, 102453, 159660, 155704, 57263, 139964, 27317, 68149, 155743,
    93043, 14482, 966, 47744, 20126, 135120, 98078, 7417, 120887, 105464, 161850, 47852, 150532,
    78377, 51675, 158410, 82247, 36487, 36543, 35557, 15919, 9623, 120030, 19178, 162327, 142095,
    174121, 203864, 145366, 187515, 64649, 172038, 52015, 207450, 190754, 122324, 106393, 207468,
    183352, 48334, 24097, 48361, 207473, 181435, 10519, 36679, 194562, 116616, 192633, 167886,
    151698, 207494, 160170, 187186, 88874, 28629, 118447, 44076, 185458, 185484, 133072, 58333,
    207513, 151982, 207522, 113083, 94366, 133522, 207548, 133551, 144824, 170983, 12376, 100755,
    199437, 207564, 155261, 52705, 207583, 139822, 147641, 108530, 180948, 171582, 17015]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [23501, 134142, 60427, 49196, 38713, 30727, 23528, 134148, 50295, 13901, 33881, 19428, 6250,
    25465, 25483, 122152, 25822, 101268, 65924, 39726, 14426, 29728, 66078, 72058, 60449, 162880,
    103724, 19884, 207591, 171168, 815, 6064, 79037, 1266, 96828, 40715, 20688, 18851, 14285,
    1091, 25988, 177307, 50489, 72633, 41061, 79418, 47979, 30447, 92267, 207601, 100432, 200194,
    207629, 113236, 65022, 120611, 108488, 134036, 70606]
private theorem eq4 : m3 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [25136, 49214, 60421, 17116, 49196, 50295, 55659, 111233, 103298, 33881, 25501, 230, 19428,
    157471, 31322, 135011, 29728, 183066, 105189, 18809, 50341, 97369, 110168, 31040, 207632,
    81656, 139300, 139273, 87263, 101317, 17408, 153169, 71532, 183314, 110316, 101371, 40229,
    166691, 50940, 71543, 72058, 6129, 14214, 150199, 114020, 54689, 62115, 171995, 59780, 63961,
    85253, 67354, 1091, 6084, 171072, 19884, 47200, 135774, 140751, 24434, 68832, 79418, 41827,
    26762, 2772, 30447, 92267, 60780, 60210, 207648, 207677, 109534, 194464, 32309, 207695,
    116658, 116767, 74718, 199993, 44858, 44919, 176968, 167529, 65084]
private theorem eq5 : m3 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [60421, 134138, 50295, 25501, 19428, 30727, 135011, 13901, 31322, 31353, 55667, 33881, 230,
    29728, 19884, 153169, 97369, 122152, 25822, 87263, 13640, 105189, 25988, 14214, 129539, 1266,
    72058, 14020, 60449, 101371, 46697, 40229, 171168, 14285, 71553, 34478, 61137, 85093, 198851,
    150197, 54689, 125843, 53430, 52621, 72720, 67922, 121393, 155073, 85253, 67354, 18343, 86252,
    18851, 6064, 50940, 155377, 177307, 47214, 34795, 101771, 24434, 20600, 171995, 41061, 91350,
    164859, 195246, 63961, 26762, 66456, 48019, 176792, 171213, 101964, 188944, 207648, 99476,
    179597, 116658, 116767, 11225, 90347, 138585, 94266, 207601, 100432, 175274, 201695, 176968,
    167529, 124082, 108488, 13268, 207711]
private theorem eq6 : m3 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [23501, 49214, 25136, 134142, 49196, 38713, 55659, 142, 17116, 103298, 84988, 18809, 23528, 80,
    134148, 145740, 50341, 110, 71543, 207632, 6250, 81656, 17408, 65924, 183314, 105837, 18869,
    31040, 79037, 101268, 1630, 114020, 87314, 79284, 20688, 166691, 29728, 865, 1091, 66078,
    1266, 50940, 39739, 19884, 24434, 81292, 79418, 41827, 73924, 95868, 207724, 92267, 207738,
    207677, 32309, 160472, 44850, 176968, 120611]
private theorem eq7 : m3 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [140027, 49156, 25136, 5513, 60421, 13550, 31488, 17197, 55659, 33772, 76453, 29746, 18809,
    55409, 17408, 50341, 25180, 92220, 255, 111233, 25538, 25570, 50847, 153169, 49311, 76549,
    30097, 52487, 13640, 32815, 81817, 33881, 1008, 96857, 49692, 70914, 14134, 1182, 195200,
    31353, 6871, 177186, 76569, 39689, 19718, 70734, 53206, 139922, 62415, 71532, 61925, 46551,
    34503, 966, 23581, 97369, 72058, 34125, 139273, 108971, 14214, 34304, 87231, 197022, 46078,
    34568, 71698, 50940, 49701, 6129, 25973, 76778, 90797, 162230, 191060, 168474, 19884, 105834,
    79284, 40229, 7417, 63185, 121550, 70809, 865, 34597, 131085, 183066, 51110, 150199, 110777,
    145985, 113942, 7356, 131390, 145879, 77256, 63213, 63916, 119685, 85253, 63751, 183776, 6084,
    155377, 144130, 183314, 187398, 108980, 20105, 61982, 78954, 40470, 56214, 140751, 22705,
    79250, 46880, 2501, 98977, 24434, 105641, 105842, 77303, 49595, 47399, 206265, 20282, 87446,
    131685, 195246, 150738, 41137, 36505, 190603, 2772, 9376, 67354, 159660, 155705, 139976, 9457,
    78112, 62980, 171072, 49729, 47200, 63237, 39919, 105425, 20126, 59895, 20600, 73163, 99023,
    171995, 27072, 40715, 47852, 158414, 192411, 77079, 63502, 67995, 53476, 20751, 50593, 73333,
    207750, 36487, 15797, 36543, 207760, 126126, 82563, 121393, 15878, 15399, 150683, 9623,
    162327, 60780, 207648, 194344, 66680, 151084, 99252, 207454, 32309, 24097, 28011, 207695,
    191531, 116658, 116767, 172419, 179658, 190816, 160170, 202570, 58209, 74624, 74718, 4868,
    11577, 11655, 113081, 133253, 109822, 85600, 44890, 207564, 12415, 147418, 184317, 155261,
    130385, 113418, 65145, 207583, 65183, 59109, 207791, 38499, 195122, 207798, 17015, 59509]
private theorem eq8 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [13524, 17121, 50295, 17157, 52469, 136489, 49214, 141535, 55667, 61162, 50954, 46247, 34707,
    39739, 49282, 50324, 46179, 31322, 63961, 76525, 109174, 144102, 34949, 118768, 41827, 73389,
    102474, 155743, 30447, 73634, 126331, 125705, 130684, 199437, 207820]
private theorem eq9 : m8 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [5502]
private theorem eq10 : m8 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, -7, -7) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [0, 17157, 50295, 52469, 17121, 136489, 144113, 34707, 33825, 129537, 55667, 19453, 21973,
    54354, 148339, 144102, 122663, 55969, 6575, 62674, 92487, 14588, 109174, 63961, 2328, 31322,
    25560, 97461, 143679, 87345, 54760, 20248, 67922, 59972, 207832, 54794, 30447, 73978, 207848,
    11874, 130684, 147270, 177037]
private theorem eq11 : m8 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, -5, -7) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [5502]
private theorem eq12 : m8 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, -7, -5) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [13524, 140025, 17121, 17157, 50295, 49156, 52469, 60421, 33772, 18809, 46179, 50847, 230,
    76525, 25501, 31322, 19428, 49282, 46247, 25180, 92220, 76455, 52495, 55667, 108, 13640,
    29728, 32815, 17408, 33881, 135011, 34707, 61925, 31353, 13901, 46078, 31042, 865, 19718,
    34503, 18884, 39155, 6536, 19884, 71553, 139273, 966, 23581, 49692, 49701, 72056, 50534,
    14214, 87263, 101371, 67803, 97369, 150199, 129539, 77303, 63751, 153169, 155377, 14020,
    136979, 112155, 143679, 109174, 7417, 72545, 72720, 35334, 67354, 85204, 14134, 22641, 50940,
    46739, 62997, 96796, 61787, 145985, 40133, 87345, 86575, 98028, 144102, 7356, 40229, 101771,
    24434, 20600, 23944, 121551, 70809, 171995, 20248, 91350, 120051, 158414, 192411, 15799,
    63961, 66456, 73514, 121393, 102453, 15418, 85253, 155704, 9457, 47214, 20126, 15071, 199065,
    190617, 52621, 154354, 27072, 67922, 164859, 82081, 195246, 36487, 137509, 131464, 15878,
    155828, 73862, 9623, 155743, 30447, 203723, 162327, 198113, 82728, 207648, 207450, 48218,
    191016, 207870, 207677, 194464, 183352, 24097, 154030, 116658, 192633, 207872, 116767, 160174,
    11225, 50112, 99945, 151852, 58313, 207895, 58333, 120399, 117212, 113083, 176968, 177037,
    107977, 70206, 110037, 195020, 65491, 147641, 70390, 13268, 180950, 191742]
private theorem eq13 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (4, -1, -3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [17176, 136489, 21532, 13550, 136429, 195214, 141535, 1194, 76569, 97695, 1266, 79152, 71698,
    25918, 50954, 60449, 51110, 68820, 111471, 26008, 85093, 149281, 187398, 105439, 125841,
    53430, 40522, 135120, 35310, 15202, 159469, 59664, 21988, 56015, 67684, 158694, 7581, 40082,
    104756, 105464, 137139, 125977, 99023, 135738, 48019, 176792, 73634, 181081, 160427, 170785,
    207513, 133522, 100755, 52705, 156961, 29287, 104621]
private theorem eq14 : m13 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, -1, -5) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [25136, 5513, 31488, 13550, 136489, 17197, 136429, 251, 50341, 21973, 54354, 148339, 70914,
    71532, 76569, 62674, 1008, 62899, 55969, 6084, 21988, 144430, 71437, 59612, 39689, 122152,
    191060, 187394, 92487, 125841, 135120, 55801, 59664, 71698, 60449, 56015, 183314, 6191,
    183066, 51110, 110316, 171072, 80239, 197022, 105425, 56214, 96992, 125977, 150683, 183776,
    87486, 207695, 207848, 179677, 74718, 60332, 170785, 130684, 45147, 139822, 192173, 17015]
private theorem eq15 : m13 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, -3, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [17176, 5513, 21532, 13550, 17074, 136429, 21973, 62674, 56140, 59612, 97695, 55969, 177186,
    183314, 39689, 71698, 25918, 127217, 79152, 60449, 56015, 162873, 130889, 71437, 111471,
    21988, 6191, 26008, 198851, 187398, 125841, 53430, 55801, 14505, 158694, 197022, 144996,
    165162, 17780, 96992, 122663, 98977, 68820, 137139, 125977, 73196, 15202, 106003, 60102,
    47635, 207919, 181237, 207848, 181081, 83221, 160427, 151943, 207513, 142795, 207920, 11908,
    156728, 133522, 45147, 207943]
private theorem eq16 : m13 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, -1, -7) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [25136, 5513, 31488, 13550, 136489, 50341, 195200, 141535, 21973, 6084, 97695, 70914, 71532,
    76569, 71698, 50954, 207632, 26008, 51110, 125841, 39689, 78112, 183314, 191060, 187398,
    105439, 40522, 135120, 2772, 22392, 67684, 110316, 171072, 56214, 7601, 98078, 40715, 163028,
    159660, 183776, 87486, 60210, 187515, 171253, 181435, 207695, 190816, 74718, 60332, 170785,
    130684, 133551, 207583, 139822, 17015]
private theorem eq17 : m13 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, -3, -5) (0, 1, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 20 m17 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [5502]
private theorem eq18 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (4, -3, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [21532, 50295, 17157, 140025, 32672, 23514, 25405, 30727, 49282, 30768, 13901, 61866, 153169,
    46247, 55721, 29728, 230, 339, 46049, 19428, 5794, 97695, 14236, 24350, 97536, 46459, 26093,
    49677, 59664, 136560, 95274, 22641, 66017, 95476, 17999, 1266, 71698, 34597, 139261, 412,
    150197, 61234, 14482, 18851, 49682, 80511, 25681, 119513, 95654, 168452, 155336, 14285, 62626,
    105205, 19730, 71553, 23551, 81726, 34074, 97369, 144130, 17603, 198851, 26033, 17555, 25670,
    25239, 79152, 52827, 150321, 87263, 6536, 97668, 129904, 54576, 185976, 34035, 122794, 6131,
    122152, 97661, 14426, 32613, 915, 131084, 25625, 95232, 31703, 39155, 103700, 6439, 130866,
    60449, 25822, 596, 137034, 80239, 25988, 706, 31331, 187398, 39919, 135222, 101684, 63261,
    52596, 26107, 39948, 39967, 66165, 32010, 145304, 192186, 92429, 150444, 90586, 1738, 1773,
    144102, 7356, 56659, 81931, 121832, 96896, 7417, 72545, 94768, 72720, 135322, 51337, 154270,
    30955, 81972, 180249, 27057, 171970, 121551, 7581, 34795, 8270, 92397, 17780, 135780, 96808,
    131386, 163058, 26625, 166564, 85035, 122906, 127312, 113881, 171995, 86632, 24596, 195246,
    73269, 145393, 26762, 135738, 30964, 73811, 67354, 165346, 32824, 127759, 134438, 56274,
    72458, 26414, 101771, 154354, 63303, 109057, 76817, 145621, 73196, 9514, 111776, 161850,
    62172, 91350, 82211, 122691, 91736, 20675, 35947, 174865, 114212, 35474, 121350, 41245,
    101585, 135181, 79471, 35559, 67319, 190692, 92244, 141274, 69284, 126183, 85176, 98806,
    192419, 131555, 115917, 85665, 98822, 155671, 15399, 87726, 73840, 91696, 130276, 47656,
    115321, 30447, 47679, 40951, 150532, 154206, 73221, 125986, 181743, 150621, 87651, 145918,
    154692, 112056, 140127, 122996, 56833, 20877, 207771, 180280, 98767, 72996, 98278, 3169,
    63689, 106025, 30363, 40792, 158440, 26890, 71054, 173612, 102329, 82563, 56918, 176792,
    63751, 180302, 2927, 180270, 120022, 54447, 57439, 30424, 77493, 82543, 27184, 24506, 26819,
    90974, 67297, 105745, 73470, 51911, 48019, 68112, 96927, 104719, 18343, 150707, 22194, 19178,
    105804, 162327, 200966, 82728, 163175, 180347, 60201, 207148, 21042, 64526, 204268, 3400,
    174937, 198555, 159794, 137820, 71119, 93316, 207953, 130314, 207738, 9970, 27738, 181923,
    128105, 102615, 198208, 162082, 198831, 204317, 198251, 163369, 151225, 181686, 142347, 71258,
    196721, 151262, 71303, 207209, 16106, 183966, 163454, 88328, 138134, 194540, 183352, 192522,
    207977, 145518, 93470, 207988, 48361, 142365, 3862, 208000, 53080, 171311, 177572, 157751,
    181081, 208027, 119338, 58013, 61685, 168611, 60643, 208035, 3963, 74070, 88524, 83284,
    166191, 43507, 163627, 201546, 79641, 160057, 83335, 4147, 132626, 127350, 208061, 135991,
    136454, 191164, 160174, 33085, 96022, 208072, 208082, 138462, 4527, 109635, 141298, 175055,
    187809, 208111, 169658, 163753, 141326, 208120, 11225, 48523, 88874, 177687, 172560, 172576,
    133018, 118447, 167249, 74673, 58288, 207513, 91172, 196083, 142795, 117202, 182291, 114479,
    75100, 62605, 48735, 160597, 58568, 95160, 161413, 208137, 37697, 207601, 89196, 207293,
    120500, 133266, 172871, 5152, 208149, 149793, 123832, 133522, 165194, 175927, 147338, 177881,
    109913, 205420, 16668, 201695, 138827, 208166, 89438, 37964, 12339, 208180, 182579, 113236,
    29155, 107952, 170273, 100747, 100755, 173204, 84355, 189354, 85475, 196604, 147454, 60356,
    156961, 177976, 202689, 195020]
private theorem eq19c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [143269, 207943, 59242, 65390, 189441, 52332, 81165, 45439, 199489, 52984, 127376, 195029,
    208197, 147604, 152697, 164487, 12926, 70390, 196407, 119457, 179260, 162460, 154187, 133971,
    108449, 147717, 161059, 200311, 208208, 67183, 208233, 168263, 13247, 208250, 208257, 25094,
    140484, 180950, 117958, 178101, 157357, 81460, 192374, 153043, 208275, 118756, 157433, 62523,
    104621]
private theorem eq19c450 : m19c0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (2, 1, -1) (0, 1, 1)
  c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (2, 1, -1) (0, 1, 1) (c19c0
  ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [54011, 134819, 134138, 38713, 46008, 13550, 17176, 25483, 96620, 46122, 142, 13933, 17281,
    14058, 25538, 114673, 17234, 19610, 25465, 50876, 22572, 17359, 25191, 25570, 154604, 13754,
    50845, 71894, 33908, 61066, 17938, 71911, 145740, 31251, 23954, 85093, 127935, 137061, 46648,
    31064, 76557, 31322, 118960, 25639, 14330, 158160, 130728, 81675, 76569, 140087, 162880,
    56015, 22481, 55667, 18774, 50901, 54686, 130816, 90891, 19462, 39682, 6039, 34409, 87158,
    34456, 49486, 1257, 110181, 62838, 54617, 161547, 39706, 54721, 19813, 39754, 96844, 76752,
    87271, 6428, 158020, 49443, 147987, 815, 1221, 31926, 50954, 60547, 79995, 174794, 26555,
    2422, 188299, 98859, 19944, 34505, 103769, 38923, 134408, 115537, 92535, 54630, 114692, 90653,
    81480, 40082, 15071, 18969, 162967, 131344, 102174, 7482, 69236, 114257, 57242, 32554, 62899,
    54354, 46326, 131178, 26261, 35040, 102048, 40133, 118862, 54748, 35755, 23649, 72777, 77008,
    181700, 35846, 47386, 115655, 41658, 82152, 40709, 67922, 131656, 59960, 150722, 161868,
    56734, 71616, 73696, 1932, 68948, 54404, 121881, 63535, 207752, 36072, 112269, 36483, 21673,
    105998, 155875, 161228, 47497, 159627, 51837, 197146, 80340, 105545, 155898, 20906, 162579,
    119992, 105559, 26498, 68109, 41497, 98343, 73828, 163096, 87741, 41542, 61547, 188944,
    106072, 208290, 53707, 198905, 178619, 55257, 186796, 130173, 114400, 151424, 145553, 163604,
    192116, 182139, 158283, 193710, 180559, 167040, 93740, 116824, 191583, 138447, 93866, 80900,
    185232, 88783, 85320, 186959, 48959, 170377, 52726, 76173, 208308, 13022, 189654]
private theorem eq20 : m19 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (4, 3, -1) (0, 1, 1) c20 =
  m20 := by decide +kernel
private noncomputable def c21 : List Nat := [5502]
private theorem eq21 : m20 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 7, -1) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [5502]
private theorem eq22 : m20 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 5, -3) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 18 20 m22 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [5538, 17121, 49177, 31562, 17220, 52471, 17315, 94635, 17755, 183764, 5720, 288, 144081, 323,
    282, 55469, 21598, 25422, 92318, 111471, 150108, 25837, 34533, 17542, 18933, 103925, 126140,
    169058, 20941, 19535, 65873, 33825, 29925, 25918, 54220, 125748, 14070, 171678, 56413, 51572,
    25303, 23944, 7125, 110359, 119864, 140108, 63657, 95352, 150656, 103346, 148107, 128047,
    167039, 186041, 160308, 207332, 162817]
private theorem eq23 : m20 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 7, -3) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [5502]
private theorem eq24 : m20 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 5, -1) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [134819, 5583, 38727, 17121, 19368, 13550, 19391, 52469, 21953, 22421, 17176, 94635, 130527,
    33772, 81679, 154604, 31469, 5720, 50847, 17359, 25180, 33712, 31251, 22090, 280, 19453,
    94609, 38745, 71896, 31322, 71958, 55667, 136947, 50901, 31064, 34728, 25918, 144416, 91324,
    54617, 17755, 19718, 966, 127217, 24262, 14214, 108, 33825, 17979, 81634, 47691, 108950,
    111471, 6428, 39470, 162873, 121741, 177186, 110181, 130708, 56015, 19849, 150108, 25837,
    90060, 39079, 161547, 125748, 101223, 112155, 102042, 41564, 14134, 34645, 52843, 55469,
    62899, 62988, 14173, 50940, 14505, 20065, 194043, 54689, 144996, 15071, 49557, 147986, 26379,
    40229, 68538, 56734, 20941, 171168, 80281, 134408, 153596, 22733, 86131, 39452, 56985, 109174,
    129539, 98028, 96992, 87019, 32058, 24448, 23944, 98197, 15202, 140108, 115820, 137509, 57402,
    140827, 131464, 30275, 128484, 18277, 166664, 101964, 131621, 144925, 181351, 191309, 130423,
    15612, 40166, 56616, 104756, 199065, 53430, 76942, 166530, 77008, 137139, 78009, 34992,
    125977, 67210, 202138, 40692, 67922, 115769, 95326, 105678, 135720, 63517, 50593, 8544,
    207752, 49873, 112265, 2799, 159625, 69256, 8094, 70999, 3185, 159686, 193465, 151038, 27633,
    104075, 208330, 207450, 94932, 206529, 208345, 181237, 36712, 151424, 132619, 207848, 106903,
    154030, 205283, 116767, 208353, 78037, 43707, 138447, 118331, 85318, 88841, 52949, 44058,
    173870, 21267, 74977, 113083, 11779, 126683, 140235, 139767, 207332, 141455, 189437, 208379,
    65491, 76173, 208308, 208389, 182870, 13268, 45790]
private theorem eq25 : m19 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (4, 1, -3) (0, 1, 1) c25 =
  m25 := by decide +kernel
private noncomputable def c26 : List Nat :=
  [13524, 49177, 38713, 46027, 134138, 30707, 17281, 46122, 17938, 23954, 114673, 141535, 61066,
    39682, 31506, 24233, 85093, 1257, 79995, 19462, 87158, 207111, 38970, 76569, 62674, 162880,
    135011, 323, 50954, 76752, 110315, 24418, 41542, 79554, 134322, 19809, 130941, 19944, 54354,
    46326, 97424, 131178, 26261, 40082, 35755, 76959, 122663, 51629, 41656, 94797, 40709, 188299,
    150656, 198035, 189603, 186959, 207920, 65556, 139198]
private theorem eq26 : m25 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 3, -5) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [13524, 18673, 17074, 46027, 30707, 59612, 49156, 76455, 60421, 46122, 31042, 34699, 61139,
    61925, 6191, 19535, 55969, 85093, 61019, 62674, 101371, 135011, 38970, 47172, 23581, 50534,
    79200, 14688, 207596, 24418, 36454, 86533, 34503, 207111, 128400, 14672, 167946, 122663,
    164859, 99042, 15799, 137318, 106003, 99071, 60102, 79554, 207920, 139855]
private theorem eq27 : m25 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 1, -7) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [54023, 49177, 17074, 13590, 49156, 18752, 269, 19535, 150010, 31506, 17938, 23954, 31042,
    114673, 33908, 61066, 6191, 79995, 33686, 17281, 14330, 323, 62674, 171066, 60421, 6250,
    137063, 162955, 189709, 122663, 24418, 79554, 134322, 59558, 135011, 153205, 19944, 54354,
    61139, 76752, 195795, 131107, 59880, 90653, 51572, 78186, 207596, 63345, 41656, 94797, 36454,
    63502, 71616, 129867, 149566, 131760, 106003, 188299, 51476, 118785, 41542, 208290, 187666,
    99818, 186941, 186959, 207920, 139198]
private theorem eq28 : m25 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 3, -7) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [13524, 18673, 46027, 30707, 60421, 76455, 46122, 141535, 31042, 76569, 195214, 61925, 31506,
    61019, 34703, 61137, 50954, 19462, 135011, 18942, 85093, 79200, 34760, 207111, 38970, 47173,
    23581, 76766, 62838, 62997, 161116, 158040, 14688, 63596, 34503, 145334, 90892, 128400, 26261,
    59880, 40082, 14672, 167946, 125843, 35755, 40522, 46697, 114128, 150656, 60102, 189603,
    204618, 207920, 52705, 29233, 139855]
private theorem eq29 : m25 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 1, -5) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [134819, 5583, 17121, 54023, 52471, 19391, 49177, 13550, 46008, 21953, 22421, 17176, 94635,
    13933, 19535, 17938, 92130, 81675, 71911, 61066, 50845, 17234, 5720, 323, 65873, 17359, 22090,
    25465, 154604, 50876, 19453, 23954, 288, 18774, 33686, 31251, 31322, 114673, 33908, 144172,
    50901, 31064, 87158, 54686, 144416, 71896, 62674, 53280, 22495, 76712, 111471, 137061, 108,
    144081, 81634, 25918, 20065, 90891, 19849, 158020, 87194, 25837, 79995, 55667, 39682, 80281,
    55469, 29925, 50954, 22733, 6250, 162880, 125405, 17755, 19891, 131107, 194043, 17281, 17733,
    54220, 119528, 14330, 56015, 121741, 51131, 33825, 34645, 54354, 46326, 76752, 108950, 161547,
    171678, 97424, 112155, 109174, 77205, 20941, 105559, 38745, 17979, 19944, 52843, 110181,
    125748, 144925, 92535, 87381, 15069, 147986, 35779, 103960, 122663, 24418, 51629, 32058,
    23649, 137139, 125977, 41656, 149566, 51476, 98859, 41542, 137566, 180142, 98448, 19809,
    33530, 134408, 181351, 26261, 90653, 49557, 130423, 56413, 51572, 26555, 134418, 53430, 76959,
    96828, 26379, 40229, 92406, 77008, 23944, 78009, 15202, 63502, 63517, 140108, 207752, 49873,
    112269, 26813, 57402, 8068, 188299, 82416, 20906, 41497, 73828, 104694, 63737, 85253, 79554,
    159686, 208330, 207450, 181237, 204589, 166876, 205283, 116767, 186041, 208412, 138447, 80900,
    52949, 186959, 173870, 151930, 113081, 11794, 168150, 75650, 78697, 84375, 147426, 140235,
    66914, 126768, 76173, 208308, 182870, 139198, 195502, 129497]
private theorem eq30 : m19 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (4, 3, -3) (0, 1, 1) c30 =
  m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38713, 96620, 31562, 18752, 46389, 134138, 34409, 17315, 25422, 14058, 6227, 103305, 145740,
    85832, 33712, 13754, 815, 1233, 21598, 282, 6039, 62041, 18933, 92318, 57049, 153265, 87836,
    34533, 1257, 131178, 126140, 110359, 1932, 47497, 155898, 166149, 208423, 116279, 202399,
    21357, 173047]
private theorem eq31 : m30 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 7, -5) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [38727, 17074, 19368, 18752, 136947, 33772, 13590, 34728, 71958, 47691, 38753, 1233, 92318,
    50940, 55880, 2381, 162955, 76963, 57049, 98197, 87836, 33712, 61139, 171066, 125795, 103927,
    78186, 199065, 56734, 36454, 129867, 115820, 131760, 137509, 106003, 2799, 159625, 31116,
    128484, 118785, 171213, 155695, 27633, 94932, 208432, 88841]
private theorem eq32 : m30 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 5, -7) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [33679, 38713, 17074, 19368, 96620, 103305, 25422, 34728, 6227, 60421, 134138, 71958, 47691,
    14058, 1233, 92318, 85832, 282, 145740, 6035, 62041, 6428, 2381, 57049, 153265, 87836, 34533,
    5826, 80655, 103927, 78186, 119596, 77268, 77954, 110359, 36454, 157507, 154273, 90665,
    106003, 47497, 31116, 155898, 155695, 116279, 94932, 208432]
private theorem eq33 : m30 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 7, -7) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [38727, 38713, 19368, 18752, 46122, 34409, 134138, 14058, 103305, 71958, 6227, 76557, 34728,
    33712, 33772, 62838, 98197, 280, 145740, 815, 1257, 6428, 86131, 40082, 103927, 76963, 56734,
    110359, 129867, 1932, 115820, 2799, 47497, 159625, 155898, 150656, 104075, 94932, 202399,
    37355, 21357]
private theorem eq34 : m30 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 5, -5) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [13524, 38713, 38725, 17121, 30707, 134138, 21953, 46027, 22421, 25483, 94635, 46122, 134779,
    33772, 25180, 141535, 103372, 23954, 31322, 183764, 46078, 17359, 38970, 127935, 31506, 85093,
    90575, 79141, 79200, 79995, 103643, 131015, 25967, 34703, 130941, 24262, 24233, 150108,
    158020, 14134, 6064, 50954, 62838, 6250, 162880, 188867, 1221, 17979, 70915, 76766, 76569,
    6428, 33976, 165149, 178408, 167888, 136979, 158040, 19462, 19809, 34505, 145334, 17542,
    207111, 22733, 54617, 22160, 121741, 815, 91324, 966, 47173, 153596, 72058, 39470, 96871,
    34707, 200007, 177307, 128400, 197133, 121262, 26379, 32058, 35871, 35358, 131656, 171168,
    166664, 66550, 41554, 61547, 34456, 34645, 62988, 26008, 131178, 79297, 15071, 97961, 26555,
    40522, 95525, 97787, 122663, 77022, 67922, 109200, 161868, 110835, 36487, 20941, 150656,
    102437, 63778, 2909, 68149, 154719, 52843, 97201, 26261, 59880, 35040, 7588, 40082, 130423,
    149118, 125843, 134418, 35755, 53270, 188902, 105464, 23944, 49595, 86811, 47852, 78377,
    56734, 57339, 63596, 105998, 159627, 69256, 101845, 90979, 15919, 41497, 171213, 205551,
    57263, 181011, 134557, 110512, 90616, 86252, 73634, 203864, 106072, 198035, 193465, 189603,
    116023, 208458, 110898, 191375, 208464, 186576, 168015, 179563, 186796, 151446, 106894,
    176223, 138397, 186041, 172444, 4329, 117115, 186959, 173870, 37227, 138585, 170648, 94266,
    100432, 205927, 103501, 191612, 124913, 12415, 48959, 193853, 156899, 155261, 65108, 196289,
    140235, 173311, 207332, 70464, 188032, 118679, 65556, 108488, 70606, 16958, 45790, 70636,
    191742]
private theorem eq35 : m19 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (4, 1, -1) (0, 1, 1) c35 =
  m35 := by decide +kernel
private noncomputable def c36 : List Nat := [5502]
private theorem eq36 : m35 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 3, -1) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [33656, 13550, 19368, 19391, 17176, 76455, 55667, 94609, 31251, 5720, 187346, 38745, 38768,
    68668, 1257, 25918, 61925, 90892, 81651, 105189, 34219, 14173, 21988, 144925, 14214, 50901,
    61045, 96844, 153205, 38881, 18942, 1282, 6881, 56015, 62997, 61899, 114128, 67210, 35270,
    15202, 40692, 18277, 134193, 80281, 34760, 30115, 15525, 39079, 50940, 161547, 14020, 158694,
    15041, 19057, 102042, 129539, 40965, 46880, 40229, 24448, 159469, 115769, 82247, 66436,
    101964, 9457, 174121, 64346, 95376, 172038, 104075, 204618, 123322, 44058, 21235, 113083,
    75942, 167529, 13268, 208483]
private theorem eq37 : m35 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 1, -3) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [134819, 19368, 13550, 46008, 19391, 17176, 61066, 14058, 50845, 25191, 17281, 103305, 31064,
    25465, 17938, 323, 110315, 55667, 94609, 38745, 114673, 5720, 71958, 39682, 87158, 18774,
    38768, 31251, 140087, 62674, 81651, 130708, 114257, 50876, 50901, 13754, 96844, 19944, 19718,
    54354, 46326, 24418, 40709, 59960, 188299, 280, 1257, 62899, 25918, 39079, 110181, 161547,
    56015, 70748, 40229, 15202, 40692, 77312, 35512, 124779, 105559, 68109, 94885, 172038, 104075,
    94932, 206529, 191583, 44058, 190181, 142836, 152038, 113083, 76173, 208308]
private theorem eq38 : m35 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 3, -3) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [5502]
private theorem eq39 : m35 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (8, 1, -1) (0, 1, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [23501, 33656, 49196, 136489, 18794, 18774, 94, 22546, 110, 25465, 80629, 174, 101213, 142,
    17316, 5663, 23528, 134148, 111233, 33904, 134225, 50845, 61162, 81679, 33257, 84988, 141521,
    90774, 32485, 183764, 29728, 141658, 39698, 39726, 195200, 68617, 68632, 105171, 60870,
    131060, 104640, 17388, 34417, 79037, 52559, 742, 78923, 67625, 49729, 139922, 19884, 150257,
    62988, 165624, 71543, 39500, 78141, 14482, 130941, 19849, 596, 30799, 19704, 6536, 56166,
    46433, 38881, 34668, 150163, 111550, 46459, 22445, 1194, 31721, 54061, 153207, 5842, 207111,
    30097, 6064, 23920, 39752, 17458, 18869, 96930, 122891, 40437, 161838, 207591, 76963, 153857,
    1352, 54143, 2396, 79284, 53149, 56249, 72533, 32028, 56274, 101744, 81929, 20549, 76993,
    102172, 80777, 131260, 72633, 29996, 98186, 35884, 34949, 115679, 111760, 145784, 128508,
    111628, 105837, 124203, 50489, 81262, 32757, 62006, 101770, 32914, 27057, 63231, 56297, 98212,
    7112, 49595, 90096, 41061, 63395, 72895, 85929, 63528, 102241, 64021, 36178, 73415, 2772,
    15876, 57209, 41542, 66530, 40896, 184867, 105590, 49972, 186174, 93043, 106046, 82119, 92479,
    49850, 81292, 40715, 82373, 131648, 41687, 119439, 63916, 36427, 9041, 91736, 145393, 41735,
    53476, 135704, 150738, 145051, 111833, 110819, 67092, 1945, 23063, 24651, 98719, 159529,
    136176, 35557, 131277, 137349, 48019, 171213, 8846, 87741, 64317, 115734, 159660, 57263, 2944,
    20445, 73630, 57439, 154719, 47679, 98963, 62172, 159469, 47037, 115769, 18164, 47083, 23830,
    57112, 66373, 47464, 8524, 68973, 63596, 96093, 155669, 166656, 82470, 131621, 67480, 15497,
    51530, 95868, 87777, 9658, 142095, 92267, 48118, 95383, 197170, 71098, 96410, 196862, 82696,
    149653, 208500, 60210, 69620, 169231, 66646, 208519, 91785, 202489, 21090, 57699, 175798,
    64568, 106213, 82901, 126292, 177502, 126331, 186635, 174021, 106467, 64922, 203084, 95952,
    122392, 114944, 93499, 208531, 183565, 159954, 208557, 112487, 184010, 208568, 203787, 203983,
    156576, 107310, 151982, 95085, 115376, 171371, 207522, 11642, 21296, 107392, 208589, 168689,
    167355, 92000, 202455, 94297, 155320, 154095, 208596, 200556, 208620, 175221, 133522, 188594,
    159208, 200194, 44890, 84172, 18605, 52275, 187928, 113191, 104359, 45054, 85749, 75773,
    100747, 75810, 187953, 171412, 173197, 110444, 170983, 207564, 84329, 114513, 167508, 38221,
    152478, 52705, 196604, 113406, 195641, 75990, 173309, 202682, 68310, 202689, 139767, 195020,
    207583, 38304, 120611, 111085, 208626, 160882, 148921, 192388, 180884, 208654, 108218, 113549,
    84564, 108246, 120666, 202918, 133872, 175739, 185806, 168202, 31215, 207362, 183674, 174778,
    183711, 12907, 207380, 199560, 13118, 208659, 114667, 84824, 147747, 173957, 191721, 171580,
    208685, 178101, 184389, 208700, 29607, 104550, 38654, 201938, 108795]
private theorem eq40 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (2, -1, 1) (0, 1, 1) c40 =
  m40 := by decide +kernel
private noncomputable def c41 : List Nat := [5502]
private theorem eq41 : m40 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (4, -1, 3) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [5502]
private theorem eq42 : m40 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (4, -3, 1) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [5502]
private theorem eq43 : m40 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (4, -1, 1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [5502]
private theorem eq44 : m40 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (4, -3, 3) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R03.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 19 dirs17 dirs19 (1,2,4) (2,1,1) (0,1,1) R03.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq1
    sp1
private theorem done4 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,-1,-1) (0,1,1) R03.union m3 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,-3,-3) (0,1,1) R03.union m3 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,-1,-3) (0,1,1) R03.union m3 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,-3,-1) (0,1,1) R03.union m3 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done3 : Certified 17 19 dirs17 dirs19 (1,2,4) (4,-1,-1) (0,1,1) R03.union m2 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,-5,-5) (0,1,1) R03.union m8 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,-7,-7) (0,1,1) R03.union m8 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,-5,-7) (0,1,1) R03.union m8 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,-7,-5) (0,1,1) R03.union m8 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done8 : Certified 17 19 dirs17 dirs19 (1,2,4) (4,-3,-3) (0,1,1) R03.union m2 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done14 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,-1,-5) (0,1,1) R03.union m13 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,-3,-7) (0,1,1) R03.union m13 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,-1,-7) (0,1,1) R03.union m13 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,-3,-5) (0,1,1) R03.union m13 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq17
    sp17
private theorem done13 : Certified 17 19 dirs17 dirs19 (1,2,4) (4,-1,-3) (0,1,1) R03.union m2 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done18 : Certified 17 19 dirs17 dirs19 (1,2,4) (4,-3,-1) (0,1,1) R03.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done2 : Certified 17 19 dirs17 dirs19 (1,2,4) (2,-1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done18
private theorem done21 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,7,-1) (0,1,1) R03.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,5,-3) (0,1,1) R03.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,7,-3) (0,1,1) R03.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,5,-1) (0,1,1) R03.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done20 : Certified 17 19 dirs17 dirs19 (1,2,4) (4,3,-1) (0,1,1) R03.union m19 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,3,-5) (0,1,1) R03.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,1,-7) (0,1,1) R03.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,3,-7) (0,1,1) R03.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,1,-5) (0,1,1) R03.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done25 : Certified 17 19 dirs17 dirs19 (1,2,4) (4,1,-3) (0,1,1) R03.union m19 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,7,-5) (0,1,1) R03.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,5,-7) (0,1,1) R03.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,7,-7) (0,1,1) R03.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,5,-5) (0,1,1) R03.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 19 dirs17 dirs19 (1,2,4) (4,3,-3) (0,1,1) R03.union m19 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,3,-1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,1,-3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,3,-3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 19 dirs17 dirs19 (1,2,4) (8,1,-1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 19 dirs17 dirs19 (1,2,4) (4,1,-1) (0,1,1) R03.union m19 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 17 19 dirs17 dirs19 (1,2,4) (2,1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 17 19 dirs17 dirs19 (1,2,4) (4,-1,3) (0,1,1) R03.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (1,2,4) (4,-3,1) (0,1,1) R03.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 19 dirs17 dirs19 (1,2,4) (4,-1,1) (0,1,1) R03.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 19 dirs17 dirs19 (1,2,4) (4,-3,3) (0,1,1) R03.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 19 dirs17 dirs19 (1,2,4) (2,-1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,0,0) (0,1,1) R03.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done19
    done40

theorem complete : Certified 17 19 dirs17 dirs19 (1,2,4) (1,0,0) (0,1,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo1.R03.PosX

/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R08Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R08.NegX
/-- Packed bitset 0 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask0 : Nat := sunMask% [
  "551119fc74c5ef9f89ffffff6f1f00ffffff4f50f873333f4ff20affffff40f001f210014a91005ff119f2",
  "37227f3b3g13/421000ffffff111f1ff47fdf8f1f1f04ff1ff13f5f009f9f0f5f1f777f7f8f1f1fffffff1",
  "0ff1ff65f5f0a9f1ff23fffff5f1f3f3f3f001f5f22ffbf221f1fffffff33fb3ff5f4cf0fff1f22f2af2ff",
  "f0f40ff0f0ff01f51f11f0ff04fffffff00f00ffaf80f32f00f02f00f72f62f7ff33f0ff0cf60f42f02f03",
  "g128/b999df674c43f1f1926f20f33f000aa9f8f6f9000ffffff3f9f13g13/21f01339911221009f214043",
  "f333b6a10416654c4aa9ff8g126/151111f474c50f3f0915ff1f3f100104df4fff1241f5111f0f1013ffff",
  "ff04f001f7131f0e9f0546544d5454453f73330f1041f4f541065821g126/3f333bff76f6afbfba2ff2bff",
  "fffff3fff3f2f32327f333f2fb632ffffff2ff233ff7f332fb2fa2f323aff76323f33b32f327b2f76722f3",
  "23fffffff1bff1bfdfddd9fff3939f31fffffff1dffff3ffb3b5dfdff1ff11bffffff19f11bfbf13d1bf1f",
  "91bf19959f519fff77f3ff1db39f5f99ff9f9ffffff111f31f57fe40f1f2c4ff62f211cf000df2f1f55311",
  "355bf8f1423ffffff00f42ff214312394249315395f15203f37f34454652f54220a1420ffffff373737ff7",
  "7e63f3f3b26f32f27f32f26bf2f2f333237337f2f3362ffffff66f767f67323aebbea2f732effbfaefffff",
  "f2633f33777223ebf22ffffff111111f676f49fff8830f20f311400b89f8f1f100011311f3f10f2g13/210",
  "f536b0f0121029ffffff3f3333d454453154809a9c88ffffff51f131f4f4d44fff1f40ff1f61f0f040ff1f",
  "eff23251ff1f5fff56ffffff48f0f1f2f01173f333f2f23af8fc987ff33f48f45161fc504ff41fffffff77",
  "7777f4f4c44f5f4c64f6ffffffff44df4fffdccc55d55fcfdccefffffffcfcf5f65445dfdddd46544f5454",
  "457f77f7445545f45444465464fffffff1119fffffff0f1f0f55f75fa9988f809f1f0f101f115f1f1f11ff",
  "fffffff0f00ff2f00fffffff17111ff0142fff333f00104f2854ff0a180fffffff3b33fffd74cf0f7f0f08",
  "f30f29380f18bfff0f3f2f39311f0f300fffffff08f00fff300ffab08f4af08f5d349fffffff88bcff28f4",
  "0f0a3f0g14/474c5ff9f8818f20f31100055df5f2f1f0199999g13/00f005f2100123d0f00610085014f43",
  "ff3338016f3ffffff131111ffffff33373fffffff2f3f2a88fe8ff11000f09fff0f1001f1911f4f1002fff",
  "fff00f001f212f1c6d4468a9888d014f03f33b3401241225600021000ffffff311319f474cc2f1f08fffff",
  "f2333aa309f0fefdccc35111f2f500bffffff30f989f2500f22908a66d64c701508fff77f28126922f40f2",
  "21308ffffffddfdddf574c44f5f5c4ff66fedfccc44ff4f5f54445755df4f5446ffffff44f445f7545546d",
  "44446544f767666ffffff445445ecdfccdedcdcffffff37b33bf5f5e40f9f2801f72f219120019faf0f912",
  "415913f0f9132ffffff01f525f7f767ffffff07912f519d303fbb3f0591f1ffd5200391f0ffffff995191f",
  "c74cc0f5f088cf32f29584888df8f0f7f50ffffff1f5113ffffff0cf001ffffff2af6f2fb733b5e5d403f7",
  "3f38850f1285f100e502fffffff579f11f7ffd54f9f1842ff1ff39f1046dfff4fdf10f39f1f4f9f12fffff",
  "ff3ff1fff9f11429f10539f19529f107fbf3b429f51eadf12629f1fffffff311111fc74d44f1f1a00f21f2",
  "91018a89f9f0ff01033337f1f12f2ffffff00f01ff210318ab9da0310185f14f0bfbbbb801851e4545f133",
  "119ffffffff911dff75f54fff8c3ff62f2ff0241fff0f0f1f051f151fff1226ffffff0ff005ffffff0fbf2",
  "40f300eff14043f33378f9ccdefdf8f0f1004ffffff1f3191fff4c40f3f880ff2ff2fb0082fbf2f2f32221",
  "f311f0f3842ffffff0ff011ff30011fb1f1afba885f34003f33330f3041ffffff8fb8c8ffffff139591f6f",
  "fc48f9f08fff60fa79400029f0f0f94019b9d9fff940fffffff02f401f2940f02962022f5fff2f6223fb73",
  "316944926d401229440g126/373373fcfffc0f9f2f8cfaaf351220049f2g13/0f1023g13/6302106d02026",
  "322af414207ff7ff2632672f5428465465ffffff"]

/-- Packed bitset 1 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask1 : Nat := sunMask% [
  "511111f474c5cf9f89ffffff6f1f00ffffff4f10f073333f4ff002ffffff40f001f210014290005ff11972",
  "36227f3333g12/421000ffffff111f1ff47fdf0f1f1f00ff1ff11f1f009f1f0f1f1f777f7f0f1f1fffffff",
  "00ff1ff65f5f029f1ff23fffff1f1f3f3f3f001f5f22ff3f021f1fffffff33f33ff4f4cf0fff0f22f22f2f",
  "ff0f00ff0f0ff01f11f11f0ff00fffffff00f00ff2f00f02f00f02f00f72f62f3ff33f0ff04f20f40f02f0",
  "1g128/b9999f674c43f1f1922f20f23f000aa9f8f2f1000ffffff3f1f13g13/21f01339111221009f21400",
  "3f3333221041665444aa9ff8g126/151111f474c50f1f0915ff1f2f1001049f0fff1001f5111f0f1013fff",
  "fff04f001f7111f069f0146544d5454453f33330f1041f4f401061001g126/3f3333ff76f6afbfba2ff23f",
  "ffffff2fff3f2f32323f333f2f3232ffffff2ff233ff3f332fb2f22f323aff36323f33332f32732f76322f",
  "323fffffff19ff19fdfddd1fff1919f31fffffff19ffff3ff33b5df5ff1ff11bffffff19f119fbf1191bf1",
  "f91bf11959f5197ff77f1ff15939f5f99ff9f9ffffff111f31f47fe40f1f280ff62f2114f0009f2f1f1531",
  "11153f0f1423ffffff00f42ff214310294201315395f14203f37f34454652f5420021420ffffff373333ff",
  "77e63f3f3b26f32f27f32f26bf2f2f333237333f2f3322ffffff66f767f63323aebbaa2f332afebfaaffff",
  "ff2633f3267722263f22ffffff111111f474f49fff8810f20f311000989f8f1f100011111f1f10f2g13/21",
  "0f11290f0121009ffffff3f33335454453054009a9888ffffff51f111f4f4d44fff1f40ff1f61f0f040ff1",
  "f6ff23251ff1f4fff56ffffff40f0f1f2f01173f333f2f23af8fc987ff33f40f05160f4104ff01fffffff7",
  "77777f474c44f5f4c44f6ffffffff44df4fffdccc55555fcfdccefffffff4f4f5f65445dfdddd46544f545",
  "4457f77f7445445f45444465444fffffff1111fffffff0f1f0f55f75fa9988f009f1f0f101f111f1f1f11f",
  "ffffffff0f00ff2f00fffffff13111ff0140fff333f00104f2054ff02100fffffff3b33fffc74cf0f3f0f0",
  "8f20f29300f08bfff0f3f0f19311f0f300fffffff08f00fff300ffab00f0af00f58341fffffff88b8ff28f",
  "40f0a3f0g14/474c5ff9f8800f20f21100055df5f0f1f0199999g13/00f001f210010290f00210085014f0",
  "3ff3330010f1ffffff131111ffffff33333fffffff2f3f2a88fa8ff11000f09fff0f1001f1111f0f1002ff",
  "ffff00f001f210f146d4448a98885014f03f3333001041205400021000ffffff311119f474cc2f1f08ffff",
  "ff23322a209f0fefdccc31111f2f100bffffff20f009f2100f22900866544c7014087f777f20104920f40f",
  "221008ffffffddfdddf474c44f5f4c4ff64feddccc44df4f4f544455555f4f5446ffffff44f445f6545546",
  "d44446544f767666ffffff445445ecdfcccedcdcffffff33b333f5f5e40f9f2801f32f219120019f2f0f91",
  "2011913f0f9132ffffff01f121f7f767ffffff03912f5195303fb33f0191f1ffd5200391f0ffffff195111",
  "fc74c40f5f0808f20f29500088df8f0f5f10ffffff1f5113ffffff08f001ffffff2af2f2fb733b5854003f",
  "73f30850f1285f100a500fffffff539f11f7ffd54f9f1842ff1ff39f1046dfff4f9f10f39f1f4f9f12ffff",
  "fff2ff1fff9f11429f10539f19529f107fbf33429f5162df10429f1fffffff111111f474d40f1f1800f21f",
  "211010889f9f0ff01033333f0f10f2ffffff00f01ff210118a98980210185f14f0bfbbbb00105164545f13",
  "1111ffffffff1115ff75d50fff0c2ff22f2ff0040fff0f0f1f051f111fff1006ffffff0ff005ffffff0f9f",
  "040f100cff14043f33378f98cdafdf8f0f1004ffffff1f3111fff4c40f3f080ff2ff2f30002fbf2f2f3222",
  "1f311f0f3002ffffff0ff011ff30011fb1f18fb8885f34003f33330f3041ffffff8fb888ffffff139511f6",
  "ffc40f9f08fff60f239400029f0f0f94019b9d9fff940fffffff02f401f2940f02940002f4fff2b6223fb7",
  "3302944122d401029400g126/373333fcffec0f1f2f8cfaaf251020049f2g13/0f1023g13/610210690202",
  "6322af414207ff7ff2632632f5420465465ffffff"]

/-- Packed bitset 2 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask2 : Nat := sunMask% [
  "ff99g12/dg21/d9g12/bffffffffbffbfff9f9fff9b9g15/bfbg157/cfffffafffffafffffefffffaffdff",
  "ffffffcg11/9g14/dff9g26/dg152/effeefffffefefffffeffeg62/eefeg134/bfbfbfffffffefffefbdf",
  "f9fbfbfcfedffdffffadffdb99fefffbfffffffadfa9fffbfdfffff9ffffeeg10/bbffffffffdfddg373/9",
  "dffbfffffffefffefcffeefaffff9ddffbffffff9fffdbfffffag10/eag10/caf9ffff9g11/bffffffeffc",
  "fbg12/bfbg15/effbefafffffafbfffaffbfbbfbbffefffebg20/bbefffffeg37/dfdg23/dffdg13/dffdg",
  "20/edffffeg49/9bg11/dfefff9g13/effafbffff9g16/ef9ffff9g10/efbfffffffffbg38/cfffefedg10",
  "/efffffffdfdfffffffcfdg16/edfcfffdfdffedfcg20/cdg16/9fddfffffffcfdfffffffffafdfcf99bfd",
  "fafdfdfbfdfdfffdg16/bffcfffffff9ffddfffffffffbfffffffffb9ddg30/cfcfff8fffff8fdfbfffeff",
  "fffffb99fcfffafffffffcffa8fffbf8fffb9fffffccg303/bfffffbg10/dddffffdfffffffffbffbf9fff",
  "fffff99ffffdffdg18/bg137/bfbfbg13/afffafffdfff9fbfffefdfffffdfbg17/eg15/dfeg24/bg12/9f",
  "dddg13/affbefffffff8dffdfafffdfffffffdg12/cfecffffffffefefffbg22/bfdfdg13/dfbf9g13/eg2",
  "2/bfb9f9fcfdffbfffffffbffffffbf9g31/efffdbg14/bbbfffffffefffdffffbbfffff9dffbfbfeffedd",
  "ffbg18/edg10/9dfffbcf9fffffffffbfbffffffeffcdg255/9dffffffffdfdffffffeafafbfaf8fff9faf",
  "ffdfff9f9g13/9fff9fffffffff9fafbg23/affeg136/bbffffffffcfdfef9dfbafbfbfab8fbg19/bbg19/",
  "efbbfbebfebg18/efdg15/"]

/-- Packed bitset 3 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask3 : Nat := sunMask% [
  "ffdg13/dg35/bg11/bfffffbfffdg177/efffffafffffefffffeg17/cg11/9g14/dff9g413/efffffbdff9",
  "fffffffefffdffffffffdff9fffffbfffffffadffbg17/eg20/dffdg373/9g17/cfffefeffffddg15/bfff",
  "ffag11/ag11/ef9g41/bg17/efffefeg23/eg27/efffffeg37/dfdg120/dg12/dfefff9g23/dg16/eg68/c",
  "fffffedg10/eg17/dfdg23/dffffedg22/cg40/efdfcfb9ffdfffffffffdfdg20/bg10/bffddg20/9fdg30",
  "/cfcfff8fffff8g16/d9fcfffafffffffcffeafffffaffffdfffffcg321/ddg29/dg165/bg45/bg35/eg37",
  "/9fddg14/bg11/ddg16/dg12/dg58/dg17/eg24/bff9fcg12/bffffffffbg35/dg29/dfffffbfffff9dg33",
  "/eg11/dfffffcg23/cg256/ddffffffffdffffffffeafefffef8g13/dfdg17/bg13/bg26/eg146/efffefb",
  "fffafffffafag42/eg46/"]

/-- Packed bitset 4 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask4 : Nat := sunMask% [
  "ffdg13/dg35/bffffffffbffbfffffbfffdg19/bg220/dg185/eeg80/efeg136/bfbg17/9g11/dffffffff",
  "dbd9fffffbffffffffdfb9fffbg13/eg10/bbffffffffdfddg374/dffbg11/effffeeg22/dbfffffag10/e",
  "ag10/ceg28/cg16/bg18/befffffffffbg11/bbg28/bbefffffeg80/dg23/eg55/9bg11/dfffff9g23/dg1",
  "6/efdg27/bg76/dg16/effffffdffffedg22/cg17/9fddg26/9ffdfffffffffdfdfffdg16/bffeg11/dfff",
  "ffffffbg43/cfffffefffffffffbg11/bb9fffffag10/a8fffbfafffb9ffffffcg309/bg10/dfdffffdg12",
  "/bg10/99g166/bfbg17/afffffffffbg13/bg35/eg40/ddg17/effffffffdffdg26/cfeeffffffffefeg28",
  "/dfdg15/bf9g38/b9f9fffdg17/bfbg35/dg15/bbbg11/dffffbbfffffffffbfbfffffffffbg18/edg10/9",
  "fffffffdfffffffffbg11/cg256/9dg17/eag11/bfffffffff9f9g58/eg136/bbg12/effffbafffffffffb",
  "g87/"]

/-- Packed bitset 5 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask5 : Nat := sunMask% [
  "ff9dg48/bffffffffbffbfff9fbfff9fbg15/bfbg157/efffffag41/9g14/dff9g413/efffffbfff9fbfbf",
  "dfefffdffffffffdbf9fffffbfffffffadffbfffbfdfffffbfffffeg11/bffffffffdffdg373/9dffbffff",
  "fffefffefcfffefbfffffdg15/bfffffag11/ag11/afdg41/bfbg15/efffffbg17/bfbfffeg71/dfdg23/d",
  "g19/dg20/eg55/dbg11/dfffffbg23/dg16/eg17/eg50/cfffffeg11/eg17/cfdg16/edfdfffdffffedg22",
  "/cdg16/dfddg19/bfdfdfb9ffdfffffffbfdfdg23/cfffffffbffddg53/cfcfff8fffff9fdfbg11/bd9fcf",
  "ffafffffffcffeafffbf8fffbdfffffcg304/bfffffbg10/ddg29/9fffffdg159/bfbfbg13/efffeffffff",
  "fbfbg13/bg17/eg17/eg37/bg17/bg101/dfbf9g38/b9f9fcfdg17/bf9g35/dg15/bfbg11/dfffffbfffff",
  "bfffbfbfffffffffbg18/eg11/dfffffcg23/cdg255/9dffffffffdfdfffffffbfffffff9fffbfffffffff",
  "9f9g13/9g15/bfbg163/bfffffffffefffefbfffafffbfbfeg21/bg20/effbg43/"]

/-- Packed bitset 6 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask6 : Nat := sunMask% [
  "fffdg12/dg35/bg11/bfffffbfffffdg175/cfffffag11/efffffaffdffffffffcg11/bg14/dg185/eeg16",
  "/eg63/eg136/bfffbfffffffefffefbdff9fffffffefffdffffafffdfd9fffffbfffffffadfa9g17/eg20/",
  "dfddg373/bdffbg13/effeeg11/bffffffdfffdbfffffag10/eag10/ceg25/effcfbg12/bg17/effbeffff",
  "fffag14/bffefffeg23/efffffeg80/dg23/efffffeg49/9bg11/dfefff9g13/effafbffffdg16/ef9ffff",
  "bg12/bg48/cfffffedg10/eg17/dfdg16/effffffdffffedg22/cg28/cg17/9bffffafffffffdfffffdg16",
  "/bffeg31/b9fdg30/cfcfffeg13/effffffff99fcfffafffffffeffb8fffffaffff9g327/dddg17/bg10/d",
  "9g164/bfffbg13/efffefffffff9g13/dfbg33/dfeg24/bg12/dffdg26/dg17/dg71/dfffbg13/eg22/bfb",
  "ff9fcffffbfffffffbffffffffbg31/efffdbg15/bg12/dffffbbg16/efdg21/edg10/9dffffffdg21/cg2",
  "56/ddffffffffdffffffffeafffffff8fff9fbfffffffdfdg13/bfff9fffffffffdg27/effeg137/bfffff",
  "fffefffefffffafffffffeg48/effeg19/eg17/"]

/-- Packed bitset 7 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask7 : Nat := sunMask% [
  "g16/8g26/b7f3fffff1efffffffaff2ffffffffadf0fffff9fffff36ff7f3g14/a7ff6g28/bffffffffbbf",
  "bg11/7fff9fbg11/7ffffffffb9ffffbbfffffff3fffbfbffb9f7ffffffffbbf3g263/1ffff20g11/ag17/",
  "17g19/bff1ffff98ffaff06fff73ffbff5ffefcdefafffeg142/3ffdff1ffffffffddf4ffffffffd111fff",
  "999ffffffffcf10ffffffffebf0fffdccffdff5ffff33fff9f6ffdfddffe7f6g383/2fffff2g11/3ffffff",
  "ffbf7bffffd2ffffffff9f42g10/42ffbffbfffffaffff7fffdff7ffffefffff76g28/32fffffffffbf2ff",
  "fffffff337fff3366g19/ebfeffffbaefffffeffffffff3ffffffffefebff6g22/dffdff5g21/7fffff5ff",
  "7g41/7fd5f5g41/bffffffffbffbffffffffbfffffffff6fffffffaf3f7fffffffbf7bffafbbefaffbefff",
  "ffffbfffffffffeffffbg26/dg14/7ffffffffddfdfffdfdffffffffcg12/dfdffedfffffff57ff7ff7fd5",
  "f5ffcdfdffeg26/3g14/9ff3ffffffffbdf3fff11fffffffffdff3g15/99bff9ffffff333ff91fefffffff",
  "ffbbag23/4ffffb2g23/1ffff10ffffffff8f00ffffffffef48ffef88ffdffdffffffffbfffffcfcdffbff",
  "2g23/cefdff7ffffffffddf5ffffffffddddg14/cf457ffffffffd4fffefdfefcfff6fff777fd5g11/7777",
  "g22/2efdffdffffffffd9g10/d915fff5546fffffffdf0f7fffffffed44ffefaaefcfffefff3bffd1ffffe",
  "fefefeb33g38/99g10/df5fffff1g11/9fffffffffe94fffedefefafffefff7ffff1ffffefefffa3ffeg22",
  "/7ffffe6ffffffffdff4fffffffffdddfff5f4ffffffffcf657fffffffefd4ffedccfffff6ffffffffd5f4",
  "ffcfffffeg26/2ef9ff2ffffffffb9fafffffffffbfbfffff3ffffffff9fff7g14/dfaff9ff37fffffffd9",
  "g11/bff6g22/1efff32ffffffff9df8g15/5157fffffffcf007fffffffaf6fffbffbfffff57fffffff95ff",
  "ffedfdeff772g39/dg10/b9f9fff9ff7g19/b9ffffb9f9ffffff7ffffffffdfdfffffdffbbfbg24/efff31",
  "ffffffff99f9ffffffffb3f7fff13f6fffffffff01fffffffffbddffff89efffff6ffbbbffffffffdfcfff",
  "bb33g24/efff7g22/3ffffff7f6fffffffff4g17/efefffff6ffffffffdfffffdfffff3ff6g23/efffag41",
  "/0f7fffffffff5fffffafefffff7fff3f7g40/0ffff62g11/0ffffffffb9d9g16/5fffffffffa9eaffffdf",
  "fffff3ffff77fffdfcffedcdffab7eg146/dfaaffffffffd9f2g15/3127g26/baaefdffa7ffffffff3f6ff",
  "fdcfeff77f7ffffff"]

/-- Packed bitset 8 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask8 : Nat := sunMask% [
  "g16/bg35/9ffffffffbffbg29/bg14/bg391/aeg11/ag17/bg50/efefffbg146/bfffff9ffffffffdffcff",
  "ffffffdb99fffff9ffffffffdff9g11/effffccg10/bbffffffffdfddg395/eg11/bg11/bfffffag10/eag",
  "10/ceg28/eg35/befffffffffbg11/bbg28/bfefffffeg27/bg151/bg40/bg99/ddfdfffdfdg21/dffffed",
  "g22/cdfdffeg41/9g12/dfffffdg29/9dg10/bbg42/cfffffeg23/9fffff8g10/88g10/dfffffddg22/ddf",
  "ffffbg278/bbg10/dfdg17/9g10/9dffffdg28/bbg43/efffffffffdfdfffdg22/effeffedfeg56/bffaff",
  "ffffffbbg11/bg37/eg27/bg25/bffffbag11/ag26/efeeffffffffefefffbg32/bg50/b9f9fffdg23/9g6",
  "6/bbfffffffffbfbfffffffffbg18/cdfffffffffbdfffffcg11/bg11/cffffbbbg148/ag41/8g11/dffff",
  "feg11/bg42/8ffffeag11/8fffffffff9f9g16/dg10/9feg27/dcdfffbg150/bafffffffffbg47/bfeg21/",
  "ddg14/"]

/-- Packed bitset 9 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask9 : Nat := sunMask% [
  "g52/dffffffffeffeffffffffeffcfffffdffffff6g19/efff6g28/bg29/bg11/7fffffffff9fffffbg17/",
  "9g11/bg265/1ffff20g11/eg17/5g23/dffff9fffeffc6fff77g14/efffeg142/bg14/dff4ffffffffdb91",
  "g14/dff5ffffffffebfeffffddffdff5fffffffffbf7ffdfddffeffeg389/2g11/3g11/bffffd2ffffffff",
  "df42g10/ceg11/effff7fffdff7g11/6g28/33fffffffffbf3fffffffffbb7g34/bbg15/bg11/bff7g22/d",
  "fffff5g27/dg44/7fddf5g80/ef7f7g13/efbfefefffeg17/eg46/7g11/dg27/dfdfffdfffffff57fffff7",
  "ffdf5fffdg46/dg18/9dfffffffffdg18/9dg10/bfffffbg37/4ffffb2g23/1ffff10ffffffffcf10g11/c",
  "ffffbbffdffdg14/cfddfffff2g23/ceffff7g20/ddddg14/cf457ffffffffdffffefdfefcfff6fff777g4",
  "0/7fffffdfffffffff9g11/bb5ffff55g10/0g11/cdffffag11/3ffff9ffffffeffffb37g38/d9g10/dfdf",
  "ffff1g11/9fffffffffe9ffffefffffeg12/9g10/ebg30/e6g11/6fffffffffdddfffdf4ffffffffcf657f",
  "ffffffefdcfffdfdg14/ddf5ffffffffeg32/6g38/dfff7g16/effdff77fffffffdg15/6g23/efff3g28/d",
  "9g11/1f7g23/7ffffffffdfffffdffefff7g40/dg11/9f9fff9g23/9fffff9f9g15/dfdg36/efff31fffff",
  "fffd9f9fffffffffbf7fffd7g11/01fffffffffbddffff8defffff6ffbbfffffffffdfcffffb33g28/7g29",
  "/7g11/5g49/7g23/eg45/0f7fffffffffdfffffafefffffffff3f7g40/0fffff2g11/0fffffffff9f9g26/",
  "ebg19/7fffdffffedfdffebfeg159/bf2g15/b13g27/bfaeffffe7g10/7fffdcfefff7f7ffffff"]

/-- Packed bitset 10 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask10 : Nat := sunMask% [
  "g16/bg29/7fffff3ffffffffaff2ffffffffedfag11/7fffff7g14/bg386/3ffffa6g11/ag17/3g23/3fff",
  "fbafffffeffff7g15/bg146/3fffff5ffffffffdg11/db11g14/dff1g11/2ffffccffdff5fffffffffbfff",
  "fdfddfffffeg383/2fffff6g11/3g10/7ffffffag10/42g10/42g11/affff7g11/effffff6g28/37ffffff",
  "fffbf7fffffffffb37g34/bg16/bffffffffeffbg59/dg44/7ffdg52/bg29/af3g11/7bffafbg15/bg14/b",
  "g51/dfdfffdfdg21/dfffffdfffffff5ffffff7ffdfffffdfdg44/9ffbg26/dg18/9dfffbffffffbfffff9",
  "g11/bfag23/4fffff6g23/1fffff0g10/00g10/6affef88ffdffdffffffffbfffffdfddffbff3g143/3g28",
  "/37ffffff7fffffffffbg11/77ffffbbg10/3g17/33g38/bbg10/df5g17/9fffffffffe9ffffedefefffff",
  "ffff7ffff9g10/abg31/6g11/6fffffffffdfdfffdf4ffffffffcff57fffffffeff6ffedfefffff6ffffff",
  "fffdg10/eg26/2effff6ffffffffbbfbg26/bfff7g16/afffff7fffffffffbg11/bg62/7g11/7g41/eg55/",
  "b9f9fffdg23/9g23/dg10/bbfbg24/efffbg10/bg11/bg18/0g10/bdfffff8fefffffffffbg11/cffffb3g",
  "149/ag41/0f7fffffffff5fffffag11/3f7g40/0ffffe6g11/0fffffffff9d9g26/ebeag26/edcdffab7eg",
  "158/dbf2g17/37g26/bbaeffffag15/ddfefff7ffffffff"]

/-- Packed bitset 11 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask11 : Nat := sunMask% [
  "g16/bg29/7fffff1ffffffffbff3g11/dfffff9g11/bg14/bg60/dg13/7fffffffffdg301/1ffffe4g11/a",
  "g17/1g23/dfffffbg10/73ffffffffefcdffag146/bg14/dff4ffffffffdbb1g14/cff4ffffffffeffefff",
  "ffcg10/33ffffffffdfddffeff7g389/2g11/3ffffffffbffbffffdaffffffff9f42g10/ceg16/7g17/77g",
  "28/33fffffffffbf3fffffffffbb7ffff37g29/bg53/dg33/dg44/7g46/bg20/bg17/efff7g13/affbeg23",
  "/eg31/dg14/7g26/cg17/edg14/7fffffffcdfdffeg26/7g14/9ff7fffffffffdf7fffd5fffffffffdg18/",
  "9g11/b77g41/4fffff6g23/1ffff30g10/10ffffffffefdcfffff9g20/cfddffbff3g143/6eg14/bg11/bb",
  "7ffff76g10/2fffffffffefeeffeffeg10/3fffffffffefffefeb77g38/9bg10/dfdfffff9g11/9g10/9g3",
  "4/bbg25/7g14/dffcfffffffffdfdfffdg10/cff57fffffffeffcfffdfdg59/6g42/7g16/eg53/3ffff72f",
  "fffffff9ffcg15/d55ffffffffcfc27fffffffefefffbffbg20/efffefff73g50/bbf9fffdg23/9g31/dg3",
  "0/efffb9fffffffffbfbfffffffffbffffffbg11/89fffffffffbddfffffbeffffffffbbbg10/cffffbbbg",
  "190/0g11/dfffffffefffffffff3f7g40/0fffff2g11/0fffffffff9f9g27/bg18/77fffffffffdddfffb7",
  "g160/bg18/17g27/bfaeg20/dcfffff7ffffffff"]

/-- Packed bitset 12 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask12 : Nat := sunMask% [
  "ff59bg11/eg35/2ffffffffbf82fff1927ff9b2g11/6fff3f3g146/bff3g11/5ffeg14/0ffffffffbf7bg1",
  "4/af50fffff2ffff52ffaff8g20/bf77g154/a6fffffffffbfag17/3g15/3f3fffbf3ffafaaffef66fff37",
  "fffb737ffe76g136/7f1g11/5fffff1g11/4ffffffffd3f1fff7f1ffffffffdff0fff3f5fffff2fffffcff",
  "dff5fffff3fffbf7ffdff5g254/bff1g11/7ffbfb9ffffffffdg20/9g10/75fffff7ffff3fffbfb9ffdf75",
  "g10/bfff9g17/dff3g11/6ffff66g11/3g10/5bfffffag10/42ffefc7ffff42ffffdfffff56ffff7fffff5",
  "7ffff4g16/7777g15/36fffffffffbf6fffffffff337g27/bbeffffbeg15/33f7fff776g14/df5g41/5fff",
  "7ffeg13/eg24/7ff7ff5f7fff7ff7g15/3b7g13/affbg20/bffbg14/af3f7fffffffff3bffafbbffefffff",
  "ff7fffbg24/7777ffffffff5ffffefeg21/ddf5fffdfcefffffffffeg10/dffffedefffff64fff77f7ff5f",
  "7ffc5656g13/bf59g26/9ff1fffffffffdf5fff7g10/8f1fffefacfffffffff99dffef4ffff333fff11g34",
  "/7f4fffff2fffffffffbg11/3f1fff7f0g10/00fff3f0fffb1fffff88ffff4dfffffffffbg262/9dg28/bb",
  "g10/d5fffffdg10/9ffffff7fffff9fffffdg17/1g22/dffdg11/5fffff6ffffffffdff4fffffffffdfdff",
  "fdf4g15/5f57feff6ffedfeffeff6fffffffff5f77g22/bg11/6fffff2fffffffffbfbfffffffffbg20/7f",
  "fff67ffffffffbfafffff7fffffffffbff7g19/bffb7ffffffff7f7ffffb2g11/ag15/7f37fffffffefe67",
  "fffffffefefffbfbbfffff7fffffffff7ff7ff7f76g14/df1g11/dg26/b9f1fffdg17/bf1fffffffffdfdf",
  "ffffffffbg10/bg18/5117ffffffff5f5ffffbbfffffffffbfbfffffffff337g16/01fff50f7ffb9ffffd8",
  "befff4fffffbffff99fffff45g154/6g41/4g11/5fffffefffff5fffff7fffff5g22/d5g10/df4ffff62g1",
  "1/2fffffffff9d9g16/5ffff940fff9faffafffffef66ffff7fffff57ffed45g135/73f7g13/efbaffffff",
  "ffdbfag15/5f37g19/ed1affffffffdf5g10/3377ff7f7g13/"]

/-- Packed bitset 13 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask13 : Nat := sunMask% [
  "ffdbg48/bffffffffbffbfff9bbfff9bg16/bfbg406/eeg80/efeg138/bg17/9g20/dbf9fffffbffffffff",
  "dffbfffbfdfffffafffffdg11/bffffffffdg260/dg14/bff9g29/bg22/bg27/dg20/bg11/efffffeg29/a",
  "g11/ag11/ag87/bbg29/bg46/dg43/dg20/eg55/bbg17/bg23/bg16/bg99/ddfdg27/dffffedg22/cdg46/",
  "bg37/aeg65/cfffffafffffffffbg11/bf9fffffag10/aafffbf8fffbffffffedg308/bbg10/ddg16/dg12",
  "/9fffffdg40/dffdg11/dg14/dffdfffffffffdfdg21/dfdffeffeffedg71/bg11/bg199/9g38/b9f9g21/",
  "bf9g21/bg29/dg11/dg17/bg11/bbg17/efffffaffffbbffffdeg23/eg155/eg41/eg17/eg40/dg11/dfdf",
  "ffffbg11/bfffffffff9f9g21/9f9fffffbg166/bg18/afffffffffbg19/bg20/efbbg43/"]

/-- Packed bitset 14 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask14 : Nat := sunMask% [
  "ff5fbg11/eg35/3ffffffffbff2fff5fefffdg13/7fff7f7g406/a6g11/ag17/3g23/3ffffbaffeff6ffff",
  "7fffffffffef6g136/7f5g11/7fffff5g21/3f1fffffbffffffffdff1fff3fdfffff2fffffcffdff5fffff",
  "ffffbffffdff5g254/bff1g11/7ffbfbdffffffffdg43/7fffbfbbffdff5g14/dg20/3g11/6fffff6g11/3",
  "g10/7ffffffag10/eaffffefffff62g11/effff7g11/6g16/7g18/3g10/bg11/33g35/bg16/3ff7fff7f6g",
  "14/df7g45/7g44/7ff5fffff7ff7g15/3bg14/bg23/bffbg14/af3g15/afbbg14/bg24/7f7fffffffff5ff",
  "ffffeg22/df5fffffeg10/eg10/dfffffdeffffff4ffffff7ff5fffff7657g15/7bg26/bff3g11/7fff7g1",
  "0/ef3fffefaefffffffffbbfffeffffff337fff3g37/4fffff6g23/1fffff2g10/20g10/7fffffa8fffffd",
  "g273/dg28/bbg28/9ffffff7fffff9fffffdg17/1g22/dffdg11/dfffff6g11/6fffffffffdfdfffff6g15",
  "/5fdffeff6ffedfefffff6fffffffff5ff7g34/6g17/bg30/7g16/afffff7g155/9g38/b9f9g23/dg51/53",
  "g10/5ffffffbg10/bg11/3g18/2ffffdaffffbfffffdag11/bg11/6g155/eg41/6g11/7fffffeg11/7g28/",
  "d7g10/df4fffff6g11/2fffffffff9f9g16/7ffff9ecfff9faffag23/ed65g135/73g17/bfffffffffdbg1",
  "7/7f37g44/3ff7ffff7g13/"]

/-- Packed bitset 15 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask15 : Nat := sunMask% [
  "ff5bbg11/eg35/3ffffffffbfeafff1b6fff9g13/efff3f3g407/7g29/3g17/7fffffbffbffbffff77g16/",
  "7g138/dg11/5fffff5g21/3f1fff7f3ffffffffdff3fffbf5fffff2fffffdffdff5fffffffffbffffdg260",
  "/5g11/7ffbffdffffffffdg38/7ffff3fffbfffffff77g14/dg20/3g11/6fffff6g22/7ffffffag10/eaff",
  "efe7ffff62g10/76g16/6g16/7ff7g26/bg11/33g52/33g22/dfdg45/7g41/7fffff5g24/bb7g13/ag23/b",
  "ffbg14/afbg15/affbg14/bg24/7f77ffffffff5ffffffeg22/df5ffffffefffffffffeg10/dfffffdefff",
  "ff65fffffffffdfffff76f6g15/7bg26/bff3g11/7fff7g10/afbfffefaeg16/6ffff7f3fff73g34/7f4ff",
  "fff6fffffffffbg11/3f1fffff2g10/22fffffffffbffffffe9ffff6dfffffffffbg262/9dg28/bbg11/5g",
  "16/9ffffff7fffff9fffffdg17/1g22/dffdg11/dfffff7g11/6fffffffffdfdfffff6g15/5f57feffeffe",
  "dfffffff6fffffffff5g37/6g48/7ffff67g10/bg159/df1g11/dg26/b9f1g21/bf5g21/bg29/5ff7fffff",
  "fff5g17/bg11/3bg17/effff7af7ffbbffffdefffffeg10/9bfffffeg256/d7g10/df5fffff7g11/3fffff",
  "ffff9f9g16/7ffff975ffffffffbfffffff77g10/7fffff7g254/"]

/-- Packed bitset 16 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask16 : Nat := sunMask% [
  "ffdg49/bffffffffbffbfffffbfffdfbg17/bg406/aeg11/bg17/bg17/bfffffbg26/efeg138/bg17/9g20",
  "/dbf9fffff9ffffffffdff9fffbfffffffafffffcg11/bffffffffdffdg374/dffbg11/effffeeg23/bfff",
  "ffag10/eag10/cag28/cg35/befffffffffbg11/bbg28/bfefffffeg39/dg120/bbg17/bg40/bg99/ddfdf",
  "ffdfcg21/dffffedg22/cdfdg14/bfddg26/9ffdfffffffffdfdg22/befffffffff9ddfffffffffbbg42/c",
  "fffffafffffffffbg11/bf9fffff8g10/88fffffefffbdfffffccg308/bbg10/dg30/9fffffdg40/dffdg1",
  "1/dg14/dffdfffffffffdfdfffdg22/effeffedfeg41/bg17/afffffffffbg11/bg37/eg41/bg16/bag11/",
  "bg17/bffffffffefeeffffffffefefffbg44/9g38/b9f9fffdg17/bfbg21/bg29/d99fffffffffdffffffb",
  "bfffffffffbfbfffffffffbg18/cdffffbffffbdffffdcg11/bg11/cg155/eg41/cg11/dfffffeg40/ddg1",
  "0/dfcffffeag11/bfffffffff9f9g16/dffffbfafff9fag27/dcdg136/bg17/bafffffffffbg19/bg67/"]

/-- Packed bitset 17 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask17 : Nat := sunMask% [
  "ffff9ffdffffffffbg35/bg11/bfffffbfffffdg17/bg14/bffbg25/cfffdfffffffcfffdfcg13/dg13/df",
  "ffffffcfdfdg25/eg18/bfbfffdfcff8fffdfaffaffffffffeaffff8ff8fffbfbffcff9fffffffff8fecff",
  "effefbef8dffaffcg10/bfffffffffbfffffafag130/999ffffcffbfff9faffacfffffffaabfbfeff8g10/",
  "dg16/affafbf9fdfffdfdfffffffbfbbbfffffffeedccffabg129/9fbf9ffffcffafffaffdff9fffffffcc",
  "ffdffffafdfdb99ffff9bffffffffcffdfffffff9fbfddffffefffffffbffbbffffffffcfdcffefeg137/e",
  "ffafffbffffebfffffffbfffffaffafffffbbfeffebg10/effffffbfaffag14/bffbbg10/efffffabg127/",
  "b9ffbffdffffafffefeffeeffffffffbffbffffdfdfbfdbffffcaffffffffbfeaffbffbfaffcedg12/bg20",
  "/effffffffbfbfbg13/effbafffffffafbfbfffffffffbbffeffbeg19/afbbefffffeg19/bfffeg25/9fff",
  "8g13/b8ff9fffffffd9ffffffdg21/bebffdfaffefffffffbfffbffffffff9dfcg16/bbffffcffffff9fcf",
  "ff9fffffffdfff9feffaffdfffdg16/afdffffbg22/bffffffffeffcdg25/cfffefedg10/ccfffffffffdf",
  "fffffffdfeffffffffcfffffeffffdfdfddfedfcg20/cffcffeg11/999ffffffff8fffffddg10/89bfffaf",
  "f8ffdfdfffffd9g15/bffefffffffff9g11/bbffffffffa9fcg16/bffffffdffcfff8fcfffefffffffffbf",
  "ffcfffffffb99fcffbag10/b8fffbfbfffb9ffffffdg19/effdcfffbfbg254/dg23/9bffffffdfffdb9fff",
  "fd9g11/bg10/99g27/bfffffbbg129/bfbbbffffdffffffffabffafffffff89bfffcffdfdfd99bfcff9fff",
  "ffffffdfffdg14/dfefffffffbfbbbg10/deg13/dffddffefeffffffffedffefffffffccffdffffffdffff",
  "ffdfddfffffffffcfeedffffffeefeg26/eefffffefeffffffffdfbf9g13/efffbg20/b9f9fcfdg10/bfff",
  "fffbfffdf9ffdg14/bfbfffffffeadfdg15/b99ffffcffffff9ffffb9fffffffffbfbffff8fdffbg18/edf",
  "ffffffffb9dffffffdffffffffbbg11/cffffbbbg127/bffdg14/affeffffffffafffffafffffdffdg17/e",
  "fdffffffdffdg14/bg31/9d9fffffff8fff8ffffeafffffff8fff9f9fffffff9f9ffffceg11/9fffffff8f",
  "9eeg13/bfffbfffffffafdccfffbeg130/bbfffcffffefffafddfaafffffffcfbg15/dff9g28/bfeg19/ef",
  "dceffffeffffffff"]

/-- Packed bitset 18 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask18 : Nat := sunMask% [
  "g52/bg11/bfffffbg38/bffbg139/afffffeg11/efffffag11/eg194/bbg16/eeffffffffbffbffffag30/",
  "bg32/efeg134/bfffbfffffffafffefffffbfffffffeffffffffaffffffbffffbbg29/eg398/bffbffffff",
  "fefffefeffeeffffffffbffbffffffffbffbffffeaffffffffbfeaffbffbfeffeeg43/bfffbg13/effbaff",
  "fffffag14/bffefffeg19/efffefffffeg160/bbg13/efffbg13/effag23/eg68/efffffeg11/eg36/eg11",
  "/eg23/eg28/ag17/bbffffag30/bffeg34/eg26/efffefefffeg13/effffffffbbfeffbag10/bag10/bg26",
  "/efffffffffbg298/bg11/bg11/bg33/bg130/bfffbg13/abffafffffffbbg13/bbfeffbg30/eg161/bg13",
  "/eg24/bffbfeg12/bg40/eeg19/bbg16/bbg16/eg23/eg11/bg29/efffffbbg251/bg16/eafffffffeg15/",
  "bffffeeg11/bfffffffefffeg25/effeg137/bg12/efffffafffffffeg51/eg19/eg17/"]

/-- Packed bitset 19 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask19 : Nat := sunMask% [
  "g109/bg379/effbffffffffeeffffffffeffbffffbg32/bg17/bfffbffffffffefeeffeg139/effbfffeff",
  "fffbg16/bfffffbbg25/bfffffffffefffffffbffbbg11/eg394/eeg11/bffffffffbffbffffeaffffffff",
  "bfeag11/eg179/eg65/eg46/effffffffefffbg11/bffffbg23/eg29/bg11/eg45/eg47/eg23/efffffeg2",
  "2/bg23/bffbg11/bg41/bg11/eg30/efefffeg22/bbfeffbag10/bag47/bg278/bg13/bfffffbg11/bg45/",
  "bg148/afffeffffffffbg16/eg33/eg23/eg176/bffbfeg12/bg32/bffffffffeg25/eg11/bbg11/bg58/b",
  "g11/efffffbbg190/eg26/bg41/afffefffffag11/bfbfffffffffbg25/efffeg13/bfffbg11/eg184/bg5",
  "3/eg14/"]

/-- Packed bitset 20 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask20 : Nat := sunMask% [
  "g16/bg35/bg11/bg11/dg32/bffbg128/bg14/dg14/bg11/bg17/affcffffffffefddffaffcg20/bg138/b",
  "9bg16/acfffffffffbfbg39/bfdfffffdg20/efcdffbbg131/bfbg11/bffdff9ffffffffdffdffffffffdb",
  "99fffffbffffffffdffdg17/eg20/dfddg374/9ffbg16/eeg11/bffffffffbfdbfffffaffffffffbfeag10",
  "/ceg45/bfbg16/befffffffffbg11/bbffffffeg21/bbefffffeg80/dg29/eg49/bbg11/9fffff9g23/dg1",
  "6/afdg73/dg30/dfeg21/dfdffedg22/cg17/9fdg27/9g12/dfffffdg29/9g41/bg13/8fffffefffffffff",
  "bg11/bb9fffffag10/b8fffffffffb9ffffffdg22/ddfffbfbg278/9bg10/dfdffffdg12/bg10/99g33/bb",
  "g131/bfbg14/bffaffffffffbbg11/bfbg35/eg40/ddg17/effffffffdffdg15/dg10/cfeedfffffffefeg",
  "46/bf9g38/b9f9fffdg10/bg12/9g28/affdg15/b99g16/bbfffffffffbfbfffffffffbg18/edg10/9dfff",
  "fffdg21/cffffbbbg249/9dg12/8ffffeag11/9fffffffffdf9g27/9feg27/dcdg135/bbg15/dfaaffffff",
  "fffbg47/bfeg21/dcg14/"]

/-- Packed bitset 21 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask21 : Nat := sunMask% [
  "g109/bg82/eg29/eg26/eg21/afffffffbfffbfbfffffbfffffffffbffeg10/afffaffeg10/bg15/bfag13",
  "7/eg12/effffffffaffbffffbg54/bffffffffefeg143/effafffefffffbg16/bffffffbffffbbg29/efff",
  "ffffbffbbg154/effaffffffffebg13/bffbffffffffefffbg10/effffffffeffag29/efffffag149/eeff",
  "ffffffbffbffffffffbffbffffeaffffffffbfeag11/eg34/eg140/bg18/bffbffffffffbg35/bg10/bfff",
  "bg34/effffffffefffbg11/bg28/ag29/bffffffffeffeg26/efffffeg12/eg47/eg23/eg118/effeg26/e",
  "fffefefffeg22/bbfeffbag10/bag10/bg26/efffffffffbg292/bfffffbg11/bg11/bg33/bg148/abffef",
  "fffffffbg16/eg33/eg175/eg24/bffbg14/bg32/bfffffffeeg392/effffeag11/bg11/bffffeeg11/bg1",
  "1/eg17/bg10/efffffeg248/"]

/-- Packed bitset 22 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask22 : Nat := sunMask% [
  "g132/5fccc45fcc441f8a017fe802ffffff1f88109ff8881fdc105ff840ff8f881f88f05fcc45ffffff1f9",
  "9d1ffa8899f8f891f8820g21/88ffffccffff88ffff88g16/88ffff89ffffb8g10/89ffffdcffffcfffff9",
  "fffff88ffff88ffffaaffff88g13/5fcc4fdfdcfc7fcc45ffccccffffff7fee7effffff5fccd45fdd755fc",
  "fc45fcc445fcc445fcef45fdd5f5ffd5ffffccc5fcc465fde44g12/5ff8fa7ffc4cfff8097ff808fffffff",
  "ff8185fff4c1ff8181ff808ffff881ffa885ffdfd1ff8fa5ff9595ffc4cffffff1ff8081ff808g12/7fea2",
  "6ffeeeeffaeab7faa22ffffff3faff23fef23fffa32fffaaa3faff23faa227fee6f7ffef6ffffff3faa2af",
  "fffff3fae227fef66g12/dfc88fffffff9fa88fffa88fffffff9fa89f9fc89fdfccdf9fc88f9f8f8fdfcdf",
  "fdffddg13/9fa8afdf898fdf888f9f8cag13/5fdc4dffffff5f9f05g18/3ff8001fff101f98105fffcc9f9",
  "90f5fdf451fd8f01fdff15ffd4c9f988fbf98889f9800g132/5fcf017fcf443f8f817fcf00ffffff3f8ff0",
  "1fcf003fef101f8f001f8fc0ff8f005fcf441f8ff01f9f519faf88df8f88ff8f001f8f00g12/5fecffffdf",
  "4f1f8c0f7f8c1fffffff1f8c9f1ffc0fffffff5f8c0f1f8f8f5fcf4f5fccff9f8cff1f9d5f1fbd5fffffff",
  "1f8c0f1f8c0g13/dfc899dfccddffffffff8c99ffffff9f88df9fd8999fc89b9f8899ffffff9f8899dfccd",
  "dbf98ff9f9fd99fa8999f88d99f88b9dfccddg14/c880ffcc54ff8899ff8810ffffffff8810fff800ffc81",
  "0ff8820ffff84ffeb22ffcc44ffc9f0ff9959fffa2aff9999ff8a64ff88f4g12/5fc804dfccceffa801g18",
  "/1fc8f21fc8101f88f81f8f803fba225fccc41f98f05fddf59fb808df9888ffffff1f8800g18/7fdd757ff",
  "d577fdd55ffffff7fdd55ffdf5dffffff7ffd577fdfd57ffd777fdd557ffff5ffddfd7ffd5dffddfd7fdf5",
  "d7fdd55g15/eaaffcccc9f8c8dff9d99ffffffbfaebe9fec88bfcc9a9f8ef8bf9f9d9f8fc8dfccccbfaffe",
  "9f9fd9ffac8cffffff9f8c889f8c88g12/dff9015ffdf41ff9057ff900ffffff1fff181ff9003ff91f9ff9",
  "003fffa31ffb807fff665ffdf5fff9f11ff9089ff988fff9001ff910g12/5fcf40dfcccc7faa63g12/5f88",
  "54fff840g12/5f8fc05f88f05fdd557f88f05f99d15faafcfffaeaffffffdf8840g12/5fcff05fccf4ff88",
  "f97f88f0ffffff1f88f01fc8f01fc8f51ff9f11f8ff1df88fa5fccff1f88f01fd9ff1fa8fcffffff1fa8f0",
  "1f88f0g12/dfcc885fcf4f3fae237f8c0fffffff1f8c503fec001fcd101f8c0f1f8f883f8f007fec445fac",
  "f11f9d511ffc28ffffff1f8cff3f8c01g14/c8f8dfccf49f88ffff89f6ffffff9f88f09fc8f0ffffff9f8a",
  "f0bf8ff2bf88f0ffccf49f88f09f9bf1dfecfd9f88f89f89f0df88f0g12/dffd57dffc46dfff47fffc46ff",
  "fffffffef6fffffffffd5fdffc46dfffc6dffc46dffc46dffcf6fffd57dffd5ffffeeedffc46dffc46g12/",
  "dfdd997fff771f993f7fbb73ffffff1f99111fd9115fd9511fb9111f9ff11f9b115fdd551f9df1ffffff1f",
  "b9199f99999f99991f9911g12/5fce015fccf5ff8c297f8c01ffffff1f8dd11fdc0f1fcc11ffffff1f9f83",
  "ff8c515fdd559facf1ffffff5fee5dffffff5fcc451f8c81g12/5fc8c25fcc449fc8497fc840ffffff1fcf",
  "521fe8421fc8f01fc8429fcfca1fc8407ffc441fc8f09fd9d93fea6b9fe8e81fd9519fc8c8g12/7feaf65f",
  "fdf57faaf77faff6g12/1fe8f41ff8f41fe8f41faff51fa8f45fecf6ffa9f4ffffff1fb8fcdfa8feffaff4",
  "1fb8f4g12/5fcc44ffffff5fcc45g12/5fec74fffffffffc545fcc445fdfc4ffee667fce44dfccfcffdd55",
  "dfec4cffffff5fdd555fcc64g12/5fff0f5fff64fffff57fff04ffffff1fff1c5fff751fff145fffc59fff",
  "8f1fff345fff441ffff51fff553fff0ddfff9f1fff0c1ffff6g12/7fff2a7fff6ebfffab7fff2fffffff3f",
  "ff3a3fff7b3fff3a3fff2a7fffee3fff2a7fff6e3fffff3fff7b3fff2afffffa3fff2a3fff2ag14/eaaaff",
  "ffffffc80b7ffa22g12/1fd8165fcc56ffcc1a1fcf821fc8025fcfc61fc8f21fd9535ffc4edfccce5fc842",
  "9fea8a"]

/-- Packed bitset 23 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask23 : Nat := sunMask% [
  "g132/5fcc445fcc441f88017f8802ffffff1f88109ff8881fd8101ff800ff8f881f88f05fcc45ffffff1f9",
  "951ffa8899f8f891f8820g21/88ffffccffff88ffff88g16/88ffff89ffff98g10/89ffffdcffffcfffff9",
  "fffff88ffff88ffffaaffff88g13/5fcc4fdfdcfc5fcc45ffccccffffff7fee76ffffff5fcc545fdd755fc",
  "fc45fcc445fcc445fccf45fdd5f5ffd5fdffccc5fcc465fdc44g12/5ff8fa5ffc4cfff8097ff808fffffff",
  "ff8185fff4c1ff8181ff808ffff881ff8085ffdfd1ff8fa1ff9595ffc4cffffff1ff8081ff808g12/7fea2",
  "2ffeeeebfaaab7faa22ffffff3faff23fef23fffa32fffaaa3faff23faa227fee677ffef6ffffff3faa2af",
  "fffff3faa227fef66g12/dfc88fffffff9f888fff888fffffff9f889f9fc89fdfccdf9f888f9f8f8fdfcdf",
  "fdfdddg13/9fa8af9f898f9f888f9f88ag13/5fdc45ffffff1f9f01g18/1fd8001fff101f98105fdfc41f9",
  "90f5fdf451f98f01f99f15ffd4c9f988f9f98881f9800g132/5fcf015fcf441f8f017f8f00ffffff1f8ff0",
  "1fcf001fcf101f8f001f8f80ff8f005fcf441f8ff01f9f519faf889f8f88ff8f001f8f00g12/5fccffffdf",
  "4f1f8c0f7f8c1fffffff1f8c1f1ffc0fffffff1f8c0f1f8f8f5fcf4f5fccff1f8cff1f9d5f1fbd1fffffff",
  "1f8c0f1f8c0g13/dfc899dfccddffffffff8899ffffff9f889f9fd8999fc89b9f8899ffffff9f8899dfccd",
  "d9f98ff9f9fd99fa8999f88999f88b9dfccddg14/c800ffcc54ff8899ff8810ffffffff8810fff800ffc81",
  "0ff8820ffff80ffab22ffcc44ff89f0ff9951fffa2aff9999ff8820ff88f0g12/5fc800dfccceff8801g18",
  "/1fc8f21fc8101f88f01f8f803fba225fcc441f98f05fddf51fb8089f9888ffffff1f8800g18/7fdd757ff",
  "d577fdd55ffffff7fdd55ffdd55ffffff7ffd577fdfd57fdd777fdd557ffdf5ffddfd7ffd5dffddfd7fdd5",
  "57fdd55g15/eaadfcccc9f8c89ff9d99ffffffbfaeba9fcc889fcc9a9f8cf89f9f999f8f88dfccccbfaffa",
  "9f9dd9ffac88ffffff9f8c889f8c88g12/5ff9015ffdf41ff9017ff900ffffff1fff101ff9001ff91f1ff9",
  "003fffa31ff9007fff665ffdf5fff9f11ff9089ff988fff9001ff910g12/5fcf40dfcccc7faa63g12/5f88",
  "50fff840g12/5f8fc05f88f05fdd555f88f05f99515fa8f8fffaeaffffff5f8840g12/5fcff05fccf4ff88",
  "f17f88f0ffffff1f88f01fc8f01fc8f11ff9f11f8ff19f88fa5fccff1f88f01f99ff1fa8f8ffffff1f88f0",
  "1f88f0g12/dfcc885fcf4f3fae237f8c0fffffff1f8c101fcc001fcd101f8c0f1f8f801f8f005fcc441f8c",
  "f11f9d511ffc28ffffff1f8cff1f8c01g12/dfc8f0dfccf49f88ffff89f2ffffff9f88f09fc8f0ffffff9f",
  "88f09f8ff29f88f0dfccf49f88f09f99f1dfecfd9f88f89f89f09f88f0g12/dffd57dffc46dffd47fffc46",
  "fffffffffef6fffffffffd57dffc46dfffc6dffc46dffc46dffcf6dffd57dffd5ffffeeedffc46dffc46g1",
  "2/dfd9997fff771f993f7fbb33ffffff1f99111fd9111fd9111f99111f9ff11f99115fdd551f99f1ffffff",
  "1fb9199f99999f99991f9911g12/5fcc015fccf5ff8c217f8c01ffffff1f8d111fdc0f1fcc11ffffff1f9f",
  "83ff8c115fdd551f8cf1ffffff5fec5dffffff5fcc451f8c01g12/5fc8425fcc441fc8417fc840ffffff1f",
  "cf521fc8421fc8f01fc8429fcfca1fc8405ffc441fc8f09fd9d93fea6b9fc8e81fd9519fc8c8g12/7feaf6",
  "5ffdf53faaf77faff6g12/1fe8f41ff8f41fa8f41faff51fa8f45fecf6ffa9f4ffffff1fb8fc9fa8feffaf",
  "f41fb8f4g12/5fcc44ffffff5fcc45g12/5fcc74fffffffffc545fcc445fdfc47fee665fcc44dfccfcffdd",
  "555fec4cffffff5fdd555fcc64g12/5fff0f5fff64fffff57fff04ffffff1fff145fff751fff145fff459f",
  "ff8f1fff345fff441ffff51fff551fff0d9fff9f1fff041ffff6g12/7fff2a7fff6ebfffab7fff2fffffff",
  "3fff3a3fff3b3fff3a3fff2a7fffee3fff2a7fff6e3fffff3fff7b3fff2abfffba3fff2a3fff2ag14/eaaa",
  "ffffffffc8037ffa22g12/1fd8125fcc56ffc8121fcf821fc8025fcf461fc8f21fd9535ffc4edfccce1fc8",
  "029fc88a"]

/-- Packed bitset 24 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask24 : Nat := sunMask% [
  "g492/5fffff7ffc4efff91f7fff4g11/9f5fff4g19/9fff8efffffffffafe7ffd5f5ffd5fffffff1ffd2e3",
  "ffa2eg21/eeeffffbf7ffa27g12/3fff7g10/aafffffffbffeaeffffff7ffef6ffffffbffaaeffffff3fff",
  "26g22/afffffffffbfbffff88g10/89g13/dfdf9fffffffdfddg20/dfb8afffdddfffffcffffeag383/4ff",
  "f9dff7f9c1g10/e9f1ffc8fffffffdf9c0fffffffdfdfcfffffffdfdfff3f9d5f5fbd5g10/d2fbfbeag17/",
  "bg15/9d9fffffffdfffdf9fd99g33/9bffbf9fff9fb99fffddfffff9g24/dffffdd7ffd9dfffd9f7ffffff",
  "fffbf7fff9dfffffffffd9f7g20/dbf7ffd9dfffffffffdffffffbf7fffbf7g12/7fff6fffffeefffb37g1",
  "8/7ffbg22/bfaeffffff7fbbf6ffffffffbfaffffffeg36/7ffd577fff77fffffffffd57ffdfdg10/df7ff",
  "fffffffdffffffff7ffff7ffddff7ffd5fffddffffffff7fff77g16/befffcfebfbfbffffdbg10/ebf9ffc",
  "ffffffff9f9g14/effffffffbffeff9fffffbdbfffffff9ffdbebfbebeg16/4f5ffdff1ffb1f7ff94fffff",
  "ffdfff1f1ff90fffffff9ffb0fffffff9fff8fffffff5ffffffff9ff1ffd0ffffddffff90f7g21/46dffcc",
  "e7fff77g12/dffcdg25/dfddfeffffff7fdef67fddd77ffefeg15/eeeg12/5ffff6fffcfeff99ff7f98f7f",
  "ffffffffaf7ffd8ffffffff9ff9ffffffffdf9cfeg12/7fd9ff3fb8g11/9f63fbaf7g12/dfffffdfffffff",
  "bff7ffdfffffffffdffdf73ffcffffffff9f9cffffffffbf9ffeffffff7ffef7fffff73ffcfeffffff5ffd",
  "ffbfbeg28/dfffffbff7g14/dg14/7ffffffff9g11/bff7ff9ff7g23/7g12/dfff77dfff66dfff7fffff67",
  "g28/67ffffffdfffeeffffffdffff7ffffffdfff7fffffffdfffe6ffff66g12/dfffdf7fff771f997f7fbb",
  "7fffffffdffb971fd95fffffff9fb917ffffff9f9fdfffffff5f9ff7ffffffbfb9bfffddff9ffddf3fbb37",
  "g16/8fffffffff9fbf7fdfcg11/df3fdg23/9g11/bfffffffff7fffdg17/ag18/6fffc5efffd7fffd84g11",
  "/77fff8g10/d847fffffffffccefffffffffaf6g15/cfefffb77fffaeg13/7ffff65ffdffffbff77g17/1f",
  "fcffffffff9ffcffffffff9ffcfeffffffffbff6ffffff1ffdfffffcfefffff63fbef6g12/dfffceffffff",
  "5fdd57g30/dfdc47g18/dfffffffdd57dffc6effffff5ffd577ffe66g16/0f5fff66fffff77fff07g10/1g",
  "25/9fffbeffffff5ffff73fff57g10/df3fffae3g151/d91f7ffa2g15/d81fffffffffdc1g21/dafefffff",
  "f5fff4effdcfe5ff9cebffaee"]

/-- Packed bitset 25 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask25 : Nat := sunMask% [
  "g501/e4eg10/eg17/4g23/bg12/effff7g18/effff7g137/ag17/ag10/89g17/dg35/bffffddfffffeffff",
  "eg384/4g11/1g10/efffffc8g10/c0g11/cg17/7fffff5g11/2ffffeag33/bfbg11/dfffd99g45/bf9fffd",
  "ffffffbg24/dfffffdg28/dg13/7g23/7g29/7g16/efffffeg51/bfeeg11/6ffffffffbffffffffeg46/7g",
  "11/7g42/7g10/7g18/7g21/efeg21/efffffdg37/effbfffffbg17/beg18/4g29/1ffff90g10/b2g11/8g2",
  "3/9ffffddffffb2g23/eefffefeg21/eg31/eg11/eg27/eeg18/7g14/9g12/afffff8g11/9g11/cg17/bff",
  "ffbg12/bffffbag34/dg12/dfffffcg11/dg10/dg42/eg34/bg17/dg14/7g23/7ffbff7g41/7ffff66g41/",
  "7g23/7g23/6ffff66g23/7g21/bffffd9g11/9f7g23/7g14/ddg11/bf7g16/9g15/dg13/dfffdg23/9g25/",
  "dg17/bg18/6fffe5effffffffdf5g11/7ffff8g11/857fffffffffcdeg11/6g15/cfefffb7ffffag19/6g3",
  "3/eg11/cg11/dfeg35/6g22/ceg45/cc7g29/7g22/eeg16/0fffff66g10/0g11/9g29/beg16/77g10/dfff",
  "ffeeg160/2g15/d83g47/7fffdcfefffffffffaee"]

/-- Packed bitset 26 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask26 : Nat := sunMask% [
  "g501/c6efff97fffff6g11/bfffff6g34/affffff7g16/dfffffb3g22/eeefffffffffaag29/ag34/afeg1",
  "0/27g22/afffffffffbfbfffff8g10/89g15/dfdg33/b8ffffdfdfffffcg389/4fff9dfffffd1g10/effff",
  "fc8g11/8g27/9f5g16/d2fffbfbg34/dbg11/dfffd99g33/bbffff9ffffffdffffdffffffdg29/dd7ffd9d",
  "ffffbf7fffffffffbf7ffffdfffffffffdg29/d9g10/dg12/bf7g16/6g10/b77g21/bg34/bbfeffffffffb",
  "ffffffffeg40/77g16/77g44/dg25/77g17/efffcfefffffffffdg11/efffffcg37/effdg18/dg24/cffff",
  "dfffffb9fffffcg11/9ffffbag11/ag34/dg11/d8g23/eefffefeg21/eg41/efefffffffffefeg35/7ffff",
  "ffff99fffffaf7fffffffffaffffd8g41/bffffb8g13/7ffbbf7g257/7ffff66ffff7fffff6g29/eg48/7f",
  "fff77g26/bffffffbg11/bffffd9g10/bg23/bg11/b9g11/dfffffbg18/cfffffffff9fbg21/dg35/bg50/",
  "6fffcdeffff7ffffc4g11/77g14/dfcg47/77g23/eg89/eg38/dddg33/dfcg28/ddffffffeg11/7fffff7g",
  "16/0fffff66fffff7ffff07g10/1g47/57g10/dfffffeg177/d91fffffffffdf9g22/bg23/ddffffbff"]

/-- Packed bitset 27 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask27 : Nat := sunMask% [
  "g501/e6eg10/eg17/6g23/bg10/affffff7g23/7g137/ag16/aag10/b9g17/9g34/affffffdfffffeg389/",
  "4g11/1g16/e8g11/0g11/cg17/7g17/2fffffbg33/9f9g11/dg39/bbg16/dg37/d7g23/7ffffdg66/7g77/",
  "eg11/effffffffbffffffffeg46/77g10/7g71/77g21/efeg38/9g23/bffeffbfffffbg17/bg19/4g16/bg",
  "12/1fffff2g10/b2g11/cg29/dfffff1g23/6efffefeg53/efffffffffefefffff7fffefeg35/7g14/9af7",
  "fffffffffbffffdeg22/deg17/bffffbag13/7ffbbg34/dg18/eg10/9g11/9g12/eg11/eg16/bg35/bff7g",
  "29/7ffffffffbg17/bff7g23/7g22/66g10/67g29/7g10/eeg35/7ffff77g33/bg11/bffffdg12/bg35/bf",
  "fffdg12/bg18/9g33/dg23/9g11/bg50/6fffefeffffffffdeg13/7g14/dg12/efeg35/7g23/6g33/eg23/",
  "efeg35/7g68/df47g28/77g16/57ffff77g16/0fffff66g10/07g10/1g29/beg28/dfffffeg177/df1g34/",
  "bg16/dfffffffdffffbff"]

/-- Packed bitset 28 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask28 : Nat := sunMask% [
  "g492/7fffffffff4eg10/cg11/df7fff4g23/bg12/e7fff5f7fff5fffffff7fffafffff3g137/ag17/cg10",
  "/89g15/dfdg35/bg11/cffffeag383/4g11/1g10/e9fbffc8g11/8g11/cg13/3ffd5f7fff5g10/dafbffea",
  "g35/bg11/dfbfdf9g33/dfffffffffbfff9fffdffffff9g29/dd7g11/7fffffffffbfffff9g34/dff7ffd9",
  "dfffffffffdg12/bf7g12/7fffeg31/7g25/bfaeffffff7ffff6g17/eg58/7g37/7fffffffdg11/dg32/ef",
  "ffffeg21/effbffcg25/eg11/effdg18/dffbffefeg16/cffffdg12/cg11/9ffffbag11/8g11/9g16/9fff",
  "fff8g10/98g24/efffcfeg21/eg28/dg11/dffeffddg23/eg19/6fffffeg11/7fffffffffefffff8g22/be",
  "feg15/bg17/dffffbag259/7ffff66g11/7g40/eeg11/7g23/7ffff66g16/dfffff77g21/b9f3fd95fffff",
  "ffffbf9fffffffbfbfffffffff7fdfffffffffbfffbfffffffbffddfbffbb7g16/cg17/dg13/bfdg23/9g2",
  "5/dg17/ag18/6fffc5eg10/cg11/7ffffeg10/dg12/cceg11/6g17/efffff7fffeeg18/eg30/3g23/bffff",
  "eg11/7g23/7bfbff7g16/eeg44/dfcg28/dd7ffffeg16/eeeg16/0fffff66g10/07g10/9g25/bfffbeg12/",
  "bfff57g10/dfbfffafbg159/3g15/d81g33/dg13/5fffdffffffdfffffaff"]

/-- Packed bitset 29 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask29 : Nat := sunMask% [
  "g147/ecffff9fbfffffffff8g11/d9bfffddfffff99g22/dfffffa9ffff89fffff9g22/cffffcfffffaeff",
  "ffdg17/ddg10/bg23/cfffff9fffff9dfffffcg10/8eg148/939ffff79fffffffff878ffffeffff9fffff9",
  "afffffe8g15/cffffff7bg15/cf9fff828g28/effffb37g16/bffffb73fffbafffbg20/7ffffffffbaabg1",
  "0/33ffff67g14/dfcg10/eefffffdg10/edffffeffffdfdfffdfdfffdg30/eefffdfdffffeffffffeg15/d",
  "fddffffffffbf15g21/99fffff11ffbbbfffffddg15/dfffffff3fffd5dfffffffffd9bg152/bf9g15/bg1",
  "3/bg11/dg23/dfffffdfffffdg35/4fff9f9fffff1fffffffff9fffffff8g11/8fff9fcg29/5g11/5fffff",
  "0g34/d9dffffffff9fdfffdddfffd9dfffbbbg21/bcg11/effffdffdfffcfdfffdddg14/dff0fffcd4ff9a",
  "99g14/ba92ffff8fffffffff9bag24/0ff99fbfffaaaffdf9bfffefffffcf4g16/eg10/b67g21/bffffff7",
  "3ffffffffbff3g14/bff3ffffffffbf7bffffeg42/7g16/75g20/dff5g20/dfffffff7ffffffdfffffdg14",
  "2/89fffdfdfffb9fffffd9g10/98fffbaffff99fffffafffffabg27/988fffffafffd9bfffddg15/dff8ff",
  "fdfcfffff3g41/2g15/df0g17/eg11/2g14/dff0fffff4ff9ef9fffff3ffffffff9cf8ffdeffffddf5ffff",
  "ffffdff1g15/cfcfffffffffcg17/ef3g16/afffffffffbeag15/befffffebfffffffffbfafffbfag15/be",
  "g11/eag10/efffffeag137/57fffc66ffff47ffffdg10/eg11/d5ffffdffffffceg23/7g11/efffdf7fffc",
  "46g14/dfd9ffffffffbf3ffffb7bffffffff9f19ffdddfffdd5dffb9ffff9ff9g14/bg11/b91g10/dd9fff",
  "9d9g14/dfcfffffffff9cg16/9dffffdeffffdddfffffffff9g17/bg12/edg33/dfc6fffcdcfffeffffff5",
  "7g10/76ffffffffdff5ffddcfffdfdg18/5g16/edfffdd5g29/dffbg41/bffdg29/dfffffeg11/cg26/dd5",
  "dg16/77g11/5ffffffffdfddg15/dfdfffd5fffff5dfffffffffd55fffff5g16/cfffff66fffffdffff77g",
  "10/5cg11/5g29/5ffff5fffff4dg17/6g170/dddfffff77ffdddfffdfceg23/7ffff4efffffffffc57fffe",
  "ee"]

/-- Packed bitset 30 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask30 : Nat := sunMask% [
  "g507/bbbffff7bg10/7bffffeg18/eg15/effffff7bg17/bfffb3bg34/bg22/b73ffffag34/ag12/33g22/",
  "eg17/dg10/edg17/dg34/eg34/dfdfffffffffbf9g23/9fffff73g52/9bg268/4fffff9fffff1fffffffff",
  "dfffffff8g11/afffffeg41/7fffff3g35/bfffffffffdfdfffdfdfffdbg28/bg17/dg29/dff3fffff7fff",
  "bfbg15/bf3g14/dg26/bffdbfffffbfbffdg14/7g16/eg10/bg31/bg26/bffbffffffffbffbg64/77g44/d",
  "g163/cg10/b9g17/9fffffaffffbffffffag47/9g21/dffefffffeg47/6g17/eg44/dff2fffff6ffbffbff",
  "fff3fffffffffefbffdeffffdff7g11/7g47/3g261/e66g34/7g36/7g17/7ffff77g14/dffbffffffffbff",
  "ffffbg10/dffbffdfffffdfffffbg23/bg11/bbg13/bfffbfbg14/dfdfffffffffbg23/dfffffdg29/bg47",
  "/dffffffedg11/5g11/7fffffffffdfffffdfcg162/eg40/dg17/7g12/7g34/5g17/57fffff7g16/cfffff",
  "66g10/77g10/5g12/7g34/5g24/7g240/"]

/-- Packed bitset 31 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask31 : Nat := sunMask% [
  "g153/bfbg23/bg10/dg30/bffffabfffffbg27/eg30/dg34/eg18/eg10/bg167/bfeffffeg11/efffffeeg",
  "15/effffff7bg15/efbfffbfbg34/3g17/bffffffbg39/ag13/3fffff7g34/dg11/dffffeffffffdfffffd",
  "g46/eg22/dg37/9fffffdfffbfffffffdg41/9g197/dg71/6g11/3fffffffffdfffffff8g11/afffdfdg41",
  "/dfffffdg47/dfffdfdfffffffffbfbg39/dg13/dg15/dff3fffef7g23/2g14/9g26/bfffbfbfffafaffff",
  "fbfffefffffff7g376/bg18/bg10/9affffaffffbffffffafffffeg30/afffffaffffdbffffdg15/dg56/6",
  "g17/eg17/eg11/7g14/dff3fffff6g11/3g11/affdeffffdg11/dff7g15/efeg291/e66g46/eeg23/7g11/",
  "eg11/7g35/bg11/bg14/bg35/bg14/bfffffbg44/dfffffdfffffdg11/dg65/dffffffeg46/dfdg35/eg12",
  "0/eg58/77g20/dfdg23/7g17/d7fffff7g22/66g10/77g10/5g47/7g265/"]

/-- Packed bitset 32 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask32 : Nat := sunMask% [
  "g261/eg65/eg18/eg168/bfffffffffa7effffeffffbfffffbefffffeeg15/effffff7bg21/b7bg34/37g2",
  "3/bg53/7ffff77g34/dg10/edg11/dfffffdg41/dg27/dg13/dg23/bfffffdffffbffffffdg41/dg269/6f",
  "ffffdfffff3fffffffff9fffffffag11/afffdfdg41/5fffff5g35/9fffffffff9fdfffdg35/bg17/dg13/",
  "dg15/dff3fffef7g20/bab2g14/9bbg24/bff9ffffffafaffdfdbg11/7g166/77g44/dg163/bbg10/dffff",
  "ffbg10/9fffffaffffbffffffag34/bfbfffffaffffdfffffdg15/dg56/6g17/eg17/eg26/dff3fffff7g1",
  "1/3ffffffffbefbffdeffffdg11/dff7g64/bg28/efffffebfffffffffbfbfffffeg16/eg11/eg18/bg142",
  "/e66g21/eg49/7g11/efffff7ffff77g17/bg17/bffffffffbffbg14/bbg22/bg11/bbg17/bfbg14/dg29/",
  "9fffffdeffffdg11/dg17/bg47/dff7fffefeg10/57g10/77ffffffffdfffffdfcfffdfdg35/eg120/eg40",
  "/dg17/7g21/dfdg23/5g17/5g29/66g10/77g10/5g47/dg24/7g240/"]

/-- Packed bitset 33 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask33 : Nat := sunMask% [
  "g147/eeffffbfbfffffffffbg24/bbg28/b9ffffadfffff9g274/bffffffdg16/eg11/affffffag22/7bg1",
  "7/9ffff2ag34/bg22/bfbffffbfffbg20/7ffffffffbbbbg11/3g22/eg10/eeg70/eeg17/eg15/dg11/bfb",
  "dg21/9bffffff9ffbfbg30/7fffd7dg10/bbg154/bg113/6fffffbfffff3fffffffffdfffffffag11/afff",
  "bg31/7g17/3g34/dg16/dg53/dffdfffffdg20/dffbfffff7ffbbf9g32/9g26/1fffbfbfffbfbfffffbg11",
  "/7g16/eg10/beg22/bfffffffbffffffffbffbg14/bffbffffffffbfffffffeg120/dfffffdg142/eg29/b",
  "ffffbaffff9ffffffag34/dag11/bg21/dffefffffeg47/6g15/df0g29/2g14/dff2fffff6ffbef9fffff3",
  "g14/deffffddfdg11/3g27/cg276/77fffe66ffffeg41/eg24/7g11/eg10/77g17/bffffffffbfffffff7f",
  "ffffffffdf3fffdfffffddfdffbfffffbg29/bdbg12/9fffffbg14/dg11/bg23/dfffffdg11/bg65/dffff",
  "ffeg24/7g15/dg43/eg39/bg41/bg32/dfffffeg99/dfdg11/dg11/5g22/efffff66fffffdffff77g10/7g",
  "12/dg34/7fffff6dg17/6g240/"]

/-- Packed bitset 34 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask34 : Nat := sunMask% [
  "g256/8ffffeg12/8g17/bg23/9fffffcffffeg18/dfffffbfffffbg136/afffffe6efffb3bffff2bffffff",
  "fffa3affff6g17/efffffbbfffffffffaffffff7bg17/bffff7g21/eeefffffbbffea23ffffffffefffffe",
  "fffffff33fffbabffeffffffb33fffe6g15/eag12/23ffff77g15/b8g10/bbffffb8fffffffffba9g15/ef",
  "9fffeg13/dg16/affffefdfffef8g21/decg11/17g22/2fffff33ffbffbffffcfff9f1fffff47fffefffff",
  "ff3g14/df8bg260/eeffffff4fffdf9fffdf1fffffffff8efffffeag11/8fffdfcfffdf5fffeeffffeefff",
  "f9f5g15/cf0fffdfdg16/bbg15/9f9fffffffff9fdfffdfbfffdfbg27/bbffff9fdfffffffffdfffffdfff",
  "ffdfdg15/dff7ffffd7ffdfdg15/dfd7g14/dg17/dfd7ffffffffdg23/dff7g14/ef6efffffffffb73g20/",
  "efffffff73ffabffffefe7fffb73ffffe7fffffeffffffffbffbfffffeg40/77ffdf57ffffffffdf57g16/",
  "dg12/7ffdf57ffffffffdg17/dfffffdf57g15/efafffefeffffffff9ffbfffffffffefefffefffffffbff",
  "8ffbffdg11/cfffffaffeff9ffbffbg11/cfffffdg18/b8bfffffffffb9ffffbfbg10/9affffafffffbfff",
  "ffag11/dg22/bfbffffdeffff9bffff9bg14/df6effdefeffff77g38/dfe7ffdfffffdf77fffefefffffff",
  "ffefefffffeffffffffdg17/cff3ffcff7fffffbffaff3ffffffffaefbffceffffdff7ffffffffcff7ff9f",
  "fbffceg16/ag11/eff7ffdff3g14/eeag11/bffffeafffffffffeffffffebfffffffffbfafffefefffffbf",
  "ffeeefffeeffffbffffffeg10/efffffffbg142/e66ffff7fffff6g41/77fffef7g11/7g16/77ffff77g14",
  "/dffbffffffffdfffffbbfbffffffff9bfbffdfffffdfffffbbfbffdfffffbffbffdfffffbg11/bbg10/df",
  "fbffdbfbg14/cecfffffffffdfbg15/8fffffdeg22/9fdfffdfdfffag23/cfcfffdg17/cef6ffeefeffff7",
  "fffce47ffffffffcf57ffffffffdff7ffcfcfffdfdfffdff7ffff57g20/efffffff77ffdfdg108/eg38/df",
  "5g15/eeg13/7ffcfcfffdfdfffff77ffce5fffefffffdf5fffeg11/df57ffdf77g16/0fffff66g10/07g10",
  "/1eg11/7g16/3fffff67g10/dg17/4g154/b9g21/df3fffff77ffdf9fffdfd7ffdb57ffdfdg10/bf7g14/d",
  "fdffffbff"]

/-- Packed bitset 35 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask35 : Nat := sunMask% [
  "g501/e6eg10/ag10/bbfffff6g23/bg10/affffff7bg22/7g34/b33g22/7bfffbabg10/bbg34/67ffff77g",
  "16/ag16/bafffffffffbb9g17/9g34/affffffdfffffeg21/dfdg35/bffffffbg10/dfffdf9g33/dfdg269",
  "/6g11/3fffffffffbffffffeag11/afffffeg21/bf7g17/7g39/bf9fffffffff9fdfffffffffdfbg27/bbf",
  "fffbg11/dfffffdg23/dff7ffffd7g95/7g59/7g17/bg11/eg17/eg44/df77ffffffffdf77g62/dfffffff",
  "77g21/efeffffffff9ffbg15/efffffffbfffffbffdg23/bfffffbg11/dg24/bcbg15/bfbg10/9fffffaff",
  "fffbfffffag11/dg24/bffffdeffffdg23/6efffefeg46/e7g27/efefffffeg26/dff7fffff7ffffffffbf",
  "f7ffffffffbg14/7ffffffffdff7ffdg38/7g39/eg17/eg35/effffbg170/6g10/6g78/7ffff77g14/dffb",
  "g14/bg14/bffdfffffdffffffffbg11/bffffffffbg23/dffffffffbg16/dg27/9fffffdg23/dg11/bg23/",
  "dfdg21/dff6fffefeffffffffdef7g11/7ffffffffdff7ffffffffdfffffdg152/eg76/cfffdfdg39/df57",
  "ffff77g16/0fffff6g11/0g11/1g29/bg35/eg177/df3fffff77g10/d7ffdfdg33/dfdffffbff"]

/-- Packed bitset 36 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask36 : Nat := sunMask% [
  "g256/cffffeg12/eg52/eg174/7fffff7fffffebfffffffffa7effff6g34/affffff7bg22/7g33/ea27g23",
  "/bffffffffeg43/67ffff77g16/dg17/dg10/edg15/efdfffeg35/efdg27/dfdg11/5g41/dg41/dg261/ef",
  "ffffff4fffffdfffdf3fffffffff8fffffffag11/8fffdg23/9f5g17/cfffffdg33/bf9fffffffff9fdfff",
  "dfffffdg29/bbg16/dg13/dg15/dff7ffffd7g23/7g14/dg29/dg26/7g149/7ffdf77ffffffffdf77g44/d",
  "g25/77g136/8bg10/dffffffbg10/9effffag11/ag34/bfbfffffeffffdfffff9g15/dfeefffffeffff77g",
  "38/dfe7g35/eg26/dff3fffff7ffffffffbff3ffffffffbffbffdfffffdg11/dff7g62/efag16/eeffffff",
  "fffeffffffebfffffffffbfbfffeg17/eeg11/eg18/bg142/e66ffff7fffffeg60/7g17/7ffff77g17/bg1",
  "4/bffbg11/bg14/bbg22/bg30/bfbg26/dg17/8fffffdeg34/ag47/dffefffffeffffffffdf47ffffffffc",
  "f57ffffffffdfffffcfcfffdfdg33/eg122/eg38/df5g39/dfdg23/7g17/5fffff7g17/cfffff66g10/67g",
  "10/5eg46/dg17/eg179/7g11/dg30/7g16/dfffffff"]

/-- Packed bitset 37 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask37 : Nat := sunMask% [
  "g495/effffff7fffff7fffffeg10/b7fffff6g34/affffff7bg22/7g33/ea27g14/efffffff7bffffffffe",
  "ffffffb3g35/67ffff7g17/dg29/dg17/dfffeg13/dg16/effffefdfffefdg21/decg11/dg29/bbfffffbf",
  "fffcfffdfbfffffcg29/cg261/efffffff6g11/3fffffffffbfffffffag11/ag11/7fffeg11/bf7g57/bf9",
  "fffffffff9fdfffffffffdfbg27/bbffff9fdg21/dfdg15/dff7ffffd7g56/dfd7ffffffffdg23/dff7g14",
  "9/7ffdff7ffffffffdf77g32/dff7ffffffffdg17/dfffffdf77g136/cbg10/dffffbfbg10/9fffffag11/",
  "ag34/bfbffffdeffffdg23/6efffffeffff77g40/e7g10/77g17/efffffeg26/dff3ffdff7ffffffffbff3",
  "ffffffffbffbg11/7ffffffffdff7g41/7ffdg17/eg18/eg17/eg16/eg11/eefffffeffffbg17/eg150/ef",
  "6g59/7g29/7fffff7g146/dg17/9fffffdg29/dfffffbg23/dfffffdg17/cffeffeffeffffffffcff7ffff",
  "ffffdff7ffffffffdff7ffffffffdfffffdffffffff7g20/eg11/dg110/eg38/df5g35/efffdfdfffff7g3",
  "3/df5fffff7g17/dfffff7g11/7g11/5g29/7g17/dg17/dg155/dg23/3fffff77g16/57ffffdg12/7g16/d",
  "ffffbff"]

/-- Packed bitset 38 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask38 : Nat := sunMask% [
  "g256/cffffeg12/eg52/eg18/dg155/7ffffb3bffff6bg10/bbffff6g34/affffff7bg17/bffff7g29/bbf",
  "ffa27g22/7bfffbag34/ag12/23ffff77g16/eg17/cg10/edg17/dg34/effffffdfffffeg21/dfdg11/17g",
  "22/3fffff33g10/dg41/9bg268/4fffdfbfffdf1fffffffff9fffffffag11/8fffffcg21/9f5g17/2g39/9",
  "f9fffffffff9fdfffdfffffdg29/bbffff9g11/dg29/dff7ffffd7g23/7g14/dg29/dg26/7g16/eg10/b73",
  "g28/73g11/7g17/effffffffbffbfffffeg41/7ffdf77g10/77g44/dg25/77g136/cg10/b9ffffffbg10/9",
  "bffffag11/ag36/bfffffeffff9g23/6efffffeffff77g40/e7g17/eg11/efffffeg26/dff3fffff7fffff",
  "bffbff3ffffffffbefbffdefffffff7ffffffffdff7g26/bg20/3g33/eg17/eg10/bg24/eg11/eg161/e66",
  "ffff7fffffeg60/7g17/7ffff77g14/dffbg14/bbg10/9ffbffdfffffdfffffbbffffdg17/bg11/bbg13/b",
  "fffbfbg14/dfdfffffffffdfbg15/9fffffdg35/bg47/dff6fffefeffff7fffde4g11/77ffffffffdff7ff",
  "dfcfffdg158/eg38/df5g16/eg18/efffdfdg23/5g17/57ffff77g16/4fffff66g10/67g10/5g12/7g34/d",
  "g17/eg154/b9g23/3fffff77ffff9g30/7g16/dffffbff"]

/-- Packed bitset 39 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask39 : Nat := sunMask% [
  "g146/bacffffbb3fffffffffafffffb8fffff95ffffcg27/dffdffbeb9ffff8dfffef3g154/4ffffddg10/",
  "e7g11/dg34/ddffffddfffffdffffccffffe6g18/affff6cffff39ffff79g10/7fffff6ffffffeffffa9ff",
  "ffeag17/affff7bffff7cg10/aaffff2ag21/eeeffffeffffbbg17/7ffffb7affffabffbffag17/7ffffff",
  "ffbb3ag10/a2g22/eg10/eeffffddg10/cdg11/dfffffcg34/dg12/efffffeg257/8g11/9fffff9g29/cg2",
  "9/dg11/8g11/ag23/4fff9cfffffd1g11/9ffffc0g11/8fffbfeg15/bg12/d5g10/ceffffe2g34/dbg11/d",
  "fffdf9fffd9g28/b9ffff9ffdffbbbfffdffffff9g25/bffffd7ffdb99fff9f1fffffffffbbffff99fffff",
  "ffffdfbffffff7g15/bf1ffd9d9fffbbbffdffbfffffffffbf7g16/cffffcdfffb98g21/dafffffbbbffdf",
  "fdffbffbg14/b8f9ffffffffb8a9ffdf89g40/77g16/7g24/7g17/5ffdffdffff7fffdffdffffdg24/afff",
  "ffcffdcfdfffdfbfffffffffefffffcg37/effdff9fffdg11/cfefffefeg16/cffffdfffffdcfffff9g11/",
  "9ffffbaffff9dfffffag22/dfffff9fffffd8g10/98g24/efffcfcffbffbg15/eg25/eg14/bcf8ffffffff",
  "beg17/efag17/2fffcf4ff98f9fffbf1fffffffffeffffd8ffffd9f5g11/3g21/bffffb8g11/ef6fffaf3g",
  "257/7fffc46ffff47ffff7g23/5g11/eg22/dfffffdfffffffeg10/77g16/9bffff77ffbb7ffffb7g10/b1",
  "fffffffffdd55ffbf9dffbg17/bg11/b99dfffffffff9dbfffbb3g16/cfffffffff9ffbffff9bg14/dffff",
  "fdf9bffffffffbffbg14/bffbg10/dg17/abg21/cdfffff4g17/7ffffe6fffddffffdg29/dddg11/effffd",
  "dffffeeg18/efffff5ffbff7g29/5fffffdffbg20/4ffffffffbffcfffffefffff6fffff6g16/e6fffffff",
  "fdccdg15/eg13/5ffdfcdfffff6g15/cfcffffdffffeecfffffffffdd7g22/8fffff64fffff5ffff15g10/",
  "9g11/14g34/5dffff8dg10/aefffff6g154/3g16/91g11/9fffffbg16/9fffffd5fffff5g10/cdffffaff"]

/-- Packed bitset 40 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask40 : Nat := sunMask% [
  "g502/6cffff7dffff7g11/7fffff6g11/eg24/effff7fffff7g11/afffff3g137/eg28/cdg17/cg34/dg12",
  "/efffffeg383/4ffffdffffff1g11/9ffffc0g11/8g34/d7g10/deffffe2g35/bg11/dfffdf9g33/bbg11/",
  "bffffdg37/d7ffdfddfffff5fffffffffbfffff99g11/bg22/bf7ffd9ddfffbbfffdg12/bf7g16/effffeg",
  "29/eg35/ag60/77g16/7g42/5ffdffdffffffffdffdg38/ddg17/efffffcg37/effdffdg15/dfefffefeg1",
  "6/cffffdffffffdfffff9g11/9ffffbag11/ag28/9fffffd8g10/98g24/efffcfcg21/eg40/befcg27/eg1",
  "9/6fffcfcffddfdfffff5fffffffffefffff8g41/bfffff9g13/efffaf7g257/7ffff66ffff7fffff7g83/",
  "77g16/9fffff77ffff7fffff7g11/9g17/9dg20/bg13/bg11/dfffffb7g16/cfffffffffdfffffff9g15/d",
  "g35/bg13/dg17/ag22/cdg23/7ffffe6fffffffffdg29/dddg16/ddffffeeg18/efffffdfffff7g59/4g23",
  "/6fffff7g16/e6ffffffffddfdg15/eg16/dfcdg23/dffffdfffffeg12/7g22/8fffff66fffff5ffff15g1",
  "0/9g47/5g17/aeg177/9g35/bg23/dfffffaff"]

/-- Packed bitset 41 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask41 : Nat := sunMask% [
  "g147/eeffffbfbfffffffffbg12/bdg32/dfffffffbfffffadfffffbg274/bfffff7g17/effffffeffffaf",
  "ffffeag17/affff7g17/baffff6ag28/efffffbg23/7fffffffffbffbg17/7fffffffffb3g12/3g33/eeg3",
  "5/eg53/eg269/bg77/eg35/6g11/3g17/ag11/afffbg31/7g17/7g34/dbg15/dfbg51/dg32/bfffff7fffb",
  "f9fffff1g26/dg26/3ffd9fbfffbfffffffbfffffffffbf7g16/effffdfffff9eg22/afffffffbffffffff",
  "bffbg14/bcf9g14/dfedg119/dg39/cfffffdfbg15/cg37/effdffbg21/efeg21/dg12/bg11/bffffbafff",
  "f9ffffffag34/dag10/dbg24/efffdfcffbffbg41/eg14/bdf8g29/eg17/2fffcf4ffb8f9fffbf3g14/daf",
  "fffd9f5g11/3g21/bfffff8g11/ef6fffaf3g257/7fffc66ffffeg29/7g11/eg22/dg13/eg10/77g16/bbf",
  "fff7fffbfffffff7g11/3fffffffffdf7dffbfffffbg31/bg12/bfffffbg26/bffbg20/dfffffdg11/bffb",
  "g17/bg28/ebg21/cg24/7ffffeefffffffffdg43/effffdg31/5ffbg32/7ffffffffbg38/eg11/7g71/7g4",
  "1/7g22/efffff64fffffdffff75g23/4g34/7fffffeg18/6g240/"]

/-- Packed bitset 42 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask42 : Nat := sunMask% [
  "g508/7bffff7bg10/7fffffeg41/7bg17/bffff2ag33/bbg29/ag24/7fffffffffbbg11/a3g22/eg17/dg1",
  "0/edg17/cg47/efffffeg383/4fff9fffffff1g11/dfffff8g11/8g35/5g11/efffff2g34/dbg11/dfffdf",
  "9g33/bbg16/dffffffdg25/bffffd7ffdb9bfff9f3fffffffffbffffff9fffffffffdfbg22/bf3ffd9fbff",
  "fbbfffdg12/bf7g16/eg10/bg23/bg34/bbfbg10/eg48/7g16/7g45/dfffffff7g36/afffffefffffffffd",
  "fbfffffffffefffffcg37/effdffbfffdg11/dfffffefeg16/cffffdffffffdfffffdg11/9ffffbag11/ag",
  "34/d8g10/d8g24/efffdfeg65/eg29/eg17/6fffcfeff99fffffbf7fffffffffeffffd8g41/bfffff8g13/",
  "7fffaf7g257/7fffc66ffff7g64/dg24/77g16/dbffff7fffbf7ffffb7g11/1g15/bg23/bg12/9bg10/ddb",
  "fffbfbg16/cfffffffff9g23/dg35/bg13/dg40/cdg23/7ffffeefffffffffdg80/7ffbff7g77/efffff7f",
  "ffff6g26/dddg16/eg16/dfcg22/efeffffdfffffeg12/7g22/8fffff66fffff7ffff17g10/9g47/5g17/a",
  "g247/"]

/-- Packed bitset 43 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask43 : Nat := sunMask% [
  "g148/efffffb7fffffffffbfffffbafffff95g40/bffffffdfffff7g154/5fffffdg11/7g11/dg34/dffff",
  "fddg10/effffff6g18/bffff6cffff7fffff7g17/effffffeffffedg23/eg22/afffff7bg148/eg17/dg11",
  "/dfffffcg47/efffffeg257/8g11/dfffff9g29/cg53/eg23/4g11/1g11/9fffff8g11/ag35/7g17/6g138",
  "/bffffd7ffdfddfffff1fffffffffbfffff99g11/bg24/3ffd9f9fffbbg16/bf7g16/cffffddfffffeg22/",
  "afffffbfbfffffdg21/cf9fffffffff8fffffffdg41/7g16/7g42/5fffffdg11/dffffdg33/dffffffffbg",
  "15/cg37/effdffdg21/efeg21/dffffffcfffff9g11/9ffffbaffff9dfffffag28/9fffffd8g10/98g24/e",
  "fffcfcg62/bcf8fffffffffeg17/eg19/efffcfcffdffdfffff7g15/affffd9f5g33/bfffff8g11/efefff",
  "af7g262/46ffff4fffff7g23/5g48/eg10/77g16/9fffff77ffff7fffff7g11/9fffffffffdf55ffff9g21",
  "/bg13/9g11/dffffff3g16/efffffffffdfffffff9bg14/dfffffdf9bg29/bg10/dg17/ebg21/cdg23/7ff",
  "ffeefffffffffdg29/ddg17/ddffffeeg18/efffff5fffff7g29/7g53/6fffff7g16/eeg46/eg22/efefff",
  "ffffffeeg12/7g22/8fffff64fffff5ffff15g10/9g11/94g35/dffff8g259/"]

/-- Packed bitset 44 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask44 : Nat := sunMask% [
  "f44a02fffffffd820bf40242fffffff51333fffffff51313f5021fff2f22f6222ff40347f40282ffffffff",
  "622af66f22fffffff44676f402f2f55313g241/c4f22fffffffd0f03fc0ff2fffffff54f03fffffffd1f13",
  "f40f02f40f32f40f03fc0f4bff0f02f40f02f62f2af72f22f40ff2f44f56ff0f02f51f13f6f22affffffff",
  "f22af6f26afffffff7f223g13/6f223f6ff22f6f263f7f373f7f222f6f3a2f6f2aaf7f622g13/7f7f3f7f7",
  "7ff55f06g25/57317g13/40246f53f3ffc020ff40f4ffe2226f60206f5371ff6f226f402f7f44ff7f6f606",
  "f55f17ff620ffffffffd220fff224ffffffff5a2fffffffffd331ff4220fff2f2ff53f1ff4224ff4220ff4",
  "220ff5331ffffffff4a2fff5665ff42a2ff577ffffebaafffffffd8a8afc8ffafffffffd9a8bffffffffbb",
  "bbffaaaffc8ffafccf8bff8acffc8b8afd9f9bfcaa8afffffffd9bfffffffffc8a8afdfb9bfff22g10/22g",
  "16/22g10/33ffffe2g10/22ffff26ffffaaffff22ffff22ffff22ffff3fffff6fffff26ffff73ffd5313ff",
  "ffffff3333fdbbdbfffffff5f313fffffff733f7f557d7f51f33fffffff51373f59313f51b17f5f75fff33",
  "3ff51bf3f5f757f51313f51313f4560ffffffffd060ff42f4ffffffff7460ffffffff517fff6060ffccfaf",
  "f4060ffcf64fff060ff4064ff4260ff6262ff557ffff46fff40e2ffd9f9ffdca9ag13/51252fffffff50f1",
  "3fffffff73333fffffff50f32ff021g14/70212f53afaffaabffd02f2f54676f502f2f55757fdd75ffffff",
  "ffd5757fd5757g19/d57d7fdd75ffd5f77ff7f57fffffffd7f57fd5757fd775fff77f7fd5fffff77f7fdd7",
  "dffd5757f67322ffffffff6766febbeaffffffffabafffffffff3333f62bf2fe7f66f6232bfea363f62322",
  "f62322ff332afffffffebffaf66f76f62f32f73333ff6262ffffffff0242ff0242ffffffff0223ffffffff",
  "1353ff0282ff1f2fff020fff0243ff1a92ff12f2ffaa8fff6666ff06f3ff6656ff8e8bff1313ff420ag25/",
  "51203fffffff7b333f422f2f40f22f482f3f40243fffffff40202f6220ef72226f402f6f557f7fc8a8ef51",
  "333f4f302fffffffdf342f4f362fffffff5f3fbg10/17f5f302f4ff22f4f30ffffffff4f302f4f302f4f75",
  "efffffff6f3f2f4f756f5ff13f5f3f3g14/6362f6f272fffffff76263fffffff77373f66262fffffff6626",
  "7f6e263f662e2f77373f6626af66272fef2f6f66f76f66262f77373f66213fffffffd0213f48f53fffffff",
  "58233fffffff51313f48213f6af33f4821bf402f3f44657f62233fcea9bf622bbf402f3f66677f40213fd1",
  "31ffddafafffffffd9ffag13/d9afbfffffff557fff412fbf45ffaf412fbf412ffff1ffaf412fef432fef7",
  "b2faff16fafffffff412faf593fbf4f6c6fffffffdcedef44646fffffff76767fffffffddfdff4464ef44f",
  "f6f44647f54657f66666f44646f4664ef66666f447f6fffffff44e46f55757ff6382fffffffd4302f44772",
  "fffffff54b03fffffff553f3fffffff4cf26f4f307f44343f55313f44322f57b5bfffffff643faffffffff",
  "4352f55757f6f2f2ffffffff96f2f602f2ffffffff22f3fffffff713f3f60af2fe8ff2f602f3fffffff606",
  "f2f702f2f773fbf622f2f602f2f64ef6fe02f2ff13f3f7df1fffffffff931fff9bfffffffff7d75fffffff",
  "f7931ff7931ff79f3g10/75ff7931ff7931ff7f75fffbbbff793ffffd75ff7931ff7931fff62f2fffffffd",
  "02f2f402f2fffffff50ff3fffffff513f3f446fff44ff2f402f3f452f3f402faf402f2f432fafffffff402",
  "f2f4f6f7f7a2f2f5f3f3fccb8afffffffdf302f40352fffffff72323fffffff5ff13f4f302f42f22fc030b",
  "f40743f4f3f2fc4302f4238ffffffff543faf44756fc0f02fd131bffe203fffffffd8a8g15/aaabg14/a34",
  "3f48f23f49247f59353f58213f6aa2bf5b31ff7b333f482f3f4c657f48203f59f33ff5g10/d1f0ff43f4ff",
  "ffffff5ff0ffffffff51f9ff55f3ff6ff2ff55fdff41f4ff43f0ff49ffffc7f0ff7ff6ff45ffff45f5ff41",
  "fcff51f1ffeefaffffffffdff8ffcafcffffffffdaf8ffffffffdbf9ffcaf8ffdbfbffcefdffcafcffcaf8",
  "ffcaf8ffcaf8fffaffffcfffffcefdffcaf8ffdbf9ff55313g13/513dbfffffff51313g13/51313f51f37f",
  "fffffff135ff55757f51393f7331bfffffff733f3ff5757ff9b9bfd1b13"]

/-- Packed bitset 45 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask45 : Nat := sunMask% [
  "f44202fffffffd0203f40242fffffff51333fffffff51313f5021fff2f22f6222ff40343f40202ffffffff",
  "222af62f22fffffff44676f402f2f51313g241/44f22fffffffd0f03f40ff2fffffff50f03fffffff51f13",
  "f40f02f40f32f40f03f40f43ff0f02f40f02f62f2af72f22f40ff2f44f56ff0f02f51f13f6f222ffffffff",
  "f222f6f262fffffff7f223g13/6f223f6ff22f6f223f7f373f7f222f6f322f6f22af7f222g13/7f3f3f7f7",
  "77f55f06g25/53317g13/40206f53f37f40207f40f4ff62226f60206f5331ff6f226f402f7f447f7f6f206",
  "f51f17ff620ffffffffd220fff224ffffffff522fffffffff5331ff4220fff2f2ff53f1ff4224ff4220ff4",
  "220ff5331ffffffff422fff5665ff4222ff577ffffebaafffffffd8a8afc8ffafffffffd9a8bffffffffbb",
  "bbffaaaffc8ffafc8f8bff8acbfc8b8afd9f9bfcaa8afffffffd9bfbfffffffc8a8afdbb9bfff22g10/22g",
  "16/22g10/33ffff22g10/22ffff26ffffaaffff22ffff22ffff22ffff3fffff6fffff22ffff33ff55313ff",
  "ffffff3333fdbbdbfffffff5f313fffffff733f3f55757f51f33fffffff51373f51313f51313f5775ff733",
  "3ff513f3f5f757f51313f51313f4560ffffffffd060ff42f4ffffffff5060ffffffff517fff6060ffc8faf",
  "f4060ff4f64fff060ff4060ff4260ff6262ff557ffff46fff4062ffd9f9ffdca9ag13/51252fffffff50f1",
  "3fffffff73333fffffff50f32ff021g14/70212f532faffaabff502f2f54676f502f2f55757fd575ffffff",
  "ffd5757fd5757g19/d5757fd575ffd5f77ff7757fffffffd7757fd5757fd775fff77f7fd57ffff77f7fd57",
  "57fd5757f67322ffffffff6766febbeaffffffffababfffffff73333f623f2f67f66f62323f62363f62322",
  "f62322ff332afffffffebbfaf66776f62f32f73333ff6222ffffffff0202ff0242ffffffff0223ffffffff",
  "1313ff0202ff1f2fff020fff0243ff1212ff12f2ffaa8fff6666ff02f3ff6656ff8a8bff1313ff4202g25/",
  "51203fffffff73333f422f2f40f22f402f3f40243fffffff40202f6220af72222f402f2f557f7fc8a8af51",
  "333f4f302fffffffdf302f4f362fffffff5f3f3g10/13f5f302f4ff22f4f30ffffffff4f302f4f302f4f75",
  "efffffff6f3f2f4f756f5ff13f5f3f3g14/6362f6f272fffffff76263fffffff77373f66262fffffff6626",
  "3f66263f66262f77373f6626af66272f6f2f2f66f76f66262f77373f46213fffffffd0213f40f53fffffff",
  "50233fffffff51313f40213f62f33f40213f402f3f44657f62233fcaa9bf62233f402f3f66677f40213f51",
  "31ffddafafffffffd1ffag13/d9afbfffffff557fff412fbf41ffaf412fbf412ffff1ffaf412faf432faf7",
  "32faff12fafffffff412faf513fbf4f646fffffffdcedef44646fffffff76767fffffffddfdff44646f44f",
  "f6f44647f54657f66666f44646f4664ef66666f447f6fffffff44646f55757ff6302fffffffd4302f44372",
  "fffffff54303fffffff553f3fffffff44f22f4f303f44343f55313f44322f5731bfffffff643f2ffffffff",
  "4312f55757f6f2f2ffffffff12f2f602f2fffffff722f3fffffff713f3f602f2f60ff2f602f3fffffff602",
  "f2f702f2f733fbf622f2f602f2f646f6f602f2f713f3f7d31fffffffff931fff9bfffffffff7d75fffffff",
  "f7931ff7931ff79f3g10/75ff7931ff7931ff7f75fffbbbff793fff7d75ff7931ff7931fff62f2fffffffd",
  "02f2f402f2fffffff50ff3fffffff513f3f446fff40ff2f402f3f412f3f402f2f402f2f432fafffffff402",
  "f2f4f6f7f722f2f5f3f3fccb8afffffffdf302f40352fffffff72323fffffff5ff13f4f302f42f22f40303",
  "f40343f4f3f2f40302f4230ffffffff503f2f44756f40f02f51313ffe203fffffffd8a8g15/aaabg14/a30",
  "3f48f23f49203f59353f58213f6a223f5b31bf7b333f482f3f4c657f48203f59f33ff5g10/d1f0ff43f4ff",
  "ffffff5ff0ffffffff51f1ff51f3ff6ff2ff55f5ff41f4ff43f0ff41ffff43f0ff7ff2ff45ffff45f5ff41",
  "f0ff51f1ffeefaffffffffdff8ffcafcffffffffdaf8ffffffffdbf9ffcaf8ffdbfbffcefdffcafcffcaf8",
  "ffcaf8ffcaf8fffafbffcfffffcefdffcaf8ffdbf9ff55313g13/51353fffffff51313g13/51313f51f33f",
  "fffffff135ff55757f51313f7331bfffffff733f3ff5757ff9b9bf51313"]

/-- Packed bitset 46 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask46 : Nat := sunMask% [
  "fffa3effffffffceeffffag30/3g10/e2fff5f6fffcbg10/6beeff7f2fffffffff7ff7g256/6g11/6g17/2",
  "g17/3g29/ag11/2g11/7g16/bbg10/77ffff37g11/bg17/3g17/7fffffbfffffbffff7g154/6fcffffffff",
  "f6fdfffffdfffffffffag11/3f9fff6fafffafbfffff9fffbfffffafafffaf8fff3fdfffffffffafffffef",
  "dg17/bg10/eeg27/bbbfffefafffaffeffffdfffaedfff8fafffffffffaeceffffffffdg145/1g10/77fff",
  "fbdg47/7ffff33ffffb9ffff77fffff7g10/77g16/73g11/6fffff6g11/3g10/7ffffffag10/eaffff67ff",
  "ff62g10/72g10/7fffff6g16/effeg15/bg10/bg11/33g10/bg23/abfffffbfeffffffff23feg20/dfdg17",
  "/dg33/dg19/7g11/dfff7ff7ff5fffff7ff7g14/73f7ffffffffe7fffffbg10/ag11/3g18/3g10/b3ffffb",
  "bfffff7g10/bfffff6ff7g14/6e67ffffffff46fffffeefffffffffeg11/df7fffffe7ffdffffff66g15/d",
  "effffeeefffeff7ff4effff6677g15/62eg28/3g10/37fff7ff7ffeffefffaf7ffeeeg15/62aeff6f27ff6",
  "2feg21/3f6fffffffff74fffff6g23/1fffff2fffffbefff30g10/3bffffb8ffff75g12/eg33/7efffff7g",
  "41/67fff6f7fff6g11/eeefffff7fff6feff7ff6g16/1g17/dg22/37ffffff7fffffffffb9ffff7f7fff77",
  "ffffbbg11/bg10/777g14/dffeg26/bg11/5fffff7ffffffffeffffffff5fffff9fffff9fffff3ffeffbff",
  "fff1g24/edefffffffffedffffe4fffffffffef6fffffffffdfdfff7f6efffffeffffffff5757ffe67fffc",
  "eefff766eg11/eg20/eff6ffffffffef6g17/3g21/effefffff7ffef67ffffffffefafffff7fffffffffef",
  "feg140/df1g11/dg15/dg11/931g11/bg11/5fffffffffdfdffff7ffffbg12/7g16/62f6ffffffff4effff",
  "fbg10/8g11/13g10/cffffff2f7ff56f7ff9bffffcafffff2feg15/eg150/cg35/6fffffeffff64g10/37f",
  "fffaffffff5g10/6fffff75g15/5g11/5f4fffff6g11/2fffffffff1f9g21/1f4fffbfafff9fffff7f2g15",
  "/7f5g135/7337g15/bg10/9fbg15/7f37ff9g11/5fffffd77fffffffff3bbfffffffff33ffffff7g13/"]

/-- Packed bitset 47 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask47 : Nat := sunMask% [
  "ffffbfffffffffdfeffffeg41/eafff5f6fffdg13/efff7g271/7g11/6g17/2g17/3g29/bg41/bg17/7g29",
  "/3g17/7fffffbfffffbg161/dg11/dg15/eg11/3f9fff7fbg11/bfffbfffffffafffefdg15/bg265/5g11/",
  "7fffffdg47/7ffffbffffff9ffff77g16/7g18/3g11/6fffff6g22/7ffffffag10/eaffff67ffff62g10/7",
  "2g16/6g46/bg11/33g35/bfffffbg10/23feg20/dg19/dg53/7g15/7fffff5fffff7g20/7ffffffffeg48/",
  "3g16/bbg16/bfffff7ff7g14/7f77ffffffff4ffffffeg10/eg11/df7fffffeg10/66g15/defffffeeffff",
  "fffffcfffff66f7g16/bg29/3g10/77fff7g12/affffeeg17/2ffff7fffff63g36/4fffff6g23/1fffffag",
  "11/2g17/9fffffdg173/dg22/37ffffff7fffffffffbbg10/77ffffbbg22/7f7g14/dg29/bg11/5g23/dff",
  "fff9fffffdg43/dg11/dfffff6g11/6fffffffffdfdfffff6g15/5f57ffff7fffcfffffff6g12/eg23/7ff",
  "ffffffef6g17/bg30/7ffef67ffffffffefbfffff7fffffffffeg145/1g11/dg27/9f1g23/5fffffffffdf",
  "dfffffffffbg29/7ff7ffffffffdg17/bg11/33g17/affff56f7ffbbffffdafffff2g17/eg256/5g11/5f4",
  "fffff6g11/2fffffffff1f9g21/1f6g17/2g15/7g167/bfbg17/bg21/dg12/bbfffffffffbbg20/"]

/-- Packed bitset 48 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask48 : Nat := sunMask% [
  "g496/7ffffb7g11/bg17/3g23/bfffffbg159/efdfffffffffefdfffffdg41/bfffffffffefffffaf8g21/",
  "efdg28/eeg35/ag21/cfag10/eefffffffffdg265/7g11/7fffff6g11/3g10/7ffffffag10/eag10/72g10",
  "/72g63/bg11/b7g34/bg17/bg23/dg19/dg65/dg18/7g26/e7fffffbg10/ag11/bg18/3g11/7ffffbbffff",
  "f7g10/bfffffeff7g14/ee67ffffffffc6fffffeg10/eg11/df7fffffe7g10/6g15/defffffeeffffff7ff",
  "ceffffe6f7g15/eg30/bg28/eg24/bfffffffffeefeg23/6g10/4fffff7g23/1fffff2g11/2g11/bfffff8",
  "fffff5g46/7efffff7g41/67fffffffff7g19/7fffefeg40/dg22/37ffffff7fffffffffbbg57/dffeg38/",
  "dg29/dfffff9g11/bg31/defffffffffedfffff4fffffffffef7g11/dffffffeg20/e77fffeefffff6eg12",
  "/eg23/6g28/3g30/7g22/7g12/eg142/dg27/dg11/939g33/dfdg22/7g17/6f6ffffffffdefffffbg10/9g",
  "11/b3g17/2f7ffffffffdfffffdafffff2g17/eg256/dg11/df4fffff6g11/2fffffffff9f9g29/ag29/5g",
  "136/777g15/bg30/37g20/dg13/bfffffffffbbffffff7g13/"]

/-- Packed bitset 49 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask49 : Nat := sunMask% [
  "fffbbfffffffffeefffffeg46/7fefffeg13/efff7fag12/7g256/eg89/bg28/bbg47/bg29/bg161/eg11/",
  "dg35/afffafbfffffbfffbfffffafefffaf9g15/afffffffdg17/bg11/eg39/effeg10/dfffcg12/ecffff",
  "fffffdg277/efffffeg22/7ffffffag10/eaffff6fffff7eg10/7ag33/effeg26/bg11/37g10/bg23/bg17",
  "/27feg110/7g30/3g10/e7g47/3g16/bbg16/bfffffeff7g14/6eg10/4g17/eg11/dffffffff7g26/defff",
  "ffeffffefffffcfffffe6f7g15/6bg29/bg10/7g10/effefffaffffeg23/7fb7ff63feg34/cg29/9fffffa",
  "ffffffeffffag17/dfffffdg46/7eg47/e7g29/7g46/dg22/3fffffff7fffffffffbbg10/7g18/bg30/eg3",
  "8/5g14/effffffffdg11/dg11/bg32/eg10/dfffffcfffffffffefeg11/dffffffefffffeffffffff7fd7f",
  "fefffffefffffffeg33/effeg50/effefffff7fffff7ffffffffefbg15/eg145/bg27/dg11/939g11/bg11",
  "/dfffffffffdfdfffffffffbg12/7g16/62feffffffffceg16/8g11/13g10/cffffffaf7ff56f7ff9bffff",
  "cafffff2g17/eg256/7g11/5fdg17/bfffffffff1f9g21/1g11/9fffffffbg17/dg189/dg17/dg45/"]

/-- Packed bitset 50 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask50 : Nat := sunMask% [
  "g501/37g11/bg17/3g23/bfffffbffff7g154/7fdg11/dfffffdg21/3f9fffffbg11/9g11/afffffcfffff",
  "dfffffffffbfffffffdg377/7g11/6fffff6g11/3g10/7ffffffag10/eag10/62g10/72g16/6g35/bg10/b",
  "g11/33g35/bg16/3bfeg20/dfdg17/dg69/7ff7ff5fffff7ff7g15/7f7g15/bg41/3g10/b7ffffbbg16/bf",
  "ffff7ff7g14/7f77ffffffff5ffffffeg22/df7fffffeg10/66g15/defffffeeffffff7ffdeffff7677g46",
  "/bg10/bg17/bg35/ag23/7g12/4fffff6g23/1fffff2g10/30g10/7bffffb8ffff7dg47/efffff7g41/67g",
  "21/efffffff7fffefeg40/dg22/37ffffff7fffffffffb9g10/77ffffbbg22/777g14/dg29/bg11/7g29/9",
  "fffffdg17/1g25/dg11/dfffff6g11/6fffffffffdfdfff7f6g23/7fffdfefffffeg12/eg23/7g10/6g17/",
  "3g30/7g16/afffff7g12/eg142/dg11/dg15/dg11/9f9g33/dfdg39/77f7ffffffff5ffffffbg10/9g11/3",
  "3g17/2g10/bfffffdafffff6g17/eg197/6g11/7fffffag17/eg22/5g11/5f4fffff6g11/2fffffffff9f9",
  "g27/bfag29/5g135/77f7g15/bg10/9fbg15/7f37g20/dg13/bfffffffff7fffffff7g13/"]

/-- Packed bitset 51 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask51 : Nat := sunMask% [
  "g483/eeg10/e2ffffa6efffffffffe2g17/6bfffffbg16/2bfffffffffaffffff7bg22/7fffdf4g28/b37g",
  "14/effeffff3fffff8fffcfcfffef27g21/bffffcfffffff46ffdf1fffeecfffffffffef8fffaacg10/ag1",
  "0/bb9g11/bfffff9fffffffffefffffffdg16/affffefdfffefefffffffffefefffffffffca8bfffffbg21",
  "/bbbffeeaffffffbfffffbffcfcfffcf8fffdfdffffafbg20/cecffffb9g17/2g17/2g10/bg18/eg11/eff",
  "fffeg11/7ffffbg12/6fffff3g124/e6fffffffffeeffffaf6fffffffffee2g17/ag11/afffffefffef6ff",
  "fef6fffeeffffbf7g17/7fffffffffdfdg27/bf97ffffffffbbf7ffffffffdfb7g23/7ffbbffffbfffffbb",
  "g13/7ffdfd7ffdfdfffffffffdf57ffdf57g28/7g24/7ffdf57g23/7ffdfffffdf57g14/eff6ffbbg10/ab",
  "g10/bbffffeff2fffff7fffbffffeffffffff3fffff7fffffeffffffffbffaffeff6g11/3ffff77g14/df7",
  "7ffffffffdff7ffffffffdf7ffffff7g26/dff7g23/7ffffffffdf77ffcedg27/bf9bg15/efaffdfbbffff",
  "fbffcfdg15/effeffbfffffbg11/cedfffdfbfffff67g10/47fffbf2fffffffffbfbg10/1fffff2fffff37",
  "fffbag11/03ffff77g15/bfbffff56ffff57fffbfbg16/66ffff76fffffffffeeg29/e7ffffe7fffff7fff",
  "f77g11/7fffefeffff76g16/dfffffffffdb13ffdf53ffffffff9bf3ffffffffbbfbffff33ffff77ffffff",
  "ffdff7ffdfdfffff77g11/bg14/dff7ffdf5g93/bg32/7ffffffffeefeffeef6ffffffffeff7g14/eefeff",
  "fff7fffff7fffff7ffeff7ffeef7fffefeg11/effffffffeffefffff7ffffe7g17/2fffffffffb33g27/bf",
  "7g10/33fffff7g17/ag10/76ffff77g124/dg11/9g27/9b9g27/dfdfffdfdg21/dfffffdfdfffdbffffeg1",
  "1/cffaffebfaffffffffcff3ffffffffdff3ffffffffdff3fffbf3ffdff7ffdffbffcff7fffffag20/eff6",
  "fffbf3ffffeg10/baffffffbfffffffffbabg16/aeffffbbfffbeg12/bffffeffffbg11/bfbfffffeffffe",
  "ffffbbbfffe6g47/67ffdf77ffffc7ffdfdfffff77fffeg22/deffffde57ffff77g14/df0fffbf4g11/0ff",
  "fffffff9f9g21/dfffffff1g29/7fffffcfffdf9g125/57g15/bfbg28/33ffff77ffffffffdfffffdf57ff",
  "dfd7fffffbg11/bffff57ffdfdffffb53"]

/-- Packed bitset 52 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask52 : Nat := sunMask% [
  "g496/3ffffb7g11/bg17/7g23/bg10/bffffff7g27/df4g29/77g22/7fffffcfffcfcfffef6g45/eecffff",
  "fffffef9fffefeg23/dg17/9fffffffffefffffffdg16/affffefdg15/efefffffffffda8g34/eag15/efd",
  "fffcf8fffdfdffffag48/bg17/3g10/bg48/7ffffbg143/e6fffffffffefffffef6g11/3g17/ag11/ag11/",
  "6fffffffffefffffbg29/dfdg27/bf9fffffffffbg11/dfbg27/bfffffbfffffbg23/dg11/dfd7ffdfdg57",
  "/dfdg24/7g152/dg11/dff7ffffffffdf7ffffff7g26/dg26/7g14/cedg29/bg21/dg11/cfdg15/effeffb",
  "fffffbg25/e7g10/47fffff6g22/1fffff2fffff3fffffag11/8g29/56g28/66ffff76g41/7fffff7g23/7",
  "fffefefffff6g16/dg10/b17ffdfdfffffffff9ff7ffffffffbbffffff37fffff7ffffffffdff7g140/bg4",
  "2/efeffeff6ffffffffeff7g15/efefffff7fffff7fffff7ffefffffeefffffefeg11/eg22/e7g17/6g10/",
  "77g29/7g35/eg142/dg11/bg27/9b9g27/dfffffdfdg21/dg17/eg11/cffeffebfeffffffffcff7fffffff",
  "fdg11/dff7fffbf7ffdg11/cffffffffeg45/bg37/efffffffffbg23/bg11/bg23/e6g47/6g11/cfffdfdf",
  "ffff7ffffeg22/dg29/df9fffff5g11/1fffffffff9f9g21/dfffffffbg29/7g137/57g15/bg30/bfffff7",
  "7g14/df5fffdfdg23/5g13/"]

/-- Packed bitset 53 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask53 : Nat := sunMask% [
  "g502/7g11/7g17/7ffffffbg16/7bfffffffffbffffff7bg22/7fffff7g28/b37g14/efffffff3ffffffff",
  "fefefffff3g35/e7ffff3fffffdg11/bffffedg10/bg12/dg17/9g17/dg16/affffefdg27/da8bg41/bfff",
  "ffbffefdfffdf9fffffdg28/ecg251/7fffffffffeeffffff6fffffffffef3g17/ag11/ag11/7fffffffff",
  "eeffffbf7g27/dfdg27/bf9fffffffffbg11/dfbg27/bfffffbg23/dfdfffdg11/dff7ffdfd7g53/7ffdfd",
  "7g23/7ffffffffdff7g152/dff7ffffffffdf7g33/dff7g23/7ffffffffdf77g136/cffffffeg11/bg10/9",
  "fffffag11/ag41/deffffdffffffbg16/6effff76g46/e7g10/77g15/efeffff76g26/dff3ffdff7ffffff",
  "ffbff3ffffffffbffbg11/7ffffffffdff7g11/7g11/bg17/7ffdg95/bg152/7g17/6g41/7g11/7fffff7g",
  "17/eg17/7g164/9bg28/dfffffdg35/dg17/cffeffeffeffffffffcff7ffffffffdff7ffffffffdff7ffff",
  "ffffdfffffdffffffff7g51/bg19/bg23/bfffbg13/bg21/bfffffffefffffffffbfbffff7g59/cfffdfdf",
  "ffff7ffffeg22/dfffffdf5fffff7g17/dfffff5g11/7g11/dg29/7g29/7fffffdg131/57g46/bfffff77g",
  "16/57ffffdg29/dfffffff"]

/-- Packed bitset 54 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask54 : Nat := sunMask% [
  "g496/7ffffb7g11/7g17/7bfffffbg34/7bg28/5g29/77g22/7g17/7g47/dfffffffffefbfffbadg23/dg1",
  "7/9g17/dg16/affffefdg27/da8bg41/bffffffffefffffdf9fffdfdg53/bg17/3g10/bg53/bg144/7ffff",
  "fffffefffffbf6fffffffffef2g17/ag11/ag11/7fffff6fffeeffffbg29/dfdg27/bfb7ffffffffbg11/d",
  "fb7g32/bg29/dg11/dfd7ffdfd7g56/dfdg24/7g152/dg11/dff7ffffffffdf7ffffff7g26/dg26/7g136/",
  "7g11/c7fffff2g11/bg10/1fffff2ffffff7ffffag11/3fffff7g23/56g28/6effff76g41/7fffff7g10/7",
  "g12/7fffefeg32/df17ffdf53ffffffffbff7ffffffffbfffffff33ffff77g11/7g23/bg116/bg41/effef",
  "feg11/eg18/efeg26/eeg19/eg23/7g17/2g39/bf7g35/ag142/dg11/bg27/9b9g27/dfffffdfdg21/dg29",
  "/cffeffeffeffffffffcff7ffffffffdg11/dff7fffff7fffff7g63/bbffffffbg10/abg16/eefffffbfff",
  "beg17/effffbg11/bfbg70/7g11/dg11/7g27/dg29/df9fffbf5g11/3fffffffff9f9g29/bg29/7g137/57",
  "g52/77g16/5fffffdg23/dg13/"]

/-- Packed bitset 55 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask55 : Nat := sunMask% [
  "g495/eaffffe6eg10/ag17/6g23/bg10/affffff7g59/77g22/7fffffefffefffffff77g34/67g22/affff",
  "eeg21/bb9g17/9g17/dg16/affffefdfffffeg21/cecg33/eeag15/efdfffdf9fffdfdg27/efeg261/eeff",
  "ffff6fffffffffee3g17/ag11/afffffefffff7fffffffffefffffbf7g17/7g39/bf9fffffffffbbg10/df",
  "bg27/bbffffbg41/dfd7ffdfd7g53/7ffdfdg51/eff6g26/bbffffeffffffff7fffbffffeffffffff7g11/",
  "eg17/eg44/dff7ffffffffdf7g33/dg107/dg23/bfffffbg11/eg25/cffffffeg22/9fffffafffffbffffb",
  "ag11/dg29/deg28/6effff76g46/e7fffff7g17/7fffefefffffeg26/dbf7ffdg11/9ff7ffffffffbbg13/",
  "7ffffffffdff7g41/7g98/bg44/effeg11/eff7g14/eg14/7fffff7fffff7ffeg20/effffffffeg32/6g10",
  "/7g30/7g10/77g23/eg11/7g142/9g27/9g29/dfffffdfdg51/dffefffffeffffffffdff7ffffffffdg11/",
  "dff7ffffffffdfffffdg38/7g21/bg47/bg35/bfffffffeg68/df7fffffc7ffdfdfffff77fffeg30/77g22",
  "/0fffff4g11/0g11/9g29/bg35/eg179/3fffff77g14/df57ffdfdg37/"]

/-- Packed bitset 56 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask56 : Nat := sunMask% [
  "fffb3fffffffffe6fffff2g29/77fff6f6fffffffffe76fff6g11/6fafff6f2g11/7g257/6eg17/eg34/7g",
  "11/eg17/7fffff7g11/7g16/bbg11/7ffffb7g11/37g16/77fffff7fffbffffff77fffbffffffbffffbbff",
  "fff77g26/5f4eg26/7f77g15/eeeff7f7ffff66fff4f4fffe76fffffffff775g10/7ffffcg17/66cffffff",
  "fff6fdfff22dg28/6afff2fbfffffbffff6ffff63ffff228g16/3ffffefdg17/bfffffffffdecg34/eafff",
  "fffeffffefffcedfffcfcfffdf9fffeaaeffffffffdg24/abg10/7g18/3g10/3fffffeg11/77g16/2bffff",
  "67fffff3ffff3fffff6g137/e6fffffffff6f7fff2f6fffffffff6f2fffffffff77ffffffafffefaffffea",
  "ffff66fffe76ffff77fff262fffag29/cg29/2ff7ffffffff37g10/8g23/8g11/bfffff07g22/dg17/5fdg",
  "33/5ff7g14/7g13/dfff7g14/7g134/6a66g14/8a6effffffff0ff7ffffffff137ffffea6g10/2g10/bfff",
  "f13ffffaaafffef67ff0fffffe6f6g14/de9g29/bg21/cffefffeffffcfdg15/efdeffffbfffcffeg22/66",
  "g10/4ffffff6g22/1fffff2fffff36ffff2g11/5fffff0fffff5g45/776fffff76g27/eeefffffffff777f",
  "ff677ff73ffff777ffffbffff7ff7fff3feg21/bg10/df5fff9fdfffffffff9f37ffffffff337ffff737ff",
  "ff77ffffffff5ff7ff577g15/7fbfff5g26/eg38/7g11/7ffeg20/3fffff7fffffbg31/ceffffffffeedff",
  "f6f46ffffffff6f77g15/6feff6ff6fff777ff7757ff677fff667ffff64eg11/eg21/3f6g15/7f6g10/37g",
  "23/6fffbf7fff777g15/b7g12/eg140/df1g11/7ffffbg10/df5fffffffff939ffff7ffffbf3g10/75fffd",
  "7ffff931fffffffffbg11/dg17/6bf6ffffffffcfffff23f6ffffffff0ff7ffffffff1g11/4ff7fffbf7ff",
  "57f7ffffffffcbfffff3g10/33g23/baeg15/bfeg10/ag17/aeffffaefffbeg10/bfffffbaffffbag10/bf",
  "eg69/777ffbf37fff777ffdfdfffd35fffbbbfffbf1g15/dg17/7g11/dfdfff3f5g11/3fffffffff9f9g21",
  "/5g11/9fffff7f1fffffffff5fffffff5g135/7757g14/dfdg33/7f77ffffffff5fffff575fff5fffff7f5",
  "fffffffff77fffff75g13/"]

/-- Packed bitset 57 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask57 : Nat := sunMask% [
  "fffbbfffffffffeefffffeg34/efeg15/6g11/6fefff7fag269/eg118/bbg29/bg47/bffffbbg33/7feeg2",
  "9/7g16/eefffffffff6efff6fffffefefffffffff77dg15/dg19/efffffffff7g37/afffafffffffbfffff",
  "ffff6fffffaf8g21/efdg29/eg35/effffffeffffffffeeffffcg11/eeeeffffffffdg283/eg11/bg17/ag",
  "10/eaffff6ffffffeg10/7ag63/bff7ffffffffbg11/9g23/8g17/07g94/7g17/7g149/6efeg26/eff7fff",
  "fffffdffffffff6g26/dfffffeeffffefffff4fffffeeg17/ebg29/bg21/effefffeffffeg20/effffbfff",
  "effeg22/eg11/cffffff7g22/9fffffaffffffeffffag17/cfffffdg46/7g49/7ffffffff7g17/7ff7g46/",
  "dg12/7fffffffffbfffffff7g40/bg30/eg53/eg26/7fffffbg32/eg10/dfffffc7ffffffffeg20/efffff",
  "efffff7ff77f7ff6fffffeffffff7eeg35/eg29/7g23/efffff7fffff7g172/bg27/dfdfffffffff9b9g11",
  "/bg21/dfdfffffffffbg11/dg17/6bfeffffffffcg17/8ff7ffffffff9g11/cffffffbf7ff77f7g15/3g27",
  "4/7g11/dfdfffffdg11/bfffffffff9f9g21/7g11/9fffff7f9g17/dg207/5g11/7g11/77g20/"]

/-- Packed bitset 58 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask58 : Nat := sunMask% [
  "g496/7ffffb7g29/7g17/7g23/7g29/7g30/7g15/effffff7fffffefffff7fffff7g57/efffffbadg28/eb",
  "fffbfbfffffbffffeg10/eedg16/bffffefdg27/dfcg51/efffffdfffffdfdg82/bg48/bffffbg144/7fff",
  "ffffffefffffff6fffffffffefeg17/ag11/affffeffffff7fffff7fffeeffffag62/7g20/9g35/bfffffb",
  "g41/dfdg84/7g152/8aeeffffffffcff7ffffffffdbfffffee6g26/dfffffaaffffef77ffeffffffff6g13",
  "6/7g11/cffffff6g22/9fffffafffff77ffffag11/5fffff5g53/6fffff76g41/7g16/7g12/7fffffeg32/",
  "df5fffdfdfffffffffdff7ffffffffbbffffff37ffff77g11/7g22/bg117/bg41/efffffeffeffffffffeg",
  "18/efeg26/eefffffefeg11/eg41/6g11/7g23/7fffbf7fffff7g29/eg159/bg22/9b9g27/dfffffdfdfff",
  "ffffffbg11/dg29/cfffffebfeffffffffcff7ffffffffdg11/dff7fffbf7fffff7g69/bg12/eg17/eefff",
  "fbffffbeg17/effffbg11/bg154/dfdfffff5g21/9f9g33/dg25/7g137/7g17/dg35/77g16/5g29/5g13/"]

/-- Packed bitset 59 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask59 : Nat := sunMask% [
  "g14/eeg42/7fffffffffefffffeg11/efffffefag323/7g77/7fffff7g29/7g10/bffffff7ffffbg79/7g1",
  "7/effff7fffff6fffff7fffff6g63/beg30/bfffbfbfffffbfffffffffebffffeeg17/bffffefdg29/cg47",
  "/efffefffffcfffffdffffffag77/bg18/7g16/eg12/bffffbg154/efffffaf6g11/eg17/afffffbfffffa",
  "ffffeffffef7fffff7fffafffffag62/7g20/9g23/dg11/bfffffbg281/8g11/cff7ffffffffdbfffffff6",
  "g21/bffffdfffffaaffffefffffefffffeeg150/cffffff7g22/9fffffafffff77ffff2g11/7fffff7g59/",
  "7g29/eeg10/77g16/7g12/7g59/7fffffffffbg12/77g34/bg117/bg41/efffffeg32/eg20/efffffeffff",
  "ffffeg53/7g35/7fffff7fffff7g212/9b9fffffffffbfbg21/dg11/bg11/dg29/cfffffag11/cff7fffff",
  "fff9g11/dff7fffbf7fffff7g26/bbg274/dfdfffff5g21/9f9g59/dg153/dfdg35/77g14/df7fffdg25/d",
  "g13/"]

/-- Packed bitset 60 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask60 : Nat := sunMask% [
  "g496/7ffffb7g11/bg17/7g34/bg36/6eg28/77g28/6fffcfdfffef6g45/eeefffffffffefdfffefdg33/b",
  "fffffffbfffffffffefffffeecg16/bffffefdg29/eg35/ag15/cedfffcfcg10/ag275/e6g17/6g11/3g17",
  "/ag11/affffeffffff6g75/bff7ffffffffbg11/9g41/bg41/dfdg84/7g134/eeg16/ceg10/cff7fffffff",
  "fdffffffff7g26/dfffffeefffffff7ffeffffffef7g15/eg30/bg33/eg17/effeffffffffeffeg22/6g11",
  "/4ffffff7g22/1fffffafffffbfffff2g11/dfffffcg53/efffff77g40/77fffef7g23/7fffffeg34/5fff",
  "ffdg12/7fffffffffb7fffff37g17/7g140/bg32/efffffffffeffffeff7ffffffffeff7g17/eg11/7ffff",
  "f7ffefffffeefffffefeg11/eg23/eg28/77g29/7fffff7g29/eg182/9b9g23/dfffdfffffdfdg21/dg17/",
  "effeffffffffcfffffebg10/8ff7ffffffff9g11/dffffffbf7ffdff7ffffffffcg293/dfdfffff5g11/3f",
  "ffffffff9f9g21/dg11/dg25/5g137/7g17/dg45/dfffffdf5fffdg25/5g13/"]

/-- Packed bitset 61 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask61 : Nat := sunMask% [
  "g484/eefffffffff22ffff26g11/ag14/7ff67g22/3ffffbaff7f2aefff777g13/7f7f7g129/64ffffffff",
  "dff1fffff6ffffffff5g11/db31g14/5ff1ffffffff4b78ffcba8ff5f75fffffffffbafffdf75ff6bf2g11",
  "/effffffffdda8g27/bbbffffaaffffffffcffdffffffffc9f8ffffffffebaaffffffffd9bfffffffffebb",
  "ag248/4fe4ffffffffdf61ff7ff4g11/1ffffffff5f7fff6fe0ffffffff4f60g10/60ffdfffff4f70ffff7",
  "7ff5fffffff6fff6ff2ffffffffddfdg14/7f37fffffffff9f1ffffffff7b33g33/bbbffdbbfffffffffd9",
  "bf7fdd777f7b7f7fffffffdd75ffffffffddfdfffd75g27/d7g12/77g13/ddfdffdf75ffff7f7fddffffff",
  "7f7fff7fffffffffeffeefffffffff7effffbefffffffffbfefffffffffb3fff6fff6fffffff6f3fffffff",
  "ff6b7effebbeefff7eeffffffffbffefffff6ffbg12/677ffffffffd6f7ffdeg12/7fffffffffd77fffd6f",
  "7fffffffff67fffffffffdeffffdeg13/7ffdef7fff677g14/decg26/dff9fffffffffbfbg14/dfeg24/ae",
  "ffbffffd9efeffffffffbfaefffffffff7f6fffffffdf346fffb6g23/1ff7f306fffffff4f32g10/78ffef",
  "baef5f75efffffff7fff7fcf756f7ff37g21/766f7ff7g11/eg26/6f667fffffffff6fffffffff6f66efff",
  "7f7fffef6fefff6g15/7dg10/217ffdfdfffffffff9g11/b35fffd217fffffffff2g10/dedffffabffffff",
  "fffb3ffff9ag10/b33fffffffffdffefffffffdg17/d9g10/5f7fff6f3fffffffff4f3g10/9ffffc9bfef4",
  "f7ffffb3ffff9ffefffffff6b3fffffffff4f6d6fffffffdfedef7de6ffffffff7ff7ffffffffddfdff6d6",
  "4efffffff4f657fffffff6f77ffcdecefef6eefff7f7f5dff6fffffff6ff76g10/e6fffffffdff37ffff7g",
  "11/2g26/cfff7g16/affdff7g12/eg11/6g11/7ffffffffdffeg32/dg14/7g14/dg17/dffeffdff6fffff6",
  "fffffff7ffdfffffffffdf9g14/7dfdffffffff79f9fffdf9g20/79fbfff9f9ff7ffdffffffff7dg10/7bf",
  "bg10/6f6fffffffdd2f6ffdafffffffff59g11/b3fff6f6g11/2f7ffffffff96fffcdafefcf2feg13/df6f",
  "7f7b3f6ffffffffdffeg11/7f7d7fffffffff7g11/7fffff6f3f6fffffffcf3fffffffff5f7fffefbfefcb",
  "3fffffffffddbffffdffffebff6fffffffff647fffffffdfa8g34/347fffffffff247fffffff5b63ffebab",
  "ff5bf1fffb3f7ffbaf7g20/dg10/ddf0fffff4g11/0ffffffff59f9g26/cbfaffcg14/7ff5dffffcdf5ff6",
  "bfeg128/5d757g25/7bf3g14/7d317g19/5d75ffd9b9ff7b39ffffffff7ffffffd757g12/"]

/-- Packed bitset 62 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask62 : Nat := sunMask% [
  "g496/3ffff26g11/ag17/77g22/3ffffbafffffeg167/3fffff7ffffffffdg12/bf1g14/dff1ffffffffdf",
  "fafffffcffdff5fffffffffbffffdff5fffffeg383/3fffff6g11/3g10/7ffffff2g10/eag10/62g11/2g1",
  "6/6ffffff6g28/bg10/bg11/b3g35/bg16/bff7fff7f7fffff7g28/dg72/7fdfffffffff7g33/bg10/bg11",
  "/bg16/ef3g11/7fffebbg16/bffffffff7ffbg23/dffffffeg22/d77g16/6g16/deg13/7ffdff7fff677g4",
  "3/dffbg26/dg30/bffffd9g11/bfaeg22/4ffffb6g23/1fffff2ffffffffef32g10/7affefbaffdff5g14/",
  "cf75fffff3g23/efffff7g38/eff67fffffffff6fffffffffeff6ffffff7fffff7g34/3fffffdfffffffff",
  "9g11/b35ffffff7fffffffffbg10/dffffffbbfffffffffbfffff9g11/b33g39/bg28/cg12/dffffedffeg",
  "14/dg10/ebg30/e6g11/7fffffffffdfdfffff6efffffffcf657fffffffef77ffedeeffeffeffffffffdff",
  "f7fffffffefffeg22/7g17/3g26/efff7g16/afffff7g24/6g140/dg17/dg11/9f9g27/dfffff9f9g15/dg",
  "11/bfbg21/dffffffbg10/9g11/bg18/2g11/7fffffafeg21/effffbbfeg142/cg46/247fffffffff7ffff",
  "faffffff5ffffff7fffff7g32/df0fffff6g11/0fffffffff9f9g26/effaffeg14/7ffffffffedf5ffebfe",
  "g159/bfbg17/37g26/bbbfffffbg15/d77g13/"]

/-- Packed bitset 63 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask63 : Nat := sunMask% [
  "g495/aaffffe6g11/ag17/6g23/bg10/affffff7g161/bg27/bb9g17/9g17/dg16/affffffdfffffeg382/",
  "effffff4g11/1g16/e8g11/8g11/4g17/7g17/3g39/bf9fffffffffbbg40/bbg10/bbffffdfffffbg23/df",
  "dfffffdg57/dfdg81/bbfffffff6g29/efffffeffffffffbffefffffeg32/dg23/df7g17/7g15/dg128/ef",
  "fbfffffbg11/bg25/4g29/1fffff0g10/b2g11/8fffffeg23/dfffff3g23/66ffff7g72/7fffefeg33/bf7",
  "ffdg11/9g11/bbfffffff7g20/dg35/bbg40/9g30/bg10/dg35/bbg23/efffffeg29/eg13/7g15/efffffe",
  "fffffff7g58/6g30/7g35/eg11/6g20/dffeg32/dg29/dg23/dffefffffeg20/df9g27/9f9fffdg23/dfff",
  "ffdfdg27/bfbg21/daf6fffeg10/dg30/bf7ffffffffdffffffefefffafeg15/efffffbf7g23/7g35/6fff",
  "ffffffbg19/efffbg11/bg13/6g70/47g10/7ffffeg13/7fffeg34/df0fffff4g11/0fffffffff9f9g29/b",
  "g17/7g15/bfeg177/df17g20/df5fffdfdg21/dfdg13/"]

/-- Packed bitset 64 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask64 : Nat := sunMask% [
  "g484/eeg10/2ffff26g11/ag17/77g22/3g10/2feffff77g147/6dg11/9fffffeg21/b39g17/9g10/7ffff",
  "fecg16/affffffdg28/aag27/bbbfffffag21/df8fffffffffbag275/e6g11/3fffff6g11/3g10/7ffffff",
  "ag10/eag10/72g10/7g53/bg10/bfbfffffffffbbg40/bbg10/bbg22/dfdg15/dfdg57/dfdg24/7g27/7ff",
  "fffbg10/bg11/b3g17/3g11/7g22/bffffffff7g15/677ffffffffdeffffdeg22/d77ffffff7g10/7g15/d",
  "eg13/7fffffffff6f7g14/dedg29/9g28/eg25/effbfffffbefeg21/7f6fffffffff74ffffbg24/1fffff2",
  "g10/32g10/78fffffeeg22/56g27/7efffff7g40/667fffffffff7g11/7fffffff7fffefefffff6g16/dg1",
  "0/31fffdfdfffffffff9g11/b37fffff37g20/dfdg75/bg59/bg32/efffffffffefffffeg31/efffffffff",
  "6f7fffffffff7fffffefffff6feg11/eg22/e6g28/3g30/7g35/eg142/dg11/9g15/dg11/9f9fffffbg21/",
  "dfffffdfdg40/6f6ffffffffdafffffag10/dg30/2f7ffffffffdfffffdefefff2feg15/eg186/67ffffff",
  "fff647fffffffff77ffffeg17/eg22/dg11/df0fffff4g11/0fffffffff9f9g29/bg17/7fffffffffdf5g1",
  "36/777g46/37g20/dfffffdfffffbg18/77g13/"]

/-- Packed bitset 65 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask65 : Nat := sunMask% [
  "g496/affff26g11/ag17/7g23/bffffbffffffeffff77g161/bg27/bb1g17/1fffffffffbfffffffdg15/b",
  "fffffffdfffffeg389/4g11/1g16/e8g10/60g10/e8g11/6ffff77g17/2g28/bg10/bfbfffffffffbbg35/",
  "bbg15/bg11/bg25/dfffffdg57/dfffffffdfffffffffdg42/bg22/bbg17/7g17/bfefffffeffffffffbff",
  "ffffffeg46/7g11/7fffdg12/7g16/dg17/dg55/bg11/bg42/effbfffff9g11/bfbeg22/4ffffbg24/1fff",
  "f30g10/32g11/8ffffbafffff5g17/dfffff3g23/eeffff7g40/667fffffffffeg12/6efffff7g40/57fff",
  "fdfffffffff9g11/bb5fffd25g10/2g11/edffffag10/b3ffff9g11/b37g39/9g18/3g11/bg10/9g35/b7g",
  "29/eg22/dfffffd6g11/6f7g14/deg11/7f7ffdg38/7ffff7g11/6g30/7g16/efffff7g24/6g23/eg32/dg",
  "14/7g32/dfffffdffeg44/dg11/9f9fffdg23/9fffff9f9g15/dg38/6fffag10/dg18/6g11/2g11/efffff",
  "afefffffeg15/efffff3g25/7fff7g29/7g11/3g17/bg31/7g22/8g46/2c7g14/babfffffdfffb3f7g40/0",
  "fffff6g11/0fffffffff9f9g27/bfbg17/7fffffffffdfdfffbfeg159/bf3g15/d33g27/bfbg21/dg15/"]

/-- Packed bitset 66 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask66 : Nat := sunMask% [
  "4fff5cf0ff4500ff66ddffdd44ff44f2ff441fff7d10ff4f04ff4f9fff55f2ff44ffffff88ff44ffffff00",
  "ff5488ffefffff45fcffcca0ff468ffffcf90f04f120f5ffffffcdfccc556444fb6f263f513dffffff0140",
  "0f8f4004f1a80fffffff810004g18/8f8d8cfdfecca10406f5644ffffffff888ccfcffcffdfcccfcecccfa",
  "afeeff99fdf8f8eff8c8cfffcfcdf889cefffffff8f8ccfffffff8e8dcf889ddff89cdfcccecf8a8fef8a8",
  "ccfffffffceecf74ffff75f7ffe4ef4ff66fcf7f777f6cfc4f64e44fef74cff4e44ffffffff666ffffffff",
  "fce47f6c65ff65654ffffddfe464ffe4646ffc4004ff481410ff175ff444544444f06f0c1f513d54ff4f10",
  "400fdffc44f0c044ffffff904285fffffff040141f451f155115fccccdb05f06917115g120/cc000ff9000",
  "6aaff26ffffffef7666fc6f449f113d98f80fffffff8f4f04fccf46ffffffaa2ff6ffffffa940149911358",
  "f1104fceccccc4646886004g121/8ff0ff0f04f01ff0f45f44fccfecff0ff4f5ff13f88f8af00f00faff20",
  "ff0f01fffffff80f0cffffffff0f03f09f18f8df98ffdfccf8cf00f80f00g121/68f20cf0ff8c24fffe6cf",
  "44cecfcfcf0ff0d7ff13d20fc0f20f00ffff00cf0f00cffffffa0ff0cffffff22f3fe28f10f75f16cfffff",
  "faff02ea1f02f4c0004f84f0455ff5766f666ffffffff2f261f513d24f80f00500f8f4004g12/c44444fff",
  "fff02c9f4ffffff0511f4fccccfc800f7902004ffffffff333711ff1755f557ddddddf13f151f113f19f9f",
  "f3f53ff9f5115f3b337ffffff911195ffffff1155151f1115155115fdddfdf7777791f1156af226f0f0440",
  "2ff4644ff454ff464f0ff04ffffff55fd5f0ff00f8ff00ff4f4f4ffffffa0f204ffffff00f01428f1f50ff",
  "184fffcccffffffd4f4444c0104f400042eff2644f44c444444f62f2f9f19fd0cf80fffffff8f50f4fc80f",
  "4ffffffa62326ffffff1751154c0125fffffffccccc9c00fe8460844900fffb88cf01ff4f45ff4f4544cff",
  "1ff4f1f117f01ff4f2140ff8f404ff59f5ffffffff1f14fffffff21415f49035f2f236ffdfccfcdcccf8fa",
  "8cf4803f4f445c500ff87c4f5e5444fc4f03f845f1fbdf1f98f00f18f8f41c4f2c184ffffffa00184fffff",
  "f115195f88185f50584fccdfcc81186c665c4d8fc8ff88ccc98ff8edcfcdcdcddccfcefccff9dbd98fc8f9",
  "9dd9f9fcc8df88c9cffffffbc8f8effffff98ccfcdc8d8dffbfaeffffffbaaebef8bc8d682044f0004f2af",
  "f66ccfcdc4c4444f1af443f117d00f84f00f04f8f40c4f488f4ffffffc4644cffffff0242541bf155f501f",
  "4feeeeea2a67ec02044f8108ff05f04f4ff0ff4f544ff7446f13f2fff55fdfcf98ff0500fffffffff9884f",
  "ffffff01004fffffff27336fbff27ff1104fcdcccf01f8ef0b00c682215f00f5d22ff27ffffff664465f02",
  "f053f313d32fc8f30400ffffffff4c445ffffffb0f085ffffff2240f5280f45b50715fcccfda889ffefecc",
  "dcf0f46f10f4791fff7cfff46d54f46f12f46df5f7f81ff4fcfff4fff4f46f18f46ffffff89ff46ffffff8",
  "14f56ab8f47850f46fdefce810f46c56f467b333ff5111511ff1fd5f57577777ff13f555f113df1f99f115",
  "11fdf5155f19115ffffffb73377ffffff1151153b3f379d999dffffff91111791f115480486f0148640ffa",
  "654f4c6dceccef02f865f15bf40fd8f40558fdfdd9ff084c6ffffffc004f6ffffff5044f6ff05874507c6f",
  "cfeceffffffd0f4864f0004f040040ffff64ff446ccfdccf8af8cffffff22fb2f00400f8f48f4f18004fff",
  "fff800004ffffff0148148809050701f4fcccec939117a22226c8acacfb33370cff065cf4444c6c44f82f0",
  "41f313dffffff0c662f8ff005f8e005ffffff882c04ffffff28689488f10f0d2504fffddf88a0269939175",
  "c0884ffffff10ff86ffffffdcccdcf0ff863f3fff32faafffffff9f408cf0c084ffffff915195ffffff98d",
  "89cf821851f0184fdfdff90008798a88cda0106f0410680ff06e6f766c44566f22f069f1f3ffff90f80410",
  "f8ff106fff106ffffff880116ffffff9461169841078f898ffccdce80098688f5g123/8200ef8888cf8ff8",
  "ef4f44cf4446cf02f2cff113ff0f8fff0404fff400cf0821cfffffff2223efffffff0401cfffffff5010cf",
  "cccccf444fefa2a2e"]

/-- Packed bitset 67 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask67 : Nat := sunMask% [
  "4fff44f0ff4500ff46ddffdd44ff44f0ff441fff7d00ff4f00ff4f9fff55f0ff44ffffff80ff44ffffff00",
  "ff5488ffcfffff45fcffcc80ff468ffffcf90f04f100f5ffffffcdfccc454444f32f261f113dffffff0140",
  "0f8f4004f1800fffffff810004g18/8d898cfdcccc810006f5644ffffffff888ccf8ffcffcfcccfcccccfa",
  "afeeff99fdf8f8cff8c8cfffcfcdf888ccfffffff8f8ccfffffff8c8dcf889ddff89cdfcccccf888fef8a8",
  "ccfffffffceccf64ffff75f5ff646f4ff46f4f7f777f64fc4f64644fef644ff4e44ffffffff666ffffffff",
  "f4645f6c65ff65654ffdfddfe464ffe4644ff84004ff400410ff075ff444544444f06f041f513d54ff4f10",
  "400fdff444f0c004ffffff904005fffffff040141f411f155115fccccd904f06917115g120/c8000ff8000",
  "4aaff26ffffffef6666fc6f449f113d88f80fffffff8f4f04fccf44ffffffaa2ff6ffffff8840149911158",
  "f0104fccccccc4446882004g121/8ff0ff0f00f00ff0f44f44fccfccff0ff0f1ff13f88f88f00f00f8ff00",
  "ff0f00fffffff80f00ffffffff0f01f08f10f8df98ffcfccf80f00f80f00g121/68f00cf0ff0c20fffe64f",
  "44cecfcfcf0ff0d3ff13d20f80f20f00ffff00cf0f00cffffffa0ff0cffffff22f2fe28f10f25f10cfffff",
  "faff00ea0f00f480004f00f0455ff5766f666ffffffff2f261f113d00f80f00400f8f4004g12/c44444fff",
  "fff0040f4ffffff0501f4fccccf8000f7802004ffffffff333711ff1755f555ddddddf13f151f113d11f9f",
  "f1f51ff9f5115f3b337ffffff911115ffffff1151151f1115151115fdddfdf7777791f1156af226f0f0040",
  "0ff0644ff454ff444f0ff04ffffff55fd5f0ff00f8ff00ff4f4f4ffffff80f004ffffff00f01408f1f50ff",
  "104fffcccffffffc4f4444c0004f4000426ff2644f444444444f62f2f1f11fd04f80fffffff8f40f4f480f",
  "4ffffffa62226ffffff1551150c0105fffffffccccc8400f68420044900fff988cf01ff4f45ff4f45444ff",
  "1ff4f1f117f01ff4f0140ff8f404ff19f5ffffffff1f04fffffff01405f09015f2f236ffdfccfcdcccf8fa",
  "8cf4801f4f445c500ff8744f5c5444fc4f02f841f1fbdf0f98f00f18f8f4184f08184ffffff800184fffff",
  "f115195f80185f50184fccdfc800186c465c4d8fc8ff88c8c98ff8edcfcccdcccccfcefccff9dbd98fc8f9",
  "9dd9f9fcc8df88c8cffffff988f8cffffff98ccfc988d8dbfafaeffffffbaaebef8ac8d480044f0004f22f",
  "f66ccfccc444444f02f441f117d00f84f00f04f8f4044f080f4ffffffc44444ffffff00405419f155f501f",
  "4feeeeea22276802044f8100ff01f04f0ff0ff4f444ff5444f03f0fff557df8f88ff0500fffffffff9004f",
  "ffffff01004fffffff27236faff27ff1104fcdcccf01f06f03004680005f00f0522ff27ffffff644445f02",
  "f053f113d20f80f20400ffffffff4c445ffffffa0f005ffffff2040f5280f05250115fcccfda888ffefecc",
  "dcf0f46f10f4791fff7cfff46c54f46f12f46df5f7f81ff4f8fff4fff4f46f18f46ffffff81ff46ffffff8",
  "14f56890f47850f46fdcfce810f46c56f467b3337f1111511ff1755f55577777ff13f151f113df1f91f115",
  "11f9f5115f19115ffffffb33337ffffff1151153b3f379d999dffffff91111791f115480486f0048640ff8",
  "644f4c6cccccef02f865f15bf40fc8f40448fdfdd9ff08486ffffffc004f6ffffff4044f6ff0587450586f",
  "cfcceffffffc0f4864f0004f000040ffff64ff444ccfcccf8af8cffffff22fa2f00400f8f40f4f08004fff",
  "fff800004ffffff0040140801050501f4fccccc911117a22226c8a88cfb333708ff064cf4444c6444f82f0",
  "41f313dffffff08600f8ff005f8a005ffffff882004ffffff08601408f10f0d2104fdfddd8820069931155",
  "80084ffffff10ff86ffffffdcccccf0ff843f3fbf32faafffffff9f4084f08084ffffff911195ffffff98c",
  "89cf801851f0184fdfdff90008798a88cc80106f0010680ff06e6f766c44546f02f069f1f3ffff90f80410",
  "f8ff106fff106ffffff800116ffffff8041168801078f898ffccdce80010680f1g123/8000cf8888cf8ff8",
  "ef4f44cf4444cf02f0cff113ff0f8fff0400fff400cf0801cfffffff2223efffffff0401cfffffff5010cf",
  "cccccf444fef2222e"]

/-- Packed bitset 68 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask68 : Nat := sunMask% [
  "fffffff3fffff3ff7g26/3ff7fffff7g12/7g25/bg17/3ff77g34/6fffffef7g15/efffffefffffeffffff",
  "fefffeg29/efffff7g14/afafffefffffffeeffffffffaffeffffbfffffbeffffbffffffeffbfbeg10/aeg",
  "16/bfffffffffefeeffafag136/7aff33ff7f7ff66ef6ff6efaffaffff3ff7fff6f3fff7g10/6efffffffb",
  "ffbg14/3ff73ffffffffefeeff67f7effffbg128/bf2ffaaffeefffffffff666feff6ffff3fffafa3fffff",
  "ffafffaffffff7ffffffaffffeg12/bbf337fffffffefeeefeff76ffff77g127/2f2ffabffffeffeffeffe",
  "fff2ff7f7ff3fffafaff2ffb3fbfffbff3f6ffffffffaffag14/eg14/effbef27fafff3g128/3fffffffff",
  "efff66efffffef3ff2ffff7fff3ffbffffe2fffffeef3feag11/eeg13/bf73g16/6feffff7g129/7fff33g",
  "17/3ffbfffffff7bffff3fffffbfffffffffb7ffffffbg17/3fff3g14/77f77bfff37fffffffaf2ff62fff",
  "ef7fff76ff6f6f2g10/77g10/efffbffff6f7g24/6af3g11/efeg11/6g12/2eff6f67g11/6ff2g30/7g24/",
  "6fff37fffffffeffefbe7ffeafffbffffffffbfafff7ff6ff7ff7ffffeefffff6ffff3fff3ff6fff7affff",
  "ffeg32/bf37g10/eg22/77ffefffefeff7ef6effeffaffbf7ffffffbfbbfeffbafefffeffff3ag10/bg27/",
  "efffffa73bg20/affeefffefefeffeeg13/bfeag14/bfebg26/effbg14/afebeffffbfffffffff72ffffff",
  "eefffffefff66effff6ffff3fffffe6ffffb7g22/eeeg15/3g11/efefff67eff7g131/7fff33ff7fffffff",
  "f7f77fffffffbffbff7bffbf3f7bbffffffff7f7f7ffffffbffbg14/bbg16/bbfbg26/efff66f7ff6eg13/",
  "bffefeg10/ef3fff7g24/abff77g10/eef77ff6g133/377ff62fffe7ff6e6fefeeefffffffff7ffeaffaf7",
  "f7g10/3f6g29/7bffffffffefeeeg10/b7g129/7ff6ffffe7ff6feg12/7g14/eg11/6f7ffffffeffffeg12",
  "/eg20/6f6g19/3fffefffffffffefefbffaf3fffff77faag14/7f6g11/bg15/bf3b7g22/befffffff6ffff",
  "f2ff6fffff66fff766f2ff2g10/bafffff6g10/3bg10/bfeg13/af337fffffffeffeff2fbb6g133/afffff",
  "afffff7f7fffef7g15/afbffff7bg51/efffff7f7ffffffff"]

/-- Packed bitset 69 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask69 : Nat := sunMask% [
  "g91/bg17/bg82/eg54/efeg21/afffffffbfffffbeffffbfffffffffbffeg10/ag17/bg15/bfag137/eg12",
  "/effffffffaffbffffbffffffeg16/eeg38/efeeg11/bg130/effafffeg22/bffffffbg43/bffbg12/eg14",
  "2/effafffffeffeg17/bffffffffefffbg10/effffffffeffag29/efffffaffafffbg142/eeffffffffbff",
  "bffffffffbffbffffeaffffffffbfeag11/eg14/bg19/eg140/bg18/bg11/bg46/bg23/bg96/bfbg38/eff",
  "fefeg12/eg71/effefffffffeg21/eg22/bfffbffeffffag39/bfbg11/eg26/efffefefffeg22/bbfeffba",
  "g10/bag10/bg36/bg505/efffeg20/bffffeg41/bbg14/eg145/eg29/eaffbg14/bg56/bg142/eg29/eg11",
  "/effffffffeg38/eg144/efffffeg11/bg10/bafffffeg10/bbg10/bg17/bg12/efffffbg247/"]

/-- Packed bitset 70 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask70 : Nat := sunMask% [
  "g154/eg17/eg11/efffffffefffeg35/7g259/7fff7f7ff66effffeeffffefffffff7fff6f7fff7g11/eg2",
  "5/7ff77g23/bg137/eefffffffff6eeg15/a3g25/effffeg12/bff37g17/7effff7g133/efffffefffffef",
  "ffffffff7g13/afff3g37/eg17/bff77fafff3g138/efffe6efffffeffff2g11/bffffe2g11/ag11/eeg15",
  "/77g16/6feffff7g163/7g21/b7g24/3g21/77bffff7g12/6g10/76ff7g37/7g53/6g18/7g89/bg33/7fff",
  "feefffff6g11/6fff7ag84/efeff7ef6fffeg16/bbfeffbag11/ag46/3bg24/efffefeffffeeg15/ebg17/",
  "bg46/ebeffffbg17/eefffffefff66eg15/eeffffb7g22/eeeg15/3g17/67fff7g135/7fff7g10/77g17/b",
  "f3f7bbg12/7g42/bffbg26/efff66ffff6eg18/eg16/7g24/afff7g18/6g138/effffeffffeeffffeeg12/",
  "efffag71/bg133/6ffffe7ff7g29/eg13/7ffffffeffffeg33/6f6g23/efffffffffefeg12/7ffaag46/3f",
  "7g22/beg16/6fffff67fff7f6ffff2g10/bag46/377g16/b6g246/"]

/-- Packed bitset 71 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask71 : Nat := sunMask% [
  "g192/eg296/eg11/eeffffffffeffbffffbffffffeg47/bffffffffefeeffeffffffffbg130/effbfffeg1",
  "4/efffffffbfffffbbg25/bg17/bffbbffffffffeffeffeg391/eeg11/bffffffffbffbffffeaffffffffb",
  "feag11/eg175/bg59/bg17/bg23/bg12/efeg21/eg31/eg29/bg11/eg48/bg83/bg10/effffffeg22/bfff",
  "bffeffffbg41/bg11/eg30/efefffeg22/bbfeffbag10/bag47/bg143/eg22/bfffffeeg28/eeg16/bg11/",
  "eg272/efffeg25/eg12/bg28/bg15/eg145/eg30/affbg14/bg32/bg23/bg133/effffffffeg29/eg11/ef",
  "fffffffeg110/eg29/bg33/effffffffefffffeffffffffaffbg11/ag47/bffffffffeffeffbffbg178/bg",
  "51/eg16/"]

/-- Packed bitset 72 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask72 : Nat := sunMask% [
  "g172/efffffefffffefffffffefffeg292/afffbffffffffeffeffeffaffbg11/eg16/eeg53/bg130/affe",
  "fffeg10/eeg16/bbg11/eg31/bffbg153/afffffbg17/ag11/bg17/bg185/bg13/eeffffffffbffbffffff",
  "ffbffbffffeaffffffffbfeag11/eg14/bg19/eg141/bg17/bg11/bg10/bg35/bg23/bg12/affffeeg17/a",
  "g22/efffbg34/bg153/bfag17/eeg14/bffeffffbg80/efffefefffefefffeffbffbffffffffbfbbfeffba",
  "fefffeffffbag44/bfbbg20/afffffffefffeffeg14/bfeag14/bffbg44/bffbfffffbg10/bg17/eeg16/e",
  "effffbg23/eeg16/bg17/eg266/efffefffffeg14/bffffeg12/bg28/bbg160/eefffffffeeffeffeg13/e",
  "affag14/bfeg54/bg172/eg11/effffffffeg38/eg21/bg13/effffffbg11/ag44/bg26/bg14/bffffffff",
  "efffffeg16/bafffffeg10/bbg26/bfbg15/bffbg247/"]

/-- Packed bitset 73 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask73 : Nat := sunMask% [
  "g147/6e5ffffbg13/eff28fffd684ffff8g35/9fffffccfffe86g138/7g11/efff4fffffdfffffffeffe6f",
  "fffd5fffffdfffff6g22/eff6fffff7ffd5g10/cffeffe6g17/1f7fff4cffff4dffff5g11/4f7fff0fffff",
  "5cffff4dg22/de7fff5f7fff5fffffcfffff8fffff3g137/aeg27/a9g11/ccffffcg19/effcddbff9fdbff",
  "99ffffdfcffffceaffaag137/0feffdefefffcfffff5fffffffbfffffaff50fffff8g31/effddg16/58faf",
  "ff2g138/effff4cg10/1dg10/8ffff00fffff0cffff0dg23/efffffffff17g10/4fefff22g139/7fff57ff",
  "ddddfffff5ffffffbffbfffffbg10/bf37g22/d53f9955fff91fffddfdfffff7bffbf7g12/6fff4fffff57",
  "eff56g19/2ff4ffbffa3ffffffdg21/4f4ffffffbff1fffffcccfffffffff676g22/5fffff57g24/bfffff",
  "ffbffdg22/d5ffdffdffffffffdffdg30/efffefffdceg13/afffefafdcg32/eg11/bffffffffdfffffcef",
  "affeeg17/cffff5ef7fffcfffff9g10/99ffff18fbff3dfffffag22/5dffff1fffff59ffffdfffff18ffff",
  "7g18/9efffcdcffddddg15/c9g39/dcfcff9ddg16/ebefffebg17/eefffcdcffd445ffff55fffffffffeef",
  "fff04fffd0f5g27/6f6fff15ffff1fffffefffff6feffb2e7g136/afffffffefdfefffffddfffffffffe8f",
  "bfdb9fffffffffdfcdg20/dffdff9fddffffdfffffffbffbffeffeeg19/efff46ffff47ffff7g23/4effff",
  "f7g24/eg16/eg10/77g12/7fff1fffff777fff7fffff5g11/9fffffffffdf55ffff17g20/dfd5ffffffbff",
  "f9fffffffbfff9fbfffb7g16/eefffffeffffefffff9g11/8fffdfffffdf9g27/dffeg10/dg17/aeg132/e",
  "ffffe7ffff56ffff7g18/6g10/dfffff7g23/4g23/6fffff7g12/7fffaeffffffffdcfdg12/bffeag15/df",
  "c5g20/dcdcffffdd7ff5ffffffffbff4a7g22/8ffff766fff5f7ffff17fffffffff98ffff5fffff106g27/",
  "5dfbff157bff99ffffdffffffa6ag170/9fffff1g35/5g11/5fffffdfffff5fffffbff"]

/-- Packed bitset 74 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask74 : Nat := sunMask% [
  "g149/7g18/efffefffffefffffeg41/efffffe7g264/7fff6effffeg17/6f7fff6ffffffeffff6g25/7fff",
  "7g11/efffffafffff3g137/eg28/abg11/efffffeg25/bffbg18/eg384/effff6eg10/3g11/affff22ffff",
  "fbfffff2g46/7fefff33g139/7fff77g40/37g24/3fff77g17/7bffff7g12/6fff7fffff77eff77g28/ebg",
  "46/efefffffffff776g29/7g117/eeg17/effffeg90/ef7fffefffffbg10/bbffffbag11/ag28/3g17/3ag",
  "24/efffefeg21/ebg65/beffffbg17/eefffffefff667fffff7fffffffffeeffff37ffffeg35/3g11/efff",
  "ff7fefff3f7g136/eg11/eg16/eafbffbbg11/eg43/bffbffeg23/efff66ffff6g29/eefffff7g41/eg24/",
  "7fff7fffff777fff7fffff7g30/7g42/bfffbfbfffb7g17/efffffeffffeg17/ag71/bg133/effffe7g94/",
  "6fffff7g17/efffffffffeg17/eag17/eg71/efffff66fff7f7ffff37fffffffffbaffff7ffffffaeg33/3",
  "77g16/a6g171/bfffff3g59/7fffffbff"]

/-- Packed bitset 75 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask75 : Nat := sunMask% [
  "g147/ee5ffffbg13/effbaffffe94ffffcg35/bfffffccfffff6g138/7g15/5fffffdfffffffefff7g11/d",
  "g31/7ffffffffddg10/cffeg27/4cffff7fffff5g11/5f7fffcfffff5effffcdg23/e7fffff7fff5g11/8f",
  "ffff7g167/dg11/dfffffcg28/dfffffddg11/efefffeg378/effff4cg10/1dg10/9ffff88g11/8g24/eff",
  "fffffff97g12/efffb6g143/57ffdfddfffff5fffffffffbfffffbg10/bg26/7ff99fdfff95g12/7fffbf7",
  "g12/efffcfffffdffffdeg19/affeffbffabffffffdg21/cfdfffffffff9ffffffcdg40/77g35/dg23/5g1",
  "7/dg30/efffefffdeeg13/afffffaffeg32/eg29/afffeg22/dffffffcfffff9g11/9ffffbafbffbdfffff",
  "ag28/9fffffd9g10/98g24/efffcfcffdffdg57/cfcg47/efffefcffdff5fffff5g15/bffffdafdg27/ef6",
  "fffbfffffbg11/efefffbf7g258/efff46ffff47ffff7g23/5eg47/eg28/9fffff777fff7fffff7g11/dff",
  "fffffffdf55ffff9g24/5g10/9fffffffbfffbfbffff7g34/9g15/dfffffdf9g59/eg133/effffefffff56",
  "ffff7g18/6g10/dg29/4g23/6fffff7g136/cfffff66fffdf7ffff57g10/dffffdfffffd56g27/dfffffdf",
  "ffffddg13/eg245/"]

/-- Packed bitset 76 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask76 : Nat := sunMask% [
  "g148/e5ffffbg13/efff8fffffb5ffffcg35/dfffffddfffff7g138/7g11/efff4fffffdfffffffeffe7g4",
  "3/7fffff7fff5g10/dffeffeeg23/4cffff5dffffdg11/5f7fff4fffff7cffffeg24/e7fff5f7fff5g11/8",
  "fffff3g137/ag28/a9g17/cg25/bff9ffbfff9ffffdffffffcffffeag383/4g11/1g11/9ffff80g11/8g35",
  "/7g10/dfffffa2g143/57ffffddfffff5fffffffffbfffffbg12/bg24/5ffd95dffff1fffdffffffff7fff",
  "bf7g12/efffcfffffdffffdeg19/bffcffbffabffffffdg23/cffffffbffffffffcdcfffffffffefeg28/d",
  "7g35/dg23/5ffdffdffffffffdg33/efffeffffceg13/efffffaffcg32/eg29/affeeg17/cffffdffffffc",
  "fffff9g11/9ffffbaffffbffffffag28/9ffffffbffffdfffff98g24/efffcfcfffffdg15/cg40/dffcff9",
  "dg23/eg19/efffffcfffcf5fffff5fffffffffefffff8fffffaf7g33/9g11/efffffffefffaf7g258/efff",
  "66ffff6g29/7g77/9fffff777fff7fffff7g11/9g11/75ffff9g21/dff5g10/9fffffffbfff9fbfffb7g16",
  "/eg17/9g15/dg49/dg17/ag133/effffeg11/7g18/6g10/dg29/4g23/6fffff7g12/7ffffefffffffffcfd",
  "g15/eg16/dfcdg20/dffcffffdg41/8fffff66fffdf7ffff17g10/9ffffdfffffb36g30/bff957g16/a6ag",
  "170/bfffff9g53/dfffffdfffffbff"]

/-- Packed bitset 77 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask77 : Nat := sunMask% [
  "g147/ef7g18/efffeffffee6ffffeg41/eefffef6g154/7g13/efff6g17/eg25/7g20/eg26/7fff6effffe",
  "g17/6f7fffefffff7effffeg25/7g15/efffffafffff7g166/bbg43/bffbg403/effff6eg10/3g11/affff",
  "aafffff2effffag48/efffb7g139/7fff77g66/3ffff7g17/7bffff7g12/eg44/abg83/7ffffff7g24/bg8",
  "7/effffeeg17/effffeg96/efffffbg11/bfffffag11/ag47/ag28/efeg87/eg25/efffefefffff7fffff7",
  "g15/bfffffag35/bg17/efefffbf7g258/efff66ffff6g29/6eg47/eg24/7fff7fffff777fff7fffff7g23",
  "/77g48/bfffbfbffff7g17/efffffeg228/effffe7ffff7g24/7g64/6fffff7g17/efffffffffeg18/ag17",
  "/eg43/bffeeg23/efffff66fffff7ffff77g10/eg11/66g52/eg172/bfffffbg65/bff"]

/-- Packed bitset 78 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask78 : Nat := sunMask% [
  "g12/efffeeffffdg23/efffffdg11/e6ffffffefffceffffffefffd6g10/cfffffeeeffff6effffeg18/ef",
  "ffcdg10/2g13/afff8fffffffffbf4fffffffaf9ffdg20/9fcfffffcdafff07ffff6g253/7fff177ff444g",
  "10/cfffffff7fff4f3ff40g10/666ffffffbfff9dg10/967ff77f7fff5ffffccfbfff0efff337g136/ag17",
  "/4g10/80g15/df4fffffffafbfffffffffefff5fbfb37faf9f0ffffdcfefff4ffff62g383/4g11/1g10/e8",
  "f2ff00g10/40fffffffefff8fffffffefffff3ff37f7fff7fffffffbff12fbff22g13/7fff577ff777ffff",
  "ffffbf3fffffff7fffdf3fd15g21/ddddffffff7ffff5ffffff3f9fffffdddffff1f7bfb7g18/df7fff77g",
  "18/7fffff3g15/77ffffffbg11/7fff553fff77ffdf5fffdffdffff77bffff7g12/6fffcfefffc7g10/cg1",
  "3/7fffcg10/4f4fffffffffeaeffffff6fffb4ffffff6ffffffffcccfffffffff6e6g23/dg10/7fffffff7",
  "fff5g15/dff5g18/7fff55g14/dg27/efffefeg27/efafdcg10/9g13/efffffffefffffffbfffafbfeffff",
  "fffeffdefafbeeg17/cfeffdeg11/8g11/8f6ff18g10/78g10/d9fffffff7fffdffffbffffffaffffdffff",
  "f18fefffeg17/8efffcdcg21/c8g15/9c9cffffffbf9ffeg11/cffbfffffbfffffffffbfffbeffbeag13/6",
  "fff66efffdcffffffffbg12/c4ffff04fffffffff9cf4ffffffeffcceg12/7ff3ffff9ffffffeeefff77ef",
  "fb26g24/cffffffffbg12/dfffff1g10/9dg10/9ffcg11/7fffff7ff9g17/bbg14/6fff27g14/bf4g10/quadGeo6R08NegX_c8",
  "f3fd00fffffffffd455fffffffffd8dffffff6ffff5bfbf77ffdf5fffffffaff9ffefffeg18/7efff66g38",
  "/dff6ffffffefffeeg10/77ffff7fffdfffffffffeffff6efff66g12/7fff1ffff777g10/dg10/b9f3fd95",
  "g11/15ffffffbg11/7fff153fffffffff9fffffffbff71fbff337g12/efffa6ffffeeffffffffbf8ffffff",
  "f6fff8f6fdg13/cfffffffff9ffeffffff7ffff6ffffff6fdfcg17/a7g12/7ffff67ff456ffffffffbf8ff",
  "fffff7fff7f7fd0g10/9515ffffffbffcceffffff7ffff4bfbbff3fbffffffcefbff117bfbaag13/6ffff6",
  "7ff5g29/6g11/4ffffffffafbffcg11/4bffbffafbffffffdffbff1f6bfbbf7g12/7fff86g24/7ffaag15/",
  "d48cffffffffddfdg10/9cffb3f77fdfag15/baaeg16/0feff766g10/0g10/98ffff5g20/affdbeg10/37b",
  "ff377ffffcffffddfaffba6fff7g154/bg12/affffd0g46/dfffffdcfffff5ffffbaff"]

/-- Packed bitset 79 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask79 : Nat := sunMask% [
  "g52/dg12/7g47/7g28/dg11/eg13/efffcg11/4fffffffeg33/efffff7fffff6g253/7fff1f7ffe4eg10/e",
  "g13/3fff1g19/bfffdg13/7ff77g10/ccfbfffbfffff3g137/ag17/4g10/b1g17/4fffffffag17/bff37g1",
  "0/dcfffff7fffffeg383/4g11/1g11/9ffff40g10/c0fffffffefffcg13/3ff77g13/bff73fffff6g137/d",
  "g25/7fffff3g23/bg17/3fff77ffffffffdfffffffffbffff7g12/6fffdfffffd7g10/dg13/7g14/5f7g39",
  "/ddeg11/6g34/7g30/7g38/dg33/eg27/efbfdg41/bg21/afbfeg17/cfefffeg23/8f6ff18g10/7ag10/dd",
  "g28/dfffff3bg23/cefffedeg21/ccg16/cdg53/eg17/eefffffeffffffffbg12/e6ffff26g10/eg11/eee",
  "g15/3g11/eeefff77effbfeg133/6fff3g17/cg10/d8f3fd38g10/557fffffffffdcg13/bfbg15/bffbffe",
  "fffeg19/efff6eg41/7g28/7g18/6g18/7fff3fffff77g10/dg13/3fdf5g12/7g42/bfff3fffff77g46/9f",
  "ffdg67/bg18/efffedeffffffffbf9g16/8g11/d9fffffffbffddeg12/bfbg12/cffbffbbfbfffbg13/6ff",
  "ffe7ff7g29/6g11/6ffffffffeffffeg35/6g23/eg45/4dg10/dg17/3f7g20/bfaeg16/0fffff66g10/0g1",
  "1/8g28/dfeg15/777fffffffffddffffffeg177/0g52/dcfffff7ffffbfff"]

/-- Packed bitset 80 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask80 : Nat := sunMask% [
  "g142/dg11/eg13/afff8g11/cfffffffeg27/dfffffdfbfffa7g258/7fffff7ff44eg10/cg11/5f7fff4g2",
  "3/bg12/e7ff77f7fff5g11/8ffff33g137/ag17/cg10/a9g17/cfffffffeg27/bffffdffffffcffffeag38",
  "3/4g11/1g11/9ffff00g11/0fffffffefffcfffffffefffff7ff77f7fff7g10/9afbff22g143/77g40/77g",
  "23/7ffff77ffff5fffdffffffff7fffff7g12/6fffeg31/7g27/aeg11/6ffffffeg10/efffffffff7f6g65",
  "/7g23/7g14/dg27/eg35/affcg24/efffffffeg26/defaffeg18/cffffdg12/8g11/9ffff18g11/ag11/9g",
  "16/bffffffaffffdfffff18g23/defffcdeg21/cdg30/eg11/effbg24/eg19/efffffeffffffffbg12/eff",
  "fff0g23/cfeg15/3g11/efffff7feffb2g172/dg11/dg29/bg45/efff66g41/7ffffffefffeeg11/7g23/6",
  "g22/9fffff77g22/9f3fdf5g11/17ffffffbg16/7g10/9fffffffbfff9fbfffb7g12/efffeeg14/bf8g11/",
  "9fefdg26/eg11/eg10/dg17/ag22/cdg11/cg16/eg10/dg12/ccg28/cfffffddffffeeg13/effffe7ff5g2",
  "9/6g20/affffeg11/6g15/dffbffff6bfbbf7g12/7fff8eg44/dfcg10/dg16/b7f7ffffag15/beaeg16/0f",
  "fff766g10/0g10/b9g25/affdbeg12/bff377g12/bffbaeg171/affffd0g52/dcfffff5fffffaff"]

/-- Packed bitset 81 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask81 : Nat := sunMask% [
  "g46/efffffdg11/eg12/eg11/6g23/6fffffeg48/bfffbg11/7fffffffbf9g23/9fffffffffbfff3fffff7",
  "g253/7fff1f7ff64eg10/eg13/7fff5g19/bfffbg11/de7ff77f7fff5fffffffbfffbefff77g137/bg17/4",
  "g10/80g17/5fffffffbfbg21/bf9f3ffffddfffff7ffff6g384/4g11/1g10/e8f3ff40g10/40g11/8g13/3",
  "ff77f7fff7g11/3ffffeeg19/7ff777ffffffffbf3g11/df3fd15g43/3f9fffffdddffffff7bfb7g18/dff",
  "fff7g65/57fffff7ffdf5fffdfffffff77fffff7g12/7g35/7g14/7f6g23/eg17/efffffffff7f6g34/7g1",
  "1/5g18/7g18/7fff57g14/dg63/bfddg40/bfffbfbg15/bfbeg18/cfffffeg23/8f7ff18g10/78g11/9fff",
  "ffff7fffdg11/bffffdfffff3bg23/cefffedeg21/ccg27/dffeg11/eg27/eeg13/7fff66ffffdefffffff",
  "fbg12/c4ffff04g10/df7fffffffffcceg12/7ff3ffff9ffffffefefff77effb27g46/dfffff5g11/dg10/",
  "dg77/bg12/cffffd4g11/6f7fffffffffdg13/7ffbff7ffdg38/7ffff66g41/6g22/77g23/6ffff66g16/9",
  "ffff777g21/b9f3fd95g11/17ffffffbg11/7fff57g18/bff73fffff77g46/9f7fdg23/9fffffffff7g11/",
  "7fdfdg17/bg18/6fffe5eg10/dg11/7ffff0g11/55g10/cdeg11/6fffbg11/cfffff37ffffag14/7ffff67",
  "ff7g29/6g11/4ffffffffbffffeg11/6ffffffbg11/bffff6bg21/8eg45/4ceffffffffddg12/dfffb3f7f",
  "fdfbg15/bfaeg16/0fffff66g10/0g11/8g25/bfffbeg11/7bfff77g10/dfbffffeg158/bg17/d0g52/dcf",
  "ffff7ffffbaff"]

/-- Packed bitset 82 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask82 : Nat := sunMask% [
  "g154/eg13/efffeg11/6fffffffeg33/eg265/7fff3f7ff66eg10/eg11/6f7fff6g11/6g25/7ff77g10/ee",
  "fffffbffff33g137/ag28/abg17/efffffffeg17/bffbg408/6g11/3g11/bffff22g11/2g11/eg16/77g16",
  "/7fffff77g139/7fff77g40/77ffffffbg17/3fff77g17/7bffff7g12/6g10/7g41/7g39/efefffffffff7",
  "f6g166/effffeg84/efffffeg23/bffffbag11/ag28/bg17/3bg24/efffefeg21/ebg30/eg34/beffffbg1",
  "7/eefffffeg21/eeffff37g22/eeeg15/3g11/efffff7fefff3g138/ag17/eg10/eafbffbbg23/eg31/bff",
  "bffeg23/efff66g41/7g47/6g22/bfffff77g41/7g42/bfffbfbfffb7g12/effffefffffeg18/efffag30/",
  "eg40/bg133/effffe7ff7g29/6g20/effffeg33/7f6fffff7g17/eg27/eag46/7f7g22/beg16/2fffff66g",
  "10/2g10/baffff7g25/eg15/377g16/b6g171/afffff2g53/efffff7fffffbff"]

/-- Packed bitset 83 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask83 : Nat := sunMask% [
  "g129/6f7g15/6f6ffff7g13/efffefffff66ffffeg41/eefffe66g247/eff3efffa7f7bff7f7ff66efeffe",
  "efbffbfffffff7eff6f7afa6fffff7efbffeg25/7ff77g10/eefffff6ffffbbg125/bffbfbfffbg29/bfbb",
  "g43/bbfbg147/afffffaf7fffbg17/3g11/afffff6g11/3g31/7g17/7fff6g128/2ffbfffff7fffefff66e",
  "g10/3ffffffff3ff2ff3fa2fffff2ef3ffag46/6fefff33g131/77fbg17/3ffbfffffff7bg10/bfff37f3f",
  "ff7g24/3ffff7g16/77bfff37faff37faff7766ff7efeff776ff77ff3fff7g18/efff3ffffff7g24/6ef7f",
  "7g11/efffffff6f77fff7ff7g12/7fff7ff7fff7g24/bffff7g48/bg18/beag12/6ffff6efffff7fffffff",
  "fbff6fff6bffffff6g46/eg10/ebfffa6fffff6fff77ffeffff7ef76ffeffbffbffffffff3fbbffffbag11",
  "/ag26/be3g10/effffff3aff66ffffafffffaeefffafffefefefefefffeg13/bfebg14/befbg46/ebeffff",
  "bfff7f6ffb7b7fffffeefffffefffeeefbff7g10/eeffffb7g38/bf37fffffffffeefffff67fff63feg127",
  "/aff7f72ff7ffffffff6f777g13/afebf3ffb3ffffffff7g29/eff77g12/bffbffeg13/efffffffffefff6",
  "6f7ff6eg13/bffffefffffffff6ef3eff7g25/bef7g150/7fbfff7f6fffeffffe7feffeeg13/affafffffb",
  "g39/eg25/b7g125/eg11/e7ff7f7g25/e6eg13/7g25/eg19/6f6ff7ff7feefaefffffff2fffefffffffffe",
  "fef3ffb7ffffff76feag15/efeg26/bfff7g12/bffeefbeefbefaffaefaff7ff2ff6fffff66fff7f6f7fff",
  "7fffffffffbaff6ff6g38/afbg18/a6feg244/"]

/-- Packed bitset 84 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask84 : Nat := sunMask% [
  "g147/7ffffff7g17/efffffefffffeg47/7g256/afffbff7f7ff76ffeffeffbffbfffffff7eff6f7afa6g1",
  "1/eg25/7ff77g23/bg130/bg35/bbg43/bg156/af7fffbg17/3g11/afffffeg11/3g49/7g135/bg13/66g1",
  "1/3ffffffff3ffbffbfe2fffffaff3ffag46/6g141/bg17/3g10/7bg10/bffffff7fff7g24/3g22/7bffff",
  "7fffffffaffffe6fffffffff7fffffff3g22/efffbffffff7g24/6ef7g44/7g35/bg53/bg18/beag12/7ff",
  "ff6efffff7ffffffffbff6fff6bffffffeg57/eg11/7fffffffeffff7ef7effeg14/bfbbffffbag11/ag26",
  "/be3g17/3bg20/afffffffefffeg17/bfebg14/bffbg47/bfffffbfffffffff7bg17/effffff7g10/eefff",
  "fb7g40/3g17/67fff7g136/7g11/7f7g33/7g66/efffffffffefff6ff7ffeg14/bffffefffffffffeff3eg",
  "28/bef7g158/6ffffffffe7feffeg14/bffbg45/eg25/b7g138/7ff7f7g27/eg59/6f7g19/bg13/efffbff",
  "bg11/ag44/bg22/bfffbffffffffefffff2ff6fffff77fff7f7f7g13/baffeff6g38/bfbg19/7g246/"]

/-- Packed bitset 85 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask85 : Nat := sunMask% [
  "g147/7f6g18/efffefffffe6ffffeg41/eeffffe6g247/eff7efffffffbff7f7fff6efffffffbg11/eff6f",
  "7affefffff7effffeg25/7fff7g11/efffffefffffbg392/bg11/afffff6g61/7fff6g128/6ffffffff7ff",
  "fefff76eg10/3ffffffff3ff2ff3fbafffff2ef3ffag46/7fefff3g135/bg17/3g11/bg10/bfff77f3fff7",
  "g24/3ffff7g17/7bffff7feff77ffffff6eff7ffeff777ff77g29/3g56/ef77ffffff7g16/7ff7fff7g24/",
  "bg87/7ffff7efffff7g11/effffbg65/bfffeg11/7ffffffffef76ffeffbffbffffffff3ffbfffffag11/a",
  "g47/aff7fffffeg17/efffefefffeg13/bg17/bg62/eg11/eefffffeffffeeffff7g11/effffbg41/37g16",
  "/7fffff3g147/eg17/eg94/efff66f7ff6eg28/6ef3fff7g28/7g158/efffeffffeffeffeeg13/bffbffff",
  "fbg65/bg126/eg11/e7ffff7g89/6fffff7ffffeefffffffbg15/efbffbffffffffeffag17/eg43/bfffeg",
  "20/6ffefffff66fff7f6f7fff7g10/eff6g62/effeg244/"]

/-- Packed bitset 86 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask86 : Nat := sunMask% [
  "g149/7ffff7g13/efffefffffefffffeg41/effffff7g262/7f7ff76effffeeg16/6f7ffe6ffffffeffffe",
  "g25/7ff77g10/eeg11/bg166/bbg43/bffbg257/7g145/efffe6eg10/3g11/bffffa2fffffaeffffag46/6",
  "feffff3g175/bg10/7g24/3g22/7bffff7g12/6fff7fffff776ff77g25/efffbffffff7g41/eg10/7g19/7",
  "g35/bg87/7ffff6efffff7g11/6fff7bg53/eg35/7ef7fffefffffbg10/bbffffbag11/ag28/3g17/3bg24",
  "/efffefefffffeg15/ebg64/ebeffffbg17/eefffffefffeeeffff7g10/eeffffb7g40/3g11/efffff6fff",
  "f7g135/7fff7g10/77g17/bf3ffbbg41/77g12/bffbg26/efff66ffff6eg28/eefffff7g28/7g162/effff",
  "efffffeeg16/ag71/bg138/e7ff7g29/eg13/7g45/6f6g23/efffffffffefeffffbg10/eag89/efffff66f",
  "ff7f6g15/bag46/bg266/"]

/-- Packed bitset 87 in the quad geo6r08neg x certificate. -/
noncomputable def certificateQuadGeo6R08NegXMask87 : Nat := sunMask% [
  "g149/7ffff7g17/efffffefffffeg48/7g259/bff7f7fff6ffffffffbg10/7eff6f7affeg11/eg25/7fff7",
  "g23/bg362/bg11/bg17/bg11/afffff6g11/3g49/7fff6g128/2g16/76g11/3ffffffff3ff2ff3fbafffff",
  "aff3ffag46/7fffff3g135/bg17/3g10/7bg17/7fff7g24/3g22/7bffff7fbff37ffffff6eff7fffff77g3",
  "0/eg35/6ff7g21/ef77g26/7fff7g112/7ffff7ffffff7ffffffffbff6ffffbg69/b7g10/7ffffffffeff6",
  "g17/3ffbfffffag11/ag47/bff6fffffbg23/eg17/bffbg14/bg50/bfffffbfff7f6g29/7g11/effffbg41",
  "/3g17/7fffff3g134/77g11/6f7f7g13/effff7g12/7g76/efff6ff7g17/bffffefffffffffeff3g32/7g1",
  "67/effeg92/bg139/7ffff7g89/7g10/affffffffag17/bffbffffffffeffag61/bg12/bffbffffffff2ff",
  "ffffff77fff7f7f7g13/bafffffeg40/bg21/eg244/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R08NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R08NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R08NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R08NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R08NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R08NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R08NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R08NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R08NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R08NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R08NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R08NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R08NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R08NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R08NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R08NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R08NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R08NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R08NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R08NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R08NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R08NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R08NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R08NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R08NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R08NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R08NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R08NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R08NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R08NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R08NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R08NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R08NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R08NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R08NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R08NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R08NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R08NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R08NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R08NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R08NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R08NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R08NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R08NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R08NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R08NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R08NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R08NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R08NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R08NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R08NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R08NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R08NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R08NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R08NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R08NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R08NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R08NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R08NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R08NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R08NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R08NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R08NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R08NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R08NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R08NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R08NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R08NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R08NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R08NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R08NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R08NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R08NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R08NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R08NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R08NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R08NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R08NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R08NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R08NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R08NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R08NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo6R08NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo6R08NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R08NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R08NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo6R08NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo6R08NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [9082, 9098, 75412, 9129, 29842, 22376, 54802, 54818, 22452, 101, 9157, 48203, 230849, 246926,
    9212, 52728, 9226, 40921, 9238, 104161, 54564, 9363, 103761, 161550, 29917, 113764, 30999,
    9296, 9317, 55048, 9468, 9399, 246948, 63378, 9420, 75713, 9481, 242795, 9440, 9504, 89246,
    52542, 9557, 219499, 9865, 9919, 9743, 9951, 215073, 9653, 270114, 9845, 10137, 263182,
    131587, 10096, 23339, 164414, 9625, 9638, 10188, 9804, 9813, 224027, 134818, 24289, 9770,
    9978, 10149, 75880, 56152, 10021, 113800, 10204, 55816, 23383, 10073, 10245, 10165, 143101,
    1638, 249215, 175469, 231691, 10851, 56020, 11109, 236609, 31604, 10889, 850, 10656, 257213,
    10970, 10505, 10259, 10217, 56046, 55435, 175575, 211751, 50305, 112033, 10522, 10236, 219671,
    64120, 10339, 38536, 155517, 38545, 131618, 31649, 10534, 76625, 10995, 120193, 240219, 64456,
    10652, 10572, 163297, 10774, 10796, 112241, 11084, 64306, 11018, 23182, 10048, 28381, 155173,
    53094, 82590, 1996, 53342, 65918, 12362, 41701, 66014, 11792, 336792, 11270, 104724, 309705,
    12041, 11418, 251115, 185864, 155313, 33899, 219982, 12131, 13001, 11589, 93604, 12284,
    146952, 1874, 11616, 267422, 91956, 11641, 262289, 56365, 11200, 144179, 42214, 11231, 109825,
    11812, 41716, 185300, 38829, 302077, 11856, 11312, 11340, 11936, 25367, 81343, 11385, 92514,
    12054, 11465, 101137, 11516, 23959, 272820, 203658, 332942, 53306, 284397, 12217, 2400,
    170670, 235989, 256278, 288943, 12329, 2545, 43124, 76938, 261730, 11657, 12348, 134238,
    120715, 13068, 151995, 76973, 12396, 41729, 12405, 315131, 12467, 12003, 12511, 203738, 12515,
    12528, 267379, 222568, 51501, 52578, 2780, 31991, 14489, 14505, 14556, 14572, 236905, 226923,
    148285, 14639, 12661, 260845, 13561, 132440, 206450, 253201, 42566, 84257, 43543, 13574,
    320573, 13782, 13813, 90325, 13852, 12809, 305921, 12892, 14042, 12899, 153972, 297524,
    127952, 12938, 52145, 24222, 92059, 155223, 12067, 11539, 11564, 258606, 15158, 3367, 162671,
    11664, 13055, 215697, 200192, 13091, 12447, 36215, 36002, 132301, 56647, 14239, 102951, 32273,
    14246, 15244, 13167, 13178, 25560, 13193, 13210, 147528, 176859, 37400, 85463, 14383, 15321,
    237122, 14419, 3609, 83860, 13404, 43364, 14464, 39458, 155953, 13423, 118231, 192359, 90177,
    14620, 15402, 258792, 32413, 83922, 135278, 14687, 252936, 36407, 202695, 12673, 284433,
    29217, 13670, 3029, 114730, 52065, 12739, 121826, 38110, 13766, 177085, 12796, 13861, 13942,
    171677, 15491, 156670, 68861, 15013, 14076, 14092, 14105, 14117, 4845, 271261, 112497, 12960,
    114366, 31842, 12297, 120798, 265371, 42375, 166770, 13141, 15187, 226786, 122092, 209267,
    15286, 13349, 210688, 93725, 15328, 4400, 145944, 155117, 272999, 66878, 14588, 147995,
    118280, 122983, 249480, 90216, 14703, 14726, 14757, 78413, 29192, 28593, 13653, 131448,
    302626, 12729, 12762, 14892, 320545, 81517, 143265, 285229, 12874, 13973, 68888, 15081,
    135332, 160672, 15132, 15552, 209828, 177480, 210897, 15138, 14197, 14211, 15180, 192168,
    15353, 13609, 52852, 122417, 106539, 12774, 67153, 100050, 15097, 67421, 83988, 15117, 14185,
    26007, 15615, 307291, 156801, 69049, 15653, 26024, 320580, 110415, 110429, 238470, 349313,
    15664, 285361, 15699, 296941, 15715, 340477, 15775, 15779, 338130, 271368, 198376, 15865,
    342833, 340495, 307654, 116025, 363750, 15903]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [139442, 15940, 15962, 244187, 5151, 257257, 16038, 285592, 16048, 359880, 16064, 278052,
    206488, 306364, 110536, 357729, 175899, 16662, 320752, 267940, 193015, 227606, 116727, 202827,
    16821, 209534, 299435, 315398, 353383, 16896, 16917, 149352, 338248, 204342, 139839, 17001,
    279080, 332055, 17050, 17061, 317584, 353447, 359245, 32820, 36695, 17097, 363375, 227942,
    17110, 44767, 278627, 247869, 32852, 327405, 345016, 189387, 316909, 335635, 228050, 345665,
    17427, 140136, 244811, 268144, 358108, 289421, 249784, 6207, 357232, 291771, 6256, 132707,
    257771, 262001, 363761, 254304, 309052, 291860, 59735, 123652, 294265, 212514, 17525, 6483,
    228232, 123732, 95476, 6601, 287837, 45369, 17584, 17603, 17628, 360717, 17644, 309107,
    225296, 30609, 308830, 146529, 337550, 210502, 298265, 236705, 17846, 314073, 140451, 351928,
    363099, 17941, 17989, 18021, 326719, 134725, 150132, 302126, 308061, 18176, 18204, 268569,
    18227, 341339, 268610, 7500, 179136, 254573, 303154, 259762, 18320, 168423, 152803, 18361,
    290331, 268735, 18378, 18384, 7846, 301191, 289824, 18490, 18504, 18512, 135649, 338052,
    310097, 245416, 18582, 201858, 354448, 259873, 336709, 283693, 320440, 124903, 141082, 79580,
    18805, 60690, 18821, 18847, 206262, 347491, 18892, 213003, 18899, 249980, 7996, 358852,
    338903, 18927, 18956, 357073, 236667, 19040, 242504, 19164, 19171, 19196, 96605, 282151,
    266284, 46567, 19242, 19311, 8399, 289987, 199211, 96871, 343455, 351202, 19391, 125376,
    19427, 258465, 19445, 19459, 19487, 330740, 125465, 19493, 152650, 73204, 329604, 319062,
    301287, 363259, 46940, 19561, 19578, 19632, 187592, 162291, 182648, 331700, 26871, 19791,
    162464, 189697, 245816, 19820, 19881, 303102, 312535, 19936, 213181, 19999, 269378, 20025,
    229200, 335948, 20111, 284049, 234270, 20118, 20138, 339541, 20175, 20198, 61870, 33262,
    361349, 358868, 20219, 54764, 218611, 231298, 20298, 20304, 191096, 200610, 133216, 229357,
    20348, 74008, 62255, 107954, 326238, 20410, 248507, 20485, 20505, 62344, 20518, 62375, 20569,
    296196, 20582, 310340, 274290, 20636, 326417, 20668, 20683, 338465, 205416, 20757, 360953,
    20768, 360002, 20825, 97758, 20915, 20940, 20959, 20970, 292814, 338497, 21043, 21068, 296247,
    229588, 21100, 360722, 225542, 289112, 74456, 308475, 37101, 302040, 321608, 21219, 21251,
    151362, 327884, 343621, 21274, 355421, 231641, 126491, 21430, 21461, 21564, 21583, 111467,
    21609, 321918, 117527, 21667, 21702, 21712, 299275, 21734, 21748, 40203, 312605, 355270,
    21781, 142597, 40699, 21817, 181083, 313316, 208996, 286728, 181195, 360836, 341465, 21884,
    352066, 21930, 109314, 175288, 21964, 304899, 62871, 336120, 281623, 21983, 21996, 343819,
    169873, 22076, 314932, 22111, 22121, 246848, 318877, 85281, 136141, 209053]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [7, 90904, 27471, 30943, 34173, 230802, 22345, 102354, 27498, 9149, 27590, 82029, 22394, 80,
    35298, 85298, 30963, 185, 201, 80539, 143033, 31075, 31327, 214856, 229979, 22682, 9547,
    28017, 31103, 27643, 22854, 27686, 27935, 129380, 27939, 31141, 143017, 31135, 22999, 225995,
    214999, 55204, 31439, 34248, 23091, 22787, 242990, 196946, 23013, 31241, 241997, 137212,
    27973, 120314, 22924, 203561, 31274, 170300, 28779, 776, 38304, 317394, 197616, 214929, 28159,
    206936, 40350, 31465, 164568, 131682, 164343, 80749, 1036, 51174, 202455, 91068, 41226,
    136145, 27840, 34270, 120433, 63931, 100868, 35387, 31644, 10742, 54535, 23235, 34302, 127470,
    48321, 243052, 265268, 242013, 101518, 29039, 152007, 265384, 146369, 23041, 38507, 84079,
    173187, 31334, 85891, 91931, 30063, 63847, 146828, 964, 271270, 81101, 32210, 25134, 120646,
    41626, 101531, 171230, 183569, 31780, 123066, 121880, 24970, 27631, 321726, 31308, 1420,
    28739, 23948, 37348, 28826, 215281, 28858, 288957, 328366, 170635, 196621, 271121, 247119,
    36163, 25196, 144351, 144240, 261714, 286888, 146976, 103563, 87191, 92307, 200270, 67720,
    122310, 122963, 138192, 42559, 86110, 48802, 66167, 67174, 32485, 24837, 32538, 42916, 92468,
    39683, 77842, 25001, 39754, 165940, 53520, 24228, 48988, 3219, 51121, 76349, 83389, 28804,
    238286, 11521, 206418, 54086, 42105, 247345, 25201, 185922, 3476, 130447, 42202, 28528, 36204,
    13247, 286871, 90163, 31957, 250818, 215789, 2810, 240407, 93140, 4544, 58798, 4567, 106144,
    32392, 32047, 132429, 3893, 36089, 177003, 24642, 28617, 118356, 24712, 78561, 137898, 166929,
    81465, 13885, 32556, 238258, 105780, 24146, 138825, 181879, 67495, 113021, 235848, 25958,
    160690, 138844, 4816, 224482, 15576, 28688, 207736, 111221, 209438, 336832, 116315, 36585,
    32783, 333051, 32804, 272686, 29455, 26236, 323473, 331327, 94945, 82890, 44895, 289125,
    45075, 149684, 204505, 329476, 304302, 140265, 220653, 36727, 45357, 258149, 17669, 157588,
    262809, 45546, 30638, 144044, 71853, 231520, 133875, 140502, 341309, 352410, 26479, 304381,
    7522, 275521, 124480, 7838, 33027, 140966, 268937, 254723, 324704, 141155, 289002, 96654,
    310801, 96685, 285073, 8468, 144202, 53731, 46860, 130770, 313266, 190971, 158723, 134512,
    33158, 125955, 33205, 47322, 145348, 187867, 27087, 73802]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [63, 37195, 34149, 22304, 127064, 27658, 254, 34181, 31107, 215024, 33536, 63616, 34282, 261773,
    120013, 85351, 34230, 1508, 82226, 232001, 75919, 285117, 98516, 38604, 40301, 85521, 214888,
    111534, 154016, 222173, 63661, 215102, 104556, 83457, 2316, 144175, 145890, 34416, 22485,
    33850, 37614, 164641, 49665, 35734, 127718, 24395, 270280, 11187, 34963, 279744, 121052,
    232793, 145813, 186036, 176917, 32358, 67862, 2973, 42666, 134313, 34406, 146053, 105828,
    24183, 300269, 198399, 111378, 79129, 6170, 302717, 190742, 360568, 230221, 299851, 7057,
    71886, 124298, 205816, 361569, 204910]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [221764, 63, 22287, 22304, 127064, 119912, 120013, 285117, 1536, 86311, 22485, 88728, 164395,
    98516, 85351, 33626, 197357, 14463, 92350, 134313, 33536, 23206, 37614, 41397, 127718, 53104,
    147186, 144522, 279304, 106103, 176919, 32358, 3712, 130557, 41903, 93287, 320270, 34057,
    36544, 111378, 295296, 6170, 345618, 302717, 190742, 345133, 38249, 299851, 7057, 280481,
    305460, 124298, 205816, 361569, 310829]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [63, 34149, 22304, 221, 112, 27658, 88381, 254, 31107, 34181, 33536, 214701, 85351, 35349,
    34230, 285117, 261773, 1536, 98516, 215102, 38604, 164641, 35365, 145813, 85521, 164395,
    37614, 23256, 76493, 83457, 120378, 92814, 145890, 134313, 1043, 23474, 89580, 23903, 35734,
    127718, 24395, 173753, 103827, 270280, 11187, 23782, 121052, 211778, 14463, 92350, 32358,
    216193, 230125, 146053, 320270, 105828, 24185, 4301, 77903, 111378, 268077, 190742, 71886,
    124298, 361569, 125417, 35449, 347608, 27039]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22287, 37195, 127064, 254, 50900, 40301, 119912, 33626, 63182, 33536, 34282, 120013, 232517,
    75919, 34799, 275265, 134929, 82226, 111876, 33850, 40312, 240225, 83474, 23531, 22485, 33632,
    214888, 127192, 51085, 63661, 55969, 197357, 41397, 28179, 2316, 92814, 145890, 34880, 23840,
    56679, 164888, 35929, 127718, 24395, 144906, 203868, 262155, 34963, 147186, 106103, 25640,
    128429, 42666, 34406, 24183, 300269, 34057, 204182, 79129, 6170, 204479, 302717, 345133,
    360568, 299851, 7057, 305460, 233994, 205816, 361569, 286164, 282099, 310829, 37488]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [221764, 22287, 82034, 63, 27438, 230802, 80209, 22304, 88381, 75476, 80, 22537, 22394, 22403,
    22467, 22419, 27521, 119864, 22485, 109559, 31327, 22854, 85427, 35298, 119826, 22710, 129,
    88728, 130260, 27643, 82199, 23013, 22812, 22787, 22924, 343, 85375, 197616, 242990, 119700,
    114079, 225995, 104279, 334, 197357, 31509, 22627, 23206, 38507, 120490, 23548, 23091, 22949,
    25078, 35362, 240225, 22821, 23007, 1536, 1567, 23041, 100243, 197271, 3219, 76225, 23500,
    23414, 201544, 86311, 92350, 4522, 43530, 321726, 64148, 54060, 23466, 23903, 91931, 53035,
    49883, 35840, 83389, 243240, 242013, 23638, 41626, 243463, 24479, 43239, 43304, 252915,
    211033, 66836, 106103, 92411, 4618, 226492, 171601, 24837, 48361, 160491, 1571, 28439, 252580,
    23948, 3268, 89713, 32210, 12985, 101518, 127745, 143151, 38624, 164931, 165373, 162672,
    53104, 25295, 183569, 147313, 24527, 53142, 25439, 33952, 115204, 36307, 42487, 35819, 2810,
    106144, 3712, 36380, 87554, 25686, 3893, 25711, 243906, 43594, 130557, 211997, 219874, 24712,
    41903, 25797, 78644, 39077, 161720, 203809, 166946, 94034, 25871, 320270, 105731, 25872,
    170990, 164020, 155805, 265769, 23756, 307444, 1781, 54643, 24367, 25146, 23984, 23772, 25183,
    247345, 25196, 41647, 25201, 25237, 4377, 2640, 3567, 30446, 135004, 78221, 53382, 25354,
    252721, 138416, 25546, 14295, 13247, 88999, 317386, 33994, 14463, 2864, 25663, 152209, 223716,
    177003, 4685, 24643, 253271, 314577, 25747, 156326, 170811, 342094, 43651, 14940, 24783,
    25840, 237757, 267003, 241768, 282860, 36563, 161979, 227261, 5087, 308920, 43992, 341888,
    111378, 16092, 69771, 302095, 295296, 116315, 227508, 361957, 267961, 90657, 266448, 6170,
    345502, 6220, 310934, 178842, 197113, 363791, 345133, 26377, 6681, 299800, 359995, 128832,
    71853, 232245, 280481, 296803, 26500, 283501, 327320, 335019, 72904, 335783, 361569, 310188,
    8055, 150615, 183458, 204945, 332720, 46819, 144202, 26822, 19743, 350679, 255042, 288394,
    333434, 277441, 141631, 276187, 304645, 130887, 312564, 191527, 218815, 40044, 189854, 362126,
    199539, 47495, 27141, 113488, 260519, 27164, 27178, 27193, 264923, 52682, 180908, 40163]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
/-- Ordered certificate data `quadGeo6R08NegX_c8` for the quad geo6r08neg x case. -/
noncomputable def quadGeo6R08NegX_c8 : List Nat :=
  [7, 34173, 27471, 30935, 82029, 102354, 27590, 201, 31439, 221, 80539, 28031, 241997, 27686,
    229979, 120013, 27498, 27935, 129420, 27939, 31184, 285117, 214999, 27973, 41226, 9547,
    164395, 146369, 28159, 10005, 100920, 48321, 243052, 28773, 131682, 85351, 80393, 226155,
    127470, 64210, 10742, 35891, 170635, 127642, 146976, 144945, 29039, 147186, 134268, 240407,
    93140, 3737, 28310, 32538, 127192, 84049, 34270, 170300, 76349, 63931, 41210, 30063, 63847,
    76264, 2174, 51720, 64836, 81101, 28826, 54086, 28480, 130447, 36204, 176893, 40520, 31776,
    176919, 42501, 93768, 132429, 28617, 123066, 42916, 32556, 111221, 336832, 44895, 350604,
    289127, 149686, 220653, 17669, 303458, 254723, 205816, 46371, 240664, 8468, 158723]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 3, 3) (0, 1, 1) quadGeo6R08NegX_c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [52527, 29817, 75912, 222134, 164267, 30042, 9275, 127292, 63347, 225683, 231393, 52944, 41226,
    137141, 31421, 38358, 120013, 247064, 226014, 164395, 463, 9569, 1648, 185186, 22656, 120618,
    1610, 237117, 28064, 33673, 809, 28779, 232548, 963, 111876, 319, 1343, 127396, 117874, 48476,
    10928, 2235, 281805, 3737, 28310, 10005, 80393, 226155, 76596, 41196, 1500, 111907, 35891,
    1738, 164862, 3317, 81198, 220009, 2378, 196285, 127642, 65931, 14412, 250334, 2908, 33766,
    213815, 103383, 127192, 260711, 1401, 1596, 1142, 55969, 98583, 63931, 30160, 207201, 195323,
    92740, 28480, 215464, 30406, 30111, 3535, 173776, 173478, 54459, 83840, 185607, 176893,
    251083, 93698, 256319, 93140, 185752, 3825, 43628, 115389, 166970, 34050, 216397, 341074,
    45341, 193470, 146410, 7059, 359041, 318682, 7210, 124165, 191322, 72833, 130691, 18931,
    229101, 110759, 234449, 318093, 50086, 363802, 210564]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [102354, 29817, 27590, 201, 75912, 27561, 119937, 163383, 158884, 27498, 33830, 31421, 109543,
    80539, 127327, 225683, 485, 85351, 129420, 52944, 214999, 27973, 9547, 285117, 463, 146369,
    28159, 876, 27606, 170052, 237117, 28779, 221, 1648, 127396, 76349, 120618, 30063, 309379,
    243052, 76493, 963, 131682, 32378, 3825, 28310, 30275, 226155, 260711, 28140, 98583, 22899,
    63931, 247064, 51022, 164001, 48321, 154063, 10742, 64836, 127642, 51431, 39221, 28979, 29039,
    101053, 256319, 103383, 34843, 164395, 76596, 34270, 131768, 38604, 63847, 64208, 164779,
    87122, 164862, 28826, 11523, 28858, 195323, 54086, 215464, 23782, 173776, 29075, 12480, 83840,
    66676, 39386, 176893, 31957, 40520, 270945, 138162, 238107, 333735, 42501, 36089, 129531,
    28617, 68286, 166970, 29317, 42916, 35020, 41982, 139029, 341074, 350604, 220653, 193470,
    359041, 71886, 124165, 191322, 60782, 325425, 325528, 363452, 8468, 141489, 187698, 318006,
    234449, 269634, 50086, 260475, 118771, 30826]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [27471, 30935, 102354, 119912, 29817, 222134, 163383, 202231, 164267, 27498, 9275, 30042,
    109543, 30015, 27686, 214999, 120013, 41226, 27935, 27939, 31184, 27973, 129420, 9539, 146369,
    9569, 28159, 247064, 237117, 117874, 10928, 85351, 10005, 34302, 30063, 127470, 41276, 809,
    222199, 963, 134268, 240407, 3737, 28310, 30275, 226155, 55969, 22899, 41196, 1500, 41210,
    28773, 2235, 35891, 35929, 41615, 30406, 29039, 191675, 147186, 30240, 34843, 127192, 80393,
    84049, 1401, 30160, 206936, 31388, 86690, 2174, 81101, 28826, 28858, 207201, 101531, 28480,
    56844, 134178, 30111, 30454, 326523, 184920, 29075, 109811, 25455, 263278, 39491, 93140,
    30469, 3825, 28617, 42916, 32556, 349343, 34050, 222770, 44895, 309947, 345618, 289127,
    204620, 17669, 335362, 7059, 359041, 298332, 205820, 158397, 179664, 199289, 318093, 314864,
    88179, 118769, 30826]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [221764, 90904, 22287, 63, 230802, 80209, 22304, 34173, 88381, 102354, 27498, 80, 27590, 201,
    22403, 22521, 31327, 221444, 85298, 85427, 35298, 27561, 80539, 27643, 221, 85521, 34230,
    22854, 130260, 28031, 9547, 27525, 129420, 225995, 85351, 85327, 23013, 22924, 242990, 120021,
    104212, 23235, 31509, 80296, 27973, 146369, 120578, 214999, 31274, 164568, 285117, 1536, 1420,
    86962, 27686, 103383, 23206, 85375, 98516, 37614, 91068, 258512, 28779, 23007, 170052, 164395,
    100920, 76493, 131682, 197397, 10821, 202433, 34843, 226155, 54535, 1036, 23041, 38507, 23903,
    38604, 243052, 23091, 80749, 91652, 28051, 1043, 76349, 63931, 30063, 48321, 203609, 10742,
    29039, 92350, 270945, 175744, 38304, 160491, 3219, 321726, 154157, 27840, 34270, 55787, 23256,
    23466, 91931, 53035, 76653, 49883, 242013, 196621, 121386, 39254, 39279, 39290, 38672, 106103,
    2814, 333735, 3712, 4618, 22627, 38921, 131768, 54060, 31334, 63847, 28439, 76264, 262535,
    164001, 64208, 29969, 105090, 243240, 37348, 32210, 127718, 38947, 185918, 144945, 25322,
    24527, 191602, 38873, 12480, 121583, 88999, 176893, 31957, 235083, 40520, 39424, 66836, 14463,
    31776, 215789, 119128, 287327, 122967, 32392, 135257, 36089, 211883, 223716, 129531, 230125,
    263102, 81457, 67174, 123066, 78644, 138742, 341880, 32538, 29317, 42916, 110303, 170990,
    28140, 38741, 309379, 11446, 28804, 265769, 89713, 28826, 11521, 28858, 127624, 54086, 41626,
    247345, 23782, 185922, 3482, 2640, 183569, 36204, 184224, 38857, 29075, 53142, 38698, 166286,
    53435, 231759, 275844, 39017, 14295, 13247, 138491, 39386, 185649, 32344, 147930, 33994,
    115204, 176919, 231790, 203163, 13505, 132429, 25659, 39530, 24637, 177003, 25731, 24643,
    253271, 28617, 24712, 41903, 211378, 4751, 39621, 25797, 93287, 30512, 13885, 106594, 146053,
    25840, 320270, 200961, 115511, 105780, 24147, 15588, 139029, 5087, 111378, 336832, 16146,
    346796, 116315, 101950, 332573, 44895, 350604, 309966, 190742, 289127, 149684, 345133, 244909,
    220653, 45357, 258149, 206963, 221993, 123910, 30638, 144044, 71886, 303458, 124127, 352410,
    191322, 337665, 124298, 18167, 325425, 350245, 324704, 363452, 240664, 183458, 285073, 264527,
    316577, 8468, 125417, 318510, 46856, 141489, 347608, 133104, 187698, 158723, 141631, 73490,
    356959, 343543, 218815, 40044, 40076, 251571, 358921, 349753, 323283, 362602, 97841, 113447,
    126325, 30826, 264923, 47708, 40163, 151738, 352057, 236537]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7, 40281, 30943, 27471, 37278, 31075, 30963, 40818, 214701, 52933, 33830, 31103, 229979, 27935,
    75868, 241997, 82029, 31107, 196946, 22787, 31439, 163282, 129402, 261773, 170300, 41226,
    33536, 35349, 197616, 27723, 28159, 31308, 120378, 144240, 130330, 312675, 134313, 27939,
    51121, 215156, 215102, 35365, 83389, 23948, 28169, 185484, 3314, 25134, 144150, 28204, 120949,
    25215, 146976, 265384, 36328, 238107, 93140, 32358, 32378, 106144, 143235, 138192, 297644,
    216193, 32485, 203809, 207736, 111221, 69770, 304302, 140265, 341309, 26479, 260020, 96685,
    357582, 144202, 218222, 323941, 145478, 276192]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [40281, 75476, 37278, 119864, 33830, 22537, 40818, 52933, 104203, 35349, 334, 119937, 343, 485,
    22949, 22682, 164310, 225683, 465, 129380, 88728, 134105, 463, 197357, 109716, 86311, 36328,
    32378, 129, 22710, 120057, 25078, 28159, 31308, 120323, 10451, 23500, 104279, 3268, 127642,
    24056, 101602, 43239, 312675, 3893, 2912, 243906, 203809, 114939, 232001, 197616, 76596, 1571,
    64148, 127396, 98583, 51121, 23948, 28169, 164862, 144150, 25201, 50660, 284854, 83840,
    147827, 256319, 238107, 106144, 143235, 128505, 283128, 68286, 241768, 227261, 69771, 90657,
    304302, 299840, 280481, 124165, 260020, 130716, 277441, 276192, 218658, 189854, 260475,
    315987, 267208, 113488, 151562, 180734, 266639, 52682, 180908]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [40281, 75476, 75450, 37278, 33830, 214701, 31061, 52933, 22345, 40818, 35349, 119926, 343,
    119937, 241997, 129402, 485, 120323, 55483, 225683, 75868, 465, 163282, 134105, 117774,
    261773, 120065, 105076, 76596, 55742, 31308, 120378, 36328, 32378, 129, 22710, 120057, 127396,
    28155, 98583, 109716, 10451, 35365, 40476, 86690, 121267, 127642, 130330, 49691, 101602,
    57198, 93079, 32358, 312675, 297644, 243906, 232001, 127560, 120531, 266923, 28169, 164862,
    185484, 25134, 28204, 146976, 284854, 131504, 31765, 129631, 121236, 83840, 57261, 147827,
    84218, 238107, 93140, 143235, 128445, 2912, 166589, 227261, 299840, 130716, 96685, 357582,
    346149, 363660, 246443, 151562, 180732, 335106, 126527, 342951, 40668]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [7, 30943, 27471, 75476, 22394, 127064, 88728, 229979, 196946, 241997, 82029, 31439, 197357,
    27935, 170300, 22787, 343, 170006, 22949, 27939, 41226, 86311, 81101, 197616, 28159, 144240,
    152060, 146976, 134268, 24837, 22710, 31308, 51121, 10451, 127470, 83389, 23948, 164862,
    185484, 170635, 25201, 265384, 240407, 93140, 32358, 32378, 92403, 106144, 138192, 3893,
    219874, 32485, 203809, 32556, 92468, 6170, 304302, 140265, 36727, 17669, 299800, 71853,
    280481, 341309, 26479, 361569, 144202]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 27471, 22287, 30943, 22304, 34173, 102354, 82029, 27498, 9149, 22394, 22467, 127064, 119912,
    153143, 63182, 50900, 202231, 100782, 31327, 33626, 22485, 33558, 185, 232517, 9539, 28031,
    229979, 27935, 85427, 225995, 33850, 27686, 27939, 75553, 22787, 27647, 31439, 88728, 214999,
    27973, 34248, 22682, 214929, 31141, 196946, 203561, 197357, 35700, 31184, 197616, 33609,
    63661, 932, 127192, 31274, 120013, 170300, 41397, 309304, 222240, 83474, 41226, 35514, 146369,
    30063, 240225, 776, 51085, 80393, 1401, 28159, 127470, 809, 64210, 28773, 23414, 28179, 27631,
    10005, 31802, 23235, 76225, 34302, 23948, 34831, 206936, 28804, 196621, 111876, 34843, 120433,
    23679, 173187, 134929, 28739, 252580, 88684, 54006, 83389, 35679, 238286, 28826, 35929, 42105,
    65402, 265384, 163656, 84049, 55969, 76349, 1189, 81101, 35717, 32210, 164888, 28858, 127718,
    188900, 288957, 101518, 120646, 36163, 258193, 101531, 25201, 163313, 144240, 54429, 56844,
    38624, 164931, 146976, 130447, 48427, 30111, 29039, 42202, 147186, 137758, 31776, 43386,
    200270, 143378, 106144, 25659, 48810, 24837, 42916, 32556, 123265, 285242, 85716, 24183,
    100007, 134333, 261746, 30310, 53520, 28688, 48988, 48361, 31309, 51121, 23041, 131768, 35891,
    28841, 24367, 41450, 170635, 247345, 28480, 81276, 185922, 29020, 3507, 28536, 36204, 250818,
    209280, 42487, 215789, 36342, 106103, 2810, 39491, 122255, 240407, 93140, 287327, 36380, 3893,
    42559, 265406, 41845, 211877, 42666, 130557, 25747, 28326, 211997, 138712, 24712, 303821,
    14940, 203809, 34406, 238258, 200444, 35029, 106742, 92468, 24147, 189954, 138825, 77842,
    25001, 39754, 235848, 300269, 202752, 36543, 36544, 111221, 139461, 295296, 207846, 167134,
    116315, 329150, 208112, 161172, 26236, 331327, 254132, 359893, 32890, 6170, 44895, 345618,
    289127, 351904, 197113, 345133, 329476, 204620, 17669, 45546, 299851, 7057, 71853, 280481,
    26479, 305460, 288157, 39868, 324870, 79483, 357261, 36815, 179210, 254723, 324704, 205820,
    39905, 361569, 344325, 240664, 361589, 33061, 36848, 363127, 228993, 144202, 318510, 46860,
    34687, 222109, 141546, 73490, 26956, 49279, 47322, 145348, 187867, 73802]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [37183, 37193, 80, 40301, 37273, 31103, 22345, 35298, 242990, 34799, 34442, 164568, 230802, 129,
    27590, 119700, 37580, 23013, 91068, 34282, 31075, 86797, 964, 206029, 80749, 27840, 48320,
    243052, 49620, 37349, 215281, 188631, 37615, 56679, 31334, 63847, 82226, 11521, 206418, 65827,
    183569, 103563, 30240, 197865, 37704, 93768, 4567, 138192, 132429, 128429, 25675, 88759,
    86110, 265318, 32538, 4332, 298062, 204906, 286164, 310801, 310829, 37488, 133104, 134512]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [37183, 37193, 75476, 80, 27438, 37306, 37273, 224846, 82034, 40784, 27658, 35298, 34442, 50231,
    235931, 41276, 35362, 243052, 31353, 129, 22924, 119700, 22949, 1500, 144013, 22821, 247064,
    237117, 23903, 23516, 30240, 29861, 188631, 37244, 321726, 104368, 41324, 23466, 30074, 54643,
    65827, 30406, 37692, 232824, 92350, 250835, 3737, 38054, 221620, 320270, 41980, 24230, 291357,
    102288, 186734, 183458, 141631, 158776, 246029]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [221764, 63, 230802, 40301, 201, 82034, 80, 242990, 85351, 35298, 22345, 27590, 119700, 23013,
    22854, 86797, 23164, 164568, 1536, 80749, 91068, 242013, 22924, 27840, 31334, 23466, 53035,
    63847, 76264, 243052, 183569, 14463, 92350, 92403, 122963, 138192, 67174, 32538, 38507, 23903,
    91931, 207201, 41626, 25196, 91979, 93768, 3712, 3737, 132429, 177003, 28617, 118356, 41903,
    39062, 123066, 320270, 111378, 82890, 149686, 140265, 130634, 38249, 337665, 96490, 264527,
    53731, 245752, 190971, 141631]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [37183, 37193, 27438, 224846, 37306, 40784, 82034, 37273, 75453, 37833, 172731, 34442, 374,
    242990, 22345, 129, 50231, 34799, 22710, 63399, 31353, 34282, 22924, 86797, 37580, 144013,
    964, 48400, 37244, 89141, 153760, 188631, 321726, 98541, 184663, 173364, 98823, 54643, 65827,
    30240, 197865, 4567, 3737, 48734, 38054, 221620, 210955, 5231, 353028, 279360, 349252, 183458,
    310829, 134512]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [32, 63, 230802, 27438, 235623, 219405, 29817, 80, 214798, 75543, 126993, 101, 172, 22419, 185,
    209086, 230, 85326, 9275, 161550, 63265, 23204, 23007, 63378, 245, 266, 109559, 396, 104142,
    297, 320, 351, 89246, 34779, 374, 52944, 34765, 127288, 38375, 319, 50803, 76087, 403, 175634,
    240168, 501, 252596, 120065, 588, 257825, 104201, 144385, 463, 241981, 27969, 620, 1014, 1343,
    84049, 1043, 111554, 249262, 265269, 1450, 1171, 10711, 64269, 23076, 248691, 222232, 175469,
    1610, 31329, 1264, 23714, 809, 252628, 10339, 85552, 35651, 63243, 1382, 260711, 1536, 86891,
    155517, 1142, 235672, 250445, 979, 949, 963, 1571, 3219, 76225, 1152, 1500, 876, 182996,
    127540, 1648, 55633, 1068, 1254, 237117, 23687, 219563, 757, 1401, 111579, 31476, 1638, 55700,
    1420, 144744, 1567, 1120, 63931, 127396, 38488, 91047, 117874, 221479, 1468, 3359, 221966,
    2400, 195323, 128078, 1884, 3408, 25198, 1920, 2026, 197905, 82615, 3232, 92514, 11446, 1717,
    35883, 112327, 206418, 1849, 247314, 2378, 165310, 92740, 1893, 2037, 261714, 215464, 165373,
    215481, 302544, 185918, 166157, 2076, 3491, 2671, 3535, 162763, 14282, 279304, 185966, 105224,
    2739, 58190, 3571, 35819, 13409, 3660, 3695, 3737, 113858, 2185, 164020, 92059, 1738, 81101,
    282539, 1770, 1781, 3317, 136647, 313370, 3407, 127745, 196285, 1859, 1919, 4377, 2051, 3452,
    2080, 133741, 54107, 65463, 215515, 173465, 29055, 41716, 49680, 114260, 53382, 241211,
    263354, 236768, 25386, 13119, 202513, 119597, 181522, 260878, 181538, 138416, 263264, 13167,
    115083, 152133, 263367, 307538, 36268, 112608, 3609, 2757, 2780, 4502, 270945, 66878, 4572,
    4579, 2864, 3804, 3875, 3893, 138632, 118091, 3923, 57511, 230125, 106443, 90365, 32082,
    202734, 191793, 15534, 135332, 38214, 39716, 3144, 49965, 3158, 198132, 4300, 165118, 15138,
    4835, 251545, 115611, 3289, 102427, 226244, 263310, 2640, 3507, 184224, 54459, 92004, 24060,
    101243, 11398, 198190, 15221, 159218, 66647, 143324, 105171, 4425, 250818, 4442, 281805,
    58269, 243554, 4489, 114541, 251624, 4598, 68590, 2908, 68593, 3833, 3850, 38052, 297733,
    135278, 4618, 4636, 53182, 243906, 129659, 4697, 4031, 166387, 130557, 119767, 4092, 249421,
    4115, 118367, 3008, 213815, 4230, 173310, 57560, 173666, 32116, 3194, 3268, 85448, 162724,
    173478, 52806, 57149, 251083, 15353, 106071, 119128, 3781, 4041, 293973, 122478, 156578, 4156,
    4165, 128636, 156008, 85716, 330862, 330352, 106918, 68946, 154455, 238324, 216228, 253505,
    285305, 100446, 192479, 326603, 262763, 258954, 275884, 317471, 177780, 344007, 81650, 212004,
    4899, 4922, 4953, 34050, 222703, 202759, 148520, 15821, 216397, 342833, 160987, 5087, 116077,
    340738, 44054, 5151, 178061, 44072, 5177, 213851, 210290, 216494, 221899, 5206, 5231, 44110,
    198482, 5257, 358148, 212174, 5286, 323460, 349956, 315303, 257412, 5366, 259252, 273124,
    5414, 253841, 227425, 224545, 5498, 318273, 5509, 5532, 5583, 5584, 350376, 298119, 139992,
    79182, 291491, 236362, 189387, 228050, 345484, 134382, 295497, 132646, 40582, 359890, 79265,
    345067, 337738, 358627, 293322, 348360, 341224, 339397, 212440, 299742, 17427, 39788, 210344,
    6073, 290206, 337010, 6131, 6170, 6207, 6220, 6256, 307854, 178863, 345515, 6336, 327928,
    95406, 354782, 45120, 358419]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [6435, 6474, 339886, 359527, 6522, 95476, 309069, 254344, 279412, 71547, 6582, 6601, 123759,
    193470, 6656, 6681, 6703, 225291, 244924, 222988, 6908, 6934, 7023, 326059, 161463, 7055,
    17810, 7059, 7078, 7100, 209739, 197363, 7120, 7167, 342525, 71886, 7178, 298312, 174465,
    7221, 7244, 346027, 233799, 212667, 305778, 7392, 161505, 217742, 7443, 84852, 355991, 7500,
    326756, 350561, 7514, 7555, 245197, 46139, 343022, 174655, 314111, 358656, 7635, 7695, 7722,
    7756, 7772, 273860, 18388, 323512, 7813, 179222, 277093, 336447, 153712, 350590, 362256,
    305812, 18582, 314171, 96111, 18688, 204824, 235338, 309495, 351963, 189658, 18741, 349600,
    60631, 248277, 305527, 346110, 81883, 354494, 350228, 130684, 7904, 7935, 7948, 284484, 7980,
    7996, 158397, 8115, 8179, 8236, 352327, 8277, 8330, 228948, 8361, 298781, 73128, 254948,
    351977, 168832, 179808, 46865, 8633, 261137, 229101, 8777, 61550, 8828, 206607, 135810,
    284049, 206530, 281041, 321163, 321176, 304593, 303568, 33201, 8901, 47267, 8953, 61883,
    354638, 180181, 229301, 195956, 73918, 188007, 333169, 235381, 318006, 107906, 239716, 141971,
    316268, 308353, 340619, 326238, 107968, 307016, 180362, 255311, 297493, 274305, 326365,
    239833, 326967, 205416, 201149, 348436, 252229, 180534, 20768, 266723, 230992, 205876, 338488,
    322849, 62769, 181256, 339703, 327154, 129278, 49824, 117675, 22060, 342224, 49438]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [88381, 75412, 22304, 9098, 40262, 82034, 27590, 22394, 29852, 54802, 54379, 75476, 9133,
    164267, 52720, 31327, 129415, 33851, 112, 130260, 129, 222134, 235655, 22710, 40854, 9395,
    53945, 22924, 55048, 119826, 83284, 9296, 22485, 30042, 137166, 22949, 63661, 52778, 10204,
    9951, 224962, 9813, 37224, 163220, 297367, 197357, 249215, 119700, 170990, 130302, 23041,
    247064, 240225, 31370, 181401, 27658, 103383, 242990, 98583, 100243, 832, 49883, 129473,
    76253, 201542, 104279, 103489, 23381, 54060, 34312, 25078, 120624, 22899, 30194, 38443, 10505,
    275111, 93698, 10005, 38507, 188675, 53035, 111084, 155805, 11465, 41626, 155757, 165357,
    314745, 236889, 118231, 2810, 14620, 28310, 51543, 148077, 25919, 87671, 181879, 24976,
    164089, 10149, 64148, 165174, 165194, 265769, 248935, 12112, 28000, 170607, 143151, 86064,
    25201, 164931, 56365, 30406, 215697, 104837, 318231, 43175, 24479, 128142, 25365, 12013,
    251768, 85463, 92411, 234949, 215879, 138655, 42734, 41903, 102769, 106752, 15081, 15107,
    4816, 323268, 24208, 84039, 160491, 226155, 51022, 109638, 23903, 23756, 164862, 184156,
    81198, 53094, 23984, 12284, 127642, 42138, 25237, 11641, 51227, 57787, 134632, 3567, 41697,
    247149, 53144, 231205, 269943, 275346, 36002, 15187, 25546, 105205, 12598, 163516, 289248,
    317386, 241327, 159460, 14399, 43304, 290602, 279816, 232824, 188821, 176588, 42443, 42487,
    34564, 48734, 68567, 25663, 43530, 4013, 24661, 302626, 118375, 78561, 106769, 68888, 41990,
    25003, 14107, 165940, 14117, 67507, 118153, 24228, 192395, 207540, 156727, 241707, 5119,
    16056, 338208, 337710, 6121, 123459, 259361, 244816, 349990, 209626, 204555, 359288, 309103,
    146410, 299800, 59944, 54271, 298265, 355111, 168357, 262229, 230230, 95877, 286106, 144370,
    179472, 72904, 245613, 39897, 296875, 130691, 18956, 245673, 8055, 150615, 277214, 19196,
    183458, 363394, 221028, 134047, 332720, 353177, 168866, 221095, 302425, 353570, 224927,
    292550, 110761, 318428, 20453, 260290, 304720, 312564, 255337, 341828, 40004, 200641, 358055,
    361716, 339018, 219316, 109493]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [221764, 22287, 22378, 54818, 22537, 9212, 22467, 75912, 27521, 30999, 119864, 9845, 113764,
    230849, 127113, 35298, 27647, 41226, 226014, 10021, 98483, 22812, 29888, 22787, 28064, 31600,
    240219, 22627, 111882, 181389, 65028, 15321, 148285, 9281, 76596, 24289, 10851, 55435, 28779,
    232548, 41414, 25097, 219982, 12314, 120827, 185607, 122204, 106103, 238107, 93140, 53486,
    22658, 48361, 28381, 112241, 10245, 41196, 23466, 38604, 28439, 31509, 114366, 242013, 93604,
    207201, 191617, 236212, 91956, 12362, 30111, 42224, 87048, 12396, 12405, 36213, 122016,
    105909, 14295, 13305, 33952, 14383, 14572, 14588, 185752, 224888, 93831, 206450, 152209,
    68770, 43628, 305032, 26007, 333385, 237757, 203989, 43992, 280007, 306364, 6304, 6361,
    197113, 271634, 17628, 299840, 318682, 141082, 199227, 231298, 329085, 343512, 189760, 108147,
    188190]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [221764, 50684, 164239, 119937, 219421, 37554, 164287, 75912, 54911, 145403, 127180, 164310,
    127113, 9142, 158902, 82215, 252541, 309319, 103510, 64111, 120379, 29888, 170028, 9248,
    104149, 22787, 262661, 98483, 22658, 30186, 170377, 181379, 111930, 15321, 114627, 28381,
    76349, 28744, 28078, 170422, 80891, 215979, 166111, 147101, 65867, 104876, 104713, 238107,
    177354, 166346, 114620, 152209, 147400, 1374, 104773, 76596, 136963, 170300, 41196, 28438,
    232548, 170546, 98660, 220009, 271129, 30111, 316216, 127825, 12481, 12557, 283085, 136266,
    215765, 190263, 177301, 122204, 14382, 37684, 33994, 52603, 185752, 105423, 58417, 112729,
    54145, 207485, 191971, 160748, 15625, 43992, 139416, 6304, 264212, 6528, 271725, 299840,
    283378, 141082, 154880, 239313, 160316, 305607, 320231, 248484, 229406]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [221764, 40281, 22287, 22378, 164239, 119937, 54818, 75912, 33830, 164310, 127180, 27643, 35298,
    183152, 158902, 240219, 9157, 127113, 80539, 9262, 252541, 75785, 146708, 111882, 170028,
    309319, 10021, 111930, 120618, 30186, 28744, 170375, 28064, 28779, 15321, 148285, 54911,
    22658, 23466, 127461, 181389, 219982, 120827, 65867, 39223, 51480, 106103, 238107, 22627,
    28381, 112241, 10245, 22841, 76349, 215167, 10851, 38604, 28439, 164001, 164779, 25097, 2197,
    114366, 170546, 242013, 93600, 127624, 166111, 146604, 12362, 263438, 11912, 36213, 122016,
    12557, 136266, 14295, 14313, 190263, 177301, 14383, 52603, 105423, 177354, 54145, 152209,
    68770, 243666, 160748, 15625, 43992, 358108, 6304, 6361, 299840, 17888, 334884, 141082,
    332749, 199227, 180240, 248484, 74101]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [22287, 52901, 22378, 37554, 9212, 22537, 219421, 164287, 9142, 54911, 119864, 145403, 224846,
    83153, 27647, 40982, 158902, 222157, 29888, 252541, 104149, 242830, 34739, 85330, 234857,
    113764, 252573, 48361, 153143, 33639, 104241, 9248, 22787, 29861, 109609, 10428, 112241,
    10021, 120379, 776, 38152, 98483, 119058, 154013, 22812, 49519, 83300, 64280, 41196, 48378,
    65028, 219982, 215979, 93604, 207201, 166111, 100334, 115177, 101279, 93140, 88759, 152209,
    42604, 104773, 170300, 28438, 31509, 41414, 25097, 2197, 219757, 146894, 191617, 236212,
    166080, 185505, 12314, 166130, 91956, 171212, 224870, 30111, 42182, 28536, 197982, 42224,
    12405, 13101, 42375, 36213, 122016, 12557, 289235, 185631, 132345, 57204, 33952, 14383, 37692,
    243785, 93725, 106103, 14572, 52603, 185752, 105423, 33766, 206450, 171421, 43628, 305032,
    203989, 244061, 139416, 359979, 220683, 123940, 283378, 318682, 179664, 351702, 329085,
    108136, 169872]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [221764, 50684, 75412, 40262, 9142, 22363, 54802, 222132, 100664, 9133, 38324, 52728, 50719,
    63227, 130260, 54911, 103383, 164246, 54913, 235655, 201528, 9248, 82215, 111882, 83153,
    104149, 40940, 164329, 145403, 31108, 75823, 63298, 100623, 31191, 146669, 164287, 64111,
    146708, 127300, 170028, 41038, 10359, 158902, 35700, 9296, 9317, 164682, 181379, 134886,
    262661, 309319, 224962, 134585, 23466, 258512, 303368, 309630, 183834, 134818, 250797, 83432,
    181321, 151967, 111930, 40494, 164764, 76592, 23875, 103510, 112080, 103468, 309378, 232548,
    164586, 104279, 164405, 41098, 40408, 104773, 170377, 49883, 181401, 1374, 159328, 51311,
    104928, 76349, 188675, 28438, 76253, 252580, 83300, 10011, 127348, 25078, 120628, 28381,
    136963, 49582, 109634, 28744, 30194, 39192, 159208, 92101, 100372, 185509, 314745, 65867,
    316216, 165414, 185641, 39017, 210171, 37684, 36342, 14505, 2810, 300643, 105421, 266951,
    166346, 215879, 104957, 30186, 23903, 164739, 53035, 38938, 243220, 105091, 89639, 119108,
    165257, 173719, 56246, 248935, 39182, 215979, 12182, 164208, 90017, 166111, 53324, 12274,
    188923, 165315, 147101, 155549, 103844, 30406, 39268, 230716, 57832, 104876, 12481, 109869,
    243863, 12557, 181455, 92892, 105105, 132345, 136266, 39370, 176521, 231485, 241327, 84183,
    14382, 210689, 15321, 192168, 176588, 251690, 291013, 92350, 106086, 106099, 105331, 118218,
    186243, 160645, 238101, 192358, 14603, 287327, 66904, 234949, 112729, 106214, 54145, 93843,
    58980, 114620, 148077, 152209, 159267, 147400, 51285, 64148, 22841, 23383, 11117, 184877,
    232653, 165174, 99721, 170422, 28827, 184156, 189932, 42085, 131889, 166048, 303630, 266342,
    165353, 164921, 56844, 92149, 32227, 102890, 57787, 163480, 39254, 25295, 164997, 284854,
    203673, 134632, 287103, 197982, 165443, 24479, 78221, 202584, 65542, 42391, 166771, 243193,
    13127, 283085, 66061, 185631, 67703, 153784, 295128, 14363, 189105, 14412, 247556, 119162,
    188821, 93725, 33994, 42443, 122216, 92373, 181597, 32012, 52603, 226446, 240296, 171315,
    101750, 68567, 166313, 202683, 258822, 177540, 121703, 152167, 112836, 191971, 122417, 129672,
    110253, 90302, 115385, 207540, 160748, 15625, 285349, 4943, 339833, 111220, 307620, 285483,
    285493, 5119, 139416, 301701, 16204, 270398, 70859, 356044, 123370, 95015, 232388, 264118,
    182293, 351384, 340536, 355090, 17382, 323076, 348584, 6304, 213914, 283236, 157447, 322939,
    284267, 289456, 228172, 224595, 149726, 362901, 359288, 311559, 135491, 276834, 217273,
    193548, 59921, 45425, 59944, 340050, 299840, 283378, 334884, 314073, 322429, 183719, 124719,
    198869, 158250, 356916, 230940, 144370, 269009, 343390, 346122, 349265, 125068, 72904, 202957,
    60991, 296875, 130691, 18931, 245673, 133015, 351159, 179699, 305607, 332720, 26794, 360795,
    302425, 117077, 333636, 347514, 248484, 229406, 180323, 107952, 108136, 325446, 40004, 360005,
    348510]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [88381, 40281, 119937, 37554, 27590, 164239, 75453, 75476, 127064, 91371, 22710, 75912, 63143,
    40946, 98462, 9395, 112, 22394, 219421, 120120, 129916, 144438, 127180, 54379, 119826, 28773,
    30042, 54961, 137166, 183152, 127461, 34312, 55048, 242990, 119700, 50829, 103489, 23648,
    130302, 51121, 23041, 10204, 249215, 262168, 104713, 92411, 51543, 129, 22658, 185062, 28119,
    160491, 10149, 120588, 247064, 51022, 38443, 89476, 53071, 170634, 25201, 318231, 226775,
    258763, 12598, 148285, 260903, 196839, 257654, 267794, 166997, 6121, 264212, 298332, 7210,
    179270, 39897, 8055, 19196]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [22276, 88381, 40281, 119937, 164239, 37554, 75453, 91371, 126979, 221, 102348, 131330, 40946,
    346196, 219421, 98462, 129916, 54825, 104227, 28773, 55000, 185062, 50829, 127180, 99596,
    249215, 30042, 119826, 109527, 75912, 109609, 104493, 222199, 170067, 55048, 183152, 54632,
    10840, 32189, 127461, 55313, 101279, 93775, 131698, 170147, 28119, 234872, 154157, 136217,
    103919, 120588, 100826, 230882, 170352, 109743, 38443, 164815, 155610, 242006, 170634, 307386,
    121281, 120677, 226775, 145924, 14350, 290871, 252909, 143346, 176906, 112464, 148285, 135257,
    57484, 260903, 220201, 165638, 196839, 106355, 166938, 177724, 271363, 166997, 187012, 172018,
    330658, 196336, 294345, 124929, 179529, 19196, 61993, 342989]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [88381, 40281, 119937, 40833, 164239, 27590, 126979, 75453, 91371, 112, 102348, 221, 131330,
    63143, 22440, 346196, 22394, 119700, 203560, 144438, 127180, 249215, 28773, 136687, 164568,
    170067, 119826, 55000, 75912, 23041, 10840, 28078, 197403, 30042, 50829, 183152, 54632, 28119,
    120588, 127461, 55313, 161073, 185251, 66075, 14567, 119922, 131698, 130302, 247064, 163075,
    170352, 120393, 164794, 159046, 164815, 155610, 89476, 11499, 127719, 170634, 143150, 120677,
    51227, 183569, 318231, 51480, 145924, 143346, 148285, 57484, 166383, 196839, 69202, 177724,
    271363, 311991, 166997, 187012, 7210, 179270, 196336, 362569, 179529, 39897, 61429, 325796,
    342989]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [9117, 37554, 113764, 75453, 75476, 127064, 242830, 22710, 131330, 9395, 54379, 63143, 98462,
    170067, 219421, 83413, 129916, 40946, 55048, 214929, 144438, 54825, 104227, 50829, 130302,
    83555, 28773, 98483, 30042, 109527, 54961, 54632, 104493, 252645, 222199, 197778, 109609,
    103489, 103919, 23041, 121281, 90989, 235685, 104713, 289235, 164062, 37704, 9504, 170147,
    184576, 234872, 10149, 136217, 63781, 247064, 32189, 102528, 41414, 53071, 242006, 307386,
    48640, 128142, 36002, 191708, 203887, 66667, 12598, 252909, 101279, 112464, 93775, 92411,
    48730, 87544, 209144, 88759, 220201, 196839, 106355, 257654, 273020, 342767, 107046, 271363,
    267794, 256401, 44186, 335669, 140337, 298332, 330658, 200509, 262489, 360632, 294345, 292211,
    39897, 18956, 8055, 19196, 342989]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [221764, 40281, 88381, 22394, 27590, 9142, 54802, 164239, 119937, 158853, 9133, 112, 35298,
    22710, 222132, 164246, 91371, 164310, 129, 75912, 9248, 252541, 63227, 164287, 111882, 119826,
    30042, 82215, 130260, 103383, 22658, 104149, 203560, 127180, 120120, 10359, 119700, 146708,
    249215, 164568, 9813, 170028, 257339, 64111, 262661, 183834, 158902, 41038, 215019, 28779,
    10332, 181401, 9782, 9804, 37224, 242990, 28744, 170375, 76253, 181321, 111930, 309319,
    183152, 134585, 131122, 49883, 104279, 83108, 120451, 54911, 224962, 130302, 98583, 23041,
    86941, 10204, 76349, 30186, 28078, 250797, 232548, 38443, 10245, 120588, 23381, 247064, 51022,
    23466, 23903, 30194, 164003, 165192, 120827, 39223, 263438, 15321, 105331, 148285, 186269,
    147400, 1374, 127348, 25078, 76596, 120628, 159328, 28381, 23679, 22899, 164680, 89580, 11117,
    188675, 53027, 127461, 104355, 164794, 173708, 89639, 119108, 170546, 12112, 242013, 30234,
    92101, 86064, 65867, 2580, 318231, 40399, 51480, 258570, 136266, 39392, 241327, 177301, 14399,
    192168, 154308, 272916, 251690, 36342, 291013, 118210, 160645, 2814, 238101, 287327, 92411,
    148077, 68770, 195519, 128563, 118375, 165788, 104773, 160491, 136963, 120323, 22841, 109707,
    38507, 104466, 164779, 165145, 165174, 159046, 99721, 170422, 35892, 321447, 161073, 56692,
    25125, 215979, 303630, 93600, 100372, 252990, 243301, 165315, 155757, 99984, 165357, 120677,
    171212, 51227, 57787, 164997, 183569, 3567, 43175, 81312, 65542, 29074, 127825, 11957, 42389,
    12481, 251768, 12557, 181455, 226775, 283085, 226786, 185631, 105150, 57204, 39370, 135028,
    25602, 215765, 190263, 14363, 122204, 43304, 188821, 176588, 33994, 257875, 106103, 186243,
    51982, 181597, 201670, 52603, 105421, 177354, 68567, 135257, 112729, 202683, 54145, 93851,
    166320, 177510, 25663, 130081, 28310, 152167, 152209, 216075, 191971, 122417, 24661, 122438,
    219874, 232939, 78560, 122493, 160748, 15625, 160769, 69202, 107011, 115938, 111220, 285483,
    202276, 43992, 139416, 166997, 201770, 355652, 307695, 337710, 204222, 167146, 346513, 192799,
    178188, 361798, 162009, 343745, 16448, 174179, 334649, 233379, 339976, 323076, 360295, 6304,
    209626, 299840, 354931, 167904, 30634, 334884, 7210, 146229, 183719, 259648, 322008, 228711,
    339466, 271901, 187457, 198869, 286106, 141082, 254786, 179529, 39897, 239313, 194114, 282151,
    133015, 361165, 305607, 265645, 332749, 19559, 352153, 341385, 300184, 248484, 180323, 316303,
    74101, 327847, 108415]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [75412, 40262, 22287, 54379, 164267, 75476, 119823, 9157, 22440, 30997, 31327, 33830, 54818,
    63435, 164329, 127327, 64445, 127113, 83150, 23101, 75785, 256238, 22627, 22949, 10451,
    181389, 185203, 136687, 170990, 10123, 10021, 120618, 164738, 38604, 28439, 161274, 159088,
    312675, 127893, 9296, 158886, 28119, 320519, 129451, 53990, 321726, 23648, 10165, 159350,
    37348, 248935, 137352, 147461, 12284, 25201, 30406, 262168, 130451, 165443, 185585, 231205,
    36213, 122016, 243863, 138064, 12598, 85463, 159460, 14382, 42487, 303757, 335488, 13593,
    166938, 16056, 358108, 6361, 17846, 259620, 179257, 352418, 233950, 294350, 125068, 8055,
    19196, 61506, 324605, 180270, 129059]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [40262, 50686, 22363, 126979, 40833, 235655, 22440, 131330, 52728, 146669, 158886, 54913, 40940,
    221, 164329, 55000, 9296, 201528, 131698, 50829, 10840, 181389, 35700, 31108, 136687, 23233,
    176357, 83432, 309630, 3299, 54632, 28119, 320519, 38732, 163075, 164739, 164607, 173139,
    55313, 197403, 243269, 56744, 143150, 161690, 159267, 166938, 100664, 164764, 40408, 109634,
    103510, 120393, 164815, 161274, 165206, 37348, 11499, 248935, 131889, 127719, 188923, 57832,
    134632, 165443, 87230, 133683, 136955, 166771, 243863, 105105, 14382, 37684, 42443, 4479,
    300643, 226446, 105429, 58980, 166383, 114620, 112836, 129672, 67068, 127893, 257654, 107456,
    116628, 187012, 157447, 259620, 233950, 196336, 158250, 360005, 342989]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [22363, 126979, 37278, 119823, 75476, 40833, 9157, 33830, 31327, 158886, 54913, 30997, 83150,
    22440, 119978, 22627, 127113, 23101, 155478, 181389, 173139, 131698, 31108, 10840, 309630,
    197403, 256238, 136687, 53990, 80781, 10451, 164739, 176357, 164607, 83432, 119576, 55313,
    3299, 127695, 23233, 10021, 120616, 38732, 163079, 28439, 159350, 41450, 122016, 296445,
    159460, 119922, 28119, 105076, 129451, 321726, 23648, 56231, 161274, 165206, 164820, 37348,
    23646, 56303, 56744, 137352, 147461, 188923, 243316, 165443, 87230, 11312, 133683, 136955,
    243863, 253172, 138068, 52578, 112663, 161690, 143346, 333737, 32378, 226446, 85664, 176988,
    3944, 159263, 106341, 173884, 112836, 301693, 166938, 346557, 182336, 259620, 352418, 233950,
    158250, 294350, 125068, 8055, 61506, 199236, 218719, 129059, 362768, 342989]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [75412, 50684, 40262, 22363, 54379, 54913, 31327, 52728, 235655, 164329, 35700, 100664, 22627,
    127113, 31108, 137166, 23233, 83432, 181379, 309630, 3299, 28119, 23648, 163075, 164739,
    173139, 56744, 12284, 143151, 314745, 30406, 51543, 9296, 10011, 40408, 28438, 248935, 131889,
    137352, 188923, 147101, 25201, 262168, 57832, 165443, 231205, 109869, 144499, 12598, 290871,
    85463, 14382, 37684, 42443, 215789, 226446, 166313, 58980, 114620, 129672, 23807, 115385,
    259038, 267794, 6121, 157447, 268278, 283378, 158250, 125029, 349265, 125068, 130691, 8055,
    19196, 180270, 129059, 318428, 360005]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [221764, 50684, 75412, 40262, 37554, 29852, 9142, 54379, 75476, 38332, 9133, 222132, 127064,
    113764, 219421, 52728, 50719, 98462, 9395, 54911, 235655, 252541, 242830, 54913, 33639,
    164287, 22710, 40854, 86772, 145403, 83153, 104149, 55048, 9504, 49519, 109609, 9296, 22485,
    54961, 134060, 176297, 170028, 64111, 75840, 9248, 214929, 164682, 309378, 130302, 103510,
    103468, 181321, 234857, 30042, 9809, 159328, 252645, 98483, 40494, 22787, 134818, 234872,
    104241, 234885, 151967, 120379, 181401, 29888, 224962, 104773, 51311, 23041, 76253, 173137,
    22728, 184576, 103489, 104928, 104422, 247064, 48378, 184877, 102217, 256266, 14620, 25078,
    120531, 64148, 22899, 170300, 99619, 41196, 32189, 30194, 188675, 28773, 34312, 197778, 39192,
    153299, 35747, 13055, 316216, 185631, 295128, 210689, 37692, 2810, 36063, 83300, 10005, 10149,
    120433, 22841, 23383, 37588, 28438, 165192, 170422, 131889, 166048, 215979, 166080, 166111,
    143151, 147101, 165353, 314745, 48640, 30406, 230716, 235685, 197982, 104713, 92892, 105109,
    283085, 289235, 203887, 66667, 112441, 105153, 12598, 106046, 14412, 247556, 232824, 243785,
    93725, 176588, 36342, 37704, 122216, 101279, 106099, 213755, 155330, 160645, 14525, 210090,
    34564, 14603, 92411, 185752, 105423, 58351, 234949, 54145, 88759, 215879, 106285, 114620,
    42581, 42604, 147400, 87371, 51022, 53035, 165161, 105091, 183031, 104977, 28827, 2258,
    184156, 117966, 117971, 248935, 98660, 41594, 128011, 53324, 12284, 121281, 185509, 25183,
    166134, 25201, 91956, 171212, 224870, 262289, 173436, 39268, 3567, 247149, 128142, 222283,
    109841, 12405, 12481, 100334, 36002, 12557, 305020, 15187, 105205, 77547, 43296, 290602,
    119162, 188821, 42443, 215789, 291013, 203421, 135201, 186243, 250835, 52603, 171315, 48730,
    101750, 52005, 258822, 42533, 209144, 119216, 152167, 106306, 52852, 253285, 114697, 78561,
    207540, 110352, 244061, 340241, 148482, 107046, 202170, 341704, 5119, 139416, 259057, 256401,
    16056, 201788, 44186, 69906, 44194, 270398, 95015, 254113, 244701, 264118, 347754, 335669,
    233540, 6121, 259361, 254262, 348584, 340844, 349990, 213914, 359979, 363213, 264212, 86513,
    289456, 224595, 261049, 362901, 140337, 271672, 309075, 309103, 271725, 59921, 340050, 283378,
    17943, 228709, 339466, 200509, 190896, 228752, 198869, 360632, 158250, 292211, 286106, 144370,
    269009, 343390, 346126, 125029, 125068, 217947, 39897, 202957, 130691, 18956, 357072, 8055,
    179664, 242524, 19196, 345276, 351702, 274107, 360795, 117077, 230450, 107872, 129059, 229406,
    107952, 108136, 189830, 348510]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [9098, 22304, 27590, 22378, 54802, 82034, 22394, 130260, 40842, 235931, 112, 22812, 9212,
    222157, 127320, 83284, 22924, 119700, 9670, 112241, 93698, 27647, 242990, 28714, 249215,
    65028, 265769, 80891, 251768, 274497, 115177, 129, 9440, 160491, 10428, 170990, 104533, 38603,
    181379, 41414, 25097, 220009, 121933, 236212, 303247, 166264, 12013, 37364, 105242, 163516,
    241327, 4400, 143378, 99686, 68567, 243686, 43628, 305032, 146076, 195726, 289366, 17382,
    244816, 274620, 209626, 59948, 46364, 46552, 329085, 20453, 339018]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [9117, 75453, 22808, 54802, 40940, 63143, 209100, 127320, 31108, 222157, 100664, 31191, 127300,
    309630, 40946, 104227, 144438, 230664, 100623, 109527, 112080, 250797, 83432, 232548, 75823,
    164405, 80392, 136963, 23875, 134886, 111930, 68567, 309319, 164764, 120628, 28381, 103919,
    10835, 100953, 28744, 164739, 38603, 38938, 207016, 185251, 65867, 164997, 258883, 165414,
    13127, 105242, 164062, 274497, 241327, 166346, 215892, 159267, 24262, 28714, 76592, 136217,
    104957, 100826, 63781, 160508, 170377, 111142, 41414, 99721, 189928, 53071, 242006, 39182,
    308649, 100389, 165315, 32227, 102890, 57787, 133726, 25474, 132345, 39017, 14363, 252909,
    161681, 92373, 118218, 112464, 300643, 57374, 66908, 266951, 121703, 220201, 196839, 106355,
    257654, 342767, 197057, 271448, 195726, 232388, 289366, 312991, 276834, 59948, 198821, 150569,
    271979, 18931, 302425, 360005]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [9098, 88381, 27590, 82034, 75453, 54802, 22394, 112, 130260, 31108, 22808, 222157, 158902,
    119826, 83432, 100623, 103383, 83284, 49883, 64445, 129, 309319, 120628, 10204, 164739,
    112080, 170377, 134886, 93698, 242990, 119700, 164764, 28381, 136963, 28744, 249215, 232548,
    111930, 80891, 12112, 155757, 65867, 251768, 136266, 241327, 177301, 15321, 106086, 300643,
    166346, 159267, 100664, 160491, 76592, 181379, 39182, 57787, 12013, 132345, 163516, 14363,
    33994, 143378, 226446, 177354, 68567, 58980, 244816, 59944, 299840, 230940, 271979, 296875,
    154880, 245673, 305607, 302425, 40004, 360005]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [22378, 75453, 40842, 37306, 82034, 209100, 22808, 143026, 9212, 75595, 127320, 104227, 222157,
    31108, 129, 230664, 22924, 9440, 242990, 185062, 100623, 236167, 9638, 24262, 80392, 136963,
    64445, 27647, 164405, 1596, 100826, 100953, 38603, 134886, 207016, 232548, 65028, 251768,
    105242, 274497, 33972, 57374, 200163, 76592, 104957, 63781, 104533, 111142, 258177, 41414,
    25097, 309554, 242006, 121933, 236212, 170634, 66530, 165315, 173751, 316195, 131186, 166264,
    12013, 37364, 25484, 163516, 164062, 13340, 51904, 115177, 143378, 112464, 99686, 226446,
    276499, 66908, 266951, 106355, 243686, 43628, 305032, 297831, 189237, 271448, 195726, 186861,
    232388, 289366, 274620, 208449, 357399, 45183, 328610, 312991, 276834, 198821, 135649, 46364,
    329085, 213329, 339018]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [221764, 63, 22287, 230802, 88381, 40281, 52527, 75476, 27590, 164239, 9157, 129, 119937, 54818,
    83108, 206198, 83150, 164310, 22627, 22710, 9317, 320, 35514, 343, 103761, 35298, 33830,
    75912, 31327, 23101, 23204, 75734, 22999, 225683, 52542, 127113, 130260, 127292, 119967,
    103383, 80539, 54991, 411, 173135, 170028, 465, 485, 120021, 23013, 100744, 120120, 242990,
    127180, 9804, 9813, 37224, 34270, 10245, 98583, 63931, 120618, 225014, 50305, 91931, 164738,
    23168, 23739, 31663, 31401, 1420, 1500, 38604, 28439, 76253, 33856, 236075, 226116, 28779,
    155517, 164586, 9363, 1567, 321726, 64148, 809, 10291, 10190, 10073, 33675, 52785, 49883,
    134105, 160491, 226155, 10021, 109716, 175469, 28064, 144744, 120624, 127396, 10165, 54060,
    109638, 11117, 53035, 164001, 10995, 28381, 120323, 64208, 170990, 23648, 222232, 876, 260711,
    76596, 1043, 127356, 1648, 23679, 10851, 23466, 63821, 170422, 35883, 65088, 40399, 147313,
    127778, 53142, 38020, 25386, 121583, 42424, 297684, 51720, 271270, 297408, 332922, 265769,
    243240, 23756, 89713, 297336, 321447, 164862, 104606, 2026, 222510, 163480, 243316, 12362,
    284854, 3567, 43175, 24479, 25322, 78221, 12417, 83840, 252915, 52578, 14463, 237195, 270945,
    14556, 148285, 32378, 122967, 216075, 156326, 23807, 226492, 121836, 164779, 164020, 37348,
    156049, 159088, 155686, 12985, 242013, 41450, 23638, 127624, 127742, 101518, 303401, 195323,
    261409, 120752, 251710, 12297, 24406, 127642, 83795, 82402, 43162, 146604, 120827, 162676,
    4377, 130451, 65931, 183569, 215697, 38650, 247154, 121150, 269943, 50640, 236889, 53435,
    130508, 39386, 159460, 43304, 115204, 138142, 3660, 119128, 238107, 4598, 13505, 3825, 83950,
    156251, 206639, 152209, 176988, 3987, 43857, 223716, 4735, 340234, 41879, 166426, 24712,
    106516, 4751, 67153, 342094, 32464, 13782, 25797, 39077, 29280, 24783, 32067, 166505, 85980,
    211403, 106688, 118422, 171704, 278747, 25898, 166589, 24147, 32210, 226244, 12112, 12131,
    28916, 137352, 143187, 53342, 50660, 120995, 2640, 206374, 122016, 25459, 147821, 185607,
    132347, 105993, 135028, 14295, 226859, 13247, 32294, 147853, 122204, 15321, 267379, 32344,
    186219, 14489, 250474, 303757, 66878, 247596, 224888, 3781, 2872, 12661, 67819, 295107,
    130081, 28310, 25686, 4618, 243906, 3912, 181793, 153370, 38895, 24643, 340120, 237995, 13766,
    68286, 200949, 132159, 171621, 94034, 117897, 82590, 128046, 128057, 25237, 11657, 275844,
    15286, 39370, 66676, 13320, 185649, 232824, 128294, 33994, 4572, 68593, 13861, 13893, 185393,
    34596, 160748, 160752, 253469, 329332, 26016, 238424, 265452, 15664, 107011, 198345, 329951,
    139270, 15779, 285471, 103025, 338130, 107112, 216376, 227261, 296520, 331344, 43992, 139452,
    287473, 267055, 69771, 221899, 16146, 312084, 5257, 16240, 178205, 257412, 182023, 5366,
    259252, 263726, 256481, 139619, 5463, 356654, 320304, 352913, 216692, 334649, 351745, 90647,
    263859, 149039, 167362, 275761, 267961, 291333, 216798, 278483, 44384, 348659, 267978, 294080,
    119661, 300854, 116760, 209534, 335573, 94609, 149293, 186630, 338227, 210344, 135430, 6121,
    358108, 285829, 44841, 140145, 262001, 6336, 238916, 351908, 6380, 284267, 345133, 87938,
    354390, 299840, 359041, 236705, 30634, 17888, 157770, 130668, 228401, 71886, 359627, 193742,
    157803, 322008, 259669, 54707, 7292, 18004, 45718, 221693, 298374, 322442, 26502, 124165,
    191322, 26565, 228517, 335736]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [288147, 158036, 245358, 153712, 350590, 135632, 179257, 158176, 136367, 362256, 140895, 314567,
    266261, 35146, 317740, 354456, 259873, 190917, 185013, 233950, 96145, 346309, 141082, 349639,
    349263, 239298, 335019, 79629, 46336, 179488, 46364, 18892, 39897, 143738, 8055, 358211,
    353369, 46426, 39926, 8179, 277214, 306780, 168563, 96605, 183458, 308793, 282151, 311622,
    46567, 289987, 298781, 8441, 309373, 8453, 194246, 332720, 19396, 125390, 161215, 26794, 8512,
    46819, 46856, 239550, 322586, 91326, 130762, 150786, 19561, 19599, 19610, 199227, 218654,
    343512, 337391, 218658, 319743, 352151, 141930, 151165, 337929, 110759, 318006, 246162,
    129059, 255259, 320154, 234428, 260309, 333188, 79997, 108090, 315958, 312564, 20534, 274290,
    237554, 234449, 239833, 62440, 362435, 274351, 269634, 348436, 358055, 251571, 97693, 362126,
    251484, 323283, 231955, 288669, 288679, 50086, 229588, 74409, 21100, 272160, 129091, 223310,
    308475, 47461, 21166, 74471, 102111, 33414, 47528, 210564, 88194, 133286, 361851, 260552,
    325256, 47603, 27178, 339032, 264923, 21430, 288811, 52431, 117477, 339626, 126640, 110978,
    292875, 335470, 136013, 219110, 180871, 361875, 40163, 118811, 331176, 237154, 136060, 363820,
    74753, 236537, 296328, 74786, 255701, 276080, 328169, 255723, 40203, 27270, 169589, 255797,
    182911, 173011, 195012, 255847, 208967, 301940, 208987, 248871, 181091, 213622, 29701, 327513,
    33429, 111809, 195090, 98129, 355281]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [32, 90904, 22304, 9086, 27498, 22376, 37278, 22403, 80, 22728, 9129, 30997, 131337, 9296, 201,
    9212, 85298, 27606, 27643, 119922, 22854, 75785, 34230, 31061, 85375, 40818, 161550, 246926,
    9504, 119843, 35349, 86772, 22924, 85521, 85351, 285117, 113764, 230849, 52933, 215073,
    203309, 120065, 202247, 232001, 158884, 9653, 120578, 120378, 25078, 202557, 262535, 86941,
    143101, 119826, 27973, 105076, 55435, 120470, 202433, 225995, 296675, 1036, 309379, 219671,
    181389, 272805, 112033, 54564, 54535, 41105, 83738, 23381, 1264, 197397, 38332, 91652, 98516,
    39141, 37614, 10204, 63847, 76493, 86313, 191602, 118280, 1536, 130302, 87371, 55787, 113800,
    38507, 131768, 131122, 10451, 31584, 23500, 35649, 1707, 147010, 12089, 121386, 38668, 127806,
    155117, 181749, 106103, 192359, 359015, 122588, 112241, 27840, 24289, 23055, 51317, 76349,
    38741, 1611, 185864, 160616, 336157, 114366, 11523, 262260, 176493, 82615, 39221, 127498,
    272356, 31765, 101053, 101602, 166286, 309705, 12045, 122121, 176893, 31957, 15353, 40520,
    39424, 36328, 39475, 291009, 203418, 147600, 51982, 122956, 81436, 2814, 138162, 14588,
    226915, 333735, 203255, 57346, 3712, 143235, 128400, 284420, 29167, 252936, 25711, 36089,
    111688, 284433, 128505, 129531, 24657, 24680, 198019, 66983, 177037, 3029, 263102, 67174,
    120531, 1262, 23903, 176437, 11465, 33899, 101137, 85585, 155648, 206418, 13001, 53094,
    121267, 120917, 121280, 54086, 41626, 247345, 290402, 12349, 173212, 50451, 262168, 25274,
    2111, 200827, 130486, 12386, 24527, 11856, 29075, 38702, 36213, 12477, 12480, 12013, 121236,
    56647, 102968, 25488, 57261, 13349, 267482, 260779, 235083, 185700, 2772, 251787, 92350,
    43401, 155337, 160641, 138149, 312675, 32392, 262699, 177511, 25659, 235819, 132440, 148044,
    39530, 43572, 122383, 177003, 28593, 123040, 41907, 81457, 156771, 348083, 115938, 204026,
    339141, 271368, 207777, 15821, 15827, 139302, 139318, 5087, 204041, 111378, 139528, 342052,
    16056, 359880, 278052, 206488, 116315, 347216, 53588, 253825, 355506, 262401, 16380, 163757,
    184779, 241015, 6190, 350604, 190742, 280401, 157690, 209739, 340557, 124127, 45700, 337301,
    343370, 304489, 60782, 261127, 335783, 363452, 130716, 19196, 280773, 286197, 96685, 96871,
    264527, 343455, 325731, 125417, 330740, 20298, 20518, 339560, 40044, 286523, 346149, 205416,
    142098, 74318, 180557, 343587, 349753, 20976, 363660, 324301, 97841, 288722, 255484, 126325,
    246443, 260519, 286620, 302357, 151562, 130217, 266639, 85189, 342951, 21609, 223393, 133426]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [29842, 22345, 48203, 102354, 9098, 91496, 27525, 119882, 52728, 129402, 129420, 163282, 27561,
    33584, 101, 75868, 246948, 55048, 463, 63598, 40807, 9711, 214999, 129451, 55742, 31308,
    10681, 9399, 9665, 75880, 48461, 99698, 31334, 832, 40476, 55566, 11200, 39456, 32358, 13653,
    121813, 211378, 214926, 127561, 1124, 23233, 266923, 76264, 137333, 219723, 28906, 12284,
    1996, 56365, 65918, 130330, 49691, 129631, 38857, 205666, 11936, 136955, 56671, 238078, 25560,
    88999, 66836, 31780, 15402, 58324, 231790, 93174, 306006, 94203, 128445, 29192, 28617, 220280,
    283128, 122550, 342833, 16357, 257441, 350181, 59735, 298265, 323857, 125221, 19445, 19578,
    326417, 360002, 21068, 362602, 27118, 126314, 126346, 126527, 126629, 47708, 219143]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [82034, 29817, 214798, 9098, 22345, 22394, 54802, 169956, 52944, 33584, 27561, 27525, 256238,
    30042, 10604, 40807, 319, 129424, 10681, 963, 101, 49535, 127540, 247064, 1170, 1073, 30180,
    55566, 256319, 463, 22949, 1401, 129451, 34856, 127461, 832, 214242, 104279, 161274, 24499,
    92004, 54521, 231470, 154308, 58269, 134267, 98747, 119202, 68770, 13653, 118375, 119900,
    1571, 1124, 181403, 159046, 12284, 128150, 251083, 15402, 93174, 202683, 258806, 121712,
    166397, 128563, 283128, 262605, 186408, 161357, 177987, 32714, 275172, 5279, 274832, 45176,
    195956, 246317, 97932]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [40777, 22345, 27525, 22394, 201528, 127055, 91496, 129420, 33584, 27561, 119900, 120010,
    111088, 155478, 34282, 75868, 163282, 206983, 40807, 89215, 1073, 832, 10604, 120393, 257559,
    9665, 129451, 31308, 230683, 214242, 55566, 258806, 49535, 127536, 1401, 101079, 34856, 48461,
    38731, 1170, 31334, 1095, 127461, 40476, 161274, 161073, 215259, 76903, 316379, 231470,
    119202, 14704, 121770, 121813, 118375, 211378, 122550, 56109, 127561, 1124, 55742, 236690,
    23233, 99698, 30180, 266923, 23905, 159046, 261467, 238162, 81110, 266708, 65918, 232791,
    11788, 49691, 128150, 184920, 11933, 136955, 238078, 185998, 143225, 251682, 143349, 32024,
    32358, 58324, 98747, 306006, 128445, 67914, 154365, 132495, 29194, 166397, 131469, 128563,
    262605, 227236, 177987, 341074, 257441, 45176, 349655, 311253, 125221, 27118, 126346, 97928,
    126527, 126629, 219143]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [82034, 75412, 214798, 29842, 22394, 9098, 54802, 52944, 48203, 85427, 169956, 52728, 27525,
    27561, 129420, 129424, 55048, 164414, 22949, 10149, 256319, 9399, 463, 236690, 104279, 215464,
    11200, 24499, 66836, 13653, 121813, 101, 246948, 1638, 1571, 56152, 31334, 76264, 181403,
    12284, 1996, 56365, 65918, 38829, 38857, 11936, 43239, 25560, 88999, 51501, 15402, 231790,
    258806, 28617, 118375, 211378, 283128, 342833, 346796, 59735, 298265, 280481, 19445, 246317,
    326417, 304823, 97932, 308504, 126527, 151707, 219143]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 219405, 29817, 54802, 214798, 37278, 22394, 75543, 172, 22440, 9129, 169956, 266, 161550,
    30997, 91371, 164246, 85326, 101, 396, 158884, 75785, 127091, 40818, 22658, 30042, 119823,
    119826, 52948, 319, 111882, 85521, 144385, 181292, 104201, 164607, 22949, 183152, 50412,
    104279, 274755, 27969, 120065, 64082, 145505, 202247, 9782, 257027, 256238, 119576, 181389,
    35651, 463, 41038, 241981, 620, 30186, 1264, 127461, 86941, 214242, 49535, 146708, 80781,
    188675, 249215, 963, 185, 55419, 119922, 1343, 25078, 83738, 23381, 181321, 22841, 247064,
    170375, 104355, 832, 182998, 120393, 84049, 23041, 10204, 164680, 51022, 10451, 23903, 221479,
    763, 159350, 165194, 1738, 39221, 122121, 58269, 210638, 3673, 3737, 127540, 105076, 1401,
    53990, 38480, 130302, 1124, 120588, 91047, 38507, 1068, 131122, 1262, 28744, 88685, 38443,
    137625, 161274, 25125, 30234, 221966, 38162, 251725, 51431, 48416, 132255, 137743, 318231,
    49680, 92004, 127825, 276324, 136266, 58088, 190263, 14363, 241327, 177301, 3584, 210185,
    154308, 31991, 251690, 291009, 106103, 118210, 51982, 160645, 93111, 226923, 4577, 13593,
    68770, 118375, 293988, 129451, 1571, 41105, 55747, 22899, 111579, 76349, 52979, 165174,
    159046, 35892, 101137, 161073, 206418, 1781, 2378, 128010, 92101, 100372, 252990, 121280,
    234977, 2545, 120677, 82615, 51227, 266708, 57787, 2051, 134669, 2671, 164997, 41697, 127498,
    38991, 51480, 11312, 81312, 65542, 185585, 136955, 54521, 211812, 12045, 105915, 284204,
    92892, 78267, 14282, 25546, 14313, 58147, 13348, 186011, 176893, 251083, 185700, 281805, 2780,
    251787, 3641, 36342, 192331, 2814, 333737, 312675, 231796, 48734, 101751, 211332, 177354,
    152154, 128400, 202683, 258806, 13544, 297733, 135278, 3893, 122383, 159263, 106341, 128505,
    42666, 359015, 243666, 88554, 13653, 123044, 156578, 3008, 195519, 128563, 166938, 53233,
    357913, 333385, 177786, 274543, 115938, 34050, 15821, 202276, 157013, 44054, 16106, 178118,
    350064, 5279, 253839, 355506, 178213, 262401, 16448, 238951, 7021, 123864, 178937, 157782,
    259620, 259648, 362235, 26471, 344846, 271901, 140941, 82965, 204824, 294350, 346091, 286106,
    354494, 311830, 179529, 39904, 363452, 7996, 277218, 336304, 298673, 183118, 96808, 346503,
    8399, 179750, 203029, 61506, 298821, 324605, 73128, 176079, 62011, 199236, 195956, 180240,
    107906, 248484, 316268, 260290, 347140, 180374, 301439, 218841, 327253, 361716, 304823]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [22304, 90904, 9086, 126979, 22403, 31061, 109559, 9212, 22854, 242813, 10656, 119900, 9275,
    34765, 33584, 206915, 63781, 155478, 10604, 181403, 33723, 55700, 127695, 1170, 1314, 197403,
    185864, 114366, 340156, 12013, 166286, 14703, 113764, 135068, 24291, 1611, 155625, 184156,
    225858, 135081, 248769, 24527, 31765, 24060, 36213, 133683, 309705, 13141, 185966, 13309,
    267482, 155109, 42486, 43401, 93174, 43844, 121712, 111688, 32462, 41903, 25775, 263102,
    78956, 271368, 207777, 5087, 111378, 16056, 241015, 45176, 17846, 209739, 240925, 308131,
    259999, 20298, 205416, 21039, 234635]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [126979, 22363, 9142, 82215, 80, 48192, 126993, 104142, 109559, 31061, 9262, 222132, 230,
    158853, 131698, 9275, 34765, 297, 309630, 197403, 181401, 119978, 33584, 38732, 155478,
    173139, 158902, 134585, 1374, 56231, 1171, 30194, 176357, 10332, 55313, 10359, 10604, 33723,
    28119, 111564, 10840, 63781, 76225, 1610, 1318, 263438, 65463, 2757, 173884, 130557, 54911,
    1382, 55700, 136687, 159328, 136963, 127695, 3232, 56692, 225858, 56303, 188923, 165315,
    162517, 303287, 65867, 2080, 215507, 87230, 24060, 11912, 340156, 133683, 25408, 25504,
    105150, 57204, 296445, 25602, 176870, 2739, 161690, 143346, 105421, 113858, 93174, 93796,
    138632, 165660, 173525, 123018, 114756, 207777, 5087, 167146, 16282, 5583, 241015, 233379,
    362865, 135472, 123902, 167904, 209739, 338809, 74101, 325796]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [9086, 90902, 126979, 22363, 48192, 22854, 158853, 127059, 9212, 9625, 9262, 31061, 201528,
    75689, 242813, 75996, 113764, 40940, 119978, 158976, 38732, 10656, 181401, 33584, 56231,
    63781, 155478, 55313, 10604, 33723, 55935, 89404, 127695, 10840, 1171, 1314, 176357, 173139,
    10359, 197403, 240820, 340156, 166287, 231470, 25602, 143346, 119900, 34856, 135068, 23683,
    262535, 250797, 155625, 159164, 225858, 56303, 188923, 165315, 12315, 303287, 65867, 28978,
    2080, 177210, 56570, 24527, 31765, 133683, 13141, 25504, 234920, 289249, 185998, 267482,
    155109, 42486, 250519, 36017, 98747, 93174, 121712, 68647, 111688, 24684, 123018, 5583,
    192945, 241015, 45176, 135472, 124857, 254708, 74101, 180592, 21039]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [22304, 9086, 27438, 22403, 22467, 80, 82215, 158853, 126993, 222132, 109559, 104142, 22419,
    162339, 242813, 129415, 10681, 230, 34765, 252541, 297, 158902, 9275, 119700, 30194, 181401,
    1638, 185203, 10123, 56231, 111554, 76225, 1171, 1610, 31329, 65867, 133741, 289249, 52603,
    113764, 9262, 1374, 1382, 55700, 136963, 55935, 127695, 55633, 282539, 114366, 184156, 225858,
    243301, 248769, 25201, 263438, 2080, 24527, 24060, 11912, 36213, 12013, 25602, 14383, 2757,
    42486, 4489, 48772, 148077, 130557, 123018, 41903, 114756, 263102, 15625, 207777, 5087, 16056,
    167146, 16282, 323460, 5583, 233379, 17846, 209739, 19196, 180270, 74101, 201149, 325197]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [32, 90904, 22304, 9086, 37278, 126979, 22394, 30997, 119900, 9129, 22720, 9212, 85298, 127091,
    52948, 119926, 319, 91371, 31061, 22854, 40940, 158884, 119823, 35349, 85521, 22658, 201528,
    242813, 119843, 33584, 257559, 129930, 40807, 120010, 9625, 40818, 202247, 9782, 183152,
    120065, 111088, 164607, 256238, 10656, 113764, 63265, 120578, 145505, 181403, 55566, 49535,
    83738, 80781, 221479, 155478, 64082, 33884, 55524, 296675, 219671, 86941, 120470, 214242,
    10604, 120393, 1124, 34856, 230683, 1073, 202557, 262535, 23714, 832, 249215, 120378, 9665,
    41105, 130274, 135068, 30180, 181389, 963, 54535, 105076, 91652, 53990, 22841, 131122, 1611,
    1264, 10217, 127540, 1401, 129451, 38480, 130302, 27840, 24291, 1222, 10451, 23683, 127461,
    161274, 185864, 12089, 76903, 38668, 81312, 128172, 127825, 121236, 155109, 106103, 51982,
    143373, 333737, 98747, 306006, 119202, 25711, 131549, 131469, 106563, 127561, 51022, 1170,
    1254, 1095, 170375, 160949, 160616, 155625, 114366, 155648, 121280, 135081, 176792, 290402,
    128089, 48416, 132255, 25309, 127498, 104686, 128150, 147487, 185326, 24527, 121109, 101602,
    121121, 12477, 12003, 133683, 136955, 309705, 92857, 231470, 122121, 210185, 176893, 226566,
    42486, 58269, 181749, 251787, 251690, 291009, 118210, 160641, 250835, 2814, 134267, 210638,
    93111, 4577, 36062, 143235, 211332, 54475, 152146, 128400, 284420, 128441, 3893, 121712,
    111688, 13593, 166397, 68770, 24657, 243666, 24684, 123018, 123044, 156578, 118375, 253357,
    166457, 1536, 127409, 23055, 76349, 1068, 86313, 159046, 1717, 261467, 65617, 238162, 82520,
    93489, 161073, 287336, 112327, 41515, 207031, 11523, 159164, 238199, 1849, 225858, 165310,
    137436, 252990, 12315, 226349, 2559, 82615, 51227, 266708, 145881, 50451, 262168, 11788,
    38991, 272356, 41729, 31765, 11902, 12045, 284204, 13141, 105952, 25504, 78267, 122886, 13309,
    267482, 251083, 31957, 235083, 185700, 39424, 147584, 36328, 3641, 58273, 122956, 32024,
    184220, 312675, 93174, 43844, 177354, 258806, 262699, 177511, 235819, 135049, 67914, 122383,
    128505, 42681, 359015, 121770, 128571, 156383, 24140, 122588, 68946, 216228, 348083, 262605,
    186408, 204026, 339141, 78956, 207777, 282860, 139302, 139314, 161357, 204041, 340503, 32714,
    111378, 341074, 174079, 192731, 178118, 5279, 171847, 262401, 241015, 16576, 274832, 350604,
    44910, 190742, 45176, 280401, 17785, 363079, 259648, 124127, 45700, 362235, 248302, 311830,
    363668, 39904, 7952, 335783, 363452, 280737, 284740, 26717, 325731, 324605, 73128, 125417,
    329604, 20298, 195956, 180240, 239789, 260348, 180374, 346149, 327253, 142098, 361716, 180542,
    180557, 108368, 21039, 180627, 129078, 97841, 288722, 279585, 126346, 362363, 234650, 27141,
    151453, 199693, 180709, 302357, 151562, 97932, 266639, 133938, 305190, 199729, 126629, 342951,
    352452, 151707, 109020, 279628, 133450]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [40777, 27498, 9296, 22345, 80, 131337, 34230, 161550, 127059, 27643, 127055, 22403, 27606,
    54875, 201, 307421, 314609, 34282, 22924, 206983, 9653, 22424, 158976, 163282, 25078, 55435,
    326491, 35649, 52933, 89215, 119826, 89404, 27881, 114095, 202433, 121386, 285117, 101079,
    39141, 23381, 262260, 176493, 12480, 121593, 81436, 129531, 122550, 86772, 197579, 56109,
    112241, 98516, 1036, 23233, 10204, 31584, 114145, 336157, 53094, 41626, 65918, 232791, 49691,
    203330, 238078, 240392, 185998, 143225, 138162, 226915, 58324, 66135, 324457, 25659, 148044,
    29167, 154365, 132495, 106385, 198019, 66983, 263102, 15821, 5087, 139528, 16056, 5332,
    347216, 16380, 184779, 233380, 135472, 60782, 349655, 125038, 259999, 280773, 96871, 330120,
    126234, 255484, 223393]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [29817, 219405, 172, 48192, 75543, 214798, 22363, 22345, 164246, 169956, 29880, 75689, 127059,
    127055, 158853, 272457, 54802, 144385, 22949, 206983, 181292, 35649, 104279, 56231, 50412,
    54875, 30042, 396, 75996, 23381, 38732, 173139, 182998, 119826, 158976, 146708, 89404, 127695,
    164680, 28744, 176357, 164997, 316379, 155962, 191747, 54911, 119978, 25078, 10204, 10465,
    1314, 250797, 165174, 35892, 1781, 25125, 30234, 76955, 51431, 57787, 28978, 133984, 177210,
    56570, 205666, 166287, 161690, 3737, 219825, 68647, 132495, 128576, 356765, 15821, 202276,
    313073, 300779, 192945, 182336, 135472, 125038, 245631, 298673, 8701, 176079, 260290, 180592]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [27429, 29817, 219405, 172, 75543, 27498, 22345, 164246, 22363, 75689, 127059, 29880, 34282,
    272457, 201, 27606, 307421, 22424, 163282, 35649, 75996, 158976, 338648, 144385, 63598,
    104279, 30042, 89215, 119826, 396, 285117, 27881, 114095, 54875, 22924, 146708, 89404, 38732,
    28744, 31584, 176357, 138162, 66135, 119978, 197579, 36121, 56109, 101079, 1036, 127695,
    164680, 99698, 10465, 112066, 76371, 104355, 35892, 76955, 28978, 49691, 203330, 205666,
    12480, 238078, 25602, 143225, 161690, 198242, 58324, 3737, 13544, 219825, 121674, 154365,
    138942, 132495, 88554, 25775, 128576, 122502, 156949, 202276, 16056, 192945, 233380, 135472,
    225405, 125038, 298673, 8701, 180282, 126234, 180592]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [29817, 219405, 172, 27498, 214798, 75543, 22345, 80, 131337, 164246, 161550, 396, 127055,
    34282, 27606, 27643, 169956, 54802, 201, 307421, 104201, 144385, 206983, 22403, 30042, 35649,
    52933, 119826, 146708, 206915, 28744, 23500, 22924, 158976, 463, 22949, 55700, 25078, 39141,
    51061, 23381, 247064, 104279, 184156, 176493, 226915, 14703, 101, 111882, 63598, 1571, 112241,
    127695, 10204, 164680, 23903, 104355, 30234, 133984, 232791, 205666, 36213, 185998, 3737,
    121674, 132495, 88554, 4179, 263102, 15821, 5087, 16056, 300779, 259999, 298673, 260290,
    330120, 205416, 20976]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [29817, 22304, 75412, 82034, 9086, 9098, 214798, 54802, 22376, 22394, 22403, 80, 9129, 22467,
    9204, 109559, 127327, 63347, 169956, 52944, 101, 30999, 22854, 161550, 246926, 27643, 31421,
    55048, 22924, 30042, 129424, 113764, 230849, 119826, 119700, 197616, 164395, 206923, 247064,
    82199, 83738, 164367, 27969, 620, 111824, 48361, 104279, 22949, 1638, 25078, 10204, 23381,
    35362, 181389, 31509, 242795, 319, 463, 1343, 232548, 963, 240219, 23317, 1264, 48478, 249215,
    39141, 23041, 237117, 23500, 127540, 130302, 38507, 10451, 104355, 83389, 154063, 256319,
    24289, 22899, 131122, 1262, 64120, 185864, 196285, 91956, 11664, 36002, 54521, 12041, 106103,
    4522, 118280, 135278, 14703, 13593, 166946, 166970, 173942, 171601, 138813, 1536, 112241,
    25097, 219982, 114366, 3317, 53094, 146936, 2378, 30234, 165310, 12284, 35937, 215464, 51227,
    39223, 30446, 109825, 24527, 92004, 276324, 36213, 166286, 161311, 85463, 226923, 284420,
    25711, 68631, 13653, 41903, 278008, 12786, 170821, 177437, 25840, 25871, 42948, 148212, 1571,
    3219, 51022, 23903, 23687, 165174, 159046, 3268, 11160, 251115, 206418, 159164, 13001, 93600,
    196211, 41626, 25196, 248769, 1919, 165373, 262168, 3535, 11812, 128142, 11270, 12013, 181522,
    92888, 15244, 317386, 241327, 13349, 14383, 176893, 267482, 260779, 159481, 185700, 15353,
    2757, 2780, 31991, 3712, 48734, 258806, 25663, 206450, 177003, 219874, 127892, 302626, 118375,
    263102, 81457, 283128, 38110, 43637, 25788, 93325, 320256, 15491, 105731, 25872, 200961,
    114939, 253453, 362490, 216228, 69047, 313823, 262605, 296941, 115938, 204026, 282860, 206121,
    15821, 161357, 5087, 32714, 111378, 139528, 5151, 16056, 302095, 5206, 107290, 259232, 361959,
    193015, 278138, 357232, 274832, 6256, 358004, 249805, 6304, 178863, 143557, 59735, 7165,
    280481, 7210, 240925, 244953, 327320, 335783, 8148, 19196, 8399, 46783, 46787, 125417, 26822,
    329085, 223186, 40044, 246317, 205416, 33362, 74318, 304823, 315987, 27141, 263058, 260519,
    27164, 97932, 310452, 74903, 196116, 301567, 202104]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [27438, 80209, 29842, 27498, 52728, 119864, 201, 40818, 37278, 119922, 119843, 22537, 9238,
    9399, 35349, 263182, 256238, 27561, 54564, 75785, 85521, 34230, 9547, 9770, 143101, 9296,
    120057, 197357, 9226, 85375, 272805, 158884, 225995, 75713, 285117, 10149, 56152, 76225,
    309379, 23948, 243052, 55435, 11018, 28169, 27525, 85351, 28140, 27840, 113800, 63847, 54086,
    164931, 11200, 41701, 11792, 127498, 101602, 66836, 138162, 106144, 29167, 3893, 252936,
    41105, 131768, 1611, 240225, 11465, 33899, 101137, 23959, 11523, 332942, 11564, 284397,
    247345, 41647, 12329, 25201, 38624, 229988, 56365, 65918, 131107, 173776, 101053, 11936,
    38698, 121232, 166770, 122092, 25560, 155117, 40520, 39424, 43364, 42487, 155953, 2814, 14588,
    333735, 312675, 122983, 43530, 106341, 129531, 359015, 166397, 130557, 123040, 278052, 116315,
    350604, 298265, 326337, 304489, 363452, 19445, 73204, 231298, 20298, 133216, 343587, 239891]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [32, 219405, 27438, 29842, 75543, 172, 22419, 396, 104142, 85326, 144385, 9395, 266, 146708,
    256238, 100243, 126993, 158886, 34765, 50803, 252541, 75785, 183152, 22658, 49535, 120065,
    76225, 214242, 111554, 30186, 170375, 127461, 182996, 35651, 58269, 3737, 119922, 111882,
    28744, 221479, 181401, 165194, 161274, 1738, 25125, 164931, 2810, 4579, 9275, 84049, 10149,
    1401, 23847, 22841, 76349, 1610, 31329, 117874, 757, 92514, 159350, 81101, 147461, 25201,
    229988, 56365, 2051, 30406, 137743, 173465, 41697, 49680, 101602, 181455, 136266, 154308,
    42487, 333735, 312675, 128400, 202683, 3893, 68770, 130557, 123044, 118367, 195519, 122493,
    333385, 34050, 7059, 334884, 259620, 259648, 7996, 324605, 73128, 195956, 180240, 239716,
    201149, 361716, 325197]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [32, 90904, 75543, 172, 201, 27498, 40818, 396, 119843, 119922, 144385, 85326, 34765, 37278,
    256238, 119823, 75785, 49535, 262535, 309379, 202247, 54564, 120065, 158884, 85521, 225995,
    55435, 145505, 111882, 30180, 170375, 214242, 181403, 58269, 231819, 1401, 22841, 127461,
    182998, 161274, 176792, 176493, 82615, 127498, 24499, 101602, 309705, 122121, 4579, 202683,
    119202, 3893, 111688, 129451, 53990, 41105, 1124, 113800, 131768, 1611, 832, 23959, 12089,
    92101, 121280, 137743, 38829, 11856, 53405, 78267, 251083, 155109, 154308, 281805, 42486,
    14588, 333735, 312675, 106188, 211332, 128400, 4665, 128505, 68770, 123044, 195519, 53233,
    303919, 34050, 157013, 275172, 257256, 5279, 259648, 124127, 363452, 7996, 324605, 73128,
    20298, 195956, 361716, 20976, 27089, 286620]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [32, 27438, 29842, 22419, 119864, 52728, 164267, 396, 22812, 222134, 22537, 9569, 9296, 22485,
    266, 34765, 9399, 850, 38358, 76225, 55435, 27521, 54564, 225995, 100243, 10932, 182996, 9275,
    22658, 181401, 11200, 58269, 3737, 137141, 10005, 1120, 117874, 832, 35651, 98483, 1738,
    164931, 56365, 65918, 166770, 12515, 281805, 2810, 4579, 106144, 4031, 111882, 84049, 10149,
    1401, 197357, 113800, 1610, 31329, 221479, 240225, 92514, 11465, 23959, 41592, 284397, 11589,
    247345, 25201, 30406, 41701, 173776, 11792, 49680, 11936, 136266, 25560, 43364, 42487, 155953,
    14588, 185752, 250538, 2908, 43530, 3893, 130557, 122440, 118367, 115389, 34050, 310934,
    291771, 228381, 7059, 298265, 318682, 7100, 7996, 96591, 264392, 221049, 19445, 8559, 332749,
    73204, 231298, 195956, 361716, 318093, 325197, 363802, 321608]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [40258, 82034, 22304, 9133, 22394, 29852, 22378, 40784, 22419, 129, 40842, 126993, 9212, 52728,
    40854, 22485, 40864, 153143, 224846, 29917, 245, 22710, 29888, 63243, 40921, 222134, 113764,
    9296, 63265, 22924, 88728, 9440, 27647, 35514, 127192, 29861, 51085, 27658, 246948, 75734,
    86772, 374, 134129, 275235, 257047, 82199, 30029, 206998, 134060, 214929, 9670, 41043, 146669,
    214999, 41011, 9569, 40982, 83275, 136612, 102388, 1144, 296675, 241981, 27969, 234819, 10005,
    85330, 267250, 10428, 112241, 1596, 76225, 41196, 247064, 1189, 23055, 235672, 84049, 55633,
    234857, 170990, 104279, 1060, 30160, 1500, 41210, 117874, 41397, 64306, 83389, 144013, 10928,
    41226, 35700, 31353, 104459, 252580, 10095, 35679, 234885, 265269, 83474, 35695, 98483, 1533,
    41276, 809, 236075, 741, 30074, 10709, 183022, 151967, 111084, 41324, 100243, 41340, 64568,
    219563, 41173, 309304, 734, 35320, 29989, 10149, 222184, 10970, 119058, 23078, 98541, 1401,
    29941, 41414, 92514, 81198, 11577, 93604, 41615, 207201, 147101, 165357, 42112, 128142,
    173478, 166264, 11398, 65028, 176437, 25097, 11160, 11465, 137982, 258606, 41545, 98660,
    76696, 56692, 35929, 12985, 220009, 28000, 23984, 328366, 236212, 35951, 221970, 54429, 42138,
    314745, 42144, 224870, 164931, 134178, 87048, 41701, 247149, 54459, 235700, 41766, 12013,
    35977, 42426, 165160, 65074, 251050, 85448, 42022, 41529, 42067, 114232, 11539, 42085, 41592,
    53314, 12274, 235991, 247345, 1958, 92135, 91956, 171212, 12362, 226536, 30111, 49922, 42182,
    34544, 42224, 87060, 147313, 230866, 13101, 42389, 43264, 24079, 12497, 137582, 222295, 2739,
    14399, 43304, 82645, 4400, 250818, 155953, 13409, 114541, 143373, 40535, 92403, 3737, 14669,
    36380, 258792, 38052, 43530, 42533, 110222, 41845, 2949, 12687, 59054, 41865, 287287, 53486,
    53197, 171553, 48882, 105669, 24837, 272494, 41941, 42950, 105746, 106740, 68385, 177464,
    261949, 15534, 83988, 4277, 155805, 147010, 3317, 258097, 41626, 42105, 25183, 12331, 56791,
    25215, 43162, 41679, 42214, 151995, 28536, 137758, 326523, 42310, 311895, 284188, 105153,
    290999, 105226, 155922, 144917, 112651, 163101, 33952, 243540, 33978, 211033, 31971, 250334,
    115204, 42487, 58269, 4522, 14546, 14572, 143378, 36063, 118280, 112709, 138592, 13561, 28310,
    41839, 14687, 42559, 43541, 42581, 42604, 36407, 134279, 4013, 42700, 43594, 318962, 105545,
    41879, 238226, 211997, 43628, 258866, 42780, 41903, 42819, 226668, 165028, 166513, 238241,
    42965, 12836, 105741, 200961, 278745, 138825, 173310, 284617, 15117, 41990, 156008, 25003,
    43030, 209390, 43081, 41498, 12314, 41647, 30406, 42202, 30262, 119597, 251768, 198165,
    305020, 112553, 25484, 34994, 317386, 176557, 43807, 43321, 37692, 39424, 51501, 300621,
    181748, 43459, 14620, 4598, 185752, 43509, 30469, 33766, 51543, 265406, 191713, 171421,
    253410, 177003, 42666, 129672, 122478, 78561, 308877, 42841, 25788, 278008, 25797, 80977,
    316365, 240436, 41980, 35029, 25898, 4213, 43737, 67437, 42012, 313026, 14185, 247339, 48696,
    284204, 89677, 25488, 93038, 152133, 36275, 210185, 232824, 156312, 165800, 265436, 12796,
    13813, 285229, 201018, 305032, 100427, 162775, 192423, 106916, 197051, 295189, 15642, 235138,
    110352, 69149, 106929, 203972, 285349, 203989, 177780, 297831, 159854, 333007, 275912, 15699,
    267003, 300670, 69383, 163153, 163169, 249626, 207736, 34050, 148520]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [36563, 191419, 227267, 308920, 43992, 204062, 44005, 203270, 139532, 342053, 44054, 285592,
    5177, 256427, 16056, 300724, 44092, 5231, 285613, 44154, 198482, 337710, 44186, 69906, 253735,
    207879, 44245, 16261, 16300, 297927, 148852, 16348, 16357, 70132, 356654, 212234, 5517, 5532,
    26089, 44348, 167343, 192964, 333847, 79012, 44384, 44431, 107534, 174242, 282958, 44510,
    116824, 299643, 331027, 44547, 44560, 193176, 352493, 44581, 44604, 227841, 313631, 268039,
    178574, 44620, 44624, 44684, 162925, 244599, 186714, 44733, 167805, 323473, 17134, 44767,
    5910, 52289, 44793, 315473, 79182, 244723, 32894, 329165, 285739, 337979, 17329, 26278,
    233540, 289398, 299754, 208301, 44826, 6096, 6121, 6170, 249784, 274620, 44863, 308813, 6224,
    44864, 71262, 363761, 140216, 123611, 349463, 270962, 6396, 45075, 294254, 208449, 291860,
    345133, 45183, 358516, 208479, 45225, 26318, 45244, 6522, 336297, 254344, 45322, 45391, 6656,
    324254, 45413, 17628, 340219, 324941, 270698, 323672, 341284, 45516, 262027, 351501, 45546,
    123940, 45561, 283378, 132797, 45573, 318682, 315596, 45654, 193752, 17924, 45689, 17943,
    124135, 45706, 7298, 45718, 360577, 244934, 283439, 45756, 281951, 228503, 26514, 45770,
    45781, 45807, 168110, 337585, 326336, 239213, 150132, 45856, 45884, 272736, 45897, 86606,
    300496, 326749, 45987, 18227, 103229, 7443, 46025, 357495, 79396, 313476, 179150, 46096,
    46115, 46160, 39868, 18320, 46192, 79437, 124424, 46294, 351111, 81883, 60732, 179472, 60814,
    232052, 46364, 7935, 125029, 205820, 61003, 158387, 344325, 250407, 61138, 35172, 260059,
    363243, 312452, 179664, 242524, 19164, 350670, 19188, 345276, 183458, 160317, 46506, 264392,
    46588, 19254, 46677, 293429, 134045, 316563, 363127, 8559, 313668, 46873, 315845, 46917,
    363259, 229101, 194295, 53790, 73289, 46949, 336733, 272062, 350679, 47013, 30773, 337330,
    277441, 47052, 47071, 312535, 332763, 47113, 47135, 47152, 347391, 172785, 218344, 361038,
    288967, 125879, 297103, 61569, 306883, 277550, 224927, 8837, 191511, 229249, 47267, 47283,
    136443, 304637, 47322, 47336, 348118, 62062, 329085, 229301, 205312, 180270, 33316, 239789,
    358905, 255326, 269562, 20516, 108147, 312564, 341995, 341828, 20636, 237554, 250666, 143889,
    250684, 201149, 20757, 314963, 252229, 339018, 360953, 142173, 34105, 297507, 74372, 108433,
    288669, 47417, 296829, 229627, 47433, 47445, 47461, 50097, 321608, 47513, 278344, 239924,
    74539, 47573, 47599, 205538, 172564, 47603, 357867, 27178, 27193, 47625, 47632, 126601, 47676,
    21584, 118811, 47733, 296328, 47770, 143962, 47785, 21732, 47802, 27306, 363832, 265101,
    181083, 208996, 40715, 49358, 33425, 338574, 47898, 47935, 49364, 47942, 313211, 195144,
    50161, 27383, 48073, 293124, 246848, 30918]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [37183, 30935, 27438, 27471, 75412, 37833, 37306, 37193, 37554, 37273, 54802, 164267, 131337,
    48172, 9226, 33558, 48185, 27935, 48211, 109559, 99554, 230849, 63182, 83108, 75553, 34747,
    86275, 50231, 202231, 235931, 22787, 63346, 127166, 172731, 232517, 9399, 225995, 318455,
    9468, 9813, 37244, 9638, 113746, 134872, 9653, 34442, 181293, 48361, 10656, 120013, 197616,
    63661, 63693, 48320, 9420, 31184, 158962, 131768, 56020, 251652, 10796, 850, 10522, 63378,
    37212, 34302, 23948, 31509, 9481, 50999, 28381, 31309, 28739, 176347, 155517, 31482, 35649,
    197694, 242679, 24289, 251602, 10021, 63787, 30063, 776, 31388, 197271, 48400, 51900, 22656,
    37251, 51317, 91047, 10217, 89581, 202455, 127470, 23132, 1294, 10505, 211751, 35719, 51420,
    65827, 50450, 185300, 132301, 32556, 48437, 10245, 22841, 55816, 93489, 219757, 219982,
    184663, 93556, 23959, 119107, 215402, 12067, 98823, 31850, 146604, 65400, 3507, 151970,
    137788, 51465, 48672, 56571, 53382, 48565, 25355, 121196, 109811, 36213, 316756, 11385, 81358,
    51908, 106114, 39491, 93140, 15402, 48730, 51554, 13893, 172838, 34406, 111630, 25834, 156468,
    221620, 51640, 294889, 297524, 165957, 136658, 48960, 163656, 80393, 197357, 170300, 51061,
    23381, 197000, 32210, 51199, 247249, 232664, 11564, 120674, 249092, 65463, 147330, 205667,
    12405, 122004, 122016, 132334, 226786, 243534, 13193, 37676, 36268, 34921, 184929, 14383,
    267379, 200270, 106103, 215794, 51982, 43401, 2810, 93111, 67759, 106144, 260845, 253201,
    101329, 152209, 14726, 202695, 30275, 15501, 238258, 48905, 200444, 272933, 165896, 100007,
    39754, 235848, 210897, 127966, 192224, 207370, 115611, 271261, 138983, 207555, 15615, 32629,
    275880, 294041, 357703, 94450, 198380, 111221, 156980, 107145, 260977, 139397, 15940, 353028,
    242017, 329150, 70349, 52278, 84571, 348000, 353383, 275986, 298090, 349252, 60973, 351762,
    39905, 8004, 168655, 363735, 179716, 351702, 49184, 49215, 125848, 158756, 49279, 199221,
    200610, 195955, 199289, 316295, 294608, 20453, 269591, 274290, 213370, 20768, 326249, 102319,
    205876, 318093, 201448, 118769, 108768, 361876, 21579, 286728, 34138, 286780, 47863, 344759,
    269822, 49424]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [7, 82029, 22287, 9238, 102354, 22452, 9098, 9149, 22345, 34173, 27939, 196946, 52542, 463,
    75453, 101, 28031, 63399, 161550, 34799, 257213, 40946, 55048, 86797, 37580, 10889, 49872,
    28804, 34248, 190033, 173364, 82127, 1382, 10048, 238286, 164877, 238020, 130447, 153760,
    29039, 191675, 119135, 148285, 12663, 25663, 28688, 202752, 5151, 279360, 52881, 302979,
    33061, 46567, 310829]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [32, 230802, 63, 49497, 219421, 9098, 75476, 463, 49519, 266, 75453, 214798, 22949, 257825,
    235655, 37580, 50412, 263208, 64148, 104521, 134648, 49680, 55048, 83300, 1254, 48378, 104533,
    38603, 221479, 38152, 1781, 106046, 58190, 250835, 226923, 3691, 185732, 32603, 22899, 51022,
    1450, 49670, 11792, 53144, 36002, 37364, 15187, 14288, 85463, 148285, 34564, 66140, 106172,
    248802, 284638, 24230, 243931, 274777, 339163, 44194, 273382, 186734, 130691, 281202, 200667,
    360907, 342072, 129133, 133584]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [7, 82029, 80, 75476, 22287, 102354, 9149, 9238, 9098, 22452, 242795, 266, 196946, 28031, 85427,
    38536, 257213, 31370, 38152, 101, 55048, 119700, 22949, 175469, 10889, 231393, 10204, 54060,
    51022, 91816, 238020, 75713, 82127, 34248, 1382, 64020, 221479, 76625, 131618, 238286, 114366,
    191675, 15353, 155117, 92350, 250835, 148285, 12663, 320270, 177480, 24230, 28688, 5151,
    149081, 102288, 186734, 141631, 97097, 246029]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [7, 82029, 75476, 49497, 9149, 111543, 75453, 266, 463, 63399, 196946, 50412, 63, 101, 214798,
    86797, 22949, 257825, 134648, 40946, 130027, 37580, 49872, 50297, 83300, 104521, 263216, 932,
    38152, 2081, 40437, 82127, 104423, 48378, 85891, 38603, 37626, 238286, 164877, 238020, 1781,
    50339, 197980, 3567, 81436, 119135, 185732, 66140, 106172, 57436, 50467, 29167, 166862, 3958,
    138760, 32603, 110491, 99157, 212096, 269969, 279360, 160084, 52881, 301302]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32, 50684, 27438, 230802, 63, 52901, 75412, 37833, 29817, 37306, 37554, 75476, 214798, 219421,
    54379, 221444, 109559, 22521, 50719, 235931, 266, 222157, 50803, 9395, 75689, 104149, 242830,
    235655, 52944, 50231, 34739, 22808, 127320, 22787, 49519, 164311, 257825, 55048, 240168, 463,
    313801, 63787, 240225, 9809, 37212, 100837, 164682, 158962, 9638, 50412, 109609, 64148,
    222232, 64474, 127166, 33639, 319, 334, 184576, 104422, 134648, 35651, 55524, 351, 54384,
    52778, 23868, 54026, 155489, 252645, 173137, 102217, 37251, 234872, 3219, 51311, 22899, 23381,
    51022, 31329, 38152, 299, 77179, 104521, 104928, 1043, 22841, 63931, 34302, 196366, 933,
    184861, 98823, 250835, 3660, 128477, 103396, 83300, 1014, 1382, 226155, 36121, 1571, 35612,
    99619, 1450, 1254, 104556, 221479, 963, 197778, 41515, 155655, 209234, 147236, 49680, 51900,
    106099, 2810, 34564, 105423, 243906, 9275, 225853, 170300, 1610, 48378, 104533, 103510,
    237117, 38603, 757, 31476, 112021, 271270, 184626, 251125, 248935, 247314, 256266, 121281,
    128078, 121309, 290403, 215481, 2080, 3507, 56571, 138416, 289235, 130508, 105205, 12598,
    106046, 58190, 51908, 247556, 119162, 243785, 93725, 115177, 176588, 43401, 93111, 3695, 4572,
    52005, 13544, 106285, 101331, 243686, 15504, 248802, 173659, 99797, 276452, 32603, 48960,
    77911, 1638, 64280, 37588, 120379, 64782, 51199, 104999, 226244, 232664, 1781, 28916, 121933,
    128011, 143151, 1859, 25198, 166130, 215464, 302544, 222510, 48400, 50450, 151970, 197980,
    173465, 12405, 100334, 36002, 37364, 198190, 37386, 15187, 176843, 105242, 263367, 36268,
    85463, 103611, 251083, 3609, 4425, 163610, 99686, 106172, 48730, 3804, 197894, 112761, 106306,
    4041, 303794, 24106, 106443, 131469, 118367, 213815, 4165, 202266, 78749, 15041, 135332,
    100088, 54675, 14117, 105871, 210144, 115611, 25025, 323268, 24230, 207540, 207555, 222608,
    238373, 275884, 52165, 69457, 156980, 107145, 139416, 5151, 192764, 44194, 54213, 355436,
    160084, 298090, 356446, 5898, 81778, 186734, 236362, 186861, 212440, 354856, 59415, 299742,
    300925, 259361, 295559, 345515, 363213, 95406, 357399, 149700, 362901, 302746, 271672, 335362,
    338783, 130691, 8055, 359316, 8330, 46552, 351702, 306833, 292256, 301382, 333696, 319118,
    353610, 318006, 276056, 107910, 229406, 336747, 108136, 269591, 189878, 200665, 20768, 348510,
    102319, 266889, 108505, 180657, 352668, 239947, 74525, 339703, 133584, 48127, 343719]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [37183, 27471, 30935, 80, 54802, 131337, 9468, 86275, 50876, 34442, 37193, 318455, 48361,
    202231, 131768, 23007, 225995, 119700, 236158, 172731, 184879, 850, 146604, 63661, 50999,
    51377, 93556, 316756, 106081, 297524, 161550, 80392, 51061, 28739, 30194, 776, 10505, 51420,
    3535, 56920, 205667, 36213, 25546, 93140, 226923, 185732, 67759, 106144, 57374, 113858,
    152209, 272933, 39649, 192224, 163656, 138983, 139397, 199289, 361068, 316295, 20453, 274290,
    251471, 342072, 287055, 118769, 27164]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [219405, 80, 22338, 9142, 104142, 200153, 54913, 54961, 75453, 164287, 83153, 54911, 23007, 172,
    50876, 75595, 252596, 111579, 100899, 34779, 501, 104227, 230664, 250445, 170028, 131046,
    188617, 24262, 80392, 159328, 1120, 309378, 14412, 113858, 101, 161550, 252573, 50995, 1343,
    1648, 1152, 30194, 83402, 207016, 31361, 309554, 242006, 166111, 308630, 222283, 181522,
    105302, 52603, 57374, 38045, 4618, 75840, 104956, 87371, 111142, 154013, 112327, 93556,
    101156, 131889, 66530, 185509, 92740, 3535, 56920, 51475, 236013, 147895, 14603, 4579, 106144,
    66908, 49716, 114697, 89819, 251545, 341704, 201788, 107251, 241114, 195726, 146093, 264118,
    348584, 86513, 309075, 281880, 340050, 7904, 195956]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [219405, 80, 9142, 22537, 104142, 119864, 164287, 54961, 120122, 23206, 83153, 172, 23007,
    252596, 119700, 113746, 85326, 34779, 501, 50752, 9468, 250445, 242990, 48361, 1152, 184879,
    14412, 113858, 101, 161550, 252573, 50999, 80392, 130302, 111579, 30194, 249215, 34312,
    303247, 137356, 166111, 25237, 181522, 52603, 49716, 4618, 152209, 272933, 67507, 75840,
    63661, 1343, 160491, 1536, 1648, 1120, 51061, 776, 154013, 112327, 3289, 92740, 3535, 197707,
    36213, 283085, 163516, 93698, 93140, 14603, 4579, 89819, 4230, 341704, 300693, 17061, 100513,
    59218, 95015, 17393, 263027, 249843, 204555, 6709, 17652, 281878, 340050, 7055, 329564, 7904,
    8115, 26965, 195956, 20453, 251471, 181256]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [37183, 219405, 27471, 30935, 9142, 130027, 22779, 164287, 200153, 54961, 104142, 111543, 86275,
    202231, 50876, 230664, 37193, 33595, 34442, 225995, 318455, 104227, 75595, 188617, 131768,
    850, 172804, 83153, 50982, 63661, 50999, 80392, 309378, 309554, 316756, 152996, 52603, 172731,
    23840, 51061, 88931, 31361, 776, 10505, 154013, 93556, 51420, 56920, 215706, 197707, 51475,
    236013, 36215, 87249, 144972, 14412, 93140, 14603, 185732, 4579, 106144, 57374, 113858, 38045,
    272933, 39649, 138983, 300693, 201788, 107251, 291432, 182227, 70638, 100513, 79580, 39905,
    8114, 361068, 316295, 251471, 342072]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32, 27438, 9098, 230802, 22287, 63, 52901, 75412, 29817, 80, 75476, 119864, 54802, 54379,
    54818, 164267, 22812, 22537, 230849, 31327, 109559, 235655, 235931, 266, 30042, 161550, 101,
    9468, 52944, 9395, 9951, 257825, 27521, 225995, 23007, 55048, 33639, 63661, 463, 22949,
    134606, 22787, 249215, 23206, 48361, 240225, 9275, 334, 22899, 28456, 185186, 299, 119700,
    130302, 31370, 31509, 231393, 351, 260711, 64148, 23381, 34831, 240219, 226155, 10021, 184879,
    48476, 34312, 197694, 250835, 118231, 206450, 1382, 1536, 51022, 1450, 1254, 237117, 221479,
    963, 305892, 10505, 53046, 165310, 303247, 215481, 215515, 49680, 36002, 279304, 115177,
    83860, 2780, 35819, 2810, 226923, 243906, 297524, 24976, 160491, 1571, 197357, 1610, 10217,
    776, 2189, 23756, 219757, 219982, 307444, 207031, 1781, 248935, 2400, 25198, 25237, 302544,
    3507, 41716, 53382, 50640, 166286, 122016, 102951, 25546, 13193, 36268, 85463, 290898, 14383,
    252915, 3609, 43364, 106103, 93140, 34564, 260845, 53162, 4618, 215879, 53182, 152209, 123026,
    48924, 272933, 25919, 15504, 191793, 135332, 14107, 165940, 3194, 24230, 84039, 1638, 164020,
    3268, 226244, 206418, 293937, 1849, 170607, 101518, 36162, 203637, 215464, 165373, 4377,
    11664, 53104, 183569, 191675, 42241, 11812, 147330, 121943, 12405, 53144, 42375, 36213, 56647,
    132334, 251676, 162763, 198190, 37386, 284329, 15187, 138416, 58190, 251083, 48734, 3825,
    3893, 223716, 243686, 219874, 118367, 213815, 302626, 235723, 165896, 32082, 38214, 53251,
    323268, 192395, 138983, 330862, 216228, 4922, 282860, 107133, 5087, 5119, 139397, 318256,
    5151, 302095, 49135, 272615, 162023, 139839, 37783, 17061, 53619, 186734, 59218, 236362,
    316909, 228050, 17393, 299742, 259361, 263027, 271567, 295559, 6256, 59707, 358419, 140303,
    359288, 17652, 309103, 299800, 302296, 167935, 329564, 206262, 7904, 72904, 304531, 213003,
    249980, 7996, 348817, 130691, 8055, 277176, 8115, 150615, 179716, 351702, 221049, 26965,
    292548, 321176, 30789, 237716, 343491, 126116, 199289, 20453, 126209, 188190, 20622, 274290,
    234449, 234546, 231602, 20768, 318093, 214573, 210564, 27164, 195163, 129264, 22169, 109493]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [30935, 27471, 37306, 48172, 88381, 30999, 30015, 27935, 22467, 37554, 22627, 119826, 48250,
    163383, 127166, 31184, 9638, 850, 202231, 172731, 9813, 120013, 127320, 34747, 37212, 9845,
    50999, 10204, 54060, 10851, 31604, 49519, 24289, 34302, 28739, 30063, 114095, 49883, 38536,
    155517, 106081, 148285, 67759, 135278, 77842, 48437, 3219, 113800, 38507, 175469, 231691,
    35649, 114366, 215402, 238020, 98823, 54643, 43146, 120674, 66014, 185300, 9420, 37251, 28381,
    10245, 31309, 236609, 83402, 206936, 31388, 11418, 93489, 23959, 15158, 257079, 128011,
    100389, 101531, 146604, 28518, 50450, 151970, 11792, 109811, 122004, 37364, 200270, 106144,
    2864, 249480, 43871, 173538, 48960, 163656, 198380, 139452, 278052, 197113, 157518, 262436,
    17669, 335362, 71853, 141082, 61215, 35442, 199227, 180181, 330120, 269591, 312547, 213370,
    102319, 201448, 118769, 30826]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [37306, 88381, 214798, 219421, 396, 172, 222157, 30015, 9248, 37554, 104142, 53945, 48250,
    50803, 129415, 34779, 252596, 49519, 127320, 130260, 9809, 9638, 34739, 242990, 37212, 109609,
    50999, 144744, 98462, 54384, 54060, 35651, 75689, 1648, 127396, 22841, 111554, 34302, 49883,
    54026, 120379, 38152, 102217, 113858, 2864, 135278, 77842, 1343, 64280, 1567, 3219, 1043,
    10204, 38507, 23903, 196366, 933, 757, 275111, 164794, 165192, 164814, 98823, 166080, 28928,
    181522, 93698, 319, 37251, 52778, 1014, 1120, 170300, 48378, 31329, 31476, 64782, 265769,
    191617, 128011, 121281, 92740, 2051, 30394, 50450, 3535, 151970, 197982, 25386, 100334, 37364,
    289235, 247556, 243785, 176588, 101279, 3660, 4579, 122305, 105423, 106285, 293973, 106443,
    87671, 4230, 276452, 177478, 115000, 48960, 222608, 84428, 52165, 107046, 139416, 54213, 5898,
    6131, 6220, 249843, 193470, 17675, 335362, 71886, 18931, 306833, 180181, 318006, 108136,
    266889, 50086, 181256, 339703]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [235623, 88381, 396, 30999, 22467, 22627, 119826, 127288, 33851, 34779, 22821, 130260, 850,
    9281, 53945, 31184, 226014, 10204, 242990, 9845, 38358, 52778, 127396, 120490, 111876, 111554,
    54060, 28439, 832, 49883, 989, 155517, 182996, 35651, 103383, 22656, 1648, 98583, 10851,
    31604, 201544, 43146, 122204, 148285, 135278, 3219, 1120, 24289, 31309, 113800, 175469,
    127483, 1770, 120674, 120827, 3535, 215697, 43175, 38829, 11270, 236889, 181522, 13247, 14419,
    36328, 224888, 122983, 9420, 319, 48437, 1343, 75880, 10190, 1567, 28381, 1043, 236609,
    265769, 164862, 114366, 23959, 12131, 82590, 191617, 92740, 11792, 122004, 25386, 83840,
    25560, 13305, 93698, 176588, 33994, 256319, 14588, 106144, 2864, 4031, 87671, 15664, 4869,
    111378, 341074, 6220, 197113, 271634, 193470, 6681, 7167, 141082, 179488, 18931, 199227,
    180181, 231298, 260290, 269661, 50086, 263058, 181256, 339703]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [37183, 37833, 30935, 27471, 37193, 37306, 214798, 219421, 318455, 75689, 50803, 50231, 50876,
    127166, 86275, 31184, 37554, 202231, 127320, 172731, 9809, 120013, 9638, 109609, 850, 34739,
    52778, 37212, 50999, 24289, 23868, 54026, 933, 38152, 35649, 49519, 3219, 31309, 28739,
    196366, 31482, 251125, 93556, 215402, 98823, 120674, 205667, 181522, 106081, 148285, 67759,
    106144, 135278, 32603, 9420, 1014, 10245, 1043, 22841, 131768, 231691, 34302, 48378, 104533,
    184663, 232664, 146604, 28928, 28518, 2076, 50450, 122004, 100334, 37364, 51908, 243785,
    176588, 163610, 66140, 122305, 106172, 248802, 48960, 163656, 222608, 94450, 198380, 107145,
    352859, 81778, 39905, 359316, 353610, 108136, 269591, 200667, 102319, 266889, 118769]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [37183, 50684, 30935, 27471, 37833, 63, 75453, 37306, 37554, 37273, 214798, 37193, 54802, 75476,
    266, 50719, 22779, 219421, 83108, 50803, 119885, 130027, 109559, 50796, 86275, 113746, 34739,
    50229, 111543, 9395, 235655, 127166, 202231, 50752, 172731, 134872, 258493, 53927, 351, 22787,
    318455, 37244, 9638, 50880, 225995, 299, 50876, 463, 34442, 151949, 257825, 9809, 63469,
    91714, 55048, 158962, 181293, 131768, 23948, 35651, 103396, 50847, 63661, 9653, 50999, 50412,
    54026, 31388, 164534, 252461, 35535, 234872, 104521, 145527, 54006, 850, 134648, 50213, 83300,
    1014, 1043, 51317, 52965, 76408, 196366, 50323, 51311, 63787, 28739, 30063, 933, 38152, 50304,
    51420, 98823, 237286, 49680, 53382, 37212, 22899, 23381, 34302, 1450, 48378, 38603, 83538,
    1294, 82226, 49872, 112008, 51350, 1781, 146604, 185918, 3507, 51475, 109811, 36002, 81358,
    51908, 123207, 67285, 248802, 242679, 80392, 1382, 222232, 127470, 776, 332922, 51372, 93556,
    51759, 50339, 50450, 2080, 40437, 151970, 48672, 11231, 205667, 25355, 53144, 316756, 101063,
    51900, 53397, 307479, 156570, 106046, 39491, 42510, 3691, 185732, 87516, 51562, 202695, 3966,
    24731, 282510, 30275, 156468, 320256, 51640, 15501, 238258, 25872, 39649, 297524, 32603,
    192224, 48960, 226155, 22841, 51061, 10505, 51199, 105001, 184663, 232664, 11556, 31842,
    65827, 48400, 197980, 3567, 12405, 36213, 100334, 132301, 37364, 198191, 15187, 14288, 105213,
    25605, 36268, 13349, 316770, 247556, 267379, 106103, 43401, 119135, 93140, 67759, 106144,
    131412, 216182, 106172, 52005, 200274, 106285, 152209, 51574, 213815, 231835, 173942, 38134,
    24876, 221620, 106681, 106714, 156510, 200444, 148212, 93384, 100074, 100088, 39754, 210144,
    115610, 271261, 163656, 138983, 243931, 222608, 275880, 311939, 115866, 94450, 156980, 190491,
    345815, 250575, 212096, 201788, 192764, 16395, 16414, 70301, 149051, 174231, 335569, 52278,
    85774, 84571, 348000, 353383, 273382, 52881, 81778, 79580, 321043, 39905, 359316, 351702,
    347079, 282707, 301366, 218292, 145311, 49215, 125848, 229200, 218445, 200610, 199289, 107892,
    276056, 107910, 361068, 336747, 316295, 182814, 341415, 269591, 281202, 200665, 360100,
    326249, 251471, 342072, 102305, 292814, 266889, 287055, 108505, 180657, 118769, 175173,
    332808, 49333, 277802, 199913, 286753, 113622, 52485]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [27438, 82019, 131337, 103766, 48185, 49497, 48172, 99554, 33558, 172804, 40946, 31184, 75553,
    391, 63399, 37884, 85891, 23132, 22656, 63346, 143045, 52563, 31509, 10522, 230849, 75644,
    9420, 85364, 9481, 197616, 48437, 48361, 56020, 176347, 104822, 131528, 85475, 76196, 215156,
    37626, 197795, 156552, 215402, 42043, 137788, 185300, 56571, 50390, 87458, 226786, 2810,
    57436, 52613, 172838, 48905, 100007, 198380, 358363, 139397, 99157, 269969, 279360, 44363,
    141085, 19230, 245837, 199221, 195955, 294608, 180407, 274290, 20768, 250121, 142217]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [230802, 22321, 75412, 75689, 169956, 242795, 29817, 103766, 33595, 75457, 172804, 200153,
    49519, 83153, 242830, 109609, 188617, 184576, 64148, 31329, 55760, 88931, 31361, 165284,
    104149, 52778, 35612, 104422, 309378, 102217, 104309, 104822, 152996, 85475, 63931, 51022,
    104575, 88685, 80603, 64782, 226186, 53080, 65819, 56571, 50390, 112395, 104892, 56669,
    144972, 130508, 58190, 250835, 57374, 172840, 77705, 132551, 171705, 25025, 24230, 207540,
    349332, 139397, 263943, 355436, 130691, 19929, 318006, 348510, 343719]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [32, 230802, 27438, 75412, 131337, 48172, 31184, 109609, 64148, 184879, 230849, 9468, 52778,
    184576, 99554, 49519, 48361, 152996, 58190, 250835, 172804, 334, 104422, 56020, 307444,
    215402, 56571, 122016, 85463, 163610, 2810, 34564, 57374, 135291, 226492, 202266, 24230,
    198380, 139397, 279360, 141085, 60973, 130691, 179716, 199221, 195955, 294608, 20453, 274290,
    213370, 20768, 142217, 348510, 129133, 343719]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [230802, 82019, 22321, 75412, 131337, 242795, 103766, 75457, 33595, 22932, 172804, 63444, 40946,
    31184, 188617, 49519, 242830, 10437, 85891, 75840, 391, 109609, 184576, 31329, 49497, 75644,
    104149, 75654, 197616, 90957, 63724, 88931, 76653, 104309, 131528, 166295, 85475, 93309,
    230849, 63346, 104422, 55760, 80603, 42043, 53069, 53080, 155700, 165284, 91980, 65819, 56571,
    50390, 104892, 152996, 226786, 163608, 110064, 57374, 83886, 202537, 172838, 77705, 48905,
    100007, 25025, 198380, 139397, 110495, 201895, 130691, 245837, 199221, 229321, 195955, 318006,
    274290, 250121, 142217, 348510, 343719]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,7,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,5,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,7,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,5,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,3,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,3,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,1,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,3,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,1,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,1,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,7,3) (0,1,1) R08.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,5,1) (0,1,1) R08.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,7,1) (0,1,1) R08.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,5,3) (0,1,1) R08.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,3,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,3,7) (0,1,1) R08.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,1,5) (0,1,1) R08.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,3,5) (0,1,1) R08.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,1,7) (0,1,1) R08.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,1,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (4,0,4) (-2,1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-1,-1) (0,1,1) R08.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-3,-3) (0,1,1) R08.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-1,-3) (0,1,1) R08.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-3,-1) (0,1,1) R08.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,-1,-1) (0,1,1) R08.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-5,-5) (0,1,1) R08.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-7,-7) (0,1,1) R08.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-5,-7) (0,1,1) R08.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-7,-5) (0,1,1) R08.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,-3,-3) (0,1,1) R08.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-1,-5) (0,1,1) R08.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-3,-7) (0,1,1) R08.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-1,-7) (0,1,1) R08.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-3,-5) (0,1,1) R08.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,-1,-3) (0,1,1) R08.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-5,-1) (0,1,1) R08.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-7,-3) (0,1,1) R08.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-5,-3) (0,1,1) R08.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-7,-1) (0,1,1) R08.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,-3,-1) (0,1,1) R08.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (4,0,4) (-2,-1,-1) (0,1,1) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,7,-1) (0,1,1) R08.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,5,-3) (0,1,1) R08.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,7,-3) (0,1,1) R08.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,5,-1) (0,1,1) R08.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,3,-1) (0,1,1) R08.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,3,-5) (0,1,1) R08.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,1,-7) (0,1,1) R08.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,3,-7) (0,1,1) R08.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,1,-5) (0,1,1) R08.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,1,-3) (0,1,1) R08.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,7,-5) (0,1,1) R08.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,5,-7) (0,1,1) R08.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,7,-7) (0,1,1) R08.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,5,-5) (0,1,1) R08.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,3,-3) (0,1,1) R08.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,3,-1) (0,1,1) R08.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,1,-3) (0,1,1) R08.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,3,-3) (0,1,1) R08.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,1,-1) (0,1,1) R08.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,1,-1) (0,1,1) R08.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (4,0,4) (-2,1,-1) (0,1,1) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-1,7) (0,1,1) R08.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-3,5) (0,1,1) R08.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-1,5) (0,1,1) R08.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-3,7) (0,1,1) R08.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,-1,3) (0,1,1) R08.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-5,3) (0,1,1) R08.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-7,1) (0,1,1) R08.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-5,1) (0,1,1) R08.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-7,3) (0,1,1) R08.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,-3,1) (0,1,1) R08.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-1,3) (0,1,1) R08.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-3,1) (0,1,1) R08.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-1,1) (0,1,1) R08.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-3,3) (0,1,1) R08.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,-1,1) (0,1,1) R08.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-5,7) (0,1,1) R08.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-7,5) (0,1,1) R08.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-5,5) (0,1,1) R08.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (4,0,4) (-8,-7,7) (0,1,1) R08.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (4,0,4) (-4,-3,3) (0,1,1) R08.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (4,0,4) (-2,-1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,0,0) (0,1,1) R08.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,0,0) (0,1,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo6.R08.NegX

/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R03Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R03.PosX
/-- Packed bitset 0 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask0 : Nat := sunMask% [
  "ff1f2ffffff0ff4f060f0f511fbff00f1f002f1f0g12/20f1f444f4fd62f2f222f7f608f2f0f4f0f0fff8f",
  "0aafafa80fff0fff0218ff426aff6a2b6f0319bf937aaf03482f120g12/aaf12582f0f8f7f77783f5208af",
  "82ff2f02fd2f830fff7f782ff224ff6f040fe3f5ff6b060f23f51ff77ecfab846f330g12/62f3be40f27a6",
  "2fafa4ff738f8fa30f0f23050f23062f2b2c0ff304ff4f405f4361ff5b524f0775dfd3514f0341ef134g12",
  "/34f53484f03c2ef37605f536fffffff4f43654f03426f3b68cffbc6ff66664f4665ff5ff6cf47fffffff4",
  "cf4f446f564g12/64f56f44f46cfefeee66f7e66ef667f4f4f4dcfcfc66f6e6e6ff666ff46544f4674ff4e",
  "5ecfcfd55ff75c4f47566f5e5g12/6ff76545f46dfef667e6f7675cf465f7f575dcfcfd66f6f7c4ff65fff",
  "1f1f9fde3fff5f0f8f5f1fffd77f8f9fffaf170g15/1f4fffbeafbf362faff62fcf565faf3e2f8f9fffaf3",
  "faffffffdfff7193fff3bfffb1b3ff3197ff359fff3193ff31g12/b3ff7593ff39b3ff3393ff31fffffff3",
  "ffb1d3ff39b3ffbf93ff3ffff575f5f577fff5f1fffffff1f975fff177f3f171g13/1f375f5f17bf3f3f3f",
  "1f579f9f171f9f171f3f373f3f3fff3ff710ff4204ff6220ff4b0ffffff1ff9b50ff03ffff120g12/3ff13",
  "50ff068fff2220ffdf82ff222fff2225ff0302ff2e28fff20ffffff99fffb5ff5b131f13151ff3531ffb11",
  "3f131g12/71f1b51ff1f933ff3315f77119f131f9f131f5f13133fbb3f9ff318ffff100ff6f4fffe622ff3",
  "111fff540ff3002ff60g12/30ff2480ff2822ff260fff200cff2ff0ff2451ff3062ffa280ff200ff0a011f",
  "5338ff4b1affcb911f93d8ff8bc02f1a0g12/20f12400ff2822f2220ffd2099f9b9f0f42058f4f022f2b68",
  "8ff20aff6f2c4f4f6aff6f6aafbfb91fdf580faf086f9f0g12/a2f3f6ffffffa2f2f288f5f288f0f4f2f2f",
  "2d0f0f0f2f2f2ffffff0ff0f800f4fa5ff6fc2ff0f911f9fd00f0f822f3fag12/39f1fd01f0fa66f6fe02f",
  "7f808f0f8f0f0fcdcfcfc66fffe84fffa0ff42f00f43fffffff22f23f11f93f00f03f82f13g13/22f12f00",
  "f02f22f22f88fdaf1af02fffffff51f33feeffef80ff2f4fff6e02ff2a0fffa822ff79f3ff3d03ffba07ff",
  "28g12/62ff2c02ff2837ff3b13ff390aff28f3ffb97fff3ca2ffaf8fff28fff02202f4261fffa220f03311",
  "fd37ffffff22ff23g12/31f13700fffaaafaaaffffff88f8faf0f4f250f07222f2af80ffa28ff020c5f4e6",
  "8ff4f0aaf8bffffffff2f030cefdecg12/a2f12480f068e2f22280ff208af02af0f020d0f03fa2f6e388ff",
  "2f8ff028cdfcee8ffca8a0f339d5fd7d90f0b88ff12cg12/b2f32ca2f2aaa2f22eccfda888f028faf42ad0",
  "f038b2f2facfff280ff03208f4322fffb060f07311f93500f03802f1f8g12/60f13440f038a2f2328afdb8",
  "48f030f0f0b050f03022f2f3f0ff310ff12440fd220fffa020f1331ffb77fff9303ff733g12/20f52400f1",
  "28aafbaa08f52008f920f1f12051f13066f7e6c4ff644ff46c0ff6220ff4f2f0f0311ff93500f0300ff1a0",
  "g12/26f32620f02caafaaa22f72388f120f8f8a854f474f2f2b281ff21fff0a0f0f423fff4f0fffffff1fb",
  "f5f0f131f3f1a0g13/2f12cf1f02cf2f222f1f520f8f020f0f020f4f674f2f2e2f0ff215ff575f3f7373ff",
  "7b731f13fffffff99f9bffbf9bdg12/31f17511f13f37f3f755f77d3bf337f9f135ffffff33f3b7d5ff750",
  "fff2123f6272ff4a363f03133f93506f03106f321g18/82f82922fa2302f5218ef8a9f2f4a1f3ff3122f6a",
  "3fffffffff06ff2f622fff4a4f0ff31f1f935f0ffb0f2f120g19/afafff2f222f0f520f8f028fcf8f8fff2",
  "36f2f6a2f0ff244ff4ec02f6220ff4b831f5315fff7520f03002f130g24/a2f3220ff530faf02ff0f02f72",
  "fa3232f2afa2ff222fff2228f4ff2ff4af20f0f731f937ffffff22f122g12/22f12720f42e3ff226e8fdaa",
  "3ef222f0f82a70ff322affa3e4ffe6g108/"]

/-- Packed bitset 1 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask1 : Nat := sunMask% [
  "ff1f0ffffff0ff4f020f0f111f9ff00f1f002f1f0g12/20f1f444f4fd22f2f222f7f208f0f0f0f0f0fff0f",
  "0aafafa80fff0fff0218ff422aff6a2b2f03193f93582f03082f120g12/a2f12582f0f8f7f77783f5208af",
  "02ff2f02fd2f030fff7f782ff224ff2f040f63f5ff6b060f23f51ff37c8fab842f330g12/62f33640f23a6",
  "2f2f24ff730f8f230f0f23050f23062f2b2c0ff304ff4f405f4361ff5b524f03515f93514f03416f134g12",
  "/34f13404f03c26f33605f536fffffff4f03654f03426f3b68cffbc6ff66644f4665ff5ff64f47fffffff4",
  "4f47446f564g12/64f56f44f46cfefeee66f7666ef667f4f4f4dcfcfc66f6e6e6ff664ff46544f4674ff4e",
  "5ecfcfd55ff7544f47546f565g12/6ff56545f46df6f66766f7675cf465f5f575dcfcfd66f6f7c4ff65fff",
  "1f1f9f563fff5f0f8f171fffd77f8f9fffaf170g15/1f4fffbeafbf362faff62fcf565faf362f8f9fffaf3",
  "f2ffffff9fff3193fff39fffb1b3ff3193ff359fff3193ff31g12/b3ff3593ff39b3ff3393ff31fffffff3",
  "ff31d3ff31b3ffbf93ff3ffff575f5f577fff5f1fffffff1f975fff173f3f171g13/1f175f1f17bf3f373f",
  "1f571f9f171f1f171f3f373f3f3fff1ff710ff0200ff4220ff4b0ffffff1ff9350ff03ffff120g12/3ff13",
  "50ff028fff2220ff5f02ff222fff2225ff0302ff2a28fff20ffffff99fdbb1ff5b131f13111ff3511ff311",
  "3f131g12/31f1351ff1f933ff3311f53119f131f1f131f1f13133f3b3f1ff310ffff100ff2f4fffe420ff3",
  "111fff500ff3002ff20g12/30ff2400ff2822ff220fff2008ff2ff0ff2051ff3022ffa280ff200ff02011f",
  "5330ff4b1aff8b911f9358ff8b802f120g12/20f12400ff2822f2220ff52099f9b9f0f02050f0f022f2b28",
  "0ff20aff2f2c4f4f6aff6f2aafbfb91f9f580f0f082f1f0g12/a2f3f6ffffffa2f2f280f5f288f0f0f2f2f",
  "2d0f0f0f2f2f2ffffff0ff0f800f4fa5ff4fc2ff0f911f9fd00f0f822f3fag12/31f1fd01f0fa66f6fe00f",
  "5f808f0f8f0f0f8dcfcfc66fffe80fffa0ff02f00f43fffffff22f23f11f93f00f03f02f13g13/20f12f00",
  "f02f22f22f88fdaf18f02fffffff51f13feeffef80ff2f4fff6c02ff2a0fffa822ff39f3ff3d03ff3a03ff",
  "28g12/22ff2c02ff2833ff3b13ff390aff28f3ff395fff3822ffaf8fff28fff02200f4221fffa220f03311",
  "f937ffffff22ff23g12/31f13700fffaaafaaaffffff88f8faf0f0f250f03222f2af80ff228ff020c5f466",
  "8ff4f0a8f8bffffffff0f030cefdecg12/a0f12480f028a2f22280ff2088f022f0f020d0f03fa2f2a380ff",
  "2f8ff028cdfcee8ff4a8a0f139d5fd7d90f0388ff128g12/b0f12ca2f22aa2f22a88fda888f028f0f02ad0",
  "f038b2f2fa8fff280ff03000f4320fffb020f03111f93500f03002f1f0g12/20f13400f03822f23288fdb8",
  "08f030f0f03050f03022f2b3f0ff310ff12000f5220fffa020f1311ff937fff1303ff333g12/20f12400f1",
  "28aafbaa00f52008f120f1f12051f13066f7e6c4ff644ff4640ff4220ff4f0f0f0311ff93500f0300ff120",
  "g12/22f32600f028aafaaa22f72308f120f8f8a854f474f2f2b281ff21fff020f0f423fff4f0fffffff1f9",
  "f5f0f131f3f120g13/0f124f1f028f2f222f1f520f8f020f0f020f4f474f2f2a2f0ff215ff575f3f7373ff",
  "7b731f13fffffff99f9bffbf9bdg12/31f13511f13f33f3f755f5753bf337f1f135ffffff33f3b7d5ff750",
  "fff2123f6230ff4a123f03113f93502f03102f121g18/02f02922f22302f5218af8a9f2f021f3ff3122f2a",
  "3fffffffff02ff2f622fff4a0f0ff31f1f935f0ff30f2f120g19/afafff2f222f0f520f8f020f8f8f8fff2",
  "32f2f2a2f0ff204ff46400f4220ff4b031f1315ffd7500f03002f130g24/22f3220ff530f8f02ff0f02f72",
  "f23232f2afa2ff222fff2220f4ff2ff4af20f0f331f937ffffff22f122g12/20f12720f02a3ff222a8fdaa",
  "3af222f0f02270ff3222ffa3e4ff66g108/"]

/-- Packed bitset 2 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask2 : Nat := sunMask% [
  "g12/5ff5f7f1f1f57ffbff55f5f7dff1g26/73f3fff3ffff59fbf7f7fff7fffffffbfbffd9g19/7f7f6f6f",
  "5dffff7eef5fff7f5g14/eef5ffd7fdfdf7f7f7efffffcffcfff6fffffefff4fff7f7c6fff6ffffffcdfff",
  "fdfffffe8ffffd9ffffecg22/effffff9fffffaffffcffffff9g11/9ffffeefffffcg10/05f6ff1ff7ff64",
  "f2ff5dfff554f7f49ff3g14/34f7f5fff3fd2ef3f78g14/6f6f4f2f526f3f68ffffefffffff4f6fedff7ff",
  "ecf6ffffffffdcf7f6d7f7g14/ecf7ffd5f7fffefeffe7g11/efefefcfefeffffffe6fff6g115/bfff3fff",
  "ffcfafff1fffffffefffffbg29/bfff2fbfffffffff7fbfff2fefffffefffeg228/4ff6ff0g11/3ff9f5ff",
  "fffffff1g14/3ff9f5fffffffff2f20ffffffffaf2fff2f2ffffff2ff2f68ffffaffffffddffffdff5f7ff",
  "ffffdffffff5fff7b3f9g15/5fdf7fffffff3fff3b5ffffddfdf7fbf3f3f5f1f3b3fbf3f9g10/01fffffff",
  "ff623fff113fff5ffffff9bg16/bffff491fffd67fff68fffff0dfffff3fff4f3fff263fff2g12/13f7f39",
  "ffff5bffef999fbfdffffffd7f7g15/4f3f633fffbffffff1ffffff9fbfbfffffffcf6fff2f2f698fff2ff",
  "ffffccfefeaffefeaafbff99fffdfefffd9ffbg14/aefffeffffffaafbffbbffff8bfefffbfbfbfffbf8fe",
  "fefeg120/40fcffffffff72fffff3f9ffccfdff93g16/26f1ff11f1ff32ffff89ffff1bf8fffffffff1f3f",
  "feeffff80g10/1fffff8ffffc66fffdffffff4ffffe97g16/66fffc33ffff37g17/3fffdfffffca2ffff8f",
  "fffaffffff1ffff75ffff7bffffb5ffff7ffffffbg29/bffffbffffff9g10/3ffffff3g18/5fff6fff6f7f",
  "ef8fffffffffefdf6fffdg15/6f1f6f5f9fbfffbf3f5fffffffafafff3f2f4f0fff6fff7fcg16/9ffcffb0",
  "f3fff5fdffd4f5ff9ff1g14/b6f3ffb3fbfffff6ffddffff99f8fffaf4fff0f0ffb2f2ffdg11/affdffaff",
  "fffeff9fffff9ffeffdffbffbg14/eff9fffff9ffbffaffeffffffff8fffffefffff8ffaffeg14/41fdf21",
  "ffffd20f1f31ffbf7fffdf4g18/25fff4ffffffaafffa89ffff49f9f2f3f1f5fff1f067f7f6c4fff6fffff",
  "ffff6fffff4fff5f4fffff9fff4fffffff3g15/6f3fff3f1fffafbfff3fffff9fbfffffffff4f4fffaf2ff",
  "f1g11/1f5f3fff5fdg11/df5fff5fbf9g17/5fdf1f1fdf3f3f3fffffff9f9fbfbf9f9f5f7f5fffbf3f1fff",
  "3g12/bffffffbf9ffffffffdffdfffbf9g20/9bf1fffffff7dfffffbbfbfffff5f5fffffffbf3ffdg11/73",
  "f7f7fff5f77bf5f173fff7f7fff5f7f3g21/3f9f9f3fbf3d7ffffdff9fbfbfdfdf3fff173f7g15/3fff3ff",
  "f6f6f0fff9fffffffcfffef3f7g21/bfbfffafafaf1fffff9fafffffbfffffffff2f6f6f0fff7ffffff82f",
  "fff0fffff71ffff5g11/93g28/a2ffff0ffffffbg11/2fffff2ffffa2g10/7cffff7fffff77fff7fdg11/7",
  "g16/76fff7ffffff7ffff6fdffff7ffffef6fffefffffe7efff7fcg112/"]

/-- Packed bitset 3 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask3 : Nat := sunMask% [
  "g24/7fffff77fff7g37/3g11/7g17/bg111/eg30/eeg22/eg12/eg35/eg13/eg21/efff6g18/befffffffb",
  "ffaefbg17/ef6fffbffffffffeffffefffffffffefeg23/6g33/eg17/efeg17/eg115/bfff3g19/efffffb",
  "g29/bg21/2g243/eg17/bg26/7g14/eg11/af2fffaf2g12/effffbg35/7f3g29/7fffff7fffffffff7ffff",
  "fffffbfbg19/3g51/efbfffff7g17/bfffeg73/efffffbfffbg17/bg19/afffafffffffefffeg12/bg11/b",
  "g17/aefffeffffffeefffffbffffeg144/2g17/7fbffeefffff7g19/bfffbfbfffffffffbffff7ffafffff",
  "ffffbfbffffffffe6g148/bg29/bg22/bg25/7fff7g23/7g21/bfffffbfffffffff7g13/bfffffbg39/7ff",
  "fff6ffffbg17/befbffbbfbg21/afefffbfbg41/bg29/bfffffbfffffag11/bfffffefffffbg21/3fff3g1",
  "2/7g10/7g18/3g11/bffffffbffff7ffff7f3fbf7fffbfffffffff7g13/eg17/bfffeg23/efbfffbfbfffa",
  "fbfff3fffffffbg21/3g11/bg23/7fffffbg23/bfffff3g15/bg19/3fffbg37/bg107/7g23/bfbfbf7fbg1",
  "1/bfbfbfffffbfffbg19/bfff3g19/efffeg25/bfbfffffafff7fffffffbfffffbg27/3g16/7g12/3g28/e",
  "2g23/bg105/eg126/"]

/-- Packed bitset 4 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask4 : Nat := sunMask% [
  "g123/7f7g51/7f7fffffffffdg13/5g11/7g30/eeg35/ag49/7g14/ddfffddcfffcg19/cfffdffffff7ef7",
  "f7g15/efefffefdffffffdffffefffffffdf7fefff7g20/dg30/efeffeg12/efefffeg15/6g115/bffffff",
  "fffdg13/eg35/bfff6fbg15/eg243/7g14/bffbg31/7fffffffff2f6g15/efeg25/dfffffff7ffffffffdg",
  "30/dfff7fffffffbfff3fdg19/1fbfffffff9g21/effffff9ffffdg29/cffffff6ffff6bg16/efffff3g29",
  "/dffffffdffffdffffffdg18/eg16/dg29/dffffeg223/8g22/ecg23/eg10/7afffff9fffffffag20/c9g1",
  "83/bg47/7g23/7g23/7fffffffffbf3fffffffffbfbfffffffff1fffffffffdg29/dfdffdcg23/eg13/7ff",
  "ddfffffff8fffefcfffff4g86/eg42/bfdfafffffdffffffdg10/cg23/cffffffeefffacfffffcffdfafff",
  "dfdfff9fbffffffcffffeg288/dffffffffbg20/dg20/5fffffffffbg41/bfbf3dfffffdffbfbfffdfdfbf",
  "ff5g19/bfff3fff7f7g13/cg35/afefafbfffffffbg92/eeg23/ag10/bbg75/eg11/efffffeg126/"]

/-- Packed bitset 5 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask5 : Nat := sunMask% [
  "g125/7ffffffdffff7g27/dffdffdfffffff7eg22/5fffff7effffeg31/eg35/ag29/eg19/effdg11/ddff",
  "f5d4fff4g19/efffffffffdfffff7dg14/ef6fffff5fffff6dffffefffffffffefedg17/dffff6g33/eg32",
  "/effffeg115/bfffffffffdg13/eg35/bfffeg11/7fbfff6fffffffefffeg231/eff0g11/3ff9f5g24/3ff",
  "9f5fffffffffafe0ffffffffbf3fffaf2g11/7fffffafffffffdffffdffdf7ffffffdg11/b3g17/dfff7ff",
  "fffff7fff3fdg19/9f3g19/7fffffffff6fffffff7fff5g29/ef7fffdf7fff6g17/cfffffff7g17/bfffb9",
  "g11/99fbfdg25/cfbfefbfffbffffff9ffffffffbfbg13/bfbff98g227/4g17/7fffffcfffff7g16/eeg10",
  "/76g10/7g18/eg22/bffffeg12/7ffffed7g16/6ffffcf3ffffbg18/3fffdfffffdf2ffff8ffffag12/dg2",
  "3/bg29/bffffbg17/bg25/5fff7g23/7g21/bf7fff9fffffbf3fffffffffbfbfffbfffff9fffffffffdg19",
  "/efffffffff5fdg26/befbfff3fbfffffeffddfffffff9fffafcfffffdfff2fag128/dg11/dffbg44/dfff",
  "ffdffbfffbfbfffffbffffffffdg233/bg24/bg33/7dffffffffbg17/bffdg12/3fff7fffdg45/bf9f9f3f",
  "bf3dfffffdff9fbfbfdfdfbfff5f3g17/3fff3fffff7g13/cfffeg25/bfbfffafffafdfffffffbg17/ef6g",
  "13/2ffff0g24/3g28/a2ffff0g18/bfffffeffffa2g11/dg63/efdg29/dg112/"]

/-- Packed bitset 6 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask6 : Nat := sunMask% [
  "g23/7g49/bfffffffbg49/7g103/bg10/eg23/eg59/ag24/efffeg19/efff7ffffffaeg19/efefffefffff",
  "fffaffffeg11/eg23/6g33/eg17/efeg17/6g127/bfff3fffffffeg41/bg15/efeg238/6g47/7ffff7ffff",
  "fffffeg19/eg12/ag64/7g33/bfbfffffffbg10/2g11/3ffffbbg34/effffff6g11/ag10/efbfffag67/eg",
  "51/eg19/bfbg45/efffffbfffffffeg153/bg10/eeg41/bg17/bfbffffffffebg130/bffffbg42/bg52/6f",
  "ffffffffbfffffffffefff6g23/7fffffffffbg21/efag33/bfbfffffffffeg23/eg13/effffffffbffeff",
  "fefefffefeg20/eg14/bg32/eg14/ag11/bfffffeg31/afffffffbg15/eg23/efffffffag13/bfafffffff",
  "ffbg13/eg27/bg39/bfbfffbg29/bg190/bffbg45/bg49/bg11/bfbfffffffbg27/3g19/efffeg31/bg13/",
  "ag32/bg59/aeg23/eg99/efffffefffffeg120/"]

/-- Packed bitset 7 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask7 : Nat := sunMask% [
  "g123/7f7g16/75fffffdg21/5fdfff7f7fffff5g17/5fff7f7ffff77fff7fffbffbffff6g24/7g20/7ff7f",
  "e3feffffff3ffbfabffffffff7f63ff7ffbfebffff5ff5f55ffff7g12/ddfdfdf5f674ffff74g21/47c7ff",
  "7f77dff77g13/7f675f7fff6g10/7ff5ff6ffff7g21/7ff7g28/eefffffeffffeg15/7f6fff7ff6g116/bf",
  "feffff5f5fffffffffdfffffdffffff74g25/bf3e6fbff67fffdg11/dfffff7feg438/9ffff16bffffffff",
  "eeffffffddfffdddfffccfff65g22/7defffee3fff75g16/73ffffeg13/57ff7ffff5fdffffffdffdffdff",
  "dfc57g23/7ff7cffffff7fff7ffffdg11/4fdf7f6fedffffeg108/7ffdffa5fffbfff6feg13/5f4fe67fff",
  "eg19/5f0fa67f6fe6ffffff9fffafffffffffcfff7ffffa5fffa1fff3f2g30/7ff7g25/67f3affbffaffff",
  "eg20/8bffef7fff7f2fff2fffffeeg18/77ff7g20/3ffae77ffbbg25/3ffafefff6afff173g63/bbbfffff",
  "ffdfffbfffffff7f37fffffffd5fff79ff1ffe7ffeg22/67eg25/5f06afff3fbefffeffffabafffffffff0",
  "3ffff6ebfdffeg25/ddfdffd5f4feeffffeg19/3f2faeff3ffcdfffff9f8fffffffff7f4fff3f2faeffffa",
  "ffffbbabffffffffbeffffffbfffbg12/eg19/bffbafbffbfebffffebffbg20/bfffbdffdfdcfffefffffb",
  "cg15/dfdg30/ebfbeacfffbdg15/9bbffffffcfffeeg220/75ffff7ffff7b7g13/dfdg27/9f93ffffffffd",
  "ff7ffbfbbg14/bfbbffdff7f5fff3f6fff27fff4ag10/9bdffff7g28/8f9fffaa34fff37dffabbg10/35ff",
  "ffbg14/3fff3fff6f4fffffffffbfffffffff7fffcg19/bfafff3fafafbfff7fbfeg17/6f6g118/7feg30/",
  "7ff76g22/7efffffeeg10/eg17/7f5fff7g108/"]

/-- Packed bitset 8 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask8 : Nat := sunMask% [
  "g123/7f7g45/dfdg33/7f7fffff7fffffffbg95/bg10/dg17/ddfdfdfdfefcg27/7fdffffff7dg19/efdff",
  "fff6g13/dg215/bfffffffffdg55/bg27/eg444/eg10/eg11/ddfffffcg35/3g22/3g18/dffffffffdfdff",
  "ffffdffdffffffffdg35/7ffffffffdg17/7ffdffffeg114/adfffbfff6feg15/6feeg24/df9fbffffffeg",
  "10/bfffffffffcg20/eg66/bg28/cbg195/bg85/df1fbg15/bfbfffffffff1fffffffbfdg37/6ffeg24/bf",
  "7ffffffffeg20/6fffbf6ffeg11/ag65/eg52/cg15/dfdg57/9fbg11/eg231/7f7g15/dg27/df9ffffffff",
  "fdfffffffbg15/bfbfffdg10/effff7fff5g47/9fbffffffcfffffdffbfbg11/7g23/7fff7f5g43/bfbfff",
  "ffffffbg25/7f6g120/eg65/eg28/7g114/"]

/-- Packed bitset 9 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask9 : Nat := sunMask% [
  "g143/dfffffdg21/dg158/dg17/ddfdfdfdfefdfffffcg21/cfcfffffffdg19/efdfffffeg13/dffeg88/e",
  "g123/bffeg30/cg31/bffeg24/eg454/eg12/dfffffdg36/bg22/bg27/dfdffffffdffdffdffdfddg28/cg",
  "15/dg11/cfdffffffdffffeg114/bdg53/df9g29/dffffffffbg78/bffag37/bfffbffffffeg43/bffbg32",
  "/bfffffffffag83/bg87/9fbg15/bbbfffffffff9bg37/ddfdffddfcg27/bfaffffffffddfffffff9g11/c",
  "fffbfag14/bbg16/bfffbg32/bg11/bffffffffbg20/bg10/dfffefffffbeg15/dfdg40/bg16/9fbffffff",
  "dffffeg232/bg14/dfdg39/dfffffffbg15/bfbg133/dfffffffffbg13/cg21/bg37/eg155/eg23/eg150/"]

/-- Packed bitset 10 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask10 : Nat := sunMask% [
  "g117/dfefff7f6g11/7fffff4fffff4g15/5fffffdg29/df4fff7f7fffff67ff7fff2feff7ff6g15/effff",
  "eg23/77g19/bfffffffff7f6fffbfefff3ffff5ff7f5fff4ff5ff5f5ffffff5dfdf5fffffffefff4g12/76",
  "f7f6fff5fdffffff5dg17/7f4f4fffff6ffffff7ff7f7f5f4f65ff5g14/dcfffcd7fff5g19/5f5fdffffff",
  "7g18/efffcf6f6f6e6fff6g115/9fffffffffdg11/7fcfffffffff4g59/effffffdffff7fffff3fffff7ff",
  "ffff9g11/dffff5g17/5fffff9g29/dg17/5f5fff7fffff1fffffff1fff5fffffff7fff7g13/dfff5fdg11",
  "/dg17/7fff3fffffffbfff9fff7f1fff6g14/3ff9f5g24/7ffdf57ff1ffffffff2ffffffffbfbg11/1fff2",
  "f2fffff8fffffff9fffbdff5fbffffffdg11/d7g17/5f7f7g13/dg17/7f1fbf3fbf3fbfff3bffff1g11/6f",
  "fffff7ffff5fffff4fffff5g17/efffffdffffff3g22/0g12/dffffdfbfffb8ffef9ffffff99fbfdffffff",
  "dffffdg12/ecfffcd9fff9ffffff9fffffdffbfbfffffffefefffbfbff88fffcg108/3ffbfbf4f6fa7ff6f",
  "eg12/7ffffef6fffeg13/dfdfffdf9fbffffff3g10/bfffffffefcfff6fffeb4ffff7ff7fff2g16/13f9ff",
  "fefffff6g16/66f5g15/bg34/7g10/baffffag18/d7fffdg12/66fffc53fff9ffffff5fffffdg16/cf2fff",
  "fcffff8fff3f3ffffff5ffff7ffffff7ffff7g11/7g12/7ff7f77g17/dff9fbg18/dffff39ff3fbf5g49/7",
  "ffdff1fbg12/dffbfbfffffff7f1fffffffb9dfffffff7g21/5fdffd4g23/6f7fff3f3ffffffffcdffffff",
  "f9fffffffff6f4fff2f2ffefffff3ffffffbffff6g11/3g11/e6g16/66ffff7bg10/ebg23/afffff2ffffd",
  "ffffdfefdfeeffffafffffffffbfffffffcg18/effffcg12/cfffffdff9fbfffffffbf9fafffffecefffcg",
  "219/7f5f3f7f7fffff7g13/dg23/7f7g15/dfffffffbg15/3f3f7f5fff5fffffff3f7f77ff5fbffffff77f",
  "df57g29/dbf9f9ffffffdfffffdffbfbfffffff3fff5f3g17/6f7f6fff7f7fffffff9f9fffcfffdfffff4g",
  "19/bfbfffffffff9fffffff9g17/7f6f6fff67ffffff6g22/76ffffe6g34/2g24/2ffffa2g11/cg28/e6ff",
  "feg12/66fff7g12/eg24/efff7fcfffeg108/"]

/-- Packed bitset 11 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask11 : Nat := sunMask% [
  "g123/7g41/5fffffdg35/7fffffffefffffff6ffff7g90/7g13/6ff5ff7fdffffff5dfff5fffffffeg16/7",
  "6f7f6fff7fdg35/6g13/5f6fedff7g14/ddfffcg25/5f7fdg31/7f6f6fffffeg115/bg117/7ffffff9g34/",
  "5fffff9g159/6g14/bff9fdg24/7ffdf5g21/bfbg15/3f3fffffag125/6g11/5fffffcg23/efffffdg49/b",
  "g16/ddfbfdg25/cfffeddfffdg15/bg15/bfbffd8g119/cf6ff7ff6g21/6g17/dfdfffdfdg33/effffbcg1",
  "1/6g17/7g11/6g16/eeg63/baffffeg18/dg17/66fffc77fffbg31/2ffffdffffag12/5ffff7ffffff7fff",
  "f7g24/7ff7f77g17/dffdg33/5g49/7fffff9g17/bfbg17/bfdg29/5fdg27/6fffff7f3g17/9g15/2f2g15",
  "/bffff6g23/e6g16/66ffff7g54/effffeg14/bg26/eg23/dff9g20/deg227/3f7g71/bg15/7f3f7f7g127",
  "/7f7g13/dfffdg27/bg35/7f6g13/6g29/6g59/effffb2g11/dg29/7g16/77fff7g41/7fdg112/"]

/-- Packed bitset 12 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask12 : Nat := sunMask% [
  "g123/7f7g17/dfffffdg21/dg31/7fff7f7g13/bffff7ff6g20/eg44/bg11/6fffbfffffbg16/7ff7f7fff",
  "fffddfdfdg11/4g21/5fdffffff7dg19/ef5fffff6g13/5g23/dfffff7g59/7f6fff7g119/bg33/4g59/eg",
  "17/3fffff7ffffff9g70/dg144/bffdfdg30/7ff1g17/bg13/dfff3fffffffeg137/dfffffdg29/dffffff",
  "3g22/3g36/ddfffdffffffdg23/ddfffdffffffdg20/effffffffddg119/5ffff7ff6g21/7g23/df9g29/c",
  "fff7ffffb5g29/bf9g91/baffffag43/3fffbg31/3fffffffffag78/dg23/dg68/1fbg15/bfbfffffffff1",
  "fffffffffdg29/dfdg33/3f3g17/9g11/cfffbfbg20/eg11/bg47/eg47/eg14/bg44/eg20/9ffffffffdg2",
  "28/3fffffffff7g13/dg41/dfffffffbg15/bfbg131/7f7fffffffffbg13/eg21/bg35/7f6g42/eg65/bbg",
  "40/e7fffeg30/eg143/"]

/-- Packed bitset 13 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask13 : Nat := sunMask% [
  "g125/eg45/dg35/7fffffffe7ff7fffbffff7ff7g65/bg21/7g112/7ffff7f5f4f75ffdg14/ddfffcg61/7",
  "f6f6g145/dg81/7g11/7g95/dfdg95/bfffffff7fdfff6g17/dg35/1g17/bg17/7fffffffcg143/dg29/dg",
  "42/dffffdffffffeg11/d9fbfdg30/ddfffdg15/bg15/bfbffd8g112/3ffbfff5feff7ff6g45/dfdg39/cf",
  "fff7ff7g20/57g82/7g11/affffag42/57fff9g12/dg18/3fffffffffag12/7g11/7ffff7g30/7g50/3g59",
  "/9g17/bfbg19/dg29/dfdg33/7f3g17/9g15/3f3ffffffff3ffffffbffff7g47/7g47/dffffffeffffeg14",
  "/bg74/deg223/7f5f3f7fffffff7g63/bg15/3f3f7g129/7f7fffffffff9fffdfffdg27/bg17/dg17/7f6f",
  "6g328/"]

/-- Packed bitset 14 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask14 : Nat := sunMask% [
  "g123/7f7g17/5g27/dg31/5fff7f7fffff7fffffffeffff7g18/eg28/77g29/7g11/bg13/4ff7ff7ffffff",
  "ffddfdfdfffffffeg25/5fdffffff7dg17/7fef5fffff6g13/5f6fffff7g21/7g53/eg11/7g119/bg23/eg",
  "69/eg231/6g14/bffdfdg51/bg17/2f6fffffeg125/eg11/dfffffcg36/3g22/3g24/dg11/dffffdffffff",
  "dg23/dffffdg25/efeffffffffdffffeg115/5f6fa7ff6feg17/ef6g23/df9fbffffff7g10/bfffffffefc",
  "fff6g41/efffffeg35/bg46/affffeg19/7g23/3g35/2ffffeffffag17/7g97/7g55/9fbg15/bfbfffffff",
  "ff1fffffffb9dg29/dfdffd4g29/3f3g17/9g11/cfff2f2ffeg17/eg11/bg47/eg44/dfeeffffeffffffff",
  "fbfffffffcg36/cg20/9fbfffffecffffeg223/bf7fffffff7g55/dfffffffbg15/bfbfffdg119/7fff7ff",
  "f7f7g13/eg31/bg35/7f6g103/affffabg11/eg29/6g34/eg24/efffffdg112/"]

/-- Packed bitset 15 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask15 : Nat := sunMask% [
  "g116/54882fe0caff4f882ff0882f5f8fff45dcafecc8ffffffff44c83f5199ef408affffff2f589faf4f8",
  "93f51ff6fe4cc2f5fc8a8da98f055b428e2f4faf09074ff90204f90ffffff2460d0244490afc8d8ffffff6",
  "04092ffffff315094ffffff3b51f9ffffff6677fefffffff0469f2062d8fe46d460ff90644fd4f0439024f",
  "2d02046902c62dff75391624292ffffffafdf98af42907b53f12f6290e9daf8f44e80f544e02460f0fc40c",
  "824f0a8246f81ffffff3579d124ff80ffffff355191f662a2g12/a44880ffffff2660842652e86f4ff4f55",
  "ff4656ff4fd4ff465fff4674ff4776ff665efff6f4ff47ffff67fdff5654ff6ffffff755ff4f74fff7f5ff",
  "5676ff46dfffcf9ff95f9f591fcf8f8f8f0f8fcf4cffcff8ffff191fcf1caf8f4a0fff2f2fdf195f8f49af",
  "ffffffdf0d0faf2a2fff9f9faf082f9f3df7f5fd5fbf5b37f77d5fb51913ff1d93f7f9f3b71913ff3d93bf",
  "5917f55d57f51917b51d3ffffff3b5191bb51913b51f13b7193fb53dbaccaaef8ccacb9f9fffaeaaefffff",
  "fa9efacbae9bfefe8eea9fcaebdf9fdbffbbfe9cfafffffffa9d8bcaaebaefbd9fdaae8acaafaeea24a80f",
  "2448f2262c0fb5191aaf888aaeffc7241b026e0c8ffffff2f48c03751f1g13/372b2a260803bd9f5a2f280",
  "62f2c8f15bf1f9dd99f575f5f95191b1f1d1b37fb3b15191ff71d1f37fb3bd51d5fffffff15193ffffffb1",
  "5199b151bfbb51f1b37191fffffff6fec0f4c480f461c0fdd1d1f4f080ff4f80fc4190f468c2f667a2fd40",
  "c2ff5191f440a2fffffff550dffcccf8ff51fff6f080ffffffa8ce9cf8cc98a8efdff8c898a8f898b8ff98",
  "b8c998ade9d8f8cf9afcc9fabfd999e8c89afffffff9d899a8c89abbd9f9bae898ffffff205f80ffffff20",
  "7fc0f85f8064ffc4385f84bfff993dffd16f5f80g12/605f92ffffff217f90a05fa0bfdff933ff91ffffff",
  "326aa3f044813060c1f84a8g13/3061913460c13f4681bcc8f97575d57444c7g12/bac8897f55f5baef89b",
  "8ffc9654ec4f54fd46566ccfd57dd75f7d5edcfcc7767f665f7cfedcfccffceec7557d56546cfffffff755",
  "6d4f557f57f57f56776c4ffffff224a9fff76b22260d0fa449f2ff0d2224ff0374198aef8d82244902f40d",
  "037f191eec89affffff235090b241903f51f122f4902252f8315b91f24d903461d0fcc99820f5f0206f903",
  "141f02ff9d2204f906cc1d0355195604192ffffff21d190a04190bfd9f92ff1922053d8f1df93f55fd7f17",
  "9d3ff5993f1f1b3f37fb3f555d7ff77f3f155b7fd51d3ff799fff5193ffffffff53d3f373b3fb59f3f7f19",
  "3f153dfa04e8af5c4fcfff0c8f8c188f1f088326faaf041f82660e82046882e62fe35f199e0f49afffffff",
  "dd998a04088bbf9fb2260886456cc226fb2ff46f02262d0fac29022f290225f9032439026f2f6764ff66e4",
  "2df7f539f724292ffffff23d290a246d03b73f12262912f52d9204a8ff044cf2060cffc44cf2ff28f204f8",
  "ff551ff2460cf28448f2d4fcf3f5fff64408fffffffa9d9ffb1519fbfd9ff62648f205fcg109/315b91f37",
  "7b3b9fdf9ff51f1ffffff315f99315191bdf9f93155913f51d13d5191715193ffffff35519fffffff7f55f",
  "533f191b153d9305b90f2f7b2a8fbd8f8539821f398ffffff3057902473f02057ff2c53d0bffbfb645ff6f",
  "fffff3373b3b17391ffffff32f3d0655fdf717b91f155b17171f1ff5191ffffff715f9171559177f3f3715",
  "591ffffff7551b1f15193fffffff9d999f9f9997b5ff1737f9f7f5fd97fffccf0f7803ff3f3f9f38030f38",
  "f20ff8030f792aff3c022f7802df3c035f393e8fb8affffff31f3bfb8fb8fbffbfd2af39020f3e8204a8ff",
  "04cc1fffffff848f120f8a5204f9ff049912d69c1654cc52d49f335599160cfa7ffffffa15891af4c813f5",
  "bf36e6fc5307ac9fffffff155d13171d3f95191ffffff31fff13151913571d133f7b73f73f3ffffff7f55d",
  "7ffffff31f3f1b1519dffffff3371d131f3d9edcefcfcccfca8e8f8f8c8ffffffffa8cff9bfc9f8ace8ffa",
  "eccf8acdcf8ffffffeaf8faffffffa9d8f8a8c8fcfbd9f9aaeafaa8def8"]

/-- Packed bitset 16 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask16 : Nat := sunMask% [
  "g116/44882f60c8ff4f882ff0882f4f8f7f45dcafe8c8ffffffff40c83f51996f408affffff2f509faf4f8",
  "83f51ff6f64cc2f5fc8a8ca98f044902060f0f8f09020ff90204f90ffffff2460d0204490afc8d8ffffff6",
  "04092ffffff215090ffffff3b51f1ffffff6676fefffffff0469f2062d0fc46d420ff90644fd4f0439024f",
  "2d02046902c42dff55391604292ffffffafdf98af42903b53f12f6290a8dad8f44a80f444802460f0fc408",
  "024f080244f80ffffff3571d124ff80ffffff355191f662a2g12/a44080ffffff2660802452c86f4ff4f54",
  "ff4656ff4fd4ff465fff4654ff4776ff6656fff6f4ff46ffff67f5ff5654ff6ffffff655ff4e54fff7f5ff",
  "5676ff465fffcf9ff91f9f591f8f8f8f8f0f0fcf4cff8ff8ffff191fcf0c0f8f480fef2f2fdf191f8f082f",
  "ffffff9f090faf2a2fbf9f9faf080f9f3df7f5fd5fbf5917f75d5fb51913bf1913b5f9f3b51913f71d13bf",
  "5917f55d53f51917b5193ffffff3b5191bb51913b51f13b7191fb53d9a8caacf8ccacb9f9fffaeaaefffff",
  "fa8cfacb8c9bcafe8eca8fcacbdf9fdbffbbfe8cfafffffffa9d8bcaaeaaebbd9fdaae8acaafaee224a80f",
  "2448f2260c0fb5191aaf888aacff83241902660c0ffffff2e40c03751f1g13/372b2a240803b51f122f080",
  "22f2c8b15bf1f9dd99f575f5f95191b1f191b37fb3b15191bf71d1b37fb3bd51d1fffffff15193ffffffb1",
  "5191b1519fbb51f1b37191fffffff4fa80f44480f460c0fd5191f4f080ff4f80f44190f460c0f666a2fc40",
  "c0ff5191f44082fffffff5509ffcc8f8ff51fff6f080ffffffa8ca98f8cc98a8efdff8c898a8f898a8ff98",
  "b8c998ace8d8f8cf98fcc8d8bdd999e8c89afffffff9d898a8c898bbd9f9aae898ffffff205f80ffffff20",
  "7fc0f85f8064ffc4205f80bfdf9935ffd12f5f80g12/605f82ffffff215f90a05f80bbdff9337f91ffffff",
  "326aa3f044813060c1f8408g13/3041913460c13f4481bcc8f97555d57444c7g12/b8c8897f55f5baef89b",
  "8ffc9654ec4f54fc46566c4fd57d575f7d5edcfcc7767f665f6cfedceccedcecc7557d56546cfffffff655",
  "6d4f557f57f57f56766c4ffffff224a9fff66b22260d0fa409f2ff090224ff0324190aef8d82244902e40d",
  "037f191eac89affffff235090a240903f51f122f0902252f8315b91f045902061d0f8c99820f1f0204f903",
  "041f02ff1d0204f902c41d0355191604192ffffff215190a04190bfd9f92ff1902053d8f15f93f55fd7f17",
  "1d3ff5193f1f193f37fb3f555d7f773f3f15593fd51d3ff519fff5193ffffffff5193f373b3fb51f3f3719",
  "3f153df204a88f444fcfff0c8f84088f0f088226faaf041f82460c82044882e62fa35f19960f08afffffff",
  "9d898a04088bbf9f92260886456cc226fb2ff46f02262d0fa429022f290224f9032439026f2f2664fd42e4",
  "2df37539f624292ffffff235290a242903b53f12262902f52d8204a8ff0448f2060cffc44cf2ff08f204f8",
  "ff151ff2460cf20448f2c4fcf3f5fff60408fffffffa9d8ffb1519fbfd9ff22608f205fcg109/315b91f37",
  "7b3b9f9f9f951f1ffffff315f91315191bdf9f93155913d51d1355191715193ffffff31519fffffff7f55f",
  "533f1913153d9205b90f2f7b2a8fbd8f8539020f390ffffff3053902473d02057ff2c53d0bffbfb6457d6f",
  "fffff3373b3a05390ffffff2273906457df715b91f155917171f1ff5191ffffff715f917151917773f3715",
  "591ffffff755191715193fffffff9d999f9d9997b5ff1737f9f7f5fd96fffc4f0f7803ff3f3f8f38020f38",
  "f20ff8030f3902ff3c020f7802cf3c035f391e8fb8affffff31f39fa0f38fbffbf922f38020f3c8204a8ff",
  "04c81fffffff848f120f881204f8ff049912468c1644cc52c48f1355991604f83ffffff215891af48813b5",
  "9f1666fc5205ac9fffffff155913171d1f95191ffffff31fff13151913571d133f7b33f73f3ffffff7f55d",
  "7ffffff3151f1b15191ffffff33719131f3d9eccefcfcccfca8e8f8f8c8ffffffffa8cff8bfc9f8ace8ffa",
  "8ccf8acc8f8ffffffe8f8faffffffa9d8f8a8c8f8bbd9f9aaeafaa8daf8"]

/-- Packed bitset 17 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask17 : Nat := sunMask% [
  "g116/ddfeg17/eff5ffffffdffffedfcg14/ddffffeffeffffffff5fffff4g17/7ffefdffdfffdffeg10/d",
  "ef6fff6f44ffcffffffffefdcf66ffeffcfdcfffffffeeffeg10/d5g19/77ffeffffffffcfdg12/ef6fff6",
  "f44ffcf7ffd7fffff4fccfdcfe6fffffdfdfffcfdeg11/dg14/7ff6ffdffeffffccffffeeg10/cffffeeff",
  "fffcdg10/d7ffffeg10/ddffffefeg16/eg10/df5fffffeg32/5g17/dg11/dg17/dfffff7g11/7g18/ddg1",
  "2/efefeeffeffcffffddffffffffefefdg13/efedeg10/d5fffeeg10/df6g115/cffeg17/eefffffffdffe",
  "effffffffeeeffdfeeefdfdfdfffffffdg17/eefefffffffffedecfeffeeffffd4ffeeg22/effff7fff7ff",
  "efdcg17/dg14/7ff7g17/4f7ffdffffff5ffdfdg11/dg21/7fd5ff7ffffdffddg10/dg41/d5fffdg29/ddf",
  "fffffff77fffff7fdffffdddfdg31/dfdfffffffcg23/efefeffffdcffffdffffdddfcefdeffdffeffdfdd",
  "g16/ddffceg11/dfffffffff5ffd5g16/dff7fff7ffffddffffdfffffd7ffdfddg13/ddfdfffffffff7fd5",
  "g17/7g11/7ffddg27/7ffffff7df5fffffffdddfdfdfdfdffdg17/dg14/dg14/effeg10/dff7fff7fdcfec",
  "f7g11/dcffeffcfecffdfdg15/5fdff75g11/7fe6g10/dg17/dffffeffff6ffffffddffffcdfffeeffff4f",
  "ffffffdfffcedfffffffff5fdfffdg12/dffff7ffffdffddfffddg11/dffeffffffffddfffdfffffdfffcf",
  "fddffeddffdffddfcffdg11/ddfeg20/dfffffffffdg30/dffff7fffff7fffff5ffffffdg16/5g18/dffff",
  "fffffdffdg44/dffddfffffffffdddg35/dfdffdff7fff7g19/7fffff7fffff7fff7fffff7f77fffff7g28",
  "/77g11/7ff7ff7ffffdg20/dfffffffff7fdg11/dffd7fdfff7fdffffffffdffdg27/7fffff7fdg110/dff",
  "dg29/ddfffffffffdfdfddfddffffffffddddg43/efff4g23/efffffff7fff7ff7ff6f65ffffe7fdcfffff",
  "ffedffeffffffff7fffff7g14/4f75fdg38/7fff7fffff7f55fdffffffffdddfdfddfdg33/7fdfffffceff",
  "ffceg10/dg14/7fff7fffffff6ffccfffffffdffdffeffceg29/4f6ffeef7ffffffccdg16/ef7ffdffffff",
  "ddffffdf5fdceddfffffffdddfdfccg14/5fffeg28/dfdg35/dg23/dg12/7ffdg11/7ff7f5ffdg109/"]

/-- Packed bitset 18 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask18 : Nat := sunMask% [
  "g137/eg14/eg35/7fffff6g17/7ffeffffdg20/7fff7f7g14/ddffffffffdfddg43/77g35/dg16/dg54/dg",
  "25/efffffefffffeg12/7g92/7g29/dg23/7g11/7g18/ddg12/eg10/cffffddg10/efdg33/eeg10/df6g11",
  "8/eg29/eeffffffffefeffdffeffdfffdg26/efeg23/d6g31/7fff7ffeffcg53/4f7fffffffffdffffdg11",
  "/dg21/7fddff7ffffdfffdg52/d5fffdg40/7fffff7fdfffffdg36/dg53/dfcefffffdfffffdffdg20/ceg",
  "133/7g38/7ff5g13/dfdfdg35/dg28/dffffff7fdffedg23/dg160/ddfffddg28/dfffffffffdffdfffffd",
  "g88/dg16/dffffffdg96/dg10/dddg37/dfffffffff7g41/7ffffffff7g29/7g11/7ff7g28/dfffffffff7",
  "fdg15/7fffff7fdg39/7fffff7g115/dg42/dfdffddffffffffddddg86/7ffffeffffff7g23/7fffff7g16",
  "/75g53/7g53/7fffffffcfffffdg11/dg26/effedfffffffdffdg36/5f7g14/dg18/7g10/dffffff5fdffd",
  "dfffffffddg131/dg11/7ff7fdg112/"]

/-- Packed bitset 19 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask19 : Nat := sunMask% [
  "g117/7efffffeeffffecfffffdff5feffff7fcg14/47efff5g23/4feg10/7ffff5ffefffffff3fffffff7f",
  "ffffffff7ffbfffffbg45/77bg20/77g114/ef6f5f4e7fff4f4ffffeffffffffdffedg25/5f5fdg19/75g1",
  "0/777f6fffffeg118/b7fffffcfffffefdfffffdffefffffb5fffffffdffedg31/affag21/5ff5g11/7g14",
  "/7g20/dff7ff5ff5ff9g20/5g11/7ff3ff5fffffdffffdfffffffdg21/bg11/dfdfffdfffdg43/bffffffd",
  "eb0fff4ag16/dbg27/dff5f7d5fbg16/bbg13/7f7f3f6fff8fffffffdfdfffff5fffffff7fdfffffbffbbf",
  "9f7g15/df7f7g20/77bbfb57bffffffffb77f3g11/1f7ffb3fffff2fffff5f7ffffff4fb8fffff5g14/cff",
  "effdffdg14/7fffffcg10/7fff2ffffffffdefffafeg13/ef9fffdfffffff8fffcfffffffccffffcdffeff",
  "dffdg17/dfacefffffffffbg120/7ebff4f4efffffefffffeg14/4f5g10/deeffffffffdfdg21/aceaffff",
  "fffffeffffcfffffffefff7g17/7g11/7f7g17/eeg22/7fff7f7fffffffff7f7g12/bffff7bffff6g16/6f",
  "fffffdbfffffffffccffff46fffff5bg15/55ffffcfbg10/7ffff7fffffdff7fffff7fffff7g11/7ff7fff",
  "fffff7ffffffffdffffff7f7fff7g22/5g26/3f5fff7fffdfbfffffffdffbfff7fbbfffdf7fffffffdddff",
  "ff57f7ff7dbg15/5ffbff77bg12/3fddffffffeg12/effffffff5fdfffffffff6f7fffffffffcfeeffefff",
  "ff7f7g17/dfffag11/3fffff5ffffff7fbg26/bffbff3g18/7fffffffbg17/bff37g23/5efffefeefffffe",
  "g15/4fag14/eccefff4feg21/ddfffbdfbffffffff767fff65g223/b1f3f7fffffffbfffffdg13/3fff7g1",
  "5/7f7g21/7bbf3ffbffffffff3f7f3f5g11/3f7b3fff5f1fffff5g13/7f7b5ffffffffddg10/ddf9g14/dd",
  "f9fbffbffffffff3g15/cfffffffff7f3fffffffdfffffffff8fff7f6fffffffeg11/5fffbg15/7fffeg13",
  "/7f2f6fffeff5ffff4g15/7f9g11/1ffbffffffffdcg29/5fbbff4g11/eff7f2fffbfffffffdg15/7g32/7",
  "ff7g25/75g11/7ff7fdg112/"]

/-- Packed bitset 20 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask20 : Nat := sunMask% [
  "g194/6g17/7ffefffffff3g17/7g54/7g22/77g120/cg25/dg25/7fdfdg19/77g11/7ff7fffffeg119/7g1",
  "1/eg61/ag185/dfffdg43/bfffffffff0fffeg49/df7fffbg17/bg17/7f7fffbfffffffdg23/bfffbg19/d",
  "g27/bg29/5f7fff7g20/effcg20/effefffffdg14/7fffffeg14/6g43/cg21/efffffdg17/dfeeeg213/bg",
  "47/7g31/eg27/7g61/dg17/efffffdg17/dg139/3g29/bfffdg16/7fffff7dg16/7ffbg17/7fdg29/7g11/",
  "eg65/5g35/bg24/7g28/37g53/7g23/7g41/7fffff7g224/5f3g15/dg13/bg47/bg15/7f7g11/7fff3g11/",
  "5g39/dfdg47/cg55/dfffbg35/6f6fffeg131/7g61/77g11/7ff7fdg112/"]

/-- Packed bitset 21 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask21 : Nat := sunMask% [
  "g125/eg38/e7g41/7fffffffefffffff3fffffff7g87/7g115/ef7f5f5f7fff5fdg13/dfffdg25/dfdfdg3",
  "1/7f7f6g145/dg81/5g11/7g41/5g55/dfffffffdg39/dfffdg43/bfffffffff9fff5g17/dg31/dfff5g19",
  "/bg15/7fffffff9fffffffdfffffff5g39/df7f7g21/7g19/7g11/5g11/6g14/effcg20/effefffffdg49/",
  "bg57/dg31/bg125/df5g51/dfdg39/cg29/7g55/7g41/eg41/efffffdg17/dg37/7fffff7g11/7g33/7g10",
  "1/7fffffdg19/bg19/dg29/5fdg69/3fffff5g144/eg23/eg24/dg16/effffeg225/1f3f7fffffffbg39/7",
  "g23/7fbg13/3f7f7g129/7f7fffffffdfffffffffdg45/7g17/7f6f6g119/dg51/7g156/"]

/-- Packed bitset 22 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask22 : Nat := sunMask% [
  "g117/7fffffffeg39/7g41/7ffff7ffefffffff3g20/bfffffbg46/7bg20/77g118/5f5fffff6feg13/dff",
  "eg26/dfdg34/7g148/dffeg14/dg215/dfffffdg47/bffffffffbbfff7bg45/dffff7d7fbg16/bg16/7fff",
  "7fffbfffffffdfdfffff7g39/df7g23/7g16/77g15/7ffbg21/efbg75/dg46/ddg11/dg155/7ffffdf5g51",
  "/dfdg34/eg34/7g32/eg40/7g12/bfffffbg21/eg23/5fffffffbg39/7fffffdg47/dg12/7g79/bg27/dg1",
  "9/bg19/dfffffffeg21/7g23/dg53/5ffffff7fbg26/bffbg21/7fffffffbg17/bg41/eg15/cfag21/dfeg",
  "22/dg16/efffffdg223/bff3f7fffffffbg63/7bbg15/7g131/7fbg43/7fffbg15/7g17/7fff6g168/7g15",
  "9/"]

/-- Packed bitset 23 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask23 : Nat := sunMask% [
  "g147/7g16/e7g28/eg12/7fffffffefffffff3g95/7g119/5f4f7fff5f5g13/dfffdg25/5f5fdg19/7g11/",
  "7f7f6fffffeg125/dg67/ag145/dg21/bg17/dfffdg43/bfffffffff1fff4g17/dg31/5fff5fbg17/bg15/",
  "7f7fffffafffffffdfffffff5g21/bg17/df7f7g21/7fbg29/1f7fffffffff6fffffff7ffffffeffcg20/e",
  "ffefffffdg20/eg10/7fff2g13/bg17/9fffdfffffffag17/cfffefffffdg20/eg10/bg125/ef6g27/ef7g",
  "45/aeeg10/effffeg11/7g17/7g11/7g47/7g31/7fffff6g23/dg17/7fffff5g17/5g17/7g121/3g51/7f7",
  "fffdg19/bg17/bfdg29/5fdfffffffff6f7g15/efffff7f7g17/dfffeg11/3fffff5g41/3g47/3g29/eg24",
  "/eg48/dfffbg12/effffeg225/5f3f7g71/7fffbg11/7f7f7f7g11/3f7f7fff5f7g45/df9g17/bfbg11/3g",
  "25/7f7g17/dfff7g41/7g17/7f6f6g11/6g17/9g11/3g48/eg16/2g11/dg77/7g15/7fdg112/"]

/-- Packed bitset 24 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask24 : Nat := sunMask% [
  "g119/bffeffafffffffff7fefffffffff7g25/bg14/7fffff6g17/7ffefffffffbffbffff7fffffffff7ff",
  "b7f3ffbbg16/bbg27/7bg20/77g113/7g10/676feffffeg11/eg50/67g11/7ff7g68/dg17/dfffffeg11/e",
  "g22/efffefffffefffffffdffeffffff7fffffffcffe7g31/effeg129/dfbg29/aeffffbffffffff9feaff",
  "dg29/bffbg14/afffeff7ebaffdfbg12/7ffffaefffffffbf7b3g14/7eefffdffbg14/7fbg16/7f7f3fffb",
  "ff5ffbfdddg13/7fffff7fb7fbbffffb3fffffffb7ff3fdg24/7fbfff5fbfffffffff7ff7fffffffffefef",
  "dfdbffe6g24/dg17/eeeffffbg15/75fffceeg13/6ffffffffdefffffffffeeg34/cefffffdffeffdg22/c",
  "ceg130/7g19/eg28/7effffffffdfdg21/beeefffffffffeg24/6fffffffff7f7f7fdg25/eeg26/5f7g11/",
  "7g120/bfffffbg23/bg29/bg23/bg24/bg19/7fffff77ffbfff5f7fffffffd5ffffd5ffffffdg16/5ffff7",
  "f7g13/7f55ffffffefffffdfffff6effffffff7ffeffffffffbf7fffffffff8f6effff7fffffdg39/5ffff",
  "ff7g10/777fffffffff7f7fffbfffffff7g10/7fffff7g28/377g10/77g21/676eg11/aff15fag14/b77bf",
  "ff5feg26/9dfbfffffffff7fffff5g221/5ffffbg33/7fffffffbfffffd7g23/7fbff1ffbg12/7f55g13/b",
  "bff77g23/dfbffffffff57f3g34/bg15/5g10/dfffffff7fbfffff7g17/bfffffffefff3fffffffdfffbg1",
  "5/7g17/7f7f6ffffff7fbg18/7f7g14/bbfffffffddfffff5ffffdffbbg16/bfff7g16/9g12/dg14/7g29/",
  "7ff7g28/55g16/dg112/"]

/-- Packed bitset 25 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask25 : Nat := sunMask% [
  "g119/bg17/eg56/6g17/7ffeg25/7fff7f7g71/77g133/eg11/eg135/dg17/dg50/efffffffdffeg14/cg3",
  "5/effeg161/eeg13/9ffeffdg47/afffeff7efeg35/7g38/7g20/7f7ffffff7g31/bg14/bfffbfdg55/efe",
  "fffdbg53/bg15/7ffffceeg13/6fffffffffeg45/ceg11/dg23/ceg189/dfdg69/7fff7fdg53/5g277/dg1",
  "6/dffffffdg40/dg12/dg39/bg13/dg39/dg60/7g29/7g11/7g37/bfff7fbg14/bffbfff7g28/dg12/7fff",
  "ff7g221/7g46/bfffffd7g23/7fbff5g17/55g13/bbg92/5g44/bfffffffefffbfffffffdg39/7f6g197/5",
  "5g16/dg112/"]

/-- Packed bitset 26 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask26 : Nat := sunMask% [
  "g135/7feg56/6g17/7ffefffffffbg20/bff3ffbg17/bg29/bg20/77g113/7g12/6feffffeg11/eg50/67g",
  "11/7g140/efffffffdffeg14/dg35/effeg129/dg46/9feeffdg29/bg17/afffefffebaffffbg17/aeg27/",
  "eeffffffbg16/bg20/7fffbfffffffdfdg22/7g22/dg24/7fffff7g11/7g12/efffffdbg46/eeg22/7ffff",
  "eeg22/deg45/ceg34/eeeg130/7g19/eg29/eg10/dg22/eeefffffffffeg34/7f7g30/eg26/7f7g268/7ff",
  "bg14/dfffff5ffffffdg16/dffff7f7g15/ddg18/6effffffff7ffeg20/9g53/5ffffff7g10/7g17/bg24/",
  "7g28/37g36/7g12/bfff5fbg14/bffbfff5g28/bffbfffffffff7fffff5g226/bg74/bff3ffbg14/5g14/b",
  "bfff7g34/dg37/bg36/bg31/efffbfffffffdfffbg37/6g168/7g29/7g16/dg112/"]

/-- Packed bitset 27 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask27 : Nat := sunMask% [
  "g119/bg17/eg56/6g17/7ffeg25/7fffff7g71/77g113/7g31/eg50/e7g11/7g148/dffeg14/cg35/effeg",
  "161/eeg13/9ffeffdg47/afffefffefeg95/7f7ffffff7g26/7ff7g17/7ff7fdg42/7ff7fffffffffeffff",
  "fdbg53/bg16/dfffeeeg23/eg45/ceg35/ceg191/dg69/7g59/7g287/dfffffddffffffdg16/dg22/ddg12",
  "/dg18/eg20/9g53/dg54/7fffff7g29/7g11/7g37/bff77fbg14/b7fbfff7g41/7fffff7g337/bbg38/7ff",
  "3g50/5g52/efff3fffffffdg39/7f6g215/dg112/"]

/-- Packed bitset 28 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask28 : Nat := sunMask% [
  "g119/bg17/eg35/bg14/7fffff6g17/7ffeg25/7ffb7f3fffbg16/bbg28/bg20/77g113/7g19/eg11/eg51",
  "/7g11/7ff7g137/efffffffdffeffffff7fffffffdg35/effeg161/eeg13/9feeffdg47/afffefffefeg95",
  "/7f7g33/7fb7fbbg13/bfffbfdg55/efffffdbg53/bg15/7dffffeeg23/eg45/cefffffdffeffdg22/eceg",
  "189/dfdg69/7g32/eg26/7g277/dg16/5ffffffdg16/5g23/dffffffeg24/eg20/8feeg10/dg39/dffffff",
  "7g22/7fffffbg24/7g28/77g49/bfff5fbg14/bffbfff5g41/7fffff5g260/7g40/bff7g17/5g14/bbg38/",
  "dg53/7g52/efffbfffffffdfffbg35/7f6g197/75g16/dg112/"]

/-- Packed bitset 29 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask29 : Nat := sunMask% [
  "g117/dfeg11/93ffdf82f7fffffedffeffffcffffffff6dffbffdf9ef6ffaffffff6f7dffafefffff7dff6",
  "feffeaf7ffebffffafffff6fffffffafff074fff0306ff0ffffff746ff4ffffffbffffcffffff76fff2fff",
  "fffff7ff4fffffffbfff9fffffff67ffefffffff1eeg11/ef464fff4646ff4f0efff6ffff4ffffff3c6fff",
  "ff7ffd6b6ef7g14/eff6ff7ff52f6ef4ebfefefffffefffcfefffffffffcfcfffcfd7f7ff5ffffff7f7ff5",
  "g14/7dfffffeg14/effcfcffffff7f7df5ef7efeg115/bfff3fffffffafff8fefffffeg35/afffag11/0fa",
  "fff2fffff9fffff2g115/dg17/bg10/bg23/bdfdfdbffffff9g15/dbbfffffbfdfdffffffbbffffaafff0f",
  "2ecg27/2fdffffeffcffffff3f7dfdb77df9g14/7ef2fffffffbfdffeffef4e2fefafffffffdg17/7fff7b",
  "b7ff3f5fdffff7ff7ffffffbd7g14/3fffffffffdfbfffffffbfdfbg17/5f5eef6g11/3f5fef0fffffffdf",
  "ffffdeffeffffffff6ffeff7ffdf56ef6ffffffff7fffffeef8fffffffffef0ffffffag23/acfefcffffff",
  "fcefffedeffcffffffffeffefffff9g17/9afeffbffffffffeeg116/7ffffffbfffbg25/7ffff777ffffff",
  "fffbffffff7ffff777g15/bbfffbffffffbffffbffffff7dfffcf5fffeg11/d77fffffdeffef7ffff75g15",
  "/cf57ffdfdefffffffff7f7efcf7ffffff7ffffffffeffffff2efffffffffbfffffffefcffeffeff22fffa",
  "b7fdffeefffcffffff6ffffcf7fdf9eefefbffffffeffcf8bbfdf9fffdf92ffcffaffefafffffbfffdfeff",
  "fffffffdfaeffdfebffffbbfefffeffffefffffffffdffbffdffefeffaffffffeffdfaaffffaffffffafff",
  "ffeffffefffff3f5fff7fffffffffdf7f7fffff7fff3f5fdffff7ff7fffffffd7dffff7dfffffffbffffff",
  "ff7ffbfffff3ff7dfffffff7f5ffffb8g23/5fcff32fffff0fdff76g10/beffffbffdg27/bfdff3ffffff4",
  "fefffaffffffeefffffffffafffff6fefff27ffff3effff6g11/e6fffff7ffff26eg11/efff2eefffb7fff",
  "ffeeffff7eff39fffff1g11/dffff3fffffff7fffffffff75g10/3d7fffbffffffdg16/bbg10/7f7fffb57",
  "g111/39fffff3fff7g11/5ffffff317ff9fffdfffdfffdffffff7f7fffbd7dfd737ff3ffffff7f7g11/7ff",
  "53ffdf1b17ffbfffff4g13/afffcaffffcffffffb2ffffe6fff5g18/e6fff6g12/bbfff5g11/4e7g11/3ff",
  "f3fffffffffdf1ffffff73fff3f7ffff77fff7g13/77df9f37ff3fffffffffdf9fbfdf9fb7ff17f7fffff7",
  "ffbfffffcf1fff3fffffff9fff0fffffff8fff8f0g27/bf8fffag29/0f0fffe6cfffff0fefffffffff8fef",
  "12ffef5ff7ffff0efff6d6ff5g12/bdfff9e0eff7fffffffffef1ffeef5ff7ff3g19/5fdf7g11/7g19/57f",
  "f7g18/7f7ff7ffffff7ffffff7fdffffffff7f7df7fdg112/"]

/-- Packed bitset 30 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask30 : Nat := sunMask% [
  "g131/dg15/dg17/dfffffdg43/eg19/ag11/eg35/eg153/efffcfeg23/dg27/dfffffeg19/dg11/7fffffe",
  "g115/bfff7fffffffag11/eg35/bfffeg11/7fbfffeg234/affff0fffcg27/7fdg14/3ffdfdf7fdfbg17/3",
  "g17/7f6fffafffffffdg29/7fdg15/dg15/3g11/bg29/5f5g15/3f5fff5g29/efffffdf7fff6g17/8g11/2",
  "g31/dfffdfffffffeg21/eg156/7g36/7g23/7ffff77g17/bg29/5g16/77fffffdfffff7g40/7ffffff7g2",
  "2/2g29/7ffffffffdg14/6g41/affeffbg10/bg17/bfffdg29/dg13/bfffffffffdfffffffbg23/3f5fff7",
  "g45/dfffffdfffffffbg11/bfffffbg11/7fdg29/5fdfffffffff2fdg14/beg40/bffffffdg23/bg11/6ff",
  "fff3g17/eg11/2feg15/3feg11/effffffff3ffffffdg11/dffff3g29/3g30/bg17/5g225/5g31/3g29/7f",
  "ff7g13/bfffdg11/7f7g11/3fff7g11/1g13/7g25/df9f3fffbfffffffffdfbfbfffdg25/7fff3g19/cfff",
  "cg29/bfefffag29/2f6fffe6ffffff2g11/8fff33g12/2g28/e2fff7g11/bg31/dg15/7g42/7ffff7fffff",
  "f7ffffff7g15/7fdg112/"]

/-- Packed bitset 31 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask31 : Nat := sunMask% [
  "g117/dfeg11/bfffffbfffffffffdg23/dfbffeffaffffffff7fffffeg17/7ffeg25/7fff3feeffbg31/ef",
  "ffbffffffff7g22/77g116/efffcfeg23/dg27/dfffffeg19/dffffffff7ff7fffffeg119/bg11/affffff",
  "feg35/bfffag11/bfffffeg181/dfdfdfffffffbg35/bfffffffff4fffcg46/7dfdfffdfdg14/7g20/7f6g",
  "11/dg21/7fbfffbg19/dg15/bg11/bg29/5fdfefeg11/3g13/dg18/effefffffdffeefeffffffff7fffffe",
  "efcg11/6g43/dg21/efffffdg17/dffeg166/7g77/dg17/7fffffdfffff7g21/dg23/df7g61/dg23/dffff",
  "feg43/bfffdg13/bg11/bg27/dfffffffbg11/bg63/dg16/7dfffffdg16/7g52/7g11/1g17/efffffffdg3",
  "9/5g35/77ffff7g18/7g10/bg17/7g18/7g35/7g23/7g41/7fffff7g224/4g31/3g29/efffeg17/dg11/6f",
  "7g15/bg11/3g13/7g25/df9fffffbg17/dg14/7ffbfffffcfdfffbg25/5g27/bfefffag29/6f6fffefffff",
  "ffcg15/3ffffffff7ffff9g29/aeg14/bffeg44/7g61/7g12/7ff7fdg112/"]

/-- Packed bitset 32 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask32 : Nat := sunMask% [
  "ffffff62f322fff2a637f33322ff2f26f22f33f33f33ff3322f6aa66f676eefeeefffffff2faa26ffef622",
  "fa2222f2faffffff22f332g15/3b7f7f3f3f2f23bfff333fbfbbff3ff33fffffff6f66ffafafaf3f33ff2f",
  "2affefef6f2f22ff2f22afffffff2f332fffffffbffaafbffbfbffffbabffebabffaaffffffbfffbbffffa",
  "afffffffbffbbbbffbffbffaafffffeabffaaabffaag10/baffffffaaff62fbf3bffff77faaff2bfaf222b",
  "bf33fbbff33bef22aeef666ffffffbbf33ffaf2f2eefef6aaf222aff263ffffffaafbb2fffffffff76efff",
  "7ffbff33faff22bbff222bff33fbffff3aff22affffffeffaaffff23ffff2a2effef7affaaebffbbbfffff",
  "faff3b2ffffffaafffafafff637fff322fffbffffff37ffff33fff322fffe66fff6affffaf2fffff2fff27",
  "efff622fff222fff2ffffff2afff2ffffff33ff73f2f7f637f7f32ff66b2af66233f77f33ff73ffffff66f",
  "666aafeea22f7fff2f6e2ffffff2ff6e222f662ffffff22f773g330/33f333f3f3bg13/bbf333f3fb3f37f",
  "f3bffffff77f777bbfbfb33f33ff3f3f3fffff73bf33333f333ffffff3bf3b3ffffff22ff2af2ffaf3fff3",
  "b2fff2b33ff3b77ff7fb3ff3b2fff2a76ff6eaaffaa66ff6ffaffaa6efffe62ff2e22ff2affffff62ff3af",
  "fffff22ffa2f3ffb73ffff3ffffffaaffaa77ffff33ffb322ffaa66ffefaaffaa2bffaff2ffe2eefffea2f",
  "fa6g12/32fff2ffffff22fb7af2f2fe37fb7b22f26b2ff26bbbfbfff7ff7b62f2ea66f66feafafa22f36ff",
  "2f2ea6efeffffffff2afa6bg126/effbeafffbeebffbfbfffaebaffafabfffffbffffbaffaebffffffaffa",
  "eafffffffffafaeffefeeffaeebffbfbffffffaffbffffffff22ffb2f2ffa637ff3722ff2b2bff2233ff3f",
  "33ff3322ff2e77ff77aaffae33ff3ff6ffe67fffff32ff2f6fff66ffffff22ffb2ffffff3ff373f2f2af37",
  "f33362f23bf2f23f33f33f33ff3332f22eg12/22f22ff6f6e6ffffff22f62266f666g19/7f776f2f2b6f7f",
  "b3ff2f23bf2fa32fbfbbff3ff73f2f23ef6f676fafabaf2fa3ff2ffb3fefef6f2f332f2f232fffffff2f33",
  "2ffffff3ff333ffffff37f33333f33f33fb3333f33f33ff33f3f33f77f777bbfbbb7ff77ff3f3b37ffff73",
  "3f37333f333ffffff33f333ffffffaffbfafffaaebffbfbaffaabaffaaafffbbfbfffbbaffaaaeffeefaff",
  "aaaaffaaffffbaafffffeaffeaaaffaaaffffffeg12/3f322f3faaebffbbf66f66f22f6a63ff73f33ff332",
  "2ffaa66ff66ffffffaafaaff2f2b26efef622f22222f222ffffff22f332ffffff22f326f2f2a637f33322f",
  "22b32f2223ff3bf33ff3366f66e66f666aafaaaaafaaff2f2a26efef626f62622f222ffffff32f73ffffff",
  "faaf722f6f6e6b7f733ffffffa2ff22f3f7bff3ff33baf62ae6f666aafefaa2f62ff2f6b2effefeaff6f2a",
  "2f626ffffffa2f7b2g13/bf3f7fff3f7fbf77bbbfb73fbffffbffffbbff37bfffff7fbfbfbbffb7ffbf3f3",
  "fffffffff777g15/377g13/2f2e637f77322f36bffffff37f37f3fff732ff26afffffffafaeaf6f26ff6f2",
  "f26efef6aaf26222f262ffffff22f372ffffff63f372f2f3e6g12/effaea73f37f73ff7362ff6a66f666ea",
  "faeaeffaeff6f2e26efefe62faf263f262ffffff6ff772ffffff33f3bbf2f2ae37f33b26f22bffffffb3f3",
  "3f33ff3b32f22afff76eeefeee22f22ffff2aeffffff32f22a32f22afffffff6ff7effffff2ff3a3fff6ef",
  "fff3b36ff2afffffff3ff3bf3fffbb3ff2ae6ff6f6ffffff2ff2affff2f26ffeffaffaaa2ff2a2ffffff2f",
  "f3bffffffff6f722f6f6a63ff733ffffff26f62237f73f3fff3326f62a66fe66aefeaafef62ff6f6e67efe",
  "f6ffffff26f622ffffff66f732"]

/-- Packed bitset 33 in the quad geo3r03pos x certificate. -/
noncomputable def certificateQuadGeo3R03PosXMask33 : Nat := sunMask% [
  "ffffff62f322fff2a637f33322ff2f26f22f33f33f33ff3322f6aa66f676eefeeefffffff2faa26ffef622",
  "fa2222f2faffffff22f332g15/3b7f7f3f3f2f23bfff333fbfbbff3ff33fffffff6f66ffafafaf3f33ff2f",
  "2affefef6f2f22ff2f22afffffff2f332fffffffbffaafbffbfbffffbabffebabffaaffffffbfffbbffffa",
  "afffffffbffbbbbffbffbffaafffffeabffaaabffaag10/baffffffaaff62fbf3bffff77faaff2bfaf222b",
  "bf33fbbff33bef22aeef666ffffffbbf33ffaf2f2eefef6aaf222aff263ffffffaafbb2fffffffff76efff",
  "7ffbff33faff22bbff222bff33fbffff3aff22affffffeffaaffff23ffff2a2effef7affaaebffbbbfffff",
  "faff3b2ffffffaafffaf2fff637fff322fffbffffff37ffff33fff322fffe66fff6affffaf2fffff2fff27",
  "efff622fff222fff2ffffff22fff2ffffff33ff73f2f7f637f7f32ff66b22f66233f77f33ff73ffffff66f",
  "666aafeea22f7fff2f6e2ffffff2ff6e222f662ffffff22f773g330/33f333f3f3bg13/33f333f3f33f37f",
  "f3bffffff77f777bbfbfb33f33ff3f3f3fffff733f33333f333ffffff33f3b3ffffff22ff2af2ffaf3fff3",
  "b2fff2b33ff3b77ff7f33ff3b2fff2a76ff6eaaffaa66ff6ffaffaa6efffe62ff2e22ff2affffff62ff3af",
  "fffff22ffa2f3ffb73ffff3ffffffaaffaa77ffff33ffb322ffaa66ffefaaffaa23ffaff2ffe2eefffe22f",
  "fa6g12/32fff2ffffff22f37af2f2fe37f37b22f26b2ff26bbbfbfff7ff7b62f2ea66f66feafafa22f36ff",
  "2f2ea6efeffffffff22fa6bg126/effbeafffbeebffbfbfffaebaffafabfffffbffffbaffaebffffffaffa",
  "eafffffffffafaeffefeeffaeebffbfbffffffaffbffffffff22ffb2f2ffa637ff3722ff2b23ff2233ff3f",
  "33ff3322ff2e77ff77aaffae33ff3ff6ffe67fffff32ff2f6fff66ffffff22ffb2ffffff3ff373f2f2af37",
  "f33362f23bf2f23f33f33f33ff3332f22eg12/22f22ff6f6e6ffffff22f62266f666g19/7f776f2f2b6f7f",
  "33ff2f23bf2f232fbfbbff3ff73f2f23ef6f676fafabaf2fa3ff2ffb3fefef6f2f332f2f232fffffff2f33",
  "2ffffff3ff333ffffff37f33333f33f33f33333f33f33ff33f3f33f77f777bbfbbb7ff77ff3f3b37ffff73",
  "3f37333f333ffffff33f333ffffffaffbfafffaaebffbfbaffaabaffaaafffbbfbfffbbaffaaaeffeefaff",
  "aaaaffaaffffbaafffffeaffeaaaffaaaffffffeg12/3f322f3f2aebffbbf66f66f22f6a63ff73f33ff332",
  "2ffaa66ff66ffffffaafaaff2f2b26efef622f22222f222ffffff22f332ffffff22f326f2f2a637f33322f",
  "22b32f2223ff3bf33ff3366f66e66f666aafaaaaafaaff2f2a26efef626f62622f222ffffff32f73ffffff",
  "fa2f722f6f6e6b7f733ffffffa2ff22f3f7bff3ff33b2f62ae6f666aafefaa2f62ff2f6b2effefeaff6f2a",
  "2f626ffffffa2f7b2g13/bf3f7fff3f7fbf77bbbf373fbffffbffffbbff37bfff7f7fbfbfbbffb7ffbf3f3",
  "fffffffff777g15/377g13/2f2e637f77322f36bffffff37f37f3fff732ff26afffffffafaeaf6f26ff6f2",
  "f26efef622f26222f262ffffff22f372ffffff63f372f2f3e6g12/effaea73f37f73ff7362ff6a66f666ea",
  "faeaeffaeff6f2e26efefe62faf263f262ffffff6ff772ffffff33f3bbf2f2ae37f33b26f22bffffff33f3",
  "3f33ff3b32f22afff76eeefeee22f22ffff2aeffffff32f22a32f22afffffff6ff7effffff2ff3a3fff6ef",
  "fff3b36ff2afffffff3ff3bf3fffbb3ff2ae6ff6f6ffffff2ff2affff2f26ffeffaffaaa2ff2a2ffffff2f",
  "f3bffffffff6f722f6f6a637f733ffffff26f62237f73f3fff3326f62a66f666aefeaaf6f62ff6f6e67efe",
  "f6ffffff26f622ffffff66f732"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3240/"])
private noncomputable def m2 : Nat := certificateQuadGeo3R03PosXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo3R03PosXMask1
private noncomputable def m3 : Nat := certificateQuadGeo3R03PosXMask2
private noncomputable def m4 : Nat := certificateQuadGeo3R03PosXMask3
private noncomputable def m5 : Nat := certificateQuadGeo3R03PosXMask4
private noncomputable def m6 : Nat := certificateQuadGeo3R03PosXMask5
private noncomputable def m7 : Nat := certificateQuadGeo3R03PosXMask6
private noncomputable def m8 : Nat := certificateQuadGeo3R03PosXMask7
private noncomputable def m9 : Nat := certificateQuadGeo3R03PosXMask8
private noncomputable def m10 : Nat := (sunMask% ["g3240/"])
private noncomputable def m11 : Nat := certificateQuadGeo3R03PosXMask9
private noncomputable def m12 : Nat := (sunMask% ["g3240/"])
private noncomputable def m13 : Nat := certificateQuadGeo3R03PosXMask10
private noncomputable def m14 : Nat := certificateQuadGeo3R03PosXMask11
private noncomputable def m15 : Nat := certificateQuadGeo3R03PosXMask12
private noncomputable def m16 : Nat := certificateQuadGeo3R03PosXMask13
private noncomputable def m17 : Nat := certificateQuadGeo3R03PosXMask14
private noncomputable def m18 : Nat := (sunMask% ["g3240/"])
private noncomputable def m19 : Nat := certificateQuadGeo3R03PosXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo3R03PosXMask16
private noncomputable def m20 : Nat := certificateQuadGeo3R03PosXMask17
private noncomputable def m21 : Nat := (sunMask% ["g3240/"])
private noncomputable def m22 : Nat := (sunMask% ["g3240/"])
private noncomputable def m23 : Nat := certificateQuadGeo3R03PosXMask18
private noncomputable def m24 : Nat := (sunMask% ["g3240/"])
private noncomputable def m25 : Nat := certificateQuadGeo3R03PosXMask19
private noncomputable def m26 : Nat := certificateQuadGeo3R03PosXMask20
private noncomputable def m27 : Nat := certificateQuadGeo3R03PosXMask21
private noncomputable def m28 : Nat := certificateQuadGeo3R03PosXMask22
private noncomputable def m29 : Nat := certificateQuadGeo3R03PosXMask23
private noncomputable def m30 : Nat := certificateQuadGeo3R03PosXMask24
private noncomputable def m31 : Nat := certificateQuadGeo3R03PosXMask25
private noncomputable def m32 : Nat := certificateQuadGeo3R03PosXMask26
private noncomputable def m33 : Nat := certificateQuadGeo3R03PosXMask27
private noncomputable def m34 : Nat := certificateQuadGeo3R03PosXMask28
private noncomputable def m35 : Nat := certificateQuadGeo3R03PosXMask29
private noncomputable def m36 : Nat := (sunMask% ["g3240/"])
private noncomputable def m37 : Nat := certificateQuadGeo3R03PosXMask30
private noncomputable def m38 : Nat := certificateQuadGeo3R03PosXMask31
private noncomputable def m39 : Nat := (sunMask% ["g3240/"])
private noncomputable def m40 : Nat := certificateQuadGeo3R03PosXMask32
private noncomputable def m40c0 : Nat := certificateQuadGeo3R03PosXMask33
private noncomputable def m41 : Nat := (sunMask% ["g3240/"])
private noncomputable def m42 : Nat := (sunMask% ["g3240/"])
private noncomputable def m43 : Nat := (sunMask% ["g3240/"])
private noncomputable def m44 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [8094]
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 30 m1 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [51544, 47075, 28303, 8135, 69926, 141153, 58985, 59008, 76741, 198007, 8264, 277650, 224044,
    28418, 224055, 75899, 203206, 145178, 228193, 31791, 49905, 75842, 95146, 51947, 36457, 32331,
    70332, 35651, 20655, 102351, 82889, 136220, 36438, 157491, 52104, 218173, 36365, 104440,
    150823, 288621, 8820, 248208, 8753, 184436, 207937, 142822, 602, 95894, 196960, 656, 108760,
    173661, 224104, 258817, 27559, 28731, 82460, 52493, 27664, 93403, 71077, 9620, 119778, 70780,
    28654, 76904, 194216, 21211, 9010, 230703, 136588, 145514, 39763, 21083, 75977, 102635, 48457,
    26354, 123863, 168734, 154350, 27488, 70645, 198693, 52427, 141227, 92734, 70833, 862, 60398,
    59811, 50021, 92708, 145662, 85423, 9718, 100432, 204651, 82998, 241854, 21059, 75079, 196905,
    116208, 168064, 70741, 206337, 52507, 96258, 10276, 138500, 157745, 229512, 265520, 11798,
    271725, 100758, 217270, 49603, 263766, 11833, 100554, 10223, 29625, 208170, 116277, 269265,
    171893, 53676, 184163, 30242, 168463, 22221, 72497, 157725, 259310, 204980, 21796, 110582,
    22302, 93587, 26487, 11030, 94483, 129836, 74941, 10431, 30052, 204173, 61374, 23054, 257575,
    246349, 94549, 173964, 116471, 3552, 144206, 23104, 45852, 154945, 71441, 53083, 119795,
    10175, 181961, 224550, 230269, 121519, 217304, 136772, 280469, 136323, 94589, 213553, 219653,
    54773, 229361, 101818, 122475, 93747, 217960, 208203, 194430, 175671, 77634, 13520, 175801,
    155322, 14006, 260497, 224939, 41470, 72292, 248403, 147312, 108655, 158486, 41818, 61842,
    156504, 77169, 280381, 283529, 182003, 165734, 192785, 257677, 92840, 22998, 222733, 77213,
    61908, 61279, 54300, 189287, 203439, 135862, 222213, 11714, 26535, 11102, 92577, 155206,
    77979, 163492, 136662, 71297, 206758, 61051, 258771, 54508, 169538, 84975, 152096, 271277,
    61547, 241001, 10147, 91570, 119039, 185742, 119140, 230744, 11319, 218114, 13780, 189235,
    62158, 228962, 96439, 169361, 184523, 158276, 112295, 279509, 102978, 40244, 111602, 87326,
    199287, 194330, 13983, 246294, 63966, 224950, 49072, 249949, 22826, 96735, 156484, 139054,
    211953, 41025, 145908, 11563, 74980, 12778, 108065, 14022, 169196, 30624, 14047, 269087,
    249791, 242119, 95309, 13009, 53221, 52979, 72599, 11114, 131233, 130773, 228335, 261093,
    137794, 122442, 11275, 110974, 130422, 142264, 86334, 11387, 303753, 72715, 86439, 169596,
    211253, 116598, 206105, 97148, 83656, 97179, 35718, 252707, 94243, 199871, 158295, 86541,
    13879, 13262, 184020, 103275, 212550, 13267, 12235, 55106, 86957, 4936, 36164, 147101, 103432,
    41483, 41012, 124549, 122192, 269366, 12799, 4438, 4454, 86773, 287540, 54152, 12963, 86195,
    163413, 208489, 97123, 102097, 32087, 37517, 230499, 191272, 263437, 83192, 265595, 223628,
    146584, 30685, 271537, 143674, 273787, 296916, 268775, 256657, 97800, 242280, 257044, 137372,
    108084, 191533, 305266, 105642, 291526, 200089, 75618, 304515, 235130, 14265, 303820, 225285,
    105851, 103636, 238022, 185541, 30918, 125269, 78321, 246444, 102221, 241459, 166260, 298692,
    235195, 225482, 238097, 305282, 169842, 223180, 259421, 169866, 98616, 276425, 246538, 299083,
    159767, 305299, 233008, 164380, 305325, 42525, 203718, 137554, 301322, 154440, 200654, 298923,
    170006, 164429, 292994, 170052, 305335, 206854, 125417, 305358, 290411, 176555, 174217, 46602,
    186598, 148449, 148466, 106535, 164482, 56139, 305373, 212193, 24217, 221924, 66139, 15415,
    282664, 250355, 305386, 246673, 297052, 66318, 66334, 228532]
private theorem eq2c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [305405, 170364, 66374, 305411, 180670, 186750, 198211, 242783, 75669, 262096, 125942, 113112,
    84413, 15748, 305435, 282696, 203802, 254716, 207050, 113169, 249598, 302880, 284410, 305450,
    286736, 226302, 192137, 113279, 192163, 194979, 238381, 297793, 277560, 305471, 43652, 285560,
    113425, 279754, 67077, 92090, 140451, 245272, 276942, 155723, 277814, 226368, 133775, 113492,
    226398, 6990, 160869, 136018, 277840, 305481, 67352, 7144, 164752, 155834, 260857, 284457,
    305491, 305511, 296301, 215331, 195370, 305520, 188684, 197369, 305540, 271645, 226641,
    130353, 305563, 81593, 304458, 270028, 195392, 255098, 191124, 76485, 161227, 300516, 182851,
    305581, 170972, 170978, 140663, 126704, 284488, 134104, 233831, 299979, 7191, 305589, 305607,
    121067, 7322, 305630, 82705, 233901, 279816, 229968, 231129, 57358, 241657, 161548, 258313,
    184751, 73936, 128671, 184880, 47840, 118428, 277137, 222969, 255149, 195597, 255156, 305637,
    305648, 281099, 295426, 305675, 89801, 283971, 284781, 270277, 217837, 305694, 260633, 24584,
    57787, 51529, 263545, 190266, 253688, 305709, 305715, 68268, 305731, 149659, 272058, 293626,
    255470, 270386, 153521, 280152, 277264, 191139, 296831, 68330, 247414, 295969, 237276, 76530,
    57820, 90212, 305746, 288055, 266042, 130287, 68492, 286947, 156025, 216751, 141112, 17851,
    294720, 142503, 68537, 121261, 270546, 130317, 171197, 74122, 278835, 305772, 188847, 98995,
    117909, 294794, 227289, 297404, 103769, 305784, 183099, 255799, 305798, 115139, 305823,
    106745, 300139, 229049, 202456, 298280, 227366, 188060, 58443, 297649, 18398, 305828, 188076,
    101940, 305851, 304174, 262918, 305860, 305877, 18565, 293807, 196025, 178167, 175133, 262932,
    165294, 264925, 185300, 287320, 305903, 162455, 258608, 156124, 157397, 243681, 297824,
    223894, 213432, 270828, 90696, 18778, 248506, 291367, 181439, 210694, 192493, 247690, 305910,
    234513, 162624, 275587, 31598, 90844, 298324, 197891, 305933, 294454, 221470, 227824, 178608,
    153790, 76626, 190422, 227861, 270899, 184825, 255957, 234750, 108524, 293876, 127955, 304228,
    251801, 188912, 285020, 128035, 298870, 115681, 25160, 82732, 251830, 189702, 305948, 269008,
    247921, 271054, 45676]
private theorem eq2c450 : m2c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [20084, 207113, 115853, 20207, 69, 213935, 70019, 74690, 27269, 115815, 185614, 102642, 59054,
    217492, 25514, 744, 28448, 184932, 142199, 115920, 27334, 51773, 102573, 509, 69982, 79183,
    32447, 32680, 20372, 20540, 59261, 123740, 482, 70078, 45742, 48391, 9052, 92306, 185658,
    207923, 166094, 196912, 115977, 288304, 79263, 1287, 95269, 27508, 94453, 59997, 85601, 60066,
    49968, 59698, 204622, 282535, 21171, 173711, 52278, 21101, 71665, 108891, 198624, 31797,
    116340, 228308, 253526, 100383, 102590, 9251, 60435, 10041, 91369, 107480, 60163, 168745,
    60261, 47315, 208101, 107501, 59730, 110134, 60229, 39627, 27479, 74815, 213351, 33239, 28879,
    110153, 236546, 2261, 216348, 85972, 214319, 276542, 102899, 145528, 74826, 217206, 52610,
    76955, 84925, 279294, 300545, 10876, 10097, 145757, 281587, 120463, 182026, 213673, 76257,
    3541, 231005, 181728, 48826, 46086, 116182, 104668, 54799, 108939, 83601, 53972, 167247,
    97272, 219685, 185815, 4954, 108967, 54071, 249430, 72251, 72984, 146455, 12582, 23647, 61779,
    253395, 179200, 83906, 155064, 9519, 145363, 1486, 180387, 208027, 72564, 83500, 3331, 22381,
    74770, 124612, 11179, 61105, 54542, 53596, 208261, 154071, 171913, 82003, 23276, 129917,
    22500, 62072, 11344, 36959, 185159, 124666, 179101, 224743, 248827, 119911, 236072, 211275,
    40735, 87305, 35352, 175388, 12540, 34366, 26955, 139035, 86067, 228434, 237003, 62806,
    130016, 104916, 169660, 257282, 41094, 63556, 41535, 190779, 199379, 71646, 142672, 71753,
    197078, 30042, 269288, 193459, 155194, 245116, 146812, 198081, 63059, 230451, 2212, 76247,
    47648, 189973, 199199, 53050, 157851, 71951, 289877, 36899, 23314, 119168, 112126, 224474,
    130432, 22543, 181002, 54828, 184191, 182131, 55346, 146368, 63497, 97573, 156525, 241272,
    95387, 22889, 4557, 130886, 163784, 257189, 169177, 116740, 83890, 146700, 123492, 305960,
    261676, 23755, 268793, 272447, 139156, 208707, 93900, 269452, 280550, 159359, 193531, 81338,
    206818, 197704, 159715, 305981, 305996, 257976, 287706, 233091, 15081, 148359, 144779, 246607,
    109725, 46618, 200752, 81434, 306015, 225993, 245238, 235342, 306025, 306032, 213199, 113196,
    140210, 209568, 297111, 140434, 43763, 164672, 244477, 235452, 128565, 267306, 113524, 306049,
    67339, 67420, 43983, 182670, 288811, 180859, 244980, 304733, 282730, 290014, 281052, 306071,
    283898, 223252, 306082, 306107, 57648, 179755, 264572, 306120, 276216, 17660, 177905, 197410,
    187945, 161922, 142797, 8030, 106626, 306141, 273929, 173292, 18189, 287055, 298246, 103877,
    268429, 184285, 24869, 94096, 306155, 119688, 270840, 150030, 262981, 184289, 128880, 306173,
    127710, 207609, 248071, 210841, 306181, 306204, 185325, 228786, 231869, 107220, 306212,
    306233, 228047, 135223, 306242, 25149, 239292, 217923, 115730, 228142]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [35101, 74556, 92299, 203134, 58937, 47101, 35144, 28372, 47159, 203156, 39193, 150884, 51705,
    76939, 8485, 20384, 184920, 141176, 39374, 223952, 241808, 100244, 59406, 49478, 9082, 92465,
    82683, 79615, 245969, 51859, 50752, 20440, 109866, 25943, 9062, 222676, 116248, 9498, 189153,
    27457, 207904, 116332, 31915, 100596, 157002, 163324, 198719, 79331, 59620, 92826, 83104,
    224730, 252729, 235010, 157645, 80595, 10557, 184456, 118732, 183775, 72380, 20402, 77104,
    33191, 47401, 203263, 30012, 118231, 154356, 85360, 49572, 101744, 206616, 246060, 145786,
    237065, 2402, 306265, 40558, 290517, 11926, 22524, 71995, 100684, 103188, 104742, 235085,
    12336, 135475, 121795, 203446, 124528, 97603, 83341, 306281, 54140, 12918, 87178, 306298,
    64119, 225435, 108295, 181335, 89602, 89625, 149577, 46691, 270375, 255435, 201990, 306316,
    114753, 252336, 280222, 164960, 255700, 99116, 270945, 74384, 165366]
private theorem eq4 : m3 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [92293, 74556, 74542, 25276, 115799, 58965, 28372, 198453, 168017, 35154, 47101, 27305, 234895,
    165416, 154018, 47594, 75813, 51705, 118185, 141176, 20576, 33227, 182, 51746, 49476, 145225,
    123608, 20402, 306320, 25760, 8340, 8833, 211156, 141196, 109866, 120075, 59080, 25565,
    108780, 108743, 141249, 75965, 136281, 189153, 20440, 52784, 203331, 1137, 151203, 100596,
    93331, 154621, 94397, 27457, 85343, 1387, 80234, 154356, 203501, 94470, 21541, 163295, 279481,
    231941, 102768, 146778, 61958, 271533, 104742, 13589, 94717, 271490, 168287, 144459, 203362,
    52648, 82683, 101744, 75191, 206616, 239393, 198447, 10324, 85778, 168952, 204728, 116866,
    80595, 137095, 186029, 219449, 55836, 103188, 185877, 55146, 158633, 12336, 306343, 154137,
    158722, 37095, 306281, 72304, 51056, 54140, 103056, 87182, 217687, 306298, 214560, 281389,
    97925, 261889, 174076, 42411, 65781, 94293, 88192, 133444, 6685, 6901, 177372, 136427, 135601,
    160903, 306367, 306382, 57591, 149577, 256849, 255435, 58143, 297415, 58326, 243527]
private theorem eq5 : m3 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [92293, 203130, 58965, 115799, 35154, 28372, 198453, 70057, 20232, 36342, 47159, 118185, 20384,
    8485, 47594, 51705, 20402, 85091, 59080, 189153, 141176, 8340, 51746, 223952, 184920, 50752,
    36712, 182, 76939, 27471, 145225, 39374, 52784, 36575, 60001, 31915, 75055, 60159, 231941,
    9498, 231905, 47977, 25943, 76141, 59620, 77041, 77001, 75965, 109866, 20964, 1387, 80234,
    203501, 93331, 279481, 219310, 268551, 40959, 13589, 92465, 33191, 52648, 82960, 71730,
    102768, 180259, 163338, 86217, 110625, 61954, 10557, 26682, 83567, 11926, 118732, 104742,
    158388, 132096, 122189, 183775, 37095, 94397, 54140, 213386, 294343, 118231, 154356, 137814,
    110315, 52639, 21541, 102035, 76210, 146778, 10324, 193440, 53344, 168952, 29546, 39935,
    94516, 145786, 116866, 237065, 129351, 241382, 60629, 40558, 186029, 172046, 100684, 138587,
    29759, 214345, 78082, 206144, 12336, 22784, 154137, 169128, 41785, 112504, 203446, 158722,
    72304, 139067, 47817, 87178, 217687, 4701, 214560, 97925, 306398, 196549, 215022, 66161,
    181237, 233483, 148912, 6901, 67251, 252958, 275838, 160903, 306367, 270000, 136515, 149577,
    255435, 201990, 156059, 101228, 306406, 58326, 202940]
private theorem eq6 : m3 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [35101, 74542, 74556, 203134, 58937, 25276, 27305, 96, 35144, 154018, 203156, 47101, 75813,
    33227, 58965, 126, 219212, 20576, 51744, 150884, 306320, 123608, 25760, 52128, 376, 281,
    189153, 8485, 108743, 9082, 100244, 9498, 49951, 20402, 25661, 141249, 150965, 39578, 9062,
    222676, 116357, 51466, 49476, 245969, 52784, 50884, 85343, 21655, 52758, 100596, 59877, 38738,
    10076, 74893, 216293, 83104, 61958, 252729, 235010, 186014, 232034, 290523, 124642, 214345,
    271490, 47401, 154358, 76001, 203362, 203501, 151203, 163295, 82683, 77404, 235709, 206616,
    131417, 80595, 236584, 118732, 103188, 116546, 183696, 276724, 141584, 235085, 13539, 154137,
    97538, 124528, 231505, 306281, 51056, 101029, 83363, 112056, 306298, 306367, 306416, 57591,
    89625, 265235, 247305, 149577, 177736, 270375, 201990, 306316, 251283, 306445, 253084, 234272,
    297415, 58867, 45610]
private theorem eq7 : m3 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [74516, 8105, 92293, 25293, 35154, 20211, 58950, 58965, 198453, 49822, 20207, 115799, 69, 27269,
    27305, 115813, 74591, 138012, 75813, 168017, 25760, 33227, 207, 20232, 51746, 70078, 59261,
    70193, 184932, 142199, 20576, 79308, 51705, 92306, 29072, 69982, 32732, 79175, 59080, 75870,
    8478, 8348, 118185, 32764, 59997, 145225, 116782, 8743, 482, 108780, 80390, 52061, 75053,
    31699, 1287, 180623, 38735, 261474, 198573, 231905, 288304, 109866, 8833, 47977, 116357,
    166094, 230676, 137814, 151203, 38873, 70721, 21181, 75124, 28807, 219282, 20440, 217042,
    271490, 52784, 203335, 1367, 52904, 110134, 131013, 60252, 9599, 223952, 21222, 198624,
    208109, 39506, 154621, 91369, 231288, 94453, 33295, 47315, 142672, 27577, 198806, 120075,
    21541, 287531, 236546, 39701, 173709, 102699, 300545, 115977, 39596, 50892, 144459, 33239,
    28879, 9251, 93331, 75965, 27479, 279481, 231941, 21737, 168952, 22341, 61958, 304941, 129351,
    30128, 268551, 158554, 199608, 199255, 3942, 143829, 211275, 194317, 111978, 94397, 70432,
    253526, 1490, 282535, 154382, 75191, 1996, 2050, 146778, 198447, 10324, 277424, 154904,
    168105, 204728, 29544, 266413, 50966, 22381, 2212, 168965, 243990, 28998, 223381, 217515,
    62008, 154058, 116263, 166554, 112076, 154071, 71482, 146303, 85962, 22500, 269054, 11344,
    208444, 72688, 179276, 53727, 104742, 158781, 77567, 29860, 21959, 225001, 81021, 55412,
    13429, 107705, 228434, 175734, 237002, 46476, 169660, 204196, 37095, 72304, 94717, 22889,
    103056, 87182, 203362, 218694, 93554, 151159, 4798, 86172, 208027, 180259, 232013, 85778,
    128288, 138315, 110682, 124612, 80595, 53050, 185359, 146906, 248146, 123617, 54553, 55836,
    23314, 306449, 54800, 212621, 124666, 75462, 240144, 54909, 2539, 41667, 104775, 237649,
    224646, 37045, 299013, 55146, 248827, 175543, 158633, 199098, 40959, 22784, 248748, 72251,
    151687, 297715, 40977, 154137, 83830, 27910, 11519, 219696, 246397, 211930, 158722, 51056,
    71615, 41535, 49130, 257189, 71646, 185203, 124843, 112056, 305960, 229646, 175883, 281389,
    266789, 97925, 98005, 49142, 101825, 129492, 261889, 50368, 282891, 200683, 42607, 254563,
    144779, 216587, 88206, 170216, 31069, 267096, 294023, 15740, 133444, 288841, 252881, 121858,
    6901, 177372, 136427, 160903, 187286, 265886, 306367, 282730, 113978, 281052, 255127, 89329,
    260597, 57227, 226902, 226935, 44109, 201673, 260125, 306124, 304094, 149577, 306469, 306481,
    288377, 285702, 253048, 188824, 197410, 306503, 268658, 279442, 187965, 196764, 306519, 58326,
    243527, 306534, 306556, 183206, 210548, 291249, 202697, 306565, 297500, 231869, 306587,
    153921, 298362]
private theorem eq8 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [20084, 79157, 207113, 74542, 213935, 74690, 85091, 59109, 47101, 70019, 47594, 32447, 141176,
    102573, 52128, 45742, 288397, 224137, 185614, 85343, 52610, 217492, 25565, 74815, 272328,
    1234, 207923, 108891, 1215, 82683, 219310, 169284, 271533, 107786, 54799, 121753, 49476, 392,
    22959, 49838, 47256, 102768, 3331, 71883, 236582, 54542, 306270, 85930, 40227, 36899, 29719,
    179091, 224743, 93250, 160179, 6505, 279681, 201350, 143583, 114477, 301395, 255760, 297415,
    270840, 288103, 306599, 162611]
private theorem eq9 : m8 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [8094]
private theorem eq10 : m8 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, -7, -7) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [0, 79157, 25345, 207113, 217009, 141176, 69962, 59162, 47594, 102573, 85091, 217492, 32447,
    9039, 31907, 145072, 36575, 77151, 70019, 28333, 25565, 222163, 20847, 1215, 256868, 51649,
    36611, 219310, 95698, 74815, 20886, 129328, 102768, 174854, 154677, 257439, 2458, 169284,
    29717, 121753, 122189, 93248, 84045, 160179, 66175, 279681, 16308, 216965, 282114, 231224,
    8030]
private theorem eq11 : m8 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, -5, -7) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [8094]
private theorem eq12 : m8 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, -7, -5) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [20084, 92293, 74516, 79157, 35154, 198453, 58965, 115799, 20205, 27305, 70019, 28372, 74690,
    182, 85091, 124, 138012, 20232, 115815, 25760, 51705, 70193, 51746, 25565, 59261, 20402,
    47594, 69982, 102573, 102642, 79183, 217492, 141176, 184932, 20540, 47144, 142199, 118185,
    32447, 59185, 20964, 115920, 8340, 109864, 20440, 59347, 207923, 123740, 482, 31699, 145225,
    47977, 85588, 231905, 92306, 223952, 27508, 94453, 38873, 36611, 75053, 151312, 168745, 36575,
    21222, 1287, 154356, 21541, 60252, 118656, 59997, 31907, 31797, 52825, 85601, 168765, 59080,
    47315, 110134, 131013, 279481, 21181, 28807, 52278, 39596, 203331, 80234, 137814, 70432,
    75965, 39701, 231941, 276542, 45816, 50884, 145528, 217204, 143753, 203362, 52610, 203501,
    28879, 116357, 39506, 1215, 49572, 21023, 173711, 219310, 144070, 151159, 254032, 163338,
    155246, 85930, 181928, 104668, 268551, 216348, 83601, 121753, 12336, 40959, 93248, 61779,
    169660, 94397, 30652, 4701, 33295, 245986, 168287, 84837, 21735, 173817, 141266, 146778,
    10324, 168952, 198081, 174854, 110625, 61954, 199175, 53050, 300999, 169284, 129359, 54542,
    94208, 131583, 184346, 186029, 154071, 116182, 116302, 208093, 30234, 111327, 112083, 22500,
    269054, 63758, 185159, 104742, 80902, 63121, 179091, 29353, 55146, 3942, 143829, 55412, 54071,
    138703, 235580, 132096, 306343, 122189, 183775, 219696, 211930, 104916, 37095, 13589, 142569,
    169144, 139067, 213386, 103056, 158754, 155064, 12984, 27577, 59730, 70952, 52648, 93331,
    131353, 168383, 75191, 102035, 102768, 145757, 216317, 180259, 193440, 191315, 232013, 54328,
    171994, 173931, 2165, 266413, 41230, 71861, 118693, 165508, 76247, 168965, 116866, 237065,
    243990, 199199, 223381, 2458, 137095, 71891, 166670, 60629, 123152, 36899, 11344, 103145,
    167144, 54800, 181002, 214345, 21959, 224743, 299013, 236072, 146368, 22784, 40977, 154137,
    97514, 83830, 97592, 271908, 156525, 112504, 203446, 158722, 72304, 96900, 190771, 87178,
    3069, 124843, 83890, 306609, 225117, 281389, 97925, 306398, 159715, 249645, 42411, 305981,
    193608, 65781, 200683, 189789, 292744, 88192, 66175, 181237, 73594, 262077, 133444, 213199,
    233483, 66771, 133695, 126226, 128565, 6901, 267300, 170687, 272891, 160903, 275167, 292967,
    286832, 306367, 226658, 306628, 44109, 213031, 215643, 89881, 149559, 149577, 306650, 306481,
    288377, 285702, 253048, 188826, 197410, 278798, 278826, 106626, 58143, 184138, 58272, 58326,
    58365, 270840, 262981, 162580, 306565, 306663, 82173, 69506, 183426, 231869, 228047, 306678,
    75769]
private theorem eq13 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (4, -1, -3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [25304, 207113, 31660, 25345, 213935, 49822, 69, 70057, 48329, 59162, 168655, 32340, 45742,
    120304, 92465, 82851, 36342, 32680, 115977, 71665, 228308, 60066, 189018, 80491, 109786,
    52784, 76141, 282535, 30022, 40558, 62662, 118231, 49968, 110315, 107501, 253526, 137146,
    9251, 77001, 39627, 27479, 71730, 83500, 173876, 54799, 193838, 221788, 116740, 83906, 20384,
    288318, 85327, 74815, 21344, 198624, 144177, 92486, 236546, 21093, 108900, 10876, 154677,
    63059, 39935, 138345, 281366, 51212, 11285, 23276, 83567, 100684, 54828, 29759, 30303, 48675,
    35352, 137353, 41535, 54140, 257189, 306015, 306703, 275838, 157197, 201673, 136515, 227163,
    17660, 99157, 268429, 119688, 202940, 19740]
private theorem eq14 : m13 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, -1, -5) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [8105, 207113, 25293, 25345, 49822, 69, 33227, 203, 75813, 32732, 70057, 75870, 59162, 185614,
    20576, 32764, 32340, 9919, 32680, 92465, 184920, 230676, 163295, 109786, 108780, 115977,
    116782, 26061, 116228, 1137, 144177, 76141, 82851, 256868, 168105, 116263, 70078, 85327,
    271490, 52784, 118231, 20847, 20886, 236546, 27479, 60313, 71730, 86172, 154904, 257617,
    11398, 128457, 103507, 204196, 83906, 5161, 95698, 208109, 33239, 198806, 1359, 60057, 282535,
    208027, 198447, 154677, 39935, 154058, 111241, 224335, 29050, 11285, 112076, 156972, 146303,
    83567, 53727, 212621, 29759, 30303, 199255, 248827, 72251, 169128, 46476, 41535, 50322,
    305960, 306718, 216587, 160179, 267058, 15740, 67000, 121858, 16308, 136427, 157197, 201673,
    281172, 306503, 306519, 157413, 162611]
private theorem eq15 : m13 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, -3, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [8105, 25304, 25234, 31660, 25345, 51565, 49822, 58950, 70057, 59162, 8149, 33454, 32680,
    168655, 109786, 193233, 32340, 120304, 92465, 230676, 82851, 217034, 36342, 189018, 163291,
    80491, 51851, 116782, 76141, 52338, 92440, 30022, 60313, 141543, 62662, 20384, 261474, 118231,
    85447, 20886, 85432, 75141, 71730, 2018, 182036, 83567, 11398, 54799, 83586, 193838, 128457,
    46476, 103507, 204196, 97644, 116740, 92329, 95698, 85327, 271490, 21344, 253526, 1367, 60057,
    77001, 108900, 77918, 213485, 154677, 63059, 138345, 281366, 51212, 169304, 156972, 146303,
    23314, 100684, 54828, 212621, 29759, 163866, 30303, 124292, 35352, 199098, 137353, 221788,
    104905, 203463, 41535, 261678, 306718, 293240, 73605, 306703, 157197, 89029, 255127, 89536,
    201673, 281172, 306731, 119688, 162611, 210747, 306742]
private theorem eq16 : m13 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, -1, -7) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [8105, 207113, 25345, 49822, 213935, 69, 33227, 75813, 32732, 185614, 27269, 75870, 45742,
    306320, 32764, 20576, 151203, 9919, 108780, 115977, 108891, 116782, 71665, 230676, 228308,
    163295, 52784, 74815, 224137, 116228, 1137, 154621, 91369, 168105, 204196, 136281, 70078,
    288304, 271490, 120075, 9251, 282535, 27479, 256868, 10097, 154904, 116263, 224335, 85972,
    225001, 5161, 208109, 33239, 107501, 253526, 236546, 86172, 206616, 208027, 2050, 198447,
    277424, 154677, 204728, 154058, 111241, 71482, 156972, 146303, 23314, 29719, 29759, 124666,
    248827, 72251, 151687, 86084, 51056, 41535, 55580, 49130, 54140, 257189, 305960, 229646,
    174076, 15081, 293240, 216587, 15740, 201350, 121858, 136427, 136493, 282730, 281052, 201673,
    281172, 306120, 17660, 306503, 306534, 157413, 119688, 127710, 285165, 178792]
private theorem eq17 : m13 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, -3, -5) (0, 1, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [8094]
private theorem eq18 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (4, -3, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [31660, 49888, 35114, 39165, 35154, 198453, 47159, 74690, 182, 48329, 123740, 20372, 141176,
    75897, 145178, 36342, 224044, 85113, 20402, 33454, 339, 69985, 28372, 70057, 223952, 79615,
    8498, 217456, 36389, 79235, 35200, 20384, 51947, 79673, 32680, 52083, 25699, 145225, 51962,
    59347, 121999, 211181, 732, 217042, 39334, 39345, 49513, 38759, 142822, 120304, 185658, 25715,
    92465, 184920, 39374, 8887, 8835, 154564, 79627, 48391, 110315, 9126, 198572, 142160, 82832,
    145373, 52913, 21344, 166501, 48520, 120640, 39385, 196960, 275736, 21244, 102899, 154356,
    38873, 59748, 92486, 85432, 76120, 110134, 95724, 28654, 39506, 121739, 82998, 241854, 59811,
    59997, 163324, 145528, 31797, 118231, 173768, 28887, 85458, 77162, 75922, 236546, 194186,
    138238, 77001, 60066, 173711, 80491, 21189, 128252, 27488, 94507, 52639, 21684, 84837, 70835,
    180353, 145086, 1215, 145485, 76980, 203246, 36712, 52278, 36575, 59620, 52338, 21007, 28689,
    287531, 85423, 219252, 33191, 39596, 70780, 71077, 116135, 862, 9564, 198693, 21655, 185686,
    21023, 85512, 272213, 60866, 242011, 271214, 258738, 83458, 77886, 191310, 272345, 79873,
    27779, 196393, 143804, 39935, 53583, 166670, 51212, 71441, 263192, 26682, 11854, 40580,
    131461, 35321, 23276, 123963, 104554, 218253, 143134, 145974, 131404, 102768, 204145, 175413,
    242119, 116382, 119855, 197040, 222733, 21796, 77213, 124068, 151964, 213485, 61280, 40060,
    230433, 130414, 236563, 223972, 155206, 83523, 54389, 136662, 191071, 63059, 265520, 204173,
    71297, 71356, 74770, 23054, 138345, 145830, 2358, 271725, 219160, 3516, 53029, 130773, 229527,
    182101, 300999, 21915, 281366, 271277, 146921, 230997, 190600, 10557, 100519, 121484, 46086,
    40558, 184346, 181928, 224398, 116182, 146961, 173876, 30242, 163535, 62072, 11344, 94589,
    214420, 138587, 163373, 54775, 54800, 129436, 83601, 179101, 120723, 167247, 236072, 83192,
    62440, 146455, 139035, 63527, 253461, 41025, 152620, 77918, 203528, 206391, 54340, 128288,
    198081, 3401, 79903, 72654, 173964, 116469, 50217, 152139, 224335, 110929, 34074, 82003,
    22501, 11926, 11949, 78015, 111391, 213553, 234954, 182272, 37364, 199561, 194059, 80902,
    54799, 54828, 13141, 254019, 29759, 86459, 239482, 222660, 122126, 55059, 112330, 285322,
    21961, 86957, 122473, 175337, 179130, 166104, 219113, 232560, 35352, 229603, 63469, 49640,
    121777, 75565, 62662, 32549, 132096, 154401, 27910, 163746, 11543, 249901, 48304, 112496,
    112548, 104916, 246167, 169652, 184623, 179200, 47817, 83890, 4701, 4761, 203504, 157725,
    10950, 61311, 29268, 122446, 36899, 23314, 194106, 93627, 219628, 100684, 86903, 40618, 13825,
    37424, 166752, 54966, 30337, 41713, 124702, 41732, 246102, 107652, 237649, 185380, 102111,
    37497, 224646, 63244, 72125, 141576, 192855, 22586, 107853, 193810, 30509, 33882, 54071,
    12336, 214507, 129386, 141609, 152298, 51173, 62468, 40823, 97360, 232478, 143650, 50119,
    62577, 191409, 147614, 138447, 167356, 83781, 103023, 81096, 236621, 165744, 193270, 152516,
    63966, 166124, 122189, 11519, 62782, 156525, 197664, 22047, 158135, 158823, 37743, 185528,
    100688, 142569, 72304, 41535, 146584, 190771, 199379, 112674, 54140, 41801, 213386, 87178,
    101744, 131161, 145737, 230269, 55876, 163866, 189250, 173890, 107804, 204853, 158293, 188475,
    172111, 103275, 166777, 237729, 2769, 112366, 104811, 147599, 257750, 131950, 131966, 152413,
    37637, 241692, 136344, 175801, 72251, 80009, 246294]
private theorem eq19c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [72984, 306343, 137294, 97573, 41785, 49072, 249864, 158469, 83356, 22891, 62955, 73064, 169177,
    11638, 143674, 296916, 261712, 141719, 306763, 306777, 223135, 280530, 281653, 197694, 205205,
    14315, 42036, 78321, 64672, 306786, 64707, 276169, 238042, 137465, 147801, 84118, 237189,
    306814, 208965, 165575, 159438, 225482, 200341, 248650, 176263, 164297, 5682, 280679, 274546,
    254369, 191777, 159630, 159654, 200482, 148156, 306825, 164361, 157079, 225760, 257976,
    132795, 297855, 154216, 169971, 233035, 159803, 24050, 42525, 209144, 91875, 173627, 237356,
    154440, 65781, 98792, 94299, 306846, 98829, 78459, 273965, 138059, 305335, 206852, 159968,
    144779, 65959, 190104, 46602, 46618, 269618, 106515, 215007, 148466, 66068, 98915, 299693,
    244113, 117470, 56177, 88183, 88223, 306855, 231077, 137031, 306015, 181237, 56253, 211454,
    142637, 245218, 170337, 306866, 66270, 267058, 252871, 73594, 112880, 303922, 215094, 31089,
    259775, 93981, 286498, 139888, 306892, 6080, 253614, 306903, 306917, 306940, 306946, 220316,
    269712, 194898, 262168, 306966, 160435, 180488, 306977, 238295, 113055, 113058, 113077,
    307003, 144838, 299727, 15668, 120883, 144863, 213199, 229877, 215149, 81540, 305450, 6669,
    6696, 192148, 276901, 15902, 160514, 279130, 220381, 260650, 295091, 276559, 24396, 307018,
    254805, 222003, 214097, 288430, 207579, 192344, 279198, 160547, 293008, 307037, 250632,
    170508, 265314, 305471, 160614, 307044, 233621, 133695, 155723, 254967, 201327, 307060,
    213760, 201365, 307087, 81571, 250879, 226394, 174337, 126517, 195370, 113806, 289453, 67504,
    307101, 290545, 226658, 31252, 307116, 281543, 216701, 283866, 113858, 244167, 296314, 301193,
    126700, 290036, 307128, 307137, 114005, 217784, 307163, 114047, 161327, 7232, 307170, 307191,
    211582, 295178, 226867, 182896, 122277, 117757, 182917, 307213, 57443, 188729, 215531, 272980,
    134248, 223252, 245947, 255205, 307229, 307247, 260520, 287370, 44215, 179755, 89686, 201689,
    89801, 213499, 17052, 89881, 307252, 307274, 57802, 17392, 149520, 46676, 156621, 307280,
    255435, 255470, 157308, 307298, 255599, 277264, 237361, 210262, 212053, 261346, 44669, 171074,
    245587, 222308, 252336, 280222, 266030, 46787, 215682, 68492, 7968, 286947, 50639, 57968,
    301452, 17767, 17814, 294720, 267681, 307317, 188843, 307339, 306406, 183122, 253628, 18131,
    307350, 99116, 120186, 171378, 270615, 278919, 213965, 262798, 127358, 179941, 99157, 162177,
    307369, 99393, 202622, 249503, 115253, 90696, 24869, 119688, 262981, 69168, 18880, 36100,
    46882, 45148, 58639, 295553, 69302, 241175, 290645, 307377, 202802, 218452, 79063, 119716,
    268441, 253123, 307405, 74274, 102274, 115437, 99719, 307422, 227785, 167957, 127839, 104032,
    107146, 38655, 19387, 284234, 202940, 193189, 162783, 19576, 210915, 268470, 153829, 46961,
    228786, 307435, 307451, 31619, 192540, 115667, 267984, 192591, 45552, 107425, 75769]
private theorem eq19c450 : m19c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1)
  c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1) (c19c0
  ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [81883, 204275, 203130, 58937, 25304, 69934, 27269, 173473, 25496, 76652, 38711, 25551, 109798,
    27429, 28442, 39193, 230860, 33436, 92329, 76939, 301, 47594, 81947, 47608, 219212, 70193,
    8406, 35842, 47955, 20282, 59221, 39239, 27471, 212071, 95803, 8485, 47132, 180592, 82889,
    27334, 144415, 136219, 468, 130983, 59386, 240059, 198472, 45744, 26019, 115977, 9052, 59178,
    85327, 142211, 96205, 95821, 45728, 156677, 138160, 116120, 20570, 241808, 9198, 163222, 940,
    109831, 166094, 48474, 39776, 240112, 203266, 151068, 85091, 28358, 70127, 8571, 245983, 9062,
    76000, 116248, 52864, 219267, 27479, 109358, 28477, 184468, 93403, 48457, 141233, 52817,
    39627, 76741, 482, 29420, 60469, 94600, 39555, 35639, 49572, 71005, 60398, 77045, 80806,
    155177, 95894, 110293, 60001, 198715, 60383, 155085, 47418, 100421, 204622, 228308, 52904,
    77064, 158188, 54296, 242176, 96745, 25943, 101680, 79331, 71056, 30012, 39538, 223824, 1193,
    82460, 91356, 52756, 21270, 26089, 277479, 219310, 50155, 84925, 138490, 223393, 60550,
    197027, 54267, 163338, 53341, 265550, 123453, 141388, 131247, 259559, 173913, 71921, 128268,
    40561, 196928, 75416, 154749, 27860, 208178, 219653, 222646, 138639, 248355, 13423, 224846,
    47793, 13962, 236190, 124497, 81143, 172590, 80784, 237017, 72292, 156484, 122192, 224137,
    116212, 33295, 217204, 1486, 171936, 70704, 1572, 204135, 28879, 156504, 96292, 198903,
    218745, 141266, 76210, 86824, 179218, 50053, 77097, 207089, 53344, 156921, 60617, 232101,
    96309, 157838, 46309, 122520, 136752, 123647, 219564, 191241, 107641, 221739, 86284, 38843,
    75446, 119168, 199792, 22570, 104732, 91590, 297697, 213149, 131500, 307468, 71537, 169592,
    30303, 223683, 63144, 137340, 97123, 87221, 63803, 165858, 169407, 240816, 259588, 169095,
    63204, 55038, 184020, 72788, 62291, 128354, 102971, 26785, 93748, 217961, 214481, 236949,
    83739, 50230, 96537, 12430, 124485, 107977, 13469, 152373, 242077, 79906, 97427, 253390,
    132085, 237697, 12582, 121795, 175577, 147256, 40994, 145869, 86668, 97590, 62804, 81163,
    124532, 76056, 199732, 282856, 253571, 303794, 64488, 282606, 214866, 274446, 290369, 164314,
    30953, 65414, 306384, 301774, 203757, 56147, 56161, 174979, 66161, 160256, 139792, 214058,
    34608, 297052, 84300, 302038, 307474, 88482, 307493, 250473, 43002, 291079, 140107, 176778,
    50427, 88601, 113169, 279667, 192190, 190845, 177056, 140263, 148554, 307507, 51321, 177187,
    215313, 148703, 92045, 265770, 164662, 253322, 126366, 227318, 167772, 307526, 19238, 251624,
    273691, 121358, 46925, 183349, 221470, 107332, 228822]
private theorem eq20 : m19 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (4, 3, -1) (0, 1, 1) c20 =
  m20 := by decide +kernel
private noncomputable def c21 : List Nat := [8094]
private theorem eq21 : m20 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 7, -1) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [8094]
private theorem eq22 : m20 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 5, -3) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [79159, 47100, 115799, 25316, 25595, 217034, 8264, 91157, 50801, 28319, 75039, 228176, 51649,
    185595, 234, 272308, 20726, 253518, 39182, 35121, 39225, 245987, 197987, 130966, 92336, 28657,
    91308, 145544, 276357, 92306, 82220, 33244, 144997, 224210, 31944, 204571, 145281, 171977,
    47139, 52610, 85367, 95988, 82979, 33670, 61164, 100653, 146077, 10370, 120084, 86259, 10711,
    28333, 138142, 94148, 178983, 110355, 75055, 75066, 71695, 20982, 8964, 38890, 1690, 76960,
    85601, 191155, 198960, 130511, 163512, 184072, 254014, 118713, 289024, 217697, 97009, 185898,
    212540, 76292, 224743, 12255, 3970, 72875, 165547, 208316, 124770, 147664, 139054, 112619,
    167383, 141792, 185223, 169830, 179528, 88267, 15481, 303086, 73583, 119310, 192050, 197787,
    294148, 307545, 43114, 191027, 187094, 277800, 297140, 307564, 305796, 156154]
private theorem eq23 : m20 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 7, -3) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [8094]
private theorem eq24 : m20 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 5, -1) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [204275, 79157, 8143, 32209, 28303, 51565, 25304, 58965, 69934, 115799, 20205, 8264, 51600,
    230860, 198015, 32298, 48301, 109800, 25551, 232, 47955, 141153, 47594, 8406, 217492, 203206,
    102573, 102642, 59261, 58985, 28333, 207891, 228193, 47608, 49905, 32447, 59162, 92329, 20653,
    45744, 142199, 109786, 50801, 76741, 79308, 26019, 92306, 8340, 115920, 224055, 217034, 28418,
    184932, 82889, 150823, 482, 9052, 204651, 193233, 240059, 129811, 107471, 94148, 36438,
    184468, 143753, 76000, 124, 39225, 118185, 163174, 156677, 168655, 198420, 82851, 85091,
    51649, 70193, 33517, 218173, 85327, 28731, 107503, 85588, 168745, 9620, 198531, 33574, 60057,
    231962, 75957, 185640, 256868, 59185, 28657, 93403, 48457, 145544, 52610, 52427, 28879, 52825,
    815, 60398, 85601, 39701, 276697, 109358, 261474, 21211, 206337, 71695, 52507, 145662, 60163,
    70741, 36742, 189018, 279481, 21181, 79954, 283529, 71056, 142672, 100421, 1478, 76141, 59730,
    52520, 168072, 138160, 49572, 143027, 3541, 128268, 60629, 85930, 103432, 55412, 37598,
    183775, 116208, 33295, 1283, 75055, 217204, 144181, 82460, 141227, 137146, 219310, 96258,
    141266, 257677, 77064, 94483, 254032, 85778, 163492, 243990, 2385, 137095, 61984, 146906,
    46309, 186029, 120290, 116294, 171893, 185159, 83586, 13155, 169592, 30303, 193838, 222646,
    29353, 129444, 48675, 4199, 152388, 30535, 236190, 117410, 221788, 199715, 72292, 139054,
    211930, 307573, 97644, 245986, 31907, 70795, 110375, 85447, 71730, 108900, 173809, 179057,
    145757, 192785, 221707, 180259, 72588, 54328, 53344, 206730, 137306, 26535, 110625, 171994,
    131233, 257439, 74941, 229512, 199041, 118693, 174918, 94549, 223381, 23073, 129359, 261093,
    3552, 36785, 54542, 53083, 36875, 11285, 154071, 208093, 261596, 119140, 91590, 100834,
    111470, 86439, 189235, 62158, 184862, 83656, 111494, 199608, 248355, 259588, 86541, 4909,
    182174, 104775, 101806, 197946, 76278, 172566, 128354, 32087, 26785, 224743, 124412, 206144,
    22624, 111602, 118770, 147101, 194328, 96552, 107910, 131527, 117296, 194337, 117362, 175713,
    137353, 253749, 22784, 235580, 271908, 75618, 307595, 14718, 164314, 194654, 242542, 15008,
    148302, 305373, 303086, 66161, 189390, 297052, 73605, 198211, 113169, 176888, 6611, 306703,
    193304, 190835, 140263, 294608, 203875, 136007, 204505, 296301, 219125, 229968, 307613,
    307617, 263545, 17419, 280152, 247414, 278835, 300101, 58272, 115185, 58365, 103893, 99417,
    292824, 239078, 127661, 270840, 18902, 162624, 118908, 181485, 162654, 300236, 307642, 101431,
    307658, 25051, 268158, 227824, 127860, 231869, 107251, 150436, 188912, 101616]
private theorem eq25 : m19 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (4, 1, -3) (0, 1, 1) c25 =
  m25 := by decide +kernel
private noncomputable def c26 : List Nat :=
  [20084, 69915, 203130, 47075, 58937, 58950, 27269, 213935, 35842, 173473, 293, 76939, 8318, 455,
    27471, 95698, 145200, 28358, 241808, 33216, 36409, 155081, 39776, 100608, 137929, 60001,
    27655, 25943, 116250, 80806, 136588, 75114, 60699, 116203, 165874, 237017, 115977, 116777,
    79331, 52719, 91356, 26089, 52864, 39627, 27479, 154589, 84925, 72490, 218745, 100653, 54316,
    156921, 168166, 288982, 53514, 110521, 207402, 63084, 91570, 23174, 219564, 71473, 175313,
    12430, 253390, 81143, 111926, 103560, 194979, 121865, 76466, 113988, 167739, 18269, 167772,
    307526, 307672, 221470]
private theorem eq26 : m25 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 3, -5) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [20084, 69915, 27233, 25234, 74516, 47075, 25345, 58950, 92293, 28319, 95698, 115815, 52177,
    36457, 28807, 51746, 25565, 165707, 85367, 60313, 118516, 455, 52719, 21541, 100608, 259310,
    166207, 61547, 228346, 224343, 268551, 11398, 228962, 229361, 128459, 185595, 74647, 94453,
    48723, 79331, 92708, 71697, 1367, 9194, 154589, 60699, 75141, 72490, 61279, 154677, 258771,
    63084, 91570, 30234, 175313, 111327, 182036, 86334, 11387, 167144, 214345, 61779, 223628,
    261678, 281389, 97925, 97993, 152778, 281732, 159507, 194979, 67000, 307685, 182851, 255127,
    221178, 156124, 270828]
private theorem eq27 : m25 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 1, -7) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [74516, 25234, 20118, 81895, 58950, 25345, 224026, 28319, 27269, 35842, 31790, 32709, 173473,
    221, 51746, 92293, 118512, 25811, 51574, 185595, 181800, 95698, 165707, 144997, 59223, 20570,
    203266, 9819, 33216, 224137, 52719, 100608, 71697, 80806, 60699, 166207, 100653, 228346,
    128459, 29080, 33539, 110355, 48723, 79331, 145396, 39776, 91356, 21541, 154801, 52864, 9198,
    191155, 9839, 154589, 72490, 61279, 10370, 23174, 224343, 72673, 71473, 175313, 289047,
    276740, 103349, 151615, 219483, 165874, 81143, 103560, 97925, 152778, 281738, 159507, 266544,
    67000, 88755, 121865, 262355, 255127, 307706, 277109, 288763, 162718, 307672, 285853]
private theorem eq28 : m25 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 3, -7) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [20084, 69915, 27233, 47075, 213935, 92293, 27269, 28358, 8318, 27471, 115815, 288318, 36457,
    60001, 51746, 20540, 455, 136220, 211156, 100608, 136588, 45742, 95894, 94453, 49968, 27706,
    27479, 154589, 259310, 157745, 61547, 10713, 228962, 229361, 12582, 115977, 29420, 25943,
    27577, 228308, 92708, 21541, 52864, 253526, 9718, 39627, 84925, 10876, 166207, 61279, 266413,
    94516, 91570, 219564, 30234, 11387, 214345, 119911, 185815, 61779, 261678, 281389, 97925,
    97993, 296137, 305405, 180670, 133444, 194979, 113492, 170972, 136515, 251266, 101228, 167772,
    181634, 184289, 221470]
private theorem eq29 : m25 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 1, -5) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [204275, 79159, 81895, 8143, 32209, 28303, 47100, 51565, 25304, 58961, 69934, 115799, 27269,
    76652, 28319, 8264, 32298, 39193, 109800, 25551, 47594, 35842, 47955, 230860, 35121, 102642,
    51574, 92329, 28333, 173473, 47608, 33216, 217034, 27471, 197987, 70263, 32447, 45744, 27334,
    50801, 142199, 51716, 102573, 217492, 79308, 75039, 28418, 92306, 8340, 185595, 59221, 145200,
    76741, 59162, 136219, 253518, 482, 85588, 240059, 79275, 163260, 224055, 81947, 156677, 94148,
    241808, 80368, 184468, 58985, 70193, 163174, 9082, 85327, 190701, 27655, 110375, 91356,
    154801, 940, 136588, 77104, 33517, 168655, 76000, 144997, 166482, 85091, 124, 51649, 82220,
    181800, 107503, 204622, 95988, 116045, 185640, 9819, 256868, 20570, 218173, 91308, 52507,
    76962, 52878, 203266, 75114, 21181, 28657, 95698, 110355, 145544, 48474, 204135, 71697,
    103088, 143027, 204571, 60057, 85601, 9839, 109358, 81143, 224137, 60469, 155085, 71056,
    71695, 39776, 76141, 59730, 52825, 80806, 70741, 269262, 216275, 3541, 128268, 193490, 8571,
    48723, 29420, 116777, 48457, 59720, 1486, 82450, 52610, 76026, 85367, 8964, 75079, 100608,
    60699, 219310, 266637, 72490, 100653, 77064, 10370, 131233, 257439, 137095, 36785, 241363,
    186029, 40561, 86259, 10711, 157674, 188442, 120290, 116302, 208093, 261596, 96552, 47793,
    236190, 152509, 237017, 139054, 116212, 47215, 79331, 1283, 75055, 217204, 1572, 1690, 9198,
    104523, 241824, 191155, 224257, 71730, 108900, 84925, 179057, 218745, 141266, 136236, 54296,
    193682, 54316, 36774, 173913, 124604, 261087, 135963, 110521, 185124, 2458, 54542, 80638,
    122520, 163512, 224373, 27860, 184072, 100834, 111470, 86439, 142547, 169592, 128993, 102912,
    222646, 63144, 83656, 97179, 103216, 248355, 259588, 4909, 101806, 93665, 76278, 237806,
    223450, 172548, 62291, 166231, 26785, 224743, 12255, 276740, 206144, 103349, 3970, 151615,
    230514, 163685, 152253, 118770, 13939, 12430, 22708, 208316, 132085, 124770, 107985, 12503,
    175713, 77330, 145869, 152545, 97590, 62804, 86084, 147664, 34382, 111926, 76056, 172639,
    213630, 96791, 204196, 307573, 97644, 103560, 132193, 200063, 307724, 307734, 281738, 274465,
    242515, 303584, 287692, 242904, 279667, 177056, 140263, 177187, 296238, 215313, 266544,
    263501, 195239, 297140, 121865, 113503, 188657, 296303, 57283, 307746, 292270, 135670, 90073,
    223322, 114824, 34839, 307772, 307564, 278835, 115106, 18093, 167739, 292824, 239078, 227506,
    134956, 45091, 58643, 239173, 307672, 307785, 302572, 171687]
private theorem eq30 : m19 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (4, 3, -3) (0, 1, 1) c30 =
  m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [58937, 203130, 58950, 154025, 38852, 130966, 39182, 51600, 301, 219212, 25496, 33989, 198472,
    109786, 8915, 129304, 116120, 9626, 234, 468, 59178, 1193, 76939, 91157, 70127, 8485, 20726,
    60001, 25951, 52756, 219267, 277488, 276357, 151068, 12582, 72292, 20282, 28477, 47139, 45925,
    52595, 165707, 96205, 277479, 135970, 22385, 41232, 219564, 221739, 54613, 118713, 11388,
    91590, 71150, 48873, 165862, 222462, 204945, 96734, 113169, 191027, 277800, 307526, 183349]
private theorem eq31 : m30 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 7, -5) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [20118, 25234, 58950, 58993, 51600, 207891, 118512, 76939, 107471, 109786, 20205, 118185, 85192,
    9620, 232, 184932, 32709, 240407, 79954, 22231, 72292, 59261, 207703, 100263, 21211, 165707,
    168072, 145662, 80583, 146906, 52719, 70795, 82851, 28879, 60163, 277479, 39701, 36742,
    276697, 168936, 281592, 254032, 243990, 100530, 91590, 165862, 172566, 48675, 219483, 21973,
    271908, 211930, 41064, 208364, 97925, 219174, 152778, 15008, 204395, 88755, 255127, 307642,
    285980, 101431, 150239, 231869, 150436, 285853]
private theorem eq32 : m30 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 5, -7) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [58937, 25234, 203130, 35870, 58950, 130966, 39182, 154025, 38852, 92293, 118512, 293, 9052,
    33989, 20205, 219212, 109786, 116120, 234, 32709, 59261, 8915, 129304, 9620, 79954, 22231,
    76939, 70127, 20726, 25951, 52756, 276357, 151068, 2826, 28477, 47139, 207703, 52719, 22958,
    52595, 165707, 277479, 75957, 39701, 231806, 168936, 41232, 219564, 191241, 192808, 118713,
    11388, 118763, 165862, 21973, 222462, 204945, 12582, 307526, 150239]
private theorem eq33 : m30 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 7, -7) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [58937, 203130, 58950, 154025, 38852, 51600, 59178, 293, 107471, 9052, 219212, 20207, 198472,
    109786, 70127, 32709, 9620, 232, 76939, 95894, 8915, 129811, 79954, 72292, 8485, 60001, 25951,
    1193, 52756, 145662, 151068, 28477, 120284, 143753, 28879, 815, 240112, 60163, 277479, 39701,
    254032, 179218, 174918, 146906, 219564, 91590, 118763, 48873, 165862, 55038, 172566, 62506,
    253390, 204945, 207452, 15008, 113169, 191027, 192190, 307642, 307526]
private theorem eq34 : m30 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 5, -5) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [20084, 58937, 47075, 32209, 69915, 203130, 69934, 115799, 20207, 27269, 213935, 35842, 47594,
    217492, 203206, 27471, 154044, 76939, 102573, 50752, 272308, 102642, 25551, 75842, 8485, 293,
    8318, 69982, 142199, 244413, 32447, 28418, 45744, 263656, 82889, 52104, 154523, 455, 144415,
    184468, 36438, 115977, 109866, 241808, 280355, 36409, 248208, 294343, 45728, 9052, 9082,
    85601, 224187, 204651, 27479, 28358, 95894, 207923, 245969, 166094, 49968, 52756, 168745,
    204571, 136588, 168734, 27655, 52610, 59730, 26089, 116248, 60163, 77041, 39627, 76906, 76923,
    33517, 29420, 30012, 93403, 204622, 52825, 82960, 60398, 107482, 60001, 95269, 141227, 76955,
    49572, 143027, 102576, 174734, 70741, 21171, 194216, 107471, 25943, 82460, 28879, 145662,
    96745, 294143, 224137, 245986, 27559, 48457, 141233, 100421, 171936, 228308, 52864, 52904,
    50155, 72505, 283529, 60550, 30129, 100554, 166681, 23210, 130422, 223683, 13983, 175577,
    37723, 36045, 72292, 122192, 208602, 132007, 93836, 9519, 35639, 1486, 156504, 10097, 145757,
    146760, 116860, 53379, 146812, 156921, 40085, 77996, 94516, 135963, 2385, 213673, 207402,
    199199, 29000, 23073, 3541, 3552, 61547, 249627, 10200, 29625, 204680, 219564, 268324, 154069,
    11319, 121519, 216348, 85972, 280471, 185159, 111470, 135884, 222646, 26785, 51012, 12582,
    145869, 237017, 139054, 265287, 141435, 41818, 46518, 116208, 47315, 79331, 31915, 142672,
    217206, 32796, 84925, 10276, 274203, 173809, 198903, 218745, 86824, 172182, 207190, 10337,
    61279, 275955, 245116, 131233, 163492, 230451, 124612, 135970, 54486, 40149, 76257, 63084,
    137794, 54542, 22410, 128268, 46309, 48826, 91570, 120536, 23174, 116203, 119168, 22570,
    103170, 224743, 230507, 124412, 119911, 143164, 219685, 183758, 111602, 4068, 77604, 224846,
    124450, 124485, 152373, 100945, 199312, 2872, 175681, 253390, 83253, 13539, 26955, 62804,
    76056, 23651, 103529, 241272, 63556, 108655, 108065, 77790, 61842, 32112, 34447, 164071,
    272447, 139156, 261756, 237905, 139305, 75618, 232750, 148038, 254363, 65414, 196549, 287653,
    137549, 170006, 203757, 184375, 176555, 176560, 200752, 266957, 112788, 307803, 24217, 246673,
    160292, 297052, 209361, 298155, 125942, 200933, 88601, 233483, 113169, 226302, 194979, 92045,
    43683, 244477, 67229, 296301, 170736, 215331, 304458, 290014, 300910, 181325, 181333, 170978,
    113988, 140663, 245088, 276216, 253688, 306316, 155975, 187879, 90239, 255700, 266239, 156025,
    44872, 173292, 117909, 167772, 307642, 279390, 207790, 307526, 212299, 291781, 221470, 270899,
    69506, 74384, 19740, 69642, 25160, 58785, 165398]
private theorem eq35 : m19 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (4, 1, -1) (0, 1, 1) c35 =
  m35 := by decide +kernel
private noncomputable def c36 : List Nat := [8094]
private theorem eq36 : m35 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 3, -1) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [51544, 28303, 51565, 58965, 25304, 59261, 141153, 115815, 69, 8406, 8264, 85091, 277650,
    228193, 224055, 58985, 47955, 92306, 184932, 59054, 26019, 136220, 249729, 52520, 279481,
    59008, 76741, 20964, 33574, 49905, 32340, 240059, 123603, 85327, 256868, 203185, 59162, 94453,
    76141, 189018, 276697, 102635, 71730, 8340, 115920, 8753, 231905, 28731, 75055, 27577, 52427,
    52507, 21272, 253526, 30022, 145514, 96258, 22221, 138500, 228962, 229361, 183775, 307573,
    482, 218173, 21211, 198624, 145544, 92708, 9198, 9251, 21101, 224257, 219310, 108900, 141266,
    77064, 180259, 94483, 281587, 137306, 11114, 74941, 169520, 30052, 129359, 30157, 146906,
    181002, 86439, 169596, 62158, 206144, 93747, 41755, 146368, 97590, 271908, 203446, 211930,
    61779, 56054, 71646, 12984, 214560, 197704, 306398, 307809, 305996, 159765, 159824, 79490,
    303086, 66161, 305405, 193065, 113492, 180859, 136493, 170972, 285702, 278835, 195931, 92671,
    171361, 307838, 231869, 188912, 101616]
private theorem eq37 : m35 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 1, -3) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [204275, 28303, 51565, 58965, 25304, 38711, 92329, 154025, 76652, 141153, 173473, 47608, 8406,
    8264, 39193, 27334, 85091, 70127, 212071, 58985, 47955, 59178, 38852, 32887, 59008, 168719,
    39776, 20282, 26019, 142211, 95988, 76741, 8340, 156677, 240059, 95698, 198420, 85327, 50801,
    123603, 28731, 48474, 1193, 76000, 76141, 52520, 256868, 232, 33216, 115920, 60469, 155081,
    75055, 143753, 33574, 171893, 152223, 13780, 81143, 482, 71056, 21270, 204135, 9198, 75114,
    109358, 224257, 219310, 71730, 108900, 141266, 221707, 110521, 281574, 61984, 96309, 186029,
    27860, 116294, 75446, 83586, 169592, 138639, 206144, 166578, 13471, 236190, 117362, 121795,
    97590, 211930, 307573, 214560, 164314, 306384, 159765, 66161, 242904, 121865, 247414, 278835,
    171361, 162654, 307672]
private theorem eq38 : m35 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 3, -3) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [8094]
private theorem eq39 : m35 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (8, 1, -1) (0, 1, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [35101, 51544, 74556, 207113, 115853, 20211, 69, 27269, 27322, 27334, 110, 33410, 126, 39193,
    35144, 203156, 168017, 70078, 49951, 59054, 224055, 25498, 75897, 213921, 272308, 49445,
    49478, 8485, 79673, 31791, 207904, 49905, 36389, 32680, 20440, 185614, 104141, 45742, 288304,
    93014, 59378, 59406, 198548, 122000, 104425, 104440, 157491, 79263, 244568, 108743, 1504,
    198719, 107501, 76001, 36600, 100596, 249772, 950, 39883, 91369, 92826, 74815, 59811, 116135,
    21684, 59877, 119778, 107480, 21093, 9498, 85343, 222676, 82450, 228308, 48596, 214167,
    203290, 243875, 35194, 76112, 253526, 31920, 180753, 10001, 279985, 38738, 85555, 163200,
    1287, 33239, 21524, 71077, 74826, 230828, 26078, 76017, 85360, 70704, 95269, 221590, 145528,
    198693, 154358, 76955, 27395, 203263, 94470, 151088, 9062, 137074, 203558, 2315, 257575, 2350,
    80595, 154069, 48028, 10768, 249791, 46264, 93554, 156852, 83104, 61243, 138911, 165734,
    10876, 206616, 77888, 204159, 172243, 110682, 71129, 154923, 182018, 229523, 116469, 10521,
    46086, 11835, 100554, 224398, 39866, 9126, 83103, 22221, 138500, 205907, 86172, 259310, 53009,
    124612, 213673, 2402, 217270, 71929, 48826, 181961, 112076, 269265, 228901, 219598, 11858,
    111375, 280469, 278090, 157959, 116546, 41313, 117134, 4936, 230514, 117245, 232562, 235085,
    157002, 12574, 121795, 14006, 83851, 168872, 124528, 97603, 223618, 185980, 87129, 22889,
    287540, 62974, 122661, 96925, 166615, 208131, 151465, 157814, 34035, 27813, 119795, 71962,
    208170, 199781, 72014, 22570, 103188, 185159, 86439, 169596, 189235, 212614, 97148, 158061,
    97210, 230759, 112295, 182146, 86544, 224642, 236072, 40735, 204328, 246294, 13539, 62782,
    152545, 86718, 22826, 41012, 249911, 245044, 145928, 96791, 256301, 12761, 257282, 146584,
    130884, 175768, 169154, 224689, 50341, 12926, 185204, 83906, 138893, 112056, 71951, 119168,
    112143, 224474, 214422, 173989, 303745, 183696, 276724, 182131, 211253, 124666, 137318, 37416,
    199867, 41690, 3750, 104775, 78075, 80708, 55063, 182069, 102111, 30457, 185813, 246259,
    228434, 207452, 151753, 91697, 102160, 145908, 231505, 95387, 72329, 108065, 22900, 163784,
    119270, 54152, 12897, 218266, 146700, 123500, 143672, 64041, 218616, 23755, 97804, 93866,
    87456, 307841, 93900, 200061, 144722, 49150, 307866, 101825, 249995, 221870, 64488, 159153,
    194117, 42048, 307887, 190651, 307890, 307904, 290832, 159359, 225435, 207477, 81338, 307929,
    137465, 292718, 249342, 219990, 167492, 184685, 35369, 283606, 108295, 291019, 203718, 155548,
    204231, 15081, 200646, 106396, 139608, 297014, 184373, 138059, 65871, 206852, 290411, 5899,
    307936, 34576, 73470, 258938, 191946, 200752, 236385, 216675, 289464, 16496, 260457, 197371,
    140620, 170798, 282730, 216701, 170807, 283866, 166006, 251045, 307957, 236403, 167037,
    252968, 299963, 144284, 296570, 278629, 205529, 305589, 251168, 300360, 231129, 307979,
    187489, 185004, 289566, 272949, 137757, 223254, 195597, 307992, 201689, 305675, 303224,
    167052, 140875, 264572, 279952, 263639, 308009, 177736, 308024, 46691, 270375, 293626, 164951,
    294106, 308032, 271137, 280152, 136636, 141003, 177794, 177848, 134684, 255669, 174572,
    180730, 295915, 260959, 57968, 127204, 267646, 268658, 8028, 127260, 255760, 161983, 98995,
    252248, 183118, 90458, 103873, 58367, 268429, 251459, 262814, 165147, 308053, 18347, 18390,
    300164, 308068, 68938, 262918, 305862, 162388, 300183, 190679, 284119, 44930, 249503, 45005,
    308090, 24869, 94096]
private theorem eq40c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [227501, 288763, 184289, 308106, 178257, 128880, 46882, 180037, 162596, 290258, 197891, 284228,
    247734, 303470, 178608, 247768, 273347, 32198, 107220, 74384, 292520, 189694, 288603, 185342,
    267959, 58688, 19929, 308112, 273937]
private theorem eq40c450 : m40c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1)
  c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1) (c40c0
  ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [8094]
private theorem eq41 : m40 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (4, -1, 3) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [8094]
private theorem eq42 : m40 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (4, -3, 1) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [8094]
private theorem eq43 : m40 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (4, -1, 1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [8094]
private theorem eq44 : m40 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (4, -3, 3) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R03.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 29 dirs17 dirs29 (1,2,4) (2,1,1) (0,1,1) R03.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq1
    sp1
private theorem done4 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,-1,-1) (0,1,1) R03.union m3 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,-3,-3) (0,1,1) R03.union m3 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,-1,-3) (0,1,1) R03.union m3 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,-3,-1) (0,1,1) R03.union m3 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done3 : Certified 17 29 dirs17 dirs29 (1,2,4) (4,-1,-1) (0,1,1) R03.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,-5,-5) (0,1,1) R03.union m8 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,-7,-7) (0,1,1) R03.union m8 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,-5,-7) (0,1,1) R03.union m8 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,-7,-5) (0,1,1) R03.union m8 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done8 : Certified 17 29 dirs17 dirs29 (1,2,4) (4,-3,-3) (0,1,1) R03.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done14 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,-1,-5) (0,1,1) R03.union m13 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,-3,-7) (0,1,1) R03.union m13 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,-1,-7) (0,1,1) R03.union m13 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,-3,-5) (0,1,1) R03.union m13 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq17
    sp17
private theorem done13 : Certified 17 29 dirs17 dirs29 (1,2,4) (4,-1,-3) (0,1,1) R03.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done18 : Certified 17 29 dirs17 dirs29 (1,2,4) (4,-3,-1) (0,1,1) R03.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done2 : Certified 17 29 dirs17 dirs29 (1,2,4) (2,-1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done18
private theorem done21 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,7,-1) (0,1,1) R03.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,5,-3) (0,1,1) R03.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,7,-3) (0,1,1) R03.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,5,-1) (0,1,1) R03.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done20 : Certified 17 29 dirs17 dirs29 (1,2,4) (4,3,-1) (0,1,1) R03.union m19 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,3,-5) (0,1,1) R03.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,1,-7) (0,1,1) R03.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,3,-7) (0,1,1) R03.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,1,-5) (0,1,1) R03.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done25 : Certified 17 29 dirs17 dirs29 (1,2,4) (4,1,-3) (0,1,1) R03.union m19 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,7,-5) (0,1,1) R03.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,5,-7) (0,1,1) R03.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,7,-7) (0,1,1) R03.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,5,-5) (0,1,1) R03.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 29 dirs17 dirs29 (1,2,4) (4,3,-3) (0,1,1) R03.union m19 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,3,-1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,1,-3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,3,-3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 29 dirs17 dirs29 (1,2,4) (8,1,-1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 29 dirs17 dirs29 (1,2,4) (4,1,-1) (0,1,1) R03.union m19 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 17 29 dirs17 dirs29 (1,2,4) (2,1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 17 29 dirs17 dirs29 (1,2,4) (4,-1,3) (0,1,1) R03.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (1,2,4) (4,-3,1) (0,1,1) R03.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 29 dirs17 dirs29 (1,2,4) (4,-1,1) (0,1,1) R03.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (1,2,4) (4,-3,3) (0,1,1) R03.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 29 dirs17 dirs29 (1,2,4) (2,-1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,0,0) (0,1,1) R03.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done19
    done40

theorem complete : Certified 17 29 dirs17 dirs29 (1,2,4) (1,0,0) (0,1,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo3.R03.PosX

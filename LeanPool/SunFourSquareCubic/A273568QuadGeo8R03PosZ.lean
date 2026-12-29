/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R03Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R03.PosZ
/-- Packed bitset 0 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask0 : Nat := sunMask% [
  "8f0f29fe0f089b9b9f0a098f0ff9080a498d0a390a0a2ff85e4f6f5b1df94e6d4cg24/1b19192a2b2bfa09",
  "f8fe4dfc4f598ffa09ff0e0f0caffb2f1a890f8f2f8fc60f8f1f5f9f029f8fffffff030f8f131f9f262fff",
  "46ffef020fffcecfcg20/60f9fffffff222fafffffff1b5fff425f8ffa8f8f622fag15/0f05c66ff4d77f5",
  "7222faeffffff828fd5020f0682fff45e4f64030ff446ff4f8a8f8cg13/60f1f160f44222f37020f041b4f",
  "f4c65fcf2aff2f020f04f2ff2f46cff7cf2f819f1d918b08f28a08808afa808f08818a18c6aa0ff0ffffff",
  "8a0cf2decdc48a0981g13/efc82ca08cfaa6aa38a2881ce4fffcb1f8f8a0caf8a09f5fafaaf8a8881ff0f0",
  "386fc00634c123308a202f8100a08812f08220e0ff0464e64020cf0cecdce020841g13/62a23020800222a",
  "230208004f48f043188f9f19ff131f5522fa6f029f0f4f0f25860c01030813030f81f2f80122088f020807",
  "031ff1ffffff220df1564d658a898bg13/64cf7ffffff322a270208018ef8f9f65ccf1bf91f8a8acd22faa",
  "f02880f0f0f21870d00ffffff322aaf22fa2affffff020822420ff0474e644a0cf0464d44f20811g13/60c",
  "0ff20940322a23060808ce4cf452188f0a080f060c04aafaaf068af11fff03960d00130a123288a012f804",
  "164881121806326ff2575ff59acdf8566d44120910g15/88a1a080f766e6ff2080f5e4cf45318ff1a2cff1",
  "64804f2fa6f9a88891ffff5f7fd51ffdddb1f5dd113fd55135dd3135d53f35ff9575f75135df1575d55ff5",
  "d59g13/77f579f5d513b7ff3ffffff1f5ff1ff5ddf1b5f5f135d5533ff7f33dd594f2f03870c02030f1f03",
  "0c8f13f8020f08c3030802f30ff247cee6030cffffffff030903g13/72a220b08023f3b330308022bfbf24",
  "3388f0b081f070806ffffff23aa231f1f11ff0c000f28120f08c00ffc042f2ab3af28026f2fff6f6e66ffc",
  "cf8ffffff0f2800g15/842ffff002faa238f8a9a0f48f24f188f0f0c0f9f08f52ffa2f2fa801ff8f99b78d",
  "9c13899a5389f893f99813f99917899a13cff857cffc33cff857cddf1fa998g13/78f9a13899a33abfb1f8",
  "9983bcdfb5799bf1b89ff1bab9c33fbff538b991f1f119f1f110f0f520f0f808fff004f4fc50f0f424f4ff",
  "05f4f644f0ff0cfdfcc0f0f80g14/1ff60f4ff02f2f630f0f10ffffffcf9f8f0f0f0fff0f042fff6f1f8f0",
  "fcf8fa9fffffffbff1a8a8f89ffffff46cfcf8a8f8b020ff8dfcfecf2fff8575f5d020f09g13/6ff4f425f",
  "0a223f2bg12/425f8f0a1f4f020f0cf2ff2f56cf5dffaf21868c204f88322eaaa602f8304288ef0288f202",
  "8ff256cefc03fff066ef6646cf64g13/7ac224688f073bb33ffffff0acaf14298af0a88afffffffa2fe2f4",
  "6cc650faf05aefe2203a81202a98022f82002a88982af0f02aff246fe6402fcf0c7ef448aa888g13/6af06",
  "82ae0422aa2b22aa6a2aeaf2ffffff1aa80f22b80422fa2f13b9119f9f99971d15ffffff1b19d1ffffff13",
  "1991575df7133ff1575ff5131dff575d55131911g13/759131319f13b3b331319f55f5ff553599f1b191f1",
  "31f1537fb3f1399f98fff898e8c888ff89a8e98888ef8f88b88f98e888e8acff8ceceec8a8cf8eecfcc9b9",
  "999g24/bbfbbbcfccdc8adffcca9a8f8a88ff8a888caafaaf9a8889ffffff8e8c988b8f9a8a98989afcb8a",
  "a8f99aaaaba8a8ff8cecefcca8cf8decdfcceccdcg13/e889a8a889aaaaabfffffff8ac8ffca98ffcfdcdf",
  "8b889caafabfcefedd1f9f899e1c801bf8921f188a12fa801218a1121882131ff0565eef92fcf0fffffff2",
  "1880g14/1fcf161a8132baa31a18f01a58f052588f9f599f121f8c32ffaf32bab34f4f45870c00034c1222",
  "0c9002fc42060fc10f0c0f020ff0464e64020cf0ffffff020c1g14/71d5302fc0f222fa3f20e40fffcf0ca",
  "9c8f0a4d0f020cf5aafeaf22ae331f1f17979f1b5f5f57131bbf13fb17131b93131f13131ff357ff77131f",
  "ff777f77131b1g14/71b13131b93333b33131b1fffffff539b9f1f3b1fdb9b9fffffff13fb938f0ff986ff",
  "f0830ffa828ff4g12/828ff3a26ff2ffffff8a0ff0c6fff4cfcffcg13/62ff2ffffffa2aff3a20fff8acff",
  "8c21fffffffffa22ff6a3g10/2fff2ff6fe0057fcdf17fc90f7fd5706fc8516fd0f46fff046fe6626fff0c",
  "ffdcc06fc20g13/6fc0226fe2226fe63f6fe660efcf0defe8f2efe2ff6fc442ffe6f86fc010fafc18e8e40",
  "8b88fa33bbf3ffffff67dccd028a52228fff46cefcffffff67ef66028846g14/884286a8c0ffffff028f62",
  "8ac8f846dccf0a884fffffff26fa6ff289414f4f4586fc04ffffff232aa202f800020881aaaaaa0a0ff05e",
  "fe648afff8c66d4f820801g13/79917ffffff222a230208008bc8f842598f0a080f120a0422fa2f13f9112",
  "f0f01ae0f006fcf56228fc422ff202f0f81222f2a222ff2g12/664fc42a0f12g13/6fff2f20f51222f272f",
  "0ff03f4ff1f21faf3a0f4f220f0422ff2faf8f898f8f8d8e8c888f889a9f9f998ef88acfcccf8f888a8e8f",
  "ffcfceec8a8df8eecdcf8a8888g18/ceccccbbbbbb8a8888fac8f8ca98ff8a8c8faa898cfafaaffecccf9f",
  "1f11a7ae22ffffff03088043f800031881230823733fff575f75030cf04f4d45232802g13/7088203ff002",
  "32a230308000bf9ff4398cf0b080f8b888cf3fa2f0388010f8f01a60e1017f9f3060c80g12/aa88fff28ff",
  "0ceceec02ccf0464f4502f800g13/6090353fb11ffffff02080f0a4ff0421f8fffffff13191d22fa2f8a98",
  "89"]

/-- Packed bitset 1 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask1 : Nat := sunMask% [
  "f0f09fe0d089b999b0a098f0af9080a09890a090a0a0ff84e4f6c1b1df94e4d4cg24/1b19192a2b2bfa09f",
  "8fe4dfc4a198ffa09ff0a090c2afb2f0a89090f0f8f860f8f131f9f020f8fffffff020f8f131f9f020fff4",
  "6ffef020fffcecfcg20/60f8fffffff222fafffffff1b5fff421f8ffa0f8f222fag15/0f05860ff4575f57",
  "222fa6ffffff020f85020f0602fff4464f64020ff446ff4f8a8f8cg13/60f06020f04222f27020f040a4ff",
  "4465fcf2aff2f020f04f2ff2f46cff58f0f819f1d918b08928a08808af8808a08818a08828a0ff0ffffff8",
  "a0cf0ce4dc48a0880g13/ef8828a088faa2aa38a0880ce4cffca1f8f8a088f8a08f4aafaaf8a8881ff0f01",
  "86fc0003081202088002f8000208810f0802020ff0464e64020cf0cecdcc020800g13/62a22020800222a2",
  "30208000a48f042188f1b19ff13191522fa2f028f0f0f0f01860c01030813020f81f2f80102088f0208030",
  "20ff1ffffff020cf1464d458a8889g13/64cf7ffffff222a230208018ac8f9f65ccf1bf91f8a888d22fa2f",
  "02880f0f0f01860c00ffffff222aaf22fa22ffffff020802020ff0464e64020cf0464d44f20800g13/6080",
  "ff20800222a230208004e4cf442188f0a080f020804aafaaf0288f11fff01960c0013081212088012f8001",
  "20881120802322ff2575f759a8cf8564d44120800g13/ef88a12080f766e67f2080f5e4cf45218ff1a08ff",
  "12080432fa2f9a88891f5f51975d519bdddb135dd113fd51135dd1135d53f35ff1575f75135df1575d55f3",
  "5d51g13/75d53135d51337f73ffffff1b5df1535ddf1b5d5f135d5533ff7f13dd510f0f03870c02030f1f0",
  "3088f03f802030883030802f30ff2474e66030cffffffff030802g13/72a22030802333b330308022b6af2",
  "43188f0b080f030806ffffff23aa231f1f11ff0c000f08120f08800ff8002f2aa30f08022f2fff6f6e66ff",
  "0cf0ffffff0f0800g15/802ffff002f2a238f88880f48f04f188f0f080f0f08f42ffa2f0f8801ff8f99978",
  "d9813899a13899813f99813f99913899a138ff857cffc138df857cddc138998g13/7899a13899833abbb13",
  "89981bc9f853999f1b899f13899c33fbbf1389991f1f119f1f110f0f120f0f800fff004f4fc50f0f020f0f",
  "f04f4f640f0ff0cfcfcc0f0f00g14/0ff20f0ff02f2f230f0f00ffffff4f1f8f0f0f0fff0f042fff2f0f8f",
  "0f8f8f89fffffff3ff1a8a8f88ffffff464fcd8a8f8a020ff8cecfecf2fff8575f5d020f08g13/6ff0a020",
  "f08222f2bg12/421f8f0a0f0f020f0cf2ff2f46cf4dff8f21868c2003883222aaa202f8200288af0288f20",
  "28ff046ce6402fcf066ef6646cc64g13/688220288f033bb33ffffff0ac8f04298af0a882fffffff22fa2f",
  "46cc650faf01a6ae2203a81202a88002f80002a88102af0f02aff046ee6402acf046ed448aa888g13/6af0",
  "202a80022aa2322aa222aeaf2ffffff0aa80f02a80422fa2f13b9119f9f99971d11ffffff131991ffffff1",
  "31991575d57131ff1575f75131dff575d55131911g13/719131319f1333b331319f15f5df553199f1b191f",
  "13191533fb3f1399f18fff898e8c888bf89a8a88888af8f88a88f98a888a8a8ff8ceceec8a8cf8cecdcc9b",
  "9999g24/bbbbbbcecccc8acff8ca988f8a88ff8a888caafaaf8a8889ffffff8e8c988b8f9a8a88988af898",
  "8a8f99aaaaba8a8ff8cecefc8a8cf8cecddcceccdcg13/e889a8a8898aaaabbffffff8ac8ffca989fceccd",
  "f8a889caafabfceccdd1f1f81961c8013f8921f188012f880121881121882121ff0565eef12fcf0fffffff",
  "21880g13/61f8f121880323aa31218f01a58f052188f1b199f121f8432faaf32baa34f4f45860c00030c12",
  "020c8002fc00020c810f0c0f020ff0464e64020cf0ffffff020c0g14/71d1302fc0f222e23f20c00fafcf0",
  "ca9c8f0a0c0f020cf4aafeaf22ae231f1f13971f13575f57131b9313fb13131b93131b13131ff3575f7713",
  "1ff3777f77131b13g13/71b13131b13333b33131b13ffffff531b9f1b1b1f9b9b9fffffff139b138f0ff18",
  "6fff0830ff2820ff0g12/820ff2a22ff2ffffff820ff0c6fff4cecffcg13/60ff2ffffffa22ff3820fff8a",
  "4ff0c21fffffffffa22ff6a2g10/2fff23f6fc0047fc5606fc8057fd5506fc8106fc0f06fff046fe6406fc",
  "f0cefdcc06fc00g13/6fc0226fe2226fe2366fe660efcf046fc8f2efe2ff6fc0426fe2f06fc010f8f41868",
  "c408b88da33bbf3ffffff46ccc5028842028fff46ce64ffffff66ef66028840g13/68842028840ffffff02",
  "8f400ac8f046dccf0a884fffffff22fa6ff288414f4f4586fc00ffffff222aa202f800020881aaaaaa020f",
  "f046fe648afcf8464d4f020800g13/71913ffffff222a230208008ac8f842188f0a080f02080422fa2f139",
  "9112f0f01a60f00674f56220f8022ff002f0f81222f22222ff2g12/664f44220f00g13/6fff2f20f00222f",
  "232f0ff02a4ff0621f8f2a0f0f220f0422ff2faa8f898f8f898e8c888b889a9b99998af888cecccd8a888a",
  "8a8fffceceec8a8cf8cecdcc8a8888g18/ceccccbbbbbb8a8888fac8f8ca98ff8a888f8a888caafaafcecc",
  "cd1f1f11a72e22ffffff03088003f800030881030802333fff575f75030cf0474d44030800g13/7080203f",
  "f00232a230308000bf8ff43188f0b080f8b888cf3fa2f0388010f0f01860c0013f9f3020880g12/8a88faf",
  "20ff0ceceec020cf0464d4402f800g13/6080213f911ffffff02080f0a4ff0421f8fffffff13191522fa2f",
  "8a8889"]

/-- Packed bitset 2 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask2 : Nat := sunMask% [
  "f0f29fe0f089b9b9f0a098f0ff9080a098d0a390a0a2ff85e4f6f1b1df94e6d4cg24/1b19192a2b2bfa09f",
  "8fe4dfc4f198ffa09ff0a0f0c2ffb2f1a890f0f2f8f860f8f1f1f9f021f8fffffff030f8f131f9f222fff4",
  "6ffef020fffcecfcg20/60f9fffffff222fafffffff1b5fff421f8ffa8f8f222fag15/0f05c66ff4577f57",
  "222fa6ffffff020fd5020f0602fff4564f64030ff446ff4f8a8f8cg13/60f1f120f44222f37020f041b4ff",
  "4465fcf2aff2f020f04f2ff2f46cff78f2f819f1d918b08f28a08808afa808f08818a18c6aa0ff0ffffff8",
  "a0cf2de4dc48a0981g13/ef8828a08cfaa2aa38a2881ce4fffcb1f8f8a08af8a09f5fafaaf8a8881ff0f03",
  "86fc002308123308a202f8100208812f0822020ff0464e64020cf0cecdce020841g13/62a23020800222a2",
  "30208000f48f043188f1b19ff131f5522fa6f029f0f0f0f25860c01030813030f81f2f80122088f0208070",
  "31ff1ffffff220df1564d658a898bg13/64cf7ffffff322a270208018af8f9f65ccf1bf91f8a8acd22fa2f",
  "02880f0f0f21870d00ffffff322aaf22fa22ffffff020822020ff0474e64020cf0464d44f20811g13/6080",
  "ff20940322a230208004e4cf452188f0a080f020804aafaaf028af11fff03960d00130a123208a012f8041",
  "20881121806322ff2575ff59a8df8566d44120910g15/88a12080f766e6ff2080f5e4cf45318ff1a28ff12",
  "0804f2fa6f9a88891ffff5f7fd51fbdddb1f5dd113fd55135dd3135d53f35ff1575f75135df1575d55ff5d",
  "51g13/77f571f5d51337ff3ffffff1b5ff1ff5ddf1b5f5f135d5533ff7f33dd510f2f03870c02030f1f030",
  "88f13f8020f08c3030802f30ff2474e66030cffffffff030903g13/72a220308023f3b330308022bfbf243",
  "388f0b081f030806ffffff23aa231f1f11ff0c000f28120f08c00ff8042f2ab32f28022f2fff6f6e66ff8c",
  "f8ffffff0f2800g15/842ffff002f2a238f8a9a0f48f24f188f0f080f1f08f52ffa2f2fa801ff8f99b78d9",
  "c13899a1389f813f99813f99913899a138ff857cffc338ff857cddf1fa998g13/78f9a13899a33abfb1f89",
  "983bc9fb5399bf1b89ff13ab9c33fbff138b991f1f119f1f110f0f120f0f800fff004f4fc50f0f420f0ff0",
  "5f4f640f0ff0cfdfcc0f0f00g14/1ff60f0ff02f2f630f0f10ffffffcf9f8f0f0f0fff0f042fff6f1f8f0f",
  "8f8fa9fffffff3ff1a8a8f89ffffff464fcf8a8f8b020ff8dfcfecf2fff8575f5d020f09g13/6ff4f021f0",
  "a223f2bg12/421f8f0a1f4f020f0cf2ff2f56cf5dffaf21868c200f883222aaa602f8300288ef0288f2028",
  "ff256cef403fff066ef6646cf64g13/7a8220288f033bb33ffffff0acaf14298af0a882fffffff22fa2f46",
  "cc650faf05a6fe2203a81202a98022f82002a88102af0f02aff246fe6402fcf047ef448aa888g13/6af060",
  "2aa0422aa2322aa622aeaf2ffffff1aa80f22b80422fa2f13b9119f9f99971d15ffffff1319d1ffffff131",
  "991575df7133ff1575ff5131dff575d55131911g13/719131319f1333b331319f55f5ff553199f1b191f13",
  "1f1533fb3f1399f18fff898e8c888ff89a8a98888af8f88b88f98a888e8a8ff8ceceec8a8cf8eecfcc9b99",
  "99g24/bbfbbbcfccdc8adffcca9a8f8a88ff8a888caafaaf9a8889ffffff8e8c988b8f9a8a98989af8b8aa",
  "8f99aaaaba8a8ff8cecefc8a8cf8decdfcceccdcg13/e889a8a889aaaaabfffffff8ac8ffca98ffcfdcdf8",
  "b889caafabfcefedd1f1f81961c8013f8921f188212fa801218a1121882131ff0565eef12fcf0fffffff21",
  "880g14/1fcf121a81323aa31218f01a58f052188f1b199f121f8432ffaf32bab34f4f45870c00030c12220",
  "c9002fc42020fc10f0c0f020ff0464e64020cf0ffffff020c1g14/71d5302fc0f222f23f20e40fffcf0ca9",
  "c8f0a0d0f020cf5aafeaf22ae331f1f17971f135f5f57131bbf13fb17131b93131b13131ff357ff77131ff",
  "f777f77131b1g14/71b13131b13333b33131b1fffffff531b9f1f3b1f9b9b9fffffff13fb138f0ff186fff",
  "0830ff2820ff4g12/820ff3a22ff2ffffff820ff0c6fff4cfcffcg13/62ff2ffffffa22ff3a20fff8acff8",
  "c21fffffffffa22ff6a3g10/2fff27f6fe0057fc5f17fc90f7fd5706fc8516fd0f06fff046fe6626fff0cf",
  "fdcc06fc20g13/6fc0226fe2226fe63f6fe660efcf0defe8f2efe2ff6fc442ffe6f06fc010faf41868e408",
  "b88fa33bbf3ffffff67dcc5028a52228fff46cef4ffffff67ef66028846g14/884202a840ffffff028f628",
  "ac8f846dccf0a884fffffff22fa6ff289414f4f4586fc04ffffff232aa202f800020881aaaaaa020ff056f",
  "e648afff8466d4f020801g13/71917ffffff222a230208008bc8f842198f0a080f120a0422fa2f13f9112f",
  "0f01a60f006f4f56220fc422ff202f0f81222f22222ff2g12/664f44220f12g13/6fff2f20f51222f272f0",
  "ff03f4ff1f21faf3a0f4f220f0422ff2faf8f898f8f8d8e8c888f889a9f9f998af88acfcccf8f888a8a8ff",
  "fcfceec8a8df8eecdcf8a8888g18/ceccccbbbbbb8a8888fac8f8ca98ff8a888faa898cfafaaffecccf1f1",
  "f11a72e22ffffff03088003f800031881230823333fff575f75030cf0474d45232802g13/7080203ff0023",
  "2a230308000bf9ff4318cf0b080f8b888cf3fa2f0388010f0f01a60e1013f9f3020880g12/aa88fff20ff0",
  "ceceec020cf0464f4502f800g13/6090313fb11ffffff02080f0a4ff0421f8fffffff13191522fa2f8a988",
  "9"]

/-- Packed bitset 3 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask3 : Nat := sunMask% [
  "ffffefffffff9bdfbfbaebafdffdddfaebff9afbfeafeffefecfeg57/dffcfffffffad9ff8fffccffffaff",
  "aebafbg17/37ffaffffffff70fff171f9ffffffffeffefffffffffcg23/bg21/1f5g10/eafcg31/d77fff3",
  "33g10/7cff59b9ffe8ffffc7ffff5ff0g29/9g15/13fff73b7g15/0ffff4ffffffeg10/bffffff8bcaffbf",
  "aaabbbffbbfffff99ffaffafcff8ffffffff8ffaffcfefdfdffdg13/effeffa8befffffff9bfbbg13/ce8e",
  "fffffbfdfefffffabfabffffeffffffff3ff7f33fffb9bf9fffff8f93ffa72ffffff7fff77fffff1fffdce",
  "fefef5g13/efaeff3f9ddffffff57f971dffbfdffffffdff9fffffffff2ff6ffbffff6ffff7fffffff36a3",
  "f333feffbffbbf22eff3e2abfaffffbffffffff2fff7f7f67eeg17/eeeg15/3fbb3g15/bffaffaeff6ffaf",
  "ebeeffffff67g30/7f6ef6ffefff6fef76ff6ff67fff66ff7ff7g14/ee6fffff66ffffff7fff7fefeffeg1",
  "2/6ffeeeffffefeffeg21/aaaaffbfb9fffcefffa3a3fffefffff7fffffcfffff6f6ffeg23/a0f0fffffff",
  "fbfb3g15/aefffffa8ffbff7fffffff7ffff7g18/dffdffff7ff7d77d77fffffdffff7dff7ff5ff7f7g23/",
  "7fff7f75g12/7g17/5ffffdg12/7fff73ffffffdfffbf7f3fbfdbf9ffff7dfff33b33fffffb7fffffffbff",
  "fffffff5f7ff7g14/bb7fffbb1g25/dbb9g16/bbfb7ffff3ffffff4f68ffffaafbdfff9dff2af3ff3edbef",
  "efff6ffff6g14/7ff5g15/8cfffff84ffffffdffbfbff5bffffffffcfcccfdffaffffffafffbfbg13/9fff",
  "ffffbbfffffbfffffbff9fbbff9g23/dg19/bfffffbg12/bffbg17/dg14/bg162/3fbbbfbg13/9bbf9fdff",
  "fffffdfffffffff7fdf5f77g20/5ff35g29/dfffbfffbff3g14/63ffffff5fcc7f7feee7bbfbbbf388ffff",
  "ffff9fcffbg11/97fef6g22/ceff7fff5g12/1bcbfdg19/3ff2fffeeff2fff77ffffff03e9ff33fbb3bff9",
  "f9f6efff92af1fefeffef7ff64fffff0ffef66cefffcg19/2af44g12/2aebffffffffdeedff2ff98ff6ffe",
  "fffbbbfbffffbg12/bbbffbfffffffff9fddffdff9fffffffdffdff9fffffddffdfdffdg14/d9dg19/dfdf",
  "ffffffffdbf9dfbg14/bfbaffffbffffffcffcffbefafbdffbf9ff88f9dfdcfe9fcff8eeceffffcfffffcf",
  "fedfdffdg30/dffffd8adg22/efffffaaafbg12/9fefffbfbag10/8fffbfaaffffeg11/bfffffcg23/a8ff",
  "ffa9g14/9fcfffffffffdfdcfffff8g11/eff3ffffbffffff1bfbbf7f3bff9bff9ff31bf7131bd39ffffb7",
  "75ffffffffbfffffff75ff7g19/71b97ffffff5bfff3fb5fffffffffdfdbdf1ffffff3ffbffbbfbbefffeg",
  "13/bebffbdffddbfebffbbfbcdg12/dfffefcffffffeefeg16/bg16/bfff9fffffcfffffffaffcf9ffcfdf",
  "bffffeabefb3g17/33bfffbffbbff3fbf33fbfbfbffffb77ff77g12/7g24/7fbbfffffff33ff3g15/bbfff",
  "ffbfffffffffbffbbg12/8fefffbfag15/9fafffbffffbffffffff6fffffffffcffffdg36/8feffcg12/af",
  "fff6g24/57feff3ffffbfffffff6fef516fffffffffaeffef7g12/eefeg21/6fff6fffffff7fff77ffffef",
  "fffffeefefffffefdffffffeefeff3g11/9fc8ff3fbbf7ffffffffdcfd1f8a56afcfff7feefcffffffffef",
  "664fdeg16/88cffffddcffffff1fff779fdbfdffffffcffacg11/6g26/72affbfffbffe0fffbeaabfdffff",
  "f7efeg10/6f7fdf5g17/997g13/17fb3fffcbffffffffeebaff5ffeffffff3ffffbbg13/6fef7f32afefbb",
  "fffbfffff3322ffabffffbg18/eefffeg13/efffffeefffffffff3ffff33f6g11/afefffffbef2ff3fefff",
  "ebbg11/dfddffbfbffbfff99bffffff9f9d9bdfdg11/9ff9ffdddfdfdg23/ddddfffffffbfbfffbdbfdfff",
  "fffdf9ddffffb9ffbffbg12/7g12/333bf7dbf9fdf319f53f88ffffffff775ff5ffffffff6ff7fffef6g14",
  "/c8fff7fff4ffffff1fffff0bfbg14/affaffffffffebbeffffff7bg12/767eg22/dff9eeceffffdff97f6",
  "f5ff6feg16/995g13/3ff93feafffcg12/7ff99df3ff3feababb"]

/-- Packed bitset 4 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask4 : Nat := sunMask% [
  "ffffefffffff9bdbbfbaebafdffdddfaebff9af9feafeffefecfeg56/ecffcfffffffac9ff8fff8cffffaf",
  "faebafbfffeg13/36bfaffffffff70fff171f9ffffffffeffefffffffffcg23/bg21/1f5g10/e8fcg31/d7",
  "7fff332g10/7cff59b8ffe8ffffc7ffff4ff0g29/9g15/13fff53b7g15/0ffff4ffffffefeffffffffbfff",
  "fff8bcaffbfaaabbbffbbfffff99ffafeafcff8ffffffff8efaffcfefdfdffdg13/effeffa8befffffff9b",
  "fbbg13/ca8efffffbfdfaffffeaafabffffefffffff73ff7f33fff39bf9fffff8f93ffa72ffffff77ff75f",
  "ffff1fffdcef6fef5g13/efaeff3f955ffffff13f971dffbfcffffffdff9fffffffff2ff6ffbffff6ffff7",
  "fffffff36a3f332faffbfbbbf22aff322a3faffffbffffffff2fff7f6f67eeg17/eeeg15/3fb33g13/bfbf",
  "faffaeff2ffafeaaaffffff67g30/7f6ef6efeffe6f6e66ff6ef67fff66ff7ff7g14/ee6fff6f66ffffff7",
  "fff7fefeffeg12/6ffee6ffffefefeeg21/aaaaffbfb9ffecefffa3a3fffefffff5fffffcfffff6f6ffeg2",
  "3/a0f0ffffffffbfb3g15/aefffffa8ffaff6fffffff7ffff7fffffffffdffffffffdffdfdf77ff7577d77",
  "fffffd777f75ff7ff57f7f7g23/7fff7f75g12/5f7g15/5ffff5g12/7fff73ffffffdbffbf7f3fbfdbf9ff",
  "ff7df7f33913fffffb77ffffffbfffffffff577ff7g14/bb7ffb391g25/dbb9g15/bbbfb7ffff3ffffff4f",
  "68ffffaafbdfff9dff2af3ff2892efefff6ffee6g14/7ff5g15/8cfffff84ffffffdffbfbff4bffffffffc",
  "fcccfdff8ffffffafffbfbg13/9ffbffffbbfffffbfffffbff9fbbff9g23/dg19/bfffffbg12/bffbg17/d",
  "g13/bbg159/bff3fbbbfbg13/9b9f9fdfdfffffdfffffffff7f5f5f57g20/5ff35g27/dfdfffbfffbff3g1",
  "4/63ffffff5fcc7f7feee7bbfbbbf388ffffffff9fcffbg11/17fef6g22/ceff7fdf5g12/1bcbfdg19/3ff",
  "2fffeeff2fff67ffffff03e93f33bbb3bbf9b9f6efff92af1fcfeffef6ff64fffff0ffef46cefffcg19/2a",
  "f04g12/2aebfeffffffdeedff2ff98ff6ff6ffbbbbfbffffbg12/bbbbfbfffffffbf9f9dfddff9fffffffd",
  "ffdff9fffffdddfdfdffdg14/d9dg19/dfdffdffffffdbf9dfbfffbffffffffbbbfbaffffbffffff8ff8ff",
  "bebafb9ff9f9fb88f9deccfe8fcff8eeceffff8effffcffedfdffdg30/dffdfd8adg22/efffffaaafbg12/",
  "9fcfffbfbag10/8fffbfaaffbfeg11/9fffffcg23/88ffff89g14/9fcfffffffffdfdcfffff8g11/eff3ff",
  "ffbffffff1bfbbf3f3bff9bfb9bf31bf3131b939fdffb775ffffffffbfffffff75ff7g19/71b97ffffff1b",
  "fbf3fb5fffffffffdfdbdf1ffffff3ffbffbbbbbefffeg13/babefb9bfddbfebff99fbcdg12/dfffefcfff",
  "fffeefeg16/bg16/bfff9fffffcfffffffaffcf8ffcfdfbffffeabefb3g11/7fffff33bfffbbfbbff3bbf3",
  "3fbf3fbffffb77ff77g12/77g23/3bbbfffffff33ff3g15/bbfffffbfffffffffbffbbg12/8fefffbfag15",
  "/9fafffbffffbffffffff6fffffffffcffffcg36/8feffcg12/affff6g24/57feff37fff3fffffff6fef51",
  "6ffffeffffa6ffef6g12/66feg21/6fff6fffffff7fff72efffeffffffeefefffffefcffffffeefeff2fff",
  "f7ffffff8fc8ff3fbbf7ffffffffdcfd1f8a56afcfff6fcefcffffff7fef664fdeg16/884ffff9ccffffff",
  "1fff779fdbfdffffffcff8cg11/6g26/72abfbfffbff60fffbeaabfdfdfff7efeg10/6f7fd75g17/997g13",
  "/17f93fffcbffffffffeeaaff5ffeffffff3ffffbbg13/6fef7f32afe7bbfffbfffff3322ffabffffbg18/",
  "eefffeg13/efffffeefffffffff3ffff33f6g11/afefffffa6f2ff2fefffabbg11/dfddffbfbffbfff99bf",
  "fffff9f999b9fdg11/9ff9ffdddfdfdg23/ddddfffffffbf9bffbdbfdffffffdb9ddfbff99dfbffbffffff",
  "fbffff7g12/333bf7dbf9fdf319f53f08ffffffff775ff5ffffff7f6ff7f77ef6g14/88fff7fff4ffffff1",
  "ff9ff0bfbg14/affafeffffffebaaffffff7bg12/766eg22/dff9eeceffffdff97f4f5ff6feg16/995g13/",
  "3ff93faafffcg12/3ff99df2ff3feababb"]

/-- Packed bitset 5 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask5 : Nat := sunMask% [
  "g14/dg37/eg57/dffcg16/ccg31/7g11/75g29/dg45/7f5g10/eg35/77g16/7dff5g11/efffff5ff5g29/d",
  "g21/7f7g15/effffcg26/dg20/dg26/dg22/eg35/efffffffffdfeg63/7fffffdffffceg25/7g14/7fffff",
  "fdg19/6ff6g20/7fffff7ffefffffffff7g23/7fff7fff67g19/eg21/7g18/efffeff6ffeg60/6ffffff7f",
  "ff66g22/7ffffff6g10/7feffffeg12/6ffffeg31/effefffffffffdg17/7g11/7f6g27/7f6g35/cfffff7",
  "g39/7g14/dffff7fff7ffdg28/7fff7f77g12/7g17/7ffffdg44/7g55/7fffff7g61/6f7g27/eg45/cg21/",
  "7g13/eg11/eg311/7g71/5ff77g40/7g24/dfffffffe7fffffff7dg11/dg15/7fffeg23/eff7fff7g14/df",
  "fdg19/7ff6g19/6g10/7g29/4g10/e6g28/e6g30/6fffcfffffeg451/7g113/7g36/eg11/eg75/dfffffcf",
  "ffffffeffeg13/eeg23/7g11/7fff7g13/7ff77g102/eg43/7g69/effffeg43/6fff5g17/7g37/7fffeg11",
  "/77ffffeffffffeeg16/eeg39/dffffffffdffffffffcg10/eg23/effffffeg10/7ffffffdffffffefffeg",
  "11/6g38/e5g16/eg12/7f7g21/dg19/7fffdfffffffffeeg34/6fff7fffffeg12/7g71/77f7g13/effffff",
  "ef6ff7fefffeg114/dg16/dg44/7g17/75g35/dffff7g16/7g54/eg36/dfff7f7f5g21/df7g17/7feg17/7",
  "fffdff7ff7feeffff"]

/-- Packed bitset 6 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask6 : Nat := sunMask% [
  "g16/bfbfebg10/ebffbffbg83/bffafffeeg10/eg19/37ffaffffffff72fff373fbg11/eg33/bg21/7f7g1",
  "0/eag34/77fffbbbg10/7eff7bbbg14/7ffag29/bg15/bbffff7f7g15/2ffff6g25/bffffbffffbg12/bg5",
  "4/bg10/bbg16/eeg35/7ff7f3ffffbfffffffffbff3ffb7g18/3g25/effeffbfbg11/b7ffffbg11/bg34/6",
  "aff333fefffffffff2eff3f3bg16/afff7f7f77g37/bfbb3g15/bffaffaeg63/eff6fffff77fff77g22/7g",
  "17/7fefeffeg12/7ffeeeffffffeffeg21/aaaefffffffffeefffb3b7fffffffff7g11/7f7g26/bafeg27/",
  "aeffffffeg45/7ffff7ff77g10/7ffffff7g28/7g19/7g17/7g37/3fbfffffffff7ffff73f33g14/bg29/b",
  "b7fffbbg27/bbbg34/6fffffeg17/3g14/eg33/beg31/efeffffffbg34/bbg11/bfffffbg46/bg18/bg198",
  "/7fbfbg15/bfbg87/bg32/e7f7ffee7fffffff3fag26/7fff7g22/eeg19/bg32/eg16/ebff3ffffbg12/bf",
  "bg13/eeg38/afeeg26/efff2ffbag172/effbefafbffffffffaag74/ag30/efeg164/7fbg10/73fff373g1",
  "0/77g41/bg33/3g36/ebffbfffffffeffffffbg64/bfffbg13/affffbg11/eeg22/37bg10/3fbf73fbfbff",
  "ffffff7ff77g39/bffffffffbbff3g22/bg34/bg17/bg17/eg69/effffeg27/effbg12/6fef7b7g13/ef7g",
  "41/eg11/7fffffeffffffeefeg14/eefeg16/effffffff7g16/77ffffffffeffeg41/eg10/77g56/aaffff",
  "fffffeag16/efeg34/bg23/efffffffffeebafffffeg28/ef7f3fffeg12/7337g53/efffffffffbffff73f",
  "7g11/afffffffbeffffffefffeg37/bfbffbg17/bg43/bfbfffffbg10/bffffffbg32/3f3bf7g12/3fbbg1",
  "0/7ff7ffffffff7ff7g36/bfffff2ffbg14/effeg11/eg20/767eg37/b7f7g23/bbg14/bfffbfeffffeg12",
  "/7ffbbfffffffeefeff"]

/-- Packed bitset 7 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask7 : Nat := sunMask% [
  "g12/dbffbfffffffdfffddg83/dfffffffbffffdfffddg120/dg47/d7g17/7fff5g17/5g48/dg23/dffffd",
  "g25/bg11/bfffbfffff9g95/dg25/3ff7ffffffffbfffffffffbg16/77g53/bg25/7ff7ffbg17/3g15/bf3",
  "g32/77g40/bbg25/7fffffbg57/7g10/77g22/7g83/dg65/9g35/9fffff7g42/7g16/7g35/7g37/dg33/bf",
  "ffffffdbg68/9g25/dbg21/bg12/dg11/dfffddfffffbg52/dfffff9dg11/bg34/bg377/5g80/bfffbf3g2",
  "7/dg35/dg17/dg19/7ff7g19/dbg15/9g19/7fff5fffffdffff77g25/bffddg24/dfffffffff9ff7ffffff",
  "ffbg397/dg11/dg51/dffffff7g58/dg12/bg35/bg24/dfffdbfffffbg17/dg53/9fffffdfffffffbffffd",
  "ffffdfffffffbg35/3fff3g13/7ff77g40/bg11/bg32/bffbbg12/dg143/dg18/7fff7g17/7g125/dg17/d",
  "g10/7g30/dg17/dg22/7g71/7g23/7g13/dfffbg19/dg15/bg17/7g18/3g71/bg22/bfffff7ffffffbg169",
  "/bfffffbg76/dg30/bg63/dffff5g23/7g17/bffffffdg16/ddf7ff7fffffbb"]

/-- Packed bitset 8 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask8 : Nat := sunMask% [
  "g12/bbdfbfbbfbbg13/9bfbg10/dg62/dg12/9fffdg13/bg17/bfffbfffffffff9fff979f9g21/dg45/9g1",
  "3/bg34/77fffbbbg10/7dff5db9g14/5ff9g45/9fffffbf7g15/9ffff7g24/bfdfffbfbg14/d9g19/9ffff",
  "fdfffdffffdg20/bfffffffff9g17/dfbg34/7ff7fbg14/9fbbffb73g17/1fffddffffff5g15/bg14/dfff",
  "fddffbfdffffffdff9fffffffff7ff7g20/37bffbbbg10/3bfffbfbg17/bfffffff77g39/bbbg15/bfffff",
  "ffff7g14/77g32/7ff7g11/7fffff7ffff77fffff7g16/7g75/bbg10/dfffffbb7fffffffff7fffffdg34/",
  "b9fdg10/bg16/bffffffbdfffff7g12/7g26/7fffd77df7g10/7dfffff7ff7f7g23/7ffffffdg30/dg21/7",
  "3g14/bfbfffffffff7dfff73f33g14/bfffffffffdffff7g16/7fffbb9g25/dbb9g25/bffffffff79ffffb",
  "bfbfffffffffbf7ffbffbg11/7g17/5g15/9dfffff9dffffffdffbfbfffbg17/bg35/bg11/bff9ffbg26/d",
  "g38/bffbg17/dg179/bfbfbg13/9fbf9g47/5fffdg29/dg25/73g25/39bg25/9g35/dg12/9ffffdg19/7ff",
  "7fffffffbffff7ffffffbff9ffbbfbfbg12/93ffdffffffff7fff5fffff1ffffffdffffdg22/ddg24/dfff",
  "ffbff99ff7g15/bg12/bfbffbfffffffff9fdfffdg10/dffdff9fffffdffffffffdg14/d9g20/dg11/dbf9",
  "ffbg310/bfffffffffbbfffbbg10/9bffff1ff3fffffff75g16/7fff7g20/9b9g12/bff7g12/bfffffffff",
  "7g30/bffbffffffffbffbffbg14/dg53/9fffffdfffffffbffff9g17/bg17/bfbg10/3fbf3bfbfbg52/bbf",
  "ffffffbfffbg15/bbfffffbg34/bg15/dfbg27/dg64/7g25/7ffffbg12/7fff597g15/7g105/dg16/ddfdd",
  "fdf57g11/dg39/dddffffffdg10/dg22/7g27/bbg10/1fffbfbbbg21/7f7fdg19/997g13/dffbbg15/bbff",
  "dfffffffff7g23/7fbg16/3bf7ffbg60/bffffbff7g11/bfffffffbfffff7fffffffbg13/ddg20/9f9d9bg",
  "17/bffdfdfdg38/bfffffbfdffffffdf9dfffffb9g44/bfbfdbffbg47/bg14/9fffff9g17/bffbg18/7bg4",
  "4/dfffffdff9ff7f5ff7g18/9f7g13/bffbbffffffdg16/dg13/"]

/-- Packed bitset 9 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask9 : Nat := sunMask% [
  "ffffa9ffcf8dbfdbbf8fc98fffffffafc9afaff99affffffffcfefffdff9fffdddg26/d99feffbabffc9ff",
  "fffffccfdfcfffffff8fdfcfffffffdffdef9f2f9fd64f8f3f5fff9b9fafffffffbf0f8fbb9f9g11/eff6f",
  "fffdfdfdg20/68g21/1f7fffdedfcffaaf9ffbbfbg19/d76ff5f77f77abafafffffffc7cfd5ab9f9efffff",
  "fff4f64f38ff45fff5g20/71f7fffcfcc6f6f778b8f0f3f7ffdc75fcf6bff3f07dfag13/efbf89bf9f99ab",
  "dffaaf9ff9ffffffafffa9aa9fdg21/dfdfbbdff9g16/effadfcffeffafaebf8fefffffefdfcfea9ffffe9",
  "g10/effcfffcfffb6fd4567cd76bb9defffffff0e89c1g14/cfeef39ff1dfdddf33fbf1g13/6eb6fffffff",
  "26bb63cecd4f4febf4cfdfcfdf99ff139f5g13/6f2fffbf2e63af6a33abafafffffffa2aaafaaafbg14/6a",
  "fff777f77bfabfbg13/66effffffff362aa7ab6a2faffafff7ffff7bfbffaabaeg10/effffaf33f7afbbff",
  "ffffbeaag14/aeaafaffffffffef76feaef277ff77ffbbf3g13/6ae7ffeebfeb6aa3fbffbffefeefe7ffff",
  "feeaabf76feffffffffeefeff9fffdffe8fcfbbcaffbaaaefffffff9fcadfba9adg14/acfffdfffdfdffbg",
  "21/acbcffeeeeffa8bdfdfeeffffdffffaaeff9fdacg13/1ffff5fffffffffdfb9ffdd9ffffffbf7ddfbbf",
  "ddbfffffff7ff7df3fff3f77f7g20/77f7fffffdd3f7ff3ffffff3f7fffffffdf5b7f5ff3ff5g10/ddddfe",
  "fcf97fc03b34fff9b8cafffffffdf4cc7bf8fbbfffffff7cffffb8effffffff9f1bf3g14/3b7fffc99fbfb",
  "bb3g14/7fffdb191f9f98ag10/eef9f9f99ff0cf1aff8bf8f98c9ffffff2f2ab7afeffbfffffffffe66g12",
  "/1f2af0g15/86fffffffffaf278f8a9fffffff4f5fef4f0c1f9f99g11/ddfffcfb9f78d9fbbcffadb8dfbf",
  "fffff93fddbbffd9afffffff7cffcf3cff8d7dddf9faff8g13/78fffffcd9eb7affbff8d9fbfefffd7dfff",
  "dbfdff9fbf9fffffffdfffddff1f13ff7f33ff5ff3ffbf9bg14/9ffbffffffff5ff7ff9fffffdfdfff1ff3",
  "g14/1g11/7f73ff1g11/dfdfff1f1fffff1g11/dfcfcfebg10/7e8f8fcbg12/afafdbffffffffcfeefffff",
  "a5f5f5f3f1ffbg16/6fffdfcf6f3febg12/5f5fdf7f1fff6fdf4g11/dfffff21deceed6ff833aeeaafffff",
  "fff28fefafaffafffffff6cefcf3fff077ff7f56cff4g14/aceffec9fc77fb3fffffff8febfdd6dfef4af8",
  "g14/cefcfd0fafddbeffab23e9bf8aadfbffffff42a9a9aaafdffffffff7ffecffffffd7ffffdaabf8g13/",
  "6efffffef8c26abebffebef2febffffffff5eeffffab98fffffffdffddf9f9f99g12/9f99d9ffffff9f999",
  "9ffddg10/dffdfb9fffdfddddfb9bf9g14/d9ffffffffbfbfbfffffffdffffdffdfffdfd99f9b9fdffffff",
  "fdffffd8ffff99efcf9affefe8e98fbffffff9b88f9eedcfeg13/a8ef9ffdffd9b9bfdg24/bffbfbcfceff",
  "8ffffccedfffdb9g16/efcfdg144/5fdfcdde5ff53fffb69f9f8fffffff9e9fa9bf9fdafffffff65feff6f",
  "ff0fffffff61ff1g19/edf8d36bfa3de1fff7f7ff6567fffdf5f9f169faffffffffeffff4f6f459f2f01af",
  "effefaaf99ffffff062fcfefag10/6ff64faaff8fffffff22g16/73f7fffffff262fa3faag10/effdffa6f",
  "3f0fbfffffffffeeffff1f1f17bf9f9bffffff9b9bffffffff131b93bb9f9ffffffff7ff77f7g10/135bg1",
  "5/71ffffbdb9f373b739b1b1fffffff57dfdfdf3b1ffb9b9fffffffdfffdfdf0ffdd6fff1e3ffffdb9g16/",
  "a8ffbg13/eefffd7fff5ffcg16/62fffffffffe6eff7faffffcfeffcg12/e6bg15/afff2ff6fe01f7fcff9",
  "ffc9dffffffc6ff85bffd9ffffffff6fe67f6fff6dfffddd6feg15/efceffefffefffffffefe6fbffef6ff",
  "ffdfeefefff7fccg13/4fffc5dfcff5efcffeg12/6fdfcdffcfdeffffffffeffcg12/5fcff6g16/6fffefc",
  "cffffffdfcf6fdffffd6fffeg23/cdffffff9efccdffffffafabeffffffffe8cc9aeaafafffffffefeecfe",
  "fff8ffffff9f9bf9g14/99ffffffffaebbebcfccefffeefccedfcfffffff9e9acfffffffdffdddg12/6fef",
  "76aaffefffffff2fffb3aaefbag18/7f7fffbaaffag13/6fffffeffff262f27ffffff3f7ff7f67fef7f2f7",
  "ffbff2fffffffefffefdfcfcddecdcdefccfeg12/cfceefefccdfffffffffeeeefecffcffdfdfdeceg21/e",
  "cdccffffffeeeeefffeefcceffffceccdffefdcffffffffefccfdf1ff1bfaef3ffffff9f9bf9g12/afaafb",
  "ffffffff5ff7ffffff5f5ff5ffaaf2g14/1ffffffffc2f3af38f0fff0ffbff4fdfffef2aff8f9ag11/eff4",
  "f9f0df6fefbffffffcedcg27/edeeff2def8577f5df2fag15/7196ffbfbddffffffcff80f4f7ffc465fcff",
  "fffff53991fffffffcefccd"]

/-- Packed bitset 10 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask10 : Nat := sunMask% [
  "ffffa9ffcf89bfdbbf8fc98fffffff8fc98faff99affffffffcfefffdff9dffdddg26/d99daffbabffc9ff",
  "fffffccfdfcfffffff8fdf8fffffffdffdcf9f2f9fd60f8f3f5fff9a9f8fffffff1f0f8fbb9f9g11/eff6f",
  "fffdfdfdg20/60g21/1f7fffdedfcffa8f9ffbbfbg19/d76ff5f77f77abafafffffffc7cfd5ab8f9efffff",
  "fff4f64f38ff457ff5g20/71f7fffcfcc6f6f778b0f0f1f7ff5c75fcf6bff3f039f0fffffffdfffffefbf8",
  "9bf9f99abdffaaf9ff9ffffffafff89aa9fdg21/dfdfbb9ff9g16/effadfcffeffafaabf8fefffffefdfcf",
  "ea9ffffa9g10/effcfffcfff96fd4167cd76bb89efffffff0a89c1g14/cfecf39ff1dfdddf13fbf1g13/6a",
  "b6fffffff26ab63cecd4f4febf4cfdfcfdf99ff139f5g13/6f2fffbf2e23236a33abafafffffff222aafaa",
  "afbg14/2afff777f77bfabfbg13/66effffffff362a27aa2a2faffafff7ffff7bfbffaabaeg10/effffaf3",
  "3f7af33ffffffbeaag14/aeaafaffffffffef76feaef277ff77f7bbf3g13/6ae7ffeebfe36aa3fbffbffef",
  "eefe7fffffeeaabf66fe7fffffffeefeff9fffdffe8fcfbbcaffbaaaefffffff9ecadfba9adfffffffffdf",
  "fffacfffdfffdf9ffbg21/acbcffeeeeffa8bdfdfeeffffdffffaaeff9fdacg13/1ffff5fffffffffdfb9f",
  "fdd9ffffff1f7ddfbbfddbfffffff77f75f3fff3f77f5g20/77f7fffffdd3f7ff3ffffff1f7fffffffdf5b",
  "7f5ff3ff5g10/ddddfefcf97fc03b34f3f9b8c8fffffffdf4cc7bb8f9bfffffff7cffff38effffffff9f1b",
  "f3g13/73b7fffc99fbf3b33g13/77fffdb191f9f988g10/eef9f9f99ff0cf1aff8bf8f88c9ffffff2f2ab3",
  "afaffbfffffffffe66g12/1f2af0g15/86fffffffffaf238f8a9ffffbff4f5fcf4f0c1f9f99g11/ddfff8f",
  "99f78d9fbbcffadb8df9ffffff93fd99bffd9afffffff7cffcf3cff8d7dddf9faff8g13/78ffffbcd9eb7a",
  "ffbff8d9fbfefffd7dfffdbfdff9fbf9fffffffdfffddff1f13ff3f33ff5ff3ff9f9bg14/9ffbffffffff5",
  "ff7ff9fffffdfdfff1ff3g14/1g11/3f73ff1g11/dfdfff1f1fffff1g11/dfcf8febg10/7a8f8fcbg12/af",
  "8fdbffffffffcfeefffffa5f5f5f1f1ffbg16/6fffdfcf2f3f6bg12/5f5fdf5f1fff4fdf4fffffffdfffdf",
  "ffff21decced6ff833aeaaaffffffff28fefafaffafffffff6cefcf3fff077ff7f56cff4g14/aceffec9fc",
  "77fb3fffffff8febfd46dfef4af8g14/cefcfd0faf9dbeffab23e9bf8aa9f9ffffff02a989aaaf9fffffff",
  "f6ffecffffffd7ffdf9aabf8g13/6efffffef8c26ababffabef2febffffffff5eedfff2b98fffffffdffdd",
  "f9f9f99g12/9b99d9ffffff9f9999ffddg10/dffdfb9fffdfddddfb9bf9g14/d9ffffffffbfbbbbffffffd",
  "ffffddfdfdfdf999f9b9f9fffffffdffdfd8ffff99efcf9aff8fa8e98f9ffffff8b88f9eeccfeg13/a8ef9",
  "ffdffd9b9bf9g24/bffbfbcfccff8ffffccedfffdb9g16/efcfdg144/5fdfcdde5ff53fffb29f9f8ffffff",
  "f9e9fa9be9f9afffffff65feff6fff0fffffff61ff1g19/edf8d36bfa39e1fff3f7ff6565fffdf5f9f169f",
  "8ffffffffeffff4f6f459f2f01afeffafaaf99ffffff062fcfafag10/6ff64faaff8fffffff22g16/73f7f",
  "ffffff262fa3faag10/effdffa6f1f0fbfffffffffeeffff1f1f179f9f9bffffff9b9bffffffff131b93bb",
  "9f9ffffffff7ff77f3g10/131bg15/71bfffbdb9f373b339b1b1fffffff57dfdf5f3b1ffb9b9fffffffdff",
  "fdfcf0ff9d6fff1e3ffffdb9g16/a8ffbg13/eefffd7fff5dfcg16/62fffffffffe6eff7faffffcfeffcg1",
  "2/e2bg15/afff2ff6fe01f7fcff9ffc99ffffff86ff85bffd9ffffffff6fe67f6fff6dfffdd96feg15/efc",
  "effefffefffffffefe6faffef6ffffdfeefefff6fc4g13/4fffc5dfcff5efcffeg12/6fdfcdefcfdefffff",
  "fffcffcffffff7fff7f5fcff6g16/6fffefccffffffcfcf6fdffffd6fffeg23/cdffffff9efccdffffffaf",
  "abeffffffffe88c9aeaafafffffffefeecfefff8ffffff9f9bf9g14/99ffffffffaeabebcecccfffeafcce",
  "dfcfffffff9e9acfffffffdffdddg12/6fef76aaffefffffff2fffb3aaafbag18/777fffbaaffag13/6fff",
  "ffeefff262f27ffffff3f7ff7f67fef7f2f7ff2ff2fffffffefffefcfcfcddecdcdefccfeg12/cfcccfefc",
  "cdfffffffffceecfecffcffdfdfdeceg21/ecdccffffffeeeeefffeefccedfffceccdffeddcffffffffefc",
  "cf9f1ff1bfaef3ffffff9f9bf9g12/afaafbffffffff5ff5ffffff5f5ff5ff2af2g14/0ffffffffc2f3af3",
  "8f0fff0ffbff4fdfff6f2aff8f9ag11/eff4f9f09f6fefbffffffcedcg27/edeeff2def8575f5df2fag15/",
  "6196ffbfb9dffffffcff80f4f7ffc465fcfffffff53991fffffffcefccd"]

/-- Packed bitset 11 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask11 : Nat := sunMask% [
  "ffffffffefeffffbbfafefafffffffffebafaffbbeg84/efffeg11/efffffffffefffffffffbbg12/2fafb",
  "bbfbg11/eff6g29/ebg21/3f7g10/aag29/effff77fffabbg10/7eff7ffbffeg11/7f3ag29/bfffffeffef",
  "fffffbbffff7g17/2g30/bffffafbffbffffffbfffffaag53/bg10/bg18/abg31/7ff7g19/beg20/3fff3f",
  "fffff7g18/eff6g17/7ffffbg11/bg34/6a3fabafeffffffff2aeafaeag16/6afff777f77g36/bbfbbg16/",
  "bffabfaeg49/eeaefaffffffffef76ffaff377ff77g19/eae7fffefffffffffbfffffefeefeg12/77fefff",
  "fffffeg24/aaaefffffffffeafffag17/ag35/bebeg35/eg45/7g16/7ff7ff7fff7g28/7g19/7f7g11/7ff",
  "ff7g26/7ff37fffbfbfbfffffffff7fffffbfbbfffffff7ffffffbg29/bb7ffffbbg26/b7g74/7g33/bg17",
  "/bg23/bg45/7fffffffffeg11/efffffff7fffffffffeg23/eg208/7g33/effefffffb7f7f7f7g59/eg26/",
  "eeffffe7ffefeeffffffff2ffeg20/3ffff77ff7g22/eeg19/bg12/afag17/eg12/efffebffbffffbg12/a",
  "fag13/eeg17/eg20/efeeg12/2febg10/efffffffag175/aefffbffffffffafffeffffeg66/affffeg190/",
  "bfffbfffffffffbfbfffbfbffbfffffff77ffffffffbfffffff77g25/bg27/7fff37g35/eafbbfffffffef",
  "fffefag17/eg10/eg18/bg16/bg17/aefbfbg11/eg23/bfbg10/33bb7bfbfbffffffff7ff77g12/777g22/",
  "bfbffffffffbfff3g15/3bbffffbg34/bg16/aag16/eeg28/eag16/bffffefeffeg12/e7g25/e6ffffeffb",
  "ffebffffffff6ffa7bfffbg11/77f6g29/effeffffffeg10/7fbffefefffffffefefffffeeg27/eg15/7ff",
  "fefffeffeffffffffeffeg12/7g28/eg10/7g35/eg10/eefffffffafafeffffffffeafefaeaafafffffffe",
  "ffeefefffbg26/bbg22/eefeg15/eeg27/efffffffeg11/b7faeffeg25/efffeg38/7g11/2ffffbffbg11/",
  "efffffffffefeffffeg20/efeeg12/eefeeg10/eg24/efeeg14/effeffffffffeeffffffeg11/eg19/bfbb",
  "fbg12/bfaeg10/7ff7g17/eg23/effffffbfffff2ffbg14/effeg11/eg11/efffffffffefeg33/bfffb7f7",
  "ffff6g18/bbg18/bf6ffffeg12/77fbbfffffffeffeff"]

/-- Packed bitset 12 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask12 : Nat := sunMask% [
  "g30/eg65/eg29/eg72/7g29/7g65/7fffff7g16/e7g21/ef7g29/7fffffffffeg30/e7g46/eg60/efffffe",
  "g23/eg17/eg11/6fffff7g16/eeg23/7fff7g25/6g10/77fff7ffffff6ffffeg12/77g31/eg14/e6feg21/",
  "6ffff77fff7g31/6fef7ffffffeg17/effeg21/7g51/777fffffffff7g13/6fefffffffffefeffffffffef",
  "fffeg12/77feffffffffeeg19/eg17/eg21/eg35/efffffefeg11/eg17/eg63/7fffff7fff7g25/7g10/7f",
  "fff7ffffff7g18/7g23/7fffff7g21/7g13/7g21/7g29/7g95/7g12/7ffff7g103/7g21/efffffff7fffff",
  "ffffeg13/7fffffffffeg101/7g143/effffff7fffff7g29/6g29/6g24/eg23/6g17/6fffff7ffff77ffff",
  "7ffff7g19/effff77g23/efeg15/efeg33/7g17/7fffefffffff7fffffffffeg13/7g22/6g186/eg47/eg5",
  "2/effffeg25/eg203/7fff7fffffff7g29/7g10/7g17/77g46/eg65/eg41/eg156/6fffff7g41/efffff7f",
  "ff7g30/e6g10/effffeg12/eg24/6fffffffeg15/6fff7g13/6fff7f6g29/efffffefffeg25/efefffffeg",
  "44/6g22/eg12/7ffff6g79/eg23/eg21/efeg40/eeg13/efeg15/eg49/7g31/efffeg25/6g53/eg45/efeg",
  "35/efffeg15/efefffffffffeg115/e6ffef7ffffff7g17/effeg11/efffffffff6g47/eg11/6g45/eg12/",
  "77g10/eefeff"]

/-- Packed bitset 13 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask13 : Nat := sunMask% [
  "g12/bfdfbfffd99g13/bff99bffffffffdg12/ddg40/bfffffffdg12/9fffdg13/bg17/9f9fbfffffffff9",
  "f9fbf9f9g21/dg45/9g13/bg34/7ffffbbbg10/7dff5fb9g11/dff5ffdg35/dffdffffff9bffffbg17/9g2",
  "9/bfdfffbf9ffdg10/bfbg25/dfffffdffdg20/dfffffffffbfffbg15/9g30/dfff7ff7ffbfdg11/ddg24/",
  "5fffddff7fff5g15/b7g13/dfffdfdffbfdffffffdff9g22/7fffff3fffff7bffbbbfbffffffff3bfffbbb",
  "g22/77f77g36/bbfbbg16/bg24/77ffbg29/bbfbg10/77fffff7ffff77fffff7g14/bf7g13/bffbg52/dff",
  "ffbbbg10/dfdffbbbg16/dg34/bffdfffffffffdbdg15/bffffffbdg18/7fffffffffdffdffdg10/7fffff",
  "fdfffffffff7ff7dfffff7f77f7g23/7ffffffdg14/7fffffffffdg43/bdg10/7ddfffbffbfffffff7g21/",
  "7g14/bbfffff9dg26/bb9g25/bfffdfffff9bfdf99ddfffffffffbf7fffffbg10/77g14/7ff5g15/97g13/",
  "dffbg23/bg50/bg13/dfffffdfffffdfffdg19/dfffffdg11/dfffbg11/dfffffdg179/9f9fdg13/bfbfdg",
  "21/df5g27/dg29/9g26/3g25/39g26/dg32/dffdg12/9ffbfdfffffffbfbg20/bg11/bff9ff9bfdfbg12/b",
  "bffdffffffff7fffdg12/dffffdg22/9dg12/bffbffffffffdffffffff99g13/bffffbg12/9f99d9ffffff",
  "ffd99ffffdg10/dffdffdfffffdfffffdffdg14/d9g20/dg11/dfd9ffbg313/7fffffffbfff9f9ffffffff",
  "f9fbbff9fdbfffffff75g16/75ff7g20/df9fffffffffdfffff7g55/9g80/bg17/bffff9g179/df9g20/bg",
  "19/7ffffffdg17/bg21/dffffdg43/7ffff9fff9ffffffff7ffddbg15/77g76/dg27/dg17/dfddffdfdg12",
  "/dg40/ddffffffdfdffffffffdg39/dffffffffbfbbg10/9fffbfbbg26/dfdg17/99g14/dfddg20/dg33/7",
  "fbbg14/b3bbffbbg68/7g11/bfffffffbg22/dffffdg41/dffdffdfdfdfdg23/ddddg17/dffffffdfddfff",
  "ffddg15/7g15/dfdffdg14/bbg31/7g14/dg15/9fdfff9ffbg14/bffbg18/7g15/ddg28/dg10/77f5ff7g1",
  "8/9f7g16/99ffffffdg15/ddg13/"]

/-- Packed bitset 14 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask14 : Nat := sunMask% [
  "fffffdg53/dfffdg32/effffffffdffffffffeg11/cg11/dffdffdfffffdg101/dg41/d7fffff7fff7g13/",
  "7fff5g17/4f7ffff7g24/7fffffffffdfffff7ffffff7ffffde7ffff6fffff4g22/dg65/dg36/eg11/eg30",
  "/6fffff7fdf7g15/df7g19/7fff7ffffff77fff7g13/6g10/66fff7dfffff5ffff7fffffffffdg20/6g14/",
  "ef7g13/7g23/6ffff77fff7g30/76fef7fffeg43/7g53/77g10/7g15/efffffffefffeffffffffeffffe7g",
  "11/7ffeffffffffeffefffffffffefffffffeg39/eg35/efffffefeg29/eg14/5ffff5fffffffffdg33/7f",
  "ffff7fff7f7g23/7fffffffffd7ffff7ffffff7g11/7ffffff7g13/dfddg32/df7g13/7fffffffefffffff",
  "fdffff7g21/dfffffff7g18/dfffffdg52/7g17/6g12/7ffff7g15/eg17/effffffff6fffffeffeg53/dg5",
  "9/dg11/dg17/dg164/dg16/eg35/effffff7fffff7g29/6g17/7g34/5deg23/7g23/7fffdg31/efffc77g1",
  "0/cffffff6ffff4efeg35/dg15/7g17/7fffcfffffff7ffffdefffcg13/7fffffffffc66g10/6g11/5efff",
  "ffeg10/dffdg146/cffffddefffffffffeg17/dg19/efffffffffdg36/dfffffeffffeeeg189/7g31/7fff",
  "ff7fff7fffffff7fff7g25/7g15/7g13/7g47/7g17/6g17/6g17/7g10/66fffffeg11/eg10/6g11/eg149/",
  "dffffff7g53/7g34/effff7ffffffcg17/e7g23/6fffff7fcg15/7fffdg17/7f6fff7fffffddeg17/efcff",
  "fefffefffffffefeg14/eefefff7fcg14/4fffffdg10/eg17/dg17/cg41/cg17/deg28/dfffffffeg27/dg",
  "17/cfefffdg11/dg15/dffffffffeefffffffcfffffefeeeg11/efeg31/7g17/7g31/efffeg24/76g10/7f",
  "fff7f6ffff7g17/eg11/defffffffcfeg35/efefffdffffffdg24/efdfcfffffffefefffffefceeffffcef",
  "cfffefdg11/cffdffffdg54/7ffff5fffff6g24/6ffef7dfffff5fffff6g11/effeg11/eff5ffffdf6g41/",
  "efffff6fffffffffdf6g17/7g16/dffcfffffffc6g11/57fdffffffffcffdfd"]

/-- Packed bitset 15 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask15 : Nat := sunMask% [
  "44f5f4f5f5fdf4f7f4g12/67f5f5g12/64ffff55f5f5f4f5f676fff6c4fffff4f5ff55f5f566f5f566f7f6",
  "44f5ffffffff46f5ffffffff44g10/ccfdfc44f4f455f5fffff4f4ffffffdffdffccfcfdg18/44f4f5f4f5",
  "f455fff444f4ff4cf4ff44f4ffc6f5f4fffffff5ffffcdfcfc64f4ff4cf4f4eefeffffffff4cfcf4fcfffc",
  "d5fffdf4fffcg12/c4fffdg12/effffcf5ffffc4fffcg12/c4ffffc4fffcc6fffceffffec4ffffccfffdc4",
  "ffffe6fffcc4g10/ccfffcecfcfcfdfdfdfcfcfcfffffffffdffecfcfdg12/eefffdg11/efefffeecfcffe",
  "cfcffeffcfceefdfcfefcfffdfdffecfcfcffffffecfcfcfcfcffffffffecfffe4ffcf6dffdfffff4f6fff",
  "fff5ff5ff4ff4f7g12/effffe5ff5f7ffffff5ffff64ff4ff5ff4ff6ff6f64ff5f6eff5f64ff6ff4ff4f64",
  "ff4fffffcfe4ff4g14/44f4f67df5fffcf4f4fffffff7f5ff44f4f5g12/6fffff44f4fd55f5f75ffff6eff",
  "6ff44f4ff64f4f457f5f566f4f444f6ff4cf4f645ffff4cf4f444f4g14/44fff457f5f5f4f4f4ffffff55f",
  "5ffc4g22/44f4f567f7ff55fff555fffff4f4ff54f4f44ff5f4e6f4ffffffffccf5f444fcffccfcfc44f4f",
  "fffffff4cfcf4fcfcfdfdfdfdfffefcg13/cfcfdg13/efffcfcfcfdfdfffdfffffcfcfcfffcg13/dfcfefc",
  "fefcfdfffcfcfdfdfdfffcfcfcfcfcfffffffffcfcfc57f5f4fffffffdfdf4ffffff55f5ff45f5f7g12/75",
  "ffff65f5f547fff4ddfffc65f5ff55f5ff67f7f64ff5f467fff545f5ff5df5f4ffffff67f7f6f5f5ffffff",
  "fffdfdffc5f4f4d5f5f5f4f6f4ffffffdffdffcefcfdg12/ecfffcc4f5f5c4fff4d4fff4c4f5ffc4f4ffef",
  "f6fec6fdf4fff5f5e4g10/e4f4ffd5fff5c4f6g14/54f4f455f5f5g12/55f5ffc4f4f7g12/64fff44ff4f5",
  "f4f5f45cfff454ffff54f5ff44f4fcffffffeefffc44f4ff4cf4f46ff6ff4ff4f544f4ffffffff4cfcf4fc",
  "fcfffdfdfffcfcfefffffffdfdfffcfcg15/cfffefdfdfffcfdfefffffefcfffffcfcfffcfcfefffdfefff",
  "cfefffffffcfcfefcfcfffcfcg15/cfffeffffff5ff5f5fff6f4ffffff5ffffffff4f5g12/7ffff45ff4ff",
  "fff5f45ffff45ff4ffffffff5ff4f4fffffffff4f4ffffffdffdfd5ffcffdff7f55ff5ffffffff5ffcff4f",
  "fcf65ff5f7fff4f6ffffff7g23/7ffff6ffffff5ff7f75ffff7fff6ff6ff6ff4ff4f64ff5f66ff4f6fffff",
  "ffff4f74ff4ffcffff64ff4ffffffff5ffdf75ef4f4ddfffdf4f5f4ffffffddf5ff44g16/64fffc64ffff4",
  "4f5f454fff4e4f4ff56f4ff44fff4fef5fc67f4fc44f4ff5df5f5f6f4ff44f4f444f4ffffffff4cfef4c5f",
  "4fc55f5fdf5f4fcffffff55f5ff45f4fdg12/75fffdcdfcfd55f5ff55fffcf5ffff45f4ff65fcfc47f5fc6",
  "7f4fc65f4ff6ffefe45f4ff45f4fcf5f6ffffffff4dfcfcc5fcf4f7fff7g12/ddffffd5fdg15/5fff5dcfc",
  "f7d4fdfcf4fff4c4fcffccfcffc4fcf4e6fff6e6fcf4ccfcffddfdf5e6fcffc6fcf4c4g10/ccfeff44fff4",
  "77fff7f4fff4ffffff55ffff44fff5g12/64fff444ffffccfffcd4fff4fcg10/46fff446fff477fff54fff",
  "ff4cfff454g22/4cg17/7f6f7ffffff77f7fff7f6f7g18/67f6f767f7f67ffff667f6ffeffeff67f6f6f7f",
  "7f6f7f6f6f7ffff6ff6ffeff6ff67f6ff67feffffffff6ffef6ddfffd55f5f5fff5f5g12/ddfdfdg12/75f",
  "ff555f5f555f5f555fff575f5fff7f5ff55f5fdf7f5f5f7f5f57df5ff7ffff755f5ff55f5f555f5fffffff",
  "f7ffff7c5f4fcdff5fdfffffcffffffd5f5ffc5f4g14/edfffceffeffe7fffed5fffed5f4ffc5f5ffc5f4f",
  "cffffffe7f5fcc5f6ffcff4fcfdfdffcdfcfccff4ffffffffcdfcfcd5f5fdddfffdfff4f4ffffff55f5ff4",
  "4f4f5g12/6cfff444f4f544f5f455ffff44f4ff44f4ff46f4f446f5f466f4f544f4ff4ff4f4cffcff44f4f",
  "4ccfcffffffff4cfcf4cdfffe55fff7f4fff6ffffff55ffffeeg16/64fff644fff744fff6d4fff64fffff5",
  "5ffff55fff766fffe66fff644ffffccfffeffffff44fff666g16/44f4f455f5f7f4f4f4ffffff5ff5ff44f",
  "ff5g12/e4fff666f6f744f5f554fff4c4f4ff44f5ff44f4f4e6f7f666f4f664f4ff5cf4f444f4ff66f6f74",
  "5f4g14/46f4f455f5f5f4f4f4ffffff55f5ff44f4f5g13/cfffc44f4f564f5f654fff444f4ff44f6ffffff",
  "ff46f5f5ffffff66f6ff6cf4f566f6ff44f4f4g12/5cfef4fcfcfc55fdfdf4fcfcg12/44fcfdg12/6ffffc",
  "5cfffd44fdfc54fffcf4fcff44fcff6ffcfc46fdfc66fffe45ffffccfcfc44fcfff4fcfc44fcffffffff5d",
  "fcfe66f6f677f7fff6f6f7fffffffff7ffe6f7f7g18/eefeff66f7f676fff666f6ff66f6ffffffff6ffff6",
  "66f6ffffffff7ff7f766feff6ff6f6f7f6ffffffff6efef6d4f4fcd5f5fdf4f4fcffffffd5fdffc4f4fdg1",
  "2/e5fffcc4f4fdecf5fcd4fffcc4f4ffc4f4ffdff5fdc6f5fcfff4fcc6f4ffccf4fcccfcffccf4fcf4f4ff",
  "ffffffccfdfc4ffff45ff7f5fffcfcffffff5ff5ff4g17/6ffff65ff5ff4ff5f4ffffff5ff5ffffffff4ff",
  "ff45ff5f46ff4f44ff4ff5ff4f44ff4ffeff6f64ff4ffffffff4ffcff44f4fc77f7g14/55ffff44g16/64f",
  "ffdc4fffd4ffdfc54fffc44f6ff4ffcff44f4fc4ff5fe66f6fe4ff4ff4ef4fc44f5ff44f4fc44fcfffffff",
  "fccfcfc"]

/-- Packed bitset 16 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask16 : Nat := sunMask% [
  "44f5f4f5f5f5f4f5f4g12/45f5f5g12/64ffff55f5f5f4f5f476fff644fffff4f5ff55f5f546f5f566f7f6",
  "44f5ffffffff44f5ffffffff44g10/ccfdfc44f4f455f5fffff4f4ffffff5ff5ffccfcfdg18/44f4f5f4f5",
  "f455fff444f4ff44f4ff44f4ff46f5f4fffffff5ffffcdfcfc44f4ff44f4f4eefeffffffff4cfcf4fcfffc",
  "d5fffdf4fffcg12/c4fffdg12/effffcd5ffffc4fffcg12/c4ffffc4fffcc6fffceffffec4ffffccfffdc4",
  "ffffc4fffcc4g10/ccfffcecfcfcfdfdfdfcfcfcfffffffdfdffecfcfdg12/ecfffdffffffeffffefefffe",
  "ecfcffecfcffeffcfceefdfcfefcfffdfdffecfcfcffffffecfcfcfcfcffffffffecfffc4ff4f6dffdffff",
  "f4f6ffffff5ff5ff4ff4f7g12/effffe5ff5f7ffffff5ffff64ff4ff5ff4ff6ff6f64ff5f66ff5f64ff4ff",
  "4ff4f64ff4fffffcfe4ff4g14/44f4f455f5fff4f4f4fffffff5f5ff44f4f5g12/6fffff44f4f555f5f55f",
  "fff46ff6ff44f4ff44f4f457f5f566f4f444f4ff4cf4f445ffff44f4f444f4g14/44fff455f5f5f4f4f4ff",
  "ffff55f5ff44g22/44f4f567f7ff55fff555fffff4f4ff54f4f44ff5f466f4ffffffff4cf5f444f4ffccfc",
  "fc44f4ffffffff4cfcf4fcfcfdfdfdfdfffcfcg13/cfcfdg13/cfffcfcfcfdfdfffdfffffcfcfcfffcg13/",
  "dfcfefcfcfcfdfffcfcfdfdfdfffcfcfcfcfcfffffffffcfcfc45f5f4fffffff5f5f4ffffff55f5ff45f5f",
  "5g12/75ffff45f5f545fff4ddfffc45f5ff55f5ff67f7f64ff5f467fff545f5ff5df5f4ffffff67f7f6f5f",
  "5fffffffffdfdffc5f4f4d5f5f5f4f4f4ffffffdff5ffccfcfdg12/ecfffcc4f5f5c4fff4d4fff4c4f5ffc",
  "4f4ffeff6f6c6f5f4fff5f5c4g10/c4f4ffd5fff5c4f4g14/44f4f455f5f5g12/55f5ff44f4f5g12/64fff",
  "44ff4f5f4f5f454fff454ffff54f5ff44f4f4ffffffeefffc44f4ff4cf4f46ff6ff4ff4f544f4ffffffff4",
  "cfcf4fcfcfffdfdfffcfcfefffffffdfdfffcfcg15/cfffefdfdfffcfdfefffffefcfffffcfcfffcfcfeff",
  "fdfefffcfefffffffcfcfefcfcfffcfcg15/cfffeffffff5ff5f5fff4f4ffffff5ffffffff4f5g12/7ffff",
  "45ff4ff5ff5f45ffff45ff4ffffffff5ff4f4ffffff7ff4f4ffffffdffdfd5ff4ff5ff5f55ff5ffffffff5",
  "ffcff4ff4f65ff5f7fff4f6ffffff7ff7g20/6ffff6ffffff5ff5f75ffff7fff6ff6ff6ff4ff4f64ff5f66",
  "ff4f6fffffffff4f74ff4ff4ffff64ff4ffffffff5ffdf744f4f4ddfdfdf4f5f4ffffff55f5ff44fff5g12",
  "/64fff444ffff44f5f454fff444f4ff54f4ff44fff4f6f5f467f4f444f4ff5df5f5f4f4ff44f4f444f4fff",
  "fffff4cfcf445f4fc55f5fdf5f4fcffffff55f5ff45f4fdg12/75fffdcdfcfd55f5ff55fffcf5ffff45f4f",
  "f45f4fc47f5fc67f4fc45f4ff6ff6fe45f4ff45f4fcf5f4ffffffff4dfcfcc5fcf4f7fff7g12/ddfdffd5f",
  "dg15/5fff5c4fcf5c4fdf4f4fff4c4fcffc4fcffc4fcf4e6fff6e6fcf4ccfcffddfdf5c4fcffc4fcf4c4g1",
  "0/ccfcff44fff477fff7f4fff4ffffff55ffff44fff5g12/64fff444ffffccfffc54fff4f4g10/44fff446",
  "fff477fff54fffff4cfff454g22/4cg17/7f6f7ffffff77f7fff7f6f7g18/67f6f767f7f677fff667f6ffe",
  "ffeff67f6f6f7f7f6f7f6f6f7ffff6ff6ff6ff6ff67f6ff67f6ffffffff6ffef6ddfffd55f5f5fff5f5g12",
  "/ddfdfdg12/75fff555f5f555f5f555fff555f5fff5f5ff55f5f5f7f5f577f5f555f5ff7ffff755f5ff55f",
  "5f555f5ffffffff7ffff7c5f4fcdff5fdfffffcffffffd5f5ffc5f4g14/edfffceffeffe7fffed5fffcd5f",
  "4ffc5f5ffc5f4fcffffffe7f5fcc5f4ffcff4fcf5f5ffcdfcfccff4ffffffffcdfcfc55f5f5ddfdfdfff4f",
  "4ffffff55f5ff44f4f5g12/64fff444f4f544f5f455ffff44f4ff44f4ff44f4f446f5f466f4f544f4ff4ff",
  "4f4cffcff44f4f4ccfcffffffff4cfcf4cdfffe55fff7f4fff6ffffff55ffffeeg16/64fff644fff744fff",
  "654fff64fffff55ffff55fff766fff666fff644ffffccfffeffffff44fff666g16/44f4f455f5f5f4f4f4f",
  "fffff5ff5ff44fff5g12/64fff466f6f744f5f554fff444f4ff44f5ff44f4f466f7f666f4f444f4ff5cf4f",
  "444f4ff66f6f745f4g14/44f4f455f5f5f4f4f4ffffff55f5ff44f4f5g12/ecfffc44f4f544f5f454fff44",
  "4f4ff44f4ffffffff46f5f5ffffff66f6ff4cf4f566f6ff44f4f4g12/5cfcf4fcfcfc55fdfdf4fcfcg12/4",
  "4fcfdg12/6ffffc44fffd44fdfc54fffcf4fcff44fcff4ffcfc46fdfc66fffe45ffffccfcfc44fcfff4fcf",
  "c44fcffffffff5dfcfc66f6f677f7f7f6f6f7fffffff7f7ff66f7f7g18/eefeff66f7f676fff666f6ff66f",
  "6ffffffff6ffff666f6ffffffff7ff7f766f6ff6ff6f6f7f6ffffffff6efef6c4f4fcd5f5fdf4f4fcfffff",
  "fd5f5ffc4f4fdg12/e5fffcc4f4fdc4f5fcd4fffcc4f4ffc4f4ffdff5fdc6f5fcfff4fcc4f4ffccf4fcc4f",
  "4ffc4f4fcf4f4ffffffffccfdfc4ffff45ff5f5fffcfcffffff5ff5ff4g17/6ffff65ff5ff4ff5f4ffffff",
  "5ff5ffffffff4ffff45ff5f46ff4f44ff4ff5ff4f44ff4ff6ff6f64ff4ffffffff4ffcff44f4fc77f7g14/",
  "55ffff44fffdg12/64fffd44fffd4ff5fc54fffc44f4ff4ff4ff44f4fc4ff5fc66f6fe4ff4ff4cf4fc44f5",
  "ff44f4fc44f4ffffffffccfcfc"]

/-- Packed bitset 17 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask17 : Nat := sunMask% [
  "fffdf5fffffdfffff5g12/6ffdf5g12/7g10/5fffdffffffffeg14/dfd7ffdf76ffff66ffdffffffff5g11",
  "/4g14/dfdddffffdg48/dfffdfffffdddfffddg12/dffffdffffcg12/dffffcfdfffffdg23/dfffdd5fffd",
  "f5fffcg12/cdfffdg17/cf5ffffdg24/5fffce7fffceffffec5ffffeffffdd5ffffe7ffffcg11/ddfffdec",
  "fffdfffffffcfffcg54/eg16/ceefffcfefffffdffffeg11/ecfffffcg10/ecffff4ffdf7fffffffffdf6g",
  "12/4ffdf7g12/effffefffff7ffffff7ffff74ffdg13/effffffeffff6cfffff4ffdf6dffffffffdff4ffd",
  "g14/d4fcfffdfffffcfcf4g12/d4fff5g21/efd55fdf75ffff6fffeg11/cfcffffff76fcf455feff5ffcf6",
  "77fffffdfdff54fcg15/6fff7f7g22/eeg23/eg10/7ffff7g13/6fefefffff6e6feffffffffeffffe76fff",
  "feefeff77g10/6efef7fdfffdfdfffdfffefcg13/cfefdg13/efffcfcfffdfdfffdfffffcfffeg21/efeg1",
  "1/efffdg11/cfeg14/57fdf5fffffffdfdf5g12/d5fdg14/75fffff7fff757fff5ffffff7ffdfffffffff7",
  "ffff5ffdf577fff7f7fffffffff5ffffff77fffff5fdfffffffffdfdffcdfcffd5fff7f5fff6g31/dfffef",
  "fffffd5fff7ddfff6cffdg14/c7fdf7fffdf7e5g11/7ffffd5ffffcdfeg14/dcfcfdf5fff5g18/c6fcf7g1",
  "2/65fff4g12/5cfff45g12/4fcfcffffffeffffc44fcff4ffcf6ffffff4ffcffd5fdffffffff5dfdfffefe",
  "g11/cg15/efcg15/efffeg17/eg13/efdfffffdfefffdg11/cfefefffffffcg15/eg15/5fffffdg35/5g11",
  "/dfffffdg17/dg11/dg42/5ffcf7dffff7fffcg32/7ffff6ffffff5ffff75ffff7fffeg11/cfe4ffdf66ff",
  "cf6fffffffffdf75fffffefffff5ffdffffffff7ffdf75efff5ddfffdf5fff5g12/44g16/64fffcf5ffff5",
  "5fff554fff4eg18/efffc77ffff44ffffdffffff7ffff44ffff44g10/4efff5cdfdfdfffffffffdg15/dff",
  "fdg13/dfffdfdfffdddfdffddg17/dfdfccffffceffdfcfdfdffeffffeffffffddfdfffdg10/cdfdfdddff",
  "fdg43/dfffdfcfeffddfdfdfcfffdfffcfffffffffcfcfffefffefefcfcffffffdffffdffffffdffcffdcg",
  "10/defeffecfff5fffff7fcfff4g12/ecfff5g19/cfffffdfffdfdfff4g18/eefff6fffff5efffffeffff4",
  "fcg22/ecg19/eg17/ef7g24/7ffff77ffff6g23/efffeffffffff6ffeffffffff6ffeff6ffeffffffff6ff",
  "ef7ddfffdddfff5fffff5g12/dffffdg12/75fffff5fff5fffffff5fff57g16/dfffff5f7ffff7dffff7ff",
  "ff755ffff77ffff55g10/7ffff7g17/eg12/cdg16/edfffeg13/5fffedg12/5g10/e7fffec5g11/dg10/eg",
  "11/eg149/cfffffd5fff7f4fffeg30/64fff6fcfff775fff7ffffff6g22/e6efff664ffffcg11/55ffffee",
  "g16/d5fdf5d5fff7f4fcf4g12/c4fff5g12/e6fffff6fff7ddfffdd4fff4g13/4fcfce6fff6e6fef6f4fef",
  "fffffffddffffe6feffc5fcg14/4ffcf5dffff5fffff4g12/4ffcg19/cffffff7fffffdffffcg18/cffdfd",
  "ffffff7fffffeffcfdg24/5ffef5fffefffdfffdfcfffcg12/ecfcfdg17/cfcfffdfdfdfffcfffcfffeg11",
  "/dfdffffffeefffeedffffeffefefcg11/cfcg11/cg15/6fff7g12/effff7g19/effff77fffffefffe6g17",
  "/effffe66g10/7ffff7f6ffff6g17/6efff7dcfdfdfffffffcfcfcg12/cffeg15/dfffcfcfffdfdfffddff",
  "ffccffdg14/cefdfcfffdfceefefffffcfcdcffffccfcfffcfcfffffffffdfdff5ffff5fffff5g18/6g29/",
  "5ffff5g23/cffffff6ffef44ffeff5ffef65fffffeffeffcffeffffffffcffeff44fcfdf7g41/4fffff4ff",
  "ffdffffdf4fffd4g12/5fdff5ffffeffffff4ffcfffffffc56ffffe4fcff54fcffffffffccfcfd"]

/-- Packed bitset 18 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask18 : Nat := sunMask% [
  "fffffdg11/dg41/dfffdffffffffeg23/effffffffdffffffffdg26/dffdfffffdg48/dg16/dg12/dffffd",
  "g17/dffffffdfffffdg27/ddg10/dg17/dg17/cffffffdg35/eg16/dffffffefffffcg16/deffffdg11/dg",
  "54/eg17/eg29/eg38/df7g15/df7g12/eg10/7ffffff7ffff74ffdg20/effff7cfffffdffff7dffffffffd",
  "g21/6g13/ef7g43/7fff7g21/efffffffff6fef7f7fefffffeg15/7g21/7g65/7g42/7g11/7g32/eg39/cg",
  "41/efeg11/efffdg13/eg14/57fff5fffffffdfdfdg13/5fdg15/5fffff7fff757fff5ffffff7g12/7g10/",
  "77fff7g27/dfffffffffdffffcfffffd7fffffffff6g48/ddfff7cg17/dffffffffdf7g13/7ffffd5ffffd",
  "dg82/7fffff7g104/dg15/efffeg31/eg13/dg11/efefffffffffcg15/eg148/dfffffdffffffffeg37/ef",
  "fffff5g26/effefffffeffeg14/5fffffefffff7g22/5dffffff5fff5g13/5g16/75fffdg12/54fff4eg23",
  "/77g10/dffffff7ffff44ffffcg11/cefffdg15/dg15/dfffdg13/dfffdffffffddfdffddg17/dfffecfff",
  "ffeffdg20/dffdg14/ddfdg146/eefff5g11/eg13/dfff5g19/cfffffdfffdg24/eefffffffff7eg10/7fc",
  "g22/edg165/7g37/7fff7fffffff7fff7g25/7g15/7fffffff7fffff7g33/eg13/dg16/edfffeg13/7ffff",
  "dg12/5g10/e7ffffc5g11/dg10/eg11/eg149/cfffffd7fffff5g34/77fffffdffff75fff7ffffff6g23/6",
  "ffff7efffffcg17/eg18/7fffff7fffff7fcf4g13/7fffdg12/e6fffff6fff7ffffffd6fff4g13/efcfeee",
  "ffffe6fef7f6feg14/e6feffc7fcg14/4fffffdg10/6g35/cffffff7fffffdffffcg18/cg17/effffdg24/",
  "dffffdg13/dfffcg13/dfdfdg17/cfefffdg27/dffffffffeeffffedg11/cg11/dfeg27/7g21/7g24/7g10",
  "/e6g23/77g15/7f7ffff7g17/eg20/cfcg31/dfffcfcfffdfdfffddffffdg18/cefffffffdfdeefefffffe",
  "fcdcffffccfcfffcfdfffffffffdfdff5ffff5g54/dffffdg23/effffff6ffef5cfffffdfffff5fffffeff",
  "effcffeg11/eff77fffff7g41/efffff6g11/6ffff7g12/7g16/effefffffffe7g11/77g10/eeffff"]

/-- Packed bitset 19 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask19 : Nat := sunMask% [
  "g17/dg41/dfffdffffffffeg23/effffefffdg44/dg52/dfffffdddffffdg12/dffffdg17/dffffdffffff",
  "fdg28/dffffdg41/dffffffdg29/eg22/dffffffefffffcg16/dfeg11/cfffcg54/eg16/deg12/dg16/ecf",
  "ffffdg10/eeg21/7g48/7fffffdg28/7dfffffdffff7g12/5g30/cg43/efffffff7g21/dfdfffffffffef6",
  "fdfefffffef6fffffffdfdfffdg21/7g137/7g15/eg45/dg37/eg11/eg17/eg14/7ffff7fffffffdfffdg3",
  "1/dfffffffff7fffff5ffffff7g28/7g11/5g25/dfffffffefffffff7fffff6g83/7g24/effeg80/7fffff",
  "7g29/7g140/dg191/effdffff7fffcg37/7ffffffdg26/cfefffffffffcfeg11/7g12/5ffdffffffff7fff",
  "f7ffffffdffffdfdfffdg31/dfffdffffffddfffddcffffeg29/ccffffdg11/cdffffcdg10/cefffdg15/d",
  "g43/ddffdffdg20/dfccffffffffdfefffdg14/dffdg69/dfffdfffeffddfdfdfdg19/cg11/cfcffffffdf",
  "fffdg12/dg11/dffffffefff7fffffffefff6g17/7g29/dg24/eefffffffffdeg10/7g24/eg155/dffff5g",
  "36/7g18/dg21/dg13/dfffffffff7ffffff7fffff7g11/7ffff7g17/eg54/dg23/effffecg23/eg11/eg15",
  "5/dffff7fdg35/dg15/7ffffff6g23/effff66fffffcg17/eg28/7fdfdf5g41/7ffffffddg17/dfdfdg11/",
  "7fdg22/ddg16/7ffef7dffff5fffff6g35/dg12/dg23/dg17/effefdg24/5ffff5fffeg55/dfffffffcg19",
  "/dfdg12/edg23/dfcg27/eg21/7g31/effff6g17/eg22/7ffffff6g17/7efff7g13/cfefeg31/dg11/dfff",
  "fdfffffeg17/cefffffffdfeeefefffffefeffffffcffcfffdfcfffffffffdfdfffffff7fffff7g48/dfff",
  "fdg23/dg12/cffeffdffef6ffffffeffefffffeffffffffcffeff7g66/effff7g29/6ffefffffffeffffff",
  "effeff7ffeg14/"]

/-- Packed bitset 20 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask20 : Nat := sunMask% [
  "7ff7f7fffffffefff6g15/7f7g12/7ffffffff5f5fff5ffffffffeffffffef5ffffffffeeffffeff7f7dff",
  "dg35/dfcfffffedg65/cg12/dffffcg17/cdg10/cdffffeg22/edffffdg41/dffffffcg17/cg10/ceg17/c",
  "g11/efffffcg11/cffffcfefefefffffffffcfeg35/dg11/effffffeffeffeefefffffcfdeffffffffcfff",
  "dfdfffdfdffffffffecfdfcfdfdffffffffeffffeg15/df7g39/dg14/dfffff5g22/7dfffffdffdg11/dff",
  "dffdg17/7f7fdg27/7g21/efdfff7f7fffffffff6fffdfefffff7fdfffffffff6f5fdfefffff6fffffffff",
  "df6f5fdg21/7fffff7g75/7g57/efefffdfffdfffffeg35/dfffefffdg13/efffcg19/efffffffffdfeg15",
  "/dfeg13/c7ffffeg29/7g12/7dfffffffff5fffff4ffffff6fffff7dg16/effff5g45/efeg11/eg35/dfff",
  "ffdcffffcg15/dfffffefeeffffffffdg26/effeg215/dg23/dfffffdg11/dg11/dg176/7ffef65fffffff",
  "fcg37/7ffffffdg14/eff7ffefffff4fefffffffffcg11/4ffffffffdffffe5ffdg173/cfeg39/efddffdg",
  "14/cffcfffffdffcffffffffcfdg18/cffcfffffeg17/ef7fffff7g37/dfffffffcffddfdfcg12/dcfcfff",
  "cfcffefffffeffcf5ffffffddg10/dffdf5cg11/cg10/e7ffff7fffff6g17/7g24/effffcg23/ceg10/deg",
  "35/eg20/eg17/7f7g24/effff6ffffffefffffeg32/6ffffffff6ff6g26/7ffff7fffdg37/7fff5fffdf5g",
  "17/5fffdf5g11/5fffdfdg14/7ff7ff5dfdg31/eg39/effeg17/cffffffff4feffffffefffffcg23/effef",
  "fffffffeffffeg149/e5dfff7g36/7dfff7fffff7effff6g30/efffffefffffcdg10/4dfff76g17/7ff7ff",
  "fdfff7fefcf7g39/ef7cdfff7g12/5cf5fffcf6ffeeffffeff6f7fdg16/6efef75dfeg14/7efeff5dfff5f",
  "ffff7g17/7g13/dfffdfffcf7effff6g24/dg12/effffeffcffffffff6efef6g12/dffefdfffefefffffff",
  "efcfeg41/dedfdg11/effecfcfffffdfcg12/edffffedfcg14/edfcg11/cfeg13/eg51/eg59/eg17/efefe",
  "fffffffffefefeg15/7g15/dg10/edfffeg12/ccfdfffff5ffceg10/eefeffcdf4ffffffffcff4fefdfcff",
  "ffffffdffdfffffff6fffff7fffcfeg42/cffdfcg23/dg15/cffdffcffffffffeffef7fffcffffffffcfff",
  "ff7efefe7g42/dfffdffffffcffdffffffff4fffff5ffcfffdf4fedg11/cffcfffffcffffffff6cfcfc6df",
  "cg14/"]

/-- Packed bitset 21 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask21 : Nat := sunMask% [
  "g13/efffeg54/effffffeg16/eg46/effffffdg65/cg35/cg12/dffffeg22/edffffdg41/dffffffdg17/c",
  "g11/eg29/efffffcg16/dfeg15/eg35/dg18/efffffeeg10/eg12/dg16/effffffdg33/7g54/dfffff5g22",
  "/7dfffffdg17/dg76/dg15/7g13/dg11/dfdfffffff7fffffffffdf7f5fdg21/7g237/eg11/eg17/eg14/7",
  "ffffeg43/dg15/5ffffff6g23/effff7g45/efeg11/eg35/dfffffddffffdg15/dfffffefefffffffffdg2",
  "9/eg215/dg29/dg11/dg194/dffffffffcg37/7ffffffdg17/7ffefffffcfefffffffffcg25/e5ffdg217/",
  "dfffdg17/dfffffdg11/dfdg21/dg80/dffffdg12/dg29/dg17/dg11/dg10/eg11/6g72/eg10/deg35/eg2",
  "0/eg17/7g38/eg38/6ffffffff6ff6g31/7fffdg37/7fff5fffdf7g17/dfffdfdg11/5fffdfdg14/7ff7ff",
  "7g95/cg17/eg41/effffeg149/eg43/dfff7g11/7g30/efffffefffffcg11/5ffff76g20/7fffffff7ffff",
  "f7g41/7g21/7g17/7f7g42/7efeffdffff5fffff7g17/7g13/dfffdfffcfffffff7g42/effeg26/dffefdf",
  "ffeg55/dfffdg17/dfffffdfcg12/eg23/effcg11/cg15/eg111/eg17/eg13/efefeg15/7g15/dg11/dg16",
  "/ccg10/cg11/eeffffeffeg11/4fefdfcg11/dfffffff7fffff7fffefeg42/dg28/dg18/dffeffffffffef",
  "fef7fffeffffffffcfffff7efffeg66/6fffff7ffefffffeg14/effffffffeffffffff6efefe6ffeg14/"]

/-- Packed bitset 22 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask22 : Nat := sunMask% [
  "7ff7f7fffffffefff6g15/7f7g21/7f7g12/effffffef7g61/eg72/eg36/dg11/dffffeg22/edffffdg41/",
  "dg24/cg29/dg11/efffffeg16/cfeg13/cfeg54/efffffeefefffffcfdfffffffffefffdfdfffdfdffffff",
  "ffeffffffdfdg31/7g54/dfffff7g22/7dfffffdg94/dg15/7fffdfffffffffdg11/dfdfffffff7fffffff",
  "ffdfffffdg21/7fffff7g135/eg53/eg41/eg11/eg17/eg19/eg43/dg29/dg21/7g45/efeg11/eg35/dfff",
  "ffdg21/dfffffefefffffffffdg29/eg215/dg29/dg23/dg182/5ffffffffeg71/cfefffffffffcg20/dff",
  "fff7ffdg217/dg18/cffdfffffdg11/dfdg18/cffdg116/eg11/dg17/eg11/dg22/6g83/deg56/eg17/7g3",
  "8/eg38/6ffffffff6ff6g77/5g23/dg17/5fffffdg95/eg20/cffffffffefeffffffeg196/eg43/dfff7g4",
  "2/efffffefffffddg16/6g17/7ff7g13/7g41/7g18/7ff7g17/7f7g24/7g17/7efffffffff5fffff7g17/7",
  "g17/dfffcg53/cffffffff6efeg14/dffefdfffeg55/dg18/ecfcfffffdfcg12/edg23/dfdg11/cg15/eg1",
  "29/eg13/efefeg15/7g15/dg28/ccg22/eefffffff6g11/4fffdfcffffffffdffdg17/cfeg71/dg18/dffc",
  "ffffffffeffefffffcffffffffdfffff7efffeg43/dg22/5fffff5ffdfffdfeg14/cffdfffffcffffffff6",
  "cfcfffdfcg14/"]

/-- Packed bitset 23 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask23 : Nat := sunMask% [
  "44c455f75f55f4c474fffffffff4f5ff7777ffffff4444f44444f4d444545f555f444c5e44c57544c4ffc4",
  "44dce667f644445564645fffffff4f4f54g12/5555f7f4f474ffffffdfdfdg15/cfddg12/cccffcefefffd",
  "ccfdcfddfddcccfdccccffdfecfffeeffffcccfdccccfdcdcefdfcccfdccccfdffccfddcccffcfddffdfcf",
  "ffcffcc555f7ff5ff4c54ffffffff4c5fff7d55ffffffffccfc4f4cf45f4ddf5f5d5dffffff4f5d554f4cf",
  "fcffc5cff7ff7ff4c54ff6c5f5f5f7d6f6f766f4c544f4cfc5f5d55fffd74646455f7ff77fcfcdcfffffff",
  "f6455f57755ffffff6666ff4464f55575ff55f55f557d5d446555cceeffc4e45fcceddc44645444645f557",
  "755446f54447554446df4557575ffffffdfddddffdfddfdfdddffffffffddddfdfdddg12/dfddfdddddddd",
  "ddddfdfddddddddfddddfffdfdfdddfddfdffffffddfdffdddfdddddfddfdddddddddfddddddffffffff66",
  "e7ff77fddf44654ffffffffd455fdfffdfffffff64ff4f644f4f444f4f77777f4cc5cfc4555f4f5fffc445",
  "dfffffff45454f4645ff66676f54f54f444f4f44ff4ff5555ffffff67e67777ff77f7ef7fffffffffe677f",
  "ff777ffffff67e6ff67eff677ef7f77f77f67ee7f67e7f767eeffe7e67effe7f767e67fe7e67fefeefe67f",
  "f76efeefe77fff7f7ff7767f67675f75f575f5ffc46g11/67ff5f75fffffff6667ff4446ff54465f555f5f",
  "dccedf45475f44f7ffd446ffe667ff44465f7f775ff44e5f445f5fffffff444eff555f5f44f67f64f455ff",
  "fffff4445dffffffff4f55f575dffffffffc44f67444f4f66f767555f5ffffff6445556444ffe4445cf555",
  "d5644cf6fffffff44654645f546444546f4df47d5555f4f4f44444555f5f55ffc454ffffffff4455f5f555",
  "ffffff4445f4ccccfc54465455d555c44c5c444d55f44cffef677ec44dd56f4454ffffff555f55f57f5544",
  "5454444cf4575555f4f474fffffff77f7g15/7e7ff77f7fffffff666efe66eefefffffff77f7f666e7e666",
  "f7f666effe66efeee6ffe666e7e6f6e7f66eefe777f7fe66e7ee66efe77ff7f66ff7fceccfddfdffdg14/c",
  "cfdfffdfdffffffceecfcfeccfcdfdffdffffffcfecfccedffdfeecffeeccffcecdfcdecdfcceffffdecef",
  "cffffffceecfcceccfcffddfdeefcfcg144/ccccdd575f55f44454ffffffff4f57f57f5fffffff4564ff54",
  "44f454445555d575ffffff444d554e4effc444fcc445f4ccdcdc44645f464f55444f56ccfcdc444cf457f5",
  "5554f4744544d55f5fddf444d4ffffffffdcfdf575d5ffffff6444f45555f55c56d4555dd5544cdf4645d5",
  "5445fffffffff447d44544dc447fdf5d57d7555ff54544feccecfcdf55dd46f6f4dccddddfffffffeffeff",
  "ffffffcfddfdfdfdffffffdccdffccfdfcdcdfdcddfdfdcccddecfcfddcecdffcccddccccddccccddeeded",
  "dfdddfdfcdcfdfcccddcffcdfcddddddccfdffcdccfddfdfdffdecfcfffffffffcddfdfdddffffffcdcdfc",
  "cdccfcfdccdeddfdddcdfddccfcdddddccffcdccfdefeffecdccdcffffffcdeedccfcfddcdccdccdcefcdd",
  "dfddcdfcfc644455fffffff66676ffffffffc457f57555ffffff6444f4f464f474445675ff55f44c5f75df",
  "556445ffe7445ce667f7f5555565645f666f76646fd5f6f676efcfff75555566f67fff64ffdf7ffdffe4f4",
  "ffffffff64f5ff77f5ffffff4f64f4ffffff5f6ff4df75f54f6cfccffdff4f64ffcf64fccf65f56f6ff44f",
  "e4ff4f66f44f6ff44f74f45f7df55f75f54ff4f4dcccdd5f5f5dfc455cffffffff545ff775ddffffff44f4",
  "fc4f44fc54f4fe5555ff444cfceeefff444cffc4445cf447dcc4655f44645f4f565e444f5c44465c666efe",
  "dddddd44f47cf4455ffffffff44454ffffffff6677f5f555ffffffec46f4c444fcdc4454d55555f44c5ccc",
  "cdddc4cfffc5445cc4f5f4c4c454ccecffc44654c44f54cccfdcee6ef7d75d55c4f474g144/ccfdfd575ff",
  "5f44474ffffffff54f5f57575ffffff6666f64444f65c4474755575464dfc44f575ddddffdf557fffe5f44",
  "46c746f647fcceefd4f4f76ff447546ccf555557544f474c4f555fffffff4f454fffffffff455f5f55dfff",
  "fffecf4ffc4f4f4d4ff54ffffffc4fc5cffffffc4f4ffc4f45cc4f5f4c4f454c4f65fffffffc4ff54c6f4f",
  "4c4fef4ddfdddc4f474444c5f575f55f44d54ffffffffccddfdfddfffffff444efc444ef4d44cd6777ff74",
  "44cdcffffff444cffc4dc5cf44dd455fc54766f7f644e55c44f54fffffff44cfc555f5544fc74eeeeffffd",
  "fddg14/ccddfdfdddffffffecccfcecfcfcfeccdcfddddfecccdfeccdddecfeffedcddceccdfcfddddfece",
  "cdfffffffeeeffeffffffedfcfcfdddfdeefcff6666777f7f77f66676ffffffff6677ff7777ffffff6666f",
  "66fe6f67f6f767f7777eeeefe6667f76fe6ffe6677fe667f676667666667f66e676666f7f666676666ef7f",
  "7777766f676g13/4ce56ffffffffe677f7f557ffffff44c4fff4f6f6dcccde75d5574fcc5e44c55744c4ff",
  "ffffffc4e5d655d55766e67fccdefe44cf5744c456f4ecf6ddddfff5f5f65d555f5f5fddfcccdcffffffff",
  "667ffd755fffffff4c44fcffffff5c445fdddddd4f4c5cee677fdfccffcc44dcfe6ffe4c44ddfc645fcc46",
  "5c4cffdc4c445cccccfd5f555dccfc7cf6f677777f77fffefeg24/6676f6fe76f77676767f7777e67e7f77",
  "77776676ffe6767efff7f6f6767f67f67ff67676667f766ff676667ef6ffffff66f67e"]

/-- Packed bitset 24 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask24 : Nat := sunMask% [
  "444455f75f55f44454fffffffff4f5f77777ffffff4444f44444f45444545f555f444c5c4445554444ffc4",
  "445ce667f644445444645fffffff4f4f54g12/5555f5f4f474ffffffdfdfdg15/cfddg12/cccffceeefffd",
  "ccfdcdddfddcccfdccccfddfccfffeefffecccfdccccfdcccefdfcccfdccccfdffccfdccccffcdddfddfcf",
  "ffcff4c555f5ff5ff4c54ffffffff4c5fff7d55ffffffffccfc4f4cf45f4c5f5f5d55ffffff4f4d554f4cf",
  "fcffc5cff7ff7ff4c54ff6c5f5f5f556f6f764f4c544f4cf45f5d55fffc7444645577ff77fcecdcfffffff",
  "f6455f57555ffffff6666ff4464f45575ff55755f557d5d446555ccecffc4645fcceddc44645444645f557",
  "755446f54446454446cf4557555ffffffdddddddfdfddfdfdddffffffffddddfdfdddg12/dfddfdddddddd",
  "dddddddddddddddfdddddffdfdddddfddfdffffffddfdffdddfdddddfddddddddddddfddddddffffffff66",
  "67ff75f55f44454ffffffff4455fdfffdfffffff44ff4f444f4f444f4f77777f44c5cf44555f4f4fff4445",
  "cfffffff44454f4645ff66676f44f54f444f4f44ff4ff5555ffffff67e67777ff77f7ef76ffffffffe677f",
  "7f777ffffff67e6ff67eff677ef7f77f77f67ee7e67e7f767e6ffe7e67eefe7f667e67f67e67fefeefe67f",
  "f76efeefe77fff777ff7767f67655f75f575f5ff446g11/67ff5775fffffff6666ff4446ff54465f55575f",
  "cccedf44475f44f6ffc446ffe667ff44465f5f775ff4465f444f5fffffff444eff55575f44f67f64f455ff",
  "fffff44454ffffffff4f55f5755ffffffff444f46444f4766f767555f5ffffff6445556444ffe4445cf555",
  "d56444f4fffffff44654644f546444546f4cf4755555f4f4f4444455575f55ff4454ffffffff4455f5f555",
  "ffffff4444f4ccccfc544454555555444c5c444555f444ffef667ec445d44f4454ffffff555755f55f5544",
  "4454444cf4555555f4f474ffffff777f7g15/6e7ff77f7fffffff666efe666efeffffff777f7f666e7e666",
  "f7f666effe66e7ee66ffe666e7e6f6e7f666efe777f7f666e7e666efe77ff7f66fe7fceccfddfdffdg14/c",
  "cfdfffdfdffffffceccfcfeccfcdfdffdffffffceccfccecffdfeccffceccffcecdfcceccfcceffffcecef",
  "cffffffceccfcceccfcdfddfdcefcfcg144/ccccdd575f55f44454ffffffff4f55f57f5fffffff4444ff44",
  "44f4544454555555ffffff4445554444ffc444fcc445f4ccccdc44645f444f54444f54ccfcdc444cf45555",
  "5544f4744444d5575fd5f444d4ffffffffccddf575d5ffffff4444f45555f55444d45555d5444cdf4445d5",
  "4444fffffffff445d44444d4446fdf5557d5555ff54444d4ccccfc5f55d544f4f4cccddddfffddfeeffeff",
  "ffffffcfddfdfdfdffffffcccdffccfdfcdccddcddddddcccddccccfddcccdffcccddccccddccccddccced",
  "dfdddfddcccfdfcccddcffcdfcddddddccfdffcdccfddfdfddfdccfcfffffffffcddfdfdddffffffcdccfc",
  "cdccfcddccdcddddddcdfcdccdcdddcdccffcdccfcefeffecdccdcffffffcdcedccfcfdccdccdccdccfcdd",
  "dfddcdfcfc644455fffffff66676ffffffff4455f57555ffffff6444f4f444f4744454755f55f44c5f755f",
  "556444ffe4445ce667f675555564645f666f76644f54f6f676efcfff75555566f67fff64ff5f7ff5ff64f4",
  "ffffffff64f5ff75f5ffffff4f64f4ffffff5f6ff45f75f54f6cfccfedfd4f64ffcf64fccf65f44f6ff44f",
  "64ff4f66f44f6ff44f64f45f7df55f75f54ff4f4ccccdd575f5df4445cffffffff445ff5755dffffff44f4",
  "fc4f44fc54f4fc5555ff444cfceeefff4444ffc4445cf445dc44445f44645f4f465c444f5c44445c666efe",
  "dddddd44f47cf4445ffffffff44454ffffffff6677f57555ffffffc444f4c444f4d44454d55555c44c5ccc",
  "cdddc44fffc4445cc4f5d4c44454ccecffc44654c44f54cccfdce66ef6d55555c4f474g144/ccfcfd575ff",
  "5f44474ffffffff44f5f57575ffffff6666f64444f4544474555575444cfc44f575ddddffdf557fff45f44",
  "444744f647fcccefc4f4f74ff4474444cf455557544f474c4f455fffffff4f454fffffffff455f5f555fff",
  "fffc4f4ffc4f4f4d4ff54ffffffc4fc5cffffffc4f4ffc4f45cc4f5d4c4f454c4f45fffffffc4ff54c4f45",
  "4c4fcf4ddfdddc4f474444c5f575f55f44c54ffffffffccddfdfdddffffff444cf4444cf4544c54777f774",
  "44c5cffffff444cffc44c5cf44dd444fc54666f7f444e54444f54fffffff44cf4555f5544fc74eeeeffffd",
  "fddg14/ccddfdfdddffffffecccfcecfcfcfcccdcfddddfecccdfeccdddecfcffecccdceccdfcfddddfece",
  "cdfffffffeeeffeffffffecfcfcfdddddecfcff666677777f77f66676ffffffff6677f77777ffffff6666f",
  "66f66f67f6f76777777eeeefe6667f76f66ffe6667fe667f666667666667f666676666f7f666676666ef67",
  "7777766f676g13/4c456ffffffffe677f5f557ffffff44c4fff4f4f6dcccde55d5574fcc5e44c55744c4ff",
  "ffffffc4c5d655d55766e67fcccefe44cf5644c456f4ccf6ddddfff4f4f65d555f5f5f5dfcccdcffffffff",
  "667ffd755dffffff4c44fcffffff5c445fdddddd4f4c5c6e677fcfccffcc445cee6ffe4c445cfc645f4c46",
  "5c4cff5c4c445c4c4cfc5d555d4cf47cf67677777f77fefefeg24/6676f6f676f67676767f7777667e7e77",
  "77776676ffe6767eef77f6f6767f66767ff67676667f766ff676667ef6ffffff66f676"]

/-- Packed bitset 25 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask25 : Nat := sunMask% [
  "eeeeffffdffdfccefcg31/cccfffddfdddfdddfeefefecffdfdeefeffccfcfceeeffeccfeddececfffffff",
  "fdfdfdg20/efefeffffffdfdg46/dcfdffdffdfffffffcdg10/efffffcdcfdfffffffdfefffdfffffddcfd",
  "fffefffcfeg10/dffffffeefffffff5ffcc74ffffffffcd5g19/dfccf4ffdfdfdfdd5dg12/7ffeffdffd7d",
  "ffffffffcf54ffecff7ffffd7fefff7ffe7e5fdeg11/d75eefefffffffffefefeg30/eefeg20/eeg10/eff",
  "effeefffefefefeg18/eefffffeg24/dffdfdfdfdg13/dfddg13/dfddfdfddfdddddddfffffffddfdfdg24",
  "/ddffffdffffddddfdg26/66e7ff77ffdfc6e74fffffffff555fdfffdg13/eecfcf466fff77777fffe7efe",
  "f77ffffffffc747dfffffff67676f575ffff66f6f5ffdff777fff57g17/ee77fffff7g14/e777g20/eff6f",
  "fef7ffff77fffff7g10/effffe67effffffffe67fffffffffeffeffffffffeefeg15/e76ffffffdfdfffff",
  "ceg15/dffdg13/cecefffccedfddfffffeffffddffdg13/efefffeeeeg10/eeffdddfdfffffffcfdefffff",
  "fffcfffff77f7f7fffffff55d7dffffffff5f57f57ddg14/555fff77ff7775df5ffffff7ff77g14/ddddd7",
  "55ff7ffffffff77fff7ffff77f77fff5dfffffffffdfdf5e666f7ffffffffcff6ffffffff6g21/ceccfeff",
  "46d6d5f5dff77fffc4fddff6feffef67fedccddfef4cd6g13/77fffe67ffed57g10/cfff6fffffff77g17/",
  "7f7g19/efeefeg12/6f7e7e66ff7f7fffffe67efffefffeefeffe6f6eff6feeff777fffe66e7fe66efffff",
  "fff6eff7fffffffffdg17/ddfdfffdg16/ddfdffdffdg17/dffffffffdfffffddfdffddfdg11/dg14/ddg1",
  "1/dfdg145/eeeffdf5f75f44cg15/57f5g13/5444f6f4565d55d775fffffff6ff7f7efeffd444fcfccdfcf",
  "edcdc546fff5f6ff554ffdffefefe755dffffffff7dfd757f6ff75f5ffdf5g15/df57fdg13/d55ffdfc5fd",
  "4ffffff767fffeeffdd7g12/ccfde45ffdc447fffdfffff575fffffffffccefffffffff5ffff5g14/eg11/",
  "cfddg18/ddfdfdfcdfdcddfdfffefffeffffffeeffffcccdfccccfdccccddeffedffdfffffddcfdfeeeffe",
  "ffcfffffffffccfdffffefffdfdfffffecfdg31/dcdfcfdcededdfdddffffffdffdddfffeffdfccffffeff",
  "eddccffffffffdfeefcffffffffefffffcfffffffffdffefc6e667ffffffff66e76ffffffffcffff77f77g",
  "19/446d675ff55fffffff7ff7fffffffefcefceeefffffd75567e6ff6f6ff6746fdff6fffeg12/effeffff",
  "ffffdf7ffdffecf5ffffffffe5f5ff7ff5g26/7ff5effefeefffff6ff6ffcfecfcffefff6f6fff7fefff4f",
  "66ffdfefff6f76fe7f7fffffffff6ffcf4feeeff7f7ffffe6ffeffffffff77g20/ef66feg12/777fffeeff",
  "fff6g16/e667ff7777ff6f7efeffffff6666fe667effffffff6efefeg13/cfff6g11/7f5ff5g13/c4fffef",
  "cffdedfff5ff6ff7eccffdfe6ffffd5ff7fffffffc4ffd6ccg10/dcffdfffffffeg11/eeff76g144/effff",
  "f575ff5f54d76ffffffff55f5f5fd7dg12/4745fefd577f755f7defffff45f57dg18/4d6df46f65ffcfeff",
  "dffffffff677f67efffffffff7dfd75f7f777fffffff6fc74fffffffff55df7fd5dg12/e6f6f7f6ff76fff",
  "fffe6ff7effffffeff7ffe6f4fceefffee6fe76f6f6ffffffffdeffdfe6feffc7feg14/6efeff5fdff5fcc",
  "f76ffffffffcdfdfdfddg13/cccffcfccede7ffff7effffeffffff6efeffccfcfcfceddc5dfd577eefffef",
  "eefdffeg10/dddg14/efeeffffdffdg19/dfdfdg12/ecfcfcfecefcg12/ecfffdeefeffefcdfceccdfcfdd",
  "dffeceg10/eeg10/dfcg14/6f7ff7ffffffff7g11/7ff7fffff7g12/6ffff6ff7ff67f7fffeffffe67ffff",
  "6g11/effffe777fffffffff7ffff7777fff6f7ffe7f7fffffffff6ffff6g13/4ce7effffffffe77ff7ffdg",
  "14/4f6fefccffe7ddf5f6ffe7f44f57fe6f6ffffffffccedfe55d57f66e6ffcffefe54efdfe6e67efcecff",
  "fffffffdfdff7f7f7f7f5ffdffdefcffffffff777fff7f5g21/767fdfdfddfffe7eeff77fffffffdf57fdf",
  "fffff4f56ddff76ffdff6fc5fffdfef767ecfdeffffffffeffe7ff7f77f77g41/e76fff67f7efffffff67e",
  "7f77ff7f66f6ffe77f7efffffef6767f6ff6ffff76fe7f7fff6ff67e667effffffff6eff7e"]

/-- Packed bitset 26 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask26 : Nat := sunMask% [
  "eeeeffffdffdfccefcg31/cccfffddfdddfdddfeefefecffdfdeefeffccfcfceeeffeccfeddececfffffff",
  "fdfdfdg20/efefeffffffdfdg46/dcfdffdffdfffffffcdg10/efffffcdcfdfffffffdfefffdfffffddcfd",
  "fffefffcfeg10/dffffffeefffffff5ffcc74ffffffffcd5g19/5fccf4ffdfdf5fdd5dg12/7ffeffdffd7d",
  "ffffffffcf54ffecff7ffffd7fefff7ffe7e5fdeg11/d75eefefffffffffefefeg30/eefeg20/eeg10/eff",
  "effeefffefefefeg18/eefffffeg24/dffdfdfdfdg13/dfddg13/dfddfdfddfdddddddfffffffddfdfdg24",
  "/ddffffdffffddddfdg26/66e7ff77ffdf46e74fffffffff555fdfffdg13/eecfcf466fff77777f7fe7efe",
  "f77ffffffffc747dfffffff67676f575ffff66f6f5ffdff777fff57g17/e677ffff77g14/e777g20/eff6f",
  "fef7ffff77fffff7g10/effffe67effffffffe67fffffffffeffeffffffffeefeg15/e76ffffffdfdfffff",
  "ceg15/dffdg13/cecefffccedfddfffffeffffddffdg13/efefffeeeeg10/eeffdddfdfffffffcfdefffff",
  "fffcfffff77f7f7fffffff55d7dffffffff5f57f57ddg14/555fff77ff77755f5ffffff7ff77g14/ddddd7",
  "55ff7ffffffff77fff7ffff77f77fff5dfffffffffdfdf5e666f7ffffffffcff6ffffffff67g20/ceccfef",
  "f46d6d5f5dff77fffc4fddff6feffef67fedccddfef44d6g13/77fffe67ffed57g10/cfff6fffffff77g17",
  "/7f7g19/efeefeg12/6f7e7e66ff7f7fffffe67efffefffeefeffe6f6eff6feeff777fffe66e7fe66effff",
  "ffff6eff7fffffffffdg17/ddfdfffdg16/ddfdffdffdg17/dffffffffdfffffddfdffddfdg11/dg14/ddg",
  "11/dfdg145/eeeff575f75f44cg15/57f5g13/5444f6f4565d55d775fffffff6ff7f7efeffd444fcfccdfc",
  "fedcdc546fff5f6ff554ffdffefefe755dffffffff7dfd757f6ff75f5ffdf5g15/df57fdg13/555ffdfc5f",
  "d4ffffff767fffeeffdd7g12/ccfde45ffdc447fffdfffff575fffffffffccefffffffff5ffff5g14/eg11",
  "/cfddg18/ddfdfdfcdfdcddfdfffefffeffffffeeffffcccdfccccfdccccddeffedffdfffffddcfdfeeeff",
  "effcfffffffffccfdffffefffdfdfffffecfdg31/dcdfcfdcededdfdddffffffdffdddfffeffdfccffffef",
  "feddccffffffffdfeefcffffffffefffffcfffffffffdffefc66667ffffffff66e76ffffffffcffff77f77",
  "g19/446d675ff55fffffff7ff7fffffffefcefceeefffff57556766ff6f6ff6746fdff6fffeg12/effefff",
  "fffffdf7ffdffecf5ffffffff65f5ff7ff5g26/7ff5effefeefffff6ff6ffcf64fcffefff6f6fff7fefff4",
  "f66ffdfefff6f76fe7f7fffffffff6ffcf4feeeff7f7ffffe6ffeffffffff77g20/6f66feg12/777fffeef",
  "ffff6g16/e667ff7777ff6f76feffffff6666fe667effffffff6efefeg13/4fff6g11/7f5ff5g13/c4fffe",
  "fcffdedfff5ff6ff7eccffdfe6ffffd5ff7fffffffc4ffd6ccg10/d4ffdfffffffeg11/eeff76g144/efff",
  "ff575ff5f54d76ffffffff55f5f5fd7dg12/4745fefd577f755f7defffff45f57dg18/456df46f65ffcfef",
  "fdffffffff677f67efffffffff7dfd75f7f777fffffff6fc74fffffffff55df7fd5dg12/e6f6f7f6ff76ff",
  "ffffe6ff7effffffeff7ffe6f4fceefffee6f676f6f6ffffffffdeffdfe6f6ffc7feg14/6efeff5fdff5fc",
  "cf76ffffffffcdfdfdfddg13/cccffcfccede7ffff7effffeffffff6efeffccfcfcfceddc5dfd577eefffe",
  "feefdffeg10/dddg14/efeeffffdffdg19/dfdfdg12/ecfcfcfecefcg12/ecfffdeefeffefcdfceccdfcfd",
  "ddffeceg10/eeg10/dfcg14/6f7ff7fffffff77g11/7ff7fffff7g12/6ffff6ff7ff67f7fffeffffe67fff",
  "f6g11/effffe777fffffffff7ffff7777fff6f7ffe777fffffffff6ffff6g13/4ce7effffffffe77ff7ff5",
  "g14/4f6fefccffe75df5f6ffe7f44f57f66f6ffffffffccedfe55d57f66e6ffcffefe54efdf66e67ef4ecf",
  "ffffffffdfdff7f7f7f7f5ffdffdefcffffffff777fff7f5g21/767fdfdfddfffe7eeff77fffffffdf57fd",
  "ffffff4f56ddff76ffdf76fc5fffdf6f767ecfdeffffffffeffe7ff7f77f77ff7g38/e76fff67f7effffff",
  "f67e7f77f77f66f6ffe77f7efffffef6767f6ff6ffff76fe7f7fff6ff67e667effffffff6eff7e"]

/-- Packed bitset 27 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask27 : Nat := sunMask% [
  "feg11/cfffcg31/cfdfffffffdfffdffffffffefffffeefffffdfdfdeeffffeffffffdfdg33/efffefffff",
  "fdg54/dg10/cg17/cdg16/dg17/eg28/dg41/cffffffdg52/dg11/edg16/dfeg11/efffeg31/eg22/eg17/",
  "eeg28/eeg94/dg29/dfffffdg48/eg43/6fffff7f7fffffffff7g23/efefff7fffff6f6fffffffff7g25/7",
  "g93/7g43/7g15/eg33/efefffefffffdg37/eg11/eg17/eg14/7ffff7fffffffdfdfdg31/dfdffffffff7f",
  "fff5ffffff7g23/7ffff7g27/dfffffffffdfdfffffeg13/eg30/effdfefffffeddg19/efffffffeffffff",
  "fffdg27/dg11/dg55/efeg31/efeg23/eg11/efffffeg113/dg29/dg161/effdffff7fffcg32/7ffcf6fff",
  "fff5ff7f7g12/7ffefffffcfefffffffffcfe5g10/7fffffffffefe7ffdffffffff7ffff7ffffffdffffdg",
  "41/dfeg16/eg18/eg10/ceffffdg17/cg11/dg64/eg41/eg23/eg67/dfdfdfffefeddfdfdffffffdffdfff",
  "ffefffffcg11/cffffffffdffffdg24/dffefffeg11/efff6g37/efffffffffdg24/eg10/d6g10/7ffffff",
  "fefffeg33/eg56/effffffffeg29/effffffff6ff6g119/7fffff7g14/7ff7ff7g11/7g22/eg30/ecfffeg",
  "18/dfffffeefffffdg10/effffeccg22/eg12/efffeg155/7fdfff7g30/7g11/7g11/7g23/6ffff66fffff",
  "dg17/6g20/7g11/efeg30/eefffffefff6g18/eff7fffefeffeeffffeffef6fef7g14/eefefffffeg14/7e",
  "feffdffff5fcfff6g31/cfffcfefefe7ffff7g12/7ffffffcfcfcfcg10/7ffffffffefdg33/eg44/eefefe",
  "fefefcg12/eg14/dfcg12/edg23/dfcg19/7g29/7g23/e7g11/6fffff6g11/efffff7g16/7ffffff6ffffe",
  "g12/7ffff6g13/cfefeg31/dfefefefffefdg16/eeg10/cffffffff5ffeef7fffffefeffffffeff6fefdfc",
  "fffffffffdfdg13/dg45/effdffffdg23/dg18/dffefeffffffeffefefffeg11/eg51/efefffefffeg12/7",
  "fffff6eg19/7ff6ff7fffffffeffffffeff6fe6ffeg14/"]

/-- Packed bitset 28 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask28 : Nat := sunMask% [
  "7ef7f7ff7f7ffee776g15/7f7g13/e67ffffe7767f777f7f7f7fefef776ef7ffffffffee6fffefefff7f77",
  "7g32/efffeffffffdfdg17/dfdg27/cfdcfdfffddddfdfcdeffdffffffefffffcdcfffffffffdfefdfddef",
  "dcfffffffdcffdcfeg18/effdffff5ffcc5fffffffffdddg19/6feff4ffdddfdfdfdg13/4g26/d5fdfff7d",
  "ffffff6fcc5f4fdg14/4fefefffffffffcfcdefffffffffddg19/eefcfdfffffffdffdffdfddfecfdddeef",
  "effeffcdfeefffffffefffdfddffdffdfffffffecfddcg29/dffffdg36/dffdfddffffffdfffdfdddffddg",
  "11/dg11/ddffffddffddfffffffdffdfdfdg17/7fffff7ffffc4fdfffffffffdg22/e67f4ffe7f4ff77f7f",
  "fffdfff67f7fcf7fffddfddffffffffdffcfd77fffe67f6fffffffceffdfd5g20/7ffff77g15/7g25/7fff",
  "f7g40/77g42/7ffffffffdfffffcg34/eeefffefedffdffdffddedffdcfdffffffffcdeffffefffffcedff",
  "fffdffceedg16/eg14/7ffff7fffffffd4d5g11/dfff7g15/7d6dffffffff7f5dfdffffffed4fdf7dfdfff",
  "ffffffd7fff6f4df6ffffffff6f54g14/6g10/dfffffffeg10/cfdefffffffffddg19/edecfcffffdcddfd",
  "dfdddcdffffffffdfcfffffffeffffffefecdcffffffddffddffffffdddfdcfdcefffffffffdfffdg145/e",
  "feffdfdg18/dg21/eeefcffdffdffffffdffcffcedffdfeffffeeddffcecfffdfdffdffffffdeeefcfffff",
  "fcefcfdcfecg13/dg150/5f5f77ff54g16/7g23/ddff5fd5f7ffffffff6f777ffefffffefeff6fffffdcde",
  "5ff55fff7f77ffffffdffcde5fddffffffff7ffff7g203/eg32/efffffeffeffeg17/effeffeg18/eg45/d",
  "fdfdffdcdeddfdddddfdffdfddddffffffcddcffefffffcfdcdfffffffddfffdg12/cfdg10/dfffdg13/ef",
  "f76g10/dg24/5ffffff7fff75ffff5fffffff6effffefffffeg10/d6fff5ffffff7g24/7g19/e6g11/7fff",
  "ff7g22/eg12/effeffffffffefffffeffffefff6fefffffe7ffffe6ffffffff6ff6g14/7g13/7fffff47g1",
  "7/7g14/7f65fffef4ff5d55ff5d5dffeeeffffefcffdddffffd5fffcf65fffd75ffff7effffffffeeeeff6",
  "ffeffffffff5cg31/7g20/effefefff6f6dfff57ffff7fdfffdfcdffffcdfedecfffffcff6f6g24/effeg1",
  "3/7g157/d4576ffffffff55ffff77g14/6d6ff6ffd5ff7f7f7fdfddfffff577ddfdg10/efff4f6d766f657",
  "fddeg12/5776feg10/dfff7fff7f7fffffffffeg17/7g14/effffffeff76fffffffffeffffffffeef7ffee",
  "feffeeffffeff676fef77g13/eefefffffeg14/7e7eff5f7ff5fc5ff6ffffffffddg21/cfffcfedcf67fff",
  "f7dddg15/ccfcfcfd5fffdffdff7f7ffffc7ef5g14/dfffffffff5cfff4fefeffffdg39/eefefefecefcfd",
  "fddffffcdffccddfecfeffefdddceccfffffdddfeceg21/edfcfffffffffeffffff7ff7fffffffe7g20/7g",
  "17/6fffffeff7ff7fffffffefff7g14/7g10/e7ffffffff7g11/6ff7g10/efff6g13/cce5eg15/7g15/cf6",
  "fefecfdefdd55fdfdf5fffffffccg10/cfefffffffffeee77ffffefeffffffcfc45efdecfffffffffdffff",
  "ff7fffff7fffffdcdeg38/dc5fdfdddfdffc5fef7f7fffffffdfdfddg14/7d5fdffefcffffffcfde5fffdc",
  "ffffffffdg11/7f7f7g38/e76fffeff7fffffffff7e7fff7f7f6effffeffeg10/777f6ff77ffe7e7ffffff",
  "f6ff67f6f7eg14/"]

/-- Packed bitset 29 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask29 : Nat := sunMask% [
  "7ef7f7ff7f7ffee776g14/77f7g13/e67ffffe7767f777f7f7f7fefef776ef7ffffffffee6fffefefff7f7",
  "77g32/efffeffffffdfdg17/dfdg27/cfdcfdfffddddfdfcdeffdffffffefffffcdcfffffffffdfefdfdde",
  "fdcfffffffdcffdcfeg18/eff5ffff5ffcc5fffffffffdddg19/6feff4ffdddfdfdfdg13/4g26/d5fdfff7",
  "dffffff6fcc5f4fdg14/4fefefffffffffcfcdefffffffffddg19/ecfcfdfffffffdffdffdfddfecfdddec",
  "feffeffcdfecfffffffefffdfddffdffdfffffffecfddcg29/dfdffdg36/dffdfddffffffdfffdfdddffdd",
  "g11/dg11/ddffffddffddfffffffdffdfdfdg17/7fffff7ffffc4fdfffffffffdg22/e67f4ffe7f4ff77f7",
  "fdffdfff67f7fcf7fffddfddffffffffdffcfd77fffe67f6fffffffce7f5fd5g20/7ffff77g15/7g25/7ff",
  "ff7g40/77g42/7ffffffffdfffffcg34/ceefffefedffdffdffddedffdcfdffffffffcdeffffefffffcedf",
  "ffffdffceedg16/eg14/7ffff7fffffffd4d5g11/dfff7g15/7d6dffffff7f7d5df5ffffffed4f5f7dfdff",
  "fffffffd7fff6f4df6ffffffff6f54g14/6g10/dfffffffeg10/cfdefffffffffddg19/edecfcffffdcddf",
  "ddfdddcdffffffffdfcfffffffeffffffefecdcffffffddffddffffffdddfdcfdcefffffffffdfffdg145/",
  "efeffdfdg18/dg21/eeefcffdffdffffffdffcffcedffdfeffffeeddffcecfffdfdffdffffffdeeefcffff",
  "ffcefcfdcfecg13/dg150/5f5f77ff54g16/7g23/ddff5fd577ffffffff6f777ffefffffefeff6fffdfdcd",
  "e5ff55fff7f77ffffffdffcde5f5dffffffff5ffff7g203/eg32/efffffeffeffeg17/effeffeg18/eg45/",
  "dfdfdffdcdeddfdddddfdffdfddddffffffcddcffefffffcfdcdfffffffddfffdg12/cfdg10/dfffdg13/e",
  "ff76g10/dg24/5ffffff7fff75ffff5ffffff76effffefffffeg10/d6fff5ffffff7g24/7g19/e6g11/7ff",
  "fff7g22/eg12/effeffffffffefffffeffffefff6fefffffe7ffffe6ffffffff6ff6g14/7g13/7fffff47g",
  "16/77g14/7f65fffef4ff5d55ff5d5dffeeeffffcfcffdddffffd5fffcf65ff5d75ffff76ffffffffeeeef",
  "f6f7effffffff5cg31/7g20/edfefefff676dfff57ffff7fdfffdfcdffffcdfedecfffffcff6f6g24/effe",
  "g13/7g157/d4576ffffffff55ffff77f7g12/6d6ff6ffd5ff7f77775f5dfffff577ddfdg10/efff4f6d766",
  "f657fddeg12/5776feg10/dfff7fff7f7fffffffffeg17/7g14/effffffeff76fffffffffeffffffffeef7",
  "ffeefeffeeffffeff676fef77g13/eefefffffeg14/7e7eff5f7ff5fc5ff6ffffffffddg21/cfffcfedcf6",
  "7ffff7dddg15/ccfcfcfd5fffdffdff7f7ffffc7ef5g14/5fffffffff5cfff4fefeffffdg39/eefefefece",
  "fcfdfddffffcdffccddfecfeffefdddceccfffffdddfeceg21/edfcfffffffffeffffff7ff7fffffffe7g2",
  "0/7g17/6fffffeff7ff7fffffffefff7g14/7g10/e7ffffffff7g11/6ff7g10/efff6g13/cce5eg15/7g15",
  "/cf6fefecfdefdd55fdfdf5fffffffccg10/cfefffffffffeee77ffffefeffffffcfc45efdecfffffffffd",
  "ffffff7fffff7fffffdcdeg38/dc5fdfdddfdffc5fef7f7fffffffdfdfddg14/7d5fdffefcffffffcfde5f",
  "ffdcffffffffdg11/7f7f7g38/e76fffeff7fffffffff7e7fff7f7f6ef7ffeffeg10/777f6ff77ffe767ff",
  "fffff6ff67f6f7eg14/"]

/-- Packed bitset 30 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask30 : Nat := sunMask% [
  "g13/efffeg54/efffffeeg10/eeffffeg42/efffeffffffdg52/dfdfffdffffffcdg10/efffffcdg16/ddg",
  "11/dfffdeg28/dg41/dffffffdg59/efffffcg16/dfefefffffffffcfcfeg35/dg18/ecffffeefeffeffcf",
  "feefffffffefffdfdfffdg10/ecfdg86/dfffffdg29/dfffffdg17/dg30/cg43/7fffff7f7fffffffff7ff",
  "fef7fffdfffdg13/df7fffef7fffffffffcfffffdg21/7g21/7g71/7g101/efffdfffffdfffffdg25/efff",
  "ffffffcfeg17/eg14/7ffff7fffffffdg35/dg10/7ffffdffffffeg23/6ffff7g37/dfffffffeg13/effff",
  "fffffdg23/dfdfffffddfffffdg22/efffffffffdfdg18/dffffdfffeg13/dg145/efeg23/dg45/efffffe",
  "fffffefdg21/efefffffffffefffffffcg164/dffffffffcg44/dg17/7ffefffffefefffffffffcff5g22/",
  "e5ffdg283/eg67/dfdfffffeffdffdfdfdffffdg11/dffcg11/cffffffffddg29/dg17/efff6g47/dg18/e",
  "fffffeg10/d6g56/eg11/7fffff7g38/eg38/effffffff6ff6g71/dffffffff5df7ff5g17/ddfffffdffff",
  "fff5fffff5g20/7g11/ddg76/dfffffefffffcffffedfffffeg29/eg174/dfff7g30/7g11/7g35/6ffff76",
  "fffffddg16/6g12/dfffffff7g11/eg43/7g18/eef7ffeefeffeeffffeffef7feg16/eefefffffeg14/7ef",
  "effdffff5fdfff7g31/dfffdfffef77ffff7ddg23/dg10/7ffffffcfeg26/dcfffcfefeg53/efdg13/dfff",
  "feefeffeffdfcfdg10/edg22/edfcg19/7fffffffeg21/7g37/eg51/eg13/efffeg13/cfefeg15/7g15/dg",
  "11/dg16/eeg10/cg11/eef7fffffeffffffffcff4fefdfcfffffffffdg19/efeg42/dg23/dffffdg18/dff",
  "effffffffeffefffffeffffffffdg83/7fffffeffeg14/6ff7fffeg10/6ff6ffeffeg14/"]

/-- Packed bitset 31 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask31 : Nat := sunMask% [
  "7ff7f7fffffffef7f6g15/7f7g15/7fffffff7g19/ef7g20/7ff7g37/eg109/dg11/dg28/dffffdfffeg11",
  "/dg25/dfffdg20/dg26/dg14/effcffeg16/cfeg13/cfefffffffffdg56/effcg11/efffdfdfffdg10/eff",
  "ffcg71/dfffffdg18/dg23/dfffffdg48/eg39/5fffffdg15/7fffcfffffdfffdg13/dfffffef7ffffffff",
  "fcfffffdg21/7fffff7g15/7g173/eg41/eg29/eg14/7ffff7g43/dg28/7dg16/6ffff7g45/eg13/efffff",
  "ffffdg23/dfdg27/dfffffffefffffffffdffffffffdg20/eg159/efeg23/dg45/efffffefffffefdg21/e",
  "g11/efffffffcg164/5ffffffff6g71/efefffffffffcff5ff5g14/dffffe7ffdg283/eg21/eg45/dfdfff",
  "ffdg26/cdfcffffffffeffcffffffffddg16/eg34/6g35/7g24/7fffffeg16/d6g56/eg143/7g35/5fffff",
  "6g23/cg14/cff5fffff5g14/eefeff6ffeffffffffdg32/7g29/eg20/cfffffeffeffffffffcg29/effeg2",
  "07/dfff7g42/dfffff7fffffddg15/77g20/7g11/eg17/7g25/7g18/eef7ffeefeffffffffeff6f7feg16/",
  "eefefffffeg14/7g10/5fffff7fffffffffdg25/dfffcf7g49/eg28/dffffdfeg55/efdg13/effffecfeff",
  "effdfcg12/edg22/edfcg27/eg59/eg51/eg17/eg13/efefeg15/7g15/df7g26/ccg22/eef7g17/4fefdfc",
  "g29/cfeg71/dg18/dg11/cffffffffcg92/7fffffeffeg14/6ffffffeg10/6ffeffeffeg14/"]

/-- Packed bitset 32 in the quad geo8r03pos z certificate. -/
noncomputable def certificateQuadGeo8R03PosZMask32 : Nat := sunMask% [
  "fff7f7fffffffff7f7g41/6g17/7eef7g23/7g37/eg59/efffffffdfffffdg35/dg37/efffffffdg66/dg4",
  "1/effeffcg16/efeg11/dg53/dfffffdfffdffffffeffeg11/efffdfffffdg10/eefffeg77/dg17/ddg23/",
  "ddffffdg92/7f7g15/7f7fef7fffffffdg15/7fffeg11/eg27/7fffff7g15/7g71/7g99/eg11/dfffffdg1",
  "3/eg11/eg29/eg19/7fffffffdg35/dg23/dfffffdg21/7g331/efeg69/efffffeg16/dg11/dg11/eeffff",
  "cffeg164/dffffffff7g61/7fffeg17/effdg22/edg220/eg65/eg21/eg45/dfffffffffefffffffdfffff",
  "ffffdffffffdffeg11/effffffffddg112/eeffffeg17/eg200/7g35/7g21/efffffeffffdg11/cff7ffff",
  "f7g14/eefeffeffeg41/7g29/6f7g18/cfffffcffeffffffffcffef7g24/effeg171/dg82/cfffffefffff",
  "ddg15/7eg20/7g55/6g24/eefeffffffffeff6f7g18/eefefffffeg20/dffff5fffff7g37/efef6fffffff",
  "dg16/eefefeffffffdg12/eg33/eg149/7g29/7g23/eg13/efff7g47/6g17/eg13/dg35/df7fffeg23/cg2",
  "5/7g17/6fffdfeg98/dg23/dg11/effffffffeg69/eg28/effeg14/effffffeg10/eff6ffeffeg14/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R03PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R03PosZMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R03PosZMask2
private noncomputable def m2 : Nat := (sunMask% ["g4320/"])
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R03PosZMask3
private noncomputable def m4c0 : Nat := certificateQuadGeo8R03PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R03PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R03PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R03PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R03PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R03PosZMask9
private noncomputable def m9c0 : Nat := certificateQuadGeo8R03PosZMask10
private noncomputable def m10 : Nat := certificateQuadGeo8R03PosZMask11
private noncomputable def m11 : Nat := certificateQuadGeo8R03PosZMask12
private noncomputable def m12 : Nat := certificateQuadGeo8R03PosZMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R03PosZMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R03PosZMask15
private noncomputable def m14c0 : Nat := certificateQuadGeo8R03PosZMask16
private noncomputable def m15 : Nat := (sunMask% ["g4320/"])
private noncomputable def m16 : Nat := (sunMask% ["g4320/"])
private noncomputable def m17 : Nat := certificateQuadGeo8R03PosZMask17
private noncomputable def m18 : Nat := (sunMask% ["g4320/"])
private noncomputable def m19 : Nat := (sunMask% ["g4320/"])
private noncomputable def m20 : Nat := certificateQuadGeo8R03PosZMask18
private noncomputable def m21 : Nat := certificateQuadGeo8R03PosZMask19
private noncomputable def m22 : Nat := certificateQuadGeo8R03PosZMask20
private noncomputable def m23 : Nat := (sunMask% ["g4320/"])
private noncomputable def m24 : Nat := (sunMask% ["g4320/"])
private noncomputable def m25 : Nat := certificateQuadGeo8R03PosZMask21
private noncomputable def m26 : Nat := certificateQuadGeo8R03PosZMask22
private noncomputable def m27 : Nat := (sunMask% ["g4320/"])
private noncomputable def m28 : Nat := certificateQuadGeo8R03PosZMask23
private noncomputable def m28c0 : Nat := certificateQuadGeo8R03PosZMask24
private noncomputable def m29 : Nat := certificateQuadGeo8R03PosZMask25
private noncomputable def m29c0 : Nat := certificateQuadGeo8R03PosZMask26
private noncomputable def m30 : Nat := (sunMask% ["g4320/"])
private noncomputable def m31 : Nat := certificateQuadGeo8R03PosZMask27
private noncomputable def m32 : Nat := (sunMask% ["g4320/"])
private noncomputable def m33 : Nat := (sunMask% ["g4320/"])
private noncomputable def m34 : Nat := certificateQuadGeo8R03PosZMask28
private noncomputable def m34c0 : Nat := certificateQuadGeo8R03PosZMask29
private noncomputable def m35 : Nat := certificateQuadGeo8R03PosZMask30
private noncomputable def m36 : Nat := certificateQuadGeo8R03PosZMask31
private noncomputable def m37 : Nat := (sunMask% ["g4320/"])
private noncomputable def m38 : Nat := certificateQuadGeo8R03PosZMask32
private noncomputable def m39 : Nat := (sunMask% ["g4320/"])
private noncomputable def m40 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [34362, 77, 126917, 266318, 27075, 180, 217470, 127360, 104187, 48881, 266359, 48500, 107005,
    100799, 136227, 103079, 256, 94176, 125485, 180182, 37615, 64478, 37628, 78965, 52615, 94144,
    260730, 10382, 94361, 148648, 139334, 315974, 157876, 107855, 272225, 61582, 10291, 107113,
    285678, 198493, 303110, 303879, 100922, 229266, 199489, 64569, 94728, 139972, 217508, 95168,
    115582, 95090, 303778, 169491, 129441, 272262, 211439, 260149, 37706, 109201, 643, 331586,
    266432, 103514, 95353, 95188, 196141, 53652, 12192, 45227, 139966, 177857, 95207, 44763,
    284668, 79997, 80307, 94813, 11622, 11658, 80623, 95565, 54031, 44109, 266525, 286076, 258400,
    101230, 52722, 235137, 27596, 125226, 11514, 28565, 42960, 1023, 199612, 289942, 180294,
    233585, 248810, 35046, 95129, 104133, 11738, 107144, 150555, 377310, 48593, 209415, 101008,
    260895, 361408, 266570, 157928, 166799, 221045, 70302, 125154, 126958, 12158, 111841, 167011,
    319296, 128555, 136436, 168463, 28346, 206226, 95260, 95632, 71029, 158915, 217558, 872,
    80339, 95485, 150751, 150770, 108870, 1165, 208757, 208195, 302158, 95456, 35940, 1614,
    266624, 35113, 189547, 11690, 268478, 260916, 162033, 5302, 70746, 28721, 35883, 1268, 129953,
    68493, 127495, 96154, 217744, 80666, 36140, 2534, 39684, 185837, 206475, 2052, 187426, 29667,
    40033, 129168, 294473, 208904, 117433, 158570, 147255, 2306, 193899, 36089, 211612, 130119,
    255538, 85609, 351570, 271527, 64129, 136970, 348725, 239622, 310454, 211749, 197620, 44145,
    357781, 294238, 46343, 107312, 127771, 321166, 187613, 163609, 379764, 269667, 30963, 326884,
    164206, 291574, 164219, 63748, 29858, 67467, 220826, 268508, 180338, 414018, 253878, 142852,
    339875, 193674, 261534, 54843, 255622, 194051, 28878, 84379, 81988, 250292, 209092, 240740,
    101779, 96412, 294252, 198526, 372200, 351843, 209498, 151173, 12461, 201684, 235299, 226818,
    66483, 96496, 74329, 40709, 163566, 142257, 48542, 49817, 302528, 81528, 96595, 291357, 72159,
    200387, 130611, 273351, 31135, 123707, 229669, 322594, 162142, 96744, 196602, 50679, 16537,
    138794, 123399, 65401, 198596, 311626, 388293, 194160, 15209, 96834, 40901, 285728, 338160,
    177981, 233920, 188528, 170491, 270582, 267889, 195726, 65631, 107538, 190242, 164700, 15769,
    53162, 393436, 261773, 131355, 41273, 282599, 73968, 73999, 105814, 67607, 281097, 378416,
    250604, 206171, 40518, 304643, 50337, 241455, 72762, 153620, 186079, 340674, 237024, 12617,
    1880, 327232, 80754, 335537, 140227, 142936, 165853, 82863, 127504, 49740, 95716, 376042,
    198357, 267964, 223196, 169177, 233617, 151130, 285514, 36287, 200187, 39758, 14913, 123335,
    13155, 108016, 282447, 373567, 167348, 222657, 56288, 242431, 151610, 268583, 226594, 237100,
    362106, 40792, 217852, 226866, 136805, 137110, 110124, 15100, 322754, 116868, 212265, 97739,
    249596, 152307, 130714, 299268, 170791, 16588, 97802, 107455, 137219, 325230, 364424, 338117,
    164561, 96005, 105464, 46456, 40889, 97861, 50174, 123771, 85673, 280819, 40296, 40307, 65173,
    66805, 212544, 54635, 16897, 40350, 15325, 152518, 137394, 218037, 147492, 132088, 368572,
    84913, 15523, 212363, 105115, 131051, 196628, 221409, 84998, 313001, 83713, 300695, 56009,
    132228, 102230, 218098, 47031, 14566, 321443, 254996, 85124, 109904, 190547, 132638, 294354,
    206806, 267171, 31856, 17555, 261478, 63476, 30507, 131374, 200664, 131459, 132774, 55560,
    68824, 5288, 167639, 74270, 101684, 13556, 71564, 2682, 261334, 72872, 81939]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [38278, 113088, 35651, 49776, 29004, 169203, 97619, 131586, 117499, 282514, 189757, 179474,
    143220, 282574, 124719, 73326, 112757, 130730, 316169, 218297, 83489, 362157, 117690, 255920,
    414035, 409852, 144019, 229516, 113211, 310752, 36516, 161611, 180996, 15440, 144079, 161968,
    117832, 261660, 206659, 113383, 131011, 3320, 309124, 108095, 221119, 4922, 131186, 281064,
    110283, 46594, 15853, 188368, 83863, 17293, 54675, 361437, 117157, 290036, 178216, 181582,
    294942, 85280, 200607, 210802, 209687, 16021, 51165, 55483, 31795, 327332, 3544, 16121, 3577,
    116560, 193635, 117292, 72682, 44354, 103876, 153083, 71813, 82116, 167332, 220538, 254959,
    294325, 97765, 268657, 128918, 97953, 5408, 229529, 158761, 295032, 4511, 218374, 82734,
    236935, 31653, 175838, 325058, 132509, 181598, 331413, 208958, 147540, 325232, 212111, 30403,
    408443, 199270, 319563, 351118, 317069, 144610, 381672, 18278, 348805, 316740, 244439, 273851,
    295216, 295247, 86032, 295261, 144682, 392690, 212940, 380143, 383046, 414062, 197770, 341239,
    335703, 396751, 56538, 375399, 392259, 190945, 357877, 18581, 407848, 327501, 223708, 198885,
    118448, 295380, 414065, 230215, 108489, 221590, 274130, 242487, 320269, 282915, 18844, 410673,
    259792, 407676, 5909, 182148, 105991, 221643, 322975, 335884, 396449, 201826, 86554, 300869,
    206926, 249038, 106094, 315233, 68847, 355545, 141208, 409473, 139655, 57031, 365740, 414084,
    383640, 331895, 413116, 267339, 145505, 177619, 137940, 19589, 196278, 6607, 209888, 248319,
    270685, 32244, 213602, 352321, 414107, 331361, 369748, 258689, 389597, 344718, 244960, 213749,
    322092, 209922, 124048, 263200, 211258, 230662, 263238, 410977, 263265, 20049, 20077, 376358,
    202481, 263325, 209981, 414112, 323245, 213858, 251439, 230728, 227104, 118769, 32445, 98863,
    365808, 202626, 305893, 365829, 263394, 146130, 138926, 207174, 146216, 220609, 414130,
    397469, 253745, 371394, 146233, 379042, 103914, 311761, 20449, 207295, 202732, 253123, 224298,
    325675, 274768, 371286, 110627, 41608, 43381, 332290, 332318, 338343, 323503, 381037, 306054,
    355769, 371649, 365119, 371995, 74826, 224457, 269089, 414149, 296346, 312418, 224519, 397944,
    369195, 414163, 343158, 396956, 194756, 315850, 311328, 301003, 191780, 119252, 58044, 316371,
    58065, 407182, 385492, 124144, 154196, 306299, 322107, 166121, 183105, 323711, 414183, 349279,
    58090, 414198, 58120, 414214, 337515, 369212, 127167, 245374, 258769, 332389, 397988, 119523,
    414239, 311363, 348414, 374896, 58194, 164988, 414244, 47433, 323871, 318328, 270496, 407741,
    7546, 325718, 326547, 21445, 183349, 275277, 414262, 183380, 414280, 245507, 267443, 179690,
    390012, 380267, 396985, 7753, 21694, 253673, 255221, 378313, 357011, 414294, 278426, 255258,
    88903, 33051, 159894, 172836, 256986, 278435, 252181, 348442, 414315, 245673, 316433, 33209,
    347137, 347228, 296867, 128097, 354478, 356776, 257200, 59232, 75932, 408572, 376685, 8131,
    129578, 192457, 75987, 396184, 183909, 411052, 192491, 173337, 339032, 8243, 366078, 324096,
    356232, 231848, 188908, 188923, 225174, 376707, 411060, 76205, 219423, 348471, 215220, 414329,
    414338, 349387, 414364, 402865, 318501, 414380, 248098, 347369, 173628, 392309, 99431, 276000,
    178604, 349396, 402884, 394962, 354722, 414396, 215330, 155406, 366178, 178620, 375612,
    281218, 301141, 166202, 108645, 349426, 8483, 8548, 336352, 259456, 414405, 340255, 47581,
    394834, 23071, 364849, 48734, 51654, 99487, 414418, 90319, 299761, 23209, 23240, 264434,
    402324, 297252, 240596, 264457, 336461, 363344, 99612]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [280868, 404526, 195782, 248138, 23417, 414446, 346203, 359845, 399893, 318575, 414448, 192786,
    360047, 318629, 155931, 412615, 240182, 381420, 115341, 9075, 375371, 336625, 361010, 168123,
    414466, 207585, 23643, 371005, 414486, 393574, 328726, 414509, 391936, 339280, 361828, 276458,
    9365, 346521, 156156, 346597, 318699, 393276, 257530, 414514, 165378, 361078, 114647, 179295,
    232199, 33588, 49046, 328954, 156240, 373207, 156287, 292859, 232252, 23981, 102854, 414541,
    410493, 411124, 232334, 381182, 307550, 414556, 216062, 121419, 225502, 24161, 321572, 393369,
    225515, 329029, 297643, 165479, 9517, 60501, 63918, 359631, 404561, 249250, 257688, 414562,
    414579, 307774, 347766, 204346, 121683, 340359, 77284, 370336, 402994, 371017, 392436, 414605,
    24533, 374383, 77470, 310108, 271228, 265121, 77497, 385319, 318842, 246473, 279478, 156676,
    381332, 252246, 235369, 134350, 225794, 290608, 287181, 299825, 51931, 414615, 185165, 407366,
    301338, 396316, 156874, 397341, 92126, 241827, 342688, 351393, 329222, 414636, 216674, 278810,
    354315, 414641, 386275, 317229, 238832, 388836, 258165, 161169, 407422, 258197, 175234,
    351429, 298381, 407461, 269538, 346001, 25823, 287435, 279037, 414659, 93084, 321745, 222378,
    414677, 384436, 414689, 280748, 34111, 382570, 26013, 149833, 388887, 331287, 333557, 146926,
    204896, 382924, 414707, 93361, 407534, 382612, 141830, 205044, 233329, 253524, 298676, 49100,
    138620, 226290, 308694, 228974, 246960, 127207, 38735, 160585, 414731, 387275, 314795, 337110,
    329531, 271274, 260559, 277768, 100533, 375219, 122950, 26492, 337143, 247927, 43525, 122997,
    353789, 395566, 157633, 384547, 157717]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat := [9950]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 24 30 m2 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9950]
private theorem eq3 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4c0 : List Nat :=
  [108712, 52549, 48126, 87, 27163, 43607, 260661, 111810, 64040, 300216, 78853, 45176, 64510,
    78809, 235252, 10082, 26807, 260259, 10261, 103105, 129683, 69773, 68228, 34557, 128476,
    69812, 27009, 100670, 10118, 157941, 260709, 26975, 484, 349, 103040, 94030, 129675, 193348,
    38875, 34650, 161296, 100739, 69935, 163755, 37668, 10340, 106991, 94335, 10441, 205433,
    37595, 79438, 272310, 38800, 104088, 163345, 252740, 195801, 79012, 27647, 277843, 139868,
    298916, 248830, 45351, 34598, 247741, 320149, 279887, 34943, 79145, 66964, 35813, 79519,
    39307, 293894, 129741, 27608, 27659, 150319, 112133, 236387, 53513, 45838, 101207, 34762,
    79226, 103228, 10637, 39122, 199686, 104516, 239564, 35070, 79909, 266610, 235671, 1548,
    52873, 79645, 226552, 79538, 124621, 235288, 1085, 80153, 361399, 217644, 100938, 128576,
    70024, 100911, 44600, 12217, 142169, 28669, 1129, 112313, 80410, 48252, 43800, 293978, 63226,
    139951, 97320, 266594, 129872, 222015, 208727, 112190, 129470, 163698, 259370, 287373, 70484,
    39252, 175804, 35039, 44679, 53994, 161506, 124587, 266474, 43936, 70734, 44777, 29307,
    142747, 79841, 147244, 300366, 180320, 11053, 39656, 37921, 80123, 150448, 70257, 196026,
    108310, 48853, 312830, 48484, 112634, 97302, 1363, 52860, 12252, 233635, 96125, 27983, 27839,
    361612, 187501, 158061, 66420, 269995, 233657, 30936, 163942, 267028, 335584, 117459, 44714,
    14418, 235684, 72782, 12231, 28230, 300280, 29289, 27530, 64926, 198626, 104101, 127416,
    12089, 163769, 80984, 46722, 180426, 189662, 302497, 268520, 308903, 322486, 271501, 160881,
    200920, 282735, 68638, 201640, 272754, 243991, 35606, 2966, 194081, 304252, 205757, 250310,
    131621, 147684, 35699, 229901, 16725, 273176, 346559, 38423, 17164, 158816, 15670, 56449,
    97137, 186729, 18130, 117301, 102333, 74191, 74576, 108366, 12305, 35406, 242859, 128723,
    300565, 36006, 43746, 28554, 48950, 147137, 3748, 407606, 211588, 62123, 109661, 80692,
    314957, 81071, 54800, 81073, 303675, 375444, 229428, 45314, 320476, 71222, 111409, 54304,
    206421, 220150, 250285, 331661, 223217, 151096, 29627, 280400, 13904, 39996, 206508, 159106,
    293260, 95810, 82250, 180827, 209195, 130543, 73194, 164509, 111879, 143784, 411224, 212239,
    393637, 101992, 268624, 170275, 302366, 46923, 115057, 97781, 294569, 170016, 406973, 153203,
    107457, 82601, 72469, 198731, 73550, 163220, 218320, 50935, 68691, 14531, 73869, 35728,
    212584, 105094, 152623, 151901, 36611, 282580, 320086, 36659, 331712, 137509, 131179, 164370,
    322639, 29111, 17350, 144315, 147841, 142438, 226689, 211169, 330362, 208296, 273255, 85841,
    84100, 267194, 127674, 262231, 123470, 74566, 35793, 5118, 16272, 350491, 43329, 223506,
    31976, 150132, 84326, 128708, 112546, 101613, 70651, 344213, 81707, 222765, 229406, 178093,
    194041, 123583, 97502, 189194, 123608, 71708, 66440, 3977, 338077, 109697, 82967, 290135,
    292894, 2929, 208925, 217676, 236178, 236415, 272645, 151532, 136704, 83044, 272859, 14221,
    143104, 236631, 139436, 136606, 125827, 97667, 233855, 164520, 159193, 167133, 162124, 273015,
    44895, 43147, 190036, 292490, 117605, 85619, 190048, 256072, 212292, 151682, 117673, 241068,
    304430, 258526, 65378, 222923, 96789, 175930, 286984, 136828, 73517, 292949, 105498, 163568,
    40988, 170359, 193769, 176163, 162256, 3194, 149223, 16820, 16843, 290093, 262118, 131991,
    117741, 140816, 273429, 294822, 15366, 317697, 322798, 66839, 370714, 407836, 4643, 31474,
    242186, 152533]
private theorem eq4c0 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 3, 4) (1, 1, 0) c4c0
  = m4c0 := by decide +kernel
private noncomputable def c4c450 : List Nat :=
  [170944, 49196, 163243, 111601, 178305, 140867, 288238, 197509, 152733, 159531, 351679, 55298,
    319526, 230052, 62395, 304927, 97029, 153503, 190295, 132525, 17439, 199942, 56174, 230029,
    55441, 267159, 304961, 123908, 40458, 65789, 103485, 282619, 31926, 50405, 85915, 171303,
    362237, 362242, 195475, 132916, 379853, 408468, 230165, 405773, 144807, 396754, 190910, 5696,
    86459, 402714, 315151, 18887, 86610, 315216, 244685, 274254, 86676, 288633, 201967, 397728,
    407703, 414740, 407856, 313365, 376292, 171808, 414757, 414781, 6584, 295826, 171874, 191292,
    218950, 274471, 407717, 244931, 98756, 408532, 240008, 336003, 323210, 230753, 197934, 274693,
    172037, 148381, 69505, 318068, 364180, 283365, 368972, 128036, 339726, 387332, 108565, 344950,
    313665, 126640, 335278, 75404, 164975, 32716, 360595, 408113, 263777, 47453, 21370, 313754,
    32867, 414787, 269214, 21624, 358491, 414803, 407875, 220241, 379143, 291109, 414826, 414836,
    259632, 407309, 22476, 257225, 167974, 90006, 409107, 66709, 90181, 358581, 329823, 107651,
    337797, 410343, 342118, 215540, 264483, 8727, 120893, 342164, 414848, 413558, 241741, 246061,
    203538, 291939, 76952, 246173, 412595, 284098, 160032, 385267, 272064, 414878, 203677, 414892,
    23782, 210389, 339305, 307444, 187723, 156271, 203986, 411267, 378249, 400814, 337696, 91305,
    225547, 347715, 396513, 248147, 402655, 364055, 77275, 232544, 91606, 333263, 385307, 347839,
    100057, 259350, 407341, 269345, 174757, 307941, 249354, 24882, 238619, 265309, 320390, 156853,
    342644, 141519, 386935, 53312, 330244, 257894, 403870, 134755, 388118, 233115, 380957, 414898,
    397419, 162950, 291223, 298577, 100357, 100368, 234897, 334450, 124306, 401926, 382650,
    108258, 185605, 122969, 359669, 26533]
private theorem eq4c450 : m4c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 3, 4) (1, 1, 0)
  c4c450 = m4 := by decide +kernel
private theorem eq4 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 3, 4) (1, 1, 0) (c4c0
  ++ c4c450) = m4 := (fastChain eq4c0 eq4c450)
private noncomputable def c5 : List Nat :=
  [111275, 93903, 93916, 66864, 45153, 38761, 38774, 111516, 127258, 63587, 34535, 142061, 34350,
    63606, 63132, 61602, 69911, 94284, 211467, 243123, 317044, 42520, 124448, 48148, 43561,
    111301, 37795, 150343, 35124, 28412, 205554, 64457, 139853, 78999, 282180, 10934, 316031,
    299033, 142079, 53852, 70878, 46702, 115944, 272340, 1213, 163782, 42664, 101276, 206357,
    239593, 72175, 73256, 83410, 268448, 97075, 206104, 49246, 104744, 64759, 94995, 217738,
    129534, 71504, 80520, 229067, 11056, 129889, 35254, 28389, 70572, 63702, 299077, 266558,
    139909, 46054, 53934, 64963, 261081, 292427, 101668, 54207, 197563, 101143, 45482, 180353,
    81933, 117413, 112663, 250256, 136999, 161836, 233856, 117578, 190070, 152419, 170858, 113182,
    105529, 278183, 130829, 229735, 304336, 15625, 212425, 291717, 40491, 150121, 84279, 149517,
    141183, 145001, 230748, 213895, 87766, 354005, 371416, 57969, 167882, 291877, 154633, 350672,
    407376, 47951, 287673, 52351, 395533, 337957, 382629, 100491]
private theorem eq5 : m4 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [48109, 166771, 34389, 38774, 34350, 66896, 38761, 94226, 43561, 34713, 94418, 26795, 63587,
    142061, 10199, 63133, 157792, 48148, 49246, 150284, 63606, 104290, 139853, 124448, 107172,
    100839, 150756, 1213, 104320, 10595, 10648, 243123, 53852, 142783, 11556, 388266, 111301,
    37795, 282182, 11410, 282367, 195813, 115646, 104501, 272136, 160766, 66340, 277821, 80520,
    10934, 136406, 115944, 123249, 1686, 315588, 70285, 299033, 48266, 292427, 350426, 200283,
    40141, 161836, 97075, 206104, 26736, 104744, 28327, 35098, 35124, 46702, 114873, 217597,
    243544, 147194, 200872, 109693, 163599, 97645, 73256, 82514, 105529, 130829, 339842, 237173,
    291716, 129534, 35868, 69440, 80548, 45377, 129897, 35254, 109984, 280390, 139909, 46054,
    49554, 64963, 189624, 112942, 252804, 360426, 189235, 29681, 167092, 4079, 163400, 247680,
    72175, 233856, 261927, 117578, 170271, 351070, 190070, 16554, 3078, 83410, 170858, 153255,
    73534, 302642, 4385, 201265, 315737, 4822, 153371, 152760, 113419, 212425, 261471, 108107,
    85965, 364315, 148076, 86922, 414920, 402797, 400194, 133876, 414943, 51636, 184218, 23282,
    240892, 49027, 347517, 375545, 257447, 156094, 174256, 9401, 333168, 204160, 232376, 91449,
    100027, 176615, 47951, 366940, 138601]
private theorem eq6 : m4 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [49210, 69603, 93903, 63949, 315675, 45153, 100634, 38761, 34397, 38774, 34713, 124430, 78769,
    10032, 127258, 101055, 63132, 107801, 69911, 335475, 100712, 49246, 64679, 211467, 150343,
    158022, 45251, 115646, 142079, 64759, 243544, 205554, 248192, 94111, 26736, 94995, 282180,
    35124, 44813, 70351, 176938, 46054, 40996, 130829, 124448, 129534, 35826, 260948, 80520, 1114,
    43930, 46702, 280391, 139909, 266957, 312955, 180353, 103625, 179434, 186393, 39980, 95846,
    46372, 239593, 13306, 72175, 140300, 117578, 83222, 97981, 170858, 131200, 96050, 331549,
    325320, 245217, 57969, 347208, 22343, 341908, 330616, 184846, 407376, 379332]
private theorem eq7 : m4 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [49210, 315675, 34350, 34397, 66896, 127258, 43561, 34713, 10110, 124430, 10032, 10199, 70088,
    34443, 248192, 34867, 64679, 335475, 49246, 211451, 211467, 150284, 277821, 10648, 279569,
    388266, 315588, 94111, 161420, 45293, 272378, 222591, 235458, 299033, 294492, 35124, 1838,
    1686, 44813, 331612, 406950, 115646, 351553, 312955, 206357, 49700, 124448, 160766, 68272,
    34778, 35826, 195825, 282180, 53852, 312840, 45482, 39980, 247155, 193602, 95846, 136672,
    13306, 97645, 40998, 130829, 3399, 344073, 126358, 632, 35868, 163837, 12006, 43930, 11831,
    193887, 63702, 280391, 79807, 266947, 271519, 109509, 180353, 125806, 163400, 123661, 136509,
    81612, 212240, 117578, 131717, 190070, 16554, 196185, 44267, 170858, 131964, 196197, 73534,
    302642, 115111, 290200, 164296, 241381, 315737, 316940, 17115, 15625, 268448, 237173, 14624,
    331549, 291717, 84140, 220563, 108107, 113570, 371416, 57969, 7160, 414955, 360632, 167882,
    154633, 316782, 391817, 184054, 371728, 184218, 23282, 240892, 192710, 156094, 174256, 259498,
    9401, 333168, 414967, 204160, 414985, 394416, 62814, 100027, 77329, 47951, 415000, 290690,
    100317, 157317, 63008]
private theorem eq8 : m4 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9c0 : List Nat :=
  [34389, 34350, 166771, 43561, 66896, 69724, 94418, 129683, 45176, 34713, 10110, 69693, 235252,
    114844, 63587, 349, 260709, 293746, 239539, 27009, 26807, 104077, 103040, 10199, 193348,
    157792, 26824, 107172, 272136, 150284, 252740, 277821, 43674, 34676, 49246, 104088, 38800,
    69935, 160766, 272310, 298916, 268042, 680, 248573, 70088, 104320, 66340, 48148, 109217,
    210749, 34867, 79226, 199571, 125608, 53513, 39307, 101207, 27608, 10441, 79519, 103228,
    10595, 195801, 205497, 52635, 79909, 259370, 150756, 114873, 1075, 10648, 63606, 368547,
    208727, 199686, 220114, 320149, 112133, 279569, 266594, 11556, 270389, 142791, 243123, 44600,
    1179, 11980, 226552, 272421, 205863, 70651, 211474, 271404, 11775, 299033, 179239, 406950,
    388266, 108310, 315588, 128576, 49554, 139032, 180320, 79645, 280367, 221973, 35449, 27659,
    35868, 44679, 129897, 48950, 222188, 127416, 260989, 64710, 282367, 70484, 100938, 115646,
    48484, 158368, 43936, 109984, 123249, 163734, 104501, 48266, 235679, 100911, 136330, 1482,
    53994, 161506, 10934, 29289, 44777, 208832, 147137, 244301, 161420, 12231, 28230, 160808,
    1686, 321277, 200030, 229641, 243991, 247155, 2966, 223250, 44219, 95874, 49700, 229104,
    81612, 147684, 14418, 147744, 137458, 138842, 102333, 69440, 96125, 300565, 66420, 80984,
    148727, 180426, 81707, 81071, 303675, 252804, 286203, 97502, 46160, 197404, 350426, 344284,
    35606, 82250, 30936, 236599, 304059, 205749, 97645, 103747, 304099, 212239, 112749, 73451,
    40230, 302642, 337614, 243914, 50935, 164271, 149237, 415012, 315737, 105635, 255837, 220835,
    181086, 320086, 164348, 235684, 153371, 15670, 113419, 356823, 124977, 97137, 273617, 152955,
    84100, 18130, 149363, 137679, 55571, 186743, 150132, 84326, 46715, 104776, 2340, 69400,
    221095, 211588, 81820, 223543, 45318, 36225, 311539, 151326, 45496, 290135, 163400, 217678,
    221375, 71421, 220804, 322508, 247680, 39764, 272859, 123358, 209202, 164520, 159193, 72284,
    218240, 273015, 212240, 190036, 190348, 101996, 268624, 117605, 190070, 15147, 228273, 101442,
    153224, 222923, 176121, 128901, 48633, 65430, 131964, 196197, 40963, 243899, 241311, 40328,
    137299, 381021, 339842, 316940, 371579, 31510, 4822, 152649, 300551, 140941, 331712, 56449,
    237173, 31612, 49015, 36727, 178155, 322639, 273540, 17350, 109950, 14624, 17439, 206765,
    196649, 212425, 240443, 55441, 331549, 273255, 331336, 261471, 186729, 316180, 299301, 127674,
    262240, 123470, 74566, 220563, 65789, 108107, 97263, 35210, 64963, 380101, 101123, 189624,
    344213, 170677, 294134, 180540, 80692, 64841, 97466, 29615, 408410, 125806, 72891, 81957,
    96329, 206508, 266985, 40055, 304009, 376121, 151532, 288272, 312896, 130543, 272997, 97667,
    233855, 131581, 137072, 31173, 117991, 117578, 131717, 43147, 292490, 115057, 107399, 83238,
    83250, 212292, 151682, 294569, 365447, 143924, 196185, 241068, 170016, 82601, 73412, 175930,
    136828, 170840, 4194, 84730, 292949, 170359, 162242, 396676, 140427, 73640, 292330, 131987,
    317697, 164296, 181008, 56410, 163243, 63434, 317458, 3356, 132133, 144157, 271634, 69072,
    343881, 346285, 364964, 299981, 212779, 97029, 116557, 164762, 199940, 230029, 254669, 105792,
    137604, 137623, 123908, 40458, 85827, 84117, 16171, 363943, 140546, 340104, 56270, 322695,
    362237, 181861, 287265, 247260, 132916, 393453, 230165, 390386, 405773, 317084, 111698,
    400970, 254015, 223688, 288510, 268874, 105878, 315151, 18887, 365647, 415024, 415043, 415063,
    415086, 86676, 290401, 415103, 313365, 171746]
private theorem eq9c0 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, 4) (1, 1, 0) c9c0
  = m9c0 := by decide +kernel
private noncomputable def c9c450 : List Nat :=
  [145422, 202069, 213516, 86922, 414757, 6584, 206970, 285071, 390207, 415113, 145819, 393859,
    334486, 408532, 202461, 336003, 323210, 133876, 358105, 197934, 87524, 309671, 87668, 134034,
    182827, 153732, 415134, 274911, 368972, 187866, 415151, 332362, 312437, 182988, 296444,
    349144, 296451, 256647, 405915, 88063, 415164, 108565, 224720, 344950, 119350, 99042, 119395,
    199021, 301043, 293328, 364578, 415181, 414955, 360595, 189207, 395233, 326741, 159819,
    414787, 67897, 395974, 358489, 328002, 407875, 220241, 291109, 88938, 408382, 245692, 371439,
    414844, 192370, 259632, 394736, 385376, 407309, 33333, 59214, 183924, 8208, 203380, 385254,
    357637, 215209, 249921, 366126, 184054, 240069, 257319, 321008, 242249, 120603, 168039, 22926,
    228769, 120620, 90181, 358581, 238171, 297149, 23041, 337797, 184218, 329863, 23282, 307086,
    393963, 240892, 49027, 210325, 220968, 366273, 257447, 415194, 284098, 174146, 387208, 90774,
    380051, 203652, 215791, 203729, 360126, 9401, 328861, 350631, 257546, 68107, 301220, 349655,
    215942, 187477, 297444, 121185, 174342, 409245, 415205, 333168, 297606, 414985, 232376,
    232432, 402655, 121594, 353380, 366449, 314362, 415219, 100027, 371516, 184943, 100057,
    363463, 249354, 265333, 265345, 238657, 235870, 225904, 372126, 134623, 47951, 374396, 403918,
    330143, 319998, 239102, 380957, 397419, 157317, 239233, 359567, 125461, 377205, 350206,
    135780, 210862, 93333, 138601, 61444, 277685, 334587, 210672, 185605, 93782, 185689, 415245,
    226432]
private theorem eq9c450 : m9c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, 4) (1, 1, 0)
  c9c450 = m9 := by decide +kernel
private theorem eq9 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, 4) (1, 1, 0) (c9c0
  ++ c9c450) = m9 := (fastChain eq9c0 eq9c450)
private noncomputable def c10 : List Nat :=
  [48109, 52549, 38774, 27163, 48126, 43607, 208155, 26795, 87, 103067, 157941, 43783, 10118,
    63133, 94030, 142061, 34648, 300216, 26980, 38875, 10261, 100839, 205433, 79052, 103026,
    139868, 100703, 111301, 27711, 429, 484, 104290, 66964, 94976, 10637, 139835, 37795, 1213,
    124448, 45796, 1363, 280390, 36032, 39656, 139059, 239564, 249570, 109247, 1548, 150714,
    45377, 61821, 49480, 115382, 45351, 26737, 10340, 45838, 35039, 12252, 52873, 293894, 124621,
    1005, 63226, 12217, 136406, 46702, 70572, 112313, 28554, 129872, 27839, 217644, 319315, 70285,
    104789, 293260, 163942, 200283, 211555, 310423, 97302, 35070, 71504, 80548, 52860, 80520,
    142169, 1129, 35098, 1142, 36006, 52911, 176000, 286160, 79841, 39252, 161425, 269995, 200872,
    322486, 266900, 109693, 272754, 338077, 167092, 180827, 143104, 136606, 170271, 212055, 83621,
    158816, 147841, 206104, 30659, 278241, 104744, 242859, 300366, 97320, 233635, 124587, 266474,
    112546, 101613, 115944, 79538, 29307, 27983, 37921, 217597, 193514, 302497, 136666, 360418,
    12980, 189235, 82967, 159106, 236178, 236415, 136704, 266755, 201707, 72175, 125827, 261927,
    393637, 44714, 229901, 85619, 46923, 65378, 107457, 407627, 96789, 16650, 286984, 3078,
    198731, 73534, 124762, 16767, 193769, 162256, 193622, 278200, 116982, 65490, 383524, 4385,
    294822, 201265, 273176, 17054, 152533, 38423, 152623, 282580, 3440, 132274, 3488, 137509,
    159531, 351678, 177438, 62395, 304927, 368902, 15988, 123849, 176970, 131300, 226689, 56174,
    330362, 208296, 291716, 35793, 350491, 178227, 326511, 362242, 85965, 379853, 190910, 5696,
    171635, 373947, 209732, 148076, 312302, 240461, 234153, 253841, 191292, 254558, 402797, 87321,
    240008, 350557, 255164, 314073, 107651, 264483, 8727, 412570, 347517, 289484, 76952, 346235,
    314243, 414892, 339305, 328922, 111063, 378249, 64297, 207778, 204160, 91305, 193208, 216261,
    334786, 373280, 315427, 384227, 385307, 238619, 386935, 176615, 78259, 49083, 410642, 319151,
    100357]
private theorem eq10 : m9 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [111264, 48109, 69608, 26580, 45162, 48126, 100625, 38774, 43607, 26795, 157941, 26980, 34402,
    100703, 243488, 34648, 103067, 111301, 125504, 103026, 45796, 104490, 94030, 139059, 10118,
    115382, 429, 45838, 369022, 136360, 303064, 136406, 27983, 348666, 310423, 150714, 1363,
    68373, 193492, 70956, 123191, 1142, 161342, 28546, 1213, 27839, 149923, 5318, 169764, 80845,
    211555, 136606, 164733, 30488, 147593, 104744, 128636, 1548, 45245, 35076, 320578, 158248,
    44084, 115944, 193887, 70572, 286160, 269995, 46760, 46289, 236178, 130006, 110038, 40753,
    272667, 49801, 169941, 243665, 266755, 72175, 280377, 218225, 50643, 300435, 261927, 235012,
    341117, 44706, 170257, 65490, 111598, 273176, 62395, 15906, 56478, 176970, 113464, 131300,
    126358, 65734, 51212, 117905, 313173, 388972, 113898, 240461, 415252, 197912, 118802, 263478,
    284223, 204989, 353664]
private theorem eq11 : m9 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [49210, 52549, 34402, 48126, 27163, 315675, 78853, 87, 127258, 100703, 111810, 100712, 300216,
    519, 64040, 43619, 94030, 34557, 38875, 279887, 128476, 157941, 45351, 484, 139868, 103105,
    39190, 762, 43785, 277843, 361399, 124430, 205433, 64679, 69884, 10340, 317002, 280391,
    293978, 100739, 44610, 34598, 211467, 150319, 10637, 104516, 63226, 68255, 239564, 1129,
    52873, 129470, 163698, 351553, 285987, 34778, 45838, 142169, 44813, 235288, 150448, 361612,
    180271, 37781, 319340, 294492, 34762, 35039, 12006, 229067, 193887, 112313, 293894, 39656,
    312842, 222591, 235458, 48853, 312955, 290115, 163942, 68272, 12217, 195825, 1548, 1363,
    12252, 163837, 43930, 43746, 79807, 29307, 12089, 80123, 287373, 160881, 266947, 13637, 29597,
    331661, 68638, 2740, 39980, 272754, 13145, 95846, 200295, 117459, 229901, 286984, 127484,
    130829, 290200, 3399, 282580, 301997, 137509, 344073, 126358, 206221, 79145, 35826, 97302,
    242859, 97320, 104441, 320578, 266474, 63702, 28554, 79538, 176000, 266492, 286160, 1745,
    163769, 124887, 52594, 271501, 282735, 194041, 272115, 13904, 338077, 82967, 164090, 208925,
    50080, 82319, 236616, 272645, 143104, 136606, 125827, 167384, 44714, 16554, 282651, 159256,
    107457, 16725, 72469, 73534, 124762, 164576, 40998, 322798, 310492, 273176, 407836, 36568,
    35728, 17115, 102221, 162317, 29111, 304927, 147841, 208296, 304961, 84140, 17583, 35793,
    54736, 326511, 74191, 364180, 415269, 371416, 296316, 387332, 415289, 269180, 360632, 332617,
    379143, 391794, 316782, 90006, 382172, 192612, 8727, 76952, 160032, 414892, 203832, 51770,
    91305, 216261, 77329, 385915, 307941, 297920, 238619, 238631, 330244, 176617, 410642, 414898,
    298577, 228940]
private theorem eq12 : m9 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [111264, 69608, 26580, 100625, 45162, 64032, 100703, 34402, 26795, 63133, 125504, 42612, 163,
    34648, 150254, 79145, 279887, 78946, 44610, 193375, 285987, 44570, 111307, 52873, 139059,
    139835, 429, 95037, 87, 115382, 34778, 64679, 103281, 369022, 150674, 26737, 10340, 12006,
    112313, 158149, 150537, 312842, 35039, 68373, 136406, 128750, 412977, 52644, 409797, 189611,
    30488, 66471, 1548, 150714, 1363, 12252, 45245, 104441, 193492, 125770, 43930, 161342, 44813,
    266492, 49589, 81173, 223217, 80845, 229901, 159256, 326700, 147841, 144496, 100979, 112503,
    101551, 1581, 52860, 1129, 70956, 320578, 124926, 193887, 52911, 111859, 303964, 260165,
    103522, 96180, 116629, 3800, 189662, 12394, 130444, 138770, 375444, 125717, 178093, 14763,
    151258, 320624, 29597, 68638, 236415, 110038, 40753, 125827, 217725, 218225, 300435, 341117,
    273030, 35698, 126125, 4361, 290200, 368310, 117808, 250398, 273176, 407836, 330382, 56478,
    166451, 113464, 126358, 304961, 41295, 161029, 363964, 233833, 201493, 221519, 86163, 369612,
    230334, 113898, 244946, 148234, 224189, 197912, 213945, 127966, 214140, 159640, 296316,
    415304, 372025, 269180, 166146, 316768, 364807, 385915, 307943, 297920, 238631, 377510,
    399519, 298577, 353650, 168292, 266133]
private theorem eq13 : m9 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [111264, 26580, 69608, 166771, 34397, 45162, 100625, 78809, 133, 293750, 107005, 114844, 45771,
    10243, 115382, 139059, 26795, 252742, 198425, 44564, 104077, 298916, 34648, 66340, 277821,
    148648, 10325, 27140, 157884, 429, 61568, 26737, 10340, 111307, 95168, 210749, 235679, 53652,
    248595, 79434, 175738, 37748, 70062, 217502, 109201, 148967, 299956, 188170, 49554, 303064,
    226486, 115854, 104482, 64125, 220114, 107251, 70406, 11315, 64013, 199612, 52644, 260989,
    43801, 150537, 48486, 302316, 317098, 357144, 104501, 136360, 35098, 161420, 139032, 104744,
    12231, 45245, 12158, 11980, 10934, 100979, 12192, 35070, 39524, 52897, 193492, 161342, 205825,
    44777, 167011, 222180, 268134, 95456, 136330, 79699, 53994, 35210, 101102, 44073, 48950,
    28721, 44600, 158368, 1482, 80615, 96125, 70961, 46245, 180334, 109984, 189547, 266653, 95526,
    1581, 287237, 293029, 123191, 27521, 104605, 80589, 104776, 189626, 3771, 250130, 268508,
    223140, 147373, 211745, 127504, 178093, 36225, 49740, 376042, 71210, 104862, 255377, 29615,
    180352, 46160, 159087, 220804, 40753, 335579, 49700, 82475, 209202, 239657, 103747, 116460,
    158915, 105296, 201561, 130119, 130342, 29380, 375428, 188311, 239759, 140597, 282431, 82863,
    81820, 286203, 96272, 151258, 54843, 112976, 104670, 252845, 291639, 125251, 30973, 71421,
    201176, 201189, 167118, 110038, 357229, 95912, 12483, 163416, 261108, 277954, 330784, 50608,
    158349, 273005, 217725, 72211, 268583, 137040, 218240, 222880, 189747, 126125, 329985, 124705,
    294810, 117763, 239725, 65522, 339842, 125930, 46969, 83594, 46482, 117808, 161968, 159393,
    212348, 371579, 105635, 143430, 268422, 372525, 73933, 31664, 17350, 175838, 181561, 228293,
    140953, 196649, 15988, 132589, 113464, 84013, 85316, 212111, 327338, 294971, 273617, 152953,
    63660, 105201, 249747, 63678, 259289, 85492, 103871, 400643, 385435, 351958, 248078, 3641,
    338222, 170598, 62091, 331690, 104577, 223111, 130102, 282412, 190334, 354394, 81707, 206241,
    64129, 271548, 123293, 286897, 81057, 48328, 180338, 169830, 165853, 300369, 200942, 200963,
    198357, 13704, 253913, 186901, 177251, 49754, 253979, 72013, 169203, 123358, 152207, 97645,
    130516, 73205, 362104, 218225, 137072, 341117, 181654, 35698, 170257, 190348, 268651, 97752,
    179091, 279359, 194157, 130879, 68691, 229516, 255772, 310752, 4361, 164285, 381021, 179538,
    142388, 105626, 359355, 280996, 16974, 56410, 15440, 4617, 270957, 124977, 346285, 322631,
    310276, 105156, 17308, 55387, 212779, 137527, 56478, 312762, 218461, 190282, 116557, 282265,
    85280, 206765, 380291, 206793, 217916, 254669, 317716, 325296, 105792, 40462, 97137, 363964,
    30523, 85468, 387146, 141028, 220432, 152064, 72748, 72762, 167639, 237024, 46261, 127044,
    170677, 127071, 2594, 348510, 14802, 222621, 66483, 282447, 109558, 158665, 101935, 180642,
    52752, 131717, 229901, 112749, 140816, 31289, 180686, 304809, 72590, 74551, 201323, 190492,
    54675, 15906, 290036, 178216, 144343, 255991, 186729, 316180, 98357, 220563, 193866, 195471,
    327379, 190622, 367235, 364131, 354642, 357452, 287915, 268715, 313173, 415318, 41393, 371975,
    394348, 86163, 139571, 362448, 381245, 209732, 415343, 113898, 415043, 322961, 380361, 383617,
    113907, 206892, 282983, 283025, 230491, 253834, 350893, 390207, 415113, 292653, 57342, 145819,
    407068, 242532, 383703, 352349, 411233, 415354, 211258, 334498, 32374, 415371, 389613, 67706,
    358095, 194605, 197912, 197934, 237831, 6694, 141381, 391708, 207192, 108544, 415381, 263446,
    213978, 219074]
private theorem eq14c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -1, 2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [332221, 414130, 325892, 373990, 274693, 371394, 134034, 251560, 271150, 382770, 98900, 387709,
    167719, 214161, 296208, 159640, 355788, 371657, 74784, 415400, 331135, 413742, 74826, 128010,
    198315, 256631, 414149, 415415, 360561, 385102, 415181, 114325, 415304, 372025, 352762,
    414239, 75411, 269180, 408141, 88450, 352803, 318306, 75650, 253361, 270496, 407741, 256886,
    114374, 326741, 192178, 89030, 341849, 415426, 309860, 89059, 267783, 292684, 173001, 415448,
    89119, 397038, 224961, 340169, 264104, 183692, 281779, 231697, 412547, 186150, 183739, 154922,
    89379, 192370, 371301, 120074, 316768, 33268, 75784, 363123, 407237, 231752, 89447, 120132,
    186177, 361509, 415457, 415476, 354478, 285111, 286120, 183862, 415501, 415519, 203380,
    231862, 415531, 390458, 134214, 403009, 415543, 24756, 221870, 415564, 290608, 240547, 174889,
    77894, 92139, 60806, 160260, 379375, 415576, 390175, 216794, 33851, 52171, 269462, 318980,
    157036, 360172, 78495, 415592, 204652, 277283, 204672, 286153, 265689, 374545, 334411, 415614,
    308619, 351494, 26013, 204774, 406576, 64356, 374512, 359251, 401896, 267599, 267823, 329454,
    353623, 239355, 242776, 404000, 138601, 308708, 205130, 61444, 353650, 169380, 396356, 337110,
    353664, 411811, 210672, 148618, 217377, 259069, 335381, 415622, 324968, 415644, 185579,
    353736, 284554, 233470, 122967, 415654, 377294, 233505, 254309, 236036, 157679, 142713]
private theorem eq14c450 : m14c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -1, 2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -1, 2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [9950]
private theorem eq15 : m14 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -1, 4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9950]
private theorem eq16 : m14 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -3, 4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [266318, 34406, 34362, 34350, 94176, 208670, 48506, 94418, 45176, 260705, 34676, 48148, 10441,
    49246, 66943, 115582, 94371, 157800, 10301, 103040, 150284, 160766, 79246, 27311, 272225,
    139972, 43674, 125504, 320149, 351836, 94728, 266359, 208727, 49393, 94887, 125485, 107172,
    79012, 79909, 128555, 1085, 150674, 48266, 114873, 94813, 369022, 103402, 406950, 124543,
    205579, 315974, 68331, 147137, 322451, 68373, 209415, 95188, 279569, 35113, 123249, 44763,
    26824, 35868, 44679, 104441, 95353, 320578, 196084, 108866, 44109, 266594, 100911, 368547,
    115873, 193873, 123222, 128750, 80347, 112503, 150714, 69440, 266624, 300565, 196141, 101008,
    268478, 11248, 38126, 95565, 63206, 66420, 380101, 369330, 138770, 378300, 209092, 16393,
    205757, 81612, 372505, 132509, 397863, 30488, 84326, 95485, 1614, 70956, 270042, 205710,
    208757, 160808, 29307, 149923, 260165, 200776, 193899, 255538, 272554, 351570, 148727, 80692,
    46289, 97466, 310454, 282485, 14763, 229641, 125806, 293602, 130006, 29004, 247680, 267028,
    83044, 80820, 48540, 250412, 304099, 233855, 40792, 300435, 220538, 322604, 212240, 14394,
    284835, 143885, 322754, 228273, 124726, 16897, 4607, 167192, 15506, 84930, 330382, 344181,
    85244, 294942, 166451, 62445, 123849, 331413, 294354, 16021, 69259, 161029, 63476, 178814,
    137643, 250604, 82784, 123470, 131459, 340810, 147593, 150132, 43909, 11690, 111841, 95632,
    111859, 64963, 2340, 39674, 112587, 85609, 180540, 228158, 80712, 80754, 335537, 125717,
    223543, 200946, 206333, 280907, 104846, 197620, 320624, 308949, 221371, 35651, 322498, 151532,
    130472, 169941, 80845, 49817, 54579, 151575, 158683, 304095, 200355, 96692, 72284, 254959,
    110106, 117991, 136805, 117578, 137110, 273030, 83123, 268624, 294325, 190070, 143273, 196185,
    137205, 229529, 15325, 4441, 15381, 158761, 164296, 181008, 30139, 144079, 250398, 131004,
    212363, 299981, 325802, 83894, 31699, 212688, 212113, 3536, 73968, 193635, 72682, 299301,
    54729, 137679, 63489, 38567, 5288, 221519, 181861, 316740, 313188, 406856, 295206, 273880,
    230415, 396449, 413437, 415667, 310944, 106094, 355582, 393456, 393859, 334486, 19949, 124048,
    202352, 251397, 133853, 118769, 365816, 87524, 271103, 358133, 87628, 379042, 103914, 127966,
    274768, 198256, 214140, 41610, 214179, 153732, 290448, 176227, 283387, 20908, 296316, 119523,
    154288, 348414, 165020, 189207, 51386, 219274, 214573, 263969, 415692, 415711, 415713, 165163,
    292999, 259893, 119981, 408382, 75740, 414844, 415728, 394736, 296867, 415759, 214944, 407287,
    398987, 306779, 385376, 33333, 178514, 249885, 106458, 357639, 284223, 134405, 51931, 396316,
    331265, 265333, 239233, 399519, 204741, 135765, 350198, 382914, 414707, 308690, 78543, 122805,
    160585, 233402, 266133, 359319, 329540, 205258, 93782, 185689, 239530]
private theorem eq17 : m14 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -1, 4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [9950]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -1, 8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9950]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -3, 8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [63133, 78990, 150254, 42612, 349, 42562, 43561, 78946, 103067, 100703, 27235, 38958, 37628,
    235252, 64032, 34778, 217508, 38800, 69935, 27850, 285678, 63606, 79086, 260149, 87, 79145,
    64679, 556, 125546, 43930, 80261, 149897, 34713, 10382, 11486, 103514, 211513, 95037, 104320,
    104112, 34996, 35039, 35046, 35883, 94618, 125770, 1165, 302158, 412977, 46049, 27659, 53784,
    101207, 39406, 49625, 49589, 158149, 54780, 85210, 340674, 66471, 108756, 70920, 206230,
    129897, 79807, 127495, 103522, 189615, 123542, 211575, 112955, 130444, 261534, 97502, 272113,
    68638, 39723, 151130, 43114, 211555, 96595, 169967, 151610, 130611, 159193, 159256, 65669,
    364964, 326700, 190524, 304975, 261471, 233833, 186079, 101551, 35940, 150751, 101566, 150770,
    2306, 96180, 189642, 211588, 344213, 288081, 294134, 348725, 327232, 348632, 81173, 303947,
    123583, 50110, 373567, 39764, 164206, 12511, 220826, 130543, 97667, 131586, 96744, 14418,
    117605, 143262, 15147, 143996, 137299, 147492, 161611, 201294, 181698, 267716, 144426, 147540,
    31831, 123908, 281078, 16171, 281097, 200664, 144540, 206171, 103485, 68825, 244439, 218634,
    149994, 196726, 369612, 230334, 259792, 105991, 315233, 65910, 87199, 274626, 98863, 213945,
    224212, 302047, 341607, 372799, 337515, 89004, 271879, 336276, 119934, 385642, 415774, 338886,
    371439, 89422, 219346, 411701, 276902, 297920, 24947, 397341, 377510, 135786, 405659, 343051,
    168292]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -1, 8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [100622, 78850, 69988, 301594, 78990, 48126, 42612, 310116, 150254, 103110, 26756, 42562, 43561,
    193324, 103067, 27235, 136211, 38800, 556, 38818, 45796, 87, 37589, 142061, 11486, 142047,
    385413, 79086, 69935, 27659, 37762, 290982, 45975, 104112, 34996, 63144, 243488, 38958,
    128615, 54031, 317546, 368295, 150574, 46049, 34713, 64040, 70003, 70758, 53784, 124509,
    211677, 272113, 102054, 293793, 66471, 108756, 35076, 70809, 150770, 49625, 95037, 108890,
    139899, 123542, 211575, 209432, 239614, 130444, 71151, 39923, 243711, 229304, 97502, 126062,
    151610, 130543, 233893, 303269, 152334, 83638, 62389, 124777, 39832, 233833, 70920, 101207,
    101566, 268098, 63317, 79807, 11078, 49589, 2307, 189615, 189642, 211588, 1880, 124548, 97367,
    288081, 292461, 261099, 180464, 379422, 81173, 39723, 107312, 127001, 43114, 400903, 286221,
    211555, 272879, 12511, 169967, 153155, 14418, 101996, 378850, 143258, 16605, 95990, 268379,
    53108, 161611, 96029, 364964, 117132, 279393, 190524, 164407, 144426, 31831, 132674, 281078,
    144490, 51204, 362206, 364126, 103485, 68825, 218634, 141189, 374129, 137908, 65910, 358025,
    415776, 87455, 213945, 202661, 224212, 341607, 372799, 374890, 256781, 127167, 32883, 382099,
    89422, 258903, 134423, 276902, 297920, 397320, 397341, 61388, 168292, 363785]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -3, 8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [100622, 34406, 157773, 66780, 48126, 38761, 78850, 301598, 34350, 87, 78990, 42612, 94176,
    45178, 268026, 310116, 260705, 79086, 27235, 125504, 208670, 103110, 139824, 10301, 556,
    208476, 124425, 38818, 37589, 66943, 38958, 63144, 303105, 235252, 270372, 217508, 385413,
    49305, 293797, 381641, 351836, 136278, 37762, 94371, 142047, 45796, 335500, 243153, 48190,
    64040, 315974, 142729, 34996, 128615, 189125, 142061, 45975, 150674, 70389, 140000, 103024,
    112503, 235295, 1085, 49393, 37722, 70477, 70758, 368547, 44679, 290982, 95222, 103234,
    150714, 68373, 69440, 369022, 124509, 322451, 124543, 108890, 150418, 139899, 157800, 243488,
    70003, 80339, 70920, 39404, 196084, 115873, 95037, 200805, 13603, 53963, 108756, 209415,
    11153, 42644, 270042, 150770, 261050, 101598, 205710, 123249, 128750, 279290, 2307, 61824,
    112345, 138770, 211677, 282485, 30139, 181196, 299057, 150747, 95353, 95621, 136610, 39860,
    63206, 266492, 158149, 284649, 149923, 312870, 211575, 189642, 124548, 415800, 239614, 379808,
    301886, 142880, 310454, 125717, 229641, 197620, 107312, 402250, 209092, 293602, 43114, 400903,
    242338, 272879, 130541, 229124, 15021, 181354, 136805, 137110, 273030, 124726, 102054, 159256,
    339695, 140434, 72529, 132021, 46467, 164296, 181008, 62389, 344181, 69259, 124777, 30488,
    84155, 233833, 338206, 117318, 68825, 101207, 28518, 35076, 104441, 279569, 70956, 11994,
    193873, 268098, 158133, 63317, 79807, 44108, 29307, 111859, 260165, 189615, 123542, 217744,
    136949, 97367, 379422, 200956, 206333, 112995, 200991, 104846, 389749, 320624, 126062, 40109,
    151532, 139049, 127001, 272667, 30978, 261403, 280790, 286221, 211555, 250412, 116400, 255327,
    300435, 223346, 153146, 233893, 83116, 83123, 378850, 303269, 152334, 16605, 95990, 229911,
    109596, 53108, 229529, 15315, 36533, 67231, 15381, 370715, 132047, 143398, 250398, 4607,
    15506, 212363, 83638, 96029, 361663, 190524, 83894, 372505, 17388, 144426, 117263, 267732,
    325811, 144490, 299301, 51212, 137637, 65791, 340810, 141067, 364126, 244365, 355378, 194378,
    212829, 190638, 218617, 406856, 218634, 212932, 391324, 355426, 141141, 415821, 251056,
    141189, 407676, 322959, 63812, 372623, 359726, 325856, 413455, 404145, 108503, 145879, 415776,
    334486, 251397, 20248, 126597, 182696, 87541, 290448, 176227, 330044, 389927, 283387, 405064,
    162469, 374890, 256781, 382786, 164995, 58230, 415835, 32883, 178862, 112003, 391335, 58842,
    382099, 415713, 119981, 408382, 75727, 372032, 75740, 296867, 415854, 306779, 178514, 128123,
    357637, 121782, 330681, 134423, 412398, 297920, 331265, 397320, 240209, 397343, 77915, 141494,
    285889, 48781, 156998, 134975, 160377, 232921, 185280, 146697, 277321, 391136, 325133, 334330]
private theorem eq22 : m14 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -3, 4) (1, 1, 0) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat := [9950]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -5, 8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9950]
private theorem eq24 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -7, 8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [94418, 42562, 26756, 38800, 150284, 68989, 42639, 69711, 311020, 49246, 107815, 27659, 253611,
    94728, 35868, 208727, 69935, 103040, 160766, 11486, 54031, 12262, 68331, 406950, 368295,
    94741, 112214, 48266, 254648, 104112, 317534, 54085, 39923, 94334, 64759, 11676, 53784, 95497,
    266624, 70809, 101576, 95391, 150917, 3720, 49597, 317546, 64963, 85609, 97466, 71447, 223339,
    107516, 175978, 209401, 73968, 223485, 128636, 1614, 39144, 79536, 11078, 64397, 211588,
    81690, 335537, 46310, 71223, 125806, 39614, 140240, 48540, 169967, 360509, 177058, 243825,
    140697, 304401, 14418, 190070, 117648, 196185, 212315, 180713, 30088, 209647, 85742, 279393,
    152882, 3544, 281078, 98346, 3610, 362206, 103485, 316746, 313188, 106094, 331430, 171911,
    224212, 208338, 214179, 182914, 313721, 406109, 414844, 394736, 121908, 265333, 246804]
private theorem eq25 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -5, 8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [63078, 69645, 48506, 26756, 42639, 68989, 69711, 311020, 253611, 139311, 68354, 79260, 208727,
    69935, 79416, 368295, 104112, 11486, 54031, 12262, 112214, 222240, 103040, 254648, 53784,
    3720, 317534, 53811, 46310, 107516, 248193, 139852, 210776, 128636, 95497, 70809, 1762,
    291513, 150917, 11078, 49597, 150932, 188261, 39923, 2610, 71447, 256056, 40830, 378843,
    175978, 16145, 209401, 310309, 94334, 64759, 11676, 1614, 150857, 63697, 39144, 79536, 127407,
    64397, 317546, 189525, 170637, 81690, 335551, 221134, 71223, 39614, 83025, 130018, 169967,
    360509, 177058, 14416, 165861, 190070, 117648, 35716, 212315, 310243, 180713, 30088, 209647,
    73887, 200526, 279393, 102257, 199928, 98346, 73968, 129364, 123505, 316746, 415858, 148293,
    171911, 87552, 214179, 224432, 75399, 75435, 405678, 271341, 415874, 377367, 245694, 194845,
    413545, 188079, 246804, 412713]
private theorem eq26 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -7, 8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9941]
private theorem eq27 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 1, 2) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [111264, 298897, 45162, 100625, 34402, 87, 63098, 94418, 42612, 133, 42562, 252740, 150254,
    260705, 157800, 103040, 66943, 44570, 205455, 94371, 38818, 114844, 45765, 34676, 272128,
    38916, 100725, 26795, 260730, 79012, 38958, 69935, 556, 268014, 46037, 53417, 103079, 125504,
    64040, 10301, 142107, 293458, 115582, 235671, 104112, 103163, 53457, 27659, 266404, 79493,
    11486, 39011, 142729, 27926, 351836, 94983, 136278, 160700, 255573, 270389, 125174, 45975,
    49393, 1085, 80275, 53714, 150674, 124543, 108890, 107078, 39465, 46049, 70389, 221065,
    285653, 45350, 161412, 221973, 317546, 293961, 291324, 252767, 127277, 124887, 48266, 299964,
    35868, 45245, 49625, 208727, 108756, 320578, 196084, 300565, 49589, 64759, 150714, 101207,
    1614, 193873, 68373, 150751, 95188, 180320, 115873, 27521, 104742, 368547, 53784, 54031,
    43938, 111859, 11078, 222188, 28425, 64397, 80108, 44679, 79807, 52897, 29307, 63206, 127407,
    206333, 271519, 112976, 114983, 376042, 104846, 405398, 197620, 136672, 40109, 169203, 43114,
    158349, 151610, 70734, 44763, 11514, 250130, 254895, 189642, 211612, 209432, 130119, 29382,
    80692, 54780, 125717, 39923, 280895, 280907, 200991, 71223, 272113, 126062, 125806, 169177,
    39723, 50042, 16393, 50476, 266748, 329625, 72013, 220804, 140240, 151532, 280790, 400903,
    261286, 152207, 169967, 130244, 209607, 116460, 136330, 312870, 369330, 39674, 2383, 96169,
    211575, 211588, 116629, 136949, 190334, 286897, 236738, 335551, 97466, 292183, 348632, 81173,
    166021, 229641, 151258, 50419, 320624, 222633, 284699, 68638, 103625, 346728, 163155, 243650,
    50110, 288272, 248934, 200326, 48365, 242338, 205757, 301824, 211555, 48540, 291587, 38126,
    3800, 248879, 3905, 233617, 261563, 293602, 201223, 206582, 143150, 301619, 130518, 229901,
    282450, 102004, 407634, 67247, 132023, 144079, 72596, 200499, 31458, 325051, 55240, 179561,
    233920, 3399, 136867, 206685, 167544, 56013, 197509, 362136, 85113, 281064, 65669, 279393,
    244126, 83859, 178182, 190524, 290036, 85244, 166451, 144426, 304975, 3544, 132701, 281078,
    69259, 40462, 55489, 39832, 382983, 84154, 233833, 144496, 338206, 5619, 208320, 237024,
    288081, 360509, 217725, 97667, 73177, 104966, 50638, 193706, 229885, 300435, 218254, 110106,
    243825, 282539, 327365, 15067, 292488, 273030, 181654, 83123, 45507, 116868, 83147, 84534,
    311611, 97765, 190070, 228261, 159256, 112776, 317675, 337636, 176123, 128918, 84655, 142363,
    143391, 65146, 55837, 55016, 162219, 118063, 236848, 113198, 285728, 130894, 107499, 117741,
    40336, 107516, 248967, 304502, 295032, 16979, 209239, 250398, 200468, 309116, 159435, 365457,
    284895, 108433, 140492, 309160, 132274, 102230, 82734, 294900, 206724, 261763, 334203, 218447,
    111678, 181698, 117132, 97012, 344181, 137527, 290845, 190282, 233954, 17388, 153492, 132562,
    83999, 322381, 294971, 65744, 273631, 41295, 73968, 153552, 30488, 178800, 322840, 3610,
    137637, 85468, 259289, 74079, 117318, 305017, 340810, 101506, 220876, 55560, 150114, 167635,
    74576, 278256, 49754, 233855, 286676, 140372, 83103, 143197, 136805, 29923, 341117, 127102,
    167163, 194147, 273069, 196185, 147699, 244243, 149168, 262045, 167468, 143319, 73451, 188344,
    83402, 16724, 83431, 44259, 242372, 223404, 335609, 198696, 109009, 166302, 159297, 140757,
    363923, 16852, 41051, 84766, 317793, 15325, 152518, 83594, 105626, 3232, 4607, 4659, 186940,
    40361, 4784, 261691, 3422, 152779, 261740, 4922, 15785, 325802, 312762, 96050, 211149, 15988,
    199942]
private theorem eq28c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -1, 2) (1, 1, 0)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [212425, 294354, 250558, 261453, 126358, 327355, 302657, 124903, 3641, 179957, 5288, 223532,
    85915, 102372, 415900, 408443, 194378, 190624, 218554, 250794, 244412, 367235, 221519, 364131,
    415912, 310525, 362296, 218597, 181861, 171343, 406856, 262493, 409859, 295206, 295261,
    392198, 371975, 394338, 141141, 190832, 209732, 230338, 415921, 320482, 407676, 322959,
    305331, 370740, 19011, 63812, 220207, 392972, 188628, 133356, 310364, 395108, 145302, 249049,
    300887, 357942, 133396, 415949, 86755, 6228, 133460, 415967, 414084, 218811, 218823, 415979,
    106153, 221681, 312335, 415986, 413116, 413490, 202126, 327571, 283114, 319675, 145601,
    402282, 270659, 355615, 237706, 182447, 391687, 87120, 57221, 87199, 358025, 182541, 292653,
    254076, 394572, 124044, 274538, 242538, 98772, 359920, 255437, 383740, 141333, 352375, 224115,
    20189, 251439, 194619, 87524, 66658, 213945, 146102, 227120, 271103, 391700, 336043, 327748,
    111462, 87541, 108544, 57696, 182734, 395779, 371398, 354993, 191470, 57809, 416013, 363884,
    403243, 412741, 416016, 323442, 214127, 214140, 341607, 214179, 377355, 403261, 416032,
    365115, 405064, 199305, 224411, 413742, 214264, 389258, 128023, 20908, 416056, 357614, 74940,
    153867, 164877, 6982, 312472, 331139, 99004, 313589, 374848, 309798, 293698, 416074, 108567,
    253204, 191849, 183144, 397970, 114325, 256781, 119487, 323747, 154288, 374910, 408113,
    398865, 21118, 7371, 164995, 58230, 415835, 253319, 7482, 197323, 183287, 286332, 416085,
    283424, 256877, 32883, 21423, 281167, 159819, 287702, 192021, 67915, 414280, 154448, 416096,
    395268, 214510, 252016, 162564, 283558, 7753, 378163, 263926, 260570, 32976, 252122, 7794,
    367783, 231528, 172836, 219274, 263969, 224809, 334741, 177686, 224841, 416123, 328134,
    397008, 173001, 203027, 325099, 58842, 154733, 416139, 334760, 227347, 372958, 336276, 365265,
    377621, 406121, 165163, 403359, 357028, 168723, 89383, 316782, 296867, 363123, 299675, 415751,
    214930, 347939, 199047, 303099, 354478, 178514, 75890, 176907, 183879, 302803, 357637, 416148,
    59333, 379992, 219587, 281936, 249286, 389327, 363463, 415531, 134394, 156799, 349924, 297920,
    397320, 253441, 121983, 156885, 77877, 300161, 371937, 235216, 228861, 354313, 382427, 404720,
    302302, 47951, 284346, 391080, 406918, 280672, 326256, 277169, 249699, 175041, 287882, 148897,
    286599, 416175, 122280, 269462, 246804, 134975, 333348, 160369, 232923, 314592, 204586,
    175109, 252573, 321627, 416183, 265712, 216987, 403948, 290690, 403954, 403969, 175228,
    233098, 308406, 384389, 373333, 287185, 234818, 48017, 239106, 413663, 175293, 314689, 414898,
    329306, 298381, 265845, 160487, 350141, 319098, 277464, 320134, 416204, 379390, 314741,
    280748, 175329, 52389, 217130, 258254, 319178, 138586, 258272, 239251, 405633, 135786, 382914,
    293443, 405659, 343051, 122698, 148937, 337360, 416209, 298682, 149846, 138616, 308690,
    122764, 374541, 78543, 127215, 324896, 122805, 160585, 168292, 266133, 102976, 34282, 353664,
    220019, 329540, 314824, 373461, 325595, 124378, 371365, 235657, 128463]
private theorem eq28c450 : m28c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -1, 2) (1, 1,
  0) c28c450 = m28 := by decide +kernel
private theorem eq28 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -1, 2) (1, 1, 0)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29c0 : List Nat :=
  [34397, 166771, 69329, 78850, 148, 298916, 38800, 45724, 104077, 78946, 205594, 34713, 37595,
    266359, 293750, 10275, 107005, 49246, 160766, 68255, 94206, 45176, 27311, 199193, 315974,
    100799, 70003, 66342, 79246, 303763, 66963, 79145, 169491, 10382, 217502, 34867, 111523,
    52594, 319340, 123149, 125608, 53513, 109264, 320149, 226474, 211513, 369022, 128555, 272251,
    70062, 147236, 123249, 68331, 322451, 27850, 123133, 233585, 28041, 270575, 124509, 48190,
    139034, 28230, 43930, 140050, 11556, 95037, 11994, 406950, 360377, 49554, 26737, 293029,
    302316, 39122, 11980, 70956, 96125, 71029, 80123, 48484, 221053, 158368, 101551, 53994, 46245,
    125770, 11831, 205710, 123222, 208830, 112257, 43966, 14802, 66471, 69440, 1482, 168463,
    279569, 101081, 11248, 104605, 266492, 28721, 103522, 193899, 261065, 294055, 294134, 180346,
    261145, 286203, 200956, 222594, 229304, 303947, 104670, 243714, 40753, 261251, 80845, 46099,
    14256, 44600, 112503, 12231, 39524, 193492, 101576, 101061, 94618, 108870, 280391, 70746,
    128750, 107287, 105296, 189590, 260165, 80996, 201561, 29374, 97367, 294122, 376057, 169830,
    46289, 71151, 165853, 250634, 54843, 198357, 177323, 97502, 308949, 72898, 72938, 247680,
    167348, 29877, 200355, 362104, 220538, 14418, 101996, 124726, 31289, 291037, 189373, 132133,
    123848, 205825, 95526, 44777, 44109, 158149, 130287, 189615, 189624, 1880, 223124, 271527,
    344213, 81690, 130444, 138770, 188417, 310454, 71172, 223543, 340631, 29615, 209520, 128873,
    29004, 81481, 53021, 123358, 261108, 12511, 49700, 151575, 52752, 159193, 218225, 177058,
    126125, 124705, 143262, 170805, 40296, 118064, 40328, 4361, 164285, 273150, 290200, 164296,
    339899, 370715, 117808, 212363, 217888, 317458, 144157, 193809, 31612, 259724, 364964, 326700,
    273692, 144359, 18104, 36793, 255968, 124999, 325296, 72674, 387146, 141028, 74566, 282477,
    357500, 1581, 104441, 70961, 206230, 149923, 64963, 223111, 81705, 197466, 48328, 29538,
    209092, 35655, 80820, 130016, 273005, 164491, 223339, 164520, 96704, 212240, 117991, 131717,
    153155, 112749, 256074, 228273, 143924, 364424, 65045, 338140, 137244, 165882, 15227, 244063,
    152451, 159321, 396676, 40996, 243914, 147744, 16816, 409852, 109596, 229508, 381021, 179538,
    30021, 4441, 161611, 346779, 15381, 359353, 252797, 30139, 130968, 255812, 188524, 15506,
    372525, 84930, 322215, 338160, 201358, 261709, 152649, 137476, 212602, 212389, 15670, 273531,
    49015, 69072, 124977, 96029, 322631, 17350, 109942, 83894, 144343, 164407, 116557, 30339,
    166426, 31776, 131336, 31831, 152953, 186729, 117288, 299301, 262240, 378416, 385435, 248078,
    123470, 261890, 285471, 103485, 195471, 190608, 149994, 273880, 132916, 139571, 368863,
    230334, 374129, 113898, 383617, 218798, 86554, 267279, 182265, 310643, 222435, 256362, 145462,
    19389, 397812, 171839, 65910, 415113, 57297, 19856, 334486, 223998, 256501, 202352, 251397,
    323278, 118769, 197912, 191343, 224212, 230807, 133978, 251564, 360555, 332314, 368947,
    176227, 368669, 198315, 187866, 371416, 248387, 339726, 372799, 228538, 405915, 57938, 306219,
    402095, 415181, 415304, 372025, 231136, 269180, 316395, 165020, 352803, 318306, 407731,
    283501, 289097, 67899, 267451, 255221, 267486, 214569, 291893, 415426, 177697, 47527, 207434,
    397038, 385642, 415774, 224975, 59079, 89285, 408382, 33232, 371439, 192370, 394736, 407250,
    89422, 286383, 275772, 415457, 106458, 385915, 398420, 104001, 276902, 290622, 24920, 240547,
    397790, 216501, 77909, 225895, 414636, 406937, 254866]
private theorem eq29c0 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -1, 4) (1, 1, 0)
  c29c0 = m29c0 := by decide +kernel
private noncomputable def c29c450 : List Nat :=
  [298080, 232830, 403918, 48781, 45107, 324672, 146593, 160343, 416237, 92613, 204652, 207882,
    92909, 185426, 381311, 138473, 416252, 372141, 239233, 351494, 399519, 217185, 267585, 321867,
    334887, 138601, 52492, 226304, 61444, 277671, 354634, 398271, 329599, 61511, 239503, 416265]
private theorem eq29c450 : m29c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -1, 4) (1, 1,
  0) c29c450 = m29 := by decide +kernel
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -1, 4) (1, 1, 0)
  (c29c0 ++ c29c450) = m29 := (fastChain eq29c0 eq29c450)
private noncomputable def c30 : List Nat := [9941]
private theorem eq30 : m29 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -1, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [69608, 26580, 100622, 48126, 34350, 34648, 66926, 301594, 94176, 277813, 78990, 142047, 208670,
    64147, 94334, 61568, 349, 27235, 157884, 10340, 109366, 136211, 429, 270372, 69988, 199612,
    385413, 248595, 79434, 10247, 79086, 142061, 68354, 210749, 260989, 150418, 115382, 115498,
    115589, 34996, 94812, 68989, 198425, 44610, 150284, 254648, 45796, 79260, 94728, 39404, 52644,
    150537, 95061, 136360, 69711, 107815, 290982, 189547, 368295, 53866, 148967, 10325, 70758,
    95456, 12158, 95353, 95621, 95632, 95565, 167011, 357144, 303064, 268508, 54085, 188293,
    69037, 53963, 12192, 35076, 321886, 124926, 44073, 104776, 3775, 124548, 255538, 239614,
    375428, 112949, 71447, 357229, 12483, 72211, 137040, 40830, 35698, 170257, 102054, 152334,
    16897, 180713, 152882, 254669, 124777, 30523, 80347, 70920, 270042, 70809, 101102, 161342,
    39144, 150574, 139899, 66420, 170652, 123542, 205904, 354394, 140597, 261099, 82863, 46310,
    200942, 67346, 200963, 179341, 104862, 35549, 159087, 158626, 127001, 250412, 335579, 72164,
    126084, 310883, 137072, 181354, 137110, 143885, 16605, 95990, 130879, 280996, 16974, 56410,
    143400, 5492, 83638, 209647, 85742, 62389, 31664, 178216, 397863, 132674, 97137, 85841, 98346,
    249747, 98357, 63678, 131459, 170598, 131537, 66634, 381541, 316740, 218617, 253019, 415858,
    106094, 415086, 145819, 331430, 416284, 211258, 63867, 20248, 208338, 220606, 213978, 274693,
    198256, 374890, 309844, 407287, 306779, 121908, 265333, 397341, 157036, 233402, 363785]
private theorem eq31 : m29 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -3, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [9941]
private theorem eq32 : m29 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -1, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat := [9941]
private theorem eq33 : m29 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -3, 8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 24 30 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34c0 : List Nat :=
  [100622, 34397, 48126, 166771, 157765, 78850, 66780, 66926, 301594, 270372, 298916, 311020,
    68989, 104077, 108738, 78990, 293750, 94206, 69711, 27235, 78801, 198425, 142047, 68255,
    69988, 429, 94472, 103024, 277821, 27140, 79086, 45178, 315974, 66342, 39264, 10340, 42845,
    94334, 169461, 66963, 115498, 210749, 70920, 254648, 260768, 45796, 319340, 139852, 68354,
    109366, 385413, 303105, 34867, 375995, 39404, 220114, 123133, 63726, 79260, 290982, 226484,
    226452, 125499, 70003, 129441, 375977, 11676, 63697, 111523, 189125, 368295, 109264, 10648,
    69440, 35076, 11994, 95621, 293029, 253611, 369022, 260989, 189525, 142061, 107815, 79438,
    11153, 199612, 270575, 114911, 64125, 124509, 52644, 322451, 48486, 150418, 53866, 11980,
    321886, 70809, 95222, 79536, 140050, 11293, 95037, 136416, 34996, 10581, 303132, 64013, 11552,
    94812, 150574, 302316, 34734, 112503, 45377, 3720, 148967, 256054, 53480, 35068, 70873, 1762,
    101102, 266653, 167011, 139899, 14802, 104670, 80845, 139034, 80339, 95497, 80589, 70956,
    150770, 70961, 104605, 71029, 266492, 147438, 261065, 124548, 97367, 2431, 140597, 165853,
    282485, 221134, 175867, 179341, 69037, 107312, 71447, 124967, 261108, 72164, 137040, 15021,
    126125, 180713, 141028, 70758, 39524, 205825, 158133, 150917, 28721, 285720, 260165, 189624,
    123542, 3775, 80996, 201561, 223132, 272554, 29374, 197464, 189669, 103558, 130444, 97443,
    310454, 379422, 252776, 46310, 113005, 177323, 123583, 243714, 159087, 39614, 83025, 71434,
    147627, 127001, 357225, 143101, 80820, 250412, 206560, 151575, 200355, 273005, 177058, 40830,
    117552, 143885, 124705, 143258, 124726, 102054, 152334, 270167, 143340, 40998, 250479, 161583,
    4361, 30088, 30109, 301946, 252797, 117808, 30139, 5492, 206030, 68720, 212367, 102201,
    201740, 268693, 137476, 148787, 221439, 259724, 62389, 152882, 116557, 317716, 325296, 126371,
    124777, 98346, 152953, 98357, 181196, 282477, 84291, 44600, 104441, 193492, 101081, 109984,
    39144, 208830, 95526, 128750, 12262, 149923, 130283, 170637, 105293, 105296, 170652, 189615,
    415800, 239614, 127044, 81690, 294055, 48328, 169830, 253878, 138770, 36225, 13704, 193552,
    180352, 253979, 53021, 335579, 158665, 101905, 272108, 142987, 52752, 218225, 137072, 181354,
    14418, 378843, 16605, 143924, 279359, 95990, 402662, 243859, 126155, 123414, 140737, 412962,
    3096, 222938, 72478, 372248, 300129, 40919, 159321, 116973, 73658, 229516, 164285, 339842,
    46467, 105045, 280996, 72590, 370715, 143400, 130968, 390700, 15506, 83638, 209647, 73933,
    220835, 48309, 131051, 152649, 301975, 190224, 85780, 164348, 218400, 212389, 268455, 15670,
    15681, 365473, 256104, 393436, 187135, 96029, 281629, 322631, 83894, 312238, 144343, 181561,
    327327, 140953, 253999, 282265, 36793, 190300, 124999, 397863, 147850, 244153, 131336, 132674,
    4931, 85841, 186729, 249747, 72674, 387146, 30540, 355378, 195471, 327379, 212829, 218617,
    32072, 355426, 253019, 413433, 415858, 383617, 352298, 270473, 108503, 182265, 222435, 86908,
    262988, 413518, 253076, 65910, 126516, 331430, 251352, 416284, 334486, 413533, 63867, 20248,
    283164, 141381, 356968, 208338, 274685, 213978, 41537, 274693, 309650, 229158, 87802, 20675,
    360547, 176227, 172248, 182914, 355839, 172276, 390911, 313583, 415164, 404322, 394655,
    409892, 372025, 383894, 75435, 119544, 21249, 389976, 345063, 309844, 318306, 271341, 275277,
    289097, 287134, 252003, 267463, 21596, 327971, 253673, 88814, 255221, 183481, 364255, 292229,
    68949, 264000, 372941, 178862]
private theorem eq34c0 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -3, 4) (1, 1, 0)
  c34c0 = m34c0 := by decide +kernel
private noncomputable def c34c450 : List Nat :=
  [338872, 415448, 391335, 296731, 397038, 165134, 224961, 340169, 203243, 408382, 75784, 407250,
    385871, 134307, 385909, 278764, 24920, 384797, 379355, 78148, 254866, 188079, 156998, 45111,
    157036, 386501, 282039, 364340, 287416, 317515, 146814, 93042, 363785, 185579, 266288]
private theorem eq34c450 : m34c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -3, 4) (1, 1,
  0) c34c450 = m34 := by decide +kernel
private theorem eq34 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -3, 4) (1, 1, 0)
  (c34c0 ++ c34c450) = m34 := (fastChain eq34c0 eq34c450)
private noncomputable def c35 : List Nat :=
  [69608, 26580, 310116, 268026, 38800, 45724, 115382, 34648, 157884, 26737, 235252, 111307,
    10243, 61568, 217514, 35098, 160766, 49305, 103110, 320149, 248595, 43801, 63144, 10325,
    115589, 68331, 406950, 303064, 293793, 48190, 94728, 96125, 46245, 150537, 357144, 272879,
    272251, 42644, 206230, 123249, 136360, 268508, 253899, 112345, 97502, 12483, 223339, 329985,
    294804, 53108, 291037, 164296, 243502, 12231, 1482, 209415, 12158, 279569, 270042, 150857,
    101576, 11831, 189547, 161342, 64963, 104776, 85593, 54758, 354394, 261099, 142880, 82863,
    81820, 200942, 229304, 320074, 253913, 104862, 291639, 28837, 344054, 29627, 151473, 158626,
    49700, 72211, 117991, 16897, 36533, 31289, 16974, 132047, 17012, 371579, 84930, 199928,
    178216, 164407, 228293, 63678, 220563, 103485, 357500, 413455, 350893, 145819, 383703, 213732,
    126597, 287754, 406458, 162469, 313721, 352803, 281749, 345314, 99158, 33232, 414844, 394736,
    120173, 385376, 415564, 276902, 240209, 265333, 397343, 324672, 329599]
private theorem eq35 : m34 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -5, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [69608, 26580, 63078, 38761, 310116, 69645, 268026, 157884, 94055, 235252, 139824, 111307,
    10243, 26737, 217508, 236388, 35098, 103110, 78894, 26719, 125148, 381641, 236089, 49305,
    43801, 297, 208476, 63144, 79416, 10325, 293797, 210776, 39515, 299057, 96125, 376055, 243488,
    140000, 12158, 42644, 261050, 291513, 279290, 357144, 268508, 112345, 2610, 139049, 255327,
    294804, 53108, 72529, 132047, 175978, 131242, 209401, 103863, 310309, 260840, 100979, 80575,
    1482, 209415, 270040, 150857, 44073, 161342, 125213, 54758, 29424, 142880, 200942, 229304,
    67373, 344097, 151473, 14952, 261403, 123358, 49700, 125828, 73220, 223346, 165861, 72399,
    185999, 310247, 270212, 36533, 65576, 132058, 200481, 17012, 73887, 200526, 369552, 199928,
    228293, 171044, 117263, 261866, 261464, 144490, 129364, 131401, 123505, 244365, 413455,
    413043, 19191, 145819, 188765, 126597, 335246, 197287, 162469, 75399, 415874, 263868, 390924,
    377367, 33307, 328270, 240209, 397343, 285889, 149741]
private theorem eq36 : m34 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -7, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [9941]
private theorem eq37 : m34 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -5, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [69608, 26580, 52538, 315675, 310116, 63078, 26680, 34377, 69645, 27034, 268026, 100684, 111810,
    94063, 148, 267998, 303833, 235252, 157876, 217514, 61557, 26719, 79588, 28039, 139824,
    208117, 150590, 236089, 70708, 11831, 68331, 43801, 376055, 39515, 35217, 261051, 115733,
    125213, 279284, 266698, 206357, 131242, 78895, 243502, 35028, 80575, 209415, 42644, 1595,
    270040, 150857, 70624, 80473, 3783, 61824, 54758, 29424, 142880, 229304, 28837, 139049, 12585,
    125828, 186708, 72399, 185999, 294804, 53108, 270212, 36533, 291037, 346779, 132047, 65576,
    132058, 200481, 73887, 200526, 29138, 361439, 109906, 199928, 261797, 325058, 341040, 261866,
    62530, 129364, 386178, 357500, 132900, 413043, 106089, 405841, 406458, 390924, 214706, 345314,
    377367, 33232, 33307, 231848, 240209, 397343, 391550, 345878]
private theorem eq38 : m34 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -7, 8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 24 30 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [9941]
private theorem eq39 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -1, 4) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat := [9941]
private theorem eq40 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -3, 4) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R03.flagTab = true := by decide +kernel

private theorem done2 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,3,4) (1,1,0) R03.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq2
    sp2
private theorem done3 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,1,4) (1,1,0) R03.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done5 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,7,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,5,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,7,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done8 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,5,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done4 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,3,4) (1,1,0) R03.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,3,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,1,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,3,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done13 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,1,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done9 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,1,4) (1,1,0) R03.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-1,4) (1,1,0) R03.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-3,4) (1,1,0) R03.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done18 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-1,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-3,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-1,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-3,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-1,4) (1,1,0) R03.union m14 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-5,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-7,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-5,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-7,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done22 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-3,4) (1,1,0) R03.union m14 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done27 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,1,2) (1,1,0) R03.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done30 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-1,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-3,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-1,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-3,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done29 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-1,4) (1,1,0) R03.union m28 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-5,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-7,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-5,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-7,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done34 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-3,4) (1,1,0) R03.union m28 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done39 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-1,4) (1,1,0) R03.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-3,4) (1,1,0) R03.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done28 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done34
    done39 done40
private theorem done0 : Certified 23 29 dirs23 dirs29 (1,2,4) (0,0,1) (1,1,0) R03.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done28

theorem complete : Certified 23 29 dirs23 dirs29 (1,2,4) (0,0,1) (1,1,0) R03.union 0 :=
  done0

end Sun273568.Quad.Geo8.R03.PosZ

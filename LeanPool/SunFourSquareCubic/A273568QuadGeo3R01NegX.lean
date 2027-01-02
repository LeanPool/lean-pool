/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R01Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R01.NegX
/-- Packed bitset 0 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask0 : Nat := sunMask% [
  "g222/00f4001ff51110f41ff1fd1111ff1100f4f900f400f1ff1188fc8862ff8804fc2020f404fff711fff",
  "fff00f40f8afc99c8ff9851260fffffff5f7f5570241ff13511g12/52241855f53150244253bdd95535317",
  "02504fff6a2723c085fa400ffffffffafaa002f00ffffff1fbf11002f9ff13f111fff11012ff188af8811f",
  "f11002f0046ff88042f2020af04ff7f11002ff0ffffff8aff89c8af99f47644f4e44fff7555f5f55ff575f",
  "5f57f55fcfcfdf46f46ffff55f46c4cf6ecccfc646ffcecfcff6f44f47cf4f4e444fefcccfcefccffffff1",
  "364f01f3511fffffff3f733333f150724f1032442ffffff43248153bd9b073420333515ff6f4cf32c0047a",
  "580fffcccffffff0027f00065009fbd99f8ad9ff77555113f118825f1802d00ffffff00250046fdfc0c25a",
  "0fffffffff700a8ad9f00e5249afdaff8af882f2ef22f67223f373fafafbfff3733ffff333f3ff32fa6a23",
  "ff7332ff6626faeaaafaeafaf26f6fff6222f2e222fa72faffeaaefafaa00360000740f7f373388341ff9b",
  "d99ffffff8fbcf900340011f51108b40062bfafffffffa0340cff7f00003e248cbcf98ffc88c9bffc88aff",
  "c89eefcbffffdfffffffbbfffffffff88affdaabefe99fffd88aefccfaefeg14/effe88aefc88affc8afef",
  "fccaffcffffff1f6600ffffff8326dff13711113f1101f6f10127221df751012610ffffff0526203f2627f",
  "fee88132e0803f600ffffffc9ff8c98eeaf88fcafdffdff88fcbffdffbf99ffbfffffff88ecafffffffcce",
  "deffaeceg16/eef88fcaf88ecafaafcafc8efff3f3733416400ffffff01241ff13513ffffff8faff9832c0",
  "815ff118124306bac880524202726f6ff660f092c0043af00cffcccc9af89f16600ffffff1f7511106f1ff",
  "fffffb17f135864fb10640111f511107444fffffff56474306404ffee88506f0051e4809affa8ffffff513",
  "71991751bff3d1bf9f51ff13559313f1911f5f9fbbfbbf1fd1913b5f953bfb955f53931351dfff7191ffd1",
  "9ffffff9bfd99ffffff122600f575551f3551f8fc9fffffff31ff111024f1182405ffffff58a480d6ac887",
  "4646f302404ff66f052fc0090a4009afc98faafaa1937d11375911f3593113f9fffb5d11fbf919f3ff1513",
  "d9f15f591dffddd53fd9d1535b1333f95ff7f91fffffff1bf91ffffffd9bf99f137fff464fcff3ffffaaff",
  "ff135f1f13ff1f1f5f1f2a6f2f1f5f1f02cf0f6ecfcf666f2ffffffff7ff0f0adf8f0a5f0fafffaf8fff80",
  "166404f64001f7ff100e71ff175115f7f310464f100640015f55100650042ec88046420306405ff661008e",
  "c0088ec88ffffffd9ff992f26af1f75ff1f351f1f3f1ffff5ff1f3f1fcffcff0fa40f1ff51f4f6c4f6faea",
  "fffffff6f664ffff70f0f3c0f0fbc8f8fff8fcfffcf11b711ffffff1f3d11113f5ff13511ffffff1135f11",
  "13f1115f51fffffff5bbd99353531313515ff7755333f3311b5119bfdf9d9bffdf226001066021f3711202",
  "61ff1f71f313f13007ef1003600f3f71500260042ae88052630202604ff660188ae8880ae009bff99fffff",
  "fc467454465c45f75554c655ff5755f557f55746ff5fcedccf5f5754665f446edcc6ef7666f6544ffe7c4e",
  "cffcc44e54cg18/117d111f351111351ff1b511313ff111f5f3g12/11f511d3bd99153531353515ff77331",
  "13d1155f5559bfdbfd9bf9f22362a2a76323f37f327f63ff337333f3f37a236f362362f33f733afbeaa62b",
  "eaaf63622e67f66ff7e2a223ea2aeffaag12/08260100640f1f3553fffffff1371f113f13ffffff0424201",
  "1f51101240853bfd90424293137f5ff660fffffff08b40f8ffca8c8af880026f08064101f75f1fffffff13",
  "553113f11ffffff10248011f55120240453fd9b15753f202494ff66f0802df0ffffff8afc88f8af8c00260",
  "00064001fb55f88ac9ff13d1f557f55a8acf920a41215fd1100240052ac8c0424266c6444ff6601002c000",
  "1a40f8bfc8ac8af880026000064001fb5f18cac9ff13df331bf1188acf900240033f733042c4143aca8a62",
  "622202464ff6610102cf000a4008afc88d8afc8"]

/-- Packed bitset 1 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask1 : Nat := sunMask% [
  "g222/00f4001ff51100f41ff1f51111ff1100f4f100f400f1ff1188fc8842ff8804f42020f404fff711fff",
  "fff00f40f8afc99c8ff9850260fffffff5f7f5550241ff13511g12/50241051f51150240053bd995535317",
  "02404fff622502c005fa400ffffffffafaa002f00ffffff1f3f11002f1ff13f111fff11002ff188af8811f",
  "f11002f0042ff88042f20202f04ff7f11002ff0ffffff8aff89c8af99f46644f4644fff7555f5f55ff575f",
  "5f57f55fcecfdf46f44ffff55f46444f6ecccf4646ffcecfcff6f44f46cf4f4e444fefcccfcefccffffff0",
  "364f01f3511fffffff3f733133f110324f1032400ffffff03240153bd99072420333515ff6f44f32c0003a",
  "400fffcccffffff0027f00065009fbd99f8ad9ff57555113f110025f1002500ffffff00250046fdfc04252",
  "0fffffffff70088ad9f00a5008afd8ff8af882f26f22f66223f373fafaebfff3733ffff333f3ff32f26223",
  "ff7332ff6226faeaaafaeaf2f26f6fff6222f2e222fa62faffeaaefafaa00360000740f3f373300341ff9b",
  "d99ffffff8fbcf900340011f51100340062bfafffffff203404ff7f00003c0088bcf98ffc88c8bff888aff",
  "c88eefc9ffffdfffffffbbfffffffff88aefdaaaefe99fffd88aefccfaefcg14/effe88aefc88affc8afef",
  "fc8affcffffff0f6600ffffff01261ff13711113f1101f6f101260011f711012610ffffff0526202f2627f",
  "fee88012e0001f600ffffffc9ff8888eeaf88fcafdffdff88ecbff9ffbf99ffbfffffff88ecafffffffcce",
  "ceffaecag16/eef88fcaf88ecaf8afcafc8efff3f3733016400ffffff01241ff13511ffffff8faff901240",
  "011ff1101241043ac880524202326f6ff660f012c0001af00cffcccc9af89f06600ffffff1f7511106f1ff",
  "fffff117f111064f110640111f511106400fffffff46474306404ffee88106f0010e4009aff88ffffff113",
  "719117519ff3519f1f51ff13519113f1911f5f9fbbfbbf1f5191135f953bf9915f53931351dfff7191ffd1",
  "9ffffff9bfd99ffffff102600f575551f3511f8fc9fffffff11ff111024f1102401ffffff10240052ac885",
  "4646f302404ff66f010fc0010a4009afc98faafaa1137911175911f3591113f9fff35911f3f911f3ff1113",
  "59f11f591dffddd53fd991535b1313f95ff7f91fffffff1bf91ffffffd9bf99f137fff464f4ff3ffff8aff",
  "ff135f1f13ff1f1f5f1f226f2f1f5f1f024f0f6ecfcf626f2ffffffff6ff0f02cf0f0a4f0fafff8f8fff80",
  "066000f64001f7ff100641ff175111f7f110064f100640011f51100640042ec88046420206405ff6610006",
  "c0088ec88ffffffd9ff992f262f1f75ff1f351f1f3f1ffff5ff1f3f1f8ffcff0f240f1ff51f4f644f6faea",
  "fffffff6f644ffff60f0f2c0f0fa40f8fff8fcfff8f113711ffffff1f3511113f1ff13511ffffff1135f11",
  "13f1111f51fffffff53bd99153531313515ff7755333f3311b5119bfdf9d9bff9f026000066001f3711002",
  "61ff1f71f113f110026f1002600f1f71100260042ae88042630202604ff660188ae8800a6009bff99fffff",
  "f4467454465445f755544655ff5755f557f55446ff5fcedccf5f5554465f446edcc66f7666f6544ff6744c",
  "cefcc44e544g18/1175111f351111351ff13511113ff111f5f1g12/11f51153bd99153531313515ff77331",
  "13d1155f5559bfd9fd9bf9f2236222276323f37f322f63ff337333f3f332236f322362f33f733afbeaa62b",
  "eaaf63622667f66ff7622223e22aafeaag12/00260100640f1f3511fffffff1351f113f11ffffff0024001",
  "1f51100240053bd990424213135f5ff660fffffff00a40f8ffc88c8af880026f00064101f35f1fffffff13",
  "511113f11ffffff00240011f51100240053bd9915353f202414ff66f0002cf0ffffff8afc88f8af8800260",
  "00064001f351f88ac9ff1351f557f5588acf900241011f51100240042ac88042420646444ff6601002c000",
  "0a40f8afc88c8af880026000064001f35f188ac9ff135f1113f1188acf900240033f73300240142ac88262",
  "622202404ff6610002cf000a4008afc88c8af88"]

/-- Packed bitset 2 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask2 : Nat := sunMask% [
  "g222/66fff7g16/bbffff9ff7fffbg19/eff99f6fff7eg23/ceffdfeeffbbg17/dfffffffbfffbg31/bfff",
  "bg41/b66ff7g11/dd7fffdg30/9ffffffefff99feffff6fff7g19/eeffddeafffbffff7df7ff7fffffddff",
  "ff5ffffffff7g21/dg13/eg29/effddg18/dfffdg11/bg31/dfffdg35/dfffffff4ffff5ffff3fffff99g1",
  "0/ddg11/7g54/dfffffffffbb7ffff7ffffb7g16/bbffffbffffff3ffffff7g23/eg29/efffbbfffff5f2f",
  "f3fffffbbffff7fffff99g70/ddfbffffcefffdg11/dg30/dg11/cg53/7fff77ffffffdfffdffffffff7g1",
  "6/5g18/7ffff7fff7g37/eaffbg17/bffbg29/ag53/bff3fffffff7fff7ffbffbbg18/5ffff9ffffff7bff",
  "b9ffffff7g36/7ff77g25/3fffffbfffbffffff7g18/7fff77g45/bg17/dff7ffdg25/d7ffbfffffff7g23",
  "/dfffdfffffffdffff5ffffffdfffddg13/3ff9ff7fff7g18/d7ff9df7g45/dg11/bg30/7ffffbffffff7b",
  "fffdf7g35/bfffbf7g23/bfffff7fffffffff7g11/dfffffff6fffff6g35/affffd7ff7dffff7fffffffdf",
  "ffdffbffdbg23/dffffffdbffd9g10/7g26/bfffbffffff7fffffdfffffffff7g11/bg13/7g11/6g11/6g2",
  "3/cg11/dffffdffffffdfff9dg19/bg23/bffbg31/dffffdfbfffffffff77bffb7dfffdbg16/bffbfffbg1",
  "8/dbff9bfffff7g24/dfffdg14/7fff7ffffffdfffdffffffff7ffdg36/7ffff7g38/bffbfffffffdfffff",
  "fbffb9g30/dffffdg30/dffffffbffbf7fff7g32/bfffbffffff7ffffbg17/7ffff7g37/6fff3g20/3ffbg",
  "25/73fffff7ffff7g23/efffffebffbff6fff5g42/5ffffdffffff57fffff7ffff7g23/defffdfeffff6ff",
  "ff7g12/dfffdffffffff7ffdffbfffbffffff5ffff9ffffff56fffdfffff76g23/cfffdffaffbbfffffff6",
  "ff7fffffffdfffdffffffff3ff9ffbfffbffffff7ffffbffffff63ffbff6ffffffff7g19/cfffddfafffb"]

/-- Packed bitset 3 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask3 : Nat := sunMask% [
  "g313/eg220/eg102/eg118/6g95/dg113/eg12/6g95/bfffffeg46/dg107/dg65/eg24/bg94/7g29/5g90/",
  "bg172/dg42/3fffff7g173/bg107/eg208/eg107/dg150/7g179/bg52/7g65/7g24/7g71/bfffff7g46/7g",
  "47/dg11/eg47/5g47/cffffffbg11/eg23/3g64/dffffffaffff"]

/-- Packed bitset 4 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask4 : Nat := sunMask% [
  "g227/7g53/dfffff7g53/dg94/7g59/bg11/7g48/dg35/dg47/dg34/bg84/5ffffbfffffbg12/dg76/bg29",
  "/bfffffbg71/bffffffdffff3fffffbg12/dg71/dg11/dg11/dg100/7g65/7g41/bg17/bg89/3g42/dg10/",
  "bg48/7g65/7g46/bg102/5g28/bg30/dg47/dg155/dg58/7dg47/dg22/7g65/bg191/b7g22/bg36/7g47/7",
  "g59/7g148/7g71/7g41/3g23/bg71/bffffff5g47/dg47/dg11/7g100/bg11/7g90/dffffff"]

/-- Packed bitset 5 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask5 : Nat := sunMask% [
  "g280/bg41/bg109/7fff7g13/7g41/efffbg11/7g199/dg47/6fffffffff3g85/dfffffffffbg11/bg23/b",
  "g71/bg11/3g11/7g241/dg65/eg111/3fffffff7fff7g25/5g11/7fffbg161/bg49/dg35/dg45/bg29/bg1",
  "03/7g159/7fffff7fffffffdg41/dg15/7g53/7g25/7g11/6g35/cg125/7fffbg23/bg61/dg29/dg107/dg",
  "77/dg11/7fff7g43/7g27/7g37/7fff3g23/bg71/bg49/dg47/dg11/eg47/5g11/5g35/efffffffffbg11/",
  "7fffffffdg15/bg25/efffbg11/7g19/dg11/"]

/-- Packed bitset 6 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask6 : Nat := sunMask% [
  "g223/7fff7g25/7g23/efffdfffff7g97/bg111/dg35/dg11/dg47/dg47/dg119/5g35/7g179/5f6g93/df",
  "bfffffeg375/dg11/dg73/bg137/7g51/5g25/3fffff7fff7g19/7fffdg47/dg55/bg41/bg35/7ffffffff",
  "f7g19/6g41/afffff7fffdg47/dg49/bg149/bg65/bfffffffff7fffff7g25/bg23/bfffffffff7g43/7ff",
  "f7g19/7g39/7g181/bg101/bg71/bfffff7fff5g47/dg47/dg11/7g31/bg15/dfffffffefffdfffff7g31/",
  "bg11/eg23/3g29/3g39/dfeffff"]

/-- Packed bitset 7 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask7 : Nat := sunMask% [
  "g227/efff7f7fff5dfffffdg10/5fdg22/ccfffcf6fff4effff7d7g15/cdfffffddg14/7fffff7fffffb5g",
  "23/7g10/bdffff35ffff67fffff6g22/afffffffeg12/bff3fbfff7f7fffffffff3ffbg22/aaff2ffeffaf",
  "6fff7f7bg16/bbffaffbffffc4ffffcfff7fd5fff5dfff75f5ff7ffffffdg13/5fffffffffdccfff5g10/6",
  "fc6g15/ceeffefccg14/3dg11/7ffff7ffffff7g22/bdffff76ffff35ffff6g18/cg13/2ffff1bfffd9bff",
  "fd9fff75d7ffffbfff75f7g26/65f6fffffffff706g15/dafffef8afffffaffff2aff373fffbffffff73bf",
  "fff3fff3ffbfffffffff7g10/bfaaffffffff3ffffff66ag15/eaaffafeeffffd1ffff4fff377bff377fff",
  "bfd9ffffffffbff9g11/dg20/366fff7f60g15/ec8ffbffcg11/cg41/dg11/eg14/effeg15/effffeffcg1",
  "0/0fffffffff37ffff3f57ffbfbffff7fdg26/affeff66g30/9cffffag29/bg29/eg16/eeg16/eafffefff",
  "ffffbfffff08g14/b7f3g23/dffffffffbf8fffeefeffa6ffffe68g16/eceffaf8ffffff0fffffffff573f",
  "f7fbg15/75g11/dfdg14/66fffffceg23/a9g10/bfffff9g10/d9ffff5dfffbfbffff5g22/bfbffff7ffff",
  "35fffff7dg16/d9g11/80fffffdff7d5g17/bg28/df8ff6cffffeeefff6ef8g15/cf8ffefeafffff9fffff",
  "dff3ffbff3g17/bff9fffffffffdfdfffffffffdfdff35ffff7fffff7ffbg20/bff9g11/dg15/5g11/5f3f",
  "ffffffff5fdfffffffffdfdfff6g10/7ff1g17/bfffff9fffffdffffecff7ffdffff7fff75fdff7fffff75",
  "fdfffffffff7fdfffffffffdeeffffffff6f6ffff67g24/dffffbfffffffff3fffff3f5fffffffff3fbg27",
  "/bfbfffffffff6ffffff71g17/9fffffdfffffb1ffffffffbd31ff3f7fffff71fffffffffdf9fffffffff5",
  "g10/bdbbff35f7ff7f7fff77f5g15/dfdg10/aeffffbfff37bfff37bffff7bfff7fbffffff7fffffffff7g",
  "10/bfeefff6f6ffffffff6ff7g16/bg12/7ffffdcff7557ff755fff755fff7f7fff7g12/5g11/ddcfff7ff",
  "ff677ffff7f5g34/1dffff17ffbf9fffbd15ff3ffffff5f7g20/bdddfff7f7ff357fff773g21/bfbfffffa",
  "bffff7fff37f3fff7ffff3773ff3fffff37f3fffffffff7f7ffffffffbfabff76f7ff7fffff7f3g29/afff",
  "ff2fff3773ffffffff373g22/7f7ffffffffbffbffbg12/72g17/aaffafaafffff4fffffcff75f5fffffff",
  "f7557ff7f7g28/ddg10/dffff7ff4g15/cccffffccffffe2ffffffffb7ffffbfffff7fffff7fffffbffbg2",
  "0/bfeeffaefeff66efff77f3g15/eeeffafeeg10/4efff7fffffddfff7dg11/dg11/7g11/deeff66feffec",
  "efff775g16/ceeffefee"]

/-- Packed bitset 8 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask8 : Nat := sunMask% [
  "g281/cfffff6g35/dg172/ag11/6g23/bg17/efffffddg35/dg53/dg113/6ffffbfffff9bg10/dg42/eg28",
  "/bfffff9ffffffeg22/bbffffbg65/bg12/dffff6ffffffbg10/d9g46/eg24/9fffffdg11/eg53/eg41/dg",
  "10/6g60/eg34/ddffffeg59/eg35/bg17/bg18/bg23/dg10/bg48/6g70/eg23/bbg16/bg17/dg35/bg35/b",
  "g12/dg10/dg17/bg30/dg47/dg11/bg47/dg41/dg53/dg11/dg47/dffffeeg17/dg23/dg22/7g30/dg34/b",
  "g29/bg155/eeffffbfffffbg17/bg36/7g28/bg12/7g28/7g41/7g149/7g42/7g17/7g46/2g17/bg24/7g5",
  "2/bffffff4g11/dg16/7g66/dg10/e6g58/eeg10/eg41/6eg52/eefffffeg36/"]

/-- Packed bitset 9 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask9 : Nat := sunMask% [
  "g386/bdffff35ffffeffffff6g155/5fffffdffff7ffffffdg23/dfefff5g10/6ff6g15/dg70/bdfffffef",
  "fff35ffff6g32/effffbbffffbbg20/7g43/eeg16/bffffffbg14/bfffffbg17/3g12/7g10/bfeffffffff",
  "f3ffffff66g21/bfffffffddffffeg10/7ffffffddg52/eeg16/dffffffdg118/eg57/efffff66g31/dg11",
  "9/dg17/bg34/8ffffefffff6fffff68g17/dfffff9ffffffeg62/66fffffeg24/bg11/bg16/dfffffdg34/",
  "bfbffff7g11/7g18/bg11/bg11/dg48/8ff6fffffefffff6ff8g17/9fffffbg11/dffbg23/bg24/dfdffff",
  "ffff7fffff7g26/dg27/dg11/dg23/dfdfff7g37/9g10/ecg15/dfdfffffffffdg23/dg18/7g24/dg14/bf",
  "ffffbg41/bfbfffffffff7g25/9g119/aeffffffffbfbfffbg41/bg20/7g16/bg18/dg26/7g35/6g145/bg",
  "16/7g47/6g470/"]

/-- Packed bitset 10 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask10 : Nat := sunMask% [
  "g244/dg42/7g28/dfffffdg131/bg53/6g23/bg11/efffffcfffffdfffffdg77/eg120/affff3bffffbbg8",
  "2/affffffbg113/bffff4fffff7fffff7fffffdbg46/6g23/eg72/eg52/4g60/eg34/dg138/bg34/9g48/a",
  "g10/77ffffbg53/eg23/bg17/9g17/dfffffbg29/bg35/9g23/7g48/eg10/eg257/eeg118/7g11/bg29/bg",
  "35/bg119/aeffffbfffffbfffffbg48/6g28/bg17/deg10/dg11/7g30/eg10/7g53/9fffff9g35/dffffff",
  "7ffff7g29/bfffffbbffff7ffffff3g53/7g46/affffff3g10/bg72/affffbbfffffeg11/7g16/7g71/dg2",
  "17/"]

/-- Packed bitset 11 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask11 : Nat := sunMask% [
  "g257/dg29/6g35/dg125/bg58/7g24/bfffffbg221/2ffffdfffffdbg11/7g11/7g29/6g35/efffffaffff",
  "feg17/bg11/bg65/effffd5ffffcg17/ddg70/dffffffcg118/cg17/77g11/dg29/eg35/dg64/eg72/7g34",
  "/effffffeg41/2g70/eg24/bg130/dg48/9g47/9g11/bg35/dg11/dg41/9g41/7g11/dg11/dg41/dfffffd",
  "ffffecg17/dg11/dg34/6g30/dg125/9g23/9g23/bfffff7ffff7g24/dg10/eeg107/7ffffddg16/5g47/7",
  "g143/ebg35/bg11/7g10/effffff7g46/eg17/7g24/7g47/bg11/cg11/dg10/5g71/ddffffcg217/"]

/-- Packed bitset 12 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask12 : Nat := sunMask% [
  "g222/6ffff6ffffff7fff7fffffdf7fff3f7g15/35ffffff6fff8cfffff4g24/dfff9fdfff9dg108/7fff7",
  "fffffff7fff3f7g29/7fff7fffffffefffag11/6g23/bg11/efffffcfffffdfffffdg29/dg11/eg35/eg13",
  "/5ffff4ffff97g10/bf7fffff7g23/dfffdffffff4fffff5g10/8g11/deffffff5ffff47fff1fffffbg11/",
  "ddg41/cg28/afffff9deffffe6fffa77fffbg11/bfffffbf7g11/7fffb7g30/6fffag11/aeg11/dffff0ff",
  "fff3fffff5ffffffdg22/55g22/6cg10/2g11/9dfffffdfffffdfffffdfffffdg47/eg41/dffffff5fff44",
  "g18/7fff7g13/dfffdg18/cfffff7g24/dfffdddfffffcfffafffffffdfffffffffbfdg33/eg19/cfffeff",
  "fffffefffafdg15/37ffffffdfff7g25/5fff3dffffff7fffbffffff5fffff7ffffff5g28/4ffffff5fff5",
  "57fff5g11/7g36/4ffffefffffff5fff0fffffffdfffadg12/dfff1fffff1g11/df7fff1f7g15/7fffffff",
  "5fffbg11/7fffffff7fff1fffffffdfff9fffffffdfffccffffff7fff77ffffdfffffff7fff1g29/aeg22/",
  "0g24/dfffffdffffff5g11/5g29/7ffffdg11/dg29/dg11/cg41/5g17/6g36/5fff555fff04ffffff5ffff",
  "fffffdd5fff3f7g15/55ffffffcfff9cfffff5ffff75ffffffcg35/5fff7f5fff7fffffff7fffbg13/7fff",
  "3fffffff6fffbg19/6fff3fffffffcfffbfdg117/ef7fffa7ffffff7g11/7fffbg17/bfffffff6g10/6fff",
  "ff6ffffffefffag11/bg11/775fffd5ffffffdfffdfffffff5fff5g18/7ffffff5ffffdg11/5g48/dfffdf",
  "ffff9dg30/dfffddfffffdfffffdg18/dfffffffffbf7fff7f7fff37fffff7g12/7g17/7ffff7g17/7ffff",
  "7g11/bg19/4fffcf4fff8f5fffd7g10/bf5fff9g17/b7ffffffdg35/cffffcdfff9ddffff4g24/7g17/5ff",
  "ff5ffffff7g16/cffffffcg11/dfffecg10/76g10/7g17/7g17/3g12/eg10/76g10/bg12/effffbfdfffff",
  "dfff4edfffffdfffdg11/1g17/3fffffffefffaefffffeg24/dfff9fdfffdf"]

/-- Packed bitset 13 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask13 : Nat := sunMask% [
  "g250/bg29/ag151/7fff7fffffff7fff7f7g41/efffag11/6g35/eg95/eg115/5fffffffff3fffffbg83/e",
  "fffffbg11/bf7g21/bg65/eg17/3fffff7fffff7g53/6g149/7g37/dg77/dg99/bg37/dg15/bg55/5fff7g",
  "101/bfffffbg17/bg25/dfffbg107/bg259/dfff7fffff7g49/dg15/7g43/5fff7fffff7g25/7g11/eg41/",
  "dg119/7fffbfffffff7g15/bg79/7g11/dg107/dg87/bf7fff7g43/7g27/7g43/7g21/bg71/bg49/dg165/",
  "bg11/7fffffffdg15/bg25/efffbg37/dfffff"]

/-- Packed bitset 14 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask14 : Nat := sunMask% [
  "g244/dfffffbg29/ag35/dg131/3g47/ag11/6g35/efffffdfffffdg83/eg125/3fffffbg83/efffffbg11",
  "9/5fffff7fffff7g53/6g149/5g23/7g71/dg119/7g53/bg59/7g17/7g41/eg23/eg17/9g17/dfffffbg29",
  "/bg35/dg11/eg59/ag335/7g47/7fffff7g11/bg29/bg155/efffffbg107/dg11/dg11/7g101/9g77/bg11",
  "/7g125/bfffffbg71/bg227/5g11/dg41/ag41/df"]

/-- Packed bitset 15 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask15 : Nat := sunMask% [
  "g222/eg15/7g11/7g17/7fffffffefffeg37/dg125/7fff3f7g33/7fffffffefffag11/6g131/eg43/7g51",
  "/eg25/7fffbfffffbg83/efffffbfffffff6fffff7g23/7g47/eg33/7fffff7fffff7g29/7g23/6g149/7g",
  "23/7g13/dg215/dg35/dg41/7fff7g11/7g41/efffffffdg15/eg17/bfffffbg17/bg29/bg107/ag23/eg3",
  "7/5g207/bg41/7g11/bg11/7g43/dfff7f5fff7g11/bg17/3g35/7g13/dg119/7fffbfffffff7g15/bg17/",
  "bg61/7g11/dg107/dg87/bfffffff7fff3g37/7g27/7g65/bg17/bg53/bg49/dg177/7fdfffffdg15/bg17",
  "/3fffffffefffag37/dfffff"]

/-- Packed bitset 16 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask16 : Nat := sunMask% [
  "g227/7g53/dfffff7g35/dg112/7g59/ag11/6g35/efffffefffffdfffffdg77/eg120/5ffff3fffffbg11",
  "/ddg70/efffff9dg10/ag17/bfffffbg65/eg12/dffff6g11/7ffffffdg23/dg22/6g23/ddfffffdg118/7",
  "7g94/ddg28/bg35/eg53/37g41/dg10/bg48/7g70/eg23/eg17/bg17/dg35/bg35/dg12/dg28/bg29/bg48",
  "/dg59/dg41/dg53/dg58/7dffff7g18/dg23/dg11/dg10/7g53/7g11/bg29/bg161/b7g22/bg36/7g47/7g",
  "10/dg42/dg64/dfffffbdg34/ddg40/bfffff7g66/7g46/ag17/bfffffbg71/bffffff5g47/dg46/edg11/",
  "7g100/bg11/6g11/dg41/eg41/df"]

/-- Packed bitset 17 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask17 : Nat := sunMask% [
  "g223/7fff7g13/7fff5f7fff7f7g23/efffcfffff6g35/df3ff2g12/df7ffffffff79g19/7g11/bfffbfff",
  "f3fffff2g18/8g10/ebf6ff6g12/bf7g14/35f7fff7fffffff7fff5fffffff6ffa8g10/2g20/bffb9fbfff",
  "9f6ff7cfeffeffffffdf7fffff7fffdf7ff7dg17/dg37/6fffcg10/ecg113/0ffffbfffffbg12/5ffff33f",
  "ffff3g28/a6g23/4ffffbfffffb9fffffafffffeg17/bfffffbfffffbg23/eg41/ef7fff1f3ff2fffffbbg",
  "11/dg46/ag23/b9fffffcfafffcfbfffffffffdg19/bg11/bg15/eg25/afffefbfffffefffcg10/2g14/3f",
  "f33fffffff7fff3g11/7g17/effff2g14/3fff0fffffffbffbcffffbfffffbg17/bg35/eg35/bg14/bffaa",
  "g13/7ff77g11/bfffffff7fff1g10/ecg29/0g13/3ff22g25/bfffbg13/7fff7g16/7fffffag20/bffbbg1",
  "0/bfffffbg26/3g11/3g11/7ffbfffffbg29/bg11/75g25/3ffb5fbfff7g19/7fffdffff7fffff3g14/3g1",
  "7/bfff1g11/bf7fffffffff1fffff7g13/7fff1fffffff3fffdfffff7g19/7fff1fffffffbfff9g25/3fff",
  "7f7fff5f3fff7fffffff7fffdfffffff6fffdg25/6fff5fbfffffafffdf7ff7cfffffeg23/df7g11/7fffd",
  "fffffff6ffffffff6fffff6g14/efffcg11/dffffag29/3g41/6g47/b9g19/bfffbg19/bffbbffffbfffff",
  "bg24/dfbfffff3ff20f3ff33ffffbbf7g14/33f3g11/3fff5fffffffaffa9ffff37ffff3g14/ag17/7ff75",
  "f7fff7g16/7ff7ff7g14/7g21/7ffff7g18/dg121/3ff3bffff77g22/7ffbfffbfffffff3fff3fffffff3f",
  "fbfffff3g44/bff2g20/3ff3g14/7g11/7ffffffffag20/ag11/bffaef2fff8f2fffafffffdfffffff3ff7",
  "bffff7dg13/3fff9fffffffbg35/bffb9faffaffbffe2fbg17/bfffffffff5fbfffbg11/1fffffffeffecg",
  "10/eg20/bfffbfbfff9g10/67g17/7fffff5g17/7g10/efffff67g23/dfffffdffffef"]

/-- Packed bitset 18 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask18 : Nat := sunMask% [
  "g223/7fff7g13/7fff7fffffff7g23/efffcfffff6g197/dg11/cg47/dg19/7g27/dg53/eg113/5g23/7g1",
  "1/7g29/6g47/eg95/efffff5f3g21/dg71/dfffffeg37/bg95/3fff7g251/dg47/7g25/bg189/dg25/bg33",
  "/dg47/dg23/dg23/dfffffffbfffdg67/3fff7f7fffffffff7g19/eg35/bg11/7fffdg31/7g15/dg199/bg",
  "63/dg11/7fbfff7g49/bfffffffff7g43/7fff7g19/7g39/7g145/7g35/bg101/bg101/7g27/dg47/dg11/",
  "7g31/bg15/dfffffffefffdg31/bg111/dffffff"]

/-- Packed bitset 19 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask19 : Nat := sunMask% [
  "g245/5g35/cfffff6g161/bg35/dg11/cg41/bg221/3g23/7g11/7g29/6g41/bfffffeg17/bg77/efffff5",
  "g23/dg71/dfffffeg137/7g23/7g17/eg35/eg119/eg53/cg47/3g47/7g47/bg119/7g59/dg47/9g11/bg3",
  "5/dg11/dg41/bg29/7g11/7g11/dg11/dg47/dfffffeg221/9g83/dg77/7g41/7g215/bg35/bg11/7g179/",
  "dg35/dg47/dg11/3g35/bg23/cg35/bg114/"]

/-- Packed bitset 20 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask20 : Nat := sunMask% [
  "g227/7g53/cfffff6g148/7g59/bg11/7g23/bg12/cg11/dg35/dg53/eg113/6ffffbfffffbg17/bffffff",
  "7g29/6g28/bfffffbbfffffefffffeg17/bg11/bg65/efffff5ffff3fffffbbg11/dg70/b9fffffeg17/dg",
  "47/eg52/7g60/eg35/eg118/bg42/dg11/dg46/77g94/bbg16/bg53/bg35/bg11/75g28/bg30/dg47/dg11",
  "/bg47/dg41/bg41/7g11/dg11/dg46/7dg47/dg22/7g65/bg89/bdg23/bg22/bbg35/dg11/7ffffb7ffffb",
  "g17/bg29/bffffff7g47/7g64/7g143/7g36/bg22/bg53/3g23/bg71/befffffcg11/dg35/dg47/dg11/6g",
  "35/bg23/eg35/bg16/7g90/dffffff"]

/-- Packed bitset 21 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask21 : Nat := sunMask% [
  "g241/7fff5fffff7f7g23/efffcfffff6g55/7g75/eg13/eg33/7fffff7g11/7fffffffefffeg31/bg11/6",
  "g17/7fffff7g65/eg129/7g23/7fffff7fffff7g29/6g143/ef7fffdg23/dg71/dfffffeg145/7fff7g11/",
  "7g17/eg19/bg15/eg173/cg29/eg17/7g25/bg21/7g91/3g101/bg59/bg21/dg23/dg23/dg11/dg67/bfff",
  "7fffff5f3fff7g11/dg41/7fbg11/7fffdg29/df7g15/dg199/bg63/dg11/dg29/7g29/dfffff7g37/7fff",
  "5g25/7g39/7g145/7g35/bg101/bg111/dg17/dg47/dg11/7g19/bfffffffff5fbg15/dfffffffefffcg31",
  "/bg118/"]

/-- Packed bitset 22 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask22 : Nat := sunMask% [
  "g12/204ff044c444155911f040f00048400150f501422f00402f0440309fd9f9fdd99f004200g12/02f288",
  "d8cf88g12/31931100820204f20f1042f4222a220002f40f020f10033f200205bf9bf9f99b9f004200g12/",
  "8bfa88404f88g120/64e6fc22aff28caff910c6f2089ef000f6fc89feffffffff0086f09fdff9ff9fff01c",
  "ef1g12/82f6f062fff2g120/210210058200178a0111f3f08b9a880902f401020f19133f0102089f9bf9ff",
  "9f9f014204g12/03f200412f04g12/a8fc9f80e90f266eaf98efff44fc4fffffff016a4f006faf00680fff",
  "f9fff9fb9f10ea1g13/46ff4f486f0g13/262f32a2af22e66f23326ff2a22ff2aaafffffffff2f2f7f22ff",
  "f2g13/36f22g12/63ff22622ff2g12/71c810d8c9881440011040f03048009151f5115f0f90402f104080f",
  "ff9f9f9d99f104220g12/12f420504f00g12/6ef6544cf44f64f445ffffff4cfc44f4f4f745f64fccfcff4",
  "4ff4g13/5ff644g12/46f44f56ff44g12/2200fc8a88f80600f11240f40208f08a88fc0f02ff8612ff420f",
  "f0g12/0247f0g12/03f0f06f0ff0g12/644475cccccd544f45ff44f5ffffff4464f545464f444c6f544447",
  "fffffffddddf444745g18/555ff5g12/60001f40800f4400aff040ffc8888f6841ff41022fc888af42f00g",
  "13/40720g14/6f00f500f0g13/319511ffffff04a0f110c0f022aa220f80f4f18a0f0f802f00a040ff99f9",
  "f9999ff4c200g12/02f0006faf2g13/23f232ffffff2622373262f2aaaaba22a2f6ff223f22263f232272b",
  "fbbfbffffff227232g12/33f33g25/1195f59515ff1375f5111ff59117f53f37ff1315ff9115f59f9dfdf9",
  "9dff11dff5g12/13fff5g18/200c1f44cc441539111fc8f0fffffff008f4010a0ff0082f000c029f99f9ff",
  "999f2f4a00g13/6fcf4400f00g12/3931ff11f13ffffffff575ff11393f5131ff51373f19713f19313f9fb",
  "9fff9b9bf11fb3g19/51ff3g13/2f21104ff5f40f31f11f63f20fab006f6ff63f331f0f216f0f21109fb9f",
  "9ffffffaffb98g12/0ff540cfff88g12/666e7677f7776666677777f776fe666666f6fffffffeeeef6f66f",
  "6g33/666efefeeg13/0151ff0dc00f41401f555f1f23f2ff014f6f1564ff6f66ff01401fffffff99d9ffcd",
  "f89g13/aff88f03f02g12/6f11f15ccf55ccf999f0f0f14008114000f5c98fdf48803ff00031dff9f9f999",
  "df444655g12/46f455eaafbbg12/66667667ef6666e667ffffff777f77efeefe77777f66666ff6666g32/e",
  "feeeff6f66g18/64f4f56444f5f444f564fcfd6446f76fc6ff6444ff75fdfdffddfdfdddff664ef5g12/66",
  "f6ff655ff5g12/aa9f99028011f6111f9af8fba3fa338208f50f0f1f02003f0f00159f99fbfb9f9f226233",
  "g12/cefcdd622f33g12/26223f26afbffffffff66aff262f3f2622ff2f223f26627f37bfbfbfbbffffbbbf",
  "66e23g13/36f33f666g15/77f474cecdfc564475ffffffc6fc744644f447467f5f447f575575dfddfdffdf",
  "ffcedefcg12/46f47c46cff4g12/6322376aaf27772f277262f7eabaaff322f7ffffff62222f733337fffb",
  "fffbbbbfeaebag13/62fa2f622fa7g18/80810f84080990c0f08f08088080f4a32f2f9111bg14/99fdf825",
  "2f0g12/82f000df8f00g12/288090f88080ffffff5cf4f40818f01911fd090a0f08082fffffff9ff9fbfff",
  "fff48430g14/bf800480f00"]

/-- Packed bitset 23 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask23 : Nat := sunMask% [
  "g12/204ff044c444155111f040f00048000150f501420f00402f0040109fd9f9f9d99f004200g12/02f000",
  "d8cf88g12/31131100820004f20f1042f0222a220002f40f020f00033f0002019f9bf9f99b9f004200g12/",
  "8bfa88400f00g120/64c6f422aff28c8ff910c6f0009ef000f6f489feffffffff0086f09f9ff9ff9fff01c",
  "6f1g12/02f6f062fff2g120/21021001820005020111f3f0899a880102f401020f11133f0102009f9bf9ff",
  "9b9f014200g12/03f200410f00g12/a8f89f00e90f266a2f98efff44fc4fffffff016a0f006f2f00680fff",
  "f9fff9f99f006a1g13/46ff4f406f0g13/222f3222af22262f23326ff2222ff2aaafffffffff2f2f3f22ff",
  "f2g13/36f22g12/23ff22622ff2g12/31401098c9881440011040f01048001151f5115f0f10402f104000f",
  "fd9f9f9d99f104200g12/12f000504f00g12/64f45444f44f44f445ffffff44fc44f4f4f545f64fccfcff4",
  "4ff4g13/4ff644g12/46f44f54ff44g12/2200f08a88f80600f11240f00208f08a88fc0f02ff0210ff020f",
  "f0g12/0243f0g12/03f0f04f0ff0g12/644455cccccd444f45ff44f5ffffff4444f545464f44446f444445",
  "fffffffddddf444745g18/555ff5g12/60001f40800f44000ff040ffc8888f4001ff41020fc888af40f00g",
  "13/40520g14/2f00f500f0g13/319111ffffff0480f110c0f022aa220f80f4f1820f0f802f008000ff99f9",
  "f9999ff0c200g12/02f0006faf2g13/23f232ffffff2622333262f2aaaaba2222f6ff223f22223f232232b",
  "fbbfbffffff227232g12/33f33g25/1195f51515ff1155f5111ff51115f53f37ff1115ff1115f59f9dfdf9",
  "9dff115ff5g12/13fff5g18/20081f44cc441519111f48f0fffffff008f4010a0ff0082f0008009f99f9ff",
  "999f0f4a00g13/6fcf4400f00g12/3131ff11f13ffffffff575ff11393f1131ff11333f11313f11313f9fb",
  "9fff9b9bf11f33g19/51ff3g13/2f21104ff5f40f31f11f61f00f29006f67f61f331f0f212f0f21109fb9f",
  "9ffffff8ffb98g12/0ff100cfff88g12/66667677f7776666677777f766fe666666f6fffffffeeeef6f66f",
  "6g33/666efefeeg13/0151ff09400f41401f155f1f23f2ff014f4f1160ff6766ff01401fffffff99d9ff8d",
  "f89g13/aff88f01f00g12/6f11f144cf55ccf999f0f0f14008114000f5c98f9f40003ff00011dff9f9f999",
  "9f444655g12/46f455eaafbbg12/66667667ef66666667ffffff777f77efeefe77777f66666ff6666g32/e",
  "feeeff6f66g18/64f4f56444f5f444f564fcf56444f56f46ff6444ff75f5f5ffddfdfdddff6446f5g12/66",
  "f4ff655ff5g12/aa9f99028011f6111f9af8f923fa330200f50f0f1f02003f0f00119f99f9fb9f9f226233",
  "g12/cefcdd622f33g12/26223f26af3ffffffff662ff262f3f2622ff2f223f26223f373f3fbfbbffffbbbf",
  "26623g13/36f33f662g15/67f474cecdfc464475ffffff46fc744644f447467f4f447f575575dfddfdffdf",
  "ffcedefcg12/46f474464ff4g12/63223762af27672f277262f7eabaaff322f7ffffff62222f733337fffb",
  "fffbbbbfeaebag13/62f22f622f27g18/80810f8400019040f08f08008000f4a32f2f91113g14/99f9f805",
  "2f0g12/82f000df0f00g12/280010f88000ffffff5cf4f40818f01911f509020f08002fffffff9ff9f9fff",
  "fff08430g14/bf000480f00"]

/-- Packed bitset 24 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask24 : Nat := sunMask% [
  "g12/bffffbfefefefdfffdfefdfcfffcfcedfffdadg16/bffdf9fdfdffacfef8g12/eefefdfefffcg12/bf",
  "ffbfffafaffdffdfbcffffefefefffffffefbfafbeffbfffffffbfbffffdbf9facef8g13/efffafeeefbg1",
  "28/eeffffdbfffbg11/ecfeffag11/eebfffbfffffffbfffadfeg20/eg130/dffeefefffffdfdfffcfffef",
  "cfdfffefdeg14/cfffffdfffffffdfefcg15/efdffeffcg12/bffdg15/cffffeffefffffffffdffffaeeff",
  "feefdfffffdfffdffffbceg16/eg22/bfbfbbg12/befffbffffffeg11/ag25/efaeg12/efffabeeaffag16",
  "/bfffefafffffbfbffeffffeeefffffffbfffafbfffefffffag11/bfbfefag16/eafffefbg26/dfdddg13/",
  "cffffedffdffeg25/eecg12/eefccffeffdcg123/dfdg10/ddfffcfdfffffffefefffdefcffeeg16/dfdff",
  "fdffddg23/dg133/dfffdbffefbefeeeeeffefcfdefafbfefafeeffcffffffdfdff9ffcee88g12/effecff",
  "fffbg17/bbffffffffbfbfbffefaffffffeffeffffafbfefefffffffffbfbfffffffffbfffbbg16/bg32/d",
  "fdffbffdfdfffffdfdfffdbfbfffbg10/dffbffdffbffffdg21/dg18/bfffbffeeeeeffffffbffefcfffff",
  "ffdfefcfdefdffeefafeefffabffff9ffffbfafee88g17/dfeeffag12/bfbfffffffbffffffffdfdffffff",
  "fffdfffffdbfbfbfffbfffffbffffdfffffdbfbg27/bg24/effbdfffffffafffffefffffeffffdfffafeff",
  "ffdf8fffdf9g10/9g16/dcbffff98g39/eeeg60/efeg17/bdffffffeg12/bffffeffffcfeffffcfffffeff",
  "fbf8fffffffffbf9ffffff9g16/89ffbfdag15/df9fefffffdfdfdfcfcfdfffcfffcfdfdfdfffffeffffff",
  "fdbbfffffbfdfffffcfefdg13/efcfdg26/efeeg73/efeg29/efffdfdfffcfcfdeffcfdecfeffffefffeg1",
  "0/dfffdfdfdfffffffffdg13/efeffeffffdg12/bfbfbfffafffffbf9fbfffffefffffefffffafafbfafbf",
  "bfffbfddbfffffffffdfafefbg19/efafbg13/bfbffffeafbg10/effffeffffeffffafafbfaeefffffffbf",
  "bfffffffbfbfffffbg14/effbfefeg42/efefefffeffefffffeg22/efeg15/efefffeeffeg20/efeg10/eg",
  "11/effffffffefffeg19/efeg15/effeefefeg219/"]

/-- Packed bitset 25 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask25 : Nat := sunMask% [
  "g12/bffffbfffffffdg17/dffffbdg16/bg16/bg36/bg12/dffdfbdg22/bg18/dffffffffdg163/bg11/ec",
  "feffag11/eebfffbg14/eg165/dg15/efdg15/eg17/eg15/effffeffeg31/cg17/dffffaeefffeefdfffff",
  "ffffdffffffeg41/bffbg12/beg50/eeg16/effefffag30/bg17/bfffffffffefffffeg17/eg16/eefffeg",
  "30/ddg19/edg32/eeg12/efffcffffffeg157/dg191/dffffbg11/effefefdffffbfefefeeffcg15/eecg1",
  "3/effecg37/bg104/dffbg17/bfffffbg13/bg51/bg17/bg12/dfefefdfffffeefefeefffag14/eefag19/",
  "eeffag14/bg16/dg11/dfffffdg25/dg58/bdg28/afeffffdfffffdg31/bg108/eg19/bdg29/cfeg14/bg1",
  "1/bg31/dg16/dfbfffffffdfdg11/dfffffffffdg13/dfbfffffbfdg25/dg105/eg35/dfffffcg10/eg11/",
  "eg18/dg23/eg22/bfbfffffbfffffbfdfbg31/bfdfbfffffffffdg27/bg15/bg30/effffaffffffeg10/bg",
  "35/eg48/efffeffffffffeg46/eeg48/effffffffefffeg37/effeg224/"]

/-- Packed bitset 26 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask26 : Nat := sunMask% [
  "g21/eg17/cg59/eg28/ag17/eg65/eg156/eg28/bg305/eg12/dg52/bffbg17/bg46/eeg16/efffeffeg13",
  "5/ddg23/dg29/eeg15/eeffffffeg153/effffefcg22/dffffffdg166/effffeefffffefeffeg48/eg41/e",
  "fag20/eg11/bg14/bg152/eeg11/eg16/efffffefeg45/eg146/bg29/bg81/eg64/eg55/dg11/dg70/dg11",
  "/dfffffdg17/dg35/eg28/eg78/eg41/efffffefffffeffffeg48/eg22/bfffffbg35/bfffffbg41/eg23/",
  "eg12/eg16/efffffeg47/eg110/eg100/eg223/"]

/-- Packed bitset 27 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask27 : Nat := sunMask% [
  "g17/bg21/dffffffffag17/bg11/effefbg12/effeg24/bfffbfbfffffdg19/efffbfffffbfffffffffbff",
  "fffbf9fefef9g13/efffbg145/bg11/effeffag11/efffffbg11/effeg296/efefffeffdg16/eg39/bfbfb",
  "bg12/bg23/bg27/aeg16/efffbffbg136/dg23/dg28/eeeg12/effeeg148/eg18/dg29/dg166/eg11/efeg",
  "32/eeg17/eg36/bfbffeffffffffeffeffffffffefefffffffffbfbg14/bg16/bg40/dg86/bfffbg16/eg1",
  "1/efeffffffffefafeffffabffffbffffffefeeaag23/bg164/afeffffffbg16/bg147/bdg36/dg11/bfff",
  "ffffffbf9ffffffbg16/bbfffffbg207/eg35/dfffffcfffffdffeffeffffffffeg14/dg29/eg20/bfbfbf",
  "ffbfffffffffbg25/bfbfffffdfbfffffffffdg27/bfbg13/bfffffffffbg25/afffbg13/bg33/bg63/eg1",
  "05/efffeg19/efeg243/"]

/-- Packed bitset 28 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask28 : Nat := sunMask% [
  "g17/bg11/dfefffdfffdfdfffffdg21/df9fffdfffefef9g19/efffdg20/bfffffffdffcg41/dfffffeefd",
  "g20/eeg154/efeg15/ebg18/eg273/cg17/dfffffeeffffeg11/dfffffeeg44/bg17/bg44/efeeg19/eeff",
  "eg133/dfdddg13/dfffffdg32/ecg15/ddffffffeg125/dg25/efefffdeffffeeg16/dfdffffffdg24/dg1",
  "33/dfffdg15/efcffefffffefeffeffcffffffffdffdffeeeccg16/dg42/bg14/eg32/bg182/efffffefeg",
  "21/eeg22/eg53/bg83/bdfffffffbg29/dfffdf9g10/dg17/dfffffddg104/eg48/cfeg16/dg18/dg49/df",
  "dfdfffffffffdfffffdfdfdg15/bfffffbfdg25/dfdg139/dfffffcfffdfffffdg31/dg33/dg122/bfffff",
  "bg22/effffffaffffeeg17/bg29/eg46/efffeg31/efeg71/eg278/"]

/-- Packed bitset 29 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask29 : Nat := sunMask% [
  "g14/effeffeeg16/eeg12/eg29/eg16/eefffeffeg20/eefffffeeffffffeffeeg43/eg15/eefffeffeg12",
  "3/efeffaffbffaffbfffffafffefffffefffffeg10/eefafffffbg11/bg15/efbfffffag231/cdfffeffff",
  "fefefffeffffffcdg11/cfffefffffeecg11/dfffffdg17/cfffefdg15/affaffffffffeffbfffffafffff",
  "fffag20/eg16/eag16/efffeffeg123/edg10/ccg23/cffffcffffffeg17/ceg15/eeffffffeg14/afffff",
  "eefbffffffffeefeffefffffecg11/effffaffag17/bg15/cffffaffbg28/eg21/eeeg76/efffffcg10/ee",
  "dfffefffffeeefffaefffffccg17/dg16/cdfffag29/ecffffeeffffeeffffeeffffeefffffdffffecfeg1",
  "7/eg15/eg25/eg14/eefeg135/dg58/aeffffeeg10/eeg10/bfffffeeffffeeffffaeeg17/eg21/eg65/bg",
  "179/eeeg10/eg16/eg47/eg138/ddffffefffffddffffcffffffdg10/cfbfffffbfffddg22/eg22/eefeff",
  "eg24/eg53/eg34/edffffeffffffdffffefffffeg24/dg46/bffbffbffbg11/bg14/efffffafffffafdfff",
  "bffbffffdg27/eg17/beffffbg12/eg17/efffffeg10/bg54/efefffffffffeg11/eg11/eg47/efffffffe",
  "g14/efffffefffffefefffeg67/efffeg219/"]

/-- Packed bitset 30 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask30 : Nat := sunMask% [
  "g21/eg17/eg59/eg28/eg17/eg65/eg131/bg18/efffffefffffeg11/eg280/eg11/effffffdg16/efffff",
  "eg59/ag29/eg59/eg138/cg29/eg41/eg22/affffffeg10/eeffffeffffffcg11/effffag36/cffffeg53/",
  "eeg77/efffffcg10/efffffefffffeeffffaffffffcg35/effffag30/cffffeeffffeeffffeeffffeeg10/",
  "ecg35/eg40/eeg137/dg58/afffffeeg10/eeg16/eeffffeeffffaeg40/eg65/bg192/eg64/eg138/dffff",
  "fefffffdfffffcg17/cg11/dg23/eg28/eg78/eg35/dffffeffffffdffffefffffeg24/dg46/bfffffbg29",
  "/efffffafffffafffffbg35/eg17/bfffffbg12/eg17/efffffeg10/bg66/eg11/eg59/eg22/efffffeg83",
  "/eg219/"]

/-- Packed bitset 31 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask31 : Nat := sunMask% [
  "g344/bg342/dg82/bg29/bg198/dg29/dg64/bg30/dg53/dffffbg138/dg28/bg42/dffffbg60/dg310/bg",
  "522/dg11/dfffffdg29/dg262/bfffffbg35/bg11/bg579/"]

/-- Packed bitset 32 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask32 : Nat := sunMask% [
  "g344/bffbfffffbg35/bg17/bg17/bfffffbg255/dg82/bg14/bg14/bg38/bg159/dg94/bffffffffbg21/",
  "dg37/bg15/dg143/dg71/dg71/dg215/dg922/bffbffbffbg32/bg11/bffbg576/"]

/-- Packed bitset 33 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask33 : Nat := sunMask% [
  "g344/bg319/dg22/ddg23/dg17/dg17/dfffffdg15/bg217/dg10/dg29/dg24/dg39/bg89/bg138/dg12/d",
  "g15/bg25/dg21/bg389/bg107/bg396/ddg10/ddffffdg29/ddg895/"]

/-- Packed bitset 34 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask34 : Nat := sunMask% [
  "g17/bffeeeg13/bfecffffffff8ffeag11/bafffffbffffffdfffag13/cffeeeg26/efefcfffffdfffffef",
  "efefffffffcg29/cfffeg13/cfffefefeg135/cffffb9feeff8ffefffffeff8ffeffffffffcffefbfffffb",
  "ffbfffcffffbg18/effffbg236/efafeffebfffefffeffeffffffffafffcfefefefffeg13/9fdfff9g17/c",
  "fffef9g13/bfbffbffffafefffbbbfffffffefffefafffffffffbfbg25/aag16/efefaffag135/cdg19/cf",
  "fecg25/dfffceg12/effeeffffffeg12/bfbdffffeefbfffffbffeeff8fedfffffcff9fffffafffffffeff",
  "ag17/bg12/cffcffefeffeg15/dg16/ecffffffffeffeffcffecg22/ddfcfffcg45/eeeffffcfffffeffff",
  "efdfffeffffffeefffefefffffcg17/dg16/eefffeg35/ecffffeeffffeefffffeg10/ecfeg33/cfeg22/b",
  "fffffffefffbfbffeffbfffbfeffeffffffffafafbfffffffffbg14/bg54/dffdffdg26/dffdg11/dg159/",
  "bg13/bfffbfffbfffffffffbfffbfffffbg11/bg29/bg31/bfefffbfffffefefffbfffbfafefefeffffag1",
  "2/efffbg49/effeg11/eeg63/effeg14/bdbg10/ddg15/bfffffffdg10/d9bffffffffbd9ffffffbg16/9b",
  "ffbfbbg128/efefeffeg35/eeg34/efeffeffeg24/effcffffecffeffcffefeefffffeg11/dg11/dffeg17",
  "/effeffeg17/bfbfbfffbfbfffffffbfffffbfffbfdg13/bfbfdfff9g11/dg19/dfffdfffbfbg15/bfbfff",
  "bfbg10/effffffbfffbfffaffebg15/bg31/bfeg32/eg16/eg11/eg26/eg15/effffeffeg20/efefffffff",
  "ffefffefffefffeg33/efffeg17/efefeg219/"]

/-- Packed bitset 35 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask35 : Nat := sunMask% [
  "g17/bfffeg17/cffffffff8g16/eg12/dg49/efffcg11/efefffffffffcg29/cg17/cg143/cfffff9g14/e",
  "ff8g11/cg17/eg272/effffffffeffeffffffffefffffefeg21/dg43/bffbg26/bg37/aeg16/efffbg138/",
  "edg23/dg29/eg13/effeeg22/dg22/edg25/eg17/bg15/cg41/effffffffefffffcfffcg25/efffdg166/e",
  "ffffeeffffeeg53/efeg22/bfffffffefffbfbffeffffffffeffeffffffffafafbg24/bg57/dg204/bg31/",
  "bfffbg17/bg29/bg45/efffffffbfffefeg23/bg49/effeg11/eeg81/bdbg27/bg19/dg10/d9ffffffbg16",
  "/9bffbfbbg128/efeg40/eg35/efeg126/bfbfbfffbfbg33/bfbfdfffdg11/dg27/bfbg23/bg25/afffbg4",
  "7/bg51/eg11/eg71/efeg17/efffeg33/efffeg241/"]

/-- Packed bitset 36 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask36 : Nat := sunMask% [
  "g407/bg23/bg338/bg14/bg14/bg38/bg20/bffbg239/bg21/dg37/bg15/dg41/dg41/dg59/dg143/dg185",
  "/dg29/dg922/bfffffbg35/bg65/bfffffbg47/bg471/"]

/-- Packed bitset 37 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask37 : Nat := sunMask% [
  "g17/bg18/bffdffffffff9g33/bg271/9g17/9g22/bffffffdg28/bg264/bg29/dg43/bfffffffbg21/bg5",
  "9/bg163/dg70/dfffffffbg59/bg15/dg56/dg33/dg382/dg29/dg174/bg17/bg13/bfffbg17/bg61/bfff",
  "ffbg11/bfffbfbg27/bg579/bfffffbfbg33/bfbfffffdg11/dg19/dfffdfffbfbg23/bg17/bfffffffbff",
  "fbg47/bg439/"]

/-- Packed bitset 38 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask38 : Nat := sunMask% [
  "g21/eg17/eg25/eg33/eg28/eg17/eg61/efffeg140/bffeg12/eg17/efbffffffffbffffffffbg23/bg23",
  "6/eg11/effffffeg16/efffffeg41/eg17/bffbg26/ag37/aeg16/efffaffag135/cdg22/edg29/ceg15/e",
  "effffffeg14/bfffffeefbffffffffeeffffedfffffcg16/effag17/bg15/cffffeffeg45/efffffecg22/",
  "ddfffffdg46/efffffcg10/efdfffeffffffeefffefefffffcg17/dg16/eefffeg35/eeffffeeffffeefff",
  "ffeg10/ecfeg33/eg36/bffffeg22/eg26/bg87/dg174/bg35/bfffffbg11/bg29/bg33/eg11/eg11/efef",
  "fffffag16/bg64/eg64/effeg236/eg78/eg35/cffffeefffffcffffeefffffeg23/dg23/eg22/bfffffbg",
  "35/bfbg47/bg23/bg10/eg17/ebg47/bg34/eg55/eg15/efffffffeg20/eg23/eg37/eg17/efffeg219/"]

/-- Packed bitset 39 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask39 : Nat := sunMask% [
  "g13/afffffefefefffffffafffffffefefffffffbg29/afffeg13/efefffafffeg19/daeffffffdff8effc",
  "ffeefeg22/cdg10/dffbfffcg19/aefeeg121/eeffdfeeg10/cfffafffefcfefefefffeg11/efffffff9ff",
  "fffffbfff9g15/ef9fffffag229/affdff8eg10/8eg16/9eeffffeffffaefdffffdffffffdffaffdg14/ef",
  "fdg21/affbg13/aeffag43/bffeag16/effeeffeg121/effddfffefffdfddg12/cfdfdfffdfffffefcg24/",
  "ccg13/efccffffffeg14/affffffefbffffffffeffeffeefefffefeffeffffffefffffffag17/bg15/efff",
  "feffeg13/efffdfdfffdfffffdg13/cfcfdfdeffffeeg18/dffffffdg41/dff8befffdbdfff9ffffffeedf",
  "fcffffffeeffffaffffffecg17/dg14/efeeffaag137/bffffaeffag14/aefffeeg11/bffbfffffffafffa",
  "g43/dfffdg17/dfdfffdfffffffffdfffffffdfffffdg29/dg26/eeg10/eg17/aeffffeeffffaeeg39/afe",
  "g20/bg29/bbg11/bg10/bfffffbg42/bffbffffffffbdfdfffffbg21/dffffbfd9ffbdf9g10/dg16/dddff",
  "ffd9g13/eeg24/efeg20/effeg33/eefffefeg20/dg11/dfffdfffffffcfefefdfefffefefffeffcg14/ef",
  "ffdg43/dfffdfdfdfdfffffffffdfdfffdfdfdfffffbfffffbfff9fffffbg27/dfdfbfffbg13/eefffffef",
  "feg75/eeg30/dfffdfdfceffdfffdfdffffffffeffffffdg17/dg21/efffffffffdg121/eaffffeag11/eg",
  "17/aefffeeeffffbfffffbg10/eg17/efffffeeg22/efffeg15/efefffffffffefffffeg21/efffeg13/ef",
  "efffffffeg14/eg30/eg11/eg24/eg16/eefffeg219/"]

/-- Packed bitset 40 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask40 : Nat := sunMask% [
  "g13/afffffefefffffffffafffffffeg39/ag23/ag24/afffffffdff8ffffffeg25/eg14/bg150/effffee",
  "g10/eg11/efeg33/bg257/ag17/8g17/9ffffffeffffag17/eg42/effbg17/bg47/eg19/eeffeg135/ddg2",
  "8/dg24/ecg15/dfffffffeg121/efffdg11/dg13/cfcfdfdeffffeeg25/dg45/beffffbg37/eg17/dg21/a",
  "g142/afffag14/effffeg23/efffbg65/dfdfffdg23/dg29/dg26/eeg28/efffffeeg46/efeg51/bg83/bd",
  "fdg27/dfffffffbffbff9g10/dg16/dddffffd9g39/efeg20/eg41/efeg36/dfffffffffefefffffffffeg",
  "25/dg49/dfdfdfffffffffdfdfffdfdg13/bfffbfffffbg27/dfdg19/eefffffeffeg115/cfffdfffffdg6",
  "5/dg239/eg15/efeg15/eg21/efffeg69/eg11/eg266/"]

/-- Packed bitset 41 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask41 : Nat := sunMask% [
  "g730/dg17/dg239/dg10/dg29/dg24/dg16/ddg21/bg241/dg15/bg25/dg21/bg161/bg17/bg209/bg95/b",
  "g11/bg396/dg11/dfffffdg197/dg11/dg35/dg680/"]

/-- Packed bitset 42 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask42 : Nat := sunMask% [
  "g21/eg17/eg59/efffffffeg20/eg17/eg25/eg39/eg131/eg18/efffffefffffeg11/eg35/eg240/dg34/",
  "effffefffffefdffffdg12/dg17/dg21/affbg14/effbg46/eag16/efffeffeg135/ddg28/cg24/ecg15/c",
  "cffffffeg14/affffffefbffffffffeffeffeffffffefefffffffffefffffffag17/bg15/effffeffeg17/",
  "dg27/effffeg31/dg45/befffffdg10/eedfffffffffeeffffaffffffecg17/dg16/eefffag143/effag20",
  "/eg11/bffbg11/bg65/dfffffdg17/dfffffdg29/dg26/eeg10/eg17/eeffffeeffffaeeg39/eg65/bg192",
  "/eg64/eg48/efefffefffffeffffffcg18/dg51/dg11/dfffffdfdg53/dg26/eg78/eeg39/effdfffffdff",
  "ffffffeg56/dg122/afffffag11/eg17/eeffffeeg10/bg35/eg42/eg17/eg25/eg15/efffffffeg14/eg6",
  "7/eg17/efffeg219/"]

/-- Packed bitset 43 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask43 : Nat := sunMask% [
  "g127/dbfffffffdff9g51/dg163/dg47/bg275/9g17/9g26/dffbg20/dg42/bg207/dg13/dg15/dg41/dg2",
  "50/bg13/dg41/dg21/bg142/bg51/bg47/dg17/dfdfffdg23/dg194/bg11/bg280/dg11/dfffdfffffffdf",
  "ffffdg33/dg51/dg11/dfdfffdfdg17/bfffffbg27/dfdfbfffbg131/dfffffffdfffdfffffdg65/dg648/"]

/-- Packed bitset 44 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask44 : Nat := sunMask% [
  "ffff8aff44423fd5336f4446ff5c121f444f1f440f0f4c820ff4ff6f6f66cfef8a0f4422ffccaa4f44021f",
  "d51f1fd5130f4402g10/9fffffff1fff3f1f1f1f1fff1f9f5f1f3fbf3f1f1f9f1fff3f3f3fffffffff9f9f",
  "bfff9f9f5f1f1fffffff1f9f1f1f1f3f7f3f9fffffdf1f35131f15f35fd5571f15df1f571f1f151f9f1593",
  "9ffdbb3f3f33bfbfbb1f1f37ffffff7fb733ffffff1f955f9f15131f9f93ffffdf1ff79f5f57ffffffff0f",
  "9e9f1f46df0fff9f0f869f0ff69f2f2fff8f9f9f3f37bfff66bf6ffebf1f179f9f979f9f17ff3f1f9fffff",
  "aa2f66223ff7332f2f222f362fbffeaf2f262fffffff2ff6222f2ffaafaffa2f2622ff26226f26223f373f",
  "ffb7332f2623g10/cafff442ffdf73fff442ff55d3ff444ffffc4fffcccafff442ffffffffcceafff463ff",
  "4f42ff4c56ff555fffdf53ff4442ff5fd7ffff8a1f0482ffffff0f04822ff4829f448f2f26bf3ff6a22ff6",
  "a22f2fa28f8c8a0f0cb2ff15f34f0f921ff59f1f9f930f4482ff1f93ffffaa3f36223f3f33bff62f7f7666",
  "3ff6ff7f766f3f36affff6223f3f62bfbeaaffbeaaff3627fffeee3fb73f7ff777ff36233fbff3ffffff0f",
  "04ff1f15ff0f0fff1f15ff1ff4ff3f15ff0f0fff1ff4ff6fffff8f8eg10/04ff6ff6ff1ff5ff3fb7ff2f04",
  "ff1f1fffffffdb4f0e425f35774f04424f1643g12/cf05c24ff45a6f2f63fffffffff463ff04424f0c427f",
  "377f5f95536f26625f1ff3ffffffff4c46ff5d3fff4c02ff7d22ff4d4fffcc2fff6faafffd13ff6f22ffef",
  "caffffafff5f93ff5c02ff7f3fffdd13ff4c02ff5f9bffffce4f46467f57774f46467f76665f465fcfcecf",
  "6f67e6cffeceeffff6g14/46f76f46465f575f5ff757cf4f475f5fd7g112/9b5f47463f17331f07421f160",
  "ag12/9f26821ffe023f2f229f8f8f1f0622ff26225f06031f179f1fb75f1f16021f1f93fffffa3f062f1f1",
  "7735f56669f1fa21f462f9f8eaf1f06e2ffffff3f2f729f8fff1f26aeff8eaf5f06221f17ff1f97331f462",
  "2g10/8a8f058f1f1dfb8f8d8e1f158e1f458f0f058fff85aa2ff58a2fafaa8f9f8b2f05aaff05fa4f058af",
  "fffff1fb59b1f4f9a1fff9bffff8aff4402ff557bff6402ff7f03ffcccffffccfff4486fff402ff6fa2fff",
  "eaaff44a2ff448aff4402ff5f1fffd513ffcf8affff93ffff9b5f555f1f1fbb1f1f1f1f15fb9f551f9f9d9",
  "f1f159b5ff55f3f3f3b9f9d9bffffffff151b5f155b9f9d9fffffffff151b1fff9bffffaf2f0463g12/3f1",
  "53f3fe62f3ff62f2f04a32ffc33afafafafccfb2ff7b3fff5f36f4f33bf9dbf3f9f332f0f23g12/8ff482f",
  "fffff9fff33cff4669ff40f8ff40f8ffc828ff602bfff33ffffff8ff432ffff13eff5029ff5ff9ff513fff",
  "fff9fff9bffff9bffffff1f15770ff44f4f54461f460f0f040f0f04f2fff6226f6f668f8c8affffffff040",
  "24f04f23ff73f5f9f130f04023f3fb3g112/aa1f24821f35bf2f64a20f34821f648f0f248f1f3d930ff482",
  "2fafa38facca0ff4a2g12/3f759f1fb5b31f64b21fff93ffffff4ff4565ff57fcff4564f74565f645f4f44",
  "5f4f44d6fff4566f6f76cfccde4fc47fff46565f55d75f555f5ff5574f445f5fffd7ffff8e0f04061f1537",
  "0f04261f15179fdc8fff062g15/2f279f8c8e0f2426ff04066f040e5f555fbf9d9f0f44063fbfb7ffffbb6",
  "ff6723ff7f32ff6b22ff6323ff7ff2ff63f3ff6f32ffeb2afff72ffffff2ff6f2fff6f2ffffff3ff7ff3ff",
  "7b3fff6323fffb7fffffaff5513ff1533ffffffff1513ffcd8fff05ffff058affff02ff2f22ff8d9aff252",
  "3ffffffff8d8aff151fff9f13ff0d02ff1f93ffff8a4f04f27f17f34f04024f146f5f440f4f040f4f0cc24",
  "ff4f26f2f2fffaeaaff4422ff04824f0442df9d9f5f95574f04faff1f93g112/df0fff421fff330fff8f0f",
  "ff0f7fff4f0fff0fffffa22fff223ffff3afffaa0fff22g10/023fffff3fff13ffffff1fff93"]

/-- Packed bitset 45 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask45 : Nat := sunMask% [
  "ffff8aff44021f55334f4446ff54121f440f1f440f0f44820ff4ff6f6f668fcf8a0f4422ffcc8a4f44021f",
  "551f1fd5130f4402g10/9fffffff1fff3f1f1f1f1fff1f1f5f1f3f3f3f1f1f9f1fff1f3f3fffffffff9f9f",
  "bfff1f1f5f1f1fffffff1f9f1f1f1f1f1f1f9fffffdf1f15131f15f35f55571f151f1f551f1f151f1f1593",
  "9ffd9b3f3f33bfbfbb1f1f33ffffff7f3733ffffff1f951f1f15131f1f93ffff9f1ff79f5f57ffffffff0f",
  "169f1f469f0fff9f0f069f0ff69f2f2fbf8f9f9f1f17bfff26bf6ff6bf1f179f1f979f1f17ff1f1f9fffff",
  "aa2f26223ff7332f2f222f362fbffeaf2f262fffffff2ff6222f2ff2afaffa2f2622ff26226f26223f373f",
  "ffb7332f2623g10/cafff442ff5f73fff442ff5553ff444ffff44fffcccafff442ffffffffcccafff463ff",
  "4f42ff4452ff555fffdf53ff4442ff5fd3ffff8a0f0482ffffff0f04820ff4821f448f2f26bf3ff6a22ff6",
  "a22f2fa28f8c8a0f04b2ff15f34f0f921ff59f1f9f930f0482ff1f93ffffaa3f36223f3f333ff62f7f7666",
  "3f76ff7f766f3f36affff6223f3f22bfbeaaffbeaaff3623fffeee3f373f7ff777ff36233f3ff3ffffff0f",
  "04ff1f15ff0f0fff0f15ff1ff4ff1f15ff0f0fff1ff4ff2fffff8f8cg10/04ff6ff6ff1ff5ff3fb7ff0f04",
  "ff1f1fffffffdb4f04425f15734f04424f1443g12/4f05c24ff4526f2f63fffffffff463ff04424f04427f",
  "377f5f95536f26625f1ff3ffffffff4c46ff5d3fff4c02ff5d02ff4d0fff4c0fff6fa2fffd13ff6f22ffcf",
  "8affffafff5f13ff5c02ff7f3fffdd13ff4c02ff5f93ffffce4f46465f57774f46466f76665f465fcfcecf",
  "6f67e6cffece6ffff6g14/46f74f46465f575f5ff7574f4f475f5fd7g112/9b5f47461f17331f07021f160",
  "2g12/1f06821ff6023f2f229f8f8f1f0622ff26225f06031f171f1f971f1f16021f1f93fffffa1f062f1f1",
  "7335f56661f1f221f462f9f8eaf1f06a2ffffff3f2f329f8fff1f0622ff8eaf5f06221f17ff1f97331f062",
  "2g10/8a0f058f1f15fb8f8d8a1f158a1f458f0f058fff058a0ff58a2f2faa8f9f8b0f05aaff05fa4f058af",
  "fffff1f959b1f0f9a1fff9bffff8aff4402ff5533ff4402ff5f03ffcc8ffffc8fff4482fff402ff6f22fff",
  "eaaff4422ff4402ff4402ff5f1fffd513ffcf8affff93ffff9b5f555f1f1f3b1f1f1f1f15fb1f551f9f9d9",
  "f1f159b5ff55f3f3f3b9f9d9bffffffff151b5f151b9f9d9fffffffff151b1fff9bffffaf2f0423g12/3f1",
  "53f3f662f3ff42f2f04a32ff433afafafaf8cfb2ff733fff5f36f0f33bf9dbf3f9f332f0f23g12/8ff402f",
  "fffff9fff13cff4469ff40f8ff40f8ff4828ff402bfff33ffffff8ff432ffff13cff5029ff5ff9ff513fff",
  "fff9fff9bffff9bffffff1f15330ff40f4f54461f440f0f040f0f04f2fff6226f6f668f8c8affffffff040",
  "24f04f23ff73f1f9f130f04023f3fb3g112/8a0f24821f35bf0f24820f34821f648f0f248f1f35930ff482",
  "2f2fa38fac8a0ff4a2g12/1f359f1fb5931f24921fff93ffffff4ff4565ff57f4ff4564f54565f445f4f44",
  "5f4f44d6fff4566f6f76cfccde4f447fff44565f55575f555f5ff5574f445f5fffd7ffff8e0f04061f1537",
  "0f04061f15179fdc8fff040g15/2f279f8c8e0f0426ff04064f04065f555f9f9d9f0f04063f3fb7ffffbb2",
  "ff6323ff7f32ff6322ff6323ff7ff2ff63f3ff6f32ff6322fff32ffffff2ff6f2fff6f2ffffff3ff73f3ff",
  "733fff6323fffb3fffffaff1513ff1533ffffffff1513ffcd8fff05ffff0582ffff02ff2f22ff8d9aff052",
  "3ffffffff8d8aff151fff9f13ff0502ff1f93ffff8a4f04f25f15f34f04024f140f5f440f4f040f4f04824",
  "ff4f26f2f2fffaeaaff0422ff04024f0402df9d9f5f95134f04f2ff1f93g112/df0fff021fff330fff0f0f",
  "ff0f5fff4f0fff0fffff822fff223ffff3afffaa0fff22g10/023fffff1fff13ffffff1fff93"]

/-- Packed bitset 46 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask46 : Nat := sunMask% [
  "g222/7ff7f75ff5f75ff557fffddf7ff77f7ff7g31/7g24/dffddfdg19/77g40/6fffffbfffffbfffff6g1",
  "1/37g10/bfffffbg15/3fff3f3f3fbfffbfbg19/effe6fff2fffafffff6f2fffff6e6fffffffff7fffffff",
  "ffbfffbg16/6dfffdffffff6ffffdddfff55g18/dfffffffffddefffffffffeg11/75g10/cdefffdffffff",
  "fff1fa696g16/bf9f759f3f77g16/2fa7ffffff4f2ff6ff35f7fffffffffd9g10/ddeg14/37b7ffbfbffff",
  "77g15/77g12/66ffff66ffffffffbffeg14/b73fffffffffbfafffbfffffffff3f2eff5f15ff1f0fffff9d",
  "ff9ffdff3f3fffffffff1ff5ffffffffbfbg11/24ffffffff9g13/8fff9fbg12/e7fff3777ff267effbg25",
  "/7fff2f67g14/266eg20/afeeffbg59/effffffffeg32/eg15/4f4756ffffffff6776ffffff5f575g13/cf",
  "ffdefffff6g14/67f7ffffffff77ffffffffcfcfcfffffdg229/5ff7777f5676ffffbf7f7f7g21/7f7ffff",
  "fffff6ffefffeafffffffdf77ffffffffdfcfaeg12/9fdf9fffdfff9fff9fffdfdf9fff9fbg15/8fffffff",
  "bfff9fefffffffeg21/9fff9f9fffdg10/6fffff7fffff49g10/ddg16/4afffffafffffag10/eg12/9g25/",
  "5f57ff3fffff3f3fffffffff9f75ffbfbfffffffff5ff5ffffffffbffdg10/7fffffffffdffdg28/06f7g1",
  "4/9dfffff7fffff7g11/cf7ffafffffddfffffff7g14/bdg10/9g15/9ff696g18/9ff5ffbff7g11/757g17",
  "/7ffff37ffffff9ff5g34/5f771ffc7fffddff3f77bg16/e37ffef76g14/76f6ffffffbff73fffffff8fed",
  "beg120/1f26979fbdffbfecbfffffff3f7f9f3f37ffffffff8ffc9effbfa7afbdfe4ffff6g12/bffd9ffff",
  "fff9ffdbg13/5ff7df5ff57fdffddffffddfdfff5f7g15/dfffff7fffdfdf5ffffffff7dg10/5g38/1f1f7",
  "7ff9ddf9fdg25/77bfbfff5ffff7ff3557g18/9fdddfbfbfffffffff6ff676fffffffff6f6ffffff7ff7ff",
  "3ff7ffffffff2ffef6fffffeffffffeffffefffffefffffffff7g14/bfffbg15/15b7ffffffff9d9fffdd9",
  "g17/a6ff2fa6ffdffeff3g29/cd8effbfbfffffffcfdefeffdfffdffcdeffddg20/cffcfeg11/effdfffff",
  "fcfeffffffdffdffffffffefddfeffdfdg115/8fff5fdfff7f9fff9fffff9fffffdg13/afff2fffffffaff",
  "faefffffeg30/9fff9f"]

/-- Packed bitset 47 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask47 : Nat := sunMask% [
  "g249/7fffff7g59/dffdg125/3fffff3g41/bg56/eg17/dfffff7g65/dg14/5ff6g20/bff7ff3g50/dg29/",
  "7g29/7g74/3fffff5fffff9g17/3g14/5g32/9g17/9g14/eg11/eg203/7g20/5ff7g14/dg293/7g65/dg29",
  "/9g23/bfffffbg23/bg68/dg29/7g65/7ff7fffff3g11/9ff7g26/bffdg53/eg23/7fffff7g11/dg11/dg2",
  "3/dg26/dff6g23/7fffff7g11/7g35/dg38/1g11/3ff7g188/7ff7ffdffffffffdffffffff7g20/dg11/dg",
  "23/dg26/5ff7ff5ffdffdffdffffffffdg95/1ffffffffdg32/bg38/dg14/7ff7g20/7ff7ff7ff7fffffff",
  "f7g74/dg83/dg35/dg20/dffdg32/dffdg11/dg128/dfffff9g29/bg11/ag41/9fffff"]

/-- Packed bitset 48 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask48 : Nat := sunMask% [
  "g338/77g40/efffffbfffffbg17/77g16/bg19/3fffffffffbg25/7fffag11/2g17/7g13/bg17/dg10/6ff",
  "ffdddfff7g19/dfffffffffddeg21/77g11/defffdfffffffffdfef9g21/7d9fff7g17/efffffffffdf2ff",
  "ffffdg12/9g10/ddg23/bg21/7g13/6ffffffeg28/3g11/bg15/effffff7ffffeg54/eg53/eg53/efeg86/",
  "eg59/dfdg37/eg47/efdfcfffffdg232/77fffdg11/7f7g23/7fffffffff6ffffffeafffffffdf77ffffff",
  "ffdfdfbg13/dfdf9fffdg11/dfff9fffbg17/ag43/bfffffdfffdg16/7fffff4g11/ddg17/efffffbfffff",
  "eg10/eg12/9g27/7g23/77ffbfbg77/cg17/9dfffff7fffff7g22/ddg22/bg11/9g15/dffffeg18/dff5ff",
  "fff7g44/dff7g41/cfffffdffbff7g25/eg15/efefffffffff7ffffffff8ffffeg120/dfffdffffdg22/77",
  "ffffffffdfffdg10/dffdg21/dfffffffdffdg14/dfffdg10/dfffffddfffff5g17/dfffff7fffffdfdfff",
  "ffffffdg10/7g40/dfffff9dff9fdg29/bg12/dg20/9fdfffffbfffffffffeffffefffffffff6g11/7ffbf",
  "f7ffffffffbg28/eg28/bg16/5bfffffffff9ddfffdd9g17/afffafaeffdfffff3g29/ddaeffbfffffffff",
  "cfdffeffdg11/ddg20/eg19/dffffffdfeffffffdg11/efffffffdg117/8fff5fffff7g11/dfffffdg13/a",
  "fffafffffffefffeeg36/dfffdf"]

/-- Packed bitset 49 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask49 : Nat := sunMask% [
  "g225/7g23/7fffff7g56/dffdffdg19/77g40/efffffbfffffbg17/77g16/bg59/eg11/6g17/7g30/eg11/",
  "effffddffff55g52/7g11/cg15/dfeeg22/7dffff7g17/eg11/2g30/dg233/eg11/eg142/eg41/eg15/dfd",
  "g21/dg17/dg47/cfcg245/5g11/7g35/6g15/df77ffffffffdfcg15/dfdfffffdg11/dfff9g92/7fffffdg",
  "11/dg82/5g11/7g12/5ffbfbg24/dg20/dg31/46g16/9dfffff7fffff7g22/ddg22/bg11/dg15/bff6g23/",
  "5ffbff7g44/bg44/dfffffdffbff7g53/7ffffffffcffdg230/dff7g11/dg106/7ffffffdff9g31/bg33/d",
  "fffffffbfffffffffeff6g23/7ffbff7ffffffffbg38/7g46/9fffffdg23/afffffdg41/bg17/dg11/ddg4",
  "0/dg15/dg137/cg41/bg11/eg41/dfffff"]

/-- Packed bitset 50 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask50 : Nat := sunMask% [
  "g222/7ffff7fffffffff55fffffdffff77f7ff7g31/7g24/dfffdfdg129/3fffffbfffffbg47/eg19/bfff",
  "bg17/dg10/7fffffddffff5g18/dg11/eg34/deg13/5g26/5ff3g62/dg18/b7ffffbg71/bg11/ag13/3g29",
  "/3g11/3g35/bg33/7fffff7ffff67g53/eg23/eg72/eg48/efff56fffffffff77fffffff7ff77g17/dg43/",
  "efffdfffffdg233/77ffff7g11/7g41/efffffffdg11/dfffag13/9fff9g17/dfbfff9g29/bg31/9fff9g2",
  "8/d9g10/ddg17/bg11/ag23/9g49/dff5ffbg26/dg71/dfffff7fffff7g23/dfffffff7g42/dffff6g18/d",
  "ff5fffff7g31/7g12/dg39/7fffff7fffffff3ff7bg17/bg35/3fffffff8fffbg121/bfffbg11/bg25/bff",
  "fbg18/7g12/bfffbfffffffbfffbg13/5fffdg10/ddg11/5f7g15/dg23/dg53/7ffffddf9g45/dg19/9fff",
  "dg13/6fff76g18/7ff7ff7ff7ffffffff7g57/bg16/db7fffffffffd9ffffd9g64/dfeffffbg28/dg56/dg",
  "11/eg125/cfff5g11/9fffffdfffffdg13/bfffbfffffffefffaeg36/dfff9f"]

/-- Packed bitset 51 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask51 : Nat := sunMask% [
  "g14/dffbffeeefffffbbffffff9fecbfffffff9fffffefeffeffffeedfdfbfffffbfcfceaag40/bfffbfbf",
  "dfff9fdfffffffffbfffffffdfffffffbg19/9fdfff9fffffffff9f9fdfffbfffffbg133/cffeff9fdefff",
  "fffffcffeff8fffffefefffefdg18/eg10/9g31/bbffffbbfffebffffeffffeeag11/afffeffeg10/bffff",
  "fffffeeeeg14/efabg27/eefffffdg10/ecfffcefeffffcfffffffffdfeeg10/dfffdefeffffffffdfdfff",
  "ffceg26/beaffffc9fffdcffefeeffffffffafffefafefafffffffff9fbffffdffcfcf9g11/9fffef8fffd",
  "f9g15/bfbbffffag17/eg11/afffbffeg22/eeg16/efffbg17/dfffffefffdffdffdffefffffdffdfdfffd",
  "g13/dg12/dfffffeg20/dfdg27/cffedbg12/dfffffefffdg22/ddbeffefbg12/efffffdg19/ddfffffefb",
  "fffdfbffffffffedffffeffeg17/eg14/dffbg14/edffffdg30/effdfdeffcfefcfefffffcfffeg25/efdf",
  "dg11/dfcfefdg247/bfffbbbffeffbfbfbffffefeffffffbfaffeffffffffbfbg12/bg16/bg21/9dfbffaf",
  "affffdbfffddffffaf8fffcdffffffafffefaeffffffff9fbbffffffffcf8effffffffbddfffeffaffff9b",
  "g130/bfbg11/bfbfbg13/bfffbg17/bg55/bfffbfbfffffbfffffefefffbfffbfbfffffeg17/efefbfffff",
  "ffffbfbfffbffbg30/effeff9ffdfffffcafffffff8fffafffffbfffffffdg27/bfffffffdfffbg16/dfff",
  "ffeffcffcffbg11/cffffeg15/dfefffffffffdfbcffffbg12/cffdfag129/dffffefefcffcdfffffffefe",
  "dcfdfffffffffdfffffffeffddedg31/edfeffffdg129/bfbfffffffffddffffffbg15/bfbfffdfdfdffff",
  "fffffdfffdfbfffffffff9dbfdfff9fffbfbg22/ebfffffffbfffffbffebfffffffafffbg41/bfffffbfff",
  "ffbg16/dg11/dffffddg10/cdg10/effeg20/dffeffffffffdfffffedg28/efeg13/efffefefeg19/eg13/",
  "efefeg13/efeg225/"]

/-- Packed bitset 52 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask52 : Nat := sunMask% [
  "g351/eff9g11/dfffff9g11/eg20/eg42/bg23/bg11/eg27/eeeg17/bg28/eg18/dg11/dfffffffffdfeg1",
  "6/eg18/eg34/efffffdg20/bfefafffffffffbfffffffffefffbg17/afffff9g15/bfbbg34/eg29/eeg16/",
  "efffbg23/eg60/eg53/efbg53/bg39/dfffffeg17/dg59/dg38/dfffffdfffdfffffffcg29/eg17/cfffdg",
  "345/dfffffeg19/bfffdfffffffafffeg49/dg145/bfbg121/bg27/efbg15/bffbg33/effdffdfffffdfff",
  "fffffcfffeg13/dg56/dfffffefffffeffbg11/dg32/dfffffffbg12/cffdfeg129/dg23/ddg11/dg10/df",
  "fdg32/dg136/bg41/dg33/dfffffffbg24/eg14/bg11/ag57/bg16/dg16/ddg10/ddg10/eg42/dg86/eg17",
  "/eg227/"]

/-- Packed bitset 53 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask53 : Nat := sunMask% [
  "g14/dffbg11/bffffffbffdg314/9g17/9g211/dg17/dg65/bg27/bg19/bfffffffffdg43/bg89/bg153/d",
  "fffffffffdg70/dg13/bg53/bg15/dg44/dfffdfffffffdg33/dg13/dg355/bg17/bg29/bg201/bg83/bff",
  "fffbg11/bfffffbg613/bg12/dg22/bfffffdg33/dfffffffbg39/bg11/bg74/dg28/ddg386/"]

/-- Packed bitset 54 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask54 : Nat := sunMask% [
  "g14/dffbg11/bffffffbffdg314/9g11/dfffff9g43/bg167/dg83/bg11/ddg14/bfffffbg13/9g35/dfdg",
  "18/bg86/bg140/bg53/bg39/dfffffffbfffffbfffffffffdg43/bg15/dg38/dfffffffffdfffffffdg423",
  "/dg30/bg29/bffffdg163/bg89/bg11/bfffffbg101/dg17/dg71/bg32/dg11/dfbfffffbg15/dfbg350/b",
  "g71/bdg10/bg33/bfffffbg11/bg74/dg16/ddg10/ddg46/dg339/"]

/-- Packed bitset 55 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask55 : Nat := sunMask% [
  "g14/dffbfffefffffffbffffffbffdffffffff9fffffeg10/eg12/dffeg50/dfffffdg17/dg29/dg17/dg1",
  "43/cfffff9fdeffffffffcffeff8g11/efdg18/eg155/eg22/cffeg14/dffeg15/efeg17/eg33/eg20/aff",
  "fffefeg11/bfffffffffcg43/bfbbffffag29/eg29/eeg16/efffbg138/edg13/dfffffefffdg25/effeg1",
  "4/efffffdg20/dg11/dfbfffffffffdfffffffeg17/eg17/bg15/dffffdg36/effdfffdfefffffcg29/eff",
  "fdg13/cfffdg351/affffffdfffffdg22/eg11/bg299/efffffffbg29/bg49/efffffdg17/efffeg13/dg3",
  "5/dg20/dg14/bg44/dfffffffbg17/bg134/efeg78/eg134/bfbg10/dffffffbg15/bfbfffdfdg11/dg19/",
  "dfffdfffbfbg22/ebg13/bg11/afffbg47/bfffffbg16/dg11/dg16/cg11/eg42/dg30/eg55/efffeg13/e",
  "g227/"]

/-- Packed bitset 56 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask56 : Nat := sunMask% [
  "ffffffffdffbffdffbfffffffffefbffffffbg19/effeefeffedfcffffffeffefeefa9fdg138/7fffff5ff",
  "fff7g11/7fffff5ffdff5g35/7g11/7ffdff7ffdg14/7ffff77g11/effff77g11/7g10/ag11/bg12/effff",
  "77ffffbg11/bg59/eg11/6ffffffeffffeeffff7g11/7g18/7g11/6g10/55g28/cdg16/6effff5g11/65g1",
  "4/dfdffbfffffffffefbfffefbffddffff7g17/eg11/0ffbffffffeffffbbg11/8f7dfbff1g14/bfffffbg",
  "20/7g20/eg23/effbg14/bffbg132/efffffefbg45/efafffffbg39/dfffffeg17/dg16/eg41/edg14/dfd",
  "g21/dg17/cg47/cfefffffdg233/17g13/bff77ffffbg17/afffffcfffff6ffffffeffff77ffff17ffff9f",
  "fbff6ffag12/dfdfffffdfffffefffffffffdg25/effeg11/bfffffeg17/bffeffadg20/7fffff7g11/dff",
  "fffdfffff5g35/7g11/7g22/7ffffffffbff7ffffffffbff77ffbfbg38/bff37fbg14/bffbg39/7ffbff7f",
  "fff77ffbg11/efeg15/ef6fffbfbfffffbfffbfbg15/bff7g17/effbff5ff9ff5fffffdff8g35/9ff7ffff",
  "f7g29/7fffff6fffffeffbff7ffffffffdg17/effdfefffffffffcfefff7fafff7fffffffb8ff5feg350/7",
  "g11/dg23/bfffffffffdffffffffdffff37g10/9fff9f7fffffbg12/7fbfffffbfff6ffffffffbff7ffbff",
  "7fffff7ffag10/eg11/bfffffafffffffff7fffffffbfffffebg22/bg14/dg23/affffffffeff3ffbfffff",
  "fffag11/dffbfffffaffbfffffffffdfdfffffdg21/dfffffdg25/dffffffffeeffffedfdfffffffffcfff",
  "feffdg117/9g41/ag11/effffeg17/ag18/9fffff"]

/-- Packed bitset 57 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask57 : Nat := sunMask% [
  "g231/5fffff7g11/7fffff7fffff5g47/7fffff7ffdg19/77g11/eg17/7g10/ag11/bg17/77g16/bg59/eg",
  "11/6ffffffeg10/7g42/6g10/55g28/eg23/7g27/dfdg18/effffddffff7g17/eg11/4g30/dffff9g41/7g",
  "20/eg177/efffffeg47/efeg51/eg34/eg390/7g16/77ffffbg17/ag11/6g17/37g13/eg12/dfdfffffdg1",
  "5/dg71/dg20/7fffff7g11/dg11/dg47/7g34/7g11/77ffbfbg102/7ffbffffffff7g14/efeg23/bg48/ef",
  "fbff5ffbff7fffffdg38/bff7fffff7g35/efffffeffbg11/dg22/efffffffffefeg18/effdfeg434/bg36",
  "/7ffbff7fffff7ffbg10/eg17/efffffffff7g14/bg61/affffffffeg38/bg17/dg53/dffffffffeffffff",
  "dg16/effdg117/9g41/ag11/effffeg36/9fffff"]

/-- Packed bitset 58 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask58 : Nat := sunMask% [
  "ffffffffdffbffdffbg11/bffffffbg379/bg222/dg40/ddg34/dg35/dg14/bfffffbg227/bg47/bfffffb",
  "g39/dg23/dg59/dg14/dg23/dg17/dg289/bg14/bffffffffbg17/bfffffdg29/dffffffffbg14/dfffffd",
  "g56/bg29/bg258/bg11/bg89/bffdfffffdffffffff9g89/bg11/dg20/dg11/dfffffffbg12/dffdg398/d",
  "g37/bg143/dg59/dg339/"]

/-- Packed bitset 59 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask59 : Nat := sunMask% [
  "ffffffffdffbffdffbfffffffffefbg35/effeffffffeg262/77g11/effff77g11/7g10/eg47/bg59/eg11",
  "/6ffffffeg53/7g10/55g28/eg51/dfdg18/eg10/7g17/eg11/4g27/bffdffffdg14/bfffffbg20/7g204/",
  "efbg45/efag45/dfffffeg34/eg389/3g17/7fffffbg17/ag11/6g23/bffbfffffag14/dfffffdg44/eg11",
  "/bfffffeg17/bfffffag21/7fffff7g11/dg11/dg94/7fffbfbg102/7ffbffffffff7ffbg47/bg38/effbf",
  "f5fffff7g53/7g35/efffffeffbg11/dg17/effdfefffffffffcfeg17/baffdfeg396/dg37/bg24/7g17/7",
  "fffff7g13/eg17/eg23/eg62/affffffffeg29/bfffffbg12/dg94/eg120/9g41/ag11/effffeg36/9ffff",
  "f"]

/-- Packed bitset 60 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask60 : Nat := sunMask% [
  "g333/7ffff77g11/effff77g11/7g10/eg47/bg59/eg11/6ffffffeg22/7g18/7g11/6g10/7g29/ddg34/6",
  "5g14/dg20/efffffdg22/eg11/2g50/bfffffbg20/7g20/eg183/efbg45/efag51/eg34/eg41/eg15/dg23",
  "/dg17/cg47/cg241/37g13/bff77ffffbg17/ag11/6ffffffeg25/bg12/dfdfffffdg15/dg71/dg20/7fff",
  "ff7g11/dfffffdfffff5g70/7g23/77ffbfbg102/7ffbffffffff7ffbg11/eg35/bfbg15/bff7g17/effbf",
  "f5fffffdfffffdg77/7fffffefffffeffbff7ffffffffdg17/effffefffffffffcfeg18/8ff5feg426/9ff",
  "fffffbg12/7fbfffffbfff6ffffffffbfffffbffffffff7ffbg10/eg11/bfffffag62/dg23/ag11/3g32/a",
  "ffbg80/eg18/effffeg222/"]

/-- Packed bitset 61 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask61 : Nat := sunMask% [
  "g112/9fffffff7fff3fffff1fdfff9fdf7fff7fffff5f7fffffffff7f7fffffffffdfffffffff9fdfff9g1",
  "3/dfffbf7f7g117/9fffff7f77ffffffff9fbfff1f76ff5fffff0fa6ff8fffff7f7fffcfbfff3f37ffffef",
  "ff6ffeg20/7f3fffffffbfffffff3ff73bffafaabfbfbfffffff3f3fffffffff2ff7ff2f2fffffffff3f26",
  "ffffaeaf6f662ag12/bfffbbg10/cefffff6fffffffff4c6fffddfff7ffffffdffffeffeffffdg10/deeff",
  "f5f7ffefffff6ed6g15/ceeff7fd7ffffff1f6g15/bfffffff7cff3g17/2f2fffcfbdff1f2effff3dff4f6",
  "g18/eg12/be3fff323f3f33ffff2fffffffbfffffff7fffbfbfffffffef3f3f7g23/eeg14/bfab7fbff3ff",
  "ffff3f6fff7f37ffffafffbfbfffbff6ff3f3fff3fbfff3ff7ff7fffffffbg11/3eff7ff6g14/bfbeff7f3",
  "fffffffdf4f6f727f3777ffa442dfbfdbg12/cf3ff24fffdfffag12/cfbff2ccf4f6f62g12/efbeef5f3ff",
  "7ffffffffeffefffdg11/dfbfffffffffdfffffffaffffffffeffffffffag17/ag15/cfag11/eef6f76fff",
  "fffffeeeeffffff7f76ffffffff6f77f6efffdfeg19/6eff6f7646g12/efffcf7f7ff7g114/5ffff77ff77",
  "7ffffff9ffffbg12/9feffa9fff8f3fef2fffff8f5feef7ffeeaf5fe68g13/9ffe8a5fff9ffffffe3f6f3f",
  "7ff773fff6669fbfbf3f7eff9fbfff1f26f3ffffff3f2f7fdfbfffff26fffffeaf5f7733g12/9fffbg11/8",
  "f9f7fbfffffffffed8f9ffddf1ff5ff7f7fffffe5ff3ff7af3fffefffffaf7f65ffff6dffdfff8g13/9fff",
  "9fdfff9fffff8eff6ff2ff7f7fffee02fffffffffeg10/6effffffcfffefafffffaaff6effffee8fff6e4a",
  "g17/affffd3ffffff5f7fff3f3fffffbfffffffffdf75ff9fbdff5f3fff5ff7ffffffffdffdg10/7dff5f7",
  "g21/5g13/7ffbg14/bdfffff6g10/66f7ffffffffaffffffdfffff7f3fffdg22/bffbg12/dffff6g10/77d",
  "ffdffdff5fffffdffcffcf6cfffeg13/dffff7fffffffff7g20/dfffffffffdfffffff3f3577fff45fffff",
  "ff1f76ff1fffff0f34f2ffffbf7fff7fffbfbbffffffff3effcffffag12/8fbf9afffff3g112/aeffffff3",
  "f37bfffefag13/3f3fffffbfff2ff7af2fafafefbffe3ff6f7g24/bffebeg12/4ffff6fffffffff556dffd",
  "dfff75ff7f7dff4fe5f6fff7df6f7f7fcffdde5fe5ffff6fdf5f7ff7g12/cfffdfdfffd7ffff9g15/bf379",
  "fbd9f9ffdg24/3fdfbddf3ff7f7ff7fdf7f773g13/9fff9fffbfb7ffffff6fff7e3ff7fbfff6baffffff3f",
  "f7ff3ffffffff7fb2fffffafff7fffffff3ff6fbfffeg23/ebe7fffbfffffffff7f3ffff533ffffffffbd9",
  "bfffffffffdffff2ffaffffbfff2f3fffbf9bffbdfbg10/9g16/dbaffbffbffffef6f7ff77f77f7fffe6ff",
  "fffff7f76ffffffff6f7ef7ffffff6fff6fffffffff77ffffffff6f7ee7g12/effeg224/"]

/-- Packed bitset 62 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask62 : Nat := sunMask% [
  "g339/7g53/7g42/bfffffff3fff3fffffbfffffbfffffff3g11/bfffff2g21/ag19/bfffbg11/eg16/7fff",
  "ffddg10/dg23/deffff7f7g27/deg13/1g29/3g17/6g14/eg43/ebfff3bbfffbbg36/3fff7g41/affffffb",
  "g12/7ff7g20/3g11/3ff7ff7g63/7ffff77ffff65fffffdbg46/cg23/eg72/eg47/eefff7efffffffffeg7",
  "4/eg125/7g22/bg18/bfffffffff7fffffbffffff7ffffbg36/effffff7ff773fff6g14/dg21/7g10/6fff",
  "fffag19/dfffbg11/bf9fffbg11/9fffffdfbg23/bfffffffffbg31/9fff9g11/8ffffffbffff7fffffdg3",
  "5/afffffabg10/8g37/5g23/dfffffdg11/5ff7ffffffffdffdg71/dg35/dfffff7f7g47/eg10/7fffffff",
  "dffffffffdg31/7g30/dg17/3fff7fffff7fffffff3fffffdg17/7fff7fffffbg31/8fffbg119/aeffffff",
  "3ff7bfffffbg13/3g11/bfffff2fffafeffffefff6f7g24/bfffbg13/6g14/ddg13/7g17/7fff7fffffdff",
  "ff7ffffffdg53/7ffffddf9g27/7fdffddffff7f7ffffdg19/9fffdg13/6fff7efffffbfff6ffffffff3ff",
  "fff3g11/3fffffag14/6fbg34/bg16/7f3g10/bg29/bfffffbbg34/bafffffbffffffefffff7ff7f7g12/7",
  "g23/efffeg10/7g26/eg227/"]

/-- Packed bitset 63 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask63 : Nat := sunMask% [
  "g124/bfffffbfdfffdg37/dfffffffff9fdfff9g13/dfffbg139/dfffff9g11/cffeff8g11/cg17/effeg2",
  "96/afag11/bfffffbfffcfeg39/bfbfbbffffafffffffbg11/bfbfffffffffbg27/eeg16/effffffbg20/e",
  "g12/eg47/eg54/dg13/dfffffefffdg25/efffeeg12/efffefdg20/dg11/dfbfffffffffdfffffffafffff",
  "fffeffffffffag17/ag15/dg28/eeeg10/effffffffefffffefffdg29/dg13/efffcg162/effffefffefef",
  "ffffeg35/eeg36/bffeffffffffbfbefbffffffbfag11/bg14/bg16/bg34/dff9ffdg10/efffbfffffbg23",
  "/dg50/eeg10/eg11/eg12/bfffffabg16/cbg22/dbg44/bg107/eg11/ag44/bg36/dffdfffffdfffffefeg",
  "18/dg35/dg19/bdg14/bg11/8fbffag16/bbffffffffbfffcffffbg12/cfff9afffffbg128/efeg78/eg33",
  "/dfffffdfffffdffefeg83/bfbfffffdfbg27/bfdfffdg11/dfffffbg21/bfbg13/bffffffffebg25/ag51",
  "/bfffffbg45/eg11/eg73/eg31/efffeg19/eg17/eg227/"]

/-- Packed bitset 64 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask64 : Nat := sunMask% [
  "g338/77g16/77g11/7g22/7g12/eg22/bg19/3fffbfbg15/3g29/2fffffffefffefag17/bg28/6fffffddf",
  "ff7g19/dg10/deg15/eeg17/deg39/7dff7g17/3f6g11/affffffdffffeg41/bfbbg20/7g13/efffff7g23",
  "/eeg16/efffbffbg20/eg21/7fffff7g26/efffffeg54/dbg22/dg22/cdffffffbg80/effffffffeg17/eg",
  "54/7f77ffffffff7f77f7eg47/efffcg238/777g12/7f7fffdfbfff5ff7f7ffffffff2f7fffffffff2ffff",
  "ffeg20/dfffbg27/efbfffffff3fffff7f7g13/af3g11/7f6g27/dfffffdfffdg17/7ffffebg35/bfffffe",
  "g10/effffffeg23/dg33/77ffbfbg96/dfffff7g10/77f7ffffffffeffffffdfffffff7g26/bg39/dff5ff",
  "fffdfffffff7g18/dffff7g53/7fffeffffffff3f77ff1fffff5f7ff7ffffff7g20/efffffffbg12/cffff",
  "efffffbg122/77ffffeg15/7f7g15/7g11/7ffff7g63/ddfff7fff7fffff7ff5ffffffdfff7f7fffffdf7f",
  "ffffffffdg51/bff7fffddg29/7fffffdf7ffff7ffffdg19/dfffdfffbg20/bfff6ffffffff3fffff3ffff",
  "ffff7ff2fffffffff7g12/bg34/bg16/5f7fffffffffddg27/6fffffffdg34/dg38/7f77ffffffff7f7ff7",
  "g10/efffffffff7g13/eg13/eg227/"]

/-- Packed bitset 65 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask65 : Nat := sunMask% [
  "g120/7fff3fffff3fdfffdfff7fff7g17/7g11/dfffffffff9fffff9g145/7g13/bg21/cg11/dfbfff7ff7",
  "ffffeffffffeg155/7fffffdffff7ffffffdg23/dfefff5f7ffffffffeffeg15/cfeg30/bg11/7g17/6f2f",
  "ffdfbdffffeeffff3dffffeg39/bfbfbbffffbfffffffbfffffff7g15/3fff7g23/eeg16/affffffbg12/7",
  "g11/bg11/7f7fffffffff3ff7ff7g19/7efffffeg17/eg36/dg53/eeg16/eg189/6eg164/9ffffbg18/9ff",
  "fffffef6fffff8fffeef7ffeeffffee8g13/dffeceffffbg13/7ff773g12/bfffffdg17/3f7f7fffffffff",
  "66fffffeg20/dfffbg29/bffffdff3fffff7f7g15/3fffffffffbf7f77ffff7fffffffbg13/dfffbg21/7f",
  "7g39/efaffffffaff6effffee9fffeefag17/afffffbg14/bg17/7fffdg11/5ff7ffffffffdg13/7dg26/d",
  "g31/bdg28/affffffdfffff7f3g29/bg28/7fdffdffdffffffffdg26/dg35/dg17/7f35ffffff7fffffff3",
  "f7fffdg17/7fff7fffbfbfffffffff3g21/cfff9g127/7f7g21/7g11/7fffff7g11/7ffff7g57/7fffffdf",
  "fff7fff7g14/7ff6f7fffffffff7fe7ffff6g53/bf3fffbddf9g27/3fdfbddf3ff7f7ff7fdfffffbg21/bf",
  "bg13/3ffffffff7g26/2fffffffff7g10/6g36/bg16/777g38/6f7g61/7f77f7g12/7g23/6fffeg37/effe",
  "g224/"]

/-- Packed bitset 66 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask66 : Nat := sunMask% [
  "g11/9f1fff1f5fdf5f1fff5f1fff5f1f1f1f5f5fff9f3f1f1f1f9fffffffff9f9f9f9fdf3f1f1f1f9f1fff",
  "ffff7f5f9f1f1f5ff2242ffffc8ffa341f122f0f53b55f02ffff62262f6f666f122f2f0a248fafec8ffaac",
  "cf02244f22240f13b51f13bf1fffffff02240f46644ffffccf465f4f464f4f57f55f46f44f4f444f4f4cff",
  "deffcfffffffcfccfff6444f46444f66444ff7d55f575f5fffffff46454f12048ffffc8f42f48f464fdfff",
  "ffff46f4cf02048f4f44cf922f8f56f4cf8a8c8ff315ff0a04df2f049f1f959f13ff9fff159f02248f1355",
  "1fffffbf131fbf131f1f1315ff9bfddf33b73f5f555f173f1f93159fdfdddfffffff1f175f77d55f139f3f",
  "ffffff1f959f93151f020fffffffff131fff531fff131fff12ffff0f0fff6fffff12ffff0f0fff8e8ffff2",
  "0fffffffff66ffff57dfff13ffff1f1fff420fff17ff9fffffbf0e9f9f0fff9f373fff06ff9fffffff4f4f",
  "ff162fbf068f9f8f9f9ff66fdf575fdf6effdf979f9f171f9f5f1f9f971fff2e042ffffdbf26152fffffff",
  "33577f22fc3f22042f6f456fffffffa304affffffff2042ff2f56f2a042f33953f775f7f3f15ff66446ff2",
  "f42ffffcaff335bffaff2fffb57ff2f42ff2f42ffffffff22f2ffaacaffaacefff242ff2f56ffa263fffb5",
  "3ff33f3fff37bff2242f56544ffffccf76766f767f6f5f555ff6f44fd6ff4f5f546f56ffff565fcfdedccf",
  "f6574ffedccffefeef77f77f57df5f5fd5fff6554g109/560f4ffffcff9f14cf9e8fcf17157fffffff3636",
  "6f5f447f162f4f1604ef9f8ffffe8fcf164ecf36044f17955f171fffffffff16244ffa262ffffffffb744f",
  "faaf4ffb3f5ffbf51ffa240fff644ffb2f2fff6ccfffecafff359fffffcffa340ffbb51fff7f5fff3d9ffa",
  "240ff2240ffffc8fff750ffaffaff33d7ff2f40ff2640fff64cffaafaff2268ffefccff22c8ff224cff224",
  "0ff3b51fff3f1ffff59fffac8f26262ffffeaf76766faeafaf77377faefeaf26262feff6ff362f3f6766ef",
  "fffffff627ffffffff66262f37f73f373f3f3f37bfaf272f333f3ffffd9f131dff9b9f9f1f1ddf33ff3f1f",
  "1f1f5f5d5f933f1f131d9f9b9d9ff31d1fffffff331d3fffffff9b9f9f1ffd9ff31d1f37262ffffd9f161c",
  "0fffffff57155f1ef40f17042f5f444fffffff96448f9f8f8ff6444f16044f36050f17df3f171f9f1f159f",
  "16140f830f8ffffc8f131e8f030f8f1b1dff43fc8f8b8e8f4fcccf132f8ff38ccf8f9d8ff30cff430ccf23",
  "0c8f13dd9fffffff1ffd9f1f2c9g10/d9f22362f020f0f13177ff6f44f02ff2f6f666f162f0f0204ff8a8c",
  "8ff2040fffffff2204ff3f951f57ff5f5f55df02040f12448ffffccf02548f024f8f135fdf02f48f4264cf",
  "4fc5cf126f8f1b559f8accafffffff02f4cfffffff13d5df537f9f1ff59f1264df42056fffffcf531f5f56",
  "ff4fffffff4af55fffffffcfcfcf56ef4f4205cfcaadfff3f5ff47f5df6f255f5f955fdb9fdfffffff4f05",
  "4f02060ffffe8f13171ff60f4f13175fffffff02064fff474f9abf8fffffff9a8e8ff2060f02464f620e0f",
  "db9f9f333f3f5fd7df02260f82f48fffffffa2f66f82ff0fffffff86f40f9ff55fdff55f92ff0f8af48g10",
  "/51f82f45fe3f40f93f51f93ffff9ffd9fffffff66f47ffffddf46f45f46ff5f57f5ff4ef4df46f4dfcff4",
  "7f57ffff56f5fffffffff6f4ff46f4ffffffff57f5df57ffff5ff7dff6f45g109/22f63fffffff22763f22",
  "2f3f33ff7ff2f63fa2f63f6f667f326f3f2226bfaaaebff6263f22af7f3337bf33f73f333f3f3ff7bf222f",
  "3f2204fffffc8f221f6f220f0f7715ff22f4ff22040f6f4f4f322f0f2a04affecccff2048ff2244f22042f",
  "33973fbb9f9fff159f220cfff3351ffffcfff3151ff30ffff3155ffff40fffffffff444ffbaf8ff30c8ffb",
  "8c9ffffffff3454ffb8c8fff951ff31f1fff159ffb040f0ff42fffffbf0fff0f0fff0f1ff55f4ff44f0fff",
  "8f5ff5ff7fff2ffff4cfcffccfffffff0ff44ffff40f5ff51f5fffff1ff59g114/"]

/-- Packed bitset 67 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask67 : Nat := sunMask% [
  "g11/9f1fff1f5f5f5f1fff5f1fff1f1f1f1f5f5fff1f3f1f1f1f9fffffffff1f1f9f9fdf3f1f1f1f9f1fff",
  "ffff1f1f9f1f1f1ff2240ffffc8ff2341f122f0f13355f02ffff22262f6f666f122f0f02248f8fac8ffaac",
  "8f02244f22240f13b51f133f1fffffff02240f46444ffffccf465f4f464f4f57f55f46f44f4f444f4f44ff",
  "deffcfffffffcfccfff6444f46444f66444ff7d55f575f5fffffff46454f02048ffffc8f02f48f464fdfff",
  "ffff46f4cf02048f4f44cf122f8f56f4cf8a8c8ff315ff0204df2f049f1f959f13ff9fff159f02048f1315",
  "1fffffbf131f1f131f1f1315ff9bfd9f33373f5f555f133f1f13159fdfdddfffffff1f155f77555f139f1f",
  "ffffff1f159f13151f020fffffffff031fff131fff131fff12ffff0f0fff4fffff12ffff0f0fff8a8ffff2",
  "0fffffffff66ffff57dfff13ffff1f1fff020fff17ff9fffff9f061f9f0fff9f373fff06ff9fffffff4f4f",
  "df162f9f060f9f8f9f9ff64fdf171fdf66ffdf179f9f171f9f1f1f9f171fff22042ffffdbf22152fffffff",
  "33157f22f43f22042f6f456fffffff2304affffffff2042ff2f56f22042f33953f775f7f3f15ff66446ff2",
  "f42ffffcaff3353ff2ff2fff357ff2f42ff2f42ffffffff22f2ffaacaffaacafff242ff2f56ff2243fffb5",
  "3ff33f3fff35bff2242f56544ffffccf76766f767f6f5f555ff6f44f56ff4f5f544f567fff565fcfdedccf",
  "f6554ffedccffefeef77f77f575f5f5f55fff6554g109/160f4ffffcff1f144f9e8fcf17155fffffff3636",
  "6f5f445f162f4f1604cf9f8ffffe8fcf16044f36044f17955f171fffffffff16044ffa262ffffffffb340f",
  "fa2f0ffb3f5ffbf51ffa240fff644ffb2f0fff64cfffac8fff351fffffcffa340ffbb51fff7f5fff359ffa",
  "240ff2240ffffc8fff350ffaff8ff3355ff2f40ff2240fff644ffaaf8ff2248ffefccff2240ff2244ff224",
  "0ff3b51fff3f1ffff59fffac8f26262ffffeaf66766faeafaf37377faefeaf26262f6ff6ff362f3f6766ef",
  "fffffff627ffffffff26262f37f73f373f3f3f37bf2f272f333f3ffffd9f131dff9b9f9f1f1d5f33ff3f1f",
  "1f1f5f5d5f133f1f131d9f9b9d9ff31d1fffffff331d1fffffff9b9f9f1ffd9ff31d1f37262ffffd9f1614",
  "0fffffff17155f16f40f17040f5f444fffffff16048f9f8f8ff6444f16044f36050f179f1f171f1f1f159f",
  "16140f030f8ffffc8f131c8f030f8f131dff03fc8f8b8c8f4f4ccf132f8ff30c8f8f9d8ff30cff030ccf23",
  "0c8f139d9fffffff1ffd9f1f0c9g10/d9f22362f020f0f13155ff6f44f02ff0f6f666f122f0f0204ff8a8c",
  "8ff2040fffffff2204ff1f951f57ff5f5f55df02040f02448ffffc8f02548f024f8f135fdf02f48f02448f",
  "4f45cf126f8f13559f8acc8fffffff02f4cfffffff13d59f135f9f1ff59f12449f42054fffffcf531f5f52",
  "ff4fffffff42f55fffffffcfcfcf566f4f4205cfca8dfff3f5ff47f55f6f055f5f955fdb9fdfffffff4f05",
  "4f02060ffffe8f13171ff20f0f13175fffffff02060fff474f9abf8fffffff9a8e8ff2060f02064f22060f",
  "9b9f9f333f3f5f57df02060f82f40fffffffa2f62f82ff0fffffff82f40f9ff51fdff55f92ff0f82f48g10",
  "/51f82f45fa3f40f93f51f93ffff9ffd9fffffff46f45ffffddf46f45f46ff5f57f5ff46f45f46f45f4ff4",
  "5f57ffff56f5fffffffff6f4ff46f4ffffffff57f55f57ff5f5ff5dff6f45g109/22f63fffffff22363f22",
  "2f3f33ff7ff2f63f22f63f6f667f322f3f2226bfaaaebff2263f222f7f33373f33f73f333f3f3ff7bf222f",
  "3f2204fffffc8f221f0f220f0f3315ff22f4ff22040f6f4f4f322f0f22048ffecccff2040ff2044f22040f",
  "33951fbb9f9fff159f2204fff3151ffffcfff3151ff30ffff3155ffff40fffffffff444ffbaf8ff3048ffb",
  "8c9ffffffff3054ffb8c8fff951ff31f1fff159ff3040f0ff40fffffbf0fff0f0fff0f1ff55f4ff44f0fff",
  "0f5ff5ff3fff2ffff48fcffccfffffff0ff44ffff40f1ff51f5fffff1ff59g114/"]

/-- Packed bitset 68 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask68 : Nat := sunMask% [
  "g231/dfdfffffff5fff5feeff6f5f5fdfff4g15/cffffffe6f6f6f4g17/7fffffffffdfffdf16c69g11/df",
  "577g23/47cf937f9g14/357ff2f46g15/bff9ffffffffbfebf77f7fffffffffbffbf77ffff33f7ffffffff",
  "33f73fffffff77ff7g22/7g20/bfffffbbffbf5e4g10/b9fff5f5fff331fff13ffff1f0fffffffff9bg10/",
  "dfdffff24g21/9fffff9fdfffff8g28/77g17/6g17/dfffff6fffffdg16/75fffffdfffffdffffeff7ffff",
  "fffffdg10/7577fffff7ff64e7fff476g20/64e6g27/dfffffceeff6ffbffffffffbbfbfffffffffbfffff",
  "ffbff6g11/33g10/bbfefffeg22/37fffffbffffbafeff757dg14/77fffffdfdffff66ff7ff7ffff66g27/",
  "deg15/7df5fffdfffffdfcg125/dfffffff37f77fffffff76367fff7f7f7f7f7g14/effcfff6eg14/b77ff",
  "fffffffbfaecg45/eg18/eg40/effff6g23/7fffff2ffcff2ff9fffffcffbffbg11/cffeg26/9g13/27263",
  "g25/affebff7667ffff6ff373f3g14/767g21/77fffffffbfafafaf373g15/dfdfff5fffff33ffff5f5fff",
  "ffffff937fffffffffdbffffff7g21/bbg124/9fbf9fffffffffbfbfdfffffffbfffffff8f9fff9fffffff",
  "9fff9fffffffdfff9fffefffeg23/9fffbf9fff9g14/bbg11/377ffef75f1aff7fffe67f577fdg14/676g2",
  "0/d7ff5fffffff8beedf16479g13/575fff9bdfff8afe9fdaefdfffd7cf5f7f9fffffffcbdeffffffff2ff",
  "6g14/dbff9fffffff9bffdff607fffffffffb9ffff7g11/af7g10/cffff7g11/bbg12/7g15/bdg11/9g16/",
  "b9fbg19/1f177ffff77f9fbfffffffffdfdffff3573f3ff7g20/dfdfff9bbfbf96f69g13/d7g11/7f73g13",
  "/93g19/75ffff7g14/93g16/66f67g13/57g10/4ef6fff6f6fffffeff77g19/effeffeg15/7ffffdfffdg1",
  "15/37ffbffffffffbffbf7fffff33ff7fffffbfbbffbfffff7fbfff3fffffffffbfbff7ffbf3g18/3g16/a",
  "ebefffffffffbbg11/bfffaafeffbafebg22/efffafeffffbg15/bbffffffbfbfebbeg15/b9f9ffffffff3",
  "17dffff6cfffffffff46cffbbf9fffffffffbeg10/5g23/dfdffbae8f8fff3g11/9fffffffbfff7fcfff4f",
  "9fff9g11/bfffffffcffecg10/eg20/9fff9g114/"]

/-- Packed bitset 69 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask69 : Nat := sunMask% [
  "g241/5g11/5g23/dg47/36g16/5g29/d7g41/bg35/7g29/7g46/bffffffbffff5g17/5fffff3ffffff3fff",
  "f9g53/9fffff9g120/eg35/eg71/eg11/bg35/7g53/bfffff7g17/7g232/7g53/bg156/7fffffbg71/7g28",
  "/bg17/37g59/7g22/7g11/5g11/97g10/dbg154/9g17/dg29/dg11/dg83/1g11/57g58/77g22/bffffffbf",
  "ffffbg10/7g12/bg29/bg17/eg17/7g11/bg17/7g11/bg29/bg29/bg22/1g23/dg42/bffffb6g17/7g11/7",
  "g17/7g41/bg16/77g16/77g10/7g17/77g166/37g22/3bg10/bbg10/bg72/bg16/bbg58/bbg11/bg29/bg7",
  "7/bg28/bfffffdfffff9g23/cg35/9g118/"]

/-- Packed bitset 70 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask70 : Nat := sunMask% [
  "g231/dg13/5fffff7fffffffffcg29/4g17/7g13/dfbfef9g15/7g23/effffb7f9g14/bffffbf4g19/9fff",
  "fffffbffbg111/eg22/7g12/eg28/eg65/77g17/eg17/dg11/dg16/77fffffdg46/eg29/efeg42/bffffff",
  "ffbbfbg17/bff6g12/7g10/bbfeg26/77fffffbffffbffeg21/7fffffffdfffff6g10/eg48/5g11/dg134/",
  "7ff7fffffffffbfffffff7fff7f7g14/effcfff6g15/b77fffffffffbfbfdg45/eg88/7ffffffffeff2fff",
  "fffffdffbffbg11/effeg26/9g15/bfbg25/eg69/bfefbfafff7g15/dfdg28/77g165/bfbf9fffffffffbg",
  "11/bfffffffcg13/9fffdg43/bfffbfdg18/bg23/afffffffeffd7g17/efeg21/7g10/8ffeffbfffbg14/7",
  "7ffffbffffbfffbg26/bg10/bg21/bfffffffbbffffffag10/b9ffff7g29/7g11/bbg29/dg11/9g16/b9g2",
  "3/bfffffffff9fbg11/dffffbg30/dfff9fbfffbffeg15/7g28/b3g40/b7g16/effeg14/d7g10/dffffff6",
  "g11/7g19/eg30/dg115/bfffbffffffffbffbg17/bffbffffffff7fffff3g11/bfffffbfbg18/7g16/afbe",
  "fffffffffbbg11/bfffeg36/bfeffffbg15/bfffffffbfffeg18/b9fbffffffff3ffdfffffcfffffffffce",
  "cffbbf9fffffffffbg11/5g23/dffffbbecf8fff3g11/bg11/7fcfffcg17/bfffffffeffeeg31/bfffbg11",
  "4/"]

/-- Packed bitset 71 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask71 : Nat := sunMask% [
  "g233/dg11/5g11/dg29/eg31/dfffdf3g17/5g30/3g53/bffff7ff7g12/bf77g17/3ff3ffffffff7ff7g22",
  "/7g20/bfffffbfffbf5g17/5g11/5g59/dg129/7g23/7ffffffff6ff7g29/eg35/efffffbffffffffbffbg",
  "17/bff7g11/3g14/eg38/bffeffff7dg23/dg65/dg11/cg136/77g11/7g11/7g17/eg19/bg11/bfffcg64/",
  "eg78/dffbff9ffffffffbffbg11/cg29/9g13/eff63g29/bff7ff7fffffff77ff7g47/bfefffbg19/dg29/",
  "b3g11/bg154/9fff9g11/bg31/dfff9g11/dg37/9fff9g29/7fffffdfffff7fffffff57ffdg41/5fffffff",
  "8fffdfdfffdg25/dfffdfffffdg34/7g14/dfffdfffffffdfffdg14/bfffff7g29/7g11/bg13/7g45/bffb",
  "g23/7fffffff9g21/bg31/9fffbfbff6g15/7g28/b3g25/7g14/bg17/6ff67g13/77g10/7g17/77g50/dg1",
  "15/3fffbg13/7g15/bffbffbg11/3g17/bg50/bg76/bg11/eg18/bff9ffffffffbf7dg20/bff9g47/dffbf",
  "effafff3g11/bg13/dfffdfffff9g11/bfffffffeffecg31/bfff9g114/"]

/-- Packed bitset 72 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask72 : Nat := sunMask% [
  "g261/eg29/6g17/7g15/beeg17/7g23/effffb7g23/4g28/bfffff7g17/7g29/7g46/bfffffbbg137/77g1",
  "7/eg17/dg11/dg16/77fffffdg10/eg35/eg71/eg11/bbg22/eg11/33g41/7g11/ag257/3g11/7g23/6g15",
  "/b77fffffffffbfag47/eg59/eg28/7g11/bg11/bg58/bfbg27/bg17/bg53/afafffff3g15/dfdg17/7g10",
  "/3g11/bg28/bg125/bfbg11/bg11/bg21/9g72/bg23/bg10/d7g41/7g10/abg113/62g10/b9ffff7g29/7g",
  "11/bbg29/dg11/bg16/bg24/7fffffffff9g13/dg35/dfffbfffffd6g16/d7g29/3g40/dg17/e6g16/d7g1",
  "0/dg18/7g41/7g124/b7g35/bg83/bbg11/bg47/bg15/bg31/9g29/cfffffbg11/bg35/dfffffffffag29/",
  "dg29/eg35/bg118/"]

/-- Packed bitset 73 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask73 : Nat := sunMask% [
  "g13/bfff9fffffdfffffdfbfffffffdfdfffdfffbg21/9fffffffbfff9fff9f9g11/dfbfffdg16/ddf9aef",
  "dfffbdff9ffffffeefefefeeg17/eefffffdfbfbfdfaeaccg38/effdffeefcffffddfffffcffffddfffeef",
  "ffeg26/dffeeeeg21/edcg14/aff9feeefffffffffcfffeffedfcfcfefcffabg16/bffffff9fdfafaf9fff",
  "ff9fffffffffbf9fffef8g121/bbfffffbffffffbfffbfffffffefffffffffbeffffbfbfffffbffffbg11/",
  "eg16/bfbg21/aeg16/8g11/efefff9ebfffaeffffefbg16/effffff9g33/aefdbg13/efffbg19/bg12/bfd",
  "bfffffffeefdg14/bfffffeg21/bffeffag11/affeffeg14/eaeffffbeefffffbffffffffebeffffbfbg16",
  "/eag23/efffdddfffffcfffffcfffdeg35/eeg15/dfffffffeg121/dffddfdfdfdg19/dfceffdefffffefe",
  "g16/dfdffffdg24/dg14/bfdfffbeffffbbg10/efdg16/eefffffeg16/bdg16/bffffbeg124/effffafefa",
  "fffffffafffeg13/bebfffeg23/efbfbfffffbg13/afefbg13/dfffffdfdfdg17/dfdfffdg23/dg158/bff",
  "dfffcf8ffb9dffffffcfffcfcfffeecffbbffffbag17/9ddfffae8ffbdfbg10/d9fffecg14/aag11/bg11/",
  "eg10/dfffffaffefffbfefffbfdffffffffaffdg20/abfcg14/aaffbfebefaffbffffffffbfffefeg13/bf",
  "ffffebfebfffffffbg27/bffbeeg14/dfffdfdg11/dfffdfffffffdfffffdfffffefefffeg17/efefdfffd",
  "fdg15/ddg24/dg15/dfdfffdfdffbbg11/bfbfffffbfbfffffffbfdffb9fdfffffffffdfdfbfff9g13/eef",
  "ffffaffcfffffff8fffcg11/df9bg22/bg15/dfffffffbfffdg25/deffdfffffffcfffdffeffdfffffffdg",
  "39/dg11/dfffffdg235/efffeg15/efeg13/efefffffffeg13/efefeg19/efeg16/bg11/bg18/eefffbbff",
  "ffbag23/beffffbg16/beg218/"]

/-- Packed bitset 74 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask74 : Nat := sunMask% [
  "g239/dfffffdfffffeg44/eefeg23/dg14/eg28/dfefcffbg24/dfffefffdg17/9fffffcg147/eg40/eg41",
  "/eg16/9g17/9fffffbfffffeg18/eg41/efdg65/dg48/bg11/bffeg24/bfeg14/eg26/eg27/dddfffffeg4",
  "6/eeg15/dfffffffeg236/bfffffbg11/eg65/bg130/bfffbfffffffag17/bg29/eg23/afffbg19/dfdg21",
  "7/dfffbfffffffcfffefffffeg11/bg43/bg20/eg11/bg11/eg10/dfffffbg12/bg13/dg20/abfeg21/bff",
  "bffbffffffffbg26/bg10/bg30/bg38/dg45/efdg21/ddg40/dg23/bg35/dfffbg18/efffffbg10/afffeg",
  "13/bbg22/bg53/dg11/cffffffeg62/dg301/eg23/eg30/bg18/effffbbffffbbg46/bg219/"]

/-- Packed bitset 75 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask75 : Nat := sunMask% [
  "g124/dffdbffffffbdg218/dfffffffdg35/dfffbg275/9g17/9g93/bg19/bg109/bfffffbg71/dg71/dg2",
  "40/dfffffffffbg55/dg21/bg130/bfffbfffffffbg51/bg19/bg47/dg193/dg17/dg35/dg267/dg11/dg1",
  "1/dfffffdg97/dfffffdffffbg12/bg35/dfffbg131/dg11/dg426/bg29/bbg266/"]

/-- Packed bitset 76 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask76 : Nat := sunMask% [
  "g13/bg17/bg17/bg29/bg23/bg20/dffdbffffffbdff9ffffffeffffeg20/eg14/beg149/eg16/cg11/efe",
  "g29/dfffag257/ag17/8g17/9ebfffaeffffefbg16/eg41/effbg13/efffbg19/bg23/eeg16/bfffffeg42",
  "/eg18/aeffffbeg15/efeg23/eg28/dddfffffefffffcg40/eeg15/dfffffffeg230/bfdfffbfffffbg31/",
  "efffffeg17/dg16/bffffbg130/bfffbfffffffag18/effffeg23/efffbg19/afffbg230/bg24/cfffffef",
  "fffbg24/dg58/bg22/dg18/bg13/dg23/dg40/efeg64/eg36/dg21/eg25/dg47/dg15/dfdfffdfdffbg12/",
  "bfbfffffbg27/dfdfbfffbg13/eg17/efffeg13/bg23/bg23/bg29/dg11/cfffdffeffdg59/dfffffdg257",
  "/eg37/efffeg19/eg18/bg11/bg18/eg11/ag46/bg219/"]

/-- Packed bitset 77 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask77 : Nat := sunMask% [
  "g124/dffdbffffffbdg218/dfffffffdfffdffffffbbg23/9g23/bfbg253/9g17/9fffffbg31/dg36/dg65",
  "/dg82/bg78/dg70/dg240/dfffbfffffbg13/dg41/dg21/bg134/bfffffffbg17/bg101/dg195/bg52/dg2",
  "4/bffffdg50/dg12/bfffffbfdg11/dg21/bfdg128/dg11/dg11/dg103/dg46/bdg11/dg39/bg41/bg53/d",
  "g11/dg17/dg408/bg23/bbffffbbg29/bg236/"]

/-- Packed bitset 78 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask78 : Nat := sunMask% [
  "g11/9fbfff9f7fffff7fff5g11/1f7f7fffbf7fff3f7g13/9fbfffffbfff9g13/7f7fffbfffdg119/dfdfd",
  "fdf5f5fff57fd5f47ffffffcccf4f4g22/ecfcf564fff666c4g19/dffddf1f6fffffffffdfffff5g23/4f4",
  "ffffa7fffffffffabdffffb5fff1e4fff2f6g22/eg112/5f6fffffffffdfdfff5f5fff775fff57ffffffcf",
  "ff7fffffd6ffff5fdfffffdffffe5fffffffff76g16/7f5fffdedfff9g11/9fdfff3fffff777fff8g11/7f",
  "7fff167fff06cfffafdfffffefff575fff6eg16/7f5fffffffff2f647fffffbfbfddbfffffff77577f2fff",
  "bff2c42fffcfffffffffaf54fffffffffa4faffafdff2f646g13/3f57ffeedfeffff6fffffeaffbffbffbg",
  "14/bff2f6afffffffff7fffffeefffbfeefffeffff3f7fffe66bg15/77bffafeef5ff45ffffedfffffffff",
  "7fff5f555fffffefffff4f5f5f7fdfffffdfdg24/eeg13/7fd5ffffddcg109/5f6f5ffffeff9fdfdf9fdff",
  "f77f57ffffffff6f66f5f4f7f5e7fff1645ffbfdffffeffcff64fff37755g19/9fffdfffeefffffffffbfd",
  "fffbfffffbg18/eg12/cfffffcg17/cg21/afcffff64fffffe8g15/7f7fffffaffee40fffefcffefffffe6",
  "ffffffccffeef8ffe6ffffe6c2g16/5bffffcffef667ffffeg20/efffbffeeeefefffff767fff6776fffff",
  "ffffe6fffffffff66762g13/7f77ffefffaf3f7g15/9bdfff5f5fff37ffffffdfffffffffb37fff3f5fffb",
  "bfffffb7fffffffff3f7g15/3g11/3ff7ffffffff9ffdffffffff77f77f9fff8fffffff5fef4fffffff9fe",
  "cffffff8ffeefcf3ee7ff36ef8g13/3fff9f9efc8f9f7fdfffff8f9bffbf7f7fffffffff57ffcffbef8f5f",
  "ffef13fffff3efffffffcffb6fff736fffbfff8g13/bfff9f9fff9g11/bfffffff1fffff53577fffffdff2",
  "ff3f7fff7f167fff0254ffffdddffe5fffffffffaffcg17/5ff8fdc9g10/ecfffffff5f5fff575fdf47ffc",
  "fffefcf4fcfcfffffffffdfffefdeffffffff56f7g26/defedfff7dfffffffffbdg29/cffff6fffff667ff",
  "fbfffffbfffff7f5g28/ddg12/9f9bdf9g21/d75fffff5f9bg10/bbdfbfff7fbf57f7ff777f5g15/d7df9f",
  "ff9fbff6ffffffffbbfffffbg10/afffeffff77fffffffb3ffffaaf6g14/bff7fff7g16/bg11/6ffe7g13/",
  "5fffff57fdff4ffffff6fcdfcfff7f57fffff7fdfffffffffeffff56fdg20/7fffdffefedg109/2ff6ffff",
  "ffffbbffbf7b7g10/7ffbff3f63f6f7f7ff37fff23e6ffabfebfff6fbf33efff3f77g14/bff7bfafffbf6f",
  "77ffffffeg13/7777fffffffffeff6f6fff6f767fff6e77g15/77fff6e77eg19/eeffffff7f5ffffffffbd",
  "d9ffbfffff3f55fffffdfffffffff4f5fffffffff4cffffdd9ffffffffbddffffff9g15/ddfffbfcdg216/"]

/-- Packed bitset 79 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask79 : Nat := sunMask% [
  "g227/dfffffdf5fffff5fff5fdfffffffffdf4g27/cg31/dfffdf1g17/5g23/6g30/eg160/5fffff77ffff",
  "57g10/7g90/7g47/7g38/7g10/dbffffffff7ff7ffffffff6ff3g29/ag35/eg11/effbffbffbg17/7g23/b",
  "ffeffffffff7f7g27/bffefdffd5ffffeg14/dffddg13/5fff7g52/dffffffcg118/effffffffbfffff77f",
  "57ffffffff6ffffffff7g23/cff6g28/bfffdg64/eg47/dffffff8g17/7g11/bfffffcg16/dcfffff8g37/",
  "effe7ffffeg27/eg64/efffff3g17/bg11/37g16/bg11/bbg46/7g14/dg14/dg15/7g17/dfffffdffff7g3",
  "2/9fffdfffffdfffffbg23/9fdfffffdg15/dg37/9fff9g19/bfffff5fff7g11/7f7fff7f5g15/dg37/8ff",
  "fdg10/ecfffffff5fffff57ffdfdfffffffffdf4fffcg13/effefffffffff6f7g26/dfffdg14/bg47/bg11",
  "/7f7g45/bffbg23/7fffff7f9g11/bbffbfffffbff7f7g26/9fffbffffeg15/bg20/7fffffffbg26/7g20/",
  "bg11/6ffe7g13/5ffffffffdff5ffffff6ffffcfffff5g24/6fdg24/dg115/6g17/7g18/bffbf7fff7g17/",
  "bfffffbff7g34/eg23/77f7g14/efffef7g24/7g28/eg21/dffffffff7f5g18/dg16/ddg34/dfffffcdg21",
  "6/"]

/-- Packed bitset 80 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask80 : Nat := sunMask% [
  "g13/bfffbg11/dg11/dg29/9fbfffffbfff9g19/bfffdg259/cfcg23/dfffffdfffafeg173/eg10/eg29/e",
  "g40/bg17/8g17/9fffffaeffffag17/eeg44/bg13/efffbg19/bg23/effeeg13/bfffffefffeg133/dfddd",
  "g11/cfdfffffdfffffdfdg24/eeg16/dffffffeg151/dfcfffdeffffdeddg16/dffffffdg24/dg14/bfdff",
  "fbfffffbg18/eg12/cfffffcg17/cg21/bg41/effefffffdffefffffefffffffdcg16/dag16/dbg37/efff",
  "bffeefeffffffffeffffeg27/bg19/efffag57/dg85/efffffffffefeg10/effffffeg40/eeg14/bg16/dg",
  "11/dfffff9bffffffeg21/bg54/bdg21/dfffff8fdcfffffddfffdfffffffffaffdg17/dffaffc9g39/efe",
  "g64/eg46/cg11/eg48/dg18/bg21/dfdfffffdfdg11/bfffbfffffbg11/dg15/dfdg26/bg28/bbfffffefe",
  "g14/bg23/bg35/dfffffcffffffeffdg59/dfffffdg122/bfffffbg29/bffffefeg91/efefffeg31/eg23/",
  "eg49/eg11/eg266/"]

/-- Packed bitset 81 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask81 : Nat := sunMask% [
  "g13/bfffbf7fffff7fff5g11/5f7fffffff7g19/9fbfffffffff9g253/dfffff7g23/6f4g15/bbdffffb5f",
  "fffeefffffeg147/dfffff7f7fff7fffff57g10/7g24/e7g10/eg23/eg18/dfffffffff7fffffag29/bfdf",
  "ffffefff77fffffeg44/bg64/eeg23/eg14/bfffffbg17/7g12/7g10/bfefffffffff3f7ffffeeg21/afeg",
  "22/7fffdfdddg11/df5fff7fdg32/eeg16/dffffffcg127/bfffff77f57g13/5f7f7fdg18/efffff66g27/",
  "bfffdg135/7f7g15/efcg16/cfffeef9ffe6ffffeecg17/dfffffcg69/e6g57/bfffffffdfff37g18/7fff",
  "ffffffbffffffb7g27/bg23/9ffdg14/9g13/ef6g17/8ffeeffffee7fffeef8g17/dfbefeag14/bffff7f7",
  "g19/df5fffff5g15/dfff7fff777fffffffdg19/bfffdg19/bfffff735g13/7f7fff7f5f7g11/dfdfff5g3",
  "3/afff9g19/7fffff7f7fff7g11/7g29/7ff7g45/bdg29/cg16/bg11/7f5g29/dg15/bdfbg21/df5fffff5",
  "f9g11/bbdfbfff7fbf57f7ffffffdg15/dfdg19/bbfffffbg20/7fffffffbg23/bg23/bg35/5fffff4ffff",
  "ff7ffffffff7g26/6g26/dg128/bffff7g12/7fffff7ffff6f7fffff7g17/6fff77eg57/7777g14/6fffef",
  "7g53/eeg29/7f77g15/6f7g276/"]

/-- Packed bitset 82 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask82 : Nat := sunMask% [
  "g237/5fffffff5fffffffffdfdg29/efff4fffffefcg23/dg19/7g23/5f6ffffb7g16/bffffffcfffffeg1",
  "65/7fffffffeg15/7g12/eg11/eg53/77g22/77ffff7g18/7ffffeg18/dg24/dbg17/bg32/affbg10/dg39",
  "/bffbg17/bff6g12/7g10/bffeg14/eeg22/bffeg21/7fffffdddfffffeg11/7g34/eeg15/ddffffffeg12",
  "7/bfdffff7f77g15/4f7f7f7fff37f7fffffffffeffffff4g27/bfffdg45/eg18/eg17/eg54/7ffffffffe",
  "ffdfffffdg17/effeg14/eg17/bg37/eg17/777fff7777g44/efffag19/dfdg28/77g183/7f7g13/cfffef",
  "df5fffff5g23/7f6g21/bfffbfbg23/1ffffffff7fffffffffeffff7fffff577fff3f77fffffffffeg13/d",
  "g17/dffaffeg20/7f7ffff77g11/efff7g29/7ff7g45/bg30/effff7fffff777fffbg13/7g28/dg16/bffb",
  "g21/d7ffffff7g17/bfffffbf7ff7g22/dfffbfffbg20/bg28/b3fffffff7g14/bff7g50/5ffffffffdff4",
  "ffffff6ffffffff7f5ffffff7g19/dg24/dg128/bffbf7g15/bfffffffff7f7fff7fff73ffffffffbfffff",
  "bf7g81/ef777fff7f77g16/7fffffffeg19/eg18/bffbffffffff3f7g16/6g19/bg38/bg219/"]

/-- Packed bitset 83 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask83 : Nat := sunMask% [
  "g111/bdfffffffffefdffdfffffffbdg16/eeg14/efeefffeffffbfafffeeecffffffff9fbg59/eg22/eff",
  "ffff6ffffeeg11/7g11/7fffbfbdfffffffffefdffff7g16/efdffffeffffbbg23/0dffeffdffffffffdff",
  "fffff1fff8b7dfff7g17/3fffff3g11/7g11/7ffffb3g23/7fffff7g10/bfffffb7g113/7g11/eg11/77g1",
  "7/cffff77ffff7g18/dffffeffffffdffff77fffffdg22/efdg21/eg29/efcg11/dg27/7g35/6g11/33g10",
  "/bag16/e6g11/3g10/36ffffffdg16/7ffffffdg17/eg35/eg10/dfffffdffffffdg125/dffffdffff71g1",
  "7/cffff77g11/affffeffffff6ffff77fffff9dfff71g11/6cg21/bfffffbg11/effffffeg58/beg22/bff",
  "fff7g11/7g11/bfffff3g23/7fffff7g22/bfbg27/ag17/bg49/bfffafefffff7g12/dffdfdffffffdg10/",
  "7g10/77g18/dfffffffff75dg22/ddg110/bfbg23/bg11/efffffeeffbg20/efffffdg11/dffffffffbfff",
  "ffffecg15/eg11/7g11/6g10/d7ffffbfffffebfefffafefffffffff7fcfffffdfff7g10/83feg128/d7g1",
  "0/dg18/7fffff77fffefeg15/ef6fffffdfffdfdfffffffffdfdg41/7fffffdfffffbg16/bffffbffffff7",
  "5fffff9g11/dfff9f7fffd7g11/effff93g10/8g17/d3fffffbg29/7ffff97g17/7fdg14/d7fffffffdffc",
  "ffffff6fffffffeffd7fffff7g13/cfffffdg11/dfff7ffffdffffffffeg218/bfbg15/bfffffffbg27/bg",
  "14/effffbfffeffeffffffffbfbfffffbfffaffeg29/dg16/cfffffbg12/eg10/5dffffcfffffbdg10/dff",
  "ffffcff9g29/cg29/effeg17/cg14/9g118/"]

/-- Packed bitset 84 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask84 : Nat := sunMask% [
  "g261/eg22/effffff6g17/7g15/bfbg10/effffff7g23/effffbbg23/2g23/9ffffbg23/7fffff3g11/7g1",
  "1/7fffff3g29/7g10/bffffff7g125/eg11/77g17/cg10/7g18/dg16/77fffffdg22/eg23/eg29/efeg75/",
  "6g11/33g11/eg29/7g35/7g24/eg190/dffff7g18/cffff77g23/6g16/75g12/eg39/effffffeg88/7g11/",
  "7g11/bfffffbg29/7g148/dfdg17/7g10/77g165/bfbg23/bg21/bg47/bg24/eg23/eg10/dfffffbffffff",
  "ffefffefeg32/ebfeg128/dg30/7fffff7ffffefeg29/dg113/dg22/effffd7g28/d3fffffbg29/7ffffd7",
  "g34/d7g10/dg14/efff7fffff7g13/eg21/7ffffdg253/bg42/effffbg15/bfffffffbffffffeg46/cg18/",
  "eg34/dfffffffff9g29/cg29/effeg32/9g118/"]

/-- Packed bitset 85 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask85 : Nat := sunMask% [
  "g111/bdg11/dffdfffffffbdg237/bbg23/bg23/bg311/dg36/dg53/dg11/dg129/bfffffffdg23/dg203/",
  "dffffdfffffdg17/dg17/bg23/bg18/dg21/bfffffbg77/bg112/bg29/bg17/bg277/bg23/bg48/dg29/dg",
  "50/dfffffbffffffbfffffbg13/dg20/bbg130/dg11/dg149/bg25/dg28/bg10/9g17/dbg540/bg35/bg23",
  "6/"]

/-- Packed bitset 86 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask86 : Nat := sunMask% [
  "g261/eg22/effffff6g29/7fffbg12/eg30/effffbg24/4g250/7g11/eg11/77g17/effff77ffff7g42/dg",
  "22/efdg51/efcg39/7g35/6g12/7g10/bbg40/36ffffffdg16/7ffffffdg17/eg185/dffffdffff75g17/c",
  "ffff77g16/effffff6g30/dg39/effffffeg59/eg22/bfffff7g11/7g11/bfffff3g52/bg29/ag17/bg53/",
  "afffffff7g15/dfdg28/77g165/bfbg23/bg21/bg47/bg24/eg11/7g11/eg10/d7ffffbfffffeffefffafe",
  "g32/83feg128/dg11/dg18/7fffff7ffffeg41/dfdg101/dfff9fffffd7g11/efffffbg28/d3fffffbg53/",
  "7fdg14/dffffffffdffdffffff6fffffffeffdffffff7g13/cfffffdg317/eg32/effeg46/cfffffbg23/5",
  "g23/dffffffcg217/"]

/-- Packed bitset 87 in the quad geo3r01neg x certificate. -/
noncomputable def certificateQuadGeo3R01NegXMask87 : Nat := sunMask% [
  "g111/bdfffffffffefdg10/bdg35/efffeffffffeg77/eg22/effffff6g33/bfbg10/effffff7g23/eg29/",
  "2g23/bfffdbg233/eg11/77g17/effff77ffff7g42/dg22/efdg51/efcg75/7g11/33g11/eg48/dg16/7ff",
  "ffffdg208/dfffff5g17/cfffff7g23/6g11/ddg17/cg27/bg11/effffffeg88/7g11/7g11/bfffffbg178",
  "/dfdg29/7g167/bg23/bg18/eg23/efffffdg11/dg17/cg15/eg23/eg10/dfffffbfffffebfefffafeg17/",
  "dg14/cbfeg128/dg11/dg18/7fffff7g46/dg77/bg25/dg22/efffff7g28/d3g35/7g41/7g17/7fffffffe",
  "fffffffff7g13/eg35/eg218/bg104/eg46/cg18/eg23/dg17/dff9g29/cg29/effeg32/9g118/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R01NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R01NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R01NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R01NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R01NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R01NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R01NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R01NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R01NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R01NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R01NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R01NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R01NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R01NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R01NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R01NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R01NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R01NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R01NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R01NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R01NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R01NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R01NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R01NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R01NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R01NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R01NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R01NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R01NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R01NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R01NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R01NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R01NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R01NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R01NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R01NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R01NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R01NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R01NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R01NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R01NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R01NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R01NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R01NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R01NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R01NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R01NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R01NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R01NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R01NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R01NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R01NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R01NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R01NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R01NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R01NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R01NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R01NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R01NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R01NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R01NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R01NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R01NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R01NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R01NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R01NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R01NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R01NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R01NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R01NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R01NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R01NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R01NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R01NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R01NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R01NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R01NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R01NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R01NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R01NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R01NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R01NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R01NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R01NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R01NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R01NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R01NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R01NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [69906, 32208, 25460, 198458, 224017, 82191, 141156, 20326, 32668, 92366, 74615, 51669, 47593,
    25399, 20405, 47111, 51732, 8325, 20550, 224039, 224050, 76928, 92317, 70111, 198008, 358,
    217501, 95823, 185609, 32679, 179, 25521, 76748, 8254, 95172, 51926, 224072, 82778, 49488,
    526, 217105, 59348, 25698, 171809, 222367, 36522, 123744, 20963, 36447, 8577, 211153, 224083,
    79599, 70253, 192695, 59444, 80389, 70374, 20755, 224109, 45811, 138209, 76964, 1625, 145690,
    52903, 1432, 166506, 21656, 145370, 29113, 28743, 35941, 1462, 21383, 21396, 52519, 9157,
    70679, 224117, 39893, 96039, 52433, 52323, 203340, 9230, 204129, 52671, 70798, 145405, 52935,
    36605, 207724, 82431, 59733, 151327, 137997, 137068, 39827, 32450, 60100, 224130, 116215,
    224150, 1104, 1045, 21364, 52470, 85354, 38876, 168776, 21422, 165783, 76869, 173691, 50825,
    76916, 95942, 224171, 108597, 224190, 224192, 47333, 205881, 166091, 76103, 60164, 224216,
    21014, 93338, 27472, 33330, 110294, 47204, 21166, 95276, 21204, 36564, 95254, 33286, 27692,
    203502, 60745, 94199, 166636, 224238, 224248, 131466, 224266, 172136, 131803, 93561, 142250,
    151832, 145758, 224284, 53213, 92561, 151431, 224303, 46293, 224307, 23143, 224328, 206792,
    181733, 154954, 26666, 131588, 53626, 224340, 181935, 79398, 224365, 35981, 224382, 224389,
    100385, 173877, 116928, 128339, 86299, 11311, 224409, 192749, 48623, 2026, 224422, 72571,
    146013, 10346, 60601, 224447, 77982, 120456, 22372, 84959, 76244, 74949, 122105, 72637, 77520,
    110858, 136760, 102078, 217984, 86367, 224448, 104975, 11349, 224473, 102914, 83610, 129168,
    222445, 184850, 83661, 34171, 34183, 122450, 158588, 224488, 13544, 96792, 27642, 13770,
    224498, 224512, 131386, 145722, 84936, 183688, 26181, 27764, 53232, 206386, 224538, 128405,
    61066, 23051, 131564, 206524, 54440, 1881, 131485, 224547, 86321, 93611, 179255, 124282,
    130441, 157941, 62103, 97013, 224573, 173998, 54811, 224591, 189232, 129005, 224601, 11443,
    86019, 224613, 116633, 41656, 32955, 224631, 204839, 82019, 94693, 12178, 197951, 34300,
    29849, 102957, 224641, 55963, 224668, 55323, 37068, 50270, 131961, 138782, 175406, 23636,
    136135, 203656, 152580, 81159, 132118, 71590, 147681, 120816, 22890, 32570, 224681, 224696,
    139081, 203670, 224712, 71651, 21803, 11019, 53386, 3398, 224729, 206761, 189908, 116468,
    23313, 119051, 11891, 55883, 63749, 111000, 163871, 2489, 137325, 86467, 79977, 117141, 53885,
    172106, 193487, 224736, 86952, 121744, 63295, 224763, 55195, 111564, 54001, 224773, 30469,
    143824, 203607, 4000, 143852, 2798, 23536, 111607, 179291, 224797, 77615, 26819, 26834, 55409,
    224803, 158638, 224818, 224845, 138714, 124449, 37602, 117289, 96579, 72201, 107968, 36027,
    4251, 30542, 4268, 22735, 97393, 96669, 147168, 111141, 132082, 40334, 224851, 224865, 224892,
    158674, 224905, 117401, 175379, 40948, 224920, 224932, 224947, 41497, 197675, 48315, 203453,
    207735, 12762, 142566, 224973, 224986, 13677, 29971, 119271, 41605, 5125, 37845, 77057,
    110707, 86988, 117185, 224994, 175473, 225023, 55287, 13343, 55383, 4146, 137267, 225038,
    62560, 225043, 152385, 117337, 225069, 225077, 83264, 80793, 37787, 94261, 214543, 103553,
    225101, 225110, 64124, 225135, 87423, 225143, 14126, 225164, 97872, 225176, 225193, 92631,
    225201, 225219, 225247, 186251, 219793, 225252, 132274, 225265, 225280, 225297, 73253, 225318,
    225335, 225346, 219870, 225369, 167439]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [5313, 225385, 46530, 225393, 225415, 159344, 225424, 186364, 64819, 147792, 225445, 225469,
    225477, 225491, 225518, 225525, 225538, 98349, 225563, 225568, 225587, 225602, 65154, 225623,
    225633, 5650, 14807, 225649, 225679, 225692, 225702, 225719, 225739, 225749, 27957, 196541,
    169938, 225771, 98749, 137553, 225791, 98801, 225799, 225820, 24069, 159912, 170041, 5815,
    87975, 65887, 132972, 225833, 225843, 225871, 148483, 170165, 144814, 225885, 125576, 225899,
    189363, 88269, 125646, 225916, 225931, 225942, 170346, 66265, 225956, 189383, 225982, 225990,
    226010, 56285, 226028, 88329, 226035, 226062, 226075, 180678, 226091, 226102, 139907, 226117,
    226136, 88431, 226150, 6096, 6140, 226164, 180707, 88513, 226185, 133304, 226195, 226221,
    226234, 226252, 81518, 226260, 6491, 226285, 226299, 67024, 136408, 226305, 177262, 195206,
    226333, 140448, 155716, 173026, 16158, 226342, 226355, 226373, 133766, 226397, 226402, 220715,
    164722, 216670, 226417, 117615, 226440, 226459, 43932, 226472, 226490, 226500, 140574, 140583,
    113597, 226514, 226534, 117687, 160908, 226557, 174398, 226563, 144924, 94960, 188669, 226583,
    226602, 226621, 226626, 133924, 226642, 81590, 226657, 226673, 137695, 89112, 226691, 226715,
    67642, 226730, 89189, 226749, 226755, 226768, 226786, 226808, 134180, 89384, 184247, 188712,
    226824, 95059, 122873, 16880, 226840, 67909, 226857, 226864, 114158, 226891, 226897, 226917,
    226936, 226946, 226960, 149370, 226981, 126965, 227007, 188768, 222092, 227023, 227037,
    227046, 179861, 161774, 143450, 134550, 127087, 227056, 227076, 227102, 44597, 17583, 164956,
    227112, 227121, 227150, 227154, 227180, 44645, 227196, 227203, 227220, 136926, 79782, 76591,
    156028, 227236, 17730, 136198, 127207, 17796, 190960, 38337, 227248, 215833, 227279, 17979,
    119962, 162021, 187986, 213235, 171266, 227286, 196767, 197857, 183982, 227298, 18159, 227327,
    103858, 227336, 227359, 68808, 90583, 183184, 227365, 213809, 162304, 31485, 18452, 227376,
    227405, 227411, 227436, 18653, 227440, 188877, 227466, 90651, 227478, 210670, 181434, 227502,
    227515, 106922, 227522, 196812, 121316, 69177, 227548, 103998, 227566, 227579, 150151, 227587,
    162597, 227612, 127721, 69262, 123541, 227624, 210752, 19108, 227634, 99687, 227648, 227664,
    227688, 227701, 227724, 227730, 227754, 69403, 227762, 227788, 178505, 107109, 227805, 227808,
    49383, 19414, 227835, 178576, 227853, 25060, 150368, 227856, 227876, 127897, 227893, 193952,
    227908, 227928, 227944, 99929, 227955, 227975, 74425, 227989, 107323, 228006, 228025, 196286,
    210996, 228042, 102018, 183490, 228051, 58774, 178795, 100074, 228071, 228082, 228097, 163081,
    228123, 183574, 39146, 79147, 228137, 100180, 91111]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [69881, 51547, 8098, 28288, 25303, 74517, 94135, 47941, 28280, 75785, 228151, 75818, 25576,
    118929, 92979, 123596, 228174, 76687, 204097, 166036, 145126, 47614, 203192, 70026, 31668,
    92703, 203169, 123725, 32303, 59377, 188275, 109933, 197443, 192632, 183658, 59184, 51854,
    27443, 51745, 52082, 51992, 28714, 116028, 48370, 228188, 27333, 103, 8313, 27387, 228194,
    76720, 123743, 20381, 156826, 52772, 20945, 92339, 144335, 228221, 9458, 39760, 272, 25490,
    35919, 95805, 91304, 31722, 52508, 96062, 145563, 100600, 1493, 25862, 38909, 185635, 59279,
    104145, 71670, 75986, 102660, 228224, 110307, 1681, 116362, 9188, 120041, 52555, 228241,
    123849, 163243, 168137, 59923, 228267, 28651, 60345, 59812, 9306, 59626, 33973, 45976, 94471,
    109983, 70969, 28821, 228279, 39728, 35186, 120377, 76043, 103046, 228292, 21340, 33195,
    104606, 198649, 52912, 116062, 27698, 223834, 131122, 120076, 228316, 8953, 1576, 128304,
    48514, 168075, 100617, 116811, 74743, 28613, 35672, 221584, 85562, 216258, 96028, 137054,
    22306, 53315, 10388, 95644, 26528, 54371, 120688, 130561, 110542, 80594, 228330, 29265, 10190,
    29628, 228338, 38816, 165774, 112231, 107820, 172565, 63961, 199716, 146505, 204193, 40382,
    100699, 62903, 77802, 23701, 122668, 228361, 61853, 299, 27433, 198813, 47357, 143758, 21685,
    118161, 9151, 22172, 91495, 36528, 196978, 168149, 72407, 131176, 166202, 228370, 180630,
    146095, 10378, 85742, 147472, 123940, 116853, 80870, 11719, 206731, 60616, 85824, 32516,
    94530, 61974, 129861, 207401, 151514, 172001, 40120, 185116, 2459, 228392, 72663, 167188,
    166677, 96150, 53637, 228407, 10718, 197088, 103126, 175448, 23365, 100686, 55896, 163432,
    131498, 193829, 137332, 228424, 2599, 93484, 188490, 216906, 199656, 72135, 124788, 158795,
    228439, 71161, 96724, 199367, 111966, 109493, 61813, 55482, 13657, 163783, 199401, 14036,
    5152, 55691, 169824, 228454, 106271, 108290, 228467, 139613, 164430, 139672, 228480, 125553,
    228500, 66317, 228512, 66348, 228529, 228555, 172966, 125817, 228571, 125824, 170684, 228587,
    228596, 157186, 195401, 228610, 95449, 228628, 228651, 228666, 228687, 114162, 228702, 228707,
    127070, 153609, 228726, 228736, 38395, 228757, 34905, 228775, 69475, 228797, 174717, 228809,
    228824, 38685, 163053, 69825, 228843, 228858]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26, 20088, 20264, 74582, 28389, 203163, 8831, 136061, 27249, 58931, 8495, 385, 649, 168715,
    100220, 32878, 48091, 905, 48106, 21502, 228872, 21100, 9207, 52675, 120277, 145665, 1158,
    50917, 82452, 70695, 198656, 1374, 60151, 25881, 207165, 50159, 100629, 100647, 228894, 63052,
    184460, 228900, 48862, 41270, 203470, 11644, 195314, 228912, 228928, 207660, 228946, 100206]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [46, 204272, 8134, 20148, 35867, 25433, 213924, 326, 75033, 115879, 192640, 184386, 60327,
    100293, 171987, 37233, 26210, 54544, 30277, 29709, 181535, 228969, 119881, 4871, 228991,
    194269, 229003, 163931, 229021, 229027, 92666, 229046, 178051, 229064, 18708, 192445]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [46, 26, 8134, 203163, 58931, 27249, 48044, 385, 32878, 649, 192612, 100293, 25437, 93276,
    100220, 905, 52268, 39217, 50917, 76952, 76762, 35290, 50158, 100647, 110466, 54283, 151962,
    83503, 156924, 91581, 41270, 4871, 228991, 72753, 160866, 160912, 187446, 229076, 229064,
    228946, 100206]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [204272, 20088, 20148, 28389, 27249, 58931, 108562, 8495, 100220, 168715, 35590, 60327, 35871,
    154334, 32878, 48091, 93086, 20867, 70695, 71700, 1556, 80824, 207164, 100629, 189200, 229097,
    229112, 30125, 2398, 204687, 228900, 30277, 29709, 163587, 172904, 229130, 229136, 229154,
    92666, 228928, 207660]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [46, 204272, 8098, 28288, 25303, 74517, 199, 28437, 70026, 31668, 118929, 92979, 28361, 235,
    192640, 184386, 27333, 103, 20945, 92339, 75033, 115879, 192632, 249, 183658, 8395, 228198,
    80414, 76724, 82796, 229171, 92369, 39467, 189801, 109933, 51969, 197443, 229187, 52082,
    116028, 21237, 52807, 229200, 217486, 229230, 131088, 207307, 183669, 144433, 110403, 28651,
    28821, 33629, 60345, 228279, 33695, 25992, 70838, 229233, 80812, 136591, 110110, 35672, 85562,
    8953, 168075, 92725, 9403, 60327, 100293, 8939, 39781, 60236, 85602, 79650, 229260, 52186,
    70628, 9241, 93048, 52699, 92458, 47347, 118161, 1204, 123798, 163231, 163261, 46285, 204447,
    100457, 60779, 157912, 229274, 26210, 54544, 185089, 71983, 80891, 111471, 181535, 229289,
    194269, 185933, 82309, 63387, 9215, 120285, 71670, 102660, 116062, 120076, 59646, 21548,
    116243, 145661, 1933, 229311, 155146, 155161, 131176, 32936, 168939, 166202, 110420, 206047,
    206093, 11206, 22443, 21939, 46089, 75393, 29056, 156782, 229324, 120028, 71474, 146254,
    229328, 72697, 32024, 229353, 35339, 105004, 116996, 228969, 229364, 229390, 2514, 158043,
    63162, 34219, 218489, 179118, 37494, 229402, 2684, 163931, 53990, 63838, 158597, 105183,
    229414, 212165, 54036, 152245, 63894, 229426, 199294, 194321, 72852, 168188, 72887, 83238,
    108983, 63393, 79912, 229444, 72944, 102156, 12435, 229463, 207164, 50158, 3142, 74884, 95293,
    10901, 61262, 229475, 85742, 85758, 2138, 156924, 60616, 95644, 173920, 229503, 229511, 77489,
    48796, 2398, 151514, 185116, 3484, 110542, 229528, 229538, 229558, 123432, 103126, 194432,
    175448, 37359, 229579, 112202, 185882, 62151, 112231, 137332, 229598, 228426, 72093, 100936,
    33848, 186057, 172565, 111525, 147086, 40757, 83199, 111640, 78158, 229600, 103456, 179034,
    129739, 229629, 229641, 87575, 229658, 157048, 56154, 37897, 229664, 79511, 229690, 229698,
    229726, 228500, 229735, 88318, 229755, 15537, 181257, 229770, 229780, 229793, 229809, 229832,
    27991, 229850, 229871, 31121, 229882, 6586, 113189, 229888, 229910, 190163, 229923, 126724,
    136167, 229950, 57145, 16740, 89344, 229952, 228666, 218887, 229983, 73908, 57353, 57376,
    57417, 78740, 153441, 229999, 230006, 230025, 119524, 44436, 230046, 24731, 128778, 230059,
    38395, 230079, 115117, 215872, 230093, 115230, 229046, 230100, 171481, 34905, 230125, 106865,
    178162, 171532, 18639, 18708, 230130, 230147, 18837, 221303, 165327, 99607, 230172, 230189,
    230203, 230217, 230225, 127801]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [69881, 51547, 28280, 35871, 25437, 192612, 35590, 123596, 228174, 213924, 326, 75818, 25576,
    32733, 28511, 39240, 59546, 35919, 95805, 75986, 228224, 8313, 27387, 51992, 28714, 91304,
    31722, 120041, 163243, 119881, 229003, 59812, 9306, 123743, 20381, 52914, 131120, 21685,
    33973, 91495, 94471, 145563, 1493, 228241, 123849, 59923, 228267, 36528, 196978, 91407,
    100473, 71773, 138475, 100629, 100647, 53315, 10388, 130561, 228330, 167188, 96150, 181888,
    230242, 53693, 230260, 142271, 30277, 55896, 230272, 3597, 158015, 93126, 4871, 188490,
    103266, 230290, 230318, 230332, 159296, 66348, 228702, 178051, 192445]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [75818, 25576, 35871, 25437, 69921, 8147, 32252, 69966, 192612, 35590, 118658, 79184, 213924,
    326, 32700, 158, 76717, 38863, 70158, 79676, 51858, 20428, 154502, 49796, 76651, 109769, 48,
    49810, 8313, 27387, 74716, 120430, 168127, 9617, 116014, 45756, 95843, 184413, 118545, 59555,
    145633, 198771, 26114, 123836, 85469, 60131, 1077, 185687, 221541, 79271, 230348, 87214,
    167188, 96150, 211345, 158259, 20565, 165435, 155073, 101683, 91304, 31722, 151230, 21564,
    108810, 21700, 230364, 33790, 13039, 54509, 230377, 95323, 111269, 54567, 163154, 104416,
    70811, 52745, 33969, 94467, 198663, 109983, 1369, 70961, 230393, 168039, 230411, 80517, 82937,
    80471, 124187, 61881, 230422, 77214, 230446, 10388, 204731, 230452, 172284, 189900, 228330,
    204745, 122519, 53061, 196933, 184064, 110967, 230478, 219614, 124873, 214444, 230491, 230496,
    230519, 4206, 46389, 230532, 194538, 230548, 230574, 230586, 230592, 230618, 230636, 230655,
    230660, 115458, 115489]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [69881, 51547, 81891, 28280, 192612, 75818, 25437, 213924, 118530, 69921, 8147, 70158, 109769,
    48, 95805, 32733, 217028, 76717, 168346, 228267, 32700, 27387, 91304, 228224, 45977, 76952,
    228241, 79271, 59812, 230682, 9151, 230696, 59923, 91190, 21700, 33790, 54509, 124865, 109585,
    158015, 230715, 9306, 104606, 52745, 131120, 21685, 33973, 22172, 1681, 96062, 145563, 74743,
    9188, 70961, 168039, 36528, 138370, 100473, 72455, 3273, 100647, 230728, 54283, 53271, 10388,
    110638, 11732, 13039, 199176, 228330, 84966, 10152, 96150, 197088, 230737, 219614, 230491,
    3597, 230756, 4871, 101793, 72135, 230290, 230773, 230799, 230804, 187478, 228775, 68987]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [69881, 51547, 84749, 28280, 35590, 25576, 35871, 326, 81936, 8147, 69921, 79676, 76651, 49810,
    35919, 28511, 28406, 38863, 102840, 123849, 158, 8313, 31722, 75986, 59627, 71702, 221541,
    59923, 9306, 118232, 198813, 9338, 228241, 230820, 108810, 230364, 13039, 53693, 62035,
    135881, 230483, 21340, 59812, 70811, 52914, 143758, 110307, 52508, 91495, 94471, 100617,
    116362, 109983, 1493, 230393, 196978, 91520, 151813, 138475, 100629, 104187, 10388, 199158,
    11732, 75322, 229097, 123893, 53024, 228330, 54509, 84966, 167188, 11834, 10718, 124873,
    142271, 100662, 30277, 194291, 193829, 230835, 214444, 230332, 66232, 88493, 122742, 174491,
    228757, 74201]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [46, 69881, 51547, 20148, 47941, 8098, 28288, 25303, 28280, 25437, 230851, 31668, 204097,
    192612, 118929, 123725, 75818, 203163, 192640, 75033, 249, 92339, 51840, 32303, 76724, 27443,
    123743, 95805, 81943, 20381, 228174, 145137, 48044, 213924, 116028, 80414, 109933, 104145,
    27333, 32733, 145563, 123849, 228198, 230865, 192707, 96062, 229200, 228241, 60345, 52268,
    70889, 70734, 120041, 35672, 28821, 100293, 9306, 168272, 75986, 102660, 131120, 70838, 91190,
    196978, 183658, 27387, 52675, 48514, 168346, 94467, 76952, 109975, 9188, 184949, 120559,
    172565, 59812, 1388, 93353, 50917, 120076, 70961, 70582, 35290, 32936, 168939, 83503, 72579,
    110638, 171985, 206047, 156782, 230242, 55869, 230888, 193829, 163931, 72135, 104606, 29429,
    9241, 49558, 91304, 71668, 1576, 9151, 76762, 74743, 71733, 50158, 100647, 10901, 123940,
    10388, 156924, 206743, 11732, 110420, 197088, 230897, 230919, 41270, 230933, 100686, 230947,
    229364, 158015, 184576, 53815, 2564, 34219, 4871, 218489, 107820, 62241, 103266, 111525,
    207015, 169161, 230967, 5152, 152751, 83957, 61853, 192735, 21340, 110359, 198771, 223834,
    207307, 110307, 59626, 21685, 33973, 8953, 52508, 22172, 72407, 198878, 100473, 60779, 3273,
    131176, 166202, 53192, 197077, 22306, 54283, 199465, 146095, 85742, 85758, 129899, 196999,
    116853, 230986, 229503, 122396, 120688, 32516, 203569, 206626, 110542, 94550, 2459, 228330,
    29265, 121721, 230994, 147508, 22443, 29044, 96150, 91581, 228415, 228338, 146209, 188432,
    53693, 81974, 32024, 80891, 55896, 116996, 62151, 3597, 86035, 117131, 228424, 94246, 230756,
    111505, 169097, 188490, 216906, 194269, 102967, 231022, 55482, 55492, 87367, 5107, 158836,
    229641, 230290, 164159, 230318, 93928, 73188, 231035, 98036, 230332, 164430, 103734, 231054,
    101199, 56184, 231066, 231084, 228500, 231090, 229793, 66506, 125805, 81492, 176732, 230773,
    231104, 170684, 113621, 67357, 7163, 56922, 136167, 89344, 57292, 119426, 228666, 231132,
    114170, 90336, 38395, 230079, 215872, 115230, 229046, 178051, 68850, 229064, 231147, 231154,
    106865, 228775, 231171, 163053, 19960, 228843, 45656]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26, 8134, 74517, 203169, 92979, 145124, 20237, 231198, 188275, 123596, 39196, 385, 27249,
    203192, 192632, 49948, 51770, 39217, 82857, 100600, 1493, 185635, 85562, 39760, 272, 35919,
    299, 70089, 77802, 23701, 228361, 25490, 93276, 142680, 228224, 21288, 1681, 52772, 25862,
    28613, 138164, 9248, 216256, 10937, 151966, 141366, 11719, 95644, 219356, 55839, 122602,
    72753, 199656, 206678, 199401, 83968, 228292, 231205, 125553, 231225, 231247, 228702, 231250,
    228707, 228946, 69825, 228858]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [204272, 26, 74517, 92979, 145124, 231198, 8147, 192632, 118530, 82796, 48, 109769, 49948,
    51969, 144433, 76717, 8395, 168075, 163231, 131088, 216256, 33695, 122602, 51992, 45804,
    228224, 52745, 118161, 183669, 82857, 230728, 151966, 53271, 60616, 53001, 231276, 219356,
    206093, 54509, 109585, 63162, 72093, 230715, 133376, 230125, 18639, 18708]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 8134, 207110, 203169, 48, 145124, 154023, 20237, 49948, 118530, 123596, 39196, 231198,
    8147, 75841, 51770, 135777, 115878, 27249, 272, 59059, 79629, 154815, 216256, 39760, 231291,
    25490, 131088, 231309, 72093, 11572, 93276, 70089, 228224, 21288, 183669, 82857, 138164,
    157699, 231327, 219356, 204188, 146234, 231341, 206678, 231354, 179336, 83968, 122059, 231371,
    126386, 231250, 18708, 192442, 231380, 231404, 219037]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [204272, 75785, 74517, 92979, 123596, 70026, 25576, 145126, 28511, 59377, 52082, 188275, 192632,
    8313, 82796, 51969, 8395, 100600, 144433, 28651, 272, 35919, 184386, 20945, 168075, 116243,
    25862, 131088, 85562, 228279, 25490, 27433, 51992, 33195, 198649, 228224, 116062, 118161,
    183669, 1493, 60327, 60616, 130561, 75393, 175448, 229353, 185882, 75487, 63162, 199656,
    37494, 229780, 231413, 228702]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [204272, 69881, 51547, 8134, 94135, 28288, 8098, 74517, 28280, 35871, 70026, 8497, 76687, 35590,
    92989, 32303, 25576, 28389, 184386, 115879, 8395, 20945, 59198, 123725, 228198, 51745, 20381,
    35919, 118533, 123743, 123596, 20511, 108562, 326, 52082, 82796, 197443, 59279, 103, 28511,
    1493, 228267, 76724, 193427, 204621, 52508, 59923, 229230, 28651, 93086, 96251, 231424,
    163243, 60327, 85562, 228279, 59812, 25634, 71670, 228224, 52914, 25992, 230820, 36528,
    192632, 8313, 145665, 228316, 33969, 102840, 116362, 71702, 70969, 32919, 231453, 112231,
    9306, 168832, 49559, 116062, 70695, 109983, 70996, 80824, 155146, 155161, 30125, 119105,
    53024, 37235, 206093, 120028, 181888, 228969, 193829, 86483, 29782, 72135, 21340, 52407,
    93352, 52699, 31722, 102662, 223834, 198813, 100617, 1556, 93543, 207164, 100629, 229511,
    61974, 2398, 207413, 228330, 84966, 11206, 10718, 169299, 228900, 61141, 53693, 86370, 85973,
    229353, 36950, 30277, 35339, 165774, 230272, 23443, 62151, 182059, 93484, 12193, 229402,
    72985, 86747, 146521, 111966, 158813, 204207, 124823, 93389, 104606, 21349, 145633, 143758,
    1576, 183669, 1681, 91495, 45976, 94471, 168075, 96062, 168149, 75148, 100457, 138475, 131176,
    104187, 166202, 95293, 147470, 22306, 180630, 203539, 207344, 116853, 10388, 95644, 10404,
    2155, 54371, 83546, 122503, 120688, 229097, 40507, 46057, 231465, 172001, 185116, 3484, 23080,
    2459, 231472, 146196, 167188, 46089, 166550, 204687, 53645, 38816, 146947, 111296, 111341,
    142271, 11913, 175448, 11960, 100662, 231499, 55896, 163432, 96419, 181535, 30309, 158015,
    105080, 63162, 229289, 188490, 37494, 111525, 147642, 124788, 105328, 145882, 208601, 231517,
    231525, 231546, 230290, 87575, 230332, 132358, 231562, 101153, 159296, 169824, 204237, 231572,
    231584, 37897, 229698, 228500, 112850, 186700, 228520, 15554, 190163, 174479, 170862, 231608,
    231622, 174491, 134084, 231638, 117730, 228666, 89436, 173218, 127070, 231655, 153551, 90089,
    153672, 231676, 92666, 115117, 228757, 231680, 99113, 34905, 231708, 230125, 178162, 171532,
    18708, 192445, 69505, 231722, 174717, 165370, 228809]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [20088, 20148, 25303, 92703, 118929, 166036, 192675, 82800, 59377, 228174, 39198, 8495, 58931,
    47614, 183658, 27470, 75912, 20867, 145563, 38807, 25862, 38909, 35672, 9458, 25490, 95805,
    27433, 211191, 199716, 146505, 100699, 272, 154334, 75986, 21530, 198682, 110307, 156826,
    100600, 116811, 145002, 20898, 221584, 191438, 95531, 53508, 229116, 129861, 110542, 26733,
    118712, 163587, 131498, 23624, 199367, 103046, 199730, 231739, 228467, 231751, 231773, 66348,
    66352, 228529, 228797, 228928, 228824]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [46, 20088, 25303, 118929, 166038, 82800, 69921, 183658, 81936, 80414, 49810, 76651, 27470,
    229185, 110403, 249, 38863, 8953, 217486, 163261, 221586, 33629, 118712, 28714, 71198, 75986,
    70811, 207307, 47347, 38807, 79886, 191438, 206047, 13039, 75322, 229116, 123893, 135335,
    151514, 62035, 32024, 37359, 135881, 113890, 230079, 230093, 229046]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [46, 228151, 25303, 118929, 228174, 31668, 75818, 166036, 32733, 188275, 116028, 59377, 183658,
    27387, 80414, 229187, 249, 25862, 110403, 60345, 25490, 95805, 192640, 92339, 8953, 100600,
    145661, 217486, 35672, 28821, 272, 299, 28714, 33195, 198649, 75986, 207307, 47357, 120076,
    145563, 100293, 53315, 151514, 21939, 32024, 131498, 116996, 228424, 34219, 33848, 62285,
    66348, 229910, 231783]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [20088, 20148, 20104, 92703, 49810, 166036, 154533, 192675, 27470, 81936, 228174, 39198, 82800,
    69921, 25839, 75912, 120307, 75032, 58931, 25488, 75857, 184927, 91357, 221584, 9458, 231801,
    272, 217486, 11923, 37359, 175802, 154320, 211191, 75986, 198682, 207307, 38807, 145002,
    104609, 231821, 191438, 94654, 191240, 231839, 23624, 122180, 112598, 199730, 93529, 231845,
    66352, 89936, 229046, 178052, 231862, 178688, 150447]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [25303, 74517, 20104, 207110, 32252, 69966, 84759, 85, 51594, 38712, 231878, 32700, 70004, 158,
    76748, 8254, 118658, 51728, 249, 59107, 8313, 76717, 79184, 20546, 31729, 8395, 27387, 38863,
    92317, 70111, 59181, 50755, 70026, 31668, 28389, 203163, 95172, 20945, 51926, 92339, 20646,
    8548, 74605, 231903, 74716, 120430, 154502, 49796, 59434, 231912, 85519, 145533, 116134,
    48564, 207307, 183669, 93017, 183639, 217105, 20565, 222367, 165435, 25708, 123758, 637, 9087,
    231928, 144170, 20837, 32791, 39840, 35634, 224130, 1104, 8939, 39781, 59627, 8953, 45977,
    168075, 59905, 116099, 50900, 79334, 933, 26369, 39620, 26403, 118263, 1095, 51459, 75109,
    231942, 30017, 36564, 33286, 52935, 59733, 230411, 82937, 75927, 59893, 137789, 231955, 60430,
    79347, 79949, 188972, 165694, 60065, 231980, 181727, 52186, 70628, 157571, 102689, 70811,
    52745, 85469, 32801, 123782, 60131, 28696, 60047, 28964, 59974, 47329, 76099, 230393, 168039,
    110201, 70491, 20890, 33204, 145705, 179067, 85798, 76260, 230377, 95323, 23229, 23279, 21360,
    205881, 52466, 166091, 166636, 224238, 154838, 223604, 72547, 10091, 194145, 10873, 118981,
    231984, 232015, 135951, 54361, 71287, 232018, 72653, 146877, 232043, 232059, 30152, 53588,
    116265, 61530, 46070, 122519, 53061, 172311, 45895, 10232, 96165, 55781, 27861, 184064,
    102078, 116278, 48027, 230478, 217984, 70668, 232078, 91520, 138370, 1701, 141447, 83146,
    60829, 72536, 232083, 10901, 224422, 21803, 21837, 2094, 79886, 128407, 232102, 229511, 22372,
    224729, 151468, 71359, 110772, 231276, 1881, 146900, 118294, 232122, 86856, 33566, 23234,
    232136, 36896, 218224, 182112, 54836, 181535, 86910, 232158, 30374, 194269, 105212, 4135,
    232162, 33925, 154120, 12624, 62793, 27941, 104889, 169468, 41071, 232190, 73038, 152667,
    75570, 147415, 218257, 117447, 1139, 1432, 166506, 102401, 71784, 232198, 80852, 85758,
    206386, 206524, 54458, 3484, 196933, 110967, 229328, 124873, 63749, 112159, 232209, 53751,
    232231, 230491, 2514, 117143, 143813, 30397, 86579, 91669, 55285, 47496, 111591, 23489,
    111063, 232240, 87031, 40757, 188354, 78131, 224797, 229426, 117339, 175554, 103018, 193504,
    22735, 152417, 232261, 61715, 62613, 72944, 152489, 129739, 92780, 146445, 111858, 62752,
    232281, 232292, 112555, 232306, 63555, 112668, 232334, 232341, 112023, 232362, 232375, 219614,
    11978, 118759, 93637, 214444, 232392, 232405, 193487, 230496, 48132, 93697, 232421, 232441,
    117236, 232450, 63884, 63894, 224845, 4206, 142918, 232479, 96635, 232487, 232510, 229444,
    232518, 117376, 143074, 22768, 97508, 105355, 86064, 145864, 46459, 207455, 33009, 151735,
    63520, 37701, 54110, 4428, 37754, 232533, 4574, 32422, 232549, 71647, 41809, 62969, 107753,
    3070, 230737, 230835, 103354, 93722, 175503, 185808, 232565, 117304, 152356, 46413, 5042,
    111191, 13532, 83840, 86734, 12770, 232576, 54190, 64141, 232604, 199898, 101092, 64272,
    232611, 232628, 232643, 232658, 200116, 232682, 232701, 176030, 232710, 159325, 232734, 5348,
    225424, 232749, 232752, 232776, 165582, 64969, 5424, 232789, 232802, 217340, 225495, 232829,
    166914, 232847, 232863, 42176, 232874, 225602, 232883, 232910, 5644, 232923, 84202, 191712,
    222494, 225653, 196511, 232928, 232957, 109223, 232962, 87830, 65440, 106257, 232990, 233006,
    106285, 155469, 233009, 233036, 233044, 233057, 233082, 233092, 159850, 233116, 233132,
    233141, 200674, 139613, 143948, 142748, 51276]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [233167, 109423, 15199, 233182, 233190, 233210, 233230, 106520, 42670, 233239, 233251, 233268,
    233285, 160222, 233296, 112830, 15478, 133227, 233319, 233330, 233359, 186679, 233371, 160336,
    233383, 56396, 233398, 222782, 233420, 133316, 233434, 220363, 233447, 233466, 31110, 233480,
    233493, 233509, 233521, 130667, 6701, 233541, 78553, 140256, 233556, 113374, 140287, 233576,
    142987, 126132, 233596, 233606, 94028, 155666, 148865, 233618, 155716, 233645, 198289, 233655,
    233665, 233685, 233698, 160828, 233721, 233728, 117662, 233758, 233770, 67417, 233781, 233806,
    161140, 217772, 233822, 76486, 215433, 113960, 233835, 233840, 233870, 129240, 7296, 233877,
    89369, 233900, 67857, 233913, 233925, 140766, 118423, 233947, 184770, 134310, 233964, 183965,
    233978, 233988, 189542, 114505, 234014, 234025, 234036, 187688, 234059, 81623, 234069, 234090,
    81651, 234111, 234123, 121920, 234142, 198375, 234146, 234172, 234188, 234200, 38331, 234222,
    7904, 234227, 17696, 234243, 136198, 58019, 84719, 234261, 234287, 234297, 234313, 234326,
    99011, 234351, 18145, 184141, 58269, 212835, 58364, 99152, 234363, 234379, 183181, 171496,
    192429, 234397, 227405, 234414, 173362, 38499, 181423, 212897, 162501, 192453, 234429, 123381,
    128866, 99479, 227502, 78933, 234444, 234460, 234469, 183324, 234483, 150151, 234498, 118489,
    197191, 234516, 234536, 107001, 81771, 234547, 123403, 127788, 234569, 99675, 108450, 36301,
    227664, 49355, 234581, 234594, 162706, 234618, 234630, 178505, 234652, 104039, 234666, 69473,
    234683, 69526, 174693, 234699, 234713, 234726, 234737, 157452, 69571, 74427, 234762, 234771,
    166456, 38687, 171737, 234795, 91081, 115716, 163063, 234814, 92257, 228121, 234824, 234833,
    234852, 234867]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [12, 49891, 49425, 69906, 32208, 69921, 8147, 48, 49810, 141156, 20326, 25336, 27306, 8325,
    224039, 234883, 25377, 91126, 69992, 80414, 82796, 8418, 35648, 192632, 183658, 70158, 79676,
    185609, 32679, 39467, 189801, 39486, 138140, 171809, 20963, 77109, 439, 165451, 154037, 32277,
    198555, 190757, 70343, 9035, 33481, 26114, 60236, 79650, 123836, 8533, 49488, 52139, 526,
    198028, 218174, 143758, 22172, 25839, 75841, 52601, 116347, 49581, 123823, 229233, 136591,
    59632, 21548, 207709, 20387, 70681, 224123, 71668, 102660, 85354, 168776, 1933, 229311,
    155113, 172151, 154871, 83461, 9215, 116211, 120285, 1041, 59707, 234905, 35947, 52521, 45824,
    198066, 72489, 72523, 143781, 77879, 77083, 61465, 211345, 80891, 158259, 229289, 60108,
    224158, 110057, 52715, 21383, 9157, 2020, 234914, 21884, 3323, 53368, 120454, 61054, 37216,
    234937, 174906, 234949, 234960, 3719, 234978, 62372, 33895, 234998, 165877, 112613, 180319,
    76215, 131823, 85713, 122077, 2138, 224439, 26565, 235021, 151523, 235039, 72629, 229528,
    229353, 23393, 235045, 111000, 111471, 34219, 63779, 78071, 172106, 185933, 235056, 111554,
    158597, 105181, 146341, 225009, 62344, 107876, 235078, 77601, 194321, 105250, 107968, 108983,
    63395, 205927, 152399, 197114, 180982, 96669, 12435, 186116, 175389, 111824, 97578, 37083,
    154762, 124533, 138833, 55454, 224963, 235092, 4599, 23684, 146639, 63689, 14069, 235107,
    225193, 93903, 64293, 235131, 105757, 225335, 41997, 223735, 235136, 235163, 235172, 152820,
    235188, 198126, 139478, 235209, 106134, 235222, 132731, 65461, 174762, 65681, 42535, 235232,
    235255, 235269, 235284, 235299, 34581, 148434, 225899, 56154, 235326, 229698, 225956, 229735,
    15537, 235337, 235355, 229809, 235364, 229832, 229850, 235384, 235404, 235419, 215157, 235426,
    226333, 73676, 235451, 161017, 229923, 235462, 89189, 126724, 235480, 89344, 89386, 229983,
    235495, 57353, 78740, 230006, 155894, 235506, 75733, 220955, 174592, 76591, 235534, 24821]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [81891, 84749, 27333, 103, 179, 25521, 47595, 25397, 20583, 25509, 118929, 92979, 224048, 76928,
    51858, 20428, 70996, 70582, 25992, 70838, 192782, 77011, 189868, 235549, 52833, 21251, 151230,
    21564, 1206, 80517, 123796, 80471, 224188, 39706, 224192, 29448, 224473, 34183, 235561, 78279,
    116014, 45756, 21237, 52807, 145633, 198771, 70798, 207724, 60164, 21014, 185705, 168149,
    192827, 72407, 228894, 26181, 53232, 10388, 63052, 23051, 131554, 228330, 62035, 86321,
    175448, 130441, 22532, 86019, 109585, 228426, 32955, 41670, 224750, 54001, 2798, 224828,
    96579, 4268, 40948, 235578, 82332, 235594, 109493, 12762, 117428, 235600, 55588, 55691,
    225445, 225623, 15671, 31121, 235631, 235638, 235662, 220857, 229999, 141037, 235676, 141044]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [46, 204272, 81891, 84749, 68, 20198, 8409, 70331, 92321, 141171, 144396, 95486, 20277, 215,
    39264, 235694, 213924, 326, 20448, 338, 115930, 79240, 110230, 120445, 60260, 122291, 115907,
    75857, 36337, 59059, 8752, 39390, 1206, 123796, 230728, 75322, 151044, 60470, 92530, 151136,
    93394, 52833, 70798, 192707, 76119, 141232, 21251, 27594, 207724, 204621, 39605, 52423,
    151201, 36648, 212517, 25747, 235707, 151401, 230430, 235719, 228894, 11031, 144638, 10388,
    63052, 230460, 61941, 235740, 11797, 228330, 96968, 23351, 22555, 213686, 204805, 107801,
    4069, 235751, 235762, 5184, 235784, 235802, 235820, 235833, 235855, 235858, 7723, 165633]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [46, 81891, 27333, 192612, 103, 68, 25521, 25437, 70331, 118929, 144396, 109858, 92321, 76724,
    20198, 224050, 36337, 382, 338, 20428, 168442, 115907, 115930, 49958, 235875, 70582, 224188,
    75857, 192735, 70798, 52423, 25747, 21564, 25992, 1206, 230728, 61941, 78279, 59059, 155073,
    1394, 151136, 91304, 52833, 192707, 39605, 151201, 157613, 80471, 235707, 1739, 191196,
    230430, 235719, 228894, 11031, 53232, 10388, 46293, 138367, 119157, 22532, 109585, 117072,
    63162, 2564, 224828, 41093, 55588, 235762, 64271, 73278, 225445, 235894, 31121, 6477, 235855,
    140193, 235918, 89252, 235928, 57417, 229999, 119588, 235945]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [204272, 84749, 103, 35590, 27333, 20198, 179, 35871, 8409, 92989, 95486, 121696, 141171,
    228198, 68, 76928, 115907, 26016, 20448, 51858, 27416, 36337, 79240, 82872, 157613, 70996,
    224192, 59059, 93389, 207724, 151201, 151230, 212517, 70838, 123796, 235719, 75322, 235561,
    75857, 101683, 116768, 92530, 31722, 76119, 21251, 204621, 25747, 235875, 80517, 181993,
    86114, 151401, 151431, 11069, 63052, 230460, 61941, 11797, 131554, 228330, 62035, 75438,
    32024, 36950, 117047, 41670, 224750, 157003, 235594, 235964, 5184, 235969, 225623, 235988,
    15386, 236006, 229755, 140076, 31121, 223046, 173115, 229999, 168319, 165633, 236031]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 46, 204272, 69906, 32208, 81891, 84749, 68, 20198, 69921, 8147, 8174, 32236, 25336, 27306,
    75857, 59059, 77109, 439, 236034, 184928, 20277, 215, 8409, 70331, 20760, 224102, 32277,
    198555, 51795, 70129, 192632, 115907, 183658, 36337, 165788, 76878, 110230, 60260, 8752,
    39390, 39264, 235694, 115930, 79240, 144406, 696, 70681, 224123, 70719, 39793, 82613, 236055,
    110057, 52715, 52600, 116346, 145538, 52833, 76119, 21251, 39552, 143758, 39605, 33969, 22172,
    94467, 60100, 224150, 94605, 212080, 59705, 47631, 1058, 234905, 52423, 212517, 235705, 35308,
    151401, 154871, 175202, 83461, 230728, 75322, 236067, 62372, 236084, 13933, 107891, 234998,
    62593, 12463, 83793, 118790, 9215, 59818, 120285, 9300, 151096, 39754, 1394, 116768, 145633,
    35619, 198771, 52577, 93394, 85520, 48477, 141232, 21150, 116799, 151201, 25747, 163299,
    28637, 45824, 10285, 198066, 236099, 143781, 77879, 235719, 60603, 236115, 61941, 122105,
    146125, 11889, 96968, 185886, 137327, 213686, 33852, 29886, 146341, 12299, 236135, 37576,
    236148, 81019, 55368, 4121, 236160, 205927, 236182, 83769, 40885, 40901, 182218, 82651,
    111738, 236193, 93903, 236213, 14271, 41997, 82539, 208948, 64819, 152807, 235784, 236232,
    236254, 152853, 236261, 194650, 192956, 209062, 225633, 98501, 236279, 235802, 236295, 139920,
    236314, 236331, 235820, 236340, 235833, 236354, 236374, 236386, 236408, 236425, 235858,
    236442, 7723, 189612, 149496]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [29, 20095, 20448, 338, 8514, 115888, 165451, 154037, 104549, 102711, 72489, 72523, 145740,
    147454, 172189, 130559, 230519, 46389, 236452, 147806, 236476, 42141, 148022, 5660, 236494,
    14863]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [36317, 29, 20095, 20448, 348, 51865, 20423, 82872, 49958, 70821, 1591]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [36319, 20095, 25437, 47092, 165451, 118943, 20462, 338, 33226, 51865, 20423, 49958, 70821,
    130559, 217967, 187375, 236506, 195427]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [36317, 29, 35871, 115798, 154037, 92989, 20448, 348, 109816, 51865, 20423, 82872, 1591, 172189,
    111665, 165965, 236520, 236529]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [12, 46, 69906, 32208, 81891, 20198, 68, 47092, 8147, 69921, 25437, 20326, 184928, 69992, 59059,
    234883, 338, 224050, 25336, 144396, 25521, 213924, 92321, 183658, 36337, 75841, 118943,
    115907, 33226, 32737, 70331, 382, 20277, 215, 51795, 198555, 222338, 20963, 165451, 8514,
    8752, 49958, 145191, 109858, 110230, 35545, 8836, 115963, 33481, 70343, 151044, 224123,
    143758, 76878, 236549, 77109, 198028, 1041, 70681, 59707, 123118, 136591, 115930, 192735,
    52715, 71668, 70798, 116799, 21548, 71033, 8418, 224150, 102662, 52601, 93394, 52833, 1058,
    234905, 39605, 151079, 36648, 21564, 155113, 72523, 154871, 230728, 2138, 2619, 155073,
    151136, 94605, 192707, 52423, 151201, 70821, 25747, 217128, 45824, 236099, 72489, 83121,
    35308, 91226, 77879, 235719, 172189, 77083, 236572, 10388, 130559, 61941, 26565, 61054,
    138367, 236583, 119157, 11889, 211345, 96968, 158259, 234982, 217967, 62324, 62372, 147099,
    5026, 152455, 37109, 224963, 95396, 30618, 97701, 78279, 2976, 13681, 146639, 63689, 62981,
    59818, 1394, 145633, 35619, 198771, 1462, 91337, 52521, 26366, 39793, 39967, 10285, 235707,
    181993, 60927, 230430, 21748, 76215, 11031, 36756, 144638, 3323, 30058, 71432, 146125, 151512,
    124266, 229353, 111471, 234960, 13162, 137327, 117072, 63162, 2584, 3719, 12159, 97245,
    236601, 3861, 230519, 236148, 55368, 4121, 108983, 105289, 236182, 62593, 96669, 236614,
    182218, 41093, 141667, 55492, 72328, 12859, 87136, 55588, 235092, 29971, 37787, 72377, 158847,
    236637, 235131, 236652, 236452, 191649, 236662, 236476, 225469, 147988, 200409, 148022,
    236676, 5660, 236690, 98501, 142412, 139636, 236718, 88087, 191924, 148434, 235833, 235855,
    236354, 236374, 236729, 16383, 16441, 226521, 235918, 235480, 235928, 236742, 57353, 236763,
    78748, 165633, 149496, 236779, 24821, 235945]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [192612, 58975, 48, 82796, 27306, 74571, 48044, 32679, 138140, 51776, 35648, 8447, 80414, 20428,
    79840, 217666, 235875, 118958, 189801, 21381, 95276, 224188, 49466, 120285, 33969, 59646,
    85453, 22172, 1206, 80471, 123823, 77205, 52849, 96039, 21150, 9157, 25992, 229260, 191196,
    11019, 85742, 224536, 119151, 22538, 80891, 109585, 34219, 172106, 225009, 2764, 236792,
    236160, 217683, 124854, 235107, 236810, 236831, 236833, 223735, 225445, 155415, 81344, 236254,
    235894, 5947, 235384, 140193, 43896, 196746, 7137, 229923, 236858, 236866]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [36319, 20095, 204272, 8174, 51865, 74571, 115852, 60260, 49466, 236034, 47631, 21150, 70705,
    229260, 53368, 29014, 100811, 23444, 236084, 234998, 236340, 140193, 197803, 6681, 235858]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [36319, 8174, 115852, 82796, 74571, 48044, 173477, 58975, 20428, 79840, 168395, 115805, 48,
    8447, 224188, 135777, 49505, 21381, 85453, 77205, 172284, 136593, 49466, 168024, 74810,
    217666, 52849, 96039, 21150, 70705, 229260, 224536, 216392, 29014, 119151, 22538, 34219,
    34228, 105444, 152704, 217683, 236884, 176892, 43896, 196746, 195427]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [204272, 8174, 82796, 35648, 224102, 27306, 39264, 122291, 79240, 32277, 39390, 49504, 60260,
    20448, 60100, 110057, 123823, 61465, 72629, 107801, 236034, 120285, 21150, 21251, 33969,
    70719, 22172, 198066, 143781, 175202, 234937, 100811, 213686, 204805, 78071, 146341, 37576,
    47505, 107876, 236160, 234998, 46389, 40885, 118790, 223735, 236898, 236232, 42141, 152853,
    236340, 229923, 235858]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 204272, 69906, 32208, 84749, 68, 20198, 115798, 69921, 8147, 35871, 141156, 236034, 91126,
    75857, 25377, 20448, 76928, 27306, 95486, 179, 326, 141171, 192632, 115907, 25839, 92989,
    109816, 36337, 102383, 8409, 26016, 20277, 215, 70129, 32277, 8780, 171809, 154037, 115888,
    39390, 82872, 79641, 121696, 60260, 49467, 20790, 236921, 9035, 190757, 60470, 70681, 22172,
    165788, 9995, 439, 218174, 116211, 224123, 234905, 46220, 229233, 79240, 93389, 110057,
    102660, 48477, 207724, 59632, 236939, 35648, 60100, 71668, 116347, 212080, 59705, 76119,
    141232, 21251, 35893, 27594, 151230, 72489, 172151, 83461, 75322, 229528, 104729, 101683,
    92530, 47631, 204621, 151201, 212517, 25747, 1591, 157622, 10285, 198066, 165720, 72523,
    77859, 143781, 175202, 235719, 76215, 172189, 21884, 11069, 29237, 130559, 61941, 61465,
    23070, 228330, 211345, 234964, 117047, 137327, 158259, 213686, 236944, 4021, 111665, 236970,
    234998, 236985, 175389, 132107, 104202, 237000, 166139, 237022, 49087, 37083, 235561, 138833,
    188379, 9300, 116768, 145633, 198771, 52577, 35947, 137820, 70719, 21396, 237035, 83101,
    236099, 151401, 1739, 3229, 21748, 236115, 237050, 60618, 230460, 30058, 26565, 237062,
    235740, 11797, 234937, 75438, 11889, 32024, 237082, 234949, 116557, 237095, 182143, 237115,
    2472, 34219, 234978, 158344, 185933, 158597, 212183, 236067, 2772, 37576, 236148, 77601,
    236182, 46389, 82651, 111738, 157003, 172589, 147642, 40966, 154133, 72270, 80793, 235594,
    154762, 203453, 145873, 22055, 14069, 237122, 237139, 200283, 237162, 236452, 237174, 147806,
    237184, 152807, 148022, 106104, 196515, 225679, 236494, 237210, 237230, 109708, 79493, 65734,
    235232, 235326, 236006, 94824, 229735, 140076, 43301, 229850, 235855, 236374, 237241, 235451,
    173115, 7723, 165633, 189612, 74039, 149496, 227067, 237261, 237275]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35590, 25357, 49810, 80414, 25336, 80361, 108562, 185609, 39486, 204290, 8418, 36449, 82796,
    51858, 102654, 92384, 157613, 20524, 39467, 21166, 9159, 224194, 35544, 9215, 143758, 94467,
    21548, 85599, 80517, 49581, 123796, 172279, 39893, 85520, 53123, 21383, 70838, 85602, 86114,
    206761, 54442, 185116, 62035, 229353, 111000, 13229, 41672, 229289, 29886, 152399, 50114,
    104830, 120797, 93800, 237281, 237311, 64293, 105757, 237316, 225623, 164309, 237330, 192956,
    235988, 237353, 229809, 88584, 196716, 155894, 236031, 68282, 31299, 237368]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [36317, 29, 46, 32236, 20423, 80361, 35182, 110230, 35544, 184928, 94605, 85520, 39793, 85602,
    154676, 174906, 112281, 62246, 62372, 118790, 235820, 236442, 237381, 237399, 236031]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [46, 32236, 80414, 8418, 20760, 25336, 235694, 120445, 115930, 8752, 198555, 20658, 110230, 338,
    224150, 52715, 49581, 77083, 224439, 22555, 184928, 9215, 85520, 52833, 143758, 94467, 39793,
    45824, 35308, 77879, 3323, 96968, 23351, 235045, 112281, 29886, 230519, 12299, 62372, 236084,
    205927, 180982, 182218, 40915, 64293, 194650, 237408, 14863, 236295, 229809, 235820, 236442]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [36317, 32236, 35182, 80414, 80361, 108562, 168011, 25357, 51858, 102654, 75881, 47103, 49810,
    36449, 224194, 20659, 120307, 9159, 85599, 77214, 53427, 172279, 35544, 25478, 92384, 39528,
    39893, 85520, 53123, 39807, 85602, 221706, 154676, 54442, 229353, 54790, 13229, 41672, 163738,
    120797, 146558, 236529, 237434, 114642, 68282, 237368]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [46, 81891, 32208, 8147, 25437, 48, 192612, 47160, 32266, 20326, 39196, 109769, 165451, 25521,
    203163, 213924, 118929, 28437, 27293, 20550, 27387, 118530, 92317, 217028, 20583, 51728,
    76717, 75033, 237451, 45756, 75841, 70089, 48044, 526, 230851, 76748, 234883, 28361, 20428,
    31895, 70158, 80414, 8514, 8418, 28522, 35575, 79599, 192695, 198028, 165435, 237470, 109858,
    231912, 237029, 76762, 131088, 141284, 50900, 52470, 96039, 47347, 36648, 163231, 237476,
    224188, 79650, 229260, 36697, 79949, 188972, 237493, 39760, 9241, 3101, 70798, 52521, 168039,
    9403, 192774, 60236, 60065, 154634, 228278, 184949, 166488, 224158, 39684, 143758, 85420,
    145311, 136591, 28821, 76922, 93438, 232078, 192707, 82431, 154601, 60345, 45804, 9514,
    145370, 198771, 92458, 71668, 59733, 21548, 21564, 25992, 80471, 70582, 50020, 168272, 52715,
    1206, 21014, 92426, 224130, 151044, 47226, 155073, 192735, 224123, 94467, 110359, 93353,
    71100, 91304, 52601, 1369, 145661, 72523, 87214, 96150, 229311, 60502, 131801, 10854, 179067,
    230728, 197077, 13014, 172199, 54283, 53271, 237519, 2138, 71860, 206524, 236583, 72629,
    182264, 10502, 229538, 54509, 120473, 120491, 34062, 169001, 237534, 95323, 29044, 27830,
    155268, 156782, 30221, 229558, 184064, 188432, 116276, 116303, 109585, 158259, 111505, 34228,
    158306, 229402, 96579, 107982, 179138, 63393, 237545, 96669, 152445, 82045, 237558, 190631,
    2972, 37787, 54145, 55657, 214252, 102711, 100473, 93561, 237581, 72489, 35308, 145726, 60927,
    74902, 10106, 10901, 230422, 92841, 30037, 83503, 2119, 77083, 224536, 54361, 10388, 71134,
    172284, 237598, 71432, 151512, 94550, 232043, 1883, 237605, 33732, 101727, 11284, 154064,
    154980, 123432, 103160, 54760, 163615, 169328, 100836, 71544, 13136, 234960, 13162, 163463,
    222445, 120559, 3647, 3659, 34219, 4880, 237627, 237642, 237658, 103302, 230715, 224750,
    224763, 111564, 105194, 182200, 81026, 62412, 4206, 237666, 62516, 152349, 63387, 79912,
    131961, 237688, 4332, 132082, 224892, 33925, 117376, 225069, 186116, 144581, 237696, 167254,
    37109, 169500, 55457, 147705, 4533, 14025, 55588, 29971, 3086, 92553, 96362, 32936, 82487,
    224276, 166202, 60983, 11019, 72571, 61262, 22306, 92561, 85742, 128289, 231276, 3550, 21914,
    36791, 232375, 95329, 104975, 230888, 32024, 71516, 138927, 80891, 111471, 116996, 112202,
    185882, 36970, 117111, 231309, 63162, 112281, 55931, 3719, 237716, 168491, 158065, 63198,
    104763, 218489, 29849, 172106, 237738, 163931, 235056, 230496, 12246, 144533, 192895, 53927,
    122624, 105156, 206134, 82309, 36161, 182182, 105212, 62324, 230519, 47505, 55368, 78158,
    26834, 62418, 194321, 163708, 143584, 237754, 12390, 2837, 152380, 168405, 103473, 152455,
    237763, 229629, 12762, 55492, 4478, 64001, 169210, 191196, 53192, 27764, 30152, 54705, 237791,
    230947, 11447, 86029, 230491, 112315, 237798, 237816, 3958, 225023, 87016, 2764, 41429,
    236792, 56000, 152312, 124449, 50114, 40326, 72362, 22085, 237838, 236637, 103553, 235772,
    225143, 237845, 14126, 91768, 237863, 141742, 237877, 132191, 132192, 237901, 237906, 237931,
    64388, 225201, 235131, 237943, 232653, 232658, 237963, 197681, 49672, 14318, 237981, 237994,
    238011, 223735, 238023, 105860, 5249, 238045, 238053, 225445, 155415, 214875, 81344, 238078,
    238086, 238098, 132618, 238112, 176288, 238139, 148018, 42335, 205334, 238151, 65819, 235284,
    238164, 238176, 148423, 88087, 148434, 82546]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [42670, 101858, 148483, 144814, 130639, 235355, 238206, 238212, 122239, 66506, 238224, 6192,
    238241, 238261, 238275, 238296, 119364, 197963, 133376, 228569, 176732, 238308, 229832,
    238327, 229882, 88617, 233521, 238337, 238364, 140193, 15870, 238372, 238390, 238400, 126035,
    148566, 195092, 238425, 238444, 130118, 192272, 209663, 148700, 140343, 142987, 153145,
    238448, 238473, 218375, 82601, 238488, 238503, 92118, 238513, 238529, 238557, 88914, 43896,
    238567, 238587, 238593, 233770, 113587, 180328, 226563, 238614, 238633, 238650, 174426,
    113710, 201535, 173149, 233787, 133918, 233798, 238660, 161124, 238673, 226699, 16585, 238702,
    238708, 230804, 195445, 238732, 67805, 121872, 122850, 235480, 229952, 122271, 233877, 134180,
    233900, 184247, 238747, 161416, 238759, 187478, 211555, 129571, 238773, 16880, 231132, 57353,
    238788, 238808, 226897, 57417, 238827, 238839, 114194, 238850, 7455, 44300, 44313, 74005,
    238875, 238887, 7675, 238908, 229999, 226960, 155892, 238927, 177701, 238933, 177884, 81688,
    44784, 235676, 84727, 171226, 238945, 128778, 238972, 31430, 178030, 119674, 18109, 90463,
    219085, 106752, 171457, 227373, 238991, 213809, 31485, 178139, 239003, 103940, 239020, 239028,
    239051, 227378, 231147, 239067, 178193, 215969, 38499, 181423, 58548, 18708, 162517, 239073,
    239103, 128866, 239107, 230636, 230655, 234460, 153711, 106961, 27155, 58603, 101412, 239124,
    118493, 227612, 134995, 181579, 239143, 239166, 202821, 34998, 239169, 99641, 221360, 239197,
    99687, 239212, 101528, 239223, 35468, 230189, 239240, 230225, 216837, 107130, 239253, 180221,
    166456, 239269, 123079, 47010, 239293, 228071, 239296, 239316, 190522, 239338, 183602, 239358,
    190539, 234848, 100176]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [28282, 28288, 20148, 25303, 198458, 115805, 75818, 92366, 25460, 51669, 207110, 141156, 82191,
    165417, 27333, 32668, 31668, 35545, 123725, 93266, 51926, 224050, 358, 115878, 104145, 76724,
    20381, 450, 141191, 183658, 32679, 49948, 9157, 8795, 92339, 8402, 32733, 82778, 231198,
    79629, 47111, 81943, 224109, 156673, 190985, 142680, 95823, 8447, 168346, 76952, 189801,
    230865, 8908, 76964, 8836, 36605, 29113, 110044, 39467, 135777, 1432, 959, 224192, 51840,
    138209, 82857, 100293, 52268, 228198, 85120, 1378, 21422, 123798, 228241, 137068, 31838,
    39643, 239361, 31965, 95133, 110307, 21288, 70838, 26369, 35672, 216256, 47991, 60108, 52685,
    95254, 102660, 91335, 33973, 203377, 52244, 22233, 129899, 239380, 116211, 33286, 9306, 21364,
    1462, 27698, 8953, 95268, 138164, 224175, 59893, 91190, 50158, 3273, 151966, 156924, 146101,
    204188, 146209, 217295, 230897, 224409, 2564, 72093, 4000, 194359, 104850, 224973, 185991,
    110294, 21340, 47204, 120076, 151327, 85354, 172136, 60779, 137133, 4818, 141272, 239396,
    53232, 3315, 196999, 128405, 82439, 53001, 138328, 110420, 239414, 116429, 231327, 94530,
    116440, 151542, 154954, 146933, 224248, 172311, 181935, 163347, 197088, 138022, 83610, 117131,
    228424, 79977, 94244, 4871, 82019, 2684, 183742, 224773, 30469, 239427, 33860, 191283, 27901,
    40720, 87306, 111640, 199294, 239452, 108983, 4251, 152385, 4268, 234999, 117401, 129739,
    231022, 27642, 87132, 224986, 224685, 239466, 224712, 131120, 59626, 1625, 72407, 74884,
    77424, 181939, 131176, 25899, 137233, 213481, 72579, 29207, 110638, 22372, 122313, 46293,
    145853, 172001, 29014, 21939, 224340, 146234, 11891, 124282, 81974, 54690, 234949, 172095,
    29760, 3597, 122602, 184850, 239487, 116633, 83661, 105081, 216906, 179114, 172565, 47787,
    143852, 23536, 13343, 138712, 239502, 105267, 239514, 30542, 77704, 2892, 206678, 55482,
    121834, 63625, 231354, 169161, 55628, 158836, 239522, 97872, 181073, 239541, 214629, 164159,
    231035, 239561, 73278, 239579, 239584, 109667, 108210, 225623, 231054, 229793, 239606, 133363,
    125805, 226260, 27991, 6491, 143319, 56688, 142490, 239616, 153108, 126080, 192343, 239633,
    239654, 149069, 216670, 149096, 239676, 226534, 67357, 7163, 239681, 89189, 239700, 239715,
    57292, 228666, 67909, 89463, 114170, 73994, 78740, 239732, 190914, 239756, 202110, 234261,
    90336, 227286, 239770, 229064, 231154, 106865, 227440, 188877, 192442, 239784, 230147, 239807,
    239823, 197189, 239825, 239849, 239857, 108450, 239880, 162991, 231394, 239897, 39146]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [51547, 20095, 26, 79182, 20237, 204097, 224017, 211153, 28551, 8619, 239914, 39264, 231291,
    8395, 50917, 123743, 274, 21396, 145563, 173706, 179336, 122668, 83968, 36564, 9230, 9151,
    154815, 96062, 109983, 206739, 77615, 41605, 83957, 75986, 223834, 198813, 21685, 59646, 1077,
    77146, 27533, 183688, 151913, 239922, 199465, 53330, 40120, 217985, 104675, 193487, 48143,
    203627, 62394, 83221, 107916, 239942, 32570, 87367, 239960, 226285, 15809, 239976, 239989,
    193031, 126386, 226514, 128610, 160908, 174398, 130183, 134685, 50662, 240009, 227566, 240022,
    183574]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [20116, 240040, 199, 31729, 49466, 69966, 51776, 150798, 321, 8325, 69992, 8548, 274, 32879,
    115907, 206333, 408, 108589, 240053, 168024, 8395, 110111, 32700, 31884, 50748, 32766, 95843,
    8752, 240068, 240080, 59516, 49796, 123758, 20963, 36608, 20646, 50771, 198593, 240100, 45977,
    240127, 213089, 240130, 152489, 20953, 36522, 104416, 52745, 844, 39808, 144437, 28964,
    138370, 240158, 240160, 158303, 105220, 37069, 63689, 224072, 1041, 31803, 240179, 240192,
    166636, 224238, 216298, 156851, 83460, 229475, 240212, 85758, 189200, 30069, 174906, 110772,
    240230, 240244, 230737, 124865, 2472, 230835, 2670, 12224, 23475, 193487, 240266, 188355,
    63884, 40799, 240285, 40894, 193273, 239942, 54190, 62969, 164087, 158936, 240297, 139907,
    180707, 236884, 42992, 240316, 240333, 240339, 148581, 240355, 240377, 165633, 165675, 240397,
    8023, 240009, 210588, 178546]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [20095, 26, 68, 35160, 240040, 49466, 79182, 51776, 69992, 8548, 32879, 25452, 204097, 240053,
    28551, 145124, 168024, 50748, 224017, 240413, 20963, 59516, 123758, 145563, 190993, 204606,
    20646, 28964, 152489, 240100, 36522, 48504, 21396, 45977, 96062, 109983, 240130, 199465,
    40801, 62969, 63689, 206333, 198516, 32766, 36564, 50917, 21685, 1568, 154815, 240179, 1077,
    77146, 216298, 84936, 83460, 240212, 206739, 240419, 30069, 110772, 122427, 29265, 181733,
    147510, 23475, 240433, 197633, 143646, 151626, 152302, 40799, 40894, 240462, 41102, 239942,
    54190, 83957, 240339, 239976, 240377, 126386, 128610, 165633, 165675, 240397, 190960, 8023,
    240009, 240022, 227754]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [51547, 8098, 224017, 69992, 199, 79182, 162, 168024, 204097, 249, 74615, 70026, 51776, 82796,
    8619, 8325, 20963, 32700, 8395, 95843, 240476, 123758, 20953, 104416, 36608, 274, 52745,
    21396, 145563, 158015, 217501, 20646, 36564, 50917, 21685, 1568, 9151, 45977, 96062, 144433,
    173706, 240244, 77615, 37068, 87367, 63689, 83957, 116028, 9230, 230682, 59646, 38876, 1077,
    120041, 240489, 52186, 166636, 224238, 183688, 199465, 240212, 85758, 46057, 203569, 3484,
    29265, 26666, 11311, 230737, 124865, 230756, 34300, 193487, 203627, 83199, 239942, 54190,
    41605, 229641, 218576, 180707, 240316, 240339, 240500, 240516, 160908, 240541, 240397, 240009,
    115230, 227336, 227566, 183574, 185568, 240557]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [14, 20104, 115805, 47092, 74517, 69966, 58975, 69921, 207110, 154036, 85, 74571, 25336, 84759,
    158, 118658, 115907, 31729, 79184, 51926, 79840, 32700, 224050, 49466, 51776, 183658, 50744,
    70004, 69981, 69992, 338, 408, 168024, 8313, 20953, 8548, 92339, 32766, 156681, 150798, 74716,
    138140, 121987, 189801, 8752, 222338, 143462, 217666, 35545, 93017, 217104, 8836, 144396,
    39467, 52111, 713, 135777, 222367, 123758, 33481, 165694, 224035, 74605, 115930, 20646, 79334,
    137789, 204606, 142680, 1058, 91337, 39605, 52423, 59893, 144437, 71033, 168436, 60125, 59627,
    168346, 85469, 60131, 33204, 240127, 197456, 1739, 213352, 102401, 151177, 93394, 21381,
    52745, 151079, 20890, 230411, 72407, 45824, 155113, 216298, 21748, 75299, 61941, 110772,
    213378, 8447, 33286, 1041, 80262, 70879, 151136, 102662, 234905, 1462, 25747, 138370, 236099,
    60829, 77859, 154871, 181939, 77205, 236572, 29207, 71302, 116429, 74782, 189229, 11889,
    124865, 240158, 228980, 234978, 63866, 235078, 142918, 121549, 103022, 224963, 78279, 217683,
    63689, 124854, 74810, 96186, 116226, 21360, 205881, 1432, 166506, 230682, 52833, 8939, 35634,
    21288, 32791, 71784, 91226, 72536, 232198, 77879, 141270, 76215, 53140, 234914, 11031, 3323,
    172248, 130559, 61054, 182021, 29014, 119151, 124266, 219614, 211345, 97006, 63118, 240568,
    22538, 37360, 3597, 117074, 83618, 142301, 3672, 12159, 91669, 23475, 48132, 232421, 22615,
    62372, 185808, 102999, 105220, 63884, 179311, 4135, 122143, 240285, 236182, 5026, 22735,
    62613, 182218, 5042, 240586, 152489, 129739, 111738, 100985, 54110, 12770, 4574, 231348,
    97701, 235092, 62969, 64141, 236810, 240595, 239522, 64271, 218583, 236831, 236833, 176030,
    159162, 240611, 225428, 232749, 176162, 225469, 240624, 232874, 34529, 198126, 236676, 222494,
    240641, 159955, 240671, 240682, 106472, 233230, 240701, 240704, 240724, 236884, 240333,
    240743, 145064, 136399, 6701, 78553, 209631, 126080, 233606, 240754, 196746, 113557, 226621,
    240783, 143411, 170957, 235918, 137702, 235928, 16740, 89369, 233925, 84562, 234036, 177556,
    187688, 165633, 81623, 75733, 165675, 240787, 44803]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [198458, 25303, 27333, 115852, 25460, 27315, 173477, 321, 25322, 8325, 31884, 108589, 358,
    228194, 8395, 32679, 82191, 141191, 32733, 240068, 110044, 31668, 81943, 76724, 85120, 51840,
    36605, 26369, 52323, 70026, 231878, 145279, 9157, 138164, 123798, 31838, 39643, 213004, 82019,
    59123, 60108, 52685, 47204, 47726, 31803, 39840, 59587, 33973, 240814, 203377, 172136, 50158,
    199024, 229475, 53232, 230446, 46293, 145853, 116440, 11349, 11978, 79977, 4871, 240826,
    55195, 62560, 112384, 4251, 4268, 234999, 72917, 232518, 2892, 95386, 32422, 71647, 199898,
    73278, 239579, 240833, 240859, 229793, 56688, 240866, 135623, 239706, 57292]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [36319, 84748, 173477, 25303, 8174, 68, 249, 115852, 25460, 215, 59107, 79672, 168075, 32252,
    38863, 31884, 231903, 82796, 196325, 26369, 70491, 8395, 85120, 70343, 116331, 1139, 39781,
    31838, 39643, 144638, 2944, 8252, 59123, 52849, 1184, 95276, 11069, 138367, 119157, 54888,
    232240, 21614, 232518, 12859, 152704, 71633, 3070, 240883, 31110, 240905, 16441, 195427]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [36319, 84748, 173477, 25322, 68, 249, 115852, 25460, 141191, 79672, 110044, 85120, 196325,
    32733, 31884, 240922, 190993, 39643, 358, 79325, 31838, 60432, 80241, 138280, 144638, 2944,
    192668, 8252, 59123, 52685, 116331, 1139, 47726, 52849, 50140, 229475, 199465, 122496, 119157,
    240928, 4268, 21614, 240945, 152704, 169193, 240859, 240883, 56688, 192225, 240973, 135605,
    16441, 128610]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [27333, 25303, 32252, 115852, 68, 231903, 82796, 215, 249, 184928, 92321, 79672, 8252, 35648,
    32679, 228194, 8395, 76724, 196325, 60432, 231878, 38863, 79325, 110230, 26369, 145191, 1139,
    39840, 39781, 33973, 95276, 9157, 168075, 123798, 123823, 144638, 96968, 232240, 72377, 70026,
    59123, 240068, 70343, 1394, 28727, 52849, 59646, 229475, 53232, 194401, 128407, 71287, 46293,
    138367, 145853, 119157, 11978, 240826, 193487, 62344, 55323, 40757, 232565, 83788, 232518,
    225079, 32422, 232549, 152704, 71647, 3070, 235107, 73278, 5660, 236718, 31110, 233509, 16441]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [20095, 240040, 20116, 35160, 115805, 58975, 68, 28305, 49466, 27315, 25460, 348, 74571, 154036,
    51776, 27333, 35545, 25322, 25336, 358, 32700, 82191, 207110, 115907, 8548, 115878, 115930,
    50748, 104145, 69992, 450, 165417, 224050, 69980, 32879, 28351, 8402, 168024, 85120, 20646,
    82772, 32733, 240413, 81943, 51839, 144396, 32766, 75818, 192668, 93266, 121987, 52111, 47111,
    93017, 240080, 77021, 9995, 95843, 8752, 156681, 141191, 713, 8836, 59516, 110044, 204606,
    173477, 49948, 50771, 8795, 211176, 142680, 231980, 28964, 52244, 206333, 217666, 76952,
    123798, 39643, 197456, 59923, 52323, 82682, 93290, 1378, 168346, 31838, 35918, 8447, 135777,
    36522, 91337, 203377, 51840, 39467, 240053, 240100, 1041, 9534, 138209, 79334, 218202, 27698,
    39605, 32791, 82857, 76964, 9698, 61189, 45824, 198064, 40801, 112384, 152489, 52685, 213352,
    47726, 102401, 31803, 8939, 36605, 21252, 1462, 59626, 218187, 72407, 236099, 239396, 151966,
    129899, 239414, 240978, 110772, 119001, 77543, 124865, 11349, 63118, 23475, 63866, 152302,
    96562, 108983, 4251, 208214, 240462, 194359, 55628, 217683, 63689, 74810, 102662, 230682,
    59587, 123882, 151079, 21422, 240179, 50158, 74884, 137133, 216298, 71784, 141272, 75299,
    230446, 3323, 236572, 171979, 110638, 240419, 110420, 172248, 122313, 30069, 61066, 23051,
    79899, 151542, 116468, 23143, 241002, 41639, 47367, 86856, 110967, 146992, 217295, 224409,
    11889, 86336, 85973, 107769, 54690, 22532, 54811, 240928, 29760, 21955, 86954, 46129, 197633,
    55195, 224773, 239427, 111644, 54079, 143632, 2892, 40894, 240586, 193273, 206678, 121834,
    95386, 87132, 63625, 4574, 224681, 208248, 169193, 62969, 236810, 241011, 158915, 240595,
    241036, 158936, 239522, 225428, 240833, 241049, 240641, 240516, 27991, 56688, 241060, 241075,
    192225, 126080, 241103, 240377, 118405, 149096, 239676, 135605, 144011, 16441, 128610, 73743,
    135623, 240783, 241116, 241120, 170957, 235918, 215454, 241141, 165633, 81623, 165675, 236030,
    134675, 44724, 240009, 109308, 81771, 241160, 241171, 239857, 19285, 178546, 239880, 241185]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [20148, 28282, 198458, 8252, 35173, 45712, 123725, 76640, 52030, 59950, 145124, 228194, 8908,
    129739, 169161, 93308, 48504, 70679, 151327, 1568, 137068, 110111, 199465, 116408, 240433,
    32668, 25382, 130371, 47204, 1537, 39790, 9151, 9157, 28873, 190993, 53232, 172001, 71976,
    40646, 204872, 4268, 77704, 41102, 224973, 27642, 231354, 232558, 64071, 240297, 126386,
    241210, 34790, 17677, 34941]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [36319, 14, 74517, 115837, 118658, 79184, 69921, 69966, 20953, 74605, 33481, 47092, 79840,
    143462, 8252, 215, 59123, 190993, 144638, 199465, 11130, 213378, 116331, 1058, 28873, 110111,
    138280, 197067, 61941, 224303, 122496, 71302, 26604, 189229, 48132, 232421, 105220, 142918,
    21614, 62613, 224973, 152704, 240973, 84562, 34790, 241227]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [28282, 74517, 69966, 8252, 115837, 35173, 123725, 76640, 20945, 74605, 52030, 241235, 59950,
    20714, 79840, 26033, 48504, 169161, 49796, 163264, 70679, 190993, 167289, 199465, 241248,
    240433, 32668, 25382, 26055, 52849, 1058, 39790, 9157, 28873, 193252, 110111, 108902, 74922,
    131396, 77879, 228370, 95306, 144638, 197067, 2167, 61941, 224303, 122496, 26604, 189229,
    39944, 232421, 204872, 191365, 105289, 77704, 41102, 241278, 232558, 213378, 64071, 240297,
    66826, 215438, 84562, 241287, 34790, 241227, 217654, 34941, 234483]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [28282, 74517, 198458, 25303, 69966, 69921, 118658, 228194, 20953, 74605, 26369, 59123, 189801,
    154502, 137068, 224973, 169161, 49796, 138370, 105220, 213378, 32668, 25382, 123758, 47204,
    33286, 9157, 190993, 110111, 131352, 224230, 131396, 77879, 229475, 53232, 137233, 197067,
    61941, 189229, 81974, 48132, 232421, 239502, 4268, 77704, 240297, 240355, 182858, 84562,
    187688, 234483, 197189, 69311, 241308, 241323]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [69906, 25303, 198458, 74517, 69966, 69921, 75818, 92366, 158, 27333, 69992, 199, 141156, 32700,
    231878, 70026, 70004, 31668, 51669, 224050, 51926, 183658, 249, 82796, 32679, 20953, 118658,
    76724, 8395, 39486, 240080, 108589, 8325, 228198, 138140, 154502, 49796, 95823, 92339, 189801,
    20646, 59555, 20963, 47111, 231198, 217105, 222367, 240476, 118545, 123758, 168346, 29113,
    110044, 123836, 95843, 39467, 104416, 198663, 168436, 224039, 20565, 637, 183669, 76952,
    235549, 70628, 50771, 85469, 123798, 26114, 110403, 79271, 36522, 70838, 165783, 59893, 36608,
    241331, 52186, 102660, 52745, 95276, 9157, 21422, 174729, 1432, 230682, 35634, 8953, 45977,
    168075, 60131, 82937, 144437, 33629, 100293, 45824, 122519, 60108, 1041, 8939, 59627, 33973,
    59646, 85354, 138370, 50158, 61881, 53232, 29575, 241352, 41236, 46089, 232122, 96165, 230478,
    2514, 212165, 105220, 224973, 224986, 180315, 116211, 33286, 102401, 120076, 70961, 28964,
    3142, 107574, 230364, 100647, 229475, 230446, 61054, 235021, 46293, 189229, 54458, 241375,
    53061, 241385, 224340, 196933, 47672, 86856, 27861, 229328, 124865, 11349, 224473, 130441,
    241403, 172095, 102914, 230835, 228426, 79977, 33824, 194269, 2684, 102981, 193487, 62344,
    120742, 62372, 55323, 111644, 63884, 224828, 83238, 108983, 4268, 193504, 22735, 97393,
    229444, 152489, 129739, 23684, 54190, 63689, 39781, 74884, 166636, 224238, 72536, 4818, 76215,
    21803, 72579, 85758, 196999, 236572, 128405, 156924, 224447, 130559, 131554, 174906, 145853,
    110899, 3484, 204745, 194247, 22443, 21939, 111269, 172311, 45882, 240230, 241414, 241430,
    146254, 219614, 72697, 211345, 124282, 240568, 181535, 13175, 229364, 229598, 4871, 124353,
    224994, 175473, 55195, 239427, 48979, 175503, 62560, 152399, 197114, 77704, 2892, 193273,
    231348, 87136, 235092, 199898, 225193, 232701, 176030, 73278, 239579, 241454, 225424, 241466,
    229656, 235163, 240624, 232874, 225602, 34529, 157048, 235209, 236676, 5660, 65237, 125346,
    240671, 231055, 220251, 139907, 229793, 229809, 180707, 240500, 233447, 230574, 15747, 226260,
    31121, 6491, 205457, 43932, 16412, 140583, 241479, 226621, 73743, 215433, 170965, 89189,
    126724, 89252, 121901, 89344, 79525, 57292, 114107, 67909, 73994, 241498, 78740, 76591, 17747,
    136198, 240397, 24821, 234261, 90314, 230059, 241509, 227336, 18426, 241530, 171481, 227440,
    188877, 68987, 115274, 234429, 241548, 230147, 241558, 18851, 239823, 241572, 81771, 239849,
    19104, 108450, 241591, 227724, 39132, 31631, 69617, 228123, 156380, 240557, 241612]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [51547, 28282, 28288, 179, 25460, 74615, 204097, 92979, 104145, 32668, 79182, 358, 224109,
    51840, 156673, 229171, 192632, 118958, 95805, 49948, 959, 224017, 217501, 31965, 224072,
    144406, 168776, 70468, 230696, 137068, 118263, 70111, 36564, 142680, 76964, 228241, 59923,
    52323, 91190, 120456, 224409, 77615, 95133, 32733, 85120, 21340, 47204, 95254, 166506, 21685,
    21396, 1077, 29448, 53001, 189313, 241620, 146209, 197088, 217295, 83610, 199294, 228361,
    110294, 59818, 9306, 70679, 131120, 38876, 82857, 80812, 172136, 183688, 3273, 131176, 138275,
    3315, 29207, 173921, 203569, 224248, 131485, 120028, 71474, 86299, 11311, 123968, 11891,
    86321, 81974, 54811, 3597, 179118, 158588, 62300, 72135, 224488, 146341, 33860, 23536, 111607,
    231022, 55482, 51083, 241634, 169161, 41605, 158836, 63018, 218576, 207230, 230773, 160908,
    241654, 89463, 226891, 227236, 127207, 115230, 18639, 241665, 100074, 231394, 228137, 228858]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [14, 20104, 32252, 20198, 207110, 79184, 84759, 31729, 231903, 59059, 150798, 85, 38863, 118958,
    115907, 25336, 192632, 156673, 27306, 118263, 8313, 74716, 120430, 8752, 49958, 70343, 338,
    115930, 450, 33481, 8836, 198066, 35545, 8254, 144396, 77109, 8548, 240068, 120285, 142680,
    70811, 70468, 39953, 155113, 95133, 1139, 145398, 32791, 25747, 230411, 60829, 77859, 77879,
    141380, 29207, 61941, 151275, 76260, 11891, 2564, 63866, 232240, 78279, 36564, 151136, 52833,
    52935, 234905, 21381, 20890, 156851, 232198, 77205, 234914, 135951, 3323, 232018, 124266,
    11978, 3672, 146341, 107876, 77615, 142918, 234998, 241695, 103018, 5042, 184636, 141667,
    4566, 51083, 32422, 194386, 232549, 71647, 218257, 83911, 64141, 64271, 105757, 241696,
    214916, 241712, 98848, 31110, 233493, 233509, 196746, 226521, 7137, 67417, 235918, 235928,
    233913, 220857, 187688, 58079]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [20104, 115805, 25765, 27315, 25460, 207110, 35545, 49466, 104145, 79184, 32668, 154036, 168024,
    31729, 25399, 74571, 358, 25336, 8548, 32766, 115907, 150798, 224109, 82191, 8402, 85310,
    156673, 206333, 85120, 450, 8752, 145279, 959, 51776, 338, 32733, 408, 51840, 171805, 118263,
    20381, 33481, 137068, 224072, 8447, 135777, 8836, 32791, 230696, 240127, 203377, 52323, 31965,
    61941, 154998, 224409, 2564, 72917, 95133, 28857, 240068, 47204, 21237, 142680, 145398, 39808,
    59923, 239361, 36539, 91190, 213089, 150976, 155113, 60829, 22233, 141380, 54567, 241620,
    240158, 213004, 3672, 63866, 40720, 199294, 234999, 194359, 224681, 217683, 110294, 52685,
    95254, 39840, 1462, 21288, 172136, 137133, 156851, 83460, 77879, 181939, 3323, 29207, 116429,
    110772, 146933, 146209, 47367, 77543, 10268, 163347, 197088, 217295, 124266, 11889, 54690,
    11978, 3597, 82019, 179114, 241730, 224773, 23536, 152417, 5042, 78279, 194390, 197627,
    169161, 64141, 125011, 236810, 236831, 241696, 125445, 236884, 240333, 133457, 145064, 143319,
    241750, 56688, 241768, 160908, 135623, 235918, 239700, 187688, 165633, 165675, 234483, 197189,
    234536, 49354, 99777, 241665]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [28288, 20104, 32252, 25765, 103, 179, 207110, 32668, 79184, 92979, 25399, 31729, 49810, 25336,
    38863, 206333, 27306, 74615, 192632, 217501, 120430, 79347, 33481, 70111, 79676, 116014,
    51840, 1139, 118263, 20387, 52807, 151327, 38876, 168776, 221541, 224409, 8254, 74716, 184413,
    120285, 224192, 33330, 59974, 155113, 36564, 47204, 60468, 21237, 52699, 166506, 70811, 21383,
    118161, 32791, 108597, 108810, 231984, 120456, 48796, 189313, 54567, 120028, 123968, 34183,
    229289, 234998, 22890, 37754, 78279, 224681, 71647, 218257, 83911, 95254, 21364, 93048, 70681,
    39840, 230393, 80517, 29448, 28651, 172136, 142250, 151832, 60829, 2026, 138275, 234914,
    10346, 3323, 241779, 131485, 71474, 110967, 121495, 11311, 124266, 86321, 34171, 3672, 32955,
    179114, 185933, 48132, 54001, 224773, 105181, 146341, 23536, 111607, 77601, 158638, 152417,
    103456, 46389, 5042, 51083, 62969, 41605, 218576, 5348, 225623, 229850, 235404, 241768,
    160908, 16452, 76515, 235495, 220857, 230592, 187688, 227236, 58079, 241795, 121316, 45152,
    234536, 221429, 234652, 100078, 228097]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [204272, 69906, 84749, 69921, 35871, 49810, 35590, 47160, 32266, 141156, 39198, 76651, 154037,
    179, 28389, 92989, 326, 199, 219215, 51732, 8313, 81936, 70111, 28406, 25509, 20546, 38863,
    115879, 489, 116014, 25839, 211191, 108562, 49488, 8497, 8254, 25377, 235, 51858, 70181,
    82796, 79676, 115888, 35648, 163144, 241813, 211153, 80389, 218174, 20565, 620, 121696, 59434,
    91337, 1556, 116154, 217486, 79334, 21364, 39893, 27594, 118161, 60236, 85602, 241839, 231955,
    60430, 241847, 163261, 224194, 180794, 9458, 52699, 30015, 35947, 207724, 92725, 230393,
    189860, 79650, 181727, 70856, 28820, 32919, 102758, 60108, 39862, 22172, 9698, 229233, 1245,
    241868, 95944, 228279, 70668, 145405, 204621, 80539, 28651, 71198, 21656, 50020, 145633,
    93048, 102660, 52935, 59632, 151230, 70838, 80517, 70996, 9514, 25634, 110057, 123796, 241880,
    60164, 1104, 60470, 213352, 101683, 93389, 70681, 33969, 21349, 49559, 145470, 31722, 116347,
    198663, 116243, 72489, 230348, 167188, 1933, 32500, 93563, 145705, 180388, 13014, 206386,
    207002, 241892, 29237, 224439, 13039, 173920, 75322, 122503, 71860, 241913, 229097, 123893,
    189229, 229528, 241931, 50220, 79387, 241936, 128261, 230377, 166550, 33732, 10234, 30221,
    100326, 120028, 116303, 123432, 111296, 230478, 62035, 211345, 96419, 54790, 172496, 229364,
    111564, 54001, 105181, 241959, 63840, 204879, 77601, 241983, 104804, 97554, 80793, 138809,
    241999, 145927, 100706, 104549, 131803, 138475, 151871, 72523, 175202, 183692, 3229, 242004,
    26152, 40028, 77214, 242028, 54361, 237050, 128405, 60618, 10404, 229511, 230452, 41223,
    138267, 30125, 61465, 54442, 3509, 232043, 228330, 110951, 27828, 166717, 40562, 241414,
    229558, 119034, 86367, 231453, 179277, 163577, 229353, 54713, 94232, 172066, 240936, 135881,
    242036, 242061, 91642, 136962, 234978, 158344, 55050, 91650, 86566, 237738, 102981, 22592,
    230496, 105156, 46143, 82309, 229414, 3994, 4000, 55323, 232450, 13343, 235078, 62412, 158638,
    4135, 77639, 36002, 4180, 224828, 117289, 107982, 242068, 62586, 4334, 111168, 242082, 62687,
    132107, 128391, 49035, 12663, 235594, 203453, 219520, 242107, 155146, 3253, 145750, 131176,
    242120, 79886, 129720, 242133, 22348, 206761, 3461, 74949, 48796, 120688, 2355, 224317,
    185116, 194101, 11923, 85989, 32024, 100811, 234949, 29718, 23385, 35339, 84995, 12012, 34121,
    54811, 111000, 71544, 228969, 93637, 112253, 83661, 63162, 242158, 29782, 229289, 86941,
    100936, 33848, 185933, 37494, 55096, 21954, 26792, 2712, 53927, 242162, 185799, 4021, 55345,
    83199, 51379, 4206, 147588, 105250, 206164, 242183, 2837, 12429, 62518, 123666, 242195, 61700,
    63387, 232162, 236970, 103456, 147168, 242208, 46389, 12435, 222382, 40915, 111738, 147642,
    40948, 169632, 242239, 179016, 86114, 83546, 61066, 61530, 124873, 86335, 103177, 144212,
    135434, 237619, 131837, 12193, 224645, 240266, 63295, 2764, 143844, 104248, 152385, 50114,
    117318, 104822, 242251, 151666, 147220, 169451, 14069, 164037, 64141, 242261, 232604, 242287,
    214582, 242288, 241011, 125062, 35764, 73129, 64293, 242313, 219183, 144336, 237139, 225247,
    5184, 225280, 41929, 242326, 73253, 242347, 242360, 242371, 242395, 205217, 143694, 190652,
    242405, 167439, 242426, 242446, 242462, 242473, 236448, 165933, 159444, 147923, 239591,
    225623, 164309, 220089, 237330, 242480, 242508, 242516, 42376, 242537, 159669, 174762, 242546,
    242565, 242582, 79493, 235232, 196572]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [233132, 176464, 98801, 225820, 242606, 242619, 160194, 211987, 242636, 235318, 229726, 242641,
    242665, 181242, 66232, 211453, 242685, 242699, 133227, 170346, 233330, 66265, 229735, 242714,
    125690, 226035, 229755, 242729, 226062, 15554, 242737, 242757, 176681, 242780, 242796, 242815,
    233385, 197772, 56388, 242826, 6159, 56438, 88521, 242844, 113050, 122742, 94901, 84338,
    242855, 242875, 242885, 125913, 240741, 56562, 81518, 31121, 235386, 242909, 136891, 143995,
    242926, 242938, 43714, 235662, 242949, 242973, 161017, 126556, 242986, 187389, 183842, 242995,
    170862, 113890, 195401, 231608, 182834, 243015, 243025, 182858, 243046, 243065, 243078,
    118436, 195598, 218909, 182964, 243094, 243115, 164878, 44180, 243122, 210077, 7550, 243150,
    243163, 47881, 114505, 243179, 57797, 230006, 7705, 243199, 114562, 119524, 243200, 243223,
    234111, 236031, 243242, 243253, 243279, 243286, 243299, 49220, 243315, 17440, 114687, 68282,
    243337, 243349, 127073, 227121, 243364, 243377, 243403, 243416, 68360, 243436, 234200, 243450,
    202093, 17971, 165057, 58179, 213235, 162046, 243462, 243481, 196767, 101881, 243497, 243510,
    227296, 184141, 58269, 99113, 18202, 243529, 167747, 221171, 229046, 243539, 243560, 230100,
    31508, 243582, 241795, 243597, 243612, 243624, 243634, 190399, 243653, 115241, 243664, 202619,
    243688, 117967, 46846, 24887, 243698, 106934, 230147, 241558, 27155, 69177, 24919, 202724,
    196827, 196085, 122990, 165327, 118907, 243725, 115407, 127788, 243741, 243757, 239197,
    243775, 221429, 115458, 115489, 162706, 227772, 180134, 127818, 104035, 107181, 243791,
    234666, 243799, 19481, 227893, 197918, 185318, 243816, 157432, 19632, 243824, 38671, 243849,
    234722, 171692, 228002]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [28280, 8098, 8134, 74517, 25460, 47103, 25576, 32668, 198458, 74615, 20104, 20326, 224017,
    33431, 103, 92366, 70026, 49467, 32303, 154320, 95172, 76928, 198008, 75032, 59279, 228198,
    123743, 79600, 26313, 192632, 185609, 27470, 21381, 33493, 20945, 70320, 28511, 224072, 82800,
    184927, 20405, 118533, 20755, 142163, 138151, 21530, 217501, 36449, 102840, 71702, 39467,
    193427, 85150, 145690, 20790, 151327, 28743, 60060, 189801, 120307, 166506, 243857, 224190,
    59198, 45811, 38807, 60327, 93086, 76724, 70450, 168832, 38876, 1204, 93423, 36751, 59923,
    205900, 243881, 32450, 49551, 198682, 1681, 25992, 51459, 221586, 85562, 79369, 21204, 145679,
    224158, 71670, 237029, 94471, 203395, 243898, 185767, 46057, 175290, 36564, 59812, 1041,
    52470, 21158, 21396, 128304, 168075, 145002, 108597, 75927, 230820, 207164, 104187, 50039,
    229116, 2398, 94654, 146947, 222413, 169299, 173883, 36950, 37359, 243909, 243920, 132082,
    175379, 41049, 110294, 47204, 104606, 36605, 116062, 168776, 224266, 100457, 60799, 175408,
    10996, 158191, 231821, 147472, 171978, 173752, 39924, 71302, 131554, 234929, 231465, 243941,
    135335, 1883, 71914, 11206, 224328, 163399, 243953, 131466, 96165, 224365, 10718, 11913,
    175448, 55883, 11962, 30277, 224573, 229390, 34244, 224488, 63822, 158597, 30469, 225009,
    2798, 62373, 111607, 40757, 124476, 36027, 4251, 50285, 40866, 23592, 179034, 138998, 109473,
    104847, 102156, 105328, 13544, 40978, 224932, 36036, 81159, 71590, 52914, 45976, 52903,
    168149, 3142, 169217, 243970, 166202, 224422, 85643, 146095, 151431, 131231, 154676, 222713,
    243987, 214091, 119105, 53024, 151561, 75393, 191240, 79398, 142271, 118712, 224448, 185405,
    93611, 104975, 81975, 163432, 105000, 112231, 137325, 105080, 41656, 244000, 3719, 124701,
    169618, 193372, 244017, 86954, 3928, 143824, 30510, 120742, 152297, 40334, 158674, 225069,
    124788, 23624, 244036, 169431, 122180, 86747, 145882, 138818, 231525, 244059, 235964, 244069,
    142396, 219870, 98067, 244087, 73287, 101153, 238050, 159377, 244096, 225445, 231584, 225899,
    244116, 228500, 170317, 244137, 112850, 228520, 226075, 24276, 229850, 176762, 15804, 244146,
    201260, 233655, 190163, 180337, 174479, 244168, 89474, 244184, 244202, 244210, 244229, 179748,
    179779, 149370, 230025, 226981, 244249, 168334, 244271, 222092, 187830, 227076, 153551, 90089,
    161854, 68339, 92666, 115117, 103858, 231680, 227359, 178052, 231708, 18452, 244280, 244303,
    244311, 183324, 38598, 244326, 244337, 234583, 230189, 244353, 244383, 244397, 153803, 227944,
    178688]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [69881, 29, 20088, 20304, 192675, 76687, 82191, 79599, 244405, 104453, 244424, 235694, 231801,
    249, 70695, 20381, 25488, 1462, 1493, 21304, 112598, 40382, 199730, 33286, 203340, 198813,
    91357, 52508, 70969, 207409, 96669, 197675, 124823, 228224, 1576, 9151, 91495, 21548, 185687,
    28776, 59887, 145722, 10378, 85867, 244432, 40507, 244448, 102079, 91441, 224845, 142925,
    152473, 100984, 77335, 83294, 151688, 152580, 208601, 43599, 244468, 244491, 80342, 244507,
    17273, 227007, 177667, 244522, 89936, 244528, 227056, 227102, 164956, 149813, 227788, 244552,
    227908]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [39158, 74538, 28437, 59107, 35544, 32252, 204290, 268, 213923, 224039, 91126, 20646, 25488,
    100221, 36337, 76703, 70118, 244563, 39435, 25478, 249, 80813, 158, 70062, 94174, 29088,
    184413, 39390, 85274, 213058, 154502, 59502, 25708, 171809, 33314, 8548, 27505, 198591, 27354,
    59627, 96001, 151023, 32000, 87031, 92347, 59348, 163154, 70811, 32882, 82274, 110407, 59974,
    91520, 30268, 97026, 219645, 191414, 138783, 37083, 82778, 116211, 22953, 52337, 60690,
    166636, 224238, 221608, 143121, 154870, 110466, 244583, 53368, 232102, 77489, 80502, 3484,
    175300, 23302, 230737, 124266, 223692, 72034, 230835, 230483, 199085, 104799, 12288, 4165,
    244593, 224845, 152312, 193505, 232510, 151688, 83840, 151735, 244617, 132310, 244635, 235855,
    244645, 73695, 43813, 244491, 188669, 226657, 166002, 244670, 237434, 244687, 244695, 195617,
    73965, 188763, 210494, 244716]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [69881, 28288, 82191, 91126, 28437, 20304, 45712, 25478, 76687, 8395, 51669, 31668, 204290,
    80414, 104453, 224039, 171809, 158, 249, 184413, 85326, 25708, 92347, 163154, 33314, 25488,
    70811, 1462, 1493, 53693, 95823, 8548, 33286, 223826, 198813, 70695, 59627, 52508, 91495,
    21304, 110403, 23302, 96669, 138782, 37083, 208601, 124823, 52082, 203340, 118232, 21548,
    21422, 185687, 163243, 104171, 70628, 166636, 224238, 145722, 85758, 129899, 203539, 54371,
    40507, 80502, 3484, 206792, 100385, 100662, 173998, 230835, 230483, 224845, 152473, 229629,
    151688, 83840, 197675, 30702, 87575, 112883, 73695, 244491, 226657, 244668, 73965, 130726,
    244730, 227102, 171532, 227466, 227788, 227908, 244738, 94351]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [29, 20088, 20198, 35562, 74538, 35544, 20304, 204290, 91124, 20646, 100221, 36638, 76687,
    39435, 244405, 166038, 25478, 94174, 82191, 431, 171809, 213058, 25708, 1493, 123856, 222691,
    8548, 59974, 87031, 27354, 59348, 26054, 1462, 59627, 52508, 70961, 32000, 40507, 30449,
    151735, 37083, 76703, 95830, 29088, 33286, 223826, 70695, 91357, 52337, 91495, 185687, 28776,
    221608, 131386, 154870, 244583, 232102, 174857, 54371, 207409, 80502, 144193, 23143, 146196,
    199085, 124392, 47788, 12288, 244764, 244593, 77299, 123651, 244780, 156992, 151688, 83840,
    124823, 235855, 244645, 173026, 73695, 43813, 244491, 73965, 244522, 188763, 89936, 244528,
    121316, 244552]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [12, 207110, 47103, 115798, 25303, 32252, 25357, 8147, 20104, 165450, 84759, 80361, 27306, 85,
    32700, 79184, 36337, 59107, 118658, 95172, 102654, 158, 76928, 35544, 204290, 192632, 94170,
    231878, 184051, 91124, 20448, 70118, 25478, 27387, 92347, 20646, 20945, 29088, 142171, 268,
    120430, 39486, 123761, 39467, 8780, 39390, 130980, 92384, 49467, 183639, 20790, 222366, 95486,
    189801, 171837, 217105, 9035, 25708, 52011, 120307, 231980, 8321, 231903, 79240, 8548, 50900,
    123856, 79347, 21530, 212080, 76119, 237035, 212517, 75927, 27416, 110407, 236939, 244799,
    102840, 45977, 85469, 20890, 96001, 60131, 222626, 181993, 47226, 1139, 28727, 70811, 141232,
    35893, 9159, 33204, 82937, 168149, 198066, 221608, 172151, 235719, 232102, 30058, 47441,
    112652, 36449, 36564, 116211, 82916, 109965, 92530, 71668, 59707, 151201, 21396, 91520, 10285,
    83121, 169217, 232083, 83461, 239396, 221724, 158191, 237519, 172279, 23070, 151561, 30268,
    29702, 234960, 137325, 230483, 48132, 143167, 47500, 41448, 186116, 175389, 120797, 37083,
    235561, 93800, 39528, 27656, 1432, 102720, 52466, 166091, 166506, 118232, 39840, 21251,
    198682, 20837, 39781, 165720, 83146, 71784, 143781, 232206, 40010, 172189, 22295, 21884,
    154676, 244806, 39924, 26565, 37216, 11797, 234937, 75436, 142271, 122544, 180451, 29690,
    116557, 53751, 2472, 214444, 13229, 158259, 63770, 41672, 54912, 109536, 103234, 104799,
    105149, 236944, 111063, 37576, 236148, 185808, 96536, 87031, 55368, 40757, 62395, 224797,
    244593, 142918, 96635, 51029, 234998, 191414, 232510, 244829, 33925, 5042, 4357, 13532, 22772,
    86072, 122186, 166139, 151735, 154762, 30697, 237281, 237311, 64272, 167380, 64349, 232643,
    237316, 235969, 244833, 142396, 5348, 244863, 235136, 237174, 244867, 217340, 225606, 232883,
    244894, 125312, 225679, 244897, 244925, 73352, 87946, 233116, 244936, 236006, 229690, 233319,
    233371, 88431, 139981, 179613, 244959, 140076, 186890, 186940, 233466, 31110, 235855, 235419,
    233509, 244645, 177021, 244961, 244991, 136466, 126678, 237434, 244687, 233947, 210061,
    244210, 233988, 7673, 244998, 149425, 81651, 114768, 237368, 187847]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [25460, 74517, 103, 35182, 198458, 39169, 168011, 213923, 33416, 224039, 70062, 244563, 198008,
    76720, 249, 185609, 224017, 26313, 28511, 85274, 60050, 70026, 228198, 118533, 70450, 59184,
    151327, 52433, 51459, 31668, 70004, 154013, 21383, 145002, 1204, 205900, 243881, 112114,
    224573, 20705, 110294, 145679, 224158, 49532, 22953, 59681, 35634, 9180, 94471, 203395,
    224266, 207164, 109438, 151431, 131231, 171978, 77489, 131554, 189900, 55883, 30277, 142280,
    34171, 232392, 224994, 107842, 30469, 117236, 30510, 2798, 62373, 12311, 72201, 154404,
    145864, 33009, 235964, 244069, 200116, 166963, 244116, 112850, 245017, 190163, 245033, 168320,
    166384]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [36317, 81890, 168011, 74517, 32236, 20198, 8395, 35182, 198458, 20277, 31729, 70154, 8953,
    69966, 76717, 70062, 74605, 80414, 110201, 135319, 51459, 249, 70450, 190757, 1257, 102401,
    8939, 205900, 243881, 235740, 245054, 76750, 20705, 53123, 21166, 26082, 11069, 138367,
    112090, 117047, 117236, 4956, 175554, 154133, 33009, 63520, 146558, 236529, 245069, 187688,
    24743, 237275]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [103, 74517, 69966, 35182, 20198, 74605, 80414, 20277, 8395, 236034, 141171, 70154, 76750, 8418,
    185609, 76720, 249, 228198, 135319, 21170, 70004, 76717, 20367, 60260, 51459, 79641, 102401,
    8939, 35634, 21166, 21383, 8953, 94471, 1204, 49581, 235740, 213686, 175554, 22055, 31668,
    20705, 85274, 190757, 116768, 151177, 53123, 21548, 118981, 151431, 11069, 131231, 77489,
    131554, 129155, 1881, 142280, 117047, 232392, 166590, 117236, 55381, 224845, 197114, 131961,
    129739, 111191, 145864, 46459, 33009, 63520, 146558, 235964, 105757, 147806, 109708, 187688,
    81623, 237275]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [36317, 81890, 168011, 33416, 20198, 8395, 35182, 198458, 26313, 70154, 60050, 70450, 135319,
    70062, 28511, 245080, 222691, 243881, 198008, 20367, 21043, 205900, 21170, 72614, 235740,
    245054, 28334, 76750, 20705, 145679, 1257, 102401, 49532, 53123, 92718, 197074, 77489, 40507,
    117047, 237650, 2798, 83747, 4956, 111895, 146558, 245033, 114303, 245069, 168320, 245103,
    244528, 212423, 237275]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32208, 74517, 25460, 25303, 32252, 8147, 25576, 32668, 32700, 103, 91126, 28437, 20326, 158,
    70004, 31668, 231878, 70026, 74615, 76928, 95172, 192632, 8395, 80414, 185609, 92347, 79184,
    228198, 249, 138140, 59502, 244563, 224039, 76724, 39486, 154502, 49796, 217501, 20945, 39467,
    8548, 118545, 171809, 20405, 82800, 217105, 222367, 85326, 25708, 59555, 102840, 28743, 60050,
    26114, 184413, 189801, 163154, 1369, 27416, 8325, 165435, 9087, 207307, 71702, 77011, 52186,
    27505, 60131, 1204, 144433, 221541, 123836, 59348, 25992, 76869, 75927, 33314, 95933, 70628,
    71668, 70811, 21166, 21383, 38876, 102395, 166506, 118232, 39840, 59627, 8953, 168075, 85469,
    230411, 110407, 60327, 33695, 198066, 53061, 116211, 224158, 39781, 45977, 94471, 21548,
    168776, 91520, 207164, 124187, 245113, 131554, 53082, 119814, 22443, 172311, 86856, 184064,
    229328, 72887, 191414, 175389, 224932, 112613, 36564, 1041, 1139, 116062, 109983, 59974,
    74884, 141492, 100629, 33790, 131823, 21884, 80852, 151431, 237519, 77489, 189900, 146189,
    122519, 82299, 45882, 232122, 79398, 110967, 48027, 230737, 175448, 55883, 158530, 181535,
    163463, 229390, 230483, 2514, 34171, 34183, 32955, 83673, 124701, 158588, 224750, 158597,
    54036, 2798, 87031, 40757, 188354, 224797, 26819, 63894, 224845, 197114, 77704, 131961,
    234998, 179038, 232510, 97578, 83840, 37083, 8939, 3142, 166636, 224238, 83146, 175408,
    172189, 53232, 85758, 53368, 131231, 137297, 204731, 26565, 224729, 23070, 231465, 2398,
    119105, 3484, 72637, 1883, 119001, 46089, 75393, 54567, 229324, 96165, 47672, 175300, 154980,
    53092, 194432, 30277, 245123, 214444, 158043, 158259, 41656, 63770, 194269, 245141, 229402,
    224994, 225009, 30510, 62344, 120742, 4171, 62560, 225043, 72201, 50285, 138737, 46413,
    122186, 72270, 154762, 64272, 232611, 235964, 244069, 245152, 200116, 225335, 5348, 225424,
    244863, 229658, 237174, 147806, 245175, 235163, 176192, 225602, 245192, 157048, 235209,
    244894, 244925, 231585, 225899, 56154, 15386, 245203, 229698, 245227, 112850, 245237, 226075,
    245249, 88431, 220363, 6311, 24276, 122756, 229850, 226333, 245265, 155716, 235451, 233655,
    73695, 188669, 190163, 133877, 229923, 226657, 234025, 130726, 230592, 229999, 245293, 149370,
    226981, 167695, 161774, 141006, 44645, 154453, 99000, 245304, 230059, 103858, 227359, 74201,
    167800, 171481, 245319, 227466, 192453, 244311, 181438, 45081, 227522, 183324, 79044, 234547,
    245330, 244337, 245350, 230189, 108493, 239240, 245373, 245390, 245395, 245422, 74425, 94351,
    162894]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [69881, 28280, 8098, 25521, 198458, 51669, 76687, 118929, 59279, 92366, 20304, 198008, 20755,
    59198, 142163, 92369, 183658, 20524, 35919, 27470, 243857, 82191, 95823, 36751, 82778, 696,
    85354, 794, 9338, 32450, 75109, 92317, 33286, 21530, 145690, 228241, 52433, 59923, 230820,
    2026, 173877, 96669, 49551, 28511, 70450, 21204, 110294, 104606, 1432, 1462, 91495, 185687,
    39706, 223907, 135335, 47366, 10718, 146947, 222413, 224488, 102156, 100699, 59812, 47204,
    9300, 224117, 52914, 21422, 38807, 110110, 224266, 145722, 104187, 166202, 203539, 72621,
    234929, 151561, 229539, 29056, 156782, 131466, 224389, 100385, 245426, 224547, 142271, 105004,
    102914, 245454, 83610, 193829, 137325, 86019, 105080, 29849, 205927, 138998, 158674, 117401,
    124788, 105328, 155045, 197675, 245468, 86747, 145882, 101000, 30702, 148284, 15496, 244137,
    88329, 226342, 226373, 174491, 227102, 230093, 171532, 227928, 92227, 178688, 107323, 228824]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [12, 207110, 69966, 68, 20104, 118658, 85, 59107, 74605, 75857, 268, 84759, 76717, 20524, 36337,
    27306, 183658, 142163, 25336, 75109, 27387, 74716, 120430, 39390, 82872, 190757, 20448, 79600,
    79240, 9035, 20790, 45824, 76748, 49467, 95486, 20646, 439, 85274, 9215, 21530, 52745, 794,
    83101, 172151, 49551, 102401, 20837, 82420, 151201, 82937, 83121, 143781, 232083, 235719,
    61285, 85798, 156758, 151561, 36950, 137325, 41448, 175554, 235561, 33286, 92530, 59707,
    21251, 59733, 9159, 33204, 71784, 143121, 231984, 172279, 37216, 234937, 146877, 29690, 2472,
    232392, 48132, 245485, 47496, 62372, 185808, 205927, 180982, 96669, 75566, 172589, 86072,
    155045, 145864, 46459, 33009, 86716, 41071, 245497, 235107, 232643, 235969, 186406, 157026,
    179502, 245518, 236006, 186679, 140076, 15671, 31110, 245533, 187688, 234059, 81623, 227067,
    31299, 237368, 38331]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [8098, 207110, 69966, 25767, 27333, 25521, 20104, 92366, 118658, 118929, 47593, 59107, 48,
    27306, 76717, 76703, 25336, 51669, 183658, 74716, 95823, 137789, 9035, 92317, 70158, 45756,
    59198, 102401, 75109, 207709, 21237, 36605, 85354, 21422, 79271, 173877, 76748, 120430, 95843,
    9215, 224190, 27472, 28964, 172151, 110294, 151046, 33286, 52807, 9241, 1432, 47347, 20837,
    52745, 9157, 224171, 21700, 2026, 61262, 223907, 232018, 111269, 156782, 245426, 224473,
    80891, 62372, 23636, 97508, 33009, 235561, 81159, 41071, 245497, 21204, 52470, 92458, 224117,
    35634, 168039, 80471, 39706, 60345, 224266, 142250, 151832, 232083, 72621, 120456, 76244,
    37216, 234937, 245537, 29056, 196933, 86265, 100393, 224547, 11349, 130441, 29690, 105000,
    111471, 2472, 86019, 230519, 185808, 78131, 78158, 142918, 96579, 36027, 63393, 205927, 96669,
    224892, 158674, 117401, 155045, 151735, 197675, 30702, 225445, 232874, 245565, 235337, 15671,
    230574, 31110, 226342, 245533, 78740, 235506, 245574, 227102, 245590, 18109, 58603, 234498,
    227754, 245614, 234630, 227932, 227955]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [207110, 47103, 25767, 39169, 198458, 20104, 49467, 35544, 59279, 118658, 92366, 165450, 25478,
    59107, 47593, 80361, 198008, 27306, 20646, 29088, 268, 36337, 20755, 224017, 70320, 109916,
    142163, 76703, 79600, 70450, 39390, 154013, 243857, 20448, 204290, 70118, 28511, 59198,
    245631, 75109, 123743, 9035, 32450, 82778, 36449, 20790, 120307, 20837, 96001, 9338, 203395,
    52433, 36751, 235719, 208084, 173883, 36950, 12311, 49551, 85274, 157531, 110294, 52807,
    21530, 82420, 82274, 228241, 93423, 230820, 196985, 151023, 145282, 172151, 185767, 232083,
    156758, 111269, 47366, 30268, 112114, 29690, 62373, 243909, 41448, 40866, 102156, 120797,
    81159, 21204, 47204, 145679, 35634, 198682, 21396, 224266, 60799, 143121, 154870, 143781,
    169217, 158191, 232102, 234937, 151561, 163399, 241621, 40549, 243953, 10718, 146947, 222413,
    184162, 142271, 224573, 105000, 124880, 2472, 137325, 244000, 232392, 185808, 78131, 36027,
    158674, 86716, 235561, 245637, 86747, 237281, 232643, 245661, 237316, 179502, 174123, 244116,
    245017, 140076, 31110, 235855, 244645, 237434, 244687, 197391, 244249, 244998, 168334, 140980,
    245574, 227102, 78932, 245679, 36301, 234583, 234638, 92227]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [29, 74538, 39158, 35562, 47103, 25357, 20198, 138003, 35544, 39169, 198458, 20462, 80361,
    165450, 204290, 103, 49467, 33416, 27306, 198008, 158, 224017, 20104, 36337, 20646, 75032,
    94174, 79240, 59279, 91124, 79600, 33431, 76928, 184050, 100221, 70221, 70320, 25478, 224072,
    70450, 8548, 28511, 431, 118533, 25553, 95486, 29088, 25576, 28334, 154320, 171837, 123761,
    20405, 183639, 59502, 236549, 235539, 184413, 39390, 142171, 26313, 20790, 52011, 213058,
    60050, 123856, 168011, 27470, 27505, 189194, 33493, 21530, 165694, 59974, 243896, 76703,
    92384, 71702, 1204, 222626, 228241, 52433, 110248, 243881, 118564, 168832, 102840, 205900,
    95804, 36449, 59348, 120307, 237035, 203395, 59184, 189801, 27354, 39435, 116211, 45811,
    60380, 50900, 76119, 20837, 151192, 128304, 38807, 145690, 85420, 4775, 45826, 198066, 30451,
    107842, 87031, 145679, 47226, 1139, 49532, 22953, 52838, 145449, 39781, 151327, 21396, 45976,
    168149, 10285, 10996, 2064, 232102, 71304, 229116, 46057, 194247, 40549, 230483, 34171,
    109536, 192864, 47788, 158597, 30469, 41416, 244764, 243909, 244593, 41448, 120797, 37083,
    138818, 39528, 71668, 118232, 59681, 35893, 38876, 52337, 75080, 207164, 3142, 60799, 221608,
    232206, 40010, 85643, 244583, 26181, 27764, 245689, 173752, 3398, 39924, 47441, 234937, 23070,
    116441, 53024, 189900, 144193, 11206, 181733, 10552, 100533, 241621, 232122, 196933, 33746,
    222413, 173883, 137325, 78034, 53815, 158059, 244000, 41672, 237650, 29849, 169618, 30510,
    12288, 96536, 4165, 143585, 138712, 123651, 152339, 72201, 36027, 50285, 179038, 222461,
    244780, 23624, 244036, 154404, 40978, 169431, 86064, 86678, 111895, 151735, 81159, 237316,
    237981, 169741, 244833, 132310, 142396, 78306, 245703, 244867, 225606, 166963, 245249, 245017,
    139981, 186846, 245714, 244959, 140076, 6348, 130075, 235855, 233509, 244645, 140192, 43585,
    88682, 244491, 182957, 114303, 244210, 89661, 244730, 230025, 168320, 245734, 188763, 157271,
    187830, 244528, 161854, 212423, 245749, 237275, 245773, 192453, 47926, 244303, 211799, 244716,
    38598, 34975, 245778]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [8134, 28280, 25460, 76750, 115847, 162, 32303, 109762, 59660, 47632, 166038, 76720, 85150,
    40757, 86747, 150866, 26054, 224117, 36605, 223826, 80813, 32450, 40507, 53578, 77299, 92366,
    234884, 245805, 110294, 8928, 198813, 21381, 203363, 22183, 222691, 146095, 131554, 185094,
    2798, 120742, 5016, 82042, 156992, 175379, 13544, 122180, 46448, 245817, 244635, 245832,
    245855, 89936, 161796, 245859]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [36317, 12, 25303, 51167, 118658, 79184, 8147, 32252, 92347, 231903, 9035, 115798, 102654,
    130980, 76750, 20277, 20705, 222691, 235740, 40507, 152104, 112652, 1257, 212080, 22183,
    80813, 235719, 53213, 197074, 239396, 61918, 237519, 72614, 223385, 48132, 111063, 4956,
    142918, 96635, 191414, 175379, 146558, 186940, 245832, 66677, 245103]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [28280, 25303, 25460, 74517, 32252, 8147, 79184, 76720, 92347, 231903, 51459, 20705, 39467,
    49796, 32450, 175379, 86747, 154502, 91520, 191414, 112652, 92366, 234884, 25708, 110294,
    36564, 21383, 80813, 222691, 32474, 166628, 3206, 143781, 235719, 237519, 77489, 131554,
    243987, 223385, 105080, 193372, 2798, 120742, 142918, 96635, 244635, 238296, 186940, 31110,
    195617, 245873, 178210, 245893, 36301, 234583]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [28280, 25303, 32252, 76750, 51167, 115847, 32303, 109762, 92339, 231903, 59660, 1217, 47632,
    59128, 102654, 223955, 26054, 86747, 154502, 100338, 224117, 222691, 71803, 40507, 245906,
    77299, 92366, 234884, 48505, 212080, 8928, 53123, 21381, 22183, 79926, 80813, 60708, 144088,
    3204, 143781, 235719, 37189, 53213, 197074, 61918, 237519, 26502, 85824, 135960, 235740,
    223385, 212183, 120742, 96635, 123463, 82042, 156992, 81136, 46448, 112652, 245817, 244635,
    220364, 186940, 245925, 245832, 66677, 245940, 79032, 245869, 36301]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,7,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,5,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,7,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,5,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,3,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,3,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,1,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,3,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,1,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,1,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,7,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,5,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,7,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,5,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,3,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,3,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,1,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,3,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,1,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,1,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (0,4,4) (-2,1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-1,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-3,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-1,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-3,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,-1,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-5,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-7,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-5,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-7,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,-3,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-1,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-3,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-1,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-3,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,-1,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-5,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-7,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-5,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-7,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,-3,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (0,4,4) (-2,-1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,7,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,5,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,7,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,5,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,3,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,3,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,1,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,3,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,1,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,1,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,7,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,5,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,7,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,5,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,3,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,3,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,1,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,3,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,1,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,1,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (0,4,4) (-2,1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-1,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-3,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-1,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-3,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,-1,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-5,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-7,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-5,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-7,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,-3,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-1,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-3,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-1,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-3,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,-1,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-5,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-7,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-5,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (0,4,4) (-8,-7,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (0,4,4) (-4,-3,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (0,4,4) (-2,-1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,0,0) (0,1,1) R01.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,0,0) (0,1,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo3.R01.NegX

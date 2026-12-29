/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R11Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R11.PosZ
/-- Packed bitset 0 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask0 : Nat := sunMask% [
  "c00f1de02fffccff0fdf0f8dc64f0fff0f0de22f3g13/c04f9fc0ff0df8fffdd2ff0dc44ffdd5ff4dcf0f0",
  "dffffffc00f0dc01fadc0af0dc44f4df00f6dd00f3dcf0f0df46c4df57dffccf54dd64f4dc6644fff4f4de",
  "6667g14/454cfc44f4fcc4f4dd4474fff55fdffffffcf4f5dd555fdf4444de454cfc4444dc5444dcc4c4fc",
  "4447de444fdg150/b135ff98ff4fffffff83454fffffcff2f37g13/9151df9f1f5f8a074fb4014f8005fff",
  "fffff8f4f5f9313dfffffff8031cf80214fe2236ff0014f80f1eg151/988f8da8f8ffc8f8d9baebab8ac8a",
  "bffff9daaaabbg12/88c8af888f9989fc89bbabab8988f9ddfccfafcf899d999988ff89999d9d888ef9898",
  "8a98c88cd888fabcccdff80184dec6dffccfc4f9209ffa2f80fff0f0da26a7bg12/8fc88f800f0f980c0bf",
  "20d29g12/8f8ffbd1991988098980188da22a2b898a8980085d82082f80080990108faf30ff88f08b93519",
  "b8f50fbffffffa233bbg12/c45ccfa0548bf814ab90198bf010fbf5f4cf8f1f8bb1f99b80f48bffffff801",
  "08f8010abffffff8810ab80108b8f000faf20ff8ff009ffffff8f400bff9f9dafafbbg14/efaf8ff4098f0",
  "c099ff1399ff5f9dff44d8f0f499f111dcf454d8f36fd8f04198f220daf0849af0029ffffff88888df8a8f",
  "f9af8f99f89f9cac88fff8f8daababbg12/c8cc8f8f8c89888c8fb8a989889cf9ddfccd8f8f8bd99999fff",
  "fff989a8dcf8f89988889cecccd88a8a988888984400da160ff99f1199f410982400bff4f4dae6f3bg12/8",
  "4f08faf762bffffff98c989cc44ffffffff8f4f09b3f33b82400da0708fffffff8040498fc0498040a9824",
  "109ffffffe66fffceff4dd36fc9c26f6fff2f4dg18/c26fcfc22f4fdb3f59d2ff49c66ff9d7ff4dff2f49d",
  "33f59cf2f49ffffcdc22f49c2af4df22f49ffffffeaafefaf002faf60ff8ff00f9f810f8f400fffcf8faf2",
  "23g13/aff08f8f04ff8f040f9f010f8f04fffff66f8f0f4fbf153f8f000f8f108fcf011f8f004f8f804f8f",
  "003fffffffa223afa025ff9ff19d92018982418bffff8da223bbg24/aa27abd445cf8011fdd5ffcdbf3ffb",
  "9133f9820589af118d80018d8f8b8982f3c98001a9c645cd80000fa420ff88f02f9a018f8a400fff0f0fa2",
  "233g13/80f08ff0460g13/a322fffdfddf9f0f0f9f999f80000fffffff80000f82f00f8000ffc4446faafa",
  "aff0402ff466fff8f0fff2010fff511fff6f2ff3223g14/040afff040ffffffff0011ff114fff5f44fff3g",
  "12/10ff4108ff2008ff0004ffffffff00f3fffffffaf222faf22ffaff23fffffffafe22bff6f2faf2abbg1",
  "2/af62ffaf273baf262bbf232bff23fffff66fff2f2bff3f7faf232faf32afef766faf222fffffffaf226b",
  "fff77fc44ffff4f4ffccf5fdf645fdffffffff4ffde666g14/df55ffc444fdce44fdd4f5fdc454fdf5f5ff",
  "cf4ffdd75ffdffffffc454fdccccfddf44fdc4f4fdc444fdc454fd90014df731ff88f119ffffff82610bg2",
  "5/051af8005099b15199011198209f9d5f5fddf1ff99111f9880109a4318d810119eaabab814549802f298",
  "2014983080df128ff89f8f993ff0d83498bff0f4da32f3bg12/81488f818c098ffd299109098f08f9d5fc4",
  "d8f0f09911919898fffa33affc30809818809810849810829850809b2b22ff2b0ff8af80fb2bb2bc6d46ff",
  "f9f2fe6f67g14/2d0af9f9519fa9489d291099f99f9d7f44d8f9f0993931ba29009829f8d8290098290298",
  "ad44da2902d829009911f3fb131ff99f11ff7555g31/9ff19f91551f99151f91359fd575fffdfd5f9f5f5f",
  "91111f9919ffb111bf9f159fbf111f91115f911f3f91111g145/df445fef74ffcff46fdf4f4fdf557fffcf",
  "4fef667g13/cf44cfcf4f4fcf44cfdf454fcf44ffdff7dfcf5f5fdf555fcf444fdff5dfcf444fdfccdfcf5",
  "f4fcf446fcfc46ff99b9ff9b9fffdfdddfb9999fbd9bbff9f9dfffbbbg13/9df9ffdddddg13/999f9fdfdd",
  "dff9f99f99d99fd9999fdddddf99999f999f9f999d9ffffffff99fdaf222fa222ffaef22bb22f2bf666fff",
  "f2f2faaaabbg18/a2362baa262bbaababb22afbf7f66faf2f2bb33b3ba62ffba232afb3333ba2222faf226",
  "befff6fa2222bffffffa020ff88ff8ff201ff9f511fffffffe22f3g13/80618fe44c4f88040f90018f8000",
  "ffd5f44f8f0f0f91111f80040fa232ef80f10f801f0f88004f84003f80000f8f8f8fa4afff88ff0f9f8f0f",
  "f3df1fff8g21/91ff9f808f0f988f0ff08f0f80afffd5ff4fcfcf5f9b9f9f808fff809f8f80cfffc08f0f8",
  "88fcf80ff3fa2ff2f8ff00daff0ffffffff9fff2g11/8dbfff3bg12/9ff0ff8ff4098fff09bff32baff0fb",
  "dffc4d8fff899ff9198ff009aff2afeff22b8ff88dcff04f9ff0398ff4f98f204fa2a0ff88f44bf3b37b82",
  "e04fff2fffa2227bg12/e676ef82244bf8254b90a14b80f0fbddf44fef2f4b99bbdb88a8ffffffff80244b",
  "8030cbg12/80304f"]

/-- Packed bitset 1 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask1 : Nat := sunMask% [
  "c00f0de02fffc8ff0ddf0f0dc24f0fff0f0de22f3g13/c04f8fc0ff0df8fffdd0ff0dc44ffdd5ff4dcf0f0",
  "dffffffc00f0dc01f8dc00f0dc44f4df00f4dc00f2dcf0f0df4444df575ffccf44dd64f4dc6444fff4f4de",
  "6667g14/444cfc44f4dcc4f4dd4454ddf55fdffffffcf4f4dd555fdf4444dc454cdc4444dc4444dc4444dc",
  "4446dc444fdg150/b131ff88ff4fffffff82414fffff4ff2f37g13/9151df9f1f5f88054f90014f8001fff",
  "fffff8f0f4f91115fffffff8011cf80014fa2236ff0014f80f16g151/888f8da8f8ff88f889baabab8ac88",
  "bffff8daaaabbg12/88c88f888f8988fc89baabab8888f9ddfccd8f8f8999999988ff8999999d8888f9888",
  "8898888c9888fa9ccccfd80080de46cffccfc4d9209ff82f80bff0f0da22a3bg12/8f488f800f0f880c09f",
  "00909g12/8f0ff991191980080980188da22a2b88888980084980082f80080980108faf30ff88f08b93119",
  "b8f50fbffffffa232bbg12/c454cf80148bf8148b90118bf010fbd5f4cf8f1f8b91f19b80f08bffffff801",
  "08b80108bffffff8010ab80108b8f000daf20ff8ff009ffffff8f400bff9f9dafafbbg14/6faf8ff4098f0",
  "4099ff1099ff1f9dff44d8f0f099f1119cf444d8f10fd8f00098f00098f00498f0029ffffff88888df8a8f",
  "f88f8f99f89f98ac88bff8f8daaaabbg12/88c88f8f8c89888c8f9889898888f9ddfccd8f8f89999999fff",
  "fff88988d8f8f89888889cccccd8888a988888980400da060ff99f1199f410982400bff4f0da26f3bg12/8",
  "0f08faf662bffffff98c989c444fdffffff8f4f09b3733b80400980508dffffff8040098f4049804029804",
  "009ffffffe66fffceff4dd22f49c26f4bff2f4dg18/c26fcfc22f4fdb3f59d2ff49c22ff9d7ff4dff2f49d",
  "33f59cf2f49ffffcdc22f49c22f49f22f49ffffffeaafeb8f000faf20ff8ff00f9f010f8f400fff8f8faf2",
  "23g13/8ff08f8f04ff8f040f9f010f8f00fffff66f8f0f0f9f111f8f000f8f108f8f000f8f000f8f004f8f",
  "002fffffffa223afa021ff9ff19992018982418bffff8da223bbg24/aa27abd445cd8001f9d5ffcdbf3fbb",
  "9111f98001898f118d8001898f898980f1c98001a9c445cd80000fa020ff88f00f92010f82400fff0f0fa2",
  "223g13/80f08ff0040g13/a222ffddfddf8f0f0f9f999f80000fffffff80000f80f00f8000ffc4446faafa",
  "aff0000ff464fff8f0fff2010fff511fff2f2ff2223g14/0408fff040ffffffff0010ff000fff5f44fff1g",
  "12/00ff0108ff0000ff0000ffffffff00f2fffffffaf222faf22ffaff22bffffffaf622bff2f2faf223bg1",
  "2/af62ffaf262baf262bbf232bff22fbfff66fff2f2bbf3f3baf222baf32afef666faf222bffffffaf222b",
  "ff777fc44ffde464ffccf4fdd645fdffffffff4ffde666g14/df55ffc444fdcc44fdd4f5fdc444fdd5f5fd",
  "cf4ffdd55ffdffffffc454fdccccfdcf44fdc4f4fdc444fdc444fd80010db131ff88f109ffffff82410bg2",
  "5/0418f8005099915199001098001f9d5f5fd9f1ff99111f980010980118d800109aaabab800149800f298",
  "0010981080df128ff89f8f993ff0983480bff0f0da32f3bg12/81488f810c098ffc099109098f08f9d5fc4",
  "d8f0f09911919898fffa33aff810809810809810849810829810809a2b22ff2b0ff8af00fb2b32bc6d44ff",
  "f9f0de6f67g14/2d08f9f9519fa94099291099f91f9d7f44d8f9f09939119829009829f8d8290098290098",
  "29049829029829009911f1fb131ff99f11fd7555g31/9ff19f91151f99151f91111fd555ffd5f55f9f1f1f",
  "91111f9111ff91119f9f111f9f111f91115f911f3f91111g145/cf444fef64ffcff44fdf4f4fdf555fff4f",
  "4fef667g13/cf44cfcf4f4fcf444fdf454fcf44ffdff55fcf4f4fdf555fcf444fdff5dfcf444fcfcccfcf4",
  "f4fcf446fcf444ff9999df9b9fffdfdddfb9999fbd99bff9f9dfbbbbbg13/9df9ffdddddg13/999f9fdfdd",
  "dff9f99f99999f99999fdddddf99999f999f9f999d9ffffffff99f9af222fa222ffaaf22bb22f2be666fff",
  "f2f2faaaabbg18/a2262baa262bbaababa222fbf7f66faf2f2bb3333ba22ffba232afb3333ba2222baf226",
  "befff6fa2222bffffffa020ff88ff0ff201ff9f511fffffffa22f3g13/80408fc4444f88040f90010f8000",
  "ffd5f44f8f0f0f91111f80000fa232af80f00f800f0f80004f80002f80000f8f8f0fa0afff88ff0f9f8f0f",
  "f3df1fff8g21/91df9f808f0f888f0ff08f0f808fffd5ff4fcfcf4f999f9f808fff809f8f808fff808f0f8",
  "08f4f80ff2fa2ff2f8ff00daff0ffffffff9fff0g11/0dbfff3bg12/8ff0ff8ff4098fff09bff32b8ff0f9",
  "dff44d8fff099ff1198ff009aff2afaff22b8ff0098ff04f8ff0298ff0f98f204fa020ff88f04bb3337b82",
  "604bff2fffa2227bg12/e666ef80244bf8244b90214b80f0fbd5f44f8f2f4b99b9db88a8fbffffff80204b",
  "80204bg12/80204b"]

/-- Packed bitset 2 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask2 : Nat := sunMask% [
  "c00f1de02fffccff0fdf0f8dc64f0fff0f0de22f3g13/c04f9fc0ff0df8fffdd2ff0dc44ffdd5ff4dcf0f0",
  "dffffffc00f0dc01fadc0af0dc44f4df00f6dd00f3dcf0f0df46c4df57dffccf54dd64f4dc6644fff4f4de",
  "6667g14/454cfc44f4fcc4f4dd4474fff55fdffffffcf4f5dd555fdf4444de454cfc4444dc5444dcc4c4fc",
  "4447de444fdg150/b135ff98ff4fffffff83454fffffcff2f37g13/9151df9f1f5f8a074fb4014f8005fff",
  "fffff8f4f5f9313dfffffff8031cf80214fe2236ff0014f80f1eg151/988f8da8f8ffc8f8d9baebab8ac8a",
  "bffff9daaaabbg12/88c8af888f9989fc89bbabab8988f9ddfccfafcf899d999988ff89999d9d888ef9898",
  "8a98c88cd888fabcccdff80184de46dffccfc4f9209ffa2f80fff0f0da26a7bg12/8fc88f800f0f980c0bf",
  "20d29g12/8f8ffbd1991988098980188da22a2b898a8980085d82082f80080990108faf30ff88f08b93519",
  "b8f50fbffffffa233bbg12/c45ccfa0548bf814ab90198bf010fbf5f4cf8f1f8bb1f99b80f48bffffff801",
  "08f8010abffffff8810ab80108b8f000faf20ff8ff009ffffff8f400bff9f9dafafbbg14/efaf8ff4098f0",
  "c099ff1399ff5f9dff44d8f0f499f111dcf454d8f36fd8f04198f220daf0849af0029ffffff88888df8a8f",
  "f9af8f99f89f9cac88fff8f8daababbg12/c8cc8f8f8c89888c8fb8a989889cf9ddfccd8f8f8bd99999fff",
  "fff989a8dcf8f89988889cecccd88a8a988888984400da160ff99f1199f410982400bff4f4da66f3bg12/8",
  "4f08faf762bffffff98c989c444ffffffff8f4f09b3f33b82400da0708fffffff8040498fc0498040a9824",
  "109ffffffe66fffceff4dd36fc9c26f6fff2f4dg18/c26fcfc22f4fdb3f59d2ff49c66ff9d7ff4dff2f49d",
  "33f59cf2f49ffffcdc22f49c2af4df22f49ffffffeaafefaf002faf60ff8ff00f9f810f8f400fffcf8faf2",
  "23g13/aff08f8f04ff8f040f9f010f8f04fffff66f8f0f4fbf153f8f000f8f108fcf011f8f004f8f804f8f",
  "003fffffffa223afa025ff9ff19d92018982418bffff8da223bbg24/aa27abd445cf8011fdd5ffcdbf3ffb",
  "9133f9820589af118d80018d8f8b8982f3c98001a9c645cd80000fa420ff88f02f92018f82400fff0f0fa2",
  "233g13/80f08ff0460g13/a322fffdfddf9f0f0f9f999f80000fffffff80000f82f00f8000ffc4446faafa",
  "aff0402ff466fff8f0fff2010fff511fff6f2ff3223g14/040afff040ffffffff0011ff114fff5f44fff3g",
  "12/10ff4108ff2008ff0004ffffffff00f3fffffffaf222faf22ffaff23fffffffafe22bff6f2faf2abbg1",
  "2/af62ffaf273baf262bbf232bff23fffff66fff2f2bff3f7faf232faf32afef766faf222fffffffaf226b",
  "fff77fc44ffff4f4ffccf5fdf645fdffffffff4ffde666g14/df55ffc444fdce44fdd4f5fdc454fdf5f5ff",
  "cf4ffdd75ffdffffffc454fdccccfddf44fdc4f4fdc444fdc454fd90014df731ff88f119ffffff82610bg2",
  "5/051af8005099b15199011198209f9d5f5fddf1ff99111f9880109a4318d810119eaabab814549802f298",
  "2014983080df128ff89f8f993ff0d83498bff0f4da32f3bg12/81488f818c098ffd299109098f08f9d5fc4",
  "d8f0f09911919898fffa33affc30809818809810849810829850809b2b22ff2b0ff8af80fb2bb2bc6d46ff",
  "f9f2fe6f67g14/2d0af9f9519fa9489d291099f99f9d7f44d8f9f0993931ba29009829f8d8290098290298",
  "ad44da2902d829009911f3fb131ff99f11ff7555g31/9ff19f91551f99151f91359fd575fff5fd5f9f5f5f",
  "91111f9919ffb111bf9f159fbf111f91115f911f3f91111g145/df445fef74ffcff46fdf4f4fdf557fffcf",
  "4fef667g13/cf44cfcf4f4fcf44cfdf454fcf44ffdff7dfcf5f5fdf555fcf444fdff5dfcf444fdfccdfcf5",
  "f4fcf446fcfc46ff99b9ff9b9fffdfdddfb9999fbd9bbff9f9dfffbbbg13/9df9ffdddddg13/999f9fdfdd",
  "dff9f99f99d99fd9999fdddddf99999f999f9f999d9ffffffff99fdaf222fa222ffaef22bb22f2bf666fff",
  "f2f2faaaabbg18/a2362baa262bbaababb22afbf7f66faf2f2bb33b3ba62ffba232afb3333ba2222faf226",
  "befff6fa2222bffffffa020ff88ff8ff201ff9f511fffffffe22f3g13/80618fe44c4f88040f90018f8000",
  "ffd5f44f8f0f0f91111f80040fa232ef80f10f801f0f88004f84003f80000f8f8f8fa4afff88ff0f9f8f0f",
  "f3df1fff8g21/91ff9f808f0f988f0ff08f0f80afffd5ff4fcfcf5f9b9f9f808fff809f8f80cfffc08f0f8",
  "88fcf80ff3fa2ff2f8ff00daff0ffffffff9fff2g11/8dbfff3bg12/9ff0ff8ff4098fff09bff32baff0fb",
  "dffc4d8fff899ff9198ff009aff2afeff22b8ff88dcff04f9ff0398ff4f98f204fa2a0ff88f44bf3b37b82",
  "e04fff2fffa2227bg12/e676ef82244bf8254b90a14b80f0fbddf44fef2f4b99bbdb88a8ffffffff80244b",
  "8030cbg12/80304f"]

/-- Packed bitset 3 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask3 : Nat := sunMask% [
  "ff7ffffbg12/bffdg13/b3fbg32/bffbdff7ffdg19/bffbg15/7ffffbbg13/bffdfdfffdfffffff5fdg21/",
  "7g17/7ffffffffdffffdg33/dffffffffdfffffddf7fdg169/d77ffffffdfffffff9ffdg11/7g14/bf77g1",
  "1/7dffffffffdg34/bf77ffff77g11/dg152/99af9fabffffdfffdfbffffbafeg39/9fff9dfbbfffcfeffd",
  "g30/9defffddfdfdafaffff9eg16/c7fffffffffbfffffeg13/7g15/bffeffffffffbf3dfbfa7ffbg36/bf",
  "7ffffffffdfffffffabcfffffdfbfbbebfffffffbffebbffffffaffeffffffffbbbfbbg13/eg12/bffbfab",
  "fbbg36/bffeg16/befbfbbfbf9f64bfbf76g17/effffffffbfffbg15/efbfffffffdffdffffffbdg28/dff",
  "fffffdf6fffdf7fddbffcf9ffeg16/cefffdffdfdffffffffeddg37/cffddffcfdfdeg35/dg11/cfedfdfd",
  "fdfffdefdg152/e6fffdfffdfdfffdfefeg28/e6g21/ee6g46/a2g10/bag149/67fffc67ffffffddfffffd",
  "g14/7g30/7fffcf7fffe7g23/7fdffffffffcf7fffffffdfef7fdffffffffefff8ff49ffeffffdffcffbg2",
  "0/7g14/eefeg45/bfd9fffffffbff6g15/efcfffbfebffb6ffffceeg27/bffbg14/a6ebg14/c7ddffd7g35",
  "/6ffffd7dg20/ef2fbfaf2fffbffebg21/bfbg13/ef6fffffffffaf3ffbffffffff6g25/bfffffffff76ff",
  "fff7g10/aefbfff7fffffffffcf6g29/7g17/7ffffffffeff7ffffffffcffffdg30/dcefffdffffdcdf6fd",
  "fffffffdf6fffbafffff7g46/bg18/3dfbdf7ffdg19/dfddfffffffff6dffffffffe96ffdfffffffffdffa",
  "f2ebfff3effbffefbbfffffag31/efffffffffafffbbff7fbg27/bg11/6effffffffef2efbfffefbffffff",
  "bff6bfffb6ffdffddfbfbffbcg30/af6bfffffffffbf9fffffffdffffdg20/bfdbffffffbff7ffdffffd8b",
  "fcg14/df7fffff7fffdffdfffffddg53/dg27/7dffffffffdf75ffff7fdfdff5g10/75dg291/bfbffbbg11",
  "/bffbg16/bbg62/bffbg19/bg12/bg153/aafeg14/9g29/aag10/8ffffffdg29/9g10/bcfdffffffff88fc",
  "fffffcfff9ffff8fafffacefff9fffff9fbg45/bffffff8ffffccg34/ddffffdg12/8g298/"]

/-- Packed bitset 4 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask4 : Nat := sunMask% [
  "g20/bg17/bg37/bg29/bg21/bg13/bffffdg11/5fdg39/7g13/dg33/dg191/7ffffffdfffffffdffdg11/7",
  "g29/7dffffffffdg34/bff7fffff7g166/af9g11/dffffffbg46/bdfbbg40/deffffdffffffag23/7g29/7",
  "g15/bg11/bf3ffbfbfffbg36/bf7g16/bbffffffffbffbebfffffffbffefbffffffbg30/eg17/abg39/bff",
  "eg16/bffffbbfbffffeffbffeg26/bfffbg35/bdg28/dfffffffdg14/ef9g20/efffdffdfdfffffffffdg3",
  "8/cffdffffffffeg35/dg13/edfdfdfffffdefdg153/6fffdg43/7g21/ee6g46/a2g10/bag155/67g13/dg",
  "49/cf7ffff7g34/df7fffffffdfff7fdffffffffefff8ff4ffffffffdffcg38/eefeg47/dffffffffbff6g",
  "21/bffffff6ffffffeg27/bffbg14/b7fbg14/c7ddffd7g41/7dg22/7fbfff7ffffffeg24/bg15/7g11/7f",
  "fbg34/bfffffffff76g35/7g29/7g17/7ffffffffeff7ffffffffdffffdg32/efffdffffdfff6g16/affff",
  "f7g46/bg19/dffdf7g22/dfddfffffffff6dfffffffff96g159/bff6bfffb6ffffffffbfbffbdg30/bf7bf",
  "ffffffffbfffffffffdg25/bfffffffffbff7ffdffffdfbfcg14/df7fffff7fffdg101/df7fffff7fdg15/",
  "7fdg291/bg17/bg20/bg62/bg22/bg12/bg153/bg17/9g29/bag10/8ffffffdg29/9g11/eg28/8fafffeff",
  "fff9fffff9fbg45/bffffff8ffffeeg34/ddffffdg12/9g298/"]

/-- Packed bitset 5 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask5 : Nat := sunMask% [
  "g23/dg14/bg37/bffffffdg22/bg21/bg13/bffffdfffdfffffff5fdg21/7g26/dffffdg33/dffffffffdf",
  "ffffddg173/df7g14/dffdg11/7g17/7g11/7fffffffffdg43/7g164/9fafdffbffffdfffdfbffffbbg41/",
  "9fffbdfbbfffcfeffdg30/9dffffddfdfffffffffdg17/d7fffffffffbg19/7g15/bg11/bf7ffbfbfffbg4",
  "7/dfffffffbfffffffffbffbeffffffffbffefbffffffbg30/eg17/bg40/bg24/bbfbfdf7fffbf7g27/bff",
  "fbg35/bdg28/dfffffffdfffffdfffddfffff9g19/cefffdffdfdfffffffffdg38/dffdffffffffeg35/dg",
  "13/edfdfdfffffdefdg152/eefffdfffdg38/eeg21/eeeg58/bag149/67fffce7ffffffddfffffdg45/7ff",
  "fdf7ffff7g25/dffffffffdfffffffffdfffffdffffffffefff8ff4dfffffffdffcg23/7g14/eefeg47/d9",
  "fffffffbg24/bffbfff6ffffceeg27/bffbg14/a6ebg14/dfddffd7g41/7dg28/effffffeg24/bg15/eg11",
  "/7ffbffffffff6g25/bg44/df7g47/7g11/7ffffffffcffffdg30/dcffffdffffdfffffdfffffffdffffff",
  "efffff7g69/df7g46/deg17/3ffffffeffbffeffffffffbg41/afffbfffffbg27/bg23/aeg17/6fffff6g1",
  "4/dg30/ef6g20/dg41/dffffdfffcg16/7fffff7fffdg63/dg27/7fffffffffdfffffff7fdg15/7fdg583/",
  "bg17/9g29/beg10/8ffffffdg29/dg40/8fafffecefff9fffff9g47/bffffff9fffffeg35/dffffdg12/9g",
  "298/"]

/-- Packed bitset 6 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask6 : Nat := sunMask% [
  "g20/bg16/bg35/bffbg26/bffbg20/bbg13/bffffdg13/dg48/dffffdg33/dg14/dg183/dg53/dffffffff",
  "dg209/dbf9g18/bg47/dfbbffffffffdg31/dfffffdffffffbg39/eg29/bg22/bg68/bebfffffffbffefbf",
  "fffffbg30/eg17/abffbg39/eg16/befbfbbfbfbffcbfbffeg17/effffffffbfffbg17/bfffffffdffdfff",
  "fffbdg28/dg19/bffcf9g20/efffdffdfdffffffffeddg37/effddfffffffeg47/cfedfdfdfffffdefdg15",
  "7/dfffffdfffffeg102/abg10/bbg155/eg14/dg49/cfffffeg35/cfffffffffdfefffdffffffffefff8ff",
  "dffffffffdffdg87/bg29/efffffbfffffbefffffeeg27/bffbg14/befbg14/cfddffdg36/effffdfdg20/",
  "efffbfaffffffffeg24/bg13/eg11/eg39/bg10/eg17/efbg15/eg56/eg11/dffffdg32/efffdffffdcg18",
  "/bag71/bdfbg38/edffffffffedeffdg156/bffebfffbeffffffffbfbffbcg53/dffffdg22/dbg12/dffff",
  "dcffcg14/dg11/dffdfffffdg83/dg18/dffffdg304/bg17/bg20/bg62/bg22/bg12/bg153/effeg14/dg2",
  "9/eeg10/cffffffdg29/dg11/cfdffffffffccfcfffffffffdg436/"]

/-- Packed bitset 7 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask7 : Nat := sunMask% [
  "g20/bffdg52/bdfffffdg22/bg21/bg13/bffffdg11/dfdg48/dffffdg33/dg14/ddg182/dg62/dg55/dg3",
  "14/bg35/bg18/afffbg47/dg20/bg12/ebbffffffbg11/bbbfbbg13/eg17/affbg40/eg16/befbfbbfbf9f",
  "eeffbffeg26/bfffbg35/bdg28/dg19/bffef9ffeg17/effffffdfdfffffffffddg37/dffddfffffffeg47",
  "/cfedfdfdfdfffdefdg161/dfdg36/eg22/eeg47/ag11/bg156/eg14/dg49/cg41/dfffffffffdfffffdff",
  "ffffffefff8ffcg11/cffbg35/eefeg47/dg11/eg15/efcfffbfeffffefffffeeg27/bffbg14/befbg14/c",
  "fddffdg43/dg22/afffffaffffffebg23/bg15/eg49/bg10/eg16/aefbg72/eg11/dffffdg36/dffffdcff",
  "ffdfffffffdfeffffag71/bfffdg47/e9eg17/bg21/bg41/efffffffffbg27/bg21/efag15/bffeffffbef",
  "fffffffbfbffbdg53/dffffdg20/bfdbg12/dffffd8bfcg29/dfffffdg83/dg18/dfdffdg11/ddg586/eg1",
  "4/dg29/eeg10/cffffffdg29/dg11/cfdg17/dffffffff8fafffeg11/9fbg52/8ffffdcg35/dffffdg12/8",
  "g298/"]

/-- Packed bitset 8 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask8 : Nat := sunMask% [
  "g18/dfdfbddfffbg11/bg31/dfffbfffdffdffffffffdffdffffffdfdfbdffffffdffffdg20/dfbfffecff",
  "fffdfffffdedffffefffeeeg26/efeffffffffcfcfedffdg17/dffdffffffffcceffcdeffcefffdg13/ecc",
  "g159/9fdffffffdfffffff9fddfffffffffbg16/bbdddfffffffbg11/dddfffffffffbfdfdg14/bfffffbg",
  "17/dfdg154/cffffefdfffffddfbfffabbfcdfbffffffbfffbbg24/9ffd9dbfffbfcfcffddg17/cdff99dd",
  "ddfd8cfff9fffffffefffffdcfag14/cedfffffcffbffdffbffeffffffffbbfffbg12/bfecffffffffbfef",
  "fbfbfffbg25/beffbfbfeffeafffbfffffff9ddfdfadcffffeffffbfeffaffefffffeabbfffbbbffefbfff",
  "fffbbffbbg12/effeeg14/bffbg13/bfffabg18/aag17/efeeffaffbfffdfffbg19/cf8bffffffbfffbbg2",
  "4/bfefaf9fffb9ffffffdffffdg14/cfcfffffff9ffff9g10/c9ffcfefffffffffdcfffcecfffffcfdffff",
  "ffffcccg27/ddffffffffcfcdcfffffffccdffddffffdffffeg14/efeffdffffdffffffffccfdfceceffcc",
  "effffeefffdfffffffddffffdddfffceg26/efccg14/dfdddfceg23/eccdfcfcg16/ecddg18/eeefffffff",
  "cfffffffffeg27/eaffeg12/9ffffffceeffddffffdg23/deag23/aeg154/cffffffffddfffffdg49/dfff",
  "ffffffdg22/ddfffffdfdg11/efffdfffffffeffdffbfffffcfffffffdffbfffaffffd9fffffffbbffbg13",
  "/eeg22/eg23/c9fdcfffffff89g17/cfdfffffffffbfffffceefffffcffffddbfffdddg11/bg14/accag14",
  "/ddddffddg24/d9ffddcg21/8g12/efffffeefffffebg11/bg11/bg15/eg11/effbffffffffeg11/efbbg1",
  "0/ag27/eeeg14/dfffffffffdg38/dfffffffffdfcffdfffffdcfdffdffffffffeg15/dcdefdccfffdg11/",
  "dfffffffcdefffbcg13/9g39/dg16/bdf9fcecfffdfffffffdg16/dffffe9g11/9cfcffffffffecfdfffee",
  "fffffefffffeffffffafbg11/bfffbg17/afffffffafffafffffbg13/bfefag19/eg13/eeefffeebg10/ef",
  "ffffcfffffdefffffefdfdeeg28/dg10/dffddfddffdfdffdfffffdffdfedffffffffddfdfefffffeg12/d",
  "cedg19/dfdfffffddfffdg47/dfdffdffdg15/dfffffffffddddffffffffdg13/dddffddffffddddg583/b",
  "fecg14/9fddfffffffffbg16/baefffffffff8fcdffbbg18/cfffffffffc9cffffefeg22/ccffffdfffffc",
  "fffecefffffffff9fdg34/bg10/bffffff9fffffeefffdfffffffdg15/d9dffff9g11/8cffff8fffffag29",
  "2/"]

/-- Packed bitset 9 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask9 : Nat := sunMask% [
  "g22/bdg16/bg35/bffffffdg22/bg35/bffffdg62/dg38/dfffdffffdg180/dfdg14/9ffdg26/bg24/dg10",
  "/bfffdg40/dg154/effffffdffffffdfbfffbbbg41/9ffdbdffffbfcffffdg25/dfdfd9dg17/dffbg14/cf",
  "dfffffcfffffdg35/eg13/bfbfffbg25/bg29/bfdg11/eg11/efbffffffbg11/bfffbg13/eg21/bg17/bbg",
  "18/bg27/bfffffffbg29/bfffbbg24/bfffffffffbdg28/dfffffff9g15/d9g19/cedfffffdfdg48/cfedf",
  "fffffffeg30/effffdg13/edfdfdfdfffdeg154/eefffffffdg38/eg22/eeeg58/beg154/effffffffddff",
  "fffdg82/dffffffdg17/dg27/dg38/eeg49/ddfffffffbg20/dg15/ceeg12/bg17/bg14/aeebg20/dg31/c",
  "g40/effffffeg24/bg15/eg11/effbffffffffeg11/efbbg10/bg44/dg60/efffffffffcffffdffffffffe",
  "g16/efeffdcg15/dfffffffffeg18/dg61/ceeg34/dg11/defdg11/dg10/efffffeffffffbfbg41/afffbf",
  "ffffbg51/eeg23/cfffffdffffffffdg53/dffffdg11/dg13/eg19/cg30/dg59/dg37/dg15/dg11/dg583/",
  "bfecg14/9g29/bbg10/8feg34/9fffffefeg23/dg10/efffecefffffffff9g47/bffffff9fffffeg35/dg1",
  "1/8fffff9g298/"]

/-- Packed bitset 10 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask10 : Nat := sunMask% [
  "g18/dfffbdg16/bg31/dfffbfffdg11/dg13/bfffffffdffffdg22/bffffcg18/eg82/eeffcfeg183/9fdg",
  "14/9fddg26/bfdfdfffffffbg11/dddfffffffffbfdfdg38/dfdg154/cffffffdg12/bbbfddffffffffbff",
  "fbbg24/9fffbfbfffbfcfdfffdg24/dddfdddg17/ddfbg14/dfdg11/dg34/eg20/bg33/eg15/9ddfdfffdf",
  "fffeffffffefffffeffffffffbfffbbbg11/bfffbg17/eg17/bg37/eg27/bfffdg23/dg13/bbg26/efffdf",
  "ffbdg28/eg12/bg14/dg16/cedg58/cddfffffffccdffffffffdg19/effffdffffdffffffffddfdfdfdfff",
  "deg10/dg19/dg49/dfceg28/cg19/dfdg307/eg154/bfffbg31/eeg22/eg35/cdg17/dfdfffffffffbffff",
  "fceeg12/bg32/ecfeg20/ddg25/bffddeg40/eg31/bg15/eg11/effbg20/efbg11/ag44/dg48/dffffffff",
  "fdfcffdffffffcfdg11/eg15/dcdefdcffffdg11/dfffffffffeffffdg53/dg17/dfdfcecfffdfffffffdg",
  "22/dg12/dg13/dg25/bg11/bfffbg25/bfffbfffffbg76/cg14/dg46/dffdfffdfdffffffffdfffffdg13/",
  "eg18/ddfdg88/dg15/dg21/dg13/dfdfffdfffffffdg583/bfecg14/9ffdg26/bbg10/8fcfffbg29/effff",
  "ffeg24/ddg10/cffffdefffffffff9g36/bg10/bg17/dfffffffdg22/dg12/dffff9fffffbg292/"]

/-- Packed bitset 11 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask11 : Nat := sunMask% [
  "g22/bdg16/bg42/dg22/bg35/bffffdg11/dfdg48/dffffdg33/dfffdffffdg180/dffffffffdfffffff9f",
  "fdg26/bg24/dg10/bfffdg40/dg303/dg10/bg35/bg11/bffffbg35/bfbg52/bfffbbbg11/bbffbbg12/eg",
  "39/bg19/bg18/efefffbffbfffffffbg29/bfffbg25/bg10/dg28/dfffffffbg15/d9ffeg16/cfffffffdf",
  "dfffffffffddg39/eddfffffffeg35/dg13/edfdfdfdfffdeffffffefffdg13/dddfffdg29/eg21/cg26/d",
  "ffcfcg17/cg21/eg47/eg22/eeeg58/beg298/eg10/bg35/eeg49/ddfffffffbg18/efdfffffffffbfffff",
  "cfefffffdffffffbg17/bg15/eebg14/dfddffdg31/cg21/8g12/eg12/ebg23/bg15/eg11/effbg20/efbg",
  "11/bg27/eeg15/dg60/eg14/dffffffffeg15/defefddg16/dfffffffdfeffffeg13/9g61/ceeg34/dg11/",
  "9efdg37/bg41/afffbg65/bg16/efffffdffffffffdg53/dffffdg25/efffffeg13/cg21/dfffffffddg56",
  "/dffdg28/dffffffffdg14/ddffdfffffdfddg586/eg14/dg30/eefffffffffcfeg23/eg16/efeg22/ecg1",
  "0/efffeg11/9g47/bg365/"]

/-- Packed bitset 12 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask12 : Nat := sunMask% [
  "g18/dfdfbdg16/bg31/dg19/dfffffffffdfffbfffffffdg27/bffffdg23/eg77/dfffefeg21/efcg159/b",
  "fdg14/9fddfffffffffbg16/bfdfdfffffffbg11/dfdfffffffffbfdfdg20/bg19/dg305/dg11/dg34/eg1",
  "4/bg35/bfffeg15/bddfdfffdffffeg21/bfffbbbffeffffffffbbffbg13/eg35/bfffbg19/abg17/effff",
  "faffbfffdfffbg19/cfdbffffffbfffbbg28/bfdffffdg28/dfffffffbg15/dfffcg12/cfffefcg58/cddf",
  "ffffffeg35/dg13/ddfdfffdfffeceffffeg24/cg52/eg28/eg19/dfdg439/efffffbg16/bfffbfffffdg2",
  "5/eeg46/dffddfffffff8bg17/efdfffffffffbfffffeg12/dfbfffdfdg11/bg15/cg49/9fffdeg21/ag12",
  "/eg37/bg15/eg11/effbg20/efbg11/bg27/eeg64/dfffffffffdfcffdfffffdffdffdffffffffeg15/ded",
  "efdcg16/dfffffffedeg78/dfdg51/dg11/dg25/bg41/bfffbg19/bfffbg41/bg16/cg14/dffeg40/dffdf",
  "fddffdfdffdg21/dfffefffffeg12/ddfdg32/dg47/dfdfffffdg15/dfffffffffdg11/dg15/dfffdfffff",
  "dfdg586/cg14/9ffdg26/bbg10/9ffdg32/dffffffefeg22/ccg10/cg15/9g47/bg13/eg11/dg15/dfdg17",
  "/dg303/"]

/-- Packed bitset 13 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask13 : Nat := sunMask% [
  "d9bg15/dfffddffffffffbf9ffbffbg30/dffffddddfffdg19/bffbffffffff9ffffddffddf9bffdf9bfff",
  "ffffbffdfddg11/dddfffdddffddg37/dfffddffffdg20/dfdfdfffffffdfdfffdfdffddfffdddfdfffdfd",
  "g164/dfffdg17/dg38/dfdfffeg20/dfffffff9cfddffeg17/efdg320/eg29/eg18/eg23/bfffbffffffba",
  "fffffaffffbffff9g12/ebffffbfbf9fafffffaffebbffffffaffcffffffffbbbfbbg13/efeg15/cfddffc",
  "feg35/cfffdfdbbfffffff8bcfbe8bfbfffacbfbffeg17/cdfffffffbfbfbg15/efbfffffffdffddffffdf",
  "dg30/9ffffdffefffffffbfaffcf9g24/dffdfdffffffcfeddg25/efefffffffffefeddffcfffdeg18/dfd",
  "ddfffffffcffddffffffddfdddceedfdfdfdffecedffbcff9g13/dfffdf9fffffffffddffffbg13/afffbg",
  "19/dcg17/bfffbfbffbffaffbfffffffbdffdffffff9fbfffbfbg16/cfffdfdfffffefffffffbfdg38/eff",
  "dg20/bffffffbg10/ag11/abfffffffffeabffffffdbfafffffdffd9fdffddffffdffffffdg19/eg23/cg2",
  "9/9ffd9ffffdffbffdffaffdg35/dfdffeddfffffddg32/effffcfdfffcg21/dfffffffffdddfcfdffffff",
  "ddfefffdffedfffeedff8ffdffefffffcfffffdffdg14/bbg65/bg11/bffffbg12/efdffeafffffaefbfff",
  "fefffffcg11/ddfffffbffbffbg15/efbg14/cfddffdfeg29/cdffbeffffdfdg20/efefbfaffffffffebff",
  "fffffbfffffffffbfffbfbbg12/efeeffffffffefeg35/bfbg10/effbg13/aefbg15/effdg22/dg30/efef",
  "fffffffdddfefdg17/dffffffdefefdffeeffdffffdcffefdfdfffffcfefffaafffffffffdffd9bffffffe",
  "feg31/bfffffffdffddffcfdg21/9fffffbffffffffbff9edffffffbbedefffffefffeabdff8ffdfffffff",
  "f8ffdffdfffffafeg27/abefffffffffcffdfffdfdg21/9fdffffffffbfffffffedff9dfdffc9adfff9fdf",
  "fffffffbefebffffeffcffd9fffffffcffcffffffbg34/dfffffddddffffdg13/bfffbfffffbbaffbffbff",
  "ff9ffdf98bfcfffefcfffbbdbfffbfbfbfffff9ffdbffffdg32/bfffbfffffffdffddffffddg43/bfff9f9",
  "fbdffffbg298/9bf9g17/ddffffffffbf9dffffbbg41/dg13/bfffbffbfbffdfffdf9fdfffdfdfffbfdf9f",
  "fffffffbdg722/"]

/-- Packed bitset 14 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask14 : Nat := sunMask% [
  "ffbg34/bffbg62/bffbg20/bbg13/bffffdg13/dfffffdg42/dffffdg48/ddfffdfffdfffdfdg168/dg17/",
  "dg44/eg53/eg322/eg29/eg46/bg44/bfbg10/ebbffffffbg11/bbbfbbg13/eg17/eg43/eg16/befbfbbfb",
  "ffffdbfbg29/bfffbg17/bfffffffdffdg56/bffdf9g27/dfdffffffffeddg27/efffffffffeffddffffff",
  "feg49/edfdfdfdfffceg165/dfffffeg102/abg10/abg168/dfdfffddg44/efffffcg35/cfdfffffffdfef",
  "ffdfffdfffeffff8ffdg99/bg29/efdfffafffffbeffffffefffffdg21/bffbg15/efbg14/efffffdg36/e",
  "ffffdfdg20/efffbfaffffffffeg24/bg13/eg11/eg37/bfbg10/eg17/efbg15/eg56/eg11/dg37/eeffdf",
  "ffffcffeg15/bag55/bg57/edffffffffedeg10/eg148/bffebffffeg14/effcg41/dg13/dg39/dfdeffcg",
  "16/bfbfbffffffffdbffffdg102/df9ffdffffbg298/9bg19/dg17/bbg62/bg10/dfdfffffdfffbfdfdfff",
  "fffffbg723/"]

/-- Packed bitset 15 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask15 : Nat := sunMask% [
  "dfbg20/dg13/bffbg36/dfffffdg22/bg21/bg13/bffdfdg13/dg48/dffffdg37/dfdg17/dfffdfdg168/d",
  "g17/dg44/eg29/cfdfffeg17/efdg405/bg49/effffffffeffeg27/eg61/eg15/efeg10/eeffbg20/effff",
  "ffffbfffbg36/dg48/bffef9g27/dfdffffffffeddg39/eddffdfffdeg30/cfffdg14/edfdfdfdfffceg16",
  "5/dg108/ag11/ag169/dfdg10/dg38/dfdfffeg31/dfdfcfdfffffffffefffdfffdfffefdffcffdg129/ef",
  "dfffafffffbeffffffefffffdg21/bffbg15/efbg14/dfddffdg31/cg32/efefffaffffffffeg24/bg13/e",
  "fefffffffffefeg37/bg10/eg16/aefbg15/eg56/efeffffffffdfffffdg24/dffefdg12/cffffdfffffff",
  "ffefffbag13/9bg108/edeg10/eg28/ag29/ag11/eg59/eg20/efffffefffffddfffffffeffcg55/dg23/b",
  "fag16/abfcg16/bg12/dfffffdg104/9fbdffffbg1161/"]

/-- Packed bitset 16 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask16 : Nat := sunMask% [
  "g147/dg13/dfffffddffdg38/dffffdg27/dfdfffffffffdg14/dffdfffffdg164/dg66/eg28/9dfdg23/d",
  "g350/eg53/bbfffffbg174/bfbfbg20/ddfffffffbfffbg17/bfffffffdffddg37/9g17/bffdf9g24/dffd",
  "fdffffffcffddg25/efeg12/ddffeffffeg20/dfdfffffffcffdg15/edfdfdfdfffcedg26/bg29/eg24/cg",
  "21/bg29/dg24/cfffffdg96/ag11/ag11/affffffffbfffffffdfff9fdg15/dg73/9fff9g52/dfdfffddg4",
  "4/efffffeg21/dfffffffffddffcg11/efffdfffdfffffdffcffdffffffffeffffffffdg81/bg11/bg17/e",
  "fdfffafffffaeffffffefffffdg11/ddffffffffbg18/eg16/efffffffeg29/cdffbeg27/efffbfag27/bf",
  "ffffbbg12/eg11/eg37/bfbg30/bg15/eg56/eg14/eg34/efffffffffcffeg11/efffeg10/dffd9bffffff",
  "eg33/bfffffffdffddffeg38/bg13/edg11/efdffcg11/cg11/efeg27/eg11/cg49/efffffffffe9affffd",
  "g11/effbfffffffeffddg10/dffffffbg34/dg13/dg24/baffbffbg10/effdfffefdfffbbdbfffbfbfbfff",
  "fffffdbffffdg44/dffddg55/9ffdg303/9bg20/dg16/bbg62/bg10/9g13/dg10/bdg722/"]

/-- Packed bitset 17 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask17 : Nat := sunMask% [
  "fbbg34/bffbg65/bffffffffbg11/bbfffffbfffffffbffffddg11/ddffffffdffddg37/dfffddg25/dfdf",
  "dfffffffdfdfffdg10/ddfdfffdfdg168/dg17/dg44/eg20/dg34/dg350/eg54/afffffag174/bfbg23/df",
  "ffffffffbfbg29/dg60/9g27/dfdg36/eg13/eddfffffffeg18/dfdddfffffffcffdg15/edfdfdfffffced",
  "fffdff9g13/dfffdg17/bg17/bg19/dcg21/bffffbffeffbg18/dg30/dg78/bg17/ag11/ag11/affffffff",
  "bfafffffffff9g17/dg43/eg29/dfff9g13/ag38/dfdfffddfffffdg44/eg21/dfffffffffddffcg11/eff",
  "fdfffdfffefdfffffdg14/dg17/bbg77/bg17/efdfffafffffbeffffffefffffcg11/ddffffffffbg18/eg",
  "54/cdffbg32/bfaffffffffeg22/bfbbg12/eg11/eg50/eg17/efbg72/efeg12/eg29/eg14/cg14/efffbg",
  "13/d9bg40/bg10/ddg41/bff9g11/dg11/afdfffffdg11/dffdfffffag29/ag11/cffdg27/9fdg26/ddfdf",
  "ff9fdg11/ebffffefffffd9fffffffeffcg41/dg13/dg13/bfffbfffffffbffbffbg10/effcfffffcg10/b",
  "g12/dfffffdg44/dffddg55/9fbdffffbg1161/"]

/-- Packed bitset 18 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask18 : Nat := sunMask% [
  "f9dfffefffffffff9fdfdfddeg11/ebffbg13/dbdf9fd9ff9dfffffddfffddg12/cfdfbfffffffcfff9fc9",
  "dffdf9ff9g12/dffffbfffffbffdfdg11/dddfeffffcefcdfffffffeefeg17/cdfccffdfcfffdddfffdg13",
  "/dfffdfddfdfdfffcdfecfcfffdfdffffffffddfddffcfcg168/dfffffff9bdddffffffffag16/9bd9dfdf",
  "dfdg13/98cfffffffff9fdfdf9fdfdg14/af9dg10/bdffefdg297/9dffdg12/dedg33/8fffff8fdfff9fdf",
  "fbg30/affffbebfffffag10/99fffdfffffffedfffffdfffeffeffffffffdfddffcffcffffffffeeg16/ce",
  "dcffecdcfffffffffdfdfffcdg21/cffcfffffffffcfcg15/efffffcdfffffcaffbffafffffa9bffffffff",
  "cadbffffffafffbbg18/9fff99affebfdffffdg18/bfdf9fcfefdg11/bfffffffbfffd9ffcfbbfffffffdf",
  "cfffffefffffcfddfcffdg13/eg16/cefcffcfccddffccdffdeffdeg13/efffddddddfffffffcfefdffffd",
  "fffffffdffdfdfdfdfffcccfffdfbfdfffbfffff99bdffddddff9fbffffffeeffbbg12/dff99fefffbbg12",
  "/ccg10/cfff9ffffffbffff9feefbg14/dff9d9fff9bbfef9g20/dg41/cfffdfffffdfdfffdfceg14/dffb",
  "g17/effdg20/affffffccffeffefffffcdfffcdffffccdg25/effcdfcfecffcffcdfdfdddfcfcfffffffff",
  "dfdfdfffdfffefecdfcfdcg14/dffddfffccg10/efffeg11/dfddg14/eg29/efefffddcdffeeg16/ddfffd",
  "cfeddfefddfdfefddg11/ddffcdfffecdfff9f9g15/effffaafbdfffffffaafbg14/8af9dffcg17/bg10/9",
  "fffdfffffff8ff9dffffffff8f9dfffffffdbf9fffcfdfffafbfff9c9fffffefffff8fffeefffffd9dg11/",
  "bg15/c8bffffe9ffffffffdcddff9g25/d9ffcdcfffaf89g14/8cfbfffffffffeaffaffffffffabfffffff",
  "efeffbfffffffffabbg12/afeaffffefbfafeebbg20/efbg16/afffffeg16/eafbg23/dfeeffdg12/eefeg",
  "14/dfdfffccceffcfcefdddfffdfcdffdffffffefefffdffffdffffffccdefdg12/dffffdfcfefffcdefff",
  "beg13/9bffffff9affdbg26/dfff98cf9f9fff9bdddfffdecfffffffffdfdfff9fdffbffefdbfffffff9ff",
  "dfffffff99ffdbfffffffacffffff9fdfffbfffffbffffffdd8fffdg25/8bf9ff99fd9daffdbdddfddd8ff",
  "ffdffffff8fff9ffdfddfffffffeffbfffff99g14/9f9bffdf9bffbfafffffafffff89fffffffcefcfffff",
  "fffeeg30/defddfdddd9fdffdffffff8fdf9f9fffdbaff89bcadffdfaf89fffffff9bfdddffd8bffffffff",
  "bfffffffbfffff99fffddg38/9bfd9fffdd9fddffdfddg10/9fdfffdddddf9ff9fffbffffffff9fffffff9",
  "ff9dff9dffff9d9bg165/efdg33/efdfffffdfffefdg23/dfffffdfffefdg11/dg11/dfffefffffeg297/e",
  "ffefffffffffecdffdfffdfffffffeeg16/ceefdfececffcffcdfdddddfdddfffffffffcfcfdfdddddfcfe",
  "fdfeefefffcfddg15/ccg298/efffafffffffffdfffffffbbg10/aag16/eeg12/efdfdfffdf88g12/efdfd",
  "9ffdf8g12/8ffdg20/cffff"]

/-- Packed bitset 19 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask19 : Nat := sunMask% [
  "g18/dffffdg16/bg65/bg35/bffdfdg11/dddg48/dfffddffffdg28/ddffdfdg23/dg168/dg37/bg24/dg3",
  "7/dg17/dg350/bg54/bfffffbg52/effeg27/efeg59/eg15/efffffeffffffeeffbffeg16/eedfffffffbf",
  "ffbg36/dg28/dg19/bffff9ffeg24/dfdg50/eddffdfffdeg30/cfffdg12/dffdfdfdfdfffcedg23/ddfff",
  "fdg51/cg26/dffeg19/dfdg127/eg23/ag263/eg23/efffffffdg32/bbg67/dfffffffffbg17/efdfffaff",
  "fffbfffffffefffffcg11/ddg11/bg15/eebg14/dfddffdg31/cg21/8g12/eg12/ebg23/bg15/eg11/eg48",
  "/eg16/eefbg72/efeffffffffdfffffdg24/defefdg12/dffffdfffffffcfefffbeg13/9g61/deeg34/9g1",
  "1/9g11/efffffffdg19/dag29/ag11/effdfffffdfdg39/dg17/dg11/efffffefffffddfffffffdffcg50/",
  "dffffdg22/dbfafffffafeffffffff9bfdg15/bg13/ddg56/dffdg28/dfffbg16/9ffdfff9g176/dg33/eg",
  "11/efdg35/dg33/eg297/effeg14/dfffdg25/eeefffffffffcffddg35/dffefefffcfdg16/ecg440/"]

/-- Packed bitset 20 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask20 : Nat := sunMask% [
  "g18/dfdffdg16/bg15/dg15/dg19/dfffffffffdfffbfdfdffdg22/bfffffbffffdg23/eg38/cffffdg33/",
  "dfffefeg21/efcg176/9fdddffffffffbg16/bbdfdg19/dfdfffffffffbfdfdg20/bfdg12/dffffdg316/d",
  "g33/bg11/bfdffbg35/bfffffffag10/bbfffdg14/dfffeg11/dfddffdffcg26/efdg18/dffffdg34/efcg",
  "15/efffffedfffffdfffbfffffffffbbffffffffcfdbffffffbfffbbg28/bfdffffdg24/dfffdg19/bfffd",
  "fffcg12/efffffefffffefddfdffdg44/cfdfffffffeg47/dffffdfffffffeceg17/ddffffdddfffdg51/e",
  "g14/dg11/dffeg19/dfdfffffffeg431/efffffbg26/dfffffffbbg16/aag34/bg11/dffddffffffffbfdg",
  "15/eg11/bg13/eg10/dfdg11/bg15/cg17/dfdg29/9ffedeg21/ag12/eeg11/ebg24/bg26/efbbg20/efbg",
  "22/eg16/eeg64/dfffffffffdfcffdfffffdffdffdg24/cedffdg12/dffffdfffffffedefffbg14/9g61/d",
  "eg35/bg10/dfffdffffffffeg28/bg29/bg11/bfffbg19/bfffbg41/bg22/ddfffffffdffdg40/dffddfdd",
  "dfdffffdffffffffdfdg10/ddfdfdffdfffdffffffffdffdddg13/bg13/ddfffdg47/dddfdfffdg13/bfdf",
  "ffffffffdffdfffbg16/9ffddffbdffffbddg587/eg14/dg41/dffdg22/cfffffffffdfffffeefefffeg18",
  "/ccg298/eg34/bg30/eg10/eg12/eg22/bg23/effff"]

/-- Packed bitset 21 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask21 : Nat := sunMask% [
  "fbg35/bffbg65/bffbg32/bg343/bg24/eg16/bg389/eg53/ebg180/eefffffeg16/eeg12/bg25/eg51/bg",
  "12/bg15/efffffefffffeg38/eefeg10/efffffffffeg30/eg29/eeeg18/bbg22/bg17/bg19/eeg21/bfff",
  "fbfeeg27/bg145/ag10/eg71/eg29/eg114/eg59/eg29/eg10/bbg89/bfffffefffffafffffbeffffffeff",
  "fffeg24/bg15/efbg50/efefffffebg14/ag16/affffffffeg25/bg24/efeg48/eg17/efbg74/eg10/eg29",
  "/efeg27/efefffbg14/bbfffffffefffbg71/bg37/ag28/bg29/bbg77/bg26/bg79/bffffbfffffffbffff",
  "ffffbfffffffbbg17/bg107/bg16/bffffffbg1020/eg22/bg11/bg17/eg12/eg10/eg59/effff"]

/-- Packed bitset 22 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask22 : Nat := sunMask% [
  "g64/bg29/bg11/bg35/bg26/eg83/eg232/bbg23/bg10/bg38/bg303/bg52/bfffffag41/efffffeg17/bb",
  "g186/effbffffffeg27/bbg36/efeg26/bffeffbfffffffffefffffefffffeg44/efefffffeeffffffffeg",
  "60/eeeg11/bfffffbbbg23/bg16/bfffffbbg13/eg29/efbg27/eg151/effeffefffffeg44/effeffeffef",
  "fffffffeg23/effeffeg26/eg10/efffeg59/efefffffffffeg23/efefffeg25/effffeeg27/aag10/abfb",
  "g14/bbg23/bg10/bg11/bffbg21/bfbfffeg11/bg13/ag40/effffffeg42/bffefffffffag15/aeg11/eag",
  "11/ag10/eg14/bg22/bfffeeg22/efbg16/bfffffeg17/afbg45/eg20/effeffffeefffffffffeg59/efef",
  "ffbg14/bbfffffffefffbg49/eg67/bfffffbfffffbffffffffbg29/bbg34/bg20/bfffffbg17/bg153/bg",
  "13/bg44/bbg28/bg14/bfffbg16/bffffffbg210/eg11/eg35/eg29/efffffeg725/efffag17/bbg10/abg",
  "30/efffffffffeag12/efffffffffbg36/effff"]

/-- Packed bitset 23 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask23 : Nat := sunMask% [
  "faeafaaae98fffffffaaff88g12/abe89cabe888fbeaa8aaff89bbff99ffffffbff999aae988eeeddceeee",
  "ccfffdddefe888aaf8c8baf9c8fffffffffbbbbae88ffaea88fefcfeeefccfffffffeefdcfeffcceffffff",
  "effccfeffcfefffcfeffffffeffdcffffedefffddfffffffeefddeeeffcefffddfeffccfeefeceg15/ddfe",
  "efcceeefccefbccf8bac8cffffffffeffeebfcbc8ffffffbbc8c8fbcfc8bbc8f8faefebbbfdd9bfc8d8bfd",
  "9d9bacbc8fecddcbefbc8ffddddbfcfc8fefcccbafac8fffffffbd9dbbac8cfbac8c8fac9ffbac98g13/bf",
  "d99g15/ccdfbbc8afbbcf8fbacc8fbfd99fbfd99fbac98fffcddfbeca8fffdddfbfc88ffffffffafccffff",
  "ffffbd99fbaf8cfffffffffc8f8aac88fffffffaad989ffeeeeffffffefccccffffffefe8b8fbdf99aacca",
  "dafc898bfd999aacf8aeeeddcaeca8fffddddafc9c8aadfc8aaf8c8ffffffffd999ffffffbac888ffc8f8a",
  "fc88fffffffaedd88afc898ffffffafc888bfd999bfebaaeecfcdffffffaffc98bfd9bfaec98deecddcaed",
  "a8afffffdafc888bed8d8aef8cafffffffff9f9ffffffaef8fcfac8f8bbdd9fffffffabd9d8g12/afc988b",
  "fd9d9abc8a8bacf89aacc89afc89abffbbbffffffeeffddfecefcfffdddafc888efdcccaaf8c8fffffffbd",
  "999aee888aacf88ffd8f8aad8efffffffbfd9a8aff8b8ffffffabd8a8bbd9b9efddecafdfa9fadca9fffff",
  "fbff9b9aad9e8eedfffaedaa8fffffdeff8afabf8efaafaeag12/aaf8aaaadca8fbdfffbbffbfffffffaad",
  "f89afcf88ffffffabcf88efcfccabefa8afdf89abcf99ffefbabfdf99aacf88eecfdcafefaaffdfddefcfc",
  "cbaffeaaafffafffffffbdf9faacf88aacf98ffffffaecacfffffffaedbc8ffcac8ffffffafcac8ffdac8a",
  "fcae8ffffddaecfcdefcad8bfdbd9aedfc8eecffcaefbc8ffdfddafcfffaefafabfffc8ffffffffdbd9fee",
  "eccaecac8faebfefed88ffffffffad999ffc8a8ffffffffc89afbc889fbc8a8ffffffffce89ffcf9fffd9b",
  "9facdfffffffffeca88ffddddffff99fad8c8faf8f8fffffffbf9f9fffffffac88cg289/afafafefaaffff",
  "fffaafbeaaffaabffffffebffbaabfaafeffeffaaffabaafeabaffabaffffffeffbaaeefffebffbbbfffff",
  "faffaaaaafbeaeefeeefffffffbfbfbaffafaeefeeefafdfaeeedcfffffffaaf98bafe98affffffabf98aa",
  "be98aefedeeaaef8baaeffbafeffabff99baae98affeddfaeeb8effffffbff9dfbbffdbabf9cafffffffbf",
  "99bfae99afffffffbdbf9aacb8fffffffaadb88afcb88g12/abdff8abeaaaaecfc9eefecdafcf98bfdb99a",
  "acffaffdfddfeea8cffdfddafcb9caadac8affac8fffffffbfbbbaacf88fffffffaeafafaeaag11/aaffeb",
  "aafffffffbefaaffeaaeffeeeefaefabfaeeafffeabafffbbbfaebbafeeffefeeaaefffffffffaaafafaea",
  "fefeeg14/beaaafaeffafed8fabec88fffffffaedf88afcc8cffffffefecccafc888bfd9b9aecf89afccf9",
  "afc8f8ffd999aed988eecddcaeeaaaffdddffffc88aedcc8aff8c8ffffffffd9ddbef888eeccccfacffcfb",
  "dfbg13/efff88g12/ebcf88ebefeaefcff9eacf89efcf98ffdfddeacffceecffceecf88ffdfddffffffeef",
  "ffafaffcfffffffffdfddefcfcfeacf88fefcfcaaf8cffffffffefdceaff98cffffffabff8cabf89cabf8b",
  "cbbfffdfffcfdaff89ebff99daaf99ceeffddaffa8cfffdddffffffaaf8eeaaf8ccg12/baf8fcaaffcfffd",
  "dfdeedcefffffffefdfecefcccdffffffefcccfffcccdefccecffffffefcccdffcffcffddddfeedccfecdd",
  "ceececcffffffeffccceedecceefcccffffffffddddeecceceeccedfaf8fffbd99fffffffaadd8fafd88ff",
  "fffffabd98febd98fafd8efffffffaafc8fffd8dfbff99faafbafeedddfaedaafffdddfafd8ffaaffefaaf",
  "ceffffffffbd99faad8fffbd99ffac8ffaac8ffffffffbad9ffafeaffffffffefccffffffffabc8fffecff",
  "fbacfffefcaffbfd9ffbfc9ffeecdffeedfffffdfffaff8ffaadcffaff8fffffffffbd9ffbbd9ffaac8g14",
  "7/bfcf9facc8ffffffffadff9ffcc99fffffffffc8dffcc89ffccedfffffffacc89ffcc99ffdff9faefbbf",
  "ecdddfedecffffdddffcd89fedccffafcc9fffffffbff99facc89facc89fac9f8aac88fffffffbbdf99g12",
  "/abc888ebc888abc8a9aacf89fafc89afeabfbfd999aac988fedfdffeca88ffdfddafc888aad8c8g14/d99",
  "fffffffaacc88ffffffaac8ffffffffaaddf9afc8g14/efccfdabccffbbdffbaafcf9afc8fdbffbfbaac9f",
  "9eecffdffcaf9ffddfdafccf9aadafbaafff9g12/aac8f9ffffffffc8f9ffc8cfffffffaff988bff999fff",
  "fffefccccbfdb99afcff8afff8dafcc89aff898bfdd99afebafefcddcafca88ffddddafc8f8afdac8aff8d",
  "8ffffffffd999afd8c8afc8f8feccfcaac8ffffffffbadbfcafc8f8ffffffaff8f8afc8f8efecfcbbdff9a",
  "aeef9ffffffbfd9f9aac9fcfecffeaefaf8ffddfdefecfdaed8fcaaf8f8fffffffff9f9aadcf8aaf9f8fec",
  "9f8fac9cfffffffabdbf8afebefffffffabf9c8fbcdc8abc9e8aacfc9bbddd9ffc9d8bfd9d9aaf9c8eecdd",
  "ceecbc8ffddddafc9cfbbffd9aaf9c8fffffffbd9d9eecdccaecdc8"]

/-- Packed bitset 24 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask24 : Nat := sunMask% [
  "faeafaaae88fffffffaaff88g12/abe888abe888fbe8a8aaff89bbfd99ffffffbff999aae988eeeddceeee",
  "ccfffdddafe888aaf8c8aaf8c8fffffffffbbbaae88ffae888fefcfeeefccfffffffeefdcfeffcceffffff",
  "effccfeffcfeeffcfeffffffeffccffffcdefffddfffffffeefddeeefecefffddfeffccfeefcceg15/ddfe",
  "efcceeefccefac8f8bac8cffffffffeffeebfc8c8ffffffbbc8c8fbcfc8bbc8f8faefebbbddd9bfc8d8bfd",
  "9d9bac9c8fecddcbefac8ffddddbfcfc8fedcccbaf8c8fffffffbd9d9bac8cfbac8c8fac8ffbac88g13/bf",
  "d99g15/cccfbbc8afbacf8fbacc8fbfd99fbfd99fbac98fffcddfbeca8fffdddfbfc88fffffffbaf8cffff",
  "ffffbd99fbaf88fffffffffc8f8aac88fffffffaad989ffeeeeffffffefccccffffffabc8a8bbdf99aacc8",
  "9afc898bfd999aacf88eecddcaeca8fffddddafc888aadfc8aaf8c8fffffffbd999ffffffaac888ffc8f8a",
  "ec88fffffffaed988afc888ffffffafc888bfd999afeaaaeecfcdffffffaff898bfd99faec989eecddcaec",
  "a88fffffdafc888aed8c8aef8c8fffffffff9f9ffffffaef8f8fac8f8bbd99fffffffaad988g12/abc888b",
  "fd999abc8a8aacf89aacc89afc898bffbbbffffffeeffddfecefcffddddafc888eedcccaaf8c8fffffffbd",
  "999aac888aacf88ffd8f8aad8afffffffafd9a8aff8a8ffffffabd8a8bbd9b9efdcecafdfa9fadca9fffff",
  "fbfd9b9aad9a8eeddffaedaa8fffffdaff8afaaf8efaafaeag12/aad8a8aad8a8fbdfffbbffbfffffffaad",
  "f89afcf88ffffffabcf88efcfccabcfa8afcf89aacf89ffefbabfdf99aacf88eecfdcafefaaffdfddefcfc",
  "caaffeaaaffeafffffffbdf9faacf88aacf88ffffffaecacfffffffaedbc8ffcac8ffffffafcac8ffcac8a",
  "fcae8ffffddaecec9afcad8bfdbd9aecbc8eecffcaefac8ffdfddafcfffaefafaafffc8ffffffffdbd9fec",
  "eccaecac8faeafafac88ffffffffad989ffc888fffffffbc888fbc889fbc8a8fffffffacc89ffcf9fffd99",
  "9fac9fffffffffeca88ffddddffdf99fad8c8faf8f8fffffffbf9f9fffffffac888g289/afafafafaaffff",
  "fffaafbaaaffaabffffffabffaaabfaafeffeefaaffabaafeabaffabaffffffaffbaaeefffebffbbbfffff",
  "faffaaaaafaeaeefeeefffffffbfbbbaafafaeefeeefaf9faeeedcfffffffaaf98bafe98affffffabf98aa",
  "be98aefedeeaaef8baaedfbafeffabff99baae98afeeddfaeeb8affffffbff99bbbffdbaaf9cafffffffbf",
  "99bfae98afffffffbdbf9aaca8fffffffaadb88afca88g12/abcaf8abeaaaaacf89eefecdafcf98bfdb99a",
  "acbf8ffdfddfeca88ffdfddafca88aadac8affac8fffffffbfbbbaacf88fffffffaeafafaeaag11/aaffea",
  "aafffffffbefaaffeaaaffeeeefaefabfaeeafffeabafffbbbfaebaafeeffefeeaaafffffffffaaafafaea",
  "fefeeg14/aeaaafaeffafec8f8aec88fffffffaedf88afc888ffffffefccccafc888bfd9b9aecf89afccf9",
  "afc8f8ffd999aec988eecddcaeeaaaffdddffff888aed8c8aff8c8ffffffffd999aef888eeccccfacff8fb",
  "df9g13/efff88g12/ebcf88ebefaaefcff9eacf89efcf98ffdfddeacff8eecfdceecf88ffdfddffffffeaf",
  "ffafaffcfffffffffdfddeecfcfeacf88fefcfcaaf88ffffffffefdccaff88cffffffabff8cabf88cabf8a",
  "cbbfffdfffcfdaff89cbff99daaf98ceefdddaefa8cfffdddffffffaaf8ccaaf8ccg12/aaf8fcaaff8fffd",
  "dfdeecccfffffffeeddccefcccdffffffefcccfefcccdefccecffffffefcccdffcffcffddddfecdccfecdd",
  "ceececcffffffeffccceedccceefcccffffffffddddeecccceecccdfad8ffbbd99fffffffaad98fafd88ff",
  "fffffabd88fabd88fabd8afffffffaafc8fffd89fbfd99faafbafeedddfaeda8fffdddfafd8ffaaffefaaf",
  "8cffffffffbd99faad8fffbd99ffac8ffaac8ffffffffaad9ffafeaffffffffefccffffffffabc8fffecff",
  "faacfffafc8ffbfd9ffafc9ffeecdffeeceffffdfffaff8ffaad8ffaff8fffffffffbd9ffbbd9ffaac8g14",
  "7/afcf9facc8ffffffffaddf9ffcc89fffffffffc89ffcc89ffccedfffffffacc89ffcc99ffdff9faefabf",
  "ecdddfececfffddddffcc89fedccffafcc9fffffffbdf99facc89facc89fac8f8aac88fffffffbbdf99g12",
  "/abc888abc888abc8a9aacf89fafc89afeabfbfd999aac988eecddffeca88ffdfddafc888aad8c8g14/d99",
  "fffffffaac888ffffffaac8ffffffffaad9f9afc8g14/efccfdabc8ffbbdff9aaccf9afc8f9bffbfbaac9f",
  "9eecdfdfecaf9ffddfdafc8f9aad8f9aafff9g12/aac8f9ffffffffc8f9ffc88fffffffafd988bfd999fff",
  "fffefccccbfd999afcff8afff89afcc89aff898bfd999afebafefcddcafca88ffddddafc8f8afd8c8aff8c",
  "8ffffffffd999afc888afc8f8feccfcaac8ffffffffaad9f8afc8f8ffffffabf8f8afc8f8efccfcbbdff9a",
  "accf9ffffffbfd9f9aac9f8eecdfcaefaf8ffddfdefccfdaad8f8aaf8f8fffffffbf9f9aac8f8aaf8f8fac",
  "9f8fac9cfffffffaad9c8afebefffffffabf9c8fbc9c8abc9e8aacfc9bbddd9ffc9d8bfd9d9aaf9c8eecdd",
  "caecbc8ffddddafc9cfbbdfd9aaf9c8fffffffbd9d9eecdccaac9c8"]

/-- Packed bitset 25 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask25 : Nat := sunMask% [
  "ffffffefe9g12/b9g16/bg13/efffaffffff9fffffffff9bg13/efeeecfffdfdeffaabeffbfcfff9f8ffff",
  "fffffbbfffecefffffbffffcffeefefffffffffeffeffffeeeg30/effdfffffffeg12/effffeg12/effeef",
  "fefeg20/effcfffffffffbfcffbadg10/effeeffebeaffffffbbfffbg13/aefebbffff9ffeffbbfdff9ffc",
  "fe8fffffefefbcfffddfdbfffeaffffffbbfafaffffffffd9dbbff8cfffffdffbdfffbbfdg14/bfdddg25/",
  "bbdfdfffffffbg13/dfffffffffbfdfdfffdddg14/bfddfffffffffdfdffffddg153/cfffffcdffffffffb",
  "edd88bfc9faffffffbffbbbg12/eecfcdffffffafff9fbff9bfffdfadeg16/dafffaaffddfdafffdg22/df",
  "ffffcffffddffffffffbbd9fag30/bfefa9aaefebffffffbffbbbg21/dfdbffeaaffdefcg15/bbfafe8aff",
  "fffffffdeffffdcg10/ddecfffcfeg26/dfefffdcedfffffffffdfdffdfecg17/dfffeeffffcg24/effffd",
  "ffffdg17/df89ffcf8bg10/bbg22/ddffefbaffff99g11/effffffffdfddffffeffffffefffffag14/cf8f",
  "ffffbffffffffeceg49/deecfcdefcfdfffffffffdfecffffffeefffeffdffdffffffeefefeffffdcfffff",
  "fffdfddffeecfffffffffeffffeg19/cg35/eg13/dffeg48/dfdg319/afbfeg30/baffabaaffefafffbag1",
  "0/aaefffffbffffbffffffaffbaaeafbfefffffefffffffbfbffaffbfffffffffbg16/bbffbfffff9fffff",
  "ffbbfbg14/eaef8ffeffffefeg11/efffffffffeeeb8fffffffbffbffffffffabf9dffffffffbfbbfffedd",
  "ffffffffbdbffeecg10/adbaebfcbfeg25/ecfefeffecg15/dg19/dffffbbfebdafeaffag14/afcf8fffff",
  "fffbeffffeeag17/bbffffffffbffbbg13/aefbbfaeeffffefbag17/efeeaaefffffffffbfafefefefffeg",
  "16/eeaffbg12/ddg46/dfddefceffffcffcffddddffdffcfffffefeffeeffdddfffffffeefcfceffdfcg10",
  "/ddfffcefffffffffdfffffdg19/cg25/efcfffeecfcfefffffffdfdfffcg27/eeffffffffdg32/bg16/bf",
  "ffbfffffffbbffbg14/bg10/bfffbfffffbg13/bfffbg14/bg22/bg18/edcg13/cfffcg35/efffffffdffd",
  "ffffffffdfffffefedefcg13/edffefffdfdffffffffddfdg13/bfffffbdbg10/dg15/bbfbg20/bbffdfff",
  "dfdfbfffdg13/bfdbffffdfdfbffbfffbffffbg13/dfdfbfdffffbffdg434/bfbffefeeg26/bbfbbbg21/e",
  "efafefbfbfffbbg14/eabbffffffaffafafbfbg17/bg12/bfffffffbfc8g14/bfd9g26/bbffffeffeffafe",
  "fffbffbffffcfffeffffffffbffffffffafffffeefag20/afc8g10/c8ffffccffffffffbff9fbbff9fbg24",
  "/bfffffafcffbaffffbbffdg16/dffffffdffffffffefdafffff9fbffffffffddffaff8g11/cfffffdg13/",
  "cfffefeg53/efffffeeffefcfffdfdeffefffffefefffdfdfffffffffdg11/dffffc9fffbd9g11/bfafffb",
  "g33/bddd9ffcff8fff9dfffffecg31/bfbdbg22/df"]

/-- Packed bitset 26 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask26 : Nat := sunMask% [
  "ffffffefedg12/bdg16/bg24/dfffffffffdbg15/efedfffffffffeag12/dg14/ecefffffbffffcg18/eff",
  "ffeg32/effdg41/eeffefeg20/effcg159/bfdg16/ddg28/dfdg21/dg11/dfdg23/dg16/dg154/cfffffcd",
  "g12/bbbfcdfbffffffbfffbbg24/bfffbfbffdbfffdg21/efffbfffddfdbfffdg33/ddg11/dg34/eff9g17",
  "/bg32/defdg33/efffffeg12/effffeg30/effffeeg40/eeg29/efffffffffdg23/cffbg10/bbg22/ddffe",
  "fbbffff99g28/eg27/cfefffffbffffffffeceg50/eecfcfefcfdfffffffffdg28/efeffffffdfffffffff",
  "dfdfffeeeg34/cg35/eg13/dffeg48/dfdg462/bfffbg31/effffffeg52/afffdg16/dfffffffffbfffffe",
  "cg13/bfffcg29/cfeffffecg15/dg25/bfffdeg39/eeeg30/bg14/aeffbfafeffffeffbg20/eg41/eeag15",
  "/dg47/dfddefceffffcffdffffddffdg13/eg14/efefdeffffdg10/ddg14/dfffffdg45/efdfffeecfcfff",
  "ffffffdfdfffcg37/dg49/bg11/bfffbg25/bfffbfffffbg13/bg60/edcg17/eg43/dffdg20/dg13/edg17",
  "/ddfdg20/dg55/dfffdfdfffffdg15/dg35/dfdfffdfffffffdg585/ccg14/bfddg26/bg11/afeg11/cg21",
  "/eg29/efccg10/cfffffcfffffffffbg41/afefffbg43/dg42/dg95/efffffeg29/dffffeffffbg15/bg37",
  "/bfffbffeffbg43/bfffbg24/"]

/-- Packed bitset 27 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask27 : Nat := sunMask% [
  "ffffffeffdg12/bg17/bg24/dfffffffffdbg13/efefedffffffeffeafeffffdfffffdg14/ecffffffbfff",
  "fcg18/effffeeg31/effdg41/eeffefeg23/eg159/bfdg16/dddg26/bdfdg21/dg11/dfdg20/bffdg16/dg",
  "154/cffffffdffffffffbfffabbfcdfbffffffbfffbbg24/bfff9fbffdbfffdffdg18/afffbbffddfdafff",
  "dg22/dg11/dg10/ddfbg32/eff9g17/bg29/bffdffdg21/dg17/eg17/eg30/effffeeg40/eeg29/effffff",
  "fffdg19/cbffcf8bg10/bbg22/ddffffbbffffb9g28/eg12/bg14/cfeg14/efeg51/ecfcdffcfdffffffff",
  "fdffdg34/ddg10/ddg14/effffeg19/cg35/eg13/dffeg48/dfdg445/bg16/bfffbfffff9fffffffbbg16/",
  "eafffffeg32/ag19/abffdg26/bfffffeg12/dfffffcg29/cfeffffecg41/bfffdeg22/eg10/beffffeg20",
  "/bffffffffbffbbg19/aefffffefbbg20/efag12/bg26/eeag16/dg46/dffdefceffffcffdfffdfdffdffd",
  "g24/eefffdeffffdg26/dg53/dffffecfcfffffffffdfdfffcg28/effffffffdg49/bg11/bfffbg25/bfff",
  "bfffffbg13/bfffbg120/dffdffffffffdg11/dg14/dffffffffdg11/dg13/bfffffbg12/dg39/bbffdfff",
  "dfdfbfffdg13/bfdfffffffffbffffffbffffbg15/dfffdffffbffdg586/cg14/bffdg26/bbffffeffeffb",
  "fffffbfffffffcg21/efffffeefeg22/ccg10/cg57/afcg29/dg15/efdg42/dg80/eg14/efffffeg17/dg1",
  "1/dffffeffffbg15/bg37/bfffbffeffbg43/bfffbg24/"]

/-- Packed bitset 28 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask28 : Nat := sunMask% [
  "ffffffeg15/bbg41/dfffffffff9bg13/efeefdfffdffffffbbeffffdfff9fdfffffffffbffffecefffffb",
  "ffffcfffeg11/eg40/effdg38/eg42/bfdffbag19/bfbfffffffbfffbg13/aeffbg12/bfdff9g15/bffffd",
  "dfdffffebg21/9dbbff9ffffffdfffdg23/dddg29/dg21/dg17/dfdg17/dg16/dg154/cg21/bfc9fbfffff",
  "ffffbfbg24/efffbfbffbbfffdfadg18/afffabffddfdafffdg22/dfffffdg14/bbf9g32/bfffag16/bbg2",
  "2/dffbfffag25/affbafffffffffdeg16/ddeffffeg30/efffdcedfffffffffdfdffdffdg17/dffffeffff",
  "dg24/effffdffffdg17/df8bffcf9bg11/bg22/ddffefbbffffbbg23/dffffeg27/cfeg14/eg52/eecfffe",
  "fcg11/dg10/effffffdg35/eeg15/eg19/dg52/eg370/afbg32/baffabaaffffafffbg11/abffffffbffff",
  "bffffffafffabeeg17/bfbffag29/bfffbfffff9g25/efefffffffffefeg11/eg11/ebg20/affddg10/bff",
  "ffeg10/bdbfffeg12/dbffffcbg27/edfeffffecg41/bfffdffffffag16/cg209/dfddefceffffefffffdd",
  "ffffdffdg14/dddfffffffeeffffeffdfdg15/cefffffffffdg25/dg25/efffffeecfcfffffffffdfdfffc",
  "g27/eeg41/bg16/bfffbffffffffbg17/bg10/bfffbfffffbg13/bg41/bg82/dffdffffffffdg26/dg34/b",
  "fffffbg52/bbffdfffdfdfbfffdg13/bfdbffffdfdfbg27/dfbfdffffbffdg434/bfbffeg30/bfbfbg21/e",
  "ffafefbfbfffbbg14/effbffffffeffffbg21/bg12/bg25/bfd9g26/bg17/bffbffffcg12/bffffffffeff",
  "fffeg23/afc8g10/eg21/bffbfbg30/bffffbfffffbbg35/effffffffbfbg12/effag11/cg23/eg62/effe",
  "fdfffdfdg27/dg11/dffffcbg17/bfbfffbg33/bdfd9ffcff9fffbdfffffeg35/dg23/df"]

/-- Packed bitset 29 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask29 : Nat := sunMask% [
  "ffeag14/bfffbbg14/eefdafe8a8fffff9g11/dfffffffff9bfffefafffffffefeefdg10/bffffffcbff9f",
  "9fffffffffbffffecefffffb9fefefffeg10/eefffffffdfeg12/effffeg12/effffffffefefffdg26/eg2",
  "9/effffffffdffffcfffbag11/effeebffbfbfffffffbcfcbffdfcabbfdfbfaeg11/ebffffdffbg13/efbf",
  "fffddffbfffeag21/9dbbff9ffbfffdbffdbg22/dddg15/dddffffdffffffdg10/bfffffbffffdg17/dfdg",
  "34/9g154/cbg20/bfc9f8ffffffffcb88bfd999bfffbbeecfcg16/bbfffdfbdffffffafdbfbfffffdafffa",
  "ffeddfdbfffdg19/bffdfffbfbffbbg10/bbg18/cfefbfddffbbfdffbecfefefffeg10/bbg14/ecfffffff",
  "ffbfffafefdg21/efebafffffffffdeg17/deefffffcfffffffffeeg12/dffdfefffdcedfffffffffdfdff",
  "ffecfffffffedffdfffffdffffeffffdg23/ceffffdfdffdg19/bbffcf9bffffffffcf8affcfeeffffbbg1",
  "0/dfffefbaffffbbffdfbbg22/effffffeg20/cfeffffffbfffffffeg36/dffbg12/aecfffefcefafffffb",
  "ffdffaffffffeeffffffdfffffffffeefffebg19/eeg15/eg18/edfdffffffffeffeffcdfdfffdg10/eg11",
  "/dffdffcg10/edffdg35/dg11/dg289/eg16/bafbeg19/bbfbbffffffffeffefbaffefbffbbg11/aafffff",
  "fbffffbffffffbfffaafefffeg13/bfbffbffbfffffffffag16/bbffbffffddffffffffbffffabe98ffffd",
  "ffefefcffbffffefefffffff9fffffbfffffffefebg20/bbfddffffffffbfbffffebbffffffffbdbffaag1",
  "3/bfebfcb98g12/efdffdfbffbfeedfffeffecdffff99ffdbg15/eeefffffffdbfffbfefdffcg13/bfbfba",
  "fcg155/deg22/cfdfffffffffeeccefcedcfffffdefcfcfefcefdffeefeffdfffffdfedg14/dfdfffffffe",
  "effffffffddg15/eefffffffffdg25/dcg12/efcfccffffffefffffeecfcdfffffcffdfddffcfffffffffe",
  "efffdg12/eefffeg18/efdg10/efeffeag11/efddfbffdbdfffffffbff9dabfc9dfbfdfdfbg10/afffbfff",
  "ffbfffffbdffffffaffefdfffdfdfffffffffdffbbffdg13/bffcg10/dffffeg15/effecg10/ceffffdffd",
  "fffdg10/eefffffffdffdfffffeffcfffffffeeeg15/edffefffdg27/bfffffbg29/bdfffffdbdg13/bbff",
  "dfffdfdfffffdg13/bfdbffffdfdfbg27/dfbfdffffbffdffefeffaag10/bffdffbffeg11/effffffffbbf",
  "dffffffffbbfffffffeg21/eg10/efffffeefdffbffdg14/bffdffbbfdg291/aebffeg30/beafeffeeeffb",
  "g16/afeabg11/affffffffeeaffffffffag26/bg20/eg19/ddg14/efcdfdbfffffbfffffaffeg11/bfbffc",
  "ff9fffffffffbffffffffeffffbefdg21/afcag10/cg15/aff9fabff9f9g12/bfdbf9g18/affaf8ffddfdg",
  "12/affaf9fffffdeffffaefdffffff9f9g11/beff8ffbffdfffefffffbg11/afffefffbg11/bfaaffffbff",
  "ffffbbg34/eg11/effffffefffebbfffbg18/bbfffbffcbg17/bfafffbg12/ecfbcfc8fffffdbfffffbbdf",
  "d9ffcbf8ffdbd9ffffecg18/bfffeg12/dg14/efefbfffd9"]

/-- Packed bitset 30 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask30 : Nat := sunMask% [
  "ffeag14/bfffbbg14/eefdafe8a8ffffb9g11/dfffffffff9bfffefafffffffefeefdg10/bbfffffcbff9f",
  "9fffffffffbffffecefffffb9fefefffeg10/eefffffffdfeg12/effffeg12/effffffffefefffdg26/eg2",
  "9/effffffffdfffbcfffbag11/effeebffbfbfffffffbcfcbffdfcabbfdfbfaeg11/ebffffdffbg13/efbf",
  "fffddffbfffeag21/9dbbff9ffbbffdbffdbg22/d9dg15/dddffffdffffffdg10/bfffffbffffdg17/dfdg",
  "34/9g154/cbg20/bfc9f8ffffffffcb88bfd999bfffbbeecfcg16/bbfffdfbdffffffafdbfbfffffdafffa",
  "ffeddfdbfffdg19/bffdfffbfbffbbg10/bbg18/cfefbfd9ffbbfdffbacfefafffag10/bbg14/ecfffffff",
  "ffbfffafefdg21/afebafffffffffdeg17/deefffffcfffffffffeeg12/dffdfefffdcedfffffffffdfdff",
  "ffecfffffffedffdfffffdffffeffffdg23/ceffffdfdffdg19/bbffcf9bffffffffcf8affcfeeffffbbg1",
  "0/dfffefbaffffbbffdfbbg22/effffffeg20/cfaffffffbfffffffeg36/dffbg12/aecfffefcefafffffb",
  "ffdffaffffffeeffffffdfffffffffeefffebffffbg14/eeg15/eg18/edfdffffffffeffeffcdfdfffdg10",
  "/eg11/dffdffcg10/edffdg35/dg11/dg289/ag16/bafbeg19/bbfbbffffffffeffefbaffabbffbbg11/aa",
  "ffffffbffbfbffffffbfffaafefffeg13/bfbfbbffbfffffffffag16/bbffbffffddffffffffbffffabe98",
  "ffffdffafefcffbffffafefffffff9fffffbfffffffafebg20/bbf9dffffffffbfbffffebbffffffffbdbf",
  "faag11/bfbfabfcb98g12/afdff9fbffbbeedfffeffecdffff99ffdbg15/eeafffffffdbfffbfefdffcg13",
  "/bfbfbafcg155/deg22/cfdfffffffffeeccefcedcfffffdefcfcfefcefdffeefeffdfffffdfedg14/dfdf",
  "ffffffeeffffffffddg15/eefffffffffdg25/dcg12/efcfccffffffefffffeecfcdfffffcffdfddffcfff",
  "ffffffeefffdg12/eefffeg18/efdg10/efeffaag11/efddfbffdbdfffffffbff9dabfc9dbbfdfdfbg10/a",
  "fffbfffffbfffffbdffffffaffefdfffdfdfffffffffdffbbffdg13/bffcg10/dffffeg15/effecg10/cef",
  "fffdffdfffdg10/eefffffffdffdfffffeffcfffffffeeeg15/edffefffdg27/bfffffbg29/bdffffbdbdg",
  "13/bbffdfffdfdfffffdg13/bfdbffffdfdfbg26/bdfbfdffffbffdffefeffaag10/bffdffbffeg11/efff",
  "fffffbbfdffffffffbbfffffffeg21/eg10/efffffeefdffbffdg14/bffdffbbfdg291/aebffeg30/beabe",
  "ffeeefbbg16/afeabg11/affffffffeeaffffffffag26/bg20/eg19/ddg14/efcdfdbfffffbfffffaffeg1",
  "1/bfbffcff9fffffffffbfbffffffaffffbefdg21/afcag10/cg15/aff9fabff9f9g12/bfdbf9g18/affaf",
  "8ffddf9g12/affaf9fffffdaffffaefdffffff9f9fffffffffbfbaff8ffbffdfffefffffbg11/afbfebffb",
  "g11/bfaaffffbffffffbbg34/eg11/effffffefffebbfbfbg18/bbfffbffcbg14/bffbfafffbg12/ecfbcf",
  "c8fffffdbbffffbbdfd9ffcbf8ffdbd9ffffe8g18/bfffeg12/dg14/efefbfffd9"]

/-- Packed bitset 31 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask31 : Nat := sunMask% [
  "g22/bbg18/efeg20/dfffffffff9bg13/efeeg12/bffffffcfff9fdfffffffffbffffecefffffbffffefff",
  "eg10/eefffffffffeg12/effffeg12/eg10/eg30/eg47/bag11/effeefffffbg11/bffdffafffffffaeg17",
  "/dg16/efbg12/eeg21/9dbbff9g36/dg29/dg76/dg154/cbg20/bfcff8fffffffffbfbffdffbffffffffdf",
  "dg17/bfffdfbdg18/afffafffddfdbfffdg19/bffdg20/bbg22/bg11/beffefeg14/bbg25/bfffafeg23/e",
  "ffbafffffffffdg19/eefffffcg26/dfefffdfedg11/dffffecfffffffedg13/eg29/efffffffffdg19/bb",
  "ffcf9bffffffffdffaffcffeg16/dfffefbag34/effffffeg20/cfeg14/eg36/dffbg12/aecfffefcffaff",
  "ffffffdffafffffffeg22/bg19/eeg15/eg18/effdg11/effcg29/dffdffcg369/bafbg20/bbg11/effefb",
  "affffbfffbg11/abffffffbg11/bfffabg19/bfbffbffbfffffffffbg16/bbffbfffffdffffffffbffffab",
  "eg11/efcfffffffefeg21/efebg20/bbffdffffffffbfbffffeg11/dbfffeg13/bffffcffcg14/dg10/edf",
  "fffffecdffffbg35/bg22/bffffcg155/dg39/efcffeffffffefcfcfefceffffeffeffdfffffdffdg24/ee",
  "fffffffffdg15/eefffffffffdg25/ddg12/efcfffffffffeffffffecfcdfffffdffdffdffcg27/eeg41/b",
  "g13/ddfbfffbdfffffffbfffdbbg11/bg10/bfffbfffffbfffffbdg27/dffffffdg13/bg49/dfffffdg26/",
  "dffdffffffffdg26/dg34/bfffffbg29/bdfffffdg19/dfffdfdfffffdg13/bfdbffffffffbg27/dfbfdff",
  "ffbfffffffefffeg13/dg17/eg51/eg10/efffffeefdg23/dfffffdg291/bfbffeg34/effeg21/afefbg20",
  "/eefffffffffag26/bg56/eg11/bfffffaffeg11/bffffeg12/bg14/eg23/afeag10/eg15/eg47/affffbg",
  "18/eg11/effffbeffffffffbg14/effaffbg28/eg17/aaffffbffffffbg35/eg11/eg10/eg24/bfffffffc",
  "bg17/bfag17/cfbcffag13/bdfd9ffcff8fffbddffffeg23/eg27/efefffffff"]

/-- Packed bitset 32 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask32 : Nat := sunMask% [
  "fffeg18/bg16/effag10/bg21/bbfffffag23/bffffffebffbg17/eeffffffbfefefffeg10/eeg22/effff",
  "eg12/effffffffefeg30/eg48/ag11/effeg15/efebfffffabffffffaeg34/efbg12/eeg23/bbg10/bg135",
  "/bg154/ebg34/ebbbfffffbbfffbbg28/bfffffffbffbffffffffefffbg31/bffffffbfbfffbg10/bbg20/",
  "efbfffffbfffffbeffffeg14/bbg14/eg14/afeg23/efffeg29/eg17/eg23/eg17/eefffffffeg90/efaaf",
  "feffeg22/beg10/bbg22/eg27/efeffffffbfffffffeg39/bg12/aefffffffefeg11/affffffeeg22/bg19",
  "/eeg46/effeffeg35/eg352/eg16/bafbeg19/bbg17/affefbfffbg11/aaffffffbg15/aag19/bffffbg12",
  "/bg16/bbffbg14/bffffabeg11/eg25/bfffffffefeg22/bg11/bffffffebbg49/eg11/eeffffeffeeg26/",
  "eeeg38/efeg192/eeeefeffeffffffefefffeffeg18/eg26/eg25/eeg61/effffffeffeffffffeffffffff",
  "efffffffffeeg16/eefffeg37/bg29/bffbffbg11/bg10/bfffbfffffbfffffbg31/bbg16/bg18/eg30/eg",
  "41/eg11/eg16/eg35/bfffffbg29/bg52/bffbg38/bffffffbfffffefefffeg31/eg29/eg21/eg10/eg330",
  "/ag80/effffffffeg94/eg11/bfffffeffeg29/bg13/beg23/ag13/eg39/bffffbg18/bffffeg18/bg16/a",
  "fffffffffbg13/bfffbffbffffffeg17/ag19/bfaeffffbffffffbbg34/eg11/eg11/bbfffbg18/bffffbf",
  "ffbg17/bg18/eefbeffag13/bfffbfffffefffbg30/eg27/efeffffffb"]

/-- Packed bitset 33 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask33 : Nat := sunMask% [
  "ffeafbeff9g12/abg12/effbg24/b9fffffffffdg14/efeeefffffffefe8a9effffdfffffdfffffffffbfb",
  "ffe8afffeaaffffcffeefcfffffffffeffefefffcfffffffeffeg20/effdcffffedg23/dffffddffffccfe",
  "eg28/eefefffbfdffbag16/bfcfc9ffffffbbfffbg13/aeffbffffffbffffbffdfddbbcfe9g10/cfffddfd",
  "bfcfc9fefdfdbafbf9fffffffff9dfbfc9fffaefefffdffffffdg14/bfdf9g25/bfdf9fffffffbfffbffff",
  "fffbfdfbfffffffbfdf9fffdddfffdddg10/ddg10/9fffffdg297/bc9f9bbfdffffffffbbd9fbg12/affbf",
  "bg12/beef89afcfc9efcddg28/dddafc989efddfdeaf9c9fffffffbfbffbff9b9eaefafffdffdfffcg10/d",
  "daffffffdfffffffbfeg16/dffdfadcadg13/bdffdfffffffedeaffffffdfffcag26/affaffbffbfffdfff",
  "ffffbfffffffffdfcfefcf89ffffffeffffbg18/efff99ffffbbfffffdg20/dfddefcfcfffffffeg15/dfe",
  "fcfabg13/efeg10/dg15/effeg18/ddeecfcdffcedfffffffefdffdfffffffeffcfffffffeg15/cdg10/dd",
  "ffffffefeeefffeffffefdfffffffffefddfffefeg35/efffffdffffdffffeg10/eefcffffddffffffffef",
  "ffffeg23/effeg290/bfffffffbbfffffffbbfbg32/baffafaafffbafffbbffffffefffafffffffbg11/af",
  "ffabaafbffeeffeffffffffbfbfbaffffbeeffeffbfdffeefdffffffffbafbffafefcbffffffabfbfbg13/",
  "affcbeeefffafeffbfffdffabefebffffffbfefdg10/9dfffffffabfdcffffffffbfbdbfeeffbfffffffbd",
  "bfffeg12/dbffffcf9g26/edfeffefecfffffffffdfdg17/bfffffffffdf9ffedffffffacg14/acfbfffff",
  "fffbeafbfaffbg15/efabfffffffbfffbg19/aeeafffeebbg20/eeag14/efbfffefeg15/bfaabg15/dffff",
  "fffffeg19/eg14/efcffdefccffffccfdffddfdffdffdffffffefffffffdfffffffffeedffdeffdfdg13/e",
  "fcfdfffffffbffffffffbg13/efff8bg24/effffbeaff8fefff9bffffffeg11/eeff8g13/eefffffbffdg1",
  "1/dg16/dfdfbf9g11/ddfbfff9dffffffbbg16/bbg10/bfffbffffdddbbffbdffffffbfff9g13/bff9ffbf",
  "f9ddg12/bff9fdg34/dg39/dffdffdfddfffffdffffffffdfdg11/ddffdffdffffddg10/ddffdg10/bfaff",
  "fbf9fffffffffbddeg37/bbfd9fffdddfffffdfabffbfffffffaedeafffdddfafd8ffaaffffafffeffffff",
  "ffbfddfaadcfffbfbbfffccfffefefffffffffeddffefefffffffffeffeg21/ecfffefceffffddffffcfff",
  "ffffffeedfffffdfffeffcfffeddffeffcg11/dffffffffeeeeg291/bffffaaf8bfffffffbbdf9bg12/abf",
  "afbg13/ecf89fafc99afeebfffddddabeg10/ecf8fffdfddefc889g21/bdfffffffefeeafffffffeaf8fff",
  "fffffbaddfbbg29/bbffffaefcfdg12/abcff9ffffffffcffffffdfdefcffbaafbffeefffdg12/aac8fdff",
  "ffffffeafbfffeg12/efbfffbbg30/afeeebfffebbffffffbfefafffffffefeeg14/affbffaffafbffffff",
  "fffbffaffafbeffafffffcfdeffcfffffffffeffffeffffdffffffeffeg19/deefefdg12/eg11/eefeffff",
  "fdfdeffffdfeg19/dffeefffdefffffffc9f9faf9fffffffffbfbfbafefefffffffabfffbg12/efffeffff",
  "fffffcdd9fffdddabffefffffffefcfcfffdfddaff9ffbbfffdaaf9cbg19/eefef"]

/-- Packed bitset 34 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask34 : Nat := sunMask% [
  "ffffffeff9g12/ag42/dfffffffffdg14/efffefffffffeff8afeffffdg15/bfffff8afffffbffffdg15/e",
  "g40/effdg41/cfffeg180/dffffffdg14/bfdfdg25/bfdfdg21/dfffffffffbfdfdfffdddg16/ddg16/dg3",
  "14/bffffbg12/bffffbg12/bfffffaffffbg35/daffffbfffffdg32/dffffffcg10/ddg34/dfffffdceg15",
  "/dg24/ceg29/efffffffffdg19/cfffcfcbg11/bg22/ddffffbffffffdg20/dfdfffffcg23/dfffcfeg14/",
  "efeg10/dg39/eecfcdffcedfffffffffdffdg10/cg23/dg11/ddg14/effffeg20/eg35/eg10/dffffeg11/",
  "efcg398/eg44/eg11/eg26/bffffeeg10/baffffffffcfffffffbbfbg15/affcffeg28/bfffdg10/9dffff",
  "fffabfdcg26/bfffffeg12/dbffffcfdg27/dfeffffecg41/9ffedffffffag16/cfbffffffffbeafffeg29",
  "/bfffbg19/aefffffeebbg20/efag20/efeg17/aag16/dg46/dfffefccffffccfdffddfdffdffdg14/dfff",
  "ffffffeedffdeffdg17/dg36/cg32/effcg53/dg34/bg14/bg11/bg17/bg11/bfffbg19/bfffbg16/bg23/",
  "bg76/dffdffdffffffffdffffffffdg17/dg20/dg13/bfffffbf9g10/dg39/bbfddfffdddfffffdg13/bfd",
  "fffffdddfbff9fffbffffbg14/ddfffdffffbg589/8g14/bg29/bfffffeefcg16/cg11/cfffffffffeg11/",
  "eeg18/c8g10/eg21/bg35/bg19/efffffffffefeg15/eg41/eg53/effefdg24/effffffffdfdeg26/dg16/",
  "ebfffbfbg11/bfbg13/bg30/effbg20/efeg20/bfbg26/"]

/-- Packed bitset 35 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask35 : Nat := sunMask% [
  "fffffffff9g12/bbg41/9fffffffffdg14/effeg12/bbeffffdfffffdfffffffffbfffff8afffffbffffcf",
  "ffffefffffffffeg40/effdfffffeg75/bfdffbbg20/e9g11/bg13/aeffbg11/bffdffdffffe9g14/ddfdf",
  "fffefffffffbefffbfffffffff9dfbff9fffbg13/dg18/dg29/dg40/ddg17/dg16/dg299/dffbbfdffffff",
  "ffbbf9g17/bg14/bfffbfafffeg34/dffafffafeg37/dg19/effffffdg26/dfffffdfedg17/dfffffffedf",
  "fffffffdffffeg29/efffffffffdg19/efffcf89g11/bg18/efffddffffbbg26/dffdefffefffffffeg17/",
  "efcfeg16/eg49/deecffdffceg10/dffdfffffffeg10/eg16/dg11/dg14/eg25/eg35/eg15/eg10/eeg357",
  "/bbfbg32/beffbfaafffbffffbg11/afffffffbg11/afffabeeffffffffeffffffffbfbffag12/bg16/bbf",
  "bffffefcffffffffbg20/dfffffffefeg11/efffffffffbfeg21/abfdcffffffffbfbffffeg10/bdbg17/b",
  "ffffcf9g26/edffffffecfffffffffdfdg29/bg10/ag16/cfbg190/eg16/dffdefccffffeeffffddfdffff",
  "fdg14/dfffffffffeeffffeffdfdg15/cg36/cg25/efffffeeffcg43/eeg37/dfffbf9g12/dfbfffbdffff",
  "fffbg16/bbg14/bg11/bdffffffbg20/dffbffbdg13/bffbg79/dffdffffffffdffffffffdg17/dfffffff",
  "fdg25/bfffffbfbfffffffffbg44/dfffdfdfffffdg13/bfdfffffdfdfbg11/bg12/bffdfbfdffffbg437/",
  "bffffeffeg27/bfafbg19/efeffefeeg21/eefffffffffefffebg21/bg23/eg14/bg29/bbffffaefeg16/e",
  "g33/eeg16/afeeg10/effffffeg50/bffffbfffefbffffffffefffffffffefeeg14/effffffffbfbg12/af",
  "fag14/eg83/eg11/eg29/eg13/c9g17/bfbg13/bfffbg26/cdf9fffdddffffeg32/efdeg25/"]

/-- Packed bitset 36 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask36 : Nat := sunMask% [
  "fffafbeffbg26/eg28/bg24/eg11/effafbeg20/bfbfffafffffag11/eg18/eg35/eg40/eeg32/efeg200/",
  "bg23/bg11/bg38/bg303/bffffbg47/bfffbfafffefeg35/efffefefffffeaffeg23/ag171/efebg11/bg2",
  "2/bbg36/efefefffffffeg17/efefeg16/eg29/eg20/eeefefffeeffffffffeg15/eg45/eeeg65/eg29/eg",
  "44/effeg290/bg58/aaffffeg11/eg11/bg11/afffabeffffffeffeffffffffbfffbbffffbfeffeffbffff",
  "eg19/efefffffffabfbg15/bffffefeg17/efffffffffbfeg12/bffffffffabg11/bfbfffeeg10/bg61/ee",
  "g41/bffefffffffaeg14/aefbg190/eg20/effeffffeeg44/eg18/efefffffffffbg26/ebg123/bg14/bg1",
  "2/bg16/bbg22/bg11/bg17/bffbfffffbg14/bffbg153/bfafffffbg68/eg11/afffefffffffeffaffaaff",
  "ffafffeffffffffbffffaafeg608/bg29/bfffffeefeg14/afeg11/eg21/eeg16/afeeg298/ebg20/bg11/",
  "abfffbg26/efffffffffag13/efefffffffaffbffffffffeeffeg20/eefef"]

/-- Packed bitset 37 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask37 : Nat := sunMask% [
  "fffefbfff9g26/eg28/9fffffffffdg14/effeffffffffeffcf9effffdfffffdfffffffffbfbfff8fffffa",
  "fffffdfffffeg14/eg35/effdfffffeg35/cg32/effefffbfdffbg17/bffff9g29/bg11/bffffddfffff9g",
  "10/dfffddg14/bffffdfffffffff9dfffd9fffbffffffdffffffdg46/df9g11/bfffffffffdg17/ddffffd",
  "g13/dg10/9fffffdg297/bfffdbg47/bfffbdafffeg36/defffffefffffeeffedg26/dffdg23/dg26/dffd",
  "fedfadg17/dfffffffedfbg11/bg35/bg11/bg17/e9g11/bg18/efffddffffbbg26/dffdefcfdfffffffeg",
  "15/dfefcfeg16/eg48/ddeecfcdffcedfffffffffdffdfffffffeffdfffffffeg15/ddg10/ddfffffffffe",
  "eg65/eg10/dg15/effdffffdg15/eg26/eg290/bfffffffbbg43/beffbffafffbffffbg11/afffffffbg11",
  "/efffffaafbfffeffeffffffffbfffbbffffbfffffffbffffeffdg18/ebffffffabfffbg13/affdbefffff",
  "efeffbffffffffefebffffffbfefdg10/ddfffffffabfddffffffffbfbfbffeffbfffffffbdg53/dffffef",
  "fcfffffffffdfdg17/bfffffffffdf9g10/aeg15/cfbg190/eg14/efcffdefdg11/dffdfffffdffffffeg1",
  "7/efdfffeffffdg15/efffffffffbffffffffbg17/ebg29/bfaff8fffff9bg75/dfdfff9g14/bffffdffff",
  "fffbg37/dddfffffdffffffbfffdg13/bff9fffff9dg13/bffbfdg77/dffdffffffffdffffffffdg14/dff",
  "dffffffffdg14/dg10/bfafffffbg58/dfdg11/bfffffffafdebfffdfffafdeffaaffffafffeffffffffbf",
  "fdfafdeg11/cfffffeg14/eg11/effeg21/efffffffefffffdg14/eeg10/effdfffffdffeffeg11/dfffff",
  "fffeffeg291/bffffbff9g26/bbfbg16/dfd9g14/ddddg14/dfdfffdffdg27/bdg19/eg17/bg29/bfffffe",
  "eg18/effbffffffffeg14/bffffffeeg16/afeeg299/9g24/effffffffbfffbg26/cdd9fffdddg14/cfdg1",
  "0/dfffbfffffefdeg23/ef"]

/-- Packed bitset 38 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask38 : Nat := sunMask% [
  "fffefbbff9ffffffffbfff9bg12/aff8fdafffffffffag12/9fffffffff99dffff8fffffffeffefffffddf",
  "fffd99effdddbffffdg11/bbff8affffabbfefefffffeffffffffeeffffeg17/eg17/effffffffeg20/eeg",
  "10/effcg23/dffffffffeefeffffffffbbf9dffffffffeffefbfffebffffffbfdffbfbeffbbffffbfeeffb",
  "ffffffffd9dfffdfdffffbdbfffffffefbffffddffffefefffffffbffffbfffffffffddbbfebfffaefebff",
  "fbfffff99g17/bg22/dbfffff9ffffddffffb9g10/9g17/ddg17/dg16/9g154/cbfdeffdg14/afffbfffff",
  "ffafc9fbfffffbbfffbbffdffdg15/bbfffc98dffffffbedbffffffffafcd89ffddddbff9dbg18/aefffff",
  "afbfdbbfdbfffffffbbfbg14/aff9fdbfffffaffdfdbaffbdaffdg11/bbg14/efffffffdfdaffdafefffff",
  "fffdfdg12/efffefffffffffdffdg16/affffffdg22/edffdfbdfedfedg25/edg43/efffffbfffdfffffff",
  "bg17/a9ffffffffcff9efeg11/dfb9efcfddffefbfffffbfffdf99ffffffefefffffdffdefcfcdg22/dfef",
  "cfebeg11/affbffffffffbffbfbg23/beffefffffffdaecffdffcafdfffbffffdff9ffffffeefbg20/bfff",
  "f9g11/9ffeefdffeafbfeefffffffdg10/ddfffffefffffffffcdffffefffffdfeg11/efffffffffddffff",
  "cdfffffffffedfffffdddg38/effeg290/afffbfffbbfffffffbbfbffafffabg12/bbffffeffffffefffff",
  "affebfffbbg10/bafffffffbffbffffffffafffabeg18/bfffbag12/bfffffffddfffffffbbf9dbffffeff",
  "fffffabfffbabeffbefffefffefdbefffffefeg11/ebebffffffafebg11/ddfffffdfbbfddffffffffbfff",
  "bffebfbffffffffdffdg22/edg21/eeffedfddfefecdffffddffdffdg13/eeeffffffddffdfdg27/cg155/",
  "dbfbbffbffffffffefffcbafffedfffffffffefdffeffbbfdff9efcfd9efdef9ffffffffdbfdfffbc9ffff",
  "ffbffbffffdfdfffffffefdfdfffffd9g12/bffae9ffffffffdffdg18/efffedg24/effffdeecfcdffcfdd",
  "ffdffdffcffdfffffffeg16/eeg39/dbbf9dg10/ddfbfffbdfffffffbfffdbbfffffffdfdg16/bfffff9df",
  "ff99dffffffbffbfffffffdfffffffffdffbbf9dg13/bffbfdbbffffffdffdeg11/efffffeg11/efcfffff",
  "efffefdffdffffffffcfddfffffdffffdfffefddffffffeecfffffffffefffddeedfdffffffdg12/efcffd",
  "ffeffffafafffbfbdfffffffbaffcfbfffbfffffffabdbffefffffafdfefffffffeefecfffdfdffffbbfff",
  "fbafffffffafdaffffdfffafdeffeeg17/bffffafdafffbfffffefeffeffeg11/dffeg11/effcffffffffe",
  "ffcg17/eg11/dfffffffffeg10/effdg32/eefeg149/ef9fffd9g12/bffffb9g17/bffdcedffffffffefab",
  "ffcf9fffdffdffffbbffffffffdefffffdddfffdc9ffdddffffffbg10/d9ffcfa9ffeebffadbffabfag26/",
  "effefdffffffafffefag11/effbfffffffdffffeffffffffedfffffdfffffdffdg34/efffffffeffefffff",
  "fffeeffffag17/efffffafffffbbffffeefeg19/bfffffffffag13/bg24/ag13/cafbfff8dg11/cg13/efc",
  "cffbffffbafdffbg12/eff89fffffbfffebefffffffafffffffdfdfefccfbefdfdfbff9dbfffffffffddba",
  "ffcebafeafffeefffbffbfffffffffaffffbffffbffffffbffbfbbfeffbffffffbbfffbbaeffbg15/bg22/",
  "efffffffffbbfffbg18/bffbfbfffbf9g15/bfbffffeg10/df9fbeffbffffffffeg11/c9ddfff9ddg14/cg",
  "11/ddcffffffdfffdfdfffffffffddfffcdedffefeb"]

/-- Packed bitset 39 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask39 : Nat := sunMask% [
  "fffafbbff9ffffffffbfff9bg12/aff8fdafffffffffafffffffbffff9fffffffff99dffff8fffffffeffe",
  "fffffddffffd99effdddbffffdg11/bbff8affffabbfefefffffeffffffffeeffffeg17/eg17/effffffff",
  "eg20/eeg10/effcg23/dffffffffeefefffbffffbbf9dffffffffeffefbfffebffffffbfdffbfbeffbbfff",
  "fbfaeffbffffffffd9dfffdfdffffbdbfffffffefbffffddffffefefffffffbbfffbfffffffffddbbfebff",
  "baefebfffbfffff99g17/bg22/dbfffff9ffffddffffb9g10/9g17/ddg17/dg16/9g154/cbf9effdg14/af",
  "ffbfffffffafc9fbfffffbbfffbbffdffdg15/bbfffc98dffffffbedbffffffffafcd89ffddddbff9dbg18",
  "/aefbfffafbfdbbfdbfffffffbbfbg14/aff9fdbfffffaffdfdbaffbdaffdbg10/bbg14/efffffffdfdaff",
  "dafeffffffffdfdg12/efffefffffffffdffdg16/affffffdg22/edffdfbdfedfedg25/edg43/efffffbff",
  "fdfffffffbg17/a9ffffffffcff9efeg11/dfb9efcfddffefbfffffbfffdf99ffffffefefffffdffdefcfc",
  "dg22/dfefcfabeg11/affbffffffffbffbfbg23/beffefffffffdaecffdffcafdfffbffffdff9ffffffaef",
  "bg20/bffff9g11/9ffeefdffeafbfeefffffffdg10/ddfffffefffffffffcdffffefffffdfeg11/effffff",
  "fffddffffcdfffffffffedfffffdddg38/effeg290/afffbfffbbfffffffbbfbffafffabg12/bbffffefff",
  "fffefffffaffabfffbbg10/bafffffffbffbffffffffafffabeg18/bfffbaffbfffffffffbfffffffddfff",
  "ffffbbf9dbffffefffffffabfffbabeffbefffefffefdbefffffefeg11/ebebffffffafebffffffffbffdd",
  "fffffdfbbf9dffffffffbfffbffebfbffffffffdffdg22/edg21/eeffedfddfefecdffffddffdffdg13/ee",
  "effffffddffdfdg27/cg155/dbfbbffbffffffffafffcbafffedfffffffffefdffeffbbfdff9afcfd9afde",
  "f9ffffffffdbfdfffbc9ffffffbffbffffdfdfffffffefdfdfbfffd9g12/bffae9ffffffffdffdg18/efff",
  "edg24/effffdeecfcdffcfddffdffdffcffdfffffffeg16/eeg39/dbbf9dg10/ddfbfffbdffffffbbfffdb",
  "bffffbffdfdg16/bffffb9dfff99dffffffbffbfffffffdfffffffffdffbbf9dg13/bffbfdbbffffffdffd",
  "eg11/efffffeg11/efcfffffefffefdffdffffffffcfddfffffdffffdfffefddffffffeecfffffffffefff",
  "ddeedfdffffffdg12/efcffdffeffffafafffbfb9fffffffbaff8fbfffbfffffffabdbffebffffafdfefff",
  "ffffeefecfffdfdffffbbffffbafffffffafdaffffdfffafdeffeeg17/bffffafdafffbfbbffefeffeffeg",
  "11/dffeg11/effcffffffffeffcg17/eg11/dfffffffffeg10/effdg32/eefeg149/ef9fffd9g12/bffffb",
  "9g17/bffdcedffffffffefabffcf9fffdffdffffbbffffffffdefffffdddfffd89ffdddffffffbg10/d9ff",
  "cfa9ffeebffadbffabfag26/effefdffffffafffefag11/effbfffffffdffffeffffffffedfffffdfffffd",
  "ffdg34/efffffffeffeffffffffeeffffag17/efffffafffffbbffffeefeg19/bfffffffffaffffffffbff",
  "ffbg24/ag13/cafbfff8dg11/cg13/efccffbffffbafdffbg12/eff89fffffbfffebafffffffafffffffdf",
  "dfafccfbefdfdfbff9dbfffffffffddbaff8ebafeafffeefffbbfbfffffffffafbffbffffbffffffbffbfb",
  "bfeffbffffffbbfffbbaeffbg15/bg22/efffffffffbbfffbg18/bffbfbfffbf9g15/bfbffffeg10/9f9fb",
  "effbffffffffeg11/c9ddfff9ddg14/cg11/ddcffffffdfffdfdfffffffffddfffcdedffefeb"]

/-- Packed bitset 40 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask40 : Nat := sunMask% [
  "fffeg19/bg15/8g25/9fffffffff9g14/effeg13/bfffffdfffffdg15/8eg10/eg14/eeg40/effffffffeg",
  "32/eg47/bbg11/effefbfffebffffffffdffbg13/eeg12/bffffdfdg16/bffffddffffefeg22/ddbbffbff",
  "fbg32/bg29/dg10/bbg29/dg17/dg16/dg297/bfbffbbffbfffffffbbfbg17/dg14/beffffag14/bbg22/d",
  "ffbfffafeg23/efffefffffffffdg19/effffffdg26/dfffffdfedg25/edg43/eg17/bg17/a9ffffffffdf",
  "f9g18/efffddffffbfffffbg24/defefeg25/efcfeg25/bffbfbg36/aecffdffcafdfffbffffdff9ffffff",
  "feg22/bffffdg11/dg40/efffffffffddg24/efffffffffddffffcg10/edg349/bfffffffbbfbg33/effff",
  "fafffbfffbbg11/afffffffbg11/bfffabg19/bffffbg12/bg17/bfbffffffeffffffffbg18/efdfffffff",
  "efeg21/bfebg20/bbfddffffffffbffffffeg11/dg26/dg25/edffffeffcdffffffffdffdg13/eeeffffff",
  "ddg32/cg155/dg15/efffcg16/efdg12/efcfdfefdg11/dffffffffdg14/dfdg17/ddg15/eefffffffffdg",
  "25/edg24/efffffeecfcdffffddffdfffffcffdfffffffeg16/eeg41/bg13/ddfbfffbdfffffffbfffdg28",
  "/bfffffbfffffbdffffffbg10/dfffffffffdffbbffdg13/bffffffbffffffdg35/dg32/dg11/dg26/dg34",
  "/bfffffbg56/dfffdfdg19/bfdbffffdfffbg24/bffffbfdbfffbfffffffeg17/dg17/cg29/eg21/eg10/e",
  "g330/bffffeg34/dg24/eg10/dg13/edfffffdg51/eg17/bg29/bbffffeeg21/bfffffffffbg13/bg24/ag",
  "13/eg19/eg43/effag10/efefffffffag11/efeffbeffffffffbg14/effeeg13/bg12/affffbg14/bfbg12",
  "/bbffffbafffbg81/bg17/bfbg17/9g26/cbfdfffbddg28/eg27/cfefffffff"]

/-- Packed bitset 41 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask41 : Nat := sunMask% [
  "fffeg32/effeffag32/bffffffeg31/bg17/bffaeffffffffefeg38/eg17/effffffffeg32/eg48/bg28/b",
  "ffffbfffffbbffffffeeg12/bg21/efbg10/eg26/bbg10/bg10/bg41/bg16/bbg64/bg154/ebg34/ebffff",
  "fffbbfffbbg36/befbffffffffefffbfffffffbg23/bffffffbfbfffbffbg28/bffbfffffbffffffeffffe",
  "g14/bbg14/eg10/bfffbg25/efffeg71/eg26/eg44/eg17/bg27/effbefeg15/efffffffffbg11/bbg18/e",
  "feg27/efefeg54/bg12/aefffffffafffffbfffffffbffffffeeg22/bffffbg11/bffeefffffffbg38/eff",
  "fffefffffffeg11/eg15/eg10/eg341/effffffffbg31/bbg11/efffffaffeffffbbg11/afffffffbffbg3",
  "3/bffffbg12/bg34/abffffabefffffffefffeg25/efffffffafeg34/bffffffebg59/efffefffffeffeg2",
  "6/eeeg40/eg156/bg35/effffeffbbffffbefefffeffffbfffffffffbffffffebg35/bg15/aeg61/efffff",
  "feffeg15/eg10/eg59/bg29/bfffffbg26/bfffffbfffffbfffffffbg23/bbg22/bbg42/eg41/eg11/eg52",
  "/afffffbg28/eg11/bg26/bbfffffafffffffaffaffffffffag32/afffbfffffffeg32/effeg11/eg17/eg",
  "363/afffffbg28/eg11/bg33/effffffffeg94/eg11/bfffffeeg31/ag13/bg24/ag53/bffffbbffffbg15",
  "/bg20/bg16/bffffffbg22/bbffffffeeg36/bfbffeffbfffffffbffffbafffbg38/efffffffffbbfffbg1",
  "8/bffffbfffbg37/bfbeffbg21/bfffffbg58/efeffffffb"]

/-- Packed bitset 42 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask42 : Nat := sunMask% [
  "fffefffff9g26/eg53/effeg41/8g11/efffffeg14/eg35/effffffffeg68/effefffffffffbffdg13/bff",
  "ffbffffffbfdffbg17/bffffffffdbffffffdffffbdbg30/bg14/ddffffbfffbg13/ddg47/dg10/bbg10/9",
  "g17/dg18/dg16/9g154/cbfffffdg14/eg13/d9fbg38/eg11/dg11/df9g10/bg20/eg12/bfdg29/9g14/bb",
  "ffbfag38/dffeg29/efffefffffffffdg58/edfeg26/edg43/efffffbg11/bg18/bffffffffdffbg18/efc",
  "fdfffffbg31/efcfdg23/dfefcfeg16/bg50/aecfffffcag10/dffbfffffffeg22/bg16/bfffffffffafff",
  "fefffffffdg28/dg24/eg10/dffffcdg10/dfffffddg42/eg290/bfffffffbbg44/efffffafffbfffbbg10",
  "/bafffffffbg11/eg24/bfffbag12/bfffffffdg26/abfffbg14/efdbefffffefeg11/ebebffffffbfeg13",
  "/dg10/ddffffffffbfffbffeffbffffffffdg52/effdffeffcfffffffffdg16/eeeg10/dfdg27/eg156/bf",
  "bg48/efefdbeffffbffffffffdffffffbcbg48/bffeebg67/effcg26/eg59/bf9dg13/bg12/bg38/dffff9",
  "ffffffffbg23/bbf9dg16/bfffbffffffdg35/dg23/dg29/dg41/dg10/bfafffbfbdg26/bdg29/dfdg10/b",
  "bfffffffafdeffffdfffafdg22/bfffffffafffbfffffffefffffeg14/eg11/effcg29/eg11/dfffffffff",
  "eg10/eg35/effeg291/bfffffbg28/eg17/bg11/eg24/edfffffdg43/eg25/ag29/bfffffeeg21/bffffff",
  "fffeg13/bg24/ag157/eg21/bffffbffffffbffbfbg12/bbfffbbaeffbg38/eg10/bg25/bfffffbfbg35/b",
  "g26/c9dffffddg15/cg13/dg10/dg11/ddg11/ef"]

/-- Packed bitset 43 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask43 : Nat := sunMask% [
  "fffeg89/eg41/ag11/eg65/eg21/eg49/efffffffffbg21/bg11/bfbg25/bg61/bfffffffbfffffffbffff",
  "ffbg41/bg16/bbg10/bg53/bg154/ebg34/ebfbfffffbffffbbg52/bg10/bg33/bffbg28/bg15/bg35/eg4",
  "4/eg68/effeg26/eg44/eg17/bg18/bffffffffeffbffeg25/bg11/bfffffffffeg11/eg29/efeg54/bg13",
  "/effffffeag21/eg39/bfffffffffag46/efffffffeg11/eg15/eg352/bfffbffffbg18/bg13/bg11/efff",
  "ffaffeffffbbg10/bag44/bg17/bg35/bfffffbeg11/eg11/eg12/befffffffffeg34/bffffffeg60/efff",
  "efffffeffeg26/eeeg40/eg156/bfbg38/effffffffbffeffffffffbg15/beg52/aebg67/effeg15/eg10/",
  "eg59/bg29/bg43/bg35/bg17/bfffbg151/afffbg74/ag10/eg33/bfffffffafffbg43/eg11/eg17/eg21/",
  "eg49/eg149/efbffffbg18/bg17/bg16/abffffbg11/bg10/eg13/bg28/effffefffbfffffbg74/effffff",
  "ffeg113/eg31/eg196/eg36/bfbffeffbfffffffbfffffbfffbg38/eg36/bfffffbfbg35/bfbeffbffffff",
  "ffeg11/ebg64/efefffffff"]

/-- Packed bitset 44 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask44 : Nat := sunMask% [
  "g145/77f7f54ff4cd445c47f5755d44d4555f564d4e544fffffff6f7f6dddddfddcfce5fc5555f4dc45f47",
  "44fcffcc5445455555f5ff676654f5f4f555fdffffffddcdecdcfdfc7f7575f0082100ff290f0809dfffdf",
  "800901010001006001988fc9fff7a388889f01ff01cf44550ff9a1ffffffc8ff89444447119151af222b00",
  "0101f988a9ffffff44f47f8988f94fe465ffffff54ff4d10f8445ff555ffffff11f040ffffffdcffc8f2f6",
  "7a99f9df11f140fffe761ff8f810ff40ffffffd5f5551ff151bff2ff54f464f2f040ffffff18f078b9f9ff",
  "1ff06fff0f0ff0fa0ff008ffff5f5ff2fa2ff1008ff020fffffffff2f62ffffffff3262fff6c5fff0f8fff",
  "fffff0ff4ff555dff1155ffffaaffffffff0000ffffffff0003ff888fff8aaag146/1fff555ffdd545fc4f",
  "fffffd11f95115f8fffffff989fccf2ffae88bfdf011f844f5fd42f3fae011f8448ff85ccdfcfffffffafb",
  "fa6223fb6f03f86ffffff88fffcffffff023fa4g145/0081050fa184004ff5f5d55d2081063003044a098d",
  "ccfdff2f632ffffff5111114f54544f489040023040ff104f44d5df99dfef2232f8a898f80f10ffffff401",
  "438c888f8d1f1f9f44c4c44fe4d44444c5f555dc44c4c454f4c44654cdccfccf6f66eccfcdf45444cffc4d",
  "c4f4cec6f466c45fffcf4444d55555dfffffff44f4cf4464cffffff44447cddddff44646ff0ff880ffb888",
  "1f1825ff5d5ffffff19f18000ff82f8fff8f2f7af8ffbbf0ff180ffffffaffbaa00f39040ff8044fdcd99f",
  "9f9ffffff22f3a2g13/0f5a899f9f920f1e0fffffff6ff4f42f06f5ff5dffff84f03f06ffaf44f9affcg13",
  "/4ff04f7ff45f0ff8cf02f2ff46ffff46f44f13ff5fafff6ffffffff2f04g13/8af8ff02f26ff2fa2200fa",
  "8a00f10f7ff777c4fc7c01f8002ff00098fff8f2f622fffc9f45f444ffffff0ff88080f20640ff0044f445",
  "11f351bff2f20cf000f2f000ffffff00f4a888f8f80ff060f119910ffa883010825f55d580198003108809",
  "3180fffffff2f6a2ccdcdfffffff4fd4d62f1c822232afc0ffa15454c51119d5afbaaa4f54d4f0f088ffff",
  "ff001fa89898f80830a0ff080fcfff4f00000f5f555f881a4f01800f00200f9f8f8ff2f62fffffff09000f",
  "ffffff0f088fffffff4fff8f55555f1f115fbfb22f02f00ff0080fffffff00002f8888ff88a8aff2894106",
  "fa488288f05fdd75f3995103886002f8489f9ff8fafeebff88df1788404fcf549f88cc46ce4453ff5f4fcc",
  "f5ffffffafaae2068846f2aa62ffffff0af8688a8ff822fa62fff8000fff081f40405f55558f0f001f0000",
  "0f28809f8f8ffff6228fca9fff11956f66761f1991ff0302cfff814f54451f9151bf33332ff000ff4466ff",
  "ffff0f00288fe8f85f22f4ffffff55ff19515351fffffff00a84f3222a482240faafabfff622c88adf4102",
  "42cf46544f0a80f0020055ff5f444e45557f55fffffff00200ff0210ffffffcccefcc88af9502220f27a22",
  "f4fe6ef15993fffffff05802g13/cdf8af2f622ffd99fffffffff555fff59f6f45646f1ff03f5544g10/22",
  "2ff7222f05002fffffff4566effd8fef8f022f1f84111fb590188635fd55581ad41218241f1a041998fcff",
  "3f66b8bf8ffffffff4fc5751ff9d141824141ff6155df45119153ffffff05884ff18043ffffff45c46f89f",
  "8f9fffffff00f006fff0ca88f8f7f7f55a4ff02232f22a4ef00b88fa8f2ff26ffffff690f006f4f542f1fc",
  "0200ff060ff00eccfcf333ff3afff22391f55f02f00ffffff644f6ca88ff8202f20f0080050fa09c88898d",
  "fddffcf080fc30800ffffffd88f8af6f66fc8889f4100084f64544f0880c00204faffaa444465ffffffef2",
  "222400f00f00020ffffff48082feaaafafffffffeaafe0afafc1801f45f55f5aaaaf64901f60f2ff6b88g1",
  "0/8c8ff0980f44f5cf41f08fcf802f44cfff44c44f51939fdbf22fe2900f4f800f4fffffff82ffc8cf8fc8",
  "aa8fef11f11f1ff19fd5ff5ff5f55f11f11fffffff13f11fb9fd9f7ff77f99fdff11f11ffdfddff9f91f11",
  "f1ff1ff11f55f5ff11fd1ff7f33f11f11f11f11ffffffff1f39fdfffdf5ff77ff0a00fffa08ffffffffddf",
  "dff4c44ff000fff2f00ff8f89fff662ffffbfff0040ff465fff0f80ff2202ffff00ff4445ff11f1ff226ff",
  "f0f00ff0000ffffffff446eff88f8ff20f1g290/08000ffa088f88885f55558f09100ffff00ff0409f8f88",
  "fff62f8ff8ffffffff4f44542f2aa21f0604ffff00cf44459f99d9ffffff0f0010ff23a2ffffff1f11b9af",
  "fff82ff060g145/0080002fa0c0040005f5555808800ffffff00a00ff99f99f3f7228c88dfffffffff4454",
  "0f0880e22222f4ff00f544f5111151bfaaaafffffff00002ffffff081028ffffff042420"]

/-- Packed bitset 45 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask45 : Nat := sunMask% [
  "g145/77f7754ff4c5445445f5555d44d4455f544546544fffffff6f7f6dddddfddcdcc5f45545f4dc45f47",
  "44dcffcc5445455555f5ff676654f5f4f555f5ffffffdccdecdccdfc557575f0080100ff090f0001dfdddd",
  "800801010001002001988f89fff62388889f01ff014f44550ff881ffffffc8ff89444445111151af222300",
  "0001f88889ffffff44f46d8888f94f6465ffffff54fe4c10f0405ff555ffffff11f040ffffff98ffc8f2f6",
  "6298f8df11f0407ff6761ff8f010ff40ffffff55f5551ff151bff2ff54f444f0f040ffffff10f06899f9ff",
  "1ff06fff0f0ff0fa0ff000ffff5f5ff2fa2ff1000ff020fffffffff2f62ffffffff3222fff445fff0f8fff",
  "fffff0ff0ff5555ff1115fffaaaffffffff0000ffffffff0002ff888fff8a8ag146/1fff555ffdd445fc4f",
  "fffff911f95011f8fffffff989f8cf2ffa6889f9f011f844f5fd42f3fa6001f8440ff84ccdfcdffffffaf3",
  "fa6223fa6f01f84ffffff889ffcffffff003fa4g145/0081040fa184000ff5f5555c00810410010402010d",
  "ccfdff2f632ffffff5111114f44544f089040021040ff104f4455d999dfef2232c88898f00f10ffffff400",
  "038c888f851f1f1f44c4c44fe4c44444c5f555dc44c4c454f4c44644cdccfccf6f66eccccdf45444cff445",
  "c4f4ccc4f464c44fffcf4444d55555dfffffff44f4cf4444cffffff44446cddddfd44646ff0ff800ffb880",
  "0f1805ff5d5ffffff01f18000ff8098fff8f2f7af8ff99f0ff180ffffffaffbaa00f38040ff8044f5c599f",
  "9d9ffffff22f3a2g13/0f1a899f9f900f1a0fffffff2ff4f02f04f5ff55ffff84f03f04ff2f04f9affcg13",
  "/03f04f4ff45f0ff8cf02f2ff42ffff46f44f13ff5fafff6ffffffff2f04g13/8af8ff02f06ff2fa2200fa",
  "0800f00f7ff777c4fc4401f0000ff00098fff8f2f622fff89f45f444ffffff0ff88000f20040ff0044f445",
  "11f151aff2f200f000f0f000ffffff00f02888f8f80ff020f119910ffa880010805f55d580188001108000",
  "3080fffffff2f6a2ccdcdfffffff4f54d40f18802232af40ff804454c51111d1afbaaa4f54c4f0f080ffff",
  "ff001fa88898f80030a0ff080f4ffe4f00000f5f555f80080f01000f00200f9f8f8ff2f62fffffff01000f",
  "ffffff0f088fffffff4fff0f55555f1f115faf222f00f00ff0000fffffff00002f8888ff88a8aff2884002",
  "fa480288f05fdd5593995103884002a8409a8ff8fafeeafa88df0388404fcf548f88c846ce4453ff5f46cc",
  "f5ffffffafaa62028840f2aa62ffffff02f8688a8ff822fa62fff8000fff080f00005f55558f0f000f0000",
  "0f20009f8f8ffff6228f889fff11116f66761f1991ff02004fff004f44451f1151bf33330ff000ff4444ff",
  "ffff0f00288f88f80f20f0ffffff51fb19511311ffffffc00a00632222402200faafaafff622c88a9f4102",
  "004f46544f0a80f0020055ff5f444645555755fffffff00200ff0200ffffffccceecc88af8402220f27a22",
  "f4fe4ef15113fffffff05802g13/8df8af2f622ffd89fffffffff5557ff58f2f45646f0ff02f45447fffff",
  "fff7222ff7222f05002fffffff4546effd8faf07022f1f84111fb590180415fd555818841018041f1a0419",
  "98fcff3f66389f8dfffffff4fc4551f99d101824141ff4145cf45119151ffffff01804ff18041ffffff45c",
  "46d89f8f9fffffff00f002fff08a88f8f7f5f55a0ff00232f22202f00b88f88f2ff22ffffff210f006f4f5",
  "42f0f80200ff060ff00eccfcd333f73afff22311f11f00f00ffffff644f6ca88ff8202f20f0080040fa08c",
  "88888dfddddcf080f410000ffffffd88f88f6f66fc8889f4100004f44544f0880400200eaffaa444445fff",
  "fffef2222400f00f00000ffffff40002feaaafafffffffaaafe08fafc0800f45f55f5aa2af60900f40f2ff",
  "4988g10/888ff0900f44f44f40f08f4f802f448fff44c44f51911f5af22f60800f4f800f4fffffff80ffc8",
  "8f8fc88a8fcf11f11f1ff19f55ff5ff5f55f11f11fffffff13f11f99f99f7ff77f99f9ff11f11ffdfddff1",
  "f91f11f1ff1ff11f55f5ff11f51ff3f33f11f11f11f11ffffffff1f39fddffdf57f75ff0800fffa08fffff",
  "fffddddff4c44ff000fff2f00ff8f88fff622ffafbfff0000ff445fff0f80ff0200ffff00ff4445ff11f1f",
  "f222fff0f00ff0000ffffffff446cff88f8ff20f0g290/08000ffa088f88885f55558f08000ffff00ff000",
  "9f8f88fff62f8ff8ffffffff4f44542f2aa20f0200ffff004f44459f99d9ffffff0f0000ff2222ffffff1f",
  "11398ffff80ff020g145/0080000fa080000005f5555800800ffffff00200f999f99f2f62288889fffffff",
  "ff44540f0880222222f0ff00f444f5111151afaaaafffffff00000ffffff000028ffffff002020"]

/-- Packed bitset 46 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask46 : Nat := sunMask% [
  "g145/77f7f54ff4c5445c47f5755d44d4555f564d4e544fffffff6f7f6dddddfddcfce5fc5555f4dc45f47",
  "44fcffcc5445455555f5ff676654f5f4f555fdffffffddcdecdcfdfc7f7575f0082100ff290f0809dfffdf",
  "800901010001006001988fc9fff7a388889f01ff01cf44550ff9a1ffffffc8ff89444447119151af222b00",
  "0101f988a9ffffff44f47f8988f94fe465ffffff54ff4d10f8445ff555ffffff11f040ffffffdcffc8f2f6",
  "7a99f9df11f140fffe761ff8f810ff40ffffffd5f5551ff151bff2ff54f464f2f040ffffff18f078b9f9ff",
  "1ff06fff0f0ff0fa0ff008ffff5f5ff2fa2ff1008ff020fffffffff2f62ffffffff3262fff6c5fff0f8fff",
  "fffff0ff4ff555dff1155ffffaaffffffff0000ffffffff0003ff888fff8aaag146/1fff555ffdd545fc4f",
  "fffffd11f95115f8fffffff989fccf2ffae88bfdf011f844f5fd42f3fae011f8448ff85ccdfcfffffffafb",
  "fa6223fb6f03f86ffffff88fffcffffff023fa4g145/0081050fa184004ff5f5d55d2081063003044a098d",
  "ccfdff2f632ffffff5111114f54544f489040023040ff104f44d5df99dfef2232f8a898f80f10ffffff401",
  "438c888f8d1f1f9f44c4c44fe4d44444c5f555dc44c4c454f4c44654cdccfccf6f66eccfcdf45444cffc4d",
  "c4f4cec6f466c45fffcf4444d55555dfffffff44f4cf4464cffffff44447cddddff44646ff0ff880ffb880",
  "1f1825ff5d5ffffff19f18000ff82f8fff8f2f7af8ffbbf0ff180ffffffaffbaa00f39040ff8044fdcd99f",
  "9f9ffffff22f3a2g13/0f5a899f9f920f1e0fffffff6ff4f42f06f5ff5dffff84f03f06ffaf44f9affcg13",
  "/4ff04f7ff45f0ff8cf02f2ff46ffff46f44f13ff5fafff6ffffffff2f04g13/8af8ff02f26ff2fa2200fa",
  "8a00f10f7ff777c4fc7c01f8002ff00098fff8f2f622fffc9f45f444ffffff0ff88080f20640ff0044f445",
  "11f351bff2f20cf000f2f000ffffff00f4a888f8f80ff060f119910ffa883010825f55d580198003108809",
  "3180fffffff2f6a2ccdcdfffffff4fd4d62f1c822232afc0ffa15454c51119d5afbaaa4f54d4f0f088ffff",
  "ff001fa89898f80830a0ff080f4fff4f00000f5f555f881a4f01800f00200f9f8f8ff2f62fffffff09000f",
  "ffffff0f088fffffff4fff8f55555f1f115fbfb22f02f00ff0080fffffff00002f8888ff88a8aff2894106",
  "fa480288f05fdd75f3995103886002f8489f9ff8fafeebff88df1788404fcf549f88cc46ce4453ff5f4fcc",
  "f5ffffffafaae2068846f2aa62ffffff0af8688a8ff822fa62fff8000fff081f40405f55558f0f001f0000",
  "0f28809f8f8ffff6228fca9fff11956f66761f1991ff0302cfff814f54451f9151bf33332ff000ff4466ff",
  "ffff0f00288fe8f85f22f4ffffff55ff19515351fffffff00a84f3222a482240faafabfff622c88adf4102",
  "42cf46544f0a80f0020055ff5f444e45557f55fffffff00200ff0210ffffffcccefcc88af9502220f27a22",
  "f4fe6ef15993fffffff05802g13/cdf8af2f622ffd99fffffffff555fff59f6f45646f1ff03f5544g10/22",
  "2ff7222f05002fffffff4566effd8fef8f022f1f84111fb590188635fd55581ad41218241f1a041998fcff",
  "3f66b8bf8ffffffff4fc5751ff9d141824141ff6155df45119153ffffff05884ff18043ffffff45c46f89f",
  "8f9fffffff00f006fff0ca88f8f7f7f55a4ff02232f22a4ef00b88fa8f2ff26ffffff690f006f4f542f1fc",
  "0200ff060ff00eccfcf333ff3afff22391f55f02f00ffffff644f6ca88ff8202f20f0080050fa09c88898d",
  "fddffcf080fc30800ffffffd88f8af6f66fc8889f4100084f64544f0880c00204faffaa444465ffffffef2",
  "222400f00f00020ffffff48082feaaafafffffffeaafe0afafc1801f45f55f5aaaaf64901f60f2ff6b88g1",
  "0/8c8ff0980f44f5cf41f08fcf802f44cfff44c44f51939fdbf22fe2900f4f800f4fffffff82ffc8cf8fc8",
  "aa8fef11f11f1ff19fd5ff5ff5f55f11f11fffffff13f11fb9fd9f7ff77f99fdff11f11ffdfddff9f91f11",
  "f1ff1ff11f55f5ff11fd1ff7f33f11f11f11f11ffffffff1f39fdfffdf5ff77ff0a00fffa08ffffffffddf",
  "dff4c44ff000fff2f00ff8f89fff662ffffbfff0040ff465fff0f80ff2202ffff00ff4445ff11f1ff226ff",
  "f0f00ff0000ffffffff446eff88f8ff20f1g290/08000ffa088f88885f55558f09100ffff00ff0409f8f88",
  "fff62f8ff8ffffffff4f44542f2aa21f0604ffff00cf44459f99d9ffffff0f0010ff23a2ffffff1f11b9af",
  "fff82ff060g145/0080002fa0c0040005f5555808800ffffff00a00ff99f99f3f7228c88dfffffffff4454",
  "0f0880e22222f4ff00f544f5111151bfaaaafffffff00002ffffff081028ffffff042420"]

/-- Packed bitset 47 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask47 : Nat := sunMask% [
  "g150/dffffdfffdddffffddddfddg25/ddfddfffffffdffdddg25/dfdfdffffffddfdfffdg10/dffdfdfdf",
  "dg158/dfffffdffddg13/dfffdfffffffddg16/bg18/eg16/9fffdfffffffdcfdfffeg10/9ffdfffffdfff",
  "ffdg291/9fffffffffdfffffdfffffffdbg15/b9bffdffffffeg11/eg41/abfffffbg22/ebbg148/aff9ff",
  "ffeg15/afcdffffefffeffbg20/bffbffffddffffffffafef9g23/bffff9ffaffbg10/cf9g13/cecddfffe",
  "fddfecfdg12/efefffffffffddeffdffffffccfcffffefffffedddfffeffefeg15/ddfdddfffffffcffdff",
  "dffdfffffffcfecfdfdfdffececffffff9ffffff9ffffffdfffdfffffff9fff99aeffbffdfff9ffffffeff",
  "fbg19/ccffdg13/9ffff9ffffffafffbg30/9g12/cffcffdffdfffffeff9g44/eg20/bbg17/ag23/afefff",
  "ffebfcfffff9ffd9fffffffdffdffcffe9faffeffdg14/eg20/cffedg13/bfffdfffffff8ffc9fffff9g16",
  "/dg14/dffffffffdffdffddddcfddfdfffddg30/dffddffffffffeg16/dffdddffffffdffddffcffdfffff",
  "ffdffffdfcfdfffffdffffedffcfffffcfedffdffdff88ffffcfefffaabg21/bbeg41/bg10/beg11/bdfff",
  "cedffeafffffaeffffffeffffecfffffffffbfddfffeefffbfeg16/eddfffffffffeffffffeffffeedg26/",
  "efcdffbeg17/eg13/bf8ffff9g12/8fafffffefb9ffbfbbdfefffffffffcfefffffffbfefeg27/dffff9ff",
  "bfbfffffffffeg17/effbg12/dfffffdg14/effffeefbefbeffffaffbffffffffaeffffbffbefeffffffef",
  "fffbefbg12/dg14/effffefffffffffcfeeffffbefbffaefffeg13/d9bfffffffcfddg14/dfffbffffffff",
  "fddg10/ddg41/bffeffbg20/efdfbfffdg10/bdffdffdffbfbg15/9fbfffffffff9ffdffffffffdffdg10/",
  "bg15/99fdffffffffbg20/dfff9fdfffffffffeffbffffffdafbf9ffffffffeffffafbfbbfeffbffffffdg",
  "18/effffdffffffffbffdg12/bbfffbffffffbbffdffbffbfffffffeffffffbbffbfbbfb9ffaebfdffff9d",
  "fbc9fdffdffdffcdfdfaf9fffffffdffffbg14/bfbbdffddffffeffdfffddg22/bbffffdfffefbfffffffd",
  "facffffbefbg296/ae9ffffef9g11/dffeedfffffffffbfbbffbffbg32/aefbg15/df9ffbfffffff9g15/e",
  "cg10/adfdg578/afffffffff9fffdfffffff8dafdfffffffafffffffbfffffffffefeg11/efdg25/9dffdg",
  "14/defdfffffff8g11/edffff"]

/-- Packed bitset 48 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask48 : Nat := sunMask% [
  "g438/dfffffdg29/ddg35/eg28/ddfdg14/dffffffffdg297/9g24/bg15/b9bfffffffffeg53/bbfffffbg",
  "23/bbg465/bg12/dfff9ffffffeg23/eg22/bffffffbg34/9g12/cffcffdffdfffffeg69/bg17/ag23/afe",
  "ffffffbfffffffdfff9fffffffdfffffdfffdfffffffdg57/dfffffff9fff9fffffbg46/dfdffffdg50/eg",
  "21/dg13/cg15/dfcfdg14/cfffffefefffdffdffffffffdg73/bg10/beg17/edfffafffffaeffffffeffff",
  "ecg11/ddg27/eg11/eg12/eg29/cdffbg32/bfag17/bfbfffffffbg19/eg49/bfbg30/bg12/dg37/affbg2",
  "0/eg12/eg29/effffefffffffffcffeffffbffbffbefffeg13/d9bfffffffffddg14/dg68/bfffffbg20/e",
  "fdfbfffdg10/bdg10/bg15/dfbg52/9fdg29/dfffdfdfffffffffeg10/efbfdg13/bg16/dg49/bfffbffff",
  "ffbbfffffbg10/eg12/bbff9ffafffdfffffffbcbffffdffffffffdfbf9fffffffdffffbg59/bffffffffe",
  "fbfffffffdfecfffffefbg296/aeg19/dffeg20/bg53/bffbfffffffdg16/cg10/adfdg720/"]

/-- Packed bitset 49 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask49 : Nat := sunMask% [
  "g444/dg17/dg48/eg16/bg11/dcfdg23/dg297/9g52/eg53/abg28/efbg151/bg22/cg12/bg28/dg13/dg2",
  "8/bfffffbg10/efbg21/effdffefdg12/efeg21/eefeg10/edfdffffffeg18/dfdfdfffffffcg16/efeeff",
  "fdfffffdfdffffffbg35/bg13/efffbg19/ccg21/bffffffefffbg43/cfffffdffdffffffffdg108/efeff",
  "ffffbfefffff9fffbg13/dfffbfbg41/eg17/bg11/8fffbfffffbg43/dffdfddffdffdffffdg43/eg21/df",
  "ffffffffdg21/cfdfffffdffffedffeg11/dffdfffaffffcfefffbbbg65/bg11/eg11/bffffcefffeaffff",
  "fbeffffffefffffeg11/dffffeffffbg18/eg24/eg27/efcffffeg31/bfag17/efefffffefbfffbfbbg24/",
  "efeg68/bg18/dg19/eg33/efeg12/eg29/effffefffffffffeffefffffefffffeg18/bbfffffffffdg41/d",
  "g42/bfffffbg20/efffffffdg14/dfffffbg29/bg11/dffdg26/b9fdffffffffbg24/dfdg12/bfffffffaf",
  "ffbffffffffeffffafbfbfffffbg25/eg16/dg12/bbfffbffffffbbffffffffbfffffffefffffffbg11/af",
  "bfffffffdffebffffdffdffcffdfafbg31/dffdg46/efbg10/effffbeg298/aebg18/dffeeg12/bbg38/ee",
  "g19/bffbg24/eg10/adg722/"]

/-- Packed bitset 50 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask50 : Nat := sunMask% [
  "g438/dg35/ddg35/eg28/ddfdg14/bffffffffdg297/dg40/bbbfffffffffeg53/abg470/dffffff9g10/d",
  "fffffff9fff9beefffffdfff9ffffffeg46/9ffffffafffbg52/dfffffeg146/dfff9fefffffdg57/dffff",
  "fff8fff9fffff9g46/dfdfcffdfffffdg44/eg20/ddg16/dg14/efdg14/eg29/eeg66/bg29/eg10/efffff",
  "ffeg17/ddg10/eg16/eddfffffffffeffffffeffffeeg29/cdg37/affffbg12/efafffffffbbffffffffeg",
  "23/eg32/bffbfbfffffffffeg20/bg12/dg20/eg16/affbffffffffeeg10/effffffeffffbefbg27/effff",
  "efffffffffefffffffbffbfffffffeg23/dfddg14/dg13/ddg53/bfffffbg28/dg17/dffffbg15/dfbffff",
  "fffffdffdg22/bg18/dg35/dg19/dg35/dg32/bg20/bffffffbg17/efffffffbffbg27/dg10/bf9g12/bg2",
  "7/efffffffdg22/bfffffdfffefbg16/efbg297/efffffefdg11/dffefdg51/aeg17/dfdffbfffffffdg15",
  "/eg735/"]

/-- Packed bitset 51 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask51 : Nat := sunMask% [
  "g438/dg53/bg18/eg16/9g11/dcfdg23/dfffffdg291/9fffffffffdg42/eg11/eg222/bffbg20/bfcffff",
  "feffffffbg28/dg11/ef9g28/bfffffbg12/bg160/bffffffbg18/bffffbafffbg13/eg41/9ffffbffffff",
  "ag34/bg18/dffdffffffff9g108/efefffffebfcg20/dffcfffbfaffeg17/eg20/cffeg14/bg11/8ffcbff",
  "fffbg46/dfdfdfdg51/eg21/dg31/efdg14/eg17/afffffefefffaabg21/bbg42/bg11/eg16/defffeefff",
  "fffeffffffeg15/bfdffffeefffbfeg16/edg10/eg40/eg24/eg13/bf8ffff9g12/efafffffefbbffbfbbg",
  "22/bfefeg27/dffff9g14/eg20/bg12/dg20/efffffeg32/efeg12/eg14/dg14/effffeg18/effffeefffe",
  "g25/dg29/dg11/dg42/bfffffbg20/efffbfffdg14/dffdffbg71/bg11/bg24/bg11/effbffffffdg18/af",
  "bfbbffffbg25/effffdffffffffbg15/bffffbffffffbbffffffffbfffffffeg20/eg14/dffdfffffcffdf",
  "afbg29/bfdffdffffffffdg27/bfffffffffefbg16/eg298/eefffffefdg11/dffeeg10/bfbg39/beg17/d",
  "fdffbg23/eg11/adfdg600/adg10/ag17/eg41/ddg28/ag12/dffff"]

/-- Packed bitset 52 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask52 : Nat := sunMask% [
  "g169/eg11/eg71/eg23/eg187/ag17/effbbfbfffffbfffffefffffefffeg16/bg12/efefffffeffffffff",
  "bbfbffbbfbfffffeg291/bg28/bfffbg14/bffbfafffffafffbfeg35/eg15/bfffffffbbg10/efffbg146/",
  "beafbfffabbg13/beefffffabbefffbbfffffffbfebbfffffffbfbbfeffeg20/efeeffffffffefeafffbef",
  "bbffffbg12/bg15/efffffeg20/efeg21/eefeffefeeffffeeffefeeffefeefffffffffeeg16/eg28/eeee",
  "ffffffffbffbbbg18/bffbfbaeffbbg10/bfbfffbfaffbbbg12/eeg10/eeffffbffffbffffffaefbg20/bf",
  "fbfbfefbg32/effag26/effafffffeffeffeffeefafffffffffefeffffffffeg14/eg20/eefefffffaffaf",
  "fabg16/effafffbfaffabg10/ebffffebfeffeg14/effeffffffffefffffbfffffbffaffaffabfffffbg13",
  "/effafffffffffbfbfbaffbbbg12/bbfffbbffbbbabfbbbg24/efffffefffffaefbbg13/bfffffafffbbef",
  "fffffffbbffffffffbfffbbefffbeefbffffffffeg17/aaffffafefffaag11/bg10/abeg39/bg24/bffffa",
  "eefffeefffffbeffffffeg15/bffffffeafffbfafffffffffbfeffffeafffffag10/eeg16/eg11/effffee",
  "efffffag15/aeffffefefffffafbafffbbg12/efeffbffeabbfffabbfffffffffebbfffffffffbbfefeeg2",
  "3/effbffffbfffffffffabbfffeg14/affafbg38/eeffeefeg14/efeeffeffeffefeeffefeefffeeefffff",
  "fffefeg17/eefffffeg14/eefefffeeefffbfafbg19/efefbg19/bfebbfffbbg20/efeg11/eg11/afbfffe",
  "fffffabg16/efffafffffffbffbffbg14/bffffffffbfffbfbfffffffffbffffbbfbg23/bg14/bg11/bffb",
  "fffffbg14/bbfbfffffffffbg28/bfffbfbg12/bg28/bg17/bfffffbfffbfbbffffffffbg13/bbg11/beaf",
  "fffffbg13/effeffffefbg16/efffffffffbfbbfffffffefeeffeeeabfffffffeeeeffffffffeffabfeaef",
  "bfffffbffffffffbfbffeafag162/bg29/bg41/bg35/bg751/ag17/aag10/aag11/bffffaeg22/eeg22/bg",
  "23/bg12/effff"]

/-- Packed bitset 53 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask53 : Nat := sunMask% [
  "g486/bg24/eg16/bg336/bg52/efffffbg77/eg152/efffffeg17/eg36/bg47/bfffffbg12/bg15/efffff",
  "eg20/efeg21/eefeffffeeffffefffffffffeg30/eg28/eeeeg38/eeg20/bg19/eeg21/bffffffeeg151/e",
  "g20/eefefffffeffaffeg17/effffffbfaffeg17/ebg19/eg17/bg11/affebg22/eg87/eg53/efffffeg10",
  "/eg17/aaffffefefffaag22/bbeg70/eefffeefffffbeffffffeg22/eg23/effffffeg45/efefffffeg15/",
  "beg12/effag17/efefffffefbffffefbg22/bfefeg42/ebffffeg17/efbg38/efffeefeg23/effefeg10/e",
  "g31/eg21/efefffefeg27/eg32/bg59/bg20/eg28/bg29/bg41/bg11/bg24/bg40/bfffbfbg59/bg11/bbf",
  "fffffffbg26/beg29/efbg26/bffbg44/affffffffbg14/afeg1022/ag17/ag11/ag17/ag71/bg17/"]

/-- Packed bitset 54 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask54 : Nat := sunMask% [
  "g169/eg11/eg71/eg232/bffbg38/bg20/eg11/bg303/bg52/afffffafffffeg35/eg24/bg163/bfffffbg",
  "16/efffffffffeg27/bffffeg20/efefffffffffefefffffffbfffffbg12/bg15/efffffeg44/eefeffefe",
  "efffffeffffffffeg13/eg45/eeeeg11/bg27/efffbg16/bfffffbbg13/eg21/bfffffffefbg23/bfbfeg2",
  "93/bfbffag17/bbfffbfffffffbfbfbg24/eg11/aefbbg19/efffffeffffffffbfffffffffbfffbbefffbe",
  "eg10/eg17/ag11/aag22/efeg64/bffffaeefffeefffffbfffffffeg15/bg30/eafffffeg40/effffefeff",
  "fffag15/aeg12/affag17/efeffbfffffffffafbg22/bfefeeg26/bg14/abffffeg14/affafbg66/effeff",
  "ffeefffffffffeg10/eg20/eg21/efefffeeefffbg23/efffbg49/eg67/bfffffbg14/bg56/bg26/bffbff",
  "fffbg14/bbfbfffffffffbg76/bg17/bfffffbfffbfbbffffffffbg26/beag75/eebbfffffffffeg12/aff",
  "faffffffffbffffffffbfffffafag234/bg787/ag17/aag10/aag16/ag23/eeg22/bg36/effff"]

/-- Packed bitset 55 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask55 : Nat := sunMask% [
  "g465/eg20/bffbg17/eg20/bg14/eg17/bffbffbg297/bg52/eg11/eg222/bfafffffabbg13/bfefffffeb",
  "fffffbg64/efffbffbfffffbg12/bg162/bffbbbg18/bffffbafffbg19/bfffbbg30/bg11/ag23/bffbfff",
  "ffbg32/effeg29/eg11/eg26/eg44/affefffbg19/efffbfeffabg16/eg20/eg29/efffbfffffbg16/bg42",
  "/bbfbfbbbg37/effbg13/bg34/bbefffbfffbffffffffeg17/afffffafefffaag22/bbeg69/aeeg11/efff",
  "fffeg15/bffffffeefffbfag16/ebfffffeg11/eg33/eg23/beg15/afffbbg12/efefffffefbbffffbbg22",
  "/bfefeg32/bg10/bg19/affffbg38/eeg22/eeffffffffefeffffffefffeg31/eg20/effeg11/bg53/bg95",
  "/bg14/bg56/bg14/bg11/bffbg20/bbfbfffffffffbg28/bfffbfbg59/bg11/bbffffffffbg26/beag23/e",
  "ffffefbg26/bffbg10/eg29/efffaffffffffbg10/bfffafag1022/ag17/ag11/ag17/bg71/bg17/"]

/-- Packed bitset 56 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask56 : Nat := sunMask% [
  "g486/bffffffffbg32/bg14/efffffeg11/bffbffbg345/bffbfafffffffffbfeg51/bg170/bfbfbfffabb",
  "g13/bg26/bg52/efffbffbbffffbg12/bg162/bffbbbg24/affffbg18/bffbbg43/ag23/bffbfffffbg291",
  "/bfbfbeffbg15/bfffbfffffffbfbfbg24/eg11/eefbbg19/efffffeffffffffbg13/bfefffbfffbffffff",
  "ffeg17/ag11/aag24/eg69/aeeg18/eg15/bg23/bfeffffeffffffag40/effffeeffffffag15/aeg15/aff",
  "fbbg12/efeffbfffffffffbfbg21/bbfefeg27/bffffbfffffffffbbbg18/affbfbg60/efeefffffeffffe",
  "g11/eg29/eeg21/efeg11/afbg23/bg21/efbg25/eg25/efffffeg23/eg11/bffbffbg14/bg14/bfffffff",
  "ffbg31/bg14/bg11/bffbfffffbg14/bbfbfffffffffbg76/bg17/bfffffbfffbfbbffffffffbg26/beag7",
  "5/eebbg22/ebg11/bg10/bfffafag1022/ag17/ag11/ag17/bg89/"]

/-- Packed bitset 57 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask57 : Nat := sunMask% [
  "g438/ddg25/eeg19/bdf9ffbfffeafffffffffafffeffebg12/9ffbfbffffffddfcefffffefffffffbffbf",
  "bbdf9fffffaeg290/9fffffdfffdg19/9ffag19/eg11/effffcffbfaebdbfedfdffedg28/bg461/afbffbb",
  "bg18/99f9aaadffag19/bfffaag13/dffffdfffefffffff99f9fbffffffabg22/99f9fffbfbfbg18/dffdf",
  "ffff8fffffdeg49/dg11/9g21/eg13/8efffffefeeffffaae99ffbag13/dfdff99f8e9bffaebg15/cbg19/",
  "defeefffffeeffffff99fbf9fffffa9ffcafffffa9g21/aeafffffffffefefffffffffdfffdfdfffff9b9g",
  "21/cg13/efffffeg11/dfffffffdfffdfffeeefffeffffffa9g10/aafaf8fafffafaffffffeg17/afffffa",
  "9afffaag22/bbg36/bfffffbg29/afffeeafffffedeffffefdfffffffffdfdfbb9ffabaeeffbfce9g14/e9",
  "ffbffffbcfeffffffeecffffffdg23/cfecffffbffbg12/8eaff8fafaeaffffbc8fffb8g12/efafbfffffb",
  "8afbfb9g22/bfefffffffbg21/dfbff9ffbg11/eg15/affffbffbffeffffffddg17/8faaffbfaaag19/aea",
  "fffbfffbefeffefffafefcbaebddg10/ddg11/9eaafffafbbffffffefeffedfbbfbfbebaafffafefffffeg",
  "45/9g11/dfffffffefffffffdg19/ebefffaafffffabg11/efff8fefeffaafffdff9dfbffffffffdffdffb",
  "fbfffb9bbfffff9g26/dffffffffbffddbbg14/9fb9ffffffff9db9ffffbg15/bbfbfffffffffaafefefff",
  "fcg11/dffffefafafeabdffeg24/eeffffcffbffffdbffbg12/bbbffbffffffbfbfffffefebg27/abeg12/",
  "dffdffefacbfcfa8f9g18/efecffffffbacffdfdfffefecffffdfffffeg14/bebecfafffffafbdffffffef",
  "fbfffffafaffffffffbbff9ffbg15/bbffff9bg22/bf9fffbg13/bffffffffddg10/9db9ffffbfffb9fdg1",
  "6/bg10/bbbg148/eefffffabdg14/eeefffffffffbfadg16/bfffffffffefffffbfbdffbaefffffeffffff",
  "fffb9ffffbfefffafeg15/efefffffffffaag579/dg16/dfffffadg10/adg47/dg11/dg46/"]

/-- Packed bitset 58 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask58 : Nat := sunMask% [
  "g438/dg53/bg18/eg16/9g29/bg306/dg29/9g22/eg30/dg501/bg18/99ffbfedg27/eg30/99fffbg30/bg",
  "32/dfffffeg56/dg11/bg52/eg19/dffff99g57/effffffb9fff9fffffbg47/efffffffffdfffdffffffff",
  "bg36/eg17/dg11/dg16/bg11/befefdfeg12/eg17/effffff9g29/bg42/bg29/eg18/eg15/bfdfffbfffff",
  "ffeg16/edfffffffbffeffffffeg58/effag11/e8ffff8g12/efafffffffbffffffdg22/bg36/9g14/eg15",
  "/affffbg12/dg20/eg28/eefffffffbffeffefffeffffbefbdg11/dg19/eg14/edfbffbg17/eg45/dg11/d",
  "g36/bg11/bg12/efffffefffffffffdg17/dffbfbffff9g48/bg15/9ffdg50/effffcg11/dg56/bffbg12/",
  "bffffbg45/efeg15/dfffffcffffbg23/edfffffffefffdfffffefffffffdfffffeg26/efbg16/efag303/",
  "efdg14/eg14/dg16/bfffffffffeg11/beg17/dffffbg23/eg615/ag11/eg107/"]

/-- Packed bitset 59 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask59 : Nat := sunMask% [
  "g492/bffffafffffffffefffefffbg12/bffffbfffffffffeg14/bffffbbg330/bg22/eg11/effffefffff",
  "eg502/bfbfffbbg18/bfffbbeg28/eg30/bg11/ag34/bg147/ebefffffeg27/eg17/eg60/bg36/eg22/bbg",
  "35/efffffeg40/bg11/bafefffafffffbffffffeg17/afffffbbbfffeeg22/bbg36/bfffffbg29/ag18/eg",
  "15/bbffffbbffffffeg16/eg11/effffffeg58/effffbffffffffbfafffbg13/efafffffffbg29/bfeg31/",
  "bg17/eg15/ag36/efeg27/eeeffffffffefeffefffefefeg31/effffeg32/efffffeg65/eg34/bfffffbg1",
  "2/efffffefffffbffffffbg17/bfbffffbbg47/bg15/bfbfffffffffbfffffffbg15/bbg11/ebfffeffffe",
  "g18/bfbffbg30/eg16/bg12/bffffbffffffbg38/ebg22/effffbg31/bg10/eg30/bfffffffffafbg16/eg",
  "299/efffffebg16/eg30/bg685/ag11/eg107/"]

/-- Packed bitset 60 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask60 : Nat := sunMask% [
  "g486/bdfdffbfffeafffffffffefffefffbg12/9ffffbg361/9g22/eg11/efffffffffefbdbffffdffeg49",
  "7/bg19/99ffbfefffeg23/eg31/99g67/dg11/dg50/dg11/9g36/eg13/efeg21/dff99fdg23/eg31/effff",
  "ff99fff9fffffbg11/9g33/eg11/dfffdfffffffdg55/dfffffffdfffdg17/dg11/bfefcfbg30/effffff9",
  "g29/bg36/bfffffbg29/bg30/dfffbfdffbbffffffffeg24/bcffffffffeefffffffdg47/8feg19/bg13/e",
  "fafffffffbg29/bfeg31/bg17/eg15/ag36/8fefffbg23/afefffbfffbefeffeg12/ddg10/ddg34/dfbg78",
  "/dg36/bg12/bg11/efffffeg27/dffffffffb9bg33/dg11/ddbg15/9fbdg16/bg50/dg41/eeffffcffbfff",
  "fffffbg12/bffffbg47/eg15/dffffadbfffbdg23/dffffffbafffdfdg11/dg32/affdg17/ag37/9bg22/b",
  "fdg26/ddg10/9dfdffffbg192/ebg29/eg17/bg29/eg10/dg30/eg613/ag11/eg107/"]

/-- Packed bitset 61 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask61 : Nat := sunMask% [
  "g486/bffbffbffffag17/bg12/bffbfbg39/bg321/bffbg31/effffeffffefbg503/bffbbg19/bbfbbfeff",
  "feg19/bfffaeg30/bffbg41/bfbg147/efeg25/bfbg45/efffffffffefffffffffbg41/bg11/eg23/bbg36",
  "/eg33/eeeg22/aafefefefffbfbffffffeg17/afffffbbbg27/bbg36/bfffffbg64/bfbfffbg25/bffffff",
  "ffeffffffffeeg55/eeeffffbfbfbffffffafffbg13/efafffffffbg29/bg33/bg17/eg15/eg36/eg40/ef",
  "effefffeg125/bg47/efeg11/bg11/efffefeffffbbffffffbffbg20/bbbg48/bg14/bfbg46/effffeg23/",
  "bfbg33/effffeg11/bg12/bfbffbg14/effbg48/efffffffbbg30/bfeg11/eg37/afffffffffeffbg311/a",
  "bg16/eg12/eg17/bg22/bg17/bffffffeg23/eg10/bg722/"]

/-- Packed bitset 62 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask62 : Nat := sunMask% [
  "g450/7fff7g10/6eg17/7bbffbff3ffb72ffff77ffffff7fff62g12/bffb73fff6ff7ff77ffffe6effffff",
  "3ff37bbffbff3ff37fff7ffffffe6fffffffff7ffffffeeff776fffef7g11/7g10/7eg10/7feffffffff7f",
  "f7g10/7g16/7e6g14/efeg158/7g23/bbffag17/bfabffff7fffb66ffff67fffef2ffffeg18/efffe6g10/",
  "a6g169/3fa32fffa3ag10/77fbfafff3f2bafffeg11/733g15/776fffefef6fb32fefffeg15/6fffbffbff",
  "fff3g10/73ffffffff3f3fbg150/affbaafffffffff7ffffffffbff3e2efffe7g18/bffbb6ffffffeffffe",
  "f7f3bfeffffeg18/b7f7fbg21/bfff7f3fbg18/7ffffffffbffaffaeffff6eg22/e7f7fff7f7ffeef37fff",
  "f66g11/7ff7fefff6g10/e6g19/37f77ffbfa267ffeaeffffff7ff777fffffffbffe67ffee7fffffffff63",
  "6fffefffffe7efffffffffeeefff3267fff7effffff7ff377fffff7fffffffffe36g13/bffff7ffbfff3fb",
  "bf6fffeefffffffff7f7fbfbfffff3bbg15/7f6feg10/eff7f66fffe666ffafe6fff7ffffff77fff7efffe",
  "e7ff7ffffffeeffffff7fffbbfefbfafbfbbbffffffeg11/7f7fffafffffa3efff6g23/3b6g21/eg23/77f",
  "fffff6fffffffff3f7fffaaefffbfffffffff77ffff6effffff7fff7ffbfbfff3eaefeffeg11/efbffebff",
  "f7ee767fff7fffeeeeg24/effef277ffffffee6effffff7ffbfbeaefff73fb7bffff36afffbaffffff7f77",
  "77efefffbf63b2g15/732ffffffff7bb76f6f77ffffffff673g13/3ff373ffffff3ff33bff6f76g12/affb",
  "fbff7fffffffff7fff7g21/e6eeg15/676feeeff777e76ef67f66f6ef6f7e77677ff7fffffff77ff77ffff",
  "fffff77fff6ef6g13/eeeff777f7ffffafaffff6eg15/ag23/ebafffbg11/7fffffffef6ff6ef7g19/6faf",
  "ffb3bg21/affffffbbf3fff3bffbg11/7f7bfffffb3f3f3fff7f7fffffffff7g19/7fffffff7fbf3fffff7",
  "ffffffbff7f3ffffffb7fbg20/bbfbfbfffffffb6f226fff7effffff7f7f77ffffefafefaaffeg14/7g12/",
  "6fff767f7fffae6ff2g12/bffff3ffff333bff7fff6faeg25/3ea2g22/bffe36ag17/67g19/ef6effe6677",
  "g19/effeaffbffffff6eag10/bbffaeag299/efffffa3bg15/eg12/e7g10/7fffffbffffafag15/732ffff",
  "76fffffffff3fffff66fffff3bg16/7ffffefefffbfbg577/7fbff2ffbffffffff7ff7ffaffbffffffff6f",
  "f7g13/bbffbg13/e7ffffefffffff7fffeffffff77f3g19/eg18/bffffb"]

/-- Packed bitset 63 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask63 : Nat := sunMask% [
  "g465/eg20/bffbffbffffag17/bg12/bffffbg24/bffbfbbffbg327/bffbg19/eg11/effffeg217/bfafbf",
  "ffabag13/bfafffbfabeg35/eg11/bg21/efffbffbg26/bfbg152/bffbbbg18/bffbfaeg23/bfffbeg42/b",
  "g26/bfffffbfbg27/bffeffeg29/eg11/eg26/eg44/afeffffbeg27/eg17/eg83/bg13/eg21/bbbg35/eff",
  "fffefeffbg24/eg23/bfefbfafffbfbffffffeg17/afffffabefffeg23/bbg54/eg17/eg34/bfbfffbeeff",
  "effeg16/ebfffffeg11/eg40/eg15/eaeg15/afffbg13/efefffffefbg29/bfeg49/eg15/ag44/eg21/eee",
  "ffffffffefeffffffeg40/eg18/eg11/afafffffeg15/ag29/bg19/eg27/efafffbbg22/affffffbbfffff",
  "bbffbg14/bfffffbbfbfbg45/bfbg12/bffffbffffffbffbg20/bbfbfbfffffffbg28/bfffbg61/bg11/bb",
  "g35/beag28/eg42/effeeeg21/effebffbffffffeg12/bfffafag1022/ag17/ag11/eg107/"]

/-- Packed bitset 64 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask64 : Nat := sunMask% [
  "g485/bfffffffffbg37/bfffeg11/eg11/bfbg331/bffag17/bffbg20/eg29/eg11/ag172/abbfffabbg21",
  "/ebbg69/efffbffbfffffbg203/eg400/bbfffffeg22/bbbg19/eg23/effeg23/eg11/eg12/bfefffffbfb",
  "g33/beg28/beg53/eg17/eg19/eg20/beaeffffeg11/effffeffffffeg10/efeg28/eg27/eeg13/bfffffb",
  "bg20/ebbbg17/bg14/eg32/bfffffffffbbbffeg59/eeg21/eeefffffeffffefffffefffffeg35/eg16/ef",
  "eg11/afbg45/efbg25/effeg22/efbg27/eg13/bfffbg21/bfffbg45/bg19/bfffffffffbg36/bg29/bg71",
  "/bffbffffffffbg28/bbg26/beg41/effffeeg25/afffffffffefag10/bg1166/"]

/-- Packed bitset 65 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask65 : Nat := sunMask% [
  "g486/bffbffbffffag17/bg12/bffbfbg36/bffbg324/eg31/efffffffffeg505/bffbg24/eeefffeg19/b",
  "fffbeg15/bbfeffffeg51/bg32/effeeg49/eg17/eg35/bffffffffabeg29/efffeg49/efffffffffbg19/",
  "eg21/bg73/eg34/eeg11/eg10/bbfefffefffbffffffffeg17/afffffefefffeg23/bbeg21/eg53/bg30/b",
  "g13/eg17/bg18/eg55/eeeffffbfbffffffbfag17/efefffffeg49/bg33/eg15/eg44/eeeg30/efeffeeg7",
  "4/bfbg51/bg47/efag27/effffffbffffffbbffbg14/bg56/bfbg12/bffffbg44/efbbeg23/efeg33/eg16",
  "/bg12/bffffbg14/eg30/bag25/efeg83/eg12/bbffeg307/ag30/eg17/bg23/bg16/bffffffeg34/bg722",
  "/"]

/-- Packed bitset 66 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask66 : Nat := sunMask% [
  "g489/bfffffbg35/bfffff6fffff7g34/7ffffffeg27/eg13/7g10/7g25/7g27/7g16/efeg186/eg71/eg1",
  "82/7fa3ffffag23/eg47/bbg22/6ffffffbg16/77g236/7f7g27/7f7g27/7f7g341/7g27/7g26/effff7g1",
  "8/bffefffffbfbbg33/eg28/b6g85/7g27/eeeffffeg11/effffebg47/eg23/bfffeeffff3fb7fffffbg46",
  "/7g16/6g12/7bg16/3g16/7g23/7g36/eg17/6ffffeefff77fffffeg10/7f7fff7g47/eeefff7fffffffbg",
  "47/efffffbg21/7fffff7g25/b7g22/efffffffff7fffffffbg41/7g27/7fbg17/7g11/bg36/bg101/3fff",
  "ffffff7g59/eg83/7g13/bg1165/"]

/-- Packed bitset 67 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask67 : Nat := sunMask% [
  "f7feffaff2fbffffffb3f3fbb3fffbaafffba2fffbb2fffbaffaffffffffa3f2fbffffffe6f6ffffffffee",
  "f6ffaff6fff7ffffaff2fbaffffba6ffffa2fafbb3fbfba2f2fff3f2fff76a2fff722bfffffff7733be66f",
  "6feefaabeeeafbffffffefeaabffffbbe6622beffa2be6666ff6632befe66fe6673fe7622be76a2be67b2b",
  "ef62fff66effff737bffffffe6623ff3fb3fbf733bffffffb7733bb37f3bbbfbbbb37ffbf3ffbfbffbffbf",
  "7fbbb3733bfff33bf7777fb7733bf7f77fb3f73fb7733fbf73bbb37b3bf77bbfb37ffbb3f37bf3733bf377",
  "3ff36a2fbf733bffffffb3ff3faaefabaaeafbffffffb66fbbaffaabbbffbba2622fff622bffffffb66bfb",
  "ee6e6fa2e62fafeaabf3622ba26b2fa6662faf6efbb3737ba2e2abfffffff76babef622bffffffb373bba6",
  "6f6faaeaaba26bfbb26ffbefeeefaa6ebbaf62ffff62fbe6666fb6632be6666fa2662fffffffa3622bb37f",
  "3fa6623fef6afbfbfbfbaa662be2622fff6f2baf6ffbffffffbf7f3baf6f2fafefabff6ffbff6fabafefab",
  "bf7fffaf6f2bef6f2bef6f6fbf6f2fef6f6faf6f2fffffffef6f2bbf6f6bafff2fef6ffbff7ffbaf7f2bg1",
  "2/aff26fffffffb3f33ff3ff3fbbfeaff2faffb2ffafaffaafabffbfaef22feff66ff6f66g13/a2feaff7f",
  "6ffe7f66fffffffe6f22fa2faffb3f3ffe6f66fffffag146/36a2bef6a2bfffffff7777ff26f2bfffaabff",
  "eafbff6fbbefebbffa6ebbe2622bef722be6666fffebabe766ffeaeeefe7622be3632ff26f2be6622fe26a",
  "fbf3737be66f6g13/af622bffffffb7733be67f6faeeaabffffffb66febafebabae6ebba6632bff622bee6",
  "66fbf63fbf777ffa6672fffffffa7f22bffffffa6622fa66afff77b7bb7733be66e2ff76fffefefeffffff",
  "ff777ffe7ffffefefefe76ffff77fffefefefffffffe777efffffffef67eff767efe76fefefefefe767eff",
  "fffffe76fefe767fff7efffffffffe76fefe7f7eg290/36b2baf632bffffffb3733fabefabaaebabb37bfb",
  "b26fafaffbfbaa6fbfae632bef632bffffffb6632be6e76fb3676ff7632fe7e7efa66b2ba6636fa26bfbb3",
  "7ffbb66ffbeaebaff3feefaf626bfffffff3737ff27f6baaeeeba2fafbf26febafeaebfaeefbe6666fef62",
  "6bffffffb6636bff77ffaf666fa76a6be7e66fb26b6baeeeffe66fffb3737ba2626be77a6ff36a2fff6a6f",
  "fffffff3f3fff26f2ffaeaaffaeafff3ffbfffeaaffa6ebff2622fff7f3ff6666ffffffffefefff2662fff",
  "fffffb662ffffffff6622ff27efffb737ff2623ff2f22ff36a2faff22bffffffb3733baaefabaaeaaba26a",
  "fbb26fabffffffaa6ebba2622befe22bffffffb6632beeeeefff662fa7622bffffffa2eb2be6666fa26afb",
  "ff73fba3622bef62afff6aabaf62abffffffb3f3bbb37fbfbfeaabfffffff26fabafeaabaa6efba262abef",
  "eaabe6e6ffb663abe666efe37eafa762afffffffef6babaeeaafa26afbffffffb262affffffff36a2bff73",
  "3bfffffff3f73bfaefabfaeaabf26afbffffffffeaabfa6ebbf2622bff622bf66ffff6636ff666fff266af",
  "ffeaabf7666ff66f6ffffffff36ffbf3f37bf662fffffffff7fb7bbff37bffffffb3f77fbfff7bbbfbfbfb",
  "fbfbb3fffbfffbfbfffffff3f37bfff37bf7f77fb7f3fbffffffb3f77fbff77bf3ff7bbbfbffbffbffb3fb",
  "fbb3ff7bb3f37bf3fb7ff37f3fff7f7fffffffb37f3fb3ff3fbbffbfffffffff7fbg14/37f3fff7fbff77f",
  "7fbfffbff77f7fb37fbfbf7f7fb37f3fb37f3fbf7fbfbfffffb37f7fb37fbff37f3ffbea2fef6a6fffffff",
  "f373fff37fbffbefafe26afff26fafefeaeg15/773fe6666ff6633fff777fe2662fe7666feb7a2feaebafe",
  "f622fe26afff3737fe2622g152/37f3baff62bffffffb3733ba2ff2bafeaaffffffff66fefafeaabaafebf",
  "a2626bef626be6666fb6632be6666fa266ffa77fabaf662fa26b2fffffffa27afbbb737be76e6fea626g14",
  "6/37b7bbf737bffffffb3f37ff37ffbbbfbfbb37bfff37fffbffbfbbbfffbb3737fff737bf7777fb77f7bf",
  "777ffb3777fb7737bfffffff37f7fb7777ff7ffffbbfbfbb37b7bf7737ff76bfbef6fffffffffb773fba66",
  "fffaeeaffffffffb66ffbbffbfbae6effe666fffffffff666ffb66ffbe666ffaf66ffa767fbb7f3fbfffff",
  "fe6f6ffe76fffbf73ffa6e6fbg151/b6a2baf622bffffffb3733fa26f2baaeaaba26afbbfefabafeaabbae",
  "ebba2623beff22bffffffb673abe6e66fa2666fafebaba36fabffffffa66f2faafafbf7777fa27fabe2622",
  "ff3eb2bg12/b3f33fa2ef3bffffffa2ebfff2efebbffbbfabefbfffffffefe37befe76fb6ff2bf6e76fa2e",
  "72fa7e33ba3e32faaff2ba6f32fa2ebfbbbf37baae32bfeefef"]

/-- Packed bitset 68 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask68 : Nat := sunMask% [
  "f7feffaff2fbffffffb3f3fbb3fffbaafffba2fffbb2fffbaffaffffffffa2f2fbffffffe6f6ffffffffe6",
  "f6ffaff6ffa7fffbaff2fbaffffba6ffffa2fafbb3f3fba2f2fbf2f2fff76a2fff622bfffffff7733be66f",
  "6feefaabeeeafbffffffefeaabffffbbe6622beff22be6666ff6632bef666fe6673fe7622be7622be67b2b",
  "e662ffe66efff7737bffffffe6623ff3fb3fbf733bffffffb3733bb37f3bbbfbbbb37bfbf37fbbbffbfbbf",
  "7fbbb3733bfff33bf7777fb7733bf7777fb3f73fb7733fbf733bb37b3bb7733fb37ffbb3f37bf3733bf373",
  "3ff36a2fbf733bffffffb3ff3faaefabaaeafbffffffb26fbbaffaabbb7fbba2622bff622bffffffb663fb",
  "e6666fa2662fafeaabf3622ba26b2fa6622faf6afbb3737ba2622bfffffff36b2baf622bffffffb3733ba2",
  "6f2faaeaaba26bfbb26ffbefeeefaa6ebbaf62fbff62fbe6666fb6632be6666fa2662fffffffa3622bb37f",
  "3ba6623faf6afbbbfbfba2622be2622fff6f2baf6ffbffffffbf7f3baf6f2fafefabff6ffbff6fabafefab",
  "bf7fbbaf6f2bef6f2bef6f6fbf6f2bef6f6faf6f2fffffffaf6f2baf6f2bafff2faf6ffbbf7f7baf7f2bg1",
  "2/aff22fffffffb3f33fb3ff3faafaaff2faffb2ffafaffaafaaffbfa2f22feff66ff6f66g13/a2f62ff7f",
  "6ffe7f66fffffffa6f22fa2faffb3f37fe6f66fffffag146/36a2bef622bfffffff7777ff26f2beffaabef",
  "eafbff6fbbefebbffa6ebbe2622bef722be6666ffeebabe666ffeaeeafe7622be3632fe26b2be6622fe26a",
  "fbf3737be66f6g13/af622bffffffb7733be66f6faeeaabffffffb66fabafebabae6ebba6632bef622be66",
  "66fbf63fbf777ffa6672fffffffa7f22bffffffa6622fa66affb7737bb7733be6622ff76fffefefeffffff",
  "ff777ffe7ffffefefefe76ffff77fffefefefffffffe777efffffffe767eff767efe76fefefefefe767eff",
  "fffffe76fefe767ffe76fffffffffe767efe777eg290/36b2baf632bffffffb3733faaefabaaebabb37bfb",
  "b26fabaffbfbaa6fbfa2632bef632bffffffb6632be6676fa2672ff7632be7676fa26b2ba6632fa26bfbb3",
  "7f7ba263fbeaebaff3fa6baf626bffffffb3737ff27f6baaeaeba2fafbb26febafeaebfaeefbe6666fef62",
  "6bffffffb6636bff77ffaf666fa7626be7666fa26b6baeeaffe66fffb3737ba2626be2726ff36a2fff622f",
  "fffffff373fff26f2ffaeaaffaeafff37fbfffeaaffa6ebff2622fff7f3ff6666ffffffffefefff2662fff",
  "fffff3622ffffffff6622ff27afff3737ff2623ff2f22ff36a2baff22bffffffb3733baaefabaaeaaba26a",
  "fbb26fabffffffaa6ebba2622bef622bffffffb6632beeeeefff662fa7622bffffffa26b2ba6622fa26afb",
  "bf73fba2622bef622fff6aabaf62abffffffb3f3bbb37fbbafeaabfffffff26fabafeaabaa6ebba262abef",
  "eaabe666ffb663abe666efa276afa762afffffffaf6babaeeaafa26afbffffffa262affffffff36a2bff73",
  "3bfffffff3f33bfaefabfaeaabf26afbffffffffeaabfa6ebbf2622bff622bf66ffff6632bf666fff2662f",
  "ffeaabf7666ff66f6ffffffff26ffbf3737bf262fffffffff3fb7bbff37bffffffb3f37bbfff7bbbfbfbb3",
  "fbfbb3fffbbffbfbfffffff3f37bfff37bf7f77fb7f3fbffffffb3f77fbff37bb3ff7bbbfbffbffbffb3fb",
  "fbb3ff7bb3f37bf3f37ff37f3fff7f7fffffffb37f3fb3ff3fbbffbfffffffff7fbg13/b37f3fff7f3ff77",
  "f7fbfffbff77f7fb37f3fbf7f3fb37f3fb37f3fbf7f3fbf7fffb37f7fb37f3ff37f3ff36a2fef622ffffff",
  "ff3733ff37f3feaefafe26afff26fafefeaag15/733fe6666ff6633fff777fe2662fe7666fe3722feaebaf",
  "ef622fe26afff3737fe2622g152/37b3baff22bffffffb3733ba2ff2bafeaaffffffff66fefafeaabaafeb",
  "ba2622bef622be6666fb6632be6666fa266ffa77f2baf622fa26b2fffffffa27afbb3737be6666fe2622g1",
  "46/37b7bbf737bffffffb3f37bf37ffbbbfbfbb37bfff37ffbbffbfbbbfffbb3737fff737bf7777fb77f7b",
  "f7777fb3777fb7737bfffffff37f7bb7737ff7ffffbbfbfbb3737bf3737ff76bfbef6fffffffffb773fba6",
  "6ffbaeeaffffffffb66ffbbffbfbae6effe666ffffffffe666ffb66ffbe666ffaf66ffa763fbb773fbffff",
  "ffe6f6ffe66fffb773ffa662fbg151/36a2baf622bffffffb3733fa26f2baaeaaba26afbbf6fabafeaabaa",
  "6ebba2623beff22bffffffb6732be6666fa2662fafebaba36f2bffffffa66f2fa2fafbf7777fa27f2be262",
  "2ff3eb2bg12/b3f33ba2ef3bffffffa2ebfbf2efabbffbbbaaefbbffffffefe33befe76fb6ff2be6e76fa2",
  "e72fa7e33ba3e32fa2ff2ba6f32fa2ebfbb3f37ba2e32bfeefef"]

/-- Packed bitset 69 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask69 : Nat := sunMask% [
  "f7feffeffag13/bf3fffbffffffe2g22/ebfafbg24/effefff7ffffeffafbefffffe6g13/bfbeffafff3fa",
  "fff7fafffffa6ffffffff7f33be6ff6fffffffeefafbffffffeffefbffffffeffbabfffe7ffff7fffff32f",
  "ffffffe6f77fe7f72bfffa6fe6fb2bfff3g11/bfbfffffff6f23ff3fbffbfff3ffffffff7f77fb37f7bg18",
  "/bfffffbfffbg10/77fff7f7fb7733bffffffb3f7bfbff7ffff73bff3fb3bf77bbg10/bfffff33bf3773g1",
  "1/7fffffffbfff3g25/bfffbfbffffffffbbffffe7fffffffbg11/bff73fbfffbffff23g10/67g10/b7fbf",
  "f2g302/bg45/afabffffafffefeg24/3fffff7ffffefffefffffffe6ffag23/ag148/bfbfffa3g10/77fff",
  "ef6bffffffffeafbffffffefffbfffffffefffabfff67ffff77g13/efeeefefe72befe32fffefabefef2g1",
  "0/37befef6g16/e6ffffffff7777g25/efffefeeffffefefefff767fff777fff67fffffffff6676g32/77f",
  "7fffff7fe6ee6ff7ffffffffeffffffff7f7g15/7g14/eg11/eg14/7f7eg11/efffffeffffffff7fffff7f",
  "7g21/7f7eg290/36bfbaffbafffffffb373ffbbfffbfffffffb7bfbffffffefffffbeefbfaffffbefe7fff",
  "fffffb673afffffffb37ffff7efefefefefe6efffa663effffffff37ffbbfeffbeeefeff3feffeffe6ffff",
  "ffffb737ffb7f7fffffffa2fbffffffffeffeeffaffffefeeffef6f7fffffffb6636fffffffbf667fe7fff",
  "ffff77fb2fb6faeeefffffffff3737fafe67feffaeffbffffffff6ffffffff3f3fff2ef7fffffffffeag11",
  "/eag10/eefffff7ffff77g14/2e6ag10/73ffffffff6e22g10/77fffeabff2f22ff76fffefff7fffffffff",
  "777feeeg10/66eg20/efeeffefe67g21/667fefe77ffffffff6ff7fe666g10/77ffeff67fff7g22/7g28/e",
  "ffeffefefffeffeffffeefffffffffeefffffffffe77fffe7efffffffffefefffefeg18/efffffffff3faf",
  "bffff7ffffffff3ff7bfeffebg21/eebffffbg11/7ffffffff6f76ffffffffbfeag10/6ffffff6g14/7f77",
  "g14/7fbfbbffb7ffffffff7f77fbfff7bfffffffbfffbg27/77fffffffb7f3fbffffffb3ff7ffff77fffff",
  "ffbffbffbffbg14/bffb7bf3fbfff37fffffff7fffffffb37f3fffff7g39/7fffff7fffffffbfffffffb37",
  "fbfbfff7fbf7f3fbbff7fff7fbg13/bfffbffffffffbffffffff6ffffffffbg28/efffeg15/7f7fff7f7ff",
  "66f3fffffffeaefafe7ef6fefffefeaefafef6f2ffffffff3ff7fefef6g152/3fffbbfffbfffffffb7ffbb",
  "fbfffbg18/efffefaaffbffbffebefefffffffffb6efabffffffafffffffffabafefefa2efeg14/bfffbef",
  "efffeaefeg146/3fffbbffb7fffffffb3f37g13/bbfbffffffffbffffbbbfffffbfbffff7f7fff777fb77f",
  "7bfffffff37f7fb7ff7bg12/b7777ffffffffbfbfbfffffff7737fffffffeg11/b773fbb7g28/bfffffefe",
  "g12/7ffb66ffbffffffff67ffa7f7fbbff3fbffffffe6f7g14/afe7g299/bg15/3f3ffa2g10/aafbffffff",
  "ffbfffffag14/7ffffffffb6g10/a2f7ffe7f7fbaff3ffffffffeeg11/bf7fbfffffffeffff"]

/-- Packed bitset 70 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask70 : Nat := sunMask% [
  "fffefffffag19/bfffffffbg23/bfffbg27/eg11/afbg27/afffbfafffffbfffffbeg14/eg11/efbfbg22/",
  "ebg16/bg18/bfffbeffefbg17/bfbfffffffffbg200/bg41/bg32/bg308/bg47/abffffafffefeg35/efff",
  "efffffffefffag23/ag155/bg15/effbg11/bg48/efefffffffffefefbfffffffefffbg34/eeg43/eeffff",
  "efefeffffeg21/effeg43/efeeeg65/eg17/eg11/eg47/eg290/bfbfffffbg14/bbfffbfffffffbfbfbg24",
  "/efeg12/bag19/efefefefffffefffeg12/bbfeffbefefeffbffffefffeg14/bg10/aafbg15/bffffefeg5",
  "1/ag14/bffffefffeffbeffbffffffffeg14/bg37/eeg52/aag15/efbg33/eg12/eg22/eeffffeeg23/eg2",
  "3/eg17/eg62/efefffeffeffffeeg20/eg23/eg20/efffffffffbg23/efffbg49/eg73/bg14/bg12/bg40/",
  "bffbg26/bffbfffffbg14/bffbg153/bg77/eefbfffffffeeefefffffffefffffeaffffefffag13/eg165/",
  "bg53/efffeg10/eefag21/efeg27/efffffefeg295/eg17/bg29/bfffffefeg15/beeffbffffffffefffff",
  "ffffbffffbffffffeg17/afeg300/bg20/aag10/aafbg14/ag24/eg11/efffffffffbbffbffffffffeg16/",
  "bg12/"]

/-- Packed bitset 71 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask71 : Nat := sunMask% [
  "fffefffffbg19/bffffffeg28/bg24/effeffffffffeffefbg21/bfbfffag11/afffffaeg13/eg28/bffff",
  "ffeffffbfffeg12/bg13/efffeg10/bg17/bfbfffffffffafffbffffbfffbg13/bffffbg18/bfffffffffb",
  "g35/bg11/bg22/bfffffbfffbffbg49/bfffffbg74/bffbffbg302/bg45/bfbbffffag41/eg11/eeffeg17",
  "9/bg18/bg11/bg18/effffbg30/efffefefefbfffffffeg17/efefeg16/eeg43/eeffffefeffffffeg10/e",
  "g10/eg46/effeeg11/eg131/eg290/bfffffffbbg18/bg25/eefbffffffbeg14/bag19/efefffffffffeef",
  "feg12/bffeffbfffffffbffffeg29/abg17/affffefffffefeg11/ebefffffffbfffffeg11/bbffffaeg13",
  "/bffffeg19/eg80/efeg23/eeg15/eefffffeg200/efefffeg29/eg23/eg20/efffffffffbg27/bg120/bf",
  "fbg14/bg12/bg43/bffffffffbg17/bffbffbffbg14/bffbfffbfbg147/bg80/bfffffffefffbfefffefeg",
  "11/efffeg458/bffffbffbg26/bbfbffffffffbfffffbbg73/bg20/eg17/bg29/bfffffeg19/eg26/bffff",
  "ffeeg16/afeg300/bg33/bfbg75/eg15/bg12/"]

/-- Packed bitset 72 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask72 : Nat := sunMask% [
  "g147/bfffffbg27/efbfbg11/bfffffffffbfbg25/eg14/effffbfbg15/bg11/bfffbfbffffffbg14/bfff",
  "bg28/bg50/bffbbfffbbg16/bbbg69/bfffffeg35/eg11/eg11/bfffffbg348/affbg50/eg11/ag23/bg14",
  "8/bfbfffabg15/eg12/bg29/eg23/eg10/efffffffbbffefbg15/eg205/eg41/eg338/bfbfbfffbeg14/bf",
  "ffbfffffffbfbfbg13/eg23/efbag23/eg10/beg12/bfffffbg43/ag17/affffffeg46/bffffffeg17/eg1",
  "9/eg14/bg25/eeg10/eg29/eg22/eaeg15/effffbfbg28/eg41/eg126/effffeffffffeffffeeg10/eg35/",
  "eg18/eg11/afbg23/bg21/eebg25/effeg10/eeg52/bfffffbg27/bg43/bg29/bfffffbg17/bfffffffffb",
  "g104/bffbffffffffbg26/bffffffffeg41/eg26/eefbffffffffeffeg11/efffffffffefag462/bg33/bg",
  "13/bfffffffffbg67/bg447/bg21/ag11/afbg104/"]

/-- Packed bitset 73 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask73 : Nat := sunMask% [
  "g145/7fefffffa6g14/7g25/efbfffffffffbfbfffeg11/3affffffff6f7fff7f76fffff7ff7fb3bg15/bf",
  "bfffffffff33ff3ffffffff3g14/bfffbg28/bg10/7g24/bg14/3ff3bffffbg16/3fbf7ff7g64/bg29/77g",
  "10/7g12/7g10/b7ffffbg348/affbg35/7fffff7g20/ag179/3g18/bffffffffeffbg62/ef3fffffbbffeg",
  "13/7fffef7g17/7g58/7g10/7g12/77g33/7f7fffff7fffff7g80/7f7g351/3fbfbfffbbg14/bfffbfffff",
  "ffbfbfbg13/effbffffffbfff7g11/baffffffff7g17/7g21/bg13/3fefffffe7g26/2g17/ag37/77g10/7",
  "7ff3ff7fffeeg10/737fffe67ffffbg12/6g14/6g25/eeg38/6feg22/eeeg15/eefff7ff7g201/eg23/eg3",
  "5/eg18/eg18/7g18/bg49/eg32/7g17/7g14/7fffffffb7g18/bfffffffbfffbg27/7fffffffff7f3fffff",
  "ffff7ff7ffff77g10/bfffffbg17/b7bg74/7g31/7fffff7fffff7g41/6g41/eg15/7g10/67fbg11/bff7g",
  "20/2g462/bffff7g28/bg13/bfffffffffbffff7g11/7g37/7g12/bg37/7g53/eg13/7fff7f7fffff7fbg4",
  "68/"]

/-- Packed bitset 74 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask74 : Nat := sunMask% [
  "fffefffffbg15/bg11/ag23/bfbg29/eg11/eg21/bfbfffffafffbfffff7fe7ffffa7g14/efffffefebbg1",
  "5/efbffffbbfffffffffafbffffffff73bffffffff6f7fff7777fff7f7ff7fb3bfffbg22/723ff7fffffff",
  "f3g14/bfffbfbfbbbfffffbf3g14/bbfffffffff3fbfffffffff3bg10/7g15/bfbbbffffbg10/bfffffbfb",
  "f3ff7ffffb7ffffbbg18/bg14/7fffffffbffffffbffffffff73fbffffffff7bg22/77fbff7f3fffff7fff",
  "ffffff7b7bfff3fbfffffff7fbebg26/eafbf26bfbff6ffbfffeeffeeg11/6ffbffffffff67fffffffff6f",
  "eg10/667bf37g16/bfbfbfffffff7762fffff6g27/effbffeffbfffffbffffbbg17/bffffffff6g23/7f3f",
  "ff7f7bffff3g12/bg21/beg20/bfffff6fbg12/affbffbffffbg27/6fffff7f7g17/bbg16/7eg155/7ffff",
  "f3g18/bfffffbffeffbffeffbffffffffefbbffeffbfffffbg10/ag17/6fffef3fffff3bg16/7fffef6g16",
  "/bag21/eefbfffffffeeffbffffabfeeffffeebffffeafbffffffffeg10/eg14/bbg10/bg12/bfffbfffff",
  "eaff7ffffffffeg21/effff7g42/67g16/77eg14/7g18/efffffffeg290/bff6bfffb3g14/bfffbfefbbbf",
  "3fbfbfbg11/efffffefbfbfff3fbfffffffffbaffffffff7f7g15/7fbbff7ff7ffffffff3fffbg13/3feef",
  "ffff7g24/bf2fffff26ffffffeeffaeffbffffffff6afbffffffff63eg10/6g11/77ff3ff7g14/3737bffe",
  "27bff7afff7ffffffff6g14/efffffeeg10/7fffffffeeffefffffeg29/ef6g11/77ffffffff7ff7g10/7f",
  "fffe67ff7feg149/bfbfffbeg21/eafbffffffffefffffffebfeeffbfefbfbg14/ebeg17/eg34/aeg11/ef",
  "ffff7g14/efffbfag27/bfafffbfffffbg58/7g17/7ffffb7g18/bfbfbfbfbfffbg11/bg17/bfffffffff3",
  "g11/7fffff77ffffffbfbfbfffffbg17/37bfbfbffffff7g39/7g46/7ffffff7f7fffff7fff7f7g26/77f7",
  "fffff6fffff6g14/bfffffbffbff37ffff37g23/7g11/7fbg14/7ff6ffffffffbffffffff3ffffffff3fff",
  "fffff6g152/bfffbffffbg14/bfffbg13/eeffffffeeffeffbffafbfbfffffbffffffffebag10/effffffe",
  "fffeeg21/bfbfbffeefffbfaeg146/3fffbffff7g26/77g16/bfffbffffffff77g10/7g10/7fffff77g19/",
  "7ffffffffbfffbffffffff7g28/efffffffag19/bfffffffeg31/6fff7f7fffff7fbg27/eg162/3g14/bff",
  "fffffbfbfb7bfbfffffbfffffffbffbbfbfbfbfffffbg10/bffffffff7f7g10/7ffbfffffff7ff3fffffff",
  "f7f77fffffbfff733g145/"]

/-- Packed bitset 75 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask75 : Nat := sunMask% [
  "fffefffffbg83/eg41/afffffffff7fefffffeg41/eg17/eg11/7fffffffff6f7fff7g43/6fff7ffffffff",
  "3g18/bg11/bg16/bbfffffffff3g11/3bg10/7g41/bfff3ff7g10/bbg41/bg16/bg11/bg23/7g12/7g11/7",
  "ffff3g190/effbg10/bbg26/6g25/3fffff7bg17/bg49/7fbg12/afffffbg32/7fffff7f7g36/eg161/3g1",
  "8/bffffffffeffbg20/effbg34/6fffef3fffffbbg16/7fffef6g16/bag41/abfeffffffefffffeag10/eg",
  "10/eg39/bfffbfffffeaff7ffffffffeg70/7g17/7eg14/7g26/eg290/bfffbfffb3g18/bg25/effffffff",
  "fbfff3g11/baffffffff7g19/bfff7ff7ffffffff3fffbg13/3ffffffff7g26/3g14/effaeffbffffffff6",
  "g11/63eg10/7g11/77ff3ff7g14/3777bffe77bfffffff7g49/eeffeg35/ef6g11/77ffffffff7ff7g10/7",
  "ffffe67ff7feg198/efffeg25/eg17/eg34/eeg17/7g18/bg29/bg93/b7g26/bfffbg39/3g11/7fffff77g",
  "10/bfffffbg17/3fbfbfbg93/7ffffffff7fffff7fffff7g41/7g26/37g29/7g11/7fbg14/7ff6g17/7fff",
  "fffff3g449/3ffffffff7g27/7g16/bfffbfffffffff7g10/7g10/7fffff7g42/7g96/7fff7f7fffff7g47",
  "0/"]

/-- Packed bitset 76 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask76 : Nat := sunMask% [
  "fffeg89/eg41/bfffffffff7feg65/eg21/ef7fff7g43/efff7g27/bg11/bfbg25/3g11/bg11/7g45/3fff",
  "ffffbffffffbg41/bg15/7bg10/7bg22/7g13/7fffffffff7f7ffff3g11/bfbg31/76bfbfffffffffeg28/",
  "7g10/efeg11/67bfbg21/bfffffff776g40/effbfffffbffffbbg26/6g25/3fff7f7bffff7g64/bg12/ag3",
  "8/eg206/3g18/bffffffffeffbffeg37/ag17/efffef3fffff7g17/7fffff7g17/ag36/bffffabfeg12/ea",
  "g10/eg10/eg39/bfffffffffefff7ffffffffeg69/6g17/77eg332/bfffbffff3g18/bg13/bg11/eg13/3g",
  "11/bag10/7g17/bffffff7ffffffffbfffbg13/3feffffff7g26/bfffff36g11/eg11/6g11/6beg22/77ff",
  "3ff7g14/bfffbfff3fbfffffff7g49/eeffefffffeg29/eg13/77ffffffff7ff7g16/77ff7feg149/bfbff",
  "ffeg33/efffffffebfeeffffffffbg14/ebeg17/eg34/bg18/7g170/bg43/bg11/7fffff77ffffffffbfbf",
  "ffffbg17/3fffbfbg46/7g53/7f7fffff7fffff7g27/7g13/7g26/7fffff7g38/bg14/7ff6g17/7fffffff",
  "f3ffffffff7g152/bffffffffbg18/bg14/efffffffeffefffffafffbg15/bag10/eg10/eeg21/bfffbg15",
  "7/3ffffffff7g27/7g16/bg42/7g106/eg31/6fff7f7fffff7g470/"]

/-- Packed bitset 77 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask77 : Nat := sunMask% [
  "fffefffffbg15/bg11/ag23/bfbg29/eg33/bfbfffffafffffffff7fe7ffffag41/efbg15/eg11/3bfffff",
  "fff6f7fff7f77fffff7ff7ff3bg27/33ff7ffffffff3g14/bfffbg28/bbfffffffff7g11/3bg26/bffbbff",
  "ffbg10/bfffffbfbf3ff7ffffb7ffffbbg41/bg52/7g12/7g10/b7ffffbg156/6g33/effbg11/bg26/6g23",
  "/7f7fffff7bg17/bg64/ag38/6g200/7fffff3g18/bffffffffeffbg20/effbg16/ag21/ef3fffff3bg16/",
  "7fffef6g17/bg41/bbg81/bffffffbg11/eg26/7g43/7g17/7eg336/bfffb3g14/bfffbfffffff3fbfbg13",
  "/efffffffffbfff7g11/baffffffff7f7g15/7fbffffff7ffffffff3fffbg13/3feefffff7g26/ag17/aeg",
  "11/eg11/ebeg10/7g11/77ff3ff7g14/bfbffffe27fff7bg27/eg25/efffeg35/ef6g11/7g23/7ffffe67f",
  "f7g158/eg41/efffeg23/efeg17/eg34/eeg32/efffbg29/bg88/7fffff7g26/bfffbg39/3g17/77g10/bf",
  "ffffbg17/37bg10/7g95/7fffff7fffff7g41/7g14/bg12/7g29/7g11/7g16/7ffeg17/3ffffffff3g453/",
  "bffff7g27/7g16/bfffbffffffff77g10/7g37/7ffffffffbfffbg37/eg67/7fff7f7fffff7g470/"]

/-- Packed bitset 78 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask78 : Nat := sunMask% [
  "fffefffffbg27/bg23/bfbg29/eg33/bfffffffbfffffffff7fefffffag21/efebbg17/bg15/ag10/73bg1",
  "4/7f77fff7g12/bg22/73fff7g27/bfffbfbfffffbf3g25/3g11/3g11/7g15/bfffbg25/3fffffffbfffff",
  "bg19/bg22/bg15/73g10/7bg22/77fbff7f3fffff7fffffffff7f7bfff3fbfffffffffbfbg27/afbf7fbfb",
  "fffffbfffeeffeg25/7fffffffff6feg11/6fbg23/bfffffff7f7g34/efffffeffbfffffbfffffbg26/6g2",
  "5/7fff7f7bg17/bg51/bg12/ag10/bg27/eg225/bfffffbffeffbffeg11/efffffeffbg16/ag17/7fffef3",
  "fffff3bg16/7fffff7g42/bg11/bffffbbg15/bg61/bg13/7g79/7g17/7g337/bfffbg19/bfefbbbffffff",
  "fbg11/eg13/3g11/bg11/7g17/bbfffff7ffffffffbfffbg13/3g35/bffffff7g23/7bg11/bg11/7g11/77",
  "ff3ff7g14/bfffffff3g33/efffffeeg10/7fffffffefffeg35/eg13/77g28/77ff7g180/eeg10/effffff",
  "fefffeg23/efeg86/efffbg147/bfbfbfffbg39/3g11/7fffff77ffffffffbfbfffffbg17/37bfbfbg46/7",
  "g55/7fffff7fffff7g69/7ffff77g23/7g11/7g16/7g20/7ffffffff3g161/bg27/bg13/eefffffffeffef",
  "ffffafbfbg15/bag10/eg10/eg22/bg11/bfbg184/7g41/7g37/7g50/eg35/eg31/7fff7f7fffff7g220/7",
  "bfffffffbfffffffbfffffbfbfbg16/bg10/7g10/7g31/bg151/"]

/-- Packed bitset 79 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask79 : Nat := sunMask% [
  "g146/6a3fff7g24/aafffeeg22/eag16/67effffeg11/77fff6f6ffffb3ffffag10/7b7fffffffff733ffb",
  "ffffff7g22/bfbbg23/bffb73fffff7g18/7fffff3fffffffff77fffbff3ffffbbg16/7fffff77g64/3fff",
  "ff6g17/efffff6g11/6g11/eg11/3fffffefffffffff77fefff7eg21/efefff6g14/efffffffff76g22/76",
  "7ff7ff7g38/efeeff7f7g177/bffag17/affbg35/affag11/eg11/ag170/3ea3fffeag23/ebfffeeg29/6g",
  "10/ebbfffeffffafeg11/7bffbff3fffef3g10/77ffeeg187/eff7g14/eg26/7f7g12/eg14/7g26/eff7f7",
  "g291/3fbbffffbg23/bbg20/affbffff3fffff7fffffffff6ffaff6fffff3f7eg10/7eff7fffffffbg15/e",
  "fffffbfbbfffffefffeg22/aefeff6g17/affffff6g31/7g11/7fffff7fffeg11/7f7fffefeff77f7fff7f",
  "7fff6g22/eeeeffeeeg11/eefff6fffffeeffff7g18/efff6f6g10/7g23/77fffeeefff7f77ff7g30/eg35",
  "/eg11/efffffeffffff7fff7f7fffffffff7ffffffeg11/77fffff7ffff7fffffeeeg27/eeeg16/efffeef",
  "fffffeffffeeg10/efeg33/eg16/eeeeg10/ag47/aeffbg23/6fb6ff7f6fffffeeg17/7g16/77ffff6ffff",
  "fffff7fb7ffffbg41/bg17/7fffffffff7f3fffffffff3f77ffff77fffff7ffffbfffffbg12/7ffff7ffff",
  "fffffb7f3g26/bffbg33/7g16/77f7fffffbfffff7fff7f3ffbff7fff7fbg56/befffff6g13/eg15/7g10/",
  "66fffff7ffffaffaff7ffffffffafffffffff6fag520/3fffff7g12/7ffff7g11/7g18/7g33/7g22/eeg22",
  "/eeffff767g15/66g12/7fff7f7fffff7g27/eeg441/"]

/-- Packed bitset 80 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask80 : Nat := sunMask% [
  "g146/7b3g28/bbfffeg23/ebg16/67eg16/77fff6f6ffffbg17/bg10/733ffbg29/bfbg35/7g34/77fffbf",
  "f7ffffbg23/77g64/3fffffeg23/7g11/6g11/eg11/bg333/bffbg17/affbg35/effeg11/eg11/ag170/3f",
  "b3ffffag23/ebg34/6g23/eg11/7fffbffbfffff3g10/77g194/7g14/eg26/7f7g12/eg14/7g29/7f7g291",
  "/3fbfffffbg23/bbg20/effbg10/7fffffffff6ffaffffffff7f7g12/eg10/bg21/bfbbfffffeg26/befff",
  "f7g24/6g31/7g11/7fffff7fffeg11/7f7fffefeff7ff7g33/eefffefeg11/eefffffffffeeg29/eg40/ef",
  "fff7ff7g33/eg35/eg24/7fffff7g16/eg11/77g10/7g35/eeg17/efffeeffffffeffffeeg10/eg35/eg18",
  "/eg11/ag75/6ff6g10/eeg17/7g16/77ffffefffffffff7fbfffffbg59/7fffffffff7f3g17/7g11/bffff",
  "fbg27/b7f3g26/bffbg71/3ffbff7fff7fbg56/beg19/eg26/66g10/effeg11/efffffffff6fag520/7g18",
  "/7g16/7g18/7g601/"]

/-- Packed bitset 81 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask81 : Nat := sunMask% [
  "g146/ef7g28/bbg27/ebg16/67eg16/77fff6f7fffff3ffffbg11/bg10/733ffbg31/bbg23/bg10/7g24/b",
  "fffffffff77fffbffbfffffbg16/7fffff77g64/bfffff7g23/7g11/6g23/bfffffeg348/affbg35/effag",
  "23/bg170/3fb7ffffag24/bffffeg29/6g11/bbffffffffefeg11/7bffbffbfffff3g10/77g194/7g41/7f",
  "7g12/eg14/7g26/eg296/7fbfffffbg23/bbg20/effbg10/7fffffffff6ffaffffffff7f7g11/7fff7g71/",
  "7g17/bg38/7g11/7fffff7g15/7f7ffffffff7g35/eeg18/eeg38/6f6g35/7ffffeefff7ff7g33/eg35/eg",
  "24/7fffff7g40/7g35/eeg21/eeg23/efeg52/eeg10/ag51/bg23/eg13/eeg17/7g22/6fffffffff7ff7g6",
  "4/7fffffffff7f3fffffffff7f77ffff77g10/bfffffbg30/7g95/7fffff7fffff7g63/efffff6g29/7g10",
  "/66g13/aff7g18/7g522/bfffff7g48/7g56/eg47/6g13/7fff7f7fffff7g470/"]

/-- Packed bitset 82 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask82 : Nat := sunMask% [
  "g146/7b3g29/efffeg23/ebg17/7g17/77fff6f7g22/b7fffffffff733g62/bg26/7g16/7ffffff7g28/77",
  "g64/bg41/6g23/3g16/7ffffffeg23/efffeg24/7g25/7g44/efeg186/eg17/eg65/ag170/7fa3ffffag71",
  "/bbg22/7fffbffbfffff3g10/77ffeg233/7f7g27/7g31/7g291/7fbfffffbg45/affbg20/7fffff6g19/7",
  "g27/efffffbfbbfffffeg27/efeg27/6g43/7fffff7g17/7fffeffff7ff7fffff7g27/eeefffeg12/eefff",
  "eg72/7ffffeffff7f77g69/eg71/7fffffeeg29/eg17/efffeeg11/eg64/eeeg11/bg75/7fb7ff7g26/7g2",
  "2/efffffffff7g77/7f3g17/7g11/bg34/7f3g101/7ffbff7fff7fbg57/eg83/7g541/7g637/"]

/-- Packed bitset 83 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask83 : Nat := sunMask% [
  "g148/bg57/ebg16/67g17/77fff6f7fffff3g16/b7fffffffff733fffffffff7g52/b7ffffff7g18/7g15/",
  "77g35/77g64/bg23/efffff7g11/6g29/efffffffff7ffffff7eg23/efffeg24/7g23/767ff7ff7g44/7f7",
  "g198/eg38/effeg194/7ff7ffffag59/6g11/bbffffffffefeg11/7fffbff3fffff3g10/77g236/7f7g27/",
  "7g323/7fbfffffbg45/effbg10/7fffffffff6ffaff6g19/7fff7fffffffbg21/bfbbg56/bffffff7g43/7",
  "fffff7g17/7ffffffff77f7fffff7fff6g23/eg18/eefffeg11/7g18/efffff6g10/7g24/7ffffeefff7ff",
  "7g69/eg17/effffff7g46/7g36/eg21/eeg23/eg53/eeg87/efb6ffff6fffffeeg17/7g22/efffffffff7f",
  "f7g46/bg17/7fffffffff7f3g17/77fffff7ffffbfffffbg12/7g17/3g63/7g25/bg11/7ffbff7g63/efff",
  "ffeg40/66fffff7ffffeffag21/7g528/7g12/7ffff7g11/7g99/eg23/6g13/7fff7f7fffff7g470/"]

/-- Packed bitset 84 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask84 : Nat := sunMask% [
  "g147/ebg28/abbg16/bbfffffffffbfffffeg10/77fffff67ffff7fffff77fff7f7fff7f3bfffbg11/bfbf",
  "fffffff73fff3ffffff7ffbg13/bfffbfffbbbg22/bff373fbfff7fffffffff773bff7ff7fffffbg14/bff",
  "bbffffbg16/bfbf3f7g31/bffeg19/bbfffffbff77ffff77g10/6fffff6efffff73fffffefff663bff7f3f",
  "ff7f7fffffffff7f7fffeaabfffffff7fbabff66fbg20/eafbf76g13/effe6fffff63g22/66fff6fe2g10/",
  "7fbg19/bfbfbfffffff7f7ffffff6fffeffbg20/effbffeg14/bff7fffff6ffbff6g11/6fffff7f7g15/7f",
  "7fff7f7bg14/7ffbfffffbg31/bg26/ag38/eg44/eg152/7ff7ffffffbg13/2fffbffffbbffeg17/6fbbfe",
  "6fffff7g13/affffffffefffff7ff6fff6f3ffb7f3bff7f3fffffffff7f7fffef6g18/bg23/bg16/bbff7f",
  "bbfffffffff7g10/7ffffff7fffff7bg33/7ffffff3g33/7g11/7g41/7f7g12/eg14/7g26/eg296/7fbfbf",
  "ff3fbg13/bfffbfffffff7g17/effbg10/7fffffffff7fbaff6ff7ff7f77g10/7fff7fbbfffff7ffffffff",
  "3fffbg13/3ffffff73g45/bfffff777g22/7ffffff77fffff7ffff77fffff7g14/bfbfffff37ff77g11/6g",
  "16/6fffffeeg18/efffe6g11/7g18/efff6f6g10/7f7g21/77ffffe67ff7g180/eeg21/eeffffeg18/efef",
  "feeeg12/eg33/eeeg32/bfffbg25/a7ffbfafffbff7g10/e7feffef6fffffeeg15/7f7g14/bfbfbfff2fff",
  "ffffff7ff7ffffffbg51/bfbfff7fffffffff7f3fffffffff7f77ffff77fffff7ffbfbfffffbfffffffffb",
  "fffbfff37bg10/7g20/7g59/77f7g11/7fff7f7fff7f7g56/3g12/7g40/67fffff7f7fffffaff7ffefffff",
  "7g11/3ffffffffbg169/efbg13/bfffbg22/effaffbffaebfbg13/efbag10/eg10/efbffbfbbg14/bfbfff",
  "feefffbfbg149/bfbff7ffbg13/bg12/7g14/bfbfffbfb73ffff77g10/7ffffff7g28/7f7ffffffffbfbfb",
  "fffbfbfffffff7g23/6g29/efffff6g17/6g13/7fff7f7fffff7g183/bffbffff7fbg21/bbbff7g13/bbfb",
  "ffbbf373g15/7fbbffffffff7f77fffffffff7ffbffffffff7f3g17/bfff73g146/"]

/-- Packed bitset 85 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask85 : Nat := sunMask% [
  "g147/eg29/ebg28/bfffffeg10/77g17/77fff7f7fffff3ffffbg22/73fff3g23/bfffffffbbg23/bg10/7",
  "g11/3bg26/bffbfffffbg20/3g73/7g23/7g11/7g39/7fbeg27/eafff7eg13/efffffffffebg27/7g13/7g",
  "23/bfffffffff7f7g198/ag38/eg197/7ff7g20/2ffffffffbfffeg17/efbg23/affffffffeg12/ef3ffbf",
  "f3g17/7fffff7g59/bg16/7g10/7g54/7g45/7g43/7g353/bfffff3g15/bg11/7g17/effbg10/7g11/baff",
  "ffffff7f7g11/7fff7fbffffff7g26/3fffffff3g45/bg37/7g11/77fffff7g16/bfffff77ff77g28/7fff",
  "fffeg18/eg16/7g22/7f6g10/7g23/77fffff77ff7g180/eeg21/eeg23/efeg17/eg98/ag56/7g100/7g11",
  "/3g11/7fffff77fffff7ffffbfffffbg17/77g11/7g95/7fff7f7fffff7g56/bg12/7g41/7g16/7g20/3g5",
  "20/bfffff7g48/7g50/7g67/7fff7f7fffff7g470/"]

/-- Packed bitset 86 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask86 : Nat := sunMask% [
  "g177/efbg17/bg15/eg10/77g17/7ffff7ffffffffbfffbg22/73fff7g27/bfffbfbg33/7g11/3g27/bfff",
  "bg21/bfbf3g33/bg22/bbfffffbffffffff77g10/7g23/773bff7f3fffff7fffffffff7ffffffbfbffffff",
  "f7ffebg27/afbf7g14/effefffffffbg27/6feg11/7fbg19/bfffbfffffff7f7g34/efffffeg14/bg26/6g",
  "23/7fffff7ffbg14/7ffbfffffbg58/ag38/eg200/7g24/bffffbbffeg17/effbffeg19/ag21/ef3fffff3",
  "bg22/7g59/bg16/7g10/7g12/7g41/7g89/7g355/bg23/bg25/eg62/7ffffffffbfffbg13/3g53/bg50/7g",
  "20/bg11/77g35/eg18/eg52/7f7g21/7ffffff77g183/eeg21/eeffffeg18/efeg90/bg29/bg20/7g29/7g",
  "16/bfffbg93/3g11/7fffff77fffff7ffbfbfffffbfffffffffbfffbfff37bg10/7g95/7fffff7fffff7g1",
  "11/7g16/7g20/3ffffffffbg189/bg22/effffffffaebg18/ag10/eg10/eg22/bg11/bfbg184/7g20/bfff",
  "fffff7g11/7g37/7g12/bg105/7fff7f7fffff7g191/7g28/7g16/bfffbfbfbg18/bffffffff7f7g10/7g3",
  "1/bg151/"]

/-- Packed bitset 87 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask87 : Nat := sunMask% [
  "g148/bg28/eg29/bfffffeg10/77fffff67g10/77fff7f7fffff3ffffbg22/73fffbffffff7g52/b73ffff",
  "f7g10/7bffffff7g52/7g71/7g17/efffff7g11/6g39/7ffaffff6g23/efff7g14/eg10/3g23/6fff7ff3g",
  "10/7g23/bfffffffff7f7g198/ag38/eg197/7ff7g53/bg23/bffffffffeg14/7ffbff3g17/7g194/7g41/",
  "7f7g12/eg14/7g323/7g53/effbg20/7fffff6g23/7g42/7g46/bffffff7g31/7g11/7g32/77g11/6g23/e",
  "g18/effffeg11/7g18/efffff6g10/7g24/7fffff7g185/eg21/eeg23/effffeeeg111/eg23/effeffef6f",
  "ffffeeg17/7g22/7g71/bfffff7fffffffff7f3fffffffff7f77ffff77fffff7ffffbfffffbg17/7g12/7g",
  "80/77f7g11/7fff7f7fffff7g110/67fffff7fffffffaff7g541/3fffff7g17/7g30/7g80/eg23/6g13/7f",
  "ff7f7fffff7g220/7g13/bffbffbfff73g15/7fbbffffffff7f77fffffffff7g11/7g23/73g146/"]

/-- Packed bitset 88 in the quad geo8r11pos z certificate. -/
noncomputable def certificateQuadGeo8R11PosZMask88 : Nat := sunMask% [
  "g177/eg35/eg10/77fffff7g11/7ffff7fffff7ffffffbg22/73g63/b73fffff7g11/bffffff7g50/bg66/",
  "77ffff77g10/7fffff7ffffff7g10/77ffff7fffff7g28/7ffeg28/efff7g25/3g23/7fff7g13/7g23/bff",
  "fffffff7f7g64/7fffff7g11/7g23/7fffff7g85/ag38/eg197/7ff7g56/eg44/7ffbff3g100/7g65/7g89",
  "/7g405/eg29/eff7g29/7g26/3ffffff7g46/bffffff7g23/7g19/7g32/77g11/6g23/eg18/effffeg11/7",
  "g35/7f7g22/7fffff7g185/eg21/eeffffeg18/effffeeg112/ag24/7ffffeg24/7f7g94/bg17/3g17/77f",
  "ffff7ffbfbfffffbg17/7g12/7g81/7f7g11/7fff7f7fff7f7g111/7fffff7g10/7ffeg483/7g29/7g23/7",
  "fffff7g11/7g35/7f7g118/7fff7f7fffff7g191/7g28/7g13/bffbfffffb73g18/bffffffff7f7g194/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R11PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R11PosZMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R11PosZMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R11PosZMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R11PosZMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R11PosZMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R11PosZMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R11PosZMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R11PosZMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R11PosZMask9
private noncomputable def m9 : Nat := certificateQuadGeo8R11PosZMask10
private noncomputable def m10 : Nat := certificateQuadGeo8R11PosZMask11
private noncomputable def m11 : Nat := certificateQuadGeo8R11PosZMask12
private noncomputable def m12 : Nat := certificateQuadGeo8R11PosZMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R11PosZMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R11PosZMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R11PosZMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R11PosZMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R11PosZMask18
private noncomputable def m18 : Nat := certificateQuadGeo8R11PosZMask19
private noncomputable def m19 : Nat := certificateQuadGeo8R11PosZMask20
private noncomputable def m20 : Nat := certificateQuadGeo8R11PosZMask21
private noncomputable def m21 : Nat := certificateQuadGeo8R11PosZMask22
private noncomputable def m22 : Nat := certificateQuadGeo8R11PosZMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo8R11PosZMask24
private noncomputable def m23 : Nat := certificateQuadGeo8R11PosZMask25
private noncomputable def m24 : Nat := certificateQuadGeo8R11PosZMask26
private noncomputable def m25 : Nat := (sunMask% ["g4320/"])
private noncomputable def m26 : Nat := certificateQuadGeo8R11PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R11PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R11PosZMask29
private noncomputable def m28c0 : Nat := certificateQuadGeo8R11PosZMask30
private noncomputable def m29 : Nat := (sunMask% ["g4320/"])
private noncomputable def m30 : Nat := (sunMask% ["g4320/"])
private noncomputable def m31 : Nat := certificateQuadGeo8R11PosZMask31
private noncomputable def m32 : Nat := certificateQuadGeo8R11PosZMask32
private noncomputable def m33 : Nat := certificateQuadGeo8R11PosZMask33
private noncomputable def m34 : Nat := certificateQuadGeo8R11PosZMask34
private noncomputable def m35 : Nat := certificateQuadGeo8R11PosZMask35
private noncomputable def m36 : Nat := certificateQuadGeo8R11PosZMask36
private noncomputable def m37 : Nat := certificateQuadGeo8R11PosZMask37
private noncomputable def m38 : Nat := certificateQuadGeo8R11PosZMask38
private noncomputable def m38c0 : Nat := certificateQuadGeo8R11PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo8R11PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo8R11PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo8R11PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo8R11PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo8R11PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo8R11PosZMask45
private noncomputable def m43c450 : Nat := certificateQuadGeo8R11PosZMask46
private noncomputable def m44 : Nat := certificateQuadGeo8R11PosZMask47
private noncomputable def m45 : Nat := certificateQuadGeo8R11PosZMask48
private noncomputable def m46 : Nat := certificateQuadGeo8R11PosZMask49
private noncomputable def m47 : Nat := certificateQuadGeo8R11PosZMask50
private noncomputable def m48 : Nat := certificateQuadGeo8R11PosZMask51
private noncomputable def m49 : Nat := certificateQuadGeo8R11PosZMask52
private noncomputable def m50 : Nat := certificateQuadGeo8R11PosZMask53
private noncomputable def m51 : Nat := certificateQuadGeo8R11PosZMask54
private noncomputable def m52 : Nat := certificateQuadGeo8R11PosZMask55
private noncomputable def m53 : Nat := certificateQuadGeo8R11PosZMask56
private noncomputable def m54 : Nat := certificateQuadGeo8R11PosZMask57
private noncomputable def m55 : Nat := certificateQuadGeo8R11PosZMask58
private noncomputable def m56 : Nat := certificateQuadGeo8R11PosZMask59
private noncomputable def m57 : Nat := certificateQuadGeo8R11PosZMask60
private noncomputable def m58 : Nat := certificateQuadGeo8R11PosZMask61
private noncomputable def m59 : Nat := certificateQuadGeo8R11PosZMask62
private noncomputable def m60 : Nat := certificateQuadGeo8R11PosZMask63
private noncomputable def m61 : Nat := certificateQuadGeo8R11PosZMask64
private noncomputable def m62 : Nat := certificateQuadGeo8R11PosZMask65
private noncomputable def m63 : Nat := certificateQuadGeo8R11PosZMask66
private noncomputable def m64 : Nat := certificateQuadGeo8R11PosZMask67
private noncomputable def m64c0 : Nat := certificateQuadGeo8R11PosZMask68
private noncomputable def m65 : Nat := certificateQuadGeo8R11PosZMask69
private noncomputable def m66 : Nat := certificateQuadGeo8R11PosZMask70
private noncomputable def m67 : Nat := certificateQuadGeo8R11PosZMask71
private noncomputable def m68 : Nat := certificateQuadGeo8R11PosZMask72
private noncomputable def m69 : Nat := certificateQuadGeo8R11PosZMask73
private noncomputable def m70 : Nat := certificateQuadGeo8R11PosZMask74
private noncomputable def m71 : Nat := certificateQuadGeo8R11PosZMask75
private noncomputable def m72 : Nat := certificateQuadGeo8R11PosZMask76
private noncomputable def m73 : Nat := certificateQuadGeo8R11PosZMask77
private noncomputable def m74 : Nat := certificateQuadGeo8R11PosZMask78
private noncomputable def m75 : Nat := certificateQuadGeo8R11PosZMask79
private noncomputable def m76 : Nat := certificateQuadGeo8R11PosZMask80
private noncomputable def m77 : Nat := certificateQuadGeo8R11PosZMask81
private noncomputable def m78 : Nat := certificateQuadGeo8R11PosZMask82
private noncomputable def m79 : Nat := certificateQuadGeo8R11PosZMask83
private noncomputable def m80 : Nat := certificateQuadGeo8R11PosZMask84
private noncomputable def m81 : Nat := certificateQuadGeo8R11PosZMask85
private noncomputable def m82 : Nat := certificateQuadGeo8R11PosZMask86
private noncomputable def m83 : Nat := certificateQuadGeo8R11PosZMask87
private noncomputable def m84 : Nat := certificateQuadGeo8R11PosZMask88

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [34326, 34387, 102995, 26619, 315671, 48217, 43573, 93973, 205422, 109171, 220081, 69731,
    103092, 27253, 150263, 242099, 293739, 104185, 46035, 525, 79083, 107025, 273, 208651, 26840,
    37647, 270382, 94414, 94446, 157869, 66891, 111555, 66346, 148640, 66335, 64044, 42934,
    107811, 104090, 247936, 34959, 125521, 100693, 42686, 27281, 282292, 93996, 299000, 79111,
    128533, 109191, 79216, 292402, 39097, 148677, 247729, 79388, 39184, 94696, 34843, 39497,
    79524, 136246, 115623, 104124, 369524, 308881, 52778, 272398, 189109, 43913, 205613, 35023,
    123177, 150731, 61790, 35130, 101114, 11812, 104231, 39435, 255577, 111838, 128508, 210887,
    64755, 64877, 52854, 80632, 266600, 158945, 79855, 10824, 39638, 112176, 61648, 266616, 11906,
    94933, 53971, 12289, 101201, 70832, 52879, 44069, 301778, 109416, 166232, 49403, 39181, 52658,
    104300, 312145, 68479, 129995, 37975, 286023, 280970, 300299, 64776, 80089, 104099, 63616,
    300255, 208776, 79513, 123204, 247821, 288024, 115908, 95557, 28052, 44661, 125707, 79621,
    71011, 105251, 27967, 35417, 27950, 43686, 163831, 196094, 80447, 205851, 70657, 35246, 12000,
    188391, 72792, 281640, 48608, 35979, 108378, 104756, 150612, 180815, 195660, 36235, 28621,
    104662, 13764, 101321, 187100, 127769, 81331, 96397, 255638, 107933, 80937, 327172, 104805,
    81136, 12799, 104681, 163106, 161870, 185789, 95746, 313160, 40009, 101792, 268543, 255676,
    65323, 240993, 105292, 2385, 147282, 355281, 255862, 266718, 12703, 209028, 228331, 236748,
    29465, 239628, 206276, 62171, 103576, 178240, 97476, 81162, 112998, 103605, 104842, 29591,
    125796, 104892, 112074, 82159, 62238, 127796, 176946, 268334, 346184, 66459, 13230, 243772,
    150076, 40735, 227821, 108402, 67459, 239705, 164575, 250342, 105456, 40866, 4135, 83418,
    181393, 255919, 255756, 73568, 162252, 105548, 244064, 105017, 170403, 105030, 64238, 247202,
    170964, 255833, 304881, 109884, 255846, 167553, 105754, 198160, 63450, 109032, 387373, 181514,
    56455, 319400, 178173, 271655, 105151, 17315, 109936, 98284, 176972, 137575, 149338, 61998,
    351037, 12638, 104633, 130387, 46780, 39912, 39692, 200097, 127756, 161444, 255903, 40041,
    14037, 81420, 82342, 39601, 220802, 82394, 272861, 65347, 243354, 43167, 111632, 125866,
    102132, 147738, 116504, 123749, 179517, 39795, 4292, 84747, 107485, 16877, 36495, 111648,
    67031, 402443, 164273, 351950, 272939, 137416, 65560, 181014, 110191, 209237, 130977, 255807,
    415010, 84910, 333757, 118117, 198241, 85729, 48942, 177947, 316567, 85771, 250689, 15600,
    190429, 370686, 85786, 132226, 144198, 132262, 137519, 171204, 261714, 98210, 236933, 40407,
    310278, 405085, 29140, 117155, 171047, 31728, 123817, 255987, 117187, 320720, 208950, 271668,
    113478, 56205, 186723, 140573, 123460, 137669, 294409, 105238, 107563, 84208, 208210, 116098,
    63644, 127050, 209044, 300308, 223227, 2193, 194103, 54465, 40097, 101863, 243779, 284743,
    123690, 17832, 195401, 31147, 194132, 143216, 341105, 195323, 170789, 137170, 107436, 170026,
    226635, 236818, 180969, 74404, 125895, 293266, 153265, 29997, 179533, 15352, 3217, 197670,
    197690, 248047, 126009, 241379, 108049, 17046, 190200, 255946, 194247, 180738, 280523, 110211,
    248655, 45567, 300545, 162367, 85150, 164376, 41231, 83936, 143607, 294945, 125003, 47099,
    239917, 117885, 208302, 117232, 162373, 38540, 109974, 63672, 256030, 223058, 388276, 29243,
    233970, 312932, 383028, 346823, 168952, 43333, 16380, 127693, 84300, 97246, 163966, 189979,
    36111, 82825]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [101722, 108387, 110048, 244215, 254976, 54970, 36387, 104947, 226602, 84421, 294513, 111390,
    109804, 273345, 365502, 177059, 84490, 261944, 127082, 84515, 277969, 242438, 256070, 218011,
    110140, 181667, 131800, 159262, 35725, 167447, 151940, 256003, 53194, 17622, 68797, 117322,
    295018, 161633, 206862, 86230, 268829, 144805, 118258, 118277, 118301, 171539, 141171, 419882,
    400405, 248683, 56568, 311725, 56615, 369400, 237305, 376148, 400603, 335767, 274075, 295401,
    427731, 191070, 248288, 313253, 429961, 419626, 230348, 256217, 105951, 258587, 145195,
    417832, 431460, 356894, 106034, 254538, 256266, 389122, 86576, 243229, 256287, 417070, 251231,
    242963, 409481, 139663, 408499, 235778, 425077, 19308, 106129, 242526, 392738, 256410, 86946,
    108534, 327573, 87041, 416365, 47260, 133565, 57128, 256431, 344644, 87149, 137988, 414099,
    373967, 393831, 98739, 350952, 256495, 106182, 330430, 106217, 256496, 256517, 422279, 395165,
    254760, 98826, 87492, 256550, 210821, 283152, 256570, 241164, 110604, 6737, 182741, 371891,
    107626, 20485, 245124, 138192, 428193, 87727, 141408, 207304, 20528, 41606, 389040, 309743,
    318109, 172222, 214193, 291749, 219159, 128034, 128066, 368701, 256645, 418381, 302776,
    420323, 431484, 119175, 88170, 154141, 256713, 256735, 88211, 75212, 110677, 253230, 119387,
    119411, 7214, 344990, 393099, 369026, 251667, 389074, 106292, 338536, 191873, 372877, 311812,
    21038, 245366, 38646, 418411, 346561, 119529, 32726, 296533, 21088, 37033, 382788, 358417,
    256816, 110758, 88608, 37084, 429322, 88683, 256915, 168997, 108592, 332574, 172702, 256940,
    44448, 412113, 256972, 401347, 380637, 380642, 334395, 328098, 376554, 414307, 289167, 409905,
    186794, 334007, 257020, 348382, 257030, 395323, 281720, 257087, 332728, 296692, 126657,
    257094, 323943, 245633, 99128, 383948, 418340, 173056, 264068, 89215, 119941, 290520, 59044,
    275689, 165230, 89326, 173204, 109096, 22310, 347186, 424658, 279947, 125045, 183777, 211282,
    203294, 219326, 234385, 210253, 89508, 340203, 249993, 257193, 285582, 75918, 366051, 22589,
    120285, 242581, 231879, 225166, 108151, 377711, 329783, 128134, 339086, 173410, 155186,
    399025, 102714, 385755, 424691, 22885, 220711, 120597, 215367, 162660, 257338, 257353, 328614,
    257360, 41907, 102745, 238180, 184136, 107669, 23224, 406891, 391908, 8738, 194926, 8797,
    120885, 188963, 400264, 8833, 286762, 410355, 417993, 240152, 374999, 76780, 163306, 413682,
    393224, 37188, 23473, 203485, 23502, 47632, 174014, 289420, 169036, 232009, 232057, 430751,
    174077, 381133, 90630, 358769, 211339, 203671, 376830, 249942, 162746, 264647, 60113, 23736,
    257507, 114628, 203838, 90914, 90937, 260436, 297430, 203864, 257536, 99749, 349664, 257553,
    106627, 418510, 400750, 384099, 184655, 257588, 394018, 178712, 307515, 349732, 417020,
    370296, 174491, 400212, 405584, 48409, 91344, 121540, 249240, 156493, 199163, 108213, 9588,
    257641, 24228, 378776, 257673, 370314, 249260, 91463, 374078, 257705, 349867, 257721, 216311,
    363420, 368100, 418519, 42158, 42196, 257849, 384766, 257862, 422769, 238700, 52006, 128416,
    92307, 298037, 278839, 382448, 255514, 257923, 92459, 246697, 257990, 122119, 258025, 122212,
    260510, 366615, 146582, 25434, 370424, 293437, 431796, 298206, 319944, 33899, 411752, 135034,
    240292, 265630, 258108, 260004, 378686, 122401, 61081, 282232, 359101, 366786, 350359, 308340,
    258147, 185387, 175242, 371077, 92949, 102934, 260039, 321652, 239140, 106854, 301532, 286626,
    139005, 217088, 258229, 372135, 239247, 258250, 122465, 354190, 405249, 373413, 280286]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat := [207905,240930,248186,242774,253520,343138]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [298909, 63083, 93943, 53385, 43541, 100613, 69617, 52553, 69636, 66769, 93930, 83, 34372,
    78792, 9992, 100649, 69676, 195211, 78952, 285428, 94240, 78900, 52698, 94230, 43609, 100656,
    94076, 205394, 104056, 10222, 169410, 69807, 27229, 106975, 78940, 123074, 34751, 104076,
    100841, 503, 34423, 38846, 10092, 107007, 38937, 94060, 38926, 69942, 107091, 79243, 112101,
    34796, 79785, 44616, 79057, 353, 195217, 270744, 79347, 45366, 35187, 187040, 94947, 300276,
    375421, 259173, 331048, 107795, 70591, 45225, 70502, 101646, 43962, 139319, 236080, 43851,
    49312, 79120, 311031, 287325, 70168, 70123, 10678, 44026, 112377, 150477, 94828, 80271, 37719,
    52915, 66974, 269883, 100862, 1646, 39885, 109450, 80219, 316927, 322193, 80480, 294014,
    11122, 39525, 142177, 198636, 101622, 107142, 54062, 267661, 96097, 101590, 150972, 70987,
    253601, 112255, 80026, 95064, 101743, 280459, 107355, 95313, 53872, 12326, 49634, 103240,
    40569, 208523, 158317, 236539, 150374, 104748, 80345, 44749, 97322, 80581, 80522, 1512,
    196125, 43750, 150632, 70637, 150484, 160870, 54101, 210971, 270878, 82857, 259376, 180490,
    101152, 81992, 206477, 151188, 200248, 82988, 229474, 236619, 187801, 227979, 196005, 1624,
    101580, 95365, 210946, 101018, 80451, 71039, 303704, 49971, 44097, 30748, 254470, 357748,
    104586, 200014, 136641, 43008, 111368, 104819, 113013, 294187, 151453, 103639, 104870, 54329,
    177032, 49685, 82005, 104905, 2231, 180831, 178014, 152171, 96736, 102060, 351906, 56386,
    166349, 117736, 84812, 105048, 159371, 201310, 261633, 159420, 15539, 369348, 84934, 178319,
    244339, 4750, 105709, 189361, 195702, 105128, 83685, 144286, 395571, 85161, 190260, 304958,
    105804, 84195, 240522, 249612, 153645, 98413, 151060, 196135, 101609, 79983, 37915, 138744,
    96163, 80675, 314955, 354414, 111902, 81882, 177952, 46341, 50035, 82911, 359711, 379762,
    167306, 217959, 351044, 82409, 235739, 48358, 95916, 125246, 54956, 130221, 105350, 73156,
    105368, 13398, 180847, 72252, 101964, 294530, 193717, 169984, 73362, 82595, 131853, 279639,
    3089, 84684, 189854, 82611, 250462, 254714, 164636, 83554, 109594, 126237, 40332, 260303,
    255331, 67218, 170876, 105592, 84819, 229547, 67294, 105676, 105680, 85706, 83637, 113365,
    84981, 259753, 252902, 322366, 30274, 221426, 85806, 85132, 15815, 110300, 190483, 267715,
    181536, 109927, 83900, 351019, 153482, 62474, 261863, 29202, 346801, 38074, 153029, 117937,
    259625, 128977, 97251, 208978, 145115, 211208, 182173, 110464, 106086, 254736, 399665, 271026,
    263038, 110537, 87161, 271725, 102457, 182534, 333844, 141290, 106195, 359780, 296139, 191526,
    274753, 172156, 87760, 87814, 377359, 88030, 274994, 154124, 106277, 354085, 88272, 75269,
    186089, 283397, 21177, 345091, 154659, 58738, 119737, 326760, 404417, 325089, 264165, 411478,
    51518, 259318, 347179, 162637, 120166, 106447, 106474, 192538, 299708, 324212, 198040, 76364,
    243018, 259462, 90372, 367898, 366317, 168141, 358798, 260453, 91007, 405175, 187677, 260468,
    397772, 91332, 287165, 265015, 174532, 178739, 44529, 187025, 189088, 92537, 165603, 279744,
    216903, 92812, 92819, 111142, 292786, 216996, 25639, 333419, 279822, 382522, 405631, 102950,
    315558]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [48459, 43791, 545, 340020, 63095, 78805, 108737, 94006, 45740, 94154, 43706, 104280, 64168,
    104137, 107905, 95837, 38812, 140013, 48158, 39363, 95624, 79769, 311009, 94325, 26716, 12267,
    114898, 299048, 317581, 178089, 27246, 78975, 42846, 45349, 103272, 43877, 95481, 80617,
    101065, 95142, 109989, 107123, 104165, 111575, 96246, 71580, 13678, 151119, 28895, 315007,
    190217, 110281, 218434, 69789, 43718, 70042, 1767, 196098, 49620, 12027, 1703, 39658, 43814,
    189128, 27462, 260163, 62194, 344034, 116237, 4082, 167336, 38399, 73168, 109780, 72289,
    17912, 72438, 73542, 284904, 161015, 177432, 83887, 55394, 47119, 248241, 182208, 430573,
    110554, 19848, 118669, 335247, 171995, 287750, 119198, 119206, 88998, 257233, 89852, 411901,
    9579, 359493, 260512, 135133, 108238]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [340020, 129142, 111551, 34674, 48809, 63095, 78805, 108737, 63150, 94006, 100826, 78876, 205,
    277846, 94154, 48144, 104280, 64168, 107905, 95837, 38812, 94597, 35855, 104137, 259571,
    334907, 44572, 101001, 48597, 95624, 299048, 79769, 96246, 97454, 27246, 78975, 94272, 94325,
    70042, 43877, 195838, 95142, 12027, 49995, 236148, 62194, 13678, 151119, 312216, 84306, 69789,
    126928, 1648, 1703, 1735, 260163, 127728, 116237, 253907, 164015, 13899, 95765, 151347, 4082,
    315007, 167336, 14987, 109780, 72289, 159224, 72438, 73542, 130880, 14487, 268696, 110246,
    110281, 111664, 15860, 83887, 55394, 69432, 267217, 248241, 143730, 6509, 19848, 245072,
    133955, 251514, 171995, 287750, 119198, 119206, 89852, 307441, 44516, 412316, 359493, 260512,
    333368, 363608, 107756, 108238, 280721]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [13, 48459, 78779, 43791, 545, 27157, 94161, 107023, 10133, 104210, 39040, 43706, 43718, 114898,
    95837, 140013, 104282, 124916, 107123, 107905, 311009, 108737, 29262, 48597, 38988, 178089,
    151119, 42846, 45349, 43877, 150854, 195345, 11699, 27462, 12756, 28895, 108841, 218434,
    83959, 166436, 169406, 53936, 80617, 196098, 44085, 109989, 1703, 39658, 271377, 12267, 43814,
    189128, 243323, 82924, 73168, 109780, 73233, 112732, 17912, 72438, 74445, 73542, 170355,
    130880, 153290, 194257, 161994, 177432, 190539, 139545, 85833, 182208, 118669, 335247, 287750,
    119206, 183178, 21157, 376642, 257237, 68043, 289686, 166755]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [13, 26698, 43791, 27157, 94161, 48809, 26787, 78805, 107023, 125497, 79040, 107173, 64168,
    111551, 43718, 94006, 94154, 126928, 48144, 95624, 124916, 94325, 43706, 29262, 38988, 317581,
    259571, 178089, 48597, 12027, 97454, 151119, 28895, 29135, 169406, 80617, 1767, 196098,
    109989, 12267, 243323, 260163, 62194, 116237, 253907, 13899, 340893, 4082, 109780, 74445,
    73542, 170355, 255930, 130880, 153290, 250497, 110246, 312216, 110281, 111664, 83887, 55394,
    190539, 143730, 182208, 6509, 430573, 19848, 118669, 245072, 335247, 251514, 172135, 88998,
    89852, 184544, 68043]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [13, 63061, 48137, 63083, 43541, 52553, 83, 93930, 34372, 78790, 9992, 48809, 78944, 195211,
    104056, 34751, 94230, 100656, 26787, 129142, 78900, 161245, 52698, 100826, 94077, 503, 340020,
    125497, 169410, 100789, 10413, 123084, 107089, 111551, 94325, 69942, 10222, 34674, 69807,
    205394, 34796, 112101, 48144, 38902, 38926, 38937, 63150, 100841, 10418, 94006, 353, 64149,
    78975, 259221, 331048, 48597, 1646, 169406, 79265, 115523, 63956, 126928, 79120, 42700, 42949,
    10833, 125614, 125542, 27427, 43962, 42665, 104271, 79253, 109363, 104210, 150477, 80271,
    259173, 10738, 95196, 94828, 259571, 103303, 94568, 64168, 35855, 97306, 80581, 140312,
    299048, 94095, 80345, 294014, 43900, 101001, 44749, 80522, 53872, 198636, 1001, 104748, 54062,
    95313, 35965, 196125, 142177, 300276, 208190, 101646, 210971, 158317, 163978, 179355, 70591,
    45225, 10940, 44048, 150632, 187040, 253601, 80026, 252769, 95712, 250649, 50440, 116237,
    80480, 103280, 95140, 12027, 138744, 369328, 111573, 270878, 103593, 2568, 123320, 81198,
    113013, 221499, 253907, 81984, 54329, 200248, 97871, 395571, 109958, 69432, 1288, 1624, 1512,
    101580, 151060, 101590, 101609, 79975, 303704, 111333, 66422, 80675, 62194, 80778, 69418,
    354414, 111368, 310211, 250218, 310187, 71237, 13678, 81923, 46803, 103639, 49685, 95765,
    104905, 102060, 258464, 3089, 82611, 105513, 116963, 278177, 65500, 255331, 142402, 105709,
    252900, 85132, 110281, 85163, 15815, 111664, 310904, 304958, 55394, 190539, 82796, 84203,
    5272, 249612, 98413, 84306, 40538, 193496, 196135, 71039, 1240, 40569, 357748, 96163, 116608,
    316107, 208994, 243142, 117962, 325018, 110006, 127728, 321995, 177956, 84377, 13899, 402520,
    206477, 82911, 404027, 82005, 95782, 255721, 4082, 243812, 237109, 233873, 261914, 131681,
    117548, 294530, 159224, 193717, 170010, 83339, 73379, 160980, 73450, 73476, 300344, 180980,
    111934, 181417, 18005, 254714, 164636, 418593, 262112, 130880, 140828, 84819, 310504, 159371,
    201310, 369348, 84934, 126291, 178340, 105128, 189888, 259753, 108450, 30274, 85093, 85119,
    85806, 312216, 30328, 110300, 85220, 83900, 175989, 317627, 250707, 111692, 105804, 171135,
    200670, 158363, 103861, 18161, 385437, 363981, 240522, 267217, 259781, 86250, 113791, 237253,
    18596, 118458, 250981, 432035, 230358, 270455, 110468, 254736, 369692, 6509, 235793, 6642,
    422262, 271725, 333844, 19848, 126527, 398305, 344689, 141290, 245072, 133955, 171995, 296139,
    172135, 274753, 224557, 263672, 416401, 433435, 433132, 306293, 245301, 88272, 75269, 110726,
    199035, 355963, 312506, 256897, 433030, 259208, 385611, 183500, 313812, 21885, 58738, 231559,
    404417, 406097, 154718, 411478, 119983, 124230, 155019, 259916, 283702, 340210, 120166,
    275796, 103943, 195762, 89852, 198040, 76364, 110925, 76454, 111084, 349790, 44516, 412316,
    257684, 77173, 340791, 193305]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [93943, 298909, 66769, 63095, 27229, 100649, 107007, 78805, 69789, 34423, 79243, 79039, 94240,
    205, 94060, 79347, 109450, 49312, 70009, 79785, 96097, 112255, 104137, 44616, 35187, 95064,
    208523, 70168, 100862, 97322, 158235, 101077, 49971, 103240, 279280, 108769, 80219, 45271,
    81174, 101166, 107355, 43609, 34625, 43877, 267661, 70987, 1703, 12344, 136641, 97454, 46315,
    294187, 82988, 229474, 94154, 103272, 1560, 80101, 80496, 70502, 12326, 150972, 210946, 80451,
    101622, 95664, 1735, 49995, 260163, 12782, 104819, 304193, 81882, 151453, 104870, 50035,
    164015, 71745, 96377, 2231, 359707, 40805, 101964, 96736, 405419, 73362, 83318, 351906, 84684,
    126237, 67218, 229547, 105676, 83637, 15539, 189884, 98192, 178202, 351019, 62468, 103840,
    84170, 346801, 97251, 113900, 106086, 399665, 415955, 271026, 311473, 263038, 86982, 19408,
    359780, 191526, 87760, 106255, 119198, 119206, 367755, 154659, 162637, 324212, 90372, 187677,
    260468]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [160674, 78816, 63095, 48170, 37560, 78805, 310429, 34646, 208660, 69789, 79057, 161803, 69961,
    79039, 70009, 53524, 79347, 79465, 79785, 220763, 94272, 136257, 79923, 254349, 97333, 109450,
    104570, 34625, 205, 26891, 53602, 100862, 107109, 96097, 104137, 103208, 46315, 395, 267661,
    80496, 158235, 101077, 150972, 28676, 95664, 1735, 64025, 103240, 279280, 109623, 12344,
    136662, 142934, 250636, 71212, 177265, 338084, 82988, 170763, 103780, 107162, 189884, 405275,
    29135, 200717, 123482, 97251, 103272, 1560, 1767, 12326, 43948, 80451, 95532, 49995, 45271,
    308922, 40592, 54210, 285492, 12782, 304193, 96377, 280928, 229474, 340893, 40805, 273384,
    405419, 83318, 325281, 102102, 162180, 84684, 55022, 126237, 117788, 126267, 229547, 181480,
    15549, 132186, 148799, 15683, 153380, 98192, 144291, 294679, 47132, 29203, 103840, 284921,
    118160, 271425, 116607, 415955, 263038, 86982, 260179, 410724, 119206, 183240, 245470, 367755,
    251964, 192072, 255276, 275933, 324212, 393308]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [93943, 26698, 298909, 34915, 27229, 48465, 161803, 43718, 100649, 109450, 43609, 94240, 107023,
    107007, 94295, 79243, 78805, 79347, 270744, 79785, 78982, 26891, 61628, 80219, 44616, 61603,
    107795, 28106, 208523, 34423, 34591, 70168, 35187, 97322, 28266, 124620, 112255, 95064,
    101152, 82988, 94060, 100862, 158235, 70987, 80451, 101622, 52906, 254470, 294187, 29135,
    200610, 5100, 200717, 97251, 44026, 12233, 1767, 70502, 12326, 150972, 70637, 112377, 11890,
    82808, 260163, 200014, 136662, 143049, 104819, 250636, 46315, 81882, 104870, 2231, 359711,
    340893, 83002, 96736, 169998, 65395, 351906, 84684, 55022, 250462, 73644, 126237, 67218,
    137314, 229547, 105676, 341138, 15549, 250497, 267715, 31693, 178202, 351019, 132579, 139537,
    84170, 346801, 303078, 106086, 399665, 141202, 271026, 263038, 19408, 331363, 260118, 359780,
    191526, 87760, 110620, 154659, 172912, 162637, 243018, 393308, 91328]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26698, 126921, 298909, 160674, 48170, 48465, 37564, 310429, 79057, 34574, 34915, 43609, 34646,
    100649, 161803, 107007, 94295, 70009, 78982, 69961, 266408, 95664, 104570, 107795, 104137,
    205, 26891, 147126, 70168, 254349, 254470, 101166, 82988, 80496, 12233, 158909, 101077, 28106,
    70987, 28266, 48249, 82808, 124953, 12344, 177265, 170763, 107162, 189876, 200610, 5100,
    200717, 123482, 97251, 199716, 300354, 1767, 43948, 208241, 95532, 1735, 279280, 308922,
    81711, 136662, 143049, 325770, 250636, 96377, 198518, 340893, 405419, 55022, 175939, 137314,
    15549, 17069, 250497, 244339, 55216, 300683, 148799, 15683, 153380, 29135, 294679, 47132,
    62468, 252956, 139537, 346801, 118160, 132778, 116607, 141202, 323132, 19408, 331363, 245470,
    251964, 192072, 339924, 255276, 252169, 173626, 328638, 393308, 69585]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [13, 298909, 93943, 43541, 63083, 26698, 26649, 93930, 69636, 78779, 34372, 9992, 78792, 52698,
    78900, 100649, 78823, 285428, 48465, 94240, 94230, 27157, 27229, 100656, 94161, 43609, 44725,
    94077, 205394, 34751, 503, 43791, 175718, 94295, 139841, 43718, 38883, 112101, 266449, 39277,
    107007, 38926, 43706, 49312, 353, 169406, 100841, 37811, 270744, 43851, 44616, 123074, 94060,
    94947, 198458, 45366, 44006, 109450, 260690, 178915, 34423, 79253, 222494, 61628, 104210,
    266500, 43962, 10485, 287325, 35187, 101646, 34591, 53471, 107795, 248822, 112377, 187040,
    150523, 27204, 27616, 279266, 45217, 208523, 311031, 100862, 52906, 39040, 259173, 80481,
    12307, 45234, 136937, 38988, 147435, 112255, 112034, 40569, 160870, 150854, 28106, 52888,
    124916, 11699, 95514, 101622, 250057, 280459, 150374, 53936, 29262, 11122, 40538, 80522,
    39525, 46120, 1512, 195345, 44085, 70987, 28266, 150632, 44784, 37915, 95064, 170634, 35462,
    270878, 178089, 2568, 304193, 101152, 84367, 28895, 331629, 56101, 181536, 139545, 73965,
    356712, 249612, 178426, 80345, 1288, 28533, 112540, 101018, 43750, 112320, 38124, 49971,
    12267, 125662, 150484, 66422, 254470, 104586, 259376, 43022, 180490, 1972, 163976, 12810,
    13743, 294187, 299383, 253907, 223575, 196171, 104870, 81310, 49685, 167069, 82926, 83056,
    95588, 311175, 109594, 250497, 4750, 105699, 113438, 15815, 111664, 29135, 178202, 175989,
    190539, 200610, 31829, 199988, 5294, 149406, 180761, 44032, 97322, 1624, 1767, 151060, 95140,
    109989, 303704, 44097, 13433, 96163, 116608, 170659, 29476, 269656, 66408, 142132, 136662,
    357342, 111368, 111902, 104819, 250636, 67358, 35341, 179314, 113013, 177952, 299448, 65309,
    180831, 44211, 178014, 73233, 101964, 96736, 193717, 351060, 179093, 107405, 291656, 170010,
    300112, 243846, 17940, 40234, 143329, 351906, 73476, 288194, 74445, 50808, 3173, 170355,
    164636, 255930, 15271, 166349, 153290, 43198, 286258, 337883, 67237, 31450, 41146, 341138,
    194257, 15539, 113365, 178319, 244339, 142402, 84983, 189361, 284904, 161994, 200548, 83685,
    43273, 221426, 249791, 109927, 177452, 351019, 317627, 132579, 123843, 16086, 104723, 102323,
    152963, 346801, 85482, 153029, 117937, 128977, 182175, 56827, 182208, 254736, 141202, 323109,
    271026, 19408, 148199, 19750, 271725, 182534, 333844, 57377, 295975, 213860, 335247, 415385,
    237851, 191526, 287582, 271140, 87760, 153764, 106255, 119121, 390898, 323645, 154124, 245264,
    106277, 354085, 186089, 283397, 21157, 326454, 245599, 115313, 154659, 257006, 326760, 172912,
    360696, 51518, 404450, 177718, 120021, 376642, 173316, 363218, 385732, 221321, 243018, 391890,
    177765, 259462, 418933, 90510, 68043, 163678, 177799, 405175, 184586, 246277, 397772, 287165,
    193260, 433379, 178737, 347760, 350647, 44529, 187025, 405448, 174701, 189088]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [69617, 48459, 66769, 199399, 83, 311009, 26787, 69676, 127366, 104056, 27044, 266363, 79785,
    108737, 169411, 142034, 150477, 101743, 10416, 140013, 39885, 114898, 268148, 80332, 69807,
    331048, 70591, 54062, 150972, 300276, 45349, 66974, 101609, 79959, 198636, 80451, 293964,
    107142, 12756, 103639, 81992, 151119, 206477, 82005, 108841, 82988, 16822, 190260, 98343,
    240522, 97251, 294014, 95492, 12150, 129970, 95227, 196125, 43814, 13476, 236539, 186678,
    17912, 131853, 84684, 343409, 250462, 83554, 67488, 84812, 201308, 395571, 110300, 281620,
    190483, 267715, 227979, 83959, 16098, 259625, 152122, 98413, 208978, 106084, 399665, 309592,
    141290, 370776, 405889, 88030, 345091, 338858, 404417, 22301, 106474, 76364, 367898, 23277,
    366296, 387522, 184544, 91375]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [63057, 66769, 48809, 83, 52553, 35183, 26787, 78952, 104056, 287966, 79785, 27044, 100789,
    125497, 169410, 111551, 126928, 140013, 10738, 150477, 317581, 37719, 61603, 10416, 70591,
    69807, 26891, 79040, 79120, 331048, 338039, 54062, 70502, 150972, 94828, 80332, 196098,
    142177, 300276, 101609, 12027, 198636, 80451, 71039, 107142, 210971, 250218, 116237, 103639,
    81992, 54329, 206477, 82005, 82988, 98343, 240522, 294014, 196125, 196135, 80026, 176836,
    200014, 136641, 13708, 72901, 96658, 82611, 250462, 130880, 84812, 159371, 201310, 151866,
    105128, 395571, 110300, 281620, 181147, 190483, 267715, 227979, 152980, 5100, 103861, 200717,
    259625, 223518, 303078, 98413, 211208, 106084, 399665, 309592, 344689, 141290, 296139, 57823,
    405889, 417165, 245324, 75269, 404417, 22301, 22596, 76364, 367898, 23277, 184544, 91375,
    340402]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [63057, 37548, 260648, 199399, 142034, 266363, 34677, 69959, 34566, 107173, 272237, 268023,
    169411, 140013, 142767, 150477, 27470, 108784, 10416, 79040, 49356, 114898, 150454, 80332,
    54010, 27694, 163719, 42626, 338039, 79959, 293964, 268148, 104477, 66974, 101611, 115719,
    108841, 82988, 16822, 187541, 282603, 98343, 220445, 84256, 253598, 95492, 12150, 129970,
    39851, 196125, 70637, 53688, 221448, 13476, 123547, 169874, 81174, 13708, 249723, 198210,
    169644, 12965, 343409, 97999, 166382, 56003, 152764, 256109, 105766, 395571, 187120, 190483,
    178391, 5100, 200717, 262407, 355355, 259625, 223518, 17757, 152122, 98413, 399665, 182482,
    145782, 318021, 177990, 291731, 417165, 258760, 245324, 390913, 53228, 350578, 106474, 120730,
    367898, 23277, 176504, 366296, 387522, 184544, 350343]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [63057, 37548, 48809, 199399, 26787, 311009, 10405, 266363, 272237, 34566, 27044, 208660,
    139298, 300354, 169410, 61603, 140013, 95664, 268148, 163719, 10416, 331048, 150394, 10738,
    70591, 114898, 317581, 268023, 26891, 79040, 44547, 80332, 176836, 54010, 54329, 111551,
    44687, 42650, 39851, 272161, 44151, 108841, 98343, 95492, 101611, 12027, 208241, 63222,
    221448, 13476, 222045, 62194, 13708, 325742, 12965, 130880, 105582, 201308, 105680, 148799,
    395571, 262189, 15855, 110300, 17402, 178391, 16098, 5010, 5100, 200717, 262407, 223518,
    282715, 98413, 211208, 20265, 20375, 405889, 417165, 258761, 245324, 7298, 89529, 350578,
    23277, 366296, 384248, 340402]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 298909, 48137, 63057, 26698, 78779, 9992, 34372, 48809, 100649, 35183, 52698, 195211,
    78900, 48465, 37564, 107023, 26787, 94161, 100656, 45189, 169410, 94077, 43718, 10413, 69807,
    43791, 111551, 26891, 42764, 123074, 44725, 126928, 61603, 79057, 69902, 125497, 34591,
    100789, 128567, 100841, 78982, 112103, 107007, 169406, 287966, 44616, 270744, 258387, 331048,
    94295, 79324, 53471, 109363, 150523, 43962, 317581, 10870, 104210, 11890, 63222, 287325,
    266408, 266855, 61628, 112255, 169557, 109328, 79040, 10738, 28245, 111845, 95664, 142771,
    243529, 259571, 70168, 107795, 115434, 70591, 300354, 124916, 71039, 199716, 294014, 39851,
    140312, 101611, 42512, 44687, 158909, 28106, 142177, 44085, 28266, 48249, 163719, 80345,
    64168, 44048, 101580, 70987, 199784, 208241, 125662, 163978, 13708, 101166, 116237, 29262,
    1288, 97339, 95140, 147435, 254470, 112406, 247111, 259734, 103593, 67358, 310187, 253907,
    196171, 104870, 81984, 54329, 28893, 340061, 71338, 359983, 424243, 249612, 35855, 136937,
    115877, 12027, 112320, 124620, 193949, 375262, 243621, 29476, 269636, 1972, 250218, 303928,
    179314, 280909, 113015, 116259, 178930, 13899, 280459, 404027, 74445, 55022, 109594, 56386,
    255331, 137314, 132080, 31450, 244105, 15549, 250497, 144108, 300683, 397874, 153355, 148799,
    153380, 85161, 262189, 15815, 15855, 30328, 85220, 181147, 29135, 31693, 38464, 117867,
    190539, 200610, 98355, 171248, 5100, 346801, 363981, 200717, 16268, 117937, 356712, 98413,
    70711, 1767, 101586, 13433, 63339, 243142, 147335, 299336, 80690, 142837, 254673, 180336,
    196500, 62194, 80778, 136662, 138776, 325770, 250636, 179359, 108013, 198210, 208894, 255700,
    299448, 2254, 65009, 180831, 178014, 16494, 72331, 193717, 137203, 170010, 97829, 258464,
    116899, 244265, 362072, 351906, 73476, 124741, 82611, 170355, 164636, 255930, 175939, 153282,
    14462, 187801, 286258, 337883, 84819, 408615, 244339, 181084, 152682, 110246, 65641, 82711,
    15683, 85085, 15709, 362132, 111664, 249777, 252915, 177468, 118155, 317627, 132579, 47132,
    111692, 16086, 139545, 73947, 164796, 152963, 178810, 131378, 3621, 38074, 267231, 282715,
    211208, 206929, 148812, 19408, 6478, 344689, 227089, 57465, 312353, 263419, 20375, 296157,
    191526, 287582, 44428, 346869, 300983, 263672, 292215, 74994, 408898, 433435, 256678, 154124,
    251632, 389953, 433122, 258761, 245324, 326002, 428710, 21157, 385508, 88507, 199035, 390298,
    245470, 380585, 119675, 259208, 88783, 7677, 176414, 339924, 416907, 258854, 183496, 258873,
    245599, 115313, 154659, 406827, 401415, 231559, 203051, 275720, 43440, 315397, 359449, 332771,
    275796, 303010, 106524, 283813, 379572, 173580, 336385, 418933, 120737, 257415, 280611,
    276246, 51730, 361084, 246277, 210455, 385003, 42040, 404571, 384248, 340402]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [63083, 93943, 43541, 83, 52553, 69636, 93930, 94240, 94230, 503, 34423, 161803, 27157, 27229,
    104056, 43851, 161245, 94060, 48144, 79253, 94947, 43609, 109450, 205394, 38926, 94006, 10485,
    10418, 79120, 64149, 259173, 35187, 34796, 94325, 53936, 11699, 38988, 101646, 94828, 353,
    150374, 95313, 45225, 97306, 97322, 1512, 195345, 70502, 198636, 198478, 95064, 208523,
    250649, 103639, 100826, 34751, 43706, 100862, 80480, 54062, 53872, 1624, 150972, 300276,
    150632, 52906, 112377, 187040, 40569, 210971, 2568, 81190, 294187, 49685, 310904, 178202,
    304958, 5272, 28471, 43900, 40538, 48597, 39525, 196125, 49634, 196135, 43750, 79975, 303704,
    208190, 37915, 111333, 80026, 176836, 160870, 66422, 200014, 270878, 69418, 111368, 111902,
    104819, 402520, 206477, 82911, 96658, 159224, 96736, 291656, 262112, 84812, 67218, 201310,
    142402, 395571, 55394, 175989, 31829, 153029, 97251, 182173, 254736, 141202, 323109, 271026,
    333844, 331363, 141290, 296139, 87760, 32667, 106255, 312506, 58738, 404417, 172912, 154718,
    51518, 162637, 173316, 76364, 243018, 259462, 367898, 397772]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [63083, 126921, 83, 43541, 52553, 94230, 78944, 161803, 503, 43609, 124484, 129142, 310429,
    78790, 48170, 161245, 37572, 64149, 34574, 259221, 27427, 150477, 38926, 94006, 104570,
    205394, 34646, 38937, 107089, 109387, 94325, 63150, 10418, 48144, 94828, 34796, 34751, 42560,
    353, 259173, 42949, 300276, 115523, 45225, 12233, 198636, 187040, 40569, 176836, 12344,
    250649, 100826, 78975, 79120, 103280, 54062, 95313, 97306, 80522, 53872, 79975, 210971,
    103639, 71745, 82926, 170763, 142402, 310904, 132778, 94095, 43900, 254349, 40538, 48597,
    1624, 196135, 286846, 11494, 43948, 303704, 1240, 80916, 124953, 270878, 69418, 127728,
    354414, 50440, 81923, 159057, 49685, 206477, 82911, 198518, 95782, 36317, 50533, 117548,
    159224, 343682, 83339, 65395, 97871, 418593, 262112, 113231, 40346, 17069, 126291, 189888,
    395571, 46638, 304958, 55394, 250707, 194308, 171135, 200670, 109615, 385437, 182173, 141202,
    424259, 333844, 141290, 194637, 133965, 296139, 172135, 106255, 402126, 402144, 110726,
    312506, 433030, 391782, 275770, 340210, 110925, 328638, 187322, 179856, 9639]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [48111, 43541, 63083, 94230, 69636, 43609, 199377, 26649, 27157, 37548, 124484, 27229, 43851,
    205394, 266500, 37572, 10485, 34646, 10416, 26759, 34423, 266449, 353, 259173, 11494, 11699,
    220763, 34751, 34574, 44547, 101646, 176836, 208523, 311031, 248563, 95313, 12307, 35187,
    195345, 43750, 243549, 270878, 82926, 54866, 50533, 27204, 279266, 53936, 42729, 40538, 97322,
    39525, 150854, 52888, 272161, 38988, 37915, 187040, 66422, 221448, 65309, 351060, 212280,
    129356, 162275, 82683, 142402, 56083, 395571, 31829, 5010, 262407, 5272, 182208, 323109,
    133965, 385732, 243018, 110925, 187322, 23277, 361160, 397772]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [48111, 26649, 129142, 37548, 124484, 199377, 27157, 310429, 43851, 63150, 48821, 210868, 34646,
    34743, 266449, 94006, 236396, 48170, 10485, 64485, 115406, 34574, 48144, 64149, 53538, 147147,
    243163, 220763, 100826, 34796, 44547, 53936, 103280, 35107, 66391, 95313, 43900, 42729, 11030,
    286846, 38988, 176836, 243549, 304172, 210971, 82926, 46843, 249520, 319517, 129961, 12233,
    28324, 140020, 11494, 43750, 205687, 272161, 109623, 38186, 69418, 127742, 198518, 236538,
    187758, 343378, 118008, 82648, 418593, 310227, 262112, 152574, 113365, 15566, 82683, 189888,
    395570, 303282, 55394, 31829, 5010, 141026, 159554, 132778, 262407, 74109, 400685, 323098,
    424259, 6480, 32217, 20310, 394306, 133965, 296139, 243018, 110925, 328638, 23277, 417662,
    23433, 334059, 121140, 333103, 361160, 179856, 388718]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [13, 126921, 66869, 48137, 63061, 195211, 160674, 78790, 83, 48170, 37560, 220081, 100826,
    48821, 109171, 129142, 242099, 103092, 161803, 100693, 125497, 310429, 38863, 93988, 109191,
    193346, 107089, 94367, 126928, 63150, 111551, 26891, 123084, 38926, 10413, 61613, 79057,
    42682, 94006, 64149, 34915, 79367, 125187, 210868, 79186, 311041, 369524, 292402, 42949,
    208660, 79299, 111299, 42700, 53602, 63989, 180219, 189109, 340020, 303873, 53538, 94482,
    180232, 279280, 250112, 11355, 109328, 104570, 109387, 259571, 125662, 112269, 157976, 160871,
    280970, 180265, 45992, 10418, 61758, 49857, 12120, 199208, 43760, 140045, 109416, 68479,
    129995, 70720, 61646, 104210, 101037, 360388, 43900, 95381, 53759, 104597, 208241, 103280,
    104528, 95532, 103303, 199716, 64755, 196135, 1288, 123187, 95140, 95275, 115916, 205687,
    39638, 300354, 48597, 101018, 43948, 37975, 266600, 101609, 115812, 112370, 150731, 254349,
    43686, 124918, 64168, 266855, 151060, 12638, 254673, 181239, 2477, 1917, 101139, 29465,
    136662, 127769, 82179, 62283, 101385, 54440, 35417, 35995, 150900, 136450, 149119, 382674,
    250134, 109623, 40592, 127030, 322514, 239772, 210971, 81065, 139072, 61871, 242021, 39912,
    110006, 143049, 69418, 126991, 13678, 13691, 113013, 250236, 116259, 243718, 250300, 95581,
    167030, 248208, 198518, 189237, 39729, 95782, 343378, 82171, 267004, 82201, 101398, 169738,
    43071, 35600, 29758, 340893, 4049, 44211, 123285, 12344, 104651, 196500, 127728, 123564,
    354414, 103593, 304193, 95712, 250218, 280909, 377319, 54273, 250649, 116237, 250252, 158497,
    402520, 331629, 299205, 82926, 40013, 112689, 101792, 240430, 103347, 226810, 115987, 222200,
    15000, 53039, 96700, 273345, 239676, 123697, 46897, 127080, 250425, 147701, 170026, 97829,
    83318, 250342, 147736, 212727, 195435, 65111, 65148, 248229, 124741, 82611, 152433, 97999,
    310227, 65500, 113231, 340082, 144060, 73789, 312194, 294840, 241379, 80690, 250636, 14741,
    67358, 123592, 67134, 280443, 126078, 253624, 197601, 104892, 384881, 2834, 151328, 290129,
    127567, 95884, 185926, 43128, 95948, 170763, 117510, 84476, 147660, 294530, 282541, 126106,
    102012, 97743, 242438, 83219, 167447, 107449, 406967, 65395, 160980, 105007, 16702, 83418,
    130781, 84669, 55022, 139463, 223034, 205992, 105017, 402443, 16907, 286258, 4391, 137314,
    239717, 140450, 159371, 181467, 339901, 249520, 67294, 17046, 72654, 250489, 186029, 209277,
    144108, 247212, 137456, 161995, 286859, 177973, 189888, 50216, 250537, 15600, 252900, 85786,
    3428, 153355, 151940, 83760, 201371, 68766, 15709, 69084, 244112, 310904, 83933, 55394,
    320679, 190539, 244136, 250707, 30397, 206117, 139545, 327357, 69257, 248027, 250563, 200670,
    14681, 68778, 123460, 363981, 132778, 16228, 285440, 131499, 282471, 50341, 241445, 240514,
    123507, 116607, 124809, 217828, 322750, 131650, 131673, 143856, 309021, 195416, 126151, 96858,
    74445, 125269, 171154, 126197, 250473, 180682, 377899, 288312, 149961, 250377, 125972, 181004,
    49194, 131024, 178327, 178348, 194281, 105128, 316567, 250691, 140882, 82711, 148799, 304557,
    15649, 362132, 36723, 98210, 181147, 29135, 405085, 178208, 116547, 125007, 144372, 64243,
    123433, 84019, 131312, 140977, 256011, 132686, 149971, 218156, 29203, 250598, 158363, 68797,
    164430, 385437, 137669, 123482, 85517, 85564, 150124, 354971, 267217, 181762, 111445, 85991,
    110371, 41391, 141135, 375303, 250873, 86058, 250895, 250902, 250921, 118239, 18439, 291377,
    305153, 378879, 18462, 383063, 137838]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [250959, 86250, 248663, 56568, 335742, 421032, 123993, 118438, 144933, 243206, 285554, 86442,
    145009, 56724, 65808, 223815, 47236, 56775, 408702, 251017, 251024, 244560, 251045, 392813,
    237486, 249016, 106017, 365671, 417832, 63528, 18990, 368370, 293106, 138908, 400685, 416829,
    86671, 251152, 213380, 355523, 274268, 305406, 417070, 256308, 201942, 267281, 323098, 399695,
    110489, 19195, 323132, 148124, 387614, 249648, 191150, 270630, 251258, 6408, 392738, 108532,
    19439, 145635, 19546, 369742, 110520, 305609, 362717, 19758, 213650, 330994, 333844, 394530,
    344689, 251358, 334932, 244970, 407986, 19974, 87331, 242032, 312353, 202505, 332130, 402551,
    251414, 271065, 374214, 365778, 87492, 251445, 424105, 237833, 222110, 354445, 57665, 251503,
    431174, 296139, 251525, 214040, 253112, 299635, 38608, 296178, 245124, 357596, 381931, 405336,
    408108, 323444, 352558, 230907, 153752, 377332, 32667, 291749, 87891, 129235, 397948, 418175,
    312463, 253159, 323628, 349167, 433435, 251626, 362888, 306252, 338455, 433122, 301035,
    172470, 256757, 245333, 381972, 88374, 191910, 251737, 127168, 110726, 88389, 7323, 251751,
    119540, 417906, 88439, 253303, 417924, 58240, 110758, 21208, 251780, 231281, 176350, 251881,
    154395, 426167, 251896, 251919, 88681, 332523, 251964, 387785, 21533, 251983, 251989, 330484,
    210109, 393128, 306425, 419322, 391782, 380637, 423276, 245520, 416907, 270525, 412132,
    194823, 220267, 154552, 21885, 252169, 336245, 187927, 394805, 178545, 198274, 331505, 311878,
    275933, 411058, 363251, 324179, 237936, 352960, 392818, 364830, 155306, 237995, 128208,
    129052, 225280, 416615, 90018, 381097, 238105, 241611, 8444, 173721, 110959, 417959, 76454,
    240127, 418968, 303423, 328638, 241648, 342067, 292704, 241673, 168073, 348120, 110966, 23323,
    8801, 120901, 210285, 198055, 286762, 334059, 69142, 120995, 76780, 381116, 23473, 184301,
    23502, 192862, 198077, 241807, 76940, 396386, 369050, 421213, 399188, 418004, 41975, 121140,
    276292, 339348, 247520, 393308, 246241, 91094, 397239, 418506, 102879, 320539, 207760, 396447,
    60434, 349732, 398403, 156475, 331440, 401628, 412316, 347732, 314305, 249260, 431270, 340338,
    366468, 315626, 372111, 339623, 392419, 248519, 340402]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [34387, 34326, 43573, 48809, 48217, 94133, 94230, 208504, 205422, 78816, 35181, 525, 195234,
    150263, 69731, 34646, 161245, 94095, 104185, 78975, 115388, 52698, 78944, 27005, 69942, 34796,
    100789, 69807, 64646, 169406, 94325, 48144, 37572, 94446, 63956, 282292, 79113, 147126, 395,
    42934, 66335, 103257, 247729, 103132, 115523, 53524, 220763, 205, 136257, 331048, 94933,
    95196, 104137, 10993, 10738, 80496, 45979, 150477, 94828, 42665, 69961, 79513, 142172, 123204,
    176836, 288024, 109482, 28676, 286846, 79621, 95203, 107895, 11812, 123177, 101580, 12027,
    80447, 115738, 63630, 111333, 226508, 94672, 916, 169410, 140312, 97333, 44048, 158909, 95664,
    303704, 150632, 253601, 112176, 66346, 242122, 35023, 294014, 64785, 80563, 44741, 10940,
    101077, 70832, 142177, 80380, 71039, 79983, 80026, 189979, 195838, 43913, 1767, 105251,
    158932, 205851, 1735, 80961, 208210, 243142, 228331, 300375, 229474, 54062, 80089, 101001,
    44661, 101590, 61811, 1240, 272539, 208994, 270878, 62194, 30823, 50440, 54296, 104856,
    255381, 40041, 127789, 29698, 95856, 81420, 320690, 273384, 116953, 44898, 103498, 115751,
    64877, 39382, 80632, 105317, 357748, 104587, 2385, 198342, 316107, 148723, 375438, 81017,
    294157, 247111, 327172, 117962, 54210, 248903, 272606, 81092, 123309, 348636, 81162, 228093,
    28621, 104842, 304679, 253907, 294219, 161444, 81984, 177265, 161870, 95746, 404027, 82005,
    82042, 96410, 62238, 2254, 55661, 65323, 346184, 14117, 82307, 103780, 73308, 151628, 159224,
    194132, 389144, 102102, 102133, 46460, 4135, 162180, 73470, 72455, 116963, 175939, 65224,
    197651, 164302, 311634, 198241, 84934, 85729, 200523, 236908, 189876, 109032, 50282, 61983,
    176972, 109958, 85536, 70591, 80480, 53967, 80345, 97306, 12297, 101203, 35238, 1512, 61790,
    80918, 62127, 123276, 104633, 209028, 325018, 12782, 178240, 80802, 12799, 226573, 117395,
    111414, 81914, 101321, 103639, 54329, 96377, 4082, 195401, 142328, 96668, 50630, 111390,
    109804, 237109, 131681, 84484, 117548, 131741, 102122, 109583, 116504, 40866, 53092, 130795,
    126191, 111934, 85669, 170354, 164636, 262112, 144013, 236717, 16877, 130880, 105030, 255331,
    272939, 30044, 105606, 84819, 126267, 197672, 49001, 149258, 46978, 105680, 118117, 126291,
    73901, 48938, 177947, 105709, 4813, 364436, 300656, 143508, 140480, 259753, 132186, 65641,
    83738, 181125, 85132, 103801, 395571, 319345, 30328, 85220, 330368, 98284, 205783, 62443,
    253565, 252956, 137571, 69432, 105217, 17598, 194308, 109615, 144537, 17622, 18161, 36835,
    105238, 84203, 5272, 30681, 350933, 74126, 84300, 97232, 84306, 305124, 390375, 181889,
    300762, 262587, 409816, 118297, 285523, 110416, 98650, 327560, 5746, 211208, 5938, 365662,
    145195, 243379, 209746, 424259, 263038, 86982, 38598, 416365, 182435, 249673, 398305, 145858,
    320880, 57403, 102490, 124112, 142559, 316290, 133955, 32514, 172135, 128999, 127978, 309743,
    214193, 346869, 153787, 338364, 341634, 416401, 6975, 251585, 338429, 167788, 110677, 245301,
    379543, 75305, 418411, 44967, 352776, 183240, 358417, 183271, 347890, 245470, 296676, 254821,
    359399, 172772, 345205, 183496, 255276, 347031, 254851, 328429, 377711, 424376, 120432,
    110925, 299753, 8411, 349415, 238180, 353057, 241646, 316507, 307124, 65983, 417662, 417993,
    374999, 360927, 399903, 428033, 192893, 232057, 174077, 381133, 49050, 333111, 111084, 99844,
    121491, 297699, 257684, 9743, 9790]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, -1, 4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [93973, 43541, 102995, 34372, 52553, 78902, 104056, 42560, 10222, 157869, 69789, 112101, 34674,
    107811, 70009, 38937, 79253, 1646, 104099, 208651, 27281, 100841, 353, 142066, 293197, 79388,
    128549, 45271, 79087, 94272, 79120, 79265, 103272, 39545, 43962, 39097, 79465, 260805, 179219,
    94568, 1001, 80468, 79855, 103576, 163106, 180980, 94102, 94700, 95313, 40538, 185755, 49995,
    187040, 158945, 82808, 299175, 252769, 83339, 97871, 181417, 142402, 34625, 205394, 79923,
    1560, 52854, 45294, 300276, 52879, 111845, 44069, 71011, 80675, 64133, 285492, 80778, 142934,
    158975, 259710, 81198, 71654, 104681, 49685, 185789, 82911, 13022, 14899, 3089, 293266,
    117788, 190425, 190510, 17315, 200610, 126040, 294679, 16115, 84147, 63672, 29243, 181209,
    43335, 271425, 237253, 18592, 432035, 356894, 32210, 133565, 295898, 260179, 103893, 6737,
    119206, 119455, 88333, 355963, 192072, 76364, 90048, 340791, 404612, 69585]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, -1, 8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [9944]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, -3, 8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [93973, 43541, 102995, 34372, 52553, 78900, 94295, 104056, 42560, 100656, 157869, 112101, 34674,
    124484, 38937, 1646, 46035, 107811, 70009, 27281, 104090, 100841, 353, 142066, 10863, 79384,
    10870, 11494, 208651, 79120, 39545, 136351, 48249, 79855, 100649, 79087, 160756, 12233, 1001,
    254470, 103576, 163106, 180980, 94696, 95313, 40538, 72792, 198636, 185755, 158945, 80468,
    124953, 83339, 181417, 302644, 40346, 200689, 53971, 44602, 45225, 52854, 140020, 52879,
    210946, 44069, 71011, 187040, 82808, 80675, 64133, 300308, 54831, 254902, 49685, 185789,
    82911, 299448, 38290, 105513, 15549, 250497, 190425, 15683, 164681, 17315, 200610, 63676,
    3621, 29243, 181209, 43335, 171539, 237253, 389122, 19408, 133565, 133904, 241164, 251514,
    171964, 87910, 254147, 256657, 88170, 21480, 192072, 289339, 276704, 9639, 69585]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, -1, 8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [102995, 63121, 125516, 94295, 161389, 79170, 34625, 235275, 236396, 227852, 27784, 123056,
    107811, 1646, 124484, 107777, 39545, 128549, 45271, 64485, 142066, 10863, 79384, 10870,
    266578, 63294, 100649, 48237, 34768, 193422, 160756, 94700, 129961, 54067, 112552, 43751,
    331601, 68671, 38290, 180980, 79000, 94102, 44602, 150807, 12233, 72792, 28709, 142771,
    136351, 114829, 222564, 124554, 2459, 299175, 368892, 303943, 294188, 83333, 302644, 357815,
    117077, 147514, 200689, 35192, 377868, 30718, 95125, 1111, 140020, 210946, 28280, 267706,
    142934, 54831, 158975, 229310, 104662, 327250, 371377, 13022, 63369, 2258, 280471, 164500,
    256088, 180872, 176110, 302338, 130694, 244249, 236650, 116924, 223384, 179497, 40346, 239876,
    149232, 140464, 320124, 241023, 126044, 3621, 233970, 124796, 62064, 56670, 352215, 410093,
    230556, 145603, 381805, 318043, 20136, 133904, 241164, 87771, 254147, 341726, 330195, 119206,
    126649, 365913, 154381, 41786, 354540, 309960, 358657, 23437, 403593, 165489, 276704, 62815,
    276735, 281282, 69585]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, -3, 8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [43573, 48809, 100649, 63121, 94133, 310120, 68218, 35181, 78816, 34625, 69731, 125516, 150263,
    235275, 525, 252732, 161245, 27784, 27005, 94095, 125129, 94295, 107777, 78975, 69942, 104185,
    64646, 79170, 69807, 100789, 125530, 26727, 123056, 34796, 205, 27488, 236396, 249490, 395,
    79000, 48144, 79113, 115523, 660, 125589, 128549, 403195, 541, 94273, 136257, 53524, 161399,
    104137, 43956, 66335, 10863, 10870, 226508, 94828, 69961, 94102, 331601, 11860, 220763,
    142066, 193422, 158119, 227852, 158027, 176836, 288024, 268052, 161821, 79384, 109482, 54067,
    28676, 11069, 124501, 34768, 142172, 229058, 79621, 217624, 111333, 80026, 916, 94700, 242122,
    136298, 63630, 95203, 300185, 123177, 95481, 266578, 64785, 63294, 199755, 112552, 188391,
    125781, 95664, 303704, 150632, 142771, 94446, 54062, 195838, 80496, 95125, 140020, 61811,
    105251, 71039, 79983, 136351, 253601, 114829, 35431, 68671, 66477, 80480, 272045, 35192,
    101001, 80563, 30718, 42650, 35107, 80380, 12027, 43751, 61720, 158932, 80963, 124554, 127050,
    357484, 302509, 54210, 248903, 300375, 228093, 28621, 405402, 35515, 253907, 54296, 104856,
    233627, 82005, 109709, 2258, 55664, 292889, 29698, 50542, 167150, 85669, 302644, 70591, 53967,
    103498, 108357, 70702, 115751, 44602, 43913, 1569, 44657, 101203, 140312, 1111, 108811, 61790,
    210946, 169591, 28280, 1735, 316107, 243142, 95705, 116140, 114941, 327172, 267706, 81092,
    12782, 142934, 259710, 125727, 123309, 368892, 303943, 104662, 37944, 294188, 81914, 101321,
    29587, 81984, 109689, 371377, 270909, 164440, 55661, 243604, 229474, 128804, 196075, 65317,
    95870, 130557, 143183, 164500, 84453, 117532, 167438, 159224, 302338, 130694, 405419, 278119,
    187161, 104985, 244249, 83333, 102133, 143366, 125285, 116963, 126230, 65224, 117765, 84847,
    197651, 3267, 197698, 55188, 117077, 236908, 67060, 189876, 143508, 132186, 65641, 109032,
    147514, 50282, 424242, 126044, 30372, 105238, 350933, 97246, 84306, 97306, 377868, 64877,
    95493, 96138, 63309, 112608, 241200, 247111, 117962, 325018, 62194, 136646, 12408, 54831,
    158975, 226573, 108385, 50440, 177265, 158519, 54329, 313160, 13022, 96425, 63369, 95804,
    338084, 242413, 169927, 40094, 71932, 226602, 96668, 280471, 343340, 103780, 237109, 320690,
    73308, 176110, 117999, 143910, 159246, 151661, 196548, 236650, 102110, 300478, 116924, 53092,
    74462, 73508, 241252, 170855, 129209, 170354, 262112, 144013, 16877, 240761, 180693, 239876,
    72550, 84819, 15425, 197672, 110180, 115133, 338265, 65598, 190189, 367388, 367296, 149232,
    149258, 188512, 105680, 118119, 73901, 48938, 4813, 300656, 140464, 140480, 144175, 136873,
    83738, 266817, 30328, 330368, 140505, 241023, 185887, 98284, 205783, 47099, 125436, 273586,
    253565, 252948, 149332, 62492, 132691, 69432, 105217, 117304, 137641, 144537, 30552, 124796,
    228075, 36835, 84203, 16284, 227881, 84250, 107573, 97231, 62064, 273808, 126422, 171364,
    408631, 181889, 270226, 392152, 383192, 196763, 262587, 409816, 98650, 352215, 171654, 133260,
    408681, 18776, 290358, 243379, 213341, 255064, 410093, 69291, 145466, 263038, 38598, 391666,
    145603, 381358, 145767, 398305, 318043, 20136, 102490, 427665, 194641, 142559, 133965, 253132,
    127978, 432932, 350561, 159682, 362832, 254147, 291097, 341726, 338429, 330195, 167788, 75225,
    129279, 119429, 255172, 271179, 126649, 275122, 44967, 352776, 316393, 258796, 183240, 7378,
    32939, 254821, 336195, 253395, 41786, 255254, 183525, 255276, 21902, 120294]
private theorem eq28c0 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, -3, 4) (1, 1, 0)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [328429, 120371, 247919, 354240, 424376, 120432, 361271, 420928, 178560, 326113, 309960, 241632,
    316507, 76646, 90475, 65983, 417662, 377985, 23437, 399903, 428033, 356370, 232057, 215689,
    349695, 246338, 346431, 91279, 403593, 121491, 380935, 165489, 174516, 336776, 276704, 257684,
    9743, 9764, 9790, 103983, 232531, 60674, 414603, 385019, 395486]
private theorem eq28c450 : m28c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, -3, 4) (1, 1,
  0) c28c450 = m28 := by decide +kernel
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, -3, 4) (1, 1, 0)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat := [9944]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, -5, 8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [9944]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (7, -7, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [34326, 103077, 64464, 161389, 115406, 64485, 52552, 124484, 115388, 34646, 42538, 27114,
    107811, 70183, 169406, 48237, 78982, 66346, 79324, 331048, 112151, 80164, 37573, 95196, 34967,
    53724, 236729, 282292, 53469, 53841, 12233, 101580, 158909, 1648, 80447, 1240, 115738, 369108,
    94673, 205664, 11812, 189979, 38290, 294014, 150807, 10940, 101077, 208210, 327195, 95746,
    82042, 239781, 40041, 371546, 178837, 239805, 30923, 346184, 82307, 180872, 163190, 73470,
    112494, 116953, 357815, 61983, 160756, 129961, 42729, 44048, 142177, 180282, 2385, 149047,
    189992, 81715, 321426, 161870, 404027, 322714, 2254, 142328, 102122, 351906, 179497, 164636,
    339709, 15415, 4557, 46978, 200523, 85059, 181125, 38495, 3621, 335687, 138865, 30681, 112879,
    113702, 190816, 110416, 137897, 241494, 293131, 146223, 172135, 128999, 346869, 224499,
    309758, 75285, 58142, 278334, 75372, 358417, 359407, 418879, 220696, 354540, 353057, 186548,
    340606]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, -5, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [48111, 34348, 49227, 103077, 34646, 42538, 69752, 64464, 129717, 66975, 94560, 136234, 43630,
    157836, 147160, 189441, 112151, 272399, 34657, 61591, 27114, 48237, 402494, 104551, 78982,
    160756, 106974, 37573, 12233, 67007, 53708, 236729, 53834, 282187, 53841, 1124, 158087,
    107962, 125766, 61807, 125207, 104451, 64714, 178126, 371546, 38294, 163190, 170397, 136922,
    226462, 100750, 294014, 129961, 70771, 10940, 129943, 142177, 52868, 176013, 2385, 149047,
    2411, 321426, 239781, 322714, 62224, 2254, 239807, 137059, 127301, 131865, 112494, 241344,
    84782, 339709, 4459, 200523, 315105, 66856, 61983, 117090, 312228, 38495, 322251, 16073,
    105205, 322856, 335687, 30600, 138865, 206213, 132812, 113702, 137897, 293131, 98794, 20183,
    195910, 207155, 251514, 146223, 220696, 354540, 22770, 409099, 186548, 358657, 59990, 340606,
    403649, 340364]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (5, -7, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [102995, 34387, 34326, 43573, 26698, 48809, 100649, 48465, 161389, 111820, 205422, 124484,
    195234, 150263, 115406, 161245, 34646, 94295, 42538, 52698, 34796, 69807, 100789, 78982,
    64485, 299000, 10346, 104090, 48144, 107811, 34574, 66335, 236396, 94446, 147126, 109262,
    331048, 109274, 27894, 247729, 10863, 220763, 79324, 79384, 10870, 272398, 169406, 109482,
    79513, 94700, 150523, 42665, 94759, 11812, 160756, 34768, 53790, 63630, 222564, 94828, 11593,
    35023, 101580, 54067, 28247, 12027, 136349, 114829, 248822, 123177, 44741, 158909, 112552,
    11494, 105251, 142771, 11898, 53967, 129961, 150807, 44687, 80380, 43751, 71039, 95664,
    103498, 112275, 140312, 1767, 123204, 210946, 72792, 80447, 254468, 82808, 189979, 12668,
    54296, 38290, 53971, 44657, 70785, 44048, 140020, 142177, 111845, 96138, 61811, 205851,
    147435, 284679, 243142, 30823, 235521, 50440, 253907, 29587, 13000, 272471, 198568, 2254,
    14037, 81420, 178014, 302644, 28486, 294014, 44602, 80089, 97306, 12297, 12233, 52854, 288034,
    35107, 188391, 28709, 105292, 327172, 269636, 62194, 81162, 302525, 104842, 37944, 81984,
    54329, 161870, 404027, 299448, 40041, 96488, 180872, 73308, 117660, 228379, 73424, 180969,
    73470, 179497, 392837, 84747, 236717, 175939, 153282, 281041, 65509, 137311, 255331, 15549,
    44898, 113358, 250497, 200523, 181084, 236279, 109032, 181125, 61983, 103799, 190468, 310278,
    424242, 137575, 200689, 335687, 42729, 28326, 316107, 189652, 54831, 96278, 12799, 1972,
    108387, 101321, 67363, 161444, 13899, 185789, 359983, 4082, 310744, 170742, 142328, 72267,
    44868, 237109, 256088, 101964, 159224, 194132, 236790, 228354, 151661, 244036, 104985, 243354,
    129348, 116504, 56325, 128691, 223384, 351906, 4292, 162252, 110165, 144003, 40346, 179533,
    50948, 357815, 84819, 197651, 197672, 149258, 73901, 144093, 82683, 167553, 83738, 132226,
    15683, 85085, 159535, 117090, 330368, 249777, 137535, 343467, 241023, 16015, 47097, 208302,
    252956, 228428, 105217, 18156, 63676, 3621, 5100, 74109, 161633, 168686, 112879, 97232,
    268829, 118258, 287686, 400405, 394462, 311725, 213092, 237333, 56666, 352215, 213223, 433441,
    211208, 243379, 209746, 149577, 344417, 239988, 424259, 19422, 230556, 416365, 47260, 145603,
    254058, 350952, 416278, 381805, 57486, 20136, 376382, 241164, 245072, 133965, 251514, 325900,
    32514, 167674, 248351, 128999, 361450, 214193, 346869, 254147, 418120, 88170, 293708, 110677,
    306293, 337513, 58166, 32726, 358417, 338691, 254192, 406005, 359407, 183496, 347031, 120309,
    377711, 194872, 354540, 22806, 379572, 238085, 225314, 238180, 165907, 316507, 238358, 238389,
    45694, 173947, 404516, 358657, 417662, 23437, 280611, 163306, 207544, 349664, 333103, 246232,
    246279, 289628, 24049, 384136, 346431, 403593, 405584, 44516, 276704, 62815, 9639, 348326,
    63565, 69585, 395482]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, -1, 4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [34372, 93973, 48217, 78900, 94133, 42560, 78944, 104185, 43718, 27005, 112101, 94230, 157869,
    205, 35183, 48237, 64646, 100656, 79000, 37572, 78975, 107007, 94095, 46035, 125521, 282292,
    395, 100841, 107795, 48249, 208651, 79113, 353, 266408, 10993, 61710, 79983, 79087, 115523,
    70168, 169557, 286023, 79855, 27281, 69942, 66346, 79120, 10738, 45225, 80496, 80026, 176836,
    288024, 103576, 525, 136257, 94933, 242122, 40538, 80632, 97339, 101077, 52879, 44069, 185755,
    1240, 334907, 80918, 2459, 228331, 247111, 270878, 28621, 177265, 82042, 55661, 346184,
    109583, 40866, 72455, 65224, 152558, 69432, 54062, 115751, 43913, 64877, 64785, 39382, 101201,
    70832, 61790, 28676, 286846, 303704, 35462, 96163, 325018, 300308, 272606, 325770, 226573,
    304679, 96377, 49685, 62238, 65323, 82307, 16494, 117548, 193717, 4135, 126191, 111934, 16877,
    65560, 46978, 105680, 369348, 311634, 118117, 113365, 126291, 164681, 30328, 46638, 31693,
    17315, 98284, 205783, 200610, 176972, 253565, 109958, 194308, 109615, 38074, 105238, 5272,
    389122, 182435, 194637, 172135, 127978, 389942, 21079, 312506, 120556, 110925, 309960, 361084,
    49050, 312598, 99844]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, -1, 8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [48217, 63121, 94133, 78816, 235275, 69731, 27005, 107777, 27784, 34625, 104185, 252748, 252732,
    205, 35181, 79170, 48237, 64646, 45897, 79000, 125129, 79113, 123056, 27114, 80496, 104137,
    64714, 94095, 69942, 39290, 115523, 10755, 53724, 78975, 94273, 136257, 136298, 395, 66346,
    79983, 35431, 226508, 288024, 68671, 157836, 142066, 242122, 80563, 79621, 158932, 28280,
    176836, 2459, 300375, 405402, 294188, 178126, 95870, 525, 282292, 272045, 35192, 61710, 53841,
    30718, 142172, 28676, 1735, 1240, 35443, 124554, 208210, 228331, 247111, 28621, 177265,
    127789, 371546, 55661, 30923, 169927, 82307, 109583, 65224, 117077, 236908, 30232, 266817,
    126044, 69432, 54062, 128624, 115751, 377868, 43913, 64877, 64785, 95125, 61790, 125781,
    63309, 303704, 149047, 54210, 325018, 248903, 12408, 158975, 123309, 348636, 226573, 303943,
    304679, 158519, 125253, 96377, 96668, 343340, 164500, 117549, 302338, 102102, 53092, 126191,
    30003, 84847, 149232, 46978, 255946, 311634, 118119, 126291, 4813, 189876, 140480, 136873,
    132186, 46638, 98284, 205783, 176972, 38495, 253565, 270962, 124796, 105238, 5273, 30681,
    62064, 98650, 244619, 38598, 182435, 318043, 118882, 356729, 172135, 127978, 338360, 291097,
    341726, 167788, 119429, 255172, 58142, 275122, 365913, 44967, 183240, 315361, 328429, 22742,
    309960, 192676, 65983, 174077, 33626, 47735, 121491, 276735]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, -3, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [48111, 34378, 78779, 93975, 63121, 48217, 37548, 44725, 9992, 27157, 43791, 43851, 48526,
    46035, 44547, 364356, 79111, 43718, 48237, 147147, 157836, 39290, 107795, 10992, 61710,
    208651, 34591, 11030, 44069, 68671, 525, 169410, 53936, 29285, 247111, 61890, 79083, 282292,
    29262, 64877, 52879, 28266, 288024, 334907, 149047, 228331, 82910, 46843, 40866, 62320,
    395570, 346801, 5273, 125521, 35192, 377868, 43913, 64785, 286846, 63309, 38988, 28280,
    176836, 243549, 96163, 1876, 180770, 243621, 304172, 206276, 325770, 62238, 131741, 220555,
    4135, 3179, 65203, 65560, 46988, 85161, 31693, 303282, 17315, 98284, 200610, 176972, 5010,
    131378, 249612, 315782, 6480, 318043, 20216, 124112, 394306, 296157, 182814, 172135, 192676,
    174077, 396219, 9588, 179856, 186309, 347789]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, -1, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [100631, 78779, 63121, 9992, 169425, 285623, 43791, 27005, 43714, 26727, 252748, 48237, 37573,
    64644, 271, 79000, 125129, 48526, 27114, 79404, 253593, 261015, 104137, 364356, 44547, 95300,
    79352, 10755, 199755, 43956, 395, 157836, 39290, 107795, 61710, 226508, 64714, 575, 10715,
    272045, 1111, 125766, 29285, 34591, 53658, 53936, 29262, 299009, 243549, 176935, 266734,
    68671, 46828, 142066, 104205, 64660, 377868, 53845, 80563, 11829, 125781, 63309, 28280, 1876,
    149047, 300375, 82910, 46843, 55661, 220555, 40866, 62320, 66856, 322856, 16329, 5273, 248863,
    128624, 115751, 35192, 64785, 136937, 158087, 70833, 61786, 334907, 142999, 96163, 97352,
    81711, 12408, 325770, 123309, 226573, 303943, 96377, 71780, 95767, 68435, 62224, 164500,
    179079, 74367, 31152, 117549, 302338, 278109, 118041, 65124, 3179, 65203, 30003, 149232,
    46988, 311634, 136873, 30232, 132186, 31693, 303282, 200610, 62448, 132691, 17567, 270962,
    30552, 249608, 62064, 315782, 317297, 6480, 38598, 133690, 416861, 318043, 327666, 20216,
    118882, 182814, 362740, 20596, 32593, 127978, 389942, 291097, 291792, 360577, 58142, 278334,
    365913, 278365, 176414, 315361, 418098, 306502, 22742, 192676, 396219, 59990, 33626, 47735,
    9588, 276735, 347789]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, -3, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38c0 : List Nat :=
  [102995, 43575, 100649, 63121, 78836, 68218, 111820, 34625, 49227, 235275, 64485, 115406,
    161245, 252732, 125129, 27005, 94295, 27114, 42538, 34646, 252748, 64646, 78982, 103077,
    34796, 271, 64464, 26727, 48237, 10346, 123056, 160756, 205, 79000, 37573, 48144, 27856,
    45897, 236396, 45983, 129744, 109262, 125589, 112151, 266423, 249490, 39290, 10863, 79404,
    43956, 364356, 94273, 10435, 66335, 79384, 403195, 104137, 107811, 10870, 161399, 10755,
    136386, 94759, 64714, 220763, 402494, 10715, 11069, 80117, 226508, 53724, 11860, 104551,
    222564, 80249, 177921, 157836, 142066, 94700, 125781, 227852, 94798, 136298, 63616, 61591,
    136351, 253601, 114829, 106974, 34768, 272045, 158087, 125766, 28247, 43751, 142771, 11898,
    176935, 103492, 44657, 158119, 199755, 112552, 115942, 61807, 104104, 53967, 294014, 53790,
    53845, 64785, 101203, 142177, 28676, 210946, 28280, 44825, 300375, 197618, 243604, 38290,
    64660, 129961, 35192, 195838, 101001, 282187, 80563, 42650, 54067, 61790, 11829, 142804,
    61811, 63309, 2411, 124554, 236729, 54210, 269636, 286195, 46326, 303943, 29587, 178126,
    68671, 68435, 62224, 371546, 2254, 239807, 30923, 54462, 169927, 14117, 128624, 115751, 44602,
    95481, 61710, 12233, 30718, 70785, 140020, 35107, 27527, 67007, 95664, 284679, 149047, 127050,
    54752, 170151, 197578, 248903, 12782, 321426, 158975, 123309, 252768, 266734, 103605, 50440,
    104662, 37944, 101321, 206384, 69029, 223211, 67138, 268290, 212166, 39978, 371377, 239781,
    109709, 55661, 116364, 50542, 16401, 167150, 124707, 17891, 131865, 118041, 65124, 126191,
    170855, 302644, 110165, 170397, 41055, 281041, 339709, 357815, 151767, 84847, 197651, 252799,
    65598, 149232, 149258, 229601, 67060, 143508, 132186, 304537, 147514, 66856, 61983, 117090,
    424242, 16015, 152923, 126044, 132691, 322856, 335687, 334916, 28486, 70702, 42729, 377868,
    53834, 28326, 136937, 260872, 1111, 108811, 129943, 96130, 2385, 316107, 220792, 189992,
    112608, 241200, 252806, 325018, 101288, 320459, 12408, 54831, 226573, 327159, 71637, 163908,
    201601, 125253, 96377, 95767, 109689, 13022, 237086, 164440, 95804, 71861, 65017, 292889,
    130557, 140635, 397528, 343340, 44868, 164500, 179079, 124688, 74367, 101964, 105403, 117549,
    393647, 228253, 236790, 163190, 405419, 151661, 104985, 117660, 228379, 244249, 236650, 65389,
    73424, 129356, 291362, 56325, 223384, 351906, 140741, 143366, 112494, 72433, 241252, 4293,
    140794, 54613, 144013, 365437, 153301, 30003, 153319, 240761, 113255, 62318, 15425, 117015,
    110180, 115133, 5485, 159377, 16996, 158782, 311634, 73901, 144093, 137449, 48938, 300656,
    131115, 140480, 136873, 30232, 315105, 131213, 103801, 83824, 330368, 137535, 140505, 241023,
    47099, 46642, 38495, 253565, 35782, 149332, 97134, 139165, 63792, 137641, 144537, 30552,
    124796, 252986, 383028, 227881, 138865, 74109, 5273, 249608, 107573, 62064, 357869, 335726,
    118268, 137897, 223800, 317297, 69498, 133430, 86774, 141244, 145466, 368386, 6480, 38598,
    416365, 145603, 253068, 6580, 254058, 334701, 293131, 133690, 318043, 20136, 20183, 148838,
    207155, 118882, 251514, 32514, 182814, 389503, 354793, 253132, 167674, 153664, 127978, 338308,
    432932, 361456, 389942, 224499, 291097, 351218, 306177, 75102, 341726, 258745, 253228, 224797,
    58142, 313656, 278334, 67774, 365913, 278365, 32743, 281141, 358417, 256816, 165048, 75630,
    346666, 338691, 214483, 315361, 359407, 402462, 306460, 220244, 337526, 183525, 231879,
    231892, 120309, 354540, 238085]
private theorem eq38c0 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, -3, 4) (1, 1, 0)
  c38c0 = m38c0 := by decide +kernel
private noncomputable def c38c450 : List Nat :=
  [178617, 394828, 309960, 120721, 23130, 241632, 316507, 238358, 238389, 203393, 414861, 187007,
    358657, 23437, 353259, 207544, 215689, 59990, 33626, 47750, 91279, 121464, 380935, 340606,
    60565, 336776, 276704, 9639, 433344, 204283, 420154, 404604, 232531, 347789, 24516]
private theorem eq38c450 : m38c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, -3, 4) (1, 1,
  0) c38c450 = m38 := by decide +kernel
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, -3, 4) (1, 1, 0)
  (c38c0 ++ c38c450) = m38 := (fastChain eq38c0 eq38c450)
private noncomputable def c39 : List Nat :=
  [26698, 48809, 34326, 34387, 78816, 125516, 94133, 104185, 161389, 150263, 124484, 69807,
    107777, 125530, 94095, 78975, 331048, 115523, 109482, 109274, 331601, 39321, 169406, 100789,
    300185, 242122, 101580, 71039, 311071, 11812, 27784, 129717, 94446, 53658, 79324, 248822,
    150807, 72792, 124501, 94828, 176836, 916, 28621, 54296, 104856, 35181, 79170, 266578, 142172,
    140312, 123204, 80380, 79621, 80447, 79983, 369462, 254468, 243142, 405402, 81984, 177265,
    65323, 95870, 117077, 65641, 109032, 97232, 395, 54062, 123177, 97307, 80496, 64877, 63294,
    158909, 12027, 188391, 105251, 247111, 142934, 368892, 253907, 404027, 313160, 270909, 229474,
    178014, 142328, 96668, 280471, 177076, 176110, 159224, 278119, 102102, 73470, 53092, 179497,
    125285, 170354, 65509, 239876, 50948, 84819, 197672, 118119, 200523, 236908, 4813, 140464,
    144175, 181125, 205783, 69432, 3621, 105238, 112879, 110416, 98650, 213223, 243379, 19422,
    47260, 415262, 381805, 195910, 194641, 142559, 241164, 128999, 346869, 309758, 275122, 306502,
    328429, 220696, 120371, 404516, 428033, 346431, 121491, 165489, 417508, 395486]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, -5, 8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [48111, 100631, 34348, 48809, 94133, 260270, 125516, 43630, 10031, 69807, 727, 575, 311071,
    39321, 94095, 66975, 189441, 125530, 136234, 53658, 242122, 111333, 79848, 129717, 29285, 916,
    46828, 101408, 79170, 34930, 266578, 95125, 140312, 1124, 107962, 79621, 124501, 369462,
    243142, 95705, 142934, 261182, 128804, 118119, 147556, 16329, 322686, 35181, 54062, 142172,
    63294, 52868, 189543, 169591, 168468, 334907, 198498, 116130, 13582, 82910, 270909, 167085,
    36427, 103776, 84453, 131740, 190061, 73508, 84782, 180658, 117765, 4459, 117077, 200523,
    144175, 30328, 312228, 205783, 273586, 181735, 140555, 136922, 105238, 131508, 223495, 30600,
    54751, 133190, 144998, 18678, 213463, 404194, 47260, 381358, 142559, 146223, 433724, 328429,
    220696, 22770, 409099, 186548, 349695, 346431, 121491, 165489, 329064, 364267, 9764, 340364]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (3, -7, 8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [111284, 78779, 100631, 48809, 34326, 34387, 124484, 69786, 48465, 43630, 301752, 48526, 285623,
    79170, 27894, 10031, 34574, 331048, 49546, 169406, 129717, 575, 175764, 248863, 29285, 395,
    79352, 253593, 35023, 101580, 79848, 44547, 53658, 79324, 71039, 11812, 13717, 46828, 46988,
    104205, 248822, 35082, 140312, 80380, 12027, 80447, 187047, 243549, 254468, 81002, 243142,
    281648, 261182, 46843, 167085, 178014, 74513, 44908, 147556, 16329, 10460, 53971, 97307,
    261035, 261015, 123204, 1655, 105251, 27820, 334907, 189582, 253907, 177024, 82910, 176956,
    104924, 72267, 73470, 153247, 179497, 188502, 50948, 377579, 197672, 367296, 62320, 200523,
    98068, 181084, 140464, 262151, 233678, 181125, 17567, 63676, 3621, 322686, 237333, 262663,
    19422, 47260, 415262, 327666, 241164, 325900, 231030, 7093, 214471, 88487, 7408, 254173,
    21475, 176414, 362995, 418098, 306502, 237915, 225314, 8645, 45694, 120924, 404516, 59949,
    329064, 108215, 204241, 361192]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, -5, 8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [48111, 267838, 78779, 100631, 69786, 125516, 48465, 285623, 124484, 27894, 48526, 331048,
    320561, 575, 248863, 169406, 125530, 226462, 189441, 136234, 53658, 79352, 311071, 79848,
    129717, 104205, 79790, 10031, 79170, 29285, 1818, 187047, 11289, 243549, 254468, 95705,
    167053, 46828, 167085, 101408, 74513, 46988, 10460, 142172, 63294, 112308, 1655, 79986, 27820,
    334907, 81002, 1925, 142934, 82910, 101768, 46843, 337842, 381619, 109811, 131740, 278119,
    73508, 84782, 377579, 144175, 133190, 144998, 18678, 415072, 133462, 87014, 19422, 327666,
    328429, 237915, 409099, 238028, 404516, 194946, 399944]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (1, -7, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [63057, 9992, 26649, 34378, 37548, 26698, 260648, 220081, 43851, 78823, 94316, 208494, 27157,
    44725, 38846, 27277, 64496, 26759, 52698, 242099, 38902, 42934, 94295, 208660, 94161, 10413,
    79111, 44608, 44591, 94367, 160764, 43718, 34915, 10435, 34959, 266449, 79040, 34591, 27204,
    42686, 44547, 44639, 10485, 64464, 123084, 125521, 26891, 63589, 537, 69902, 128567, 38937,
    53936, 80481, 64877, 63285, 28245, 35107, 35130, 72792, 44761, 94947, 221348, 53602, 39290,
    53471, 270744, 279266, 321387, 10619, 28319, 157919, 10537, 163044, 27488, 27331, 37811,
    63610, 243558, 11066, 11030, 115908, 28266, 205687, 48608, 161399, 1431, 147435, 142771,
    66391, 80332, 150412, 39248, 199512, 53535, 312808, 38988, 44640, 11536, 53688, 49403, 364356,
    54010, 11906, 79860, 39173, 242142, 37734, 28533, 217624, 243583, 112255, 147147, 150523,
    235151, 243163, 150952, 272161, 44784, 43962, 243549, 288024, 39418, 220763, 11452, 35009,
    125707, 29274, 287441, 61648, 125662, 107865, 43913, 44032, 44741, 11699, 158945, 348598,
    375421, 35855, 44661, 35979, 12027, 293880, 303896, 42650, 39851, 10955, 1288, 52879, 52888,
    198151, 29262, 124918, 28324, 61790, 44085, 70720, 64912, 303704, 27959, 101201, 151003,
    39638, 39658, 162041, 206276, 66408, 240748, 28951, 61890, 168542, 129339, 222663, 239647,
    188405, 254468, 136527, 222045, 196470, 288071, 29412, 209012, 62194, 29514, 1972, 163976,
    81233, 13708, 46326, 314980, 151290, 72900, 126078, 2039, 108841, 325742, 71303, 67403, 81361,
    243603, 40069, 66459, 243660, 71419, 40123, 243779, 379867, 105350, 161834, 200350, 244293,
    64805, 193949, 46724, 36111, 127030, 14727, 243621, 54812, 169874, 269656, 136662, 3895,
    325770, 151406, 111902, 304193, 126991, 52950, 49180, 113015, 253907, 189137, 82872, 243718,
    243734, 36268, 280459, 28935, 66432, 101768, 82926, 40009, 372206, 177369, 359983, 101399,
    243744, 14915, 241007, 167306, 44211, 178014, 82323, 383518, 243772, 40757, 244223, 153099,
    243807, 140173, 160951, 131573, 73314, 292520, 53049, 113144, 118008, 55003, 195886, 255756,
    41013, 187180, 65203, 187805, 43198, 286258, 49001, 243920, 288327, 255820, 164329, 96950,
    167577, 83721, 200577, 85085, 56083, 113454, 123781, 29135, 117181, 293549, 97097, 209390,
    105804, 252948, 16066, 31829, 327357, 39816, 73965, 115177, 388276, 279425, 5182, 56262,
    13433, 221448, 63339, 12376, 13577, 211672, 206408, 266962, 317592, 62266, 242413, 346184,
    71976, 299223, 130456, 50127, 222266, 117476, 16476, 73233, 411230, 181359, 195843, 101964,
    393647, 137129, 143911, 302352, 179093, 137180, 107436, 107449, 17940, 40234, 40863, 4135,
    44275, 96856, 4146, 351906, 50866, 163208, 244064, 82648, 41039, 105017, 162275, 248961,
    43242, 139476, 250674, 125972, 41084, 415010, 181027, 244105, 151884, 180748, 48942, 55896,
    4750, 181491, 31534, 189375, 17146, 161994, 151940, 56003, 17217, 151990, 152023, 113438,
    50285, 319345, 36757, 116532, 31693, 17315, 41231, 177458, 178208, 351019, 143607, 31728,
    190539, 31747, 132579, 244149, 85318, 294712, 196667, 97106, 278228, 5010, 152963, 131378,
    3621, 50330, 48591, 5100, 123460, 200717, 16268, 85517, 85536, 262407, 223518, 355281, 199826,
    371277, 108402, 158337, 400925, 303236, 16494, 168929, 40826, 262337, 115040, 129191, 261979,
    244249, 48549, 244265, 118039, 279380, 125903, 288194, 15225, 126199, 152433, 55841, 223044,
    181471, 126009, 73863, 15549, 55887, 44908, 15566, 4733, 137449]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [218360, 164313, 55257, 144176, 96972, 148799, 322366, 229988, 62414, 14630, 200610, 125436,
    178810, 50341, 30616, 36861, 5259, 313144, 314955, 116312, 170742, 72267, 304398, 36463,
    244314, 137203, 42823, 143331, 362072, 55022, 170355, 110191, 198379, 200548, 244287, 53186,
    55539, 244364, 196681, 41367, 406852, 244437, 141135, 190712, 18345, 18384, 177533, 236061,
    86186, 319599, 291395, 273968, 373583, 316236, 194449, 137884, 389789, 144841, 86321, 177580,
    197839, 145037, 244559, 341409, 56784, 244618, 5966, 106034, 244656, 282994, 256266, 242955,
    244675, 86638, 317920, 56928, 206929, 244698, 244707, 417070, 19152, 267281, 188664, 244795,
    402257, 399695, 148812, 32134, 137935, 415992, 57056, 67679, 357513, 182355, 19408, 19546,
    237696, 332014, 244901, 47322, 87247, 223890, 416861, 19878, 335982, 244981, 87331, 133751,
    57465, 245004, 213860, 245034, 20216, 20310, 245068, 182687, 267407, 57653, 379021, 245072,
    220600, 323339, 383824, 171947, 245113, 20412, 202709, 423684, 114257, 118923, 309690, 172126,
    150017, 287582, 245146, 396123, 177990, 178432, 128997, 20596, 234260, 245158, 214117, 44428,
    162447, 318109, 327809, 291731, 224375, 32644, 245178, 396142, 346869, 219159, 179146, 338388,
    129235, 372782, 224525, 161060, 166100, 391739, 263672, 44947, 323628, 405905, 371677, 245248,
    433435, 341745, 411390, 306234, 154087, 154124, 167788, 256713, 370846, 166880, 99044, 417165,
    126637, 309817, 245264, 245290, 245301, 428788, 245324, 245333, 227329, 429446, 415175, 58122,
    269140, 186089, 88353, 428710, 411869, 245439, 306347, 281518, 245456, 346666, 37084, 41712,
    245484, 327953, 357004, 183423, 256942, 395278, 176414, 67967, 58546, 21709, 183496, 177669,
    347031, 119698, 245599, 341867, 231559, 245612, 319787, 417259, 154827, 183670, 281768,
    245657, 119943, 429595, 313869, 245669, 275693, 356168, 89329, 120118, 356766, 162611, 245715,
    275796, 51557, 278467, 22515, 183926, 427491, 385691, 89671, 366080, 317389, 398322, 283795,
    237933, 186201, 430492, 417288, 245811, 173580, 89947, 416615, 245840, 228747, 332948, 66690,
    245862, 187957, 245898, 120730, 215441, 245919, 392679, 276062, 184191, 128313, 90385, 59559,
    339217, 173866, 292704, 398110, 245941, 245958, 312084, 245977, 23277, 8801, 23349, 380824,
    257415, 401547, 48377, 246069, 246106, 45036, 189012, 246165, 59930, 210338, 366296, 176521,
    291975, 177782, 349542, 417744, 23804, 177799, 160090, 246188, 177817, 339348, 246212, 246277,
    400750, 60227, 246310, 279457, 91217, 394982, 246342, 343662, 186853, 421424, 66068, 121435,
    246358, 406262, 232391, 324478, 416702, 388718, 317010, 246405, 399990, 246444, 314408, 44537,
    77425, 60708, 246479, 279498, 125078, 24659, 45066, 134167, 246538, 403029, 238591, 246566,
    354354, 77749, 331469, 91939, 410584, 299853, 411177, 91969, 185142, 246591, 326231, 42158,
    42181, 399400, 134578, 238687, 308018, 53324, 53338, 219803, 289775, 42303, 226001, 382462,
    414992, 45098, 345784, 246697, 241055, 246730, 52087, 279535, 374098, 45113, 416163, 375787,
    122264, 42377, 232902, 138329, 92596, 204568, 258098, 141628, 92740, 246847, 78498, 246863,
    42429, 249431, 246867, 282232, 92848, 139229, 239081, 165672, 217010, 25722, 175258, 382522,
    410646, 149769, 426561, 63570, 357117, 289884, 25836, 277453, 239140, 165749, 298481, 254295,
    48054, 25942, 359557, 61185, 246901, 417370, 326977, 330765, 394161, 34205, 380964, 243119,
    282081, 333569, 135884, 242772, 48796, 148606, 354923, 111253, 53359, 45151, 359744, 353688,
    129091, 353740, 359868, 26403, 279192, 26517, 52524]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1,
  0) c43c450 = m43c450 := by decide +kernel
private noncomputable def c43c900 : List Nat := [404871,26555,373514,247061]
private theorem eq43c900 : m43c450 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1,
  0) c43c900 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0)
  ((c43c0 ++ c43c450) ++ c43c900) = m43 := (fastChain (fastChain eq43c0 eq43c450) eq43c900)
private noncomputable def c44 : List Nat :=
  [13, 298909, 102995, 93943, 43541, 93973, 48217, 78779, 69636, 100649, 43573, 78792, 78900,
    34485, 34326, 205422, 199399, 48465, 94077, 34547, 107811, 34646, 525, 100656, 140013, 34677,
    45790, 49312, 299000, 148640, 43609, 128533, 103077, 42512, 42764, 43791, 139841, 43706,
    42626, 268023, 139298, 107007, 26840, 112103, 109189, 104090, 27229, 27143, 260690, 112176,
    94050, 27408, 104210, 222494, 63616, 124498, 150484, 35823, 80130, 40569, 280968, 34423,
    39277, 125187, 287325, 45366, 248822, 35417, 101611, 95664, 301778, 166232, 163719, 129700,
    259173, 311031, 312145, 52906, 46002, 80015, 268148, 199704, 11782, 79320, 79449, 301774,
    115777, 12297, 195345, 129995, 109989, 247821, 38883, 107795, 70657, 12307, 44069, 79959,
    53971, 28052, 111845, 80594, 150632, 12261, 293964, 27694, 208523, 164451, 94696, 68479,
    64776, 35187, 35910, 40538, 158087, 150854, 1767, 151060, 39545, 112571, 281640, 104099,
    37975, 36235, 13743, 29591, 223575, 180382, 65309, 248055, 123506, 5294, 80345, 80089, 42729,
    95492, 46120, 12000, 70987, 38116, 101646, 170634, 66422, 96163, 260081, 405470, 104633,
    81751, 12747, 67358, 179314, 299383, 346241, 177952, 161444, 104681, 321406, 161868, 95746,
    82159, 127796, 14037, 300417, 44192, 196540, 180831, 50694, 304734, 110140, 137194, 166382,
    280523, 170524, 229805, 320715, 105766, 56101, 249791, 171047, 294690, 237214, 16086, 187541,
    72724, 128961, 117937, 152082, 355355, 199988, 84300, 97246, 39382, 39525, 112540, 101018,
    407610, 80906, 247857, 12668, 30788, 54195, 142132, 242021, 111368, 104819, 310209, 250636,
    195660, 180490, 101152, 294187, 327195, 176024, 54863, 81982, 104870, 208894, 185789, 112074,
    13066, 112358, 195864, 35626, 104924, 28964, 217714, 365502, 127082, 189759, 193717, 282544,
    351060, 291656, 159262, 167447, 169998, 74445, 293266, 50808, 111934, 255930, 107475, 16811,
    36495, 337883, 108063, 143414, 31450, 41146, 36588, 84975, 284904, 170086, 36643, 83774,
    43273, 40393, 14560, 17329, 177452, 83936, 17402, 178391, 176972, 149338, 104733, 164421,
    141026, 159554, 284795, 5228, 128977, 127693, 410679, 413450, 182208, 256298, 139663, 285039,
    86828, 247900, 417704, 392738, 368433, 359998, 87109, 269064, 333836, 182534, 333844, 145782,
    256517, 259305, 134002, 401173, 107626, 118969, 187699, 362722, 87760, 178027, 341652, 306129,
    191657, 74986, 224594, 358228, 311345, 344990, 410149, 338536, 191873, 114326, 37033, 326454,
    338709, 296657, 289167, 263971, 186794, 115313, 154659, 341832, 326055, 53228, 211282, 338930,
    173316, 283775, 231879, 350578, 385732, 106524, 106535, 363282, 414323, 243018, 177765,
    418933, 90259, 399143, 23215, 194926, 60113, 297397, 203838, 405175, 203892, 156371, 397772,
    378776, 404571, 178737, 350343, 91573, 174672, 174701]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 3, 4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [26686, 104, 93930, 34502, 45155, 175718, 42611, 69331, 63083, 100693, 38926, 69959, 272237,
    94240, 205394, 353, 114898, 103094, 158053, 52586, 104124, 104300, 105251, 108784, 46035,
    79253, 101622, 150454, 104477, 167069, 169411, 49356, 272301, 45217, 95225, 1624, 115719,
    260909, 43814, 228331, 13619, 250057, 249723, 198210, 16822, 334192, 30345, 220445, 212717,
    39501, 64755, 36025, 70637, 35462, 169808, 13476, 270878, 2568, 28895, 169644, 104892, 84394,
    177059, 74404, 343409, 164636, 65231, 188512, 333757, 118117, 142402, 84983, 177947, 162320,
    190483, 178202, 84256, 6222, 256329, 408499, 256410, 318021, 119036, 162457, 420323, 119411,
    106277, 374887, 21088, 172630, 22589, 426933, 90510, 402904, 176504, 387522, 163678, 250085,
    187025, 405448]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 7, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [9970, 34387, 34502, 93930, 100782, 63083, 199377, 94230, 100693, 277838, 94240, 205394, 272237,
    248601, 34843, 150263, 169406, 273, 112377, 66335, 104124, 308881, 63222, 170645, 103092,
    107025, 93996, 331048, 104300, 79524, 70590, 5272, 44687, 11494, 44815, 49475, 101114, 228331,
    250057, 13764, 44151, 55216, 64755, 1624, 123204, 80447, 127050, 42998, 169644, 104892,
    101792, 177059, 96736, 181667, 83580, 255946, 163241, 151866, 118117, 82683, 142402, 84983,
    177947, 315039, 395570, 262189, 208545, 117885, 356712, 247363, 256329, 408499, 106129,
    108534, 182741, 371928, 119036, 402144, 7298, 21088, 424658, 89529, 22589, 328364, 225166,
    426933, 391908, 257507, 250085, 384248]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 5, 8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [26686, 160674, 104, 9952, 34502, 93930, 43584, 175718, 42611, 69331, 63083, 100782, 10076,
    199377, 272237, 103094, 34533, 243501, 101622, 70221, 46035, 52586, 353, 260781, 158136,
    187489, 108784, 27299, 136383, 105251, 335489, 49356, 11494, 1655, 36025, 208241, 12068,
    115719, 43814, 80193, 13619, 55216, 334192, 17369, 30345, 220445, 47165, 212717, 260797,
    39501, 175759, 196125, 39145, 150454, 158053, 49475, 35462, 169808, 205720, 170296, 127466,
    164636, 252881, 31465, 118117, 82683, 142402, 149275, 162301, 162320, 117885, 6222, 394478,
    162457, 402133, 172904, 177690, 318411, 369928, 372436, 173818, 176506, 384248]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 7, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [9970, 26686, 160674, 34387, 34502, 100782, 199377, 150263, 312785, 353, 93996, 260797, 70590,
    136383, 104124, 64117, 222564, 187489, 27299, 248563, 272045, 54053, 158385, 11829, 11494,
    80193, 235521, 209709, 64516, 61603, 49356, 44602, 44687, 140020, 46693, 1655, 208241, 27820,
    228331, 35321, 37944, 54175, 273443, 55216, 53179, 208545, 325258, 47165, 10992, 30691, 12068,
    260909, 49475, 169808, 42998, 13619, 13764, 44151, 82883, 237109, 143317, 83580, 252881,
    243951, 151866, 82683, 149275, 35750, 30345, 190549, 267158, 74029, 247363, 368386, 369155,
    305834, 162457, 374887, 177690, 328364, 372436, 173818, 391908, 402904, 176506, 111040,
    250085, 42044, 384248]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 5, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [48111, 13, 298909, 102995, 48137, 160674, 93975, 48217, 78779, 48809, 43573, 100649, 34387,
    48465, 37564, 150263, 124484, 199377, 27299, 34646, 42764, 107811, 43791, 148640, 63616,
    299000, 247975, 125497, 26840, 312785, 79363, 10992, 248832, 128508, 259571, 42512, 286013,
    43706, 248822, 93996, 79057, 107795, 163719, 111551, 109191, 247936, 331048, 94696, 115434,
    101580, 101611, 609, 28052, 11494, 79320, 248563, 158385, 169406, 12297, 44687, 1767, 95664,
    64117, 101112, 82159, 248863, 64768, 35417, 80632, 140020, 129995, 281640, 80447, 243337,
    247861, 220792, 12668, 82910, 236512, 13066, 62283, 70590, 53971, 80089, 44048, 70833, 111845,
    44069, 105292, 299336, 81751, 42998, 101168, 46841, 83580, 153282, 14462, 337883, 108063,
    143414, 243951, 152574, 395570, 176972, 164796, 117937, 115777, 42729, 28106, 123204, 169593,
    208241, 49475, 96163, 243142, 80714, 3815, 80778, 185789, 248889, 331629, 255700, 177044,
    299448, 101836, 81420, 164524, 237109, 190040, 212280, 304745, 143317, 96810, 139116, 131962,
    260286, 280523, 82683, 284904, 139131, 229805, 36723, 153380, 85178, 65667, 303282, 424243,
    255987, 47097, 149338, 228428, 236986, 256030, 223058, 159554, 233970, 284795, 152082, 356712,
    97232, 417832, 209746, 390541, 247306, 368368, 320831, 247363, 65850, 86828, 247900, 258645,
    6480, 359998, 416278, 288769, 256519, 87565, 146257, 394626, 215367, 179215, 120697, 380782,
    90259, 184169, 391908, 276174, 358657, 280611, 163306, 396219, 111040, 121155, 246232, 247520,
    368068, 210455, 361160, 410539, 366426, 385003, 339514, 42040, 404571, 384178, 24492, 91610,
    384248]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [43541, 78900, 34326, 69636, 43609, 100656, 35823, 124498, 63222, 525, 107025, 311041, 104124,
    259173, 64485, 301778, 46002, 27229, 260690, 34423, 94050, 112103, 66335, 311031, 312136,
    100693, 104300, 312145, 247821, 80015, 228331, 268023, 27143, 46035, 45790, 139298, 68479,
    195345, 11782, 27694, 208523, 405470, 180382, 54053, 35187, 300354, 158087, 150854, 140100,
    70987, 105251, 66422, 193597, 54866, 65309, 44192, 177059, 351060, 116899, 329652, 132080,
    118117, 178391, 111692, 117885, 5228, 84300, 211208, 262789, 182208, 408499, 392738, 108534,
    323155, 182741, 371928, 134002, 350578, 385732, 243018, 177765, 426933, 397772, 250085,
    378776, 316534, 91573]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 3, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [195211, 83, 34326, 48170, 100826, 126928, 64149, 525, 189109, 80015, 64485, 34768, 100693,
    66335, 292402, 312145, 79083, 208651, 340020, 112103, 311041, 11829, 1655, 228331, 46828,
    115406, 79513, 68479, 54053, 29285, 70987, 127742, 404027, 2254, 132080, 319517, 209709,
    64755, 129961, 49902, 377868, 12233, 300354, 189979, 80690, 38186, 110006, 69418, 127769,
    236538, 63369, 101792, 71338, 107935, 177059, 147738, 82611, 16015, 111692, 56220, 252972,
    132778, 84300, 211208, 431460, 424259, 392738, 108534, 331933, 365778, 133965, 243018, 401535,
    177773, 397154, 417662, 174077, 248519]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, 1, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [26682, 34326, 69636, 94142, 42626, 34677, 115470, 124498, 35823, 189109, 301778, 80015, 39339,
    34555, 78792, 34502, 112103, 45790, 34768, 311041, 259173, 312145, 10715, 94568, 46002, 14108,
    27143, 139298, 292402, 311031, 195345, 11829, 1655, 27820, 268023, 94050, 54053, 46693, 43948,
    70987, 12261, 11782, 27694, 80907, 405470, 46828, 112074, 14061, 36588, 209709, 136262, 35187,
    377868, 95492, 39525, 158087, 150854, 140100, 12068, 30788, 12747, 48298, 65309, 272632,
    340964, 351060, 83181, 273443, 15328, 16933, 30310, 208545, 164421, 128958, 47165, 72724,
    5228, 84300, 396063, 182208, 392738, 323155, 20355, 350578, 385732, 319799, 401535, 177773,
    426933, 399143, 345428, 49039, 174095, 250085, 378776, 9775, 248518, 177850]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 3, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [195211, 83, 26682, 48170, 69636, 94142, 100826, 857, 11801, 64485, 34555, 1269, 45790, 34768,
    293645, 35823, 331598, 46002, 80015, 78792, 115406, 340020, 139298, 311041, 259173, 10715,
    377868, 29285, 46693, 1655, 27820, 11782, 27694, 54053, 38105, 11829, 43948, 2289, 46828,
    2254, 132080, 209709, 272045, 39382, 39525, 158087, 12068, 187047, 127065, 28779, 38186,
    69418, 127742, 236538, 63369, 159124, 82179, 107935, 272632, 126121, 83181, 153297, 273443,
    159377, 85304, 223444, 208545, 47165, 182208, 57386, 365778, 133965, 20359, 350578, 22819,
    401495, 76429, 401535, 399143, 342067, 292366, 173914, 49039, 269304, 418335, 9775]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 1, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [13, 9970, 93943, 160674, 93975, 104, 78779, 26686, 34387, 69636, 43573, 34502, 34326, 78792,
    292, 100782, 34485, 34677, 353, 111820, 34646, 199377, 94050, 27299, 109175, 42626, 42764,
    42512, 268023, 43706, 34555, 27143, 286013, 312785, 49312, 139841, 64516, 34423, 129700, 1655,
    30691, 79838, 10416, 43856, 79284, 10992, 109262, 248822, 54053, 11324, 187489, 38861, 293800,
    70590, 61812, 199357, 80193, 27426, 112151, 312145, 79449, 10715, 198631, 43760, 46002,
    222564, 158053, 136383, 335489, 35823, 272045, 35417, 140020, 79959, 268148, 42787, 259173,
    205613, 39097, 260797, 70657, 80089, 97322, 195345, 112536, 12068, 12261, 45816, 311031,
    45897, 676, 28486, 115777, 35910, 158385, 39545, 281640, 40569, 11782, 79320, 39501, 128625,
    42729, 39525, 1300, 150852, 291508, 28106, 11829, 11494, 43948, 208241, 27820, 49475, 208523,
    35462, 35187, 40538, 12297, 95492, 261047, 1767, 196125, 28281, 66422, 104633, 3815, 35321,
    127756, 223227, 82883, 299448, 82159, 339640, 195864, 14061, 81420, 14108, 54175, 272632,
    109867, 334192, 176972, 209709, 212717, 136262, 123176, 158040, 140100, 80420, 299134, 40554,
    37975, 260909, 27694, 169808, 170659, 30788, 206253, 42998, 12747, 80778, 177011, 2608, 13743,
    12917, 321406, 13898, 161868, 46828, 112074, 13066, 104905, 96470, 151207, 104924, 14399,
    97742, 50719, 143317, 140749, 4304, 83582, 252881, 72627, 36588, 55216, 149275, 162301, 35750,
    131171, 320715, 53179, 105766, 30310, 54678, 17369, 51146, 223444, 267158, 237214, 16086,
    64403, 187541, 248028, 248055, 47165, 50389, 152082, 355355, 124561, 80632, 158087, 70833,
    196155, 40614, 13619, 206355, 389752, 294187, 13764, 299383, 29591, 169601, 81967, 44165,
    177044, 255638, 14037, 65309, 164110, 365502, 128889, 242357, 351060, 270024, 159262, 164549,
    304745, 65388, 16676, 188363, 50923, 16822, 15328, 132014, 15391, 31356, 304818, 15430,
    170924, 31450, 82683, 4790, 131131, 167540, 190429, 170086, 132189, 309166, 15651, 40393,
    171222, 29154, 273575, 186438, 206132, 325258, 54712, 17605, 164421, 159554, 72724, 16351,
    5228, 177488, 86003, 389573, 273876, 392692, 144765, 86137, 171475, 352120, 56540, 18518,
    177549, 171579, 41430, 262651, 244539, 274042, 171613, 18609, 191055, 418149, 365664, 182208,
    256298, 65850, 285039, 86828, 368386, 392738, 65916, 114235, 256519, 406719, 305834, 259305,
    20204, 310837, 20355, 194707, 259594, 167689, 162457, 380459, 74758, 300983, 341652, 224594,
    37037, 326452, 372293, 177690, 325109, 322320, 290520, 33286, 385382, 376700, 328364, 249895,
    350578, 420092, 369928, 385732, 179215, 372436, 177765, 23001, 387888, 399143, 23215, 90505,
    276174, 69142, 345428, 49039, 281249, 155916, 220289, 174095, 60011, 176506, 310030, 9124,
    47689, 111031, 111040, 276524, 399201, 297514, 349732, 234546, 333205, 42044, 378776, 91541,
    24506, 384248]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [43541, 298909, 69617, 9952, 48217, 42611, 43584, 140013, 107007, 52586, 43609, 10076, 272237,
    70221, 104299, 115719, 48465, 42560, 107811, 142108, 109189, 301774, 107895, 243501, 49356,
    27408, 45366, 28052, 129995, 525, 43791, 260781, 107795, 175759, 160799, 109989, 63616, 43814,
    150484, 42601, 178775, 180382, 34533, 112103, 1500, 63278, 158136, 28723, 236336, 177929,
    39578, 272715, 371537, 96736, 36495, 229805, 84300, 199399, 38883, 44687, 43686, 44069, 70987,
    247821, 112176, 266718, 179314, 206376, 95741, 177952, 104870, 49685, 169644, 95746, 189759,
    282544, 31465, 73874, 43273, 63464, 56101, 177452, 171047, 30345, 36820, 229092, 141026,
    117937, 284795, 5294, 424000, 6222, 394478, 191657, 211282]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, 7, 8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [48111, 43541, 298909, 94142, 150263, 42611, 48217, 43584, 147106, 93988, 43609, 260690, 10355,
    299000, 107811, 80015, 247975, 48465, 163719, 148640, 63616, 39339, 107007, 311041, 28052,
    44602, 301778, 180382, 112103, 260781, 107795, 11692, 129995, 101611, 229805, 100649, 248563,
    44687, 111845, 109989, 187047, 112176, 180551, 185789, 54396, 28964, 340964, 169998, 96810,
    50808, 273443, 280523, 284904, 143476, 74029, 117937, 284795, 181898, 323155, 301175, 297366,
    247520, 397772, 9548]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, 5, 8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [43541, 69617, 9952, 42611, 43584, 43631, 100690, 496, 43609, 70221, 10076, 10355, 147106,
    42560, 43791, 142108, 104299, 46035, 11107, 26896, 243501, 107895, 150484, 94449, 38883,
    311041, 39363, 49356, 175759, 160799, 44602, 261035, 369107, 94798, 376030, 43814, 42601,
    180382, 123443, 34533, 260781, 11125, 1500, 43686, 63278, 196094, 44069, 158136, 266644,
    28723, 177929, 39578, 163069, 272715, 178775, 65005, 268315, 140635, 36495, 304958, 27125,
    44687, 1791, 49657, 28419, 187047, 11264, 112176, 266677, 180551, 69418, 12895, 346241,
    177952, 49685, 169644, 54396, 115030, 200209, 71842, 36416, 340964, 176073, 282544, 40297,
    31465, 73874, 143476, 63464, 56101, 118132, 30345, 288241, 229092, 295079, 408688, 331836,
    6222, 357966, 32792, 398898, 419662, 331207, 399025, 53236, 23612, 282208, 297366, 9548]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, 7, 8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [48111, 69617, 94142, 42611, 150263, 10037, 48217, 43586, 496, 63115, 10076, 147106, 100690,
    93988, 48473, 142108, 104299, 11107, 42700, 247975, 93931, 311041, 248563, 44602, 11125,
    94798, 376030, 39339, 26896, 10355, 124461, 260781, 107795, 28052, 95474, 1500, 266644,
    199784, 28723, 39578, 112053, 272715, 229805, 43791, 48227, 34768, 12282, 261035, 44687,
    142177, 111845, 1791, 69418, 185789, 343378, 140639, 340964, 96810, 65448, 5504, 17069, 73874,
    280523, 15584, 309138, 51087, 74029, 48716, 123993, 110427, 362561, 408688, 248588, 237463,
    325885, 357966, 57386, 6755, 399025, 22819, 238421, 297366, 215842, 66006]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, 5, 8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [48111, 160674, 93975, 48137, 78779, 48217, 26682, 69636, 34502, 78792, 34387, 37564, 94142,
    10031, 48473, 43586, 10092, 199377, 61591, 109175, 150263, 43706, 286013, 27299, 34646, 43791,
    93988, 38797, 147106, 34555, 45790, 312785, 139298, 27143, 39279, 94918, 37692, 29285, 10992,
    103372, 45829, 168404, 111845, 1655, 247975, 10416, 42700, 311041, 259173, 205474, 10715,
    94568, 129453, 34768, 79202, 248863, 104360, 140020, 11324, 48492, 53822, 48227, 45816,
    331048, 109298, 70590, 35415, 61632, 63616, 196430, 11801, 39339, 70251, 34574, 107795,
    248563, 54053, 1300, 158087, 46693, 101611, 1791, 112053, 39596, 28052, 12307, 35910, 44687,
    11494, 12068, 199357, 39481, 37837, 35823, 377868, 11692, 61812, 79959, 861, 163719, 147201,
    272045, 158385, 35238, 70833, 43948, 46002, 28150, 170151, 236470, 52677, 115777, 42729,
    38105, 196094, 101586, 142177, 11829, 1753, 27820, 27694, 80907, 198349, 170659, 357480, 3815,
    42998, 195864, 14108, 54175, 272632, 66489, 351044, 14155, 136996, 54552, 400627, 50578,
    54582, 237109, 261944, 127080, 163449, 50719, 96810, 4304, 136262, 39382, 95111, 158040,
    12000, 62106, 11093, 187047, 11782, 49475, 96210, 220792, 127065, 28779, 12747, 180551, 69418,
    167053, 46828, 112074, 343378, 62287, 81420, 217959, 240973, 30972, 13196, 136691, 136562,
    152176, 169801, 54958, 12575, 14986, 130258, 140635, 17846, 128889, 270024, 220555, 233759,
    304745, 65452, 139116, 102162, 50923, 164265, 72523, 15328, 16933, 30080, 130972, 243951,
    132189, 15649, 36723, 14666, 209709, 16154, 74029, 47165, 355355, 124561, 46120, 208241,
    205921, 35482, 218200, 112624, 269998, 185789, 101803, 46841, 189161, 48298, 101836, 211725,
    97602, 40733, 272861, 400901, 14235, 63750, 65347, 43128, 127831, 170763, 229873, 402383,
    14399, 322766, 17857, 291657, 212486, 123742, 159262, 143287, 50733, 102125, 178290, 348678,
    143317, 83380, 46195, 123757, 97901, 140749, 185977, 188363, 66556, 131962, 165996, 40941,
    16822, 83580, 365415, 250473, 66809, 273443, 252881, 15430, 17013, 236883, 17069, 82683,
    303282, 17369, 247139, 294932, 237184, 46664, 186438, 267158, 237214, 208545, 226705, 208233,
    325258, 187541, 4943, 236986, 295079, 17721, 72724, 177488, 48716, 273876, 392692, 98551,
    248682, 123993, 237333, 110427, 408688, 431910, 373601, 237463, 182208, 315262, 65850, 6480,
    19894, 57386, 188750, 327666, 114235, 256519, 114244, 393488, 20106, 20204, 365778, 87565,
    146183, 219092, 20359, 32524, 194707, 224269, 350578, 215137, 22819, 129600, 76429, 401535,
    399143, 292366, 90505, 391908, 8783, 276174, 76747, 49039, 240152, 238421, 345446, 47626,
    23584, 174095, 269304, 111040, 247520, 246299, 321138, 9548, 47782, 423938, 42040, 404571,
    196386, 9775, 384248, 279678, 249302, 249320, 246545, 406911, 249333, 257777, 77710, 134362,
    24942, 276995, 384766, 129424, 412426, 175003, 308069, 25177, 48753, 326855, 146480, 242680,
    69322, 246773, 25366, 238884, 246812, 33893, 135002, 279755, 92583, 238927, 135147, 61033,
    25740, 34070, 280712, 301570, 149815, 432825, 258295, 61343, 122859, 387112, 141964, 240366,
    409937, 337137, 359343]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, 1, 4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [13, 298909, 48809, 34326, 124484, 100649, 10355, 43573, 299000, 107007, 125497, 34677, 79284,
    496, 42764, 42626, 124498, 248832, 248822, 195262, 94050, 42512, 148640, 311031, 94696,
    268023, 64516, 115434, 189109, 40538, 97322, 39525, 1767, 129987, 140100, 39545, 12261,
    299336, 247861, 80778, 101168, 13066, 82159, 65309, 164110, 14061, 143414, 248028, 80089,
    95492, 80632, 150852, 195345, 28106, 281640, 64117, 30788, 248889, 14037, 127336, 36588,
    309166, 35750, 105766, 30310, 51146, 248055, 229092, 164421, 152082, 5228, 86137, 354195,
    209820, 86828, 247900, 392738, 369155, 146257, 231892, 319799, 179215, 47632, 155916, 220289,
    246232, 156325, 410539]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, 3, 8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [13, 267838, 102995, 83, 48809, 34348, 10037, 48170, 161245, 43575, 124484, 11107, 93931, 64591,
    248832, 169406, 101580, 220104, 299000, 124461, 94696, 331598, 95474, 11872, 100649, 279556,
    320561, 115434, 53971, 68482, 1767, 61807, 147369, 101168, 236512, 64485, 104090, 64755, 1269,
    35995, 107969, 39912, 80778, 54362, 408594, 97966, 153297, 143414, 5518, 55440, 320831,
    209820, 56982, 247900, 359998, 369153, 237975, 179215, 373133]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, 1, 8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [13, 104, 27055, 121, 34326, 10037, 93931, 69617, 43575, 496, 100690, 518, 63115, 115406, 10252,
    34677, 169406, 220104, 353, 53658, 64591, 10355, 189109, 1500, 97322, 125207, 11196, 376030,
    10281, 12282, 11125, 280395, 43760, 94798, 11107, 35462, 205613, 80089, 261035, 95474, 95492,
    39525, 281640, 12261, 187489, 330155, 206253, 12773, 13066, 103115, 124461, 42626, 79320,
    70657, 2279, 80632, 291508, 195345, 196098, 196125, 28098, 107969, 39545, 13477, 30788,
    142855, 80778, 14061, 44252, 16676, 15327, 14543, 309166, 35750, 53179, 105766, 229092,
    164421, 50389, 274042, 423140, 86828, 6755, 179215, 385003]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, 3, 8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [267838, 102995, 26619, 26656, 83, 48809, 48170, 27055, 94222, 496, 70, 34348, 10102, 518, 121,
    10037, 27180, 93931, 124461, 104090, 124484, 161245, 53919, 284633, 303787, 249563, 157888,
    64591, 27920, 53971, 53807, 129692, 103115, 330952, 40538, 107969, 12261, 103060, 53658,
    205613, 45861, 64755, 68482, 12282, 11125, 1500, 48597, 1631, 61807, 11872, 236448, 161966,
    279556, 52628, 261035, 2279, 1269, 53845, 1593, 37887, 34848, 1830, 70999, 11253, 268119,
    12773, 61875, 408594, 151517, 36335, 127466, 40346, 14543, 344158, 54678, 278034, 17343,
    29154, 211147, 274420, 125091]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, 1, 8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [48111, 102995, 48137, 26619, 315671, 160674, 78779, 48809, 48217, 83, 48170, 37548, 37564,
    43851, 109175, 48465, 169425, 124484, 34646, 285623, 161245, 123042, 94222, 100815, 64485,
    64464, 115406, 123074, 43791, 107089, 48526, 49260, 10460, 10413, 48237, 157838, 61591, 44547,
    107811, 160756, 169406, 78982, 248863, 236382, 79790, 248563, 10992, 115623, 236294, 37868,
    150056, 10518, 45861, 163044, 61603, 94696, 27894, 331598, 248822, 10755, 161351, 236396,
    311041, 10833, 217543, 331048, 93996, 39290, 193387, 27331, 248832, 94673, 364356, 64714,
    243549, 11898, 303896, 220763, 222293, 61646, 63616, 142771, 129866, 39262, 27820, 334907,
    360388, 48857, 44687, 53936, 53971, 64755, 129961, 49902, 53834, 44661, 70785, 34848, 28247,
    29285, 53967, 103492, 12233, 377868, 48924, 1655, 205687, 53845, 158385, 125707, 140020,
    108811, 101586, 70833, 142177, 95275, 125783, 44761, 28280, 112370, 199716, 61710, 261015,
    260872, 129987, 35995, 2289, 67003, 44602, 35238, 54077, 101609, 64912, 187047, 104748, 28326,
    158909, 43751, 61786, 196135, 254468, 205921, 63644, 148723, 266962, 46828, 124916, 96178,
    220792, 236748, 199826, 170151, 236470, 39692, 82910, 178126, 109691, 13934, 35581, 236512,
    236538, 63369, 46843, 2254, 267008, 151365, 96488, 240973, 54915, 14159, 35366, 139088,
    140140, 176062, 96564, 29836, 54552, 236448, 42729, 11829, 43948, 149047, 357480, 218200,
    81729, 142217, 38186, 169874, 39912, 138778, 208894, 237052, 2129, 62224, 236591, 169927,
    236608, 66489, 170178, 97602, 82394, 136699, 248912, 175906, 54575, 123360, 101925, 116445,
    236444, 196548, 406967, 244265, 65436, 128691, 65132, 338242, 66556, 278196, 236717, 365437,
    281041, 137311, 14476, 50948, 55309, 170992, 175983, 303282, 170536, 343467, 241015, 102282,
    237184, 123433, 17477, 46662, 236729, 65289, 236485, 29650, 13000, 340061, 198568, 159124,
    107935, 116386, 101836, 151517, 36335, 54958, 130055, 38399, 167387, 236666, 123757, 237126,
    351906, 170351, 236842, 48575, 302644, 65502, 56386, 66809, 65203, 117755, 351950, 30077,
    113255, 62318, 15391, 181471, 46988, 143414, 371592, 236883, 62320, 4733, 110239, 304881,
    317464, 236279, 137484, 66617, 151965, 15649, 162030, 85102, 31632, 36694, 36723, 395570,
    96031, 56121, 310278, 294916, 85820, 83908, 56464, 131268, 351019, 118155, 137552, 242920,
    56161, 55444, 237215, 62492, 31897, 252972, 256022, 335687, 16329, 322686, 5273, 125246,
    65347, 43132, 36416, 14327, 162103, 236755, 16476, 40790, 273345, 294759, 237109, 131650,
    31152, 136803, 236790, 228354, 126121, 124707, 278109, 82533, 117638, 17891, 97791, 195317,
    244036, 104985, 212486, 212311, 228379, 137203, 304445, 105007, 110150, 40261, 96856, 153247,
    140741, 171154, 153265, 3179, 310465, 236864, 16907, 334468, 340082, 65509, 237145, 250384,
    31534, 115148, 14558, 50216, 15600, 55994, 300690, 235694, 85085, 18042, 309184, 159535,
    229809, 61983, 261778, 252925, 17361, 15960, 117181, 62448, 228428, 56220, 69257, 17567,
    18140, 141012, 233970, 5113, 38074, 285440, 383028, 50341, 227879, 153041, 334916, 138865,
    150124, 295018, 249608, 62064, 218648, 118268, 315782, 410960, 18546, 237305, 237333, 301681,
    237369, 223777, 237401, 65808, 237452, 237465, 402766, 431460, 398721, 237491, 368370, 138908,
    400685, 415072, 113955, 315262, 237555, 6252, 420638, 171721, 387614, 237573, 310657, 111741,
    248719, 237621, 262958, 237632, 424259, 391644, 369080, 19422, 416365, 357997, 145665, 202219,
    237695, 237696]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [269041, 349035, 382711, 237727, 237737, 213650, 106174, 357248, 393483, 416278, 288769, 337204,
    305725, 87305, 145929, 327666, 146025, 133818, 241543, 365778, 20216, 237818, 62598, 333905,
    237833, 222110, 416382, 379021, 375505, 213956, 251514, 371891, 182814, 146261, 87670, 394626,
    202709, 76174, 316818, 416605, 283795, 309899, 237936, 352960, 155306, 237975, 382152, 238005,
    240040, 155320, 409099, 393170, 309926, 238028, 120557, 238060, 416615, 324295, 332907,
    220711, 76429, 238085, 264342, 178634, 401535, 238153, 120737, 176451, 238182, 107669, 238192,
    238239, 238243, 184161, 90385, 90420, 241662, 155559, 238288, 392365, 238358, 238389, 416634,
    45692, 345396, 238406, 192676, 358657, 367924, 343211, 346201, 345417, 336526, 23433, 334059,
    240152, 241716, 280611, 235195, 238421, 194989, 69565, 416663, 240162, 59870, 155953, 62709,
    156007, 121140, 60144, 111040, 318716, 247520, 384088, 60331, 321138, 186853, 219560, 91323,
    410539, 340747, 339493, 424475, 160119, 267796, 385105, 394328, 350986, 44516, 24245, 356427,
    402643, 364267, 353382, 204241, 246405, 232541, 423587, 347789, 44537, 417508, 24586, 375139,
    92193, 92211, 418519, 363510, 238665, 51961, 129424, 345669, 243086, 302877, 379325, 238687,
    258966, 416720, 342753, 325435, 238719, 278839, 238800, 342802, 242680, 25264, 146569, 66102,
    345805, 92550, 69212, 238867, 33811, 395652, 134822, 400036, 409604, 366615, 60896, 122249,
    42377, 358993, 62848, 346488, 78380, 111142, 141662, 238998, 409586, 135200, 239008, 239027,
    111792, 239045, 135281, 239062, 239081, 298324, 319065, 135359, 426891, 430791, 239094,
    239116, 62906, 135383, 317450, 138501, 395512, 138524, 301565, 301570, 410884, 239209, 239222,
    48052, 239247, 388001, 359557, 122465, 176743, 34156, 419136, 354190, 405298, 277538, 26062,
    424209, 402530, 63007, 48074, 63014, 122769, 205094]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [43575, 9992, 63057, 195211, 34387, 100649, 26698, 124432, 26914, 100826, 150263, 52698, 64644,
    125497, 27157, 286013, 27180, 43714, 69902, 34574, 79057, 66335, 34768, 94295, 34591, 27204,
    26891, 208660, 161399, 340020, 10537, 94577, 64149, 53602, 243163, 103183, 147201, 11812,
    129851, 312785, 107795, 199357, 64080, 272018, 79111, 104090, 115434, 254495, 115795, 235151,
    310429, 109191, 125662, 39181, 242142, 537, 396002, 27277, 52677, 1767, 11030, 72792, 115908,
    95664, 242282, 125521, 70590, 35009, 64877, 101580, 112550, 299009, 266600, 61758, 128624,
    266855, 300354, 104597, 39658, 834, 109623, 61890, 4049, 294014, 64170, 53790, 42650, 35107,
    11494, 28266, 105251, 147435, 105292, 316107, 180770, 12344, 327172, 239628, 42998, 127769,
    82926, 343378, 62264, 178014, 66451, 239584, 96543, 103697, 187805, 240768, 29262, 35192,
    1288, 111845, 12027, 189543, 80447, 208241, 193949, 12630, 117965, 42891, 62194, 136662,
    69418, 127742, 54362, 68671, 177044, 71338, 62287, 340893, 167306, 44211, 162073, 71419,
    304279, 136996, 130470, 400901, 67459, 96810, 301915, 56325, 83418, 179497, 126197, 4487,
    181004, 56406, 17069, 200523, 181147, 31693, 143607, 190539, 200610, 111692, 267158, 113478,
    149338, 139178, 200670, 250598, 43314, 141073, 150900, 38988, 13433, 63339, 40024, 291527,
    359983, 82179, 35641, 168542, 299223, 108410, 72267, 233873, 180872, 101964, 72331, 322762,
    242438, 220555, 343682, 127612, 115073, 302174, 143317, 16702, 131917, 124741, 205992, 153297,
    239717, 180682, 179533, 252885, 357815, 250674, 46479, 197655, 170441, 17013, 158782, 241379,
    167512, 72654, 250489, 15549, 44898, 113358, 144108, 82683, 55216, 96950, 132143, 301973,
    153355, 109032, 132226, 148799, 15693, 320125, 244287, 181125, 29135, 31711, 16015, 47097,
    31885, 63676, 14681, 3621, 164430, 123462, 282471, 117937, 31938, 44360, 161633, 340535,
    97232, 86250, 213092, 213223, 379502, 209746, 242955, 416829, 243229, 323106, 133504, 394491,
    242518, 86956, 331933, 6478, 6480, 274408, 145603, 362694, 416861, 415262, 57558, 146092,
    241164, 133965, 237852, 395196, 32514, 287582, 120309, 215160, 22742, 225280, 343563, 173721,
    120697, 245898, 380782, 426935, 47566, 316507, 328638, 59559, 8645, 342067, 99597, 241677,
    340558, 404516, 168779, 396219, 297446, 246279, 47735, 361160, 376903, 166714, 276735, 42040,
    404571, 121642, 384178, 91610, 225928, 314494, 150219, 335467, 156931, 232852, 430959, 258048,
    33863, 168254, 277220, 204568, 175172, 382522, 417370, 242720, 149829, 242751, 242757, 282081,
    282110, 242774, 242790, 242809, 233339, 253520, 217285]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [13, 34326, 93975, 44725, 34378, 208494, 220081, 128567, 129142, 100789, 63150, 199377, 34623,
    111551, 104210, 150547, 128508, 94006, 79352, 11536, 66391, 292402, 68479, 1431, 147147,
    259571, 34796, 34555, 126928, 279266, 12297, 44069, 189979, 34959, 79324, 189109, 35130,
    46693, 69786, 79513, 80481, 80632, 52879, 53759, 243337, 206276, 404027, 12981, 248208, 12424,
    105017, 248027, 124809, 254349, 243529, 288024, 351037, 288071, 243142, 254673, 304172,
    242021, 80778, 3895, 95876, 170763, 16494, 167447, 243354, 97829, 147736, 83380, 40866,
    212727, 3157, 82611, 255331, 189888, 56083, 17315, 55394, 63784, 5010, 131378, 159554, 84300,
    127142, 145087, 86828, 67679, 392738, 108534, 57386, 20310, 381097, 225314, 243052, 173914,
    318580, 417020, 9588, 388718, 431270]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [13, 78792, 100631, 63121, 310120, 10031, 49227, 37573, 48821, 129142, 279556, 38926, 63150,
    63989, 11801, 125129, 104210, 111551, 34476, 26997, 95300, 10715, 34555, 575, 79352, 63309,
    259571, 34796, 100789, 126928, 37955, 53538, 189109, 69786, 53658, 210868, 79513, 320561,
    103280, 64660, 61811, 103151, 351085, 271, 79324, 272045, 1111, 63285, 125766, 11872, 243142,
    12408, 189237, 74513, 248027, 104205, 104528, 254349, 1269, 37887, 140312, 199755, 27527,
    61807, 53759, 140045, 243529, 127020, 81711, 254673, 242021, 268290, 61875, 248208, 272471,
    95884, 222200, 95948, 29961, 117660, 167447, 4125, 236650, 279360, 212727, 65111, 30003, 4391,
    65523, 73901, 282579, 241411, 137535, 322856, 85564, 124809, 226983, 127142, 352253, 145087,
    392738, 19439, 38598, 182535, 133690, 87492, 424105, 118857, 296139, 381097, 225314, 8421,
    173843, 318580, 241818, 276292, 276704, 348326]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [13, 267838, 78792, 260648, 44725, 94142, 208494, 10031, 27299, 26682, 26649, 220081, 279556,
    48821, 199377, 857, 66391, 243583, 34476, 34555, 10715, 11536, 259571, 54010, 10313, 79320,
    1431, 63285, 69786, 34959, 80481, 1269, 288024, 351085, 206276, 240748, 61875, 2181, 105017,
    132080, 320561, 66477, 54053, 80532, 48597, 158087, 52879, 107969, 35130, 46693, 61807, 11872,
    221448, 54778, 13541, 80778, 103576, 3882, 243603, 272632, 127831, 83181, 212280, 152404,
    4135, 55003, 278014, 113327, 14630, 208545, 209709, 208233, 31829, 197837, 127142, 352253,
    209820, 106133, 223890, 57386, 385726, 8421, 382206, 90259, 173914, 429273, 356301]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [267838, 100631, 63121, 78792, 260648, 93931, 70, 94142, 49227, 10031, 34476, 63150, 199377,
    129692, 10313, 10117, 69786, 129142, 279556, 34555, 126928, 1431, 48821, 37692, 63285, 243583,
    63989, 575, 95300, 109312, 34796, 271, 106974, 10715, 10509, 66477, 63299, 140045, 375421,
    95073, 53658, 320561, 80481, 293915, 46120, 288024, 279360, 37600, 68482, 1269, 37887, 125766,
    52879, 27525, 53759, 11872, 64099, 11462, 54778, 240748, 95876, 136464, 236650, 226650, 55394,
    37955, 64634, 272045, 80532, 254349, 64785, 38105, 35082, 46693, 64901, 61807, 101623, 53919,
    28419, 11536, 69403, 288071, 13541, 80778, 61875, 248208, 54499, 14131, 327297, 40735, 123657,
    125750, 167399, 397528, 167447, 65389, 50733, 83380, 118039, 65072, 212727, 65111, 144003,
    278014, 30003, 65523, 50176, 313115, 113278, 113327, 201341, 161995, 98119, 229988, 312228,
    15932, 208545, 208233, 352253, 145087, 38598, 133690, 57386, 381097, 192715, 356301, 241818,
    276292, 410420, 298015, 257886, 134969, 325571, 326632, 61343]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [267838, 63121, 100631, 93931, 63061, 70, 100649, 124432, 64452, 34796, 64644, 129692, 68212,
    235275, 69786, 63169, 49227, 270382, 48821, 126928, 10418, 10031, 94295, 27180, 63150, 279556,
    34476, 125129, 34574, 26895, 103077, 271, 66335, 129142, 100693, 37600, 106974, 34768, 66361,
    320561, 161399, 38812, 575, 277854, 208135, 27856, 63989, 94577, 109312, 10537, 64634, 136351,
    10509, 37692, 241190, 53658, 79848, 310429, 10715, 12124, 140045, 45923, 177921, 272018,
    79352, 97307, 310690, 205553, 64099, 27277, 37955, 64660, 49857, 35192, 189297, 53790, 293915,
    37887, 35082, 125766, 63309, 10953, 11872, 101037, 242142, 396002, 104205, 128624, 266855,
    35107, 112550, 163883, 95658, 53759, 101623, 266600, 235151, 149141, 321426, 69418, 64854,
    62254, 115987, 239584, 38342, 40735, 15254, 55141, 140977, 136882, 272045, 61758, 64168,
    64785, 95381, 101094, 27527, 11434, 104597, 316107, 109623, 42891, 320459, 127728, 82926,
    239581, 243604, 127565, 82171, 62264, 337842, 29721, 195864, 95884, 83002, 136464, 136996,
    292497, 4125, 241062, 236650, 279360, 16658, 118041, 140728, 74513, 377579, 137408, 130956,
    15425, 50203, 85786, 233678, 117090, 190539, 137545, 112843, 38495, 330359, 250556, 101001,
    261035, 48597, 42650, 1111, 199755, 64901, 61807, 168468, 95664, 81002, 44825, 12344, 136554,
    198498, 241200, 189582, 147442, 239628, 110006, 12408, 142934, 61875, 248208, 177044, 167085,
    65017, 82179, 82201, 381619, 169738, 239807, 44211, 54499, 158622, 40127, 101863, 299223,
    96543, 149011, 136501, 125750, 167399, 72194, 131611, 170209, 397528, 164500, 181315, 137059,
    282541, 131766, 277987, 167447, 343682, 127612, 97846, 131829, 65389, 50733, 178290, 309021,
    105449, 147736, 212727, 65111, 126197, 241284, 15247, 166292, 159342, 83558, 4333, 54613,
    144003, 252876, 402437, 30003, 40346, 4391, 36517, 239717, 65523, 180682, 357815, 313115,
    113278, 241379, 17069, 44908, 73901, 201341, 144108, 131024, 55216, 178348, 96950, 17146,
    161995, 131115, 255841, 30232, 132186, 36635, 153355, 197719, 149296, 103799, 178354, 229988,
    330368, 98234, 31711, 240772, 271576, 424242, 140515, 55435, 226704, 86250, 18573, 262663,
    133190, 145087, 243229, 368929, 133430, 86774, 191160, 6480, 38598, 145603, 137948, 138001,
    133690, 318043, 138064, 133803, 288849, 76154, 22660, 237915, 364830, 241583, 309912, 387866,
    403467, 238034, 178617, 283915, 343563, 173721, 380782, 240127, 8645, 99572, 120871, 302233,
    340558, 429761, 155700, 241818, 342273, 368830, 59945, 276292, 410420, 386592, 179816, 398403,
    234546, 361160, 156372, 399944, 380935, 77944, 280247, 298015, 375912, 246766, 386976, 232852,
    409384, 400077, 134969, 25535, 416803, 185506, 417370, 405028, 135685, 93424, 141853, 61343,
    63037]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [43575, 195211, 78790, 9992, 34387, 242099, 125497, 150263, 402494, 38926, 243163, 104210,
    109191, 79000, 53538, 79767, 34591, 79057, 266423, 189109, 80563, 61811, 103151, 210868,
    70590, 12027, 52677, 147201, 103280, 300354, 101580, 11030, 834, 97829, 140794, 115751,
    104528, 1269, 30718, 1288, 189543, 242021, 62194, 136662, 168542, 123657, 222200, 95948,
    109811, 239676, 322762, 117660, 83318, 302174, 16702, 188502, 181004, 4693, 200523, 148799,
    98210, 17320, 47097, 176967, 341495, 392738, 415262, 409118, 404516, 246279, 235105, 252415,
    210535, 33863, 204568, 138441, 409521, 290786]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [195211, 9992, 63094, 242099, 125497, 402494, 226462, 38926, 34657, 125516, 94857, 189109,
    48869, 281563, 53538, 259571, 64531, 136234, 109191, 79000, 79057, 210868, 80563, 61811,
    103151, 139942, 205, 125187, 139024, 103280, 300354, 70720, 129765, 50100, 100750, 189441,
    101203, 62106, 35131, 112308, 45992, 81065, 241221, 136713, 140794, 4447, 4459, 181004, 55256,
    126044, 129717, 66477, 115749, 195838, 104528, 1269, 30718, 11032, 1158, 189543, 129919,
    124554, 269981, 114941, 242021, 136662, 299205, 55661, 101398, 101408, 292317, 129340, 67447,
    123657, 222200, 109811, 83318, 320174, 84782, 188502, 65598, 196626, 4879, 148799, 83824,
    98210, 132399, 290228, 144372, 176967, 327357, 145009, 309410, 145526, 145635, 414384, 120713,
    91279, 197212, 227641, 242070, 314587, 210535, 204568, 138441, 106803, 409521, 377222, 404808,
    290786, 248162]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [43575, 195211, 78792, 9992, 34387, 27157, 10117, 150263, 43714, 109191, 27204, 243163, 94142,
    34591, 79057, 53925, 50100, 199377, 79111, 70590, 12027, 193486, 52677, 147201, 80481, 68482,
    300354, 101201, 46120, 11030, 150900, 28266, 53919, 834, 54778, 30994, 140794, 226699, 66477,
    95006, 29262, 254495, 80507, 254349, 1269, 1288, 39851, 1158, 189543, 299009, 28723, 28419,
    288071, 13541, 242027, 136662, 3895, 313160, 14131, 13196, 36348, 239663, 109811, 322762,
    109572, 302174, 83380, 55792, 116987, 4406, 50176, 250674, 170441, 5533, 312228, 47097,
    176967, 56198, 325258, 144996, 341495, 145316, 409118, 59559, 356301, 378521, 246279, 121496,
    235113, 284290, 240266, 258048, 204568, 248162]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [518, 314, 10117, 495, 63094, 125497, 402494, 226462, 150263, 34657, 94857, 136234, 53538,
    49452, 64531, 579, 402508, 30718, 129765, 94142, 34591, 53925, 199377, 79111, 210868, 147201,
    79686, 28343, 11032, 35131, 61811, 45992, 100935, 50100, 100750, 70590, 103280, 70679, 150952,
    101203, 150754, 108372, 193486, 30994, 65091, 4447, 226699, 129717, 66477, 95006, 68482,
    115749, 80507, 1269, 53807, 1158, 189543, 28401, 48608, 129919, 834, 115689, 359960, 54790,
    13541, 299205, 112689, 261206, 272819, 222200, 158717, 109811, 31147, 322762, 261979, 130713,
    320174, 109572, 65411, 55792, 50915, 84782, 36528, 113331, 4693, 196626, 4879, 132399, 140505,
    144372, 47097, 126044, 176967, 142443, 325258, 327357, 144996, 341495, 309410, 339169, 414384,
    356301, 91279, 60419, 197212, 121496, 240229, 284290, 138441, 409521, 380984, 248162, 248189]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [267838, 26656, 9992, 78792, 26682, 93931, 34348, 70, 63057, 34387, 10102, 26690, 260648, 44725,
    279556, 518, 129692, 27299, 38797, 220081, 49227, 26914, 10031, 27180, 10416, 34768, 150263,
    43714, 34574, 124461, 37600, 27204, 10313, 34591, 94142, 34555, 199377, 34476, 26895, 10037,
    43586, 49380, 196430, 48821, 27184, 293645, 272018, 857, 240714, 37692, 243163, 10537, 27770,
    27157, 94577, 147201, 199357, 11536, 834, 39181, 537, 1433, 29274, 46693, 48608, 284633,
    42700, 61684, 10715, 52677, 70590, 95474, 193496, 63285, 11030, 53919, 317536, 80481, 48597,
    35107, 107969, 12027, 11872, 66477, 68482, 64170, 80532, 189297, 46120, 62106, 111845, 115908,
    1791, 37837, 316107, 46724, 36111, 69418, 130456, 46400, 261276, 271576, 29262, 1269, 150952,
    37887, 38105, 35082, 52879, 11494, 198151, 61807, 28698, 12068, 158945, 242142, 109623,
    149122, 44825, 54790, 3815, 62194, 240748, 61890, 2181, 30972, 351044, 136996, 96543, 400627,
    140173, 222663, 4135, 65072, 55792, 50923, 4304, 4333, 187805, 16933, 4487, 17013, 240732,
    46547, 62371, 56083, 278034, 312228, 211147, 226699, 208233, 31829, 272045, 150900, 189543,
    28266, 299009, 11434, 1753, 28419, 69403, 288071, 314955, 54778, 3895, 82926, 61875, 372206,
    239581, 62287, 195864, 167306, 54499, 162073, 54896, 14131, 40127, 130468, 272861, 136562,
    317773, 50733, 102125, 282668, 83380, 152404, 226650, 55003, 4176, 165996, 278014, 153297,
    65533, 357815, 50176, 3217, 125937, 68462, 250674, 65564, 31413, 5485, 68732, 66588, 113327,
    17069, 44908, 5562, 113358, 239728, 201341, 82683, 3416, 132226, 36757, 31693, 15932, 31728,
    325258, 197837, 18885, 242955, 19103, 56982, 295681, 6480, 416776, 369153, 19878, 148224,
    57386, 118669, 245898, 59559, 418465, 356301, 59824, 373133, 276292, 246277, 234546, 384766,
    412426, 298015, 301351, 257886, 25036, 373695, 92497, 69322, 122212, 60864, 400077, 400090,
    33893, 279755, 333428, 233137, 176713, 34070, 356635, 162965, 417370, 61222, 279067, 34205,
    282081, 93592, 61343]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [43575, 26649, 100649, 208494, 94295, 66361, 39279, 45790, 66391, 235151, 38846, 64644, 112550,
    45990, 104090, 34959, 27525, 375421, 199512, 158235, 101580, 35130, 11699, 72792, 147435,
    71419, 17940, 14630, 161399, 28671, 27694, 13433, 221448, 12630, 63339, 127742, 325770,
    101803, 359983, 168542, 299223, 13294, 50578, 143331, 83558, 66566, 105017, 280523, 144108,
    161994, 46997, 132189, 322366, 17315, 212627, 178208, 209820, 145603, 114244, 426935, 429273,
    8971, 47735, 232852, 204568]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [43575, 100649, 314, 124432, 68212, 129142, 106974, 235151, 64644, 45786, 66361, 63989, 561,
    402508, 66391, 94295, 34958, 277846, 64656, 27525, 53759, 147435, 53658, 10509, 64634, 35415,
    125766, 112550, 136464, 13196, 71419, 161399, 12186, 1288, 1766, 53807, 1830, 64901, 63299,
    64099, 12638, 63339, 80690, 12344, 209044, 127742, 248208, 359983, 95876, 13176, 108022,
    168542, 38342, 241062, 74395, 212727, 15247, 83558, 30003, 180682, 170441, 113278, 5533,
    280523, 144108, 161994, 368929, 145603, 133690, 426935, 278565, 410420, 47735, 121496, 314494,
    246766, 335467, 232852, 146761]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [69636, 26649, 27055, 121, 38902, 94295, 27920, 42934, 303787, 104360, 66391, 235151, 38846,
    10485, 39279, 561, 205474, 64591, 45790, 34959, 259173, 53658, 199512, 52628, 109298, 27525,
    45990, 103060, 104090, 330952, 1300, 11699, 72792, 104487, 383518, 13196, 74395, 17940,
    249563, 157888, 161399, 35415, 1500, 28523, 129927, 1631, 53807, 35130, 1830, 70999, 11253,
    27694, 221448, 269998, 209044, 12773, 325770, 189246, 54869, 101803, 408594, 65309, 168542,
    50578, 55747, 143331, 66566, 164265, 105017, 49001, 5533, 280523, 161994, 162309, 132189,
    83721, 17315, 212627, 327357, 113985, 274420, 114244, 278565, 8965, 174095, 175355]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [27055, 314, 68212, 106974, 64644, 45786, 104360, 66361, 63989, 66391, 38846, 300215, 561,
    64591, 64634, 45990, 103060, 34958, 53658, 109298, 1419, 1300, 27525, 53759, 321426, 229346,
    10485, 1555, 125766, 28723, 104487, 64099, 314996, 136464, 13196, 27273, 157888, 12120, 35415,
    80507, 129927, 1766, 266471, 53807, 35131, 28392, 1830, 70999, 63299, 108372, 11253, 68392,
    27694, 80690, 269998, 209044, 127742, 236503, 189246, 54869, 101803, 39729, 95876, 38342,
    12473, 50588, 31066, 272500, 55747, 74395, 143331, 66566, 164265, 30003, 49001, 113278, 5533,
    161994, 5601, 212627, 14630, 330359, 110427, 127149, 424088, 368929, 274420, 426935, 429273,
    278565, 8965, 410420, 47735, 314494, 246766, 232852, 204568]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [267838, 63121, 100631, 93931, 63061, 70, 34387, 260648, 64452, 314, 27157, 63169, 279556,
    68212, 518, 64644, 69786, 43586, 150263, 10416, 48821, 10117, 49227, 63150, 10031, 27180,
    226462, 129692, 34476, 43714, 34768, 37600, 271, 26895, 34591, 106974, 129142, 293645, 320561,
    66361, 161399, 94577, 287441, 94142, 199377, 561, 63989, 402508, 64634, 53925, 10509, 37692,
    79111, 42700, 53658, 27856, 29274, 28723, 193486, 147201, 12124, 140045, 45923, 64099, 310429,
    10715, 80532, 158945, 11462, 210868, 150952, 53807, 48608, 68392, 37837, 396002, 70679,
    254495, 189297, 48597, 101201, 293915, 37887, 193496, 1433, 62106, 35131, 1158, 27525, 10953,
    48949, 35265, 53919, 310690, 50100, 37955, 66477, 80481, 68482, 128624, 53790, 38105, 35082,
    128734, 11984, 108372, 12090, 242142, 321426, 69418, 62254, 314996, 30972, 71419, 38342,
    65340, 70590, 64656, 64168, 1269, 1151, 125766, 111845, 150900, 115908, 53759, 299009, 11434,
    28698, 101623, 834, 11872, 316107, 149122, 44825, 63338, 80690, 28779, 127742, 313160, 61875,
    236503, 239581, 2181, 55658, 62264, 195864, 201124, 178015, 95876, 136464, 13176, 13196,
    96543, 36348, 222663, 167399, 131829, 236650, 4135, 65072, 4333, 313115, 4487, 370711, 113325,
    5533, 113331, 44908, 131184, 117090, 278034, 211147, 320679, 244136, 226704, 35192, 80507,
    42650, 123187, 189543, 64901, 61807, 63299, 12068, 28419, 901, 81002, 269981, 12638, 130336,
    136554, 54790, 239628, 3895, 248208, 177044, 198676, 39729, 359983, 65009, 62287, 54499,
    312887, 14131, 108022, 272819, 40127, 130468, 175892, 136562, 50588, 136501, 168566, 72194,
    131611, 170209, 397528, 158717, 137067, 109811, 31147, 221379, 322762, 278143, 118030, 127612,
    50733, 258464, 109572, 105449, 56336, 181379, 55792, 65111, 4176, 50923, 241284, 15247,
    165996, 159342, 83558, 5425, 30003, 36517, 4406, 36528, 65533, 180682, 357815, 50176, 3217,
    68462, 250674, 113278, 17069, 239728, 201341, 67505, 46547, 284904, 55257, 55967, 4841,
    147818, 131115, 4879, 255841, 98119, 67561, 138831, 138832, 17276, 149296, 65667, 41230,
    240772, 312228, 271576, 15932, 31732, 424242, 176967, 226699, 330359, 56198, 325258, 422529,
    239983, 262663, 133190, 144996, 309410, 19103, 368929, 56982, 133430, 397820, 6480, 57104,
    87149, 133690, 148224, 57386, 114167, 271783, 76154, 89876, 22858, 409104, 240096, 178617,
    426935, 240127, 59559, 8645, 307117, 429761, 192715, 356301, 342273, 59945, 37249, 353300,
    276292, 410420, 386592, 47735, 121496, 351397, 280247, 240229, 298015, 284290, 257886, 314465,
    314494, 146439, 240266, 289785, 246766, 386976, 232852, 60864, 400077, 134924, 399447, 33893,
    134969, 240300, 122351, 240316, 175172, 161171, 277390, 146761, 176713, 356635, 417362, 61222,
    26080, 141853, 248162, 404816, 326632, 61343]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [26656, 100649, 9992, 78792, 26690, 124432, 235275, 63094, 125129, 124461, 27204, 34555, 10037,
    94295, 272018, 27277, 27184, 243163, 104487, 126928, 34574, 10313, 46120, 277846, 52677,
    112550, 198151, 205553, 46724, 279360, 50203, 34796, 12212, 97307, 28343, 35107, 11030, 46693,
    208241, 266600, 12344, 327172, 127565, 147378, 136996, 40735, 239839, 116457, 302174, 83380,
    226650, 212727, 126197, 144003, 278014, 316546, 113358, 30232, 267158, 208545, 145603, 368830,
    246279, 34070, 242790, 63037]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [100649, 124432, 63094, 235275, 125129, 103183, 94295, 107842, 66335, 34657, 79000, 49452,
    27277, 136238, 27299, 34796, 495, 208135, 272018, 129765, 107828, 129717, 104487, 45992,
    49276, 126928, 579, 109312, 79686, 11032, 112550, 150754, 100935, 64854, 37621, 277854,
    239553, 35107, 95381, 205553, 199670, 82171, 279360, 65091, 4447, 50203, 85786, 190539, 61758,
    12212, 97307, 46120, 1111, 28343, 266471, 163883, 185754, 266600, 115689, 12344, 199812,
    42891, 299205, 3999, 112689, 200186, 147378, 40735, 53017, 31066, 116457, 44882, 130713,
    320174, 309021, 125843, 302174, 147736, 212727, 144003, 377579, 15425, 196626, 17146, 161995,
    30232, 304537, 239914, 145603, 241583, 314081, 173721, 197341, 368830, 179816, 380935, 248189]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [26656, 78792, 26690, 34348, 63094, 27204, 26682, 124461, 45786, 495, 27055, 34555, 27299,
    107842, 10037, 27184, 45990, 27770, 10485, 34574, 243163, 37621, 109293, 46120, 104487, 39173,
    46724, 10313, 52677, 185754, 27694, 199670, 116457, 74395, 279360, 65091, 31829, 27273,
    300215, 97307, 1593, 1419, 28343, 198151, 61812, 11536, 240748, 3999, 61890, 189246, 101803,
    136996, 272861, 38376, 31066, 125843, 83380, 226650, 126197, 278014, 152558, 206772, 110427,
    274420, 400264, 246277, 371945, 301351, 25036, 60938, 93592]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [26656, 78792, 34348, 235275, 63094, 45786, 495, 125129, 10037, 27055, 34555, 124461, 107842,
    10133, 79000, 27299, 34796, 129717, 136238, 126928, 129765, 27277, 10485, 300215, 107828,
    79186, 109293, 79686, 46120, 104487, 45992, 27770, 37621, 277846, 52801, 101579, 11032,
    100935, 205553, 199670, 46730, 279360, 65091, 4447, 50203, 10464, 239553, 97307, 260952, 1593,
    28343, 266471, 163883, 198151, 28113, 266600, 359960, 12344, 3999, 61890, 189246, 101803,
    147378, 136996, 40735, 229346, 53017, 31066, 116457, 125843, 212727, 4195, 144003, 316546,
    151730, 377579, 15425, 131093, 30232, 242456, 178219, 206148, 110427, 274420, 380935, 371945,
    25036, 60938, 258168, 248189]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 3, 3) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,7,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,5,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,7,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,5,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,3,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,3,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,1,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,3,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,1,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,1,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,7,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,5,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,7,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,5,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,3,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,3,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,1,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,3,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,1,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,1,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,-1,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,-3,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,-1,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,-3,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,-1,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,-5,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (5,3,3) (7,-7,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,-5,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (5,3,3) (5,-7,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,-3,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,-1,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,-3,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,-1,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,-3,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,-1,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,-5,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (5,3,3) (3,-7,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,-5,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,-7,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,-3,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (5,3,3) (1,-1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,7,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,5,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,7,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,5,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,3,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,3,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,1,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,3,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,1,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,1,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,7,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,5,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,7,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,5,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,3,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,3,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,1,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,3,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,1,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,1,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,-1,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,-3,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,-1,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,-3,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,-1,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,-5,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,-7,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,-5,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,-7,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,-3,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,-1,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,-3,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,-1,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,-3,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,-1,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,-5,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (5,3,3) (-5,-7,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,-5,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (5,3,3) (-7,-7,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (5,3,3) (-3,-3,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (5,3,3) (-1,-1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (5,3,3) (0,0,1) (1,1,0) R11.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (5,3,3) (0,0,1) (1,1,0) R11.union 0 :=
  done0

end Sun273568.Quad.Geo8.R11.PosZ

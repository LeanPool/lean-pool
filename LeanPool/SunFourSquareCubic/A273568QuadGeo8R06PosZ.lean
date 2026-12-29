/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R06Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R06.PosZ
/-- Packed bitset 0 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask0 : Nat := sunMask% [
  "g144/84ff9c84ff8f9dff95a5ffc4fcffce84fff4a6fffff4ffd4cfff8c9dff959dff9dffffffa6ffa6g10",
  "/c4ffffffcfff8495ffbf95fff5g12/b6ffa6efffc5ccff8c05141404908f1d1f152518058e98ce841084f",
  "4d44ff41014ffb98c0c1004ffffff065064f6322efc1f27ff74444f1785ffffff9d999d2632f6g12/36f22",
  "6ffffffcc9a8c26f23626322f3f3f37a7fa26aeaaeea6ff66a6326ff62636afeaae2ef226ffffffa622262",
  "72326f622a6f77f7f6f27a73622a63733372632f6g12/b733376f666ffffbbf04013c04092f1d9ff52d092",
  "48e89eefcf9bffffffffc01f4afabae0c212f9ff9bd06412ffffffffd1135f545645f1dbd4f45649f91370",
  "41ff4g12/6663266f4564cc8fac0421f41421fffd3ff7ededfdaeabfe8421f42633fff42fffafabfc0c21f",
  "49dfbfd8635f42663f6f52ff4f465f44f75f50421f4ffffff9539f5g12/6667f6ef65f5ffffff151555f51",
  "15f1d1f553f19ff9d9bdf9511753511ffff51559f99fd7f7777ffffff1f1f7537f37ff51177f555555f3fd",
  "515115f1511551519f5g12/37337g13/9ff89cf4ffff1dff5d25f81fffffff8cf01caff8cffff8dccffcdc",
  "6cf44cffffff57f1fdaefaaefcfaacf4f44ceff58d15f15d15f91d2ef2g26/ccfaaca6a23fffffff9d1f1f",
  "ad0a1f8f8adf84021g13/8f8f9f8c02bfddfb9ff60a3faeaabffffffff557ffcf0f9fffffffddfb9f853ag",
  "14/a6223fffffffcf8a9f8c8afc2e222f1d1f152d08858c89fe8f00042c144ffc8034afa88c4cc44c9df99",
  "d2e41642e6226fc2024fcf6444f05850f04051d11152ff2g14/aeaaae6f4444cc8a8cffffff0c000ffddfd",
  "ffd290fffffff8c8c8fad98efffffffcffccfffffff9dfb9f0e042faef22ffe226ffc444f4f058f8c000f1",
  "d111g20/eaaaf6f444fcc8a9f8c8cdd8ccd9fbd9f9ded8c8d8c8ccf8c8e8dac9cfffc9cbdcfcdcd8c8c8fd",
  "dfd9d8e8cafafaeaffc8caffccccdcf8dfdacaccd9f9d9f8cfffdg12/eeaeafefcecdfccecd068fb444547",
  "f1d1f35fd88bc8c88fe94003424107ff444348fc8bcae0234ffffff064235a62f36f41034f66676df15bf4",
  "4447f1511376454f5g12/2622376f4576ffffffaffafe8cf88fffffffadfa8c8cffce8cf89caff8cffcf89",
  "cdffccc8df88c9ff99ffff9bdaefaaefff9acffffffcffdcd9df99d9df99d8cf8fcg12/affaaefffdddccf",
  "afcffffff0df00f1d3f9d2d080c8c88cece400cfffffffc889ccfcccc0c200c9df9bdffffffaf222efe26f",
  "ffd555d4f058d4d4f4c9d511d0f10fcg12/2e6f2e7f555dcc8adc840f5f2f284f9d9fff250a0f8e88cf84f",
  "88f24195ff44c5ffffffffe2a2fffffff06082faeaaaff418fff45c4f4f4dcf0ff80f15191f0418g14/2f2",
  "a2f6f4ccfcc8a8f068216ffffff1d9f17ff8b16fc8adea4821626925fffffffcf8b9e1d92169dfb9ffffff",
  "f36a236f68236f4cf5f4f8f97ffffff1f931f0493feg12/26a2366fc6f6cc8a9ef51f55fc01ff1d1f15fff",
  "fff8cc9ce9c41842f114ff411f6fffffffc0104ffffff86f124262326f40124ffffff5f159504010f15111",
  "5f411f4g12/66e766ffffffcc8f8c2f08960f080f1d9f17250806ccccefc44c46f5195ff408f6cfccde8c0",
  "8269df99f0e182636ba26f5dd77fc4f464f1d871c0c061719f70418f6g12/262aaeef4c56cefa8ef40f1ff",
  "c888ffdfff5f50804fd99dff4f004f4554ff50094ff8fccfc0604fdffddf60224fe2236f400a6f44444ff0",
  "5f5f40104fffffff636f6g13/662f6fff444ffafaefc88fcfc8afffffffffd88fcfcccfefc8ffcfc98fffc",
  "a8fcffabfefc88fffdf9fdfe88fefefafeffaafefcccfcffaffffc88fdffbbffffbafeg13/eaefeffddfdf",
  "c8afc2623f62f63ff3f7ff7676ff6aeabfef623f6f63bfff737f7afabfe2f23f7ffffff2723f62623f6fe2",
  "7f6feeffeffffff6667f63f33fff6f3f6g12/2623f66f67f6eebbfeac899cffffff3d3f15650804acc8cef",
  "fffffa4104ff4009faf88ac2c1004bdf99d26f226262e26f51137f444446ff5852f000435111524f0f4g12",
  "/2622f66f46c4ec8a8e1400151d131f5d5f5537483f9d88ded4f45434305ff40f149f889c1d0014fff99d3",
  "620347733f7f40435f44f545f07d51500145555551410f5g14/aabeff4454dcca9c26f236ffa22fbfbfff2",
  "7baa6afaafea6e736aebaefffffffafaeae3ea226bfffbf26a2f626a3f6f6a726fee666efffafffffff3fb",
  "33f26bff6g12/26a22effffffeeaaae8ec89cffffff1d5f1dedca8c8cc8df8dcc8ca550fff4f45e8fc88c4",
  "c600cffffff17713d3ff26ef4c46cf444ff6f6f8d15440c1d511d2672feg12/6f666e6f454fffffbff40f9",
  "4ffffffbd1f35a50f0fffffff9cff8ca43fcff62f36ffafaeffff049fff9d8e0ff4fe2f2efffffff66f66c",
  "f0f85g12/841ff6g18/ef4f44cc8f8cg288/0440b48cc8af1d5fb5edc8af8cd8fe84f0a42452effff0bf8f",
  "c8ac0c50a4fdf9bd57d5f5fffffff553f5f6f6eedfcdbd2440fc1559b50458f4g12/2662be6f45e5ffffff"]

/-- Packed bitset 1 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask1 : Nat := sunMask% [
  "g144/84ff9484ff8f9dff95a5ff84fcffce84fff4a4fffff4ff948fff8c9dff959dff9dffffffa6ffa6g10",
  "/c4ffffff8fff8495ff9f95fff5g12/a6ffa6efffc4ccff8c04101404100f1d1f152518048c98ce8410046",
  "4544ff41014ff988c0c1004ffffff061024f63226f41f24ff54444f1585ffffff9d999d2632f6g12/26f22",
  "6ffffffcc9a8c26f23626222f3f3f3727fa26aeaaeea6ff2626326ff62236afaaae2ef226ffffff2622262",
  "62226f62226f777776f27a72622263733372632f6g12/3733376f666fffbbbf04013404012f1d1ff525092",
  "48c89eefcf9acfffffff401f4afabae0c012f9df9bd06012ffffffff51135f445645f15b54f45641511350",
  "41ff4g12/2623266f4564cc8bac0421f40421fffd3ff5ededfcaeabfe8421f42633fff42fff8fa9fc0c21f",
  "49df9fd0621f42623f6f42ff4f465f44f25f50421f4ffffff1531f5g12/6667f66f65f4ffffff151155f51",
  "15f1d1f553519ff9d99df9511553511fff511559f99dd7f7777ffffff171f75373377f51175f555555f1fd",
  "515115f1511551511f5g12/373377g12/8cf89cf4ffff1dff1d25f80fffffff84f00cacf8cffcf89ccffcc",
  "c4cf44cffffff17f1fdaefaaefcf8acf4f44c4ff58d15f11d15f11d26f2feg24/ccfa8ca6223fffffff9d1",
  "f1fa50a1f8c8adf84021g13/8f8f9f8c021f9dfb9ff6023faeaabffffffff557ffcf079fffffff9dfb9f84",
  "12g14/a6223fffffffcc8a9f8c88fc2e222f1d1f152d08048c88fe8c00042c104ffc00148f888c4c44449d",
  "f99d0e00242e2226fc0024fcf4444f05850c00041d11152ef2g14/aeaaae6f4444cc8a8cffffff0c000fdd",
  "dfdffd080fffffff8c888fac98cfffffffcfcccfffffff9df99f0e002f2ef22ffe222ffc444f4f058f0c00",
  "0f1d111g19/aeaaaf6f444fcc8a8f8c8c9d8c8c8f9d9f9dad8c8d8c8ccf8c8c8dac9cfffc8c9dcfcccd8c8",
  "c8d9dfd9d8e8cadaeaeaffc8cadfccccdcf8dfd8c8c8d9d9d9d8cfffdg12/aeaeafefcccdcccecd040f344",
  "4447f1d1f35ad88bc8c88fe84003424107ff400348f88bc0c0034ffffff060034262f36f40034f666765f1",
  "5bf44447f1511354454f4g12/2622366f4474ffffffaefabe8cf88fffffffadf88c8cffce8cf88cacf8cff",
  "cf89ccffccc8cf88c9df99d9ff9bdaefaaefcf8acffffffcffd8d9df99d9df99d8cf8fcg12/aefaaefffdd",
  "dccfafcffffff0cf00f1d1f1d2d080c8c88ce8c000cfffffffc889ccfcccc0c000c9df99dffffff2e222ef",
  "e22fefd555d4f058d4c4f4c1d111d0c10fcg12/2e2f2e7f555dcc8a8c040f1f0f080f9d9fff25080f8c88c",
  "f84f80f24184ff44c5ffffffffe2a2fffffff06082faeaaaff408fff44c4f4f4dcf0ff80f15191f0418g14",
  "/262a2f6f4c4fcc8a8f048216ffffff1d9f17f58a16fc8ade84821624925fffffff8f8a9e0c82169dfb9ff",
  "fffff26a236f48236f4cf5f4f8797ffffff1593170492f6g12/26a2366fc6f6cc8a9ef51f15f401ff1d1f1",
  "5ffffff8c89ce8401042f114ff401f4fffffffc0104ffffff06f124262326f40124ffffff5f159504010f1",
  "51115f411f4g12/666766ffffffcc8b8c0f08160f080f1d1f17250806cccccec44c4635195ff408f6cfccc",
  "e0c08069df99f060826262a26f55d77f44f464f0d870408061519f70418f6g12/262a266f4c46ccfa8ef40",
  "f1ffc888ffdfff5f50804fd99dff4f004f4544ff40014ff8f8cfc0004fdfdddf60024f62226f40024f4444",
  "4ff05f5f40004fffffff632f6g13/622f6fff444feafaefc88fcfc88fffffffffd88fcfcccfefc8ffcfc98",
  "fffc88fcffaafefc88fffdf9fdfe88fcfeaafefeaafefcccfcffaffffc88fcffbbfffebafeg13/eaafeffd",
  "dfdfc8afc2623f62623ff3f3ff7676ff6aeabfea623f6f633fff733f7afabfe2e23f6bffbff2623f62623f",
  "6f623f6feeffeffffff6667f63733f7f6f3f6g12/2623f66f67f6eeabfeac889cffffff3d1f15250804ac8",
  "8ceffffff24104ff4001faf888c2c0004bdf99d26f226262226f51135f444446ff5852f000435111524f0f",
  "4g12/2622f66f4444ec8a8c14001415111f5d5f5535081f9c88ded4f45434105ff40f149f889c1c00149df",
  "99d1600343733f7f40034f44f545f05951400145555551410f4g12/beaabe7f4454dc8a9c26a236f6a22fb",
  "fbfbf27aa26aeaaeea6a226aebaefffffffafaaae2ea226bffbbf26a2f626a2f6f6a226f6e666efafaffff",
  "fff37b33726bff6g12/26a226ffffffeeaaae8cc89cffffff1d5f1dadc88c8cc8ce8cc88c2450fff4f45c8",
  "fc88c0c400cffffff17513d26622ef4446cf444ff4f4f8d04400c15511d2672feg12/66666e6f444ffffbb",
  "ff40f14ffffff9d1f15a50f0fffffff8cff8ca41f4ff62f36afafaefcff049dff9d860ff4a62f26fffffff",
  "66f66cf0f85g12/841ff4g18/ef4f44cc8f8cg288/0440b48cc8af1d5fb5adc8af8cc8ee84f0a42450efff",
  "f0bf8fc8ac0c40a49df9bd5755f5fffffff551b5f666e6cfcdad0440a41551b50450f4g12/2662a66f44e4",
  "ffffff"]

/-- Packed bitset 2 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask2 : Nat := sunMask% [
  "g144/84ff9c84ff8f9dff95a5ffc4fcffce84fff4a6fffff4ffd4cfff8c9dff959dff9dffffffa6ffa6g10",
  "/c4ffffffcfff8495ffbf95fff5g12/b6ffa6efffc5ccff8c05141404908f1d1f152518058e98ce841084f",
  "4d44ff41014ffb98c0c1004ffffff065064f6322ef41f27ff74444f1785ffffff9d999d2632f6g12/36f22",
  "6ffffffcc9a8c26f23626322f3f3f3727fa26aeaaeea6ff6626326ff62636afeaae2ef226ffffff2622262",
  "72326f622a6f77f7f6f27a73622a63733372632f6g12/3733376f666ffffbbf04013c04092f1d9ff525092",
  "48e89eefcf9bffffffff401f4afabae0c212f9ff9bd06412ffffffffd1135f545645f1dbd4f45641f91370",
  "41ff4g12/6663266f4564cc8fac0421f41421fffd3ff7ededfdaeabfe8421f42633fff42fffafabfc0c21f",
  "49dfbfd0635f42663f6f52ff4f465f44f75f50421f4ffffff1539f5g12/6667f66f65f5ffffff151555f51",
  "15f1d1f553f19ff9d9bdf9511753511fff751559f99fd7f7777ffffff171f7537f37ff51177f555555f3fd",
  "515115f1511551519f5g12/37337g13/9ff89cf4ffff1dff5d25f81fffffff84f01caff8cffff8dccffcdc",
  "6cf44cffffff57f1fdaefaaefcfaacf4f44c6ff58d15f15d15f91d2ef2g26/ccfaaca6a23fffffff9d1f1f",
  "a50a1f8f8adf84021g13/8f8f9f8c02bfddfb9ff60a3faeaabffffffff557ffcf0f9fffffffddfb9f853ag",
  "14/a6223fffffffcf8a9f8c8afc2e222f1d1f152d08858c89fe8f00042c144ffc8034afa88c4cc44c9df99",
  "d2e41642e6226fc2024fcf6444f05850f04051d11152ff2g14/aeaaae6f4444cc8a8cffffff0c000ffddfd",
  "ffd290fffffff8c8c8fad98efffffffcffccfffffff9dfb9f0e042f2ef22ffe226ffc444f4f058f0c000f1",
  "d111g20/eaaaf6f444fcc8a9f8c8cdd8ccd9fbd9f9ded8c8d8c8ccf8c8e8dac9cfffc9cbdcfcdcd8c8c8fd",
  "dfd9d8e8cafafaeaffc8caffccccdcf8dfdacaccd9f9d9f8cfffdg12/eeaeafefcecdfccecd068fb444547",
  "f1d1f35fd88bc8c88fe94003424107ff444348fc8bc2e0234ffffff064235262f36f41034f666765f15bf4",
  "4447f1511376454f5g12/2622376f4576ffffffaffafe8cf88fffffffadfa8c8cffce8cf89caff8cffcf89",
  "cdffccc8df88c9ff99ffff9bdaefaaefff9acffffffcffdcd9df99d9df99d8cf8fcg12/affaaefffdddccf",
  "afcffffff0df00f1d3f9d2d080c8c88cece400cfffffffc889ccfcccc0c200c9df9bdffffff2f222efe26f",
  "ffd555d4f058d4d4f4c1d511d0f10fcg12/2e6f2e7f555dcc8adc040f5f2f284f9d9fff250a0f8e88cf84f",
  "88f24195ff44c5ffffffffe2a2fffffff06082faeaaaff418fff45c4f4f4dcf0ff80f15191f0418g14/2f2",
  "a2f6f4ccfcc8a8f068216ffffff1d9f17ff8b16fc8adea4821626925fffffffcf8b9e1d92169dfb9ffffff",
  "f36a236f68236f4cf5f4f8f97ffffff1f931f0493feg12/26a2366fc6f6cc8a9ef51f55f401ff1d1f15fff",
  "fff8cc9ce9441842f114ff411f6fffffffc0104ffffff06f124262326f40124ffffff5f159504010f15111",
  "5f411f4g12/66e766ffffffcc8f8c2f08960f080f1d9f17250806ccccefc44c46f5195ff408f6cfccde0c0",
  "8269df99f06182636ba26f5dd77fc4f464f1d871c0c061719f70418f6g12/262aae6f4c56cefa8ef40f1ff",
  "c888ffdfff5f50804fd99dff4f004f4554ff50094ff8fccfc0604fdffddf60224f62236f400a6f44444ff0",
  "5f5f40104fffffff636f6g13/662f6fff444ffafaefc88fcfc8afffffffffd88fcfcccfefc8ffcfc98fffc",
  "a8fcffabfefc88fffdf9fdfe88fefefafeffaafefcccfcffaffffc88fdffbbffffbafeg13/eaefeffddfdf",
  "c8afc2623f62f63ff3f7ff7676ff6aeabfef623f6f63bfff737f7afabfe2f23f7ffffff2723f62623f6fe2",
  "7f6feeffeffffff6667f63f33fff6f3f6g12/2623f66f67f6eebbfeac899cffffff3d3f15650804acc8cef",
  "fffff24104ff4009faf88ac2c1004bdf99d26f226262e26f51137f444446ff5852f000435111524f0f4g12",
  "/2622f66f46c4ec8a8e14001515131f5d5f5537483f9d88ded4f45434305ff40f149f889c1d0014fff99d3",
  "620347733f7f40435f44f545f07d51500145555551410f5g14/aabe7f4454dcca9c26f236ffa22fbfbfff2",
  "7baa6afaafea6e736aebaefffffffafaeae3ea226bfffbf26a2f626a3f6f6a726fee666efffafffffff3fb",
  "33f26bff6g12/26a22effffffeeaaae8ec89cffffff1d5f1dedca8c8cc8df8dcc8c2550fff4f45e8fc88c4",
  "c600cffffff17713d37f26ef4c46cf444ff6f6f8d15440c1d511d2672feg12/6f666e6f454fffffbff40f9",
  "4ffffffbd1f35a50f0fffffff9cff8ca43fcff62f36ffafaeffff049fff9d860ff4f62f2efffffff66f66c",
  "f0f85g12/841ff6g18/ef4f44cc8f8cg288/0440b48cc8af1d5fb5edc8af8cd8fe84f0a42452effff0bf8f",
  "c8ac0c50a4fdf9bd57d5f5fffffff553f5f6f6eedfcdbd2440fc1559b50458f4g12/2662be6f45e5ffffff"]

/-- Packed bitset 3 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask3 : Nat := sunMask% [
  "g578/dfffffbg14/dffbg20/dffbfff5g13/dg11/bff7ffdff7ffbfffffdfffdfdg32/5dfdg11/bg27/3g1",
  "3/bffd1fb5ffffffff9g16/7fff5fdfffdg14/dffdf5g21/5f5g297/73g43/9f9fbf9f97ffdfffffff9g17",
  "/d7ffffbfffffffffdfff9fdg29/dfbfdg166/d5g13/bfddg11/dg16/d57g10/77fffd7dfffffffffddff9",
  "fdddg28/57g28/dfddfddffffffffbfddg10/ddff9f9dffffffff9f9g23/bdfffffdg37/dffdffdffffbf7",
  "fff7g11/bdbffdg17/7b79ffdffbg11/7ff77g11/b7fffffffff7ffffffff1ff5b77ffff7g23/7g28/9dff",
  "ffdg24/ddfffffdfffffffffbg11/bg17/9fdffffdg29/ddffffdg22/bg21/bfbfffdffdfffffffffdg16/",
  "bg11/bfffffdfdfffdf9fffddg22/ddfdff9fffffdf5f7fbg13/dfffdddfffffffffdd7g25/5fdd7ffffff",
  "fffbfffffdddg11/9fdf9dbg27/ddffff9f9g23/dg13/bg11/dfffff9fffffdg21/bg19/9g35/dg153/bg1",
  "3/7ffd7ffffdg29/dffffffff7ffd3g11/7fffffdg11/dfbffdff7g39/9fffbfbg11/77g16/7ffff795ffb",
  "ffdg14/b73dffffffffbff7ffffffffbdg19/7g21/57dg198/bg17/bg35/bg43/dddg13/7ffd7fffdddg17",
  "/dfffffffffddg12/7g11/77ffddg14/7fdfd57ffdf5g23/dffffdfffd5f77g14/dg14/3fffffffbfff9f9",
  "fff9f9dffffffff3fb5fdg30/5fd5f5g32/dffdffff77g12/7ffff7g12/bg11/bfffbfbg27/b7fffff7g12",
  "/3fffbf7ffff7g33/d9g19/9fddffffffffbfdffffff7dfdfddff5ffdffffffff1ff7bg31/9fd59f7ff7g2",
  "3/dffffffbfffffbg31/bfffffffffbg19/bg75/bg433/"]

/-- Packed bitset 4 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask4 : Nat := sunMask% [
  "g770/bffd1fbfffffffff9g41/dffffdg21/7f5g297/77g43/9f9fff9f9g29/d7g14/dfffdfdg29/dfbfdg",
  "167/7g13/bffdg41/77g19/dfffdg28/5g31/dfffdffffffffbffdg14/dfdfffffffffbfdg71/dffdg45/7",
  "ff9ffdg17/7g32/5ff7f77ffff7g23/7g28/9dffffdg24/ddg45/9ffffffdg29/ddffffdg22/bg27/dffdg",
  "26/bg17/dfffffdf9fffdg26/dff9fffffdfffffbg17/ddg52/bg19/bfdf9fbg27/ddffffbfbg23/dg13/b",
  "g11/dfffff9g27/bg19/dg35/dg170/d7ffffdg38/7g33/dg51/bfbg29/7ffff7ffffbg17/bg11/bg54/5g",
  "442/ddf7g15/dg14/3fffffffbfff9f9fff9f9fffffffff3fbdfdg30/5fdff5g32/dfffffff77g42/bfffb",
  "fbg27/bffffff7g16/bffffff7g57/dffffffffbffffffff7ffdffdg14/1ff7g35/7ff7ff7g23/dg54/bg1",
  "9/bg75/bg433/"]

/-- Packed bitset 5 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask5 : Nat := sunMask% [
  "g770/bffd3fb7g25/7fffffdg18/dffff5g21/5f5g298/7g43/9f9fff9f9g11/9g17/dg15/dfff9fdg29/d",
  "fbfdg181/bg44/7g53/77g28/dfddffdffffffffbg17/9fddffffffff9f9g68/dffdffdg24/bg20/7ff9ff",
  "dg14/7ff7g13/7fffffffff7ffffffff5ff5f77ffff7g23/7g34/dg24/ddg15/bg31/dffffdg29/dfffffd",
  "g50/dffdg26/bg17/dfffffdf9fffddg22/ddfdff9g25/dffffddg51/bffffffddg11/9ffffdbg28/dffff",
  "bf9g37/bg11/dfffff9g254/dfffffdg29/dg11/dbg17/dg11/dffffdg78/7ffff7g89/57g199/bg17/bg2",
  "24/df7g15/dg14/3fffffffbfff9f9fff9f9dffffffff3fbdfdg30/5fddf5g32/dffdg36/bg17/bg27/b7g",
  "22/bffffff7g54/9ffdffffffffbffffffff7ffdffdff5ffdffffffff1ff7g35/5ff7ff7g23/dg584/"]

/-- Packed bitset 6 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask6 : Nat := sunMask% [
  "g756/3g13/bffd1fbg51/dffffdg23/5g298/bg43/9f9fbf9f9g29/dg15/dfffdfdg29/dfffdg181/bfdg2",
  "9/df7g15/dg15/9fffdg60/ddfddffffffffbfdg15/9fdfffffffffbfdg30/dg92/9ffdffbg47/1ffff77f",
  "fff7g23/7g29/dffffdg24/ddg45/dg36/dg59/dg26/bg17/dfdfffffffffddg22/ddfdffffffffdfffffb",
  "g17/ddg52/bg21/dg31/ddg44/bg11/dfffff9g27/bg55/dg301/bfbg12/7g16/7ffffffdffbffdg14/bff",
  "dffffffffbg32/7g21/dfdg296/dddg16/dffffdddg17/dg35/7fffddg16/dfd5fffdf7g32/dff7g15/dg1",
  "4/3g11/9f9fff9f9fffffffff3fbdfdg30/5fdff5g59/7g24/bfffffbg27/bffffff7g12/bfffbffffff7g",
  "34/9g19/9fddffffffffbfdfffffffdfdfddg14/1fffbg33/df9f7g26/dffffffbg47/bg19/bg75/bg433/"]

/-- Packed bitset 7 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask7 : Nat := sunMask% [
  "g756/3g13/bffd3fbg26/7g24/dffffdg23/5g298/7g43/9f9fbf9f9g29/dg15/dfff9fdg29/dfffdg167/",
  "7g13/bg33/7g94/dfddfddffffffffbfddg14/9fdfffffffffbf9g74/dg22/bdbg23/9ffdg18/7g11/b7g1",
  "8/dfffbf7ffff7g23/7g28/ddffffdg24/ddg15/bg31/dffffdg29/dfffffdg22/bg27/dffdfffffffffdg",
  "16/bg17/dfdfffdf9fffddg22/ddfdg10/5f7g15/dffffddg11/7g39/bffffffddg11/bfffffbg28/dffff",
  "ffbg23/dg13/bg11/dfffff9g27/bg232/dg41/dg18/dg11/dg83/7fffff9g23/bg64/dg200/bg17/bg223",
  "/dg18/dg14/3g11/9f9fff9f9fffffffff3fbdfdg30/5fdff5g59/7g12/bg17/bg27/b7fffff7g16/bffff",
  "ff7g33/ddg19/9fddffffffffbfdfffffffdfdfddff5g11/1fffbg33/dfbf7g26/dffffffbg37/bfffffff",
  "ffbg19/bg75/bg433/"]

/-- Packed bitset 8 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask8 : Nat := sunMask% [
  "g288/5ffff4bfffag13/dfffceg10/7fffff9fffffaf5fffd7ffffff7g16/7ffffe67fffeg35/27g16/7ff",
  "fff2g15/afeg11/6fffbfbfffefffffff3fffffffffaf2fffffffffa7g10/b7efffffffffbffffff7g16/b",
  "7bfffefeg151/cfedfcffeg27/ag13/afffbfbg12/dfcffffffffbffefffffcg18/dffdfdg18/efedfdg19",
  "8/effffe7g28/efff7ffeg53/efe77g19/9fdfdg19/8f8fff9f9g11/8fbg15/d7g14/dfff9fcg17/afa77f",
  "ffffffdf8f9g181/bfffeg25/3fff6g10/7ffffefef7fffeg10/7g22/efefffe76fffefffffefffafffbg1",
  "0/d9d9f9dcfffffffag13/cdfd9fdd9ffffdff8f8fag16/dcfffffffeg29/efafffefcffdffcfdd4fcff57",
  "fff7g10/dbd9f8g18/7b78fcdfcffff37ffffff5fc77fffffffffb7b7ffffffffb7ffcfdfffdffdbf6fdff",
  "5g12/2faf376fef76ffffffefffffafffag13/bfffceg10/efffffdddffffc9fff9dg10/bg25/dfffffdff",
  "ffdcffffeg12/afffaffffffdfffffdg22/9d9fcfdeg14/bfbfdfcffc9fbf9ffffdg16/afffffdddfffeff",
  "fdfdfdfdfdf9fdfddfcg14/efbeffddfddf9fffefef7f2fag13/dfffedcfffffff6fff7g15/bf3g21/bfff",
  "fffdcf6fffefefff8ffffdbg19/2faf6f7ffdffffaf9fcfcffeg16/9fffeffeffffffag11/cfcffe9f9fbg",
  "21/afbeffcfdfeg19/dg15/afefbeffdfffffag11/eg15/9fcfefffffffbfffefffdg13/ddffffff9fffac",
  "g24/dfdf8fffffbfffdffcg14/efeeffffffdffffdeffffeg15/d9fdffdeg16/dffdffdff9ffdbfffffffe",
  "ffdeeg16/dfffffefdffdcedffdffcg21/aeg52/6ffff59g11/dg28/5cg40/7fffff56fffffbg145/efeff",
  "eg23/eg18/afeffeg12/bg13/effeffeffeg23/eg12/effffeefeffeeg152/5f53ff7g11/dfffffffeffff",
  "ff3fffffffbfff9f8fff1f9df5fffdff3fb5fdg14/cfff7fafffffffff5fd5f55fd7f5g14/affeffcdfcff",
  "cffd7ff7f6g17/7bfafffffffffbg17/3fbff7ffffff7ff7feffffffffa7a6ffe7ffffffefffffffffbfbf",
  "7ffff6g12/3ff7beffffffffeg25/9f9ffdffffffffaffffffff5df9ffdef5ffd1fffffff1ff53g11/efff",
  "ffff6fffefdffdff5fffbf6ff7g20/6ff56fffffbfffdg19/3g13/afffffffffbg19/8fcg23/efeg13/eg2",
  "3/efcf6fefffbg433/"]

/-- Packed bitset 9 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask9 : Nat := sunMask% [
  "g312/dfffdg11/7fffffdfffffbf5ffff7g23/7fffff7g392/bfffbfbg56/dg21/dfdg342/9f9fff9f9g11",
  "/9fbg15/dg15/dfff9fdg29/dfdfdg181/bg44/7g23/7g29/77g43/bg29/bfbg81/7fff7g13/bg20/7b79f",
  "fdg14/5ff77g11/b7fffffffff7ffffffffdffdbf7ffff5g22/77g34/dg24/ddfff9g11/bg25/dfffffdff",
  "ffdg29/dfffffdg44/bfbfffdffdffbf9g21/bg23/df9g27/ddfdg33/ddg27/bfbg21/bffffffddf7fffff",
  "ffff9ffffdbg25/7fffffffbf9g49/dfdfffdfbfbg51/dg29/bg29/dg17/dg13/dg11/bg29/9fffffbfffd",
  "g54/dfffffdg29/dg11/dg18/dg11/dffffdg78/7ffff79g88/57g217/bg224/df77g14/dg14/3fffffffb",
  "fff9f9fff1f9df7ffffff3fbdfdg30/5fddf5g32/dffdg23/7bfbfffffffffbg17/bfbg23/b7b7fff7g16/",
  "bfbf7ffff7g54/9ffdffffffffbffffffff7dfdffdfffffd9fffffff1ff5bg25/dffdffdfffff7g26/dfff",
  "fffbg577/"]

/-- Packed bitset 10 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask10 : Nat := sunMask% [
  "g316/dg11/7fffff9fffffbg30/7ffffe7g40/67g38/bfeg11/6fffbfbg23/6fffffffffb7g22/bffffff7",
  "g16/b7ffffffeg156/eg65/eg39/dg229/eg33/7g82/dfdg21/9g17/dfbg35/dg21/bf7g11/dg275/effff",
  "f6g17/bg59/ag17/eg57/dfffffff7g10/dffff9g18/7f7ffddfeg14/dg11/bff7g26/dff7g14/bf77ffff",
  "76g16/ag17/ceg10/efffffdffffffeg16/bg59/ag57/bfbfffdg29/bg23/dfdg23/bfffddg36/cg51/bff",
  "fffffcg11/8g27/bf6g11/9fffdffeg23/eg20/dffeg80/dg79/ag29/eg48/eg15/dfffffdeg40/dg35/dg",
  "25/eg52/effff79g40/7g41/7fffff57g156/eg23/eg53/eg47/efffffeg153/dg17/dg22/bfffff9g18/d",
  "g34/ddg22/bfffffddg11/7g22/bg54/7effff7g16/bg24/7bg40/dg17/7dg22/dg29/dg35/56fffffbg57",
  "7/"]

/-- Packed bitset 11 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask11 : Nat := sunMask% [
  "g442/7g15/bg13/7fffffbg11/7fffffffffbf7fffffffffbg643/7g43/9f9fff9f9g11/9g17/dg15/dfff",
  "9fdg29/dfffdg181/bg33/7g65/7g28/dfddfddffffffffbg13/ddff9fddffffffff9f9g68/dfffffdffff",
  "ff7fff7g11/bdbg21/b79ffdffffff7fffffff5fff7g11/b7g18/dffdbf7ffff7g22/77g34/dg24/ddfffd",
  "g11/bg25/dfffffdffffdg29/dfffffdg22/bg21/bfbfdfdffd9fffdg21/bfffffdddfffffffdfdfdfdfdf",
  "9fdfdg23/ddfddg11/7g15/dffffddg11/7g39/bffffffddg11/9ffffdbg25/7ffdffffff9g23/dg13/bg1",
  "1/dfdfff9fbg23/bfbg27/dg77/dg13/dg11/bg27/df9fffffbfffdg55/dffffdg29/dg11/dg30/dffffdg",
  "78/7fffff9g88/d7g199/bg17/bg242/dg14/bg11/9f9fff9f9dffffffffbfbdfdg14/dg15/dfddfdg35/d",
  "g23/7g12/bg17/3fbfffffffff7g13/bfbg23/bf7ffff7g52/9f9ffdffffffffbfffffffffdfdffdff5ffd",
  "dfffffff1ffdbg25/dffdffffffbf7g26/dffffffbg23/3g13/bfffffffffbg19/9g75/bg433/"]

/-- Packed bitset 12 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask12 : Nat := sunMask% [
  "g293/7g22/dg11/7fffff9g36/7fffff7g40/7g23/7g15/bg13/7fffffbg11/bfffffffffbf7fffffffffb",
  "7g29/7g16/b7g594/7g23/dg21/dg17/dfbg35/dg23/7g11/dg215/7g94/dfdff9ddg21/ddfdg14/9fbg66",
  "/dffffddfffff7ffff7g10/dfdg21/7f7fffdfdffffbg10/77g11/b7fffffffff7g19/5g16/37ffff77g34",
  "/dg17/ddfffffdffff9g11/bg36/dg22/bffffffdfffffdg44/bfffffdfffffbfdg21/bg19/dfffdg29/dd",
  "g35/ddg27/bfbg21/bffffffddg11/9ffffdg22/bf7g11/9g59/bg29/dg125/bg100/dg41/dg35/dg83/59",
  "g40/7g47/57g460/dg22/bfffff9fffff9g11/bdfdg32/ddfdg20/bfffffddfdfffffdfff7g52/bg24/7ff",
  "fff7g41/7g41/dg17/5dg11/dg10/53g28/dg35/57fffffbg577/"]

/-- Packed bitset 13 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask13 : Nat := sunMask% [
  "g148/bg31/bfffffffffdfffffffdg41/dfff9fffffffdg27/dfffffbffffff7ffffdfdffff73ffbffffff",
  "ffbfbfbfffff7fffb997g18/1fdd7fffffffffbff7fffff7g12/bfdb9f7fbbf7g24/dfffdg11/7g10/b3ff",
  "fbbg10/bf7g29/7fffffffffbfbfff7g13/bfff7bfffffbg22/7g15/7f7d7ffffff7ffffbffffbfffffbbg",
  "10/9fdffffff5ffffffffbffffdg11/5b35ff5ff7ffffffff5d75dfdf37g26/7dffffffbfffffffff7g15/",
  "bfbfffffffff3f3fffff7fffffffff5f7ff7ffffffff3ffdg24/5f7ff5ffffffdfbffdg20/7ff5ffffffff",
  "7fffff7fff9g14/bffbfbbffbf1ffffff9fdffffffff7g11/1f7fffffffff9f7fff7ddfff7fffdf195f9f7",
  "f5ddffbfdg228/df5g29/5g15/dfffdfdf7g27/dfffdg151/7f7f5g11/3fffffffbfffbfbfdg27/7f7f3ff",
  "fffffff7f7fff5fdfff7fffdffbff1f7b1g27/7f7g16/dg22/bfffbf9g15/dfdffffffffdbf9g33/dfdg43",
  "/bfffffffdffff7ffffbfbffdffbffb37fffffffffdf7g22/3g11/37g12/5fff7f5ffb377ffff7g21/df7g",
  "24/bfffbfbfffdfbg15/dfffffffdg15/bdg10/bdg12/dfff9fbfffbffffffdg22/ddg18/bfffbfbfffbg1",
  "0/bbg28/bg16/bg21/bfffbfffbbg29/bffffdf5fff7d5f9fffffbffbbf9ff9ffbffbbfff3f7fff7g21/1f",
  "1d3fffffffff3bffff5ddg13/1ffb3g27/5ddffffbbg13/9fffb7ffff37fffbdfffffffbfff7g13/dffff7",
  "g22/37g53/7dg302/ddg10/bbfffffdg11/7ffff995g17/dffff7g10/bg17/bg13/7g21/d55ffffbg148/b",
  "ffffffffbg20/bg32/bg35/bffbfffffbg29/bffffdddg12/57fff7fffdddfffffffffdfffff7ddfffffff",
  "ff5ff7g20/7f77ffddg14/7f5f557ffff5g20/5fdfffffffff5fffff7fffdffff5g26/7fffffffffdfdfff",
  "ffffff3f7g11/7ff5ff5fffffffff5f59f55f5ff55f7bf5g48/7ffff7g10/37bg17/7ffff7ffffff7g15/3",
  "ffffff7g12/3fff3f7ffff7g32/d99fffffffbfffbffffbbf9fd9ffbfffbfbf5g15/5f7fffffffff1f7fbf",
  "ffffffffdffdffddffff7g11/5b9d7f7g23/7ddfffffbfffff9fffffffbfffb7g12/bfffbg11/b7g11/7ff",
  "ffffbg41/dffff7g24/dfff9g433/"]

/-- Packed bitset 14 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask14 : Nat := sunMask% [
  "g148/bg31/bg63/bfffffffdg33/bg469/3g31/bffdg36/dffffdg23/5g33/bffffffffbg31/9g11/bffff",
  "ffddfffffffffd9ff9ffffddffffdg282/dg29/dfffdg181/bfdg31/7g15/dfdg10/bff1ffb5g73/bfdg27",
  "/bfdg33/dfdg43/bg65/7g11/bg17/7f5fff7f7ffff7g23/7g143/dg69/bg16/bg60/bffffdg21/9ff9g38",
  "/5fddg10/bbg20/5ffbg28/ddfffffbg38/bg45/bg55/dg314/bffffffdg11/7ffffb9dg22/7g10/bg17/b",
  "g13/7g21/df5ffffbg250/bg35/bffffdddg21/dddg17/dg35/7fffddg16/df57fffff7g96/3g35/5ffff5",
  "5ffff5g112/bg19/bfff3g40/99g16/bff9ff9ffffffffbfdg27/1fffbg33/db9f7g26/dffffffbg47/bg9",
  "5/bg433/"]

/-- Packed bitset 15 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask15 : Nat := sunMask% [
  "g180/bg17/dg41/dfff9fffffffdg33/bg155/7g11/3fffbg13/7g29/7fffffffffbg110/dffffff5g13/d",
  "g14/7ffdff7ffffffffdff5dfdff7g216/bg10/dg20/9f7fffffffffbf7ffffddfffffffdfdf5f9fff5ddf",
  "fffdg228/dg47/dfffdfdg29/dfffdg167/7g13/bg29/7fff7g11/7g19/3fff7g29/7g43/bfdg15/dfdfff",
  "ffffffbf9g79/bg17/bfbg22/7g22/7g11/37g12/7fff7fdffff77ffff7g23/7g34/dg25/dg15/bg11/bg1",
  "3/dfff9g36/dg28/bg57/bg25/bg41/5fffff7g13/9ffdg12/7g25/5ffd7fffffffffbffffffddg13/5fff",
  "3g28/dffffffbg37/bg17/dg27/bg377/dg11/7fffff95g22/7g42/7g21/d75ffffbg211/bg35/bg187/dg",
  "51/dfdfffffffff3g19/dg15/5fdff55ffff5g48/7ffff7g12/bg17/7g11/7g15/bffffff7g12/3fff3f7f",
  "fff7g33/d9g17/bf9fddffffffffbfdg15/5g11/1fffbg35/bf7g26/dffffffbfffffbg41/bg19/bg41/dg",
  "33/bg433/"]

/-- Packed bitset 16 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask16 : Nat := sunMask% [
  "g148/bg31/bg63/9g35/dg342/dg20/dg17/7ff7fffffffffd75dfdf77g27/dg32/bfbfffffffffbf3g29/",
  "3ffdg24/7f7ff5ffffffffbffdg23/5g42/bfbg29/bf7g28/95f9fff5dfffffdg312/dfffdg151/7f7f5g2",
  "5/bfdg29/7f7g15/7fffff7ffffffbff1f7b5g27/7f7g43/bf9g27/bfdg33/dfdg43/bg25/bffb37g11/7g",
  "22/3g11/3g13/7fff7f5fff7ffffff7g21/df7g30/bg46/dg65/dg39/bbg28/bg46/bbg34/dfffff7g15/9",
  "ff9g16/7g21/1f1dg10/3bg20/1ffbg28/5dfffffbg25/7fffbdfffffffbfff7g41/3g54/7dg303/dg17/d",
  "g16/b9dg33/bg17/bg35/dddffffbg148/bg29/bg32/bg35/bffbfffffbg29/bffffdddg13/7g27/dg35/7",
  "g19/7fdf57fffff7g96/3g29/7ff9f5fffffffffbf5g64/3g31/7g15/3g19/3fff3g39/d99g16/bff9ff9f",
  "fbfffbfbfdg27/1f7fbg33/7fffff7g31/bg35/bg11/b7g94/9g433/"]

/-- Packed bitset 17 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask17 : Nat := sunMask% [
  "g244/9g35/dg17/dfdfffff3g11/bfffffffff7fffff9g19/1fdf7g31/bfdfdg31/dfffdg23/bfffbg13/7",
  "g29/7fffffffffbfffff7g13/bfff7g29/7g15/7ffdg12/bg22/dfdg20/dg17/7ff7fffffffffd75dfdf37",
  "g26/7dffffffbg153/7fff9g17/bfbfffff7ffffffdg22/3f7g21/7ffffffd5f9f7f5dfffffdg276/dfffd",
  "g31/dfffdg151/7f7g21/bg35/7f7f7fffffffff7f7fff7fffff7fffffffff3f7f7g46/dg28/dg26/dffdg",
  "79/bfffffffdffff7ffffbfffffffbfff7g12/7g22/7g11/3g13/7fff7g12/7g23/7g30/bg57/bdg16/bff",
  "fffbffffffdg23/dg18/bfffffbfffbg79/bg50/dff9g11/9ffdg16/7g21/1f1dg10/3fffff7g15/5g31/5",
  "dg20/9fffffffffbfffffdg53/bg358/ddg17/dg11/7ffffd95g17/dffff7g64/d55g162/bg53/bg35/bg4",
  "4/ddg13/7g26/ddg35/7g19/7fff57fffff5g42/dffff5g65/dg29/5g53/7g10/7g31/7g15/3ffffff7g12",
  "/3fff3ffffff7g33/d9fffffffbfffffffffbf9ffdffbfffffffdg27/5f7g11/dg11/7g11/7fbfff7g23/7",
  "ddfffffbg13/bffff7g12/bg15/b7g65/7g24/dfffbg433/"]

/-- Packed bitset 18 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask18 : Nat := sunMask% [
  "g150/ddffdg14/dg10/bffffffdffdfffffbfddffdg17/bg19/dfffbf9dffbfddg16/bfffffffffdfddfff",
  "ff7ff7ffffddfffffff7g18/7fd7fffff1ffffdbf3fff3fffffff57fdffffffbg11/df7g11/9ffddg20/7f",
  "f7g19/777f7g11/3fbfbfffffffffb7ff7fff7f37ffffff3fff3fffffffb73f7777bf37f73ff7ff7g15/3f",
  "7ff777fff7g12/bfbfff7f7f7ffffffff55d7d555d7fffffff3f7f37bfbg16/d1df5ffffff5d3d3ffffdbd",
  "175d3ffffffffd1fb5f55ff57f7fff5ffd759fdd37f5fff5g20/5d75fdfffdg145/7fff7f77f7fffffffff",
  "7fffbfbfffffffffb55dfffffd55df9dfdff7f77ffffffff1f75ffff7ff51ff7f5fdd5ff7fffd7ff5f955d",
  "55d5dff5g12/b7bf7g158/7ff3g19/bg23/9fffbfbdffbffdff9ff7ff3g14/5g16/ddff9fd5g16/b7ff3ff",
  "fffffdfff9g151/7f7g11/7f7g13/bg29/3f7f7fffffffff7fffff7fff7f7fffffffff3f7f7g38/dddddfd",
  "fddfffffffffbfbf9d9ddfffffffbdddffffffffdfddfd9ddd9ffdfd9d9f9dbfffbfbg31/ddfffdg14/bfb",
  "ffffffdfdffddf7ffb75dfd7g11/bfbdg10/bdfffffdff75ffffffbfff7fffffff57ff75f7ffb7f5ffb5g1",
  "2/5fff7ff5fdf77dfff5g12/37ff377ffff7g13/dffdg13/9dffdfffffffbffffffdffdddffffd9dff9fff",
  "ff9ffffffdffffbfffffbdg12/ddff9fdfffbdfdfffdg12/bfffbfffffddfdfffdffffff5dfddfffffff3f",
  "3fbf9ddfdg15/bfbfdfdfff1f3d9ffdfdbg11/bfff3ffffd5ddfffffff5dffdf9ddfbf5fdg15/7fffbf7f5",
  "fdfddfffff57fdf7ffd5fffffffff3f3fdffddfffffffbd7f7fff7f7fffffffff3f3fffffff173d3fffbfb",
  "ff53ffffd7ddfffffff7fff3f55fd3g19/3fbf3f7f7ddfddff9g23/bg13/bg15/bfbfffbffdffdg11/bfff",
  "ffbffdffdg20/dg42/dg15/9fdfdfffffffbfdfffffdg11/df9g17/bfffffbg13/dfff9fbfffbfffdg27/d",
  "ffffffffddfdfffdg13/ddg11/dg10/dffdff9dfdbffdfd9f9ffdffffffbffffffffdg10/ddfd9f9ffdffd",
  "dg28/dfff9ffffffffdfddg11/bffdfddffffffff5ff7ffdfd95g10/37fdffddffff35ffff37fffffff5fd",
  "ddg19/7fff7g13/7fff7fffd55fffffffdddfffddg11/bfffffddfffffffffdddfffdfdfffffffffd9ffff",
  "dfdffffbg11/bffffdddg46/dg10/77ff7g12/7f7ff7ffbg10/77fffff3ff7bfbfff3f3fffffffff3f3ff7",
  "77fff7ffbff7g12/77fff73ffffff7fff7g12/77bff77f7ff7fffffffdfdfdg12/7fffffbdfdfffffffffd",
  "fdfffdfdffbfffff3dfdffffffff37fff77ffff7f5fff7fdfdfd7fffff7ffdf535fdf77ffff5g12/b7fff7",
  "7g12/ddf9fdddfffffffffbfffbf9d9ddffffffffdfdffffffff9f9fbf9d9d9fffffffbfbdbdfffffffd9f",
  "fdfddfdg13/dddddddddffdg14/bfbfffddddddff9dg10/7fffffff3fbfb7g12/bg17/3fbff7ffffbf3fbf",
  "f777bff7f7bffffffff7g12/3fff3f77fff7g12/77g38/bf9fddffffffffb55dfffdff5f9fddbf5d7d5fff",
  "ffff177d3f7ffffff5dffff55dff7f7fff55ff3fff7f3f77g16/7fff7f7f5d5fffffbff55fbg13/bf3f3g1",
  "3/bfffffffff3fffbg15/9f1fffffbf7g15/7g16/7g29/dffbg295/dg15/bg13/3g17/3fffb7ffffbdg13/",
  "7fff5f7g16/1fffb557fff5g30/"]

/-- Packed bitset 19 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask19 : Nat := sunMask% [
  "g327/d7fffff9fffffff7fff7fffffff7ffdg84/7g15/bg13/7g17/7g11/7fffffffffbg375/bfbfffffff",
  "ffbfddfffffffddfdffdffff7fffffffff9f7fffffffffbffffffddfffffffdfffdfdfff5ddffffdg178/7",
  "g43/9fffbg49/dfff9fdg29/dfff9g181/bg29/7fff7g31/7fff7g73/bfdg15/dfdffffffdffbf9g81/7ff",
  "f7g11/bfbg22/7g10/7g11/7dg10/b7g12/dg10/77ffff7g18/7ffff7g34/dg19/dffffddfffdg37/dffff",
  "fdffffdg29/dg50/bfffdfdfffdfffdffffdg16/bfffffdddfffffffdfffdfdfdfffdfdg23/dfffdffffff",
  "fffdfffff7g11/bffffddg11/7g39/bffffffddg11/bfffffbg25/7ffdffffffbg23/bg13/bg45/bg256/d",
  "g14/bffdg30/dg70/ddg11/7ffffd9g88/d7g199/bg17/bg223/dg45/9f9fffdfdfffffffffbfbdfdfffff",
  "fffbfffffdg15/dfdffddfdffdg53/7g12/bg17/7ffff7ffffff7g13/bffffffff7g16/3f7ffff7g52/bf9",
  "fddffffffffbfdfffffffdfdfddff5fffdfffffff1ffdbg25/dfffffffffbf7g23/7ffdffffffbg23/3g13",
  "/bfffffffffbg19/bg75/bg433/"]

/-- Packed bitset 20 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask20 : Nat := sunMask% [
  "g328/7fffffdg19/7ffdg18/df7g11/dffddg23/7g23/7g29/7g29/7g65/7g587/7g97/dfffdg23/7fffff",
  "ffdfffdg211/7fff7g19/7g77/dfdddg19/dfddfddfdddffffdg73/dffffddfffff77fff7g36/7g18/7fff",
  "7dg11/7g29/dg12/7fff777ffff7g34/dg17/dddffffdg17/dg30/dffffdg29/dfffffdg48/dfdfffdfffd",
  "ffffdg22/dddfffffffdfffdfdfdg21/7fffffffdfffdg11/7g20/dg59/dg17/dg20/7fff7f7g99/dg79/d",
  "fdfdg15/dg11/dfdg37/dfffdfffffffffdg27/dffffffffdg20/dg23/dffdffdffdg11/dg32/dffdg65/d",
  "dg16/dd5g23/dg15/dddg41/7fffd7g487/dfdfffdfddg28/dg15/dfddfdffdffdg20/ddfddffffdg66/7g",
  "59/7g41/dfddg18/dg10/ddfffffff5ffd7g15/dfff7fffffdg29/7fff7f7fdd7fffffffffdg63/dg401/7",
  "g65/7ffff5fffffdg30/"]

/-- Packed bitset 21 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask21 : Nat := sunMask% [
  "g169/dg17/dffdfffffffddffdg44/dg32/dg17/dg26/7ff7fffffdg19/5ffdg32/dfffdg44/7g14/7g14/",
  "7ff7g17/7ffffffff7ff7g38/7g40/75fd7g11/7g20/dfdfdffffff5dff7fffffffffdg10/ddffdf7g10/7",
  "ffd7ddfdf7g27/dd7ffdg155/7g29/7fffffffdfdg10/7g11/7g26/7ff5fd5ff5df7fffdg238/dg20/7g52",
  "/dfffdg151/7g15/7g43/7fff7g31/7fff7g38/dfffffdfddg27/dg15/dddfdffdffddg73/dfffffffff7g",
  "19/dg11/dfffffdfff5g10/7ffffffff7ff7dfffffffdg16/7fff7ff5fff7fffff7g55/dffdg17/dffffff",
  "fddffdg12/dg11/dg13/dffdg12/dg22/ddfdg157/d7g11/7ffffdg12/7g25/57fd7ffffffffdg22/55g34",
  "/ddg445/ddg17/dg11/7ffffdd5g10/7fffffddffff7dg41/7g21/d55g13/dg19/dg15/dg17/dfdg369/df",
  "fdffdg29/dg16/dfdg22/dfffdg26/dffdg24/ddffdg24/7g30/7ffff7ffffff7g22/7g12/7fff7ff7fff7",
  "g54/dffdg10/dg15/5fffdfffffff57fdg27/7g11/7g25/ddffffffffdg20/7g45/dg70/dg351/7g25/7g1",
  "6/dffffdfffffdg30/"]

/-- Packed bitset 22 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask22 : Nat := sunMask% [
  "g151/dffdg14/dg17/dffdfffffffddffdg37/dfffffddfffffdg26/dfddg14/dg26/7ff7g25/5ffdg18/d",
  "f7g11/dfffdg187/75fd7g43/dffdffffffff7f5d7fffffffff7ffff55ffdffffff5ffd7ddfdf7ffdfffdg",
  "20/5d7ffdfffdg151/77f7fffffffff7g16/77ffffffd5ddffdfdg14/7f7g14/5fdddffffffd7ff5fd57f5",
  "dfdg182/7g50/dfffffdffdff7g17/5g52/dfffdg211/7fff7g19/7g15/7g38/dfffffdfddg37/dfddfddd",
  "dddffdfddg74/dfffdfffff77dff7g14/dg17/dff75g19/7ff75g11/7g12/7fff7ff5fff7fdg16/77ff7f7",
  "g35/ddffdg14/dfffddffffdg17/dg28/dffffffdfffffdg22/ddfdfffdffffff7dffdfffffffff7fffddf",
  "fdg19/dfdg10/dfdg21/d5ddfffffff5dffdfdddg21/7fffff7f5fffddg14/7fffffffff7g17/7fffff7f7",
  "g33/7fffff7fffffffff7fff7g25/7fff7f7f7g70/dffdg20/dffdg63/dg19/dg27/dfdg37/dg13/dg27/d",
  "ffffffffddg19/ddg22/dffdfffdfdffffffffdffdg15/dg13/ddg52/ddg14/dfddg14/dfdd5g13/dffdff",
  "ffff5g13/dfdddg45/d55fffffffdfdfffddg18/dg15/dg11/ddffffffdg21/dddg46/dg156/dg41/dg11/",
  "dffffffff7ffff77ffff7fffffffffdfdfffffffffdfd7ffff7fffffdg18/7g12/dfffffddg15/ddfdg20/",
  "dfdfffddddg27/ddg22/ddffdg20/ddfddffffdg66/7fffff7g33/7g19/77g40/dffdg15/dffdfffffffdd",
  "fddfffffff5f7dff7g12/d5fff7fffffdg29/7fffff7f5ddffffffffdg18/7g45/df7g70/dg328/7g48/7g",
  "16/5ffff5fffffdg30/"]

/-- Packed bitset 23 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask23 : Nat := sunMask% [
  "56ffeff31f2fffffff565fff9e9fafffffff333f2ffb5f3fffffff9a9fafffffffff1f3f765f6ff33f2fff",
  "ffff767f6f12ff2f123f6f5a1f3f765f6f121fff3fbf3f1f1f7f9ag148/77fe6g13/52fafc9af8c8ffffff",
  "f3fa62g12/bafaeaf3ff605ffdf532f8e0f2ff629ffac077fe6fffffff9af8ca7afa4076ff4412f840f2fa",
  "72g12/745444f05100fffffff8f8ffbabaaaffffff333a22f911113f1088b89889f155203f191f313113fa",
  "322ab8149176766fb8f888323af2785220745f44f2100032b6f23f10c238f11454545454f454ffffff5456",
  "f4dcfcdcg18/5fd4d4dcfcdff55f7c5f5555fdddddf676f6f45fd4ffffff5ff454545554fcf6f4745f5456",
  "54d476fe76ff54555cf4f454764f54745fffffffb8f8g14/333aafffffff3f3aafbabaaffb752f1f311f39",
  "311ff3337fd574ffffffff1ffffff6326f58f24f747f5f32304fffffffff327ffaf23ff6d4c6f11591ffff",
  "ff101ff4999c89ffffff333fa2f915917f54c4fffffff577e45f159130f488fabeaa90f481f676ef10f680",
  "1034c0781680745ff63ff6efb2b6b23f14f0g12/1014f8ffffff5656fc999df9g13/b55f95f1ff8989cf9f",
  "155fd1f15f93014f8fa3efa9215fc767eff14f4f81014f87b77fb7fdffc1214f8babefa1ffff898fcfc767",
  "666g12/9898fc9c988fffffff333a26ffffff3fdf849fb88cf15d24ff111d301004ff362e901095ffffff1",
  "0f026501144585204745f44121024b2b2361f10441ff117dcdccc9c98a8ffffff9898fcdedcccfffffffff",
  "eeff9f9999f98a8d89c88f9dda8dfffddb8988ffabaab9a9888ffffff98f88c9898cfda9a8ffcdfcc9a9f9",
  "fbababa9f99c89af89cf4fc46g12/10bcf69898caffffff33ba62f999f39f98c29c98caf1df621fff53749",
  "846f3be62ffffff76fe6fffffff909842ff9e4274df461a98423fba72ffffff98f85654544410f400fffff",
  "f1f14f4999d9bffffff333f22ffffff1f1480989c88f55564ffffff3f1400ffffff92148fffffff3ff4f05",
  "f5f54ffffff745f4436142132b6331f94f4f8f414767445713f11fffffff030f4b8bf89ffffff333a72fd7",
  "555bff9f8fab888f175207f7555303008f33333ffffff7676ef70f00fffffff783200747f6cb3300132b23",
  "23f3262ffffff54f644f0f20fffffff10f2f4f8fa88ffffff33fa22f9f3311ff2f4bafaaaf1f7311ff315b",
  "ffa88ffffff90f280fffffff8f21812ff5058fa0076fff612f22fb2f2321ff35118f65454d4c411f1d1fff",
  "fff1951f598d8c8g13/995d11f10c49a9fc8f7f5e49f99d9ba18c0f232e39058c1ffffff11f1d5901fe27f",
  "32e2745fc41610c032b2f21f11c118f0d476766f76766fffffff3232fffabaafffffff333affff777fff36",
  "afbabaaff3773fffffff72322ff7333fff76eff6f66f32f22ffabaff7a3a2fffffff32326f32bf3f3f326f",
  "faf23f74f44432f000g12/bffaaaffffff33fa62f9f111bff898baf88ff1f5203ff111fffffff3f33fb0f1",
  "8076fe6f30f000ffffff7ff6087fff7732f322g12/7af2b6f6f7663a733affffff327fffbbfbaaffffff3f",
  "7b33fb7b333ff3a2fafbaaf377f23f733332f322f37733b2f3a277776f32f7633273727b73227e7f66327b",
  "2232f3323f73e63af3f6fcfcceg12/989ffe98b88affffffbbbaaaffffff9f9d8a989cfafbffafbf999bbc",
  "988afabbaa9898fafeffeffff88a9898cfd89aaefefffe9a9dcbfabafaffffffbafabe747445543101ffff",
  "ff98b8fdf9b999g10/eff9f5111f3193fcb89ff97f291ff1f1313009f23223d474cdg12/b232637b3a2374",
  "7f4572332332f2731fb15f5af0f55c5444f81000ffffff1810ff9898f8ffffff3bba22f919315fd4c4989b",
  "88f9552f1f1111381004fa32a298988f7e766fffffff3a36625912007c5f4cffffff3ab2331ff0601af014",
  "555555541040ffffff1450f4ffbaeaffffff373a63ff11511f51c0dddcfcf55d701f1f51741040f632629c",
  "10c8ff766f74fc44145040dcf2c1755f5517115f76b2721f1f401cf05cfffefe3f72f2ffffffffbafebfbb",
  "faffffff3f3af2ff77f7ffbafabfbafffffffa3f33f33ff2f2ffbefabfb2f27f76ff3ffaf23f32f27f32f2",
  "ffffff3f3ff23fb3f33f32fa3ff2f6fcfcfc999df9ffffff9f9cff989cf8ffffffbbbefef99df9bf9df898",
  "9cf8ffffffbfbffbf8dcf8fabefad89cf8fffffff8fcf9989cf8d99ff9fcdffd9f9cf8babefadfddfc9ffe",
  "fcd4d6f4349300ffffff1092f498baa8ffffffb3ba2ffb93515fd7d79c9a8ef1d7243f9f11329280f3b373",
  "b0928476f66ff0f200f8926058920074df4613931133f3b31f92f05ff654ffffff1f1400ffffff9f99fc9f",
  "98f9ffffffffbfaaff111f1f90a0bf98c8ff55f01f11113f1900ff3f329f18807f7f7f3ff2221fff405f12",
  "007f5fff1f100f7ff6765f10601ff5155456e51830f1ffffff1012f598b8e9g13/955b15f5cf5fffffff77",
  "7e39fb9bf3010a5f232a3d555f77f76ef32f2a31010e17bf2a3745fe51210af32b2f7fff0ef18f8b5g306/",
  "129ff4g12/333f22fb1f11ffffffbfbf88f35f209f9f99ff1f0fffbfaab21ff0f67f6fffffff1f1f605aff",
  "007e5fc4363f2fffffff9f9fc81aff3c"]

/-- Packed bitset 24 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask24 : Nat := sunMask% [
  "565f6ff21f2fffffff565fff9a9fafffffff333f2ffb1f3fffffff9a9fafffffffff1f3f765f6ff23f2fff",
  "ffff767f6f12ff2f121f6f5a1f2f765f6f121fff3fbf3f1f1f6f1ag148/76fe6g13/12f8f49af8c8ffffff",
  "33fa62g12/bafaeaf3fd605ffdf532f840f2ff629ff8c076fe6fffffff9af8c85afa4076ff4412f84032fa",
  "72g12/745444301000ffffffb898ffbabaaaffffff333a22f911113f1080b89888f155203f111f311111f2",
  "3222b0108076766fb8f8883232f2781200745f4432100032b2f23f104038f014545454545454ffffff5454",
  "f4dcdcdcg18/5f54d4dcdcdff55f745f5555fdddddf67676d45fd4ffffff5ff4545454545cf6f4745f5456",
  "545476f6765f54545cf4f454744f54744fffffff98b8g14/333a2fffffff3f32afbabaaff1752f1f311f31",
  "311ff3333fd474ffffffff1fffff32326f58f20f747f4f12300fffffff3f326f3af23f5454c4f11591ffff",
  "ff101ff4989c88ffffff333ea2f915915f54c4fffffff555e41f159130f480fabeaa90f4807676ef10f480",
  "1014c0581680745ff43f36af32b6b21f14f0g12/1014f8ffffff5454fc999df9g13/915f91f1ff8989cf8f",
  "155f81f15f93014f8f236fa9014f87676ff10f4f81014f87b37fb7f5ffc1214f8babefa1ffff898fcfc767",
  "666g12/9898fc98988fffffff333a26ffffff1f1f849f988cf15524ff1115301004ff3226901084ffffff1",
  "0f004101044581204745f4412100432b2361f104419f115dcdccc989888ffffff9898fcdcdcccfffffffff",
  "eeef999999f9888989888f9dda8dfddddb8988ffabaaa989888ffffff98f8889898cfd89a8ffcdfcc9a9f8",
  "fbababa9f98c898f89c54dc46g12/1098f69898caffffff33ba62f999f31f98c29898caf1dd621f9f53309",
  "842f2ba62ffffff76fe6fffffff1098425f9a4274df461298423fba72ffffff18f85654544410f400fffff",
  "f1f14f4999d99ffffff333e22ffffff1f1480989c88f55564ffffff3f1400ffffff90148fffffff1ff4f05",
  "f5f44ffffff745f4412140032b6321f14f0f8f414747444313f11ffffff3030f4b8bf88ffffff333a22fd7",
  "555bfb8f8b8b888f175207f7555303000f33333ffffff76766f30f00fffffff783200747f4432300032b23",
  "23f3262ffffff54f644f0f20fffffff10f2f498fa88ffffff33fa22f9f3111ff2f0bafaaaf1f7311ff311b",
  "ffa88ffffff90f280fffffff0f20010ff4058f20076fff612f20f32f2321ff35118f2145454c411f1d1fff",
  "fff1111f59898c8g13/911d11f10c0989fc8f555e49f99d93010c0f232e29010c0ffffff11f1d1101fc07a",
  "32e2745fc41210c032b2f21f10c018f0d476766f76766fffffff3232ffbabaafffffff333affff777f3f32",
  "afbabaaff3772fffffff32322ff3333ff676ef76766f32f22fbabaef7a322fffffff32322f32bf3f3f326f",
  "3af23f74f44430f000g12/bafaaaffffff33fa22f9f111bff888b8f88ff1f5203ff111fffffff3f33fb0f0",
  "8076f66f30f000ffffff7ff20077ff7732f222g12/3af236767766327322ffffff327fffbafbaaffffff33",
  "7b33fb73333f73a2bafbaaf377f23f7333327322f37333b273a276776f32f3223273627a7322767f663273",
  "2232f3323f73623af3f6dcdcceg12/989ffe98988affffffbbbaaaffffff9f988a9898fafbffaf9f999bb8",
  "988afabaaa9898fafefeef9ff88a9898cfd89a8afeffee9a988abababaffffffbafabe547445103001ffff",
  "ff98b8fd99b999fffffffffeeff931111f319198b88ff17f211ff1f1303001f23223d474c5g12/3232637a",
  "3223747f4532322332b2331f315f18f0f55c5444f81000ffffff1810ff9898f8ffffff3b3a22f911115f54",
  "c4989888f9552f1f1111381000fa322298988f7e766fffffff3a32625812007c5f44ffffff3ab2321ff040",
  "18f014555555141040ffffff1410f4bebaeaffffff373a62fd11511f10c0dcdcfcf555601f1f51341040f6",
  "32629410c076766f54f4441410405cf240755f5517115f36b2721f1f401cf054fffefe3f32f2ffffffbfba",
  "febfbafaffffff3f3af2ff77f7bfbafabfbafffffffa3f33f33ff2f2ffbafabf32f27f76ff3ff2f23f32f2",
  "7f32f2ffffff3f3ff23fb3f33f32f23ff2f6dcdcfc999df9ffffff9f9cff989cf8ffffffbbbefaf99df99f",
  "9cf8989cf8ffffffbfbffbb89cf8fabefa989cf8fefeff98fcf8989cf8d99ff9fcdffc9a9cf8babefadfdc",
  "fc9ffcfc54d6f4109200ffffff1092f4989a88ffffff33ba2ff993115fd7d5989a88f1d7201f9f11309200",
  "f3b33390928076f66ff0f200f0924058920074df4413931133b3331f92f05cf654ffffff1f1000ffffff9f",
  "98fc9f98f8ffffffbfbfaaff111f1f10809f9888ff55f01f11113f1000ff3f229f10807f777f3ff2221fff",
  "405f12007f5fff1f100f7ff6761f10401ff1155454e51010a1ffffff1010f59898a9g13/911b15f54e5fff",
  "ffff377a39f99bf3010a1f232a3d555f57676ef32f2a31010e17af2a3745fe51210af32b2b3fff0ef18f0b",
  "5g306/121ff4g12/333f22fb1f11ffffff9a9f88f35f209f9f993f1f0ffabfaa921ff0767f6fffffff1f1f",
  "405aff00765f44323f2fffffff9f9fc81aff14"]

/-- Packed bitset 25 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask25 : Nat := sunMask% [
  "56ffeff31f2fffffff565fff9e9fafffffff333f2ffb5f3fffffff9a9fafffffffff1f3f765f6ff33f2fff",
  "ffff767f6f12ff2f123f6f5a1f3f765f6f121fff3fbf3f1f1f7f1ag148/77fe6g13/52fafc9af8c8ffffff",
  "f3fa62g12/bafaeaf3ff605ffdf532f8e0f2ff629ffac077fe6fffffff9af8ca7afa4076ff4412f840f2fa",
  "72g12/745444f05100fffffff8f8ffbabaaaffffff333a22f911113f1088b89889f155203f191f313113f2",
  "322ab0149176766fb8f888323af2785220745f44f2100032b6f23f10c238f11454545454f454ffffff5456",
  "f4dcfcdcg18/5fd4d4dcfcdff55f7c5f5555fdddddf676f6f45fd4ffffff5ff454545554fcf6f4745f5456",
  "54d476fe767f54555cf4f454764f54745fffffffb8f8g14/333aafffffff3f3aafbabaaff3752f1f311f31",
  "311ff3337fd574ffffffff1ffffff6326f58f24f747f5f32304fffffffff327ffaf23ff654c6f11591ffff",
  "ff101ff4999c89ffffff333fa2f915917f54c4fffffff577e45f159130f488fabeaa90f4817676ef10f680",
  "1034c0781680745ff63ff6ef32b6b23f14f0g12/1014f8ffffff5656fc999df9g13/b55f95f1ff8989cf9f",
  "155fd1f15f93014f8f23efa9215fc767eff14f4f81014f87b77fb7fdffc1214f8babefa1ffff898fcfc767",
  "666g12/9898fc9c988fffffff333a26ffffff3fdf849fb88cf15d24ff111d301004ff362e901095ffffff1",
  "0f026501144585204745f4412102432b2361f10441ff117dcdccc9c98a8ffffff9898fcdedcccfffffffff",
  "eeff9f9999f98a8d89c88f9dda8dfffddb8988ffabaab9a9888ffffff98f88c9898cfda9a8ffcdfcc9a9f9",
  "fbababa9f99c89af89cf4fc46g12/10bcf69898caffffff33ba62f999f31f98c29c98caf1df621fff53749",
  "846f3be62ffffff76fe6fffffff109842ff9e4274df461298423fba72ffffff18f85654544410f400fffff",
  "f1f14f4999d9bffffff333f22ffffff1f1480989c88f55564ffffff3f1400ffffff92148fffffff3ff4f05",
  "f5f54ffffff745f4436142132b6331f94f4f8f414767445713f11fffffff030f4b8bf89ffffff333a72fd7",
  "555bff9f8fab888f175207f7555303008f33333ffffff7676ef70f00fffffff783200747f6c33300132b23",
  "23f3262ffffff54f644f0f20fffffff10f2f4f8fa88ffffff33fa22f9f3311ff2f4bafaaaf1f7311ff315b",
  "ffa88ffffff90f280fffffff0f21812ff5058fa0076fff612f22f32f2321ff35118f6545454c411f1d1fff",
  "fff1151f598d8c8g13/995d11f10c49a9fc8f7f5e49f99d93218c0f232e39058c1ffffff11f1d5101fe27f",
  "32e2745fc41610c032b2f21f11c118f0d476766f76766fffffff3232fffabaafffffff333affff777fff36",
  "afbabaaff3773fffffff72322ff7333ff776ef76f66f32f22ffabaff7a3a2fffffff32326f32bf3f3f326f",
  "faf23f74f44432f000g12/bffaaaffffff33fa62f9f111bff898baf88ff1f5203ff111fffffff3f33fb0f1",
  "8076fe6f30f000ffffff7ff6087fff7732f322g12/7af2b6f6f76632733affffff327fffbbfbaaffffff3f",
  "7b33fb7b333ff3a2fafbaaf377f23f733332f322f37733b2f3a277776f32f7633273727b7322767f66327b",
  "2232f3323f73e63af3f6fcfcceg12/989ffe98b88affffffbbbaaaffffff9f9d8a989cfafbffafbf999bbc",
  "988afabbaa9898fafeffeffff88a9898cfd89aaefefffe9a9dcbfabafaffffffbafabe747445543101ffff",
  "ff98b8fdf9b999g10/eff9f5111f3193fcb89ff17f291ff1f1313009f23223d474cdg12/3232637b3a2374",
  "7f4572332332f2731fb15f5af0f55c5444f81000ffffff1810ff9898f8ffffff3bba22f919315fd4c4989b",
  "88f9552f1f1111381004fa32a298988f7e766fffffff3a36625912007c5f4cffffff3ab2331ff0601af014",
  "555555541040ffffff1450f4ffbaeaffffff373a63ff11511f51c0dddcfcf55d701f1f51741040f6326294",
  "10c87f766f74fc441450405cf2c1755f5517115f76b2721f1f401cf05cfffefe3f72f2ffffffffbafebfbb",
  "faffffff3f3af2ff77f7ffbafabfbafffffffa3f33f33ff2f2ffbefabfb2f27f76ff3ffaf23f32f27f32f2",
  "ffffff3f3ff23fb3f33f32fa3ff2f6fcfcfc999df9ffffff9f9cff989cf8ffffffbbbefef99df9bf9df898",
  "9cf8ffffffbfbffbf8dcf8fabefad89cf8fffffff8fcf9989cf8d99ff9fcdffd9f9cf8babefadfddfc9ffe",
  "fc54d6f4349300ffffff1092f498baa8ffffff33ba2ffb93515fd7d79c9a8ef1d7243f9f11329280f3b373",
  "b0928476f66ff0f200f0926058920074df4613931133f3b31f92f05ff654ffffff1f1400ffffff9f99fc9f",
  "98f9ffffffffbfaaff111f1f90a0bf98c8ff55f01f11113f1900ff3f329f18807f7f7f3ff2221fff405f12",
  "007f5fff1f100f7ff6765f10601ff5155456e51030f1ffffff1012f598b8e9g13/955b15f5cf5fffffff77",
  "7e39fb9bf3010a5f232a3d555f77f76ef32f2a31010e17bf2a3745fe51210af32b2f7fff0ef18f8b5g306/",
  "129ff4g12/333f22fb1f11ffffffbfbf88f35f209f9f99ff1f0fffbfaab21ff0767f6fffffff1f1f605aff",
  "00765fc4363f2fffffff9f9fc81aff3c"]

/-- Packed bitset 26 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask26 : Nat := sunMask% [
  "g289/7ff6g14/3fffffafddafffffff7ff62g27/df7f6fff6f2fff2ffffe2g13/bfddbg19/6ff77g350/bg",
  "10/bfffffffdfffdfffffbbg226/777g21/b77fbffbffeg14/3ffffefffefffffaff37g13/bf337fbg31/a",
  "g30/df8g21/dg10/dffbfff9fbff5df7fffffaffdg11/effaff51g22/7bf3fffff6fffffdffffffeg15/df",
  "ffffdeeg16/bbfffdfafffffffffdbeg10/cffffffbffff8ag10/8fffffdg23/baffffeeffff9g24/7fabf",
  "ebg11/afffff7ffbfeafffffffbffffffff73f6ffe6f3bff3g19/3bff3ffff6g15/bffbfffffffafffffff",
  "feff7ff27ffffffff3ff7ffbfbbfffffff77g35/7f7ffffffff63fag12/bg25/6ffb3fffff7feffbff7ff6",
  "7f7ff77fffffff737f7ffbfebfffffff7fff6ff77f7fffffag11/bfff777f6ff6ef73ff3fffffffff7g16/",
  "7f6g14/6bf73ffffeefffffffff7effbff2g14/8ff9ag10/6afdf7fffffffefffffff9ffbffff73fffffce",
  "g19/8fffafbffdbffff7g16/73bfffffff9ffdff7f7eff3fff7fffffff95ff7f8dfcag13/99fdbffddeeff",
  "fffffffdfeffffffffdfcff237f3f5fdd3fffffffdffdff15ff3ff77eg14/6fff2ffddeffffffff77ffff7",
  "g11/3bffffaffafffffffff7fffff7g28/67f6ff73fffffffeffffffffaffaffbg23/ebf3fff7f7fffffbf",
  "fffdg24/bbg11/bfffd9bfffdfffffffffdffbfffffbbg13/cff9g50/effbffffffffbg17/bfffafffffff",
  "f7f73fb7ff3g21/73ff6f767ff77f3f2ffa2fff7fffaffeffffffbff776g14/6f736fffffffaffffffffee",
  "g13/d9ffffcbdeg12/bffffffff9daag10/bffffdfbfcdffefffffffdbdg15/d9dffffdg16/efffaffffff",
  "fefffff5ffeff7f7fffffffff9fdg18/eff9f59fffffbffffffff9ffbffffffff5f74ff6f7bff4f5cg23/6",
  "g14/6f7fffff57ffag149/555f7g13/55df7ffbffaffffffff7ff3ff37f3g13/dfffafffff3f457f6f6fff",
  "2fc75fefff7fffcfdffff55fffff7g16/bffffffffefcg168/bffffbbg10/bfffffbbffbffbffbg14/bffb",
  "fffffffabffbfeg17/bbffbg20/bg16/7f7fff7b73ffffffff3ffffffbfag35/bfffff7ff6f7eff7f7fffb",
  "b7bg14/bbffffff76g14/7f7bffff7g35/dg12/effff59g22/53fffff7g58/56fffff9g452/bg17/bffeff",
  "bff93g16/bbg19/2fff3g17/7ffffcg23/effaffff"]

/-- Packed bitset 27 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask27 : Nat := sunMask% [
  "g292/7g23/deg10/7g42/6ffffe7g40/77g369/dg10/bg228/7g64/bg17/bg65/df9g21/dg17/dfbg11/eg",
  "47/7fffff6fffffdffffffeg15/dfffffdfeg16/bffffdfeg34/9g41/beffffeeffff9g48/7g32/bff7g20",
  "/bff7g20/bg25/bg77/ag59/77g22/eg16/7f7fffffeg29/7g52/eeg16/2g17/9eg10/6g12/eg16/3g59/3",
  "g33/dff7ffdfdeg14/9fdfffdffeg26/b7f7fffff7g10/dffffff7fff7g19/6ffddg36/ag51/bfffffffeg",
  "11/ag27/bf3fffff7fffffbg29/bg17/9g167/bg17/ag11/eg48/eg21/deg22/dbg16/dg35/dg25/eg21/7",
  "g30/effff59g40/7g41/7fffffd7g154/7f7g23/eg15/7f7g35/6fff7g17/7fffff7g25/eg176/bg17/bff",
  "fffbg53/bg23/bg18/7g22/bg60/7g16/bffffff7g17/7bg40/dg17/5dg22/dg65/d6fffffbg577/"]

/-- Packed bitset 28 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask28 : Nat := sunMask% [
  "g289/7ff6g14/7g17/7ff77g29/7f6fff6f6fff6ffffe6g650/7g23/77g27/efffefffffeg110/dg17/dff",
  "ff5dfffffffeg44/7ff7fffff7fffffdg168/7g17/eg31/7ffeef7fff7g64/efffff6g12/7g52/7g11/eg4",
  "2/7fffff7g10/67g38/77f7fffffeg22/6eff7ff7g52/eefffffffff7efffff6g29/6efdfffffffffeffff",
  "fffdfffffff77fffffeeg51/77g14/7f7eg14/d5g23/dfdfffdfeg10/dg15/6f7fff5fddffffffffdffdg2",
  "6/effffffddeffffffff77ffff7g30/7fffff7g28/7ff6fff7fffffffeg41/7g16/dg41/ddffffdg87/eg8",
  "9/efffeg49/effffffffeeg13/ddg29/ddeeg15/dfffefffeg32/dg16/efffefffffffefffff7fffff7f7f",
  "ffffffffdg20/effff7g29/76ff7f7fff4f5eg38/6f7fffffd7ffeg149/557f7g32/7ff7g31/4d7f6f6fff",
  "6fc77fefffffffdffffffd7fffff7g25/efcg233/eg61/7ffffff7g59/7ffff7g11/7g23/7g17/7g59/5dg",
  "88/d6fffffdg577/"]

/-- Packed bitset 29 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask29 : Nat := sunMask% [
  "g292/7g23/dg11/7g42/7ffffe7g16/dg23/7g761/dg21/dg17/dg35/dg25/7fffff6fffffdg22/dfffffd",
  "feg21/dfeg22/eg11/deg10/dg30/effffefffffdg71/7fffffeg155/eg60/7ffff7g34/7f7fffffeg22/7",
  "efffff7g53/efffffffff7ffffff6g17/deg10/6g12/eg15/77fffffeeg51/77g33/5fffffdfcg15/dfdff",
  "fdfeg10/dg12/efff77fffffddg11/dfffdfffff77g22/ddg10/7g25/efffffffff7fffff7g31/6fff7fff",
  "ffffeg41/7fff7f7g95/dg93/7f7fff7g35/77f7ffffe6g20/77g17/776g39/dg23/dg17/dfffffffeg27/",
  "dg47/7g30/effff5dg29/7g10/5cg40/7fffff57g153/77f7g23/effffffff7fffff77f7g29/6fffff6ff7",
  "7feg21/7g25/eg297/7g83/7g41/7g59/5dg22/dg65/56g583/"]

/-- Packed bitset 30 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask30 : Nat := sunMask% [
  "g289/7ff6g14/7g17/7ff7g30/7f6fff6f6fff6fffff6g16/dg954/eg22/dg11/deg10/dg30/effffeffff",
  "fdg24/7g28/eeg19/6fffef7fff7g28/7g26/effffffffefffff67g11/7g52/7g11/eg48/7fffffff7ff67",
  "f7ff77fffffff7fff7g13/7ffffff77f7fffffeg15/777f6ff7ff77ff7g28/eg23/eefffffffff7efffff6",
  "g29/6ffdf7fffffffeg15/77g26/dg14/7g16/77g11/dff7f7eg14/ddg23/dfdfffdfeg23/dff6f7fff5ff",
  "dffffffffdffdfffffffff7feg14/effffffdfeffffffff77ffff7g30/7fffff7g28/7ff7fff7fffffffeg",
  "41/7g59/dg41/dg50/eg42/7fffff7g28/6f7f7fff7f7f6fff6g20/77g15/7f7f7fffffffeffffffffeg14",
  "/ddg31/eeg19/cfffefffffffdg24/dg28/effffffffeff7f7fffffffffdg20/effff7g27/5f77ff7f7fff",
  "4f7eg23/6g14/6f7ffffff7ffeg149/777f7g32/7g32/7f6f7f6f6fff6fe77feg21/7g27/eg227/efffffe",
  "g61/7ffffff7g64/7g11/7g24/7g16/7g59/7dg89/6fffffdg473/eg44/6g26/cg23/effeffff"]

/-- Packed bitset 31 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask31 : Nat := sunMask% [
  "g289/7ff6g14/7g17/7ff7eg23/efffdf7f6fdf6f6ffe6fffff6f7g13/dcg470/7fff7fffff7g25/7fff7f",
  "f5fffffdffeg11/effdff7f5fffffffffefffff7g11/efffff7ff7g20/eff7g28/757g22/55ffffdg12/7f",
  "fff75fff4f5feff7ffef6g15/eg37/cg293/6g35/7g14/eg20/6fffff7g11/7g20/7g26/eg152/67ffff77",
  "fffffffff7f7g17/6ff77f7fffffeg11/eg14/7ff7fffffffff7g18/eg23/eefffffff7f7e6ffff6g29/66",
  "fff7f7fffffeg15/777g13/5f7d7fffffffdfffeffff57ffff7g16/777fffffffff7d7f4d5eg14/ddg23/d",
  "fffffdfeg10/dfffffffffefffff6f7fffdfddffffffffdffdfffffefff7feg14/ef7ffffddeffffffff77",
  "fffffff6g26/77fffff7fffffffeg20/7ffffff7fffffffeff7g18/7f6g17/7g14/6f777fff7f7g33/5dff",
  "ffddg16/d77fffffffff7fffff5d7g21/75g26/ef7f7fffffffff7g28/7ff7ff7g18/7fefffffff6f7f6ff",
  "f7f7f6fff6g20/77g15/7f7f7fffffffef7f7fcffeg14/ddg29/dfeg15/dffffefffffeffeg21/dfdffddg",
  "28/efffff6f567g13/dfdg18/effff7g27/5f7fff7f7f7f4fdeg16/76g20/6f7f7fffd7ffefff7fd5f77g1",
  "3/d57g18/7fff7fffffdfdg16/7f7fff7f7g10/dg16/777fdf7dg16/777ffff7ffffffff555f7g32/7ff7g",
  "31/6f7f6f6fff6fc75fefffffffdffffffd5f7fff7g25/efcg149/eg77/efffffeg59/ef7ffffff7ffffff",
  "ffdg32/dg17/7ffff7fffffffffdf7cg17/effdf7dg16/7g34/dg23/75dfffdffefffffffff7feg14/7ffe",
  "ff7dceg10/eeffff6fffdfdg21/5d6fffffdg473/eg44/eg20/eg29/effeffff"]

/-- Packed bitset 32 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask32 : Nat := sunMask% [
  "g289/7ff6g14/7g17/7ff7eg29/7f6fff6f6fff6fffff6g16/dg632/75g23/55ffffdg17/7ffffcfdfeff7",
  "ffeg421/6fffff7g59/eg152/67fffff7fffffffff7f7g17/6ff77f7fffffeg26/7ff7g63/7efffff6g29/",
  "6efff7fffffffeg15/77g41/7g16/77g14/5d5g15/ddg23/dfffffdg12/dg15/6f7fffdfdg39/efffffffd",
  "fffffffff77g35/7fffff7g28/7ffffff7fffffffeg41/7g58/ddffffdg87/eg42/7ff7ff7g28/6f7f7fff",
  "ffff6fff6g20/77g15/7f7fffffffffeffffffffeg15/dg29/dfeg20/eg65/efffffff5g15/dfdg23/7g27",
  "/5f7fff7f7fff4fdg39/6f7fffffdfffeg149/557f7g32/7ff7g31/6f7f6f6fff6fc77feg14/d7fffff7g2",
  "5/efcg227/efffffeg61/7ffffff7g59/7ffff7g11/7eg22/7g17/7g59/5dg88/dffffffdg577/"]

/-- Packed bitset 33 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask33 : Nat := sunMask% [
  "g289/7ff7g14/7g17/7ff7eg27/df7f6fff6f6fff6g21/ddg632/77g23/5dg27/4fffeff7ffef6g347/7g3",
  "5/7g14/eg20/6fffff7g32/7g26/eg152/67fffff7g11/7g17/6ff7ffffffffeg26/7ff7g28/eg32/7ffe6",
  "ffffeg29/eefff7f7fffffeg47/efffff7g21/7f7g13/5ddg15/ddg23/dg34/6f7fffffdg47/dg10/7ffff",
  "fff6g26/77fffff7g28/7ffffff7g29/7f6g17/7g14/7ff7g40/5fffffddg59/dg26/ef7g40/7ff7g31/7f",
  "ff7fffffffefff7g20/7g18/7fffffffffef7ffffffeg15/dg31/eg15/dffffefffffeffeg21/dfdg40/dg",
  "15/dfdg23/7g33/7f7fff4fdg41/7fffffdfffeg149/55ff7g35/7g31/6fff6f6fff6fc77feg14/d7f7fff",
  "7g25/efcg302/7g74/dg25/7dg16/7g59/5fffffffeg29/efffffeg10/eeg33/dffffffdg473/eg44/eg50",
  "/efffffff"]

/-- Packed bitset 34 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask34 : Nat := sunMask% [
  "g289/7ff6g14/7g17/7ff7g30/7f6fff6f6ffe6g22/dg632/77g23/5fffffdg22/cfffeff7ffeg55/cg344",
  "/eg20/6fffff7g32/7g26/eg152/67ffff77fffffffff7f7g20/77f7fffffeg26/7ff7fffffffff7g18/eg",
  "35/efffffeg29/effff7fffffffeg15/77g26/dffffffff5fffff7g16/77g11/dff7ffeg14/ddg23/dffff",
  "fdfeg26/6f7ffffffdg21/7feg14/eg17/77g35/7fffff7g28/7ffffff7fffffffeg21/7f7g17/7g101/dg",
  "23/dg26/eg42/7g34/6fff7fffffffefff6g20/77g15/7f7f7fffffffef7f7ffffeg15/dg29/dfeg15/dff",
  "ffeg36/dg28/effffffffe7g13/dg20/effff7g27/5fffff7f7f7f4ffeg16/77g20/6f7f7ffff7ffefff7g",
  "145/55ff7g67/6fff6f6fff6fc77feg17/7fff7g27/cg227/efffffeg68/7g59/7g16/7g41/7g59/7g42/e",
  "g47/6fffffdg473/eg44/eg50/effeffff"]

/-- Packed bitset 35 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask35 : Nat := sunMask% [
  "g289/7ff7g14/7g17/7ff7g30/7f6fff6f6ffe6g22/eg632/77g23/5g28/4fffeff7ffeg55/cg329/7g14/",
  "eg20/6fffff7g59/eg158/77fffffffff7f7g20/77f7fffffeg26/7g64/7g43/7f7fffffeg47/efffff7g2",
  "1/7f7g13/4dg16/ddg23/dg28/efffff6f7g72/7g33/7g28/7ffffff7g29/7g19/7g14/6ff7g66/7g16/d7",
  "g49/efff7fffffffff7g63/6fff7fffffffefff7g20/7g16/7f7f7fffffffefff7feffeg15/dg31/eg15/d",
  "ffffefffffeg30/dg37/67g13/dg20/effff7g33/7f7f7f4ffeg17/6g20/6f7f7ffff7ffefff7ff5f77g14",
  "/d7g30/dg16/7f7g33/777fff7g17/777ffff7ffffffff55ff7g67/6fff6f6fff6fc77feg14/dff7fff7g2",
  "7/cg456/dg23/77fffffffeg26/7ffeff7ffeg10/eeffffffffdg23/7fffffffdg473/eg44/eg50/efffff",
  "ff"]

/-- Packed bitset 36 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask36 : Nat := sunMask% [
  "76ffeff7ffefffffff77fffffeg10/77ffffffff7g11/eg13/77ff7fffffeg13/77ff7g25/7fffff7fff7f",
  "feg148/77ff6g13/57ffffdeffcffffffff7ff6g25/5fffff7effeff6ffefdfffcf7fff6fffffffdfffcg2",
  "0/eg160/565755d7ff5fffffff575ff7deffdeg18/5fdff4ffffdffffffd5f577fffdfddf777f6ff5fd4ff",
  "ffffdfffdddfdffffffffdg13/efffeff575f5ef7f5g145/6d7c7f557dfffffff5f5g15/7f7fffff57d57f",
  "5fe4fffffffdfffd5f5ff575f7ccffffffd4f7c5ff77ef55f7d55f77d5fcdfcdg13/efffe7f57f4g151/6f",
  "77g19/dfffdg29/effdffffffff7ffcffcffff7efd5f7g11/77fdfffdffdg26/4fdff7dffcdffdg12/dddf",
  "fffefffeg13/dffdddfdffcdddfceg11/dfcffcfffffffdedfdcffffffddffddg10/cg14/efffeffdfcdde",
  "ffdg19/7g33/efffffefffffff7fff7ffeffefffffefffffff7fff7g17/eg26/efffffeffeff7ff6g12/7g",
  "13/7g14/efffffeg17/67g23/7g25/6ff77fffff7fefff776ffe775ff7ffffffff5fff7fdffefffffff77f",
  "ffffdff75fffffcffffefffffff7ff775f4f76cf7fff7ffffff7ff7ef75f77ffffffffcffecg12/76ff77f",
  "fffeeffffff55f7cffdffcg14/cffceffffff77ff6ffdf77d5ffffcffffeeffffff7ff77dffffccffffffd",
  "4f7ccfffffffdf75f5fff7dffffccg13/7f77fffffdd7effdd5fd7fff5ffdfffffff7d5fffdcdfcg14/ddf",
  "ff5f5fefdfdfeg14/effdfffffffd55fdfffffff75f7dfdfdfefffffeg13/7effff7f5fdf7efffff77fef7",
  "7ff6fffffff7f7ffffeffefffffff7f7fffff7f7fff7fefffffeg13/76ff6ff77fffff7fffffff6f7fff7g",
  "25/76ff7f7f7f7ffefffffcffddg47/dfffffffdfffdfffffdg13/cffddfffffffdfffdg10/ddg25/eg22/",
  "777fffffffeeffffff7f7f7fff7g13/eeg12/76f767f777f7f6f7e67f776f7ff77f7f7777ffffeeg12/76f",
  "776ffffff7ef7f7fcffcg13/dddfffddg22/dffffedddffeffffffffdffffcdffefffffffcdffeffffefff",
  "ffdffffffffcdfeeg25/effffffffcd55ffcfffffffddfffffdffdg11/effdf7555ffff7fdfffffdfffd5f",
  "f7f575f75df6f7e7d4f7cdg22/eg14/6f7f77fff5f5ef7f55cd7fffd57fffffffffd5fffdedg16/dffff5f",
  "dffffddffffdffff7f77ff7cf7fffeffffdcdg15/7f77fffdg16/7ef7ff7ff7ff7ff7ff777777g12/777ff",
  "7ffffeeffffff777f6fff77777f7ff6g12/7fff7776f766f6ffe6fe77eeffffff77fff77fff67feffeg13/",
  "76f776ffffff7ff7g49/7fffffeg12/7ff7f77ffff6g11/e7ff7ff7ffff77ff7f7fffffeg15/7f77ff7ff7",
  "ff7f7fcffffdddfffffffffdfdfffdddffeg13/ddffdffdffedddg16/cfffcfefffefcdffcg12/dfdffdfd",
  "dffdg17/effdffcdffffdf6f7ff77f76fffffff77g17/7ff6g17/efffffff7fffff76f7eff7f7fff6f7ff7",
  "ff76ff7ff7ffff77g19/77g10/7g23/dfdfffdfdg17/575fffffffffdfcfffffff5f777fffdfcfffffffff",
  "5fcf7f7f7f7ff77g11/eg13/7ff77f7f576f5fffdff45feg13/d55g27/df5g15/dffffffcdfeg15/7feff7",
  "g14/eg26/cg310/dg17/7fffeg17/defffffdg17/ef6fff4g12/5fffe5feffccg22/cffeffff"]

/-- Packed bitset 37 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask37 : Nat := sunMask% [
  "g289/7ff7g23/dffffffff7ff7g65/dg758/7f77g23/dg32/dffffffff7g14/df7g48/7fffffdg47/dg41/",
  "dg11/dg41/dg71/7g80/7ff7g12/7g13/7g38/77g49/7ff77fffff7fffffff7fff7f7ff7g14/dg11/7ffff",
  "fffff7g21/777f7ff7ff7fff7fffffffff7g53/7g21/dffdg14/dg25/7g27/dg31/7g34/7ffffddfdg14/d",
  "dfffffdg34/d7fdffffffffdffdfffdg29/dg10/77g35/7fffff7g34/77fffff7g43/7fff7f7g68/dg23/d",
  "ffdg93/7f7fff7g28/7f777f777f7fffffffff7g33/7f777g37/dg59/dg65/7g17/dffdg14/df7d7g13/df",
  "ffffffff7fff77ffffffff5f7dg38/7f7f7ffff7g152/777f7g14/7ff7g13/77fffff77f7g23/7f7f7f7f7",
  "fff7g349/7f7g69/7f7fff7f7fffff7g17/7g21/7g42/dg18/7dg21/777g15/7g42/77fff577ffffffffd5",
  "g17/7g118/dg377/7g21/7g36/"]

/-- Packed bitset 38 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask38 : Nat := sunMask% [
  "g289/7ff6g14/7g17/7ff6g38/6ffeg23/dg182/77f5ff7ff7ffffffff77g32/eg15/77fffffdff77ff7ff",
  "ffd6g37/efffeff7ffffef7f7g505/dffdffffffffdf7g48/6ffff7dg54/eg22/dg11/dg11/dg30/eg10/d",
  "g53/eg59/eg26/eg149/7fff7f7ff7ffffffff7fff7g13/7fffffffff7fffffeg15/777f7ff7ff7fff7fff",
  "ffffff7g43/eg10/efffffeg29/effdf7fffffffeg15/77g29/dfffff7fffffeg16/77g11/dfffdffff7g1",
  "1/ddg22/ddfffffdfeg23/dfffffffff7fdffffffffdffdg11/eg14/effffffdg10/77ffff7g36/7g28/7f",
  "f7ff77g49/7g14/dffdg80/dffdg50/eg77/7fff7fffffffefff6fff7g45/efff7ffffcg14/ddg32/eg14/",
  "dffffddg10/dg24/dg28/effffffffeff7g11/dg20/effdf7g27/5ff7ff7f7f7f4f7eg23/eg14/6f7f7fff",
  "f7ffefff7g145/77ff7g13/77ff7g29/eg17/7f7fff7f6fff6fe77feg17/7g259/efffffeg68/7g70/7fff",
  "ef7g101/7dg82/77ffff76fffffdg473/eg44/eg26/cg23/effeffff"]

/-- Packed bitset 39 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask39 : Nat := sunMask% [
  "77fffff7g10/7g17/77ffffffff7g25/77ff7g19/7fff7g25/7fffff7fff7g188/7ff7g25/5fffff7g11/d",
  "fffff7fff7g11/dg181/577f5dd7ff5fffffff7g47/5f777ffffffff777ffffffddffffffdfffddg11/dg2",
  "0/775fdffffdg145/7ffd7f577dfffffff7f7g15/7f7ffffff7d5fffffdg12/5f7ff5f7f7fffffffffdf7d",
  "5ffffff5df7dg188/7ff7g56/dffffffff7g14/5f7g12/7g37/dfffdg211/7fff7g19/7fff7g56/7g15/7g",
  "13/7g38/77g23/7g28/7g13/77fff775ff7g14/dg10/77fffffdfff5g18/7ff775fffffff7fff7ffffff7f",
  "f7ff7dff7g12/dg12/77ff7g20/dffdg14/dffdg14/dfffdfffffdg17/dg28/dg12/dg22/ddfffffd5fdff",
  "ffdffdfffffff7fffffddffdg14/dffffffdg33/df5fdfffffff7dffdfffdg21/7fffff7f5fdfffffffff7",
  "fffffff7fffffffff7g15/7f7fffff7f7g32/77fffff7g39/77ff7f7f7g13/dg56/dg23/dffdg91/7f7g33",
  "/77f777f777f7ffffff7ff77f7ff77f7g45/dg19/ddg29/dg29/dg65/7g17/dg17/df775fffffffdfffffd",
  "ffff7ffff577f77ffffffff5f7fdg37/7f7ff7fff7ffffffffddfffff77g10/7g22/dg11/ddg11/77fffff",
  "7fffffffffddg18/7g29/7g26/7f7ff7g13/77fffff77f7g18/7ffff777f7f7f7fff7g12/7ffff77g23/77",
  "f7g61/7g18/7ff7f77ffff7g15/7ff7ffff77ff7g23/7ff7g164/77g55/7fffff7ff7fff7f7fff7f7g17/7",
  "7g19/77g60/575g19/7f777g15/5fff7fff7ffff77g25/7ff77f7f577ffffffff55g17/7g45/dg72/dg328",
  "/7g48/7fffdg12/7g10/dg30/"]

/-- Packed bitset 40 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask40 : Nat := sunMask% [
  "7g45/7g25/77ff7g49/7fffff7fff7g188/7ff7g25/dg27/7g193/577f5fdfff5fffffffdf7g55/dg11/df",
  "ffffffdg37/77ffdg150/7ffd7fd77dg25/7ffffffff7d77f7ff7g12/dfffff75ffdg12/7ffffff5df7dg1",
  "1/dg19/7f77g153/7ff7g80/5f7g12/7g35/7fdfffdg19/dg57/dfffffffdfffdfffffffdg15/dg25/dfff",
  "dg433/55g34/77g10/7g35/d5f7dg10/7dg11/dg16/7g12/df5fdffffdffdfffffffffdg27/7g27/dfffff",
  "ffdf7fdg15/dg21/7fffff7f5fff7g11/7fff7fffffffff7g15/7fffffff7f7fff7g21/77ff7fffffffff7",
  "g39/7fff7fffff7ffffffffdffdg80/dffdffffffffdg14/dg67/7g35/77ff77g12/7f7f7f7ff77f7g40/7",
  "fdffdg13/dfdg47/dffffddg10/dg24/dg39/dg11/dg26/77g26/5ff7fffffffd5f7g39/7f7g13/7g164/7",
  "ff7g12/77ff7fffffff7f7g22/7fff7g18/7fffff7fff7g31/7g95/7ff7ff7g32/7ff7g319/dg23/575g29",
  "/dfffffffff7fdfff7f7ffff77g29/7fff577fffffdff77g17/7g45/dfffffffdg393/7g52/7g12/7fffff",
  "ffffdg31/"]

/-- Packed bitset 41 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask41 : Nat := sunMask% [
  "fffffff7ff6ffffffff7g20/efffff7g26/7g32/eg29/7ffeg149/7ff7g14/7fffdg13/7ff7g30/5f7fff5",
  "g211/67f5df7f654fffffff77eg30/d6g11/dfff77dfffffdg10/d4g11/dfffffdfffffff6fffffefefeff",
  "feffff76fffefff4g145/7dfc7ff57d5g28/effff7fdff5ec5g14/dff5f5g15/7fffefffdf7ddg10/efffd",
  "ffffffeeffffeffff76g15/55ffdfffffff77ffeg20/5ffdg25/5dffdffffffff7ffcg11/dg25/efffefff",
  "ffdfcfffcfefe67g13/ddefeg13/7ff7fffffffffdffeg14/dg16/4f7d7g10/7fffdffffcfefff7dffffef",
  "feeffffffffd66effffdffffefdffffeg10/eg25/dffffeeg17/dg16/dg11/dg10/ecg16/efeg10/deg37/",
  "7ffffffdfffffdfcg20/7dg35/dfcff6dfeg10/e7ffffffffeffdg146/effeg16/efeg15/eg13/eg39/eg1",
  "5/effeffeffeffffeeg20/4fecg34/eeffff775fffefcg15/775g13/4f7c4fffffffff75dffff57fefeeff",
  "6fffffefeeff6f6fffffffdffffdcf5decff5ffdffffffffddg23/d7ffffdfcg35/cg17/efffffeff7dfff",
  "fedecffef7ffffd7fffffffffeffeff7ff6fffffffff7g23/7f7fff7feg20/7g12/7feg20/effeffffffff",
  "efffffeff7fffff7ffffffff4fe4df7feg36/ddffffddg11/dffff75g13/dffcdfffffffdff5dg10/cffff",
  "ffffeffeg14/efff7f7fff7g67/7fff7fffffffefff6ff7ffffff7g25/eg13/efff6fcffcg14/ddg31/cg1",
  "5/dffffddg10/dg23/ddg11/dfcg14/effffff7e65g13/dfffdg16/effff77dff7ff7g11/dfff7f7f5fffd",
  "fffffff4ffedg15/667fffeeffeffeffeffeff6f6f7fffffffefff5fd5f55g13/d5g25/75ffdfddg15/7f7",
  "ffdff5g27/777fdffdfff5g12/777fff77dfffff7f55ff5f556f5fffffff55efdg26/5ffdg17/5f7fff7ff",
  "fffffcfffdg11/dfffff5fffffff75g20/dg151/efeg17/eg17/eg45/eg19/efffffffffefffffffeg173/",
  "eg10/dg19/efff575ffffeg36/dfff7ffffff77g10/eeg17/7fff566fffffdg452/7dg16/7ff6g33/dg10/",
  "eg20/6ffffffffedfeffeffefffffffffdfefffffff"]

/-- Packed bitset 42 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask42 : Nat := sunMask% [
  "fffffff7ff6ffffffff7g20/eg32/7g65/eg149/7ff7g14/7g17/7ff7g32/7g215/67f5ff7ff57fffffff7",
  "7g31/deg15/77g17/d6g44/7ffffeg149/7dff7ff5ff7g38/dg17/dff7f5g15/7g44/7g350/eg34/dg11/d",
  "g11/cg18/eg10/dg53/eg20/7g65/eg152/eg48/eg58/eg32/5ffcg35/effff7fffffffeg15/77g14/5f7d",
  "g11/dfffff5g20/6f7g12/dff7dffffdffdffffffffddg23/dfffffdfcg35/dg17/efffffeg14/effffffd",
  "g16/7ff6g33/7fffffffeg20/7g14/eg41/7g14/cffdg41/dfffffdg32/dffdg23/dg26/eg77/7fff7ffff",
  "fffefff6g49/efff7fcffcg14/ddg31/eg15/dffffdg11/dg23/ddg28/effffffffeg14/dg20/effff7g27",
  "/5g11/4ffeg16/76fffffeg14/6f7f7fffffffefff7g145/55ff7g13/55g50/7f7fff7fffffffcg21/7g18",
  "1/eg83/eg222/dg19/efff57dg41/dg41/7fff5f6fffffdg452/7g20/eg44/eg20/eg29/efffffff"]

/-- Packed bitset 43 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask43 : Nat := sunMask% [
  "g10/effffffff7g20/eg65/eg32/eg167/7g17/7ff7g248/67ffffff6f7fffffff77g32/eg15/77g18/6g3",
  "9/efffffffffeg311/77g23/5g41/7ffeg49/cg329/7g14/eg86/eg187/eg13/eg39/eg51/5feg35/effff",
  "f7f7fffefeg31/5f7f7g17/7g19/6f6g15/5ffdfffffdffffffffddg23/dfffffffeg35/dg17/eg81/7g10",
  "0/4fe5ffffeg60/77g16/dg50/efff7f7fff7g79/efff7g49/efff7feffcg47/eg94/e67g13/dg20/effff",
  "7g39/4ffeg16/66ffffeg15/6f6fffffffffefff7ffdf57g14/dg31/dg16/7f7g33/777g21/777ffff7fff",
  "fffff55g16/55g64/cg205/eg35/eg257/eg10/dg19/efff57fffffeg36/dg22/eg18/7fff7e6fffffdg47",
  "3/eg95/efffffff"]

/-- Packed bitset 44 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask44 : Nat := sunMask% [
  "g10/6g35/7g242/7ff7g32/7ff7g248/67f5dfff75fffffffff7g44/dg22/dcg11/dg13/6fffffefffefff",
  "ffffff7fffffffdg145/7dfc7ff57dg29/effff7fdg20/dffdg17/7fffffffdf7g12/eg21/77g153/eff77",
  "g31/7ff7g44/4ffd7g10/7ffffffffcfffff7fffffeg14/6fffffdffffffdffffeg36/dfffffeg17/dg16/",
  "dg23/eg18/eg10/dg53/eg59/eff6g14/7g158/eg107/effeffeg29/5g43/7f5fffffcg17/dg13/4f7f4ff",
  "fffffff7g15/6g11/6f7fffffffdg13/dffdfffffffffdg23/dfffffffcg35/dg17/efffffeff7dffffeff",
  "dfffffffffdg13/efffffefffffffff7g23/7fffff7feg74/eg17/cffddg46/ddg11/dfffffdg13/dffddf",
  "ffffffdfffdg19/eg111/7ff7ffffff7g43/7fcffcg15/dg31/cg15/dg16/dg24/dg13/dg23/edg17/dg16",
  "/effff77dfffff7g11/dg19/5fffdg15/76fffffeffefffffefffff6f7g13/7fddf5g15/5g31/dg52/77ff",
  "dg25/77g27/5g29/7g64/75g172/eg83/eg29/eg216/575g41/dfff7ffffff77g29/7fff576fffffdg453/",
  "dg16/7ffeg74/edffffeg12/dfefffffff"]

/-- Packed bitset 45 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask45 : Nat := sunMask% [
  "g10/6g35/7g59/eg32/eg185/7ff7g248/67f5ffff65fffffffff7g67/deg49/efffeg145/7dfd7ff57dg3",
  "4/7g22/dffdg17/7g44/7g16/d5ffdffffffff7ffeg20/5g41/7ffcg37/efffefffffffefffcg325/7ffff",
  "ffdfffffffcg57/dg18/e7ffffffffeffdg166/efeg69/eg29/eeg20/4feg35/efffff7f5fffefcg31/4f7",
  "f4g11/dfffff7g19/6f6fffffffdfffffff5ffdffdffdfffffffffdg23/d7ffffffcg35/cg17/eg14/edec",
  "fffffffffdg53/7g41/7g40/eg17/4fe5dfffeg36/ddg17/dfffffdg16/ddfffffffdff5dg37/efff7f7ff",
  "f7g79/efff7g49/efff6fcffcg47/cg32/dg38/cg24/dg17/dg16/eg44/4ffedg15/667fffefffffffffef",
  "feff6f6fffffffffefff7fddf57g14/dg31/dg52/777fdg26/7g14/d56g10/5eg63/cg203/efeg17/eg17/",
  "eg45/eg19/eg17/eg173/eg30/efff777ffffeg48/7g29/7fff7e6g479/6g83/efffffffffdfefffffff"]

/-- Packed bitset 46 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask46 : Nat := sunMask% [
  "7cf64474f4f4fff5f47ff666f4fcf4ffffff76ff66f4f456f5ff6474f45ff5f554ffffff7ff4f47cf65576",
  "f766ffffff7ff444f4f444f4f644g12/74f46e7ff644ffffff7ef66f5454545ff5f4ff7777d47cf6555c6f",
  "fefffefc74445554f4545454f4f74c5456667f76f6ffffffffdddc54f4f4747644545c64f55654g12/5454",
  "ecff5555dddfcd5ff55ff7575f5ffdff7f777fffffff575fdff77f7ff7755f57f57f57555ff7f55f5f557f",
  "5f55ff7f777f77557f5755ffffffff57555ff7777g25/dfdddf5efc4f565cf4dffdfc7f7e67df7ecc575c4",
  "f76ff66f7fc44575c6456fc7ffffd45565c765f5cf45e5e447e5f44565cff765d445e5cf4f65e64g12/dfd",
  "cec5f5cc4dffcccffffffd4f54cg10/6edeffccd5fd4fffff6ef4754cd5d56cd4555ff6f77fff556edfddf",
  "cdc57ccf5555ddcddfcf4554cd4554cg18/dc5decff576ffddddfffffff545656fff5f47ff67fd47cf4777",
  "e7f777f76f4767c55547454f45ff4f5545454ff5f55f5g13/454f4fcdcdc54f454ffdedcg12/54547eff55",
  "d4dddcdc5df5555575d55ff5fffffffff57dd7757f5f777ff7fdf5ff557575557555f5f555557f775f75f7",
  "fffffffd75555575f5777555557555f5f755g12/dffdfdff75ffdffdddfef666f6f666fff7f6fff666f6fe",
  "f7f7fe6ff6ff66f6f666f7f6f6fffefef7f77g10/efefef666f6f766f6f6f6f6f666f6f666g27/666fffef",
  "efef6f6f4f6d4dff7fffff6f6fffffff5fefff6fff6ffffffd5f6f4d4f6f4fcffdcd4f6f6dffefcfffffff",
  "4f7f4f6f6f6f4ffd4d6f7dffff6d4g12/d4f6fcffffffddfede5ffff4545ff45ffff47f7fffd47ff4555ff",
  "ff67ffefc7fff575ff4555ff5f4fff4f45ff65f5ff47d5ff5745ff4fcdffc7f5ff45f5ff4g18/547ffc7f7",
  "fffdddffdfef6f6767ef6fff7f67f7ff6f67ef677fefff77ffff6f6f677f6f6g11/e7676f77f76f67e76f6",
  "767fff7676ff7676f6767ef6f777g14/7676fefffffffffefe5cfff454544c5ff5f67ff666ffffff55fc4f",
  "767f66ff74f45f5464545cd4f4ff44745fefff54f45ff6f5f4f5c45654f4f67667545644f65744g12/5454",
  "6e5ff5d5fddcfc7fff7755f555dff5f7ffffffd5fdf555fd5f77ff77f5f555ffffff77f777fffffff5f577",
  "dffffd5df75dfdfffd55fdf57df7f555fd55fdf757g12/57f57d5ff5d5g18/dffdfdfffeeedcfdccddfcff",
  "fffffffcfcccddfcecdcfcdefeffefddfceedffcfcfdffddfcfdccdcfcfcfdfddffefeeefcfeccg18/dffc",
  "ccfdfcfdffffff545d445ff5f47f7766d47dc4fdddcff67f76f4776c55556454f55cf4f564567fe7dffffc",
  "5cd7f475555dd45df4745544545fc4f4574g13/5455ec5f5544dddfccdff465f454655ff7f57f7667d67cf",
  "5755c6f777f77f676675f5465545475f5f565545c675fd6f57f777775556554d4f5ffffff545465f55665g",
  "12/55546f5f54e5dddceddefff4fffffffff7f4ff76fedc7ef6f77efffe7fffffffffd556f4d557f5fff7f",
  "4ffffffff57f4dc5ffff677f6d456fff456f4fffffff456fcg12/df56fcdf76f4dfdefc7ff777575df75ff",
  "7f77ff777dffdd7dddddf7f7f77f5f557ffffff55555ffff557d555775f55f7fd77577555575555f77f555",
  "7555557ff5777g14/557f5f5557dddddf5cf44455fc445ff5ffffffffd5fcc557fc4ff6ff66ffffff55fc7",
  "474f45cfcf54454f466fff4f65df64f74ff5477fff774f4447ff6f6fff664g12/dffcecdffffcddfcccfff",
  "ccffedcccfffdfcfffeeefdffddfffeeffeffeefcfcccfddceffefefefcfdccfcdfeeffdcfcfcdecefdddd",
  "dfffffffffefefffffffcffccg13/cdcecffdcccfffeee5cf45f76766f5ff5ff7f766fd47eff557c4ffeff",
  "eff47f6f77776f54755ffff54f55757f5ffcffdffecf74754ff474ff74744f5c746ff476g14/dcfcef5f74",
  "4fddfccffef76f76766f7ff7ff7f766ff67feffffeeff67f6ff6f66f7f766f7e767fffffff7ff66f7f76ff",
  "7effff76776f76f6ff76766ff6766ff6766g13/76766f7f777ffffeef5cf45cg12/7f7677fe7ef6ffffff7",
  "67f7ff4745f555674545476fff5ff5757f75ff4f65d5654fcdddc54d4f4fcdcdc545ff4ff5654g12/54547",
  "d5f5454dddcdcdcfdcd767e6f5ff5f57f7667d47cd555fc5ff67ff7f47445555565dfdcfdf4f54ff676675",
  "f54f55c5f55745555ffdffdf45445fffffff57755g12/54546d5f5545dddccfffffff5454545ff7f4ff76f",
  "6d47cff5d5c5f767f76f474545f7474545454f4f5547454765ff4f45c565f7f5554d454f47c54545c5454f",
  "c5654g12/545f7c5ff5f5dddcde5cf4c4g11/e7f76e6d67ccf555ccffeffeef476e4dddcecdcfcdcf4fffc",
  "5555f7ffdffe5c56c4f455d4545ff4f4f6c45c54c4f456e6g12/56d4fc7f55c4dddfcc5cffc6ffffff7fff",
  "f6fffffff47fc6555f4f767f67f47f46f55f767f5f56f6ff66565f675f5ff65d5f4e745f46767ff6ffffff",
  "5f5f4ff45f46g24/dddfce5cffcf57ffff5g11/d4ffff55df4f76ff6ffcffcf57dfff54df5ff4ff4f56ff6",
  "f5fdfff5ddf5ffcdfcf54dffff4ff4f54df4ff6df4g13/54df7f5fdf4fdddfcf5cf4f4ffffff5ff5f4fff6",
  "f6d4fcf455feff76fff6fff4f4d5f4f454f4f4fdfdffffffff5ffcf45cf6fc74fff4f4f4fc74f4ff76feff",
  "f5f7f4g12/54f4fc5ff4f6ddfcfc7ef66ef4f4e45ff7fffffeeef6fef655fdff76ff66ffffff55f46476f6",
  "76f4f56454f4767ff6f65ff66475ff64d4f4f474f46456f464f4f664g12/54f57c5ff464ddfcec"]

/-- Packed bitset 47 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask47 : Nat := sunMask% [
  "7cf44474f4f47ff5f47ff666f4fcf4ffffff76ff66f4f44475ff6474f45ff4f544ffffff7ff4f47cf64476",
  "f766ffffff7ff44474f444f4f644g12/74f46c7ff444ffffff7ef66f5454445ff5f47f7777d47cf4555c4f",
  "feffeef474445554f4545454f4f5445454667f76f6ffffffffddcc54f4f4745444545444f45644g12/5454",
  "6cff5555dddfcc5ff55ff7555f5ff5ff7f777fffffff575d5f777f7ff7755f57f57f57555ff7f55f57557f",
  "5f55ff7f777f77555f5755ffffffff57555ff7777g25/dfdddf5efc4f565cf4dffdfc7f7e66df7cc4575c4",
  "f767f66f67c44575c6456fc5ffffd44565c665f5cf45e5e44765d44565cff765c44565cf4f65e44g12/ded",
  "cec5f5c44dfdcccffffffd4f54cffffffff776edcfdccd5fd4fff7f6ef4754cd5556cd4555cf6f76fdf556",
  "edf55fcdc574cf5555ddcddfcf4554cd4554cg18/d4556cdf554fddddcfffffff545454fff5f47f767fd47",
  "cd4777e7f767f76f4745455547454f45ff4f55454547f5f55f5g13/454f4fcdcdc54f454ffdedcg12/5454",
  "7cff5454dddcdc5df5555575555ff5ffffffffd57dd5557d5f777f77f575ff557575557555f5f555557577",
  "5f75f5ffffff7575555575f5757555557555f57755g12/ddfdfdff75ffddfdddfef666f6f666fff7f6fff6",
  "66f6fee6f7fe6ff6ff66f6f666f7f6f6fefefef7f77g10/6f6fef666f6f766f6f6f6f6f666f6f666g27/66",
  "6fffeeefef6f6d4f6d4dff7fffff6f6ffffffd5fedff6fff6ffffffd5f6f4d4f6d4fcffdcd4f6f6dff6f4f",
  "ffffff4f7d4f6f6f6f4ffd4d4f6dffff6d4g12/d4f6fcffffffddfedc5ffff4545ff45ffff47f7fffd47ff",
  "4555fff767ff6f47fff555ff4555ff5f4fff4f45ff65f5ff45d5ff5745ff4dcdffc7f5ff45f5ff4g18/545",
  "ffc7f7fffdddffd7ef6f67676f67ff7f67f7ff6f67ef6777eff777ff7f676f67776f6fffffffefffe7676f",
  "67f76f67e76f67677ff7676ff7676f67676f6f777g14/7676fefffffffffefe5cfff45454445ff5f47f766",
  "6ffffff55fc4f767f66ff74f45f5464545454f4ff44545f6fff54f45ff6f474f5445454f4767666545444f",
  "45644g12/54546c5ff555dddcfc7ff77755f5555ff5f5ffffffd5fdd555fd5f77ff77f5f555ffffff77f77",
  "7fffffff5f577dffdfd5df755fdfddd55f5f575f5f555f555f5f755g12/55f57d5ff555g18/dffdfdfffee",
  "edcfcccddfcfffffffffcfcccddfcecdcfcdcfeffefdcfceedffcfcddffddfcfdccdcfcfcfdfddffefeeef",
  "cfeccg18/dffcccddfcfcffffff5455445ff5f47f7766d47dc4ddddcf767f66f4754455556454f554f4f54",
  "4545f66dfddfc5c57f47555555455f4745544545f44f4574g13/54556c5f5544ddddcc5ff465f454655ff5",
  "f57f7667d47ce5555c6f777f77f676675f5465545475f4f5655454675f54f57f77777455655454f5ffffff",
  "545465f45665g12/54546d5f5465dddceddcfff4ffffffdff7f4ff76f6d47ef4f77efff67fffffffffd556",
  "f4d557f5fff7f4ffffffdf56f4dc5ffff677f6d456fff456f4fffffff456f4g12/df56fcdf56f4dddefc7f",
  "f7775555f75ff5f77f7777df7dd7dddddf777f77f57557ffffff555557fff5575555775f55f7fd57577555",
  "575555f77f5557555557ff5757g14/557f5f5557dddddf5cf44454f4445ff5ffffffffd4fcc455fc4f76ff",
  "66ffffff55f46454f454f4f54454f466fff4f45cf64f74ff4477f7f774f4447ff6f6fff644g12/dffcecdf",
  "fffcddfcccfffccffcdcccfffdfcfffeeefdfdddfffeeffeffeefcfcccfddceffefefefcfdccfcdfeeffdc",
  "fcfcdeccfdddddfffffffefeeefffffffcdeccg13/cdcecffdcccfffeee5cf44f76766f5ff5ff7f766fd47",
  "cff557c4ffeffeff47f4f77766f54745ffff54f55757f5f74ffdffecf74754f5474ff74744f54744ff476g",
  "14/dcfcef5f744fddfccf7ef66f76766f7ff7ff7f766ff67eeffffeef767f6ff6766f77766f76767ffffff",
  "f7f766f7f76ff7e7fff76776f7676ff76766f76766ff6766g13/76766f7f777ffffeef5cf454g12/7f7676",
  "f67ef6ffffff767f7ff4745f555474545454fff5ff5555775ff4f45c5654fcdddc5454f4fcdcdc545ff4ff",
  "5654g12/54547c5f5454dddcdcdcfccd76766f5ff5f57f7667d47cc555fc4f767ff7f47445555465dfdcdd",
  "f4f54f7676675f54f55c5f45745545dfdffd745445fffffff55755g12/54546d5f5445dddccfffffff5454",
  "545ff5f47f7676d47cdf555c5f767f76f474545f5474545454f4f5545454765ff4f45c565f7f55545454f4",
  "745454545454f45654g12/545f7c5ff5f5dddcdc5cf4c4g11/e7f76e6d47ccf555ccffeffeef474c4dddce",
  "cdcdcdcf4fff45555f7dfdffc5c56c47455c4545ff474f4c45454c4f456c4g12/5454ec5f54c4dddfcc5cf",
  "f46ffffff7ffff6ffffffd47fc6555f4f767f66f47f46f55f665f5f56f6ff66545f665f5ff65c5f46745f4",
  "6767ff6ffffff5f5f4ff45f46g24/dddfce5cff4f54dfff5fffff7fffffd4ffff55df4f76ff6ffcffcf55d",
  "fff54df5ff4ff4f54df6f5fdfff5cdf4ffcdfcf54dfff74df4f54df4ff4df4g13/54df6f5fdf4fdddfcf5c",
  "f4f4ffffff5ff5f47ff6f6d4fcf455fcff76fff6fff4f455f4f454f4f4fcfdffffffff5ff4f45cf6f474ff",
  "f4f4f4f474f4ff76f6fff4f6f4g12/54f4fc5ff4f4ddfcfc7ef66654f4645ff5fffffeeef6fee655fcff76",
  "ff66ffffff55f46476f676f4f56454f4667ff6f65ff66474ff6454f4f474f46454f464f4f664g12/54f46c",
  "5ff464ddfcec"]

/-- Packed bitset 48 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask48 : Nat := sunMask% [
  "ffff577dfffffffffd7ffff7g12/7fff7ffdg20/5dg13/dff7dfffff7g13/dfff5fdfffdg22/55g12/dddf",
  "dfdg12/dfdffffdg10/dfddg14/dffdfdg33/dffddffffddg23/dddg17/dfdfffff7g11/dfdfdfff7f7fff",
  "7ddg19/5f5f7fffffffff7f7fff7fff7f7g11/5f5fff7g27/dfffdfffffff5f5dfddfffff7f7g16/7ff7ff",
  "7fdf5g15/d7dfffd77g14/7ff7ffffff77ff755f5ff5f7fff7g12/dffdffff7dg14/d5fdfdg18/dffd7fff",
  "fffff5fdfdg16/7fff5f7g14/77g10/5fd7ddfdf7dg18/dffdffffdf7ffdg148/ddfddff77fffdg21/7ff7",
  "7ffffdfdg19/dff7f7g15/7ffff77ffff7fd5fd57f5df7fffdg12/dffdg165/7ffdg53/dfdg18/7g14/dff",
  "7g22/d7g10/dfffdg151/7g13/7g17/7g29/7g11/7fffff7fff7f7fffffffff7f7g46/dfdddg21/ddg26/d",
  "ffddffdg33/dddfddg21/dfffffddffdffff7g11/dg12/dfdff5ffd5f77ff7ff5fdd7g22/77g10/7g13/7d",
  "ffff55ff5ffdfff7g12/77ff7ffffdf7g18/dffffdffffffddfffddg35/dg16/dg13/dg39/dfdg148/dfff",
  "ffff5dffdfffffff7fffdffdfffffdg10/7g16/dffff5f5dg10/7ffff77g15/55fffffddg15/77ffffff5d",
  "g25/7fffffffdg65/7fffffffff7fffffff5g27/7dg301/ddddfffffdfffffffdffddg13/dfdddg13/dfff",
  "dffdg10/ddg28/dg17/dfdg166/7g11/7g17/7g95/7g10/dfddg13/7g17/77ff7ff5fddg19/5ffff7g10/7",
  "ffffffff7fffffdfddd55fff7fffff5g12/55ffffffff7fffffffddffdff7ff7f5ffff7g12/7ffd5ff7fff",
  "ff5fdf7g22/77g10/7dfffff7fffffff5fd55fffffffdfff5g13/dfdfffffdf5ddffdg31/5fff5f77ff7ff",
  "7g17/dffff7g12/dff7g19/5fff5g19/ddg10/ddffdffffdd7g12/7f7ff7dffdffdfdddffffffffdfff5g1",
  "7/d5f7df7ffffffff7fffff7ff7777g11/7ff7f77ff7g12/5ffdffff7ddffffffffdfff7g28/5ffffffff7",
  "fff7g23/7fffffffdfffff7fff7f7g17/5fff7g25/dffdg289/7fff7ff5fdfd5g17/7fffff77ff7g20/dfd",
  "7g20/7g11/dfdf5dffffdfdfffdg15/d7ffffd77ffffff"]

/-- Packed bitset 49 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask49 : Nat := sunMask% [
  "g208/dfdg33/dg35/dg25/7g25/7dg20/5f5f7fffffffff7g23/5f5fff7g27/dfffdg190/dfdg20/dg30/d",
  "7fdfdf7g27/dg156/dffffffffdg32/dg53/ddfdfffddfffffdg238/dg35/dg37/dfffdg151/7g61/7g11/",
  "7g11/7fffffffff7f7g104/dg36/dfdg51/dg32/df7g22/7g11/7g13/7fffff5fff5ffffff7g21/df7g72/",
  "dg16/dg53/dg158/7fffdg11/dg19/7g21/5f5dg10/7g21/5g31/5dg25/7g119/7dg303/dg17/dg16/dfdg",
  "20/dg11/dg354/ddg40/dg36/7g19/7ffff7fffff7g22/7g11/dfffffffdffff7g16/7g10/df7g22/7g12/",
  "dg15/d55g11/5g64/7g31/7g15/7g19/5fff7g31/dfffdffffddg19/dffdg37/d5f7g35/7fffff7g23/7g5",
  "6/7g94/dg293/7g58/dg37/7fffffdfffffdg21/d77ffffff"]

/-- Packed bitset 50 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask50 : Nat := sunMask% [
  "ffffdffdg35/dg20/ddg13/dg23/dfffdfdfffdg22/ddg31/dg35/dffdg35/dffdfffffdg26/dg17/dffff",
  "fff7g11/dfdfdfffff7g25/5f5f7fffffffff7f7fffffff7f7g11/dfdfff7g27/dfffdg152/5fdg23/dfff",
  "ffffffdfdfdg20/dg16/7g13/d7ddfdf7g27/df7g152/dfddff77g28/77ffffffdg22/7f7g21/7ffff7fd5",
  "fd57f5df7fffdg238/dg35/dg37/dfffdg151/7g61/7g11/7fffffffff7f7fffffffff7f7g46/dfddg23/d",
  "g26/dffddg70/dg32/dfdff5ffd7f77ff7ffdfff7g22/77g10/7g14/dfffff5fffffffff7g21/dg33/dfff",
  "fdg52/dg13/dg39/dg159/dg17/dfffffdg10/7g16/dffff5f5dg10/7g21/55fffffddg23/7g26/7ffffff",
  "fdg83/5g27/7g303/ddg17/dg16/dfdg385/dffdg13/7g24/dg27/7g10/7g19/55fff7fffff5g22/7fffff",
  "fffdffdfffff7ffffff7g12/7ffd5ffffffffdg26/77g11/dg13/5fd55fffffffdfff5g28/dg35/5g31/7g",
  "12/dff7g19/5fff5g31/dfffdffffddg19/dffdffdffddffffffffdg22/5f7g21/7f7g16/77g23/7ddffff",
  "ffffdg32/dg12/7g23/7g37/dfff7g28/dg298/dg53/dg21/7g15/7dffffdg27/df7ffffff"]

/-- Packed bitset 51 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask51 : Nat := sunMask% [
  "ffffdffdg35/dg20/5dg13/dff7ffffff7g13/dfffdfdfffdg22/d5g33/dffffdg12/dg57/ddfffffdg24/",
  "ddg25/7g25/7dg20/5f5g11/7f7fffffff7g13/5f5fff7g27/dfffdg12/dg33/dfdg15/dfdg35/dfffffdg",
  "27/dg15/5fffdg18/dffd7ffffffffdfdfdg20/dg16/7g13/dffdfff7dg28/7g151/ddfdg39/dfdg53/dff",
  "dfffdffffffdg181/7g56/dg38/7g34/dfffdg213/7g11/7g11/7g61/ddg22/dg26/dffddg36/dddfdg28/",
  "ddfffffff7g32/dfffffffffdfff7g22/7g11/7g14/dg15/7g21/dg33/dffffdg35/dg16/dg13/dg190/df",
  "ffffff7g24/dg10/7g21/5f5dg32/55fffffddg58/dg75/7fffffff5g27/7g304/ddg13/dffddg13/dfdfd",
  "g13/dffffffdg10/ddg28/dg312/7g10/dfddg38/dfdg20/7g15/7g19/75fff7fffff7g22/7ffffffffdff",
  "dff7g25/d5g10/df7g22/7g12/dg13/5fdf5fffffffdfff5g177/dg14/7fffffdffdg15/dfff5g17/d5f7d",
  "g19/77g18/77ff7g20/7g43/5g12/7g94/dg289/7fff7ff5fffd7g17/7g30/dfd7g20/7g11/dfdfddffffd",
  "fdfffdg21/d77ffffff"]

/-- Packed bitset 52 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask52 : Nat := sunMask% [
  "ffff577dg28/7fff7ffdg20/5dg13/dff7ffffff7g13/dfffdfffffdg22/55g13/ddfdg16/dffffdg10/df",
  "dg18/dg35/dffddfffffdg24/ddg25/7g11/dfdfdfffffffff7dg20/dfdg11/7f7fffffff7g13/5f5fff7g",
  "27/dfffdfffffff5f5dffffffff7g18/7ff7ffffdf5g41/7g10/75ff7ff5f7g24/7dg14/d5fdg20/dffd7f",
  "fffffffdfdfdg20/dg16/7g13/d7ddfdf7g22/dffffff7g151/ddfddg40/dg53/ddfddffdg22/dg165/7g5",
  "6/dfdg33/dff7g23/7g10/dfffdg151/7g13/7g17/7g41/7g11/7g60/ddg23/dg26/dfffdg37/ddfddg21/",
  "dfffffddffdffff7g24/dfdfffffdff77ff7ffdfff7g34/7g20/7fffffffff7g13/7ff7ffffdg32/ddffff",
  "dg52/dg55/dg148/dffffffffdg10/7g12/dg10/7g21/dfddg10/7g21/55fffffddg23/7g449/dddg14/df",
  "fddg15/dfdg13/dffffffdg11/dg28/dg17/dfdg303/dffdg31/7fff7ffdg38/7g17/dd75fff7fffff5g13",
  "/5ffffffff7fffffffddffdg28/ddffffffffdfdg37/dg15/dddfffffffdfffdg13/dfdfffffdffddffdg3",
  "7/77ff7g20/dg17/dg22/5fff5g31/ddfffffffdd7g18/dffdffdfdddffffffffdfff5g18/dffdg10/7fff",
  "fffff77f7g16/77ff7g15/dffff7g10/dfff7g28/dg12/7g31/dfffffffff7g19/7g29/dffdg289/7fff7f",
  "f7ffff7g17/7fffff7fff7g22/d7g20/7g16/dffffdg21/d7ffffd77ffffff"]

/-- Packed bitset 53 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask53 : Nat := sunMask% [
  "7dff5575fdffffffff7fff77f5fdf5ffffff77ff7ffdfd5ffffffffdfddffdfdddffffff7ffdf5fdfff5g1",
  "5/d55f5fdfdg18/77fdff7fff55ffffff7fff7f5d5d5g11/7ffd7dffff5g10/d7d5fffffff5d5ddffdffdf",
  "ffffff7g27/7f5d5d7ffddg15/7f5dfffffd5fddffffdffffff75fdfffffff7f7fffffffff5fffdff7ff7f",
  "ffffdfffffff777f7g13/dfddffff7fffffffff7f7fffffffffdf5d5ff7g28/dfffdfffffff575dfffffff",
  "f7fff7fff7fff5f5d7ff7ff7ffffd75ffffff77fd7ffffffff75f77ffffffffdff5fffff7fffffff7fd755",
  "f7df5f7dff5g14/ddfd7f7dffdffffdffffffd5fd5g11/7fffffffdffd5ffffffffd7dfdffffffd5dd5fff",
  "ffffff5d7ffffffffd5ffdf7g11/5fd5ddf5d5g21/5dfdff5f7ffdffdg146/dfd5d777g16/77fff7f7f7f7",
  "7fffffffdffffffff777f7fffffff5d7f7ffffdg14/7ffffff7fd5f557d5df5g19/dffff7dg157/7f5ffdg",
  "44/7fff7fdffdfd7fff7dffffdg22/d5f7fffffffff5g24/dfffdg151/7f7g11/7g45/7f7g11/7ffffffff",
  "f7f7g11/7g39/ddfffdfdfddg19/dffddg10/dfdffffffdddddffdffddfffffffffdfdg32/dffdg14/ddff",
  "fffddffdfffd7ffff755fd7g14/5fdf55ffd7f77ff7ffdff75ffffff77ff7ffffffff5fd77dffffdfdfffd",
  "ffffff7ffffffdfff5f5fdf7fdfff7g12/77ff7f7ffdg32/ddffdfdg12/dffddg18/ddffffdffffdfdfffd",
  "g13/dffdg12/dg22/ddfdfffdffffff7g11/7f7g17/7fffff7fffffffff7g71/7f7fff7f7fffffffffdfff",
  "f5fffd7fffffffff7f77ffffff7ffdff7f7f7fff7f77ffffff575f77fdfdff555d77dfdffdff7ff7fffff7",
  "g12/55fd75f5dff5g12/77df7f7f7ff7ddfffdfffffdg59/dg11/dg23/dg11/dg36/dfddg14/dffdd7dfff",
  "df7f7ffffffd57ffffffff5d5g13/5fddf7ff7ff7ffffff7f7ff7fffd5f575d57ffdff7g20/5df7dg158/d",
  "g15/dfffdg13/dfdfdg13/dfffdfdfffffffdfdfdg29/dfffdg15/dfdfffdfdfffffffdfdfff77g11/7fff",
  "f77g16/dg11/57dfffffdfff57dfffffdg28/7ffff5g19/dffff7ffffdg10/777fffffffff7f7ffff77g10",
  "/77g15/7f7fffffffff7fffff7g24/7fffff7fffff7g16/777fff7f7g10/dfdddg12/7fff7ffffff7fffff",
  "f7fff7ffdfd5fffffff55fd7fffffff77fff75ffdf7fdfffdg11/7fdfddd55fff7fffff5g13/7fdfd7g11/",
  "ddffdg19/ddfddddffddffffffffdfddfffffffdfddg14/dfddfdfddffdg13/dfdddfffffffdfffdg14/dd",
  "fdffddddddffdg21/7g15/777f7fff7d55ffffff555df7fdffdd7d5ff75ffdf5fd5ffffffff7fffffffdfd",
  "555f5d5dg18/775f7dffffffddffdfddfdddg12/7f7fffdf7dff5f5ddffffffffd7ffdffffffddfddfffff",
  "ff5d7df7ffdffffd7ff5fffff77f7ff7fdfff5fffffffddff7g12/7fddfd7f5dd5fffffffdffd7g19/57fd",
  "7dfdfdffffffffd7f57g18/5f5ff7ffdff7fdfffff7fff77f7ff7g13/7fff7g25/dffdg289/7fff7ffffdg",
  "15/7fff7ffffff7fff7g13/77ff77fffdfd57fdg13/5f7g16/57fd75g18/7ffd7d7ffd77dfffff"]

/-- Packed bitset 54 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask54 : Nat := sunMask% [
  "ffffdffdg35/dg17/dffddg13/dfffdg52/ddg13/dffdg14/dg17/dffdg56/dfffffdg26/dg17/dfffffff",
  "7g11/5fffdfffff7fffffdg33/7fffffffff7f7g11/dfdg31/dfffdfffffff777g13/7g14/7ff7ffffff7g",
  "22/77g11/7fffff7g12/7f7ff7f7fff7g20/7g16/5fdg20/dffdfffffffffdfdfdg20/5d7g14/7g13/d7dd",
  "fdf7g27/5f7ffdg155/77g25/7ff7fffffffdg22/7f7g26/7fd5fd57f5df5g242/dg35/dg37/dfffdg151/",
  "7g13/7g47/7g11/7fffffffff7f7g52/dfffffdfddg19/dfffdg26/dffddg70/dffdfffffffff7g19/dfff",
  "f5ffd7f77ff7ffdfff7g22/77g25/dfffff5fffffdfff7g21/dg32/ddffffdg66/dg15/dg23/dfdg24/7g1",
  "7/7fffff7g89/7g18/dg10/7g12/dg10/7g21/5f5dg10/7g21/55fffff5dg23/7fffddg445/dg15/dg17/d",
  "fdfdg13/dfffdg69/dfdfffffffdfdg39/dg19/dfffffdg69/dg41/7g28/7g30/7g11/7g52/7g47/7ffff7",
  "g29/d57fff7fffff5g31/dffdg25/dffddffffffffdg39/dg13/dfdddfffffffdfffdg24/ddffdg67/7fff",
  "f7g17/7g12/7fff7g40/ddg19/dffdffdffddffffffffd7g21/5f7dg20/7f7g41/7ddffffffffdffd7g28/",
  "dg12/7g20/5ff7g13/7fff7ff7g16/7fff7g25/dffdg298/dg53/dg21/7g16/dffffdg27/dffffffff"]

/-- Packed bitset 55 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask55 : Nat := sunMask% [
  "ffffddfffdg47/dg17/dfdg58/ddg16/dg14/dg17/dffdffffffffdg47/dfffffdg26/dfddffffdfffffff",
  "dfdfffffffff7fffffffff5fffdff7ff7g15/7g15/dfddffff7fffffffff7g13/dfdg187/dffd5g19/dffd",
  "5g10/dfdfffffffffdg10/ddg10/7ffff7g11/5fd5dff5f5g27/5f7ffdg151/d5d7f7g21/7f7f7f7ffffff",
  "ffdg29/dg21/7ff5ffffffffdg239/dg10/dg27/dg37/dfffdg153/7g11/7g59/7g11/7g51/ddfffdfffdd",
  "g19/dfffdg20/dddfffdfffdfffffffffdfdg35/dg22/dffdfffd7ffff7fffdg15/dffff7ffd7f77ff7ffd",
  "ff75g19/dfdg27/dfffff7fffffdg16/77ff7f7ffdg32/ddffdfdg12/dfffdg19/dffffdffffdg22/dg12/",
  "dg22/dffdfffdffffff7g11/7f7g105/7fffff7f7g19/7fffffffff7fffffffff7fffffff7f7fffff7ffff",
  "fffff7g23/7g45/77ff7f7f7g450/dg15/dg17/dfdfdg13/dfffdfdg67/dfdfffffffdffffff7g11/7g22/",
  "dg11/dfdfffffdg11/dg28/7g29/7ffffdg22/7f7g16/77g17/7g15/7g30/7g22/77ffff7g16/dg12/7g53",
  "/5ffff7g23/d7g10/dg18/7g11/ddffdg19/ddfddfdffddffffffffdffdg10/dg14/dffdfdg31/dfffdg21",
  "/ddddfffdg37/77ff7g31/7g27/7fffff7g19/77ff7g43/7f7g11/7g45/7f7g33/7fffff7f7g10/dffdg25",
  "/dfffdg31/dfffffffdg10/7ffffff7g49/dg325/7g22/7fffffddg16/7f7g16/7g29/7g11/"]

/-- Packed bitset 56 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask56 : Nat := sunMask% [
  "ffff5777g10/7fff77g12/77ff7g23/dg38/7g22/77ffffffff55g14/dfdg14/dfdffffdg10/dfdg57/ddf",
  "ffffdg41/5fdfffffff7g11/5fffdfffff7g39/7fffffffff7g13/5f5g31/dfffdfffffff575dffffffff7",
  "fff7g14/7ff7ffffdf5g32/dff5fffff7fffffffffd75ff7ffff7g25/dffdg11/d7fdg20/dffd7ffffffff",
  "dfdfdg20/ddg15/7g13/d7ddf5f7g29/7g152/dfddg40/dg20/dg32/ddfddffdffdg25/dg159/7ffdg53/d",
  "fdg33/dff7g34/dfffdg151/7g13/7g59/7g11/7g51/ddfffffffddg19/dffddg10/dfdg13/dfffdg69/dd",
  "ffdfffffffff7g19/dfdfffffd7f77ff7ffdfff7g55/7fffffdfff7g12/77ff7ffffdg32/ddffffdg52/dg",
  "29/dg25/dg42/7g105/dffffffffdg10/7g12/dff7fffffff7g21/dfddg10/7g21/55fffffddg15/77ffff",
  "ff7g450/dg15/dg19/dg15/dg47/dg35/dfffff77g11/7g22/dg19/dfffffdg39/7g24/7ffffdg149/dffd",
  "g13/7fff7g13/7fff7ffdg56/dd55fffffffff5g13/7g16/ddffdg19/ddfdddfffdfffffffffdfdg37/dg1",
  "5/dddfffffffdfffdg24/ddffdg37/77ff7ffffdf5g13/dfffdffdg10/ddg18/d555fdf5g81/7g35/7ff7f",
  "ffff77f7g20/7g12/7fffffff7g10/dffdg27/dfdfffffffff7g23/dg10/dfffff7ffffff7g16/7g32/dg2",
  "93/7ffffdg26/7fff7g22/dffdffdg15/7g16/5fff7g23/7ffffd77ffffff"]

/-- Packed bitset 57 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask57 : Nat := sunMask% [
  "7fff557g11/7fff77g12/77g34/7ffff5fffff5g16/55g24/7fffff7fff5dg10/7fff5d5g11/7ffdfdffff",
  "5g10/d7d5g56/d5d7ffddg27/ddffffdfffffff5fdfffffffff7fffffffff5fffdff7ff7g31/dfddffff7f",
  "ffffffff7g13/dddg45/5fffffffff7fffffff7fff5f5g14/dg20/dg11/dff5fffff7g11/7ff7g23/dfff7",
  "fffffdg11/dffd7g19/dffd7g10/dfdg20/ddg10/5ffdf7g11/5fd7dff5d7g21/dffdg159/ddd7f7g17/7f",
  "ff7f7g12/dg20/dffffffffdg21/7fddg33/7dg162/dg50/dffffdfffffdg27/d5f7fffffffffdg24/dfff",
  "dg153/7g11/7g59/7g11/7g51/ddfffdfffddg19/dffddg10/dfdg13/dfffdfffffffffdfdg32/dg17/dff",
  "ffffddffdfffdffffffdffdg19/dfffdg35/dffdg10/dg17/dg33/dg32/ddffffdg12/dfffdg24/dffffdg",
  "35/dg25/dfffdg128/7g35/7fffffffff7fffff7f7g41/7g45/77ffff7f7g14/dg59/dg35/dg11/dg59/7f",
  "fffff7f7fffffff7g25/7ffff7ff7ff7ffffff7f7fffffff7ff77f7g27/7g162/dg15/dg19/dg15/dg47/d",
  "g35/dffffff7g11/7fffff7g16/dg19/dg11/dg28/7ffffdg24/7ffffdg153/dg12/7g10/7ffffff7g35/5",
  "ffff7fffffdg17/d7g10/dg17/d7g11/dfffdg19/ddfdddfffdfffffffffdfddg25/dffdfdfffffdg13/df",
  "dddg11/dg17/dffffffddffdg163/7f7fffff7fff7f7g11/7g45/7f7g33/7fffff7f7g10/dffdg29/dffff",
  "ffffdffdg21/dfffffdg10/7ffffff7g49/dg293/7g35/7g24/ddg16/7g18/7fff7g23/7d7fff7fffffff"]

/-- Packed bitset 58 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask58 : Nat := sunMask% [
  "ffff44f7fff4ffffff7fff66g12/77ff7ffefff6g16/5g14/dff5f76fff6g13/5ff7dfcffedg22/44fffff",
  "ffeffeffffedg14/efcfffdffeffffffffcfcg18/cffffeeg28/efffdfffffffedg22/ddfffffeffffffff",
  "f5fffffffff7g25/7dg18/dfdf5g11/7f7f7fffff5fddg10/5f5fff7f7g25/dfffdf5efd6f575cf5ffffff",
  "7f7f6fdffffdffffff77ff67fffdf5g15/d65g16/777effe7dfffffffdd7fff7ff5f7ff7g21/5dg14/d7fd",
  "ecg12/deffedd5fd6fffffeffc7dfcg16/7fff5f6g14/7ffffddddfdffdd7cdf5f7dg28/6g13/7f7f76fff",
  "fff7fff7fdg13/7f76fffffcg16/55ff5g23/5ffeffdfff7fff77ffdfdcg20/7fdfffffdfddfdddg37/dfd",
  "g20/dg23/dffffdfffdffddffdffdfffdg175/efffff7fed4fffffffffefffffffff7fefff7fff6g22/ddd",
  "g36/7g34/dfffde7ffff77ffff7ffffff7f7g11/dfffff7fffff7g20/7ff5g15/7ffff7g11/77fdff7g26/",
  "7g10/efff677fff7ffffffff7ff7g13/77ffffefef7g20/7efffffffffe7efefffffff77ffffffefefffff",
  "ff77g32/efffffffffdddfffffffffeeeffffffddfcdg10/cfcg13/dfffcffffeg14/effeeffddfdfffeff",
  "ffdfddfeffeeg21/ddffdfffe7fff77g18/ddfdfffffdff77ff77fdfff7g22/7g11/7fffffffddfdffffff",
  "f7fffffffdfff7g21/dg29/eefdcfdefddg11/efcg23/eeffffffffdg10/dcfdfffffdg11/eeg22/ceffdg",
  "11/7fff6g10/66ffffefffffeff77ff6g22/6g18/6f7g14/77ff7ff7f77f7g23/66ffffffdffde5ff5ce7f",
  "fffff7f7ff7fffffffddcef7ffff7ff7ff7g16/e5df5cefffffffff7ff77fffe7fdddfdffffff55fff5fdd",
  "eedg21/dedg27/efefffefffffeg51/efffefffffffffefcfffffffffefcg21/efcfffffeg292/cfffddcc",
  "g13/dffddg11/efffdfcg13/dfdecffdg10/edfceg25/cffcg30/eg154/eg14/effeg11/effeg26/efffff",
  "fffeg29/effeg36/eg14/7f7ffefeffffffff77fffffe7eg22/7g13/77fffffff7fffffffefe777ff7fffe",
  "7g21/7e7effffffdcffcf77feeg13/dcfcddf5fcdff7fffffcfcg15/dfdcffffeeg11/dd7g10/dfffdfdff",
  "fffffdffddg21/dffddffcg22/effdffdfffdff5f77ff7ffcfcfcg13/dffdcffdc7ffffffffcdedfffffff",
  "ffddfeffdc7c5ddf5ffefe7eg21/dfdddffff7ffdg14/7f7fffdffddg14/dg17/dffffdfddg10/7fffffff",
  "ff5f5g16/55g23/7g14/6g19/cffcff5df4ff7ff77fcfff6g20/dg10/dffcffefff6f6fffeg16/eg26/dff",
  "dg145/7g22/7fdfefdfffeff7ffff6fffcf4g33/efeg18/77fffff5fffcg30/7ffffef7fef4fffffffffeg",
  "14/77ff77g22/76dffc7g14/7fffef7fffffffcfc5fff7df7ff77g21/c76ffffff"]

/-- Packed bitset 59 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask59 : Nat := sunMask% [
  "ffffdg59/5g14/dff7ffffff7g13/dfffdfdfffdg22/d5g16/dg16/dg17/dg57/dg31/ddg51/7dg20/df5g",
  "11/7f7fffffff5ffdg10/5f5fff7g27/dfffdfffffff5f5ffdffffff7f7g24/df5g15/d7dg16/7fffffffd",
  "g13/7ff5f7g24/5dg38/dffd7ffffffffdfdfdg20/5f7g14/7ffffddddfdfffdfddfff7dg28/7g152/dfdg",
  "39/dfdg49/dfffdffffffdffffffdg181/7g56/dg38/7g34/dfffdg150/7g14/7g26/7g20/7g11/7g11/7g",
  "61/dg19/dffddg69/dfdg28/ddfffffff7g32/dfffffffffdfff7g22/7g11/7fffffffddfdg19/7g21/dg3",
  "8/dg48/dg10/ddg196/dg19/7g12/dg10/7g21/df5dg32/55fffffddg134/dg11/dg326/dfddg13/dffddg",
  "17/dg20/dg11/dg28/dg342/7g23/7g23/7g13/7g19/777ff7g26/7f7fffffffddffdff7g25/ddffffffff",
  "dfdg37/dg15/dfdfffffffdfffdg21/dg155/dg14/7f7fffdffdg15/dg22/dfddg10/7fffffffff5f5g16/",
  "55g23/7g34/dffdfffff5g12/7g41/7f7g50/dg296/7fffdg52/7g20/7g13/dfddffffdg27/d77ffffff"]

/-- Packed bitset 60 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask60 : Nat := sunMask% [
  "ffff57g12/7fff77g40/5g17/7ffffff7g17/dfffffdg22/55g16/dg16/dg15/dfdg57/dg48/5fffffffff",
  "7g25/7dg34/7f7g21/5f5fff7g27/dfffdfffffff5f5dffffffff7fff7fdffffdg15/df5g34/77fffff7df",
  "fffffffd7fff7ff5f7g24/5dg14/d7fdg20/dffd7ffffffffdfdfdg20/dg16/7ffffddddfdfffd7ddf5f7g",
  "29/7g152/dfddg40/dg20/dg23/dffffdfffdffddffdffdg185/7ffdg53/dg38/7g34/dfffdg150/7f7g12",
  "/7ff7g56/7g10/77g60/ddg19/dffddg10/dfdg17/dg38/dfddg27/ddg11/77g19/dfdfffffdfffffffffd",
  "fff7g34/7fffffffdffdg15/dfff7g21/dg32/ddffffdg48/dg10/dg60/7g96/7fffff7g33/dffffffffdg",
  "10/7g11/ddg10/7g21/dfddg10/7g11/ddffffffff55fffffddg134/dg11/dg326/ddg15/dg19/dg22/dg1",
  "1/dg28/dg344/7g59/77g18/77fff7g36/ddffdg19/ddfdddfffdfffffffffdfdg37/dg15/dfdfffffffdf",
  "ffdg21/dffdfffdg44/dfdfdg17/dffdg10/ddg11/ddfffffdfd5fdf5g30/dg24/7f7g59/7fffffffff7f7",
  "g16/77g23/7g34/dffdfffdf5g33/dg10/dg62/dg170/dfffdg15/df5g54/77fffffdg98/7fdffdg29/dfd",
  "dffffdg27/d77ffffff"]

/-- Packed bitset 61 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask61 : Nat := sunMask% [
  "7fff557ff5ffffffff7ff7f7fffdffffffff7fff77g21/55g10/7f57ff75f7ffff7fffffffff555fff55ff",
  "ff755g12/7ff7ff7fff55fffffffff77fff555g10/77ffdfdf7ff5dfffffffffd7557ff7ff7fffffffff77",
  "g10/7f7g15/5fffdf7f7fd5d7fffd757g14/77fffffffffddfffdffddfff5f7fffffffff7fffffffffdfff",
  "dff77f7g11/7g21/ddff7f7f7f77ffff5fddffffffffdf5d5ff7ff7g25/dfffdffffdffff5dffffffff7ff",
  "ff7df7ffdffffff77fff7fffdf5ff5ff5g24/df5ff57ffff7dfddfff7fdffff7dfff7dg17/dfff7ffdf5dg",
  "11/dffd7g19/dffd7fffff7ffdf5fdg13/7f77fffddffdfddfddf57fff7ffffddddfdf5f57df7557g21/5f",
  "fdfff7ffffdfffffffffdfffdfffffff7ff77g15/7fffff7f7fff7f7g10/75fdffdffdf75g17/5ffffffff",
  "5fff5fffffdg15/777fff75dfffffdfdffdddg22/dg16/dfffffffdg12/dffffffffdg14/dffdfdfffddfd",
  "ffddfffffdg18/dfffdffdfffdfffff7fffff7g11/7g11/7ff7ff7fffff7ff7g11/7g23/7g17/7g43/7fff",
  "fffdg26/7g11/dfffdfffffffdffdfdfffffdg24/5ffd5f7f7fffffff5g24/dfffdf7ffffd5g11/7fffffd",
  "f7ff5g14/7fffff5ff5g11/7ffdfffdffffd7f5ff57ffff7g11/55f5g21/7f7ffdff7fffdfdffdfff7f77f",
  "7g11/7ff7g29/7g21/7f77f77f7ffffffff77g17/7g40/dddg19/dffddg10/dfdffdffdfffffffdfffdfff",
  "ffffffdfdg14/ddfdffffffffdfdfffdg17/dffffffddffddffdffff775ff57g13/ddfdf7fffd7f77ff77f",
  "dff77g24/dfffff5ff77fffffff5ffdfffdf7f7f7fffffdf777g12/7ff77ffffdg32/ddfdfddg12/dfdfdf",
  "dfffdg23/dfffffdfffffffffdfdfdfdg13/dg25/dfffdffffffff7g12/7ffff7g10/77ffffff7g15/7f7g",
  "33/7f7ffff7ffff7f7g15/777g14/dffdfffff5g10/77g10/5dff7f7g11/5g12/5ffffddffdfdfff7f77ff",
  "7fffffddd5g16/d7g14/7777ff7f77g57/ddffdg11/dg14/dg16/dfffdffffffffdffdg30/7ff7f77g14/7",
  "f7fffff7ffffff7f7ffffff777g15/777ffffffff7ff7ff77f7ffffff7f77fffff777fffffffff77g19/7f",
  "7777g158/ddg15/dg19/dffffdg10/dfdffffdfffffddffffdg28/dg34/5dffff7f7g11/7fffdd7fffdf7d",
  "fffffffffdfffff77g13/5fdffdfffffdffffffdg14/5fd5f5d7d7ff5g22/7ffdffddffdg145/7ff77g13/",
  "7ff777ff7ff7ffffff77ff7fff77fff77ff7g21/7f7g24/777ffffff77g13/777fff7f7ff7ffffffdffddg",
  "19/ddfdddfffdfffffffffdfdfffffffdfffffffdfddfffffffdffdfdffffddg13/dfdddg10/ddg17/dfff",
  "fffddffdfffffff5fd57g25/77ff7ffdf555ffff7ffffffff5f5ddffdffffffdfd5fd75ffffffffdd5fffd",
  "f5557dd55fffd755g30/7ff7g14/7ff7g56/7ff7ffffffff7ffffffff7g11/7g14/7fffff7ff7fffffffff",
  "dffdg21/7fdfff5f5ff77f7ffd7f5ff7df7g15/dfffffdfffff5f5ff7ffffff7g16/7ff7g29/dg145/ddg1",
  "9/7fffdfdf5ffffff7ffff7fff5f5f7g11/dg13/dfdfff7ff77fff7g12/77fffff5f7f7g12/77f7fffffff",
  "fddg44/7g11/75g10/75dg10/7g11/7g11/d5fff7g23/7d7fff77ffffff"]

/-- Packed bitset 62 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask62 : Nat := sunMask% [
  "ffff557g11/7ffff7g12/7fff7g23/5g12/5ffff7f7ffff7g16/7ffffffdg12/7fffffffff55g14/dfdg14",
  "/dfdffffdg10/dfdg57/ddfffffdfdg26/dg12/5g25/dg39/ddffff7f7fffffff7g13/5d5fffff7g25/dff",
  "fdffffdffff5dffffffff7ffff7dffffdffffff7ffffffffdf5g32/dff57ffff7fffffffffdffff7dg22/d",
  "ffffffdf5dg11/dffdg20/dffd7g10/dfdg13/7ff7fffddfffffdfdff5ffff7g13/d7dff5d7g21/7g162/d",
  "ddg39/dg20/dffffffffdg23/dffdffddfffffdg18/dg166/dg53/dfdfffffdg30/7g34/dfffdf7ffffd7g",
  "11/7g10/dg14/7g20/7ffdg11/5ff57ffff7g11/57fdg21/7f7ffdff7ffffffffdffffff7g13/7g71/7g60",
  "/ddg19/dffddg10/dfdg13/dfffdfffffffffdfdg26/dfdfffdg17/dffffffddffdfffdfffff7g19/dfdff",
  "fffdff77ff7ffdfff7g34/7fffffff7g10/7f7fffffdff77g12/7fff7ffffdg32/ddffffdg12/dg95/dg42",
  "/7g89/7g35/7g59/7g46/77g116/dg11/dg326/ddg15/dg19/dg15/dffffffdg11/dg28/dg35/dffffff7g",
  "11/7g22/dg25/dfffffdg28/7dfff7g29/dffdg163/7fff7g13/77ff7g36/7g24/77ffffffff7g13/77fff",
  "ffffff7ffffffdfffdg19/ddfdddfffdfffffffffdfdg37/dg15/dfdg10/ddg17/dffffffddffdg37/77ff",
  "7ffdfdfdg13/5ffddffdg11/dg18/d7d7ddd5fffff77g30/7g17/7g71/7g35/7g45/dfffdfdffffffffd7g",
  "23/dg23/7g16/7g32/dg145/ddg23/dfdfdffffff7ffffffffdf5g36/77g16/77fffff5g28/dg45/7g23/7",
  "7dg10/7g24/5fff7g23/7dffff77ffffff"]

/-- Packed bitset 63 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask63 : Nat := sunMask% [
  "7fff557ffdffffffff7ffff7fffdffffffff7g26/dg13/5g21/d55fffddfffffdg13/7fffff7fff5dg10/7",
  "fff5d5g11/7ffdfdg15/d7f5g50/dfffffd5d7fffdfdg26/dg12/5g11/7g19/7g37/7f7fffffffff7g11/d",
  "ffdg32/dg13/5fffffffff7fffffdf7ffdg17/dff5ff5g24/df5ff57ffff7fffffff7ffffff7g23/dfff7f",
  "fffddg11/dffd7g34/dfdg13/7ffffffdfffdfddfddf5ffff7g11/5fd7dff5d7g24/dg159/dddg39/dffff",
  "fffdg12/dffffffffdg24/dg34/dg162/dg38/dfffdg12/dfffffdg27/d5f7fffffffffdg24/dfffdfffff",
  "fdg23/7g14/7fffff7ff5g11/7ffdffffffffdff5ff5g17/5ff5g23/7ffdff7g15/7f7g11/7g57/7g13/7g",
  "60/ddg34/dfdg13/dfffdfffffffffdfdg32/dg17/dffffffddffdfffdffffffdffdg17/dg44/dfffffdg5",
  "6/dg32/ddg17/dfdfdfdg27/dfffffdg15/dg13/dg25/dfffdffffffff7g52/7g35/7g30/7g35/7g15/7g4",
  "1/7f7fff7g41/777fff7f7g58/dg15/dg35/dg11/dg53/7fffff7ffffff7f7fffffff77g17/7g11/7ff7ff",
  "7ffffff7f7fffffff77g32/7g161/ddg15/dg19/dffffdg10/dffffffdg40/dg35/dffffff7g17/7g16/df",
  "ffff77g24/dg27/d7dfffdg29/dffdg163/7g17/77ff7ffffffff7g52/77g22/77ffff7g299/7g17/7g71/",
  "7g35/7g18/dffdg21/7fdg14/dffdff7dg17/dfffffdg10/7ffffff7g49/dg145/ddg23/dfdffffffff7g1",
  "2/7g25/dg26/77g34/ddg44/7g24/ddg35/5fff7g23/7d7fff7fffffff"]

/-- Packed bitset 64 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask64 : Nat := sunMask% [
  "7fff5d7g20/dffffffff7g26/5g11/7fdffffff7g14/55dffffdfffffdg13/7ff7ff7fff5dg10/7fff755g",
  "11/7ffdfdg15/d7f5g16/7g29/5fffdfffffdg25/7fffffffffdffffdffdffff5f7fffffffff7g57/7f7ff",
  "f7fffffffddffffffffdffdg32/dg13/5g14/7fffffdg11/7fffffdff5ff5g26/5ff5fffff7fffffff7g39",
  "/dg15/d7g29/7ffdf7fdg13/7f7ffffdfffffddfdff5ffff7g11/5f57dffddg29/7ffffdg69/dfffffdffd",
  "g17/dg18/dg22/ddfffffffdffdddg39/dfffffffdg12/dffffffffdg14/dffdfdffffdffffddg31/dfffd",
  "fffff7fffff7g11/7g14/7ffffffff7g14/7g23/7g61/7ffffffdg26/7g11/dfffdg12/dfffffdg27/d5g1",
  "1/dg24/dfffdf7ffffd5g11/7g25/7fffff5ff5g11/7ffdfffdffffd7f5ff5g17/5dg25/7fffff7fffffdf",
  "ffffffff7g13/7ff7g29/7g21/7f77ffff7fffffffff7g59/ddg39/dg10/dg13/dg16/ddg10/dfffffdg24",
  "/ddffddfffffff777ff57g13/dffdffffffff7fff77g30/dg17/5ffdfffff7f7g24/7ff77ffffdg32/dffd",
  "fdg15/dfdg29/dfffffdfffffffffdfdfffdg13/dg29/dffffffff7g36/7g15/7f7g35/7g27/777g23/7g1",
  "0/7g42/7g16/7g46/777g63/ddg29/dg16/dg12/dg36/7f7g30/7f7ffffff77g16/7f7ffffffff7ff7ff7f",
  "f7ffffff7f7ffffff77g195/ddg15/dg24/dg10/dffffffdg40/dg35/dg23/dg17/dg31/dffffffdg20/df",
  "dfffdg25/dfffdffdg145/7ff77g13/7g17/77ff7ffff7fff7g25/7g50/77ffff7g299/7g17/7g71/7ffff",
  "ffff7g26/7g45/dffffffff77ffffdffdff7dg17/dg11/5ffff7ffffff7g49/dg145/ddg23/dfdffffffff",
  "7g38/dg50/7ff7ffffffffddg44/7g24/ddg22/7g12/dg27/7f7fff7fffffff"]

/-- Packed bitset 65 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask65 : Nat := sunMask% [
  "1513951d191dffffff5f19551531b5ffffff777f37ff5555fffffffd99fd1511ffff37771511555511f515",
  "99951f3d1f151155bdf99fffddddf515ff55f3951793fd3f111dbfbfff1f111ffd111fffffff1f191f1db1",
  "9g14/d191f3d595ffd11ffffffff9d9d9f1df15f5f1f9fffffff5f155f1d11ff3d191ffd999fff15ffffff",
  "ff1f13ff1f915f9d9f9f97fd7f1f1f7fffffffff197f1739ffffffff77bb7g14/73bff9f99ff1f1dff1719",
  "ff5719ff1799ff3f3f7f1f197fbf99ffff99fff7fdff5ffbg14/9f9ffff51ff5fd1ff5g12/153ffdffffff",
  "777ff7fdfffd7d5ff5f51ff53f3ff71d1ff5555ff5d51ff51f9ff51f1fff151ff5f51ffffdfffdf51fff55",
  "fff5171ffd3ffffd9fbffd55555ddd555dffffff5f5d5ff777fffffffff7777ffff5fdfffffff5d5fd5555",
  "fd7f555d55555d5555dd55dfdd5f555f55557d75555ffffffff5f5ff5dff5d5fd77d7ff5ffdddffd9f999f",
  "9f999g27/bbffff999fbf999fffbbff9f99ff9f9d9fffbbffdf99ffffffffdffddf9f999fbf999fff999ff",
  "f9dffdffb9f9fdbff9f999f9f9f9f1735151f3515g12/3737b5ffffff7ff777fffd95373d35f737f73737f",
  "75f755517f555573597ffb5959ffddf17351fffffffffbf9fffffff57f71fb73f3f1f351dffbf9f15115f3",
  "f3377ffffffff3b7715b1d5ffffff773377ff1575fffffff555f51f11f5ffffff15f15f5511d515f1f51f1",
  "55f159955fffffffdf9dfff15ffddfbdd1713fd1f39dddd9fddd5f555g12/dffdddg13/7f777fffffffdfd",
  "ddf5f5f5d5f5f5ddf5d5d5f555d5f5dff5f5d5dff55fdffd55f5f55ffdfdddf5f7ffd5ff75ffffffdff55d",
  "dfffddb513f59d1715ffffff9f1b95f733b7fffffff7333ff51335b51b15f513f595f3f5bd1f1595f3dfd5",
  "13959593d5ff571f9513f5b5f31ffddb9df737ffd5f315f73b3ddf131f9d9f9fffffff1f19f5ffffff1f39",
  "f5f739f5fffffff73bf7f719fd37fff5ff1df517f9f59f9dfd575df55719f5ffffffff1dffffffffb71fff",
  "ffb9fdff1dffdffbfd379bfdffffffbffffd55d555fdd555ffffffffddd5fff5d5ffffff77f777f5d5557f",
  "dd5df5d5f555d5f55dd55555f555ffffff57d5d5ffd55fd5d7f5fddddffddddff5ddff77f777f7d77f5fd5",
  "5ffddfdd151f351d1515ffffff1ffd151535b5ffffff773f37f51515351df7f73fff1717f55d755515355f",
  "55159595dfbd1f159f151715fffffffd9d9df515ff7ff73717173d1f3d9d9f9fdd155195g12/5f599555f1",
  "95ffffff7773b7f551b5fdddddf559f71551f75d55951551d5f5519515d3955f559f1f5195f7519ffdd99d",
  "f55dff5df3959753fd9fd99ddddfdd55575f7d5dffffffff7fdd5fd575dg14/5557f757d5ff77fff5557ff",
  "7f7fffdddddfffffff5fd5dfffffff55555ffddfdffffffff7d5ff55f75f5757ff5f555fdddfdfbfbbbf7f",
  "f77fffffff3f3b3g13/7f73fff7333f7f7f7ff733ff3733ff3f373f37b37f7733bf77b3bfbfffbg15/bbbf",
  "f777ff77f3ff37373f3f333fffffff9d9bfd9d99fdffffffdffdfd9db9fdffffffffbbffffffffbd99fdfd",
  "99fd9df9fd9dfffdffffffdd99ff9dd9fdffbfff9d9bfdbf99fffd9ffdff9dffddfbff9f9bfd9f99ffdfff",
  "fd1519159fd99dffffff9f1d1515b195ffffff7f33f7f5557ff559ffff11f59511f51f153f151375f51195",
  "1dffb51f1f1f153115351ffffd999ff595ff55f31fffffffff11fd9d9f9d3511553d1155ffffff3f195515",
  "3fd5ffffff77b377f555ff35f955f511ff1711f5fd1555151155f511dd1d91d51f155f151155ffffffff99",
  "fdf51dff75f35517f3fd1f115d9d9fdd3511351f193fffffff1f99b59531f7ffffff773f37fd1535351935",
  "ffbff7151ff51f157537337f7733b755d5f51f3fffffffff35113ffd99bdffbfff55f33597f33d1f19bdbf",
  "bfbf151ff53f3377ffffffff19551571d5ffffff773377f51155751955f591ff1511f73f37771591d55519",
  "d5d5ddf5fff5ffffffff35315ffdd9ddg12/bf9bfd1ff15d9dffddffffff1f5115ffffff5f5d5d157195ff",
  "ffff77f337f55515355f55f551f5ff7ff71d5555f773f75555959fd99d1ff51f9dfb9d37773ffdd99df555",
  "ff55f35f17537d1f511d9fdffd35f19d1df11dffffff1ff9fd37f3bfffffff77f33ff5f11df7fb3ff5f3ff",
  "1ff1fd1df51d15f55dddfd9d55f5ddfff51f9df99d35f15ffdf99df5f5ff55f31d17fbfd1fff9dbfffbf9f",
  "f99d9df99dffffff9ff99d9df99dfffffffffbbffdfdddbdfffffdf9fd9df9ff9dfd9dbdf9ddfdf99dfdf9",
  "9fffffff9df99dbffd9ffdf99dfdfdfffffbbf9fffbd9ff99f9fff9dfd99ff1d111fffffffff199ff733bf",
  "ffffff77333ff73fff75f91fff91ffdddfff1d1f5f1d315f5513df15919f3f151f55131f35111ffffffff5",
  "f5ffd5f31f57533fffffff9f9f9fffffffffbbffffffff3f3f3f3f33b7ffffffffbbbfff33373fbb37ff33",
  "f7ffffff7f7777bfbbff7ff3b73fbfb73f373fbf3337fff33fffbbbfff37fffffbbf7f7f7f3f333fbfbfbf",
  "95119f1d119fffffff1f199f1535dfffffff7733bff5119ff5199ffd99ff1711ff5d1f9f9d99df55119f15",
  "91df1f159f1f11bfbdb99fffbbbff5fdff55f7ff9f9bffffffff9d9f9f15ff171fff1fffffff9fff1715ff",
  "d7ffffff77ff37f5ff1775ff57f5fff715fff73fff3715ff57d5fff795ff9f1fff1fd5ffff35ff3fffffff",
  "f5ffff55ff1717ffff3fff3f9dff9f9dfbff1df1ffffffff5f1dff1531ffffffff7733fff591ff3539fff5",
  "13ff1f31ff1d1fff1511ff5711ffffffff7ff7ffffffff3511ffff99fff515ff55fbff1713ffff11ff9d9f",
  "fff5ff15g12/1f9f15g12/77bf37ffffff75bf15f59ff59d9ffd1d9f15fd9f555f9fd595df959f9f9fffff",
  "ff359f3ffffffffd9fff55ff151f9f3d1f9f1d9ddf9d"]

/-- Packed bitset 66 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask66 : Nat := sunMask% [
  "1511151d1115ffffff1f1915153195ffffff773f37ff5555fffffffd99fd1511ffff37371511555511f515",
  "91951f151f151115bdf99ffdddddf515ff55f3151713fd1f111dbfbfbf1d111ffd111fffffff1f191f1d31",
  "9g14/d111f3d191ffd11ffffffff9d9d9f1df15f5d1f9fffffff1f151f1d11ff3d111ffd999ffd15ffffff",
  "ff1f13ff1f111f9d9f9f17f97f1f1f7fffffffff197f1739ffffffff773b7g14/719ff9f99ff1f1d7f1719",
  "7f5719ff1799ff3f3f7f17197fbf99ffff99fff7fdff57fb7g13/9f9ffff51ff5fd1ff5g12/153ff5fffff",
  "f777ff7fdfffd755ff5f51ff5373ff71d1ff5555ff5551ff51f9ff51f1fff151ff5f51ffffdfffdf51fff5",
  "5fff5171ffd1ffffd9d9ffd55555d5d555dffffff5f5d5d7777ffffffff77777ffff5fdfffffff555fd555",
  "5fd5d555d55555d5555dd55d5dd5f555f55555d75555ffffffff5f5ff55f75d57577d5ff5ffdddfdd9f999",
  "f9f999g27/bbbfff999fbf999fff99ff9f99ff9f9d9fbfbbffdf99ffffffffdfdddf9f999fbf999fff999f",
  "ff9dffdffb9f9f9bbf9f999f9f9f9f1735151f3515g12/173595ffffff77f737f7f515373d15f735f53737",
  "f75f7555173555573595f7b5959fbd9f17351fffffffffbd9dffffff57f71f37373f1f351dffbf9f15115f",
  "3f3377ffffffff3b771531d5ffffff773377ff1155fffffff555f51f11f5ffffff15f15f5511d515f1d51f",
  "155f151155fffffffdf9ddff15ffddfbdd17137d1f115d9d9fddd5f555g12/dffdddg13/7f777fffffffdf",
  "dddf5f5f5d5f5f5ddf555d5f555d5f5dfd5f5d5dff55fdff555f5f55ffdfdddf5f5ffd5f755ffffffdff55",
  "dddffdd9513f59d1315ffffff9f1b15b733b7fffffff73337f51315b51b15f513f595f3f59d171595f35fd",
  "51395959395ff171f9513f5b5f31ffd9b9df737ffd5f315f7133d9f131f9d9f9fffffff1f19f5ffffff1f1",
  "9f5f739f5ffffff773bf7f719f537fff5f719f517f9f59f9dfd575df55719f5ffffffff1dffffffff371ff",
  "fff99fdf71dffdffbfd171bfdffffff9ffffd55d555fdd555ffffffffdd55fff5d5ffffff77f777f5d5557",
  "fdd55f5d5f555d5f55dd55555d555ffffff55d5d5ffd55f55d5f5fddddffdddddf5d5ff77f777f7d77d5fd",
  "55fdddfdd151f151d1515ffffff1ffd15153595ffffff773737f51515351df5f737f71515f55d555515155",
  "f551595159f951f151f151515fffffffd9d9df515ff77f73717173d1f151d9d9f9d155195g12/1f5995157",
  "195ffffff7773b7f55195fdddddf551f51551f51d55951551d5f5519515d1951f559f1f5195f5519ffdd99",
  "df555ff55f3951753bd9fd99ddddfdd55555f5d55ffffffff5f5d5f5575dg14/5555f755d5ff777ff5555f",
  "f7f777fdddddfffffff5fd5dfffffff55555ffddddffffffff555ff55f75f57577f5f555fdddfdfbfbbbf7",
  "f777fffffff3f3b3g13/7733fff7333f777f7ff733ff3733ff3f373f37337f7733bf37b3bfbfbfbg15/bbb",
  "ff777ff77f3ff37333f3f333fffffff9d99fd9d99fdffffffdfddfd9db9fdffffffffbbffffffffbd99fdf",
  "d99fd9df9fd9dfdfdffffffdd99fd9d99fdbfbfff9d99fdbd99fffd9ffdfd9dffddfbfd9f9bfd9f99ffddd",
  "ffd1511159d999dffffff1f1915153195ffffff7733f7f5555ff519ffff11f51511f51d151f151155f5119",
  "515ff951f1f1f151115351ffffd999df515ff55f31fffffffff11fd9d9f9d1511551d1155ffffff1f19551",
  "53fd5ffffff773377f555ff35f955f511ff1511f5fd1555151155f511d51591d51f155f151155fffffffd9",
  "9ddf515ff55f35517f37d1f115d9d9fdd1511351d113fffffff1f19351531b5ffffff773f37f5113535193",
  "5f73ff7151ff51d15353733777733b755d5f51f1fffffffff35113ffd99bdffbfff55f33517f33d1f113db",
  "fbfbf151ff53f3377ffffffff19551531d5ffffff773377f51155351955f511ff1511f53f3777151155551",
  "1d555d5d5fff5ffffffff35115ffd99ddg12/9f9bfd1ff15d9dffddffffff1d5115ffffff5f5d55157195f",
  "fffff777337f55115355f15f551f5f77ff71d5515f773775551959dd99d1ff51f9dd99d37733ffdd99df55",
  "5ff55f31f17533d1f511d9ddffd15f11d1df11dffffff1ff9fd37f3bfffffff77f33ff5f11df7fb3ff5f1f",
  "d15f1fd1df51d15f15dddf99d55f5ddfff51f9df99d35f11ffdf99df5f5ff55f31d17f3fd1fff1dbfffbf9",
  "df99d9df99dffffff9ff99d9df99dfffffffffbbffdfdddbdfffdfdf9fd9df9fd9dfd9d9df9ddddf99dfdf",
  "99dffffff9df99dbdf99ffdf99dfdfdfffffbbf9ffbbd9ff99f9dff9dfd99ff1d111fffffffff191ff733b",
  "fffffff77333ff73fff35f91fff11ffddddff1d1f1f15115f55119f15919f1f151f15111f35111ffffffff",
  "5f5ff55f31f17133fffffff9d9f9fffffffbfbbbfffffff3f3b373f33b7ffffffffbbbfff33373f3b37ff3",
  "3f7ffffff7f7777bfbbff7ff3b73fbfb73f373f3f3337fff33fffbbbfff37fffffbbf7f777f3f333fbfbfb",
  "f15119f1d119fffffff1f199f15319fffffff7733bff5119ff5199ffd99ff1511ff1d1f9f9d99df55119f1",
  "5919f1f159f15119fbd999fffbbbff5f5ff55f3ff9f9bbfffffff9d9f9f15ff171dff17ffffff1fff1715f",
  "f97ffffff77ff37f5ff1735ff17f5fff715fff73fff3715ff5755fff715ff971fff1f15fff735ff1ffdfff",
  "ff5ffff55ff1717ffff3fff3f9dff9f9df9ff1df1ffffffff1f19ff1531ffffffff7733fff511ff3519fff",
  "511ff1f11ff1d1fff1511ff5511ffffffff3ff7ffffffff3511fffd99fff515ff55f3ff1713ffff11ff9d9",
  "ffff5ff15g12/1f9f15g12/77bf37ffffff359f15f59ff59d9ffd1d9f15f59f555f9f95159f959f9f9ffff",
  "fff359f1ffffffffd9fff55ff15179f3d1f9f1d9d9f9d"]

/-- Packed bitset 67 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask67 : Nat := sunMask% [
  "75f7d5ffffdfffffff7ffff7fdf7f5ffffff77fffffff75ffffffffdg16/75f775g12/7fff7f75f755fdff",
  "dfffffdg12/57ff7fd7ff75dffffff5f77ffff575g13/ddf7g15/d5f5f7f5ffffd57g14/7ff77g13/7f777",
  "f5df7ff7d5f5ffddfdg13/5f57ff7ff75fddffdfdfffffff5f7fffffffff5g16/7ff7g14/77g15/dfdffff",
  "fffffd7dfff7fff7f5fff7fffdg183/55775ddff75fffffff5ffffffff7g17/7fdfffffffff7fffdg10/dd",
  "ffddffffff75ffddffffffddfffd7f775g14/dffdddffffdfff7ffddg149/7f7555f775g15/77f5ffffff7",
  "fff7fffffd57f7ff5g12/dfffff57f757fffffffff7d5ffffff57f75g11/dffffffff7f75fffffff7f77fd",
  "g151/7f755g12/dg18/7ff7g12/df7f7f7fdfffdffffffddffddg18/dfff75f7fffffdfffdfffffff5ff7g",
  "11/7fdfffdff557fddf57dfffffffdf5ff7ff77f7fffffff77ffffdf7fdff5ff7g14/dfffddf7dfffffffd",
  "fdfd5ffffffd5f7f5fffffffdffdffffffff5f7d5fffffdff57dfdfffdfffffffff7g11/7g35/7g35/7g11",
  "/7g39/d5d755fff75fffffffffdff7g13/7ffffffd7f5ffdffdf5d7f7fddffdfffffffff755g19/7f7f7g1",
  "9/7ff7ff7d77fffd75ffdfffdg25/dfffdg13/dfffdg25/dg23/dg11/dfffdg23/dfffffd5557dg13/5f5f",
  "f7ddffd7ffffff777ffffddffdffdffdf77ff7ffffffffdfffd5dfd5ffffff55d7d57ff7fffff7dff75fff",
  "ffdfddfffffffdf7g10/dfddfdffdd5fd7ff7f5fffffffff7fdfffddffdg14/df7ff7f7ffff77ffffdg10/",
  "ddffdfffffff5fd7dfffffff55f7dffddg16/5f7df5f57ff7f5fdfddffdfffffff7fff7fffffffff7g15/7",
  "f7fffff7f7f7f7ffff77g27/77g35/7ffff77ff7f7f7f7g12/dg47/dfffffffdfffdg19/dfffdfffffffdf",
  "ffdg11/dg50/7ff7fff7f7ffffff7f7ffffff77fffffffff77g14/77f777g12/7f7f7f7ff77f777g16/7f7",
  "7fffffffff77fffffffff577557f575g13/dd7fd5ffffff77ff7fffffff7ffff5f557g10/dfff55d7f5fff",
  "fff7ddff57f7f7g18/dg20/575dddffddffffff7f5fffffffff7fdff7fd77f7g13/d57757f5ffdfffff7fd",
  "dffdffdfff77f77fffffff75d7fdg12/77777ffdfffdfffffff5f775f7f7fd7f7ffdffffff55dfff7f777f",
  "ffffffff5fffdf77g15/dffff7f7ffff5d7ffffdfffffffff55f7dfffffffdddg15/7f777ffdffdg15/dff",
  "f7ff75ffdffdfffffff7f777fffffff7f7fffff77f7ffffff77ff7fff77777f7ff7f777f7g13/7f7f7g24/",
  "77ff7g14/7f77f77777f7ff77g12/dg12/5ffffffff7ffffffff7g10/dfffffffff7g14/5ff7fdffffff5f",
  "f7fdfff7ffdffffd7ff7fffffffdg12/dffffd7g11/dfffffdg11/dfffffddfffdg13/dfffdfffffffdg17",
  "/dfffdfffffffdg10/ddfffdfffffffdfffdg12/dffffdffffffdffffdg162/7f7fffff77g16/77ff7ffff",
  "fff77g26/7fffff7f7ffffff7g26/7f7fff7f77ffffffffd557dg20/d77dffffffff7fffffdd7dfff5g15/",
  "dfffffdddfdfffffffd5f7ffff77fffff7fffdffdg19/dfdg10/dffdg307/dfdg15/7fff7fffffff7fffff",
  "ffdff7fddffddfdg16/5dff5g12/7fdf7g14/7ff775fdf7d7fdf5dffffff"]

/-- Packed bitset 68 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask68 : Nat := sunMask% [
  "7g17/7g17/77ffffffff7g25/7g27/7g25/7fffff7fff7g51/7f7fffffffff77g17/7g23/7ffff7f7g47/7",
  "g26/7ff7g14/7g34/7g203/dfff5fffffff7g38/7g39/dfffdff775g14/dffddfffffffff7fffdg152/555",
  "f775g25/7fffffffffd5fffffdg12/dffffffff7g11/7f7fffffff7f75g20/7f75fffffffff77g156/77g4",
  "7/df7f7f7fdg15/dg22/77f7fffffffffdfffffff5ff7g13/dfffdg458/dg17/dfffdg49/dg11/dfffdg54",
  "/ddffdg14/dfffdfffffdg23/dg22/dg12/dfffffffdg14/dfffffdddfffff7g11/7fffffddffdg14/df7g",
  "38/7ff7g11/7fffddg16/df7df7fffff7f5fdfddffdg11/7fffffffff7g15/7f7fffffff7ffffffff77g27",
  "/7g36/7ffff77ff7f7f7g62/dg11/dg35/dg11/dg50/7g15/7f7fffffff7fffffffff77g14/7ff7f7g12/7",
  "f7ffffff77f777g16/7ff7g23/dfffffdg13/ddffdg26/dg82/ddffdg26/dg17/dfffdg13/dfffdg55/dff",
  "fdg11/dfffffffdffffff7g11/7g22/dg11/5dg47/7ffffdg52/7f7g16/7ff7fff777ffffffff777g17/7g",
  "26/77ff7g14/7f77f77f77f7fff7g12/dg30/7g10/dfffffffff7g14/7ff7g17/7fffffffd7g10/dg18/7g",
  "11/dg23/ddg17/dg11/dg21/dg31/dfffdg24/dffffdg188/77g38/7fffff7f7ffffff7g26/7fffff7f77f",
  "ffffffffdg41/dffffffdg15/dfffffffdg10/7ffffff7g46/dg332/7g18/7fffffddg18/7g16/7fff7g14",
  "/7ff7g19/"]

/-- Packed bitset 69 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask69 : Nat := sunMask% [
  "7g17/7g27/7g49/7fff7g25/7fffff7fff7g51/7f7f7f7g39/7f7f7f7fffffffff7g25/7g21/7g26/7ff7g",
  "53/7g193/577f5ddff75fffffff5g69/ddffffffdffffdg22/dg10/7ffdg150/7ffd7ff77dg25/7fffffff",
  "ffd5g18/dg20/7d5ffffff5ff7g21/7f7ffffffff7f77g156/77g31/7ff7g12/dfffffffdfffdg34/7ffff",
  "ffffdg11/5ff7g11/7fffffdffddffdg12/dfdg26/dffdg17/dg17/dfdfffffffddfffdg10/dg21/dfffdf",
  "ffdg336/dg65/dg23/dfffffd55g16/5ffff7g12/77fffffffffdfffffdg31/5f7f5fffffffff7g13/dfff",
  "ffffff7g13/dffffff5fffff7g11/7fdg24/7g40/dfdg15/dg16/5f7df7fffff7fdfffddffdfffffff7g13",
  "/7g15/7fffffff7g76/7ffff77g69/dfffffffdfffdg23/dfffffffdg15/dg66/7fffffffff7g43/7f7f7f",
  "7ff77f7g18/7ff7g20/dffdg63/dg16/ddg102/77dg13/dfffdg19/5f7fdg15/77g14/7f77ff7f7ff7ffff",
  "dffffffd5dfffff7g11/5g64/ddg22/dg40/7f777fffffff7f7g15/77ff7fffffffff7g51/7fff7g14/7f7",
  "7fffffff7g47/7g50/7fffff7ffffffff7ff7g26/7g17/dg11/dg66/dg52/dg193/77g44/7f7ffffff7g26",
  "/7fffff7f77fffffffff77g42/7g20/dg26/7fffff7g350/dfdg15/7fff7g24/ddfdg17/dff5g12/7fdf7g",
  "17/7fffffffffdfffffffff"]

/-- Packed bitset 70 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask70 : Nat := sunMask% [
  "7ff7d5g12/7ffff7g12/77g61/755ffffdfffffdg12/57ff7ff7ff75dg14/5f5g14/dg17/d7f5fff5ffffd",
  "5g40/dfffffd5f5ffddfdg25/ddffffdfffffff5f7fffffffff7g16/7ff7g14/7g29/7ffff7fffffffff7g",
  "193/dff77g34/7fdfffffffff7g27/7g11/dfffdff777g14/dfffdfffffdfff7g155/7d55f77dg15/7ff7g",
  "20/7ff5g12/dg20/7f7fffffff7f7dg20/7f7dfffffffff77g155/777g47/df7f7f7fdg38/75f7ffffffff",
  "fdfffffff5ff7g13/dfffdffffffdffdg20/7fffffff7fffffdffffff5ff7g14/dg20/7g11/5fffffffdg1",
  "1/5fff5fffffdff7g17/7g11/7g71/7g11/7g39/dfffddffffdg36/dffdffdfddffffdfffdg62/dfffffff",
  "dffdfffdg29/dg138/ddg17/dfffdfffffdg59/dfffffffdg17/dfffdffffffff7g36/7ffff7ffff7g31/7",
  "fffffffff7f7g23/7ffff7g35/7g15/7f7g16/77g64/7ffff77ffff7f7g62/dg11/dg35/dg11/dg53/7fff",
  "ff7ffffff7f7ffffff77fffffffff77g32/7f7ffffff77f777g16/7f77fffffffff77g177/dg17/dfffdg1",
  "3/dfffdg43/dfffdfffffffdfffdfffffdfffffdfffffffdffffff7g11/7fffff7g16/dffffff7ffff5dg4",
  "7/7ffffdg18/dg10/dg10/7f777fffffffff7fffff7fffffffff77ff7fffffffff7ffff777g45/7ff7g16/",
  "7ff77777f7ff77g12/dg12/7g17/7g10/dfffffffff7g35/7fffffffd7g10/dg17/d7g317/7g71/7ffffff",
  "ff7g26/7ffffffff7fffffffffdffdg21/7fdg14/dffdfffdg34/7ffffff7g13/dg35/dg329/7g18/7ffff",
  "fddg22/7g12/7fff7g17/7fffffff7fff7fffffff"]

/-- Packed bitset 71 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask71 : Nat := sunMask% [
  "7ffff7g17/7g76/77g23/77ff7ff7ff7ffffffffdg23/ddg18/5f5g47/7fddffffffdf5ffddfdg25/ddffd",
  "fdfffffffff7g26/7ff7g44/7ffffffff7fdfff7g187/77ff7ffff77fffffff7g26/7g39/7g16/7ff77g28",
  "/7g153/7ffd5ff77dg35/dg19/dg20/7f7ffffffd7f7g21/7f7dfffffff7f77g156/55g31/7ff7g12/dfff",
  "ffffdg38/75fffffffdg11/5ff7g17/dffffffdff57dfffffffdg18/7fffffff7ffff5ff7g14/dg27/d5f7",
  "f5fffffffdffdg21/57ffdfffdg432/d55g16/7ffff7ddg21/dfffffdg31/7f7f7fffffffff7fff7ffffff",
  "fffdfffffffff7g13/dfdffffdg17/7fdfffddffdg16/7g58/dg18/7df7ff7ff7fdfffddffdg21/7g15/7g",
  "13/7g70/7ffff77g69/dg11/dg31/dg15/dg66/7ffffffff77g43/7f7ffffff77f77g17/7f77fffffffff7",
  "7fffffffff5ff57ff575g37/7ffff7g35/77f7g41/57ffddffdg21/dffffdg21/dffdffdfffffffdfffdff",
  "dg68/dffffff55ffffff7f7fffffffff5fffdg77/7fff7ffdffdg19/7ffffffdffdfffffffff777fffffff",
  "7f7g15/77ff7fffffffff7g51/77ff7g16/7ff77777f7ff7g26/dg17/7g10/dg39/7fffff7ffdffffd7g10",
  "/dg18/7g317/7g71/7ffffffff7g26/7ffffffff7fffffffff5ffdg23/dg15/d7dg19/dg18/7f7fffff7ff",
  "fff7ffffffdg32/dffdg307/dg21/7fffffff7g16/ddg22/7g12/7fff7g17/77g11/dffffff"]

/-- Packed bitset 72 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask72 : Nat := sunMask% [
  "7ffff7ffff7fffffff7ffff7g21/777g37/7ffff7fff7f77ff77g13/7fffffffff77ff7ff7ff77fffffff7",
  "f5g15/7f7g23/5f5f7f7fdg15/dg23/7f5f7dffffffdf5ffddfffff7g15/7ffffffdffdfdfffffffff7g13",
  "/d7g11/7ff7g25/dg18/7ffffffff7fdfff7g187/577f5ddff75fffffffdf7ffff7f7g32/dffffdfffffdg",
  "16/ddff7fffdffffd77f77ffffffff7ffffffffdfffffff7ff7ffdffffdg145/77fd75f77dg14/7f7fffff",
  "fff7fffffffffd7g18/dffffdg16/d5ffffdf5777g21/7f7dfffffff5f77g156/55g17/dg13/7ff7g11/dd",
  "fffffffdfffdfffffdg13/5ffd5g10/7ffffffffdfffff7fffff7ff77fffffffff77dffffddf55ff5dd5fd",
  "fffffffdfdffff7f7g17/7fdg20/dffdg14/d7dfff77dff577f5fffffffdfffdf7g16/df57ffdfffdfffff",
  "ffffdfffffffff5g18/7ffffffdg15/dg55/dfffffffff7g305/55g16/7ffff7ddg19/7f5fffffdg12/dff",
  "ffdg13/5f7f57ffffffff7f5f7fffffffffdf7fffffff7fff7f7fffffffdffffff55ff5f7dg10/7fdfffdd",
  "ffdg15/d7ffffffdg33/dfdg14/dg11/7fffff5f75f7ff7ff5fd77fddffdfffffff7g29/7fffffff7fffff",
  "7g34/7g29/77ffff7ffff777g16/dfffdg47/dfffffffdfffdfffffdg17/dfffffffdg15/dg29/d777f77g",
  "21/7ffffffff7ffffffff77g42/77f7f7f7f777g22/77g20/5ff5g19/77g10/77ff7fffffff7fffdg32/df",
  "fff7g30/5ff5fffffffdfffffddffdfffdffdg12/dfdffdf5f7g17/77dfffffdffffffddfffdffdffdg13/",
  "5d7fdff7g11/d77ffddffdfffffff7f777f7f7ff7f5fffffffff55dfff7f777fffffffff5fff55g20/dfff",
  "ffdfffffffdg24/5dg15/7ff77ffdg22/5ff77fddffdfffffff5f575fffffff7f5fff7ff7ffffffff77ff7",
  "fff57ffff7fdg15/dg17/dfdfffffffdfffdf77ff7ffffffff5dffffdf75fffffff5fd7ffdg196/dg53/dg",
  "11/dg29/dg162/7fffff7ff7g20/7ffff7g35/77f7fffff7777g14/7fffffffff7f7f7f7f777ffffffff77",
  "fff7f57ffffffff7f7ffffff7dg15/d7dg19/dg23/7ff7df5f77fffdffdffffffff5fffffdg16/ddffdg30",
  "7/5fdg15/7fff7fffffff7g11/dfffffdfdg17/dg15/7fdg19/5fffffffdfdfffffffff"]

/-- Packed bitset 73 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask73 : Nat := sunMask% [
  "7fffffffff7fffffff7g27/7g43/7fff7g31/7g17/7f7g15/7f7g23/7f7f7g43/7f7f7fffffffff7g25/7g",
  "21/7g26/7ff7g53/7g193/577f5ddff75fffffffdf7g44/dg22/ddffffffdffffd7ff77g28/7ffdffffdg1",
  "45/7ffd7ff77dg35/d7g18/dg22/7ffffff5ff7g23/7ffffffff7f77g156/77g17/dg13/7ff7g11/ddffff",
  "fffdfffdg19/5ffd5g10/7ffffffffdg11/7ff77g16/dg163/5g25/dg71/dfffffffff7g305/55g16/7fff",
  "f7g23/dfffffdg31/5f7f57ffffffff7g23/7fffff7fffffffdffffff5fffff7g13/dg24/7ffffffdg33/d",
  "fdg32/5f7df7ff7ff7fdfffddffdfffffff7g37/7fffff7g70/7ffff7g18/dfffdg47/dfffffffdfffdg23",
  "/dfffffffdg92/7g43/7f7f7f7ff77g23/7g20/5ff5g32/7ff7fffffff7fffdg32/dg38/5g37/dffffdg21",
  "/77dg13/dfffdg19/5fffdg15/77g14/7f77ff7f7ff7g11/55dg17/5g25/dfffffdg33/dg15/7fff7ffdg2",
  "2/7g17/5f575fffffff7f5g19/7fffffffff7g35/dfdg11/df7fff7fffffffffdffffdf75fffffff7g542/",
  "77g29/7fff77fffffffff77fffffdg35/d7g20/dg26/7fffff7g350/7fdg19/7g45/dg15/7g21/7fffffff",
  "ffdfffffffff"]

/-- Packed bitset 74 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask74 : Nat := sunMask% [
  "g10/7g35/7g38/7ffffffff7g203/7g26/7ff7g53/7g194/77f7ffff77fffffffff7g84/7fffffffff7g19",
  "/7g153/7ffd7fff7dg36/7g41/7g44/77g156/55g17/dg13/7ff7g12/dg31/5ffd5g19/dg25/7fdg187/7f",
  "fffffdg71/dg316/5g43/7f5fffffdg31/5f7f5g11/dg13/7g11/7fffffffffdfffffff5ff5ffdg12/dg23",
  "/d7ffffffdg35/dg26/7g18/d7g52/7fffff7g34/7g59/dfffdg47/dg11/dg23/dfffffffdg47/7fff7g86",
  "/7g52/5ffdg32/7ff7g11/dg32/dg38/dg24/dg17/dg23/dg37/5fffdff7g12/77g20/7f7g15/ddg17/dg2",
  "5/dfffffdg52/77g28/7g16/575fffffffff5g29/7g37/dg17/7ffffffff7dfffffffdfffffffffd7g493/",
  "7g35/7g10/7g29/7fff77g10/7fffffdg11/7g23/d7dg46/7g12/dg365/7g93/dfffffffff"]

/-- Packed bitset 75 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask75 : Nat := sunMask% [
  "7ffff7ffff7g12/7g21/77g47/7f7fff77g23/7fff7ff7ff7ffffffff7f7g17/7g23/5f5f7fffdg15/dg23",
  "/7f5f7dffffffdf5g25/7ffffffdffdfdfffffffff7g13/dg12/7ff7g44/7ffffffff7fdg191/77ff7ffff",
  "77g16/7g74/77f77g28/7g153/7ffd7ff77dg16/7g18/dg19/dg22/7ffffff57f7g21/7f7dfffffff7f77g",
  "156/55g17/dg13/7ff7g11/ddfffffffdg23/7fff7g19/dg11/7ff77fffffffff7fdffffffff5ffdff5fdf",
  "ffffffdg26/7fdg20/dg28/5f7f5fffffffdg24/57ffdfffdg433/55g16/7ffff7g23/dfffffdg31/7f7f7",
  "fffffffff7fff7fffffffffdfffffffff7g13/dffffffdg19/dfffdfffdg16/7ffffffdg50/dg19/7ff7ff",
  "7ff7fdfffddffdg37/7g13/7g70/7ffff77g69/dg11/dg31/dg15/dg29/d7f7f77g21/7ffffffff7ffffff",
  "ff77g43/7f7ffffff77g23/7g20/5ff5g31/77g10/7g41/7g47/ddffdg19/dfdffdfff7g19/dfffffdffff",
  "fffdfffdffdg16/7f7g16/d77g14/7f777f7f7ff7f5fffffffff5ddfffff7f7fffffffff5fff5g21/dffff",
  "fdg49/7fff7g25/7ffffffdffdfffffffff777fffffff7f7fff7ff7ffffffff77ff7ffff7ffff7g51/77ff",
  "7g16/77fffffff7ff7g458/7fffff7ff7g25/7g35/77ffffffff777g24/7f7f7fff77fffffffff77g24/7d",
  "g15/d7dg19/dg26/7dfdffffffdffdffffffffdfffffdg17/dffdg307/dg17/7fff7fffffff7g19/dg33/7",
  "fdg19/7fffffffffdfffffffff"]

/-- Packed bitset 76 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask76 : Nat := sunMask% [
  "7ffff7g17/7g21/77g78/7fff7fffff7ffffffff7f7g15/7f7g23/5f7f7fffdg15/dg23/7f5f7fffffffff",
  "7g25/7g11/dg36/7ff7g53/7fdg192/7ff7ffff7g10/7g81/77f7g26/7ff7g153/77fdffff7g36/dg19/dg",
  "22/7ffffff5f7g22/7f7dfffffff7f77g156/55g17/dg13/7ff7g11/ddfffffffdg23/5fff5g19/dg25/7f",
  "dffffffff7fffff7g36/7g46/77ffff7g35/77g16/dfffffffff5g25/dg81/7g305/55g16/7ffff7g61/5f",
  "7f5g11/df7g19/7g13/dg12/7g13/dg24/7ffffffdg35/dg14/dg19/7ffffffff7fdg15/7g43/7g34/7g35",
  "/7ffff7g70/dg11/dg23/dg54/77ff77g39/77g43/7f7f7fff7f7g23/7g181/dfdffdg23/dg13/dffffffd",
  "g16/5f7fdff7g12/7fffdg17/7f7ff7f5fffffffff5ddg17/dg25/dfffffdg32/dg16/7ff77g25/7ff7g14",
  "/5f57ffffffff7f5g29/7g37/dfffffffdfffff7fff7g16/75fffffffffd7g199/dg258/7g29/7ffff7g35",
  "/77fffffff7f7g25/7f7f7f7f77fffffffff77fff7f77ffffffff7f7g23/d7dg19/dg23/7ff7df5f7ffffd",
  "ffdffffffffdfffffdg350/7g83/5fffffffffdfffffffff"]

/-- Packed bitset 77 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask77 : Nat := sunMask% [
  "7ff7d57fddg10/dd57fffdfdffffff7ffff7g14/ddfffff5g16/dffdfffffffffddffff555fffddffffddg",
  "10/7f57fd7ff7fd55dfffffffff55fff555fffffffff5d5ffdfdg15/d5f5ffdfd5fff5dfffffffffddg24/",
  "55ffdf5fffd5f5ffdddg17/7fffffffffddfdfdffdff5f5f7fffffffff5g16/7ff7g14/7g22/7f7ffff7ff",
  "ff7fff7fffff7ffffdg32/dffffff5fff5ff5g16/d7ffdfffffff77ff7fffffdfd5ff5f77g10/ddg11/5ff",
  "5fffff7ffdffff5fffffd7ffffdg17/75ffdfffffdfffffff7f77ffff77g11/7fff7g10/7ff7ffff7g11/7",
  "fff777g16/7ffff7g17/7777g23/7ffff7ffffffffdg65/dg11/dg11/dfffffffffdfffffdfffffdg11/dg",
  "11/dfdfffdfdff5d55f75dg15/7ff5g11/7fffdfff7fdf5f777f77777f7dg20/7f7dffddff7f7dg20/7f7d",
  "fffffff7f75ffffffdff5ff5g17/7ffffdddg10/7ffff57dfffffff7f5fdfff5g18/ddf7f7fffffd5ff7ff",
  "7ffffffffdfddg23/ddfffffdf7f755g12/dfffdg14/7ff7ffffffffdffddfff7f7f5f7f7ddg14/dg17/d5",
  "f7f77ffffffdfffffff7ff7g13/dfffddfff7fddff7ffffffffdffff7fffff7fffffff7fffffd57fff75ff",
  "5fffffff7f7f7fddg11/5ff5g15/7f5fff7fffddg16/77ffdff57ffdddfffffffff7f7g11/7ff7g29/7g24",
  "/7f7ff7ffffffff7g59/dddg10/ddg20/dddddffddfdffdffdfdfdfdg26/dddffdfffffdddffffddg16/df",
  "ffffdddffdfffdfffffddffdffffffffdffdffdffdfdg60/dffdfffffffdfffffffffdg19/dfffdffdffff",
  "dg21/df7ddfdfdg13/dfdfdfdfdfdf7fff777f5f7fdg15/5fff7f7fff5fffff5fff7f7fffffdfdffffffff",
  "f7f5g13/dfffddfffff7fddffffffff7fdddffdfddg16/7fff5fddff7fffff5f7g33/5f5dfffdfdg16/7df",
  "77d7ff7fdfdfdddfdfffffff7ff7g10/7g15/7f7g11/7fffff7fffff77g14/7f7g40/7ffff7777ff7f77g2",
  "9/dg27/dddfdffddfffffdfdg14/dg16/dfffdffddffffdffdg34/77g17/7fffff7ffffff7f7ff7fff77ff",
  "fffffff77ffff77f7g14/7ff7ffffff7f7ffffff777g19/7f77fffffffff77ffffffff7df5577f555fffff",
  "ffff5d57g25/5fd57ff77ff7ff5f7g16/dffffff75f757ff5f5d7g30/7f555fddffdg10/dg11/dfffdg17/",
  "dfdfffdfdfffffffffdg41/dfdfffdfdg32/ddfffdg15/ddfddfffdg13/ddffdffffffffddg20/dfdffdg1",
  "9/dfddffddddg15/dffdfffdfdddffdfffffff7f777fffffffff7f7fff7fffffffff77ff7fffffffff7f7f",
  "f777g22/7fffffffff7ff77ffffffff7f77g16/7ff77777f7ff7ffffffff75f7dd5ff75fffffff5g17/77f",
  "f7ffdf7ffffff7ffff7g20/dffffdf7f7ffffff5ffdfffd75fffffffffdfffffff7f7fd77fffd7g317/7g3",
  "4/7fff7f7g23/7fffff77ff7fffff7f7g24/7ffffffff7fffffffff5ffdfff7g17/7fdg14/ddfdffffffff",
  "fdg11/dg11/5fdff7ffffff5fdg47/dg145/ddg16/5fddffddfdffffffff77g13/dffff77ffffffffdddff",
  "fffffffdg11/7g11/77fffffffdg14/7f57ffff55fffddg21/dfffdg17/7g11/55fffff7fffffddg11/dff",
  "fd7fffff7g12/7fff7g17/55ffff7d7fff5ddfffdd"]

/-- Packed bitset 78 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask78 : Nat := sunMask% [
  "7ff7d57g15/77g12/7g62/755ffffdfffffdg13/7ff7ff7fff5dfffffffff77fff575g11/7ffdg17/d7f5f",
  "ffffffff5g36/7fffdf7fffd5f5ffddg18/7fffffffffdffffdfffffff5f7fffffffff7g16/7ff7g14/7g2",
  "2/7f7ffff7g14/7g48/5ff5g17/7ffdg17/dff5ff5ff7g23/5ffdfffff7ffdg11/7g23/dffffffffdg16/7",
  "g34/7g11/7g22/7ffff7g18/777g28/7g155/7d55f77dg15/7g22/7fff5f777f7ffffffdg22/7dffffff7f",
  "7dg33/77g153/7f7g33/7g11/dfffdfffffffdg39/5g11/dg28/dffffffddg22/7fffffff7fffffd7ffff7",
  "5ff5g13/ddg11/5ff5g17/5fffffffdg17/77ffdff7g17/7g11/7g57/7g13/7g59/dfdg36/dffdffdffdff",
  "ffdfffdg26/dg17/dg17/dfffffdfdffdfffdffffffdg22/dg60/dg10/dg66/ddfffdg13/dfffdfdfffdg1",
  "3/dg45/dg25/dg49/7fff7fffff7g41/7f7g29/7g23/7g10/7g15/7f7g11/7fffff7g21/7g47/77ffff7f7",
  "7g57/dg15/dg31/dfffdg11/dg53/7fffff7ffffff7f7ffffff77fffffffff77g32/7f7ffffff77g33/77g",
  "177/dg35/dg41/dfffffdg34/ddg22/ddg17/dg34/dg30/dg28/ddffdg145/7ff7fdg12/7g17/7fff7g16/",
  "7g20/dffffdg17/d7g28/d7g317/7g64/7fffff77ffffffff7f7g24/7ffffffff7fffffffff5ffdg21/7fd",
  "g14/dffdg38/7ffffff7g49/dg145/ddg34/77g19/7g20/dg23/77g22/7ff7fffffffffdg44/7g18/7ffff",
  "fddg11/dffff7fffff7g12/7fff7g23/7d7fff7fffffff"]

/-- Packed bitset 79 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask79 : Nat := sunMask% [
  "7ffff7g16/77g12/7g63/77g23/77ff7ff7ff7g12/dg15/7ffffdg18/5f5fffffdfff5g10/ddg25/5ffdff",
  "ffff5f5ffddg28/dffdfdg36/7ff7g14/7g29/7ffffffff7fffff7g44/dfff7ff5g16/d7ffdffffffff7ff",
  "ffffffdff5ff5g13/ddg20/7ffdffffdfffffd7ffffdg18/7ffffffffdfffffff7f77ffff7g12/7fff7g30",
  "/7g27/7g18/777g28/7g155/7d5ff77dg18/dg23/5ff77ffffffffdg20/7f7dfffdff7f7g21/7f7dffffff",
  "fff77g155/755g16/dg14/7ff7g11/ddfff7f7fdg39/5g22/7g22/7fdfff7g19/7fffffff7ffffff57ffff",
  "5ff7g13/ddg30/7f5fff7fffddg16/77fffff57fffdg12/7g11/7g296/dg113/dg24/dffffdg23/dg59/dg",
  "30/dfffffffdfffffffff7fdfdffdffdg16/7ffffffdffffffffdg42/dg18/7ff7ff7ff7fdfffddffdg37/",
  "7g84/7ffff77ffff7g76/dg31/dg15/dg34/77g17/7fffff7ffffff7f7ffffff77fffffffff77g32/7f7ff",
  "ffff77g20/7f77fffffffff77ffffffff7df757ff77dfffffffffdfdg30/7g35/75f7f7g37/7f77ffddffd",
  "g26/dg35/dg41/dfffffdg34/ddg20/dfddg18/dg11/dg52/dffdg25/ddffdfffffffff77g10/7f7fff7ff",
  "fffffff77ff7fffffffff7g52/7ff7g16/7ff77777f7ff7g11/7fdg12/dg17/7fff7g16/7g29/7g13/d7g1",
  "0/dg18/7g317/7g34/7g35/77ffffffff7f7g24/7ffffffff7fffffffff5ffdg21/7fdg15/dfdfffffffff",
  "dg28/7ffffffdfdg47/dg145/ddg16/5g18/7g28/ddg34/77g22/7f77ffff57fffdg22/dg21/7g24/dg23/",
  "7g34/77ffff7f7ffffdffffff"]

/-- Packed bitset 80 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask80 : Nat := sunMask% [
  "7fffff7g20/dffffffff7g26/5g29/dfffff55dffffdfffffdg13/7ff7ff7fff5dg10/7fff755g11/7ffdf",
  "dg15/d7f5fffffffff7dfffffffffdg25/5fffdfffffd7f5g22/7fffffffffdg12/5f7fffffffff7g16/7f",
  "f7g14/7g22/7f7ffff7g14/7ffffdg32/dffffff7ffffff5g20/dg11/7fffffdfd5ff5f77g23/5ff5fffff",
  "7ffdffff5fffffd7ffffdg27/dfffffffff77fffff7g26/7ff7g16/7fff777g16/7ffff7g17/7777g28/7g",
  "74/dg23/dfffffffffdfffffdfffffdg23/dfdffffffff7f75f75dg30/7fffdfffffff5ff77f7ffffffdg2",
  "2/7dffdfffff7dg31/7f7dffffffdg23/7g22/77ffffffff7f7fffff7g21/7g59/7f7g33/7g11/dfffdfff",
  "ffffff7f7fdg32/d5f7f7fffffffdg36/dg37/7fffff5ff5g14/dg11/5ff5g17/5ffffffffdg17/7fffff7",
  "fffffdfffffffff7g16/7g29/7g24/7ffff7g69/ddg39/dffdffdffdfdfffdg26/ddg10/ddg29/ddffdfff",
  "dfffffffffdg14/dffdfdg60/dffdfffffffdg33/dg32/dffdfdg23/dg39/dfffffdg13/dg38/ddg15/dfd",
  "dg16/7fffffffff7fffff5f7g33/df5dfffdfdg20/7f7fffffffffddfdg10/7g10/7g17/7g11/7fffff7ff",
  "fff77g63/777ffff77g57/ddfffffddfffffdg16/dg16/dg12/dffdg35/7g17/7g12/7ffff7fff77g10/7f",
  "ffff7f7g17/7ffffff7ffffffff77g196/dg15/dg35/dg41/dfffffdg58/ddg17/dg13/dg20/dg24/dfddf",
  "fdg25/dffddffdg145/7ff7g14/7g17/7fff7ffff7ffffff7ffff7g44/7g23/7fffff7g317/7g64/7fffff",
  "77ffffffff7f7g24/7g18/7g26/dg14/dffdg21/dg16/7ffffff7g49/dg170/dfdffffffff77g19/7g44/7",
  "7g22/7ff7fffffffffdg44/7g12/5g11/ddg11/dffff7fffff7g40/7f7fff7fdffffd"]

/-- Packed bitset 81 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask81 : Nat := sunMask% [
  "7ffffffffbg11/b7g17/bffff77g40/bbfffff3ffffb7fbfffbg13/7fffbfbff3ff3ff3ffffffff5f7fdg1",
  "3/3f7fbg21/1f1f7fff5g13/9d9g25/5fdf1fffff1f1ffd9f9g19/bf9fffddffdfdg36/7bf7g44/7ffffff",
  "7f7fdf1b7fbffffffffbffffffffdffbg14/df9ffffddff7ffdg38/dg19/ddg20/5ffdffffddffffddffff",
  "dfffdg11/7g11/dfffffd77ff7ffff7ffffffff7f7g40/77g22/7g16/77777g25/7ff7g153/77fd5ff37d7",
  "g34/9g13/7777f7dg21/95ffffdfd737bg19/57f79fb77fbf3f37fdffffbffddfdffffff7ffffffff3f77g",
  "16/7fffff7dg14/bff5g23/5ff5f5ffd9fddfffffffdffdg14/7ffffff3fffff9fddffff55g16/ddg13/7f",
  "f7g11/ddfffffff5f7f7fdg17/7fff5ffff7ffffff5fffffffdg25/7fdffffffff5ffdfff7d7ffffffdfff",
  "dg22/7f5ffdfdffffffff7ffffbddfbg21/579fd553f5b5f79ffdff9dg13/77fffff57ffdddf9fffffffff",
  "3bg10/3bg16/bfffff3bg20/bfbg41/bbg11/bfffffbg160/dffdffdfdfffffffdfffddg20/9f9fff9g15/",
  "dg27/9fdf9g11/9f9g11/bfffffbfffffffdf9ffd555g15/7f7bb7g20/77bfffdffdffffff7f77f7fddfbg",
  "14/7f3b5ff5fbfffd3b5f757bffddffdffffff7ff3b7ffffffffdffdfddg11/dfffffffff7fdg24/7fffff",
  "fdfffffff77f7g24/dg14/ddfdg16/7ff77f7ff7fdfffdddfdg10/7g11/bbg13/7ffffffff3bf7g11/37f7",
  "g23/bbg22/bbfffffff77ffff37f7bfbff3g16/bbffffffffdffffdg14/bfffffffffbfbbfdffffffdffff",
  "dg21/bfdffffffdddfffbf9fffffdffdg18/bfdbffdffffdff7f77fffbffffffffbfbfbg13/7fbffffff77",
  "g15/77f7bfbfbg17/bf7f3fffff777fffffffffbbbfffffff77f37fffffffff33ffffffff75ff57ff33d7f",
  "fffffbfbbdg13/77ffffff77ff3ffb77ffffffffb7f7g21/3d77f3f7g16/bffffffff7fff5ff7f7ff3f33f",
  "fddffdg19/5ffff5g23/dfffffdfffffff5fff5g19/7f7f77g12/df7fffdfffdg13/7f77f7g11/dddffdff",
  "bbg11/bdg21/bbddffdfdfffffffdg28/dg14/bfffffffddg12/bffbffbffbfdddg12/77ffffffff7f7f7g",
  "13/77ff3ffff7ffff7f7fffffffff7ffffdg19/bbf7ff73fddfbbf37ff3g13/5ff37f37737f3ff3ffdg167",
  "/bfffbg25/bg39/bg11/bg25/bfffbfbfffffffffbg163/3fff3g15/bfffffffffbfbf37g35/77f37bfff3",
  "737ffff3g19/7f7f7fff37ffffbffff57fdfff33ffffffffdfdfdg21/93dg13/dfffffdfbg16/7f3dfff9f",
  "dfdf1bfffdbffffffbg26/dddfdg145/ddg16/5f3g29/bbg51/dffffffdg12/bff7f7bffff13fffd9g25/b",
  "g13/7fff7fffffff7fff3fffffff9fbfffbf9g20/7g14/9g15/5fff173fff3f3f9fffdfdfdf"]

/-- Packed bitset 82 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask82 : Nat := sunMask% [
  "7g99/7g28/7ff7ff7g10/7g17/7g23/5f5fffffdg15/dg25/5fffffffffdf5ffddfdg31/dg36/7ff7g53/7",
  "fdfff7g187/77ff7ffff7ffffffff7g42/77g22/7g16/7ff77g28/7g153/7ffd5ff77dg35/dg13/7777f7d",
  "g22/7ffffffd7f7g21/7f7dfffffff7f77g156/55g17/dg13/7ff7g11/ddg47/5fffffffdg25/7fdffffff",
  "ff5ffdfff7dfffffffdg26/7f5ffdfdffffffff7ffffffdg28/5f7f5fffffffdffdg14/77fffff57g16/7g",
  "11/7g272/dg17/dg72/dg47/55g16/7ffff7g29/dfffffffff7f7g19/7f7f7fffffffff7fff7fffffffffd",
  "fffffffff7f7g11/dg24/7fdg24/7ffffffdffffffff7f7g40/dfdg16/7ff7ff7ff7fdg57/7g12/7g59/7f",
  "fff77g69/dffffffdffffdg30/dfffffffdfffffdffdg32/7f77g39/77g45/7ffffff77g20/7f77fffffff",
  "ff77fffffffff5ff57ff77g34/7fff7ffff7fffffffff7f7g23/7ff7g39/7f77g26/dffffdg23/dfffffdf",
  "ffffffdfffdg43/dfffdg30/dddg47/dfdg59/dg39/77ffffffff7f7g16/7ff7ffff7ffff7g51/77ff7g16",
  "/7ff77777f7ff7g458/7g34/7g35/7fffffffff7f7g24/7ffffffff7fffffffff77fffff77g34/d7dg38/7",
  "f7ffffffdg193/ddg16/7g107/7f7fffff57g48/7fffffff7g40/7g34/577fff7g13/"]

/-- Packed bitset 83 in the quad geo8r06pos z certificate. -/
noncomputable def certificateQuadGeo8R06PosZMask83 : Nat := sunMask% [
  "7g44/77g53/7g28/7fffff7ffffffff7f7g15/7f7g23/5f7f7fffdg15/dg25/5g11/7g37/dg36/7ff7g53/",
  "7fdg195/7ffff7g10/7g41/7g39/7ff7g26/7ff7g153/77fdfff77g36/dg13/7777f7dg21/d5g31/7f7dff",
  "fffff7f77g156/55g17/dg13/7ff7g11/ddfffffff5f7g21/7fff5g45/7fdffffffff5ffdg12/dg26/7f5f",
  "fffdffffffff7g30/77dff57ff5fffffffdfffdg20/57g16/7g11/7g411/55g16/7ffff7g61/7f7f5g13/7",
  "fffffffffdfffffffff7g13/dg26/dg24/7ffffffdfffffff77f7g24/dg14/dg19/7ffffffff7fdg57/7g1",
  "1/77g59/7g75/dg11/dg23/dg14/dffffffffdg20/dg13/77g39/77g53/7g20/7f77g181/5ffff5g23/dff",
  "fffdfffffff5fff5g19/7f7f7g15/7fffdfffdg13/7f7ff7g11/dddffdg40/ddffffdg36/dg23/dg23/dg1",
  "4/77ffffffff7f7g24/7ffff7g45/dfffff77ff7g16/77fffffff7ff7g458/7g34/7g35/7ffffffff7f77g",
  "24/7f7f7fff7g10/77fffff77g34/d7dg19/dg27/dfdf7g373/7g19/dfffffffdg55/5f7fff7fffdffffff",
  "fff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R06PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R06PosZMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R06PosZMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R06PosZMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R06PosZMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R06PosZMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R06PosZMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R06PosZMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R06PosZMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R06PosZMask9
private noncomputable def m9 : Nat := certificateQuadGeo8R06PosZMask10
private noncomputable def m10 : Nat := certificateQuadGeo8R06PosZMask11
private noncomputable def m11 : Nat := certificateQuadGeo8R06PosZMask12
private noncomputable def m12 : Nat := certificateQuadGeo8R06PosZMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R06PosZMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R06PosZMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R06PosZMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R06PosZMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R06PosZMask18
private noncomputable def m18 : Nat := certificateQuadGeo8R06PosZMask19
private noncomputable def m19 : Nat := certificateQuadGeo8R06PosZMask20
private noncomputable def m20 : Nat := certificateQuadGeo8R06PosZMask21
private noncomputable def m21 : Nat := certificateQuadGeo8R06PosZMask22
private noncomputable def m22 : Nat := certificateQuadGeo8R06PosZMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo8R06PosZMask24
private noncomputable def m22c450 : Nat := certificateQuadGeo8R06PosZMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R06PosZMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R06PosZMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R06PosZMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R06PosZMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R06PosZMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R06PosZMask31
private noncomputable def m29 : Nat := certificateQuadGeo8R06PosZMask32
private noncomputable def m30 : Nat := certificateQuadGeo8R06PosZMask33
private noncomputable def m31 : Nat := certificateQuadGeo8R06PosZMask34
private noncomputable def m32 : Nat := certificateQuadGeo8R06PosZMask35
private noncomputable def m33 : Nat := certificateQuadGeo8R06PosZMask36
private noncomputable def m34 : Nat := certificateQuadGeo8R06PosZMask37
private noncomputable def m35 : Nat := certificateQuadGeo8R06PosZMask38
private noncomputable def m36 : Nat := certificateQuadGeo8R06PosZMask39
private noncomputable def m37 : Nat := certificateQuadGeo8R06PosZMask40
private noncomputable def m38 : Nat := certificateQuadGeo8R06PosZMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R06PosZMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R06PosZMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R06PosZMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R06PosZMask45
private noncomputable def m43 : Nat := certificateQuadGeo8R06PosZMask46
private noncomputable def m43c0 : Nat := certificateQuadGeo8R06PosZMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R06PosZMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R06PosZMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R06PosZMask50
private noncomputable def m47 : Nat := certificateQuadGeo8R06PosZMask51
private noncomputable def m48 : Nat := certificateQuadGeo8R06PosZMask52
private noncomputable def m49 : Nat := certificateQuadGeo8R06PosZMask53
private noncomputable def m50 : Nat := certificateQuadGeo8R06PosZMask54
private noncomputable def m51 : Nat := certificateQuadGeo8R06PosZMask55
private noncomputable def m52 : Nat := certificateQuadGeo8R06PosZMask56
private noncomputable def m53 : Nat := certificateQuadGeo8R06PosZMask57
private noncomputable def m54 : Nat := certificateQuadGeo8R06PosZMask58
private noncomputable def m55 : Nat := certificateQuadGeo8R06PosZMask59
private noncomputable def m56 : Nat := certificateQuadGeo8R06PosZMask60
private noncomputable def m57 : Nat := (sunMask% ["g4320/"])
private noncomputable def m58 : Nat := (sunMask% ["g4320/"])
private noncomputable def m59 : Nat := certificateQuadGeo8R06PosZMask61
private noncomputable def m60 : Nat := certificateQuadGeo8R06PosZMask62
private noncomputable def m61 : Nat := certificateQuadGeo8R06PosZMask63
private noncomputable def m62 : Nat := (sunMask% ["g4320/"])
private noncomputable def m63 : Nat := certificateQuadGeo8R06PosZMask64
private noncomputable def m64 : Nat := certificateQuadGeo8R06PosZMask65
private noncomputable def m64c0 : Nat := certificateQuadGeo8R06PosZMask66
private noncomputable def m65 : Nat := certificateQuadGeo8R06PosZMask67
private noncomputable def m66 : Nat := certificateQuadGeo8R06PosZMask68
private noncomputable def m67 : Nat := certificateQuadGeo8R06PosZMask69
private noncomputable def m68 : Nat := certificateQuadGeo8R06PosZMask70
private noncomputable def m69 : Nat := certificateQuadGeo8R06PosZMask71
private noncomputable def m70 : Nat := certificateQuadGeo8R06PosZMask72
private noncomputable def m71 : Nat := certificateQuadGeo8R06PosZMask73
private noncomputable def m72 : Nat := certificateQuadGeo8R06PosZMask74
private noncomputable def m73 : Nat := certificateQuadGeo8R06PosZMask75
private noncomputable def m74 : Nat := certificateQuadGeo8R06PosZMask76
private noncomputable def m75 : Nat := certificateQuadGeo8R06PosZMask77
private noncomputable def m76 : Nat := certificateQuadGeo8R06PosZMask78
private noncomputable def m77 : Nat := certificateQuadGeo8R06PosZMask79
private noncomputable def m78 : Nat := certificateQuadGeo8R06PosZMask80
private noncomputable def m79 : Nat := (sunMask% ["g4320/"])
private noncomputable def m80 : Nat := certificateQuadGeo8R06PosZMask81
private noncomputable def m81 : Nat := certificateQuadGeo8R06PosZMask82
private noncomputable def m82 : Nat := certificateQuadGeo8R06PosZMask83
private noncomputable def m83 : Nat := (sunMask% ["g4320/"])
private noncomputable def m84 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [63067, 48112, 26658, 66318, 9986, 78777, 260649, 43601, 94428, 27035, 100770, 199407, 235248,
    124436, 123054, 10090, 78932, 106977, 205598, 27247, 10038, 109179, 94022, 69848, 44568,
    100791, 27003, 79100, 315972, 10295, 34696, 79063, 27126, 100695, 64648, 208645, 94190,
    107827, 254, 64687, 10422, 399, 150289, 298992, 27325, 94341, 68310, 61587, 64512, 208168,
    27902, 248820, 68263, 235669, 34818, 302489, 107805, 236378, 210889, 27502, 189253, 260762,
    292410, 79322, 168407, 109484, 193444, 310147, 27517, 686, 161291, 39015, 160781, 129934,
    35086, 94935, 208759, 260905, 150874, 52865, 46126, 303696, 54037, 3721, 280353, 222182,
    360373, 958, 1378, 43944, 28417, 11116, 253615, 114867, 11767, 166954, 233593, 95014, 104319,
    150525, 70327, 70359, 80036, 163063, 293890, 70996, 28289, 11850, 376028, 11301, 267643,
    317088, 158065, 70275, 126950, 236088, 375419, 12144, 30730, 205857, 317577, 64797, 266628,
    28366, 140330, 272429, 220391, 35139, 255604, 95290, 11458, 139882, 95317, 35392, 64172, 1472,
    1282, 53880, 101578, 123263, 158400, 272169, 199345, 70765, 64778, 150729, 96111, 68521,
    11538, 272409, 158270, 70855, 71076, 208744, 149901, 64721, 28078, 206232, 101234, 104746,
    70665, 29248, 12315, 35222, 151070, 199751, 64891, 158102, 112548, 272041, 28209, 28350,
    53796, 140098, 39547, 260859, 147253, 69226, 196159, 38164, 180418, 228351, 236188, 241125,
    158347, 266678, 126970, 407903, 63634, 250171, 266691, 190330, 54109, 170679, 30772, 188246,
    180445, 14767, 95718, 282729, 12880, 325032, 187090, 221373, 136598, 209589, 180648, 304103,
    79546, 30750, 196491, 378826, 199830, 147444, 321424, 211757, 2574, 36233, 124651, 299347,
    206349, 68580, 127754, 81869, 103613, 365077, 3925, 261342, 178097, 71301, 200177, 211854,
    220505, 209142, 127553, 236571, 82189, 261192, 164088, 400363, 28968, 62299, 235737, 136742,
    153089, 371271, 124666, 110069, 80857, 123651, 101892, 242317, 301609, 331077, 201725, 180627,
    158703, 151592, 31095, 379427, 73687, 30105, 117067, 158799, 201313, 159456, 300660, 267096,
    295056, 132198, 83728, 43271, 51081, 36712, 5020, 72722, 67624, 97259, 80378, 407602, 2393,
    1882, 44819, 46726, 111394, 198496, 42881, 368893, 288105, 304212, 151451, 272752, 163385,
    62216, 340055, 359973, 361558, 176944, 65303, 62281, 284709, 101387, 95814, 337863, 351864,
    65327, 16418, 14921, 4069, 83046, 101437, 73078, 13346, 29881, 72151, 140296, 229112, 131660,
    14364, 96757, 97717, 123716, 115054, 17884, 189774, 16556, 152349, 73368, 316147, 107471,
    96812, 65061, 317687, 152427, 195439, 72416, 130773, 143966, 299543, 50847, 83519, 74466,
    164596, 105538, 270417, 43188, 340092, 4427, 117002, 5467, 73766, 14493, 267064, 200501,
    117824, 14537, 31464, 198249, 113363, 131021, 4736, 55909, 147817, 291694, 152717, 56447,
    288228, 131159, 15668, 149283, 98189, 56457, 229815, 321449, 262170, 290107, 51119, 247143,
    212661, 350394, 131270, 139139, 65267, 38507, 322252, 208236, 104729, 44342, 132770, 56235,
    85550, 206188, 50376, 5243, 259627, 189949, 201551, 74138, 74183, 310304, 322703, 66630,
    97289, 375260, 253964, 343929, 185842, 201047, 226791, 201113, 292890, 2945, 255666, 212453,
    303234, 97711, 233881, 218242, 247195, 117506, 143807, 101970, 83244, 164534, 170787, 258512,
    237123, 149208, 189848, 236832, 44300, 292957, 255409, 163226, 162248, 244068, 41015, 262091,
    310229, 273122, 357811, 310486, 4465, 73747, 132077, 31524, 17128, 45559, 3322, 271605]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [152619, 51064, 273215, 159488, 161009, 331720, 69078, 187811, 98220, 278045, 175841, 152868,
    290032, 55404, 83993, 331708, 309237, 136897, 209695, 304624, 30387, 16038, 201415, 164778,
    139539, 211051, 73955, 143683, 117922, 43322, 62021, 337380, 30667, 278251, 282713, 229447,
    50486, 71398, 96690, 73247, 117497, 365494, 84506, 31197, 131731, 85651, 126170, 159282,
    244049, 66572, 54617, 365417, 65169, 317699, 66843, 117023, 267884, 270411, 84959, 309058,
    54677, 334605, 102270, 368900, 117165, 83944, 31726, 226961, 261881, 41265, 17708, 102364,
    250765, 196697, 273755, 43358, 118180, 212869, 312713, 147948, 341169, 392058, 132848, 86022,
    391184, 132989, 295307, 390781, 357714, 133003, 327481, 56521, 416794, 405795, 362482, 18552,
    5693, 223735, 305221, 18677, 362573, 5803, 423860, 105884, 230252, 18762, 223843, 244579,
    267237, 321761, 145155, 373616, 305341, 423112, 234058, 305377, 274211, 201824, 262824,
    267275, 376206, 317926, 133415, 113990, 6167, 376218, 425725, 341561, 395711, 133468, 133478,
    32198, 251254, 391634, 256402, 288678, 327575, 87012, 334380, 47250, 360323, 182370, 331940,
    344561, 295817, 389825, 420377, 267388, 425695, 415107, 337184, 118608, 263168, 391240,
    242534, 295946, 330428, 213736, 148826, 295971, 352345, 405840, 357553, 416869, 98796, 263236,
    425806, 416884, 332098, 20087, 312384, 251412, 263349, 326914, 355216, 352431, 141391, 271089,
    274680, 333921, 41549, 333950, 373986, 371402, 390417, 87674, 371926, 194733, 141418, 396127,
    20513, 408098, 269076, 362777, 381937, 327830, 402069, 214216, 230929, 355782, 224430, 292989,
    357278, 371418, 187638, 416426, 384569, 7107, 75208, 258747, 167804, 162540, 301009, 306257,
    228643, 296507, 124152, 386747, 75239, 416482, 88302, 256806, 263833, 251764, 338580, 231248,
    346912, 51328, 21200, 21238, 367670, 32800, 75526, 254171, 88572, 296606, 326465, 423512,
    281525, 326545, 425857, 367759, 256932, 21574, 431833, 7725, 67940, 364663, 202827, 21674,
    423623, 365334, 361493, 364703, 338752, 417207, 210170, 328037, 425880, 363092, 275416,
    328119, 289163, 347094, 310384, 257137, 58877, 282158, 99168, 22136, 318409, 214758, 390951,
    203182, 386788, 380711, 203210, 59002, 346415, 33195, 399821, 214926, 33280, 416591, 219328,
    264251, 328275, 407303, 376648, 75908, 225119, 264289, 215071, 8176, 106439, 186516, 373006,
    347271, 90167, 23029, 394838, 301157, 249170, 379630, 109140, 347445, 314125, 379644, 165273,
    215505, 76721, 312111, 367908, 416632, 392374, 393967, 128337, 188971, 343729, 318532, 375727,
    400863, 345440, 197329, 194958, 400559, 402954, 51719, 198067, 356359, 246114, 285872, 155880,
    360024, 207552, 366283, 413589, 372215, 264596, 276302, 425735, 276317, 33512, 90687, 250045,
    328752, 289596, 369237, 380916, 386453, 9289, 388050, 431854, 346513, 362024, 187365, 297401,
    403562, 160053, 311556, 203852, 395647, 339333, 358843, 350975, 267794, 24256, 307708, 248501,
    339590, 415223, 399988, 77243, 63555, 307797, 333239, 392442, 385009, 333271, 114756, 24535,
    279486, 281938, 406574, 269355, 424622, 141432, 174765, 284253, 24786, 324545, 238577, 297918,
    134403, 354297, 342679, 371038, 141505, 280663, 238696, 349996, 134703, 254874, 278849,
    385473, 345746, 329271, 257914, 373714, 388815, 299936, 265522, 227632, 373297, 375916,
    350068, 156995, 165616, 49068, 148488, 134846, 254271, 248532, 400065, 216804, 135036, 322148,
    366746, 387470, 425625, 106806, 356545, 409414, 62894, 430970, 149779, 290762, 416198, 335132,
    425953, 375838, 377181, 359553, 371860, 93263, 357416, 277523, 208616, 290770, 426127]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [324831, 204819, 389452, 122639, 146918, 359257, 350196, 425969, 141826, 258297, 389713, 394178,
    417406, 52466, 426279, 176919, 284482, 135986, 239362, 147005, 26249, 359321, 220037, 337130,
    205210, 415628, 220066, 419287, 353738, 412031, 359864, 233472, 185626, 104031, 139280,
    317295, 387125, 142709]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, 2) (1, 1, 0) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [49212, 39, 43539, 37518, 195203, 160676, 26678, 93983, 93965, 127252, 93922, 69, 62, 69657,
    37542, 34509, 10009, 163749, 26955, 107767, 136229, 42532, 10401, 45718, 103054, 94278, 34639,
    69829, 26803, 34568, 235272, 293791, 473, 279565, 266459, 69856, 125525, 94269, 45347, 136210,
    282288, 106967, 107841, 460, 179060, 39590, 11391, 147104, 179933, 222461, 79386, 248593,
    70149, 303887, 308868, 199535, 10771, 293820, 280334, 208707, 300293, 104332, 104524, 150372,
    298955, 49366, 756, 68368, 100662, 281600, 94980, 115608, 11925, 45871, 28469, 150948, 80583,
    28238, 115826, 103382, 49139, 125511, 100751, 195988, 280310, 236290, 53840, 28513, 139345,
    320581, 112334, 101620, 11792, 70884, 1169, 28083, 163821, 128733, 71062, 70709, 162039,
    293884, 80421, 266655, 79981, 104105, 35268, 150941, 269933, 249721, 81996, 180027, 35801,
    80484, 53962, 294006, 44038, 260876, 1099, 10930, 147221, 112561, 49949, 158934, 227840, 1720,
    28134, 49994, 220347, 116195, 320639, 348642, 243716, 280449, 268256, 311130, 273303, 292447,
    81562, 81573, 143194, 212296, 46458, 340994, 84674, 15269, 181485, 50391, 313147, 61705,
    49913, 158032, 195353, 63685, 11031, 129893, 189549, 28567, 1733, 260893, 348505, 151426,
    179334, 126060, 189139, 206423, 206446, 303993, 36243, 127431, 2723, 169680, 151158, 162049,
    30899, 62241, 266998, 261370, 4046, 167293, 2993, 54174, 312888, 82411, 13258, 130454, 175895,
    80823, 348664, 130021, 226844, 31041, 168569, 50619, 310892, 237088, 181317, 137066, 261594,
    302339, 273380, 143884, 278095, 130765, 107432, 241064, 131820, 139455, 153246, 170836,
    153273, 140788, 140824, 273427, 113244, 31278, 407638, 73742, 31390, 175962, 161982, 5500,
    337631, 55179, 209263, 362175, 62347, 3367, 132236, 197505, 338275, 31647, 181129, 229617,
    164792, 249750, 201501, 3637, 85505, 85521, 220878, 200754, 348746, 98931, 420658, 393036,
    411973, 7000, 228619, 235312, 318259, 411406, 256793, 408125, 231232, 7336, 345024, 371194,
    358441, 410854, 263874, 405973, 388041, 365974, 106393, 231732, 275779, 302798, 33331, 59259,
    423552, 391013, 363210, 8388, 102732, 337765, 363358, 264619, 350603, 307357, 409190, 203795,
    215845, 297709, 430591, 297807, 134128, 240206, 351362, 385451, 308032, 371459, 419100,
    422976, 292100, 258062, 298202, 246802, 318995, 289807, 185292, 205194, 363795, 185573,
    136121]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [48221, 43577, 129695, 139843, 310418, 94574, 10069, 634, 289962, 66376, 53451, 208488, 79079,
    34451, 100720, 123214, 27296, 27195, 279879, 150329, 136404, 61780, 27759, 147198, 240710,
    124591, 300563, 79617, 80602, 53750, 1673, 189132, 303901, 52972, 188323, 177278, 4227, 34530,
    293836, 236142, 291517, 115762, 115713, 3743, 179237, 79887, 211666, 179324, 101796, 399622,
    158625, 373559, 206554, 130581, 123748, 212724, 212027, 55077, 381010, 17006, 270951, 212755,
    63801, 31915, 62051, 68816, 47374, 423700, 395211, 115285, 367730, 263897, 330487, 179720,
    419581, 275798, 174249, 391944, 359471, 78221, 226064, 47994]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [48221, 43577, 150246, 139843, 258406, 66376, 53451, 94574, 180176, 26650, 61607, 27195, 123214,
    208159, 10069, 108721, 63148, 71097, 36036, 27759, 147198, 35955, 61780, 80602, 1673, 161367,
    81281, 188323, 103353, 74400, 4227, 83562, 126249, 141040, 44726, 34451, 267937, 293836,
    10503, 44677, 158239, 140304, 95198, 291517, 115762, 299125, 205849, 127418, 104410, 79887,
    179324, 82969, 161898, 130054, 278067, 212027, 55077, 111592, 15501, 270951, 109878, 55293,
    4940, 63801, 68816, 112880, 230979, 423700, 249832, 179720, 408378, 391944, 78221, 326588,
    47994]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [266316, 43577, 43557, 303756, 53428, 272142, 188144, 53451, 310418, 150327, 208488, 49254, 634,
    123214, 108721, 780, 269887, 282365, 303901, 147198, 111504, 26908, 293836, 240710, 44677,
    124577, 300563, 79617, 80602, 161367, 169239, 185902, 28787, 188321, 4227, 109878, 63801,
    141040, 136410, 53750, 115713, 3743, 179237, 259244, 79887, 340034, 408400, 101796, 151375,
    399622, 373559, 48978, 206554, 262313, 83499, 65480, 270951, 344139, 212755, 31915, 62051,
    356717, 68816, 47374, 420883, 402214, 110754, 115285, 367730, 330487, 275341, 408378, 275798,
    76461, 163506, 174249, 391944, 390312]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [48221, 266316, 43579, 150246, 139843, 258406, 94574, 10069, 180176, 272142, 310418, 61607, 634,
    49254, 123214, 208488, 208159, 108721, 147198, 111504, 240710, 300563, 80602, 115713, 161367,
    188321, 103353, 201202, 74400, 141040, 317004, 293836, 10503, 44677, 136410, 291517, 169239,
    104410, 211666, 179324, 81281, 95733, 151375, 373559, 206554, 108983, 130581, 72402, 74460,
    270951, 167504, 344139, 4940, 63800, 31915, 262406, 68816, 47374, 415156, 229176, 408378,
    275798, 264400, 241679, 391944]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 43539, 195203, 37518, 26603, 26678, 48221, 43579, 69, 160676, 93922, 93955, 34509, 10009,
    111504, 63108, 43847, 10069, 107767, 26959, 104060, 163749, 61607, 34568, 103054, 37611,
    150246, 139843, 69829, 180176, 142067, 205412, 34639, 94408, 45718, 136210, 282288, 94278,
    61576, 109199, 284606, 279565, 108721, 27195, 112113, 34530, 260747, 94574, 100751, 115527,
    260809, 195988, 123214, 139968, 199535, 107841, 37957, 303887, 220380, 28134, 114886, 104269,
    79386, 280320, 10515, 35295, 258406, 199653, 27837, 199538, 43960, 300293, 115608, 236290,
    80583, 1169, 260876, 1720, 45297, 112265, 104410, 11925, 10503, 45867, 269623, 44677, 112561,
    810, 104524, 94980, 53962, 1344, 293908, 139345, 147221, 70709, 195353, 189549, 112334, 49949,
    35268, 43031, 348642, 268256, 179933, 294006, 195824, 53840, 44038, 52852, 80573, 115860,
    35955, 140304, 291517, 95254, 36036, 104105, 12069, 127418, 269949, 218177, 136531, 220795,
    226737, 200091, 81281, 303993, 103353, 201202, 327271, 15199, 143379, 300524, 212576, 162017,
    141040, 78980, 1408, 193502, 163821, 199762, 266655, 227840, 37969, 1733, 147439, 220347,
    3773, 123278, 294126, 193963, 67087, 312062, 12785, 179324, 200114, 346243, 206423, 206446,
    2723, 249721, 220480, 151158, 311130, 291561, 266998, 163164, 301839, 278067, 130701, 143884,
    31206, 190359, 244316, 394216, 211966, 340994, 74400, 153246, 65120, 189827, 320667, 262078,
    138807, 241303, 140788, 113244, 164277, 344149, 84987, 142426, 385190, 294857, 55293, 85845,
    163268, 220878, 200754, 31947, 44356, 168960, 64761, 158239, 95198, 11031, 161526, 1335,
    105308, 255548, 116121, 12367, 101666, 12725, 229390, 379812, 158505, 280449, 169680, 82969,
    201098, 162049, 35599, 2933, 261370, 13258, 206554, 95914, 108983, 81562, 14310, 310892,
    220519, 110110, 84468, 302339, 170267, 290073, 187155, 190082, 233758, 241064, 268659, 118035,
    226667, 362070, 338136, 244331, 170343, 170836, 212027, 153273, 97991, 16824, 4330, 15269,
    67496, 140824, 273427, 407638, 130918, 73742, 137372, 137404, 237137, 126249, 62316, 73787,
    161982, 389169, 270951, 105688, 36579, 200527, 109878, 3367, 218395, 188536, 131099, 335663,
    166055, 85776, 67300, 235562, 229795, 31647, 261752, 15788, 229617, 4940, 54705, 72670,
    164792, 144488, 131364, 85521, 262406, 313147, 84304, 74256, 305073, 137717, 309272, 86067,
    379785, 108478, 310570, 148009, 230211, 420635, 19262, 244832, 86976, 271703, 423673, 133927,
    240850, 148834, 202692, 397463, 323392, 98922, 283350, 364192, 420656, 153830, 415156, 7000,
    425835, 275075, 231160, 258808, 370872, 358441, 355948, 245468, 106393, 408378, 38667, 361359,
    391013, 8388, 379229, 247773, 23138, 359839, 419816, 337765, 276082, 47671, 215748, 203724,
    321244, 391944, 281880, 215845, 269318, 391953, 156232, 60511, 384995, 430591, 24450, 424227,
    351362, 418513, 146412, 371783, 398436, 391084, 326588, 422976, 185192, 247629, 314583,
    269486, 246802, 204560, 319958, 160547, 363795]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [49212, 48, 69361, 69657, 53439, 26650, 208159, 266459, 69856, 10401, 61671, 68368, 208707,
    100754, 103382, 27759, 308868, 28469, 320581, 61780, 115762, 269933, 185793, 37542, 178927,
    45347, 63148, 287357, 267937, 103286, 158032, 293884, 101620, 161367, 150941, 831, 11792,
    2609, 211089, 161898, 30907, 292447, 312888, 80823, 130021, 130054, 130765, 228369, 294738,
    80484, 38961, 10930, 128733, 44080, 1825, 1673, 49994, 95424, 335146, 177019, 1961, 81223,
    67365, 81996, 384873, 273303, 108955, 169780, 268569, 273380, 102129, 83562, 111592, 218033,
    181485, 55179, 124560, 393036, 230979, 197979, 423700, 349261, 411406, 371194, 410236, 424666,
    59259, 363210, 398106, 307357, 232766, 25353, 318995, 217309, 205194, 26404]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [267839, 93914, 37521, 111286, 69361, 53439, 123100, 26650, 63173, 235273, 272142, 39218,
    157852, 10030, 115413, 291488, 10925, 42652, 208488, 79117, 63148, 330329, 308868, 1750,
    48846, 39573, 221067, 178927, 100754, 267937, 233557, 35421, 61780, 101620, 64950, 44648,
    355280, 185793, 2609, 373827, 71831, 161898, 13291, 169947, 325285, 80484, 68368, 287245,
    158032, 43682, 1825, 1662, 95424, 158953, 96204, 95699, 170135, 180545, 110026, 211089, 28950,
    282445, 35673, 130765, 228369, 42820, 325218, 123759, 73510, 102172, 40294, 83562, 252789,
    181485, 85733, 278027, 164330, 365474, 4914, 293311, 259789, 198848, 194520, 47232, 270249,
    423700, 355066, 371194, 287595, 419796, 51679, 307357, 321079, 319005]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [49212, 62, 266316, 93983, 26702, 63173, 45347, 266457, 272142, 300182, 208159, 61671, 208707,
    125525, 10401, 101620, 103382, 26803, 100754, 106967, 267937, 308868, 28469, 68368, 269933,
    208488, 150372, 317004, 158032, 129893, 293884, 28567, 11792, 2609, 81996, 292447, 63800,
    35801, 37542, 27657, 12178, 71062, 161367, 49994, 158953, 116195, 67365, 211089, 30899,
    273303, 151375, 167293, 312888, 181317, 152280, 278095, 130765, 343690, 123759, 84674, 83562,
    167504, 55179, 362175, 132236, 320713, 249750, 116585, 50391, 393036, 411406, 371194, 306407,
    410236, 59259, 363210, 51679, 363358, 203808, 385451, 217309]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [49212, 267839, 53439, 26702, 157852, 266457, 63173, 473, 27271, 272142, 39218, 26650, 208159,
    310421, 123100, 79117, 107148, 63148, 150372, 267937, 291488, 44080, 11896, 221067, 208488,
    287357, 317004, 68368, 42652, 71062, 101620, 185793, 2609, 373827, 71831, 37542, 178927,
    43902, 115759, 35411, 287245, 205698, 169218, 67005, 28567, 158953, 1961, 250242, 69031,
    211089, 101770, 28950, 161898, 112366, 282445, 248928, 35673, 343690, 325226, 123759, 102172,
    83562, 252789, 167504, 362175, 278027, 352640, 176278, 371194, 306407, 252086, 332660, 287595,
    51679, 128303, 203808, 249280, 382840, 319005]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [49212, 39, 266316, 26678, 43557, 127252, 93922, 34334, 69, 62, 37542, 100704, 301585, 111504,
    10009, 10149, 208159, 260669, 42532, 283, 10401, 163749, 266457, 205431, 69829, 61607, 136210,
    26908, 106967, 136229, 107841, 473, 10368, 208488, 279565, 108721, 142067, 94278, 45347,
    272142, 49254, 10750, 109199, 280334, 317566, 26803, 150372, 634, 272392, 28513, 287357,
    37819, 34845, 317004, 284609, 319341, 53519, 756, 94980, 49336, 28083, 125705, 100662, 298955,
    281600, 280310, 236290, 53840, 150954, 44677, 158921, 335508, 37998, 310418, 460, 269887,
    39192, 199535, 28436, 104332, 147104, 28469, 11250, 115826, 199780, 49994, 179237, 403186,
    188144, 300293, 49139, 27657, 70884, 104429, 28238, 101071, 70558, 28691, 12164, 269933,
    259244, 71062, 136410, 63685, 80602, 112561, 28402, 101620, 103382, 79981, 29301, 115713,
    161367, 169239, 158953, 70317, 268086, 188168, 28787, 235531, 84381, 243716, 158334, 317642,
    348664, 290175, 81573, 362066, 38433, 63800, 31915, 64761, 44038, 300563, 36014, 39648, 11526,
    150941, 211666, 409997, 178773, 179324, 200114, 194037, 1996, 189139, 206446, 383292, 209482,
    43054, 268256, 185779, 240750, 239570, 261370, 201146, 201686, 373559, 371565, 253546, 80877,
    108983, 81562, 262313, 286678, 327271, 118045, 300466, 189827, 4330, 31448, 344139, 168660,
    109878, 212755, 131086, 132170, 65661, 315051, 3598, 206175, 141040, 67340, 50391, 348746,
    1099, 49913, 193494, 158032, 163829, 129893, 61809, 36031, 28567, 1722, 260893, 340034,
    158475, 126060, 95733, 159065, 2037, 2081, 186676, 151158, 180368, 112366, 14079, 96568,
    175895, 140151, 248928, 116006, 355375, 158673, 272887, 14310, 300443, 280808, 143194, 226868,
    152280, 282540, 282546, 212300, 244316, 181669, 118020, 72402, 130765, 131820, 143299, 139455,
    153246, 17952, 343415, 15242, 153273, 116958, 164614, 97987, 116980, 130848, 229523, 407636,
    66827, 239886, 108040, 112823, 31390, 322019, 49198, 105688, 55179, 105067, 73861, 362175,
    3367, 41193, 159518, 338275, 197726, 15784, 229617, 233816, 164794, 249750, 63666, 85505,
    62051, 63248, 212709, 68800, 315066, 165891, 68816, 124571, 84304, 47374, 98931, 32661,
    431526, 224469, 224559, 411973, 7002, 7134, 428718, 398877, 345024, 278368, 167871, 7576,
    405973, 58324, 44438, 330487, 362989, 358474, 58521, 336173, 339920, 408376, 198001, 275779,
    275798, 33331, 391013, 363210, 99447, 163506, 299775, 51679, 343586, 76705, 360926, 203479,
    184291, 174000, 335453, 41958, 257438, 342303, 366355, 203795, 393292, 232455, 91530, 314386,
    44533, 184965, 221832, 246557, 426720, 354127, 351362, 378258, 297926, 418513, 390310, 400585,
    403912, 292079, 298345, 265814, 425466, 157305, 387995, 52324, 25919, 185573]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [37518, 93983, 43577, 195203, 160676, 37530, 69657, 303756, 53428, 248593, 34639, 1183, 45718,
    107767, 103054, 79386, 64536, 308868, 195988, 282365, 147198, 123095, 260734, 780, 293820,
    150327, 293836, 260876, 169505, 104524, 240710, 61705, 163821, 124577, 42874, 49949, 28134,
    220347, 11925, 303901, 11792, 378296, 71318, 180027, 100751, 69856, 80421, 261133, 312062,
    54141, 2723, 2882, 311130, 2993, 48978, 137066, 140643, 302339, 262055, 65480, 113294, 118127,
    320104, 181129, 116585, 35801, 16305, 420883, 187847, 227214, 352671, 416461, 313603, 388494,
    380263, 106393, 281851, 215737, 174249, 297709, 308032, 371459]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [37518, 43539, 93983, 48221, 160676, 195203, 26702, 94269, 45718, 107767, 103054, 150246, 1183,
    79386, 308868, 195988, 258406, 282288, 293820, 11925, 327148, 180027, 293791, 45782, 104524,
    80583, 163821, 28134, 220347, 11792, 40226, 34639, 125525, 69856, 115860, 70709, 293884,
    64393, 312062, 54141, 2723, 311130, 2993, 50619, 137066, 302339, 340994, 65120, 180695,
    270951, 181129, 4940, 388494, 106393, 211286, 337765, 363358, 241679, 215737, 297709, 308032,
    64433]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [93983, 37530, 160676, 69657, 208499, 303756, 260734, 53428, 340519, 38793, 270387, 45718,
    248593, 260680, 308868, 150327, 125511, 123095, 115921, 169505, 282365, 180319, 103029,
    284656, 34989, 11921, 327148, 126074, 50619, 45782, 69856, 104524, 129985, 29278, 53750,
    42874, 250186, 261133, 378296, 350431, 71318, 2993, 48978, 65480, 170464, 346699, 35936,
    124577, 1425, 1212, 95550, 3743, 168888, 163603, 164104, 188435, 312888, 67194, 67465, 140643,
    262055, 5429, 113294, 5581, 179613, 260104, 35801, 16305, 5659, 74121, 420883, 187849, 227214,
    388494, 8417, 231937, 155912, 215737, 174249, 184941, 322166, 406357, 308786]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43539, 37530, 26702, 208499, 303756, 260734, 340519, 26725, 308863, 103054, 100890, 79166,
    248593, 29278, 178927, 150246, 37653, 42576, 115921, 1183, 169505, 68302, 68230, 195988,
    150327, 272270, 129985, 11925, 327148, 27088, 45782, 43888, 80583, 220347, 34989, 126074,
    2223, 223601, 15150, 40226, 113531, 302568, 34639, 100751, 346699, 1425, 95550, 64393, 200091,
    261133, 2882, 223584, 311130, 163603, 40073, 67465, 138766, 16470, 140643, 302339, 343690,
    262055, 65120, 44304, 65480, 15269, 73793, 15475, 294832, 270951, 250529, 322364, 4924,
    393432, 260104, 5659, 350937, 187847, 227214, 388494, 8417, 76467, 297709, 184941, 358951,
    246744]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [49212, 43539, 266316, 195203, 160676, 26678, 26702, 37542, 260669, 111504, 63173, 180176,
    37611, 208159, 150246, 10401, 61607, 266457, 26725, 94359, 34639, 103054, 112113, 208488,
    178927, 34568, 473, 45782, 108721, 10368, 312788, 79166, 272142, 249496, 282288, 42760, 37819,
    199535, 303887, 195988, 280334, 80259, 79117, 317004, 333721, 258406, 330906, 150566, 37998,
    38929, 298955, 756, 43960, 287357, 139345, 361591, 11925, 124895, 285985, 27657, 10503, 52639,
    52673, 409793, 100751, 80583, 1183, 112561, 268154, 71062, 150822, 61733, 169239, 220347,
    35305, 327148, 158334, 78980, 94601, 123183, 53840, 115860, 63685, 115948, 158923, 1220,
    127418, 161367, 158953, 199653, 300293, 179324, 206423, 348642, 84381, 43050, 14153, 1344,
    104429, 43902, 44677, 209413, 125774, 36010, 163877, 28117, 104105, 64393, 12785, 43031,
    302515, 250242, 206446, 243716, 101770, 103353, 248004, 80877, 113531, 294006, 115759, 35411,
    80573, 129981, 193502, 147221, 95254, 67005, 11512, 28567, 39646, 12071, 147439, 49994,
    200091, 123577, 28843, 2723, 179436, 311130, 304001, 54420, 151375, 223601, 168504, 267049,
    248928, 371565, 355375, 108983, 14310, 143154, 262313, 394216, 40226, 118045, 262078, 300524,
    250529, 132170, 235562, 159518, 97005, 290251, 62470, 163268, 181182, 63800, 206175, 350937,
    340034, 29599, 28933, 220480, 185779, 46184, 223584, 201098, 62230, 164449, 112366, 217672,
    40689, 280810, 152280, 14420, 45513, 322752, 212300, 212482, 72402, 343690, 241064, 170827,
    268659, 325226, 73394, 362066, 123759, 116935, 282698, 153246, 4152, 65120, 96878, 74460,
    320667, 229938, 153273, 164614, 378438, 344123, 15269, 407636, 73742, 180695, 201273, 5500,
    15475, 294832, 241389, 337631, 132082, 151803, 270951, 5547, 362175, 250520, 41163, 284906,
    109878, 17152, 98098, 62367, 137511, 4914, 261752, 83838, 17358, 153464, 140955, 166434,
    132519, 178389, 56154, 233816, 270825, 143639, 259291, 67340, 340102, 243369, 152114, 124807,
    56256, 357496, 187847, 263602, 74816, 417110, 7000, 352640, 387749, 427814, 313604, 176278,
    425835, 429440, 428703, 231222, 7352, 172576, 358441, 167871, 388531, 245468, 306407, 251945,
    315365, 257081, 345280, 415454, 323941, 119930, 197004, 387430, 106393, 408378, 424666,
    415491, 59273, 363210, 264367, 8417, 349434, 343358, 76467, 59521, 238221, 339953, 51679,
    431863, 128289, 23198, 155557, 343586, 194914, 155610, 198140, 166221, 391944, 356387, 203808,
    215845, 269318, 358808, 60511, 384995, 297709, 349838, 315630, 329109, 91595, 359477, 24548,
    403011, 91912, 354127, 374089, 146412, 387980, 228883, 424515, 358951, 226065, 292079, 290740,
    165797, 326991, 390465, 176799, 277548, 204843, 210570, 204861, 242765, 217213, 228946,
    246950, 314782, 337149]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39, 43579, 37518, 62, 100704, 69, 48221, 107767, 93922, 127252, 10009, 69829, 34509, 279565,
    163749, 139843, 142067, 26959, 208707, 317566, 34530, 94574, 236290, 123214, 45718, 45347,
    634, 94278, 109199, 460, 79386, 320145, 199780, 136210, 106967, 101620, 269933, 188321, 10069,
    26803, 269887, 28469, 104410, 11896, 201021, 268256, 94980, 53962, 44038, 293908, 163821,
    28238, 300563, 293884, 37969, 11792, 280449, 151158, 273303, 13258, 74400, 143379, 31915,
    104524, 158032, 291517, 11031, 129893, 28402, 112334, 103382, 1720, 28134, 116195, 200114,
    67144, 303993, 36243, 266998, 229459, 81562, 137066, 226868, 302339, 282546, 130765, 340994,
    15199, 17952, 97991, 4330, 31390, 113294, 4545, 15501, 65661, 162017, 229617, 144488, 50391,
    44356, 124571, 47374, 102597, 411406, 88526, 405973, 335022, 362989, 275779, 275798, 361359,
    391013, 184104, 430443, 337765, 91530, 418513, 398436, 326588, 403912]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [111272, 39, 37518, 43579, 93955, 48221, 107767, 69829, 27271, 340517, 10009, 69, 34509, 205412,
    26959, 163749, 45718, 327119, 236290, 103017, 79386, 53439, 109199, 115608, 123214, 289963,
    268256, 34530, 123100, 142067, 104524, 42652, 49632, 101620, 104410, 69031, 201023, 94980,
    287245, 49116, 71117, 194037, 71263, 211920, 220380, 44036, 158089, 11031, 169218, 1720,
    28134, 361609, 1961, 185793, 303993, 300093, 13258, 95914, 35673, 74400, 143379, 102172,
    140788, 4330, 161982, 55293, 144488, 252968, 98403, 98922, 251753, 192105, 38667, 361359,
    361943, 220679, 391013, 363795]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [111272, 37518, 48221, 208509, 43557, 10149, 69829, 62, 34334, 69, 127252, 340519, 281593,
    317566, 46025, 236290, 217484, 64070, 26908, 634, 248593, 259368, 136210, 109199, 34845,
    115921, 199780, 28436, 289963, 34989, 94751, 320052, 269933, 201021, 100662, 26803, 269887,
    320145, 115713, 116691, 68230, 34530, 142067, 94980, 199706, 205566, 70234, 299381, 348664,
    39192, 150954, 125705, 158089, 300563, 70558, 260893, 409997, 28787, 378298, 194037, 189139,
    161864, 272651, 143819, 31915, 150372, 281600, 346699, 44038, 129985, 129893, 1722, 259244,
    109427, 1961, 222813, 243770, 67465, 286678, 282546, 83305, 83384, 17952, 44304, 116980,
    322776, 4330, 322019, 367389, 31448, 53137, 17339, 110312, 63786, 110332, 98298, 65732,
    325260, 63666, 62514, 313146, 124571, 47374, 393022, 330043, 224469, 387328, 418791, 7134,
    278382, 7576, 405973, 406009, 58521, 340842, 328207, 33141, 356123, 275779, 33331, 391013,
    148891, 426720, 418517, 403912, 384469, 330767, 207961]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [111272, 69662, 69829, 27271, 205412, 103017, 66924, 45718, 34942, 68230, 340517, 163749, 634,
    34845, 64070, 46025, 161439, 346699, 217484, 317566, 269933, 34530, 70724, 53439, 123100,
    104524, 148664, 123214, 199786, 28436, 34989, 53921, 193666, 10394, 321379, 49632, 205566,
    378298, 209070, 81922, 71263, 69031, 208666, 150372, 268227, 80542, 44036, 49725, 260893,
    49116, 71117, 194037, 71968, 139043, 393434, 281600, 261023, 48607, 279571, 1425, 129985,
    169218, 1722, 35268, 28134, 123135, 185793, 222813, 126072, 294081, 200334, 152186, 67465,
    35673, 52754, 286678, 179077, 83305, 83384, 143379, 102172, 322776, 368318, 367389, 369350,
    36579, 53137, 348529, 240508, 31683, 343442, 17325, 17339, 290236, 38468, 181722, 279419,
    125001, 226526, 144488, 299309, 260104, 30527, 252968, 137645, 31915, 5255, 124571, 47374,
    393022, 291745, 198405, 394643, 58021, 251753, 7576, 192105, 47529, 165187, 33331, 59217,
    220679, 148891, 156737, 397351, 405296, 363795, 388939]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [195203, 160676, 93914, 285606, 9994, 78781, 34509, 100770, 111504, 45718, 205412, 69683,
    208488, 10069, 27271, 10090, 63173, 180176, 270374, 38791, 61555, 284606, 334, 157852, 66924,
    53439, 64648, 61587, 111324, 161263, 42752, 111567, 272142, 178927, 123078, 108721, 79100,
    260747, 34678, 10311, 299006, 94359, 163749, 473, 10420, 112113, 34942, 27003, 78980, 10748,
    53654, 243167, 210864, 104269, 138729, 303805, 128514, 189105, 160698, 11231, 186642, 338050,
    70113, 39218, 317030, 327119, 27657, 280320, 247080, 45867, 217494, 109203, 333721, 28134,
    222182, 52639, 112511, 287245, 147221, 43682, 44036, 129981, 139345, 38101, 35086, 64950,
    199206, 158065, 44677, 101596, 28282, 217626, 104319, 150525, 266568, 11591, 319323, 43902,
    1055, 11767, 123135, 124895, 242128, 233593, 64778, 1344, 220347, 94830, 255596, 80259,
    179060, 360373, 115665, 176834, 11896, 199653, 94547, 209413, 28386, 35268, 285661, 272041,
    12178, 49632, 95254, 205849, 222562, 27536, 37714, 220122, 221067, 161439, 35396, 35421,
    195351, 115948, 169218, 112561, 158404, 11512, 1220, 127418, 11925, 291517, 95273, 293890,
    49949, 1335, 45994, 359965, 294006, 123183, 195824, 361589, 35305, 49116, 150780, 161526,
    330906, 67005, 70724, 199762, 158239, 35955, 140304, 95198, 123214, 168470, 49715, 101562,
    1408, 279571, 63685, 11046, 272429, 95475, 299347, 236108, 178097, 13024, 82090, 2945, 13122,
    236583, 286215, 36222, 185793, 151276, 14783, 29625, 272766, 266991, 209488, 311130, 127539,
    67179, 103353, 159122, 112366, 81410, 14119, 13258, 176060, 317604, 35673, 108983, 164253,
    211918, 158370, 30755, 127708, 255548, 188291, 96204, 116121, 29429, 180545, 320461, 142854,
    136670, 147365, 71117, 200091, 71120, 81129, 282493, 12785, 36233, 124651, 151423, 228095,
    200940, 194037, 81918, 71263, 81281, 250242, 2723, 317645, 220480, 186676, 53006, 151202,
    229459, 95814, 136678, 241125, 294081, 254929, 14224, 205753, 36338, 209177, 350457, 67465,
    201725, 167366, 180627, 158347, 294527, 189357, 14364, 73284, 110110, 151620, 153148, 83280,
    226667, 126159, 16867, 164277, 407636, 149959, 132077, 15916, 403219, 346298, 404904, 321874,
    188415, 30750, 189596, 193917, 28737, 351031, 81658, 261086, 136529, 81021, 95699, 256036,
    130143, 226737, 188244, 12765, 54220, 42895, 312062, 110026, 243709, 81839, 293500, 101308,
    209070, 158505, 266964, 340053, 201098, 189163, 13102, 82218, 255741, 168514, 29771, 200320,
    142281, 244013, 170215, 211920, 273312, 82511, 228235, 162109, 287897, 95965, 97711, 239666,
    112729, 143853, 110118, 159236, 281673, 170305, 343690, 357807, 268663, 311616, 55754, 50774,
    123759, 143379, 3121, 248239, 82609, 170343, 170836, 102172, 153271, 152459, 16824, 175937,
    383532, 5444, 4365, 291035, 248973, 201273, 62316, 310498, 161982, 338259, 270949, 167504,
    55192, 36579, 304832, 262134, 4760, 38422, 17128, 107529, 250529, 161009, 36712, 261752,
    240508, 271651, 181145, 181523, 181551, 343442, 48663, 17358, 117165, 38468, 247143, 350394,
    54696, 118147, 236950, 244142, 299597, 211051, 302667, 144488, 127891, 252968, 132770, 312942,
    127683, 124807, 322703, 167633, 147253, 107298, 149034, 253901, 64143, 12367, 193994, 2248,
    74333, 322008, 46894, 261948, 130684, 268611, 14420, 233895, 97717, 212272, 16556, 16575,
    212482, 228369, 394216, 317769, 113157, 304324, 325218, 279616, 346271, 16668, 118035, 50172,
    320667, 340668, 163204, 30105, 252789, 73787, 270411, 368318, 4545, 72650, 67528, 309134,
    41163, 167546, 198170]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [166055, 209651, 197505, 209674, 229815, 393434, 178157, 85136, 187811, 294643, 278045, 56474,
    147826, 228289, 16011, 65267, 381659, 54705, 137621, 181608, 163268, 55511, 102331, 181182,
    262235, 139170, 30527, 201469, 16280, 30667, 3656, 282713, 223524, 330005, 150128, 282382,
    206255, 271550, 236807, 65370, 325285, 83384, 229938, 357811, 137368, 30023, 181683, 49003,
    241389, 15501, 309093, 84987, 218395, 66601, 236914, 206714, 55293, 198759, 333774, 325800,
    240776, 97093, 85845, 299309, 262406, 362204, 313146, 348753, 243369, 168960, 208326, 97289,
    262421, 147900, 408433, 144592, 410801, 85938, 327389, 48695, 221528, 132833, 396035, 41377,
    295165, 141121, 218624, 392058, 402406, 352072, 348868, 230159, 295305, 268796, 302695,
    379785, 422541, 375397, 400407, 102432, 420485, 392261, 274023, 286046, 341308, 343769,
    144913, 194520, 400618, 295424, 18662, 148047, 145057, 362606, 230305, 262756, 425508, 271004,
    408716, 218723, 423521, 374143, 431462, 63520, 274207, 395691, 325866, 426783, 6098, 309414,
    376181, 317908, 247335, 344435, 290405, 256327, 111712, 399687, 213698, 110565, 408512,
    145775, 334703, 416272, 381795, 148238, 424303, 409489, 87279, 188763, 357553, 32327, 219002,
    323256, 251412, 417858, 392219, 412046, 245160, 283350, 283369, 214181, 353990, 172258,
    405070, 20773, 371182, 87958, 224605, 221290, 164869, 253157, 88018, 323567, 323578, 346586,
    163479, 245252, 153925, 311336, 352640, 341716, 167778, 275048, 338471, 166886, 58021, 119423,
    129564, 58096, 67778, 7352, 21200, 21221, 172576, 191995, 416508, 231336, 325396, 192006,
    321543, 362989, 7647, 418859, 192105, 395306, 253401, 88837, 252086, 361493, 336230, 235590,
    328106, 431875, 425878, 58716, 172884, 202967, 306535, 264033, 257073, 202994, 390092, 207463,
    377540, 334754, 110802, 343538, 413247, 119930, 22136, 376586, 336303, 347914, 22234, 214809,
    231713, 399821, 306653, 367130, 338901, 356749, 108117, 195750, 394746, 8010, 416591, 214974,
    287341, 159920, 215004, 38667, 372475, 361943, 317192, 22442, 220679, 311863, 391013, 108128,
    339068, 120263, 334773, 419440, 89709, 173477, 41869, 397832, 398032, 318488, 389658, 375899,
    410330, 306906, 155278, 365006, 89919, 321006, 309914, 76350, 179209, 353026, 387883, 257328,
    370936, 418360, 238155, 287595, 59521, 283953, 264393, 128303, 427627, 187314, 23213, 192634,
    242620, 120911, 386542, 382258, 367967, 289389, 49033, 76808, 203431, 192788, 410380, 382278,
    184291, 47646, 411941, 232011, 121068, 155842, 358721, 413701, 336571, 307236, 333017, 276307,
    370985, 23667, 90746, 360089, 114621, 385406, 198132, 333077, 388050, 292260, 328825, 346605,
    377747, 269318, 271920, 350625, 210413, 410472, 386341, 373870, 345586, 331234, 339417,
    204066, 303734, 99770, 24053, 384741, 227532, 307513, 343841, 417018, 289671, 333204, 193239,
    9494, 416688, 399248, 60511, 361914, 24256, 216180, 204269, 248501, 403620, 184904, 336801,
    222338, 286780, 404594, 257707, 100008, 353399, 91595, 358900, 24548, 340412, 395476, 204398,
    379986, 91713, 297807, 279664, 48748, 424620, 387935, 139714, 403011, 289716, 356487, 156751,
    286574, 238577, 134336, 330685, 425369, 91951, 301328, 426254, 375147, 281301, 418517, 146412,
    78019, 420831, 324611, 387963, 255400, 403832, 277132, 424515, 403858, 78317, 92515, 396326,
    375928, 45109, 52161, 138300, 314583, 416165, 301429, 248532, 269486, 336964, 134916, 401774,
    122318, 252468, 204560, 146654, 92621, 269776, 405380, 425994, 252534, 176681, 298310, 233010,
    410926, 359166, 239110, 138977, 165742, 397413, 386412, 329317, 357111, 301530, 239197]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1,
  0) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [93120, 165797, 354612, 42447, 327040, 93279, 370566, 207915, 176799, 277548, 266039, 326997,
    319200, 405639, 277588, 331571, 253526, 138612, 426279, 61390, 387087, 351741, 324912, 61426,
    236127, 169382, 399554, 363783, 26249, 363795, 233445, 235625, 271270, 277748, 415628, 147060,
    122979, 271326]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1,
  0) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, 2) (1, 1, 0)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23 : List Nat :=
  [267839, 26603, 63067, 111286, 43539, 69662, 10009, 93955, 37521, 48112, 26650, 43579, 260649,
    48221, 124436, 48464, 34639, 43601, 107767, 26959, 94408, 100751, 123100, 150289, 150246,
    69363, 103054, 27195, 78932, 68977, 49307, 43847, 235248, 104060, 123054, 112090, 312788,
    268030, 63148, 10471, 10038, 235273, 208645, 139843, 94341, 49242, 107827, 331046, 61607,
    312143, 139968, 79213, 35222, 45895, 195988, 115413, 103169, 115608, 10503, 129934, 48846,
    193444, 293803, 302489, 236290, 28289, 27687, 289950, 94625, 112170, 115657, 160716, 79386,
    220380, 42652, 12069, 286168, 147439, 199345, 39573, 79581, 129762, 303887, 310147, 95317,
    266655, 28417, 49474, 291488, 148664, 103286, 150729, 12144, 158089, 52865, 1825, 123261,
    142802, 70996, 54037, 95424, 286186, 82420, 54991, 109241, 53840, 80573, 1282, 1169, 28366,
    64891, 112548, 68521, 158270, 71076, 303710, 36036, 104105, 227840, 266480, 54109, 71786,
    13987, 359973, 284715, 2933, 178793, 300093, 110069, 123651, 117477, 73316, 125864, 152427,
    241303, 170095, 325060, 64512, 104746, 269623, 12229, 52852, 80583, 38961, 150830, 71097,
    53796, 70275, 123278, 63634, 294126, 247869, 147444, 81223, 2696, 159107, 71831, 151158,
    266998, 200281, 160927, 46374, 62299, 282445, 81483, 95914, 73078, 331077, 71480, 117497,
    327373, 127582, 102033, 85651, 163458, 15199, 74400, 237123, 128703, 351910, 73510, 4196,
    212027, 44300, 40294, 140788, 83562, 105688, 201313, 385087, 140872, 267113, 131128, 255854,
    65643, 319523, 30320, 368900, 304950, 211162, 226961, 304624, 28078, 96111, 279599, 199751,
    158102, 125789, 218177, 42978, 111394, 142197, 96231, 198301, 101284, 14767, 13618, 258462,
    353858, 200114, 187090, 211089, 28950, 2816, 226791, 161898, 82189, 280936, 28968, 43077,
    101437, 143154, 158715, 220519, 131660, 223356, 130647, 143807, 84468, 406656, 131699, 143868,
    131731, 217871, 233758, 107469, 309023, 96812, 127874, 195439, 72416, 189827, 286691, 74460,
    83515, 84732, 379427, 83550, 262091, 190149, 270431, 113244, 239719, 4427, 73747, 73766,
    357829, 50973, 267884, 31400, 267064, 127121, 73852, 17052, 41147, 369350, 18030, 159470,
    198749, 149274, 278027, 109878, 132155, 82691, 132198, 85776, 85048, 31647, 309059, 175828,
    381380, 281701, 31726, 226693, 309237, 288248, 294726, 271676, 208236, 132672, 305073, 43358,
    199276, 137717, 320412, 316744, 319580, 362312, 212928, 262591, 194465, 86330, 256151, 118444,
    310570, 47232, 288553, 270249, 309578, 182507, 126535, 20087, 389227, 309784, 415156, 397616,
    88168, 306261, 124152, 312031, 313694, 251764, 21238, 355066, 245468, 21465, 367759, 397754,
    296763, 33195, 178559, 364820, 89972, 332867, 339190, 90157, 215371, 23138, 337750, 250045,
    33563, 215845, 391953, 264780, 418292, 337296, 66047, 431898, 290570, 64301, 348063, 389003,
    228883, 422976, 240268, 279528, 185192, 162844, 219996, 319005, 426876, 162932, 407454, 92980,
    301554, 375838, 359553, 277523, 266023, 242765, 228946]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -1, 4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [39, 26658, 69, 37518, 37605, 100791, 34568, 93922, 106977, 27126, 279565, 260762, 44568, 44726,
    107841, 330329, 94980, 1720, 94428, 61576, 266457, 10925, 70064, 70798, 45297, 35139, 114886,
    100695, 79050, 267937, 233557, 115776, 46126, 158032, 272169, 107148, 67087, 101666, 2611,
    373827, 54404, 13285, 169947, 209589, 244049, 142822, 101213, 293908, 70709, 150874, 61780,
    11408, 74276, 260905, 12725, 229390, 180445, 249721, 71301, 360463, 261192, 101387, 13346,
    73178, 280810, 187155, 291650, 73372, 211966, 340994, 153246, 299543, 18000, 163226, 130897,
    4465, 142377, 411337, 271605, 293311, 268729, 198848, 118423, 244579, 358441, 8388, 247773,
    419796, 379644, 90457, 321079, 52080, 160354, 246802]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -1, 8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [111272, 34340, 37605, 26685, 100791, 93922, 220087, 79107, 148644, 26885, 34607, 74276, 123147,
    79050, 80542, 104135, 70064, 158032, 70842, 52881, 150977, 198473, 209589, 26702, 100695,
    104091, 61576, 233557, 94605, 267656, 115776, 48607, 80521, 61780, 112334, 104484, 27815,
    140199, 211627, 101666, 12725, 229422, 206383, 277921, 115980, 13285, 411337, 271605, 206746,
    100909, 28322, 293908, 70709, 12324, 150969, 107978, 11408, 1733, 175794, 109679, 12669,
    267952, 169907, 189197, 167112, 227809, 301839, 229661, 292499, 340994, 55077, 4387, 142377,
    241365, 151836, 84992, 177444, 268729, 282850, 275006, 358443, 301085, 224912, 58953, 59042,
    426312, 384793, 52080, 160354, 428102, 277387, 381155, 258216, 321970, 93299, 426354]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -3, 8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [111272, 39, 100791, 37542, 44568, 79117, 106977, 27325, 199407, 27126, 260762, 93922, 220087,
    220097, 34568, 266457, 44648, 61576, 94980, 233557, 235392, 12324, 376028, 35139, 94428,
    115576, 94601, 115776, 125774, 74276, 1720, 67087, 13285, 169947, 209589, 26702, 100695,
    70665, 115759, 101213, 101578, 196090, 95014, 28567, 272171, 260905, 266678, 101666, 12725,
    205714, 229390, 180445, 320644, 249721, 355375, 124666, 229661, 322615, 187155, 73368, 340994,
    299543, 74466, 163226, 43188, 4465, 334628, 118423, 223735, 244579, 358441, 32860, 332660,
    249280, 297918, 92302, 350068, 366623, 160354]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -1, 8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [111272, 34342, 52536, 103, 37542, 106977, 79117, 104091, 27126, 217534, 220087, 34607, 123147,
    10273, 26885, 115776, 80542, 37675, 42527, 79050, 70064, 233557, 150977, 74276, 198473, 94428,
    115576, 235392, 267656, 115759, 35985, 61780, 104484, 140199, 167112, 13285, 164413, 16092,
    26702, 160781, 48607, 28322, 101213, 125774, 140330, 351079, 80985, 109679, 211627, 12725,
    115980, 227809, 107387, 195693, 212216, 322615, 340994, 282682, 299543, 74466, 43188, 4387,
    411337, 30215, 313020, 189921, 105775, 322814, 278237, 334628, 237238, 118423, 389731, 58953,
    426312, 366623, 160354, 428102, 258216, 321970, 93299]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -3, 8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [111272, 267839, 26603, 111286, 63067, 48112, 69662, 103, 43577, 48160, 26650, 37521, 34342,
    26685, 26702, 260649, 48221, 150289, 107763, 26959, 10385, 124480, 26885, 123054, 150246,
    268030, 43847, 68977, 37675, 123100, 279564, 27325, 43719, 235273, 79107, 148644, 10273,
    112105, 104091, 112090, 42527, 312788, 115413, 128504, 189527, 249966, 317092, 94324, 217537,
    236290, 48201, 109241, 210933, 335496, 37803, 45895, 193446, 10503, 70064, 94625, 123147,
    126936, 27472, 52750, 373907, 235392, 148664, 74276, 26974, 220380, 291488, 136308, 199345,
    310151, 268218, 80542, 94614, 150977, 39648, 147439, 293963, 205391, 61607, 139968, 79386,
    27806, 103286, 115776, 52881, 36036, 54037, 129909, 104484, 70577, 267656, 269623, 64873,
    80573, 80521, 12144, 68511, 150969, 71097, 125774, 1825, 1776, 12069, 111867, 198473, 40611,
    282445, 167112, 164413, 95317, 150729, 80558, 52852, 28322, 42652, 129934, 52865, 29283,
    107978, 158270, 11408, 142802, 303710, 286168, 70275, 140199, 63634, 109679, 13618, 163969,
    286186, 71968, 43077, 82420, 222871, 107387, 282682, 83562, 212530, 142377, 127121, 196636,
    132178, 105775, 309059, 115759, 125705, 38961, 279599, 28209, 158089, 35985, 61780, 35133,
    123261, 1469, 42978, 80985, 116614, 112581, 282406, 123278, 294126, 142197, 211627, 188309,
    101284, 158965, 222605, 12803, 206383, 167276, 277921, 211784, 123615, 115980, 325203, 187090,
    158334, 55695, 109547, 160927, 300093, 46374, 62299, 379870, 142968, 244219, 39786, 222653,
    212453, 17835, 31149, 220519, 212216, 322615, 84531, 97735, 217871, 107469, 74400, 72416,
    74439, 73510, 4248, 50892, 84732, 268375, 4387, 125910, 132008, 105602, 73766, 17052, 41147,
    105688, 369350, 3286, 159470, 411337, 132155, 84992, 131128, 30215, 85048, 310260, 152802,
    189921, 15794, 17298, 137529, 343457, 304950, 211162, 281701, 253989, 226693, 322814, 271676,
    393387, 305073, 171358, 268729, 352099, 171491, 194465, 237238, 47232, 410072, 126535, 381865,
    251576, 415156, 164932, 369835, 389731, 410168, 281143, 381526, 355066, 370882, 358443,
    119648, 397754, 332630, 393156, 417207, 348353, 387405, 59042, 33195, 185133, 403697, 279998,
    383274, 134555, 403796, 146497, 259987, 240268, 66110, 62836, 160354, 319005, 279756, 204580,
    165641, 428102, 138349, 162938, 258216, 25771, 359553, 321970, 280283, 52438, 330763, 406580,
    93299, 242765, 282080]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -3, 4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [10009, 93965, 103054, 27195, 289950, 39276, 43699, 331046, 78932, 93922, 100751, 139843, 35222,
    43601, 220087, 208645, 61576, 53840, 163821, 104135, 34902, 100909, 30690, 48607, 158032,
    64891, 54109, 103707, 110069, 97819, 340994, 140788, 50973, 325060, 10030, 169403, 303887,
    37848, 233557, 268241, 64797, 1282, 70842, 199751, 158102, 112548, 68521, 28417, 108775,
    129762, 198301, 101666, 229422, 71480, 117497, 233758, 102129, 189827, 365417, 270431, 151836,
    65643, 212628, 41220, 288248, 16093, 319580, 388457, 309784, 7394, 411164, 52080, 92540,
    277387, 228946]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -5, 8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [10009, 93965, 215, 27195, 220106, 331046, 43601, 163042, 39170, 39276, 43699, 94428, 169403,
    129711, 34548, 35222, 139843, 272228, 375997, 281567, 158032, 95136, 104135, 34902, 373550,
    64670, 100909, 30690, 70811, 310437, 49623, 353849, 70456, 14198, 103707, 181288, 97819,
    49242, 37848, 34870, 125637, 136935, 70842, 68521, 108775, 377297, 308926, 29488, 353858,
    294229, 96335, 291354, 71480, 178987, 102129, 189827, 299536, 83488, 270431, 108038, 15546,
    294881, 131211, 212628, 117171, 16093, 320205, 319580, 133735, 388457, 387748, 7394, 411164,
    285261, 342671, 52080, 52145, 375194, 60915, 330710, 382590, 217289]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -7, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [10009, 52536, 93955, 103054, 27195, 289950, 331046, 43601, 78932, 27126, 220106, 100751,
    163042, 27118, 35222, 220087, 94428, 208645, 34902, 124436, 373550, 30690, 48607, 125637,
    70811, 54109, 71786, 103701, 140788, 325060, 115576, 303887, 37848, 261023, 95138, 68521,
    28417, 129762, 351079, 14767, 353858, 96335, 240961, 110069, 291354, 71480, 338136, 270431,
    43188, 294819, 284906, 294881, 212628, 117171, 31726, 288248, 16092, 319580, 86244, 171575,
    238860, 422976, 330710, 382590, 228946]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -5, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [52536, 93965, 48801, 94456, 100784, 27126, 70404, 43699, 220106, 375999, 94428, 27118, 163042,
    35222, 208645, 243496, 300231, 985, 353849, 34902, 124436, 108744, 373550, 37848, 30690,
    261023, 48607, 70811, 310437, 49621, 28417, 103701, 317659, 142310, 233758, 97819, 325060,
    16093, 64670, 125637, 136935, 95138, 197544, 108775, 377297, 308926, 351079, 29488, 353858,
    220778, 96335, 280788, 54954, 178987, 180972, 212723, 270431, 294819, 3469, 131211, 85209,
    212628, 117171, 320205, 319580, 98634, 113865, 166508, 424953, 342671, 403854, 52145, 375194,
    410634, 330710, 425643, 382590, 228946]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -7, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [111272, 26603, 52536, 63067, 48112, 69662, 37542, 26702, 103017, 124436, 106977, 78932, 69363,
    220087, 103054, 26885, 100751, 79117, 285985, 399, 43847, 150246, 94341, 94428, 100695,
    123100, 27325, 79166, 208645, 282288, 157828, 45782, 27126, 45884, 312788, 315980, 45895,
    115587, 139968, 193446, 10503, 375419, 266457, 115576, 27517, 189222, 289950, 101234, 128590,
    340517, 27472, 373907, 160716, 94601, 54037, 199345, 70359, 64735, 26725, 94935, 10853,
    303887, 160781, 80213, 61607, 95317, 12071, 147439, 27586, 261023, 193502, 1425, 125774,
    70275, 149901, 130454, 116456, 64512, 287357, 268227, 1472, 1282, 48607, 101213, 28209, 53880,
    70855, 36036, 266480, 94625, 28289, 84381, 160927, 286186, 14153, 315010, 71480, 80573,
    233645, 53986, 1121, 71062, 129985, 299081, 95014, 70996, 205857, 28417, 54109, 205714,
    104809, 72928, 46374, 71968, 124666, 331077, 304299, 54991, 31827, 70665, 64172, 115759,
    299318, 80583, 28322, 1183, 28366, 150822, 52865, 158270, 28567, 272171, 104105, 3721, 351079,
    211573, 96188, 63634, 255680, 375285, 14767, 258462, 123577, 222813, 320644, 69031, 62299,
    239592, 371565, 54563, 123651, 143154, 286678, 96757, 170274, 125864, 351910, 44300, 218314,
    262089, 235562, 3469, 17325, 211143, 304624, 16038, 16092, 228430, 108105, 98403, 149109,
    266678, 200028, 217758, 127028, 111394, 48332, 147444, 1931, 28933, 40689, 208263, 54954,
    304695, 400927, 131660, 280810, 44244, 190346, 322615, 290908, 170787, 72402, 233758, 107469,
    56318, 226654, 338136, 237123, 126170, 299543, 181407, 55014, 73510, 273410, 4188, 4196,
    83515, 74466, 84732, 108419, 163218, 236858, 83546, 54617, 268375, 270202, 344123, 56388,
    250467, 270431, 343699, 132008, 14493, 127121, 15475, 369350, 50207, 159456, 196632, 3322,
    284906, 140484, 159488, 291709, 313020, 4914, 319416, 83838, 334605, 170538, 273684, 51119,
    62412, 209363, 137549, 140991, 334364, 152047, 400641, 46226, 107555, 131530, 101516, 340102,
    66630, 334628, 305073, 43358, 113612, 295179, 319580, 423961, 391192, 144801, 118266, 329962,
    337986, 194511, 118423, 223733, 98662, 255013, 305221, 223785, 316583, 56773, 182118, 335826,
    405819, 415107, 288721, 118608, 87249, 373638, 20087, 389227, 396086, 381865, 381937, 74816,
    387749, 7015, 306223, 425835, 391752, 258747, 372013, 124152, 374940, 427559, 202827, 409913,
    387430, 106393, 313881, 408378, 317486, 89449, 203298, 407303, 376648, 415491, 352951, 386309,
    392113, 412420, 92302, 228883, 47966, 319934, 342816, 226065, 240268, 350068, 345803, 335463,
    185192, 366623, 271949, 319005, 216804, 135036, 204631, 216958, 290740, 405610, 160543,
    321970, 61245, 204843, 242765, 228946, 426354, 314782, 122824, 220066, 26422, 26433, 169156,
    142717]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, 4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [49212, 267839, 111286, 93955, 43579, 10009, 26959, 68977, 199407, 38929, 48221, 37521, 260649,
    107767, 235248, 150289, 123054, 79386, 39015, 260669, 236290, 100791, 10471, 220380, 35222,
    39171, 82420, 49242, 34568, 49307, 148664, 115776, 266628, 1720, 129762, 30967, 355375,
    291488, 260905, 208744, 153089, 371271, 80857, 288228, 115608, 42652, 129934, 279599, 101578,
    189549, 303696, 109437, 180445, 200114, 303993, 187090, 300093, 229661, 209589, 117497, 73368,
    127874, 74400, 152427, 140788, 73766, 290251, 322252, 208236, 33195, 284253, 319021, 301554,
    359553, 277523, 266023, 324831, 122639]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -1, 8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [267839, 93955, 111286, 34342, 100820, 37521, 10009, 26959, 26650, 48160, 48221, 68977, 260649,
    235273, 150289, 27195, 49307, 107767, 27670, 123147, 49242, 331046, 79386, 35222, 123054,
    104091, 163042, 268030, 128504, 10471, 236290, 28309, 44592, 112090, 42527, 115776, 198473,
    103701, 43601, 37675, 300231, 150977, 376028, 129762, 30969, 82420, 291488, 267656, 12229,
    70811, 94614, 71097, 142802, 303710, 95424, 104484, 123278, 109679, 187090, 43077, 152427,
    140788, 117171, 148664, 103286, 260922, 80542, 42652, 129934, 279599, 35985, 61780, 68521,
    294126, 196491, 13618, 109547, 300093, 236460, 95914, 107387, 117477, 96729, 143300, 309023,
    127874, 241303, 83562, 310229, 365417, 144038, 125910, 411337, 132155, 41178, 164336, 152802,
    105775, 30320, 177443, 226693, 208236, 194465, 124003, 431916, 399698, 309784, 228636, 397616,
    306261, 403697, 156854, 354297, 386161, 324726, 428102, 330710, 359553, 280283, 382590,
    266023]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -3, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [49212, 26678, 68977, 199407, 235248, 260669, 69848, 123054, 68310, 114846, 38929, 150289,
    169454, 163042, 10793, 220391, 34989, 79432, 321379, 198473, 27670, 49242, 29248, 100791,
    34568, 104524, 148664, 44594, 39520, 35222, 150693, 46025, 277882, 136226, 346699, 266628,
    150678, 83046, 355375, 371271, 152186, 52754, 45170, 235392, 12313, 125705, 103382, 158923,
    303696, 208744, 243716, 319435, 153089, 80857, 218242, 136308, 12144, 42642, 129934, 101578,
    39547, 61733, 28117, 161367, 169239, 70327, 180445, 211757, 378298, 81922, 365077, 304214,
    351052, 267049, 209589, 179077, 73368, 42924, 152427, 281037, 66572, 140809, 31301, 4427,
    73742, 310486, 159518, 348529, 346287, 177443, 117171, 125001, 201415, 322252, 208236, 325260,
    261881, 137645, 195443, 152050, 233974, 50376, 5659, 350937, 74138, 247219, 310304, 84296,
    88159, 423621, 202867, 165187, 33195, 418916, 284253, 141505, 142561, 394091, 122284, 319021,
    322181, 330710, 93094, 330763, 324831, 330933, 388939, 229005]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [49212, 111286, 10009, 279241, 48801, 26769, 68977, 34342, 34358, 37521, 48160, 38943, 53597,
    34989, 27670, 79386, 169454, 79432, 108744, 163042, 210933, 139916, 112090, 10471, 10793,
    44592, 39520, 53909, 198473, 46025, 39171, 111344, 53815, 30969, 37675, 26974, 28309, 300231,
    125637, 136587, 114846, 49242, 49307, 291488, 80178, 150678, 303058, 167276, 261249, 39116,
    125705, 70811, 70518, 189549, 39650, 260893, 340931, 350476, 244219, 153089, 80889, 317659,
    52754, 270595, 117171, 136308, 321379, 235392, 42642, 35985, 28117, 303710, 197544, 361611,
    211757, 339650, 267049, 229661, 143300, 42924, 127874, 131876, 5376, 281037, 66572, 140809,
    278012, 31301, 166363, 41178, 159518, 309058, 177443, 244170, 50314, 51170, 260104, 129360,
    378428, 181192, 131410, 247219, 228636, 306261, 402452, 202867, 168749, 332769, 33335, 162829,
    77757, 403697, 363478, 329236, 92319, 122284, 298182, 111777, 146723, 330710, 93094, 359553,
    280283, 330763, 139266, 135953, 61367, 314755]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -3, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [111272, 267839, 52536, 69662, 48801, 48160, 26650, 34358, 37521, 34342, 26702, 100820, 128469,
    124436, 48221, 26769, 220087, 103017, 124480, 106995, 26885, 150289, 79117, 285631, 68977,
    100751, 112090, 108744, 42527, 10385, 115413, 27325, 157828, 94428, 235273, 208645, 49307,
    268030, 104091, 27126, 27118, 208166, 10471, 193446, 27670, 37675, 79196, 163042, 235392,
    129909, 115576, 272293, 115587, 94601, 10793, 158025, 27472, 291488, 11244, 169495, 111867,
    260893, 26974, 79386, 27806, 136308, 373907, 268237, 36036, 39650, 28417, 169536, 189222,
    220106, 128504, 45895, 39116, 300231, 39520, 94324, 126936, 268218, 44592, 294026, 28322,
    150977, 94625, 293963, 70404, 377297, 272026, 160781, 368555, 150704, 70518, 94614, 123527,
    299081, 1776, 198473, 197544, 95317, 30690, 260922, 115776, 80542, 158209, 64873, 261023,
    48607, 101213, 125637, 28209, 125774, 95138, 11198, 35164, 161353, 163969, 167276, 71639,
    71968, 14153, 235730, 130454, 140355, 317659, 365445, 83546, 117171, 16092, 104542, 150948,
    80521, 53990, 70811, 125789, 303710, 42978, 39666, 13470, 1931, 194006, 142890, 310450,
    104809, 14767, 13618, 123577, 96335, 46374, 97612, 158610, 82420, 315014, 244219, 153089,
    29832, 95914, 229361, 291354, 80889, 71480, 29891, 96729, 170274, 299264, 178987, 162166,
    233758, 127874, 212027, 326650, 262089, 278012, 294819, 170095, 3469, 159518, 319416, 105775,
    17298, 325060, 211143, 261846, 68469, 115759, 299063, 42642, 125705, 35985, 150830, 61780,
    196133, 29283, 35133, 266678, 96167, 290804, 123278, 130405, 321424, 178085, 14751, 258462,
    37950, 320644, 123615, 255391, 67116, 69031, 240961, 40125, 312849, 142968, 12515, 54954,
    137046, 17835, 286678, 223356, 402381, 322615, 217871, 143300, 107469, 73382, 56318, 82607,
    338114, 309019, 5376, 74439, 73510, 4252, 17963, 229523, 4387, 113244, 107158, 153313, 166363,
    125910, 17004, 151791, 367300, 105067, 113334, 159456, 73923, 51041, 196632, 140872, 181072,
    284906, 411337, 151928, 41178, 132178, 164336, 313020, 15763, 4924, 131211, 178356, 40401,
    15876, 190482, 29131, 212628, 177443, 381380, 253989, 226693, 334364, 322814, 271666, 50314,
    393387, 137704, 98571, 118266, 213061, 98634, 118423, 139639, 404111, 310918, 295502, 424807,
    209769, 267275, 19087, 415076, 6246, 429969, 357258, 295889, 98764, 399698, 20191, 312722,
    422621, 87796, 327795, 341591, 74846, 368973, 421117, 7015, 228636, 166510, 306261, 397754,
    251962, 414270, 402452, 427559, 278409, 348353, 51890, 162829, 156793, 412948, 403697, 149680,
    302462, 342671, 354297, 363478, 146497, 240258, 335463, 122284, 62836, 298180, 204553, 204694,
    52270, 111777, 157143, 351425, 25771, 330710, 359553, 321970, 280283, 382590, 330763, 228956,
    207989]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -3, 4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [111286, 26603, 103, 10009, 48112, 63067, 37542, 112105, 26959, 123054, 150246, 103054, 12071,
    236290, 139968, 70064, 289950, 312788, 335496, 199345, 40611, 116456, 79166, 43719, 148664,
    129934, 71097, 147439, 104484, 70275, 218314, 43847, 10273, 148644, 267656, 233645, 1825,
    266480, 112581, 63634, 12803, 383513, 62299, 73078, 31149, 4196, 83562, 270431, 50207, 132155,
    152802, 288248, 32109, 194465, 171575, 237238, 381865, 164932, 183733, 342726, 242765, 122766]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -5, 8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [111286, 103, 93965, 63067, 48112, 66, 26685, 94456, 100784, 210933, 43847, 12071, 26959,
    123054, 150246, 236290, 101052, 139968, 70064, 985, 34902, 93990, 34575, 243496, 335496,
    37848, 375999, 286168, 299029, 373550, 148664, 45218, 150729, 129934, 71097, 49621, 1469,
    199345, 353849, 104484, 70275, 40611, 212158, 52764, 61607, 148644, 70577, 112581, 62122,
    63634, 220778, 383513, 62299, 149945, 73078, 272908, 31149, 180972, 73727, 144038, 36535,
    132155, 152802, 36731, 319509, 164413, 278237, 320205, 32109, 18899, 381865, 164932, 369835,
    51919, 342726, 246745, 342827, 146567, 322166, 425643, 160543, 242765]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -7, 8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [26603, 66, 37542, 279243, 94456, 93990, 38943, 285985, 10599, 150246, 79346, 45782, 210933,
    161334, 100695, 124465, 103054, 500, 12071, 53909, 11174, 299029, 114846, 139968, 293174,
    375999, 28117, 199349, 116456, 42548, 79166, 95012, 147439, 46025, 70275, 211573, 2423,
    351042, 218314, 54662, 15964, 31827, 43847, 61607, 321379, 53782, 233645, 61733, 294285,
    112395, 62122, 127028, 63634, 211757, 195654, 149945, 123651, 143752, 280808, 218252, 96757,
    180972, 131876, 4196, 74466, 73727, 344123, 56388, 270431, 125941, 127121, 132155, 18046,
    36731, 31683, 17325, 325260, 56773, 405819, 401113, 381865, 306223, 416460, 342726, 322166,
    160543]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -5, 8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [103, 66, 48112, 26685, 279243, 94456, 93990, 100784, 38943, 27245, 150539, 123054, 210933,
    69740, 375999, 70064, 205391, 34575, 53909, 985, 322455, 299029, 26865, 49572, 199349, 46025,
    12803, 351042, 116456, 79166, 148644, 148664, 64670, 45218, 161334, 28117, 112581, 97447,
    212158, 220778, 149945, 130178, 52764, 16628, 180972, 321379, 11672, 53782, 136935, 49621,
    61733, 49956, 96155, 321276, 112395, 211757, 115980, 161442, 301820, 116809, 137145, 73727,
    144038, 140849, 36731, 319509, 31683, 178205, 164413, 325260, 320205, 32109, 56773, 369420,
    244773, 401113, 421681, 227214, 426138, 342726, 322166, 425643, 160541]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -7, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [111272, 93914, 285606, 63067, 48114, 205412, 260669, 235248, 260682, 69848, 106979, 150246,
    104060, 124465, 26818, 27247, 285631, 27088, 235272, 10394, 42576, 64648, 208666, 94073,
    157867, 315972, 49292, 27295, 285985, 64512, 283, 68230, 340519, 108721, 79090, 38929, 193356,
    127354, 123063, 26908, 93990, 79166, 69954, 312789, 94432, 34568, 266457, 45782, 157828,
    217484, 64070, 243552, 248593, 27374, 79346, 79369, 199510, 28043, 157915, 49434, 94945,
    193444, 303887, 27657, 37819, 321379, 375973, 79188, 53654, 69348, 39282, 281600, 346699,
    48847, 129805, 46025, 34688, 39158, 39038, 11538, 104458, 104220, 114867, 70317, 268154,
    35139, 317577, 80077, 255581, 10336, 10984, 361591, 269933, 259244, 188168, 64721, 28206,
    10422, 64687, 115921, 54037, 3721, 259368, 34989, 80213, 125705, 151070, 70327, 136410,
    101071, 289963, 67005, 199786, 205857, 161367, 260905, 150941, 150954, 44677, 1378, 196129,
    299081, 176006, 280361, 64172, 1121, 123193, 150874, 123263, 208759, 28436, 104429, 1280,
    101578, 129985, 61733, 95014, 158400, 103382, 260893, 12259, 35392, 35824, 80542, 12229,
    52852, 35086, 95138, 140098, 43944, 103320, 95007, 12313, 150729, 158239, 39646, 39861, 43888,
    79981, 43996, 139043, 71453, 371565, 140163, 290175, 64778, 29283, 158923, 39650, 163781,
    211757, 29548, 28787, 235531, 179324, 67365, 346247, 255520, 126074, 28933, 2037, 351052,
    71968, 373559, 169780, 13266, 302532, 348608, 38393, 126970, 304156, 180418, 188244, 292296,
    151426, 71232, 81258, 320612, 194037, 222813, 189139, 29599, 300415, 116267, 319435, 13882,
    177030, 178105, 71953, 13192, 248004, 140345, 54563, 227811, 81487, 81524, 67465, 54952,
    294102, 123672, 44863, 331077, 209589, 54595, 46141, 217924, 351031, 255649, 208220, 2423,
    63634, 35476, 81021, 97383, 2436, 271550, 101656, 38184, 233607, 252823, 12845, 377314,
    293662, 158475, 226763, 304214, 206446, 163926, 383288, 140151, 159138, 152186, 211557,
    209578, 243669, 13382, 181317, 237107, 169971, 368847, 162128, 152280, 117525, 261948, 268336,
    101988, 45513, 389148, 115054, 123382, 278135, 290073, 83265, 356846, 118006, 212317, 127462,
    118045, 72416, 4152, 16747, 131968, 44304, 110163, 322776, 250467, 31278, 357819, 31390,
    158768, 367389, 53137, 96021, 97005, 31683, 17339, 109914, 153445, 290032, 179420, 181574,
    181722, 55412, 125001, 110312, 83991, 123439, 179623, 36054, 351077, 255688, 256038, 210974,
    2487, 1931, 282729, 81918, 322580, 268181, 209605, 237088, 170750, 17834, 286678, 111887,
    109814, 153132, 96712, 31197, 273391, 186405, 44887, 322752, 84532, 46926, 294555, 299266,
    294563, 181669, 152349, 137213, 73368, 83305, 357807, 196544, 304330, 84620, 96812, 280135,
    55794, 3121, 268356, 139465, 5418, 126201, 17952, 127474, 39807, 343415, 16783, 152457,
    164614, 236858, 40982, 379437, 54617, 65190, 36485, 407636, 179536, 137368, 290202, 339854,
    4479, 151751, 132008, 108040, 105603, 15438, 180994, 14504, 322019, 105067, 84928, 30154,
    362175, 85769, 382935, 309032, 294857, 132170, 83697, 167546, 132236, 344256, 152717, 158821,
    149283, 47035, 98189, 393432, 144292, 111668, 303286, 126306, 152857, 273684, 240776, 131278,
    228289, 83944, 153464, 132527, 144376, 255993, 63786, 262208, 304616, 131296, 132630, 303301,
    117224, 16092, 325260, 304979, 294980, 181608, 124905, 36824, 96090, 218483, 5092, 82798,
    244191, 31915, 200707, 62021, 74183, 124571, 357496, 170653, 46772, 108001, 130577, 164522,
    280808, 131731, 105420, 72347, 190105]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [228396, 300466, 198688, 222955, 292957, 329660, 159282, 116958, 4294, 116971, 5429, 30023,
    161594, 237137, 66843, 73766, 43260, 31448, 73861, 159470, 222072, 38433, 304514, 152635,
    159502, 98098, 331720, 170514, 273517, 101484, 159518, 194294, 83787, 137507, 320717, 4894,
    206714, 348529, 18072, 17375, 279413, 31738, 144402, 143639, 62514, 3629, 386181, 128956,
    200673, 302568, 282469, 67340, 50376, 63508, 30671, 186749, 190568, 193856, 107574, 206198,
    5659, 152114, 199996, 102364, 153081, 330005, 85880, 273707, 415890, 351996, 409623, 413023,
    421577, 300749, 426544, 247238, 327431, 150156, 357233, 417603, 273939, 44914, 367433, 362482,
    147982, 86269, 56597, 98634, 290329, 262655, 223700, 322060, 409470, 86385, 301689, 327550,
    295423, 144982, 329698, 305217, 431930, 149538, 56752, 398671, 247285, 248993, 118565, 321761,
    425508, 426400, 295474, 105999, 133299, 401035, 431462, 220911, 315197, 6098, 309414, 262816,
    56950, 209846, 19162, 6224, 309454, 337184, 118585, 431766, 398307, 57328, 334494, 148238,
    230640, 310961, 227072, 416754, 352362, 426420, 209932, 87307, 145960, 207064, 344771, 271777,
    148283, 319735, 361297, 417858, 355719, 118996, 282164, 338295, 36974, 352528, 393022, 402069,
    172251, 224390, 377351, 396927, 296294, 119072, 87929, 166094, 248389, 224537, 236202, 20947,
    224559, 51301, 430003, 388457, 163479, 413969, 245252, 386721, 384569, 88128, 164911, 88159,
    7107, 418791, 362918, 258747, 291819, 7134, 166886, 372013, 296493, 309821, 119423, 245268,
    88311, 45634, 178469, 231222, 428718, 75470, 154329, 245413, 253311, 253651, 417920, 58270,
    271812, 167871, 275197, 75564, 108590, 75603, 355952, 369319, 318330, 345130, 385530, 395237,
    21403, 88649, 7576, 172666, 389994, 245480, 283493, 44438, 360240, 315365, 58537, 278409,
    423623, 407885, 214561, 245589, 384671, 401407, 214635, 257040, 406741, 245616, 178878,
    345280, 380686, 58857, 358553, 227359, 423733, 328152, 415766, 402425, 197004, 386788, 380711,
    119955, 165187, 356149, 33195, 408376, 403353, 296843, 99230, 374991, 260338, 162615, 22390,
    215004, 275798, 33331, 347239, 59217, 387297, 231798, 366059, 356234, 424622, 349906, 24739,
    126778, 301275, 424953, 257783, 174771, 146332, 121881, 24832, 429388, 307947, 280004, 134453,
    24892, 259148, 92001, 303508, 169342, 253469, 92116, 141505, 374089, 134538, 351407, 418517,
    42160, 379297, 318920, 297995, 42275, 403832, 405220, 299912, 375699, 373714, 388815, 232820,
    403912, 386974, 373311, 396326, 301420, 60883, 292100, 60908, 308215, 410634, 281356, 122326,
    368233, 411754, 374612, 259030, 204557, 308234, 162855, 246871, 220012, 146674, 111157,
    204692, 135158, 278983, 308404, 386015, 290740, 258216, 319076, 279825, 405610, 386412,
    351467, 298458, 370547, 402352, 326991, 93249, 93278, 252636, 390465, 389680, 370590, 330767,
    277548, 399551, 337061, 239309, 425969, 397444, 243113, 329467, 205017, 122719, 403996,
    277712, 26261, 359547, 26302, 258321, 233445, 329529, 234969, 423906, 227956, 208638, 353738,
    78608, 100573, 247925, 100583, 205340, 426449, 205345, 157678, 142709]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 1, 2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 1, 2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [49212, 266316, 37530, 34334, 69, 127252, 26702, 43557, 10009, 26678, 78777, 208499, 111504,
    9994, 10149, 136210, 44568, 94380, 37542, 10084, 26844, 100791, 27003, 123080, 298992, 147104,
    100662, 300212, 106967, 94341, 260734, 473, 103029, 316017, 293747, 299029, 150289, 109484,
    310151, 634, 254, 109291, 317566, 94190, 27325, 10368, 280334, 236290, 115713, 28013, 149901,
    37998, 178927, 104332, 269887, 115710, 150456, 180319, 272142, 38955, 150372, 80036, 248802,
    28147, 27126, 111565, 150327, 272270, 36031, 1722, 179237, 80259, 280310, 52750, 28513, 27944,
    150830, 115826, 70649, 220391, 199706, 327148, 43054, 12144, 29278, 63685, 158953, 169505,
    261133, 35319, 243770, 10617, 108755, 112548, 180445, 340034, 409997, 123563, 82862, 54271,
    163991, 84381, 247748, 236184, 248928, 70765, 272041, 29248, 35936, 1472, 158032, 158089,
    70855, 28567, 95527, 39623, 169239, 49994, 27963, 211666, 266937, 14767, 310867, 378296,
    13741, 261342, 28850, 177335, 400867, 243716, 29625, 272651, 109735, 267049, 147313, 304077,
    301609, 142293, 158673, 158347, 212453, 303234, 127603, 194174, 222997, 168660, 109878, 65661,
    242455, 85172, 152868, 212648, 322252, 16152, 233839, 38068, 315066, 64761, 42727, 64797,
    195353, 266478, 36014, 70996, 272429, 326657, 159024, 159065, 335531, 136742, 83046, 96568,
    153089, 39789, 130040, 29881, 140277, 140296, 304084, 12596, 242427, 35390, 262313, 16470,
    140643, 14364, 218252, 102003, 212300, 212483, 130746, 130765, 131820, 316147, 319475, 143966,
    299543, 102159, 153273, 65480, 187172, 239886, 73793, 270411, 4505, 197668, 321297, 344139,
    113363, 55909, 17128, 284906, 295056, 288228, 338275, 322364, 51081, 261752, 98220, 346287,
    132390, 102270, 212661, 181562, 15951, 144365, 153514, 424253, 132565, 98298, 111689, 50314,
    41265, 162383, 63800, 63666, 322843, 137645, 35801, 50391, 212709, 68800, 189949, 350937,
    74138, 165891, 56256, 167660, 47374, 20678, 187847, 330043, 431526, 197311, 128058, 349228,
    75172, 154180, 51328, 278368, 340151, 405973, 259447, 154464, 202827, 254213, 41798, 310392,
    325103, 325115, 346415, 33234, 183852, 155088, 89576, 363210, 215085, 391032, 284253, 282029,
    134703, 246744, 227632, 350068, 322166, 425625, 265814, 52324, 402349, 135507, 303564, 149793,
    388885, 382610, 377230, 207975, 220037, 317295, 168323, 157650, 157725]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 3, 4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [39, 260649, 301585, 62, 298922, 205598, 45165, 64536, 317088, 103083, 125511, 42936, 10401,
    69996, 100695, 94278, 45347, 79063, 37580, 26803, 10295, 168407, 28469, 28083, 124436, 460,
    94935, 39192, 34845, 139027, 260859, 272408, 250186, 300383, 348664, 49336, 53854, 129934,
    193502, 300563, 39547, 42874, 11526, 29301, 222182, 299381, 71729, 67194, 303178, 242317,
    136598, 201725, 327271, 29921, 118020, 143299, 189827, 116980, 85580, 420883, 362777, 381937,
    32638, 292989, 311336, 227335, 414191, 88302, 345024, 352829, 373696, 25255, 406357, 265787,
    106806, 185573, 160633]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 7, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [62, 298922, 205598, 38806, 34517, 317088, 42936, 139831, 333721, 103083, 208645, 10401, 79063,
    80583, 320052, 100695, 94278, 28083, 330906, 70275, 10295, 460, 61607, 28469, 70234, 80857,
    94935, 34845, 193494, 222182, 70359, 189269, 1961, 300383, 241125, 348664, 4924, 247143,
    113531, 330399, 124436, 175715, 49336, 64873, 261023, 129934, 11998, 53880, 300563, 206232,
    199751, 39551, 284656, 35305, 109427, 116195, 253964, 299381, 235737, 206590, 123651, 242317,
    136598, 201725, 158703, 327271, 167148, 29921, 118020, 40226, 282698, 190143, 116980, 117067,
    15475, 294832, 351089, 186038, 140991, 84035, 65732, 229617, 5243, 313146, 381937, 292989,
    88302, 345024, 88572, 407303, 391013, 148891, 351362, 106806, 290762, 176799, 242765, 419181,
    217213, 52466, 185573, 139280]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 5, 8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [48, 45165, 298922, 48810, 64536, 34517, 45200, 125511, 287244, 69996, 103083, 42936, 139831,
    333721, 94278, 128571, 39192, 11436, 64146, 34845, 28469, 28083, 208820, 109427, 38995,
    261023, 80452, 42874, 28578, 272408, 250186, 1961, 272612, 348664, 35691, 247143, 72743,
    175715, 26711, 139027, 28320, 168451, 161516, 193502, 11998, 290018, 140017, 300563, 123247,
    39551, 70359, 35305, 12785, 116195, 211762, 299381, 339657, 162069, 286186, 67186, 150073,
    303178, 209206, 136776, 327271, 167148, 29921, 181360, 83260, 117653, 320656, 66558, 116980,
    159335, 15475, 62336, 218352, 55255, 312165, 233939, 208538, 98281, 177474, 84035, 317812,
    65732, 31903, 85580, 259588, 420883, 362777, 362796, 306313, 227335, 414191, 88572, 245511,
    111492, 246519, 174900, 342721, 373696, 25255, 406357, 265787, 176799, 160633, 413856]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 7, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [279241, 63179, 64536, 34517, 142036, 79411, 42936, 333721, 103054, 100695, 103083, 69835,
    10544, 79953, 281567, 80378, 189269, 330910, 201725, 175715, 26711, 261023, 28320, 80452,
    28578, 70359, 272408, 250186, 1961, 300383, 4924, 113531, 31903, 72743, 64873, 11998, 123247,
    199751, 39551, 35305, 12785, 116195, 299381, 286186, 150073, 72067, 242317, 16450, 179077,
    40796, 167148, 29921, 107432, 40226, 223423, 66558, 50897, 65219, 15475, 62336, 218352,
    369547, 312165, 170538, 98281, 64248, 294694, 140991, 381653, 317812, 127670, 378428, 381899,
    259588, 362796, 381937, 357608, 306313, 227335, 88572, 7551, 245511, 256998, 323924, 306548,
    415452, 111492, 407303, 246519, 373696, 265787, 290762, 401849, 359553, 391120, 176799,
    242765, 217213, 160633]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 5, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [49212, 266316, 34334, 26702, 43557, 26678, 78777, 9994, 208509, 111504, 160682, 10149, 44568,
    63179, 124436, 37542, 26844, 100791, 103054, 27003, 100695, 68310, 10368, 26725, 399, 281567,
    178927, 333721, 79411, 42936, 310151, 150289, 109484, 187412, 52673, 27126, 272142, 175715,
    94190, 27517, 280320, 10503, 317566, 208744, 27325, 261023, 1722, 149901, 79117, 287357,
    94601, 125774, 150456, 80259, 409793, 79953, 124895, 61607, 1472, 209413, 142189, 180326,
    206232, 95254, 80452, 198475, 53921, 473, 80583, 28567, 70359, 330906, 150566, 70665, 44594,
    299318, 30730, 39551, 158953, 35305, 180445, 340044, 228351, 250242, 43054, 304077, 272041,
    64873, 129981, 63685, 147439, 261133, 1961, 71263, 84381, 243716, 242928, 242317, 96645,
    71480, 42727, 268227, 11998, 150780, 28366, 52865, 199751, 80378, 112548, 266937, 12785,
    299347, 378298, 299381, 81265, 125792, 400867, 29625, 335531, 40689, 83046, 267049, 248928,
    261249, 371279, 206590, 180648, 158339, 52754, 46447, 303234, 149187, 194174, 262078, 236832,
    218352, 109878, 4850, 51081, 4924, 152868, 62412, 322252, 113531, 143683, 233974, 38064,
    72722, 68800, 66630, 150128, 12178, 35411, 28209, 53986, 140304, 28350, 1302, 36010, 70996,
    272171, 169239, 200091, 81873, 253964, 2723, 136742, 153089, 200334, 217684, 149945, 123651,
    29873, 301629, 164253, 158695, 304695, 262313, 179077, 131660, 218242, 247195, 212237, 131727,
    14422, 190346, 163188, 83260, 17907, 212300, 212482, 72402, 394216, 316147, 40226, 53096,
    143966, 299543, 281037, 164596, 153273, 252791, 229564, 117023, 270411, 15475, 294832, 117824,
    321297, 113363, 369567, 284906, 17152, 261699, 310260, 36712, 261752, 85172, 17325, 170538,
    102270, 212648, 212661, 294662, 47095, 56154, 140991, 181743, 137645, 46226, 5189, 189949,
    350937, 74138, 56256, 167660, 47370, 20559, 362762, 187847, 269078, 381937, 281107, 431526,
    357608, 417110, 427814, 313604, 296507, 429440, 428703, 415300, 415825, 425847, 306407,
    259447, 245511, 406009, 306472, 202827, 47460, 172794, 179268, 323924, 310392, 427461, 126717,
    376586, 387430, 106393, 8088, 363210, 391034, 156699, 246519, 284253, 253438, 371038, 363535,
    413820, 148449, 257912, 400585, 227632, 226065, 350068, 233004, 265814, 314711, 290762,
    350143, 279031, 401853, 222370, 343035, 176799, 207920, 210570, 350196, 242765, 217213,
    228956, 314782, 363795, 236014, 317295]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [37530, 62, 69, 127252, 78932, 205598, 38806, 10090, 94380, 123080, 298992, 100751, 100662, 634,
    94022, 10401, 94341, 94359, 147104, 115713, 299029, 37998, 111565, 150372, 80036, 27444,
    201021, 10295, 460, 79063, 103029, 236290, 29278, 179237, 169505, 70275, 116691, 38955,
    115860, 150830, 36031, 222182, 220391, 189269, 158334, 243770, 80857, 69856, 269887, 94935,
    34845, 280310, 29248, 44038, 233645, 12144, 27944, 158089, 53796, 163877, 112561, 70855,
    409997, 14767, 36233, 261342, 241133, 301609, 201725, 209204, 242455, 247143, 260734, 70765,
    28320, 28513, 53880, 158270, 1799, 199706, 70234, 2574, 54271, 163991, 196161, 235737, 142293,
    136598, 35390, 143154, 140643, 14364, 101966, 102159, 117067, 270951, 65661, 235562, 338275,
    322364, 15668, 351089, 368900, 144365, 55404, 98298, 50314, 233839, 63666, 35801, 206175,
    340102, 243369, 330043, 224469, 154180, 88302, 51328, 88572, 405973, 415454, 325115, 346415,
    407303, 361780, 246744, 425625, 106806, 52324, 402349, 135507, 337134, 337149, 266274]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 3, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [69662, 127252, 279241, 69730, 78932, 66924, 38806, 100770, 45718, 10090, 45170, 43787, 103017,
    136226, 79063, 236378, 39520, 298992, 34942, 126950, 233593, 94341, 94359, 10295, 37714,
    114846, 282289, 100751, 123100, 42752, 169454, 220391, 189269, 70275, 139882, 279564, 94935,
    634, 200944, 260734, 52639, 27944, 49116, 53439, 1344, 29248, 112561, 70855, 36233, 405392,
    123577, 101756, 261342, 241133, 201725, 209204, 72190, 14364, 78980, 70765, 123183, 28320,
    163877, 28386, 158270, 49725, 293890, 222182, 1220, 123135, 101234, 2574, 196161, 235737,
    142232, 143154, 212216, 317769, 83384, 102159, 117067, 270949, 3286, 45557, 140484, 235562,
    218119, 338274, 15668, 240508, 17358, 15976, 226526, 136880, 334364, 144488, 299309, 378428,
    206175, 340102, 247217, 5292, 62072, 259588, 58021, 88302, 67778, 21340, 88572, 192105,
    361493, 347070, 306548, 47529, 306653, 407303, 361780, 52270, 265787, 106846, 395504, 425953,
    405296, 337134, 277748, 337149]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 1, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [37530, 69, 127252, 279241, 69730, 64536, 10084, 94380, 69835, 103083, 298992, 27347, 300212,
    634, 114846, 142036, 100662, 293747, 123080, 37712, 36031, 115713, 282289, 94341, 111565,
    150372, 235294, 80036, 299029, 233597, 11480, 27944, 29278, 179237, 116689, 38955, 103029,
    69856, 26711, 269887, 12193, 220391, 169505, 189269, 1951, 280310, 68478, 129965, 158089,
    70855, 310867, 163991, 272612, 301609, 201725, 40796, 167148, 62336, 31903, 72743, 260734,
    70765, 95494, 28320, 28513, 35097, 95527, 1799, 70649, 199706, 409997, 35319, 2574, 261342,
    142293, 212453, 14364, 273028, 223423, 4503, 3286, 247200, 168660, 65661, 218119, 338275,
    322364, 369547, 312165, 17354, 144365, 98281, 294694, 98298, 16152, 233839, 378428, 159595,
    74578, 180766, 259588, 330043, 224469, 349228, 119362, 51328, 340151, 347070, 306548, 415452,
    325103, 325115, 407303, 246744, 319054, 265787, 93094, 402349, 135507, 303581, 337134, 157725]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 3, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [37530, 48801, 279241, 69730, 66924, 157852, 26769, 69835, 103017, 43787, 27347, 114846, 125125,
    39520, 111565, 235294, 282289, 299006, 94359, 150280, 34942, 148644, 169454, 299029, 100751,
    124463, 42752, 208139, 80036, 37712, 139876, 279564, 123080, 260734, 69856, 169505, 189269,
    103029, 136308, 129965, 70855, 242128, 116689, 78980, 26865, 1344, 97323, 70617, 37894,
    125230, 241133, 84561, 62336, 46517, 223524, 28320, 233645, 101596, 163877, 49725, 293890,
    11512, 1799, 123135, 80791, 35319, 405392, 123577, 101756, 14153, 244219, 67455, 131579,
    40796, 101966, 212216, 322615, 143300, 125899, 15338, 270949, 3286, 247200, 168666, 140484,
    218119, 338274, 15668, 369547, 177443, 294694, 136880, 16152, 250567, 31903, 378428, 16323,
    159595, 72743, 247217, 5292, 62072, 74578, 259588, 87782, 110626, 36997, 380435, 245189,
    32694, 119362, 347070, 360682, 173172, 407303, 141503, 47966, 319054, 265787, 377496, 395504,
    428390, 93094, 34115, 329475, 157558]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 1, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [266316, 37530, 34334, 48, 69, 43557, 10009, 127252, 78777, 160682, 37542, 208509, 43615, 10149,
    44568, 64536, 94380, 335, 169437, 123080, 10084, 142036, 69835, 103083, 108744, 27003, 69996,
    100662, 49296, 100749, 10452, 103054, 10368, 49254, 111565, 260734, 210864, 34754, 45891,
    235669, 333721, 168400, 1720, 293456, 272142, 103029, 243167, 253599, 129876, 299029, 233597,
    634, 109291, 70196, 316017, 129841, 42936, 175715, 250109, 269887, 11480, 36031, 285698, 577,
    280310, 280320, 287244, 29278, 115713, 128554, 49501, 271486, 27170, 38955, 26711, 11436,
    289970, 61616, 261023, 104443, 123247, 179237, 150456, 281583, 222502, 147213, 79715, 150845,
    158089, 80452, 27963, 70649, 142743, 80036, 330910, 473, 69856, 108364, 28320, 27944, 11998,
    266479, 39551, 208820, 46004, 169505, 70359, 35305, 35319, 326657, 43054, 164028, 68478, 1472,
    140304, 28350, 43682, 1445, 95527, 39623, 1799, 79987, 199706, 189644, 376061, 140092, 180445,
    250186, 12785, 310867, 151416, 12824, 54271, 84381, 211811, 67186, 109735, 335531, 248928,
    72251, 16488, 273028, 70765, 272041, 64761, 290990, 161516, 35097, 70957, 195353, 52865,
    229059, 1212, 12160, 272169, 95550, 53911, 104483, 138745, 107301, 221450, 382672, 189962,
    143014, 46726, 190330, 82840, 211736, 303671, 322488, 80772, 409997, 378296, 128777, 13737,
    400867, 159024, 339657, 162069, 150073, 267049, 12465, 147313, 335588, 142293, 158347, 303234,
    116836, 16470, 40796, 137078, 167148, 143863, 43143, 273067, 153186, 127603, 143966, 223423,
    127663, 41097, 309104, 321297, 62336, 168660, 109878, 138846, 343442, 17325, 152869, 208538,
    15951, 144365, 262393, 294694, 140525, 65723, 226961, 381653, 50314, 31903, 233839, 95461,
    29248, 139345, 321874, 104755, 11512, 107265, 303958, 269978, 205906, 63341, 112914, 81052,
    64143, 243629, 239749, 228167, 222734, 193528, 325014, 39710, 299381, 250282, 286186, 40763,
    83046, 72067, 39789, 206570, 130224, 330791, 164253, 273007, 310893, 40153, 16450, 73247,
    218252, 270136, 113127, 241239, 131791, 17903, 17907, 212300, 212483, 107432, 386714, 343690,
    241064, 384847, 43179, 96840, 84653, 176151, 320656, 85665, 16756, 170363, 300525, 310486,
    31369, 73793, 158767, 4505, 49007, 4540, 15475, 242182, 236895, 344139, 201313, 55909, 315094,
    188547, 288228, 218119, 179613, 301987, 322364, 162349, 36712, 261752, 144256, 369547, 312165,
    17354, 83878, 117158, 147826, 181562, 15964, 29160, 98281, 64248, 132565, 142434, 111689,
    337399, 322252, 186062, 261469, 127670, 3602, 137645, 68781, 378428, 141040, 286996, 330395,
    72743, 74138, 56256, 85958, 321459, 404912, 310543, 418677, 250906, 230129, 149475, 431943,
    378864, 354201, 322039, 191001, 327535, 408686, 18743, 256198, 335846, 400799, 6208, 251187,
    110562, 57352, 242058, 32373, 167660, 381899, 362796, 361666, 153724, 352559, 330043, 431526,
    153866, 197983, 431480, 368713, 75172, 227335, 430520, 180062, 355932, 278368, 21189, 347893,
    7551, 340153, 21483, 88696, 245511, 336133, 207348, 291885, 186116, 224885, 348193, 415452,
    325115, 22181, 111492, 346415, 396173, 108624, 407303, 155088, 8228, 215085, 297807, 280832,
    385872, 246519, 284253, 330664, 141503, 431292, 372386, 373696, 246744, 227632, 240249,
    319054, 377124, 265787, 265814, 409526, 402349, 303564, 391120, 176799, 141933, 308784,
    160633, 413856, 157725]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [49212, 45165, 48810, 26702, 26678, 136210, 298992, 9994, 26844, 100791, 125511, 94190, 10617,
    115826, 43792, 80259, 139831, 70000, 109484, 27714, 158953, 53428, 139340, 49913, 150830,
    42874, 248802, 45200, 178927, 94341, 107183, 106967, 150372, 150327, 52750, 139027, 35955,
    63685, 71030, 39552, 28578, 29625, 28924, 272651, 243770, 35691, 55255, 4924, 242455, 64146,
    64797, 1099, 168451, 140017, 112548, 28715, 169239, 177019, 1961, 116195, 211762, 272612,
    261342, 177335, 72063, 136742, 130040, 29921, 291658, 130765, 194174, 66558, 153273, 239887,
    113363, 338275, 51081, 233939, 84035, 128058, 306313, 414191, 348428, 41798, 361779, 24786,
    174900, 342721, 350068, 138643, 207975, 300076, 168323, 168336, 157650]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-5, 7, 8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [49212, 45165, 26702, 26678, 100695, 69730, 298992, 26844, 279241, 100791, 48159, 139827, 94190,
    109484, 80259, 255604, 26725, 26865, 27714, 28665, 80378, 158953, 124895, 178927, 282289,
    35955, 235294, 198475, 63179, 150372, 129965, 64797, 180326, 63685, 79953, 28567, 243716,
    243770, 4924, 64146, 52750, 64873, 1099, 168451, 320590, 112548, 1951, 177023, 1961, 272612,
    261342, 148994, 147624, 292503, 130040, 179077, 14364, 195325, 194174, 66558, 252791, 270411,
    113363, 338275, 102270, 56474, 14638, 140991, 350937, 112898, 180766, 150128, 198268, 381937,
    281107, 349228, 119362, 376512, 89081, 89099, 361779, 363210, 371038, 401849, 319182, 207975,
    168336, 157650]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-5, 5, 8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [9949]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-7, 7, 8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [9949]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-7, 5, 8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [49212, 37530, 43557, 279241, 160682, 208509, 78777, 44568, 63179, 10149, 64536, 69730, 69835,
    335, 157852, 103054, 26844, 43787, 139060, 63585, 114846, 100695, 299006, 42752, 124463,
    26865, 10452, 48159, 178927, 26711, 281567, 103029, 79411, 49296, 333721, 27347, 10576,
    299029, 233597, 108744, 280310, 168400, 42936, 175715, 27517, 272284, 52673, 208139, 123080,
    187412, 280320, 221989, 158079, 70463, 285661, 125125, 282289, 279286, 360375, 124895, 80289,
    100749, 79107, 97323, 179237, 198475, 80036, 37894, 100950, 260734, 69856, 129965, 235294,
    70359, 149901, 142185, 169505, 49522, 409793, 10311, 70665, 12193, 44659, 158089, 28117,
    70617, 79953, 35305, 200334, 108364, 290990, 112548, 49725, 36031, 1951, 168562, 68478, 44594,
    42727, 268237, 64873, 53986, 123247, 180326, 39551, 80378, 168470, 123216, 80452, 49949,
    27963, 116689, 12785, 271505, 344052, 43054, 286186, 261249, 72204, 35421, 261023, 28320,
    38109, 142167, 161516, 321874, 35097, 1302, 11998, 195353, 101596, 266479, 112317, 272169,
    80791, 200091, 35319, 1961, 378298, 128777, 272612, 222631, 243716, 103682, 150073, 73051,
    17784, 73064, 12515, 149945, 292503, 169953, 164253, 52764, 40796, 137078, 167148, 273028,
    239685, 163447, 84561, 102078, 125899, 124763, 55064, 272937, 15475, 62336, 247200, 4924,
    138846, 178205, 98281, 113531, 31903, 223524, 117345, 1099, 140304, 320590, 43682, 1425, 1521,
    52886, 206232, 11512, 208207, 1799, 169239, 177023, 123563, 82862, 299381, 272737, 159024,
    12465, 228211, 208263, 371279, 217684, 142281, 123651, 200379, 317659, 273007, 147635, 131579,
    40153, 116836, 179077, 218252, 16525, 73316, 281673, 195325, 17907, 273067, 153186, 127308,
    143300, 316157, 125865, 40226, 131857, 250668, 223423, 165872, 279657, 139108, 72484, 56358,
    236834, 281037, 300525, 105532, 82671, 140809, 344123, 294792, 167495, 278012, 337879, 15338,
    152516, 31319, 304510, 252791, 83600, 72591, 73832, 4540, 309104, 3286, 36607, 212576, 335647,
    291709, 344168, 218119, 338274, 301987, 98147, 115166, 209336, 356821, 187815, 369547, 187143,
    361657, 343442, 17325, 312165, 83878, 117158, 85822, 288138, 147851, 85320, 294694, 142434,
    239916, 218155, 16152, 85423, 127670, 3600, 137645, 110365, 223068, 378428, 50334, 193834,
    118169, 233982, 44342, 228076, 5189, 159595, 72743, 108109, 350937, 74138, 247217, 74578,
    180766, 167660, 259588, 248339, 87782, 198268, 110626, 153724, 245189, 355829, 281107, 431526,
    197983, 417110, 393061, 358285, 255479, 119362, 373762, 227335, 75450, 379944, 88493, 355932,
    21233, 296606, 420968, 386065, 364985, 245511, 306472, 172794, 347070, 360682, 306548, 368749,
    89081, 89099, 348027, 58922, 318397, 173172, 396173, 332765, 7952, 225022, 125069, 426834,
    245717, 407303, 8228, 231850, 386309, 379688, 77708, 276960, 299845, 354129, 377487, 141503,
    371038, 363535, 47941, 403858, 240924, 252375, 392513, 240249, 52097, 314564, 285396, 232974,
    366746, 111170, 319054, 359146, 319057, 265787, 234862, 265851, 395504, 279031, 428390, 93094,
    401849, 222370, 176799, 277615, 228956, 236014, 271270, 111251, 286643, 239470, 157558,
    308784, 157585]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 1, 4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [266316, 34334, 111504, 26702, 127252, 94380, 142036, 27003, 66924, 37542, 10084, 68310, 103083,
    100662, 34754, 253599, 111565, 109484, 1722, 222502, 27126, 272142, 27325, 26725, 115713,
    123135, 208744, 38955, 27944, 63685, 70649, 80259, 235436, 79886, 326657, 14799, 473, 272041,
    79715, 196090, 261137, 104834, 405392, 339657, 269675, 335531, 304077, 335588, 158347, 16488,
    4850, 29248, 209413, 129981, 229059, 199706, 2574, 250654, 354746, 84381, 162069, 270086,
    40689, 72067, 31039, 65355, 242317, 54580, 142293, 212300, 65529, 117023, 270403, 117824,
    321297, 344139, 168660, 105736, 335409, 322364, 36712, 261752, 144256, 109925, 152868, 136880,
    233839, 337911, 150128, 407128, 330043, 431480, 368713, 88182, 428703, 340153, 186116, 387430,
    214981, 183837, 363210, 280832, 269372, 284253, 297887, 148449, 373696, 246744, 227632,
    350068, 377124, 265814, 402349, 391120, 26128, 284497, 157725]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-5, 3, 8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [266316, 48801, 68979, 26702, 111504, 195203, 26769, 103017, 37542, 66924, 279564, 68310, 69908,
    49564, 150280, 26725, 27325, 10368, 136308, 129981, 222502, 272142, 148644, 139916, 123135,
    473, 109484, 39520, 70649, 27126, 38955, 195800, 10503, 247080, 272041, 80583, 150845, 150780,
    293890, 147439, 197544, 405392, 286956, 188321, 269675, 241133, 304079, 158339, 268634, 30167,
    4850, 62412, 94601, 158399, 209413, 124599, 1505, 229059, 112296, 235436, 30817, 72928, 84381,
    40689, 312849, 376079, 80841, 67455, 65355, 301629, 71480, 400923, 151621, 261964, 143903,
    212482, 149187, 162238, 270403, 3279, 31464, 46517, 168666, 105736, 82726, 218104, 322364,
    348688, 261752, 401998, 152868, 212648, 177443, 261814, 136880, 31854, 181743, 150128, 362762,
    357608, 428703, 67778, 7623, 364703, 387430, 363210, 284253, 148451, 47966, 227632, 377496,
    290762, 146830, 321970, 26128, 284497, 239449, 317295]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-5, 1, 8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [9949]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-7, 3, 8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [48801, 124422, 68979, 103017, 195203, 94408, 66924, 10084, 94023, 279564, 69792, 236, 100768,
    150280, 180295, 69908, 43792, 148644, 95314, 279575, 108774, 80324, 79886, 10368, 26725,
    10503, 281583, 220122, 139916, 11649, 195800, 293837, 129981, 115949, 197548, 198333, 123135,
    335588, 136308, 150845, 124599, 63273, 112296, 293890, 95669, 28417, 151416, 405392, 286956,
    211811, 339657, 162069, 3279, 62412, 144542, 38955, 29248, 158399, 209413, 1505, 123527,
    169218, 112570, 250654, 261540, 68647, 125743, 267053, 376079, 80841, 101885, 96645, 71480,
    400923, 309006, 177060, 151621, 261964, 17944, 319474, 116525, 162238, 65529, 166363, 125986,
    113346, 30167, 46517, 168666, 105736, 82726, 218104, 322364, 144256, 401998, 206770, 261814,
    31854, 98348, 206209, 97294, 362762, 379933, 404314, 274965, 380549, 183204, 67778, 313713,
    51366, 67860, 254431, 7623, 336133, 7875, 348212, 59165, 89637, 185051, 142561, 425762, 47966,
    69214, 122422, 61072, 290729, 377496, 66192, 279057, 26128, 239449]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-7, 1, 8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [49212, 26658, 66318, 195203, 160682, 205412, 235248, 103017, 69730, 66924, 63179, 103054,
    94408, 196410, 37653, 205431, 38791, 500, 279564, 136226, 42548, 94173, 45170, 79100, 42752,
    157859, 150280, 439, 26725, 106995, 114846, 78980, 64650, 208645, 38943, 340517, 193352,
    69954, 124463, 108744, 260734, 45782, 127354, 69908, 282289, 123100, 79117, 79166, 10368,
    187412, 169454, 79432, 10822, 210933, 272318, 94509, 100890, 27347, 115539, 94945, 346699,
    280320, 10503, 375973, 115587, 160781, 10626, 205472, 27902, 272384, 169482, 136308, 321379,
    114887, 169529, 34989, 111316, 45977, 109385, 158054, 11886, 388258, 45994, 269960, 319323,
    221067, 285661, 161353, 27586, 10452, 198473, 197544, 35164, 37894, 361589, 49564, 64735,
    299006, 10311, 129981, 139345, 53909, 139916, 46025, 409793, 168478, 260893, 123135, 95138,
    123527, 39171, 70665, 44594, 48607, 287245, 80521, 209413, 104429, 290990, 38109, 163829,
    39650, 28282, 28417, 112511, 39520, 150845, 43682, 195351, 163877, 11512, 43902, 35396, 80542,
    97323, 125705, 1425, 28117, 169218, 299081, 127412, 240988, 101562, 136410, 101596, 158404,
    80452, 103382, 227840, 37969, 222182, 1553, 299318, 199751, 49725, 63303, 49949, 64873, 95012,
    71639, 123577, 252843, 319435, 116281, 142232, 268227, 80497, 150954, 1099, 293890, 71149,
    116212, 405392, 123594, 267952, 126072, 243716, 96335, 351042, 226580, 40689, 312849, 227809,
    81487, 67465, 140355, 71480, 130264, 317659, 340044, 211757, 127518, 116167, 43020, 12785,
    185793, 346539, 104656, 291645, 67371, 346247, 28843, 28853, 344060, 72928, 272752, 82090,
    103656, 81410, 380995, 299463, 103682, 301806, 241133, 139043, 267049, 244219, 153089, 208263,
    116772, 39786, 242928, 96594, 72204, 286830, 271505, 112978, 200977, 13754, 255391, 81922,
    101180, 351855, 50486, 116304, 268175, 311516, 2223, 311130, 198560, 127800, 62281, 381625,
    161920, 65327, 188133, 46374, 13246, 97612, 200334, 164182, 80841, 206570, 335571, 12515,
    67455, 149187, 42924, 348516, 131876, 125899, 4188, 170836, 162238, 262089, 140809, 31301,
    125910, 55124, 270403, 151803, 3286, 262134, 247214, 335647, 198749, 304885, 30182, 161006,
    236281, 233924, 291709, 110240, 344168, 44327, 212596, 220177, 313020, 331720, 189921, 138827,
    61979, 267175, 181743, 137645, 262256, 378428, 152050, 201471, 124798, 206833, 5659, 108105,
    247219, 223524, 62072, 74578, 117345, 50000, 30817, 223537, 185779, 127775, 367334, 176958,
    54428, 151361, 84398, 136742, 164253, 228235, 153107, 287897, 218252, 168593, 212216, 112729,
    95972, 327373, 273036, 101978, 29941, 170274, 170290, 322615, 17935, 341133, 386714, 143300,
    53063, 316157, 73394, 56318, 229927, 82607, 167470, 226665, 262352, 65061, 347853, 236674,
    116525, 198714, 223428, 50839, 236834, 281037, 102172, 127663, 16824, 55064, 229523, 137316,
    139484, 166363, 230038, 161594, 137414, 229538, 252791, 267884, 175963, 5500, 159391, 17004,
    117041, 241389, 46990, 44900, 159456, 55206, 144083, 62336, 51041, 194283, 168666, 107529,
    83689, 177969, 152639, 66601, 84999, 140484, 309164, 36648, 159518, 338274, 194294, 310260,
    66862, 55271, 181551, 177443, 62412, 117171, 116555, 228289, 206770, 205787, 291622, 47095,
    131296, 331708, 136880, 112845, 97116, 56222, 162369, 98348, 63800, 260104, 31899, 223068,
    3629, 152047, 82772, 5092, 128956, 131410, 312942, 17708, 62021, 362204, 101516, 273648,
    223504, 248254, 354842, 56256, 97277, 54384, 242153, 304277, 400923, 147635, 152234, 294504,
    40153, 170750, 286678]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [195689, 164502, 96690, 179077, 179468, 261948, 44883, 14422, 190346, 83260, 365445, 212506,
    317769, 65370, 73382, 348067, 160990, 404040, 189812, 142355, 73528, 326650, 278012, 260296,
    153317, 407638, 357829, 180994, 181683, 117023, 161982, 140849, 67549, 218395, 261699, 429400,
    294885, 108850, 4924, 240508, 319416, 113440, 187815, 85172, 280169, 399644, 325800, 105160,
    401998, 131230, 31683, 170538, 175841, 212781, 15964, 143601, 132529, 255993, 132581, 304616,
    140991, 244170, 256018, 195441, 193834, 327079, 325923, 110626, 263602, 214220, 87856, 74807,
    119072, 426917, 74816, 393036, 296367, 323578, 163479, 153927, 162518, 75072, 228636, 172396,
    88128, 330203, 358331, 162540, 172450, 372013, 58021, 306261, 161111, 245268, 380549, 343996,
    372867, 119519, 253290, 183224, 355054, 428704, 75425, 358414, 398873, 408143, 177106, 110754,
    332495, 154344, 346110, 317152, 286306, 313741, 296606, 420968, 119648, 346379, 172664,
    401336, 389992, 334272, 332513, 283493, 172688, 364985, 154480, 176406, 7704, 58493, 172756,
    374947, 306476, 401387, 245530, 364251, 360655, 384931, 412130, 275341, 425878, 428025,
    214561, 336271, 415432, 404421, 22022, 257073, 347109, 202994, 231652, 345312, 372950, 257137,
    382109, 386781, 291434, 119955, 99206, 356149, 173172, 275649, 403357, 245667, 338901, 89337,
    283664, 260135, 349304, 390989, 59175, 249857, 376648, 33335, 366059, 352932, 352951, 358564,
    259334, 391032, 120261, 347270, 386309, 245866, 286404, 426658, 114513, 309975, 406209,
    421189, 364855, 353054, 340269, 23110, 76506, 59525, 424455, 303421, 163506, 215488, 325416,
    241654, 418469, 23229, 394886, 192634, 238345, 398369, 120942, 23330, 320366, 241718, 402932,
    410372, 194958, 402954, 369225, 285872, 413701, 194996, 269274, 215687, 62699, 428115, 378519,
    276302, 297272, 336597, 417307, 276379, 376794, 222222, 431197, 328724, 184457, 358799,
    328815, 168791, 108668, 68035, 311946, 69192, 392891, 162796, 99893, 265027, 372383, 247568,
    414568, 348339, 24338, 405212, 99958, 339590, 307781, 68132, 329082, 329092, 358900, 257725,
    349902, 271355, 168148, 391405, 246557, 77673, 156751, 392113, 366572, 259138, 92001, 302462,
    77892, 371038, 363478, 374089, 124873, 280663, 42160, 258953, 387963, 92319, 303534, 321923,
    424515, 405220, 397351, 408231, 149723, 388815, 78221, 246693, 299936, 232837, 78317, 335463,
    382489, 287880, 314564, 134818, 324671, 260502, 156971, 415570, 160290, 396531, 219953, 60898,
    122284, 370429, 185254, 419367, 64315, 25444, 319936, 106733, 285921, 428063, 92682, 216958,
    204694, 122422, 52209, 25622, 350353, 359645, 25634, 157143, 100235, 407425, 233134, 319076,
    169357, 233167, 106846, 102947, 314711, 138977, 138511, 62917, 290762, 277456, 320544, 93071,
    428390, 366932, 93094, 370547, 330741, 334430, 395666, 208616, 382590, 330763, 239279, 330933,
    350778, 354375, 233310, 277615, 382998, 243117, 228956, 329475, 122824, 324912, 236127,
    430077, 363795, 359547, 388939, 258321, 141933, 48445, 175575, 285409, 354636, 239470, 93766,
    247925, 354945, 389111, 254311, 266259, 308804, 157585, 169156, 175684, 175702]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [111272, 52536, 34358, 37542, 48801, 69662, 78781, 9986, 279241, 124436, 48114, 26769, 157852,
    106979, 111504, 26702, 26984, 53439, 150246, 61587, 178927, 34942, 285985, 157828, 94359,
    279879, 100695, 27517, 208139, 69996, 45871, 163749, 10853, 247080, 243552, 27126, 272142,
    123078, 43787, 193444, 333721, 303887, 27670, 49116, 473, 42642, 169239, 35305, 266457,
    287357, 94601, 71062, 80213, 52604, 375419, 39509, 70359, 100751, 35824, 11998, 150780, 28366,
    49933, 205857, 1220, 150693, 269923, 27325, 115759, 147439, 124895, 101234, 128590, 101213,
    279575, 28386, 67005, 199786, 39646, 149901, 80793, 315014, 124666, 286215, 54952, 35673,
    80583, 28209, 272429, 79981, 3721, 81129, 310865, 179324, 320612, 71968, 14153, 371271,
    149945, 229661, 158239, 321874, 140304, 147221, 180326, 206232, 95254, 208207, 158923, 280982,
    299355, 151276, 378298, 299381, 209070, 222813, 320644, 71263, 54323, 28933, 221373, 13211,
    96549, 261249, 217684, 301629, 331077, 158347, 52754, 189357, 280808, 268634, 163188, 233758,
    304324, 351910, 16747, 72502, 218119, 209674, 15876, 17358, 152868, 190276, 346298, 16011,
    226526, 31827, 252968, 357496, 150128, 1344, 35411, 261023, 53986, 49614, 63685, 36010,
    112548, 11046, 140330, 272171, 200091, 261133, 266937, 243701, 282729, 228095, 194037, 81918,
    125792, 304214, 62299, 322008, 151557, 123651, 237088, 131660, 14364, 44244, 72347, 72402,
    83305, 107469, 311616, 50774, 96844, 123759, 44300, 152459, 218314, 344123, 56388, 5444,
    69237, 291035, 170871, 357811, 30023, 4479, 151736, 218352, 196632, 222072, 29067, 3322,
    284906, 176183, 170489, 159502, 98098, 209651, 3469, 62367, 348529, 261752, 393434, 181145,
    322625, 343442, 17325, 273684, 125001, 56154, 179623, 143639, 50334, 244191, 46226, 193856,
    350937, 152114, 5292, 167633, 208326, 417858, 224327, 214111, 162397, 362762, 396927, 74846,
    357608, 230997, 88028, 421117, 352640, 387749, 341716, 416072, 166886, 422887, 275254, 192105,
    390051, 414319, 306535, 387430, 33195, 154918, 106393, 313881, 408376, 203298, 159920, 407303,
    361780, 257235, 42096, 424482, 403011, 429388, 77757, 77791, 377487, 78019, 412420, 47966,
    319934, 342816, 430655, 366623, 232917, 204631, 415584, 52270, 233004, 265787, 377496, 330706,
    401831, 222370, 160543, 93134, 165797, 321970, 252626, 402540, 242765, 284482, 314782, 284497,
    242825, 147068, 359680, 326416]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [26678, 48160, 208509, 260682, 180176, 69848, 243486, 10090, 123054, 100770, 208666, 175715,
    260669, 10394, 161263, 128514, 28436, 10420, 68310, 150525, 94830, 399, 111567, 112113,
    139882, 68230, 315972, 312789, 61607, 34568, 64070, 220347, 37714, 80289, 161439, 235272,
    163042, 52639, 209204, 93990, 94935, 68396, 208744, 100791, 95317, 123183, 70724, 70996,
    36233, 200944, 67350, 178105, 136678, 136760, 371565, 302532, 201725, 36712, 64512, 64778,
    294006, 12313, 1472, 35086, 1121, 30730, 95273, 70855, 49988, 70327, 330906, 43996, 317645,
    71413, 167366, 143154, 46447, 17834, 273312, 322752, 16561, 126135, 292957, 66572, 16867,
    270417, 31278, 132236, 235562, 83838, 17333, 212648, 179420, 211143, 110312, 208236, 261881,
    233816, 294980, 147580, 233974, 50376, 66630, 259588, 214181, 224390, 281107, 431526, 409913,
    110806, 99168, 418916, 284253, 238577, 141505, 281336, 375928, 252534, 366746, 395504, 176799,
    207920, 359321, 157558, 229005, 375232]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [66, 34342, 37521, 48160, 180176, 243486, 270374, 100770, 311016, 94188, 10420, 61607, 26974,
    163042, 334, 26885, 94324, 399, 112113, 125637, 169505, 189222, 10297, 235392, 242128, 299952,
    30969, 128504, 161263, 111567, 26865, 79386, 161334, 220347, 299029, 377297, 136587, 139299,
    299063, 35086, 193494, 266480, 80289, 161439, 71117, 339650, 130454, 148644, 27806, 52639,
    300231, 10793, 95317, 123183, 1408, 1121, 189549, 70724, 303710, 35268, 68396, 64393, 282493,
    36233, 200944, 178105, 136678, 80889, 201725, 108983, 16495, 322703, 93990, 294006, 158399,
    115948, 95273, 129909, 49988, 80178, 303058, 284801, 36222, 28806, 317645, 71413, 158671,
    168919, 167366, 143752, 143154, 17835, 273312, 96677, 96729, 126135, 16867, 270431, 82726,
    235562, 36712, 36731, 83838, 334605, 164413, 211143, 17527, 50314, 51170, 63666, 30585, 16280,
    168960, 87792, 323465, 303659, 371182, 224605, 416460, 409913, 360682, 110806, 403697, 287728,
    375928, 134916, 252534, 111777, 146723, 176799, 207920, 363783, 26422, 61507]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [66, 43557, 208509, 260682, 69848, 10149, 44568, 68979, 260669, 175715, 157915, 68230, 63585,
    28436, 10297, 100950, 399, 49292, 312789, 10422, 68310, 69856, 64070, 169505, 123063, 315972,
    61607, 79411, 37712, 242128, 139876, 235272, 94188, 93990, 148644, 299029, 80289, 26865,
    281600, 123183, 70617, 80036, 136581, 64512, 103029, 129965, 70996, 12259, 222502, 28206,
    178105, 84532, 84561, 46517, 290032, 64778, 12313, 64172, 158399, 1121, 43944, 49988, 64393,
    70327, 252823, 189139, 84381, 136760, 371565, 302532, 81551, 304079, 46447, 17834, 273312,
    322752, 123380, 299266, 17952, 110163, 270417, 31278, 126290, 362175, 132236, 82726, 98147,
    209336, 369547, 236931, 109903, 17333, 109914, 212648, 179420, 110312, 239916, 137599, 304983,
    31854, 294980, 16323, 124571, 167660, 259588, 36974, 393022, 281107, 32694, 417110, 7623,
    347070, 296843, 235851, 92234, 319054, 176705, 265851, 395504, 146830, 298458, 431953, 176799,
    277712, 157558, 266274]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [66, 37521, 48160, 208509, 260682, 101052, 100768, 311016, 68979, 10483, 10420, 157915, 27136,
    163042, 68230, 26974, 43616, 267, 94188, 139876, 299063, 125637, 10297, 312789, 112113,
    235392, 150521, 169505, 242128, 100950, 128620, 161334, 68396, 377297, 136581, 26865, 148644,
    48159, 139299, 300231, 198629, 299029, 80289, 161439, 223639, 27806, 123183, 189549, 70617,
    61814, 282493, 36233, 378064, 158671, 96651, 84532, 218104, 209336, 109903, 304983, 93990,
    97311, 158399, 150749, 300285, 95273, 129909, 163774, 49988, 303058, 284801, 136678, 81551,
    80889, 167366, 143752, 46447, 17835, 96729, 123380, 299264, 45527, 31278, 49839, 309024,
    197505, 36712, 236931, 109914, 83878, 110312, 239916, 17527, 31854, 51170, 110365, 30585,
    16323, 206209, 66626, 393022, 323465, 303659, 281107, 32694, 416460, 306569, 110806, 275897,
    92234, 416728, 324703, 134916, 111777, 146723, 395504, 176799, 26424, 226407, 61507, 157558,
    375232]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [111272, 52536, 66, 34358, 37521, 48160, 37542, 48801, 48221, 69662, 78781, 279243, 124436,
    9986, 112090, 26769, 157852, 311016, 26702, 100768, 26984, 53439, 61587, 94188, 10420, 94324,
    26974, 27136, 42527, 93990, 112113, 27325, 26865, 80277, 267, 169505, 163749, 247080, 45871,
    163042, 34678, 259219, 27670, 123078, 473, 157828, 79386, 193446, 125637, 189222, 160745,
    35305, 100695, 126936, 300231, 322455, 52604, 63718, 27126, 139299, 235392, 27851, 222250,
    242128, 272142, 10297, 293174, 375999, 299063, 42642, 375419, 377297, 49366, 27806, 268218,
    150749, 193494, 129909, 68396, 161439, 303058, 315014, 116456, 101213, 28209, 161334, 35268,
    299029, 339650, 81551, 149945, 178045, 140304, 70747, 320644, 236108, 84352, 14153, 158671,
    168919, 54954, 35673, 80889, 116435, 258502, 123183, 115759, 97311, 1279, 261023, 44659,
    28322, 61780, 189549, 70724, 95273, 272429, 49956, 1220, 80793, 282493, 284801, 178085,
    299355, 255621, 222813, 340931, 113055, 136678, 71962, 35647, 221373, 71968, 13211, 152201,
    291354, 301629, 108983, 96651, 52764, 16495, 96729, 299264, 233758, 83425, 84715, 72502,
    197505, 209674, 190482, 190272, 239916, 17527, 252968, 193856, 5292, 150128, 272041, 1344,
    142166, 53990, 123261, 125789, 208207, 205849, 254908, 243709, 250609, 104816, 101308, 250624,
    96291, 28806, 151433, 194037, 81918, 209070, 67116, 54323, 201172, 40125, 206597, 143752,
    211920, 17835, 189357, 131660, 73284, 16556, 170305, 72402, 126135, 107469, 180972, 50782,
    123759, 212011, 4252, 152459, 69237, 294819, 291035, 357811, 49837, 3200, 125941, 261632,
    113334, 142411, 83666, 196632, 3323, 411337, 3469, 18046, 36712, 393432, 36731, 105775,
    181145, 40401, 15876, 29131, 343442, 17325, 273684, 164413, 125001, 97093, 303303, 109955,
    16092, 50314, 67597, 51170, 63666, 85458, 137657, 223473, 363975, 131458, 30585, 3656, 5255,
    303086, 167633, 208326, 87792, 323465, 303659, 74846, 227214, 224605, 352640, 341716, 416460,
    338471, 227321, 192105, 306535, 51466, 306569, 318379, 231713, 275706, 75702, 347951, 22584,
    59301, 348241, 403011, 342529, 403697, 77791, 188020, 287728, 257872, 416728, 324703, 134916,
    298180, 52270, 161175, 308386, 146723, 377496, 330710, 108254, 160543, 321978, 330732, 93188,
    252636, 26009, 148584, 242794, 363783, 226407, 61507, 147068, 205326]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [34342, 193314, 270374, 243486, 266337, 179060, 69996, 107791, 27517, 10483, 26885, 108721,
    161263, 147439, 111344, 268030, 178927, 111867, 220347, 101234, 100751, 128504, 111567,
    150977, 80178, 71117, 52639, 10793, 35086, 150830, 124895, 80289, 167276, 178097, 229661,
    200359, 280808, 31655, 31827, 322703, 111504, 43787, 11244, 49572, 158239, 279575, 70811,
    150780, 180326, 115948, 79981, 28134, 169239, 361611, 149901, 200091, 280982, 81129, 36222,
    36233, 228095, 317645, 322008, 261249, 107387, 96677, 82583, 5376, 273410, 218314, 16867,
    344123, 56388, 181072, 152597, 170095, 218104, 309058, 181523, 226693, 143639, 311675, 129360,
    387150, 417858, 371182, 397754, 202867, 172884, 348353, 106393, 423753, 313881, 8010, 407303,
    375928, 62836, 252534, 176681, 165797, 359553, 176799]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [267839, 34509, 128469, 34342, 193314, 270374, 9961, 101052, 179060, 69996, 10483, 205391,
    26885, 268030, 178927, 42936, 161263, 104091, 94104, 37675, 111567, 11231, 150977, 111867,
    111504, 128504, 39116, 52639, 10793, 95475, 72795, 359964, 167276, 130178, 200359, 11244,
    45218, 104542, 158209, 35086, 279571, 70811, 150830, 36038, 28134, 81129, 36222, 36233,
    186354, 161442, 376117, 261249, 5376, 212027, 17963, 181072, 152597, 170095, 181704, 421681,
    281107, 371182, 98996, 306191, 326045, 348353, 240231, 298031, 375916, 293417, 62836, 252534,
    176681, 425643, 52358, 239197, 165797]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [208509, 106979, 101052, 266337, 43616, 208139, 69996, 27517, 150246, 10483, 178927, 68979,
    308884, 39509, 279879, 321874, 80289, 101238, 36233, 43787, 48159, 35824, 30714, 169239,
    49988, 124895, 359964, 130178, 229661, 200359, 280808, 109903, 31827, 304983, 158239, 279575,
    124607, 180326, 79981, 149901, 81129, 67131, 348642, 96349, 261249, 331077, 107387, 84532,
    163188, 244245, 45527, 83414, 50892, 218314, 344123, 268395, 152597, 218104, 15722, 209336,
    348529, 110312, 62494, 31854, 143639, 73953, 250576, 110365, 144556, 16323, 152114, 206209,
    417858, 162397, 281107, 98996, 414319, 326045, 106393, 313881, 386820, 407303, 391013, 377487,
    298031, 78093, 375928, 253863, 233004, 377139, 395504, 165797, 62936, 176799, 165952, 26424,
    425006, 326416, 375232]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [34340, 9961, 193314, 43554, 101052, 266337, 516, 205391, 260904, 69996, 10483, 42936, 107791,
    27517, 268030, 49315, 39116, 35896, 34954, 10793, 70912, 150977, 111867, 361611, 266395,
    45218, 35824, 30714, 169239, 359964, 196515, 167276, 378064, 130178, 229661, 109903, 322703,
    43787, 48159, 279575, 124607, 70811, 150830, 180326, 111851, 108872, 80394, 63701, 72795,
    49988, 124895, 149901, 200958, 186354, 348642, 2705, 161450, 96349, 243773, 261249, 63754,
    331077, 107387, 84532, 163188, 185967, 105471, 5376, 83414, 237124, 344123, 181492, 222072,
    280529, 152597, 170095, 218104, 152844, 181704, 304983, 147562, 311675, 250576, 129360,
    110365, 285442, 206209, 340683, 421681, 281107, 98996, 306191, 388485, 58416, 414319, 326045,
    348100, 407303, 377487, 240231, 298031, 78093, 375928, 395504, 425643, 239197, 62936, 165952]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [111272, 66, 48801, 208509, 48114, 279241, 78781, 157852, 106979, 26769, 101052, 260682, 68979,
    94023, 44568, 150246, 26984, 175715, 69792, 125125, 178927, 68230, 10422, 315972, 123063,
    103029, 10336, 26711, 100695, 48159, 279879, 26865, 208139, 142068, 27517, 109364, 157915,
    150521, 169505, 26908, 27806, 11220, 69996, 43787, 10853, 195800, 79411, 333725, 94188,
    193444, 243552, 317577, 189127, 360375, 378785, 63585, 312789, 70359, 189269, 158079, 229294,
    61609, 266459, 12259, 235294, 269923, 242128, 377297, 28206, 93990, 148644, 70617, 35305,
    124895, 100950, 49933, 210922, 80213, 299029, 64687, 129965, 39509, 129985, 189549, 67005,
    198629, 27963, 149901, 304214, 12313, 299063, 140304, 112296, 176006, 222602, 223639, 35824,
    150729, 11140, 44659, 321874, 279575, 124599, 11998, 151070, 36010, 61814, 208207, 199786,
    158921, 79981, 292296, 299381, 348642, 13184, 315014, 211557, 136581, 331077, 35421, 142167,
    63273, 49614, 300285, 180326, 266479, 108872, 80378, 43944, 123261, 272169, 280361, 169239,
    49988, 261133, 177023, 72837, 282729, 378296, 158475, 67388, 117420, 96349, 211811, 13882,
    71968, 378064, 376079, 101885, 81551, 229661, 304079, 123651, 52754, 280808, 137078, 123380,
    84532, 190371, 84620, 56358, 110163, 344123, 250509, 46517, 309024, 131105, 55983, 218104,
    209336, 138846, 153445, 290032, 31827, 304983, 110365, 74121, 64172, 42727, 158399, 261023,
    320590, 150780, 150874, 52886, 29283, 112548, 61733, 95637, 200091, 28787, 2595, 368893,
    346709, 29599, 340635, 71263, 125792, 351893, 201172, 261249, 292503, 116443, 258502, 233723,
    131579, 46447, 17834, 83078, 40796, 44225, 45513, 389148, 73316, 278135, 83305, 97824, 102078,
    304330, 125865, 17944, 319383, 45527, 354420, 136832, 55005, 351928, 17952, 4264, 152457,
    300525, 218314, 50933, 144028, 294792, 55108, 31278, 65527, 152516, 31319, 4479, 83600, 72591,
    3238, 367389, 4540, 15475, 3279, 31448, 198383, 126290, 212576, 131021, 131049, 29067, 3331,
    102218, 304905, 273517, 201367, 98147, 83787, 348688, 348529, 393432, 322625, 236931, 109903,
    97005, 343442, 17325, 17333, 109914, 83878, 29160, 294662, 125001, 190308, 144376, 110312,
    98281, 369277, 244142, 226518, 144402, 85331, 239916, 320727, 62494, 261466, 31854, 16152,
    152995, 85484, 170594, 16323, 30671, 5279, 262285, 350937, 74138, 206209, 97294, 180766,
    178422, 259588, 36974, 214111, 393022, 162397, 362762, 380435, 355829, 281107, 389922, 413734,
    391722, 32694, 416426, 323592, 396975, 393061, 358285, 274965, 172353, 166886, 422887, 255200,
    355894, 67778, 355952, 231364, 386065, 408261, 245511, 7623, 269208, 47484, 347070, 426132,
    406741, 282158, 110827, 348027, 415766, 154918, 408376, 162615, 407303, 424482, 429388,
    299845, 253469, 377487, 92234, 284314, 298031, 47966, 392513, 285359, 240249, 396326, 301420,
    269477, 318984, 290684, 333369, 162882, 52270, 381159, 319057, 265787, 371096, 176705, 377496,
    395504, 377163, 146830, 385352, 298458, 66192, 390465, 430050, 176799, 334441, 122682, 233317,
    359270, 350809, 205113, 389700, 277712, 359746, 286643, 239449, 375229, 43507, 157558, 266274,
    375232, 165833]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [52536, 43557, 69835, 37542, 124436, 63067, 10149, 260669, 26702, 69848, 235272, 34942, 94432,
    10984, 285985, 49292, 473, 157828, 281604, 3721, 125230, 27126, 69856, 70327, 259368, 27325,
    247080, 150749, 28436, 272142, 139299, 109484, 303887, 272284, 64778, 80583, 123193, 206232,
    272429, 147439, 259244, 80791, 299355, 103619, 178105, 103701, 302532, 81512, 268634, 218015,
    4850, 357496, 287357, 108364, 104443, 123247, 268101, 1799, 205857, 291320, 112643, 252823,
    266937, 179324, 12845, 222631, 28933, 2037, 14153, 248004, 268181, 143752, 116836, 131660,
    101966, 167148, 261964, 84561, 299266, 127462, 16747, 167495, 383532, 357819, 3322, 315031,
    105736, 83729, 137507, 152868, 294694, 179623, 294980, 144542, 107574, 124571, 5292, 150128,
    417858, 167660, 87782, 231003, 417110, 341716, 192105, 306535, 427461, 318397, 348212, 363210,
    356487, 141503, 204631, 366746, 233004, 222370, 321970, 314782]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [52536, 34358, 124436, 37542, 48160, 311016, 43616, 61587, 69848, 26702, 100768, 34942, 10483,
    26974, 68282, 400343, 10297, 247080, 42642, 125230, 27126, 272142, 285985, 473, 125637, 70327,
    49116, 139299, 150749, 28209, 68396, 291320, 108774, 375419, 50135, 206597, 27325, 205698,
    272429, 28715, 80793, 80800, 299355, 103619, 54323, 243773, 72090, 302532, 315605, 268634,
    242460, 104443, 70724, 205857, 3721, 303058, 112643, 357335, 81129, 377552, 284801, 67131,
    2705, 74318, 28933, 14153, 248914, 266758, 167366, 143752, 131660, 177060, 14364, 83125,
    261964, 299264, 5444, 69237, 294819, 357819, 30023, 36605, 196632, 153439, 152868, 17527,
    294980, 113553, 150128, 323465, 74846, 381952, 230997, 98996, 352640, 341716, 416460, 396983,
    192105, 259860, 337544, 306569, 427461, 348212, 386820, 431982, 405292, 289789, 324701,
    204631, 146723, 317452, 321970, 405649, 414713, 314782, 106928]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [43557, 78862, 69835, 260669, 63067, 104060, 69848, 100768, 335, 235272, 267992, 139060, 10084,
    49292, 281583, 94432, 52916, 69856, 39551, 112570, 108774, 11440, 79886, 285985, 157828,
    303887, 259368, 266661, 180295, 11458, 37849, 272284, 53881, 3721, 70327, 259244, 37833,
    80800, 281604, 64778, 108364, 11121, 44677, 123193, 123247, 112317, 2705, 243773, 73051,
    302532, 81512, 31100, 167495, 261814, 357496, 139299, 95314, 101578, 101071, 268101, 70724,
    1799, 205857, 310865, 179324, 12845, 128777, 222813, 222631, 68647, 125743, 299472, 266758,
    143752, 177060, 101966, 167148, 261964, 218015, 84561, 299266, 127462, 212010, 126201, 105532,
    351946, 322019, 65578, 36605, 105736, 83729, 137507, 163254, 144256, 312165, 117158, 294694,
    117224, 96090, 144542, 107574, 167660, 379933, 404314, 417110, 198405, 183204, 75470, 51366,
    7875, 318397, 348212, 8228, 89637, 185051, 292001, 141503, 92167, 379297, 425762, 52097,
    69214, 252400, 419125, 366746, 61072, 290729, 222370, 279057, 26128, 277657]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [9945]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [52536, 66, 34358, 34340, 37521, 48801, 48221, 48164, 78781, 48114, 26702, 279241, 10071, 26769,
    157852, 101052, 311016, 94023, 10233, 94188, 100768, 43616, 68979, 10483, 26908, 61587, 42936,
    26974, 142068, 61609, 10336, 150246, 157828, 27118, 93990, 10297, 248820, 68282, 199531,
    11220, 27517, 189105, 42652, 266372, 27126, 26865, 68263, 400343, 150521, 169505, 327120,
    79584, 259219, 163042, 300261, 80277, 69996, 43787, 10713, 300231, 128620, 299063, 385130,
    193444, 27806, 42709, 125637, 161334, 260904, 300246, 158169, 79762, 69898, 48159, 139299,
    35896, 241188, 195818, 124607, 229059, 169239, 180295, 52604, 377297, 125230, 168393, 35824,
    44659, 150749, 123193, 189549, 28715, 39343, 242128, 101238, 27325, 148644, 70912, 142167,
    279575, 180326, 112296, 68396, 49988, 365056, 299029, 124895, 149901, 169752, 315014, 81551,
    206597, 97311, 1279, 158399, 150874, 112548, 11046, 268465, 61814, 1220, 166011, 303058,
    320644, 161450, 113055, 54323, 177368, 116361, 261224, 14153, 73051, 270812, 168919, 130178,
    35673, 331077, 96651, 31100, 309024, 304595, 242460, 35421, 11672, 150708, 53782, 115935,
    104443, 147221, 147421, 300285, 108872, 123261, 95273, 125789, 272429, 176006, 11803, 80800,
    284801, 299347, 255621, 222813, 346709, 2705, 96349, 95580, 205948, 247103, 61900, 222832,
    96466, 186926, 13102, 159122, 292881, 288178, 29709, 54452, 13211, 201172, 243773, 101885,
    152205, 80889, 52764, 137078, 84532, 299264, 233758, 280135, 45527, 50782, 84715, 117757,
    55108, 69237, 3331, 102218, 153343, 188543, 218104, 209674, 18046, 348688, 209336, 138846,
    304983, 17527, 31854, 85845, 73953, 129513, 302675, 63666, 363975, 285442, 30585, 273645,
    350937, 74138, 150129, 64172, 70907, 80378, 70724, 66977, 54037, 81796, 81151, 282729, 151433,
    377314, 209070, 67131, 348642, 159075, 208892, 268278, 299215, 96414, 201047, 13969, 113065,
    35352, 293242, 236553, 313066, 29717, 95838, 164130, 54514, 261249, 259190, 233723, 143752,
    211920, 46447, 116809, 170777, 131660, 177060, 14364, 180891, 170305, 163646, 143285, 226912,
    127619, 125865, 237124, 53100, 97913, 3119, 74466, 127474, 50892, 84732, 98031, 162259,
    344123, 294792, 252878, 162279, 164277, 294819, 304807, 49837, 317703, 125933, 125941, 368318,
    233783, 63423, 102199, 196632, 29067, 3323, 209308, 143551, 273517, 201367, 85049, 15722,
    393432, 198767, 299568, 31651, 109903, 343442, 273684, 325060, 125001, 190314, 110312, 65257,
    142441, 62494, 261466, 67597, 105183, 171254, 252968, 110365, 223473, 144556, 302568, 131458,
    228076, 43322, 16323, 206209, 66626, 97294, 180766, 323465, 176222, 281107, 74846, 32694,
    381952, 312458, 98996, 358285, 341716, 416460, 231080, 7623, 192105, 165100, 417207, 259860,
    202932, 414319, 426132, 326045, 306569, 348100, 358553, 386820, 407303, 22584, 428086, 388590,
    128255, 302830, 59479, 238253, 358655, 400260, 289371, 422695, 347605, 361803, 366290, 192959,
    281860, 379277, 156065, 220999, 222174, 257547, 90996, 364034, 9617, 365244, 385018, 423545,
    292001, 279968, 100147, 91964, 377487, 78076, 298031, 257876, 405292, 289789, 134801, 253863,
    324701, 377025, 318984, 298180, 359046, 52270, 381159, 387010, 146723, 371096, 333463, 377496,
    377139, 138554, 62936, 66192, 93188, 26009, 176799, 248548, 350809, 266097, 165952, 363783,
    325585, 390485, 26424, 61507, 106928]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [111272, 9961, 37542, 69662, 178927, 260682, 10420, 26984, 208509, 53439, 26711, 123078, 107787,
    247080, 27536, 375419, 285985, 103029, 136282, 101213, 321874, 46701, 70359, 100695, 312789,
    64891, 269923, 100950, 106979, 235392, 115759, 39509, 28209, 11998, 70617, 205849, 339650,
    71968, 280808, 34954, 49366, 140304, 52886, 29283, 111851, 79981, 177023, 254908, 97546,
    252860, 136678, 378064, 229661, 292503, 223639, 17835, 83414, 72502, 291035, 357811, 4479,
    131049, 348529, 36712, 17325, 144314, 83878, 152868, 143639, 117922, 322854, 208326, 162397,
    166886, 378740, 51466, 347951, 354502, 92234, 416728, 78436, 265787, 385352, 165797, 321978,
    207931, 375229, 43507]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [111272, 9961, 43554, 37542, 69662, 112090, 10420, 9986, 26984, 53439, 205391, 123078, 178045,
    268218, 375419, 52916, 107791, 10324, 247080, 136282, 101213, 100784, 94008, 45218, 193494,
    35133, 222250, 100695, 516, 42527, 129719, 112113, 49366, 375999, 235392, 80094, 35188, 30714,
    28209, 64891, 72795, 196515, 340931, 339650, 221373, 272664, 280808, 16495, 185967, 34954,
    79715, 261023, 140304, 29283, 111851, 63701, 205849, 254908, 81918, 54343, 136678, 35647,
    378064, 63754, 229661, 292499, 107387, 17835, 189357, 107469, 83414, 72502, 291035, 113335,
    164322, 411337, 152597, 311675, 340683, 352640, 388485, 58416, 395306, 397016, 378740, 51466,
    318379, 347951, 363147, 278760, 240231, 78093, 308386, 207931, 205326]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [9945]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [9945]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,7,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,5,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,7,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,5,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,3,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,3,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,1,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,3,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,1,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,1,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,7,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,5,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,7,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,5,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,3,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,3,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,1,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,3,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,1,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,1,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-1,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-3,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-1,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-3,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-1,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-5,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-7,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-5,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-7,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-3,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-1,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-3,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-1,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-3,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-1,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-5,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-7,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-5,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-7,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-3,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,7,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,5,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,7,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,5,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,3,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,3,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,1,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,3,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,1,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,1,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (3,0,1) (-5,7,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (3,0,1) (-5,5,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (3,0,1) (-7,7,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (3,0,1) (-7,5,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,3,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (3,0,1) (-5,3,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (3,0,1) (-5,1,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (3,0,1) (-7,3,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (3,0,1) (-7,1,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,1,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-1,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-3,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-1,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-3,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-1,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-5,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-7,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-5,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-7,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-3,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (3,0,1) (-5,-1,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (3,0,1) (-5,-3,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (3,0,1) (-7,-1,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (3,0,1) (-7,-3,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-1,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (3,0,1) (-5,-5,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (3,0,1) (-5,-7,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (3,0,1) (-7,-5,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (3,0,1) (-7,-7,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,-3,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (3,0,1) (0,0,1) (1,1,0) R06.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (3,0,1) (0,0,1) (1,1,0) R06.union 0 :=
  done0

end Sun273568.Quad.Geo8.R06.PosZ

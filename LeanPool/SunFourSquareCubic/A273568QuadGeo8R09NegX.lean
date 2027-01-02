/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R09Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R09.NegX
/-- Packed bitset 0 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask0 : Nat := sunMask% [
  "80f04ffffff2e2f36080f14fa0f445cff445bffb54c0ff4f8ff04ffffffaaaf2f080f06f82f14898f844d4",
  "f44191f150c4f04198fcfd93f15cc4f6fa88f8dc89f8c080f060f0f04008f44226fff01ff46c46f44f00f4",
  "4755f5502ffe4cc8fdc539f75ffffff22af660f0f66f42f54898f444d4f4411ff551f4f54108f4edd7f55c",
  "44f64220f4440ff4c000f674fff44226f266f6fe7aeafae222f27f22f667f6ff622ffa66fff26f23f26fff",
  "fff22af36222ff7a22f36f3aff66f6f66222f26667fff32bf2eb33f3fe66f67ffffffaa3ff6222f2e2f2f2",
  "69f0f06ff6fa78f0f06cf0f06af0fc6cf4f46ffffb6cf0f06ff3f2fffffff8f8f478f0f268f2f16ffffffc",
  "fefceaf0f068f4f06dfdf4e9fbf9fcf4f66af4f068fbffeef2f2e9f9f17024ff5226ff7104ff5024ff5f04",
  "ff56cffff57fff54f4ff5505fffffffff00eff5004ff7806ff5f1cff5cdeffd0f4ff5064ff550cffdd9fff",
  "5c44ff5204ff5007ff5004ff70f4ffdf00f06326fa7f22fa6000f06200f4f444f4602ffa6ffffffd01f16f",
  "fffff44cf4ea22f26822f1601af266d4f46fa2f26155f975fcf4effffffc44fe6a00f06201f06111f172f3",
  "f26208ff5a27fa7200f24e88fac200f6464cf6423ffa4654f64723f26ffffff208f24200ff6af2ff465cfe",
  "46d4f64a23f26bddfbdb88facb13f35ef4f643f2f24601f26afffae2f4f24g144/222f27aaefaf222f37aa",
  "ffaf26af67666f6722ffa7f66f67727f27ffffff22af272f3f27a2fff733ff276f6f67223f376f6f2ffeef",
  "efffffffe66f77abafaf623fa7222f27afafaf444f04666fa7444f04440f04f60f4444cf4446ffa4cc8f8c",
  "54df64ffffff448f245d1f17d53f154d8f046f7f66440f04ffffff568f2cd53f1def6f74ec8f8f641f2444",
  "0f06cfcfac400f0f226fa7444ff4020f04280f45cfcffc0fffa4ff2f26f41f04ffffff66ef66020f26f0ff",
  "1401af044f6f44800ff4044f06ffffff913f15cc4f64200f040f1f04008f064f4f64f98f9f226fbf000f9f",
  "444fdfffffff6f6fff02ffbf4fffdf561f9ffffffff08fbf2f0f9f913f9f01af9fffffff100f9f15ffff11",
  "8f9f9f3f9fffffff20ff9f001f9f222fbf0f0f9f999f9dbfffbf9fdf9f999f9db99fddfddfdd9bffbddd9f",
  "9dd99f9dffffff999fff999f9f99fffdd9df9ddddfddg12/bbbfbf9fbf9ddddffdbfbf9d999f9d999f9f9f",
  "9fdd54ffc4777ff74f6fc4444fc5f66feeffffff46ffe4444ff45f5fe4ffffffeccfcc444fc6e6eff6f7ef",
  "f64d4fc5ffffff546fc476efeed77fffffffff644fc4445fcc444fce7fffc444ff4422ffa700ff040fff04",
  "20ff4444ff4513ffb55fff34f2ff26ffffff02ff0404ff06f0ff1421ff04cdfffc15ff0404ff2410ff0f91",
  "ff15e6ff6660ff14ffffff00ff0f0fff04444f4f226fe744ff44001f44200f45644f6c0affe66e2f66723f",
  "66ffffff0f8f44800f4fc46f56418f46ffffff000fc48f4f54148f4dd13f55e44f66319f55445f44988fce",
  "0f0f44088f862aefa7ffffff08df07388f464cff4e0affa66c8f06589f26ffffff088f0608cf07fcefdeaf",
  "afae4dcf46088f060cff961d9f1f9fbf17ccdf662a9f0f089f261d9f97ffffffff0fff266ff7f40ff4042f",
  "f4240ffc46fff406fffc55fff555fff4ffffff048ff4f54ff6ffffff45cfffffffff8f8ffc1fdff5148ffe",
  "fffffff4fff4240ff4041ff4262ff64f4ff446ff4566fff756ff45ffffff66ff4f56ff4f57fff546ff455f",
  "fff5ffffff46ff4546ff47e6ff774fff45cfffcd6fff45c6ff4556ff4dd7ff5fcfff7566ff6766ff4557ff",
  "574fff4dffffff227fa7446f44020f0f220f44c44f4466ffe4440f0cg12/488f0f200f16f02f141f9f04ff",
  "ffff001f841f5f351f8f0cffffffc44f64fffffff01f0f20af060f0f140a8f442aefa74ccf64199f15288f",
  "c6cccfcc0affa44cff04789f06ffffff088f040c8f068aeff4098f07ffffff088f0c0ccf8418cf0ff9bff7",
  "ffffff288fa409ff14088f074f8f84755f55777ffffdffdfffffff775ff5555f5557fff5555f5555fff5ff",
  "ffffd5df55d5dff7d57f55dddfdd5f5f57f77ff75f5ff5d5df5dd5ff55ff7f7ff55f5555ff555f5f57ffff",
  "ff208f8422efaf20ffc4a98f8da98fccffffff72ffa464cf84f29fc6ffffff308f9c24aff6ffffffa18f85",
  "fdcfc4af8f8d24cf84ffffffb1bf95f5dff520ffc4f09f84208f862f8f8cf0ff7cfffffff00f3cf80f3ff2",
  "6f7ef44f7df2fffcfffffff11ffdg13/44f7ffa2f3cf3af3efd5ffcf2ff3ef4ffbcf08f3df17f3df44f7cf",
  "00f3cf8bfbcfaafbeff0f3c464f446e7fefffffff4c4f44644f44ffffff47fff4fc4f46545f44ffffff44e",
  "f44444f46c46fdf55dfd5fdcffe44cf44554f44f4effcg12/ecdfcc445f44444f464f4fc48a9f8c666fe70",
  "00f0c010f0f200fc4444f4402ffa6440f26501f24ffffff008f04404f0e90ff140fcf044d4f4fffffffff4",
  "f04ffffff93ff1dc45f64210f04445f44000f060f0f04050f0c276fa7f54f44010f04a98fcc454f4407ffa",
  "4450f0c511f04ffffff298f04311f17833ff4ffffff4d5ff4210f4495ff15d18f4cffffffc54f7c755f554",
  "5dfc4810f064f0f04ffffff3f7fb70f0f040faf04af8ffccfcfcc4fffe44fff0c5f1f04ffffff1f8f041f1",
  "ff7af2f160f8f044fff460f0ff4ffffff1fff0cbf3f17cf4f64afff260f1f840f4f8f0f0f04222f2f226ff",
  "7222f26222f2662af67666fe622fff6ffffbf723f27ffffff22af26f22f2fa22f36ffffff6f6f66ffffff2",
  "66f2732affeb33f37f77f7f223f26223f262f2f262f2f26222f66aaefeff2affea22f66222f6f667f6676f",
  "fee6f2f7672bf67ffffff22af76223f67aeff76f3af666f6fe6222f66666f6632ef6fb37f77e66f66222f6",
  "6223f66232f662f2ff6"]

/-- Packed bitset 1 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask1 : Nat := sunMask% [
  "80f04ffffff2a2f26080f04f80f444cff441bffb54c0ff458ff04ffffff2aaf2f080f06f82f14098f044d4",
  "f44191f150c4f04188f0f993f15cc4f6fa88f8c889f8c080f060f0f04000f44226fe700ff44444f44f00f4",
  "4555f5502ffe4cc8fcc511f55ffffff22af660f0f46f02f54018f444d4f4411ff550f4f44108f4cd57f55c",
  "44f64200f4400ff44000f460fff44222f26666fe7aaafae222f26f22f66666f6622ffa666ff26723f26fff",
  "fff22af26222ff6a22f36f3aff66f6f66222f26266fff32af2eb33f37e66f66ffffff223ff6222f262f2f2",
  "68f0f06af6fa78f0f068f0f06af0f46cf4f46ffffa6cf0f06ff3f2fffffff8f8f068f0f068f2f16ffffffc",
  "fcfce8f0f068f4f06dfcf4e9fbf9fcf4f66af0f068f9ffeaf2f269f1f17004ff5226ff7004ff5004ff5f04",
  "ff544ffff57fff54f4ff5505fffffffff00cff5004ff7806ff5f1cff5cdcffd0f4ff5044ff510cffd917ff",
  "5c44ff5204ff5005ff5004ff70f4ff5f00f06226fa7f22f26000f06200f4f444f4602ffa6ffffff501f06f",
  "fffff44cf46222f26802f16018f064d4f46f22f26155f175fcf4effffffc44f66200f06001f06111f172f2",
  "f26200ff4226fa7200f24a88fac200f64644f6422ffa4644f64723f26ffffff208f24200ff6af2ff465cf6",
  "46d4f64222f26bddfbdb88facb13f35ef4f642f0f24201f24afffae2f0f24g144/222f27aaefaf222f27aa",
  "afaf222f67666f6722ffa7666f67723f27ffffff22af272f2f27a2fff723af276f6f67222f27266f27feef",
  "efffffffe66f67aaafaf223f27222f27afafaf440f04666fa7440f04440f04640f44444f4446ffa4cc8f8c",
  "545f44ffffff448f04551f17d53f15458f046f6f66440f04ffffff548f0cd53f15cf4f64ec8f8f441f0444",
  "0f06cf8f8c000f0f226fa7444ff4000f04200f44cccfcc0fffa4662f26501f04ffffff66ef66000f06f0ff",
  "14018f044d4f44000ff4044f04ffffff913f15c44f64200f040f1f04000f064f4f44f88f9f226fbf000f9f",
  "444fdfffffff666fff02ffbf4fff9f501f9ffffffff08f9f0f0f9f913f9f018f9fffffff000f9f155fff10",
  "8f9f9f3f9fffffff20ff9f001f9f222fbf0f0f9f999f9dbbffbf999f9d999f9db99fdddddfdd9bffbddd9f",
  "9dd99f9dffffff999ffd999f9f99bffd999f9ddddfddg12/bbbfbf99bf9ddddffdb99f9d999f9d999f9f9f",
  "9f9d44ffc4777ff74f4fc4444fc4666fe6ffffff46ffe4444fc45f5fc4ffffffcccfcc444fc6e66ff667ef",
  "e64d4fc4ffffff444fc476efeed57fdfffffff644fc4445fc4444fc64fffc444ff4422ffa700ff040fff04",
  "20ff4444ff4413ffb54fff0472ff26ffffff00ff0400ff06f0ff1401ff04cdfffc00ff0404ff0410ff0f91",
  "ff15e6ff6620ff04ffffff00ff0f0fff04444f4f226fe744ff44000f44200f44444f4402ffe4662f66723f",
  "66ffffff0f8f44000f4fc46f54018f44ffffff000f440f4f44108f4c913f55c44f64311f55445f44888fce",
  "0f0f44088f062aefa7ffffff088f06288f464ccf460affa64c8f06589f06ffffff088f06088f06ccefdeab",
  "afae4dcf46088f060ccf06199f1f99bf17cccf66288f0f089f06199f17ffffffff0fff266ff7f40ff4040f",
  "f4240ff444fff406fff455fff554fff4ffffff048ff4f40ff6ffffff45cfffffffff8c8ffc155ff5148ffc",
  "ffffffc4fff4240ff4041ff4262ff64f4ff446ff4566ffe746ff45ffffff66ff4f46ff4f57fff546ff4556",
  "fff5ffffff46ff4546ff47e6ff7747ff45cfffcd46ff4546ff4556ff4dd7ff55c6ff6566ff6746ff4557ff",
  "574fff45ffffff226fa7444f44000f0f200f44444f4446ffe4440f04g12/008f0f000f06f02f140f8f04ff",
  "ffff000f04155f151f8f0cffffffc44f64fffffff01f0f000f060f0f04088f042aefa74ccf44199f15288f",
  "44cccfcc0affa44cff04589f04ffffff088f04088f0688aff4098f04ffffff088f040ccf04188f0f99bff5",
  "ffffff288f04089f04088f060f8f04555f55777ff7dddfddffffff755f55555f5557fff5555f55555f55ff",
  "ffff55df55555ff7d57f55dddfdd5d5f55777f77555ff555df5dd57f55f77f77755f55555f55555f57ffff",
  "ff208f8422efa720ff84a88f8ca88fccffffff22ffa4648f84709f84ffffff208f84208ff6ffffff218f84",
  "6dcfc4af8f8c24cf84ffffffb1bf95f5dff520ff84f09f84208f862f8f84f0ff3cfffffff00f3cf00f3ff2",
  "2f7ef44f7cf2ffbcfffffff11ffdg13/44f7ef02f3cf3af3efd4f7cf2ff3ef4ff3cf08f3cf13f3df44f7cf",
  "00f3cf89fbcfaafbeff0f3c444f44666fe7ffffff444f44644f44ffffff46ffe4f44f44545f44ffffff44c",
  "f44444f46c46f5f55df55cdcffc444f44444f4454cffcg12/eccfcc445f44444f464f4f44888f8c666fe70",
  "00f04000f0f200f44444f4402ffa4440f04501f04ffffff008f04000f0680ff140f8f044d4f4fffffffff4",
  "f04ffffff913f15c44f64200f04445f44000f060f0f04010f04236fa7f54f44010f04a98fcc454f4403ffa",
  "4450f04511f04ffffff018f04111f17812ff4ffffff4d4ff4010f04155f15118f0cffffffc54f64755f554",
  "55f44010f060f0f04ffffff3f7fb70f0f040f0f04af8fcccfcfcc4fffe44fff045f1f04ffffff0f8f041f1",
  "ff78f2f140f8f044fff440f0ff4ffffff1fff0c9f3f15cf4f642fff260f1f040f0f0f0f0f04222f2f226fa",
  "7222f26222f26222f66666f6622ffa6ffbfbf723f26ffffff22af26f22f2fa22f36ffffff6f6f66ffffff2",
  "66f2632affeb33f37f77f77222f26223f262f2f262f2f26222f66aaefeff22f66222f66222f6f666f6666f",
  "fe6662f66723f66ffffff22af66222f66a2ff76f3af666f6f66222f66266f6632af6eb33f77e66f66222f6",
  "6223f66222f662f2ff6"]

/-- Packed bitset 2 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask2 : Nat := sunMask% [
  "80f04ffffff2e2f36080f14fa0f445cff445bffb54c0ff478ff04ffffff2aaf2f080f06f82f14098f044d4",
  "f44191f150c4f04198fcfd93f15cc4f6fa88f8dc89f8c080f060f0f04000f44226fff01ff46446f44f00f4",
  "4755f5502ffe4cc8fdc531f75ffffff22af660f0f66f42f54018f444d4f4411ff551f4f54108f4ed57f55c",
  "44f64220f4440ff4c000f674fff44226f266f6fe7aeafae222f27f22f667f6ff622ffa66fff26723f26fff",
  "fff22af36222ff7a22f36f3aff66f6f66222f26667fff32bf2eb33f3fe66f67ffffff223ff6222f2e2f2f2",
  "69f0f06ff6fa78f0f06cf0f06af0f46cf4f46ffffb6cf0f06ff3f2fffffff8f8f478f0f268f2f16ffffffc",
  "fefceaf0f068f4f06dfdf4e9fbf9fcf4f66af4f068fbffeef2f2e9f1f17024ff5226ff7104ff5024ff5f04",
  "ff564ffff57fff54f4ff5505fffffffff00eff5004ff7806ff5f1cff5cdeffd0f4ff5064ff550cffdd1fff",
  "5c44ff5204ff5007ff5004ff70f4ffdf00f06326fa7f22f26000f06200f4f444f4602ffa6ffffff501f16f",
  "fffff44cf4e222f26822f1601af266d4f46f22f26155f975fcf4effffffc44fe6200f06201f06111f172f3",
  "f26200ff5227fa7200f24e88fac200f64644f6423ffa4654f64723f26ffffff208f24200ff6af2ff465cf6",
  "46d4f64223f26bddfbdb88facb13f35ef4f643f2f24601f26afffae2f4f24g144/222f27aaefaf222f37aa",
  "ffaf262f67666f6722ffa7f66f67727f27ffffff22af272f3f27a2fff733ff276f6f67223f376f6f2ffeef",
  "efffffffe66f77abafaf623fa7222f27afafaf444f04666fa7444f04440f04f60f44444f4446ffa4cc8f8c",
  "545f64ffffff448f24551f17d53f15458f046f7f66440f04ffffff568f2cd53f1def6f74ec8f8f641f2444",
  "0f06cfcfac400f0f226fa7444ff4020f04200f45cfcffc0fffa4ff2f26f41f04ffffff66ef66020f26f0ff",
  "1401af044f6f44000ff4044f06ffffff913f15c44f64200f040f1f04000f064f4f64f98f9f226fbf000f9f",
  "444fdfffffff6f6fff02ffbf4fffdf561f9ffffffff08fbf2f0f9f913f9f01af9fffffff100f9f15ffff11",
  "8f9f9f3f9fffffff20ff9f001f9f222fbf0f0f9f999f9dbfffbf9fdf9f999f9db99fddfddfdd9bffbddd9f",
  "9dd99f9dffffff999fff999f9f99fffdd9df9ddddfddg12/bbbfbf9fbf9ddddffdbfbf9d999f9d999f9f9f",
  "9fdd54ffc4777ff74f6fc4444fc5f66feeffffff46ffe4444ff45f5fe4ffffffeccfcc444fc6e66ff6f7ef",
  "f64d4fc5ffffff546fc476efeed77fffffffff644fc4445fcc444fce7fffc444ff4422ffa700ff040fff04",
  "20ff4444ff4513ffb55fff34f2ff26ffffff02ff0404ff06f0ff1421ff04cdfffc15ff0404ff2410ff0f91",
  "ff15e6ff6660ff14ffffff00ff0f0fff04444f4f226fe744ff44001f44200f45644f6c02ffe6662f66723f",
  "66ffffff0f8f44000f4fc46f56418f46ffffff000fc40f4f54148f4dd13f55e44f66311f55445f44988fce",
  "0f0f44088f062aefa7ffffff08df07388f464cff4e0affa66c8f06589f26ffffff088f0608cf07fcefdeaf",
  "afae4dcf46088f060cff961d9f1f9fbf17ccdf662a9f0f089f261d9f97ffffffff0fff266ff7f40ff4042f",
  "f4240ffc46fff406fffc55fff555fff4ffffff048ff4f54ff6ffffff45cfffffffff8f8ffc1f5ff5148ffe",
  "fffffff4fff4240ff4041ff4262ff64f4ff446ff4566fff756ff45ffffff66ff4f56ff4f57fff546ff455f",
  "fff5ffffff46ff4546ff47e6ff7747ff45cfffcd6fff4546ff4556ff4dd7ff5fcfff7566ff6766ff4557ff",
  "574fff4dffffff227fa7446f44020f0f220f44444f4466ffe4440f0cg12/408f0f200f16f02f141f9f04ff",
  "ffff001f841f5f351f8f0cffffffc44f64fffffff01f0f202f060f0f140a8f442aefa74ccf64199f15288f",
  "46cccfcc0affa44cff04789f06ffffff088f040c8f068aeff4098f07ffffff088f0c0ccf8418cf0ff9bff7",
  "ffffff288fa409ff14088f074f8f84755f55777ffffdffdfffffff775ff5555f5557fff5555f5555fff5ff",
  "ffff55df55555ff7d57f55dddfdd5f5f57777ff75f5ff555df5dd5ff55ff7f7f755f5555ff555f5f57ffff",
  "ff208f8422efaf20ffc4a98f8da98fccffffff72ffa464cf84729fc6ffffff308f9c24aff6ffffff218f85",
  "fdcfc4af8f8d24cf84ffffffb1bf95f5dff520ffc4f09f84208f862f8f8cf0ff7cfffffff00f3cf00f3ff2",
  "6f7ef44f7df2fffcfffffff11ffdg13/44f7ff22f3cf3af3efd5f7cf2ff3ef4ffbcf08f3df17f3df44f7cf",
  "00f3cf8bfbcfaafbeff0f3c464f44667fefffffff444f44644f44ffffff47fff4f44f46545f44ffffff44e",
  "f44444f46c46f5f55df55fdcffe444f44554f44f4effcg12/ecdfcc445f44444f464f4fc48a9f8c666fe70",
  "00f0c010f0f200f44444f4402ffa6440f26501f24ffffff008f04404f0e90ff140fcf044d4f4fffffffff4",
  "f04ffffff93ff1dc45f64210f04445f44000f060f0f04050f0c276fa7f54f44010f04a98fcc454f4407ffa",
  "4450f0c511f04ffffff218f04311f17833ff4ffffff4d5ff4210f4415ff15518f4cffffffc54f7c755f554",
  "55fc4010f064f0f04ffffff3f7fb70f0f040f2f04af8ffccfcfcc4fffe44fff0c5f1f04ffffff1f8f041f1",
  "ff7af2f160f8f044fff460f0ff4ffffff1fff0cbf3f17cf4f642fff260f1f840f4f8f0f0f04222f2f226ff",
  "7222f26222f26622f67666f6622fff6ffffbf723f27ffffff22af26f22f2fa22f36ffffff6f6f66ffffff2",
  "66f2732affeb33f37f77f7f223f26223f262f2f262f2f26222f66aaefeff22ffe222f66222f6f667f6676f",
  "fee6f2f76723f67ffffff22af76223f67a6ff76f3af666f6f66222f66666f6632ef6fb37f77e66f66222f6",
  "6223f66232f662f2ff6"]

/-- Packed bitset 3 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask3 : Nat := sunMask% [
  "g29/7ffff77fffff7g11/7g10/3g17/bfffffffff7f3fffff7g12/7ff7f7fffffbg11/bg20/bg35/bg11/b",
  "g59/bg11/bg18/7ff7g29/7ffff3ffbfff7g10/7g18/7ff7ff7ff7f3g14/b7fffff7f7fffffffff7ffffbg",
  "15/7fffff7g17/7g16/3g23/37ffff7g47/bg11/bfffffffffdffdfb7ffff95fffff5ffdfffff5fdg12/5g",
  "16/bg21/7fdfffdg11/7fbfffff9fff5ff5ffdf9dffffffff7fbg17/bfff7fffffffdg20/b7g25/bff37g1",
  "0/37fdff77fbff7g20/dfffffbffbg11/bg299/77fffffffbg18/7f77fffff7ff7f7ffffff7fffffffbffb",
  "g17/37fffffffb7f3g23/7g26/7fff7f7g11/5dffdfffff5fdfff5fffffdfffffffddg10/7fffffffff7g1",
  "1/7ff7ff7ff5g16/5fffdff7ffffddfffff5ffffdg17/77ff7f77ffff77g20/7g19/7ff7ff7ff77g10/77f",
  "f7ff7ff7g16/77ff7ffff7g35/bg29/bg23/bg17/bg11/bg29/bg11/bg152/7fff5f77fffff7ffff5fffdg",
  "17/5f55fffffdff5g13/7fff7g13/d5ff5fffffff7fff7ffffffff7g22/dg11/7ff77ffffbg18/7ffff77f",
  "fffb7ffff3g35/77g10/bg11/bff3fff7f7ff7ffbffbffffffffbffbg18/7g11/dfffff7ffff7ffffff7ff",
  "ff7g17/7g11/7g23/77g11/5ffff7g12/5g158/5fffff7ff7ffffffff7g20/dg11/dg17/7g20/dg29/dg62",
  "/dg41/dfffffdg29/dg173/5fbfff7fdfffffdfffdg11/dffffb5fdfffffffff7g17/7g10/bffffffff9ff",
  "fffffff7fbfffffdfff7fffffff9ffbffffff5f9ffbffffffffddg10/dg15/5f55f7ffffff5f77f7g14/7f",
  "ffff7fff7ff7f7ffffffdff7f7ff77g16/5fff5ff7f7g12/5g13/7fff7fffffff3ffffffdffffffffdg10/",
  "b5f7dfbffbdff7fffffff3ffbff7g14/b7ffdffdfffffff7fff7g13/7dffdg11/7fbffbg12/dg14/5g14/d",
  "g38/7f7fffff3fff7ffff7ff3ff7fffffbffbff37ffdf75f7ffbffbffffffdfbffbfffffffffdffdg13/dd",
  "g20/dg41/dfddfffffdg28/ddg10/dg162/7fbfffffffff5g22/7ff3ffddg10/bffbff7ff3fff7g11/5fff",
  "f3ff7fffff7g20/ddg10/9ffbg153/7g10/37g16/77ffffffff7fffffffbg17/7g18/7ff7fffffff7fff7f",
  "ffffff37ff7ff7ffffbg26/7ffbfffffbg32/7ffffff7fffffffbff7ffbg15/7fffff7fbff7g18/7ffff7f",
  "fbfffffffff7g12/"]

/-- Packed bitset 4 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask4 : Nat := sunMask% [
  "g34/7g29/3g17/bfffffffff7g31/bg32/bg47/bg59/bg114/7f7g15/7g17/7g61/7g29/7g218/bg32/bg2",
  "6/bff3g11/3ffdfffffbg23/dg329/bg30/7g16/bffbg17/3ffffffffb7f3g56/7g11/5dg10/dg60/5g16/",
  "5g11/ddg28/7ffffff7ffff77g40/7ff7ff7g14/7fff7fffff7g16/77g43/bg29/bg23/bg29/bg29/bg317",
  "/bg23/7fffffbfffff7g47/bg11/bff7g11/bg68/7g17/7g11/7g213/5g17/7g418/bg32/bffdg59/bg17/",
  "9ffbg20/dg11/dg18/7g41/7g11/7f7fff7g16/dg47/bg29/7g17/3fffff7g29/7g66/5g53/7f7ffffffff",
  "f7g23/7g35/dg16/ddg71/dg28/ddg175/bfffffffff5g25/7g17/bfffff3g15/5fffffff7g27/dg167/7g",
  "11/7g17/7g53/7g23/7g40/bfffffbg47/bff7ffbg23/bff7g26/bg22/"]

/-- Packed bitset 5 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask5 : Nat := sunMask% [
  "g64/3g27/7g25/7fffffbg32/bg47/bg59/bg30/7ff7g29/7ffffbffffff7g29/7ffffffff7f7g14/b7g17",
  "/7g20/7fffff7g17/7g16/3g23/bfffff7g47/bg33/7fffff7ffffffff5g71/7g11/dff5ffdffdg28/bfff",
  "7g28/bg26/bffbg11/77fdff7ffbff7g20/dg467/7g11/7fffffffff5fdfff5g50/7fffff5g16/7fffdfff",
  "ffffddg28/77ff7ff7ffff77g20/7g19/7ff7ff7ff7g11/77ff7fffff7g16/77ff7g40/bg29/bg23/bg228",
  "/5ff7fffff7ffff7g23/dffffffdff5g13/7g17/ddg10/7fff7ffffffff7g218/7ffff7g29/7g41/7g12/5",
  "g158/5fffff7ff7ffffffff7g32/dg38/dg134/dg35/dg173/5fbfff7g29/7fdfffffffff7g37/bg11/bff",
  "fffffff7fffffff9fffffffff5g25/dg15/5g37/7g15/dffff7g20/5fff5ffff7g12/5g25/bg47/bg228/d",
  "ffdg77/dg37/ddg173/7fbg35/3g17/bfffff3g15/5fffffff7g27/dg232/7g29/7fff7g19/bg26/7g41/7",
  "ffffff7g10/7g18/7g10/7g18/7ffff7g12/7g12/"]

/-- Packed bitset 6 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask6 : Nat := sunMask% [
  "ff3fffffffff7f3f3f7bbfffff3fff7fff7f7bg14/3ffffffffbff3ffbff3ffb3f3fffffbfffffff7f7f7f",
  "ffffbffbfffffb3f3fff7ffffbbfbffbbfff7f7fff7f3f3f77ff7fffffff59ffffd57ffff5fffffd5f7f73",
  "ffffdddfff5f9f7fffffff73ff7f7fff7ff57f7fddg10/5fff7fff7f7fffffffdf7f7ffffffff31fffd7ff",
  "ff5f5fff7fff7f7f7f7f7fffffffffbf7g17/7bffbf7fff7fffff3g13/7b7fffff7f7g15/7fffff7ffffbf",
  "fbffb7fffff7f7ffffffffbffffff7fff7f7f3fff7g11/7f7fdfffffffdfffdfdf7fffffffdf5f7g17/7ff",
  "f7f7fdf7f7fffffffdfffffff5fffff7g15/df5f7fff7f7fdfffffff7fffdfdf7fdffffffbffffdfffffdb",
  "fffffdfffffdffffdfffffdg17/dg11/d9fffffdffffddffffdg12/bffffd9g11/dffffdbg10/dg11/7fff",
  "fffbffbf5fffff77ffff5dff7f53ffbg11/bfffffff55ff7ff3ff3fd3ff3f55ff3f7dg11/7g16/ddg16/5d",
  "ffff7fff3ffffffffbffbf795f3ffddfff7fffff7ddfff7fffff755f7fff7fbfffffff79ff3f7f7fffff7f",
  "ff75fffffddf7g11/bffbfffff17f3fff5f7fff7f3ffbdfffffffff7f5f3g145/773f7ffbffff7b3f3g19/",
  "73ffbff7ffff7f7f3fffffff73ffbf7fff3ffbffff77ff3fff7f7f777f7fff7f3g14/77f7ffbbfbffb3fff",
  "777fffffffbfff5ffff7ffbffffffff55g10/dfffff7fffffddfffffdg10/7ff7fff3f3ff53f3g11/7fff5",
  "f7fffffffffbfbff5bfffff7f7ffd9fbff77ffff55fffffdfbfffffff73ffbf5dffff5f5fff7ddffffffff",
  "f5fffbfffffffff5f3fffffff77ff7f73ff3ff1ffbf55ff3f5f7fffdf5ffff77f3fffffffd17f3fdd5f7ff",
  "55f3fffffff7fdfff5f5f7g145/dfbfffffffffdfffbffffffffdbg10/bffbg11/bfffffffd9fffffbbfbf",
  "d9fffffdffbfddg18/bfffdfbfbfffffffffbfbfdbbfffddffffdfbfffd5ffff77ffff5f7fff55fffff77f",
  "ffffffff57g10/5fdg10/dffff777ffff7g23/7g10/dg12/55fffd7ffff777fffffffff5fff7f7g11/dfff",
  "ff77ffffffff7fd3ffff5fff7fffff7fffffff57ff7ff7g16/dfffff57ff7ffffffffbffffd3ff7fffffff",
  "fbg11/7ffffffff7g152/bffbffffffff9dffffdg11/bffbffddfffff9g10/9ffbffffffffdg11/ddfffff",
  "dfffffffbg14/ddffffb9g11/dg11/1fff77ffffff5fff773fff759fffffffff57ffff55ffff5g12/7ffff",
  "f77fffffffffd5g24/bg10/5fffff73fffffffff777fff5f5g165/5f3fff7f3fffdf7fff7fffff5f7g15/5",
  "fffff7f3fffff7g15/5f7g11/bfffffffffdg17/7fffff7f3fffff9f7f7fffbf5fdf7fdfdfffff9fffdfdf",
  "ff5fffbfffffffff9f3fffffff5fff3f7fffffdfffffdg11/7fff7fffffbfffffbg15/9fbfdg11/5f9fbf7",
  "d7f7f7ffffffdg10/7fffff5d7f7fdfffff5d7f7f7g11/ddg10/df7f7fddffff5f7f7fff7fffff7fffffff",
  "ffddff7fff7f7ffd7f7fffffff7f7fffffffff759fff73ffff7dfffff99ffffd9fffffffff7bfffff5g16/",
  "75ffff7fbg10/5fffffdffffffdffff7g11/1bffff5dffff1fffff3bfff75dfff7f9g17/9fbfff1fffff7g",
  "41/7f7fff3f3fffffffff5g13/bfffbfffff7fffff5f7fff1f3fffbg11/3f3f575f7g13/5d5ffff77fffff",
  "ffff57fffffd5f7f5f7f7fffffff5ffffff77f7fdf7fff55g10/57df7fff7f7g20/ddfffdfdfff777fff7f",
  "5fffdf9fffffffff591f3fd11fff755fff5dff7f5bffbf7f7fffff5f7fffffffd9ffbf737f3ff9ff7f5fff",
  "3f5d5f7fffffffff7f3fffffffdbffbff55fffff1f3fd7dfff7d5fff5f1f3g11/bfffffff5f5fffffdfffd",
  "f5f7f5fffbf5fff7f5f5f7fffffff7fff3f7f7f3g13/5f5fffff5f7fffff3g21/5f7fdfdfffdf5fff5f5g1",
  "47/7f3f7fffffff7f3f3f7f3fff7fbfff7f7fff7g11/7f3fffffffff7fff3fff3f3fffff7fffffff7f7f7f",
  "ffffffff7f3fffbfffff3f3fff7f7fffff3fff3fff7f7fffff3f3f7fff7ffbfffffbfffff3ffff77g10/77",
  "ffff7fff7f7fff7fffffff73fffffbg11/7ff7f7fffff77ff7g14/7ff7ff7ff7ff3ff7ffffffff7g10/"]

/-- Packed bitset 7 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask7 : Nat := sunMask% [
  "ff7g13/3g17/7g29/3fffff7g11/bfffffffff7g17/7g13/bg32/9fffff77g11/5g10/ddg16/3g12/7f7ff",
  "dg20/7fffffffff7g10/bg38/bg20/bffbg51/7g13/bfff7fffffff7g41/7g29/7g23/7fffff7g98/dg47/",
  "dfffffdg23/dg11/dg35/bg17/dff7ffbffbg26/bff3fffff7fffff3ffdg29/dg330/7g28/7g17/bffbfff",
  "ff3g11/3ffffffff77f7g23/7fffffffff7g22/7ffbffffffff55g10/dg29/7ff7fff7f3fffff7g11/7fff",
  "5f7g11/bff5g11/ddfbg347/bg20/bfffffbg56/bg197/7ff3ffffffff7g56/bfffff7g11/bg312/5g17/7",
  "fffffdg41/7g365/dg17/dfffffdfffffdfffffffbg23/7g29/7g27/dfbg20/dg11/dg18/7f7fffffffff7",
  "f7g27/7g11/7f7g20/dffffffff7ffdg24/dg10/dfffffddg16/bfffff7g17/7g17/5g17/7g17/5fffff9g",
  "42/7fffff7g47/7f7fffffffff7g23/7fffffff7fffffbg21/dg16/ddg58/dg12/dg205/bfffffffff5fff",
  "ffdg13/bfffff7g17/bfff7f3g15/5fffff5f7fffff7g21/dg167/7g11/7g17/7g35/7g17/7g23/7g40/bf",
  "ffffbg47/bfffffbg53/bg22/"]

/-- Packed bitset 8 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask8 : Nat := sunMask% [
  "g144/7fff7fffffffddfffff7g11/ddf7ffffffffddfffdfdf7fffffff7g12/5ff7g13/7fffffffff7ffff",
  "fffdfff7g14/7g10/7fff7fffffff7g11/7g119/7g21/7g13/dfff7fffffffdg29/dg11/dg33/7fffff7fd",
  "g11/dfff7fdg11/dg18/dg76/ddg11/dg28/7g11/7g11/5dff7g37/dfffff7fff7g14/7g17/dg26/7g14/d",
  "dg15/7fdg10/5dg15/7g17/77fffffddg22/5ff7g15/dfffffffff7fff7g149/7g38/7ffffffff7fffffff",
  "7g17/77ff7fffff7g11/7g45/dg40/dffffffdg10/7g11/5g18/dg16/5g11/ddffff7g12/dg15/ddg12/dg",
  "23/dg33/dfffffffdg22/dg22/dfdg147/dg11/dg47/dg24/dg52/dg149/5fff7g19/7fffffffff7g17/7f",
  "ffffff57g22/dfffff77g16/dfff7g29/7g188/ddfffffdg22/dg11/ddg28/dg34/77ffffffdfff77ffff7",
  "fdg15/57ffff5g30/7g58/5fdg177/dg29/dg85/dfff7g19/dg23/df7fffffff5g11/dg21/7g31/dg11/5f",
  "dfff7fff7f7ffffffdg16/7fff7fffffffddffff7g11/dg11/dg11/5fff7g19/ddff7fffff7fffff7g20/d",
  "g24/dg16/dg41/dffffffdg22/dg24/dg121/7g25/dfdg15/7g24/ddfff5g11/5g11/dg17/77dg28/ddg21",
  "/dfdfffffffffdfdg27/7fffffffdg27/7fff7f7ddf7g11/7g14/dffffffdf7fd7dfffffffff7fff7g19/7",
  "fffffffdg15/5fffff7g11/7g23/5fdfffffdf7fffff7g21/df7fffdg159/7g15/7fffffff7fffff7g29/7",
  "g23/7fff7g11/7g11/7fffff7fffff7g17/7g145/"]

/-- Packed bitset 9 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask9 : Nat := sunMask% [
  "ff3g11/3f3fffffffffbfffffff7g17/3g11/3g35/bffbfffffb3f3fff7g10/bbg19/7ffffffff9fffffdg",
  "11/d5f7ffbfffffddfffff9f7g11/7ffffffffd7f7ffdg18/7f7g80/bffbg11/bg39/7fffff7ffffbffbff",
  "b7fffff7g10/bg62/7g128/dg47/dg29/dg47/bffbg14/dff7ffbffbg11/bg20/bff3fffff3g32/dg491/d",
  "g29/7ff7ffffffff5ff3g11/7g17/bff5g17/7g29/dffffffdfffffdg46/dg18/dg22/ddg187/bg20/bffb",
  "g11/bg20/bg53/bg23/7ffffff7g11/7g23/dg46/7g29/7g20/7g29/7ff3ffffffff7fffff7ffffffff7ff",
  "7g26/7ff7ffffffffbg330/1g11/5fffffbfffff9g407/9f7fffffbfffffffffdfffff9fffffdfffffffbf",
  "ffffffffbf3g11/3g35/bg45/7f7ffffffffdg18/7g10/d7f7g27/7ffffdffffff7f7g20/dff7fff7f7g27",
  "/9g16/d9fffffbg10/bfffffdg35/dg12/dg16/bbffffddg10/bbg41/7g47/3f3fffffffff7g13/bfffbff",
  "fff7fffff7f7fffffffffbg17/dg16/dg23/dg35/dg12/dg205/bfffffffffdfffffdfffff7f7fffffbfff",
  "ff7fff5g13/bg21/5fffff5f7fffff3g27/dg161/3g11/3f7fffffffffbfffff7g17/3g13/3g21/7g11/7f",
  "7fffffffff3f3fffff7fffffffff3g22/bfffffbg130/"]

/-- Packed bitset 10 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask10 : Nat := sunMask% [
  "g16/7g17/7g29/7g11/7g17/7g17/7g29/7g77/7g23/7g11/7g77/7g95/7g17/7fffffffffdfffdfdfffff",
  "ffffdfdf7g17/7fffffffdfff7fffffffdfffffffdg31/7fdg15/7fdg11/dg18/dffffdg42/dg28/ddg11/",
  "dffffdg47/ddff7fd7g23/7ff7fffffffdfffffffff7g14/7g17/dg317/7g41/7g38/7g63/dffff7g29/7g",
  "23/7g30/dg16/5g11/ddffff7g304/dg11/dg59/dg11/dg23/dg216/7g53/7g240/dg41/dg64/7g11/7fff",
  "fffdfffffffffdfffffd7g274/dg115/dg11/dg11/dg67/7g27/dg22/dg11/dg16/dfff7fdfffffddg28/d",
  "fff7fffffffdfff7g19/ddff7ffffffffdff7g20/5g11/dg12/dg16/5g17/7g17/5g12/dffff7g11/5ffff",
  "fdfffffdfffff7g206/7g32/5g11/7ffffffff7g43/dg11/dffffff7g10/ddffffdg45/7ffdff7g11/7fff",
  "ffffdffffffdffffffff7fd7g42/dfffffffffdfffffdfff7g37/dfdfffffdf7fffff7g21/df7g451/"]

/-- Packed bitset 11 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask11 : Nat := sunMask% [
  "ff3f7g11/bfff3fffffbg25/7fffffffffbf3fffff3fffffffffbfbfff7f7fff3fffffff3fffffffff7fff",
  "ff7g11/bg17/9ffffbfffff9fffffdffffffbffffddffffbfffffdbfffff9g10/bg11/dfffffddffffddg5",
  "9/7f7fff7fffffbfbfffffffffbfffff7ffff3ffffffffbfffbf7g23/bfffbg10/b3f7g14/37ffff77f7ff",
  "ffffffbbg25/bfffffbg29/3g23/3fffffbg69/dffff77fffff7fffff7ffff55ffffdfffff7ffffff7g16/",
  "7g11/5fffff5dffffdffffff5g16/dffffff5g10/7g23/bfffffbffbg14/dff7ffbffbg26/bff3ffbfffff",
  "dff3ffdff7g26/dg11/bg455/7fffffd5ffff55g10/ddg17/dg10/7ffffff3ffff53g11/7fffff1g11/bff",
  "ff5bfffff7g40/ddfffffdffffddg46/dfffffdg12/dg22/ddg37/bfffffbg23/bg23/bg17/bg11/bg11/b",
  "g53/bfffbg16/bffbfffbfbg14/bbffffbbffffbg53/bbg22/77fffff7ffff55ffff7g17/dffffff5g16/7",
  "g17/ddg10/7g12/7g190/dfffff5fffff5fffffddffffbffffffbf7fffbf7fffffffffbffff3bffff5ffff",
  "f5dg10/99fffffff7ffffffff9bfffffdf7fffffffffdg161/1fffff7g11/3fffffbg35/bfffff7g23/9g1",
  "1/bg46/7g17/7g11/7g23/7fffff7fffff7g23/7g11/7g17/7g162/9ffffbg11/ddffffd9fffffdffffbff",
  "bffdffffffbg10/bbfbfffffbg20/bbfffffffbffbffbfffbg16/bg18/7f7ff7fffffdg18/7ffff7g29/7f",
  "ffff77ffffdffffff7f7g20/5ffffff7f7ffffffff7g18/9g10/9fffffd9ffffdbg35/bfffffbg10/d9fff",
  "fdg29/ddg10/b9g41/7g10/3g12/3g23/7f3ff7bf3fff7g10/7ffbffbbfbfff7ffff57f7fffffffffbg17/",
  "dg16/ddg22/dg29/dfffffddg10/ddg197/7f7fff7fbfffffffff5fffffdfffff5f7g11/3fff5g13/bfff7",
  "f3g15/5fffffdf7fffff3g27/dg161/7f7fffffffff3g11/bfffff7g13/bfff3g11/bf3fff3g17/7g13/7f",
  "ffffffff3fffff7f7fffffffff7g19/7ffbfffffbfffff7g17/7ffffffff7fffff7ffffffff3ff7ff3ff7f",
  "fffffff7g11/bff7ff7ff7ffbg11/7ff7g25/"]

/-- Packed bitset 12 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask12 : Nat := sunMask% [
  "g20/bg61/bg33/7g40/bg23/bffffffbfffffbg101/7g23/7ffff3ffffffffbg62/37g43/bg35/3g23/7g8",
  "0/77g11/7g71/dg58/bfffffbg23/bffbg26/bg14/bffdg509/7g11/dg54/7fffffdg16/7g188/bg29/bg4",
  "1/bg212/7g11/7g23/dg23/7g17/ddg247/7g71/7g171/1fffff7g11/3g71/dg341/bg37/bfffffffffbg5",
  "9/bg37/7ffffffffdg23/7g29/7g20/7g20/5ffffffff7g38/bffffffbg95/dg11/dg161/dg89/dg203/7f",
  "bfffffffff7g11/5f7g11/3fff5g19/7g15/5g215/bg35/bg97/7g32/7ffffffff7g68/7ff7g25/"]

/-- Packed bitset 13 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask13 : Nat := sunMask% [
  "ff3g13/bfffbg43/bg27/bfffffffbfffffffff7fffff7g11/bg22/bfffff9g17/ddffffbfffffdffffff9",
  "g10/bg11/dg78/7g28/3g53/b7g16/37g16/bg62/7g23/7g80/7g17/dfffffdfffff7g71/dg17/7g23/bff",
  "fffbg17/dfffffbffbg26/bg14/bg44/bg479/dg29/7g11/dg35/7g47/dg11/ddg46/dg18/dg23/dg37/bf",
  "ffffbg23/bg23/bg41/bg188/7g11/7fffff7g41/7g29/7g12/7g196/7fffff7g20/7fffff7g14/3g23/bg",
  "26/7g171/1fffff7g11/bg47/7g365/9g23/9fffffdfffffffbfffffffffbg13/bg27/bfffffffbfffffff",
  "ffbg35/7f7ff7fffffdg18/7ffff7g29/7g18/7f7g20/5ffffff7f7ffffffff7g18/9g17/bffffdbg41/bg",
  "58/b9g161/dg40/dg48/dg203/7fbg15/dfffff5f7g11/7fff5g13/bfff7f7g15/5fffffdfffffff3g27/d",
  "g307/7g14/7g17/7ffffffff7fffff7ffffffff7fffff7ff7g44/7ff7g25/"]

/-- Packed bitset 14 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask14 : Nat := sunMask% [
  "ff3g77/bfffff7g13/bg15/7g29/9ffffbfffff9g17/dfffffbfffffdffffff9g22/dffffffdfffffdg59/",
  "7fffff7fffffbg17/7ffff3g12/bg40/bg17/37g79/7g23/7g75/dfffff7g83/dg34/7g23/bfffffbg17/d",
  "fffffbffbg26/bfffffbffffffffbg44/bg605/ddg10/dg47/dg18/dg23/dg322/7g17/7g41/7g266/7g20",
  "/7g50/7g171/1fffff7g83/dg341/bg37/bfffffffffbg55/bg41/7ff7fffffdg23/7g29/7g20/7g20/5ff",
  "ffffff7ffffffff7g41/dg42/bg11/9g47/dg161/dg40/dg36/dg11/dg197/7f7fffffbg21/5f7g11/7fff",
  "5g17/7f7g15/5g13/3g27/dg307/7g32/7ffffffff7g20/7ff7g26/7ff7g14/7ff7g25/"]

/-- Packed bitset 15 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask15 : Nat := sunMask% [
  "g16/bfffbfffffbg35/bf3g17/bfffffffff3fffffff7fffffffff7fffff7g40/bg47/bg119/bg54/7f7g1",
  "4/b7g79/7g23/7g80/7g23/dfffff7g71/dg41/bfffffbg17/dff7ffbffbg26/bff3g11/3g32/dg467/7g1",
  "1/55g10/dg29/7ffffff3fffff7g17/1g16/5ffffff7g181/bfffffbg23/bg23/bg29/bg200/7ffffff7ff",
  "ff5g47/7g29/7g12/7g223/7g53/7g17/7g171/1fffff7g11/3fffffbg35/bg29/bg11/bg329/9ffffbg11",
  "/ddfffffdg10/bffbg50/bbg10/bffffffbg35/7f7ffffffffdg18/7g41/7g11/7f7g20/dffffff7f7g27/",
  "9g10/bffffff9fffffbg35/bfffffbg47/dg173/dg16/ddg71/dg205/bfffffffff5fffffdg19/7g17/bff",
  "f7f3g15/5fffffff7fffff7g189/7g11/3g11/bfffff7g29/bfffff3g17/7g29/7g31/7ffbfffffbg23/7f",
  "fffffff7g14/3ff7ffbg23/bff7g20/7ff7g25/"]

/-- Packed bitset 16 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask16 : Nat := sunMask% [
  "f89fcff88f8ff8af8ff99f9ff88f8ffeefeffedfcffccffff8ff8ffdffbffcffaff88fcff98f9ffccffff8",
  "cf8fff8fcffaafaffaefaff88f8ffc8g10/a9g10/88f9ff81048f2236af888c8f999d9fdf9d9fc554cf200",
  "cff44ffff2326afdf1d9f4f048f0f848f5445cf44fdff04048f0004cfa226ffb33fbff444cg13/23ff8fff",
  "ffffc444cfa72eaf223eefaafaaffb3bbf222bfff6feef333bfffefeef2a2aafffffffff2abf222eaf3f3b",
  "af62faffffffff333fffa22aafa22aaf262fef733bffffffff2b2fafffffffa22aeff726aff4148ffc8c8f",
  "ff179ff4048ff444fffd1dfff4f4cff66feffff59fff0c8ff406fff44fcff5f5fff41c8ff40fcffe2eaff6",
  "26affffffff404effffffff50f8ffffffffd15bf81249f00f09ff8a8bffb319f89aa9fc464df646dff45f6",
  "df20209f5f31ffcf209fffffff722bbf42f0ff8cf89f402cdfa332bfa223bf0f20df4820dfffffff292f9f",
  "ffffff91319f8ffeaf89ffafabfaafffffff89fabfeffeefb9faffcdfeeffbfaefdfffbfffffff89feaf99",
  "fbbfd9fbff8dfaafffffffabfaafabffaf89faefc9faefffffffafffafffffff89faaf8ff48fcffa8fdff9",
  "9fdffddf2ff08feffccf3ff9ff4ff4cf0ff88f5ff5bffff08f0fff8f1ff1df6ff6ff4ff88f0ff4cfaffabf",
  "aff2af0ff0cf6ff2efffffffag11/cff5cf89cd8f889a9fc8c88f99999fffffffcccdcffcccffccfcdfaaa",
  "aafdf999fff888f888cafffffffc9f8ff8f88af9d9ddfaaaaffaaaeaf8888cfd999dfffffffa98f8ffffff",
  "fccdccf81069f889f8f88888f1915dfcccccfe44fdf2008ff44f6cf555fdf5f11bf4f008f2226af7223bf5",
  "1f1ff0f808f8004cfaf22efa6a2ef2622ef4000cfffffffa31f8fffffff8c898g13/88888f19319f88fa8f",
  "d555df2048ff55f5df08108f5f55df4f009f80048f10018f4ff0ff04008f4004cfa22fefa222af1800cfc0",
  "10cfffffff676fefffffff8c888f898cffffffffccccdf99999f99999fccccdff888fffcfcdf88f89fdf99",
  "9feffc9f999d9f99c99feafaff8c8f9fd88cdfafaabffffffff888dfc88cfffffffff9cf9fffffff8df89f",
  "850caf00d08ff888cf1b119f0000afc644ef3119g14/5f119fcf308f04049f5445cf40f1ff04008f888ccf",
  "a323afa322af0000cg13/210f8fffffff9f008f898c8f989f8fff889f9bf9ff88888fccfccfa888ffddfdd",
  "f88888fff99bfcff88f898c8fbfbfbfc9f9ffffffff888ccffffffffaaaafffffffefaaefffffffa98f8ff",
  "fffff98889fcfecdf557fdfdcecdf5f75df4465dff464df646cffffffff4464dfdf75dfcfecdf4465df546",
  "5df4g11/4f64dff777ffe666ff666eff64f4dfffffff756fdfffffffc464dfc546cf00548fcccccf1bf5df",
  "a636afe766ef311dff65f4ff0006afdfdd9f4f448f01158g13/8c048f1115dfa726afaaa6af80f4cf400cc",
  "fffffff210f8fffffff80049ff5f4ff41309f8f88df19519f0102ffc54cdf2508ff45f4df01009f5f119f4",
  "f0f9f01249f11099f45f0ff05009f2104dfa322ffa322bf8988dff900dfffffff65ffdfffffff8301bfaf3",
  "6af0098af8888af19f5bf0002afeff6eff008ffccfcef0100af5f15bf5f00af4444ef10f9affffffffcf0a",
  "f0104eff26aafa22faf4048ef4000efffffff754fefffffff8004afd315bf0130af8888af1991bf8020afe",
  "feeef2008ff44f4ef0000af5f11bfefaaaf4444ef1001af44f5ffaeafff1135ffaa22afaaaaaff888ff480",
  "0efffffff250fafffffffa004af8d448f0c718f8cc88f1f599f1c50ffcc44cf2c48ff4cf4cf0c40ff5f519",
  "f4f4f8f0cf48f1c418f4cf0ff0e408ffc44cfae72ffae62af0c40efcc4fcfffffff2d4f8fffffff8f448g1",
  "46/917fff9f1bfff99bff911bff911bffd5dfff999fffffffff911bfff91bfff11bffd55fff911bfffffff",
  "fd1fbffb3dffffbbbffb33fff951g16/1fbffffffff931ff91049f0f14ffcf889f5d55df4544dfe76eff31",
  "08ff45f4df23ffbf5f55df6f109f210f9f31099f41ffff07009fffffffa323bfa322bf0900ff4104dfffff",
  "ff210f9fffffff81209f816c8f00188fffffff99999f000a8fc4ffcf2008ffdffddf3f18cf5f599f4f08ff",
  "008c8f10098f40f8ff0f088f090ccfa22aafeeefef222aef4408cfffffff21ff8fffffffc0098g13/99999",
  "f19919f33b3bfd5f5df3199ffddfdff11939f7fb3bf7fbfbf11959f11919f73f3ff15f19fffffffbfbbbfb",
  "3b7bf9999df5191fffffffff99f9fffffffb1959faf048f0010af9f999f5f55ff00088fc444cf2808ff44f",
  "4cf4544cf5f119f4f088f41058ff0018fccg10/0004cfa222afffffff0f08cfff0fcfffffffa10f8ffffff",
  "f88888f999f9f111f9f999b9f1915ff111f9fffffff3119fff5f5df333bbf5f919fdf999f5df5dfff119ff",
  "1f1ff57119f111ddfbb33ffb337bf9f59df5111dfffffff311f9fffffff91119ff1f59ff0f1affccfcff91",
  "19ff0518ff445cff089fffff5cff0198fff159fff8b8ff445cff0058ffffffff40faff0c5dfff23bffffff",
  "ff889cfffffcffffffff50g10/111ffffffff04dfff9cbfffffffff0c9fffc45fff24ffff44ffff041fff5",
  "f1fff4f5ffff51fff941fff44ffff8f9fff041fffb73fffaf3fff0c1fff441g10/51fffffffff841ffff10",
  "48ffffffff8f88ffffffff0908ff6f6eff04ffffff4cff00f9fff559fff00cff226aff445cff9f9fff4089",
  "ff00fcff666fffaffaff001cff911dffffffff10g10/0008ff1049f89988f89888f1b119f89c88fe766ef7",
  "5ddff45f4ef01018f5ff19f4f40ff11559f5f1f9f41f0ff05f0af0104cfa332afa322af0100cf5100dffff",
  "ffff1ff8fffffff8ff0c"]

/-- Packed bitset 17 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask17 : Nat := sunMask% [
  "f89fcff88f8ff88f8ff99f9ff88f8ffeefeffecfcffccffff8ff8ffdff9ffcff8ff88fcff98f9ffc8ffff8",
  "cf8fff8fcffaafaffaafaff88f8ffc8g10/a9g10/88f8ff81048f2236af888c8f999d9f9f9d9fc444cf200",
  "cff44ffff2226af5f159f4f048f0f048f5445cf40f4ff04048f0004cfa226ffb337bff444cg13/21ff8fff",
  "ffffc444cfa32eaf223aafaafaaf3b3bbf222affe6feef333bffeefeef222aaf7f7fff6f2aaf222eaf3f2b",
  "af62faffffffff333fffa22aafa22aaf222fef733bffffffff232fafffffffa22aaff726aff4148ffc8c8f",
  "fd159ff4048ff444fff51dfff4f4cff66feffff59fff048ff404fff44fcff5f5fff4048ff40fcff626aff6",
  "26affffffff404cffffffff50f8ffffffff5159f81249f00f09ff8a89ff9319f88a89fc464df646cff44f4",
  "df00209f5f31ff4f209fffffff3223bf40f0ff8cf89f0024dfa222bfa222bf0f20df4020dfffffff212f9f",
  "ffffff91319f89feaf89ffafabfaafffffff89faafeffeefa9faffcdfeeff9faafdffbbfffffff89feaf99",
  "fbafd9fbff8dfaafffffffabfaafabffaf89faefc9faefffffffafffafffffff89faaf8ff48f8ff88f9ff9",
  "9fdffddf0ff08fcff4cf2ff8ff4ff4cf0ff08f5ff19ffff08f0fff8f1ff18f6ff2ff0ff08f0ff4cfaff2af",
  "aff2af0ff0cf6ff2efffffff2g11/cff4cf898c8f88988f88888f99999fffffffcccccfecccffccfccfaaa",
  "aafdf999fcf888f888c8fffffffc8f8ff8f888f999ddfaaaaffaaaaaf8888cfd999dfffffffa98f8ffffff",
  "fcccccf81048f889f8f88888f19119fcccccfc44fcf2008ff44f4cf555fdf5f119f4f008f2226af3223af5",
  "1f1ff0f008f0004cfaf22afa222af2222ef4000cfffffff210f8fffffff88888g13/88888f19119f88f88f",
  "d555df2008ff55f5df00008f5f55df4f008f00048f10018f4ff0ff04008f0004cfa22fafa222af0000cf40",
  "00cfffffff676fefffffff88888f898cffffffffccccdf99999f99999fccccdfa888ffccfcdf88f89fdf99",
  "9fcff89f999d9f98899feafaff8c8f9f888cdfafaabffffffff888dfc888dfffffffa98f9fffffff88f89f",
  "81048f00108ff8888f19119f00008fc444cf3119g14/5f119f4f008f00048f5445cf40f0ff04008f888ccf",
  "a222afa222af0000cg13/210f8fffffff8f008f898c8f889f8fff888f99f9ff88888fccfccfa888ffddfdd",
  "f88888fdf999fcff88f888c8fbbbbbfc8f8ffffffff888ccfffffffaaaaafffffffefaaefffffffa98f8ff",
  "fffff88888fcdecdf557fdfccecdf5d75df4464dfc464df646cffffffff4464df5f75dfcfecdf4464df546",
  "5df4g11/4f64dff777ffe666ff6666ff44f4dfffffff656fdfffffffc464dfc544cf00148fcccccf19f59f",
  "2226afe666ef311dff44f4cf00048fdf9d9f4f048f00048g13/04048f1115dfa226afa226af00f4cf4004c",
  "fffffff210f8fffffff80048fc5f4df01109f89889f19119f0100ffc544df2108ff45f4df01009f5f119f4",
  "f0f9f01049f11019f41f0ff05009f0104dfa322bfa322bf8988dff100dfffffff65ffdfffffff81009fa32",
  "6af0010af8888af19f1bf0000afeff6eff008ffccfcef0000af5f11bf4f00af4444ef10f1affffffff4f0a",
  "f0004efa222afa22faf0000ef4000efffffff654fefffffff8000af9115bf0010af8888af1911bf0000afe",
  "eeeef2008ff44f4ef0000af5f11bfefaaaf4444ef1001af44f4ffaeafff1115ffa222afaaaaaff888ef400",
  "0efffffff210fafffffff8000af8d448f0c508f8cc88f1d519f0c40ffcc44cf2c48ff4cf4cf0c40ff5f519",
  "f4f4f8f0cf48f1c418f4cf0ff0c408ffc44cfae62ffae62af0c40cf4c4fcfffffff2d4f8fffffff8f408g1",
  "46/915bff9f1bff999bff911bff911bffd55fff919fffffffff911bfff11bfff11bffd55fff911bfffffff",
  "fd1fbff915fffbbbbffb33bff911g16/1fbffffffff911bf81049f0f10ff89889f5d55df4544dfe766ff21",
  "08ff45f4df23ffbf5f55df4f009f010f9f11019f41ffff05009fffffffa322bfa322bf0100df4100dfffff",
  "ff210f9fffffff81009f810c8f00188fffffff99999f00088fc4ffcf2008ff5ffddf0f088f5f199f4f08ff",
  "000c8f10098f40f8ff0f088f000ccfa22aafeeeeef222aef4008cfffffff21ff8fffffff80088g13/99999",
  "f19919f33b3bfd5d5df3199ffddfddf11919f7fb3bf7fbfbf11959f11919f73f3ff15f19fffffffbfb3bfb",
  "3b3bf9999df5191dfffffffb99f9fffffff91919f8f048f00108f99999f5d55df00008fc444cf2008ff44f",
  "4cf4444cf5f119f4f008f00048ff0018fc8g10/0004cfa222afffffff0f00cfff0fcfffffff210f8ffffff",
  "f88888f999d9f111f9f99999f1911ff111f9fffffff3119ff55f5df3333bf5f119fdf999f55f5dfff119f5",
  "1f1ff15119f1115dfb333bfb333bf1f11df5111dfffffff311f9fffffff91119ff1f58ff0f18ffccdcff91",
  "19ff0018ff445cff009fffff5cff0018fff119fff898ff445cff0018ffffffff40f8ff005cfff23affffff",
  "ff889cfffffcffffffff10g10/111ffffffff041fff8c9fffffffff041fffc45fff24ffff44ffff041fff5",
  "f1fff4f1ffff41fff141fff44ffff8f9fff041fffb73fffaf3fff041fff441g10/51fffffffff841ffff10",
  "48ffffffff8f88ffffffff0008ff6f6eff00ffffff4cff00f8fff119fff008ff226aff445cff9f9fff4008",
  "ff00fcff666effaffaff000cff111dffffffff10g10/0008ff1048f89988f89888f19119f89888fe766ef7",
  "55dff45f4cf01008f5ff19f4f00ff11159f1f1f9f41f0ff05f08f0104cfa322afa322af0100cf4100cffff",
  "ffff1ff8fffffff8ff08"]

/-- Packed bitset 18 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask18 : Nat := sunMask% [
  "ffbfffffbfbfffbg37/bfffffbfffffffffbfffffbg17/bfffffbfbfffffffffbg17/bg11/bfbfff3f79fb",
  "3ffbf9fbfbfffffffff9fbfdfdfffbfffffdffffffbb7bfdf1g11/dfffdfdfffd7g10/dfffffb3b7g26/bf",
  "ff9fffffffffdffff7ffbff77ffffbffbffffffffbbffff7ffff3g12/bfbbg37/bbffffb33bbff77fff37b",
  "g15/3b3g10/bfbfff7ffbff7ffbfffbfbffffffff71fffff77fffffdfff7f5fff7g17/717g15/7fdg10/7f",
  "bff7f7bffffffff7d7g10/dfbfffffffffddbfffffdff7g20/dfd7ffff7fffff5fffdff7g28/57g10/dfff",
  "fff77ffff7ffff5fffdg13/7g23/9fffffbbg11/bg10/bffbfffffffffbfbg14/bbffffbbfbffdbfbg44/b",
  "g463/bfdg15/55dffffdfffffddfffb7ffff55g16/9dg10/77g16/77ffff9g17/7g11/dfbffffdffffffff",
  "dfffdfffffffff9f9fffdfdffffdg11/99fffb9g14/9fd9fffffbffffffffdfffffffbbbfffffffff9fdff",
  "fdg172/bfd9g11/9g11/dfffffdfbffbfffffdfffff9dffff9ffffffffbbffdfbfffffdffdffffffffdg36",
  "/bff9ffffffffbf9bffffddf577fdfffffdffffffff7ffdg10/dfffffffff7ffffdffdffffffff777ddfdg",
  "31/7ffff7fffff7ffdfffffff777fdg182/b1fffdf5g12/7fffbf59fff37ffffffff7b35ffdfddff5g12/b",
  "fffffb37ffffffffdb9fdfff57g12/dffffffffbddbg146/3fffff3ffbffbffbg11/bg38/7g71/bg14/dg2",
  "3/dg35/dg47/dg11/dg158/bf7fffff9bg14/b9fbfffddfffff9fffffffffbb1fffff5g10/7dffffdg16/b",
  "ffffffbbbffb33fffbdg19/bffffffffbf9fff3f79f1f3dffdfbf9fffffffff7fdff77fff3ff9ff57ffdff",
  "fffffff75ffffffff333fbfbbbfffdbfffff777g14/b333bf1fbffff777dfffffff3fff9g14/bffbg20/b9",
  "fbg21/bg15/bbffbfffffffdbg16/bbbfbfffffffbbg17/bffbffffffffbdg15/9bbg10/3bfffffffdf3g1",
  "2/7ffff7fb3g15/bbbff73f3g14/bfbfbfbbf7bffb9fdff7f7fffffffffb9f9ffffffffbdfbffff5df575d",
  "g15/75fffd755df7fffffdff5fff7d5dfff7dffffffff7755dfffddffdg11/dfffffff7g11/dfdg14/75g1",
  "1/ddg147/7f7bffffbbfffffdffffffff75f9ff755dg10/5fff7dddfff17fffffffff755dfffdg10/7g12/",
  "33bg27/dg12/dg293/7ffbfbfbfbfbfbg11/bfffffff7ffffffff7ffffb7bf7g11/3ff7bg19/bfffffffb7",
  "bfbff7g11/7g12/bg12/"]

/-- Packed bitset 19 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask19 : Nat := sunMask% [
  "g146/bffffbfffffbg19/dg16/bg18/dfffffdg22/bg47/7fffff7g17/bfffff7ffff7g12/bg40/bfffffb",
  "3g10/37g17/bg42/dg18/5g22/d7g17/dg28/dg11/dg22/7g23/7g10/7g36/7g46/7g23/bfffffbg12/bg1",
  "3/bfffffffffbg17/bffffbffffffbfbg44/bg619/dfffffdg39/bfd9fffffbg17/bg16/dg210/bg26/bbf",
  "fffbg54/bg19/dff7g59/7ffdg244/dfffffdg12/7fffbf7g14/7bg29/bg11/bdfffffd7g171/3fffff7g5",
  "9/7g365/bfffffffbg15/bdg12/bfffffffffbfdg17/dffffdg24/bfffffbffffdg36/7ff7ffdg26/7g29/",
  "7g20/7g38/7g42/bdg40/bg11/bg16/bbg29/bg163/dfffffdg35/dfffffdg23/dg215/7fffffbg16/dfff",
  "f7d5g11/5fff7ddg15/7d5g15/7g13/3g28/dg306/7ffffffffbg23/7ffffffff7fffff7g14/3ff7g20/bf",
  "fffffff7ffbg14/7g25/"]

/-- Packed bitset 20 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask20 : Nat := sunMask% [
  "g146/3f7ffffffffbg13/dg22/bf7g16/dfffffdffff7g16/b3f7g26/bg18/7fffff7fffffbg11/bg23/bg",
  "46/bf7fffff7fff77g16/3b7g10/bfbfff7fffff7g17/7g13/dfff7f5g21/7f7g17/dg17/7g87/7g47/77g",
  "57/bg12/bg13/bfffffffffbg17/bfffffffbfffbfbg569/dg11/7g59/dg35/dg11/dg29/bg209/dg35/bf",
  "ffffdfffffdg14/bfffffbg68/9fffffdg21/7g13/dg26/77fdg39/7fffff7g10/77g185/b5g18/7fffbf7",
  "g15/b77g27/bg12/dfffff57g21/bg155/7g59/7g365/bf7g21/bg13/bfffffffffbf7g16/7g70/bfbfff7",
  "f7ffff7dg16/7g16/7g24/7g16/777g16/7g40/bg23/bg41/bg11/bg17/bg29/bg11/bdg16/bg11/7g49/b",
  "fff3f3g21/bf7ffffdffffff7fffffffffbg11/bdffffff5ff775dg15/75g18/dfff7d5g14/77d5ffffddg",
  "22/7g11/dg16/77g162/7g21/75g18/5fff7ddg15/755g15/7g12/77g41/dg293/7ffffffffbg32/7g20/3",
  "ff7g29/7ffbff7g11/7g25/"]

/-- Packed bitset 21 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask21 : Nat := sunMask% [
  "g146/bffdfffffffbg13/9g22/bbg17/dfffffdg51/bfffdg14/7ffbff7ffffffffbffffffffbbg22/bffb",
  "g43/bfffbfff7fff77g16/7b3g10/bg14/bfffffbfffffffff1g12/dfffff7g22/17g17/dg12/bffff7g10",
  "/dg11/dfbfffffffffddfffffffff7g71/7g23/7g46/bfffffbg12/bg23/bg22/bffffffbg46/bg500/7g2",
  "3/dg11/7g54/bffffdg12/dg22/dg34/dg41/dg175/9g11/bg34/ddg13/bfffffbg57/9g10/dbffffddf7f",
  "7fdfffffdg11/dg10/dg26/7f7dg34/7g13/dfffffff7f7fdg183/1g18/7fffbf79g14/b3fffffdg22/bg1",
  "2/dfffff57g12/dffffffffbffbg152/bffbg56/7g86/dg107/dg11/dg158/bg23/bbg22/bg18/7g34/bbg",
  "34/bfffffff7ff7f7dg16/7g39/7b3fffffbffffbffffff77g15/b3g21/7g18/bg23/bbg23/bg16/bg59/b",
  "g11/bdg150/ddffffdg40/dddg15/dddfffddg216/bfffffbfffffdfffffffffdf9g21/dddg15/dddfffdg",
  "25/bg27/dg12/dg293/7ffbfffbfbg15/bg16/7ffffbfbg13/3ff7bg28/7ffbff7g11/7g25/"]

/-- Packed bitset 22 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask22 : Nat := sunMask% [
  "ffbg97/bfffffffffbg17/bg17/bffffbfffff9g17/dfdfffffffffdffffffbg18/dfffdfdfffdg47/bg18",
  "/7fffff7fffffbg11/bg23/bg47/7g10/37g16/bbg42/dg18/5g22/d7g17/dg17/7g10/dg57/dg47/5g29/",
  "dg17/7g23/bfffffbbg11/bg13/bfffffffffbg16/bbffffbbfffffbfbg44/bg605/dg59/9ff9fffffbg17",
  "/bg191/dg35/bfffffdfffffdg14/bfffffbffffffffdg65/dff7g59/7ffdg39/7fffff7g10/77g186/dff",
  "fdfdg12/7fffbf7g14/7bg10/5g30/bdfffffd7g177/7fffffbg53/7g365/bf7fffffbg15/bfffffffdfff",
  "ffbfffffffffbf5g17/dg29/bfffff3fffbg35/7f7ff7fffffdg18/7g10/d7g22/7g11/dffffff7f7g20/5",
  "g17/7g18/bg23/bdg40/bg10/dbg47/bg65/7g23/bfbfff3f7g21/bf7ffffdffff7f7fffffffffbg19/dg2",
  "6/dfddffffffffdffdffffddg16/ddffffddffdg210/7f7fffffbg16/dffff7d5g11/5fff7ddg15/7d5fff",
  "fdg10/7g13/3g335/7ffbfffffbg32/7fffff7g14/3ff7g29/7ffbff7g11/7g25/"]

/-- Packed bitset 23 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask23 : Nat := sunMask% [
  "g146/776fffe7feffaffaffbffbfffffbffffffffaeefffffffff3f7bg20/ef7fffeg17/2eg10/7f7g15/b",
  "ffbffffffffefeeffffeef7ffeefaaffafffffbffafbfffffffffbfbfffeffefbbffbg10/bbg31/bfffbff",
  "3ffaf77fffff7g10/2bffbfffffffaafaeffffffffeffeffeg11/7f7g15/6f7eg26/effeg10/efffffffff",
  "effeffff7effffffff7g11/7g16/bbeefffffffffafffffb73fffbebfffffffffe6fff67f7ff33fffffffb",
  "ffefe2ffffffff7afbff66feffaefafffffffff37ffffbfbff7f73ffff77ffffffff2f7g31/eg22/afffff",
  "ffffbg23/bfbg12/effffffffbg11/bg31/eeffff6effffeefffffbg10/3ag16/7efffffbffff7g17/3fff",
  "ff6fffffaag16/3effff3fffff7g33/efeffefffag20/eeeffffffffbfffbffffbffffffbg13/effeffafe",
  "aaffffffffafffffbffaffbfbg14/afffbfffffffeefeffbbfffffeffefaaffaffb7ffffeefeffffffffaf",
  "fff6fffeg13/7fffbfffffff7affbff7ffffafefafffffffaf6feff7eg10/77fffffffffabffbfffffffae",
  "efag13/bbffbfffffbffeffbffffffffaffff7ff7ff7ff7ffffffff6ff7bfffffff7bf3bfffffff3ff3bff",
  "fffffbbg19/7ffffffff6g11/aefbbffffeg15/bffbffbffbffffffffafefffeffffffffbfffffffefffbg",
  "19/aeg10/efffbffffffffbg28/bffebg145/bfeeeg11/bfffffffffebbfffffffffeaffffffffbfffffff",
  "fbfffffaag11/bfeg25/ebg10/efeg19/bfeaffffeefffffffffeffffff77fff6f7fffffffffe6g12/7fff",
  "f77ffefeg10/ef7g27/76ffff77ffff6f7fffffffff77g10/efefff7ffeffeffefeeffef3bfffff6ffbg13",
  "/67ffffbfffbfffffffefffeg19/aeffefffffffbfffbffffffff3fffff6ffeg19/ag17/bfffffbb73bff3",
  "7g12/bfff7f7fff3f7ffff73ffffffbfffffffbffbbff7f7ffbf73bfffffffb37ffff373bffbfbfffff7ff",
  "fffffff7g10/bbffbfff77fffffffffbffbffbf7bff373bffffffffb7bffffffff7ff7bf7ff7ff7ff7ffff",
  "fffffbfbbg20/3fffffbffbffbfbfff777ffffffff77g29/effef3ff7bfffe7ag19/37f7bg19/7ef7effff",
  "fffffefffffffffbfffbg16/7ffffffffbfffbg17/effeffeffeg11/eg38/effffffffeffeffefffffeg11",
  "/eg17/effeg23/eg146/b77fffff7fffffffffb73fffb77fffffffffbfbfffffffffbf7fffff7fffff3g22",
  "/7g22/bf3g27/bfbg10/76ffffffbfff7fffff67g10/6efff7f7g17/2bfffffffbbg10/a762bfffffffa76",
  "ffff36fbffbf3fff767ffffffffaf7fbfffffffaffbbfbbg16/bbfbbffbfbbg19/bffffffffbfffffbffff",
  "ffffbbfbbfffffffbffbbffffffffbffbffffffffbg17/bg11/bfbg15/bg11/7f3bg28/bg21/7f7fffffbb",
  "g11/bffbffbffffffff7f7fffffffffbffbffffffffbffbfbf77ff7f7fffbfffbfff7ffff77bg10/7fffff",
  "ffff77ffff7f77ff7g14/3g20/b77fbfffffff7f7bffff7fffffffffb7g22/7f7fffffffffbbffffff7fbf",
  "ffffffff7ffff7f7g11/7ffffffbg19/7777bfffffffbf7g11/7ffff7f7ffffffff33g11/bffbffff7ffff",
  "f7effeg11/b7faffffffffaebfffff7ffffffbfff77ffffebag20/e6fbfffffffff6fbffffffffbfbfffff",
  "fefffffffff7g10/bfbffffffff7ffffffeg11/eg11/effff6fffffbfffffff7fff6g23/ag19/7fff7f7g1",
  "6/77g161/77ffffffffbfffffbff7bg22/7ff3fffbf7ff7g20/7ff7ff3ff7bfffffffff7fbffff7bg10/7g",
  "25/"]

/-- Packed bitset 24 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask24 : Nat := sunMask% [
  "g147/77fffffffffeffaffbffffffffbffffffffafeg11/7bg22/7fffeg31/7g15/bffbg10/eeffffeff7f",
  "feffbaffbffffffffag11/bg10/bfffbg53/bff7g16/3bg10/bbfbg15/eg11/7g17/6f7eg29/eg28/7eg20",
  "/7g17/bg17/b7ffffbg53/7g23/bffffff7g17/7g54/ag35/bg12/eg215/bg31/bfffbg31/bfffeg17/ag1",
  "9/bfffbg14/bg11/affbffffffffeg46/7ffffff7ffffbg41/bbffbg58/7fffff7g11/7g11/7g11/7g54/b",
  "ffffeg48/bg31/beg52/bffebg148/eeg11/bg22/bffffffffbffffffffbfffffeg12/bg61/bffag22/7g3",
  "5/77g17/7g28/7fffff7g17/7g12/efff7ffefffffeffeffef7bfffff6ffbg14/7ffffbfffbg11/eg19/be",
  "g23/7g28/bg24/b73g29/7g23/bbffff7fffffbg16/77bg202/7ffffffag19/bff7bg73/bfffbg17/effff",
  "feffeg11/eg38/eg11/effefffffeg56/eg146/b77fffff7fffffffffbfffffb7g24/7fffff7fffff7g22/",
  "7g52/bfbg10/76ffffffbfff7g18/efff7g19/6ffffffffbg11/b777g15/37fbffff7g14/bf7fbfffffffb",
  "ffbbffbg17/bfffffbg31/bg17/bffffffffbffbg39/bg11/bg17/bg11/7g31/bg21/7f7fffffbg15/bffb",
  "g20/bg166/7f7g10/bffffff7fbg28/7g26/7f77g22/7g15/33g26/effeg14/affffffffeg14/bg11/eg20",
  "/eg55/bffffffff7g35/7fffffbg59/7g191/bg35/bfffbf7ff7g20/7ff7ff3g58/"]

/-- Packed bitset 25 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask25 : Nat := sunMask% [
  "g146/314bfffffffbfffafffffffff9fbffffffffafcffffffffb3b7bfff5fffffffffbfddfffff5eff6g1",
  "6/bb37fffffffff654eg13/bbffbg10/ceff77eff77feffbaffbffffffffa3g10/bfffffeffffbbbfbg43/",
  "bf3fbff33ebf767g15/3b7g10/bfefffffffff7feeffeffbffffffff6ffag14/6f7eg20/7ffffffffeff7f",
  "7g15/efeaffff6ag11/effffffff7g23/7g41/7g29/7g17/77g11/7g17/7g18/eeg11/eg20/bfeffffffff",
  "fbg29/bffffffffeg247/bfbfbg31/bfffeg13/bfffbfffdg15/bfff9fffffffffdffffb9f9fffdfdfbfff",
  "bffffffffedfdg21/dfdfffdg19/bffbffffbfbfdfffffffbfbg10/efffffeg10/bbdf9fffffffffdfbg17",
  "/dg34/7bg22/5dg10/7dg52/cbfffdcfffffffffeffdg20/efcg11/d9fffbg27/bebfdfffffffffbebffff",
  "ffffefcffffddg10/dfdg10/ebg147/9c8fffdfcfffff9g31/bf9ddfff9g11/bfffbfbfbg27/beg24/9g10",
  "/dbffffdg35/dg11/7fffff7ffffffff7f75ff7ff7g22/77ffff7fff7f7efffff5ffffffff7f7g19/cffff",
  "fcffeffcffffffffeffeg19/bg17/bbffdg13/beg10/bfffffbbffeffefffffeffcfffffffbbffdg16/7g2",
  "1/b1g18/7fffbf79fff37g10/379fff9f9ffff7g15/b37ffffffbfffdfffffd7dg11/dffffffffbffbg148",
  "/5fff7fdeffeg14/ag10/dffffffffbff5bg13/77f5ff7ff5bg19/bfffbg16/dffffffff37ffbg17/effff",
  "feffeg11/eg50/effefffffeg11/effffffffefffffeffeffeg23/eg146/b77g21/b3fbg20/bf7bffff7g1",
  "0/7g17/3g11/bfbg27/7fbffffffffbg12/7dffffff9ffffffff77g10/bfffff7g23/7ffffbfbf9ff3ffff",
  "b737g14/b33fbffff5fffffddfffffffbbff9g10/dbffbffag20/bbfaffffffffeg10/bfbg16/b9fffbf9f",
  "bfffffffbfffeffffffffabfag11/eg14/bg11/bdg15/bbg11/7bg12/dg16/bfffffffff3fb7bffff7fff3",
  "f7fffffddfffffffbfbfbfbbffbfffddfff7f5fffffffffbdg10/bddbg293/bfffffeffeg12/df8g21/9d9",
  "fff9g11/dddg14/eg12/bfbffffffffeddeg27/ddffffffff7fdffffeg11/eg11/effff7fffffb7bfffff3",
  "g10/73g27/bfbfffbf3fff7e5g16/7g162/37bfffffffbg15/bg16/7ffbfbfbf7ff7ffffffff3f77bf7fbf",
  "ff7ff7ff3g13/37bg16/7g25/"]

/-- Packed bitset 26 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask26 : Nat := sunMask% [
  "g157/bg13/dg22/bbg17/dg27/bfbg27/bg24/7ffffffffbffffffffbbg22/bbfbg43/bfbfbfff7fff777g",
  "15/3b7g10/bg11/7ffffffffbg28/7g21/7g11/7f7g18/bffff7bg44/7g71/7g17/7g12/7g82/bg29/bg54",
  "7/7bg22/dg11/7g54/bffffdg12/dg22/dg16/bg41/bg17/dg174/d9g11/9g34/ddg19/bg57/9g10/dbfff",
  "fdg35/dg26/7f7dg34/7g21/7f7g184/b1g18/7fffbf79fff37g11/7ffff9ffffff7g15/bbg11/dfffffd7",
  "g12/dffffffffbffbg173/bg23/bg14/7g432/7g17/7g65/7dffffff9g55/bfbg11/77g14/bb3fbg11/dff",
  "fffffbfff9g14/bffbg20/bbfbg21/bg16/bffffffdg23/bfbg26/bg11/bdg15/bg12/7g40/3fb7bffffff",
  "ff3f7fffffdffffffffbfbfbfbbffbfffdffffff7fffffffffbdg10/bddbg293/bg21/df9g21/9d9fff9g1",
  "1/dddg27/bfbg39/ddg293/7ffffffffbg15/bg16/7ffffbfbf7g29/7g13/bfbg16/7g25/"]

/-- Packed bitset 27 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask27 : Nat := sunMask% [
  "g147/56bg11/afffffffffdfbffffffffafefffffffffbf7bg22/7effeg17/bg29/bffbg10/eeffffeffff",
  "fefffaffbffffffffag11/bg10/bbffbg43/bfffbfffffbf76g16/3bg11/bfeg15/eg29/ef7eg50/effeff",
  "ff7g117/7g17/77g11/7g17/7g54/efffffffffbg38/eg247/bfffbg31/bfffeg17/bg19/bfffbg15/df9f",
  "ffdfdfffffbg33/dfffffdg19/bfffffffbg11/bg18/eg10/bbff9g29/dg34/7bg22/7dg10/7dg53/bffff",
  "cg35/dg11/d9g31/beffdg11/bg16/dg12/dg10/ebg147/dc8g11/9g33/dfdfffdg15/bg57/bg16/dg35/d",
  "g11/7fffff7g17/7g22/7fffff7fffff7efffff5g10/7g19/efffffcffeffcffffffffeg22/bg35/bg11/b",
  "fffffbffffffefffffeg31/7g22/dg18/7fffbf79g23/bffff7g15/b7fffffffbfffdffffff7g12/dg160/",
  "dg24/bg19/bffdbg19/7g23/bfffbg16/dffffffffbfffbg17/efffffeffeg11/eg50/effeg17/eg14/eg2",
  "9/eg146/b77g21/b7g22/bf7fffff7g28/7g52/bg12/7dffffff9ffffffff7g46/bffffff7ffffbf77g14/",
  "b37fbffff7g14/bfff9g11/bffbffbg20/bg22/bg25/dfffffffffbg15/bg26/bg11/bg17/bg11/7g49/7f",
  "ff7f7fffffddfffffffbfffbfbbffbfffddfff7f5fffffffffbg308/bfffffeffeg12/df8g21/dd9g47/bf",
  "fffffffeddeg37/7g35/7fffffbg53/bfffff7g181/77bg40/7ffbfffbf7ff7g14/7fffff7ff7ff3g13/7f",
  "bg16/7g25/"]

/-- Packed bitset 28 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask28 : Nat := sunMask% [
  "g147/bdg12/efffffffff9g10/ag11/bg18/ddffffffeffeg18/bg42/eefff7g10/effbffffffffa3g10/b",
  "g11/bffbg43/bfbfbfff7eff767g15/3b7g10/bfefffffffff7feg18/eg16/7eg20/7g11/7f7g18/effff7",
  "g117/7g17/7g12/7g17/7g64/bg29/bg512/dg34/7bg22/ddg10/7g54/bffffdfffffffffeg42/bg27/beb",
  "g11/bg17/ddg12/dg10/eg149/d9g11/9g35/dg19/bfffbg28/eg24/bg16/dg47/7fffff7g10/75g47/5g1",
  "0/7g25/dffeffcffffffffeffeg55/bg17/bfffeffeffffffffefffffffbg42/b9g18/7fffbf79fff37g11",
  "/79fff9fdffff7g15/bbg11/dffffff7dg11/dffffffffbffbg148/dfffffdg18/bg22/dbg16/dfffffdg4",
  "1/dg12/bg26/eg11/eg71/eg17/eg174/7g23/7g41/7g17/7g202/bffbg20/bbfaffffffffeg29/bffffff",
  "dfffffffffbg12/ebfag11/eg14/bg11/bg29/7g40/bff7bffffffff3f7fffffdffffffffbfffbfbbffbg1",
  "0/5fffffffffbg11/bffbg293/bffffffffeg12/df8g21/dd9g16/ddg27/bfbffffffffedfeg73/7g53/bg",
  "11/7g181/37bg23/bg16/7ffffffbg31/3g13/bfbg16/7g25/"]

/-- Packed bitset 29 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask29 : Nat := sunMask% [
  "g146/3f7bfffffffbfffbfffffffff9fbffffffffafefffffffff3b7bfff5g18/7eff6g16/bfbg27/bfffb",
  "g10/eeff7ffff77fefffaffbffffffffabg10/bfffffefffffbbfbg43/bf3fbff33fbf777g15/3b7g10/bf",
  "efffffffff7feefffffbffffffff7ffag14/7f7eg53/affff7ag11/eg104/7g17/77g11/7g17/7g31/eg22",
  "/efffffffffbg38/eg344/bff9fffdfdfbfffbffffffffedg23/dfffffdg27/bfbfffffffffbfbg16/eg10",
  "/bbff9fffffffffdfbg17/dg58/5g11/7g54/bffffdfffffffffeg23/efcg11/d9g32/effdg11/bg16/dg2",
  "3/ebg148/d9g11/9g34/ddg19/bfffbg53/bg10/dfffffdg35/dg11/7fffff7g14/7ff7g28/7fffff7ffff",
  "ff5ffffffff7f7g19/dfffffcffeffcffffffffeffeg55/beg16/bg12/eg53/b1g18/7fffbf79fff37g16/",
  "bfbffff7g15/bbfffffffbfffdffffff7g12/dffffffffbffbg148/5fff7fdeffeg14/ag22/5bg22/5g41/",
  "dg39/eg11/eg59/eg29/eg173/bf7g21/bbg22/bf7fffff7g28/3g11/bg40/bg12/7dffffff9fffffffff7",
  "g16/7g28/bfbfbff7ffffb737g14/b33fbffff5fffffddfffffffbfff9g14/bffbg20/bbfaffffffffeg12",
  "/bg23/9fffffffffbfffeffffffffabfbg26/bg11/bdg15/bbg11/7bg29/bg18/7fff7f7fffffdffffffff",
  "bfbfbfbbffbfffddfffff5fffffffffbg11/bddbg293/bfffffeffeg12/dfag21/9d9fff9g28/eg12/bfbg",
  "39/ddg293/7bfffffffbg15/bg16/7ffffbfbf7g29/3g13/3fbg16/7g25/"]

/-- Packed bitset 30 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask30 : Nat := sunMask% [
  "fdbfffffffeffcbg11/bffffeffefffffeg20/cffeffffffffdbffffcfffffdffefffffeffebfeffefffff",
  "dbfeffcg11/ebg11/bfffff3f7ffaaffff9fffffdfdfffffdfffd757fffffeffcffffffb77ffffffffeff6",
  "ffffffffd657ffceg10/ef56ffb3f7fffffffff6d6g14/ag14/6fff7ffff267effeafaffff7ffffaeg12/b",
  "fffefffffb7bg20/7f7g21/b37bffab6bff36effff77fffffffff2b6g10/2fafff7fffff6f7fffefeffff5",
  "ffff64ffff666fffffffff6f7g17/efffffffff64g12/efff74ffffe7effff77fffffffff6c6g10/eg11/5",
  "7fffbffff2af2fffafafffb7ffffbefffc6e6fffffffff7f7fff373ffffffffcff2ffffffff73fbff4af2f",
  "f8efaff666ffff373ffbbf3ff1fefffce66ffffffff2b6g10/377ffffffff8bffffabfafffffffffbffffe",
  "ffefffffafffffffffbfbg21/bfbfffbfbfffffag23/efffffeffffffffeg14/effdffffffffaffdffbffd",
  "g11/effeffffffff5ff7fffffbg11/2ffffffff9fffff6ffefffffaff6ff6ffaffaffaffbff1ff2ffeff6f",
  "fffffffag14/7g146/d3f7ffaaffff8afaffffdffffecg12/bff6ffffff7dfffffffff4ffafffffffffaeb",
  "fff3f3ff2fe2fff7c7ffffe2ffffe3ffffffffd7d7ffffffffabg11/ecbg20/5b7g10/757fffffeff57f7f",
  "fff7fffffffff4ff6ffffffff1b53ffffffff2672fff657ffb37fffab73ff1af2ffc657ffffffff67g11/e",
  "dbffdg11/cg17/cffefffffag11/bffffffffeg18/efafffefffffeffffaffafffffffffefaffdg26/affd",
  "fffff47fffffeffffdfdffff7dffff66g27/cg11/564fff46ffff676fffefcg11/6fff57dg15/efeg11/4g",
  "18/bg10/dg12/bg10/dbffffffffdffbffffffffbfffffdg47/bg13/dbffdfffff5fffffdefefffffffff6",
  "g13/eg11/7ffffffffcffeffffffff56f7g14/6ffffff7f7ffeffffff6fefff6f6ffffffff77g11/ef6fff",
  "7f7fff656ffcefefffffffff67fffe766ffffffff6ff7fff777ffffffffeffeg20/8e6fff7777ffb777ffa",
  "feffff6f7ffc64fffffffff6f6g10/6f6g14/9fffff5b7ffff37fffd7g10/57f7fff377g20/7fffff57fff",
  "f1777ff7f77ffb377fffb77fffbffffff77ffffffff77g11/377g152/d3feffdafeff5bdffffaefffffeef",
  "fffffff56fffffbdg12/eg14/56ffffffeg10/afefffbeffffeeg28/6ceffffffffae7fff8effffff5ffff",
  "e5fffcf4g10/effffff5fffffffffcg11/9e4fffdeffff8e6ffffe4fffaf7fffaf6fff9ecffffe4fffffff",
  "ffaf6g160/bf7fffbf3fffffbffff7ffffbffffff7ffffffbfffffffffb73g11/3fffffffffb73g10/7fff",
  "ff7ffffffbfffff7fffbg29/b73fff7f7ffcf56ffcfffff5f5fffff4fffe76efffffeff47f7g14/6g11/77",
  "5fffffffff4766fffffffff76fffef6fff5fd7ffc7c7ffffffff6f6g15/dbffff9bdfffffffffdbdffffac",
  "fffcg11/dfffffffdfffffffffdg11/9acfffcaffff8fffffffcffffaefffffffffbaeg15/bbg11/acg16/",
  "bfffffbfffff7fffff7f7g15/bg29/3f3fff7f3g11/bfffbfffffbdffff7f7fffffffffbg11/3d7fffff7f",
  "f1773ffffffff5f7ffff77fffdf77ffffffff57f7fff777ffffffff5ffbfffffffff77fffdg11/7f77fff7",
  "7g17/7g10/77g12/bffdbffff1f5fffffffffdbdffff75g12/bfff7f7g14/dffbg10/57fff3f3ff57f3fff",
  "75fffff73ffffffffbfdbffd7f7ffffffff73g11/353fff7f7fffef3fffeffffff5ffff65ffff647fffffb",
  "fffff7fff75bg11/bg21/66ffff6c7ffff73g28/6g10/757g291/3f7ffaffeffabfefffbfffffbeg15/67f",
  "7fffbf7ffffffff6ffeg14/63f6ff27f6ff67e6ffe3f6ffafe7ffbbefffffe6fffffffff3g13/6f"]

/-- Packed bitset 31 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask31 : Nat := sunMask% [
  "ffbg11/bg59/bg35/bg17/bg11/bfffffff7ffbbffff9fffffdg11/dff7ffffffffdffffffbf7g11/7ffff",
  "ffffd7f7ffdg14/7fff7f7g45/7fffff7fffffbg11/bg23/bg47/7ffffbbffffb7g16/bbg11/bfbfff7fff",
  "ff7f7g21/7f7fffffffff7f7g27/7g31/7fffffffff7f7g86/dg17/dg29/dg41/bfffffbbfbfffffffffbg",
  "13/bfffffffffbfbg21/bfbfffffbg527/7g26/5ff7ffffffff5ff3g11/7g17/3ff5ff3g14/7g14/bg14/d",
  "g26/bg11/bg29/bg17/bg11/bg38/77g23/7g40/77ffff7g30/7g49/bg23/bg11/bg98/7g18/7g34/dg11/",
  "77g41/7g10/77g106/7g11/bg23/7g29/dfffff5bfffffbffffdg14/7fffbg22/7fffff5g11/7ffffffff7",
  "fffbf7fffbfffffff7g21/bg155/3fffffbfffffbfffffbg407/bf7fffff3g15/bg13/bfffffffffbf3g11",
  "/3g35/bfffff7fffbg29/bfbfff7f7fffff7ffdg18/7g10/d7f7g27/7g11/7f7fffffffff7g10/dff7fff7",
  "f7g27/bg17/bfffffbg34/dg17/dg29/bbg17/bg11/bg17/bg11/7g23/bg31/3g21/bg11/7f7fffffffffb",
  "g11/bfffffff7fff7f7ffffffffdffffff7ffffdff7ffffffffdff7fff7f7ffffffff5g12/7ffffdg11/7f",
  "f7fff7g29/7g169/3g15/7fffff7f7fffffbfffff7fff7g13/bg21/7g13/3g335/7ffbfffffbg32/7fffff",
  "7ffffffff7g17/7ff7ffffffff7ff7ffffffffbff7g11/7g25/"]

/-- Packed bitset 32 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask32 : Nat := sunMask% [
  "g146/3f7fffeg12/dfffffdg12/efffffffffbf7g21/ed7ffeeg17/3f7fffffffff7f7g14/eg14/efff7ff",
  "ff77feffeaffffff7ffffaeg16/efffffbg46/b77fffeb6fff37g16/2b6g10/bfafff7fffff6f7fffeffff",
  "ffdffff6dg16/6f7g27/eg13/efffffffffefefffff7fffffffff7g48/7g22/7fffff7g22/7fffff7g18/7",
  "7fffffffff7g17/7f7g40/bg13/afffffffffbfbg21/bfbg357/bfffffeffffbaffffffdffffecg15/6fff",
  "ffffdfffffffff7g12/afffff7ffffefeg11/efffffeg10/7g10/abg12/cg42/eg23/7g11/3g11/7g23/7g",
  "29/bg14/eg26/eg11/bg33/eg10/effeg41/eg185/bg11/bg20/bg68/bg15/eg11/6g25/7g21/ef7g26/ef",
  "fffff7fffff6f7fffffffff7g17/7fffffeffffeeg11/6g58/eeg16/bffffff7fffff6g10/6g36/bfffffb",
  "7g18/7fffbf7g45/b77fffbf7fffbffffff77g21/bg155/7fffffefffffbg131/efffffeg11/eg47/effff",
  "fefffffeg29/eg173/bf7fffff7g10/7ffffbg13/bfffffffffbf3g11/7g22/7g22/bg29/bfbfff7f7ffff",
  "76ffefffffff7fffff6g12/efff7g40/e766fffffffff76fffef6ffffff7ffffefffffffffef6g16/bg17/",
  "bdffffbeg45/badfffffffffeg12/aefffffffffbbg17/bg11/bdg16/bg11/7g53/7f7g21/bg11/7f7ffff",
  "fffffbg11/bdffffff7ff7777g10/7ffff77g22/7g10/7g36/77g28/7g163/7fffff7g10/5ffff75g18/7f",
  "ff7dbg33/7g12/77g28/6g11/dg294/7fffffeffag13/eg15/eff7g38/6g14/6ffafe7g11/7g25/"]

/-- Packed bitset 33 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask33 : Nat := sunMask% [
  "cf5ff44ffff4cfcf65ffffffefefee4fff774f7f644f5ff4ff4f646f4fff4fcf644f6f665f4f7f4fcf6cff",
  "ffff5fff75cfcfecffcfec4f4f7fdfffff4f4f644f4ffdff4ff46f4f676fdff44ffff4cfcff5efeffecfff",
  "ecff5f75cf6fe44f4ff46f6f666f4ff44f4f6f7fff664f4f7fdfdffdffffff5f5f754fdf66efcfec5f4f76",
  "cfffec4f5fe54f4ff5ff4ff44f4f65645ff464fff4e6ffe76f6f77eeefeefffffff55f646f4ff4eccfec64",
  "4ff4646f65644f66644f7f65cf6c75dfff6d4f74fffffffecfee6f6f76ffffff6e6f67644ff5f44ff4654f",
  "75767ff646fff6c6ff6767ff77cccfee4ccf7e445f66664ff6ffffff644ff6f55f77454f6f444f7f55cf6e",
  "ddfff74c5f6e46cf66ffdfffcdcffefeffee6d4f76c44ffff44ffe555f77cfffffccfffcdeffedeffffecc",
  "ffecffffffcdfffcccfffcccffefffffffcfffecccffeeccffffcdffecffffffcdffecceffecfeffeccdff",
  "fcffffffccffecccfffdfefffeccffed445ffe4ffff6e6ef67676f7fffffff4ccf76444f66577ff7fc6f66",
  "645ff7454f66444f6644cfff7fff7fffffff4f6f6f47cf66eeefee454ff6ccffee4e4f66fffffff55ff77f",
  "6fe7ffffff7cfff6e4cf77efeffeffffff6c4fff755f77f54ff6ec4f66644ff67d5f77644f67664f7f65cf",
  "6ef5df77ffffffeeffeeeecffeffffffecffeefd7ff7644ff7ffcff6644f67445ff445fff4c4ef65677f76",
  "cccfef4c4ffc444f64ccdffc4e4f64644ff4555f75644f6f444f7f45df6cffffff4c4f645fcf64ffffff67",
  "7f76cfffec4e4f64444ff5fccfff444f654fdff644fff6cfcff76feff6cccfeeffffffd4ef6644dff64ccf",
  "66edcffe4fcf664ccf6fffffff45ff7e55df77ffffff47cf66eecfee4fcff6cffffe4ccf66eccffff4cfff",
  "cccfeff55ff5f4fff5fffffff76ff6fccfecfefffcf4ffe4f44ff4fc4fe4f44ff4f44fe4f55ff7f4cffffd",
  "cfecf5fff5ffffe4ffefe4feefeff54ff4ffffecfc4fe4f44ff5ff4ff4fccfedf45ff466fff6c4df6f677f",
  "76dddffdffffff4c5f64ffffffcc5f7c6f5ffc555f7576ff76ffffff4fdf6c55fff54c5ff446df65feffec",
  "455f74ccffee5f5f75fffffff4dff4445f65g144/dcdffc5cfff4d4dfe5777ff6fedfecdc5ff4d45fe4545",
  "ff47e5fe4ff5ff4d5ffef545fe6f45fff55dfec5fdff55ffff657dff4feffee575ff4dcffec5f5fe5f55ff",
  "5fc7ff4565fefc55fffe6fff4c4cf65e76ffffccfecff4f75c44f6cd44ff4cccf64ee4ff4cccfecc46f66d",
  "5df7ff5cffcf5df75ffffffc6cfe4eecfecddcf76ccffeccc4f64c44ff7fc4ff4c5ff65f6fff4dffff6fff",
  "fffe7fff6ceffefdefff4d7fff5cefff4feffe6f7fff5c6ffe4c6ffe6c6ffffefffecd7fff5feffe4ceffe",
  "ceefffed7fffdffffffceffecc6fff5fefff4c6ffe5g144/44fff6f4fff7e6ef67e76f76cfffee4c4f7654",
  "4f66454ff65c4f66644ff6454f6e4f4f66444fff55cf6e55df774c4f6646cf76efcfeecfdffeccffee6e6f",
  "ff55fff7f44ff6444g10/4fff6f4cff7f76f76fddfffff4f76fc4f76f4cff6fc4f66f44ff6fc4f67f44f66",
  "f46f7ff5cf6eg14/cf67fecfeef54f76fcffeefc4ff6f76ff7f46ff6f44f67fcdffffdfffffccfefffefff",
  "feefeffffffffcffeffceffffccfefffcffffccfeffccfeffecffffdcg10/cdfeffeffeffecffffdcffffc",
  "ffeffccfeffccffffccffffccfef447ffc44fff5c4ef65676f7fccefec4c6f74446f6c646ff44f6f64647f",
  "ff666f66446f6644ef7fc5ef6c5dff7f4c6ff44fef64efefecf56f7fccfffc6fff66546ff5f4fff4557f75",
  "6f7ff6effffeefef6fef6f76efefeeffffff7fff776f6ff66f6f66ff6ff66f6f666f6f667f6f7fefefeeff",
  "ffffff6f667fef66efefee6f6f76efffee6f7f666f6ff7ff6ff66f6f6f5d5ff55dfff5fddf77ff7f77dfdf",
  "ff5dff755d5ff5dddffd5d5f757f5ff5dd5ff55d7f7f5dff7fffffff5ddf7ffd5ff5ffdff5ffdffd5d5f7d",
  "ffffff5d5f75fffffffd5ff55d5f75455ff44dfff4c5ff65676f76dfcfec4d4f74454fe4454ff44d4f6665",
  "4ff4575f754f4f664d4f7f45cf6d75df7dcf4f6447cf64ffffff454f74cdffec4d4f64f77ff7f54ff4454f",
  "f5455ff64ffff6cdcfef676f76cdcfff7fff76454f66f54fff4d4f66e54ff6ffffff4f4f76776f7ff5dfff",
  "55dff7ffffff47cfe6efcfee45fff6cdffee6f6f66fffffff56ff6776f67545fffdcffffd5cf6f776f7fdc",
  "cfefffffff5f4f6f544fff5cff6f74ffff544f6f546f6f5c4fff5fcf6fffffff5c4fff56cf6ffecfef55ff",
  "7fffffff5e4fef544ffff44fff767f6f465ffcffffffdfdff5e76f76eeefef4c4ff4444f6c676ffe4c4ff4",
  "6f4ff4444fe444cf6f544f7f45cf6d55df774c4f64f6cf66fffffd454f74ccffecfd5f75444ff5f46fff4c",
  "4f65ffffffccfffcc4cf6d676f7ecccfec5d5f7d4f6f6d4f4ffc7e7f7e644ffc64cf6c444f6e444f7fffcf",
  "6c55dffd4c4f6c47cf6dfecfec4f4f7ffcffec4c4f6cf44ffdf44ffc454f6dg144/6f7ff47ffff4efef75e",
  "f6f76efefef6f6ff46f6f646f6ff46f6f646f6ff47f7f756f7f66ffef7f6fef6c7fff756f6ff46fef65fff",
  "fff6f6f74efffecff6f646ffff5ff7ff56f6f65445ff4ccfffcc4ffe7676ff6cdeffc4c4ff4555ffd454ff",
  "64f4fe7fccffe464fef555ff7444fff45cfef55dffd4c4fe4ffffffefdfec454ff4ffffff4c4fe44c4ff5f",
  "44ff4444fe5"]

/-- Packed bitset 34 in the quad geo8r09neg x certificate. -/
noncomputable def certificateQuadGeo8R09NegXMask34 : Nat := sunMask% [
  "4f5ff44ffff4cfcf65ffffffefefee4fff744f4f644f4ff4ff4f646f4fff4f4f644f4f664f4f7f4fcf6cff",
  "ffff5fff75cfcfecffcfec4f4f7fdfffff4f4f644f4ff5ff4ff44f4f654f5ff44ffff4cfcff5efeffecfff",
  "ecff5f754f4f644f4ff46f6f666f4ff44f4f6f6fff664f4f7fdfdffdffffff5f5f754fcf64efcfec4f4f74",
  "cfffec4f4f654f4ff5ff4ff44f4f65645ff464fff4e6ff676f6f76eeefeefffffff44f646f4ff4eccfec64",
  "4ff4644f64644f66644f7f65cf6c75dfff6c4f64ffffffeecfec6f6f76fdfffd6e6f67644ff5f44ff4644f",
  "65667ff644fff6c4ff6767ff76cccfee4c4f76444f66444ff6ffffff644ff6f55f77444f6f444f7f45cf6e",
  "55df774c4f6646cf66ffdfffcdcffefeffee4c4f66444ff7f44ff6555f77cfffffccfffcccffedeffffecc",
  "ffecffffffccffecccfffcccffefffffffcfffecccffeeccffffcdffecffffffccffecceffecfeffeccdff",
  "fcffffffccffecccfffdfefffeccffed445ff64ffff6e6ef67676f7fffffff4c4f76444f66555ff7fc4f66",
  "644ff6444f66444f66444f7f7fff7fffffff4f4f6f46cf66eecfee454ff6ccffee4c4f66fffffff55ff76f",
  "6f67ffffff64fff6e4cf67efeffeffffff6c4f7f755f77f44ff66c4f66644ff6755f77644f66644f7f65cf",
  "6ef5df77ffffffeeffeeeecffeffffffecffee7d5ff7644ff7ff4ff6644f67445ff444fff4c4cf65676f76",
  "cccfef4c4ff4444f64cccffc4c4f64644ff4555f75444f6f444f7f45cf6cffffff4c4f644fcf64ffffff67",
  "6f76cfffec4c4f64444ff5fccfff444f654fdff644fff6cfcff767ef76cccfeeffffff44cf6644cff64ccf",
  "66eccffe4fcf6644cf6fffffff45ff6e55df77ffffff46cf66eecfee4fcff6cffffe4ccf66cccffff4cfff",
  "cccfeff45ff4f4fff4fffffff76ff6fccfecfcfff4f4ffe4f44ff4fc4fe4f44ff4f44fe4f55ff7f44ffffd",
  "cfecf5dff5ffffe4ffcfe4feefeff54ff4ffffecfc4fe4f44ff5ff4ff4fccfedf45ff466fff6c4df6f677f",
  "76dddffdffffff445f64ffffff4c5f646f5ff4555f75667f66ffffff4fdf6c55ff754c5ff446df64feffec",
  "455f74ccffec5d5f75fffffff45ff4445f65g144/dcdffc54fff4d4dfe5777ff6fcdfec5c5ff4545fe4545",
  "ff45c5fe4ff5ff454ffef545fe6f45fff55dfec5fdff55ffff456dfe4feffee555ff4dcffec5f5fe5f55ff",
  "5f45ff4545fefc45fffc4fff4c4cf65e76f7ffccfecff4f74c44f64c44ff4cc4f64e44ff4cccfecc44f66d",
  "55f7ff5cffcd5df75ffffffc6cf64eecfecc54f74ccffeccc4f64c44ff5f44ff4c4ff65f6fff4cffff4fff",
  "fffe7fff6ceffefcefff4d7fff5c6fff4feffe4f7fff5c6ffe4c6ffe6c6ffffcfffecd7fff5feffe4ceffe",
  "ceefffcd7fff5ffffffceffecc6fff5f6fff4c6ffe5g144/44fff6f4fff6e6ef67676f76cfffee4c4f7644",
  "4f66444ff64c4f66644ff6444f664f4f66444f7f45cf6e55df774c4f6646cf66efcfeecfcffeccffee6e6f",
  "ff55fff7f44ff6444g10/4fff6f4cff7f76f76fddfffff4f76f44f66f44ff6fc4f66f44ff6f44f66f44f66",
  "f44f7ff5cf6eg14/cf66fecfeef54f76fcffeefc4ff6f66ff7f44ff6f44f67fcdffffdfffffccfefffefff",
  "feefeffffffffcffeffccffffccfefffcffffccfeffccfeffccffffdcfeffffffffccfeffeffeffecfeffd",
  "cffffcffeffccfeffccffffccffffccfef447ff444fff4c4ef65676f7fccefec4c6f74446f64446ff44f6f",
  "64646fff666f66446f66446f7f45ef6c55ff7f4c6ff446ef64efefecf56f7fccfffc6fff66446ff5f4fff4",
  "557f756f7ff6effffeefef676f6f76efefeeffffff7fff776f6ff66f6f66ff6ff66f6f666f6f666f6f7fef",
  "efeeffffffff6f666fef66efefee6f6f76efffee6f6f666f6ff7ff6ff66f6f6f5d5ff55dfff5dddf757f7f",
  "77dddffd5dff755d5ff5dddffd5d5f757f5ff55d5ff55d5f7f5dff7fffffff5ddf7ffd5ff5ffdf75ffdffd",
  "5d5f75dffffd5d5f75fffffffd5ff55d5f75455ff445fff4c5ff65676f76cdcfec4d4f74454f64454ff44d",
  "4f64654ff4555f754f4f66454f7f45cf6c55df754f4f6447cf64ffffff454f74cdffec4d4f64f77ff7f54f",
  "f4454ff5455ff64ffff6cdcfef676f76cdcfef6fff76454f66f54fff4d4f66654ff6ffffff4f4f66676f7f",
  "f5dfff55df77ffffff47cf66efcfee45fff6cdffee6f6f66fffffff54ff6676f67545fffdcffffd4cf6f77",
  "6f7fdccfefffffff5f4f6f544fff5cff6f74ffff544f6f544f6f544fff5fcf6fffffff5c4fff56cf6ffecf",
  "ef55ff7fffffff5c4f6f544ffff44fff766f6f445ff4ffffffdfdff5676f76eeefef4c4ff4444f64666ff6",
  "4c4ff46f4ff4444f64444f6f444f7f45cf6c55df754c4f64f6cf64fffffd454f74ccffecfd5f75444ff5f4",
  "4fff444f65ffffffccfffcc4cf6d676f7ecccfec5d5f7d4f4f6c4f4ffc6e6f6e644ffc444f6c444f6e444f",
  "7fffcf6c55dffd4c4f6c46cf6cfecfec4f4f7fccffec4c4f6cf44ffdf44ffc444f6dg144/6f7ff46ffff4e",
  "fef656f6f76efefef6f6ff46f6f646f6ff46f6f646f6ff47f7f756f6f66ff6f7f6fef6c7fff756f6ff46fe",
  "f64ffffff6f6f74efffecff6f646ffff5ff7ff56f6f65445ff4ccfffcc4ffe5676ff6cccfec4c4ff4555ff",
  "5444ff44f4fe4eccffc444fef555ff7444fff45cfef55dff54c4fe4ffffffefcfec454ff4ffffff4c4fe44",
  "44ff5f44ff4444fe5"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R09NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R09NegXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R09NegXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R09NegXMask3
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R09NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R09NegXMask5
private noncomputable def m6 : Nat := (sunMask% ["g4320/"])
private noncomputable def m7 : Nat := certificateQuadGeo8R09NegXMask6
private noncomputable def m8 : Nat := certificateQuadGeo8R09NegXMask7
private noncomputable def m9 : Nat := certificateQuadGeo8R09NegXMask8
private noncomputable def m10 : Nat := certificateQuadGeo8R09NegXMask9
private noncomputable def m11 : Nat := certificateQuadGeo8R09NegXMask10
private noncomputable def m12 : Nat := certificateQuadGeo8R09NegXMask11
private noncomputable def m13 : Nat := certificateQuadGeo8R09NegXMask12
private noncomputable def m14 : Nat := certificateQuadGeo8R09NegXMask13
private noncomputable def m15 : Nat := certificateQuadGeo8R09NegXMask14
private noncomputable def m16 : Nat := certificateQuadGeo8R09NegXMask15
private noncomputable def m17 : Nat := (sunMask% ["g4320/"])
private noncomputable def m18 : Nat := (sunMask% ["g4320/"])
private noncomputable def m19 : Nat := certificateQuadGeo8R09NegXMask16
private noncomputable def m19c0 : Nat := certificateQuadGeo8R09NegXMask17
private noncomputable def m20 : Nat := certificateQuadGeo8R09NegXMask18
private noncomputable def m21 : Nat := certificateQuadGeo8R09NegXMask19
private noncomputable def m22 : Nat := certificateQuadGeo8R09NegXMask20
private noncomputable def m23 : Nat := certificateQuadGeo8R09NegXMask21
private noncomputable def m24 : Nat := certificateQuadGeo8R09NegXMask22
private noncomputable def m25 : Nat := certificateQuadGeo8R09NegXMask23
private noncomputable def m26 : Nat := (sunMask% ["g4320/"])
private noncomputable def m27 : Nat := (sunMask% ["g4320/"])
private noncomputable def m28 : Nat := certificateQuadGeo8R09NegXMask24
private noncomputable def m29 : Nat := (sunMask% ["g4320/"])
private noncomputable def m30 : Nat := certificateQuadGeo8R09NegXMask25
private noncomputable def m31 : Nat := certificateQuadGeo8R09NegXMask26
private noncomputable def m32 : Nat := certificateQuadGeo8R09NegXMask27
private noncomputable def m33 : Nat := certificateQuadGeo8R09NegXMask28
private noncomputable def m34 : Nat := certificateQuadGeo8R09NegXMask29
private noncomputable def m35 : Nat := certificateQuadGeo8R09NegXMask30
private noncomputable def m36 : Nat := certificateQuadGeo8R09NegXMask31
private noncomputable def m37 : Nat := (sunMask% ["g4320/"])
private noncomputable def m38 : Nat := certificateQuadGeo8R09NegXMask32
private noncomputable def m39 : Nat := (sunMask% ["g4320/"])
private noncomputable def m40 : Nat := certificateQuadGeo8R09NegXMask33
private noncomputable def m40c0 : Nat := certificateQuadGeo8R09NegXMask34
private noncomputable def m41 : Nat := (sunMask% ["g4320/"])
private noncomputable def m42 : Nat := (sunMask% ["g4320/"])
private noncomputable def m43 : Nat := (sunMask% ["g4320/"])
private noncomputable def m44 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [93895, 26664, 37520, 37536, 10023, 107766, 69682, 109169, 27053, 34448, 139833, 26771, 104184,
    26820, 42572, 252724, 10167, 10189, 104094, 94266, 128575, 34560, 100846, 34913, 34776, 10207,
    10213, 78901, 44612, 204, 128602, 107190, 34999, 10590, 268044, 193361, 728, 129167, 400347,
    235399, 330958, 48204, 139869, 217522, 109227, 27871, 205609, 147125, 287313, 49424, 42778,
    260795, 301762, 157986, 272335, 696, 272303, 298951, 34873, 104342, 125568, 107799, 248571,
    64545, 49493, 34962, 11178, 412989, 11853, 1014, 79665, 39175, 70295, 359956, 11956, 248804,
    220388, 221991, 42785, 198447, 226509, 34905, 272410, 40561, 11657, 95359, 169235, 211519,
    280973, 54008, 272367, 180314, 111829, 95286, 35900, 312817, 53887, 268084, 101039, 360396,
    261021, 28334, 70791, 80393, 161527, 167009, 45223, 79967, 44796, 49588, 242857, 128706,
    11166, 104439, 1423, 48951, 260842, 35908, 28226, 124589, 95242, 35921, 61706, 80557, 1308,
    70967, 80354, 12325, 208763, 199782, 1559, 12248, 63686, 68528, 266631, 74273, 39632, 189560,
    35202, 53948, 80100, 299314, 107071, 79725, 71058, 38962, 127405, 269942, 270053, 112399,
    272528, 40576, 229323, 235163, 180794, 243143, 85602, 294130, 101688, 81782, 198663, 28789,
    311108, 114968, 376032, 13700, 101322, 272614, 101758, 280445, 206438, 72875, 28896, 162077,
    13154, 71994, 104943, 82355, 272668, 72117, 96611, 322727, 29879, 143128, 164247, 73137,
    239639, 12594, 180649, 69225, 272682, 196474, 127014, 130121, 188303, 292458, 36113, 124957,
    12707, 272713, 211728, 286914, 72807, 116182, 222786, 71607, 14804, 211800, 201614, 261155,
    177253, 270894, 104690, 272756, 237053, 101807, 198674, 13072, 115032, 180370, 209510, 71898,
    379773, 272790, 151458, 4070, 250151, 272812, 54538, 163183, 222868, 46386, 96576, 67485,
    272107, 158692, 200383, 325227, 65042, 273100, 102145, 233791, 272954, 220839, 55923, 304581,
    190462, 344093, 167255, 55284, 271654, 181530, 199924, 85240, 96060, 166438, 85287, 229860,
    98275, 17488, 272966, 62526, 340066, 305009, 153015, 98398, 97280, 74268, 98417, 147614,
    272550, 96230, 54792, 147450, 38207, 71135, 357346, 36207, 104821, 42900, 300325, 277924,
    158480, 159009, 201020, 335554, 54358, 14866, 272467, 104897, 272771, 2952, 38316, 95865,
    113089, 272636, 71949, 163163, 236185, 270090, 235735, 272835, 116016, 272863, 14218, 66497,
    46412, 272872, 54588, 73105, 167361, 272899, 212199, 117517, 300102, 168614, 29935, 83262,
    151688, 35719, 164545, 304737, 197641, 127458, 105445, 131846, 56327, 96841, 189828, 242374,
    131907, 294340, 198698, 222931, 320664, 241276, 149231, 223046, 3299, 17100, 46515, 201733,
    28637, 144131, 218073, 309038, 46572, 152678, 273200, 291689, 167557, 236921, 69062, 3462,
    273507, 190248, 35746, 98185, 144227, 113410, 241418, 178379, 41207, 405076, 273542, 29146,
    105783, 290227, 51113, 212665, 56484, 171051, 200603, 181586, 294708, 179618, 136892, 288251,
    117237, 62480, 39808, 218482, 74060, 315130, 18170, 47169, 46224, 201485, 132766, 74564,
    131557, 168956, 354974, 30673, 189941, 208317, 158888, 74152, 74187, 200848, 30804, 116703,
    72827, 180809, 54842, 95578, 64995, 116355, 101407, 113073, 29697, 43067, 54447, 211861,
    248002, 200305, 130486, 54976, 72235, 300625, 164493, 162098, 137065, 270124, 261593, 273363,
    31166, 143839, 14393, 273024, 290893, 165871, 277991, 82575, 242434, 85658, 17901, 16552,
    273059, 180936, 226648, 226669, 338139, 40259, 73501, 96885, 223400, 226678, 255910, 198716]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [273413, 65470, 188472, 164590, 222406, 16779, 311163, 40309, 177423, 55224, 250525, 195330,
    273498, 40376, 3364, 255847, 221109, 131181, 164677, 153398, 280173, 190484, 343448, 171220,
    212637, 17371, 273680, 62408, 271580, 405713, 152932, 139143, 123858, 273593, 98323, 97068,
    273615, 82758, 30432, 105188, 105818, 144483, 147883, 159543, 128944, 200687, 273641, 30610,
    55558, 85568, 240525, 205942, 201084, 304308, 273347, 147690, 44248, 29981, 262015, 3085,
    65089, 74485, 127476, 116991, 17122, 41166, 82688, 212613, 15731, 310274, 273573, 262395,
    48683, 270858, 273718, 273749, 171312, 32040, 47198, 230082, 415906, 290929, 244435, 295175,
    198783, 295207, 273878, 300763, 247234, 371969, 262540, 273910, 282810, 262563, 316221,
    262588, 273951, 273967, 341243, 133004, 171489, 396750, 391597, 391627, 315762, 400401,
    400962, 56571, 118389, 244490, 239965, 86364, 327527, 223753, 218692, 274089, 223793, 335779,
    274102, 118506, 250995, 274147, 396776, 274175, 18854, 213451, 244825, 274342, 387630, 376275,
    106134, 258664, 262979, 218863, 57068, 256393, 376298, 376316, 63548, 6424, 234169, 274374,
    367463, 19412, 419921, 274447, 171859, 309538, 110530, 351704, 145714, 274473, 271724, 57276,
    47311, 267757, 274518, 274534, 274544, 19947, 410711, 202421, 274581, 274595, 254094, 376352,
    274618, 126564, 274636, 251433, 125452, 210014, 146103, 296034, 57645, 241152, 6717, 335173,
    350528, 274687, 421926, 431181, 305965, 274704, 323350, 426372, 399748, 390438, 191499,
    283221, 396904, 194729, 354698, 127959, 271158, 20555, 274828, 250069, 127971, 274860, 179983,
    427601, 119027, 263590, 219128, 74735, 162459, 153745, 274880, 376435, 214262, 362833, 292978,
    178025, 274934, 245205, 224521, 167759, 20959, 291774, 224618, 416411, 312477, 355030, 349151,
    256644, 313581, 153970, 75100, 423699, 380509, 275020, 362904, 119220, 275030, 313620, 275046,
    432503, 154165, 338468, 275061, 7122, 372011, 99040, 254795, 275258, 287774, 159824, 231413,
    286351, 275296, 414276, 192045, 412115, 283532, 419316, 21651, 283566, 32962, 367773, 327991,
    386678, 245539, 252170, 258877, 33039, 167891, 387836, 192176, 407915, 326026, 397009, 421966,
    406055, 292675, 227932, 402561, 125034, 275481, 22101, 110805, 385634, 275529, 203120, 275546,
    208389, 275557, 22230, 275587, 33172, 292695, 275628, 346413, 186145, 387446, 275638, 408372,
    275711, 51506, 372047, 214884, 376592, 371308, 59105, 275738, 275753, 264259, 186183, 296938,
    258909, 275781, 332776, 275804, 257186, 75877, 363176, 203354, 155054, 281202, 387307, 33397,
    275856, 8213, 283744, 264305, 245856, 8519, 90231, 109129, 23061, 240134, 328651, 59587,
    276109, 395048, 276124, 270705, 361806, 412274, 276349, 276355, 23663, 425054, 421335, 297355,
    184487, 386897, 276428, 418270, 292257, 276460, 433528, 23835, 278625, 264787, 203920, 276490,
    179289, 91133, 23957, 410481, 184732, 47724, 197171, 276623, 307495, 60381, 382337, 60448,
    343854, 297661, 174485, 193220, 400312, 99867, 264950, 247557, 91416, 47780, 63916, 276703,
    259505, 417451, 359625, 424146, 276719, 364054, 42046, 220318, 340328, 24390, 60617, 399309,
    265079, 386369, 60689, 414604, 38716, 276842, 193310, 114785, 289698, 134074, 276860, 421224,
    265169, 77558, 278715, 246490, 412370, 278722, 134152, 281956, 222228, 363471, 216426, 187984,
    276870, 385905, 401741, 141474, 265248, 403710, 412414, 276970, 329182, 414609, 216503,
    276981, 148429, 356542, 156870, 277017, 174910, 277040, 216530, 257813, 257837, 42146, 25002,
    421485, 277066, 235117, 47933, 238683, 414631, 42269, 134616, 277094, 225926]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [277109, 52008, 308041, 265451, 382447, 277131, 265483, 351416, 308104, 219835, 92476, 219915,
    301492, 176674, 141698, 277363, 420984, 381310, 432654, 279809, 405604, 370507, 269545,
    157278, 111199, 52322, 377161, 108682, 298445, 146837, 165801, 157430, 319140, 93240, 141784,
    258269, 401867, 34182, 330873, 64362, 239265, 277583, 135760, 135787, 277587, 405048, 377216,
    228952, 205047, 242788, 175494, 401921, 226296, 93636, 247017, 277677, 277689, 277708, 100509,
    277718, 277738, 26329, 217347, 235616, 363838, 277747, 141938, 377267, 100518, 26369, 136094,
    412027, 100552, 277788, 138681, 175630, 239493, 423490, 142018, 185711, 78705, 308845]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-2, 1, 1) (0, 1,
  1) c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [49200, 267836, 9980, 48143, 34368, 93962, 48461, 9954, 63128, 78783, 81, 94376, 38844, 128466,
    311019, 243484, 37645, 180177, 142063, 150244, 34545, 125120, 34493, 38924, 123061, 127365,
    208658, 78827, 34447, 282303, 107872, 193350, 157945, 270, 128483, 124416, 161247, 10244,
    53430, 68278, 94837, 53409, 34604, 10159, 27206, 42578, 140003, 100793, 79045, 236137, 268004,
    52742, 53564, 222465, 280306, 277864, 64579, 312797, 27842, 27448, 211492, 48817, 48502,
    69788, 68245, 260967, 48151, 222460, 277855, 147215, 94530, 303719, 27762, 69335, 48479,
    37853, 340876, 94200, 235432, 100998, 108382, 266598, 44598, 282188, 43922, 64940, 158419,
    199736, 176012, 277874, 35834, 125634, 11988, 150768, 300573, 196131, 136611, 1834, 28121,
    12162, 3719, 28421, 150933, 70647, 1238, 161549, 2031, 40759, 36342, 116431, 12309, 42725,
    268233, 158207, 209417, 115864, 168457, 279583, 70540, 1141, 62107, 112315, 140332, 1196,
    272419, 205695, 44760, 208816, 266554, 70632, 44805, 261314, 165841, 12843, 197590, 261332,
    2699, 36260, 169673, 239788, 96468, 340945, 269677, 12471, 14239, 110084, 209208, 103759,
    130542, 117607, 50700, 303259, 40251, 3534, 218432, 97027, 84012, 206098, 64162, 195833,
    261031, 260958, 136433, 28543, 1599, 46122, 28336, 291510, 28361, 108810, 70837, 27534, 70619,
    95278, 68384, 158150, 128648, 52956, 101156, 304208, 344048, 222828, 254967, 280461, 54372,
    247993, 198556, 186684, 277948, 294472, 67170, 242334, 128811, 163141, 14185, 371559, 54561,
    376077, 211559, 270808, 243671, 50603, 38382, 130068, 211895, 164473, 161948, 168444, 72259,
    346747, 256090, 176077, 147677, 130689, 239689, 212268, 50711, 278124, 178272, 17915, 212294,
    83286, 162169, 220559, 117665, 73449, 282681, 126166, 195437, 279637, 97909, 83470, 341014,
    50907, 117709, 278198, 44310, 212069, 108435, 201344, 30201, 335419, 162330, 149281, 152777,
    301853, 43282, 138836, 123806, 96046, 17346, 132425, 187532, 261836, 55439, 278230, 201428,
    206146, 149355, 312408, 20567, 74678, 327836, 377328, 230954, 333954, 114419, 188845, 224891,
    408166, 376582, 422045, 120001, 264379, 307044, 329847, 353058, 382219, 292902, 279960,
    432856, 339390, 165397, 63896, 411134, 330639, 193081, 398523, 339446, 60355, 242640, 138236,
    342553, 276926, 265232, 77762, 307954, 242885, 92097, 382425, 228895, 424519, 278895, 359634,
    176700, 149750, 146728, 217026, 175276, 377500, 108251, 402337, 175322, 100322, 377169,
    291254, 226232, 138608]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-4, 3, 3) (0, 1, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat := [9937]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 7, 7) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27, 166778, 266345, 157746, 10331, 481, 34322, 66339, 94099, 247941, 28007, 10050, 109238,
    196029, 150603, 125501, 94366, 280774, 78921, 178755, 210880, 35101, 150978, 95513, 158175,
    159091, 170981, 312234, 111545, 1101, 70803, 70716, 1435, 112545, 280399, 79539, 163773,
    112373, 280885, 280911, 74298, 104683, 161872, 322338, 175888, 66530, 73420, 97899, 50795,
    50818, 223012, 50927, 147816, 301972, 54684, 123823, 222691, 51655, 23073, 279721, 278828,
    141583, 205123]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 5, 5) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [78798, 157770, 98, 166778, 260663, 39084, 27008, 10331, 198487, 94978, 94099, 26868, 53773,
    139939, 61599, 161260, 79451, 94146, 94366, 281612, 280774, 53837, 38855, 389, 247672, 210880,
    266585, 53846, 35093, 150978, 28446, 158175, 159091, 229650, 170981, 281552, 35027, 158372,
    254480, 70803, 1447, 196106, 112545, 72786, 158140, 79973, 79539, 112373, 280884, 368887,
    365075, 223207, 74298, 29693, 292318, 235549, 169774, 279902, 164192, 66530, 261275, 31045,
    291349, 16523, 190054, 151677, 50927, 301972, 151976, 393428, 54684, 380273, 123823, 252952,
    267455, 179686, 51452, 264034, 343573, 51655, 23073, 406545, 279691, 428660, 146392, 279721,
    141583, 257915, 176663, 185381]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 7, 5) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9937]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 5, 7) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [49200, 27, 9980, 63951, 26636, 48162, 78783, 10047, 180177, 69335, 205441, 61599, 311019,
    94837, 208495, 127365, 124416, 78827, 53430, 94099, 247941, 64517, 79129, 103042, 66339,
    69874, 312797, 268004, 243499, 10050, 94200, 78921, 39273, 175725, 240718, 109238, 10550,
    69780, 44557, 187409, 49445, 64583, 11888, 28007, 27762, 26991, 94015, 277855, 27545, 481,
    10994, 210880, 95065, 236145, 68296, 247672, 28421, 179059, 268072, 94366, 158175, 300290,
    254350, 163827, 293876, 37749, 44598, 12141, 35229, 199736, 266598, 100998, 112545, 95671,
    12042, 44801, 187045, 54061, 42725, 44049, 70803, 150768, 1435, 1447, 70837, 136611, 80412,
    95513, 64940, 11533, 68384, 150933, 38223, 124624, 14829, 2043, 14239, 284731, 282247, 153418,
    222691, 195833, 2281, 44685, 136433, 209417, 125634, 95120, 35101, 70716, 268469, 140332,
    70619, 44760, 1208, 54035, 325650, 255885, 277909, 368887, 81274, 303992, 344048, 254975,
    164012, 35565, 280125, 96405, 201062, 279310, 277948, 273308, 229477, 247756, 129483, 282446,
    256052, 54561, 116431, 164473, 72166, 127623, 195412, 241330, 270176, 335643, 170972, 110234,
    164667, 66611, 63444, 151976, 235557, 351090, 294898, 261715, 3534, 229808, 271645, 56085,
    15835, 85171, 102299, 15978, 186034, 237192, 199953, 271675, 144474, 278230, 331339, 304991,
    241082, 248016, 141037, 63490, 186737, 278268, 1101, 95199, 1760, 291506, 28361, 28121, 11255,
    176012, 115727, 165841, 158981, 176860, 81139, 250650, 158496, 270012, 72896, 268284, 313165,
    166831, 82936, 247993, 13960, 161872, 200227, 2251, 236556, 67170, 13125, 97597, 261218,
    96492, 5358, 35618, 66492, 239586, 97606, 272827, 43103, 14260, 211895, 161948, 206615,
    304452, 55745, 129347, 40842, 131899, 40251, 223373, 97880, 125265, 188359, 83466, 4205,
    223012, 241282, 292329, 117699, 278198, 262090, 212069, 311182, 167532, 280145, 147816,
    301972, 82749, 56033, 229777, 152777, 5609, 55318, 312167, 17346, 51100, 278220, 187532,
    97027, 132506, 181716, 227839, 65726, 206816, 149331, 261468, 67595, 270821, 17563, 201444,
    144538, 195447, 152052, 220447, 400640, 376097, 270836, 141079, 137684, 63255, 68806, 74216,
    385543, 41743, 179686, 407879, 115322, 99059, 387400, 110829, 281782, 173137, 33198, 399812,
    283655, 377943, 275683, 99231, 395362, 377642, 22328, 340230, 283712, 278483, 280921, 367880,
    109139, 278534, 247493, 90480, 102815, 276383, 367256, 168142, 336689, 281895, 247791, 278687,
    354343, 312600, 240653, 219759, 278828, 373681, 228895, 278832, 25115, 238755, 269418, 400563,
    232792, 278895, 278981, 278997, 157170, 149750, 420842, 360206, 100261, 269523, 25805, 148542,
    279036, 308509, 277462, 157345, 404768, 402337, 175322, 271975, 406404, 374511, 289894,
    289916, 291254, 204798, 389453, 399527, 48072, 290795, 217204, 329477, 205123, 26349, 217413,
    279152, 400781, 38737, 93765, 354928, 129110, 415651, 78641, 43529, 129123, 93829, 106952,
    157611, 329614, 279221, 277801, 157727]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-4, 1, 1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [267836, 48143, 34382, 93962, 9954, 166778, 34322, 63128, 63165, 157746, 37645, 128466, 193350,
    115374, 208658, 27206, 140003, 150244, 161247, 111545, 34545, 48461, 38924, 48151, 100793,
    125501, 279276, 147215, 260967, 34493, 48479, 38795, 258384, 178755, 64064, 108382, 277864,
    282188, 11988, 70540, 1141, 180322, 43922, 1196, 79539, 70632, 3719, 112373, 208698, 13605,
    169673, 12471, 82653, 46670, 64162, 46122, 168457, 28336, 266554, 158419, 70645, 261314,
    54286, 13719, 2699, 74298, 13064, 96468, 201138, 82265, 14185, 96531, 36342, 116776, 270808,
    243671, 50603, 38382, 130068, 38391, 110084, 277874, 250442, 73449, 299557, 130821, 131026,
    167220, 167573, 162330, 43282, 290837, 331543, 84088, 280569, 376582, 412760, 192338, 22265,
    215496, 292902, 279960, 204006, 361151, 60468, 279721, 92312, 424519, 363572, 141583, 240920,
    350374, 217026, 282058, 377169, 246903, 394153]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 3, 3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [111266, 37517, 166778, 38754, 260668, 157746, 115374, 63165, 45721, 39084, 38809, 38925,
    222521, 673, 279566, 103087, 111545, 107879, 27726, 260684, 259220, 49329, 27206, 46073,
    94175, 11428, 52596, 279251, 64064, 140305, 95386, 108382, 79539, 258384, 37705, 12201, 64798,
    136413, 70877, 70819, 158139, 104594, 150564, 180437, 223173, 81901, 365074, 74298, 72075,
    82439, 130270, 335671, 181222, 70899, 80501, 11682, 161504, 108810, 28102, 49941, 150631,
    39857, 266483, 147434, 70645, 1937, 261151, 82860, 30843, 166981, 243697, 103437, 161854,
    97488, 65024, 17792, 12488, 136591, 206581, 239835, 315613, 201726, 36373, 55740, 279372,
    279376, 84631, 288201, 73509, 83490, 376081, 82653, 55056, 96943, 209670, 279392, 31671,
    278044, 153483, 261820, 237224, 205811, 137620, 97141, 282607, 262262, 31925, 228121, 98406,
    178428, 365262, 433033, 21938, 264105, 214776, 296845, 222114, 89440, 89464, 225080, 377965,
    8140, 403813, 134660, 279518, 92312, 242903, 228927, 61293, 404845, 78618, 419297, 412726,
    93815]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 1, 1) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [267836, 63070, 34382, 38754, 93962, 9954, 98, 166778, 63128, 63165, 37645, 115374, 10466,
    27206, 140003, 161247, 48461, 39084, 38925, 38795, 409806, 34493, 266458, 322198, 70540,
    46073, 260967, 94146, 79586, 45960, 258384, 277866, 30709, 150631, 158419, 79539, 266483,
    208698, 278044, 228409, 12201, 11682, 260958, 44658, 28543, 28208, 28336, 108810, 95386, 1196,
    266554, 28585, 39857, 3719, 70645, 161854, 288102, 81901, 304208, 74298, 54877, 177357, 13064,
    128811, 128662, 14185, 140343, 270808, 110084, 170055, 116514, 288201, 50927, 167573, 162330,
    153483, 236949, 363061, 192134, 280569, 427854, 33103, 177168, 90529, 203843, 280239, 258975,
    279721, 92312, 42333, 242905, 92495, 228927, 258174, 281442, 282058, 282083, 239314]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [111266, 315665, 37517, 260668, 93962, 166778, 34322, 150244, 38754, 157746, 115374, 111816,
    34493, 63165, 293647, 266345, 38924, 193350, 125501, 208658, 11213, 10159, 45257, 80322,
    222246, 124893, 249964, 111545, 52596, 94175, 34955, 108382, 150564, 37705, 64162, 70899,
    140305, 70877, 1617, 1196, 38120, 208698, 13719, 66479, 80337, 11666, 46122, 158238, 161504,
    279583, 28336, 11988, 70819, 266473, 111847, 43922, 158139, 150631, 158419, 70632, 147434,
    13605, 197590, 81220, 81901, 65024, 136591, 12553, 110084, 130270, 84639, 149212, 83530,
    376081, 396674, 82653, 167220, 137494, 278044, 290837, 304952, 153483, 261820, 256008, 46670,
    85358, 237224, 282607, 97170, 5091, 228121, 21938, 376582, 264105, 89440, 377965, 373671,
    324625, 424519, 363572, 394153, 248556, 329507]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [49200, 267836, 27, 9980, 166778, 63070, 93962, 34382, 48461, 63128, 9954, 157770, 98, 78783,
    94146, 61599, 94376, 63165, 27206, 94839, 94099, 161247, 37645, 123061, 79045, 34604, 311019,
    66339, 312797, 140003, 53430, 124416, 34493, 78827, 127365, 100793, 268004, 235146, 279864,
    260967, 129739, 187409, 38795, 39084, 48151, 27545, 34824, 268072, 157892, 277855, 10994,
    49445, 281612, 277866, 158419, 208698, 235432, 69780, 94366, 147215, 281552, 247672, 284612,
    210880, 112545, 258384, 158175, 68506, 108810, 70540, 180322, 150978, 95671, 44598, 35834,
    100998, 282178, 287236, 1093, 95199, 1447, 1141, 70632, 239788, 170981, 63771, 254350, 136433,
    168457, 28336, 35093, 70803, 62107, 28121, 1196, 70619, 266554, 79539, 158150, 112373, 368887,
    344048, 103644, 229650, 116431, 161948, 131899, 40251, 279637, 167573, 63444, 151976, 315053,
    181109, 152809, 83823, 43282, 85171, 310903, 96046, 117137, 54684, 30357, 322240, 42725,
    11682, 30709, 260958, 97326, 291510, 28361, 196121, 95278, 205695, 44760, 3719, 115727, 12092,
    28421, 261314, 197590, 161549, 304208, 74298, 222828, 339661, 177357, 13960, 13064, 2189,
    116706, 200227, 236556, 128811, 40079, 261228, 4056, 14185, 109743, 96531, 279902, 270808,
    50603, 38382, 14260, 292475, 130068, 110084, 266783, 71494, 130542, 129347, 262367, 170055,
    126166, 195429, 97899, 97909, 299557, 83466, 222970, 270176, 138808, 341014, 50907, 50927,
    278194, 212069, 301972, 335419, 132187, 282578, 66611, 212386, 82749, 235557, 344075, 255958,
    110258, 138836, 15793, 281626, 187532, 97027, 152904, 281706, 236949, 380273, 242918, 299588,
    222691, 291727, 206820, 144474, 179686, 315373, 363061, 280569, 183554, 51452, 33103, 387400,
    412760, 422045, 281782, 51655, 23073, 166917, 382219, 177168, 279960, 259663, 281856, 102819,
    367256, 379659, 198130, 281893, 423403, 328929, 354343, 33716, 279721, 258978, 122074, 424519,
    238723, 242905, 141583, 257915, 176663, 359634, 135279, 149750, 146728, 25805, 308509, 277462,
    282058, 402337, 384446, 359558, 342987, 291254, 279103, 242736, 282083, 282106, 308676]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [78798, 63085, 142063, 260663, 270, 81, 243484, 68278, 208658, 53773, 125120, 34712, 180177,
    243499, 150244, 94200, 34447, 42578, 34545, 70132, 205495, 280774, 11790, 139939, 95074,
    94401, 38924, 247078, 48479, 193350, 279276, 266380, 266585, 199736, 1238, 27448, 189229,
    189304, 150768, 266598, 163773, 70647, 68296, 14239, 49519, 52570, 235276, 11241, 64162,
    254480, 53837, 44658, 209417, 196131, 63706, 158140, 12162, 266483, 28446, 12843, 223207,
    186684, 3034, 130232, 209208, 73449, 30201, 338277, 152777, 5609, 253562, 183568, 264034,
    224891, 376582, 376796, 192972, 411134, 108251, 175322, 370567]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 7, 3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [78798, 9985, 10466, 81, 260663, 481, 125120, 68278, 180179, 243499, 94200, 53680, 11790,
    222548, 49519, 78921, 79586, 68296, 94401, 235276, 64517, 70132, 322198, 10050, 11241, 266585,
    48479, 209417, 95120, 39857, 266598, 70647, 5609, 52570, 37749, 158373, 44658, 35229, 163827,
    150768, 293876, 80432, 95529, 150633, 199736, 266483, 46073, 81901, 261542, 280931, 169774,
    268176, 73449, 4158, 116514, 130821, 282255, 271645, 144246, 178203, 102299, 264034, 90529,
    25115, 281442, 269523, 279036, 135814]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 5, 1) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [100632, 78798, 63085, 9985, 10466, 270, 125120, 81, 68278, 180179, 243499, 49308, 48163, 34712,
    53680, 79586, 70132, 11790, 222548, 139939, 10050, 94401, 42578, 205495, 189229, 205671,
    95074, 49519, 11241, 266380, 247078, 266585, 189304, 39857, 163773, 288019, 52570, 158373,
    44658, 35229, 63291, 293034, 293876, 158140, 46073, 12843, 261542, 294450, 169774, 130232,
    268176, 116514, 196631, 30201, 132194, 338277, 151984, 4906, 102299, 117877, 289110, 183568,
    224891, 215951, 297453, 370567, 138645]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 7, 1) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [78798, 142063, 34322, 81, 481, 243484, 150244, 68278, 180177, 125120, 208658, 34545, 193350,
    78921, 94200, 38924, 79586, 68296, 28007, 10050, 279276, 266585, 108382, 199736, 1238, 27448,
    96468, 48479, 266380, 53837, 209417, 150768, 196131, 266598, 70647, 27762, 14239, 3534, 64162,
    35229, 80412, 293876, 158140, 208816, 68384, 165841, 12843, 280911, 186684, 322338, 277948,
    269677, 200354, 73449, 130821, 147816, 132194, 152777, 282255, 144246, 242448, 5609, 17346,
    253562, 224891, 376582, 90529, 376796, 192972, 311944, 411134, 60468, 278828, 175322, 135814]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 5, 3) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [9937]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 24 30 m17 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [9937]
private theorem eq18 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-2, -1, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [267836, 26610, 166778, 63056, 48461, 63107, 43848, 78827, 127365, 10050, 27045, 52570, 268004,
    69804, 64517, 169435, 26763, 124487, 10179, 78901, 26938, 64479, 45764, 27135, 66339, 94099,
    34780, 26771, 63165, 104074, 94401, 38809, 69941, 43712, 48236, 243499, 49248, 111564, 27289,
    161260, 260812, 70132, 277855, 10908, 248848, 79510, 39304, 217522, 109227, 260771, 187409,
    125568, 79784, 10994, 45960, 94768, 69005, 287961, 129167, 322198, 217501, 243126, 10798,
    247672, 64064, 150992, 289991, 11750, 79665, 46073, 27754, 35101, 62107, 266483, 169538,
    129802, 369117, 11272, 79809, 322460, 268144, 220390, 221987, 80260, 111829, 63721, 80102,
    254350, 70837, 412989, 53700, 221970, 140034, 114923, 287984, 368302, 12097, 348605, 195814,
    112373, 288019, 28208, 71075, 39857, 11888, 272367, 11682, 147228, 176012, 199241, 288041,
    127405, 28137, 300353, 35229, 70803, 1093, 1760, 112568, 12092, 1477, 38962, 1435, 293876,
    266554, 28334, 1559, 11428, 49588, 95199, 53887, 1689, 95386, 227849, 68506, 223112, 39899,
    116078, 44828, 288067, 288063, 3796, 127068, 80728, 13539, 112342, 255885, 161854, 250211,
    223173, 303944, 116236, 69038, 186353, 71692, 222627, 400875, 74298, 362080, 201020, 201645,
    96382, 226781, 96428, 50526, 103344, 242334, 261363, 97597, 4043, 65316, 4070, 3751, 69225,
    272532, 126969, 38173, 189661, 308900, 288149, 114942, 272713, 82836, 12726, 29487, 321435,
    13623, 13652, 81901, 320075, 272121, 29614, 159009, 272751, 72896, 163928, 197264, 35565,
    205942, 280125, 54358, 313165, 177357, 201062, 200227, 2211, 201084, 175884, 29697, 95830,
    54447, 379773, 180829, 272636, 71949, 370668, 109743, 96556, 261248, 14218, 266783, 226856,
    164473, 268176, 217707, 158694, 200383, 84601, 218300, 233770, 55806, 83477, 222970, 270176,
    117712, 72515, 187176, 85684, 113228, 4384, 290206, 73748, 288223, 5560, 187208, 304894,
    30178, 304337, 41166, 312977, 66611, 151976, 312167, 271580, 164404, 166452, 80412, 138743,
    127043, 299329, 222730, 222743, 180589, 286914, 176860, 195657, 300327, 288102, 81274, 68625,
    211542, 2886, 277948, 151205, 127556, 291560, 128811, 168502, 211715, 250147, 272812, 67187,
    158181, 169745, 82417, 159144, 284731, 12488, 272874, 125237, 130502, 229370, 123675, 82491,
    180649, 151603, 195404, 14332, 278050, 143848, 15085, 268351, 152298, 85658, 105424, 129347,
    46451, 131882, 96829, 40251, 96841, 189818, 97880, 65089, 116514, 273403, 226678, 222931,
    273409, 223039, 188472, 329659, 153264, 326651, 130846, 117709, 262115, 383531, 4493, 64206,
    31415, 117809, 53135, 159384, 16997, 187191, 72625, 268385, 49189, 105683, 243962, 62326,
    67050, 113372, 218057, 195330, 273498, 140471, 176185, 151903, 267110, 162000, 152678, 273200,
    167573, 69070, 212613, 235557, 38461, 110258, 69081, 85171, 405266, 362011, 310903, 303288,
    48664, 102287, 303214, 102299, 424241, 84012, 288344, 291723, 82758, 212693, 144474, 149331,
    211607, 198654, 95708, 376049, 288083, 200152, 255535, 270894, 14876, 64995, 367342, 54426,
    236185, 350475, 235549, 201222, 72075, 270808, 206581, 167361, 73137, 206615, 103467, 220531,
    254958, 217995, 40820, 97712, 74383, 270030, 151677, 228260, 83248, 284775, 270153, 304737,
    241330, 105445, 288291, 123417, 288201, 261621, 212028, 138808, 102145, 300509, 137267,
    278194, 4380, 137304, 116993, 201266, 241366, 212343, 4577, 243942, 43256, 55170, 243178,
    50202, 131018, 250525, 178339, 211121, 144131, 218073, 212757, 46572, 84995, 56033, 131181,
    282255]
private theorem eq19c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [17250, 15731, 56064, 344093, 56085, 17272, 271654, 51100, 212651, 56484, 205778, 62446, 227839,
    123858, 288255, 14664, 206816, 325248, 256047, 36113, 379811, 158496, 13072, 2194, 340647,
    272668, 233719, 371614, 164501, 270124, 140662, 282458, 17919, 112783, 164545, 65410, 73501,
    193617, 159333, 211009, 371572, 82688, 35746, 309195, 3534, 229808, 241418, 31751, 62454,
    273593, 273615, 423070, 365528, 431121, 415906, 381506, 141089, 18286, 273825, 288415, 352036,
    196722, 188605, 400941, 262540, 288421, 123956, 330020, 195494, 181992, 98562, 418692, 354197,
    268803, 337429, 250958, 376135, 335713, 268847, 147994, 282884, 352144, 129388, 110423,
    288524, 244523, 127145, 274056, 287496, 253806, 343784, 316580, 197870, 105881, 288550,
    270246, 18854, 380342, 230361, 320491, 288573, 253012, 6014, 380358, 145241, 282995, 145322,
    201862, 262794, 427912, 86652, 415083, 249058, 288617, 241470, 375474, 244733, 323118, 171719,
    6364, 209874, 288645, 202074, 270633, 67677, 288677, 288694, 357526, 6433, 417784, 295736,
    432984, 374168, 288716, 432763, 431032, 6598, 383210, 237689, 267350, 87140, 422125, 138061,
    427585, 288720, 288745, 288752, 422078, 431317, 288821, 332081, 149626, 274593, 344772,
    271779, 142514, 288870, 209998, 356950, 224315, 387710, 74678, 283298, 153708, 274860, 290459,
    353993, 288890, 20756, 422199, 288905, 426923, 392177, 20800, 269092, 187865, 87965, 288927,
    404299, 47406, 228553, 362906, 251635, 380522, 364558, 327909, 369832, 75230, 183041, 380537,
    338504, 154207, 312030, 161659, 433582, 183096, 289040, 289061, 417895, 429547, 354092,
    338555, 348185, 390521, 176321, 417437, 7451, 32865, 380579, 32892, 21438, 380604, 88609,
    188826, 289078, 275295, 289094, 192065, 252062, 379108, 21620, 289110, 21852, 252156, 427854,
    275377, 88934, 47476, 183554, 289151, 361960, 202958, 306519, 401410, 407224, 387400, 289232,
    203042, 289253, 385634, 365150, 58950, 281772, 214776, 275573, 186153, 242589, 237864, 249904,
    377718, 397837, 385748, 341980, 89886, 120532, 283872, 276005, 394406, 379610, 341989, 427927,
    264351, 215360, 380752, 8397, 186262, 166897, 90244, 380773, 23019, 339966, 369981, 59551,
    420109, 76589, 59565, 90429, 215548, 363355, 289335, 238386, 90567, 380829, 240889, 289369,
    289386, 210331, 353229, 238459, 289429, 423332, 59752, 59775, 155821, 241786, 289487, 207555,
    289491, 269270, 257448, 342318, 121097, 51735, 430812, 410402, 156021, 270326, 270705, 102801,
    99665, 44509, 90727, 23664, 281856, 380889, 367256, 257472, 178885, 289580, 187346, 379659,
    23710, 174243, 108667, 269321, 349652, 276490, 289603, 328929, 289631, 204028, 204041, 342405,
    336748, 423799, 184732, 340290, 91182, 289647, 156410, 289663, 342498, 425230, 406264, 246368,
    324490, 403782, 235887, 134544, 280039, 280240, 238681, 42269, 238695, 257882, 258975, 53321,
    354312, 279518, 404715, 373681, 92312, 284332, 258978, 216707, 47940, 42333, 413813, 242903,
    325473, 269418, 176640, 382479, 257915, 232792, 265503, 403892, 259984, 269434, 358977,
    271940, 175081, 336978, 138320, 78379, 289795, 337021, 135119, 92690, 359518, 399460, 78492,
    284424, 396584, 427938, 141665, 301492, 359634, 135279, 258174, 157140, 25657, 100246, 25665,
    395998, 149750, 239077, 289827, 381310, 289846, 308402, 373883, 162933, 409524, 269545, 25805,
    289861, 157299, 269848, 135604, 289894, 289916, 122526, 125467, 371844, 319181, 266000, 52441,
    204809, 135760, 380970, 135814, 289923, 210576, 351515, 217255, 242775]
private theorem eq19c450 : m19c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [49200, 93950, 100632, 63085, 34382, 48163, 98, 63128, 157770, 9985, 37536, 93954, 78783, 38795,
    42572, 10207, 49519, 109169, 34712, 129739, 26904, 104094, 61599, 38925, 430, 235259, 39084,
    69780, 69686, 100793, 140003, 49308, 10244, 126931, 312797, 125523, 42578, 37623, 34448,
    139833, 94366, 94266, 311019, 272227, 94146, 79085, 10466, 206, 199386, 78989, 235146, 269872,
    115586, 1141, 27008, 277828, 49651, 150478, 34905, 180179, 10700, 242121, 150057, 52651,
    11569, 300290, 235276, 79586, 34824, 28535, 104134, 54008, 268072, 205671, 103146, 272299,
    150894, 180322, 280973, 39175, 409806, 400347, 136433, 61777, 3719, 198447, 180268, 97326,
    95242, 115727, 42799, 11375, 239788, 139869, 53948, 254480, 63291, 48951, 62267, 42725, 35908,
    64866, 61706, 12248, 30709, 287236, 124589, 80354, 293034, 198147, 1834, 150912, 12885,
    223207, 206438, 13960, 116706, 67170, 113089, 140175, 82464, 67209, 85726, 104739, 44598,
    189304, 266585, 44658, 96096, 1599, 70791, 291510, 1447, 109985, 140332, 95278, 53756, 95671,
    44796, 79539, 158150, 14787, 408414, 261542, 82891, 28914, 339661, 335554, 2099, 304228,
    291532, 13064, 104897, 40079, 380997, 248002, 39775, 294082, 96576, 116431, 161948, 14393,
    233732, 130720, 195429, 97899, 84708, 147768, 36552, 304828, 294615, 267075, 240726, 55224,
    236921, 320719, 63771, 85240, 291619, 117196, 100998, 158373, 107071, 1423, 1308, 28361,
    68528, 115819, 67000, 161527, 44760, 208763, 95529, 170708, 261151, 52956, 376032, 12851,
    81282, 3935, 186389, 96337, 280461, 268284, 104690, 36299, 226805, 28995, 116776, 291349,
    54588, 211895, 130542, 127809, 212468, 72259, 97704, 273347, 143886, 127280, 50711, 82575,
    290070, 355314, 220559, 35719, 73366, 194171, 279376, 249765, 242376, 131907, 96911, 299557,
    198716, 74485, 127476, 50907, 40274, 164590, 212069, 300644, 113207, 36530, 65549, 66845,
    118090, 63379, 5499, 68729, 51012, 31467, 280153, 267090, 30212, 162330, 273507, 338277,
    137489, 167255, 4906, 229834, 187145, 281706, 229860, 200616, 132591, 242918, 65726, 97068,
    117237, 274828, 178025, 32688, 196885, 236194, 291760, 416411, 275001, 406729, 344940, 99040,
    219255, 338531, 258770, 385505, 21266, 306349, 271809, 251825, 390919, 275481, 214743, 379198,
    167922, 89943, 89957, 324247, 371440, 377401, 184094, 379234, 410351, 382257, 69146, 347514,
    395828, 174019, 293365, 314210, 99680, 433585, 388059, 156233, 215951, 339395, 276549, 297661,
    277109, 278832, 241850, 284338, 52078, 204443, 398161, 122269, 210534, 433601, 277398, 298328,
    277420, 157278, 148543, 308509, 359558, 291254, 242092, 405048, 377216, 138645, 433187]
private theorem eq20 : m19 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27, 43540, 266306, 126914, 78798, 9954, 37520, 10213, 37645, 260646, 124416, 27206, 255597,
    94376, 123061, 95074, 139939, 298951, 157892, 112091, 79924, 205495, 112131, 289952, 109376,
    125120, 157986, 282178, 158140, 235432, 10280, 94705, 35834, 12002, 64898, 28121, 28273,
    163773, 28421, 103644, 319437, 201194, 14185, 169774, 130232, 110084, 56327, 279637, 97909,
    46948, 105590, 196631, 170470, 315053, 62376, 15793, 281626, 212665, 132510, 196642, 47417,
    154323, 421335, 297453, 319140, 291464, 141784, 100396]
private theorem eq21 : m20 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 7, -1) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [27, 43540, 126914, 37520, 195200, 260646, 10213, 107879, 94394, 150281, 208154, 34638, 49283,
    69646, 157892, 28007, 107848, 38892, 266458, 247941, 10332, 279275, 235399, 289952, 27355,
    28102, 199648, 201194, 10280, 142056, 147235, 260892, 54877, 288281, 169774, 401975, 109487,
    64752, 101208, 129947, 136609, 268469, 1196, 272720, 321359, 126077, 163386, 66497, 31035,
    248276, 147743, 212014, 4205, 108424, 262107, 65199, 44901, 196235, 260313, 187515, 62376,
    85131, 290100, 132510, 196642, 433528, 340307, 278923, 185449, 405604, 269521, 157401, 239161]
private theorem eq22 : m20 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 5, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 24 30 m22 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [78798, 126914, 195200, 114804, 37520, 37645, 205380, 34638, 208467, 93987, 260646, 107879,
    49283, 27206, 94394, 78847, 94376, 10417, 312118, 139939, 69646, 38855, 94559, 247, 266458,
    10332, 298936, 272170, 289956, 248841, 112131, 64898, 235424, 101045, 10280, 142056, 266439,
    147235, 68395, 166259, 201194, 401975, 85131, 109487, 123180, 101208, 261043, 80432, 42872,
    158952, 128546, 70375, 261314, 38228, 321359, 344048, 126077, 248886, 272467, 201029, 35625,
    195300, 288281, 169774, 71479, 83272, 248276, 147743, 185975, 97909, 212014, 108424, 73722,
    262107, 65199, 44901, 344153, 170470, 220430, 144214, 315053, 290100, 212665, 132510, 388417,
    396143, 20959, 358368, 47417, 325712, 269254, 282222, 297453, 99765, 330136, 291464, 100396]
private theorem eq23 : m20 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 7, -3) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [27, 43540, 266306, 9954, 37520, 10213, 37645, 107879, 27206, 107766, 123061, 94376, 208495,
    481, 157892, 38892, 247941, 298951, 37749, 301762, 27355, 189529, 266458, 157986, 248571,
    94705, 109376, 272720, 235399, 282178, 201194, 97909, 85131, 136884, 299314, 70540, 158419,
    28421, 208698, 14804, 280445, 344048, 103644, 40091, 14185, 169774, 110084, 147739, 56327,
    279637, 282578, 63445, 315053, 43282, 144246, 178203, 153483, 132510, 392228, 355188, 23663,
    421335, 433528, 405604, 269523, 279036, 319140, 141784, 100396]
private theorem eq24 : m20 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 5, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [48100, 43546, 38764, 69646, 48163, 195200, 9985, 10025, 310119, 260646, 208154, 48884, 295,
    45204, 235259, 107879, 38925, 293732, 180179, 199436, 42578, 39084, 26884, 69686, 206, 94041,
    161316, 199386, 293647, 205393, 150281, 49283, 79144, 61579, 312797, 43708, 27308, 94850,
    312152, 157892, 10451, 247941, 300238, 94594, 266458, 178760, 28304, 115584, 109238, 247,
    43741, 229040, 199648, 28007, 79019, 103258, 565, 189258, 136264, 104366, 199668, 78921,
    285986, 126931, 193417, 139361, 136377, 104123, 331041, 163826, 289974, 11569, 280973, 177920,
    27568, 45888, 53913, 64707, 11920, 129771, 103489, 45216, 220130, 112163, 108292, 38892,
    261021, 63291, 129947, 293038, 39536, 163882, 268097, 95405, 79972, 42965, 315681, 271484,
    12226, 101208, 136433, 163793, 46254, 115886, 64884, 136609, 1826, 39619, 11082, 205884, 1336,
    158952, 255740, 272092, 147245, 64866, 79725, 44658, 158043, 1443, 70503, 28102, 158267,
    54016, 80956, 13464, 130120, 236425, 294125, 243626, 271545, 199840, 116365, 14200, 130463,
    303186, 201726, 130542, 260842, 68377, 96096, 290026, 1617, 80354, 28361, 70819, 80383,
    101602, 45380, 49932, 67002, 64921, 49950, 12040, 49651, 147434, 158150, 150933, 205896,
    13485, 255545, 268511, 148720, 196497, 62164, 193551, 12971, 54877, 178048, 127799, 293235,
    290149, 226805, 101415, 35625, 164156, 243661, 151500, 389022, 288281, 109553, 243776, 43107,
    39775, 81516, 13323, 12522, 271409, 209227, 261593, 147743, 50171, 105503, 116956, 44310,
    116991, 108048, 31467, 280516, 55228, 206042, 401975, 195725, 98129, 270602, 304583, 229791,
    320097, 320719, 14605, 187137, 381383, 55484, 123180, 48598, 39852, 291506, 63686, 268469,
    293889, 11505, 260892, 1857, 2371, 96160, 200011, 149132, 180794, 5321, 292458, 142863,
    303149, 2251, 180618, 229477, 304253, 261237, 400625, 46416, 130486, 151539, 290163, 243297,
    367315, 261302, 161948, 14980, 103748, 127823, 310887, 268584, 180832, 95943, 212468, 84406,
    262335, 237106, 130648, 299532, 277978, 127282, 290070, 83272, 143263, 279352, 248276, 159269,
    340999, 97899, 179490, 222986, 165881, 212014, 83490, 74485, 281035, 108424, 163221, 97988,
    84740, 337601, 300519, 243905, 290095, 270207, 65199, 250474, 229519, 180659, 74534, 255788,
    286257, 105033, 4414, 130904, 15353, 288307, 132083, 113382, 209278, 30174, 382932, 66604,
    259756, 331713, 290217, 85068, 209343, 187515, 18070, 4904, 62376, 181134, 61976, 55376,
    290100, 54695, 15995, 380273, 206078, 152920, 144445, 331711, 271675, 208301, 212102, 212862,
    48709, 374654, 218633, 194415, 290307, 268799, 139572, 369605, 390806, 416321, 274088, 223816,
    352315, 19234, 323139, 360211, 202178, 414766, 191247, 249678, 309581, 394958, 213773, 213781,
    89767, 22724, 339117, 215210, 275952, 285151, 76212, 420935, 324247, 120590, 377410, 128238,
    278522, 76472, 283969, 379235, 264462, 115338, 250040, 417325, 90810, 381251, 264674, 433528,
    215862, 269328, 276509, 339359, 60156, 215951, 339394, 276549, 378008, 333143, 376876, 423410,
    349718, 227536, 403831, 25115, 25182, 342803, 33836, 386136, 424039, 134845, 210534, 92629,
    259053, 422468, 433601, 265767, 25700, 345977, 269521, 308509, 359292, 242092, 337965, 175495,
    233342]
private theorem eq25 : m19 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-4, 1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [9937]
private theorem eq26 : m25 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 3, -5) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9937]
private theorem eq27 : m25 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 1, -7) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [52544, 34310, 63128, 48119, 26602, 93962, 48806, 94266, 34638, 10280, 69780, 534, 10332,
    189459, 186886, 49308, 208467, 10417, 338055, 260746, 28453, 291007, 277866, 11178, 44655,
    10466, 235146, 38819, 26904, 157860, 440, 142056, 104204, 94146, 129888, 180268, 268072,
    300290, 34694, 42693, 53564, 66478, 139025, 53968, 104739, 39377, 95653, 68395, 351558, 1924,
    101173, 54557, 206542, 244028, 269686, 162306, 94479, 1615, 46694, 162038, 299078, 140324,
    53756, 42870, 272170, 95671, 53856, 64972, 248878, 194003, 148768, 189715, 325769, 200205,
    109533, 163403, 331074, 158708, 72259, 176083, 186711, 44255, 355314, 290901, 340921, 127458,
    50777, 170350, 152434, 50907, 170930, 271600, 338277, 152739, 315050, 164677, 47045, 140958,
    294707, 17472, 291402, 148042, 341434, 381349, 324213, 184094, 173684, 414410, 280921, 339786,
    326169, 293354, 349487, 90783, 106620, 165384, 165484, 146466, 257975, 277277, 351434, 267594,
    390179]
private theorem eq28 : m25 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 3, -7) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 24 30 m28 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [9937]
private theorem eq29 : m25 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 1, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [93950, 34310, 126914, 114804, 26602, 69646, 63085, 100632, 48163, 48806, 63128, 9985, 34382,
    195200, 93962, 260646, 208154, 26904, 38795, 45736, 129739, 136208, 34638, 310119, 235259,
    42568, 10280, 61552, 39084, 430, 42578, 69780, 150281, 125523, 94266, 49283, 107879, 10466,
    78847, 69686, 208467, 180179, 247, 312797, 199436, 206, 94366, 142056, 260746, 94394, 43708,
    27308, 10417, 49308, 34694, 38925, 189467, 161316, 266458, 205595, 269872, 43741, 163826,
    289956, 235146, 139833, 53913, 28007, 94045, 126931, 28453, 242121, 11182, 10332, 298936,
    266428, 28304, 136609, 289974, 44655, 52651, 260988, 104134, 11569, 104184, 94146, 136264,
    176829, 115584, 235127, 150526, 199648, 101045, 10451, 104204, 10700, 300238, 28535, 61777,
    180322, 311066, 409806, 199386, 103258, 400347, 136433, 129947, 279295, 300290, 38819, 53564,
    39377, 46254, 63291, 28102, 95405, 42870, 158952, 268072, 189262, 124589, 293038, 150894,
    300573, 1834, 272170, 68395, 1336, 95799, 42693, 109487, 103489, 104739, 158373, 254480,
    64866, 12226, 44658, 101208, 163793, 39399, 70503, 124623, 14787, 194032, 38228, 72962,
    201194, 39775, 401975, 100998, 112272, 266585, 107071, 12248, 96096, 1615, 266631, 261043,
    1447, 101602, 45380, 67000, 64921, 95278, 95671, 3719, 49651, 260892, 80956, 130120, 312634,
    294125, 250639, 52956, 223207, 116273, 339661, 54877, 101807, 35625, 261237, 288281, 130463,
    243776, 290163, 130542, 127809, 158708, 140647, 176083, 143263, 130720, 73366, 340999, 108424,
    301923, 180659, 140435, 267075, 4632, 206042, 260313, 195725, 166391, 304583, 152754, 320719,
    301853, 167255, 281706, 272092, 103285, 64752, 123180, 189304, 128714, 291510, 49932, 198147,
    109985, 268469, 140324, 161525, 293889, 49950, 79539, 150912, 180391, 2371, 255545, 236425,
    248878, 170708, 12851, 45484, 408414, 12885, 327257, 261542, 321359, 126077, 96337, 12971,
    13960, 200205, 166259, 293257, 304008, 226805, 304253, 4101, 126998, 116776, 180836, 84404,
    72259, 96699, 130648, 151619, 218280, 212245, 233732, 127282, 355314, 53042, 83272, 340921,
    279352, 248276, 127458, 40842, 147743, 50777, 97899, 143969, 212014, 84708, 262107, 65199,
    147760, 355328, 212555, 105033, 36530, 130904, 288307, 65549, 117806, 142368, 105040, 63379,
    31467, 44901, 113382, 29057, 304536, 236921, 270602, 229791, 338277, 152747, 187515, 18070,
    85131, 187145, 47059, 290100, 381383, 15940, 132510, 273236, 206064, 144445, 381585, 212862,
    317062, 293292, 404926, 374654, 218633, 352031, 139572, 369605, 390806, 354220, 223816,
    148042, 341434, 374735, 202178, 414766, 191247, 270658, 292208, 154036, 275001, 344940,
    263716, 67748, 254806, 258770, 47417, 358418, 7389, 172556, 306349, 197312, 271809, 245772,
    167922, 324247, 184094, 278576, 293365, 379255, 347551, 269254, 189039, 184414, 90783, 193028,
    433528, 215951, 204001, 276549, 410509, 235231, 134582, 278832, 52078, 60832, 148470, 207837,
    216997, 433601, 277400, 265767, 308391, 378698, 354168, 242092, 426284]
private theorem eq30 : m19 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-4, 3, -3) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [49200, 98, 78783, 157770, 94376, 37536, 129139, 104094, 272227, 10244, 37623, 109169, 49519,
    100793, 61599, 139939, 39233, 150817, 150478, 312118, 39175, 140003, 272299, 195999, 27008,
    64898, 235424, 239788, 45204, 112131, 53948, 44598, 42725, 35950, 70375, 52834, 294082, 14393,
    304828, 181464, 53620, 64625, 61706, 30709, 97326, 1599, 28361, 48903, 115727, 158150, 128546,
    116385, 248002, 97640, 211895, 236447, 161948, 71479, 220559, 127476, 67209, 113207, 390703,
    55224, 196235, 220430, 229860, 30432, 274828, 416411, 254386, 377401, 314210, 282222, 219523,
    276509, 297661, 241850, 207848, 330136]
private theorem eq31 : m30 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 7, -5) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [43546, 38764, 111811, 30709, 295, 107000, 45204, 61579, 440, 157860, 11022, 205393, 78921,
    285986, 109238, 38892, 293647, 565, 94962, 64798, 103389, 115727, 129861, 351558, 129771,
    104059, 94479, 27355, 53620, 139025, 80354, 129888, 11082, 150933, 150478, 1924, 196497,
    272720, 101173, 82025, 299532, 162306, 150393, 64625, 53968, 79725, 48598, 28126, 11505,
    315681, 266875, 261085, 236479, 62164, 189715, 123302, 103596, 285690, 271557, 71779, 178048,
    101415, 243661, 248002, 367315, 236447, 268584, 261593, 186711, 212215, 290901, 74392, 170833,
    127476, 281035, 44310, 170930, 55224, 85068, 315050, 344188, 55376, 140958, 31768, 30432,
    381677, 397801, 290307, 291402, 67683, 145501, 381349, 230873, 191561, 354010, 254386, 250040,
    282222, 302083, 276509, 386136, 210534, 277277, 265799]
private theorem eq32 : m30 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 5, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [34401, 98, 94376, 37536, 129139, 157860, 63968, 272227, 111811, 64490, 61599, 49519, 100793,
    440, 69903, 268043, 27008, 45204, 161400, 39233, 150817, 34962, 312118, 78921, 94479, 140003,
    293647, 11559, 277818, 11022, 30709, 64898, 64945, 293999, 235424, 129861, 239788, 52834,
    112131, 70375, 201552, 294082, 304828, 181464, 16987, 27355, 53620, 64625, 35950, 64798,
    97326, 1599, 125634, 28361, 28126, 63201, 205884, 158150, 315681, 261085, 63643, 1924, 236479,
    123302, 104823, 271557, 71779, 178048, 107349, 248002, 236447, 268584, 293477, 15056, 293673,
    170833, 255788, 229543, 15567, 196235, 162289, 162306, 220430, 164731, 16010, 397801, 113737,
    67683, 387642, 381349, 230873, 293701, 254386, 196947, 245815, 314210, 282222, 276509, 203952,
    241850, 386136, 25416, 277277, 298589]
private theorem eq33 : m30 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 7, -7) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 24 30 m33 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [38764, 78783, 10023, 37536, 37623, 63968, 61599, 272227, 45204, 38892, 30709, 34962, 205393,
    285986, 140003, 11559, 150478, 565, 222030, 94934, 27355, 53948, 44598, 61706, 80354, 28361,
    115727, 82025, 294082, 42725, 1599, 125634, 205884, 158150, 315681, 13566, 104823, 1981,
    272720, 271557, 178048, 116365, 101415, 107349, 248002, 169774, 97640, 211895, 161948, 268584,
    40776, 261593, 186711, 242363, 4205, 127476, 281035, 255788, 55224, 196235, 364443, 220430,
    273573, 244417, 262464, 387642, 230873, 274828, 263604, 129224, 191561, 354010, 416411,
    324219, 314210, 250040, 33661, 297661, 241850, 386136, 122269, 210534, 308509, 291254]
private theorem eq34 : m30 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 5, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [27, 9980, 93950, 43540, 38764, 63128, 37536, 78783, 9985, 37520, 61599, 38925, 139833, 63968,
    26904, 69780, 107879, 34448, 129708, 310119, 293732, 94041, 129739, 247, 208495, 39084, 53430,
    69682, 37649, 26820, 10213, 37623, 247941, 107848, 42572, 94366, 38892, 37749, 169563, 335501,
    27355, 10702, 277866, 64583, 235399, 565, 150057, 189262, 12325, 139361, 54008, 136264,
    279251, 163826, 255597, 280973, 39327, 70295, 266458, 104562, 129860, 64107, 79725, 1014,
    109443, 177920, 268072, 300290, 103146, 11375, 27568, 53856, 63291, 199738, 293992, 409806,
    1447, 129947, 49651, 189529, 220130, 101039, 53948, 158373, 261033, 115886, 44760, 95513,
    66395, 61706, 299314, 261021, 269902, 1617, 268097, 48951, 54016, 13464, 236425, 278230,
    44598, 96096, 136433, 291506, 28102, 208816, 44796, 115727, 2371, 255549, 312635, 13566,
    97580, 13960, 73030, 272641, 268560, 124656, 16660, 83568, 5431, 273573, 171025, 372510,
    136884, 128714, 95120, 80354, 112545, 268469, 161527, 70619, 95671, 28585, 158150, 130293,
    130311, 149132, 268511, 180794, 5321, 81782, 180547, 97438, 261155, 54877, 104897, 279308,
    116365, 248002, 66497, 151539, 161948, 201726, 302609, 130542, 127458, 279376, 16720, 40267,
    130770, 223400, 83466, 198716, 116991, 144012, 65199, 74534, 41082, 85726, 233791, 46515,
    309038, 229777, 137489, 15765, 85131, 190484, 178203, 278044, 233807, 290100, 62408, 97027,
    54695, 98275, 65710, 17488, 228409, 55484, 261855, 132656, 35202, 28361, 1834, 140324, 12042,
    150933, 149033, 127012, 221459, 292458, 112619, 281657, 81181, 166027, 185821, 376032, 272720,
    272614, 201614, 243647, 28914, 2043, 268284, 95576, 82025, 163386, 236556, 13125, 229477,
    96492, 38316, 151502, 272835, 46416, 211895, 35386, 262047, 127623, 40842, 147739, 262052,
    340999, 226648, 273100, 140390, 4205, 223012, 74485, 127476, 281033, 149231, 418594, 212069,
    67209, 252864, 267859, 179525, 230032, 117802, 5499, 131001, 55877, 151869, 240726, 209278,
    55228, 149277, 14546, 364443, 218388, 266813, 66604, 195725, 259769, 218117, 271616, 273523,
    344075, 271645, 144246, 144277, 46635, 109944, 290227, 278220, 212637, 208540, 85240, 178223,
    30343, 153483, 337902, 65726, 98323, 253560, 271675, 205811, 62480, 212991, 343473, 400962,
    213043, 198847, 322043, 223680, 86364, 369390, 243199, 290345, 56798, 292597, 382945, 220901,
    256393, 244837, 269023, 237669, 349020, 374230, 292650, 267757, 118641, 416766, 202421,
    346562, 408126, 283418, 256872, 326026, 224917, 275481, 110805, 250011, 264105, 165175,
    290527, 59033, 119984, 183730, 399812, 275638, 128238, 264358, 280921, 109139, 386839, 47691,
    425054, 376811, 336689, 433528, 281895, 269328, 165384, 339318, 378234, 384978, 215929,
    339394, 378010, 340317, 297661, 407403, 265451, 25115, 238755, 33836, 219937, 204443, 157018,
    398161, 210534, 346434, 277254, 314654, 292793, 277363, 432654, 185449, 217026, 370507,
    175308, 388131, 269521, 157278, 308509, 277462, 135476, 157401, 239161, 52383, 291254, 334832,
    138636, 426280]
private theorem eq35 : m19 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-4, 1, -1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [49200, 93895, 34382, 98, 93954, 38795, 205441, 312797, 235259, 10466, 109169, 100846, 311019,
    43708, 140003, 235146, 69360, 204, 34905, 28007, 94200, 301762, 248571, 107766, 199386, 79586,
    10207, 139869, 39175, 27762, 94146, 95242, 1196, 360396, 30709, 150631, 3719, 266598, 208698,
    115654, 116706, 267027, 39775, 116431, 5609, 266587, 64866, 44658, 1423, 124589, 71058,
    115819, 208763, 1208, 199782, 95529, 39619, 74273, 79539, 44801, 14804, 206438, 335554,
    166831, 67170, 211861, 113089, 128662, 150067, 140343, 249765, 56327, 131907, 255910, 171153,
    50907, 280153, 236921, 162330, 273507, 151984, 229834, 294708, 117237, 345380, 398971, 245856,
    76472, 90529, 23663, 156233, 215951, 225926, 277109, 325490, 157170, 319063, 404768, 359558,
    400245, 242092, 405048, 377216, 175494, 226296]
private theorem eq36 : m35 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 3, -1) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [9937]
private theorem eq37 : m35 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 1, -3) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [126914, 69646, 195200, 34382, 48163, 93954, 38795, 235259, 126931, 260646, 38819, 161316,
    10023, 208154, 49308, 94427, 312797, 27308, 10466, 79019, 42578, 49283, 142056, 43708, 94266,
    109169, 205393, 430, 115584, 235146, 28007, 104204, 45888, 28304, 94594, 104134, 279275,
    103258, 291005, 247813, 80070, 272227, 140003, 10451, 1599, 70503, 48860, 129771, 31035,
    267984, 199386, 104123, 150393, 94483, 266587, 101206, 125634, 124589, 261043, 46254, 95405,
    235127, 266690, 294125, 201194, 43107, 39775, 294082, 50777, 65549, 320719, 294708, 10207,
    70767, 104739, 64752, 35908, 254480, 64866, 68377, 44658, 293038, 163882, 136609, 67002,
    64921, 39619, 3719, 130276, 80919, 13485, 148722, 126077, 335554, 109533, 35625, 322510,
    288281, 400625, 12522, 103748, 209227, 50171, 212014, 83490, 171153, 84708, 50907, 250474,
    140435, 151816, 44901, 270602, 83823, 187515, 4904, 62376, 187137, 15995, 56537, 223816,
    376316, 191247, 270658, 249678, 237758, 293136, 213781, 118741, 43429, 271809, 76472, 410351,
    375041, 328813, 215951, 204001, 276549, 265362, 52078, 242092, 175494, 138645]
private theorem eq38 : m35 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 3, -3) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 24 30 m38 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [9937]
private theorem eq39 : m35 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-8, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [111266, 93895, 9980, 78783, 26636, 48162, 180175, 266345, 124416, 10080, 104184, 260668,
    180177, 205441, 94394, 10244, 94299, 100663, 66339, 293647, 48151, 123088, 100846, 61664,
    69874, 10491, 268006, 136228, 103087, 514, 125501, 111545, 94320, 243499, 44557, 481, 129748,
    217532, 66357, 193431, 139983, 43733, 282314, 260769, 49424, 150326, 147215, 10634, 330958,
    28173, 186669, 175731, 169446, 27432, 49329, 353850, 95025, 35292, 11314, 37705, 281559,
    53564, 247674, 284647, 268152, 220388, 158024, 43813, 221991, 42785, 272382, 179059, 95065,
    335501, 147125, 208167, 39446, 104377, 259152, 40565, 282345, 236160, 63190, 94906, 28007,
    272030, 70282, 124893, 217573, 52596, 1423, 63686, 268469, 209417, 35080, 1101, 140305, 44049,
    140324, 1208, 208816, 42725, 195833, 158393, 95513, 266598, 129527, 95120, 28102, 70522,
    54035, 187045, 96114, 79967, 49941, 199736, 268214, 158010, 189311, 80527, 158139, 208247,
    28587, 44801, 147434, 2281, 128714, 35101, 163827, 150768, 1617, 63323, 260954, 266631,
    198147, 68548, 304125, 2415, 201559, 38173, 271544, 240480, 12692, 222730, 195294, 14200,
    270090, 73137, 35908, 48616, 136628, 69227, 13441, 39899, 243143, 85602, 293215, 95708,
    147293, 294140, 294148, 112619, 81724, 101138, 304378, 272713, 142925, 236468, 29487, 97417,
    165841, 124655, 365074, 14829, 151097, 272812, 272668, 163366, 272872, 266764, 261302, 13349,
    82491, 142306, 1308, 70877, 270053, 272057, 180407, 80655, 304168, 81780, 1937, 261512, 71135,
    127510, 282495, 243697, 71557, 282725, 81220, 13719, 14791, 1994, 169908, 222627, 270012,
    294212, 196165, 151300, 270890, 71734, 101337, 35565, 250151, 136978, 151502, 256052, 81516,
    136591, 72166, 158694, 212463, 16464, 281017, 15075, 44248, 221387, 233888, 389140, 233755,
    3299, 304337, 248646, 189890, 66619, 96973, 220191, 98157, 152777, 144237, 18082, 41209,
    132557, 261820, 152920, 31751, 132591, 137543, 273595, 62476, 256008, 84088, 331337, 17533,
    97141, 117307, 62526, 5074, 200763, 282467, 282618, 74251, 330001, 270032, 105322, 149033,
    250136, 325650, 13584, 180491, 311108, 378052, 84362, 40729, 54561, 46416, 200354, 128684,
    125748, 268585, 212178, 116811, 164493, 16448, 185948, 176077, 217840, 282521, 180876, 282543,
    193721, 131702, 143848, 290893, 282458, 179089, 278124, 72362, 339673, 151688, 104991, 294567,
    101446, 273075, 302632, 107445, 364429, 304452, 96829, 84631, 65059, 273090, 65089, 73509,
    126222, 82653, 292329, 4747, 131026, 167532, 17119, 364443, 206055, 153337, 193807, 255847,
    159474, 113404, 85027, 149281, 83794, 294898, 282247, 229808, 14574, 113410, 152829, 56087,
    343879, 280163, 405076, 188377, 181543, 17289, 17335, 273680, 290040, 381379, 131249, 97027,
    185884, 85266, 17376, 262202, 30351, 132486, 132506, 237192, 190543, 261836, 144424, 56167,
    14664, 381663, 237224, 153550, 278226, 327359, 282607, 129519, 63654, 65772, 170591, 262262,
    259287, 193826, 128952, 248622, 43297, 376097, 107567, 270858, 31925, 30663, 16365, 68806,
    85568, 186078, 46267, 39918, 282639, 129483, 30996, 341079, 233715, 72220, 212199, 189750,
    278133, 355314, 55740, 128899, 279372, 127623, 125867, 159269, 262052, 48631, 3087, 15213,
    96845, 282681, 282703, 130770, 83466, 129210, 102178, 83530, 101469, 376081, 107535, 102216,
    267896, 152739, 18054, 361647, 310274, 343448, 47045, 17346, 199924, 175843, 85240, 153483,
    117196, 206816, 39808, 55527, 302557, 171252, 72688, 281100, 152052, 262415, 356706, 85949,
    402674, 190632, 282741]
private theorem eq40c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [415906, 381506, 396039, 381549, 137746, 295175, 295253, 18310, 400941, 132904, 371969, 150152,
    262553, 282821, 44924, 132994, 282847, 293048, 319591, 149489, 133082, 213032, 41434, 118389,
    256121, 282901, 322895, 124007, 404936, 182087, 329702, 86458, 145041, 197870, 237442, 247293,
    282948, 379472, 57008, 86862, 63855, 133512, 331911, 141235, 218864, 32197, 244837, 288694,
    381763, 6502, 133597, 145649, 19563, 360212, 6538, 196285, 6588, 6598, 19694, 138029, 309581,
    133654, 102454, 256458, 237772, 145855, 398754, 421403, 223879, 133711, 381797, 218967,
    431325, 213773, 408798, 57412, 20023, 202385, 381830, 202421, 242871, 381845, 263295, 271803,
    20172, 381856, 389615, 57547, 228489, 20269, 213909, 419992, 57619, 149632, 249684, 283194,
    87549, 247410, 274683, 219071, 213982, 392302, 372283, 395198, 20365, 283210, 230820, 422606,
    195600, 182800, 263475, 365899, 296174, 396904, 283245, 381878, 274766, 271158, 426076,
    381916, 74700, 283308, 283322, 98915, 283340, 283359, 283363, 338317, 119040, 20718, 362808,
    283391, 224447, 214262, 392185, 20808, 310990, 74877, 20912, 167759, 291081, 405970, 41724,
    37105, 334276, 275310, 410206, 252006, 345176, 283551, 21655, 283593, 283609, 58544, 291859,
    275324, 270527, 408987, 283631, 154531, 210173, 290476, 382048, 88910, 416558, 154642, 382076,
    338851, 382089, 361741, 356050, 346454, 214669, 154706, 245635, 264079, 382105, 22117, 234381,
    224963, 377619, 332750, 264105, 219285, 208389, 419650, 203235, 402179, 154889, 126739,
    346413, 349291, 173203, 179758, 259325, 283692, 165237, 278462, 296938, 394772, 257186,
    283712, 377965, 376679, 283744, 384001, 59357, 265171, 286552, 284192, 169319, 356450, 232640,
    284252, 126752, 221864, 77728, 77762, 253434, 412414, 300156, 278768, 259126, 238610, 111121,
    265278, 401757, 24966, 241825, 399381, 373667, 232725, 219759, 238681, 284298, 225908, 52008,
    382425, 404715, 284332, 324625, 25124, 372396, 126808, 232792, 257975, 430225, 219898, 141698,
    269808, 157170, 360206, 284470, 279809, 217026, 185457, 409524, 100261, 102923, 100273,
    269523, 330716, 157323, 148542, 157438, 422180, 329372, 241912, 62955, 48062, 291254, 384455,
    325566, 277542, 330935, 146903, 350187, 248556, 48072, 289931, 380978, 243111, 248187, 394180,
    329507, 246952, 343146, 239364, 247724, 391410, 357698, 375597, 100554, 284550, 136120,
    147066, 325606, 331303, 359668, 26513, 42500, 93815, 93829, 266278, 106952, 78693, 157727]
private theorem eq40c450 : m40c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-2, -1, 1) (0, 1,
  1) c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-2, -1, 1) (0, 1, 1)
  (c40c0 ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [9937]
private theorem eq41 : m40 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-4, -1, 3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [9937]
private theorem eq42 : m40 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-4, -3, 1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [9937]
private theorem eq43 : m40 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-4, -1, 1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 24 30 m43 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [9937]
private theorem eq44 : m40 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-4, -3, 3) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,7,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,5,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,7,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,5,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (4,1,2) (-4,3,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,3,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,1,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,3,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,1,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (4,1,2) (-4,1,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,7,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,5,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,7,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,5,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (4,1,2) (-4,3,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done17 : Certified 23 29 dirs23 dirs29 (4,1,2) (-4,1,3) (0,1,1) R09.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq17
    sp17
private theorem done1 : Certified 23 29 dirs23 dirs29 (4,1,2) (-2,1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done18 : Certified 23 29 dirs23 dirs29 (4,1,2) (-2,-1,-1) (0,1,1) R09.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done21 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,7,-1) (0,1,1) R09.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done22 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,5,-3) (0,1,1) R09.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq22
    sp22
private theorem done23 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,7,-3) (0,1,1) R09.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,5,-1) (0,1,1) R09.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done20 : Certified 23 29 dirs23 dirs29 (4,1,2) (-4,3,-1) (0,1,1) R09.union m19 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,3,-5) (0,1,1) R09.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,1,-7) (0,1,1) R09.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done28 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,3,-7) (0,1,1) R09.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq28
    sp28
private theorem done29 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,1,-5) (0,1,1) R09.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done25 : Certified 23 29 dirs23 dirs29 (4,1,2) (-4,1,-3) (0,1,1) R09.union m19 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,7,-5) (0,1,1) R09.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,5,-7) (0,1,1) R09.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done33 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,7,-7) (0,1,1) R09.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq33
    sp33
private theorem done34 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,5,-5) (0,1,1) R09.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done30 : Certified 23 29 dirs23 dirs29 (4,1,2) (-4,3,-3) (0,1,1) R09.union m19 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,3,-1) (0,1,1) R09.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,1,-3) (0,1,1) R09.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done38 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,3,-3) (0,1,1) R09.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq38
    sp38
private theorem done39 : Certified 23 29 dirs23 dirs29 (4,1,2) (-8,1,-1) (0,1,1) R09.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done35 : Certified 23 29 dirs23 dirs29 (4,1,2) (-4,1,-1) (0,1,1) R09.union m19 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 23 29 dirs23 dirs29 (4,1,2) (-2,1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 23 29 dirs23 dirs29 (4,1,2) (-4,-1,3) (0,1,1) R09.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (4,1,2) (-4,-3,1) (0,1,1) R09.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done43 : Certified 23 29 dirs23 dirs29 (4,1,2) (-4,-1,1) (0,1,1) R09.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq43
    sp43
private theorem done44 : Certified 23 29 dirs23 dirs29 (4,1,2) (-4,-3,3) (0,1,1) R09.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq44
    sp44
private theorem done40 : Certified 23 29 dirs23 dirs29 (4,1,2) (-2,-1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,0,0) (0,1,1) R09.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done40

theorem complete : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,0,0) (0,1,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo8.R09.NegX

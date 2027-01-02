/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R00Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R00.NegX
/-- Packed bitset 0 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask0 : Nat := sunMask% [
  "fff7335ff9f39ff9d91ff1f91ff17g10/5199ff9b99ffbfffff1115ff9515ff3ff5ff1111ff511bffbff3f",
  "f3339fff9d9fff9b1ff1511ff5131ff71f1ff9139ff9f91ff11b1ff131ffffffbff1159ff9d95ff7f53ff3",
  "115ff93d9ff9f9ffffff1ff5113ff3f73ff333g12/9ff1111ff1191ff7111ff9131ff1111ff31d5ff131ff",
  "fffffff111dffb999ff3f11ff111fff9159ff9fbffffff1ff1113ff7373ff3339ffb9d1fff111ff1531ff1",
  "11g120/1ffff13ff9533ffd519ff959g18/9ffbd93ffbf31ff9515ff9f1dff9fd1ff9515ff9d93fff777ff",
  "f779ffffd3fff73fff9511ffb511ff7111ff9131ff1111ff119g12/bff5359ff9995ff3f11fff137ffb331",
  "ff1f51ff5313ff1313ffbb73ff7f3dffb9dffffff9ff99d3ff3b3fffffdfffd57fff555fff5fdfff5g11/d",
  "55fffdfdfffff5fffdfffffd75fff5f5fff5f7fffd75fff77ffff777ffffdfffffd5fff555fff5579fff9f",
  "5ffd5f1ff91f5ffd5f5ff93fffffffbff91f9ff99ffffbff1ff91fffffff3ffbff1ff91f1ff91fffffff3f",
  "fb3fffffff1fff1f1ff91f9ff95fdfff7d1ff9131ff1171ff1593ff131g12/dff9991ff3f11ff111fffb33",
  "ffffff1ff1591ff111bff33fbffbbb9ffb9d1fff511ff1119ff99g10/913fffd55g21/911fff999fffff1f",
  "ff993fffb33fff9f1fff91ffff931fffb37fffb33fffb9dffff11fff911fff9119ff7f5bff9ff9ff1f59ff",
  "1fd9ff1f5g12/dffdfd9ff3f5bff5f5dff9f59ff1fffff1f5fffffffff7f7bffff7bffbfd9ffff59ff1f59",
  "ffff53fff9fbffbffbff99f7ff5dffff9ffffffffbff1dfbff99f7ff7ff3ff59f7ff99f7ff1ff3ff19ffff",
  "fff7ff3bf3ff3bfbfff9f3fffbf7ff5df3ff39fdfff755ffd773ff9391ff9391ff931ffffffbff9319ff9b",
  "91ffbf11ff9715ff9b11ff9f11ff9311ff939fffffffffb339ffbbd1fffb13ffb339ff9f19fff999fff9bg",
  "12/9ff9bbffffffbff9999ff99f9ffbf9ffffffdff999dff9f9bfffbfbff999fffffffffbbbdfffdd9fff9",
  "fdff9999ff99dffff11fffb33fffbf3fff91bg15/b1ffff999fffbf1fff911fff911fffff1fff911fff911",
  "fffb37fffb33fffb9fffff1bfff911fffd5dg120/1fff111ff9131ffdf1fffb3b1ffb31ffffffbff9119ff",
  "999ffffff1ff9135ff9511ff9f93ffb731ff9313ffb373fff339ffb9d3fff115ff9311ff919fff719dfff9",
  "b1fff111ff1191ff131ffffffbff9119ff9997ff3f35ff1115ff9511ff9ff1ff11f1ff511ffffff3ff37b9",
  "ffb9d1fff111fff113ff3339fffb95ffd5f7ff5551ff119g15/111fffddd1ffff11ff9115ff9511ff1f11f",
  "f9111ff5f13ff3373ff333ffffff9fff991ff9111ff1511fff111ffb131ff3191ff31d1ff3f1ffffffbff3",
  "119ffb991ff3f11ff3115ffb511ff3f59ffbf95ff3113ff737fff7779ffb9fffff511ff3191ff3119fff15",
  "9ff9531ff111dff57d1ff131ffffffbff1119ff9991ff3f1ffffff7ff9511ffff95ff5ff3ff333ffffff3f",
  "fb73ffffff1fff151ff111g21/dddfffddffffdfdg16/ddfffffdfffdddffffddfffdfdfffdddfffdddg22",
  "/ddffffddfffdddffffff9ff99f9ff11ffff15f1ff13fffffffbff11fdfffdf5ff7ff1ff11fdff99f1ff1f",
  "ffff11f3ff1ff3ff33fbffbbfdffb9f1fff1f3ff11f1ff11f1fff115fff131fff111fff9d1fff31ffffffb",
  "fff91dfffdd5ffff51fff715fff191ffff17fff559fffb93fff3f3fff33dfff9f1fff119fff995fff115ff",
  "f753ff9331ff9311ff93f1ffb71ffffffbff931fffdfd1ffff11ff9315ff9315ff9f11ffd315fff313ffb3",
  "73fff3f9ffbbd1fff315ff9351ff9f17ff7333ffbf33ff3737ff7ffbfff37g15/bbb3ff3f3bfffbb7ffb37",
  "3ff3f33ffb333fff333ff3773ff333bffbbfbfff33bffb333fff331ff71ffffd5f5ff7579ff11b1ff133ff",
  "ffffbff15ffffd9b1ff3f3fff1337ffb3fffffff1ff1571ff113ffffff3ff3b3fffb9f1fff139ff5f31ff1",
  "135ff7f11ff9f31ffff1ffffff1ff1f1ffffffbff1f19ff9f93ff3f31ff1f37ffff35ff3f3ffffff5ff5f1",
  "3ffbf73ff3f39ffbfd9ffff99ff1f17ff7ff9ff7ff1fff5f1ff11f1ff31g13/bff11f9fff9f1ff3ff3ff33",
  "f5ff95f3ff7ff1fff1f1ff11f3ffb3f3ff33f9ffbbf9fff9f1ff91f1ff53fffffff9ff9b3ffffff9fffb99",
  "ff1b1g12/9ff9b9bff3f39ff1b9dff9f19ff1f19ff3b19ff9b9ffffffbff3b39ffbfdffffb3fff3f39ff1b",
  "3"]

/-- Packed bitset 1 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask1 : Nat := sunMask% [
  "fff7331ff9f39ff9d91ff1f91ff17g10/1119ff9b99ffbfffff1115ff9511ff3ff1ff1111ff511bffbff3f",
  "f3339fff9d9fff9b1ff1511ff5131ff71f1ff9139ff9f91ff11b1ff131ffffffbff1159ff9d95ff7f53ff3",
  "115ff9359ff9f9ffffff1ff5113ff3f73ff333g12/1ff1111ff1111ff7111ff9131ff1111ff31d1ff131ff",
  "fffffff1119ffb991ff3f11ff111fff9159ff9fbffffff1ff1113ff7373ff3339ffb9d1fff111ff1531ff1",
  "11g120/1ffff13ff9533ff9511ff959g18/9ffbd93ffbf31ff9515ff9f11ff9f51ff9511ff9513fff777ff",
  "f779ffffd3fff73fff9511ffb511ff7111ff9131ff1111ff119g12/bff1359ff9991ff3f11fff137ffb331",
  "ff1f51ff5313ff1313ff3373ff7f39ffb9dffffff9ff99d3ff333fffffdfffd57fff555fff5fdfff5g11/5",
  "55fffdfdfffff5fff5fffffd75fff5f5fff5f7fff575fff777fff777ffffdfffff55fff555fff5579fff9f",
  "5ffd5f1ff91f5ffd5f1ff93fffffffbff91f9ff99ffffbff1ff91fffffff3ffbff1ff91f1ff91fffffff3f",
  "fb3fffffff1fff1f1ff91f1ff95f5fff751ff9131ff1171ff1593ff131g12/9ff9991ff3f11ff1117ffb33",
  "ffffff1ff1511ff1113ff33fbffbbb9ffb9d1fff511ff1119ff99g10/913fffd55g21/911fff999fffff1f",
  "ff913fffb33fff9f1fff91ffff931fffb37fffb33fffb9dffff11fff911fff9119ff7f5bff9f79ff1f59ff",
  "1fd9ff1f5g12/dffdfd9ff3f5bff1f5dff9f59ff1fffff1f5fffffffff7f7bffff7bffbfd9ffff59ff1f59",
  "ffff53fff9fbffbffbff99f7ff5dffff1ffffffffbff1dfbff99f7ff7ff3ff19f7ff99f3ff1ff3ff19ffff",
  "fff3ff3bf3ff3bfbfff9f3fffbf7ff5df3ff39f5fff755ffd773ff9311ff9391ff931ffffffbff9319ff9b",
  "91ffbf11ff9715ff9311ff9f11ff9311ff931fffffffffb339ffbbd1fff313ffb331ff9f19fff999fff9bg",
  "12/9ff9bbffffffbff9999ff99f9ffbf9ffffffdff9999ff9f9bfffbfbff999ffffffbffbbbdfffdd9fff9",
  "f9ff9999ff99dffff11fffb33fffbf3fff91bg15/b1ffff999fffbf1fff911fff911fffff1fff911fff911",
  "fffb37fffb33fffb9fffff13fff911fffd55g120/1fff111ff9131ff9f1fffb3b1ffb31ffffffbff9119ff",
  "999ffffff1ff9135ff9511ff9f13ffb731ff9313ffb373fff339ffb9d3fff111ff9311ff911fff7119fff9",
  "b1fff111ff1191ff131ffffffbff1119ff9993ff3f31ff1115ff9511ff1ff1ff11f1ff511ffffff3ff3739",
  "ffb9d1fff111fff113ff3339fffb95ffd577ff5551ff119g15/111fffddd1ffff11ff1115ff9511ff1f11f",
  "f1111ff5f13ff3373ff333ffffff9fff991ff1111ff1511ff7111ffb131ff3111ff31d1ff3f1ffffffbff3",
  "119ffb991ff3f11ff3115ffb511ff3f59ffbf91ff3113ff7377ff7779ffb9fffff511ff3111ff3111fff15",
  "1ff9531ff1115ff57d1ff131ffffffbff1119ff9991ff3f1ffffff7ff9511ffff15ff5ff3ff333ffffff3f",
  "f373ffffff1fff151ff111g21/dddfffddffffdfdg16/ddfffffdfffdddffffddfffdfdfffdddfffdddg22",
  "/ddffffddfffdddffffff9ff99f1ff11ffff15f1ff13fffffffbff11fdfffdf5ff7ff1ff11fdff99f1ff1f",
  "ffff11f3ff1ff3ff33fbffbbf9ffb9f1fff1f3ff11f1ff11f1fff111fff131fff111fff1d1fff31ffffffb",
  "fff11dfffdd5ffff51fff715fff111ffff17fff559fffb93fff3f3fff339fff9f1fff119fff991fff115ff",
  "f753ff9331ff9311ff93f1ffb71ffffffbff931fffdfd1ffff11ff9315ff9311ff9f11ffd311fff313ffb3",
  "73fff3f9ffbbd1fff311ff9351ff9f13ff7333ffbf33ff3737ff7ff3fff37g15/bbb3ff3f3bfffbb7ffb37",
  "3ff3f33ff3333fff333ff3773ff333bffbbf3fff333ff3333fff331ff71ffffd575ff7571ff11b1ff133ff",
  "ffffbff15ffff99b1ff3f3fff1337ffb3fffffff1ff1571ff113ffffff3ff333fffb9f1fff131ff5f31ff1",
  "131ff7f11ff9f31ffff1ffffff1ff1f1ffffffbff1f19ff9f93ff3f31ff1f37ffbf31ff3f3ffffff1ff5f1",
  "3ff3f73ff3f39ffbfd9ffff91ff1f17ff7f71ff7ff1fff5f1ff11f1ff31g13/bff11f9fff9f1ff3ff3ff33",
  "f5ff95f3ff3ff1fff1f1ff11f3ff33f3ff33f9ffbbf9fff9f1ff11f1ff53fffffff9ff9b3ffffff9fffb99",
  "ff1b1g12/9ff9b9bff3f39ff1b1dff9f19ff1f19ff3b19ff9b9ffffffbff3b39ffbfdffffb3bff3f39ff1b",
  "3"]

/-- Packed bitset 2 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask2 : Nat := sunMask% [
  "a88ccf6f943431c504223484a98edcg12/6205442f868cf0f41cffffff2f444fffffff2c06046a0404ffff",
  "ffa8bcfe700f0428940564444c8afcff8ff4f000fff082f4f0aafefaffffff00f7f1c0f5f466f6f20ff4f8",
  "ffffff1ff4f0ffffff44fff046f4f448f6ffa8fcf8fff4f0fcfff447f4fcc98cdf8f9d9fd9bd9f8d8c9f89",
  "8edfffffff8b8cffc99cdf8d8e9f8b8c9fffffff8fcc9g13/cb8c9fcf8f9fabbeffe98c9f899ddfcdcddfc",
  "ecfcf4fdf5446cf5444cec4cffedcffffff44cef5ffffff44ce6655df55ffffff4fce45ffffff44fe65f6c",
  "e64f4cfc4eedfcc64cef64cde4444de4cf88cefff1434f00520f88ca8f88eb8g13/11d71f686a0f08c20ff",
  "ffffff4424fffffffc8fa9ff04f4f086a4ff9ca8f00420fff464f5f77d88acff8f94f4808500a88482f88e",
  "98ffffff8086f3d0844084f644808400ffffff8fe400fffffff48608f28684cf8688ec9c8ae2a622afb622",
  "c4c4fcbfbddf9ffcd89fad889fae889fae98ffffff9ffcfbdfacc9bfaeag13/9fec88ffffffffaea8dfac8",
  "cdfae88bffc88ffec889fbd88dfeccc8f8ccf8f9c9a0f0500ff1591g12/0f0ff1cf046f0f8610g12/0f440",
  "1ffffff1f1f195f05846f8680af9c88ff04000f94004fc44cdc8ccfff161f14050affffff9cfe9fffffff1",
  "444fb54254815b71b16fc09ffffff1f4409ffffff1ef6085e042cd4868ffffccc7404085ff40854445cccc",
  "dcf6f7efe5c454c44f4fccccedcffffff4454fd4f44fcc4c64f44cc4cffffff4f464cffffff444e6c4e444",
  "c4fc6ccecddcc6c444c4cf44cc4444c888dcf8f159088f500ffffff98aedfffffff888cf9c0f4609486008",
  "08400ffffffaf6f22ffffff8c8e89ffffffd08fa0f89c88e02400889480c44f4e89fccf0ff4128bfd8a11f",
  "48099ff99ffffff01f4f141f47005f60011f408ffffff0ff400ffffff05f6f843f40f51ffb1fdfccc63fc0",
  "4a9f500f5f44c888ccf0f1512fffffff405c88a8ef8ffffff100cf151155144c6cff0a400ffffff1f5f19f",
  "fffff060600fffffff0868fe89cf8ffffffaabeaaffffffcccfcf4f56fc4447654646c4ccfeddffffff444",
  "ef544464444c644f4f655ffffff5f5755ffffff644f45ff4644ffffffecdfcceececc6eff66f7777fb88cd",
  "f2f341ff0050f20048fa88fdfffffff2004ff6f144f66c64f248f0fffffffaf440fffffff64f62f6a061f6",
  "1868fac9c8f60040f6cd44f64645fc9ffcfaf141f800508804680g12/9115f1d15573f4af00df9515fffff",
  "fef6f22ffffff84f700ca8cfcfaa6a2a89c8fe00400889400c6444c888fefff9ebf0f47204046a2g12/555",
  "7ff44466fffffff00a620ffffff8f46a0ffffff0d4620ca8eac408fa8a8bea9f9bfb908962255577db99ff",
  "f0fd61018b7f822a6f2888fb8ffffff0086fb428f4004860000f601ffffff0fc620ffffff0586804f86046",
  "2a6e2b9df997f97911896805cc74c8ffcef2ff7360f25040f34858faebcffffff0f25f74ff444ffffff0fa",
  "404ffffff0f64c4ffffff0ff6844ff40cfff7b5ffbc8c6f24040fb6044f664cffbfff2f763a2f273a2f2ea",
  "aefeefeffffff7f3ffbffffff2fa66a3fb73bffffffaf662affffff6f666e6f262e6fa6afafbeea6fa62a6",
  "ffe6e7f777fa8fccfffffff2c8f01232eaag12/20fff1f04f402f8e00f1fc00ffffff2f6c01g12/720c046",
  "88e81a89c98600c12289c00645c4c9bccdf1ff450d105181105909fce98ffffff1ffff1511650ffffff57c",
  "454ffffff9fcf9fffffff15f61053043455cf90fddddcf546d4ffff76ddcfdcbbbfff2f36b22a27f22236a",
  "6aaaebaffffffaaaeff6226f266a6e622a6a2ffffff2f6ea2ffffff262fa2632eb662a6a2bbffbb733fb32",
  "af6a2777g135/3227222226a2eabeffffffff2226fb62666766f666aaafaaffffff2f6622ffffff2626626",
  "e262e73b7b3aabeab6a26262af62366666e999fff4f5674f00f2044f6e4f88eb8fffffff007f140066034a",
  "f60008620ffffff2f6620ffffff0406204646656086a0ffffff6006f00996206e666e9bbddf0f3411577df",
  "54664d48abed8ffffff0224f1d3355186a614g12/0fe490ffffff4666744fb43446e6d4aafc98f224102eb",
  "41046645eg120/8fcccf2f1492ffffff05f4829d9fdbffffff0504f35d044305f702058402ffffff2f6622",
  "ffffffcd8e8a478426f59682ad9c8af544460df48f45444e9c8fcf0ff5140f050f0104808f8e9affffff55",
  "55f54004c004a600008408ffffffff4618ffffff151731ffffff408e94a89c88622f22489450cccccc"]

/-- Packed bitset 3 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask3 : Nat := sunMask% [
  "a88ccf2f1414200504200484a88e9cg12/6004442f8604f0f404ffffff2f440fffffff240604620404ffff",
  "ffa89cfc600f0428940564444c88fcff0ff4f000fff000f4f0aafefaffffff00f4f140f4f026f6f20ff4f0",
  "ffffff0ff4f0ffffff04fff046f4f440f6ffa8fcf8fff4f0fcfff444f4fc898cdf8f9c9f999d9f898c9f89",
  "8e9fffffff898cffc98cdf8d8e9f898c9fffffff8fcc9g13/cb8c9fcf8e9fabbeffe98c9f899c9fcdccdfc",
  "ccecf4fde5444cf4444cec4cffedcffffff44cef5ffffff44ce4455df55ffffff4fce45ffffff44fe45f6c",
  "e44f4cec4ecdecc64cef44cde4444ce4cf88cefff1430f00520f88ca8f88eb8g13/11571f48620f08420ff",
  "ffffff4420fffffffc8ea9ff04f4f086a0ff9ca8f00420fff464f5f57d888cff8f94f0808500808480f88e",
  "98ffffff8084f1c0844084f600808400ffffff8fc400fffffff48600f28404cf8680a89c88e2a622afb622",
  "c4c4fc9fbddf9ffc989fad889fac889fae98ffffff9ffcf9dfacc9bfaeag13/9fec88ffffffffae88dfac8",
  "cdfae88bffc88ffac889fbc88dfeccc8f8ccf8f9c980f0500ff1591g12/0f0ff14f044f0f8600g12/0f440",
  "1ffffff1f1f114f04044f8680af9c88ff04000f94004f444c9c8ccfff141f140508ffffff9cfe9fffffff1",
  "404f954044815971914f409ffffff1f4409ffffff14f60856040c54868ffffccc7404081ff40854444cccc",
  "ccf6f76fe44454c44f4fccccedcffffff4444fd4f44fc44c64f44c44cffffff4f444cffffff44464c46444",
  "c4fc6ccecdccc64444c4cf44c44444c888ccf8f141080f500ffffff888e9fffffff888cf9c0f4408486008",
  "08400ffffffaf6f22ffffff8c8e89ffffffc08f80f89c88e00400889400c44f4c89fccf0ff41089fd8801f",
  "48099ff99ffffff01f4f141f44005f60001f400ffffff0ff400ffffff05f6f043f40f51ff91fdfccc61f40",
  "009f400f5f44c888ccf0f1410fffffff00480888ef8ffffff0004f151155144c64ff08400ffffff1f5f11f",
  "fffff040600fffffff0868fa89cf8ffffffaabeaaffffffcccfcf4f56f44447444446c4ccfeddffffff444",
  "6f544464444c644f4f645ffffff5f5755ffffff444f45ff4644ffffffecdfcceccecc6eff6677777fa88cc",
  "f2f141ff0050f20048fa88f9fffffff2004ff6f044f64c64f208f0fffffff2f440fffffff24f60f62040f6",
  "0868fa89c8f60040f6cd44f64444f88ffcf8f141f800500800480g12/9115f1d11551f48f009f9511fffff",
  "faf6f22ffffff84f600ca8cfcf2a6a2a89c8fe00400889400c4444c888eefff9ebf0f07200006a0g12/555",
  "7ff40066fffffff008620ffffff0f4620ffffff040620ca8eac408fa0a89ea9f99fb908962055577d999fd",
  "f0f96100087f022a6f2888e98ffffff0086f1408f4004860000f601ffffff0fc600ffffff0486004f86046",
  "2a6a2b99f997f971108960044c64c8faccf2ff6360f25040f24848fae9cffffff0f24f54ff444ffffff0fa",
  "404ffffff0f6404ffffff0ff6044ff404ffb795ffbc8c6f24040fb4044f644cffbfff2f363a2f272a2f26a",
  "aefeefeffffff3f37fbffffff2fa62a3fb73bffffff2f662affffff6f666e6f262e6fa6afafbeaa6f262a6",
  "ff66e7f777fa8fccfffffff200f00222ea2g12/20fff1f00f402f8e00f0fc00ffffff2f4c01g12/620c046",
  "08e81a89c88600c00289c00644c4c998cdf1ff4101105101104909f8e98ffffff1ffff1510450ffffff55c",
  "454ffffff9fcf9fffffff15f610530414518f90fddcdcf54454ffff76ddcfdcbbbfff2f36b22227f22226a",
  "2aaaebaffffffaaaefb6226f226a6a222a6a2ffffff2f66a2ffffff262fa26226a662a6a2bbffbb7337b32",
  "af6a2777g135/2227222226a2aaaebfffffff2226f362266366f666aaaeaaffffff2f6622ffffff2626226",
  "2262673b7b3aabeab6226222ab62366666e999fff4f5674f00f2044f6e4f88eb8fffffff006f1400660048",
  "f20008620ffffff0f4620ffffff0406204646654086a0ffffff6006f008962066666e9bbddf0f34105775f",
  "54664d48aae98ffffff0224f153355106a610g12/0f6410ffffff4666544f241446e6d4aafc98f224100ab",
  "41046645cg120/8f8ccf0f1412ffffff05f4829d9f9bffffff0504f345044305f602058402ffffff2f6622",
  "ffffff8d8e8a470406f58682ad9c8af544460df40f45444e888fcf0ff4100f050f0004808f8e98ffffff55",
  "55f5400440048600008400ffffffff4400ffffff151711ffffff408680a89c88622f22089400cccccc"]

/-- Packed bitset 4 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask4 : Nat := sunMask% [
  "b9bfff6fbfbf3fffaeaaffe4a9bg21/6fbfecf8ffbcffffff2f7fefffffff6e7ff67b3fb5ffffffa8fffef",
  "ffffff9bfbd64ffeefeg11/efffffefff8fefffafffffffcfffdfffffffefffafffffeg19/efffefffffdf",
  "cg17/dfffdfffffcg248/3g10/afffaf8bff8g19/6bff0f8bffcffffffff7ffcfffffffeffffff3ff5fcff",
  "fcfffffff03ff0fffffdffffff88ffffcg11/afffaaf9ffb9ffffff88g14/cca8ff8cg10/ccfffffffefff",
  "effffbdcffff8ecffceeaffaabfffbbcffffcg120/9fffcfdfffff3f3fa6ffff95g14/3ff5ffffff3fbfd4",
  "g12/9fffcdffffff7f7fff5f3ff7fffffdffff8cff3f849fbf9d5fffffdcbfcfffffffff3fafffffffbcff",
  "bfffffff3e7g15/7fffafffffff3f7fefffffff7effffdf3fbfdcg10/753f8fffff9fffffffcdg10/7f7fe",
  "e4ffffcfffffdg18/c7ffff65ffccg18/777ffe5f7ffddffffdfdffdd6d7fccddffddc5ffec88bfffffffb",
  "g13/b9bfffffffff88bff9fffffff4bfd8a0bfbg19/eeg10/d9fff8f8bf9ae03f9099bf99c4fffeaffffff",
  "fffbfabffaa7ffff7bbfffbffffff2g11/67ffe233ffaeffffff6fffe2ffffff67fffe73ffbffffffbffff",
  "eef7ffb6bbffbbg127/cffffcfffffe6fff7ffffffccg10/ccfff5ffffffc4g16/dffff5g11/7g12/ecfff",
  "ceeg11/7ffffbbbfdf2f3fbff2ffaf2affcfaabfffffffff2a3g10/6ffcf26bf9fffffffef7fcfffffff76",
  "ffff7f3fbffbffffefffcf623f9fffffdf66fffff9ffdfffbfbfbbbfbfddffdg33/bf9g26/bbffffbffffb",
  "9bfdff9bf9d99ff9fdffffdfcbfefffbfbfffffa3f9ffag14/dg32/e9g11/7fbffbff8fff9fcffa9f9bfbf",
  "ffbfbbf5fffdfbffff2fffbf3afffa2affff88ffb8ffffff88g10/8cffcf28ff85ffffff0ffff1ffffff6f",
  "fff65ffff7eafffab9ff997fff9bffffff5fffec8fffefffffff6f7fefffffff8g11/6f7g15/2fff8fffff",
  "ff4f7fcfffffff6fffffdfffbg13/6f3f8f9fbfdf4fffeg15/7fbb3fffaaeffffeffffffff3ffbffffff3f",
  "bffbffffbfffffffaf7feaffffff6f7fff7f3fbfffffffbfbfea6fffafffffff7g17/aebffbafffbeg12/e",
  "ffffbffffffafbffaffffbeffffffaffffbg14/bfffeefffbffffffefbfbaffbfbbeefffedfffdf1ffffff",
  "fbfbf1dff9f9fffbg49/7fffff773ffffdg11/77fdfffffffddffffbbbfff3fbfff3b3ff63ffff6bbbffbf",
  "fffffbbg11/7bff6f3bff6ffffff3f7ff2ffffff77fff6733ff7fbfffabffffbfbbfffbbfffbg139/23faf",
  "2affa3eag10/2a3ffbg12/afbfaeffffff6fffe7ffffff667ff6g11/baabfab6e7fe6bbffbb66ffee9bbff",
  "f5f7ffff23fa2ffffffffbfb8g18/3fbfe0g14/7fe0fffffff6fff7577ff5fafff8ffffff723ff2dffffff",
  "effee9fbfdf4f7fff7f7ff76fffd4afbff8ffffff2f3ff1g24/0ffff0ffffff6ffff67fffb5cffffcafff9",
  "8ff3f90bfbfd95g125/8fffdf2fffbfffffff2fffb2fdfffbffffff0g11/05ffd2g12/2ffff2g12/57fff7",
  "fffffaadff9ff5ffd69dffff5g125/"]

/-- Packed bitset 5 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask5 : Nat := sunMask% [
  "g25/bbg23/bffcf9ffbdg23/efbbfbdfffffff8fffefffffff9bfbg375/3g16/abg59/bg16/eg22/dg29/e",
  "eg15/caffffcg11/eg16/bfffffffecffeeeeffafbfffbfcg131/dfffff3f3ff7g20/7ff5ffffffffbff4g",
  "12/9g11/7f7fffff3g13/aeffffafffffffdg19/bfffffffffbfffbg29/afffffffbg19/bfbg17/cfffffb",
  "g19/7f7ffeg30/effffffdffddg18/7f7ffefffffdg18/ddffdg31/bg11/ddfffdg12/a9bg21/eeg17/8bf",
  "ffefffdfffffffccfffeg12/effffag11/bffffff6g11/6ffff27fffeeffffffeffffaffffff7ffffeg29/",
  "bg132/dg10/7ffffffccg10/edfff5ffffffccg16/dffff7g11/7g12/effffcg31/eg10/abg10/eeg11/ef",
  "fff2fff9fffffffeg11/7effffffffbfffffffefffeg11/df6eg12/bfbfbfbg41/bf9g26/bbfffffffffb9",
  "bffffdffdfffffffdffffdg17/3g53/bg28/a9ffffbfffbfbbfffffdffffff3fffbf3g11/8cffbfffffffd",
  "cg10/8cffff2fff8fffffff1g11/6g21/bfffff9fffffff5g142/bg20/7g19/bfffffffaffffag14/3fbg1",
  "1/eaefffag26/efffbg30/afbffaffffbeffffffaffffbg14/bg15/efffbg19/9fffffffbfffffffffbfff",
  "bg49/7fffffff3g19/dg267/bfffffffffebg10/eeg16/afbfaeffffffeg12/efffeg12/eeffeffffffffb",
  "fffbffffeeffffff5ffffffebg11/bg21/3fbg28/eg23/effffdfffffffffefffffffff7fffff7ff7fffff",
  "feffffcffffffff7ff5g24/affffaffffffeffff6ffffb5ffffffbfffb9ffffbfbfbffbg132/3fffbg18/b",
  "ffffff4g11/0ffff2g12/2g29/afffbfffffff9fffff5g125/"]

/-- Packed bitset 6 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask6 : Nat := sunMask% [
  "bfffffefffffffffafffffffag30/dffbdg28/bfffffffadg14/bffdfffffeg11/eg23/eg51/dg391/dfff",
  "fdg46/dbg33/bffffffffdffcfffffafffffffdg125/bfffffdfffffffffag83/cfffffafffffffdfffffd",
  "fffcg11/afffffffbfffbg25/7fffag29/bg17/8g14/dg14/eg32/7fffff5ffddg19/7fffffffffdffffff",
  "fdffddffffcdfdffddffffef99g22/b9g10/bbfffbg12/b5g41/9fffffffff9d9fff9d7ffffbfffffffffb",
  "fffffabfffffffbfffbffffff2g11/67fff33fffag19/77fffff3ffbg17/bffbffbbg132/cffffff7fff7f",
  "fffffccg11/efff7ffffffc4g33/7g12/effffdg13/7ffffbbffdffffffff6ffafffffffaag10/aag11/6f",
  "fff27ffbg19/77ffffffffbfffffffefffcfeeffbfffffdf66g14/bg47/9g26/bg10/b9ffdffdffddd9ffb",
  "fdffffdffffefffffbffffffbg82/afffffbg14/bffff2fffbg13/88ffbfffffffaag10/8cffff69ff8g19",
  "/6g18/bffbfffff9fffffff7g141/bbg23/bffffffbffffbffffbg29/bg17/bg26/efffbg30/afffffffff",
  "bg43/efffbbffffffeeffffdfffdg11/bfffffffbfffbg77/dg266/effbffffffffbg10/aafffbg12/afff",
  "ag20/eg16/eg12/bfffffeffefbfffff7ffffff6ffa7g30/3ffff7g25/6fff7f7fff7g13/eg14/efffffdg",
  "12/7g11/dg53/7ffffb5g10/9dffffddfffff9g126/8fffdf2g22/bffffff2g11/0ffff3g42/afffbfffff",
  "ffdfffff5g125/"]

/-- Packed bitset 7 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask7 : Nat := sunMask% [
  "g10/bdg13/bbg23/9ffdf9g29/b9fbffffffff9bg10/99fbffffffdg505/8ce99fffffffeeg10/efffdcfc",
  "fdfffffffdfeffbg13/abe9fffffffec9cbbffffffffbfbbecfdg128/bfbfbbbffffbg32/eg15/bfeefbg1",
  "4/bfffffffffafbeabg31/c15fbffffff9dfe9fffffff5c44ffffffff3fbffb7fffefffffffbffffbfffff",
  "f7ffeffff16ag11/edg12/5ff4dg15/7fffffffffefcg21/efefffdfdg21/7f7fff5f5fefffffffffdffff",
  "fffffdfffdddffffdffffffff77b3fcf5f1ffffffbfffdg25/a99g21/eeg17/89ceg13/ecffcfffffff5ff",
  "5ffeffdfbffffffdffff9ffffffdff4f5ffffff6ffff15fffcfffffffeffcfbfffffffffeff6ff6eg22/7d",
  "1ffffcdg126/5f5ffdfd57f5ffffffccfefdffffff7d5ef5ffffff4ccg15/dfdfffffffff6e7ff7ffd7fff",
  "fffffeffffdg15/7g11/7bffefdffffffffabffdg19/7effffafffdfffffffaffdffffffff7effff6ff7bf",
  "ffffffeefdeg10/7dg15/17bfed17fdg19/d57fdg14/9fdfffffffffeg15/eb9effffffffeddeeg13/efff",
  "ddg15/7fbg20/7g29/eefbg15/eeg10/eabffffffffbfbbfff7ffffffff3fdff93dbff9ffffff888ff9fff",
  "fffdccfffffffff8cbfff2g11/9ffffbffffff6ffff76fdfffffffffb9dff9ffffffd9d7f15df7g130/7ff",
  "fbffffbg30/efeg15/affefbg26/beebg30/bcdff9g30/2f8ff1fdffcfffffffafeffbg14/9ecfffffffac",
  "9cb9g24/9g17/bfff9g49/7fffffdg29/dfffdg265/ebbg10/eg10/efffffbfbfefffffffaffffbfffffff",
  "efffffeg10/aabfabfffffffbfffbffffeg14/ebg11/beg20/3fbfffefffefffffffag11/6efeff6e76g22",
  "/b7bf6ff6efffffffbf37bbff7df7ffffffeefeddffffffff64fdg24/8fedfbffffffeefef7cfb6fffffff",
  "fbffdbbffffffffb7b3dff5dg127/3fffb3g16/dbffffff7ff4ffffffff0ffff38fffdfffffffaffeg14/d",
  "ffebfffffffafffbbffffffdff79f4ff5dg121/"]

/-- Packed bitset 8 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask8 : Nat := sunMask% [
  "g10/bg14/bbg23/bffdf9g32/bffffffff9g11/bbfbg512/bffbffffffffeg15/defffdg28/ebfffffffef",
  "fcg12/bfecfdg172/eg45/effeag43/9ffe9fffffffdffdg18/eg28/eag25/dffcdg15/7fffffffffefeg2",
  "1/efefffdg23/7f7fffff7feg19/dfffdfdffffdffffffff7g15/bfffdg25/a9bg21/eeg17/8bceg13/ecg",
  "16/eg16/9fffffffff4f5ffffff6ffff17g26/efffff6g23/7f1g139/dg10/ecfefdfffffffdfef5ffffff",
  "eceg32/7g12/effffdg31/eg10/abffdg20/effffbfffdg19/7efffffff7bfffffffeffdeg10/7dg15/3fb",
  "fedg42/bfdg28/effffffffedg20/ddg38/7g60/eabffffffffbfbbfff7ffffffff3fffff7dfffdffffff8",
  "8fffdffffffdcg10/8cffff2g23/6ffff7g12/b9fffdfffffffbf7f75ff7g172/eg47/bfebg31/eg34/2fa",
  "ff3g33/effffffffaebebbg24/bg17/bfffbg49/7g305/ebg11/eg16/bfbfeg20/efffffeg10/aabfabfff",
  "ffffbfffbffffeg14/eg12/beg20/3fbfffefffeg20/efefffefeg22/bffffffeeg18/7ffffffeffefdfff",
  "ffffff4fdg36/eefff7fff6g11/dg11/7f7fff5g128/3fffbg17/dbffffff7ff4ffffffff0ffffbg42/aff",
  "fbbffffffdff7ff5ffddg121/"]

/-- Packed bitset 9 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask9 : Nat := sunMask% [
  "g10/bg14/bg24/bffdg43/dg21/dg505/bfffbg24/dg16/bg27/dg13/bfdfdg257/dffffffff9g11/dffdf",
  "fffffffbffffbg12/bffffbg16/bg25/dffdg16/7g39/dg23/7f7g27/dfffffdffffdfffffffff7fffff5f",
  "5ffffffbg29/bbbg40/9bdg15/dg10/7ff7g19/9fffffffff5f5ffffff7ffff17g14/dfbg15/7g23/7f1g1",
  "32/7f7fffff7g21/7d7ff5ffffff7dg28/7ffff7g17/dg27/7bg13/bbg22/7fffffbg14/dffffffff7ffff",
  "ffff7bg10/dg11/7g16/37bfff77g21/d7g17/bg40/dg37/7g22/7g61/bbg10/bbfff7ffffffffbfffff7f",
  "fffdffffff9bbffdffffffddg10/9dbfff3g11/bg11/7ffff7g12/b9fffdfffffffbf7f75ff7g193/bg26/",
  "bffbg66/3fbff3g42/bfbfbbg24/9g17/bfffbg49/7g35/dg270/bbg27/bfbfffffffffbffffbg24/bbbfb",
  "bfffffffbfffbg135/7fffffdf7g11/dg39/dg17/7g11/dg17/5g128/3fffbg18/bffffff7ff5ffffffff9",
  "ffffbg12/bg21/bfffffffbfffbbffffffdfffbf5ffdg122/"]

/-- Packed bitset 10 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask10 : Nat := sunMask% [
  "g10/bg14/bg27/dg31/bg11/9g11/bdfbg512/aeebffffffffeeg15/cfcfdg26/afe9fffffffeffcg10/bf",
  "bfecfdg139/bg81/eabg32/55ffffffff9ffe9fffffff5f75g14/7fffeg19/7ffffffff6ag25/5ff4dg49/",
  "efefffdfdg21/7fffffdfffefffffffffdfffffffffdfffddg15/7fffcg10/bfffdg25/ab9g21/eeg17/8b",
  "cg14/ecg10/5ff7ffeffffbg11/9ffffffdff4f5ffffff6ffff15fffcg22/eff6ffeeg22/7d1ffffcdg126",
  "/5fffffff7fffffffffccfffdfffffffdfff5ffffff4ccg27/6efff7g12/effffdg27/7fffeg10/ag24/ef",
  "fffafffdg20/effff6ff7bfffffffeefdeg10/7dg15/17bfff17g21/d7g17/9fdg26/bfefffffffffdfeeg",
  "17/dg16/7fbg82/bbg10/bbfff7ffffffffbfdfff3dbffdffffff888ffdffffffdcefffffffff8cbfff2g2",
  "3/6ffff77g11/bbg10/d9d7f55df7g139/bg32/eg47/beebg30/befffbg30/2faff3ffffeg28/eefffffff",
  "aebebbg24/bg17/bfffbg355/ebbg10/eg10/efffffbfbfeg20/efffffeg10/aabfabfffffffbfffbffffe",
  "g14/eg12/beg22/bfffffffeg20/efefffef6g29/6eg10/7fffffdf7ffffffeefffdg54/eff6g11/dg11/7",
  "f7fff5g128/3fffbg18/bffffff7ff4ffffffff0ffffbg42/afffbbffffffdff79f4ffddg121/"]

/-- Packed bitset 11 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask11 : Nat := sunMask% [
  "g10/bg14/bbg23/bffdf9g41/dg11/9bfbffffffdg505/9fff9g23/dg45/dfbg11/bfdfdg255/dfdffffff",
  "ffbdg11/dfdffffffffbfbg15/bg50/dg16/7g39/dg23/7f7g27/dfffffdffffdffffffff7ff3fdf5f5fff",
  "fffbg29/bbbg40/9bdg15/dg19/dg13/9fffffffff5f5ffffff7ffff17g14/dg43/1g132/7f7fffff7ff5g",
  "18/7f7ff5ffffff7g29/7f7ff7g17/dg28/bg13/bbg28/bg11/bg11/7g20/dg11/7g16/3fbg45/bg101/7g",
  "61/bbffffffffbfbbg12/3ffff97ffffdffffff9dfff9ffffffddg10/bfffff3g11/bg11/7ffff7g12/bdf",
  "ff9fffffffff7f35ff7g220/bffbg66/3fbff3g42/bfbfbbg24/9g17/bfffbg49/7g35/dg270/bg28/bfbf",
  "ffffffffbg29/bbbfbbfffffffbfffbg32/bg21/3fbg59/bfbg22/df7g11/dfffffffff5g29/dg13/7g15/",
  "dg11/7f7fff5g128/3fffbbg17/bffffff7ff5ffffffff9ffffb9g11/bg29/bfffbbffffffdfffff5ffdg1",
  "22/"]

/-- Packed bitset 12 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask12 : Nat := sunMask% [
  "g13/dffbffffffffbeefeg20/eefcfffcg23/eeefbg11/8fcfefffffffbffbg10/dfffffcfff4g35/7f6fa",
  "fffffeg19/7fffff7f7fdfffffffefefag13/7fffeg120/dfffff5fffffffffdg19/dg11/ddg50/dffffff",
  "f5fffdf57ffdg122/cacffcffcg26/eaaeg11/efeafefeeg21/eeefbff9fffffffecfcceffffffffbfaecc",
  "ecfcg120/8fbcffeffcff2fffa1g18/1f3ff1ffffffffb6f0g24/7f7fff5f7fbdffffffaffca8g12/cff6f",
  "fdffccfff7fbfffef8fffffffbffe9fffffff1f65g14/3ffeeg19/7fffefff77bg19/7ff6afdfecdfddeff",
  "f6fffffffefeeffffffedeg21/e7efffd5g22/777feedfffddffffffefffdcffffff5dffddff7fffa8adff",
  "aff7ffacg10/b9bfffffffffb8aff9g12/a1adg20/eeg17/8bcfffffffffdbff8e46ffedffcff5ff5bfeff",
  "f8ag10/99ffffff4ff4f1ffffff4ffef05ff4ceg18/7fffff7ff7bg19/efff88ffffccg120/ceefff4f7ef",
  "ff7efffffffffccfefdfffffff5fef5ffffff44fef5f5f6f7g18/667ff7g12/eefffcg13/777ffb8ffffff",
  "f5fff4ff8fffffffafffdfffffffa8fdfffffffff6f7ff25ffdg20/effef7ff7bfffffffecfdcfffffff6d",
  "f7cf64f5dfffffffbf35bfafaf8g19/9135fdg12/dfb5dg26/bfffdffffffedfccfffffffc9f69fcfefccf",
  "fffffffbfbfffffb3g20/7g41/7ff7g13/bffbbfffffffbbfb3ff77ffbbbfff2fffbf3dbfffffffff88bfb",
  "fffffff98bfffffffff8cb7ff2bf7eg19/6fffeg14/bffbfffffff59b7cf5df7dg137/bbfffffffffefeff",
  "ffffff3ffbffffffffeefefff7g28/7fbg10/eeafffffffffeeeff77ffecfccfffffffbcef89g30/2faff0",
  "f5fcc6g24/77ffd5g24/ecfcccffffffbffffff7bfbfffffffbfffbg25/7ff7g20/77ffff7f77g296/ebbf",
  "ffffffffaabffbffffffeefffeafafeeg19/efffeg12/efffefffffffebfffbfeefeebfbfff6f7ffffebfa",
  "fffffffffbeg20/3fbfff63f7eg19/667eef7777g20/6fb6ff6f76efbbbfdfef36bffffff5ffffffeefedc",
  "g57/7b5ffffffbffd9bffffffefb6d0ff75dg121/8ffcdf2ff4bg17/dbffffff0f64ffffffff0ff7f2g42/",
  "affc9affffffcff69f5f75dg121/"]

/-- Packed bitset 13 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask13 : Nat := sunMask% [
  "g53/eg29/eg17/eg31/cg39/efffffeg59/eg361/dg56/eg38/dffcg13/dg142/7g23/7g11/eg46/eeg12/",
  "dfffffdfffcfff7fffffffcg11/dg25/7fffeg27/7g34/dg14/eeg31/7fffffdg23/77ffeg16/dffffffff",
  "dffdffffffffdg23/dg29/dg41/dg11/dfffff7g20/eeg18/6g11/6ffff67fffeeg58/eeg126/cffffff7g",
  "10/ccg11/7fff7ffffffc4fffffdfff7g23/7g12/eefffeg13/7fffffdg11/4ffcfffffffefffdfffffffe",
  "eg11/6ffff6g24/eg16/efffcffffffffdffdf64g12/7g49/dg38/dffdfffffffddffdfdg131/6ffffffdg",
  "10/ccg11/eg10/ccffff6fffeg19/eg29/dfffdf5dg210/7g46/cg34/7ffff6fdffc6g25/7fff7g25/cfff",
  "eg396/eeg16/efffeeg19/efffeg12/eg18/effeeffffffff7ffffeg44/eg20/6fffff77g31/eg18/7g10/",
  "deg59/7g10/dg139/cfffdf6g21/dfffffff6g11/4ffff6g42/eg11/dfffff5g125/"]

/-- Packed bitset 14 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask14 : Nat := sunMask% [
  "g601/cecg33/eeg12/effefeg31/dfffffffeffcg14/ecfcg125/eg13/7g23/7fffffffffeg47/ceg16/6g",
  "10/7g18/edfffffff7fe7g14/7fffeg19/7ffffffff7g29/cdg49/efefffdg23/7fffffdg27/dfffffffec",
  "fffffff7ffecg40/eg23/eeg17/cfcg14/ecffffdffcffdfffffeg26/6f7ffffff6ffff75fffcg25/7g27/",
  "dfffffcg121/ceffff5g17/ccg15/7ffffff4cg28/6efff7g12/eg24/cg11/cg10/eg29/6dffdg20/effff",
  "7ff7ffffffffecfdeffffffffdffdfecf5dfffffffff77ffeg26/7g14/dfffdg37/edfeeg17/dg118/7fff",
  "fffff7fffff7dg10/ccg11/eg10/ccf7ff6g23/6g29/ddffff7df7g172/eeg47/eeg20/cfccg43/7feff7f",
  "dffcg29/dg26/cfccg494/eg13/eg30/eg20/efefffff7g29/6eg10/7fffffff7ffffffeefedg58/7g11/d",
  "g12/dffff5dg121/cffcdf7ff7g18/dfffffff7ff6ffffffff4ffff7g42/effcffffffffdfffdf7fffdg12",
  "1/"]

/-- Packed bitset 15 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask15 : Nat := sunMask% [
  "g133/eg226/dfffff5fffffffffdg97/7fffdg122/dg56/eg23/eg14/dffeg11/eg144/7g23/7g58/eeg22",
  "/efff7fffffffcg11/dg25/7fffeg23/efff7g49/eeg37/dg26/eeg17/efffffffdffdffffffffdg23/dg7",
  "1/dg11/dffffff7g19/eeg30/efffffffffeg49/efffeeffffeeg120/ceffff5g17/ccg15/7ffffff4cfff",
  "7fdg22/eefff7g12/eefffeg14/7ffffcg11/cffcfffffffefffdg25/6fffdg23/ef7g11/efffefffffffe",
  "dffcfecffdg17/eg37/dfffdg37/edffefffffffddffdfefffceg126/7g17/ccg22/ccffff6fffeg19/eg2",
  "9/ddffcf7dg245/cffcg43/7ffffffdffcg30/7g25/cfffeg488/7ffffeg44/eg21/7fefff7g29/7feg18/",
  "7g10/deg59/7g23/eff7fdg121/cfffdf7g21/dfffffff7g11/4ffff7g42/effffeffffffcfffdf7f7fdg1",
  "21/"]

/-- Packed bitset 16 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask16 : Nat := sunMask% [
  "g25/bg27/dg29/efbg11/8fffefffffffbffbg488/cg34/eeg16/eg28/efbffbfffffffecfffeg10/bfcg1",
  "25/bg11/3ffff5g23/5g11/5g24/7fffff7g15/acg18/dfffeg19/bfffbfffffff7f7g15/7fffeg19/7fff",
  "ffff7fbg25/dfffdfddg15/effffffedg22/efffffddg22/7f7ffedg23/ddffddffffffa8bg21/bfbg10/d",
  "fffdg12/a9bg21/eeg17/8bg15/ecfffeg12/effffag11/9ffffff6ffff5ffffff6ffff17fffeg25/7fffb",
  "g23/b9g126/ceffffdg17/ccfffdfffffffdfff5ffffffccg33/7g12/effffcg18/bbg11/eg10/ag24/eff",
  "ff2fffdg20/effff7fffbfffffffefffeg11/df6effdfffffffff3fbfffbg39/dfbfdg26/bg11/dg16/dff",
  "fddg17/bg20/7g61/bbffffffffbfbbffffffbbffff3fffbf3dg10/88ffbfffffffdcg10/8cffff2bffeg1",
  "9/6g18/bffbfffffffd9ffdf5fffdg138/bg20/7g47/7fbg11/eag30/befffbg30/2fbff3g61/efffeffff",
  "ffbfffffffbfffffffffbfffbg49/7fffffff7g297/ebg10/eeg16/afbfeg20/efffeg12/eg12/bfffbfff",
  "feebfbg10/ebg11/bg21/3fbfff7fffeg20/effff7f7g31/efffffffff7ffffffff7ffffffeffffcg66/bf",
  "ffbbffffffffbffbffffdg121/8fffdf3fffbg18/bffffff4g11/0ffff3g42/afffbbffffffdfffff5fffd",
  "g121/"]

/-- Packed bitset 17 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask17 : Nat := sunMask% [
  "ffffffffbfbg14/bbg23/aefcf9ffbg10/cg11/efcfaaeaefffffff8fcfeffffaff9bdbffefcecg156/dff",
  "cffffffffbffeffbg14/dg17/effdg14/eff9ffdg136/bfbg14/8afbg26/9bfbg20/dffffffaefff8fefff",
  "ffffffbffbffffffffdg10/9ffffdg13/8fef8ffffffccg10/8cfefcag16/ag15/effcffef8ecfcfefafff",
  "fbffffbccfcffffffffbffffbfffffeffffffbffeg11/cffffffffbffeg17/efafffffffffeffffbffffff",
  "ffag12/bfbdfffffcffffffff9fffbbg29/dffffff9faef8g12/9feefbffffffdfffddffbffffffef8ffbe",
  "aafffeafffffffdffdddg13/eg10/bdfedg19/bdbfffffffafffffffbffcg11/efffebeaffcfefffffffff",
  "efecffffd9ffffcdg14/eeffeffffffccefddg18/ceefffcdffcg19/dfeffcfeefeefffffffdfdffffffff",
  "ddfddfcffdccffffffffbff9g12/bfffdg21/bfffa9bfffffffffaffffaffffffecfeddfffffff9fffff8b",
  "cefffff9fffffffeeffeeg12/effffeg11/9fffffffffcfdffffffeffef8g12/effffaffffffeffefcfffe",
  "fffffff9ffffffeffefffffdf9g30/aaaefbfffffffeeeffffffffeeeefffbbfag12/bfffffffeeefeg12/",
  "eeg10/bbbfbbg30/eefefdffffffeefefdfffffffeeeg31/dffeefeffffffeeffecfefecg19/bfffbffeef",
  "ffffffffabafdg19/eeefffbfbf9fffffffbg11/eeffffffafbffbffffeffdeffbffbffffddffefddfffff",
  "ffffbfbfefeffeg35/affbfbfffffffffeffag13/baefffbfefbabbfffefffeg25/efeffeg18/dg29/dfff",
  "fbg13/eeeefcefffceebea9ffffbfffbfbbdffffdffffffbfffb9g12/8cffb8ffffffdcfeffffffffaefef",
  "eafff8fffffff9ffffbffffffeffefefffeaeeefefebdffb9ffff9fbfffbbdfffdg145/efeg21/afaffaff",
  "bfbfffffffafeffaffffffefefffffafaeffffffffbfeaefffag26/eg34/afbefag12/affefbg14/bebeee",
  "fefbbfbfbbeeffbfbfbfbbg12/9ffffbg12/bfff99ffffffdffffdg36/dfffddffbfbg17/dfffffffdfffd",
  "dffffffbfbffbeffffeffffffffbffbg18/efeefeafbg11/effaffffffefefffffaefeeffefefffffbg11/",
  "bg139/eefffffffffebg10/eeeg15/bbbfafffffffbffffbg14/affefffffbaabfabfffffffbffbbefffee",
  "g13/eeg11/aefffffffffcg10/beafffddffefffffffffeg10/cfefffeeeeffefefffffffffefefffdffff",
  "fffeefffffffbfbfbbg12/cffedcfffffffffdfdg24/8fecfaffffffcfeefcffbebecefefcaafdbafaff9f",
  "bfbfbbeefddeg126/bfffbbg12/9ffffbffffffcffcffffffff8ffffag24/cffefefffeaefffefaafffaff",
  "ffeef9ffdffdffdg122/"]

/-- Packed bitset 18 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask18 : Nat := sunMask% [
  "g25/bbg23/bffdf9g63/dg168/bg199/bg16/8ag28/9bg58/dg29/8fef8fffffffeg11/efffcg17/eg24/e",
  "ffefeg12/cdfdg128/bffffbg38/effeg12/bfeeg28/bfeag31/eg10/bdfedg19/bfbfffffffefffffffbg",
  "14/eg35/cdg18/effffffefeg21/efefffdg28/eg30/dfffddg11/bg12/bfffdg25/e9bfffffffffag11/e",
  "g18/abeeg14/effeg13/effffeg11/9fffffffffcfdffffffeffff8g12/eg14/efeg180/effefdffffffff",
  "fefdfffffffeeg45/effffeg31/eg10/ebffdg20/eg28/eeg16/efffeg27/bfffeffffeg38/bg14/eg24/e",
  "g35/effffeg78/efbfebg24/bffff9g12/8dfff8ffffffdcg10/aeffffeg11/9g11/effffeg12/bffffbg1",
  "2/dg173/efeffeg12/effffeg26/bfeag31/eg34/afbffeg12/eg29/bfbffbg24/9ffffbg12/bfffd9g84/",
  "dfffddffffffffbffbeffffeffffffffbffbg18/efeffeffbg11/effeffffffeg22/bg162/ebg11/eg17/b",
  "bfefffffffbg29/aabfebg16/eeg13/eg12/aefffffffffeg10/bebfffddffeg58/eeg25/effffefffffff",
  "ffdfdg24/cffcfeg24/eefffeg15/dg128/bffffbg17/bfffffffffeffffffff8ffffag42/ag17/dffdg12",
  "2/"]

/-- Packed bitset 19 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask19 : Nat := sunMask% [
  "37f3bf04ff2ff4f3002ffff084f30f8ffb8a05f3ff26f32215f3f044f7540ff70846f7c434f30236f322f5",
  "f71fffffff84f7c4ffffffccfb8915ff1511f59f42f9fff4f30ffffff0ffffff8fff8844f5f522f32266f7",
  "f6ccfdec0ff100c4f544f2f32f62ff22f1f355g19/8f98800ff04g120/88fbbf4cff7ff4f31fafff1fffff",
  "ffaffb9f82f3ff33f73f26f3ff44f75f4ff35f44f77f30f33fabfbbg13/88f39f40f71fc8fb9f02f31g121",
  "/99f98fddfdeffdf988bfffaaffffffdff98899f9fcbbfbaa9ffbf8fffffe9ff9f8ddffddb9f99bbbfbeaf",
  "9fb99ffffffddfdcc99f98899f9e89ff9fcg120/affbaf8ff96ffff9f0ffff00affb2f8ff988aff9f0affb",
  "22cffff4cfff44fffb22effd44bffb02efff2affff11ffffff8ff9848ff9028ff9888ff94fdcffcf30ff2f",
  "f4f104ffffff30f10f9ffdacf4f1f432f3f736f3ff5ff5459ff98c76f76730f50632ff26f5f315ffffffd4",
  "ffc4b1f105g13/9fbfff3fb2ff5ff40ffff44f1fb0fffffa8f5fff4f3fb27f5fbfff5ffc6fffbf2fdff44f",
  "1fb0ff3fff2f1fb11fffffff1fb84f1fb04f9fbc8fffb2699f9ff93f9fffdf9f9bfffff91f1ff9ff9f991f",
  "5f1b3f3fb95f3f1d5fdff9ff1f5ddfffdf1f1fbf3f3f3g12/b9f1f591f1f199f9f993f1f532f3afa2fbaff",
  "6fbaa3ffff3fbf3bffffbfa22f3fa22f3a626f7f276f7e6aff3a266f7e673f3f333f3bbf3ffb3ffffffa2f",
  "3a722ffa6aafbaa62f3a684fbff04fb2ff5fb002fff000ffbff8ffb8814fbff36fb2204fbf0fcfffc0ffb0",
  "144ff443ffb0226fb22f5fb1fffffff84fb8404fb828cfb8af4fb04ffffff01f92ff6f1002fff0000f10f9",
  "fff9844f5f422f32204f3f144f5440ff102ffffff30f10223ff22g12/c0f5c400ff21f8f98846f5c400f18",
  "f20f92ff4f10f2fff0f88f98f9ffd9f00ffff37f3af44f3ff66ff6f1ff11f44f56fb0f10f73f33ffff33ff",
  "fffffcff98f00ff0f8cf98f40f54f89ff8fb9ffbfffff8cffffff88ff8f8fff8c88fffcfbffbfffffffccf",
  "fde8fff8cccffceb8ff8eeaffaef9ff9dffffff88ff8c88ff8c88ff8c8affcc4cf5cfc8f9affff1f32fff8",
  "16ff32fcff9ab6ff5f56ff7f704fff1ffffff0ff1f144f54db0f1032bff23f1f331ffffff80ff8500f111c",
  "cfdcd19f11503f18f02ff2ff4f1ff2fff0f00f12faff98f00f1ff33ff3f04f7ff4cf54ffff10f44ff6f31f",
  "11f22f72g13/82f38f44f54f88fb8f10f1ff9ff58f03f92ff5f5443fff3501f10f8ff98c11f1f423fb3615",
  "fff545f5460ff14457f555b9f99e27ff26fffb9fffffff8ff98f01f19689f9ce05f12404f98ffffffff4f1",
  "002fff0004f18fffffff15f1f126f3a21cf3f244f5442ff50055f555fcfdcf26f3a3f5f713ffffff95f195",
  "04f9128ffd8814f1f4a0f18f20fd2ff4ff012fff0020f10faff98820f1f033f33324fff464f5443ff51164",
  "f544g13/5f755g12/a0ff00efff8820ff0499fb9ff8fbaffcfba8efffccfffb8f8ffbf899fff9aafbaa9cf",
  "bfcccffccaffb8fccffccbafbaaaafbaafdffddffffffcdfffc8afb88ccffcc8afb8c1ff1ff98f9fffcf1f",
  "03ffff010f3ffbffbfa10f1f076f7f654f3f0ffffff1ff5f074f5f47af3f232f3f2f1f3f5ffffffd0f1f51",
  "1f1f498f9f8g12/44fd6ff4f9002fff0000f12f8ff98c80f1f026f32244f3f0f4f54f0ff10044f54576f76",
  "633f3bbf1ff11g12/44f10088f9c880f11cf0f18f12f92ff6f1f23fff0211f91fbffbaa10f1fa3ff32f14f",
  "3f2dffdce1ff182fffffff0f10372f3f2f9fbfbffffffdcf5f654f54699f99b18f10622f3af22fb6ff6f3f",
  "66fff66a2f32faffbaaffffff23f3623ff3f26fff762fff3266f76f32f32662f323f7f777ffffffa6f3ef2",
  "6f362aafbaa22f726fff18ffff92ffff111ffff04fff18ffff988fff9f8fff722fffffffff54ffff100fff",
  "ffffff546ffff22fff311fffffffff195fff54cfff9f8fff10400f1af00fbffffffff2fff8111f11ffffff",
  "f0ff1ff22f3a31ff3f155f55d0ff1f1f6f777f0f10322f323f3f333ffffff91f1f520f943cefdcd80f1058",
  "afd8f00f9eff4f180afff801ff18f8ffff804f1f022f7af04f3f8ffffff8ff98f44f5c431ffc22ff3a2g12",
  "/8ff1a480f1808ef9880ff1c4ffffff88f9ffffffffafff88c8ff8f9ff99df9f9ffaaffaaacfbfcccfdcc8",
  "ff988ccfdecb9f99baafbaafdfffdffffff88f98c88f9aaddfddd88ff9e"]

/-- Packed bitset 20 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask20 : Nat := sunMask% [
  "37f3bf04ff2ff4f3002ffff004f30f8ffb8805f3ff26f32205f3f044f7540ff30044f74434f30236f322f5",
  "f31fffffff84f384ffffff8cfb8915ff1511f19f00f9fff4f10ffffff0ffffff8fff8844f5f522f32266f7",
  "f6ccfdcc0ff10044f544f2f32f22ff22f1f311g19/8f98800ff04g120/88fb9f44ff7ff4f31f2fff1fffff",
  "ff8ffb9f00f3ff33f33f26f3ff44f75f0ff31f44f75f30f31fabfbbg13/80f39f00f31f88fb9f00f31g121",
  "/99f98fddfdeffdf988bfffaaffffff9ff98899f9f8bbfbaa9ffbf8fffffe9ff9f8ddffddb9f99bbbfbaaf",
  "9fb99ffffffddfdcc99f98899f9889ff9fcg120/affbaf8ff92ffff9f0ffff00affb2f8ff9888ff9f0affb",
  "22cffff4cffd44fffb22cffd44bff902afff22ffff11ffffff8ff9848ff9008ff9888ff90fdcffcf10ff2f",
  "f4f104ffffff10f10f9ff98cf0f1f432f3f736f3ff5ff5459ff98c76f76730f10632ff26f1f315ffffffd4",
  "ffc411f105g13/1fbfff3fb2ff5fb00ffff44f1fb0fffff88f5fff4f3fb23f5fbfff5ff44fffbf2f5ff44f",
  "1fb0ff3fff2f1fb11fffffff1fb84f1fb00f9fb88fffb2691f1ff91f9fffdf9f9bfffff91f1ff9ff9f991f",
  "1f1b3f3f395f3f1d5f5ff9ff1f1ddfffdf1f1f3f3f3f3g12/91f1f591f1f199f9f991f1f522f3af22fbaff",
  "6f3a23fffb3f3f3bffffbfa22f3f222f3a226f3f276f7e62ff3a266f7e633f3f333f3b3f3ffb3ffffffa2f",
  "3a722ffa2aafbaa22f3a604fbff04fb2ff5fb002fff000ffbff8ffb8804fbff26fb2204fbf0fcfffc0ffb0",
  "144ff443ffb0226fb22f5fb1fffffff84fb8404fb008cfb88f4fb04ffffff01f92ff4f1002fff0000f10f8",
  "fff9844f5f422f32204f3f144f5440ff100ffffff30f10223ff22g12/80f18400ff01f8f98844f54400f18",
  "f00f92ff4f10f2fff0f88f98f9ff99f00ffff23f32f04f3ff66ff6f1ff11f44f54f30f10f33f33ffff33ff",
  "fffff8ff18f00ff0f88f98f00f10f89ff8f99ffbfffff8cffffff88ff8f8fff8c88fffcbbffbfffffffccf",
  "fdc8fff8cccffccb8ff8eaaffaef9ff9dffffff88ff8c88ff8c88ff8c88ff8c44f5cf88f9affff1f12fff0",
  "12ff32f8ff9894ff5f56ff7f704fff1ffffff0ff1f144f54530f10323ff23f1f311ffffff80ff8500f111c",
  "cfdcd11f11501f18f00ff2ff4f1ff2fff0f00f10f8ff98f00f1ff33ff3f04f3ff44f54ffff10f44ff4f31f",
  "11f22f32g13/80f18f44f54f88f98f10f1ff0ff18f01f92ff5f5443fff1501f10f8ff98c01f1f423f33615",
  "fff545f5440ff10455f555b9f99e23ff26fffb9dffffff8ff18f01f11489f98c01f10404f18ffffffff4f1",
  "002fff0004f10fffffff15f1f126f32204f3f044f5440ff10055f555fcfdcf26f323f5f311ffffff95f195",
  "04f1108ff98814f1f420f18f20f92ff4ff012fff0020f10faff98820f1f033f33324fff064f5443ff11164",
  "f544g13/5f755g12/20ff00afff8820ff0499fb9ff8fbaffcfb88efffccfffb8f8ffbf899fff9aafbaa9cf",
  "bf8ccffcc8ffb8fccffccbafbaaaafbaafdffddffffffcdfffc88fb88ccffcc88fb8c1ff1ff98f9fff4f1f",
  "03ffff010f1ffbffbfa10f1f076f7f614f3f0ffffff1ff1f054f5f432f3f232f3f2f1f3f1ffffff90f1f51",
  "1f1f098f9f8g12/44fd6ff4f1002fff0000f10f8ff98800f1f022f32204f3f0f4f54f0ff10044f54576f76",
  "633f333f1ff11g12/00f10088f98800f114f0f18f10f92ff4f1f23fff0211f11fbffbaa10f1f23ff32f14f",
  "3f2dffdce1ff102fffffff0f10332f3f2f9fbfbffffffd4f5f654f54699f99b10f10622f3af22fb2ff6f3f",
  "22fff2222f32faffbaaffffff23f3223ff3f26fff762fff3266f76f32f32222f323f7f777ffffffa2f3af2",
  "2f322aafbaa22f326fff18ffff92ffff111ffff00fff10ffff988fff9f8fff322fffffffff54ffff100fff",
  "ffffff546ffff22fff311fffffffff195fff544fff9f8fff10400f18f00f9ffffffff2fff0111f11ffffff",
  "f0ff1ff22f3231ff3f155f5550ff1f1f6f777f0f10322f323f3f333ffffff91f1f500f101ccfdcd00f1058",
  "8f98f00f9aff4f1802fff800ff18f8ffff800f1f022f3af04f3f0ffffff8ff98f44f5c431ff822ff3a2g12",
  "/8ff18400f18088f9880ff184ffffff88f9ffffffffafff8888ff8f9ff999f9f9ffaafbaa8cfbf8ccfdcc8",
  "ff988ccfdccb9f99baafbaafdfffdffffff88f98c88f988ddfddd88ff9c"]

/-- Packed bitset 21 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask21 : Nat := sunMask% [
  "ffffffefffffffffeefffffeffffeg24/efffffeg22/eeg12/efffeeg24/4ffffff4g23/6g10/67fff6cff",
  "ffeg18/e6fff6f5fff7g24/6g131/5dfffff5ff5fffffdg31/7fff7g13/7g29/5fffffddffdf5fff5g134/",
  "dffcg79/ddffcfdfffdfffffefdg125/efffefcg10/6g23/7ffffffcffffecfff76g17/7efffeeffff7fff",
  "ffffcfffe6g12/cfff6fffffcfffff7fffff4g11/cg25/7fff6g13/7fffffffff6fffff5g17/5g20/7ffff",
  "f5fff6fffffeg13/7fff7fffffff7fffffdfff6g19/7fffefdg11/7fff6fffff7fdfffefffffffdfffff7g",
  "17/dg23/7fff7g29/7g13/dfffffffff7fdg23/7ffeeg18/77g10/67fff67fffe6g19/7fffff7fff7g17/7",
  "efffeeffffeg127/55fffff6fff6effffeccg22/44fff7fcfff6g12/7fffffe7fff6g12/c6fff6g12/cfff",
  "fffcffff64ff7ff4ff4fefffcfecffcfffffff76g16/6eff6g29/7fffffffefffcfffffffedffcf6fff4ff",
  "ffffffdffffffffefffffffcdffdffffffffeg16/dfffdg19/eeffeefdg10/ccffcfdfffdfedffdecfffcg",
  "121/efffef4fff7fffffffefffffccffeg19/ccffff6eff6g19/efff6g14/effef5fffdfddffcf5g21/5ff",
  "fffffcfffefffffff7g11/5fffff4fff4g19/efffefffffdfffffffcfffcf5fffdfffffff5fff6g122/cff",
  "cffffffffcffcfffffcefdg23/4fff67dff46g25/5ff57g16/57g373/effeffffffffeffffffffeg13/7eg",
  "10/7effffffffeg20/eg22/7g15/effffffff7ff7ff6fff6ffffffefffeg48/6efffe7f7ff77ffffffe6ff",
  "efffffffeffffeefff6g18/7ffffceffffcg48/6g11/7g10/d7ffffdffffffeffffdg121/eeffdf44g14/d",
  "fffffdfffffff76g10/44fffeg23/6g18/cffffedfffffcfffdf4fffdfffffffccg16/ceffcg19/eefffec",
  "cffeeg36/dcffcg13/efffdf"]

/-- Packed bitset 22 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask22 : Nat := sunMask% [
  "ffffffefffffffffeeg10/eg53/eeg12/effffeg24/4g41/6ffff6cffffeg18/effff6g30/6g131/5g47/7",
  "g17/7g29/7g11/7g141/dg79/dfffdg143/efdg47/dfff7g37/dfffeg23/cfffff7fffff4g11/cg29/6g13",
  "/7fffffffff6g23/dg30/6g23/7g17/6g23/eg17/6fffff7g65/7g29/7g23/7g258/dg10/effffffdg34/e",
  "g23/eg12/dg29/6fffffffffcg37/6fff6g37/efffcg13/6g21/efffffffcfffdg25/dfffdg19/efffeeg1",
  "2/cfffcfffffdfffffffefffeg127/7fff7g43/7fff7g23/7g19/7fffdfffffff7g21/5fffffffcfffeg19",
  "/7fffff5fff4g19/efffeg13/cfffcfffffdfffffff7fffeg125/dg11/dg41/dg47/57g502/7ffffff6g10",
  "/eg48/6ffffe7g16/eg17/eg18/7g59/7g22/d7ffffdg133/efffdf4g41/6ffffeg23/6g18/cffffeg24/d",
  "g17/cfffcg19/effffeg42/dfffcg19/"]

/-- Packed bitset 23 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask23 : Nat := sunMask% [
  "g126/dffffff6g23/6g11/7fff6g25/7fff7f7fff7g24/6g131/5fffffffffdg55/7g35/ddffdf7fff5g13",
  "4/dffdg79/ddffcg11/eg144/6g23/7g16/76g17/7g22/eeg22/efffff7fffff4g11/dg25/7fff6g13/7ff",
  "fffffff6fffff7g44/5fffeg31/7fffffdg23/7fffefdg15/eg43/dg57/7g13/dg11/dg256/5ffffff7g10",
  "/ccg22/44fff7fcfff6g12/7fffffe7fff6g12/cefffeg19/cg11/4ffcfffffffeg11/76g16/6g41/efffc",
  "fffffffedffcfeg21/eg37/dfffdg26/dg10/cdffcfffffffedffdg133/5fff7g13/ccg22/ccffff6eff6g",
  "19/eg29/ddffcf7g21/5fffffffdg11/7g11/5fffff7fff4g19/efffeg13/dfffcg13/7fff7g122/cffcg4",
  "4/7fffffdffceg550/7ffefff7g64/e7f7ff77fffffffeffeg17/6g18/7g10/dg60/7g10/dg12/effffdg1",
  "21/efffdf5g21/dfffffff7g11/4ffffeg23/6g18/cffffeffffffcfffdf7fffdg121/"]

/-- Packed bitset 24 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask24 : Nat := sunMask% [
  "g126/7ffffffeg23/6g10/67fffeg24/e6fff7g30/6g131/7ffffffdffdg55/7g41/7g141/dg80/dffdg19",
  "7/7g41/eg23/efffff7fffff4g11/cg43/7fffffffff6fffffdg44/5fffeg31/7fffffdg23/7fffeg17/eg",
  "11/eg31/dg23/7g33/7g13/dg11/dg263/eg11/dg23/efffffcfffeg18/effffeg30/effffffcffff7ffff",
  "ff4g23/6g16/6fffeg37/efffcffffffffdffcfeg21/eg20/eg40/efffeeg12/ecffcffffffffdffdeg136",
  "/7g14/dg23/dffffffff7g23/7g29/dg23/5g11/eg19/7fffff7fff5g19/efffefffffdfffffffefffcg13",
  "/7g126/effeg20/dg23/4fffffdffcg551/7ffffffeg59/6ffffe7g16/eg12/effffeg18/7g59/7g22/dg1",
  "39/eeffdf7g21/dffffffffeg10/6cfffeg23/6g18/effffeg10/dfeg29/efffdg19/eefffeeffffeg37/c",
  "ffcg19/"]

/-- Packed bitset 25 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask25 : Nat := sunMask% [
  "g16/eg65/eeg17/eg31/4g23/6g11/7fffefffffeg19/6fffef7g490/ddffdg13/dg131/dg89/dfffeg13/",
  "dfffffffffefffff7fffff4g11/dg25/7fff6g13/7fffffffff6fffff7g17/dg26/5fffeg31/7fffffdg23",
  "/7fffeg17/eg19/dg23/dg23/7fff7g29/7g13/dg11/dg256/dg17/ccg22/ccfffffcfffeg18/effffeg12",
  "/dg24/cffffffff7ff4ff4g19/76g16/6eff7g29/7fffffffefffcffffffffdffdf6fff7g17/eg37/dfffd",
  "g19/eeffeeg12/cdffcfffffdffdffdfcfffeg127/4fff7g13/ccg22/ccffff6eff6g19/efffeg23/dfdff",
  "fdf7g21/5fffffffdg11/7g11/5fffff6fff4g19/efffeg13/cfffcfffffdfffffff5fff6g122/dffdffff",
  "ffffcffcg32/6fffffdff46g46/dg503/7ffefff7g64/e7f7ff77g10/eg17/6g18/7g10/dg48/6g11/7g10",
  "/dfffffdg133/efffdf4g29/77g10/45fffeg23/6g18/cffffeffffffdfffff5g125/"]

/-- Packed bitset 26 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask26 : Nat := sunMask% [
  "g16/dg11/dg29/dg41/dg20/dfddf66fffffdff6g20/efffff7ff77effffeecfdeeg18/efff66fff7d7g15",
  "1/dffff7cfffff5f7dg20/efffff7g10/7ef7g14/7ef7g23/7ff75ffdffeg137/dffffffffdg80/dffdffd",
  "fddg137/efffff6g47/4fffff6g17/efffffdg11/cffffddffffdcg11/cg10/74fffffff7ff54g28/54fff",
  "ffefffffff7ff7efffff6ffff7dg16/5dg26/5fff6fffffff7g17/7g11/dfff6g13/7g27/6f5fff7fffffe",
  "fffffffffdfff7fffffdg11/dg17/7g13/dg15/7f7fffff7f7g13/dfffff7fff7fdfdg255/dfffffffffef",
  "ffffffdg17/efffffefffffcfffeg23/eg37/dfdff66ffeff5f7g21/efffff7g10/6fffef7ff7dg11/efff",
  "f7fffff7ffffffffefffcffffffffeffeg14/dffffffffeeffffffedffcffffffffeg16/ecffffefffcg13",
  "/efffeeffffdfffffffedffcefdffdfffffceg130/dfffff7g14/df57g29/7g16/7ffffff7g20/df5dffff",
  "fdg13/7fff6ffdf756ffffffedffcg20/dffff7dff4fefffcg13/efffe6ffffdfffffffefffcffdffdffdf",
  "feeg127/cfdcffffffff5ff4fffffff74f54g20/cg53/5ff57g135/dfffcfffffff7g21/efffff6fff7g12",
  "/7g20/7g15/dfff777f7f7fefffeg141/7fffffffffdfddffffffffeffffffffeffcg13/7fffffffffef7e",
  "ffff7g15/df7fffff7g21/7ff6ffffffefffffffff76g14/7ff66g25/7ffe6fff7e7fff7f7fffffffff7ef",
  "fff77ffffffeg21/7f7fffffffff5g19/7fffffffff5dffff7g11/7f7g10/dg10/7dffff5dffffdfffffff",
  "feeffffeeg17/dg17/eg11/dffffeg48/eg11/efddf64g19/ddffffffffeg10/ecfffeg19/7fff6fffffeg",
  "15/7fffffffffefddg14/cg16/eeg17/effeeeefffeffffffefffeg32/dfffffdfdg14/"]

/-- Packed bitset 27 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask27 : Nat := sunMask% [
  "g123/ddf7fffffffffeg20/eg10/effffefffdg20/efffe7ffffdg157/7fffffffffdg37/7g47/7fffdg14",
  "9/dg89/dg137/efffffeg47/7g23/eg17/eg10/deg11/cg11/4g10/dcg53/6fffffdg16/5dg26/7fff6g41",
  "/6g41/6fffff7fffffefffffffffdfff7g49/dg25/7g23/7g301/efffffefffeg23/eg39/dff76ffeff7g4",
  "0/6fffeg37/efffcg11/eg23/efffffffefffdffffffffeg40/efffeeg12/efffcfffffdfffffdeg130/df",
  "ffff7g16/dg30/7g23/7g22/5dfffffdg23/dfffffffefffcg25/7fff5g19/efffefffffdfffffffefffcf",
  "ffffdg134/effeg44/eg56/57g499/7ff6ffffffeg10/eg53/e7g15/7effff77g30/7fffffffffdg29/5g3",
  "0/dg10/7dffff5dffffdg129/efddf7eg19/ddffffffffeg10/eefffeg45/7g12/dg31/eeg22/eefffeg66",
  "/"]

/-- Packed bitset 28 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask28 : Nat := sunMask% [
  "g16/dg41/dg67/6g41/effffeeffffeg18/effffeg162/7g65/7g183/dg83/dfffffdg137/eg53/7g23/eg",
  "17/eg23/cg11/5g11/cg43/7fffffffff6fffffdg17/dg30/7g41/6g41/6fffff7g95/7g23/7g311/eg23/",
  "eg42/6g47/efffeg37/efffcg47/cg25/eg23/efffeeg12/efffcfffffdg269/dg11/cg29/cg19/efffeff",
  "fffdfffffffefffcfffffdg149/dg89/57g520/eg48/6ffffe7fffff7g10/efffff7g30/7g59/7g10/dg11",
  "/dfffffdg137/df6g70/6g90/effffeg66/"]

/-- Packed bitset 29 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask29 : Nat := sunMask% [
  "ffffbfcfffffffff89effff9cfffeg25/efffdfffffffcfffffffff9bffffabffffbfffffffcffffdg10/9",
  "9dfffff7fffff4g16/1g12/effff5ffffff6ffff7effffdffffffdffffdffffff6ffff3fffff5g23/94fff",
  "fdg366/dfffffffff99fffffbg29/dg12/dffffdffffbbfffffbffffbdffffffdfffddffffbbffffffdfff",
  "fdg124/afdfff6g11/1fffff2g29/4g17/8fffff2fffff3fffffffdfffcfffff0fdfff9fdfffffffffcf7f",
  "ff2fffff0fffffff7fff2g25/7fff6fffffff7fffff7fffafffff2fffff3g17/0g29/45ffff45ffff6g12/",
  "5g16/c7g11/5ffff9ffffffbg16/8dffff45ffffddffffe7g53/3g23/bfffff3g17/dfffff1dffff9dffff",
  "57fffffffffefffffab7ffff7g12/effffbffffff6ffff77fffefffffff6ffff7ffffff7fffbbffffb7g10",
  "/afffffb7ffffbbffffe7ffffff7fff7fffff7f7fff7ddg23/5g17/5ffffdfffff77fff7g13/dffffdffff",
  "ffdg17/dg10/9effffdcg11/effffdffffffcffff9fffffdg23/bg12/dffffdeg10/bcffffd7fff9f6fff6",
  "fffff0f6fff0g13/eg17/6fff6fffffffefffffffff9f7fff3fffff3fffffffefffcf6fff0fffffdf6g142",
  "/bfffffbg53/bfffffbg23/bg16/8f4fff2fffffff6g17/eg11/4fffff6fff4fffffff4fffffffff9f6fff",
  "2g13/dfff8f7fffdfdfffdf7fffffffffaf4fff6fffff5f7fff3fcfffag19/5fffff7fff4fffffff5fffff",
  "ffff9f6fff2fffffbfffffffcfff8fefff9fdfffdf4fffef6fff8g11/1b7fff094g23/5ffffbefffcdffff",
  "ffdffffdffffcf6fffabffff3fffffffdfffdf6fff1fdffffd5fffffffff9fffffafffff89efff25g12/ef",
  "fff9ffffff6ffff7ffff67ffffff6ffff5g30/efff01ffff99ffffe5ffffdfffffefffffefffffdfffffeg",
  "47/efffffeg23/cg11/ef7g16/7fffff77g16/3ffffff7ffff7g12/7ffff7fffff37ffff3fffff7g23/bg1",
  "2/efffefffff01ffffff5fff3g12/1g11/5ffff6g12/57fffe7ffffbbffff35g12/6fffcddfffdbg23/37f",
  "ffb35g16/bg34/a37ffffbg12/dfffff7fffefdfffbf5fffe77fffbf7fff6ffffff77fff67ffffag19/7ff",
  "ff37fff77g12/7fffafffff23ffff77g10/ef7fff63ffffbb7fffe7ffff9g12/5ffff1fffffbg12/9g34/d",
  "7ffff33ffff75g10/9dffff5dfffff9fffff5g120/efff9f4g11/efff91g12/effff1ffffff4ffff9g12/6",
  "ffff7ffffd7g18/cfffbfefff91dfffff5ffff5ffffffdg11/effff9cfffeg19/efffffefffcdffffffeff",
  "fffffff9bg18/dfff9defffabdfffdddfffff"]

/-- Packed bitset 30 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask30 : Nat := sunMask% [
  "ffffffdfffffffffd9fffff9g34/dg17/dg19/dffffdg12/dfffff7fffff7g52/dg23/bg30/7g371/dg89/",
  "dfffdg145/dg15/7fffff7g47/dg29/5fffffffdg11/7fffffffff5g11/7g29/7g13/7fffffffff7fffff7",
  "g17/dg29/57g23/7g16/d7g16/dg29/57g113/dfffff5ffffffdg131/7fffffffff7fffff7g25/dg33/7g1",
  "3/dg29/dg10/dffffffdg28/dg42/dffffdg12/dfffffffffdf7g15/5g35/7g17/dfffff7g17/dfffff5ff",
  "fffff7g371/5fffffffff5f7fff7g25/dfffffffff5g17/dg37/5g22/bffff7g30/bg29/bffff7g47/d9ff",
  "ff7dg17/bg64/55g34/dg83/dg37/7g111/5g11/7g29/7g29/7g17/dg30/37fffff5g52/3fffffbg12/dff",
  "fff7g11/5g22/7g35/bg28/73ffff77g16/73g16/dg12/7ffff5g53/d7ffff73g16/dfffff5g137/df5g41",
  "/dg27/dg19/dg17/5g11/dg16/9g35/dg17/bg36/dfffff"]

/-- Packed bitset 31 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask31 : Nat := sunMask% [
  "ffffffefffffffffa9effffdg58/eg13/effffdg41/dg35/dg29/dg478/bfffffffdfffdfffffbfffffffd",
  "g131/dg15/9g73/dfffcfffffafffffffdfffffffffcfffff3fffff0g11/bg25/7fff6g13/7fffffffff6f",
  "ffff3g17/0g29/4dfffffdg34/cg41/ddffff4dffffddffffeg108/1fffff9dg21/abg18/eg11/6ffff77f",
  "ffeg29/bg17/b7ffffbbffffeg127/dg11/efffffcg23/cffffdfffffdg36/dffffdg24/6fff7fffff0fef",
  "ffcg13/eg17/6fff7g29/3fffffffefffcfffffafffffdf6g251/6fff3fffffffeg29/cfffff6fff6g19/e",
  "fffeg17/af7fffdfdfffdf7g11/efff7fffff5fffffbg25/5fffff7fff4g19/efffffffffbg17/9fffffff",
  "4fffeg17/3bffffbg30/bg34/3g17/7g137/dg17/dg83/dg270/3ffffbg18/bg35/7g24/7fffeg11/eg11/",
  "7ffffff7g64/e7ffff77g10/effffffbfffffbffffefffffdg12/5ffffdfffffbg48/7g10/75g10/9dffff",
  "5dfffff9g126/efffdf6g15/bg13/eg11/4ffffbg23/7g18/cfffbfffffffdfffff5g11/dg16/dg24/efff",
  "ffefffedg46/bbdfffddffffff"]

/-- Packed bitset 32 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask32 : Nat := sunMask% [
  "ffffffcfffffffffcfefffffffffeg29/dg23/eg13/cg17/dg11/4g34/7ffffffefffffeg23/effff7ffff",
  "f7g24/6g461/dfffdg143/efdg15/dg35/4g17/efffffefffff7fffffffdfffcfffffefffffffdffffffff",
  "fcg11/4g11/eg29/6g13/7fffefffff6fffff7g17/cg30/7g23/7g17/7g47/7g95/7g23/7g28/eg31/efff",
  "ffffffeg48/7g10/eg127/dg17/dg71/dg17/dg11/6fffffffffefffffdg31/6fff6g37/efffcfffffcfff",
  "ffff6g371/4fffffffff5fffffffdfffeg19/dfffff7fff4g19/efffeg13/cfffcfffffdfffffff5fffeg1",
  "25/dg11/dg89/57g34/dg83/dg270/7ffffffdg51/e7g18/dfffff7fffefffffff5g22/7g10/eg47/effff",
  "fe7ffff77g10/efffff6g11/efffffdg12/7ffffdg54/7g10/77g10/dfffff5g133/efffdf4g15/dg25/dg",
  "28/7g18/cg17/5g11/dg17/dfffeg19/efffffeg41/dg23/"]

/-- Packed bitset 33 in the quad geo6r00neg x certificate. -/
noncomputable def certificateQuadGeo6R00NegXMask33 : Nat := sunMask% [
  "g17/bfffff9g77/dg41/dg17/dg17/dffffffdffffdg17/dg24/dffffdg366/dg16/bg29/dg35/dffffffd",
  "fffddg144/dg15/5g59/7g23/5fffffffdg59/7fff7g13/7fffffffff7fffff7g17/7g29/77g40/d7g11/5",
  "g29/dffff55g119/1ffffffdfffff7g17/7g29/7fffff7g11/7g69/7fffff7ddg23/5g17/5ffffdfffff7f",
  "fff7g13/dffffdg24/dg17/dg16/dg54/dffffdg12/dffffd7fffdf7g15/5g35/7g23/7fffff7g11/df7ff",
  "f5fffffff7g371/7fffffffff7f7fff7g25/5fffff7fff5fffffff5g39/dfffffff5fffff7g16/b7fff7g2",
  "5/7ffffbg34/7g17/7fffffff7g22/bg23/bg82/dg17/dg83/dg79/7g69/7g41/7g29/7g17/dg30/3fffff",
  "fdg52/7g18/dfffff7g11/5fffff7fffff7g10/7g30/7ffff3g29/7ffff77g17/3g16/dg12/7ffff5g18/9",
  "g35/7ffff77ffff75g10/ddffff5dg136/df7g41/5g17/7g29/dfffffffffdfffffff5g11/dg16/dg34/dd",
  "g54/dfffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R00NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R00NegXMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := (sunMask% ["g3600/"])
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := certificateQuadGeo6R00NegXMask2
private noncomputable def m6c0 : Nat := certificateQuadGeo6R00NegXMask3
private noncomputable def m7 : Nat := certificateQuadGeo6R00NegXMask4
private noncomputable def m8 : Nat := (sunMask% ["g3600/"])
private noncomputable def m9 : Nat := certificateQuadGeo6R00NegXMask5
private noncomputable def m10 : Nat := certificateQuadGeo6R00NegXMask6
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R00NegXMask7
private noncomputable def m13 : Nat := certificateQuadGeo6R00NegXMask8
private noncomputable def m14 : Nat := certificateQuadGeo6R00NegXMask9
private noncomputable def m15 : Nat := certificateQuadGeo6R00NegXMask10
private noncomputable def m16 : Nat := certificateQuadGeo6R00NegXMask11
private noncomputable def m17 : Nat := certificateQuadGeo6R00NegXMask12
private noncomputable def m18 : Nat := certificateQuadGeo6R00NegXMask13
private noncomputable def m19 : Nat := certificateQuadGeo6R00NegXMask14
private noncomputable def m20 : Nat := certificateQuadGeo6R00NegXMask15
private noncomputable def m21 : Nat := certificateQuadGeo6R00NegXMask16
private noncomputable def m22 : Nat := certificateQuadGeo6R00NegXMask17
private noncomputable def m23 : Nat := (sunMask% ["g3600/"])
private noncomputable def m24 : Nat := certificateQuadGeo6R00NegXMask18
private noncomputable def m25 : Nat := (sunMask% ["g3600/"])
private noncomputable def m26 : Nat := (sunMask% ["g3600/"])
private noncomputable def m27 : Nat := certificateQuadGeo6R00NegXMask19
private noncomputable def m27c0 : Nat := certificateQuadGeo6R00NegXMask20
private noncomputable def m28 : Nat := (sunMask% ["g3600/"])
private noncomputable def m29 : Nat := certificateQuadGeo6R00NegXMask21
private noncomputable def m30 : Nat := certificateQuadGeo6R00NegXMask22
private noncomputable def m31 : Nat := certificateQuadGeo6R00NegXMask23
private noncomputable def m32 : Nat := certificateQuadGeo6R00NegXMask24
private noncomputable def m33 : Nat := certificateQuadGeo6R00NegXMask25
private noncomputable def m34 : Nat := certificateQuadGeo6R00NegXMask26
private noncomputable def m35 : Nat := (sunMask% ["g3600/"])
private noncomputable def m36 : Nat := certificateQuadGeo6R00NegXMask27
private noncomputable def m37 : Nat := (sunMask% ["g3600/"])
private noncomputable def m38 : Nat := certificateQuadGeo6R00NegXMask28
private noncomputable def m39 : Nat := certificateQuadGeo6R00NegXMask29
private noncomputable def m40 : Nat := certificateQuadGeo6R00NegXMask30
private noncomputable def m41 : Nat := certificateQuadGeo6R00NegXMask31
private noncomputable def m42 : Nat := certificateQuadGeo6R00NegXMask32
private noncomputable def m43 : Nat := certificateQuadGeo6R00NegXMask33
private noncomputable def m44 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [38264, 54781, 44, 54787, 22360, 54812, 54820, 54839, 54857, 54872, 31028, 54885, 54896, 9271,
    54922, 54942, 54953, 54966, 54981, 31123, 34892, 54995, 55016, 55034, 55040, 55071, 55076,
    55092, 55107, 22753, 55129, 55137, 55154, 55177, 55195, 55200, 23227, 55216, 55236, 55261,
    55277, 55295, 55307, 55320, 55335, 55353, 38776, 55364, 55385, 55396, 55413, 55433, 55449,
    55471, 55473, 55488, 55506, 55534, 10609, 55547, 55554, 55583, 55595, 55614, 55630, 55647,
    55648, 55666, 55693, 55708, 55722, 55730, 55756, 55775, 53033, 55789, 55799, 55818, 55836,
    55844, 55871, 55874, 55893, 55912, 55930, 55941, 55954, 55971, 28429, 55984, 56014, 56022,
    56032, 56055, 56064, 56081, 56111, 56115, 56130, 56156, 56166, 56183, 56205, 56218, 56236,
    56255, 56256, 56281, 56294, 2410, 56307, 56332, 56338, 56357, 56370, 56384, 56415, 56416,
    56439, 56452, 56474, 56489, 56499, 56524, 56542, 56550, 56569, 56582, 56603, 56612, 56629,
    56645, 56665, 28045, 56674, 53275, 12104, 56702, 56708, 56722, 56739, 56763, 56780, 56787,
    56814, 56828, 2012, 56838, 56855, 28946, 56872, 56891, 56897, 56914, 56931, 56955, 56975,
    56987, 57000, 57009, 57037, 57041, 57069, 57073, 57093, 57118, 57124, 57147, 57154, 57169,
    57192, 57207, 57224, 57244, 57257, 57264, 57281, 57297, 57312, 4459, 57340, 57352, 57369,
    57377, 57404, 57408, 57433, 57455, 57460, 57473, 37732, 57489, 57509, 57531, 32580, 57550,
    57562, 57583, 57590, 57609, 57622, 57633, 53293, 57663, 57667, 57682, 57696, 57713, 57743,
    57746, 57773, 57779, 57796, 57821, 57835, 57852, 57866, 57881, 57900, 57909, 57927, 57945,
    57965, 57982, 57989, 58003, 58027, 58047, 58049, 58064, 39388, 58089, 58096, 58126, 58137,
    58159, 58165, 58182, 58206, 58208, 58226, 58242, 58265, 58287, 58290, 58313, 58321, 3722,
    58345, 58367, 58376, 58398, 58401, 58421, 58444, 58463, 58464, 58491, 58499, 58517, 58535,
    58549, 3964, 58564, 58586, 58593, 58610, 58624, 58651, 58663, 58672, 49019, 28869, 58701,
    58705, 58723, 58747, 58757, 58779, 58790, 58800, 58821, 58833, 2893, 58853, 58870, 58882,
    58909, 58916, 58939, 58954, 58965, 58983, 59000, 59008, 59039, 59050, 59069, 59087, 59090,
    59118, 59127, 59147, 59163, 59176, 59187, 59201, 59220, 59234, 59261, 59266, 59289, 59296,
    59317, 59339, 59357, 59368, 59381, 59395, 59421, 59428, 59448, 59463, 59478, 59502, 59517,
    59520, 59537, 59556, 59576, 59599, 59608, 59631, 59645, 59654, 59673, 44983, 59685, 59697,
    59723, 59733, 59747, 59763, 59787, 6456, 59793, 59815, 59824, 59852, 59863, 59884, 59896,
    53645, 59908, 59920, 59936, 59955, 59980, 59999, 60001, 60023, 7412, 60041, 60060, 60064,
    60080, 60101, 60120, 60128, 60153, 60165, 60178, 60202, 60214, 60229, 60240, 60269, 60284,
    60288, 60319, 60330, 60339, 60355, 18535, 60371, 60398, 60406, 60418, 60444, 60456, 60473,
    60480, 60510, 60516, 60528, 60547, 60572, 60590, 60605, 60620, 60629, 60647, 60670, 60685,
    60698, 60706, 60726, 60750, 60753, 60768, 60799, 7880, 60806, 60827, 60841, 60852, 60868,
    60882, 60898, 60923, 60934, 60949, 60963, 60976, 61007, 61016, 61035, 61046, 61064, 61087,
    61095, 61105, 61125, 61146, 61164, 61181, 19035, 61196, 61203, 61216, 61238, 61256, 61264,
    61284, 61303, 61327, 61333, 61352, 61371, 61381]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [61404, 61415, 61432, 52320, 61442, 61457, 61472, 61497, 61510, 61535, 61536, 61558, 61581,
    61593, 61602, 26975, 61624, 61647, 8850, 61653, 61666, 61694, 61708, 61717, 61739, 61759,
    61761, 61787, 26979, 61793, 61819, 61831, 61847, 61856, 33248, 61887, 61894, 61913, 61927,
    61940, 61953, 61982, 61988, 62007, 62026, 62040, 62058, 62074, 62086, 62105, 62119, 62142,
    20346, 62153, 62160, 62178, 62197, 62214, 62237, 62249, 62267, 62275, 62302, 62305, 20475,
    62323, 62348, 62362, 62373, 62388, 62411, 62419, 62446, 62456, 62467, 62485, 62499, 62516,
    62529, 62558, 62565, 62582, 62593, 62609, 62626, 50105, 62645, 62664, 47537, 62685, 62691,
    62712, 62729, 62747, 62763, 62779, 62792, 62812, 62820, 62837, 62857, 62879, 62884, 62910,
    62926, 62939, 62955, 22146, 62964, 62991, 63006, 63019, 63030, 63050, 63063, 63077]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9063]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9063]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9063]
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [9063]
private theorem eq5 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [50678, 63102, 54791, 34152, 63109, 63131, 54857, 63145, 63156, 50727, 63168, 63190, 34218,
    63201, 209, 63229, 22684, 50809, 63241, 63259, 40327, 63279, 63295, 63296, 34790, 63324,
    63328, 63349, 63362, 63388, 63392, 63421, 63433, 63447, 63467, 63481, 63493, 63515, 63530,
    63539, 63556, 22753, 9825, 63571, 63592, 63615, 9859, 9880, 9745, 63625, 63634, 9928, 9941,
    63651, 63668, 63686, 63705, 63712, 55277, 63734, 63748, 27800, 63771, 63785, 63797, 63811,
    63832, 63852, 63868, 63886, 63893, 56218, 56146, 63913, 63929, 55998, 63936, 63952, 63968,
    63989, 64009, 64031, 64043, 10583, 28783, 64050, 64071, 64088, 64101, 64114, 64143, 64158,
    64162, 64184, 64205, 64214, 64234, 64251, 64261, 64274, 55826, 923, 64292, 64304, 64321,
    64336, 10305, 64363, 64375, 34519, 27988, 64386, 64410, 64416, 64439, 31653, 64461, 64476,
    64495, 64509, 64514, 64532, 64551, 64566, 64578, 64595, 64613, 55389, 64626, 64646, 64661,
    64687, 64696, 40430, 64708, 64724, 64745, 64765, 64776, 64796, 64808, 64829, 64842, 64856,
    34339, 64875, 41505, 64884, 64901, 64925, 56702, 64940, 64958, 64974, 64980, 65006, 65020,
    65026, 65053, 65063, 65086, 65100, 65116, 65127, 65143, 65160, 65176, 65189, 65205, 65231,
    65245, 65261, 65268, 65293, 53293, 65308, 65325, 38789, 12257, 65341, 65358, 65361, 65389,
    65401, 65415, 65438, 65452, 56416, 56452, 65461, 65479, 65496, 65510, 65524, 65536, 65556,
    65575, 57927, 65599, 65600, 65616, 65643, 65650, 65667, 65689, 65699, 65727, 65730, 65750,
    65760, 57649, 65777, 65800, 65813, 65830, 65853, 65869, 65886, 65903, 2594, 65908, 65933,
    11729, 65941, 65958, 65968, 65989, 66010, 66031, 66037, 34987, 66055, 66069, 66095, 37402,
    66102, 66121, 66131, 66159, 66164, 66188, 66204, 66209, 66234, 66245, 66269, 66286, 66293,
    66304, 66322, 66338, 66362, 66374, 66384, 66401, 66431, 66438, 25980, 66452, 66479, 66482,
    66499, 66523, 66531, 66544, 42165, 66567, 66589, 66601, 66621, 66635, 66645, 66669, 57257,
    66680, 66699, 66715, 66722, 66750, 66757, 66779, 66798, 66813, 66823, 66833, 66858, 66874,
    66891, 57408, 66896, 54465, 66915, 66929, 66955, 30489, 66962, 66981, 66998, 67010, 67037,
    67043, 67062, 67083, 67103, 67113, 67133, 67144, 51591, 67159, 67173, 67184, 67215, 67225,
    67242, 28650, 67254, 67273, 67289, 67307, 67322, 67332, 67354, 67366, 67377, 58590, 67403,
    67417, 67435, 67441, 67456, 67480, 57579, 67492, 67509, 67529, 67541, 67566, 67582, 67590,
    67615, 67625, 67646, 67649, 67675, 67687, 67697, 67715, 37721, 67736, 67754, 67761, 34584,
    67779, 67804, 2893, 67809, 32397, 67839, 58892, 58421, 67843, 67867, 67876, 67892, 67904,
    67920, 67940, 67957, 67973, 67988, 68000, 68016, 42637, 68039, 68062, 68066, 68090, 68098,
    68115, 68141, 68155, 68165, 68184, 68196, 68210, 68238, 68243, 68258, 29264, 68274, 68293,
    68308, 68325, 68341, 68359, 68368, 68395, 68407, 68418, 68441, 68449, 68468, 68490, 68498,
    68514, 68541, 68545, 68565, 68588, 68597, 68619, 68629, 68651, 68662, 68672, 68689, 68707,
    68720, 68751, 68759, 68776, 68794, 68811, 68831, 68844, 68849, 68868, 68882, 68910, 68921,
    68937, 68954, 68966, 68990, 69003, 69019, 69032, 69045, 69057, 69074, 69100, 69107, 69120,
    69139, 69154, 69175, 69197, 69208, 69224, 69237]
private theorem eq6c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-2, -1, -1) (0, 1, 1)
  c6c0 = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [69260, 69266, 69290, 69311, 69323, 69328, 69348, 69373, 69381, 69403, 69409, 69424, 69455,
    69471, 69480, 69489, 69510, 69531, 69543, 69553, 69581, 69584, 69600, 69623, 69647, 69658,
    69672, 69680, 69698, 69722, 69733, 69752, 69769, 69785, 69806, 69809, 69831, 69854, 69866,
    69876, 69893, 69916, 69935, 69936, 69955, 69974, 69986, 70012, 54691, 70027, 70033, 70049,
    70064, 70095, 70107, 5280, 70124, 70134, 70150, 70173, 70179, 70206, 70209, 70228, 70245,
    70265, 70282, 5633, 70297, 70309, 70321, 70345, 70352, 70378, 70394, 70407, 70424, 70437,
    70455, 70468, 70481, 70497, 70512, 70531, 70544, 70566, 70583, 70592, 70610, 70634, 70648,
    70661, 70680, 70691, 70719, 70724, 70741, 70765, 70769, 70784, 5988, 70801, 70831, 70835,
    70857, 70877, 70895, 70899, 70914, 70937, 70953, 70968, 70984, 70997, 71014, 71027, 71046,
    71064, 71085, 71089, 71114, 59448, 71128, 17468, 71137, 71152, 71168, 71199, 71210, 71216,
    71246, 44870, 71254, 6253, 71276, 71292, 59576, 59585, 71298, 71326, 71333, 71347, 71361,
    71377, 71400, 71414, 71434, 71447, 71466, 59763, 71487, 71495, 59793, 71512, 71523, 71545,
    71561, 71568, 71599, 71600, 71619, 71645, 71656, 71671, 71690, 7025, 71708, 71724, 71737,
    71750, 71768, 71777, 71793, 71811, 71837, 71841, 71869, 71882, 71893, 71913, 71932, 71938,
    71962, 71977, 71993, 72004, 72024, 72036, 72054, 72067, 72084, 72103, 72112, 72133, 72156,
    72168, 72178, 72206, 72215, 72237, 72252, 72260, 72272, 72295, 72307, 72326, 72339, 72355,
    72376, 72389, 72411, 72419, 72442, 72454, 60066, 72474, 72488, 72509, 72526, 72542, 72559,
    72561, 72584, 72596, 72621, 72632, 60406, 72652, 72666, 72686, 72690, 72714, 72729, 72749,
    72752, 72769, 72793, 72804, 60629, 60647, 72816, 60750, 72841, 72848, 72864, 72892, 72896,
    72925, 39903, 72939, 72954, 61035, 72966, 72980, 72994, 61044, 73016, 73030, 73046, 73070,
    73087, 73099, 73105, 73134, 73143, 73155, 73170, 73186, 73214, 73222, 73244, 73262, 73268,
    19638, 35457, 73295, 73310, 73322, 73329, 73355, 73370, 73377, 73393, 73416, 73433, 73448,
    73467, 73485, 73500, 73505, 73529, 61536, 73545, 73555, 61624, 73568, 73597, 73615, 73628,
    73645, 73662, 73672, 73685, 73700, 73723, 73740, 73751, 61940, 73766, 73790, 73804, 73808,
    73833, 73841, 73867, 73881, 73888, 73910, 73921, 73948, 62237, 73963, 73981, 73995, 74000,
    74030, 74034, 74056, 74072, 74091, 74111, 74119, 74141, 74156, 40646, 74164, 74186, 74204,
    74219, 62419, 74231, 74242, 74263, 74276, 74292, 74312, 74325, 74340, 35223, 74363, 74380,
    74397, 74403, 74431, 74433, 74450, 74479, 74485, 74503, 74527, 74543, 74555, 74571, 74590,
    74595, 74613, 74630, 74650, 74662, 74674, 74691, 74718, 74729, 74736, 74767, 74780, 74798,
    74809, 74829, 74843, 74856, 74866, 74891, 74897, 74922, 74936, 74954, 74961, 74990, 75005,
    75022, 75026, 75049, 75066, 75077, 75100, 75112, 75129, 75148, 75157, 75181, 75190, 75204,
    75229, 75241, 75252, 75266, 75285, 75306, 75316, 75339, 75346, 75373]
private theorem eq6c450 : m6c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [75377, 75393, 75410, 75436, 40772, 75447, 54812, 78, 75462, 75478, 75503, 27919, 75511, 75522,
    75551, 75561, 54562, 75575, 75589, 22545, 75602, 75623, 75633, 75659, 75666, 75695, 75704,
    9302, 75723, 52954, 75740, 75750, 475, 75771, 75791, 75792, 75817, 75831, 75850, 75857, 75886,
    75889, 75904, 75929, 75950, 75960, 75974, 75987, 76014, 76025, 76035, 76058, 76071, 76095,
    55137, 76101, 76125, 76128, 76158, 76160, 76188, 76206, 573, 76210, 76239, 56014, 76251,
    76269, 76281, 76301, 76317, 56111, 76329, 76337, 76365, 76382, 55874, 76386, 76404, 37972,
    76422, 76434, 76450, 76466, 76481, 76496, 76512, 76528, 76548, 56130, 55799, 31447, 76562,
    76586, 56115, 76604, 76611, 76635, 76655, 76657, 76676, 76702, 76704, 56931, 76720, 76739,
    76763, 76776, 55714, 51127, 76798, 76813, 56674, 76818, 76833, 52963, 76848, 76869, 76880,
    76899, 76925, 76940, 76947, 76963, 56472, 56489, 56987, 76991, 77006, 77019, 77024, 35394,
    77055, 77063, 77086, 77099, 77117, 77130, 77148, 77167, 57633, 77181, 28045, 77188, 77203,
    77231, 77240, 77251, 77277, 77282, 77310, 77314, 77329, 77358, 77363, 77378, 77402, 77419,
    77435, 77453, 77467, 32281, 77474, 57989, 77503, 77516, 57281, 77521, 77537, 77556, 77570,
    77588, 35419, 77607, 77620, 77635, 77652, 77673, 77693, 77706, 77721, 77732, 77753, 77769,
    77783, 77804, 77814, 77831, 77848, 77861, 77882, 77890, 77905, 77931, 77946, 77958, 77976,
    77990, 51753, 78015, 78030, 78036, 78057, 78072, 78086, 78099, 78126, 28946, 78135, 78150,
    39245, 78163, 78179, 78192, 78213, 78231, 78255, 78271, 78275, 78291, 78305, 78331, 78346,
    58790, 78353, 78371, 78387, 78411, 78431, 78432, 78460, 78466, 78487, 78503, 78526, 78534,
    78546, 78565, 78580, 78602, 78615, 78633, 78640, 78668, 78675, 78694, 78718, 78732, 78739,
    78766, 78771, 78794, 78803, 57622, 12972, 78821, 78838, 78849, 78864, 78880, 78908, 78920,
    78929, 78953, 78968, 78976, 79003, 79014, 79032, 79048, 79069, 79073, 79088, 79114, 79124,
    79145, 59187, 79162, 79172, 79192, 79209, 79229, 79234, 79253, 79275, 59403, 79284, 79305,
    79325, 79341, 79346, 79367, 7449, 79380, 79400, 7689, 79411, 79433, 79455, 79460, 60178,
    79475, 79499, 79505, 60398, 79530, 60475, 79539, 79560, 79574, 79589, 79615, 79619, 79640,
    79655, 79678, 79689, 79703, 79722, 79737, 79755, 79760, 79782, 79802, 79815, 79824, 79850,
    79871, 54738, 61787, 79885, 79892, 79908, 79930, 79950, 62178, 79952, 79981, 79987, 80005,
    80028, 80046, 80061, 80071, 80088, 80107, 62884, 80118, 80135, 80153, 80160, 80179]
private theorem eq7 : m6 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [9063]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [27454, 27432, 80205, 37268, 34166, 80216, 34201, 80235, 33570, 31045, 27594, 80250, 27619,
    80259, 80278, 34834, 31029, 54885, 30010, 35489, 80289, 80313, 80324, 28018, 80340, 80352,
    9986, 80370, 80396, 80402, 80421, 80433, 22425, 31011, 52559, 52540, 80457, 55666, 10747,
    80476, 27763, 2139, 80495, 80503, 80524, 80531, 80547, 31280, 51108, 80575, 80577, 80595,
    80621, 80624, 80649, 80667, 80672, 80699, 80714, 80730, 37860, 80747, 80763, 80779, 1431,
    80786, 80801, 41144, 80824, 80847, 80857, 80874, 80881, 80908, 80924, 80932, 80949, 80963,
    13776, 80981, 80996, 81016, 57591, 32156, 51697, 81031, 81055, 81060, 10297, 81074, 81091,
    81119, 81131, 81150, 81166, 41566, 81183, 81188, 2344, 81200, 81219, 81238, 81249, 81273,
    4383, 81294, 81302, 81318, 81333, 81350, 39349, 81369, 81382, 81399, 81419, 81427, 81448,
    81460, 81480, 81500, 14886, 81505, 81529, 81548, 81567, 81572, 81588, 81605, 81623, 81644,
    81654, 81667, 81681, 81703, 81721, 81736, 81752, 81768, 81780, 81793, 81823, 81838, 81852,
    81856, 81875, 81893, 81917, 81927, 81943, 81966, 81974, 81985, 62779, 82003]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [54781, 82021, 27454, 82046, 80205, 34166, 37268, 34184, 22425, 82057, 82075, 80278, 82092,
    82099, 54885, 80259, 55034, 54995, 55076, 30010, 31009, 52559, 52540, 82114, 82137, 54942,
    82155, 9986, 80370, 82169, 82178, 27683, 55261, 55666, 82201, 80421, 82214, 80352, 80402,
    31280, 82227, 82248, 41144, 82262, 80626, 82275, 80476, 82302, 32156, 80547, 82312, 82330,
    80747, 82337, 81055, 82364, 82372, 10297, 82394, 80874, 80667, 81188, 82412, 82422, 82443,
    4383, 80730, 57369, 82463, 82479, 82490, 80763, 51697, 82509, 82516, 82539, 82554, 80649,
    81150, 82566, 81183, 82580, 82602, 81219, 56814, 81238, 82619, 56891, 80699, 80924, 82638,
    81333, 80949, 39355, 13142, 81382, 39388, 81399, 57312, 81419, 82649, 81448, 81480, 82670,
    13776, 82679, 81505, 81548, 81572, 81588, 81605, 82701, 57591, 82713, 82724, 58649, 82748,
    82762, 82774, 82792, 82803, 82817, 82847, 82858, 82878, 81823, 82887, 59517, 82905, 82925,
    82937, 82953, 81856, 60319, 82975, 82982, 60510, 83006, 83009, 83031, 61125, 81893, 83054,
    61819, 83070, 47832]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -1, -3) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9063]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -3, -1) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27454, 35267, 75393, 80195, 27432, 82030, 40772, 75445, 34166, 78, 37268, 54812, 34176, 27594,
    75480, 75462, 80216, 75503, 75511, 83083, 80235, 75551, 31029, 75850, 33570, 54885, 83103,
    83112, 83129, 80340, 27922, 196, 80324, 54942, 75659, 27556, 30010, 83137, 31011, 76095,
    38383, 38339, 83159, 82155, 307, 76251, 75633, 50825, 80396, 80313, 27763, 75857, 83175,
    83191, 80289, 80547, 80250, 83212, 83224, 83232, 80421, 75771, 80352, 83254, 82114, 83269,
    55584, 80457, 76101, 83286, 80370, 83296, 28129, 76239, 56173, 83315, 52559, 82312, 76615,
    41144, 28018, 83338, 83348, 80503, 80433, 75791, 27619, 81055, 76434, 76833, 83360, 83381,
    76481, 83398, 76071, 38317, 83411, 80763, 76210, 23613, 76386, 83436, 83449, 83458, 83478,
    10747, 38453, 83490, 83509, 80699, 83524, 80402, 51108, 81031, 76813, 76035, 56014, 81060,
    83550, 83561, 10675, 83579, 83584, 82509, 76188, 83608, 83618, 77231, 83633, 80824, 80649,
    80847, 80908, 81219, 83649, 83666, 80672, 83695, 83703, 76743, 83724, 81016, 77188, 83734,
    80779, 51127, 56674, 80801, 76818, 76301, 83746, 80621, 76869, 81119, 80881, 83769, 78086,
    81200, 83779, 83798, 76947, 4383, 83819, 83828, 83846, 80963, 77019, 32306, 83859, 78305,
    81427, 83885, 83897, 83919, 57462, 83923, 83947, 58535, 83960, 81460, 36427, 83983, 80981,
    78640, 81529, 80996, 81572, 83985, 84001, 84026, 77086, 77861, 28701, 84047, 77905, 32156,
    84059, 84066, 84092, 81074, 51753, 78001, 81150, 84105, 84126, 84142, 57773, 78179, 84152,
    81350, 84166, 57983, 80949, 39349, 81369, 80714, 58047, 77516, 81399, 84189, 81419, 14446,
    84207, 84215, 81448, 84232, 84251, 84267, 84280, 57509, 78431, 24671, 78487, 84298, 78526,
    32051, 81480, 81500, 84313, 84325, 36477, 77673, 84342, 77706, 84358, 84368, 77732, 81548,
    3106, 84392, 81605, 84400, 77831, 57591, 81623, 78803, 77148, 84426, 78968, 84446, 84449,
    84472, 84488, 84509, 84518, 84541, 84548, 81667, 81703, 81723, 84569, 82803, 84585, 84599,
    79088, 79114, 84621, 84635, 84651, 79124, 81780, 84669, 84677, 84698, 84713, 84722, 84744,
    84753, 84771, 84799, 84814, 81838, 84818, 84834, 84858, 84877, 84893, 84905, 84926, 84930,
    81852, 79455, 81858, 7754, 79499, 81875, 79640, 84952, 84972, 84980, 81943, 84994, 81966,
    85023, 85028, 85052, 79885, 53825, 85068, 62302, 85087, 85089, 85110, 85125, 85143, 85154,
    85176, 85193, 80005, 85212, 85219, 85244, 85260, 82003, 80133, 80160, 85268, 85285]
private theorem eq12 : m6 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-4, -3, -3) (0, 1, 1) c12
  = m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [82046, 75436, 85299, 80278, 35489, 85324, 75561, 52730, 75666, 27576, 35352, 75987, 52540,
    85333, 85350, 85362, 76202, 75889, 76422, 76128, 38776, 76512, 76528, 38398, 76365, 40341,
    85381, 10297, 85397, 76702, 85422, 56987, 85438, 77181, 51697, 76404, 85452, 77251, 77277,
    85462, 85482, 77556, 85501, 85504, 78771, 85528, 51078, 76317, 76763, 28045, 76337, 31447,
    85550, 80575, 76160, 85564, 80524, 77203, 85579, 85595, 77358, 85611, 85629, 85646, 85654,
    85676, 85686, 78432, 78460, 78565, 77635, 78615, 85697, 77721, 85724, 77130, 85729, 85749,
    85764, 59187, 81793, 82925, 85790, 85806, 81893, 81917, 79871, 85813]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [38259, 75436, 9113, 85299, 27495, 85324, 35489, 29849, 75561, 80278, 75666, 27528, 9243, 85834,
    85846, 85864, 82337, 38776, 85381, 85878, 38398, 85902, 85906, 76702, 85372, 52530, 40341,
    38442, 85422, 85935, 85950, 11222, 85954, 85462, 85978, 85996, 51078, 86006, 76763, 77181,
    48391, 10758, 86016, 86047, 86060, 86076, 86094, 57168, 86107, 14717, 77607, 77635, 85501,
    81793, 86115, 86136, 86158, 86167, 86181, 86207, 60779, 86213, 86224, 54738, 85813, 86251]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [82046, 27528, 75666, 75561, 85324, 86271, 82337, 85350, 85878, 52540, 37840, 86286, 9427,
    86294, 48391, 75889, 76365, 85389, 86307, 85422, 27667, 86331, 51697, 56033, 85906, 10297,
    81188, 86338, 75740, 85438, 85372, 332, 51078, 80575, 86364, 80667, 77358, 85462, 85486,
    86373, 85501, 85978, 86006, 77181, 31447, 85550, 10758, 86047, 86399, 86076, 56987, 81294,
    86407, 86422, 57168, 85686, 86107, 14717, 12689, 86440, 77607, 77721, 86450, 86473, 39694,
    85724, 82724, 58649, 86494, 85749, 16214, 86501, 59187, 86115, 86521, 86542, 39802, 86548,
    86561, 86582, 82925, 86136, 86592, 60779, 81893, 86609, 86627, 85813, 47459, 86251]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [38259, 30930, 75436, 9113, 85299, 85324, 29849, 35489, 86647, 75666, 27576, 52936, 85846,
    86656, 38776, 85834, 85362, 40341, 86680, 80577, 76702, 75740, 33593, 76202, 75985, 76422,
    85564, 85397, 86697, 57718, 85935, 85629, 76763, 85902, 86717, 85950, 86094, 85954, 24589,
    77556, 58478, 14717, 78565, 24115, 77635, 85501, 85504, 78771, 77804, 77130, 81793, 86725,
    17480, 86136, 86743, 86167, 85790, 86213, 81917, 85813, 86765, 80153]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [27454, 35267, 75393, 82046, 80205, 75436, 40772, 75447, 34166, 78, 37268, 34184, 27919, 75462,
    75480, 75511, 75551, 75561, 27697, 54885, 85350, 22545, 37840, 30010, 80250, 80259, 31009,
    52730, 75771, 27763, 51078, 55076, 80324, 82155, 52540, 83524, 75889, 80547, 82337, 75740,
    86776, 80402, 27619, 76251, 85333, 56097, 80421, 54942, 50825, 76239, 75659, 83224, 76434,
    55666, 75791, 52559, 86796, 83286, 83254, 83212, 86801, 81055, 80352, 86827, 76101, 83411,
    80370, 82114, 76615, 75633, 75960, 48391, 86845, 23613, 83449, 83315, 56014, 86855, 75974,
    76481, 83478, 80503, 80763, 83734, 82227, 83436, 86307, 51697, 55941, 76035, 86875, 76365,
    82364, 76386, 83360, 86895, 86909, 80575, 86916, 80433, 77231, 80624, 80667, 80466, 84059,
    77181, 28045, 51108, 31447, 86931, 86947, 10609, 76848, 77203, 80621, 80824, 80649, 76899,
    82275, 83509, 80699, 78255, 86338, 57591, 82330, 77188, 83381, 86970, 10297, 86043, 76188,
    86988, 82539, 51753, 87006, 87023, 87028, 78086, 83798, 56987, 87049, 87064, 56542, 81333,
    80963, 85646, 77537, 83724, 87073, 86450, 77086, 82724, 32156, 82490, 56674, 87090, 37972,
    84092, 87108, 81074, 87131, 82554, 78001, 87144, 87163, 87173, 81166, 81188, 83769, 81200,
    80908, 81219, 56814, 76947, 77358, 51429, 4383, 80672, 78179, 78206, 87187, 87215, 87222,
    81294, 86407, 87233, 83846, 87259, 81350, 77467, 77006, 77516, 81399, 85462, 81419, 87269,
    77588, 83885, 87287, 87300, 87315, 87335, 86440, 77607, 85978, 77706, 77721, 87358, 77728,
    86473, 83985, 85724, 77861, 28701, 77905, 87373, 76301, 87385, 81150, 82566, 84126, 82580,
    83649, 83666, 87392, 77363, 80924, 87423, 87425, 87451, 87456, 39355, 81382, 31946, 87472,
    81448, 87495, 87505, 87534, 38047, 87540, 84251, 85686, 87562, 84267, 48596, 78387, 78429,
    78432, 78526, 87582, 81460, 87584, 87615, 87622, 81480, 82670, 87645, 32476, 14886, 78640,
    87656, 81505, 77673, 80996, 81548, 87677, 81588, 81605, 58649, 81644, 87691, 81654, 87703,
    87717, 87737, 87757, 78968, 82774, 87767, 87791, 87794, 87812, 87824, 85749, 87850, 87864,
    87877, 87901, 82792, 81667, 81703, 82803, 87916, 79088, 79114, 81752, 81768, 81780, 82858,
    87929, 59187, 84669, 86115, 84713, 87948, 87954, 59884, 87981, 87992, 81838, 82925, 82937,
    86592, 88005, 79400, 7754, 60178, 79499, 88017, 79574, 85806, 88045, 79640, 60779, 81893,
    81927, 88049, 84980, 81966, 85023, 79720, 88064, 85052, 88083, 88098, 88113, 83070, 88131,
    81985, 85089, 88149, 88175, 88186, 88204, 88211, 85110, 85143, 85154, 85176, 88229, 47832,
    88253, 88256, 88277, 88290, 62779, 88314, 82003, 80133, 88327, 80160, 88339, 85285]
private theorem eq17 : m6 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-4, -1, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [88355, 75377, 88373, 75410, 75503, 54812, 82092, 82075, 55034, 54562, 75850, 80278, 75623,
    75857, 75929, 50256, 75602, 88385, 88400, 75817, 88431, 52963, 76158, 82137, 27477, 27683,
    82169, 76466, 88437, 49462, 82099, 37325, 76317, 76337, 82372, 82057, 56128, 88456, 76512,
    76528, 77251, 82602, 78353, 78615, 75723, 573, 76548, 76422, 76128, 82262, 76869, 82394,
    78030, 82412, 88473, 58701, 77019, 57281, 88484, 77556, 57312, 88497, 82649, 88526, 88539,
    88550, 78483, 88570, 12768, 77652, 78694, 82479, 88587, 88603, 88619, 88636, 82905, 88644,
    79981, 80071]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [88355, 82030, 88373, 80216, 75503, 82075, 83112, 80340, 75602, 37828, 33570, 75850, 54812,
    9427, 27594, 86271, 27922, 75857, 80289, 86006, 88385, 27477, 83232, 88656, 88673, 27528,
    85878, 38339, 83191, 83159, 80396, 83579, 88456, 27556, 83129, 37325, 81031, 41187, 56033,
    88694, 56183, 83561, 76512, 85579, 88473, 58701, 88706, 85501, 88734, 76095, 27667, 80313,
    83338, 56173, 83550, 76818, 83398, 83746, 83618, 86364, 76869, 80847, 83490, 82412, 77019,
    2850, 88736, 88764, 84280, 14760, 78487, 12768, 88768, 80981, 84342, 81016, 84392, 84001,
    88791, 84698, 86521, 84722, 86136, 88813, 84926, 47560, 88827, 88837, 85268]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [88355, 75377, 88373, 80216, 75410, 37828, 82092, 9427, 86271, 82075, 55034, 37557, 54562,
    34753, 28341, 80289, 49462, 83129, 88656, 75602, 27922, 88848, 27477, 88431, 83191, 88385,
    88694, 82169, 82099, 76317, 50256, 88456, 82137, 27667, 37325, 82057, 88874, 56128, 86364,
    88881, 88908, 88484, 78615, 52954, 75723, 76548, 82312, 41187, 88913, 56033, 88942, 76128,
    56183, 23413, 88946, 88962, 88991, 83490, 88473, 88998, 89018, 57312, 36318, 88526, 88539,
    12768, 86373, 77652, 89035, 89054, 89066, 89073, 84392, 82479, 88619, 88636, 82905, 86251,
    88837]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [75377, 80216, 75410, 80235, 33570, 75503, 54812, 75666, 27594, 80340, 75850, 28341, 75602,
    75857, 76071, 27556, 83129, 75623, 80289, 76206, 27667, 55137, 80396, 38776, 76763, 80313,
    76422, 76128, 76158, 89093, 52963, 76466, 76160, 76528, 89115, 75987, 28018, 76317, 81031,
    76337, 83338, 83550, 80801, 76833, 76404, 83561, 89124, 89144, 76512, 76869, 77251, 80881,
    56489, 80949, 77019, 77556, 77652, 81016, 76095, 75723, 82312, 76813, 81060, 76818, 82509,
    38453, 80847, 78030, 77314, 83490, 76586, 81369, 57281, 82649, 14446, 78305, 58371, 2850,
    78487, 78565, 81500, 77635, 78615, 80981, 84342, 89153, 84392, 78771, 84001, 77099, 77130,
    77148, 88603, 81681, 84677, 59787, 89173, 79871, 79885, 89186, 80107, 85219]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [2, 27454, 75395, 27432, 75436, 75447, 34166, 75503, 27594, 54812, 85299, 75522, 80235, 75551,
    31029, 80340, 54839, 75591, 34201, 54881, 83129, 75806, 31045, 83112, 52936, 75666, 89202,
    80250, 34834, 35352, 75857, 83524, 89216, 75850, 85834, 27763, 80278, 31420, 33570, 75740,
    75985, 89232, 80352, 27576, 31090, 27619, 89262, 31086, 76095, 76202, 52551, 80289, 80313,
    83315, 89268, 80457, 33649, 76239, 83449, 86855, 89295, 86680, 75904, 85528, 76101, 80402,
    76035, 56173, 83381, 76071, 38776, 81031, 76158, 34331, 83478, 31460, 75889, 76434, 89298,
    76466, 76481, 86656, 76188, 80503, 38317, 55584, 80396, 31280, 89326, 76604, 80779, 89341,
    55693, 89354, 89375, 40341, 82509, 80577, 89378, 76763, 80495, 80763, 38916, 89393, 76210,
    80786, 83338, 89408, 89437, 83579, 77203, 85579, 89444, 89462, 76869, 89484, 89494, 77990,
    76702, 89516, 80699, 77181, 89521, 89537, 76337, 89560, 89577, 76128, 76249, 85550, 782,
    81074, 83633, 89591, 89604, 89617, 77251, 89637, 81119, 89653, 78001, 80857, 80881, 57718,
    76586, 76947, 11637, 83819, 83703, 80963, 89667, 89686, 81427, 81016, 77061, 57647, 38581,
    83734, 51127, 76813, 55647, 81055, 76259, 81060, 80801, 76833, 89710, 89715, 81091, 89731,
    85595, 81150, 84105, 89746, 2344, 89775, 81219, 83649, 81238, 4383, 80949, 77503, 77019,
    58126, 89783, 83858, 83897, 89794, 83947, 89821, 82668, 83983, 89833, 78640, 85697, 89850,
    81505, 80996, 89869, 77732, 89878, 89902, 89913, 55799, 83550, 76404, 89926, 89942, 77958,
    89966, 89973, 87385, 78036, 89993, 81183, 90000, 78086, 90019, 25159, 90042, 81273, 77358,
    90059, 90078, 90087, 57821, 84166, 90103, 90124, 39349, 81369, 78271, 90136, 81382, 90151,
    90174, 35394, 24589, 32306, 77556, 42466, 78305, 81448, 90182, 90204, 90220, 90225, 85654,
    90247, 90271, 58478, 90287, 84280, 78460, 78487, 29220, 4070, 90294, 78565, 90316, 81480,
    81500, 77635, 78615, 78633, 90329, 36477, 81529, 90338, 90355, 81567, 35055, 90380, 90388,
    78771, 90415, 77804, 84400, 77831, 90419, 77848, 81623, 77099, 90438, 78803, 77148, 90455,
    90478, 78838, 90485, 90511, 78880, 90512, 90528, 90552, 90565, 90586, 84509, 90602, 90614,
    90638, 84541, 90653, 79032, 90659, 90677, 85764, 81703, 81721, 84569, 90701, 90716, 79073,
    79114, 84651, 81752, 90727, 81780, 81793, 84669, 90749, 17480, 90762, 90771, 90791, 17605,
    81838, 79341, 86167, 84905, 85790, 81858, 79499, 35115, 90801, 81875, 86213, 81917, 81943,
    54499, 90824, 90842, 90859, 79871, 90864, 90895, 79885]
private theorem eq22 : m6 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-4, -3, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat := [9063]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [30930, 80195, 90907, 35267, 90917, 78, 75511, 75462, 90935, 27922, 86647, 83103, 196, 85324,
    90949, 83232, 38339, 82155, 80324, 83224, 83191, 9378, 83167, 83296, 77188, 33700, 77231,
    80621, 90963, 90977, 90999, 83509, 80672, 83695, 77086, 91016, 76615, 56674, 11071, 83436,
    83348, 80649, 80847, 91032, 80908, 83490, 83923, 77861, 85438, 75791, 33593, 38383, 85362,
    28018, 51108, 91051, 80421, 23613, 76386, 91057, 10675, 91072, 86717, 38453, 81200, 83779,
    83666, 85935, 85950, 76743, 91094, 57462, 91117, 91129, 84298, 80981, 85501, 91141, 84001,
    77814, 91155, 91168, 84449, 16099, 91184, 91209, 91217, 81667, 91246, 91254, 91278, 91284,
    79124, 84713, 84818, 91308, 82982, 91316, 85028, 91332]
private theorem eq24 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [9063]
private theorem eq25 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [9063]
private theorem eq26 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [54781, 80205, 22334, 75462, 34176, 75478, 75511, 91350, 91361, 91378, 75602, 91404, 27919,
    91418, 75561, 22684, 54885, 63168, 91436, 91453, 82099, 91469, 91477, 80278, 91490, 54953,
    52954, 75771, 54942, 54562, 82092, 82057, 55034, 75904, 75723, 63362, 80259, 63324, 86774,
    55076, 91506, 63868, 80370, 91530, 83286, 22753, 91544, 55261, 76101, 91566, 91583, 55195,
    91598, 91615, 91630, 91633, 55722, 75886, 76548, 91650, 56097, 56128, 91672, 91694, 28462,
    76058, 82137, 82364, 91703, 76562, 91721, 75974, 82169, 64071, 55534, 10609, 55547, 63769,
    37600, 75889, 87090, 91734, 82372, 83588, 91750, 86970, 55385, 82262, 77159, 82312, 91773,
    76035, 91783, 31447, 64551, 83349, 55413, 91799, 64566, 64441, 76301, 91810, 91824, 28045,
    56014, 91840, 56064, 91856, 91874, 82178, 51697, 91892, 91904, 53033, 55666, 63811, 55941,
    63913, 87373, 55789, 76611, 91929, 76239, 91939, 77310, 82275, 91958, 91973, 65401, 82422,
    76940, 56872, 91997, 56603, 92010, 65556, 87451, 80626, 92023, 92046, 92057, 82539, 92077,
    92090, 64890, 92099, 82602, 92123, 92131, 92150, 80476, 65413, 65886, 77358, 28973, 66565,
    51429, 92174, 92181, 56914, 65958, 92198, 78163, 92211, 78179, 92225, 87187, 57037, 77419,
    78213, 87233, 11361, 92246, 92261, 92287, 67649, 92291, 92319, 77537, 92327, 89018, 92346,
    92356, 92371, 67715, 92389, 57354, 92409, 66131, 57369, 88539, 77620, 92424, 78615, 92439,
    92457, 92464, 92490, 92496, 64776, 92526, 92538, 82516, 92556, 92567, 92590, 92602, 43096,
    92617, 92637, 66479, 43115, 92651, 66482, 92670, 77282, 87144, 92676, 87173, 76899, 80667,
    12997, 92694, 92716, 83787, 66531, 92730, 92742, 92762, 82412, 56814, 82443, 92777, 83688,
    56891, 92789, 92812, 92826, 86430, 65599, 92843, 92863, 92875, 77467, 92880, 92902, 92923,
    57224, 92932, 92957, 92971, 92990, 93003, 93022, 93024, 93051, 93071, 66757, 57312, 87472,
    93074, 93097, 93113, 93123, 93144, 88526, 93163, 14667, 93168, 77588, 93185, 87073, 90220,
    39512, 54125, 93213, 57455, 93224, 68651, 93232, 93259, 78640, 93278, 93285, 77693, 93300,
    93321, 93338, 68295, 93358, 93364, 66372, 93390, 93393, 66386, 93408, 93424, 82479, 93450,
    93461, 82302, 93476, 80824, 93495, 93515, 93521, 93538, 93555, 93580, 93586, 82394, 65699,
    93606, 93630, 88881, 78126, 93632, 56472, 42290, 42363, 57945, 93654, 93664, 77006, 93687,
    93706, 82649, 93721, 83858, 93734, 93745, 93769, 93787, 93794, 87534, 93813, 93837, 83919,
    93845, 88736, 85676, 48756, 93868, 67859, 85686, 67876, 93879, 93901, 87562, 58491, 93910,
    68000, 93927, 93951, 93953, 93972, 58549, 87315, 82670, 77652, 93999, 94011, 94029, 77673,
    77706, 94044, 86473, 94054, 94078, 94093, 94104, 94114, 66431, 94136, 58649, 67541, 84126,
    56763, 65389, 94155, 94161, 94183, 80730, 87540, 94195, 68599, 67940, 83936, 58918, 66915,
    66929, 94222, 87335, 59050, 77721, 94232, 58601, 68937, 94254, 94256, 94277, 94300, 78821,
    78838, 94319, 94321, 69100, 94344, 69173, 87691, 94363, 94377, 94386, 69266, 94414, 94417,
    94441, 94453, 35065, 94469, 37758, 5015, 94485, 94504, 69480, 94515, 94537, 30590, 79014,
    94550, 70394, 94565, 94582, 94598, 94615, 94630, 94650, 94669, 94680, 94702, 94714, 94723,
    70481, 94737, 70497, 82847, 70610, 94762, 70634, 94770]
private theorem eq27c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-2, 1, -1) (0, 1, 1)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [94790, 94815, 94817, 94833, 94860, 70691, 94869, 94893, 94907, 82858, 59155, 94927, 94929,
    94951, 94967, 94979, 94992, 95023, 95035, 95045, 95061, 95086, 95100, 95109, 79275, 59368,
    95120, 95145, 95152, 95177, 95190, 95203, 95223, 95234, 59517, 95257, 95268, 95288, 71326,
    95310, 95319, 95335, 95358, 95362, 95391, 95392, 71434, 95417, 95435, 95452, 87948, 95460,
    95486, 95495, 95504, 95535, 95549, 95565, 95577, 72024, 95590, 82905, 87992, 95604, 95623,
    79325, 95634, 95648, 95665, 95688, 95710, 86592, 95715, 95733, 95756, 95761, 95790, 95797,
    79367, 95808, 95838, 60041, 95855, 95870, 95887, 95895, 95913, 95931, 95947, 95958, 95970,
    60178, 72542, 95986, 96003, 79505, 72596, 96025, 96038, 96053, 96066, 96087, 96099, 96113,
    82982, 96129, 96149, 60475, 96166, 96186, 96198, 96218, 83006, 96225, 96242, 96259, 60620,
    96277, 79585, 96301, 83009, 96315, 96326, 96338, 96353, 96369, 96384, 96405, 96423, 60882,
    96441, 96450, 96472, 96480, 96500, 61125, 96515, 96534, 96557, 96564, 96579, 19148, 96595,
    61196, 61238, 96615, 61301, 96630, 96642, 8289, 96657, 96683, 96690, 96709, 96731, 96751,
    61440, 96756, 96782, 96784, 96814, 96820, 96835, 96860, 96865, 96881, 96897, 96927, 96929,
    96947, 96969, 96982, 96992, 97021, 97029, 97053, 97068, 97072, 97103, 97116, 79850, 97129,
    97142, 97152, 97168, 26975, 97189, 97201, 97229, 61676, 97233, 73597, 97263, 73601, 97277,
    97281, 97308, 97315, 73660, 97334, 54322, 97345, 97361, 97377, 97404, 97418, 97431, 97450,
    97467, 97480, 97492, 73881, 73888, 97513, 62160, 97525, 97546, 86628, 97552, 74030, 79981,
    97569, 97584, 97602, 62373, 97626, 97643, 97650, 97678, 62467, 97683, 97702, 97720, 97739,
    97750, 97772, 97783, 97798, 97819, 97837, 97851, 88175, 97860, 97885, 97897, 97908, 62747,
    97930, 97940, 88231, 97964, 97975, 97987, 74990, 98008, 98023, 98045, 98051, 98074, 75066,
    98092, 98107, 98119, 98143, 98145, 98160, 98176, 98204, 98211, 98224, 98249, 98257, 98280,
    98288, 88339, 62955, 98313, 98325, 98338, 98366, 63050, 98371, 63063]
private theorem eq27c450 : m27c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-2, 1, -1) (0, 1,
  1) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-2, 1, -1) (0, 1, 1)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat := [9063]
private theorem eq28 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-4, 3, -1) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [88355, 75377, 88373, 82046, 63102, 75393, 78, 63131, 37557, 63109, 49462, 54791, 27477, 37268,
    49494, 98384, 48213, 31009, 98413, 48191, 82075, 50216, 63147, 98422, 63201, 75791, 98445,
    52540, 27697, 37325, 63328, 98463, 75740, 63467, 63156, 75708, 63349, 83191, 98470, 50256,
    63481, 86796, 76386, 88456, 88431, 50232, 88400, 64214, 86909, 76481, 64416, 98492, 41187,
    63832, 76848, 88437, 64043, 64261, 98508, 80402, 80763, 98517, 75829, 81055, 98530, 76635,
    82227, 34454, 80547, 80747, 77181, 77188, 48391, 76125, 64514, 64875, 65231, 98556, 87028,
    98571, 83846, 88484, 67480, 84059, 82330, 85864, 98585, 63785, 98594, 88913, 64509, 88942,
    98608, 98636, 98649, 65205, 98658, 64940, 81188, 98676, 78086, 98689, 98705, 81294, 86407,
    66031, 98720, 66798, 36356, 37721, 98749, 87505, 67779, 89035, 66322, 98759, 67366, 56222,
    76365, 76128, 56183, 77231, 98776, 98796, 98812, 98828, 65725, 82566, 53293, 81183, 57682,
    98844, 81200, 88473, 58701, 65600, 66601, 98862, 66621, 80963, 77516, 98871, 98888, 98905,
    85646, 43293, 98917, 66779, 66833, 98934, 98948, 98966, 67754, 98984, 87268, 98992, 67273,
    89073, 87358, 77728, 78694, 99013, 81548, 77783, 81588, 99024, 57579, 77086, 99047, 77861,
    99059, 99084, 52624, 4317, 67586, 88587, 99100, 99113, 87737, 99128, 99144, 99160, 87901,
    70407, 82792, 99180, 99186, 99201, 70512, 99216, 99235, 99249, 99276, 82887, 71216, 99292,
    71414, 88619, 88636, 71487, 82937, 99308, 99315, 99329, 99348, 72376, 72395, 99363, 99378,
    99405, 99412, 81999, 99428, 74206, 99447, 74231, 99467, 99474, 88256, 99503, 75148, 99507,
    99531, 80133, 88327]
private theorem eq29 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-4, 1, -3) (0, 1, 1) c29
  = m29 := by decide +kernel
private noncomputable def c30 : List Nat :=
  [44, 90906, 27454, 37303, 99543, 54995, 48149, 54966, 88656, 76158, 37828, 75929, 9859, 99555,
    99569, 99585, 99608, 86271, 99630, 99639, 76317, 55236, 56022, 99661, 83566, 99674, 99691,
    99702, 77203, 99724, 65100, 65308, 99738, 57069, 99755, 88998, 99775, 78291, 66823, 99790,
    99800, 99822, 99836, 99854, 99869, 99879, 99888, 99914]
private theorem eq30 : m29 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, 3, -5) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [75445, 35267, 37303, 27454, 34216, 9427, 27920, 37828, 54857, 88656, 52559, 63447, 86271,
    55930, 99932, 88848, 83734, 64205, 88694, 99939, 99961, 64461, 82554, 99661, 76317, 86875,
    80421, 83381, 23413, 65063, 65100, 99981, 65261, 99990, 87259, 88998, 85462, 99775, 78291,
    100004, 76434, 64162, 77203, 64796, 86988, 80649, 88908, 100016, 78255, 100039, 100054, 89066,
    86450, 100071, 100093, 32156, 99822, 100098, 4873, 100125, 78968, 100137, 82774, 100149,
    82803, 100161, 99854, 100190, 100198, 72339, 100213, 74219, 74242, 88290, 88837, 75373]
private theorem eq31 : m29 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, 1, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [52904, 37303, 27454, 35267, 99543, 34216, 48149, 54966, 27920, 37828, 54995, 76158, 75929,
    86271, 99585, 56022, 54857, 48233, 88848, 88694, 48313, 37201, 100239, 55236, 51155, 64205,
    83566, 64461, 99932, 99724, 99661, 99939, 86875, 100252, 50975, 100261, 100282, 99981, 100290,
    100306, 100335, 99691, 3722, 55930, 76434, 23413, 100336, 100363, 65100, 80649, 100376,
    100393, 88908, 99738, 85462, 99775, 78291, 100415, 81448, 100054, 89066, 100071, 90424,
    100423, 100443, 99822, 4873, 100457, 82774, 100476, 100489, 100504, 91261, 99836, 100190,
    100516, 100543, 88644, 100545, 100564, 88837]
private theorem eq32 : m29 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, 3, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [75447, 37303, 54812, 27454, 54966, 37828, 75503, 34216, 54995, 22545, 22425, 63447, 76158,
    9859, 55930, 54857, 82201, 75929, 64205, 56022, 76466, 27800, 76251, 64292, 64461, 86916,
    27619, 76317, 63952, 99961, 99724, 100588, 65261, 88998, 78291, 32156, 76434, 64162, 83566,
    77203, 64796, 65063, 65100, 80649, 65667, 65268, 65308, 100606, 88908, 100039, 39388, 85462,
    31946, 77556, 66823, 99790, 100054, 67456, 57591, 81644, 69323, 78968, 82774, 82803, 100190,
    88644, 82953, 100213, 74219, 74242, 88290]
private theorem eq33 : m29 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, 1, -5) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [88355, 52904, 88373, 9072, 82046, 63131, 37557, 27454, 78, 49462, 37303, 54791, 49492, 100610,
    100627, 27477, 31009, 9197, 54966, 100654, 27920, 82075, 99543, 52540, 100668, 98445, 63156,
    100683, 100688, 54995, 75791, 9343, 31144, 48233, 86271, 86006, 55107, 100707, 55647, 100731,
    98463, 76386, 55067, 63481, 100748, 83191, 100752, 100768, 50256, 64363, 64594, 98492, 37325,
    82201, 99630, 64043, 99608, 76158, 100795, 99932, 76848, 82330, 100804, 100823, 56022, 63832,
    100336, 50334, 48313, 100840, 100863, 100878, 64514, 64743, 50975, 100884, 100910, 88400,
    84059, 2139, 55626, 100921, 82227, 55433, 98508, 33847, 100936, 28125, 80547, 77181, 55930,
    50274, 75829, 100948, 23857, 41187, 100962, 88456, 98608, 34343, 98776, 100984, 101002,
    101021, 87028, 101026, 57069, 101043, 101056, 100335, 34454, 101075, 48391, 101097, 101113,
    64390, 101135, 101141, 101153, 100290, 35930, 98556, 98571, 101176, 54456, 101194, 65006,
    101201, 101216, 101239, 90150, 101256, 13329, 101266, 101286, 101303, 3722, 98749, 87505,
    101323, 101342, 101359, 101362, 101382, 85864, 28724, 80747, 101394, 101410, 101434, 98594,
    81055, 98534, 76818, 56183, 100252, 99724, 101451, 98796, 65176, 101467, 65223, 101472,
    101496, 82582, 56307, 101514, 57682, 57713, 100393, 98844, 81200, 90999, 101521, 101549,
    101554, 57763, 101572, 98705, 101597, 101606, 25363, 101625, 101637, 58089, 101662, 101678,
    101692, 43293, 101705, 101721, 101739, 99691, 67754, 101749, 101762, 101788, 53159, 101799,
    57508, 48596, 101815, 100054, 68224, 14886, 89066, 89073, 77728, 100071, 101836, 99024, 99800,
    101850, 99100, 101859, 100423, 99113, 101883, 99822, 101891, 101914, 100457, 99160, 101928,
    101944, 101958, 82792, 99180, 91261, 101977, 99216, 99854, 99869, 101985, 102015, 6294,
    100543, 88619, 102023, 88636, 88644, 102032, 82937, 99315, 100545, 99405, 99418, 102052,
    74206, 99879, 99447, 74231, 102067, 102093, 50104, 102105, 47537, 102118, 102141, 102155,
    102170, 100564, 102187]
private theorem eq34 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-4, 3, -3) (0, 1, 1) c34
  = m34 := by decide +kernel
private noncomputable def c35 : List Nat := [9063]
private theorem eq35 : m34 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, 7, -5) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [102196, 50673, 75393, 63102, 63147, 37268, 37828, 48149, 27965, 52730, 75708, 51155, 86909,
    88848, 88694, 76481, 99981, 50216, 27950, 83212, 76635, 86796, 102223, 64476, 64875, 98649,
    100306, 98759, 86331, 80313, 77188, 98636, 100282, 88977, 81183, 65600, 85646, 85462, 102233,
    66833, 98948, 102245, 32397, 90234, 102260, 48981, 102278, 100443, 87737, 99128, 99144,
    102303, 59675, 102306, 102334]
private theorem eq36 : m34 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, 5, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [9063]
private theorem eq37 : m34 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, 7, -7) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [44, 75377, 63102, 90906, 75393, 102337, 33564, 63147, 63328, 102360, 98384, 86909, 37268,
    75704, 102374, 102386, 51155, 63109, 99555, 99639, 102411, 102426, 77188, 55844, 55447,
    100306, 102446, 83846, 102452, 66823, 66833, 98948, 102468, 102278, 99128, 59673, 102484,
    102503]
private theorem eq38 : m34 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, 5, -5) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [44, 75377, 50201, 82021, 63094, 75393, 54787, 63109, 22360, 54812, 31028, 75791, 75503, 102520,
    31009, 54995, 75659, 63328, 54966, 22716, 209, 35304, 75633, 55335, 75704, 75740, 9859, 55200,
    76317, 55137, 50727, 75929, 573, 55236, 76158, 31653, 82214, 98472, 99585, 100753, 76386,
    76466, 82155, 23897, 64363, 54857, 55277, 9271, 83566, 102541, 55447, 55471, 64261, 77188,
    64162, 63832, 64514, 101394, 98517, 76337, 37721, 77181, 55930, 98577, 56166, 56022, 76818,
    98608, 36356, 67754, 102555, 102575, 63886, 76329, 63785, 76128, 1199, 64829, 102580, 102602,
    100588, 64940, 65308, 57649, 102620, 98834, 65800, 102626, 76720, 102650, 101056, 83846,
    102663, 102676, 102695, 66601, 57989, 66682, 39388, 102705, 102723, 102751, 77556, 66823,
    51974, 58313, 102758, 87268, 67779, 102783, 89162, 67366, 77783, 67456, 85724, 77861, 57622,
    56218, 56156, 100948, 55998, 76365, 63989, 77203, 99724, 77251, 98812, 102794, 102813, 102823,
    65205, 78015, 102841, 65231, 64925, 65293, 102862, 57682, 100606, 80908, 102877, 83666, 76704,
    65813, 102886, 76947, 82619, 3435, 2637, 57796, 57821, 57835, 102896, 102916, 56931, 56452,
    56967, 56499, 80924, 57069, 57118, 57147, 102936, 102945, 32281, 77499, 102974, 100039, 57257,
    102984, 78291, 99790, 58790, 98966, 68868, 78771, 82701, 99024, 57550, 102996, 77804, 67480,
    57590, 77086, 82713, 57609, 103012, 77130, 69323, 78929, 103031, 103048, 99160, 103063, 69553,
    99836, 103080, 99854, 103095, 79145, 99869, 70805, 103115, 59187, 103129, 103145, 103161,
    103178, 103195, 59631, 44983, 103200, 59733, 59763, 82953, 103227, 103234, 79460, 32961,
    60319, 103254, 60330, 18535, 72690, 72752, 79539, 79560, 72816, 61035, 8023, 61046, 81893,
    103275, 62040, 103295, 103300, 62119, 99428, 73948, 73963, 103326, 74072, 103341, 74206,
    103357, 99507, 75206, 75241, 103375, 62964]
private theorem eq39 : m27 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-4, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private noncomputable def c40 : List Nat :=
  [38264, 90919, 90906, 82046, 102360, 100610, 98422, 63228, 54981, 103377, 31123, 88431, 50256,
    86271, 33564, 34892, 49462, 82075, 55295, 41144, 103397, 102386, 55353, 103416, 55307, 63259,
    103432, 103442, 86916, 56115, 56205, 55912, 75829, 55647, 63952, 56055, 103466, 55433, 103478,
    3722, 54839, 103495, 100804, 56236, 55971, 101097, 55799, 82337, 103504, 55648, 56032, 55874,
    56081, 52963, 82566, 76925, 103535, 103544, 103565, 103573, 58137, 103587, 103612, 42462,
    57340, 58821, 103618, 90424, 103641, 99059, 99100, 103656, 103665, 103687, 59747, 59787,
    46241, 103699, 60339, 60528, 99879, 99467, 103721, 103731, 103748]
private theorem eq40 : m39 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, 3, -1) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [63131, 82046, 98384, 98413, 75551, 98422, 63229, 37268, 78, 22545, 99555, 103771, 27683, 75666,
    63625, 88431, 63447, 63467, 103787, 88437, 63147, 75695, 50256, 82075, 103801, 103810, 56115,
    83524, 63201, 85864, 103442, 64416, 64461, 86916, 41144, 63259, 80402, 63952, 55648, 64251,
    49462, 63156, 82330, 80763, 48391, 75831, 98594, 80427, 103504, 76251, 76481, 98658, 81188,
    98689, 98862, 77516, 98917, 66779, 78305, 57340, 67736, 28125, 82337, 88913, 98530, 64509,
    76125, 64796, 51337, 65100, 65261, 65268, 81183, 87028, 76925, 103830, 65777, 103842, 65452,
    103865, 86407, 65510, 65600, 80963, 66645, 43293, 13377, 81448, 98749, 87505, 81548, 87677,
    57579, 99059, 99084, 52624, 67590, 88587, 87757, 78968, 82774, 39765, 82887, 99292, 71487,
    99363, 72526, 79499, 79530, 60685, 99405, 103886, 99447, 74242, 99467, 80135, 102503]
private theorem eq41 : m39 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, 1, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [88355, 88373, 37557, 102360, 63131, 82046, 98413, 98445, 100610, 33564, 90906, 99555, 37268,
    78, 98422, 9197, 83524, 86271, 99608, 50256, 63147, 103820, 83191, 63156, 102374, 100804,
    48391, 75829, 55647, 55433, 103889, 98689, 50232, 103495, 80763, 103906, 64509, 76125, 76251,
    103478, 51337, 102426, 82566, 81183, 56787, 86407, 77516, 58165, 42462, 100415, 98749, 87505,
    99800, 57579, 90424, 99059, 99084, 67586, 88587, 99201, 103933, 59747, 99363, 99405, 99879,
    103886, 99447, 74231, 99467, 99888]
private theorem eq42 : m39 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, 3, -3) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [38264, 90919, 90906, 102360, 75522, 54981, 75551, 63229, 103377, 75695, 75817, 31123, 63147,
    9197, 34892, 75666, 50256, 103801, 33564, 63571, 64416, 56055, 22500, 103397, 103442, 75831,
    76125, 103937, 63259, 56115, 56205, 63956, 80427, 76434, 103961, 56264, 103970, 55708, 56236,
    55971, 103985, 55799, 103504, 55648, 55874, 76251, 76833, 56081, 76481, 76925, 103535, 103565,
    104015, 77019, 66779, 104030, 57340, 103618, 32580, 104047, 25980, 70831, 70835, 79209,
    103656, 26674, 72526, 104048, 103699, 60339, 104079, 60528, 104086, 99888, 21029, 80107,
    62857, 85262, 80118, 103731]
private theorem eq43 : m39 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-8, 1, -1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [9063]
private theorem eq44 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-2, -1, 1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (0,1,3) (-4,3,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (0,1,3) (-4,1,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (0,1,3) (-4,3,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (0,1,3) (-4,1,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done1 : Certified 19 29 dirs19 dirs29 (0,1,3) (-2,1,1) (0,1,1) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-1,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-3,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-1,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-3,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (0,1,3) (-4,-1,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-5,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-7,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-5,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-7,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (0,1,3) (-4,-3,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-1,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-3,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-1,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-3,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (0,1,3) (-4,-1,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-5,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-7,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-5,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,-7,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 29 dirs19 dirs29 (0,1,3) (-4,-3,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 19 29 dirs19 dirs29 (0,1,3) (-2,-1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done28 : Certified 19 29 dirs19 dirs29 (0,1,3) (-4,3,-1) (0,1,1) R00.union m27 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done30 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,3,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,1,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,3,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,1,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq33
    sp33
private theorem done29 : Certified 19 29 dirs19 dirs29 (0,1,3) (-4,1,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,7,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,5,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,7,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,5,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done34 : Certified 19 29 dirs19 dirs29 (0,1,3) (-4,3,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done40 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,3,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,1,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,3,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 29 dirs19 dirs29 (0,1,3) (-8,1,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done39 : Certified 19 29 dirs19 dirs29 (0,1,3) (-4,1,-1) (0,1,1) R00.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq39 done40 done41
    done42 done43
private theorem done27 : Certified 19 29 dirs19 dirs29 (0,1,3) (-2,1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done34 done39
private theorem done44 : Certified 19 29 dirs19 dirs29 (0,1,3) (-2,-1,1) (0,1,1) R00.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done0 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,0,0) (0,1,1) R00.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done44

theorem complete : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,0,0) (0,1,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo6.R00.NegX

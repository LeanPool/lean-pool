/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R02Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R02.NegY
/-- Packed bitset 0 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask0 : Nat := sunMask% [
  "f154ccfcfc9ff8d8ffffff00f07822f27f2ff05d22f676f9f15300f456ffffff10f0d122f273ffffff11f1",
  "f101f85004ff5002f8ff0ff050ffffffc5f45f66ff7688f8dcfffffffdfddf99f9bbbffbbf99f99b99fdfb",
  "bffbbbb9f9bf99fdbff9f9df9ffdff9bf9fbf9f99bbbfbbb99fd9bb9fffb99f99fbbffbbffffff99f99bf9",
  "f99bffffffbfffbf99f99bffffff02f01499f9b91ff01844f45410f03033ff7bffffff00f4f4fff15f00f4",
  "1502f0f010f01133f33311f51f22f23fffffff00ff1088f8bf40f01000ff10dcfc54f6f6f688f9d8ffffff",
  "f8ff14g13/af232fffffffff23efaf236faf414f9f1d3f8f4fffbf5f1f8f210faf233g19/8ff14f8fabffa",
  "f050f8f0f0fcf45cfbf232f8f8f8ffffff00f81f8af8fffff81ff4fc5f00f83f22fa3f2afa3f04fcfff1f9",
  "5f88fc9ff6fdfffff81faafabg13/04fc1f00ff9f00f87faefabfffffffc4ff5f66fe7faafafffffffff6f",
  "4ffcefcff5ff45f4fff5f46f47fffffff66ff7f46f45ff7f55fd7f55f46f4ff7ff45feefeff5fff5ff7f55",
  "fc6fc5f47ffff66f47f46f55f46f45fe6fe7f7ff67fcefcdfffffff54f456fdfdff5ff45644f456g12/66f",
  "67655f557fff55f44f45666f6f6f4ff56e6f6ffddfddf44f45654fcf644ff5644f47f44f656ccffdef4f45",
  "6f6fe76cdfcdfffffff00f0f488f8f83ff27f0ff05022f67a22f27b21f0f4f0f454f1f1f300f45c02f0f0f",
  "0f15022f273b3f7731ff15188f85001ff5044f47fccfcdc00f050c4f4563ff3f38ff8f8ffffff11f115b9f",
  "fb9fff13311f11f11f13133f33b31f31515f595f9fbdb11f51593f1f15ff55537f3331ff51ff1f11155fdf",
  "519ff1111f93f55fd5d75f5d5f5f57533f33399f99ffffffff6f63g11/baf6f676f3f733f6f67ff6ff36f2",
  "f636fbf773f2f636f2f6f2f2f632f2ff33f3ff3bf2f632f3fe32f2ff32fafebff2f732f6f632fffffff2f6",
  "72fefefeffffff88f9bcffffff9ff998aafaba88f8b8effefeaff89c88fc9cf9f9fb99fd9f8af8f898f898",
  "bafabf99ff9b88f89888faf8f8ff9f88f8ff88f89affffffccfcdeabfbba89f898ffffff02f11488f9b89f",
  "fb9810f11015f13123f3bf3ff11f88fdbef1f17300f5148af9f8d8f9b822f3331ff55310f1f00cf91000ff",
  "1080f5ff45f55500f110c4f55466f77688f998g12/ddf9f91ff8f008f0f020f2f022f2faaffaff04fff5f1",
  "f1f7ffffff0ff0f0f0f1f022f2ff11f5f38ff8f844fcf422fff3f0f1ff0ff0f0f0f2f8d5f5f562f2f29ff8",
  "f8ffffff08ff1588f9b81ff910fff55f08ff3f32f37f20f11422f736f1f15340f594ffffff10f11022f33f",
  "11f51b42f11080f93080ff1000f13f22f3f20ff19fc4f5d466f77688f998ffffff88f89c8cfcb89ff55384",
  "f230f6f232b3f3bba2f277c4f45ff5f15ff2f414f2fff0d5f555aaf233d1ff3f80f01080f830afff3280f0",
  "3fe6fc548ff010c4f474b3f37aa8f89affffff01f81f89f8f85ff01011f09045f4ff23f37e21f01521f414",
  "f5f55f11f51503f0f011f01033f33711f51381f01001ff1809ff10f1f03f11f01f01f230fffffff3f333g1",
  "2/8ff89f8ff8bf9ffa9f0ff09f8ff8bf2ff23f2ffa3f0ffffffff1ff0fff1f1ff0ff1ff01f3ff3fffff51f",
  "0ff03f0ff91f1fff1ffff03f3ff33f0ff05fcffcffaff23f8ff89fffffff89f8bc88f8bafff8b898f8ff88",
  "fcb8bbffbba8f8bc8cfcbdfffbfb88fcbfcef8f8ffffffaafbbb99ffbb8cf8fe88f8b8a9ffb8ffffff88f8",
  "b888f8b8ecfcfcffffff88ffb9ffffff09f015ffffff1ff0100ff01089f8b82bf23a29f0fc09ff1cfbf1d3",
  "19f5150bf4f819f0122ffe33fffd9b09f0100bf816f9ff10fffffff9f050ffffffeff676affabacdfcdcff",
  "ffff32f2ff98f8ff1ff0ff04f0ff00f0ff32f2ff20f1ff00f4fff5f5ff80fcfff3f1ffb8f8ff32f2ff9ff5",
  "ff8ff8ff80fcfff0ffff20f0ff22f2fff2f2ffecf4ff66f6fff8f8ffffffffc0f01788f8bc9ff011ffffff",
  "e4f474a2fa3ba2f2bf80f414f1f15380f4149af8f8b0f410a2f23393f51380ff11c0f810f0ff1090f0bfc2",
  "f01080f0f0cff574a2f23accfcdcffffff00f0f48ff8fc3ff2ff00f0f000f0f332f2fefffffff0fff4f1f5",
  "f320fcf4c2f0f350f0f2aefafb11f5f300f2f044fcf488fff80ff0ff01f2f044f0f0d4f4f432f2f2ccfcfc",
  "g150/11f11fddfdff1ff15f11f11f11f13f37f33fb1f11f11ff1ffff15f11f51f57f5ff99f99f33f3ff51f",
  "51fffffff33fbbf33ff3f11f13f15f1ff11f11fdff55fffffffb9f99fffffff10f09f88f9bf1ff01f44f4d",
  "f11f13f22f23f22f23f11ff3ff1f15g13/10f01faafabf11f51f90f05f00fc1f00ff3f02f03f00f11f44f4",
  "5ff4f45ff2fb3f89f89fffffff00f016a8f8b81ff01f10f03400ff3062f23a22ff3600f414f1f153ffffff",
  "f6f4fcf0f01022fab311fd13c4f45522fa3fa2ff3f22f23f00f830ffffffc4f45422f23299f999ffffff11",
  "f11d9bfdf91ff01010f01010f03032f23a30f014bafebef9f15310f41412f0f011f01032f23311fd5390f0",
  "1014f83f11ff9f59f1ff70f49010f010d4f45432f232g12/88f99c8af8bfffff9888ff9888f8b8aafbbaa8",
  "f99ca8fc9ff9f9db88fc9d8ff8f898f8d8bbfbbb99fddbffffff88f89aa8ff9899f9bff8f99888f898ccfc",
  "dcfafabaa8f89afffffff1f115fffffffff111f1f111fffffff3fb3bfffffff1f515f5f577fffffff3f5fb",
  "f1f111f3f333f9f513f1f131f1f911f1ff33fffffff1f115fff119f5f555f3f33ffdfdddffffff00ff16f8",
  "f9fc3ff95420f19404f134ffffffa8fd9e44f55ff1f1f700f51447f5f4f8f11422f73751f517f2f336f0f9",
  "f4f2ff3611f13f88f99c00f114d5f57522f33688f99cffffff"]

/-- Packed bitset 1 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask1 : Nat := sunMask% [
  "f054ccfcfc9ff8d8ffffff00f07022f27f2ff05422f676f1f15300f454ffffff10f05022f273ffffff11f1",
  "f100f85000ff5000f07f0ff050ffffffc4f45f66ff7688f8d8ffffffddfddf99f9bbbffbbb99f99b99f9bb",
  "bbfbbbb9f99f99fd9ff9f9db99fdff9bf9fb99f99bbbfbbb99fd9b99fffb99f99bbbffbbffffff99f99b99",
  "f99bffffffbbfbbb99f99bffffff00f01499f9b91ff01044f45400f03033f33bffffff00f4f4fff15f00f4",
  "1402f0f010f01033f33311f51f22f23fffffff00ff1088f8bf00f01000ff10c4f45466f67688f898ffffff",
  "f8ff14g13/af232fffffffaf23afaf236f8f414f9f153f8f4fffbf1f1f8f010faf233g19/8ff10f8f8bff8",
  "f010f8f0f0fcf454faf232f8f8f8ffffff00f81f88f8bffff81ff4fc5f00f83f22fa3f22fa3f00fcfff1f9",
  "5f88fc9ff6fcfffff81faafabg13/00f81f00ff1f00f83faafabfffffffc4ff5f66fe7faafabffffffff6f",
  "4ffcefcff5ff45f46ff5f46f47fffffff66ff5f46f45ff7f55f57f55f46f4ff56f45feefeff57ff5f57f55",
  "f46fc5f46ffff46f47f46f45f46f45fe6f67f66f67fcefcdfffffff44f456ddfdff5ff45644f456g12/66f",
  "67655f557f5f55744f45666f6f654ff5666f677ddfddf44f45644fcf644ff5644f47f44f456ccffdec4f45",
  "666f676ccfcdeffffff00f0f488f8f83ff27f0ff05022f27222f27a20f0f4f0f454f1f1f300f45402f0f0f",
  "0f05022f27333f7731ff15100f85000ff5044f47fccfcdc00f050c4f45433f3738ff8d8ffffff11f11599f",
  "9b9fff11111f11f11f13133f33b31f11511f515f9f9db11f51513f1f155f55533f3331ff51ff1f11155fdf",
  "511ff1111f13f55f55555f555d5f55533f33399f99ffffffff2f63g10/ebaf6f676f3f733f6f67ef2f636f",
  "2f636f3f773f2f636f2f6f2f2f632f2ff33f3f733f2f632f2fe32f2ff32fafebff2f632f2f632fffffff2f",
  "632fefefeffffff88f89cffffff9ff898aafaba88f8b8eefefeaff89c88fc9cf9f9db99fd9d8af8f898f89",
  "8aafabb99fd9b88f89888f8f8f8ff9f88f8bf88f898ffffffccfcdcaafaba88f898ffffff00f11488f9b89",
  "ff99800f11011f13122f33f2ff11f88fd9cf1f15300f5148af9f898f99822f3331ff51300f1f000f91000f",
  "f1000f1ff44f55400f110c4f55466f77688f998g12/99f9f91ff0f000f0f000f0f022f2faaff8ff00fff4f",
  "1f1f3ffffff0ff0f0f0f0f022f2ff11f5f38ff8f844fcf422fff2f0f0ff0ff0f0f0f0f0d5f5f522f2f28ff",
  "8f8ffffff00ff1488f9b81ff110fff55f00ff3f22f33f20f11422f736f1f15300f514ffffff10f11022f33",
  "f11f51300f11000f91000ff1000f13f22f3f20ff11fc4f55466f77688f998ffffff88f89c88f8b89ff1118",
  "0f010a2f232b3f33ba2f236c4f45ff1f15ff0f414f2fff0d5f555a2f23391ff1f80f01080f810afff3280f",
  "03fc4f4548ff010c4f454a2f23288f898ffffff01f01f89f8b81ff01001f01045f47f23f23a21f01401f41",
  "4f5f55711f51503f0f011f01033f33311f51301f01001ff1001ff10f1f03f01f01f01f010ffffff33f333g",
  "12/8ff89f8ff8bf9ff89f0ff01f8ff8bf2ff23f2ff23f0ffffffff1ff0fff1f0ff0ff1ff01f2ff2fffff51",
  "f0ff01f0ff81f0fff1ffff03f3ff33f0ff01fcff4ff2ff23f8ff89fffffff88f8bc88f8b89ff8b888f8bf8",
  "8f8b8bbfbbba8f8bc88fcbcfbfbfb88fcbf8af8f8ffffffaafabb99fdbb88f8b888f8b888ffb8ffffff88f",
  "8b888f8b8ccfcfcffffff88ffb8ffffff09f014ffffff1ff01009f01089f8b82bf23a29f0f409ff14f9f15",
  "319f5150bf0f019f0102bf23399fd9b09f01009f810f9ff10fffffff9f010ffffffeff676abfabacdfcdcf",
  "fffff22f2ff88f8ff1ff0ff00f0ff00f0ff22f2ff20f0ff00f4fff1f1ff00f4fff3f1ff98f8ff22f2ff1ff",
  "5ff8ff8ff00f8fff0ffff00f0ff22f2fff2f2ffc4f4ff66f6fff8f8ffffffff80f01488f8b89ff010fffff",
  "fc4f474a2f23aa2f23f80f414f1f15380f4148af8f890f010a2f23391f51380ff1080f810f0ff1080f03f8",
  "0f01080f0f0cff454a2f232ccfcdcffffff00f0f48ff8f81ff0ff00f0f000f0f022f2fafffffff0fff4f1f",
  "1f300f4f402f0f010f0f0aafafb11f5f300f0f044fcf488fff80ff0ff00f0f000f0f0c4f4f422f2f2ccfcf",
  "cg150/11f11fddfdff1ff11f11f11f11f13f33f33f31f11f11ff1ffff15f11f51f57f5ff99f99f33f3ff11",
  "f51fffffff33fb3f33ff3f11f13f11f1ff11f11fd5f55fffffff99f99fffffff00f01f88f8bf1ff01f44f4",
  "5f11f13f22f23f22f23f11ff1ff1f15g13/10f01faafabf11f51f00f01f00f81f00ff1f00f03f00f01f44f",
  "45fc4f45ff2f23f88f89fffffff00f01488f8b81ff01f00f01000ff3022f23a22ff3600f414f1f153fffff",
  "ff6f4f4f0f01022f23311f51344f45422fa3f22ff3f22f23f00f010ffffffc4f45422f23299f999ffffff1",
  "1f11599f9b91ff01010f01010f03032f23a30f014bafebef1f15310f41412f0f010f01032f23311f51310f",
  "01010f81f10ff1f11f1ff10f01010f010d4f45432f232g12/88f89c88f8bf9fff9888ff9888f8b8aafabaa",
  "8f89c88fc9ff9f9db88fc9c8af8f898f898bbfbbb99fd9bffffff88f89888ff9899f9bff8f89888f898ccf",
  "cdcaafaba88f898fffffff1f115fffffffff111f1f111fffffff3f33bfffffff1f515f5f557fffffff3f1f",
  "1f1f111f3f333f1f513f1f111f1f911f1ff11fffffff1f111fff111f5f555f3f333fdfdddffffff00ff14f",
  "8f9bc1ff11400f11400f134ffffffa8f99c44f55ff1f1f700f51446f5f4f0f11422f33711f517f2f336f0f",
  "9f4f2ff3611f13f88f99c00f114d5f55522f33688f99cffffff"]

/-- Packed bitset 2 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask2 : Nat := sunMask% [
  "f154ccfcfc9ff8d8ffffff00f07822f27f2ff05d22f676f1f15300f456ffffff10f0d122f273ffffff11f1",
  "f101f85004ff5002f8ff0ff050ffffffc5f45f66ff7688f8dcfffffffdfddf99f9bbbffbbf99f99b99fdfb",
  "bffbbbb9f9bf99fdbff9f9df9ffdff9bf9fbf9f99bbbfbbb99fd9bb9fffb99f99fbbffbbffffff99f99bf9",
  "f99bffffffbfffbf99f99bffffff02f01499f9b91ff01844f45410f03033ff7bffffff00f4f4fff15f00f4",
  "1502f0f010f01133f33311f51f22f23fffffff00ff1088f8bf40f01000ff10dcfc54f6f6f688f9d8ffffff",
  "f8ff14g13/af232fffffffff23efaf236faf414f9f1d3f8f4fffbf5f1f8f210faf233g19/8ff14f8fabffa",
  "f050f8f0f0fcf45cfbf232f8f8f8ffffff00f81f8af8fffff81ff4fc5f00f83f22fa3f22fa3f04fcfff1f9",
  "5f88fc9ff6fdfffff81faafabg13/04fc1f00ff9f00f87faefabfffffffc4ff5f66fe7faafafffffffff6f",
  "4ffcefcff5ff45f4fff5f46f47fffffff66ff7f46f45ff7f55f57f55f46f4ff7ff45feefeff57ff5ff7f55",
  "f46fc5f47ffff66f47f46f55f46f45fe6fe7f7ff67fcefcdfffffff54f456fdfdff5ff45644f456g12/66f",
  "67655f557fff55f44f45666f6f6f4ff5666f6ffddfddf44f45654fcf644ff5644f47f44f656ccffdef4f45",
  "6f6fe76cdfcdfffffff00f0f488f8f83ff27f0ff05022f67a22f27b21f0f4f0f454f1f1f300f45c02f0f0f",
  "0f15022f27333f7731ff15108f85001ff5044f47fccfcdc00f050c4f4563ff3f38ff8f8ffffff11f115b9f",
  "fb9fff13311f11f11f13133f33b31f31515f595f9fbdb11f51513f1f15ff55537f3331ff51ff1f11155fdf",
  "519ff1111f93f55fd5d75f5d5f5f57533f33399f99ffffffff6f63g11/baf6f676f3f733f6f67ff6ff36f2",
  "f636f3f773f2f636f2f6f2f2f632f2ff33f3ff3bf2f632f3fe32f2ff32fafebff2f732f6f632fffffff2f6",
  "72fefefeffffff88f9bcffffff9ff998aafaba88f8b8effefeaff89c88fc9cf9f9fb99fd9f8af8f898f898",
  "bafabf99ff9b88f89888faf8f8ff9f88f8ff88f89affffffccfcdeabfbba89f898ffffff02f11488f9b89f",
  "fb9810f11015f13123f3bf3ff11f88fdbef1f17300f5148af9f8d8f9b822f3331ff55310f1f00cf91000ff",
  "1000f5ff45f55500f110c4f55466f77688f998g12/ddf9f91ff8f000f0f020f2f022f2faaffaff04fff5f1",
  "f1f7ffffff0ff0f0f0f1f022f2ff11f5f38ff8f844fcf422fff3f0f1ff0ff0f0f0f2f8d5f5f562f2f29ff8",
  "f8ffffff00ff1588f9b81ff910fff55f00ff3f32f37f20f11422f736f1f15340f594ffffff10f11022f33f",
  "11f51b42f11000f93000ff1000f13f22f3f20ff19fc4f5d466f77688f998ffffff88f89c8cfcb89ff55384",
  "f230f6f232b3f3bba2f277c4f45ff5f15ff2f414f2fff0d5f555a2f233d1ff3f80f01080f830afff3280f0",
  "3fe6fc548ff010c4f474b3f37aa8f89affffff01f81f89f8f85ff01011f09045f4ff23f37e21f01521f414",
  "f5f55f11f51503f0f011f01033f33711f51301f01001ff1809ff10f1f03f11f01f01f230fffffff3f333g1",
  "2/8ff89f8ff8bf9ffa9f0ff09f8ff8bf2ff23f2ffa3f0ffffffff1ff0fff1f1ff0ff1ff01f3ff3fffff51f",
  "0ff03f0ff91f1fff1ffff03f3ff33f0ff05fcffcff2ff23f8ff89fffffff89f8bc88f8bafff8b898f8ff88",
  "fcb8bbffbba8f8bc8cfcbdfffbfb88fcbfcef8f8ffffffaafbbb99ffbb8cf8fe88f8b8a9ffb8ffffff88f8",
  "b888f8b8ecfcfcffffff88ffb9ffffff09f015ffffff1ff0100ff01089f8b82bf23a29f0fc09ff1cfbf1d3",
  "19f5150bf4f819f0122ffe33fffd9b09f0100bf816f9ff10fffffff9f050ffffffeff676affabacdfcdcff",
  "ffff32f2ff98f8ff1ff0ff04f0ff00f0ff32f2ff20f1ff00f4fff5f5ff00fcfff3f1ffb8f8ff32f2ff1ff5",
  "ff8ff8ff00fcfff0ffff20f0ff22f2fff2f2ffecf4ff66f6fff8f8ffffffffc0f01788f8bc9ff011ffffff",
  "e4f474a2fa3ba2f2bf80f414f1f15380f4149af8f8b0f410a2f23393f51380ff11c0f810f0ff1090f0bfc2",
  "f01080f0f0cff574a2f23accfcdcffffff00f0f48ff8fc3ff2ff00f0f000f0f332f2fefffffff0fff4f1f5",
  "f320fcf442f0f350f0f2aefafb11f5f300f2f044fcf488fff80ff0ff01f2f044f0f0d4f4f432f2f2ccfcfc",
  "g150/11f11fddfdff1ff15f11f11f11f13f37f33f31f11f11ff1ffff15f11f51f57f5ff99f99f33f3ff51f",
  "51fffffff33fbbf33ff3f11f13f15f1ff11f11fdff55fffffffb9f99fffffff10f09f88f9bf1ff01f44f4d",
  "f11f13f22f23f22f23f11ff3ff1f15g13/10f01faafabf11f51f10f05f00fc1f00ff3f02f03f00f11f44f4",
  "5ff4f45ff2fb3f89f89fffffff00f016a8f8b81ff01f10f03400ff3062f23a22ff3600f414f1f153ffffff",
  "f6f4fcf0f01022fab311fd1344f45522fa3f22ff3f22f23f00f830ffffffc4f45422f23299f999ffffff11",
  "f11d9bfdf91ff01010f01010f03032f23a30f014bafebef1f15310f41412f0f011f01032f23311fd5310f0",
  "1014f83f11ff9f59f1ff70f49010f010d4f45432f232g12/88f99c8af8bfffff9888ff9888f8b8aafbbaa8",
  "f99ca8fc9ff9f9db88fc9d8ff8f898f8d8bbfbbb99fddbffffff88f89aa8ff9899f9bff8f99888f898ccfc",
  "dcfafabaa8f89afffffff1f115fffffffff111f1f111fffffff3fb3bfffffff1f515f5f577fffffff3f5fb",
  "f1f111f3f333f9f513f1f131f1f911f1ff33fffffff1f115fff119f5f555f3f33ffdfdddffffff00ff16f8",
  "f9fc3ff95420f19404f134ffffffa8fd9e44f55ff1f1f700f51447f5f4f0f11422f73751f517f2f336f0f9",
  "f4f2ff3611f13f88f99c00f114d5f57522f33688f99cffffff"]

/-- Packed bitset 3 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask3 : Nat := sunMask% [
  "fff7g13/eg10/7ffff7fffff7fffff77ffff77g42/effff7g10/7fefffffffff7g13/eg298/7g34/7fffff",
  "6g29/67g28/efffff6g35/e7g10/eg59/eg54/7g160/7g11/6g23/7fffff77fffff7g10/eg11/6g29/6g17",
  "/7fffffe7ffffeg41/eg13/eg11/efffeg11/eg19/efffffffffefffffefefffffffffeg11/efeg153/eg1",
  "3/eg29/eg15/eg25/efffffeg17/eg15/efffffeg25/eg45/eg11/eg19/eg15/eg23/efefffffffff77g12",
  "/eg10/7g10/77ffffffefff77ffffffeg15/77g12/efffffeffff7ffff7fffff7g17/77ffffffeg95/efff",
  "ffeg17/eg23/eg153/eg11/7g17/7g12/7ffff77ffffffeg15/67g12/eg10/7ffff7fffffffeg15/77ffff",
  "eg12/7g10/efeg28/7fffff7fffff7ffffeg12/7g12/efffffeffff7g10/eg323/7g11/6ffffff7g16/7ff",
  "ffff7ffff7ffffff7ffffeg12/7g46/6g23/6g11/6g17/6g11/6g35/7g23/efffff6g17/6fffffeg443/77",
  "g17/7fffff7g10/77fffff7ffff77g28/7g41/7g23/7g42/7fffff7g52/7g17/7ffffff7g16/77g10/7fff",
  "fff7fffff7g16/77ffff77g52/7g17/7g227/eg83/77g10/7ffffff7g29/7g22/77g23/7g22/7g164/"]

/-- Packed bitset 4 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask4 : Nat := sunMask% [
  "g17/eg21/7fffff77ffff77g42/effff7g12/efffffffff7g13/eg333/7fffff6g29/6g29/eg41/e7g70/e",
  "g54/7g172/eg30/7fffff7g10/eg11/eg53/efffffeg83/eg29/efffffffefffffffffeg11/efeg153/eg1",
  "3/eg45/eg31/eg17/eg15/efffffeg25/eg45/eg11/eg19/eg51/77g12/eg21/77g10/77g22/77g18/efff",
  "ffffff7g23/77ffffffeg95/efffffeg17/eg23/eg153/eg11/7g30/7ffff77g22/67g12/eg10/7g12/eg1",
  "5/77g28/efeg45/eg31/eg339/7g11/eg23/7ffffff7g11/7ffffeg12/7g70/eg11/6g29/7g35/7g23/eg2",
  "9/eg443/77g34/77fffff7fffff7g28/7g41/7g66/7fffff7g70/7ffffff7g16/77g10/7g29/77ffff77g5",
  "2/7g245/eg368/"]

/-- Packed bitset 5 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask5 : Nat := sunMask% [
  "g39/7fffff77fffff7g47/7g12/efffffffff7g13/eg333/7g35/6g29/efffff7g47/eg59/eg54/7g172/e",
  "g30/7g16/eg11/eg53/efffffeg55/eg15/eg11/eg29/efffffefefffffffffeg11/efeg167/eg45/eg25/",
  "eg23/eg15/efffffeg25/eg45/eg11/eg35/eg49/eg29/efff7g23/77g12/eg15/7fffff7g17/77ffffffe",
  "g95/eg23/eg23/eg165/7g30/7ffff77g22/67g36/eg15/77g28/eg47/eg383/6g23/7ffffff7ffff7ffff",
  "ff7ffffeg12/7g82/6g29/7g89/eg486/7fffff7g28/7g41/7g66/7fffff7g70/7g35/7g29/77ffff77g52",
  "/7g402/7g23/7g187/"]

/-- Packed bitset 6 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask6 : Nat := sunMask% [
  "g39/7fffff77fffff7g42/effff7g12/efffffffff7g13/eg333/7g35/6g29/eg341/eg30/7fffff7g10/e",
  "g11/eg53/efffffeg55/eg11/eg15/eg29/efffffffefffffffffeg11/efeg167/eg45/eg25/efffffeg17",
  "/eg15/efffffeg25/eg45/eg11/eg19/eg65/eg29/efff77g22/77g18/efffffffff7g23/77ffffffeg95/",
  "efffffeg17/eg23/eg165/7g30/7ffff7g23/eg13/eg23/eg15/77g28/efeg45/eg383/6g23/7ffffff7ff",
  "ff7ffffff7ffffeg59/6g35/6g29/7g83/6fffffeg462/7g23/7ffff77g28/7g41/7g66/7fffff7g70/7ff",
  "ffff7g28/7ffffff7g22/77ffff77g52/7g17/7g323/7g59/7g47/7g164/"]

/-- Packed bitset 7 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask7 : Nat := sunMask% [
  "g46/7g53/7g809/7fffff7g150/eg53/eg23/eg389/eg41/eg10/7g47/7g23/7g18/eg41/eg95/efffffeg",
  "17/eg23/eg196/7g12/eg29/eg23/eg16/7g467/7g23/7g11/7g17/7g689/7fffff7g137/7fffff7g77/7g",
  "17/7g17/7g23/7fffff7g667/"]

/-- Packed bitset 8 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask8 : Nat := sunMask% [
  "g28/7ffffefffff7fffff67fffff5ffff7deg40/5ffffefffffefefffffffff65g11/deg165/cdg25/effe",
  "feg11/deffeg17/dffeffeg12/dg10/cfcffffddfffddcfffefeeffffcg39/efffff7g12/dffffeg17/eg2",
  "4/dffffefffff6g11/6dffffeg29/effffff5g19/6fffffffffdffffedg13/effeg24/df6ffe7g17/5f7ff",
  "f7ffffeg32/eg20/efffffddffffddfeg11/effeg26/effeffeffdfffffcdfeffefffffeffeg23/7ff45f6",
  "fff5g16/7ff7ff77ffffddf7ff5ff6ffeg11/efffffdg18/7fffffff6fffffefffdffff55ffffeffeffeg2",
  "6/6fff7e6fff7feffefffffdfffffe7fffffff7fff5c6ffefffffffc6ffe7fffffff7ffdfdg10/7f6ffc7f",
  "effcfcffffffeffe7fffffffeffcfcg167/eg27/7fffff7fffff7fffffefffffffeg17/eg23/efffeg11/e",
  "fefffefeg21/ddcefffffefffffeffefffffdffeffffefffdfffffddfeffefffffffefffeg29/dfffffcg1",
  "4/effffefffdddg23/effff7fffff7g18/efff7ffffff7g12/efff77ffff7fffffffeg15/7fffff7g17/77",
  "efffffeg18/7ffffc6ffffdffffffeg11/eg17/6g10/c6g11/effffcg18/effffeg12/6ffffefffffcg166",
  "/5fffff7dg16/7fffff7fffff7g18/dffff7g12/dg34/7dffff7effffdg22/cg24/dg16/55ffffeg23/cg1",
  "7/47ffffdg17/77g28/effefffffefffffeffeg17/dg11/eg17/dfffffcg17/cg14/effcfffffeg173/45d",
  "g12/effffffff7ffefff7ffff5dffffd5deffeg11/eg24/5g22/67g31/7ff6ffffffffeffffffffefffff7",
  "ffeff6g11/eg26/effeg29/effefffffeff6fffffeg23/dg29/7g11/5fdg11/dfff7g29/5fffffdfdfffdf",
  "dfff5fdfffffffffdfdg309/57fffff5g16/ddf7fff7ffff55fffffff7g11/7fffff7ff5g23/dfffff5g11",
  "/55g10/ddg19/7ff45f7fffdg16/77f7fff7ffff55g13/7g11/7ffffffffcg14/7ffffffffdg11/45g10/c",
  "dg25/7fff7fffff7g13/7ff77ffff77g19/7g29/7ff77f7g14/7fffff7g30/dg23/5g11/5fffffdg17/7g2",
  "3/dg17/dfffff5g37/efffdcffffffeffffffffddg16/cfdg11/dg28/dffffdfffffdfdg15/effefffdeg2",
  "8/5g23/7g24/dffff7g12/dg10/7g12/dffffddffff5dg10/ddg21/ddfefffdfeg14/dffeffffffffdffff",
  "fdffeg20/dg32/effddffffdffeg17/"]

/-- Packed bitset 9 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask9 : Nat := sunMask% [
  "g28/7g16/77fffff7g47/7g12/efffffffff7g383/eg29/eg60/7g52/eg29/eg24/7g203/7g16/eg11/eg5",
  "3/efffffeg30/7fffff7ffffeg24/7ffffeg11/eg24/7ffffefffffefefffffffffeg11/eg215/eg25/eg2",
  "3/eg15/eg47/eg13/eg15/eg11/eg35/eg60/7g18/efff7g23/7g13/eg15/7fffff7g18/7g102/eg244/7f",
  "ffff7g77/7g71/7ffffeg113/eg71/eg17/efffffeg204/7ffff7ffffff7ffffeg11/eg47/6g53/eg11/7g",
  "89/eg462/7g23/7fffff7g28/7g29/7g11/7g66/7g119/7fffff7g16/77ffff77g52/7g78/7g11/7g257/7",
  "g23/7g53/7g187/"]

/-- Packed bitset 10 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask10 : Nat := sunMask% [
  "g28/7ffffeg11/e7g10/7feg40/7ffffefffffefefffffffff6g209/efeg12/effeg20/effeg23/efeg11/",
  "eg51/eg71/eg23/eg71/eg14/effeg26/effeg29/eg170/6g23/7fff7fffffff7ff7ffeffeg36/7fffffff",
  "7fffffeffffffff77ffffefffffeg26/6fff7effffffeg23/7fff7f6g11/7g29/6fff7ffffffeg10/7g234",
  "/eg17/eg23/eg15/eg32/eg11/effeg26/effeg11/eg50/eg45/7g18/eg23/efffffffff7fffffffeg15/7",
  "fffff7g18/7g31/6g41/6g11/7g53/eg201/7g83/7fffff7g71/7g71/7g347/7g11/7ffffeg11/eg47/77g",
  "220/7g17/7g29/7g17/7g350/7fff7g25/7ffffffff7g29/7g11/77g143/7g47/7g17/7g25/7g32/77g77/",
  "7g121/effffeffffffeg26/eg132/7g53/7g23/7g37/eg41/eg53/eg29/"]

/-- Packed bitset 11 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask11 : Nat := sunMask% [
  "g28/7ffffefffff7fffff77g12/eg45/efffffefefffffffff6g211/eg15/eg23/eg23/efeg17/eg45/eff",
  "fff7g65/eg17/6fffffeg324/7g16/7fffff77g16/eg11/eg47/7fffffefffffeg30/7efffffffffeg24/7",
  "efffeg41/e7ffffefeg219/7g25/eg17/eg23/efffeg11/efefffeg41/eg29/eg11/eg90/7fffff7g42/ef",
  "ffffffff7fffffffeg15/7fffff7g18/7g323/7g17/7fffff7g83/7g71/7g28/eg17/67g22/77g347/7g11",
  "/7ffffeg11/eg47/6g618/7g23/7g34/7g29/7g78/7g125/7g16/77g58/77g16/7fffff7g54/7g126/eg14",
  "2/7g23/7g241/"]

/-- Packed bitset 12 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask12 : Nat := sunMask% [
  "g28/7g10/7fffff77fffff7g47/7g12/efffffffff7g13/eg333/7g35/eg29/efffff6g17/eg317/6g23/7",
  "fffff77g16/eg11/eg47/7fffffefffffeg41/eg29/eg11/eg29/efffffefefffffffffeg13/eg167/eg27",
  "/7fffff7g19/eg17/eg23/eg15/efffffefeg23/eg29/eg15/efffffffefffeg35/eg49/eg10/7g18/efff",
  "7g19/efff77g12/eg15/7fffff7g17/77ffffffeg23/eg53/eg17/eg23/eg23/eg196/7fffff7g23/7g53/",
  "7g28/eg42/7g28/eg359/6g23/7ffffff7ffff7ffffff7ffffeg59/6g35/6g17/eg11/7g41/eg41/6fffff",
  "eg455/7ffffff7g23/7fffff7g28/7g29/7g11/7g66/7fffff7g70/7g42/7fffff7g16/77ffff77g52/77g",
  "16/7g60/7g11/7g23/7g90/eg105/efffffffeg28/7g53/7g23/7g187/"]

/-- Packed bitset 13 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask13 : Nat := sunMask% [
  "fffffffffeg15/5ff7ff6f67ffff65ffff776ffff57ffffd6fffffff6fed5feff77fffffff5fff7f5ff54f",
  "fff5cfffefffff6f4fffffffff65fffff76fcfedcg31/dg26/dg14/dffdffffffffdfffffdfffffdffdg20",
  "/dg17/dffdg23/ddfffffffeg16/effffcffffdfeeffddeefefffeffdg13/eefeg14/effefffefefcfcffd",
  "cfdffdffffefeecfffcg27/77g10/77ffef676feff76fff7d7fefffffff7f7fcff54fef67g20/cffdcfffe",
  "fffef6f5fcf7f4fdffdffffefefcfefcg28/df64ffff66ffff6effff6cfffff7ffdffeffdg13/eg17/64ff",
  "dff4ffdf6g17/e4ffdfeg173/7ff65f6ff75g13/67f67f7df75ffff75f67ffff67f6fffdff5feffeffffff",
  "ff65feff75fffff7fffffff67f7ffffffdffdff5f65ffffe7feffeg14/effeffffffff6ffff566ffff76fe",
  "ffeffefcfdfff4f7ffff66fffceefefffcffffeefeg14/effff4f5fffe6ffefffefefcffffffe4fef67fff",
  "f7g30/7ff7ff75ff7ffffffff7f77f7dfff7ffffff77ff75f7f7f77fff757ff7f7fffffff5ff77f5fff5fd",
  "ff7d7fff7f7ffffdfffffffff7777fff77g33/7f6fffffffefefff6fff6fef7fffff7f7feg11/6fef6f6ff",
  "f7f7fffff6fef6f7fff6f7g11/efff6f6fef6fffffffffef6fefefeg22/ddeffffeeeffffeffffffffedfe",
  "cffdcg10/dfeffefffcfefcfefeg24/dffffefffefeg20/effedcg28/76f7ff7ff7f7g13/ef7f777ffffff",
  "fefffffefffef6ff77fffff7fefffefeff76f6ff7efff7fffff7f7f6f776g10/76fefffeg23/d6ffff4f5f",
  "fffe6fffeffffff7dfff5f7fff7ffffff6ffff7fefffc66ffff7dfff7ffffff6cfff4f6g15/6f4fffcfdff",
  "ff6ffff6fffffdg156/efffffffff5fffff75feg10/e6ff7fecff5ff7ff7fffff76fffff7f5ff55eeg10/e",
  "4ff56g12/effffffefff4efff5de4ff7effff7eecg19/effffffddfff7f6f7fffff7f77ef5f655ffffffff",
  "f75ff7ff55f7fff7f7fe76g13/5fe76g15/6fffffefff5f6g12/77g315/75defffddfdffff6ff77f6ff7fc",
  "6dff7cfff7d77fff55fff7ff7dff567ffff7g12/efff76fdff5eg18/eff776effffefdffdcg18/7ff6ff7f",
  "f7ff76ffff76f6ffe6f7ffeef7fff7ffffeg17/77f7ffffffffeffefff6fffff6g10/7ef6fff6f6ffeefef",
  "ffffefffffeg24/ddfffffff5ff7ff7ff7ffffffffdff55f7fff7ffff55fffffff5ff5ff7ff77f7fff7f7f",
  "f57fdffdff5ff5g12/5f5fff5ffff77g10/ddg15/efffff6fffff7f7f5fffff6g11/cfff5f7fffffefffff",
  "7f7f7f4fef7fefefff5f7f7f6fef7f4fff5fefffffff6g15/4f6f7fffef7fefefdg165/77ffff75fffffff",
  "f7f77ffffffffdff7ffff75ffffffff7fffffdffdff7fffff5f7fffffffff7g19/7fffff75ffff75ffffff",
  "ffdffdg22/e5feff7dff5ff7fe6g11/dff7ff7f77g14/6fe7ffffffff5f7fff4fe5fecffdffcffffefff7f",
  "fff7fff5f77ff4f65fffff7feffeg20/7ff75f7ff77575ff7ff7f77f77ff777df755f7f757g13/5ffff77f",
  "ff775fff7f5ff5777ff7fffffff7ff77f7ffff5fffffff5f7577ffff7fdffddg18/7fffd57fff5575ff7f7",
  "6ff7f75ff5g11/5776ff55ffffff75ff55f6ff7f77fffffeg14/df7fffff7fffff74ff55f4ff577fff77g1",
  "8/effeffffffdfefffdcffffffeefffeecffdcfcffdfffffdfeffffdfffffffdffddfffffffdg11/cffdef",
  "cffdefffffffefffcecfedcfefefefffeffecffdeg21/755fff75ffffffff7ff7ffffffffdf755f7fff7ff",
  "fffff7f7fff5ff55f7f777fff7fffffffff5ff57f5ff7g10/7ffffff5df7f757fffffffdffddg22/ddffff",
  "fcfcg11/cffdefcffdffffffffeffdffffffffcffdcfeg17/cfffcfefffeg13/dffdcfdfffffffffeg12/"]

/-- Packed bitset 14 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask14 : Nat := sunMask% [
  "g25/dfffffeffffffff5fffff7fffffdfffffdffffffff6fffdg19/dfffcffff5dg22/dffffffffcffdcg1",
  "66/dffffffffeg29/effdg26/eg29/dffddffffdffffffffcfffcg43/eg14/dffeg11/efffffeg26/dg23/",
  "dg41/dg14/eg14/dffeffdg32/cfffffdffdg23/dg179/7g29/7fffff7ff7fffff7g35/7g71/eg15/eg13/",
  "6fffefffffffefffffeg21/ef7g221/efffffefffeg25/6fffef6g11/6fffefffffeg37/efffeg22/ddfff",
  "ffffeg14/dfffffdcg10/dffffffffefffefeg62/ddg28/7g24/eg19/efffefeff7ffffffffefffffefffe",
  "g34/7ffffffeg23/dfffffdfffffffeg17/7g17/efffcf6g17/dfffcf7g17/dg21/dg166/5ffffffffeg11",
  "/effffffff7ff7g17/7fffdfeg11/4fffeg35/effff7ffcg26/ddfffffeg11/efdff5g11/5ff7ff5df7fff",
  "ff7fffeg13/5fffeg358/5fffffdg23/7fffffdfffff5g116/efffffeg11/7g23/7g17/efffff7g71/dg20",
  "/7g12/dfffffff7fffff7ff7ff7fffff7g29/dfffdg17/dg31/dg23/7g11/7g17/5g11/dg45/dg166/7fff",
  "ff5g23/7fffff5ffffffff7g11/7fffff5g38/dfffffdffffffffdffdg23/dfffffdffdg20/7ff7ff7g14/",
  "6g17/4ffdffeg23/dffffffffdfffff7g29/5fffff7dfdg20/5df7ff5g26/dfffff5ffdg44/dffddg22/dg",
  "14/effffffff5g11/5ff7ffdffffffff7fffff6ff7ff7fffffeg14/dg17/dfffffdg35/dfffffdcg13/cff",
  "deg17/dg11/dfffffffdg11/cg41/cffdeg67/7fffff7fffdg19/dfffff5g21/dg13/dfffdg22/dfffffff",
  "fcg11/cffffffffdg20/eg23/cg23/dffdg25/"]

/-- Packed bitset 15 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask15 : Nat := sunMask% [
  "g25/7ff7ffffefffff77g18/eg25/7fffff7ff7efffffffffefffffffefffffffff67ffffffffefffeg175",
  "/eg33/dfffeg21/efeg21/efffcfdffddffffdffffefefcfffcg45/7g23/7g41/efffff7fffdffffffffdf",
  "fffeg72/dg32/5g10/6g21/dg181/6fff5g14/7f7g14/7fffff67f6g20/65fefff7g16/7ffffffdffdffff",
  "75ffffe7feffeg32/66fffffffeg20/7ffffceffeg31/effffff6ffefffefffcg207/efff7g47/6fffef7f",
  "ffeg13/efffefffeg11/efffefefeg24/efffffeeffffeg27/dfeffeg45/eg26/ddg28/7fffff7g32/eg23",
  "/efffeffff7efffffffff7fffff7g21/efffeg24/6ffffff7fffffeg28/6g30/dg23/dg10/7g183/7dg13/",
  "7ff7g44/5ffdg35/7fffff7g38/7g35/7g23/5feg17/6fffffffffdfeg12/7g319/eg11/eg27/5ffff7g30",
  "/7g25/efff7g188/dg53/7fffff7fffffdg23/dg338/5g38/7g17/dg11/7g19/7g12/dffffffffdffdg35/",
  "7feg56/edg13/eg20/75g194/efffff5ff5g17/dg20/7g44/5g37/effffdg13/dffdg18/dg19/dg11/dffd",
  "eg17/dedfeg14/eefffeg28/5g68/7ff5g16/7ffffffddfff75g11/ddg31/cg11/dg53/dg26/dg25/"]

/-- Packed bitset 16 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask16 : Nat := sunMask% [
  "g25/7ff7g11/7g18/6g31/7fffeg28/7g44/dg53/dg11/dg41/dg134/dffffffffdfffdg71/7g100/df65f",
  "fffeg60/5ffdfffffff7g17/e7ffdg181/7fff7g13/eg17/67ffff67g22/67g35/7ff7fffff7feg17/eg17",
  "/67g15/eg12/67ffffeg41/6g23/7g35/7fffff77ff7g11/7g20/7fff7g19/5fff7g12/7fff7g17/77g41/",
  "eg17/6g37/7fffff7fffef7fff6g71/eg112/dg29/76f7ff7g54/7g11/6g358/77g16/7g44/5fff7g31/7f",
  "f7fffff7g30/dfffff7f7g15/7g19/7fff7g19/5fff7g40/7g318/deg11/efffff6ffffeg12/7fff77g35/",
  "6g24/efff76fffffffdg179/5g53/7fffff7ffdffdffdg29/7g11/dg30/7f5g35/7fff7g13/5fffffffff7",
  "f5fff5g25/7fff7fffff7fffffdg172/5g38/7g29/7g32/5ffffffffdffdg25/efffdff5ff7feg48/5ffff",
  "f5ffdg13/eg18/7ff7fffff7g169/7g23/7fff7g38/7g22/7g18/7ff5f7fff7g19/eg15/dg13/edffdeg12",
  "/eg24/dg34/eg10/effffffeg102/7fff7g29/7g11/dg43/dffdg50/dg52/"]

/-- Packed bitset 17 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask17 : Nat := sunMask% [
  "g40/7g59/7g239/dfffffdg56/dffdcffffdg12/dg47/7fffff7g17/7fffffdg29/dg17/dg46/dffdg26/d",
  "fffffdg32/dfffffdffdg23/dg205/7fff7fffff7f67ffff67g22/6g12/7g32/7g31/6fffff6fffff77g15",
  "/4f7ffff67ffffeg34/5f5fffeg24/7g240/7fffff7g11/7g63/dfffffeeg17/efffdcg10/dfeg10/cg60/",
  "efffddg28/7eg28/77g17/eg23/7ffff7eg60/7g12/7g15/7f7g10/7ffff7g17/7g11/7f7g28/7g203/eff",
  "f7g18/7fffffdg12/e5g28/effffdfffffeffff7fedg27/dfffffeg11/effff55g10/5fffff55fffff7fff",
  "ffeg378/eg11/6g11/7fff7fffffdfffff5g38/dff5g19/eg192/dfffff7g14/7g32/7fffff7ffdffdffdf",
  "f7ff7g14/dg20/ddg31/dfffff7g29/7fff7g25/dg33/7g11/dg172/5g23/7fffff5ffffffff7g56/dffff",
  "fdffffffffdffdg25/efffdffdffffeg15/7ff7g35/5ffdffdffdg20/dg14/7feg177/5ffdfffff7ffffff",
  "ff5g14/7ff5g20/7g20/dg17/dfffffdg194/7g17/7fff7fffffff7fffffffffdg23/7f7g21/dfffff7g35",
  "/dfffffefdg11/dfffeffffdg24/cg19/dfffdg48/"]

/-- Packed bitset 18 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask18 : Nat := sunMask% [
  "f7g10/dfffddg11/9f3ffffffff5fffff7fffffdfdfff5ffffffff3fffbf7ff7g13/dffffddfff5df3ffff",
  "dfffddffffffdfffdfffffffdbffdg151/efff7g11/dbffff5dfffffff3fffbffffffeg11/e6ff5feafff9",
  "faff7bg12/e2g16/eafffffefffaeaffddffffdff6ffffefffdafffffffeg35/eg11/bfffffafffffbffff",
  "fafffffag23/afffffafffffbfffffeg11/bfffffag32/dg11/bg14/7ffdffeff9g11/bfffffbg17/bffff",
  "fdff6fffffeffbg14/6g206/7fffff7fe7ff7ff7fffff7ff7fe7g10/efff7ffffffff7g16/eg12/7ff7g13",
  "/e6fffeg18/effffff7g15/effffffe6fffeeefffff6ffffe6g16/effffef7fffee6fffffefffeffffffeg",
  "168/7g29/efffffeffffffff7fffff7ff6ff7ff6fffff6fffff6fffff7ff7ff6ff7ffffffff7ff7g14/eg1",
  "7/eg11/eg10/dfff99ffffbbcffff9g10/dddfffdcfbfffbdbff9feffffffaffbafeg11/bffbfcffffcfff",
  "fffdafffffaff9eg13/bffbfcbffdag10/7fffffffdfff99ffffffdffff9fbg10/efffbeffff7fdbff9fff",
  "fffffafffaeaff3ffffffffaffffffff98faff58caffffdffffdfbffdddfffddeeff7ffffffeg23/ddffff",
  "9effffbeffffag13/3g10/cffff9fafffae2fffff7ffffcffff8cffffcf6g10/dffff8faffffdffffde2ff",
  "fffffffbg162/dfffdfdfffbg11/bbfeffffefff7ff7fffff2ff3ef2fff9f7ff7feaffbbf7ff7fc2fffcg1",
  "2/c6fffffeffdcefffdcfffffcf3ff7feaff9bg10/7fffffffdfff99ffff9defffffeffffeffff5dg10/5f",
  "ffff1fcffff9ffff3affff3fffffffdffff9ffffffdfffd9g17/eg173/eg12/dfffffcffff9fbffbffffff",
  "fcg10/bfaffffdffffdffffffeaffbbffffffcefffefffffffbfffafffffffbffbaeafffceffffcg18/eg1",
  "5/9fdfff1fefffffefffbg11/3fffffdfdfff1fefffffffffbfefff3g13/efffbfffff5g19/efffffefffb",
  "g14/6g22/effffff6g10/effffff7ffffe7g11/efffff6g10/efffffeffffff6g11/eg17/6fffffeg22/dg",
  "16/df3g35/3fffbf3fffff7ffffd3fffffffff9f3fffbf3ffffdbfffdfbfffffffffdffffffdg12/6fffeg",
  "17/9fffffbf3g17/3fffffafffef3fffbfffffbg13/2fff8fffffffafff8fffffffbfffag11/cf2fffffef",
  "ffeg162/dfffffffff1fdg17/dfff5fffff5fffffffd7g11/3fffff7g14/bffbff7fffffbg11/dfdfffdff",
  "ffffffbff9ffffffff7g10/dfffdfdfffdfdfffffeeffbfffffffdfff3ff7ff5g14/6ff3feeffbfffffffd",
  "6ff5fcfff9ffeff7fdfffbg11/dffffffff6ff3fcfff9fffffffeeff7eg10/dfdfff7ddffffdfefffeffff",
  "ffcfffdcffff5ffffffffeffffffff7feeg10/ceff5deg17/dffffcffffffcffffcefffffdfffdg19/dfff",
  "d9dfff5ddffffdf6ffffffff5ffffffffbff5fd7ff5ffffffff3ff7bf2ff7ff7ff7ffafffbg10/dfdbffff",
  "ffffdffbffdddfffddf6g16/eefffeg10/9fdfffdfcffffdfffffffeffdcfffffffbfffbcbffffcg10/bfb",
  "ffbbg19/afffbdfffbffaff98ebffffcfffdcfaffffeaff9afffffff7g15/9fffff9fffffff7fffbg13/7g",
  "11/3fffbf7fffbfffffbg17/df3fffbfffffffbfffffffffdfffffff3g16/efff7g11/dfffffffcg12/eff",
  "ffcfff5g13/cffffffaff3ffaffffffff7ffbff3g13/dbffbg19/eeffbfdfff9fffffff"]

/-- Packed bitset 19 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask19 : Nat := sunMask% [
  "g31/bg14/7g53/7g368/eg11/bg11/bg35/bg11/bfffffeg62/bg20/eg71/6g206/7fffff7ff7g41/7g29/",
  "7ff7g14/6fffeg25/7g23/6g17/7g23/7g11/efffeg229/7fffff7g11/7fffff7g65/eg15/bg31/bfffbg3",
  "1/bg23/affbg24/ag10/7g42/effff7g23/7g23/7g26/efffffffffeg55/3g23/3fffff7g33/bg23/bg184",
  "/bbg10/7ff7fffff2ff7ef2g11/bffbbfffffff3g23/efffeg13/7ff7ffaffbbg23/bg17/eg65/bg376/3g",
  "11/7g17/3g17/bg50/6g29/6g41/7g23/7g11/eg17/efffffeg41/3g41/3fffff7fffffbg23/bfffffbg59",
  "/bg17/bfffffbfffffbfffbg19/bg11/bfffbg11/bg220/7fffff7g20/7fffff7g65/7g44/3fffff7g23/b",
  "ffffffff7ffffffffbfffff7g26/6ff7fffffbg11/7g47/7g236/efffeg31/efffeg34/bg20/bfffbffffb",
  "ffaffbafbg11/efffffaffbafffffff7g29/7fffbg25/3fffbg11/bg19/3fffbfffffffbg17/7g20/7g101",
  "/bg20/eg16/"]

/-- Packed bitset 20 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask20 : Nat := sunMask% [
  "g31/7ffffffff7fffff7g20/7g32/7g368/eg29/efffffeg59/eg65/eg71/6g206/7fffff7ff7g11/7g29/",
  "7g29/7ff7g60/efffffff6fffefffffffefffff6g23/7g251/7g11/7g11/7g125/efffefeg21/eg41/eg53",
  "/effff7g14/efffefeff7ffffffffefffffffffeffff7g26/eff7ffffffeg55/7g17/efffff6g21/eg31/e",
  "g197/effffffff7ff7g11/6fffff7fffffeg11/6fffeg37/7ff7ffeg45/effff7g11/7fffff7g12/effff7",
  "g401/7g11/7g116/6g17/7g23/7g23/7g29/eg47/7g35/7fffff7fffff7fffff7g11/7g77/7g17/7g11/7g",
  "23/7g224/7g23/7fffff7ffffffff7g11/7fffff7g110/7ff7ff7g14/6g17/6g41/6ff7g35/7g29/7g272/",
  "efffeg85/efffffefffeg37/7g29/7fffff7g29/7g83/eg29/eg59/eg16/"]

/-- Packed bitset 21 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask21 : Nat := sunMask% [
  "g319/7g23/7fffffffffdg53/dg220/dfffffdg41/dff7g230/7fffff7fe7ff7ff7fffff7ff7g17/7fffff",
  "fff7g32/7g37/effffff7g15/effffffe7ffffeffffff7g22/effffff7fffeg18/eg234/7g11/7fffff7g1",
  "1/7g63/dffffffeg15/dfffffdcg10/dg12/eg60/efffdeg48/effffeffff7g18/eg28/7eg35/eg55/7g47",
  "/7g232/efff7g11/7efffffdf7ff7g13/e7g17/7g10/efffdcfffffeffff7feg28/dg12/effffeffff5dg1",
  "0/5fffff5feffffdffff7eg28/ddg17/eg336/eg21/7fffffdfffff5g61/eg198/7g35/7g11/7fffff7g17",
  "/7g99/eg65/eg11/eg196/5fffff5ffffffff7g56/dfffffdg11/dg53/7ff7g17/7ff7g17/5fefffdg23/d",
  "g11/7feg63/7g17/7g17/7g72/dg13/7ffffffff5g14/7ff5ffffffff7ff7ffffffff7ff7g17/dg18/dfff",
  "fdg180/dg13/7g17/7g11/7fffff7g51/dg70/5g23/7g11/7fffff7g47/dfffffff"]

/-- Packed bitset 22 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask22 : Nat := sunMask% [
  "g16/dg12/bfbg20/dfffffdffffffffbfffbg23/dffffddg22/dffffffffbffdg182/3fffbg19/7fffffbf",
  "ff9g49/bg11/7fffffffffbg43/eg11/bg11/bfffffag29/afffffeg11/eg17/ag44/bg23/9g41/dff7g23",
  "/7g206/7fffff7ff7ff7ffffffff7ff7g17/7ffffffff7g29/7ff7g44/7g23/6fffffefffff6fffff7g23/",
  "7g221/efffffeg14/7ff6ff7ff6fffff6fffff7fffff7fffff7g11/7ff7g14/eg17/eg26/9g12/bg10/ddf",
  "fffddfbfffbffff9ffffffffafffag13/bffbg14/eg32/dag22/9g12/bg16/beffff7fffff9ffffffffeff",
  "feffff7ffffffffbffffffffb9fbff59feg11/bffddffffdffefffffffffeg35/bg19/3g23/7fffff7g242",
  "/bbfeffffffff7ffffffff2ff3ef3fffdg13/7ff7ff3g17/7g14/dcfffffff7ff7ffaffbbg41/effffddg1",
  "0/dfffffdffffff9fffffeg29/9g17/eg223/eg59/eg44/bg29/3g11/3g11/bfffff7g17/bg366/bfbg17/",
  "bfffffbfffffbfffbg19/bg248/5g50/bffffffffbg11/dg14/bffdg23/dg29/3ff7g38/5g29/dffffffff",
  "6ff7fffff9g23/dg14/efffeg11/effff5ffffffffeg26/5g374/7g17/7g11/3fffbf7g51/dfffffff7g32",
  "/dg29/7g20/aff3g35/bg20/effffffff9fffffff"]

/-- Packed bitset 23 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask23 : Nat := sunMask% [
  "64c4466fcf46ffffff6fcf4ef4d56feccecf6dc446g12/6fc6c666c4f766eee76fcf677fdff774c4f6f6f4",
  "46ffffff64f446efccfe75d55764c44fffffff6cf44ee4cfc6eccfcfefefcfffffffefcfcfeccfcfeeffcf",
  "eccfeg19/eecfffeccfcfefcffffddfffeccfcffccfeffffffffcefcfeccfffffffffeeefefeccfffecfff",
  "feccfcffeccccefdfdcg12/eccfcffddfddecccccg12/eecfedeefefdffdfddefceedffffffeccccffcfce",
  "fffffffecccccfcccfcecccdcedcdccecdfccecffcceccfcd65ccc5g12/67eeef65c5cfedcedd65c4ccg12",
  "/67c6e467c4f565cdc4ffffff75dff56ff6effdccccffffff75c4c46dc4ff65c5c465c4c465cccc6df4cce",
  "5efc476c4c5ffcfc4fffffff7eee7f6ffeffddfdfeeccccg13/6c6c466c4f5ffffff6fc6f575d5ff75d5f7",
  "f4c4c4ffffff64d4c6ecccfc64c4c464c4cce4c4ccfff7ffe4dfc466d44f6fff4g13/64c55ffccfcffcc44",
  "g13/77d75f66c5ff64cc4fefc76fffffff66e6fff4c44fffffff64c64f6fc4ff74f44f64ef4f64c44f6cf4",
  "4feccfcff5c44c6fcffcffffff65fc4c65c55fefcefc65c44cg12/67f7cc67e4ff6dce4cefc66d75d5fd65",
  "ccfef5c44cg12/65cffc65c44c65c44cf5c44c6df64ce5cffd64cc45ffcf46ffffff67cf4466ff6fedeeec",
  "ffcc64g12/66ee4466ccf7f5cc546fce6775fdf564ecfff4ce46ffffff64cc4474ccf464cc4475dd5f66cc",
  "4c6cfffce4cfd464d5466fdf46ffffff75dd4664d54feeffee66f766g12/66f746e6dff774dd466fd7777f",
  "fff764fdc6fcddeeffffff6cf56664d5f664d5f66fd56664d54e6cf54ef4ffc674c4c47fdfd5ffffff75cc",
  "ecfdcdcfffceccf4c4c4g12/77cfe4ffffff74dcf47fc6f57dd5f576c5d6f4f5c4ffffff7dd5f574c4f4f4",
  "c4c47fe6ef76eeef7cf4ccf4ffc5eccfccefdffcffffffefeeeeeccdcfeccecffeccfcg12/eedeccfeccfd",
  "eccdccefceeffdddfdfffffffccefcfffffffdddfdecccfceecccceeccccedccccedfccceccfccf6e766ff",
  "ef66fffffff7ee66f6e77ffeeeeeg25/6e6fff6ee6effef67f7f7f7f6e6e6f6e666fffffff6e666f6e6f6f",
  "7e66ff6f7f6f6e66ffefeeef6eff664cff66fcff6ffffff6dcff664dffffccfff64eff6g13/6dff766cff7",
  "64cff67fcfff7ffff7fffffff4cff6ffffff64cff666eff6f4eff6ffffff64cfffffffffefdff675d5d57f",
  "dff5ffffff75ddd57dd5dffddfdd77f7f7g12/77d7f7f7d5f7f5ddd57fd7f575d5f575d5d7fdfdddffffff",
  "f5f5d575f5f5ffffff75d5d575d5fd7ff5ddf5dfd5ecdccc6fdf46ffffff75fd5564d54ffcdecc66d464g1",
  "2/77d755ffffff64dc566fd665ffffff64ffc6ffdcccffffffecdccc76f6ff66f66ee4d44f64d44c6cf46f",
  "e4dfc4f4c45fffcf5ffffffff7ccfff4c5dffecedff6e6g21/7fffff6ee7ffff77ff5d7fff4c4fff4c45ff",
  "ffffff4c45ffccefffcc45ff4c45ff5c55ffffffff4cfdg146/4f4c4ffdf55fffffffdec4ffccdcffccecc",
  "f4c444g13/6e666f6c4f5f4cf6fffe667f7f7f7f4c4e6fcccccfffffff4d4f4f4c4f4f4cf74f4cc45f4c44",
  "efffffff4cfc464e6446fcf4fffffff65cc44eccdcfeeeefe6fc444g12/77df5567c4f564cd446fee65f5d",
  "5f564c4c6f4e444ffffff64c444ffffff66cc4466e66664e44c6cf44cf6efe6g144/7fd75fffcf5g13/64c",
  "54fedcecff6e6g14/67c64fffffff64cc4ffff77ff5ddff64c4cffce44fffffff76c44f64c4ffe4fc4f64c",
  "44f66ee6f6cf4cfe4dfcfecffcdefdff5ffffff75dfc564dfcfffdfdd64dffdg12/6edfef66dff564dfc5f",
  "fdff575dff564dfc7f4dfc5ffffff6cdfc5g12/64dfcfeddfcd6cffcdefdfc5ffd555ffdf55ffffffffddf",
  "dffd55fffdfffffd5f5g14/d755ffd5f5ffff77ffd775fff5f5ffdddfffd555ffffffffdf57ffd5fdffd55",
  "5ffdf55ffd55dfff55dffffd575f5577fff57ffffff75fd57fffffffdffdf75f55g14/7f7dffffdff7dfd5",
  "77fff77fdfdfffffffff5f5f7fffffffdfddf75f5f7f7f557fdfddf75f55f7df75fffffdf66dc446fcf44f",
  "fffff6ddc4464cd4feccecc64fc45g12/66cec4ffffff64fc44ffeeef75ddf564cccffcdccfffffffe4dfc",
  "464ccff64dd4464cd4464cdfcffffffefefe665c5546fef66ffffff65cc44f5d55ffddfdd65cf44g12/67c",
  "64467c4f565dc446fcf6575d5fd65c6c6f5d444ffffff6dc444fdcff5ffffff67c44fe7e6fe6ff44de5cfc",
  "464f5466fcf46fffffffdfcee65c54feccede64c44g13/eecece66e6ff64ec46efc66f75dg10/4c466ffff",
  "ff75d55764c4f666e66f64c44664cf6e6df44efccfc6f7d5556fff66ffffff65dc44ffffffecdfcce4d4c4",
  "g12/eedefdf6d4f564dc446fde6575d5f564f4c6f4d444ffffff75d555f4dcf464f44ff4de4cffffffecff",
  "4cffffff77f7776ffff4ffffff7ffd55ffffffeeffeeg18/66ff44eefcfd77fd556ff66777f5fff6f4cff6",
  "f446g12/66f4f466f4546ff44466f44c6ef44ce6ffe666cf5f6fcf4fffffff65cf4f64c74feccfeff4c55g",
  "13/66c74f66c5ff7fcd4fefcfef7fd5fff4c5cff4c74g13/eccdff6ff54f75f55f66e7efffffffe4cfcf"]

/-- Packed bitset 24 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask24 : Nat := sunMask% [
  "64c4466fcf46ffffff6fcf46f4c54feccecf64c446g12/6fc64666c4f766ee676fcf677fdff764c4f6f4f4",
  "46ffffff64f446efccfe75d55764c44fffffff6cf44ee4cfc6eccfcfefcfcfffffffedcfcfeccfcfecffcf",
  "eccfcg19/eecfffeccfcfefcffffddfffeccfcffccfcfffffffeccfcfeccfffffffffeeefefeccfffecfff",
  "feccfcffcccccefcfccg12/eccdcffddfddecccccg12/eecfcdeefcfdfdddddefceedffffffeccccffcfcc",
  "fffffffecccccfcccfceccccceccccceccfccecffcceccfcd65c4c4g12/67eeef65c5cfedcecd65c4c4g12",
  "/67c6c467c4f565ccc4ffffff75dff56ff6effdccccffffff65c4c465c4ff65c4c465c4c465c4cc6df4cce",
  "5cfc464c4c4ffcfc4fffffff7eee7f6ffeffddfddecccccg13/6c6c466c4f5ffffff6fc6f575d5ff75d5d7",
  "f4c4c4ffffff64c4c4ecccfc64c4c464c4c464c4ccfff7ffe4cfc464c44f6fff4g13/64c54ffccfcff4c44",
  "g13/77d75f66c4ff64cc4f6fc66fffffff66e6fff4c44fffffff64c44f6fc4ff64f44f64cf4f64c44f6cf4",
  "4feccfcff5c44c6fcffcffffff65fc4c65c54fefcefc65c44cg12/67f64c67c4fd65cc4c6fc66d75d5fd65",
  "c4fef5c44cg12/65cffc65c44c65c44cf5c44c6df44ce5cffd64cc456fcf44ffffff65cf4466ef6feccecc",
  "ffcc44g12/66ce4466ccf5f4cc446fce6575ddf564ccfff4cc44ffffff64cc4464ccf464cc4475dd5f64cc",
  "4c6cfffce4cfc464d5466fdf46ffffff65dd4664d54feeffee66f766g12/66f74666dff764dd466fd7677f",
  "fff764f5c6fcddceffffff64f54664d5f664d5f66fd54664d54e6cf54ef4dfc674c4c47fdfd5ffffff75cc",
  "c4fccdcfffcecc74c4c4g12/76cfc4ffffff74ccf47fc6e575d5f574c4c6f4f4c4ffffff75d5f574c4f4f4",
  "c4c47fe6ef76e6ef7cf4ccf4ffc5eccfccefcffcffffffefeeeeeccdcfeccecfecccfcg12/eececcfeccfd",
  "ecccccefceeffdddfdfffffffcccfcfffffffdddfdecccfcecccccecccccecccccecfccceccfccf6e666ff",
  "ef66fffffff7ee66f6e76ffeeeeeg25/6e6f7f6ee66ffef67f7f7f7f6e6e6f6e666fffffff6e666f6e6f6f",
  "6e66ff6f6f6f6e66ffefeeef6eff664cff66fcff6ffffff65cff664cfffeccfff64cff6g13/6cff766cff7",
  "64cff66fcfff77fff7fffffff4cff6ffffff64cff666eff6f4cff6ffffff64cfffffffffefcff675d5d57f",
  "dfd5ffffff75ddd575d5dffddfdd77f7f7g12/77d7f5f7d5f575ddd57fd7f575d5f575d5d7fdfdddffffff",
  "75f5d575d5f5ffffff75d5d575d5dd7df5ddf5dfd5ecdccc6fdf44ffffff75fd5564d54fecdecc64d444g1",
  "2/77d755ffffff64dc446fd665ffffff64dfc6ffdcccffffffecdccc66f6ff66f66664d44f64d44c6cf44f",
  "e4dfc4f4c45fffcf5ffffffff5ccfff4c55ffccedff6e6g21/7fffff6ee7fffd77ff5d5fff4c4dff4c45ff",
  "ffffff4c45ffcccfff4c45ff4c45ff4c45ffffffff4cfdg146/4f444ffdf55fffffff5cc4ffccdcffccecc",
  "f4c444g13/6e666f6c4f5f4cc4fffe667f7f7f7f4c4c6fcccccfffffff4c4f4f4c4f4f4cf44f4c445f4c44",
  "cfffffff4cfc464c4446fcf4fffffff65cc44eccdcfeeeeee6fc444g12/77d75566c4f564cc446fc66575d",
  "5f564c4c6f4c444ffffff64c444ffffff64c44466e66664c44c6cf44ce6efe6g144/7fd55fffcf4g13/64c",
  "54feccecff6e6g14/66c64fffffff64cc4ffff77f75d5ff64c4cff4c44fffffff64c44f64c4ff64f44f64c",
  "44f66e66f6cf44fe4cfcfecffcd6fdff5ffffff65dfc564dfcfffdfdd64dff5g12/66dfcf66dff564dfc5f",
  "fdff575dff564dfc7f4dfc5ffffff64dfc5g12/64dfcfecdfcd6cffcdefdfc5ffd555ffdf55ffffffffddf",
  "dffd55fffdfffffd5f5g14/d755ffd5f5ffff77ffd775ffd5f5ffd5d7ffd555ffffffffdf55ffd5f5ffd55",
  "5ffdf55ffd55dfff55dffdfd575f5577fff57ffffff75fd57fffffffdffdf75f557g13/7f75ffffdff75fd",
  "577fff77fdfdfffffffff5f5f7fffffffdfddf75f5f775f557fdfddf75f55f7df55fffffdf64cc446fcf44",
  "ffffff65cc4464cd4feccecc64fc45g12/66ce44ffffff64fc44efeeef75ddf564cccffccccfffffff64cf",
  "4464ccff64cc4464cc4464ccfcffffffefefe665c4446fef66ffffff65cc44f5d55ffddfdd65cf44g12/67",
  "c64467c4f565cc446fcf6575d5f565c4c6f5c444ffffff65c444f5cff5ffffff65c44f67e6fe6ff44de5cf",
  "c464c4466fcf46ffffffedfcce64c54feccece64c44g13/eecece66e6f764cc466fc66f75dff7fffffff4c",
  "446ffffff75d55764c4f666e66f64c44664cf4e6cf44ef4cfc675d5556fff66ffffff65dc44ffffffecdfc",
  "c64d444g12/eedefdf6d4f564dc446fd66575d5f564d4c6f4d444ffffff75d555f4d4f464f44ff4d444fff",
  "fff6cff4cffffff77f7776ffff4ffffff77fd55ffffffeeffeeg18/66ff44eefcfd77fd556ff66577f5fff",
  "6f4cff6f444g12/66f4f466f4446ff44466f44c6ef44ce6ffe664cf4f6fcf4fffffff65cf4f64c54feccfc",
  "ff4c54g13/66c74f66c5ff6fcd4fefcfef7fd5fff4c5cff4c54g13/eccdff6ff54f75d55f66e76fffffffe",
  "4cfcf"]

/-- Packed bitset 25 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask25 : Nat := sunMask% [
  "g22/5ef6f77ffefeffffff5g16/6d6fffffff7fff7g11/7f7f7f7g15/efefffefefffffff6f67ffffffffe",
  "fefffeffdg170/eg33/dfffeg20/eeffdg22/cfcffffdfeffddcfefffcfffffffeg37/efff7g19/7ffffff",
  "fff7g37/eg17/6dff7feg33/7feg35/edg13/6ffeg26/6ffeg21/6ffdffffffff7ffdg25/7ff5g26/7ff75",
  "ff6f7ff7g18/7f7g14/effeff6ff4ffffffdfe6ff7ffffe5ffefeffffffdg19/efffdg35/dg49/efffffef",
  "ffdfffffdfffffdg31/67ff76feffffeffeffffff77g12/7fff5dfffefffffff57ffff7ffffff76g16/6ff",
  "e7cfffcf4ffffdff7ff7ff7ffddfefffff7ffd7g19/7fddf77f5fffffffef7g20/def7ffff77fff6fff7f7",
  "fffffff7fdd6g15/dfefffdfefffffffff5f7g13/7fff6g18/77fffefffffffffefff7fff7g12/7ffff6ff",
  "ffff77fff67ffff77ff7ff76f7feg12/7ff7ff77fff6g12/7ffefffefefff6fff7g18/effefffeffffeefe",
  "g23/edffefeg11/eg29/dfdffffffefffdfeefcdfffffddfffffffeffdg20/7ff7ffff77ffeg29/6f7g13/",
  "7fff7f7f6f7f7g16/77f7f7f7g13/6ff7ffefffffefff7g18/6ffffff6fffffeg34/67ffff7g29/7g23/7g",
  "35/7ffddf7ff5ffffffff7ffff7g15/7f7g11/77g12/7f5d7g15/7f777f7fffffffff7f5d57ff5fdg11/7g",
  "19/7ff75f7fffffffffef7ff77g25/7fff7fffff7fffffff7ffd7g17/cf7g11/7ff7ff7ff5dg31/7fefff7",
  "f5g33/7g23/7f5g17/d7g20/7f55ffffffff7ffdg311/74fffdfffffeg24/75fff6fffffff5fffef7fff5f",
  "7fff4f6g33/676fffffffffeg177/ef5ffeffeg20/7ff6ffffffff77fffffff7ffffffff6ef5g14/7ff4ff",
  "effcffeffffffff5g11/eg31/dg83/dg23/dg11/dg27/77g34/7fffffff7fff7f7fff5f7g22/77g10/dg24",
  "/7g18/77fd57g16/dg25/7ffff77ffff7fffdg23/dfff7f5f7fffffffffddf77f55g11/dg29/7fefffff7f",
  "ff77g24/6ffff7ffffff7g23/effff76g15/77g17/7g27/77g12/7g29/77ffff7fffffffff7f7g15/777ff",
  "fff7fffffffff77ffff7g44/efffff77ff5g17/dff7f7fff7ffffefffff7g23/7ff5ff67f5ffffffffe6f5",
  "5f77ff7ffffffffeffdg19/effffcffffffeefffeffffdg16/efdg11/dg33/dfffffdfdeffffffefeg42/5",
  "g43/77fff56ffff777fffff7g22/67fff4efffffefff54fffffdfffffff7fffeg18/efffdffeffffefffff",
  "ffffdg31/effffffffdfffefddg25/efffdg20/effdf"]

/-- Packed bitset 26 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask26 : Nat := sunMask% [
  "g27/77ffffeg23/7g53/eg11/67g222/dfffeg47/cfcffffdfffffdcfffffcg45/eg71/eg17/6dffffeg72",
  "/dg43/6g27/dg40/dg30/dg46/efffffdg17/edffffeg26/efffdg91/efffdfffffdg37/effffeffffffef",
  "ffffffff7g31/7g29/6fff7dfffdfcffffdfffff7fffffddg36/7ff7g38/7ffffffff7g29/dfffffdg11/7",
  "g91/efffffffff7g23/7fffffffeg15/eg32/eg11/effeg24/dffffeg11/eg29/dfdg10/dffffeffffffdd",
  "g40/7g52/7g48/7g31/eg53/7g95/7ff5g29/7g47/7ff7g14/7fdfff5g54/7g66/dg16/7fffff5dg39/5g7",
  "7/d7g22/55g328/dg30/7dfffeg11/eg47/77g478/77g52/5g24/7g11/dg65/dg31/7ffffffffdg29/5g12",
  "/dg85/7g11/7g45/7g47/7g76/77g16/77ffff7g176/effffcffffffefffffffffdg16/efdg45/dfffffdf",
  "dg101/dg41/dg10/5ffffffdg30/efffdg95/dg25/"]

/-- Packed bitset 27 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask27 : Nat := sunMask% [
  "g27/77ffffeg23/6g53/eg11/e7g226/eg47/cfcg10/dffffffcg45/eg23/7g47/eg17/6dffffeg116/6g6",
  "8/5g77/efffff4g17/e5ffffeg30/dg91/efffffffffdg37/effffeg78/6fff7efffdfcffffdg11/ddg34/",
  "dg12/eg30/7ffffeg35/efffdfefffffffff7g53/eg25/eg11/efffffffff7g23/7g23/eg71/efffffeg54",
  "/dffffedfffffddg174/eg47/eg35/7g62/dff7ff5ffffffff7g20/7g47/7ff7g20/5g54/7g83/7g46/5g7",
  "8/7g22/55g324/efffdfffffeg29/efffffffdfffffffff5g41/7g11/eg182/eg23/7g11/7g35/7g212/77",
  "g52/5g24/7g77/dg25/7g14/dg29/dg12/dg127/7g15/7g46/7g77/7g17/7fffff7g181/cg11/eg75/dg98",
  "/7ffffdg36/7ffffdeg16/dg34/dg17/dg77/dg25/"]

/-- Packed bitset 28 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask28 : Nat := sunMask% [
  "g27/77ffffeffffff7g16/6f7fffffff7g15/7f7f7f7g15/eg15/7f67ffffffffefeg215/eg21/eg27/cff",
  "ffdfffffdffffffcg45/eg23/7g71/eg116/eg27/dg74/6f7g21/7g35/6fffffffe7ffefeg30/dg85/eg15",
  "/dfffffdg84/5g30/6fff7cfffff4ffffdff7ff7fffffddfefffff7g25/ddg12/ef7g23/7ffff77fff6g13",
  "/7fff6g15/dfefffffefffffffff7f7g51/efff7fff7g17/6fffffff7fff6fffffffff7fff6f7feg39/eff",
  "fffffff7fff7g61/efeg41/dfdg10/dffefeffffffdg44/eg29/eg23/eg47/efffffeg169/dff7ff5fffff",
  "fff7ffff7g15/7f7g11/7g17/7g15/7f777g19/5g13/7g37/7ff77g25/7fff7g13/7fff7g17/df7g11/7ff",
  "7g46/5g33/7g23/7f7g17/d7g22/55g324/dfffdfffffeg25/7fff6fffffff7fffffffff5f7fff6f6g33/e",
  "f6fffffffffeg182/eg23/7ff6ffffffff77g16/6ff7g14/7ff6ffefffffeffffffff7g11/eg179/77g34/",
  "7fffffff7fffffffff7f7g22/77g35/7g21/dg44/7ffff7fffffffffdg27/7fff7g10/dg47/7feg35/eg11",
  "/7g29/6g15/7g325/effffcffffffeefffeg69/dffffffffeffffffefeg86/77fff5ffffff77g29/7fffdg",
  "10/57fffffdfffffff7g44/dg77/dg25/"]

/-- Packed bitset 29 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask29 : Nat := sunMask% [
  "g27/77ffffeffffff5g17/deg27/7g17/efffffffefffffffff67g17/dg204/dfffeg47/dfcffffdffffdd",
  "ffffffcg45/eg71/eg17/6dffffeg72/dg43/6g27/dg115/efffffeg20/efffffeg26/efffdg85/effffff",
  "fffdfffffdg37/6fff7efffffffffeg20/7fff5dfffeg38/6ffe7dfffdfcffffdfffff7fffffddg10/dg23",
  "/df7ff5g38/7g20/dg17/dfffffdg11/5g53/eg37/efffffffff7fffff7feg23/eg15/eg72/dffffeg41/d",
  "fdg10/dffffeffffffddg10/dg23/7fffff7g52/7g29/7g18/7g31/6g147/df7ff5ffffffff7g51/dg16/7",
  "ff7g14/5fffff5g36/7dg16/7g47/dg18/dg16/7g46/5g59/5g17/d7g22/55g324/dfffdfffffeg25/dfff",
  "eg17/5g233/dg77/dfffffdg11/dg191/77g52/7g24/7g11/dg91/7g14/dg29/5g11/ddg17/dg31/eg35/7",
  "g11/7g23/efffff6g15/7g47/7g58/7g17/77g16/77ffff7g50/7fff5g17/dg19/7g23/7fffff6g15/5g37",
  "/effffcffffffeffffeg23/dg11/dg33/dfffffdfdfffffffffeg91/dg41/dg10/5ffffffdg130/dg25/"]

/-- Packed bitset 30 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask30 : Nat := sunMask% [
  "g28/7ffffeg23/6f7fef6fff7feg13/7f6f6f7fff777g15/efffffffff6ff7ffffffffef6g215/effffffd",
  "dg41/effffdfffffdffffffcg11/dg37/7g21/7g34/ddg25/7ffd6fffffdg52/dg18/7g18/7fffff77fff7",
  "fffff5g19/7ffdg52/7fffeffffffff5g22/7fffffcg15/7fffffff75g16/cfffffffff6fffffffc5ffef6",
  "fffeg26/dcg11/eg30/efffdeg11/dg24/efffffefffffffffdffffffdg30/effffeffffffeg32/dfffffd",
  "55ffffff7ffdf5g10/dg13/7ffdf677ff5ff7g10/7ffffef7fff7g21/dfeg11/ef7g28/77ffd6g13/7fffe",
  "g21/dfe7ffffffff7f7ffffff7ff7feg29/cfffffffffefeffffd7g17/6fffffffffef6fffffffffdf5fef",
  "7f6fffff7g19/effdg10/efffff7fffffff5g57/efffefcfffffdddfffffffffdfdg31/effdffefedffffc",
  "dg44/eg29/eg23/eg47/efffffeg169/ddd7ff5ffffffff7g20/7f7g11/7ffffff7ff7fff7fff7fffffdg1",
  "2/77g16/7ff5fdg11/7g27/dfffffffff7fff7g25/7fdd7g37/7g11/7g49/5g41/eg15/7f7ffffffdg34/5",
  "dg190/effffff7g16/67ffff6ffffff7g40/effffff7g10/67ffffffff7g27/efffffffffeg25/7fffefff",
  "ffff7fffffffff7f7fff7f6fff7f7g27/6f6fffffffffefeg180/eg23/6ff6ffffffff67fcg14/67f7ffff",
  "f7g14/effcfffffffffefeffffffff7ff6g30/ddg46/ddg11/dg40/dfffffddg11/dg27/77g28/7fffff5f",
  "ffffff7fffffffff5f7fffffffff777g39/7fffffff7g21/dg35/7fffffdff7ffdd7fffffffffdg27/7fdf",
  "7f7ff7fffffdffff55ffff7g32/7fff7fefffffffff7g18/effffffefff7cg36/6g15/7e7ffffcg39/7fff",
  "ffffff7fff7g12/eff7f6ffffff6ffffeg12/67f7f6fff7f7g17/7fffffff7fffffff7feg35/e7ff77ffff",
  "ffeg27/7fff7fdf6ffffff7g14/7g14/67fff677ff7ff6f7567fff7f7ff7fffefffeg21/dfcfffffffefff",
  "eg25/ef4fffffe76fffffffff5fffefefefff775g15/df7fffffffefe7g12/eg60/6ffff7ffffff77ff55f",
  "fffff7ffffff7g22/67fff7e7ff7g12/dfffffff7fff7g22/dg17/dg22/dfffffddg10/dfffeffffffffdg",
  "23/dg25/"]

/-- Packed bitset 31 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask31 : Nat := sunMask% [
  "g28/7ffffeg23/6fffffffff7g19/7g33/6ff7ffffffffef6g215/eg60/dffffffcg136/dg103/7g33/dg5",
  "2/7g35/7g21/7g25/dfffffffff6fffffffc5ffef6g30/dg101/dg37/effffeg87/dff7fff5ff7g10/7g32",
  "/dfeg11/ef7g28/77fffeg13/7g25/dff7ffffffff7ffffffff7ff7g41/eg25/eg11/eg17/eg39/eg13/dg",
  "57/efffefefffffffdfffffffffdfdg34/dffefedfffffdg322/dfd7ff5ffffffff7g20/7g27/7g22/77g1",
  "9/5g81/7g41/7g11/7g49/5g57/7f7g41/5dg324/efffffffffeg29/eg17/7fffff7g35/6fefffffffffeg",
  "182/eg23/7g11/77g16/67g46/7g33/ddg59/dg40/dfffffddg11/dg27/77g28/7g23/5g143/dg27/7fdg1",
  "2/dffff5dg41/7feg35/effffeg36/7g15/7efffffeg39/7g38/7g20/7g41/7g181/cfffffffefffeg25/e",
  "fffffffffeg39/dfffffffffeg88/77fffdffffff7ffffff7g23/7ffffefff7g12/dfffffff7g26/dg17/d",
  "g77/dg25/"]

/-- Packed bitset 32 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask32 : Nat := sunMask% [
  "g57/6f7fffffff7feg13/7fff7f7g329/cg11/dg203/7g29/7g81/7fffeg31/7fffffcg15/7g43/cffffff",
  "fffeg166/effffeffffffeg38/df7fffffffffdfdg29/77g17/7g34/eg11/ef7g28/77fff6g42/7g17/7ff",
  "7g31/cg17/7g17/6g11/6g17/6g53/5g57/efffefffffffdfdfffffffffdfdg371/dfff5ffffffff7g20/7",
  "f7g11/7g13/7fff7g39/5fdg11/7g27/dg39/7g41/7g61/5g41/eg15/7f7g41/5g221/7g65/7fffffffff7",
  "g322/eg35/e7g16/e7g81/dg47/dg11/dg47/dg11/dg71/7g11/7g81/dg35/7g11/df7fffffffffdg27/7f",
  "ffff7g13/5g44/eg35/effffcg59/cg49/7fff7g24/6ffffeg41/7g17/eg177/dfcg39/7fffffef6g41/7g",
  "108/7g64/7g69/dg74/"]

/-- Packed bitset 33 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask33 : Nat := sunMask% [
  "g57/6f7feg21/7f6f7f7g261/eg67/cg143/dg71/7g18/7g10/7g117/7g21/7g43/cfffefffffeg27/cg10",
  "7/dg125/7g67/7g76/7g17/7g34/cg17/7g17/6g29/6g53/7g205/eg23/eg47/eg181/5ffffffff7g20/7f",
  "7g18/7ff7fff7fff7g18/77g16/7ff5g13/7g109/7g61/5g101/5g215/efffffeg65/eg37/eg39/eg19/7g",
  "53/eg204/effeg26/e7g81/dg107/dg39/7g29/7fffff7g17/7f7g59/7g21/dg35/7g51/7fff7f7g13/5g1",
  "45/eg49/7fff7g42/67fff6g23/7g17/eg35/eg115/efffeg113/7g23/eg60/7ffff7g18/7g64/7g144/"]

/-- Packed bitset 34 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask34 : Nat := sunMask% [
  "g33/eg23/6f7fef6g19/7f7f7f7fff777g25/6ff7g226/eg54/dfffffdffffffcg106/dg167/dg56/eg31/",
  "7g21/7fffffff77g26/6fffffffe7ffeg32/dg101/dg132/677ff7ff7g17/7g25/dfeg11/ef7g47/7fffeg",
  "23/e7ffffffff7f7ffffff7ffffeg29/cfffffffffeffffffd7g17/6g25/ef7f6fffff7g33/eg13/5g61/e",
  "feg17/dg36/dffefeffffffdg44/eg29/eg23/eg47/efffffeg169/ddffff5ffffffff7g20/7f7g25/7fff",
  "7g18/77g16/7ff5g13/7g37/7g71/7g11/7g49/5g57/7f7ffffffdg34/5dg334/eg25/7fffeg17/7f7fff7",
  "f6fff7f7g27/6f6g11/eg180/eg23/7ff6g26/67f7fffff7g14/eg14/effffffff7g34/dg59/dg40/dffff",
  "fddg11/dg27/77g28/7fffff7g17/7f7fffffffff777g47/7g21/dg35/7g23/dg27/7fff7f7ff7fffffdff",
  "ff55g41/7feg77/6g15/7efffffeg323/cg11/eg77/7fffffffffeg13/eg84/7g36/7ff7g20/7fff7g40/d",
  "g44/eg32/dg25/"]

/-- Packed bitset 35 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask35 : Nat := sunMask% [
  "g18/eg14/eg20/6ff6f7fef6f7g12/7ffff7f6f7f7fff6f7fffffffefefffffffff7g22/eeg22/efffffef",
  "ffffeeffffeg24/eg23/eg17/effffeg24/effffeeg41/efcg15/efffffffeg21/efefffffcfffffffffef",
  "efffffffffeg15/cg53/eg17/efffff7g29/cg11/4fffffff7g15/dfffffff7g43/dg19/7fff7f7g12/7ff",
  "ffffff7f7fff7f5fffffffffdffffffff7g53/6ffffffefffffefcg21/ef7g20/77f7fffff5fffffffffef",
  "fff6g20/cfffeffffeg28/cefffffeffffefffffeg12/effffeg24/effffeg41/dg36/eg10/eg18/67fff6",
  "7ffff7g15/dfdg18/67fff4fffff677g10/7g40/effffffeffffef7g27/7g12/7g10/eg15/dfeeffffe6g1",
  "1/7ffdfe7ffffef7fff6g21/cfcfffffffffefefefdf7g17/6g21/7f5fef7f6fffff5g17/7g15/efffefff",
  "efffff7g61/eg45/dfffffffeg23/eg25/efffffffffefeg27/efeg21/efeg45/efffffeg169/dfffff5ff",
  "ffffff77g17/7f7f7fffff7g12/7ff5f7fffff7fffdfffffffff7f7f777g19/5ff7g10/7g23/dg13/7g17/",
  "7g29/7fff7g17/df7g61/5fffefffffefeg45/6f6fffffcg11/5g23/5g195/efeg15/efefffffeg21/efef",
  "ffffeg83/efeg23/7fffef7g17/7fffef6fffefeg33/efefffffefffff6g171/7ffeffffffffeg14/e7f6g",
  "23/dffe6f6fffff4g11/4ffeffffffeg13/efffffffff7g27/dg31/eg27/dg18/eeg29/effffeg26/dfdff",
  "f7g13/7g15/7f7fff7g17/7f5fffffffff5fdg11/7g35/7g21/dg17/dg15/7f7g23/dg23/dfff7fff7f7g1",
  "0/7ff5g32/effffe6fffffeefffeg19/6g22/7fffff66g17/efffc67fffff6g15/eg53/7g12/6ffff6ffff",
  "f7g17/d6ffff6fffff5ffffff6ffff6fffff7g17/effffffeffffeg21/dfefffffffffefeg24/7ef6g14/7",
  "g14/6feffffff7ff5f767fff666g10/7ffffe7ffffefefffeg18/effcfcffffffeg23/effefffffff7g12/",
  "7ffdffeffefeg12/7ffdf7fffff7g60/eeg22/6efff7fefeg14/7ff5g11/4f7g19/7g13/effffffffe7fff",
  "7g27/7fffffffff6g17/7f7g23/7fff7f7fffff7g35/7g14/"]

/-- Packed bitset 36 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask36 : Nat := sunMask% [
  "g33/eg23/6f7fef6g19/7f6f7f7fff7f7g78/eeg29/eg23/eg22/eg30/eg43/dg23/eg67/cg107/dg35/dg",
  "180/7ffffffeg31/7g21/7fffffff7g14/6g20/efffeg40/eg53/eg172/677g10/7g40/eg11/ef7g51/eg2",
  "3/e7g22/eg29/cfffffffffefefffdf7g17/6g25/ef7f6fffff7g33/efffefffefffff7g61/eg77/eg35/e",
  "g29/eg23/eg47/efffffeg175/5ffffffff7g18/7f7f7g29/7g18/77g19/5g13/7g37/7g47/7fff7g19/7g",
  "61/5g57/7f7g41/5g335/eg25/7fffeg19/7fffef6g47/eg177/7ffeg24/7f6g26/e6f6fffff7g14/eg20/",
  "eg37/dg59/dg87/7g29/7f7fff7g17/7f7fffffffff7g49/7g39/dg15/7f7g23/dg27/7fff7f7g13/5g38/",
  "7fffffeg47/7g29/6g22/eg179/eg11/eg24/7ff7g14/7g29/effffe77g10/7g10/efeg27/cg57/dg31/7g",
  "108/7g36/7g23/7fff7g144/"]

/-- Packed bitset 37 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask37 : Nat := sunMask% [
  "g57/6f7feg21/7f6f7f7g115/eg23/eg22/eg30/eg67/eg67/cg143/dg180/7g60/7g22/6g20/cfffeffff",
  "eg28/cg60/eg46/dg125/6g108/7g35/7g52/cg35/6g23/7fefff6g43/efffefffff7g61/eg143/efeg21/",
  "efeg45/eg181/5g27/7f7f7g18/7ff7g26/77g19/5g69/7g53/7g61/5g101/5g213/efefffffeg422/e7fe",
  "g26/e7feg20/eg20/eg37/dg147/7g29/7f7g21/7f7g59/7g21/dg87/7fff7f7g112/eg23/eg22/eg66/ef",
  "fff6g24/6ffff6g23/7g17/effffffeffffeg23/eg84/eg30/efffeg87/efeg23/7g84/7efff7g18/7g36/",
  "7g22/e7fff7g27/7g27/7f7g23/7fff7f7g41/7g14/"]

/-- Packed bitset 38 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask38 : Nat := sunMask% [
  "g18/eg38/6f7fefff7g12/7ffff7f6f7f7g25/7g46/efffffeg11/eg24/eg23/eg22/eg24/eg73/eg67/eg",
  "53/eg270/6g12/eg46/77g22/6g20/cg37/cg17/eg89/dg221/7g12/7g35/7g11/7g76/7g23/7fffff7g11",
  "5/eg143/efeg21/efeg45/eg181/5g27/7f7f7fffff7g12/7ff7g26/77g19/5g37/dg85/7g61/5ffffffff",
  "feg47/efeg41/5g195/eg17/efefffffeg23/eg371/7g26/e7f6g27/7f6g20/eg20/eg147/eg37/7g29/7f",
  "7g21/7f7g115/7g53/7fff7f7g10/7g220/6fffff7g23/6g23/7g17/eg35/eg37/efeg44/eg22/eg77/7g2",
  "1/eg25/7g84/7ffff7g18/7g36/7g55/7fffffffffeg17/7f7g23/7fff7f7g41/7g14/"]

/-- Packed bitset 39 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask39 : Nat := sunMask% [
  "g57/6f7fefff7g17/7f6f7f7fff7f7fffffffffeg62/eg36/eg23/eg17/effffeg24/eg73/eg23/eg17/eg",
  "25/cg53/eg23/7g29/dg11/6fffffff7g196/6g12/eg23/eg22/77f7g15/effff6g20/cfffeg34/eg29/eg",
  "29/eg118/6g47/dg73/7g27/7g12/7g26/dffffffff7g66/efff7g17/7g25/ef7f6fffff7g33/eg219/eg2",
  "3/eg47/eg181/5ffffffff77g17/7f7f7fffff7g15/dg11/dfffffffff7f7f777g19/5g37/dg13/7g47/7f",
  "ff7g17/df7g61/5fffffffffeg47/6f6fffffcg11/7g23/5g617/7g26/e7f6g27/7f6fffffeg11/4ffeg20",
  "/eg69/eg46/eeg29/eg37/7g13/7g15/7f7g21/7f5fffffffff5fdg11/7g91/7g25/dg23/dfff7fff7f7g1",
  "0/7g41/7g30/eg22/7fffff76g17/effff77fffff6g195/eg36/7g17/7g29/efffff67g10/7ffffeg66/ef",
  "fefffffff7g15/dffeffeg25/7g84/7ffff7g18/7ff7g11/5f7g19/7g65/eg106/"]

/-- Packed bitset 40 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask40 : Nat := sunMask% [
  "g10/6g14/6f76ffffefffff66g16/6e6f6f6f7g17/7f6fff6ffff66fffffffefe76fffffefffffffff67ff",
  "ffffffefefeg12/efffcg13/ecffefeeffffffffeg20/eg17/dffffecffcg14/cffffecg11/eg10/ecffff",
  "feffcg26/cffeffdffddfcfcceg13/effedfefeg21/cfecg14/cfcfcfcfdfcfffefffdfddfffffccfcfffc",
  "g24/6ffeeffffffffdfedf6ff6eeg12/67f6e677f6f7g18/6ffefffffcccffffff7dffe66fffff67f7g11/",
  "ccdfffffffdffedg10/dg11/eff6ffeffdffdffeffeg17/cg35/cfffffff64ffefecg11/4ffdfffffcg19/",
  "6fff6g13/67fffffefffffeffeg19/76f7g20/76fffffff66fffffff66f76f6ffffff7f76ff6ff7f7ff66f",
  "eefeffffffefffffffeg11/edfecfffffffeffefffdfecg13/efffeffffeg15/dfdffedfeg20/edfffffff",
  "eeffdfcdffffecfeffefffdg28/eefffffdfffcfffdfeg12/66fffcfeg40/64fdfcfcfdfc77fffff5fdff7",
  "ffffdfffffffcg10/6fff4ffffffffdffff6ffd6feefffef6f76g20/7fff7g12/7ffffff5ffc6g12/7dfd6",
  "6ecfdfe67f7fffff577ffffffedfddefcffcg22/efefffffffffefef6fff7g17/eg21/7fff6fff6fffff6g",
  "13/6fff6f7fefffff6fffffefffefefeg27/eeefeffeg29/dffeg17/dg23/dfdfdfcfdfefffeeffefefeff",
  "fdddfffdddfcffcdg21/eeeg37/efeg21/efefefffeeefffffffefefefffffffffeeffeg11/efffefeg154",
  "/7g11/7fffdf7df5ffffffdd77f7f7g12/77f7f7g19/dfdfdffffd7fffdfdfffffff5f7f777fff7fffffff",
  "7f7f7fff5fffffdddffffddg10/dffffffffdff55f7ff7ffdffddf7ff77g43/5ffd7g13/dfffdf7fffff7f",
  "f7ff5ff7g40/efff5f5ffffffdff7f7g21/7g23/5fefffffddffffffff5f47ffdg14/7ffff55g11/dg295/",
  "7fff4fffffffeffeedfffdefeffeff6ff446g12/7fff55fff6f7g15/5f56ffec6fff766g27/e76fffcceef",
  "fcfcffffeg170/4f76fedfedffff6g14/67f65g20/5ffff76feeffff64fffffff7ff46fecfdffeffefffff",
  "55ffffeefeffcdffdg10/eg11/7dffcd65ffffffffdd64g16/6effeff6g16/75fffd6dffcfffffcdffffff",
  "6effeg14/6ffdfffffffecfffdffffcdg10/5g16/77g10/7f7g15/7f7fff7f7g15/7f7ffffdffff557g10/",
  "77g16/dffff55g11/dfffffff7fff5fffffff7dfff7fffffffdffdg44/dfdg11/5f7fffffffffdff75fdf7",
  "f7f77ffffddf7ff55ffdffdfffffdg11/7fffffffedfe6f75fd7feefeg21/efeeg19/75fdff64feefffffe",
  "fffffffe4ffef64fdfff7fffff4fd7ffffdg12/eg151/7fff5ffffffffdffeeefffefecffde64ff4g19/77",
  "f7g14/75g22/7df5f765fdf677f76ff4f5567fff6eedfddeg12/eg11/edfffcffffffecfffcecfddeg12/e",
  "efefdfeg17/dfdg11/cdefffffffdfdfdfdfdffeffefffefefeffffffeefffeg12/7g71/77f7g11/557g13",
  "/7fdff77ff7ffff557fffdddfffdddg16/cffffffffdfffffcffeffffffffcfddg14/effcg22/dfffdffdf",
  "ffffeg23/effdfddfffffeffffffffcffcf"]

/-- Packed bitset 41 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask41 : Nat := sunMask% [
  "g25/6f77ffffefffff77g18/6g25/7fff7ffff76fffffffffefffffffefffffffff67ffffffffefefeg175",
  "/eg13/dg19/dfffeg21/efeg17/cfdfefdfcfffffffffddffffffcfefffeg39/efffff7g23/7g65/edg71/",
  "dg43/6g18/effdfffffdg175/efffdg85/eg15/dfffffdg37/eeg13/dg14/7ffffdg42/6ffffdfefdfcfff",
  "ffff7g17/eg28/7ffdfffffffff7f7g21/7g23/7fff7g15/dfffffdg11/5f7g41/efffffffffefff7fff7g",
  "39/7fff6fffefffff6g13/efff6fffeg11/efffefefeg27/efffeg32/dffeg43/dfdg13/efefffffdddfff",
  "ffffeffddg61/eg23/eg47/efffffeg170/df7ff5ffffffff7ff7f7g17/7g28/d7fffffdfffffffff7f77g",
  "12/7f7f7fff5g12/ddg22/75g13/7ff77g43/7ffd7g17/dg13/7ff7g40/efff7f5g33/7g23/7feg17/47g2",
  "2/55g322/efdfffdfffffefffffff7g16/55fff6g17/5f7g10/76g27/e76fffffffffefeg229/7fffff7g1",
  "9/dfffffdg11/dg331/7g81/dfffffdf7fffffffffddg17/dg25/7fff7feg47/7g23/efffff6g15/7g193/",
  "efffff77ff5g19/77f7g14/7g23/7ff5ff6ffdfffffffff6f55f7fff7feg29/effffcffffffeefffefffdd",
  "g18/dg21/dg23/dfdfffdffeffefffefefeffffffeefffeg87/7g29/dg11/557fffdfdg37/eg13/ddg40/d",
  "g42/dg19/"]

/-- Packed bitset 42 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask42 : Nat := sunMask% [
  "g28/effffeffffff7g16/6e7fef6g19/7f7fff7ffff67fffffffffeg17/67g191/eg10/dg18/effffeg21/",
  "effcg16/efefffffefffffffffddfffffecg106/cg11/eg23/eg137/dfffffdg37/6g38/7g20/77fffffff",
  "76g11/ef6fffffffffeff6ff7ffffe6ffeg118/eg15/dfffffcg37/eg29/7ffffffeg40/67fffcg13/7fff",
  "f7g41/7ffdeffffffef7g47/7ffceg15/deefffffefffffffff5f7g11/eg29/efffffffffefff7fff7g17/",
  "eg21/7fff6fff6fffff7g13/7fff6g15/efffefffeg67/eg43/dfdg13/efefffffddffffffffefffdg61/e",
  "g23/eg35/eg11/efffffeg172/7ff5ffffffff7ffff7g15/7f7g28/d7g13/7f7f777g19/5g51/7ff7g44/7",
  "ffd7g17/df7g11/7ff7g46/5g57/7feffffffdffffffff7fd7g17/7ffff55g324/dfffdfffffeg25/7fff6",
  "g17/5f5fffef6fff7f6g29/6g11/eg177/7efeg23/7ff6g26/76feeffff6efffffff7ff4efefffffefffff",
  "fffdg43/dg59/dffffdg35/dg18/dg27/77g28/7f7fff7g17/7f7fffffffff777g10/77g117/dg23/dfff7",
  "fff7fffffffffddf7ff55g37/7fff7feg27/eg19/7g27/ef6g15/7g193/eg29/7ff7g14/7g23/7ff5ff67g",
  "11/6f55f7fff6g31/effffcffffffeffffeg21/eg23/dg23/dffffffffeffffffffeg13/eg84/77g29/7g1",
  "4/57fffffdg40/eg65/eg23/eg25/"]

/-- Packed bitset 43 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask43 : Nat := sunMask% [
  "g28/effffefffff66g16/6e7fef6f7g17/7f6fff6ffff66fffffffefe76g15/67g29/eg13/efffefeeffff",
  "ffffeg20/eg23/effeg14/effffeg24/eg38/effffffffefceg14/effeffffeg21/efeeg14/efcfdfeffff",
  "fffeg12/ddfefffdg45/efeg15/efefffff7g28/ddg11/6g21/dddg330/efffffffffeg13/efffeg25/eg3",
  "9/dfffffdfeg35/eg10/eg18/66fffefeg40/66fffcffffff7ffffff7ffff7g23/7fff7g13/7ffd7ffffff",
  "ff7f77g24/7g19/7g19/dffffffff7ffffffff577g39/efefffffffffefef6fff7g39/7fff6fff6fffff7g",
  "13/6fff6fffffffff6g150/dg74/eg23/efffeffffeeg11/eg13/eg11/eg160/7g11/7ffffffff5fffffff",
  "f77f7f7g12/77f7f7g21/dfffffff7g13/7f7ff77fff7fffffff7f7f7fff5ffffffdg30/5ffff7ffffffff",
  "7ff7g44/7fff7g17/dg10/7ff7ff7g46/5fffffffff7f7g45/7feffffffdffffffff7f5g18/7ffff55g311",
  "/4g16/deg11/46g16/77fffff7g15/df5ffffe6ffff6eg28/76g11/dg178/efeffffffffeg14/67feg21/7",
  "ffff76feefffffcfffffff7ffcffeeffffeffefffffddg74/effeg35/efffffffeeg17/eg10/eefffdg16/",
  "7g16/7g13/7g15/7f7fff7g17/7f7g10/77g10/7g43/7fff5fffffff7ffff7g81/dg11/77ffffddf7ff5df",
  "ffffdg31/7fff7ffeg23/effeg19/77ffff76ffefffffeffffffffeffff76g14/7g186/effffffeffffeg2",
  "4/7ff7g14/7g23/7ff5f767ffff7ff7fff6f5f67fffffeg29/effffcffffffeffffefffdfeg12/effeg23/",
  "dg32/effefffffefeffffffeg17/7g71/77f7g12/57g18/7fff7ffff5f7g10/ddg34/effffffffeg56/eg2",
  "3/eg25/"]

/-- Packed bitset 44 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask44 : Nat := sunMask% [
  "g33/efffff67g20/6f6g21/7fff7ffff76fffffffffef6fffffefffffffff67g43/eg36/eg17/dffffecg4",
  "7/cg47/dfcfeg13/eg29/efeg17/cfcfcfffcfffffffdfddfffffddfcfffdg27/eg11/efffff6feg21/7f7",
  "g41/7fffffffff7g11/ddg319/effeg17/eg14/effffffffeg17/dffedfeg21/dg11/dfcdfffffdfeg35/e",
  "g29/66fffffeg40/6ffffcg13/5ffff7g36/dffff7ffd7g10/77g24/7g19/dfff7g12/7ffd7ffdg13/577f",
  "ffffffffdg31/efffffffffefff6fff7g39/7fff6fff6fffff6g13/6fff6fffeg15/eg31/eg83/dg17/eff",
  "fffddffffddg30/eg37/eg23/efffefffffeg11/eg13/eg11/eg178/7ff5ffffffff77fff7g12/77g32/d7",
  "fffffdfffffffff7ff77g11/7f7f7fff5fffffdddg25/dfff7g13/7ff7g44/5ffd7g31/5ff7g46/5ffffff",
  "fff7f7g21/7g23/5feg17/4fffdg19/55g319/effffffffdffefffff6ff5f6g12/7fff7ffff7g17/5f7g10",
  "/76g28/76fffddffffdfdg178/7feffefffffeg39/7ffff76feffffffdfffffff7ffc7ffeffffeffefffff",
  "d7fffffffefffdg25/7fffffeg11/64g17/efffff7g17/5ffff6g10/dffffff6g18/6g10/eefffdg168/7d",
  "fff7g71/7fffffffffdg11/77ffffddffffffffdffdg25/effefffffd7feeg23/eg23/5fdfff4feg21/5g1",
  "1/6ff7g182/dg10/eeg47/5g22/7ff7ff75fffffff7fff4ffff7fffffedg28/edg10/eefffeecfddeg12/e",
  "g24/dfdg32/effefffefefeffffffeeg91/7g12/57g13/7ffffffff7ffff5f7fffdddfffdddg43/eg17/eg",
  "88/"]

/-- Packed bitset 45 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask45 : Nat := sunMask% [
  "6ff66666f666f7fff7ffffff66f66666f66e66f666effe66ffffff66f66776f6f6ffffff6ff66766f66666",
  "f7666ff66677ff7ff6f66677fff7e6f77f66f66f7ff666g12/cfffcfeefeeefdfdffccfcfeccfceeecfece",
  "cefccecffcceeefeeefffffffefefeffffffeffeefccfcffeefeeeeefdfeccfccfccfcceddg13/ceedffcf",
  "fccfceg10/644dffdddf5f5ffccfcfce6f666e4f64dccf446ffffffe6fe66e6f6e7d4f4fcffffffeffeefc",
  "cf445e6f667ffffffc4f4ffc4f444d5ff75e6f67fe6f666dff444ccfccdfffffffff7d5f4f454fffffffcf",
  "4fffdfdfdf4f45cfff456fff654fff676f6f676fffff4g11/7f4fc54fffffffff555fffffffcfcfeffffff",
  "f6f67ff6f6f6fffc5ffdfdddg153/6ff54f4ffffffffccf4ff45g11/4f4ff4ffcff66g10/54f4ffffffff6",
  "ff6ff55f5ff76f6ff66f4ff44f4ff44f5ff5fffff66f6ffe6f6ff5ff4ffeefeffffffff4ff74444f4f4f5f",
  "5f54cf5f444f47464f4fe54f4464ff44466f7666fff6654f4ffffffff7ff777c6f45666fe6677f55564f44",
  "f45f444fffffff6f66f44f4c45ffc45ccfecfffffff4fffe454ffc4f5fffdffffff66ffe6f4ffccffffff4",
  "fffc4eeffee66ffefdcfffcffffffefffefcfffc477ffff66ffcff6ffcf44ffc4ffffff77ffff44ffc4fff",
  "feg13/5ff77775f5f5ffffff5df5f555f577ffffff55f5775ff7757ff777ffffffd5fdf5ffffff7ff77755",
  "fd7d77fff7f7f577f5f77f55f575ddfffd7fffff55f5755ff577ddfdffffffff4ff6f446f4f4f5f5ff4cf4",
  "f555f5f566f4fc44f6f64ff6f5ffffff66fff7fcfcffffffff6ff6f744f4f466f6f6f6fcf444f4ffffffff",
  "f7fff566f6ff44f4f65ff4ffccfcfdffffffdff6c6dcfccefff7f75cf4f655f466f5f46e54f4467fff4676",
  "fe6f76f666f5f5ffffffff7ff667dcf44f76f6f676f54fffffff54f44655fff777f77f56f4465ff4cedcfc",
  "cg11/ccfffffffdfdfffcfffffcfdecfcfdccfffdcffffdccfeffeefeffeefcfdfcg10/effcfdcffefffef",
  "efdcefeffeffdfdccfdfffffeffeffcfdecfffffffcfdfdg150/4ff6e645f4c6f7f7f76df4ff65f4e665ff",
  "ce45f4c64ff4c667f6e667f6e6f5f4f6ffffff6ff6e745fccefffffff7f4f66ff6efc5f6c655fff7ffffff",
  "67f6e6dff4f6cffcdfffffffdfff55d5ff5ff5fff5ddfff5f5ff75fdffddd7ff5fdfff55f7ff77f7ff77d5",
  "fff5g10/77ffff77f7ff77ffffffd5ff5fd5ff55d5ff75f7ff7fd5ff5fdfff55dfffddffffff4ff64c44f5",
  "56f5f5f55ff5f544f46f64f44c44f4f66ffc44ffffff66f6f655f5f5ffffff7fff6744f54466f666eefccc",
  "44f44f44f44c55ff7f66ff7f64f4445ff55fcdfccdffffffcfffccdcfcccfdfdfdcefcfcddfdfdfdfdddcc",
  "fcceffffffeefffefffeeedcfffeg12/ccfccfffffffeefcfcccfccfccfcccfffffdeeffefccffccg162/6",
  "ff66744f444fdf5f5effefeccfcec64f44c45f4464ff44466f66766f667f5f4f4ffffff6ff66746f454f6f",
  "66666f4446efe7f4fff4455ff75ffffff64ff46dff446ccfccfffffffdff7ff55f5fff5f5ff5df5ff5ff7f",
  "f75f5ffffffff5ff5ff77g11/7f5ffffffff7fffff5ff5fff7f7fff7f5ff55f5fffff5ff55g10/55f5ffff",
  "f5ffddfdffffffff4ff64646f6f6fdfffffcfefe5ff66666f66e7ff6665ff74666f66666f666g12/6fff67",
  "44f64666f666eefece45f65f4ff64655fff76ff66f64f746dffeceg18/d5f55df5f5fd6efffec4f56c6ff5",
  "4c44f54e6ff54ceeffee66f7ee55f5fdffffffeff76f4cf54feeffeeeefdcc44f54f44f5cc55ffff66f77f",
  "66f76effffffccfdfdffffff6ff6e444f465fff5f5dcfcfc4cf4efffffffc4ff666ff46466f6f6f6f66756",
  "f4f4fffffffffeef44f47466f6f666f47444f56f44f56455ff75ffffff64f46f5ff464g12/5ff7f744f446",
  "f7f7f74cf4f7f4ff6666ff4e45fcfffff6666ff66666f666dcfcfefffffffff67744f44666f66676f44644",
  "fc4f4ffcc6ffffff66f66f4cf44e5ff446ecfccfffffff5ffec4dcfcccf5fdf5dcfcf474fc6576fc4c54fc",
  "4f5ffc6f76fe6efefeef54fcf4ffffff7ffef754fc4476fe66feff4c54fc4f54fc4457ff7ff6ff6f54fd44",
  "ffff44g156/4ffef4f4f4f5f5f5f54cf4f4ffffff64f4fe76fff64ff4f466fef6ffffff54f6f4fffffffff",
  "6ff44f4f46ef6ffffffff44fcff44f4f455fff566f6ff44f4f45ff4f4ccfcfdffffff5ff7554cf444fffff",
  "f4cf4f64cf4f4ecf44c4ff4464ff44f6ef7f66ff6f65cf4f4ffffff7ff6674cfc4f6ef6676ef446fcf44f4",
  "cf46f5fff756ef66ffcfeccffffffccfccfffffff5ff75555f755fff5f75df5f555f57577f77f75f5775ff",
  "75f77f7777ff7f7ddfdfdffffff7ff77755f555ffffff7ff55555f5df55f5d5fdffff77ff7f55f5555ff55",
  "5ddfdddffffffcff646e6ff66ffffffccf4f4c4f664e4f44cf4f446cffc44e6f6e7f6f666dcfffcffffffe",
  "ff667cff444f7f777e6f666c4fc4fc6f444d5ff7de6f66fc4f444dffcecccfccdffffff"]

/-- Packed bitset 46 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask46 : Nat := sunMask% [
  "6ff66666f666f7fff7ffffff66f66666f66e66f6666ff666ffffff66f66776f6f6ffffff6ff66766f66666",
  "f7666ff66677f77ff6f66677ff7766f77f66f66f7ff666g12/cfffcfeefeeefdfdffccfcfeccfceeecfcce",
  "ccfccecffcceeefeeefffffffefefeffffffeffeefccfcffeefeeeeefdfeccfccfccfcceddg13/ccedffcf",
  "fccfccg10/644ddfdddf5f5ffccfcfce6f666e4f44dc4f446ffffffe6f666e6f667d4f4f4ffffffeffeefc",
  "4f445e6f667ffffffc4f4ffc4f444d5ff75e6f67fe6f666dff444ccfccdfffffffff755f4f454fffffffcf",
  "4fffdfdfdf4f45cfff456fff454fff676f6f676fffff4g11/7f4f454fffffff7f555fffffffcfcfcffffff",
  "f6f67ff6f6f6fff45ffdfdddg153/6ff44f4ffffffff4cf4ff44g11/4f4ff4ff4ff66g10/54f4ffffffff6",
  "ff6ff55f5ff66f6ff66f4ff44f4ff44f5ff5fffff66f6ff66f6ff5ff4ffeefeffffffff4ff64444f4f4f5f",
  "5f54cf4f444f47464f4fc44f4464ff44466f7666fff6654f4ffffffff7ff77744f45466f66677f55544f44",
  "f44f444fffffff6f66f44f4445ff445ccfccfffffff4fffc444ffc4f5fff5ffffff66ffe6f4ffccffffff4",
  "fffc4eeffee66ffefdcfffcffffffefffef4fffc477fff766ffcff4ffcf44ffc4ffffff77ffff44ffc47ff",
  "feg13/5ff77555f575ffffff5df5f555f575ffffff55f5775ff5757ff777ffffff55f5f5ffffff7ff77755",
  "f57577f7f777f575f5f57f55f575ddfffd7fffff55f5755ff575ddfdfdffffff4ff6f444f4f4f5f5ff4cf4",
  "f555f5f564f4fc44f4f64ff4f5ffffff66fff7fcfcffffffff6ff6f744f4f466f6f6f6f4f444f4ffffffff",
  "f5fff566f6ff44f4f45ff4ffccfcfdffffff5ff646dcfccefff7f75cf4f654f466f4f44e54f4465fff4676",
  "f66f76f666f5f5f7ffffff7ff66754f44f76f6f676f54fffffff54f44655fff777f77f54f4465ff446dcfc",
  "cg11/ccfffffffdfdfffcfdfffcfdecfcfdccfffdcffffdccfeffeefeffeefcfdfcg10/effcfdcffefffef",
  "efdccfeffeffcfdccfdfffffeffeffcfdccfffffffcfdfdg150/4ff6c645f4c6f7f7f74df4ff45f4e665ff",
  "ce45f4c64ff4c667f6e667f6e6f5f4f6ffffff6ff6e745f4c6ffffff67f4f66ff6ef45f4c655fff7ffffff",
  "67f6e65ff4f6cdfcdfffffffdfff55d5ff5ff5fff5ddfff5f5ff75fdffddd5ff57dfff55f7ff77f7ff77d5",
  "fff5g10/77ffff77f7ff77ffffffd5ff5fd5ff55d5ff75f7ff7fd5ff5fdfff55dfffddffffff4ff64444f4",
  "54f5f5f55ff5f544f46f64f44c44f4f64ff444ffffff66f6f655f5f5ffffff6fff6744f54466f666eefccc",
  "44f44f44f44455ff7f66ff7f44f4445ff55fccfccdffffffcffeccccfcccfdfdfdccfcfcddfdfdfdfdddcc",
  "fcceffffffeefffeeffeeedcfffcg12/ccfccdffffffeefcfcccfccfccfcccddfffdeeffefccffccg162/6",
  "ff66744f444f5f5f5effefeccfcec64f44c44f4464ff44466f66766f667f4f4f4ffffff6ff66744f454f6f",
  "66666f44466f67f4fff4455ff75ffffff44ff445ff444ccfccfffffff5ff7ff55f5fff5f5ff5df5ff5ff5f",
  "f75f5ffffffff5ff5ff77g11/5f5ffffffff7fffff5ff5ff77f7fff7f5ff55f5fffff5ff55g10/55f5ffff",
  "f5ffddfdffffffff4ff64644f6f6fdfffffcfefe4ff66666f66e6ff6664ff74666f66666f666g12/6fff67",
  "44f64666f666eefece44f65f4ff64655fff76ff66f44f746dffeceg18/55f55df5f5fd6efffe44f56c6ff5",
  "4c44f54e4ff54ceeffee66f76e55f5fdffffff6ff76f44f54feeffeeeefdcc44f54f44f54c55ff7f66f77f",
  "66f76effffffccfdfdffffff4ff66444f465fff5f5ccfcfc44f46fffffff44ff664ff46466f6f6f6f66754",
  "f4f4ffffffeffeef44f47466f6f666f47444f56f44f56455ff75ffffff44f46f5ff464g12/5ff7f744f446",
  "f7f7f74cf4f7f4ff6664ff4e44f4fffff6666ff66666f666dcfcfefffffffff67744f44666f66666f44644",
  "f44f4ff446ffffff66f66f44f4465ff446ccfccfffffff5ffe44dcfcccf5fdf55cfcf454fc6574fc4c54fc",
  "4f5ffc4f76fe66fefeef54fcf4ffffff7ffef754fc4476fe6676ff4454fc4f54fc4455ff7f76ff6f54fd44",
  "ffff44g156/4ff6f4f4f4f5f5f5f54cf4f4ffffff64f4fc66fff64ff4f466f6f6ffffff54f4f4fffffffff",
  "6f744f4f466f6ffffffff44f4ff44f4f455fff566f6ff44f4f45ff4f4ccfcfdffffff5ff7554cf444fffff",
  "f4cf4f44cf4f46cf44c4ff4464ff44f6ef7f66ef6f65cf4f4ffffff6ff6674cf44f6ef6676ef444fcf44f4",
  "cf44f5fff756ef66ffcfcccffffffccfccfffffff5ff75555f555fff5f55df5f555f57577f77f55f5575ff",
  "55f77f7777ff7f7ddfdfdffffff7ff77755f555ffffff77f55555f55f55f555fdffff77ff7f55f5555ff55",
  "5ddfdddffffffcff644e6ff66ffffffccf4f4c4f464e4f44cf4f446cff444e6f667f6f666dcfffcffffffe",
  "ff667cff444f7f777e6f666c4f44fc4f444d5ff75e6f66fc4f444dffcccccfccdffffff"]

/-- Packed bitset 47 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask47 : Nat := sunMask% [
  "ffffff6fff6ef7g16/67f67e66f66g13/6ef6ef7ff6g20/66f7f6fffe66ffff7ff6fe6677fff7eff77f7ff",
  "66f7ff777g18/efffeefdg10/effceeecfefefffcceg19/efefeg13/cfdffeeffeefefdfeffffffecfcfff",
  "dg13/efeffffffecfceg17/ddf7g14/66f5ff5dfcff46g13/6ffeffefffeg16/cffeffeffffffff4ffffff",
  "ff7cf5fff5feff7ff7ff6fffffd5fcfffdg16/5dfffffffff6fffffdfdfffffffff456g15/67efffff6g17",
  "/6fffffffff755fffffffffcg11/6g11/ddffffdddg307/dffffeg11/eefefffcfeg14/effffffefeg15/e",
  "fdffeefefffffdffeefeg15/efefffcfcfffffdffecfeg14/7ffffdg12/6ffff6f4fffcg18/66fffffefff",
  "eg17/eg13/6ffff64fffcg12/75g28/7ffffdffffff7df7f77ffd7ffffffffdf57g24/7g23/7fffffffdff",
  "7f7df57ffdfffdffffff7ff5777ff777fffdg21/7fffffffefffff7f7fff6fef6fff6g13/eg23/6f7fff6f",
  "7f6f6fff6f6f6fffffffff7fff7fefefff6f6g11/eg25/77ff6f67ff6e6fffeg20/7ff7fffff7g17/dcg10",
  "/77fffffff7ff5777ffff7fff77ffff666fffddfffffeg47/eg20/efffeg13/efffffefffeffffeefeffef",
  "fffffeg10/effeffeffffffffeg167/7fff76df7ff6ff4e6fdffde65ffc6g12/67g23/dfdcefffffffffcf",
  "effffffe5f6ee7g11/67f6e6fff5f7eg21/dff5fff5fdfff7ffff75fdffddf7ff7g17/7g26/7fff7ffffff",
  "f7ff7ff5fffdfffff7fffffff5ff5g12/dg17/efffffdfff7fffff56ffffffff4f5feg19/7g23/6f7eefef",
  "dccf4f7fff4f5fcfdfffffeff7ffcf56efff55g307/7g10/deffffffffdec6ff77e6ff546g12/7ff77ffff",
  "7g17/5d4fff7e6fff766ffff7g12/5ffffff6fff46fffddfeffdg158/6g14/eff7ffe6f6ffe7f7ffe6g38/",
  "effef7effeffeffefeffe7f6ffe6f7fffffeffeffefff6g29/ddf7ffff7fffffeffdfd6fffdc64fffeg13/",
  "effef77g17/cfdcfefffeeffffffe6ffef64fdeeg13/6ffeeffffffeefdfdg156/7fff5fffffff7df7f7ff",
  "ff7f66ff5eg25/efffeg25/6f556e5ff5feffdfeffffffeef77f6cf55f7ff5ffecffdg17/eff5fffffffef",
  "f7ffd7f76fe5g20/efeef7g18/4fddf7efeeffeffdffffeeff6ff6f7ffffffeff6f76ff6fffff5g170/dff",
  "ff6df6ffffffff64f6g26/76f6g15/4g16/effcff64f5ff75ffffeef6ff64f4ff7ff5ffecfcg27/dffffff",
  "fdfffdfffdfffddg38/dfddg14/dfdg50/7fff5dg12/7ff77777ff7g44/7f5d5fffffffff557f7f5ff77f5",
  "f5g10/7f7ff5f7fffdddfffdddg16/eefffffffff7f6fff777fffffef6f766g23/eg15/7e7fff7f7f6f7f6",
  "feffeg16/76ff7f777fffffffeffefffffff"]

/-- Packed bitset 48 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask48 : Nat := sunMask% [
  "ffffffefff6g19/effeff6ff66g13/6fffef7ff6g20/67fff6ffff66ffff7ffffe66g12/7ff66f7fff77g3",
  "6/efffefefffffffffeg38/dffffeg17/edg28/edg38/eg11/ceg16/eg29/eg18/dg16/efffffddfffffdg",
  "27/6fffffdg11/6feg23/7g51/7g11/dg320/eg20/eg14/effffffffeg35/eg23/effffffffeg35/6g29/6",
  "7g46/65g16/75g40/7dfff77ffd7g11/7g24/7g23/7fffffffdff7f7dfd7g13/7ffd7f7fff77fffdg29/eg",
  "11/eg45/7f7fff7fffff7fffff7f7g17/eg44/7ffef67fffeg25/7g26/dg20/7ffdg17/e66fffddg102/ef",
  "fffeeffffeffffffeg10/eg193/6ff5efffffff6fffe6g12/67g39/effffffe7f6eeg12/6ff6e6fff5f7eg",
  "30/dfff7ffff7g11/7g17/7g26/7fff7g13/dfffdg13/5ff5g12/dg27/7fffff56g10/7g45/7ffefffffff",
  "f7fffff5f5g12/7g10/55g319/effffffffdefefffff6ffd66g12/7fff7g35/66ffff7g19/6fff66fffddf",
  "effdg158/eg21/efeffeff7ffe6g43/7fffefffffeffffe7f7ffe6fffffffeffeffefff6g37/7fffffeffd",
  "ffffffff6dg20/ef77g17/dfdffefffeffffffff7ffef67ffeg14/7ffefffffffeffdfdg160/7fffffff7d",
  "fff7ffffffeffffeg55/7fff6ffffffeffdfeffffffeff77f6ff55f7ff5ffedffdg17/eg10/efffffd7fff",
  "feg24/eg20/5fdfffffeefffffdffffeefffffeg11/7ff7ff6fffff5g175/7df6ffffffffeffeg45/5g19/",
  "eff7df7ffffffffeff6ffe5feff7fffffedg248/77f7g20/7f7ff5f7fffdfdfffdfdg16/eg12/eg16/eeg5",
  "3/eg22/eg25/"]

/-- Packed bitset 49 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask49 : Nat := sunMask% [
  "g36/67fe7g13/7ff7ff7ffeg21/6f7f6ffff76fffffffffe76fffffffff77fffffff7ff77g19/efffeg29/",
  "eg20/eg17/dfffffeffeg13/ecg29/cg20/dg17/eg11/eeg13/effeffeg23/effeg18/dfffffffeg14/dff",
  "efffdg16/dg10/efffffdg11/edeg15/efefffff7g28/ddg33/ddfffffddg333/eg14/eg26/dffeffeffff",
  "fdg23/eg11/dffeg65/7g47/7ffffcg54/7dfff77ffdg11/7g25/7g36/7df5fffdg55/eg15/6fff7g37/7f",
  "7fff6f7f6fffff7g13/7g52/7ffff77g29/7g47/7g27/dg74/eg23/efffeg17/eg25/eg175/7fffff5ffff",
  "ffff77g16/77g23/dfdg11/dfffffffff5f7ff7g20/5g24/dg12/7ffff7ffffffff7ff7g17/7g26/7fff7g",
  "17/dg29/dg27/7fffff56ffffffff6f7g45/6f7effffdcffffffff6f7fffdg19/55g617/efffffff7ffeeg",
  "43/7effefffffeg10/eff7fffffeffeg44/7g17/64g17/effef7g18/dffffefffeg13/6cg28/eefffdg160",
  "/5fffffff7dfff7g69/dfeffffffeffdfeg10/7fffffff7ffdffedffdg28/eff7fff7g26/efeef7g18/7ff",
  "ff7efeeg14/effff7ffffffeffeg187/7df7g38/7efeg15/5g22/7ff5ff75fffffef6ffffffff7fffffedg",
  "49/dg41/dg155/557g22/7g17/ddg16/eg26/effeg77/eg25/"]

/-- Packed bitset 50 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask50 : Nat := sunMask% [
  "g63/eg20/effffeg15/efeg209/eg11/eg23/eg41/dg29/dg27/6fffffdg11/5feg15/efefffff7g17/eff",
  "fffffff7f5g33/dfffffffdg387/dffeffeg29/dffeg22/dg17/eg24/7g10/eg17/eg71/dg15/dg11/dg65",
  "/dg59/efffff7g53/7fffff7g29/eg49/77g184/eg29/eg11/eg207/5ffffffff6ffffeg12/6g38/cfeg33",
  "/5f7eg34/7fffffdg59/7g47/dg27/7fffff5g11/5g53/dg11/7g23/5g596/eg20/eg68/effeffeffeffff",
  "ffffeffeg44/7fffffeffffdffffff6ffffeg42/effffeg216/7ffff7g41/eg29/6efffffeffdg20/7ffdf",
  "feg68/eg29/eg11/eg206/7ff7g74/eg17/effeffffffff7fffffeg50/dg59/dg55/dg81/5fffff5ffffff",
  "fdg29/dg27/7f6fff7g11/7f6g23/eg15/7fffff7fffff7f6g48/"]

/-- Packed bitset 51 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask51 : Nat := sunMask% [
  "g30/6ff67f7ff77g13/7ff7ff7ffeg20/6ff7f6g10/7ffffe76ffffffefffff7ff67f7fff77g39/dg11/dd",
  "eg21/efeg15/dffeffffefffdffffffffeffcg17/efeffffffeg40/7ffff7fffff76g23/eg40/7dg16/7ff",
  "ffff7fffffdg27/6fffffdg11/7f6g15/efefffff6g29/5g21/eg11/dg320/eg77/eg35/eg35/6ffff7g24",
  "/6g10/eg96/7ffff77ffdg12/7g24/7g23/7g10/7f7ffd7g13/7ffd7f7fff77g33/efffff7fffff6g47/7f",
  "ffff7g11/7g17/eg43/7fffff77ffff7fffeg20/7g26/dg20/7ffdf7g15/e76fffddg78/eg41/eg197/7ff",
  "fffffff5ffffffdf6fffdeg12/6g38/dg26/6ff6f6fff5f7g29/5fffff7fffff5g10/7g17/7g30/7g17/dg",
  "16/7g12/dg23/dfff7fffff5g11/5g65/7feg15/dfffff55g595/eg14/eff7ffeff6ffe7fffff7g55/effe",
  "7feffeffffffffeffeffefff7g37/7fffffeffffd7ffffe6g44/dffeffffeg12/6ffffeg17/eg172/7ffff",
  "fff7ffff7ffffff6fff7eg29/eg27/d57efff7feffdfeffffffefffff7ffdff7ffdffefffdg28/eg35/eg2",
  "9/eg11/eg24/7g181/7ff7ffffffff7ff7g68/7ff7g14/7fffff7ff7g168/7g16/7ff7fff7g46/dfdfffff",
  "ffff57ffff5g20/7ffdfffffdfdg33/7f6fff7f7fffffefff7f7g39/7fffff7fffff7f7g27/7f7g18/"]

/-- Packed bitset 52 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask52 : Nat := sunMask% [
  "6ffeg25/eg24/7ff7ff7efef6g12/77fff7f6f7f6g15/6f67ffffff7f7ffffffff7ff6g14/efffffeffffe",
  "ffffffeefefefffdffffffffeffffeg19/efeg15/cfffffefffffffdffffffffecfcfefdg22/ecg21/dg17",
  "/eg25/efffffefefeg13/efffffefeg17/cfdfffffffefeg13/efefffdg13/dfff5g29/eg17/efffff7g13",
  "/7fff5g11/5fffffffdfffeg25/dfffdg153/6ff75g10/efffff6g12/cg22/7eg22/77f7g15/effff7g17/",
  "7g24/dfffcfffffffefffceffdfefffffffcfffeg12/effffefeg17/effffeefefefffdfdg19/eg13/cfde",
  "g22/4g17/6g35/eg17/5g23/5g43/5fff7ffffff7dfff7g13/5g27/7g12/7g24/dfdfffdffff7g11/7ff5g",
  "25/4fffffffdfffffffffdfffffffcfff7g19/eg17/cfff5fefff6fffff5g17/7g23/dg30/7ffff7g24/77",
  "g23/eg22/75fffffdffff77g10/7ffffffeg39/eg31/efffeg19/efffeg17/eg25/eg154/7ff7ff77fff7f",
  "fffff7ff7fffff5ffffffff77g16/77f7fffffff7g12/75g13/5f7fffffff5f7f77g20/5g21/7g15/5ffff",
  "f5fffffff7g45/7f7fff7g17/df7fff7g23/dfffffffff7fff5g13/7fffff5fffffffff6g47/6f6fffffcf",
  "ffffffff6f6fffdg19/5g25/cffffffeffffcfffdfdffffffeg20/efffffffeg27/dfcg11/cffffffeg461",
  "/eff6fff7g19/7g26/e7f6g21/4f7fff6f6fffffeg11/efff7ffffeffeg11/eg32/eefffffffffcffffffe",
  "cfffeg13/eg23/cg23/dg28/ecfffdfffffffff7fffffffdg11/dfff5g13/7g15/7fffffff7g15/7f5ffff",
  "fffff5fdg11/dfffff7g17/dg18/75fff7ffffff6dfef7g12/e5g16/e7fefefffefeg13/dg15/6ffffffef",
  "fcfefffffff7feffffffff7ffcfeedg13/efffffffefffffffefff67g12/7g17/efeff7efef6g12/7fffff",
  "76fef6g13/efffe77fffff6g172/7ffffff5fff7ffffff7cf7f6g36/7efefeg12/77fff7g25/dffff66f6f",
  "fffffff7ffffeecg10/7g40/eg12/effefe7ffff6g18/6ffef7g12/6ffcff7ffff76ffeg14/eg11/7fffff",
  "77fff5g42/7g23/77f7g11/5f5ffffff77f5f5ffffff77g21/dfffffffffeg19/6fff7f6fffffffefff6g1",
  "3/7f7fffffffeg15/7f7f7f7f7fff6f6g21/6g11/efeg12/"]

/-- Packed bitset 53 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask53 : Nat := sunMask% [
  "g29/eg24/7fffff7eg16/7ffffff6fffeg17/efffffff7g183/dg17/eg25/efffffefefeg19/efeg17/eff",
  "fffffffefeg37/dg29/eg17/efffff7g17/7g11/dg41/dg156/7g17/6g35/7g26/7g20/7g17/7g44/dg59/",
  "eg41/dg25/eg17/eg77/dg141/dg67/dg59/7fffff5g72/7g29/7g47/7g11/7g90/eg23/eg47/eg172/7ff",
  "7fffff5g26/77f7fffffff7g12/7g14/dfffffffff7f7ff7g20/5g37/5g61/7fff7g17/df7g27/dg33/5ff",
  "fffffffeg47/6f6fffffcg11/7g23/5g617/7g26/eff6g27/ef6g17/eg11/eg81/eg76/eefffdg17/dg45/",
  "7g23/7f5fffffffff5fdg54/7g11/7ffef7g33/efffffefeg36/effcfefffffff7feffffffff7ffdffeg35",
  "/7g30/eg22/7fffff7eg17/effff77fffff6g190/7ff7f6g36/7efefeg12/7ffff7g30/66f6ffffffff7ff",
  "fffeg65/effefffffff6g18/6ffef7g23/7g18/eg17/7ffffdg42/7g38/5f7g18/77g21/dg43/eg106/"]

/-- Packed bitset 54 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask54 : Nat := sunMask% [
  "g60/7eg16/7ffffff6g29/7g183/dg17/eg33/efeg21/eg17/eg11/eg13/eg53/eg17/eg47/eg29/dg156/",
  "7g11/efffff6g12/eg23/eg41/eg22/7g40/efffffefffffffefffeg19/eg23/efffeg25/eg39/eg17/eg7",
  "7/5g101/7g12/7g26/dffffffff7g11/7ffdg25/dg17/dg53/7fffff7g78/7g29/7g47/7g11/7g11/7g78/",
  "eg23/eg47/eg160/7g20/5g26/77f7fffffff7g12/7g24/7f7f7g21/5g43/dg77/dg29/dg33/5fffffffff",
  "eg47/efeg17/7g23/5g617/7g26/e7f6g27/7f6g17/eg11/eg11/eg43/eg107/dg17/dg15/5g53/7g25/dg",
  "42/7g11/effeg14/eg17/e7fefffffefeg39/dfffffffff7feffffffff7ffefeg23/eg11/e7g53/7fffff7",
  "6g17/efffefffffffeg195/eg36/7efefeg12/7ffff7g30/66f6ffffffff7ffffeg66/effefffffff6g21/",
  "eg14/7ffdg44/7g47/7g23/7ff7g20/77fff5fffffff7g21/dg43/eg17/7f7g23/7f7f7g31/7g26/"]

/-- Packed bitset 55 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask55 : Nat := sunMask% [
  "eg84/eg213/dg17/eg25/efffffffffeg13/efffffeg29/eg39/7g47/eg23/5g53/dg153/6g14/efffff7g",
  "35/7g94/cfffffffefffefffdfeg49/eg35/eg39/6g17/6g53/5g23/5g141/dg23/dg43/dg53/5fffff7g7",
  "8/7ffff7g49/eg46/7ffffffeg95/eg47/eg172/7ff7fffff5g26/77f7fffffff7g12/7g24/7g25/5g21/7",
  "g21/dg55/7g51/dg13/7g19/5fffffffffeg47/6g19/7g23/5g25/cg11/efffdfdffffffeg28/eg41/cg46",
  "8/eg53/eg107/eg10/cg102/effffdg17/dg95/dg23/dg23/7ffffffeffeg32/effefefffefeg39/dg11/e",
  "ffffffff7ffdg33/effff7g35/7g17/7fffff7eg17/eg11/eg172/7ffffff7g10/7ef7g38/7ffeg50/eefe",
  "ffffffff7ffffffeg10/7g53/effffefffff6g66/eg18/7fffdg91/7fffdg29/dg43/eg17/7f7g23/7f7f7",
  "g31/eg26/"]

/-- Packed bitset 56 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask56 : Nat := sunMask% [
  "eg298/dg17/eg35/eg41/dg29/dg17/dg47/efffff7g17/7g11/5g41/dg305/cg11/efffdfeg63/dg35/df",
  "dg23/dg17/eg219/dg23/dg182/7g184/eg41/eg198/7ff7fffff5ffffffff7g17/7ff7fffffff7g27/dg1",
  "1/7g23/5g37/7fffffdg53/7fffff7g47/dg27/7fffff5g65/dg11/7g23/5g32/effffefffdfdffffffeg2",
  "0/eg35/dfcg11/cg471/7g23/7g26/eff6g47/effffffffeffeg44/eg10/cffffffeg95/effffdffffffff",
  "f7fffffffdg53/7g17/dfffffffff5fdg35/dg33/eg32/effefefffefeg29/6ffffffeffdg11/effffffff",
  "7ffdffeg35/7g35/7g23/7g203/7g17/7ff7g38/7ffeg50/effeffffffff7fffffeg11/7g64/7g18/7ffff",
  "7g65/dg81/5g13/dg29/dg29/6g41/eg15/7f7fffffffff7f6g48/"]

/-- Packed bitset 57 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask57 : Nat := sunMask% [
  "g293/dfffffdffffffefffffeffffeffffffeg17/eg10/cg18/eg22/dffffffeg22/dg11/5fffff4g47/eg",
  "23/4g53/dg153/6g14/efffff7g35/7g11/eg14/eg14/6ff5g41/7fffffefcfffffffff7fefffdfcg45/7g",
  "17/5g37/dg23/4g17/6g53/4g71/dg51/dfdg39/dg23/dg14/7fffffeg11/6fffff7g11/7g17/eg17/6g11",
  "/6g41/7fffffeg16/efffffeg11/7fffff7g119/cg21/dfeg33/dfcg27/dg13/cg198/7ff7fffff5ffffff",
  "ff7g17/7ff7fffffdf7g27/5g35/5f7g35/7fffff5g53/7fffff7g47/dg27/7f7fff5g35/dfdg17/dfffff",
  "ffffdg11/7g23/5g32/effefefffdfdffffffeg20/efffffffeg24/effcffffffffeffcfcg327/7g14/7ff",
  "7ff7ff7g35/dffffffff7g20/5g56/effffeg15/7f6g24/eff6feg12/eg10/6ffffffeffeffffffffeffef",
  "effffffeffeg44/efffffeffffcffffffeg22/eg12/eg11/effffeg24/eg17/effffdffffff7ff7f7fffff",
  "dg12/7g35/7ffdf5g17/dfffffffff5g11/5g23/5fdg23/7ffffffeffeg32/6ffefefffcfeg24/7g11/eff",
  "dg11/effffffff7ffdf7eg35/7g11/7g23/7g23/7g203/7ffffffffeffffffff7ff7g38/7ffeg11/7g41/e",
  "ffffffff7ff7g14/7ffff7g18/7ffff5g24/6ffffefffdf4g23/7g24/eg17/eg22/dfffffffff7fffff5fd",
  "g45/7g17/5g13/dg57/6f6g41/eg17/7fffffffff6g50/"]

/-- Packed bitset 58 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask58 : Nat := sunMask% [
  "g317/eg35/eg41/dg29/dg17/dg47/eg23/cg53/dg305/cg11/efffdfcg63/dg37/dg23/5g71/cg71/dg93",
  "/dg23/dg20/eg11/efffff7g29/eg71/7fffffeg34/7fffff7g141/dg37/eg27/dg13/cg198/7ff7fffff5",
  "g26/7ff7g35/dg35/5f7g35/7g65/7g47/dg27/7fffff5g77/7g23/5g32/effffefffdfdg27/eg35/cg11/",
  "cfcg474/eg20/7g74/effeffffffffeffeg44/efffffeffffcg54/effffeg209/7fffffffffeg32/effefe",
  "fffefeg36/effdg11/effffffff7ffdffeg299/7g17/7ff7g38/7ffeg53/effffffff7ff7g14/7g23/7fff",
  "f7g35/7g23/7g65/dg81/5g13/dg57/7f6g41/eg27/7g50/"]

/-- Packed bitset 59 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask59 : Nat := sunMask% [
  "g299/dg17/eg35/eg89/4g47/eg23/4g53/dg153/6g14/efffff7g35/7g44/dg49/cg11/efffdfeg63/dg6",
  "1/4g71/4g71/dg93/dg23/dg38/7g148/7g420/7ff7fffff5g26/7ff7fffffff7g27/5g35/5g185/5g65/d",
  "g11/7g23/5g32/effffefffdfdffffffeg28/eg27/dg13/cg522/eg47/eg11/eg47/eg10/cffffffeg95/e",
  "ffffdffffff7g10/dg12/7g35/7ffff7g27/5g11/5g25/dg23/7ffffffeffeg32/6ffefefffefeg39/dg11",
  "/effffffff7ffdg38/7g59/7g224/7g41/eg53/eg26/7g53/effffefffff6g23/7g24/eg17/eg22/dg81/5",
  "g13/dg57/6g43/eg17/7fffffffffeg50/"]

/-- Packed bitset 60 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask60 : Nat := sunMask% [
  "g299/dffffffefffffeffffeg24/eg10/eg41/dffffffeg40/cg47/eg23/eg53/dg303/efcg11/efffdfcg",
  "63/dg61/dg71/eg71/dg93/dg23/dg14/7g17/7fffff7g47/7g53/7g40/7fffff7g141/dg65/dg215/7fff",
  "ff5g29/7fffffff7g27/5g35/5f7g177/7fffff5g77/7g23/5g32/effffefffdfdg35/eg27/dffffffffef",
  "fffdg327/7g17/7g50/7g20/5g56/eg20/7g26/eff6g14/eg20/effffffffeffeffffffffeg47/efffffef",
  "fffeg29/eg54/eg17/effffdg99/dg11/dg49/7ffffffeffeg32/6ffefeg45/dg11/effffffff7ffdf7g36",
  "/7g59/7g212/eg11/7g41/eg11/7g41/eg11/7g14/7g53/6ffffefffff7g48/eg17/eg22/dfffffffff7ff",
  "fffdfdg45/7g17/5g71/6g71/eg50/"]

/-- Packed bitset 61 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask61 : Nat := sunMask% [
  "g293/dg23/eg35/eg41/dg29/dg17/dg47/eg23/eg53/dg305/dg11/efffdfcg63/dg61/dg71/eg71/dg93",
  "/dg23/dg14/7g17/6fffff7g29/eg17/6g11/6g41/7fffffeg16/eg17/7fffff7g141/dg65/dg13/cg201/",
  "7fffff5g29/7g71/5f7g177/7f7fff5g101/5g32/effefefffdfdg35/eg24/effdffffffffeffdfdg474/e",
  "g20/7f6g42/eg10/effffffeffeffffffffeffefeffffffeg47/efffffeffffeg29/eg12/eg11/effffeg2",
  "16/effeg32/6ffefeg42/effdg11/effffffff7ffdf7eg299/7g17/7ff7g38/7ffeg11/7g41/effffffff7",
  "ff7g179/7fffff7g47/7g17/7g71/7g122/"]

/-- Packed bitset 62 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask62 : Nat := sunMask% [
  "g311/efffffeffff7fffff7eg10/7eg11/cg17/dg22/5cg22/dffffffdg17/5fffffffff6fffffdg11/7f6",
  "g15/6feg21/dfcg11/5g21/eg11/dfffffffdg311/54ff7f6cffdfcfffffffff5f6ffffffeffffe7ffffe7",
  "ffdg17/5ff7ffff77ff5fdeffdg29/df5cg17/dfffd5fffffdffffff6ffff6g18/effffe6g10/cg16/dc7g",
  "15/dg54/dffffffdfffffdffdg11/dg23/dfdg39/dg20/dffdffdg17/eg11/cffeff5ff5fffff4g20/eg26",
  "/5fffff7fffffeff4ff5g17/effffffff5fffffcg17/dfffdffffff7dff7f75ff5f7fff7fffff556ffffff",
  "7fff7ffffeg23/dff7ff7f77ff7g11/cdeg18/dffddg40/dfdg29/efffdfcg15/ddg11/dg10/ddcg197/7e",
  "ff7fffff5ffefffdeffffdeffffffeffffeeff7g23/ddefffffffffcg35/5f7eg21/7ffffff7fffff7g16/",
  "7g11/7fffff7g23/7ffffff7g10/7ffffff7g46/5ffffff5fff7f7fff5g11/5f7g15/7fffffdf5g15/dddf",
  "fff7g10/dg29/55fffffdg13/dfffdfffffffcffffefffdfdffffdfffffdeffffffeffffefffeg24/dffff",
  "fffeffffdcffcdfeffefeg191/7fffff5g12/7ff55ffff777g12/7ff77ffffdf5g15/55dffffff7ff5557f",
  "ff7fffff55g186/eg14/eff7ff6f6effefffff7f7g39/7feffffffefffff6ff6ffeff6f6ffffffeffeg36/",
  "5ffffffdefffffeffffc6ff55efff5deffffffeffffefffffeg21/55feffffeg204/dfff57ffffff7ffff7",
  "fffff76fff7eg12/effffe6ffe7efffcfeg18/effefffffc576ffe7f6ffcd6ffffffeffeffffffff7ffd57",
  "efffdg28/efffffeg12/7g16/efffffeg18/7ffffe7g10/e7ffffeg200/5ff7ffffffff7ff6g14/7g11/7f",
  "feg23/7ffffffff7ffffffff6g11/effffffff7ff7g168/7g10/7fffff7g11/77g11/7g41/7ffff7g65/7f",
  "6fff7f7fff7fefff7f7g17/eg21/7fffff7fffff7f7fffffffff7f6g36/"]

/-- Packed bitset 63 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask63 : Nat := sunMask% [
  "g311/eg16/7g24/eg40/5cg29/dg17/dg29/7g17/eg35/5g354/effffeg35/eg36/eg35/eg17/dffffdg42",
  "/eg10/eg89/dg120/dg17/eg11/eg35/eg41/7g29/7fffffeg28/7g66/7ffff77g35/dfffdg72/eg34/dg1",
  "2/cg197/7g12/efffdfffffdg13/eg28/eg47/7g29/7g22/7g17/7g30/7g71/5g70/7g41/5fffffdg312/7",
  "g12/7fff7fffff77g12/7fff7g23/dfffffff7fff777fff7ffffff7g186/eg23/eg10/7g41/eg12/7fffff",
  "effff6ffffffeg47/eg11/6fff5eg46/dg211/dg11/7g15/7eg29/eg29/77fff7f7fffd6g18/7fffffffff",
  "dg95/7g217/dg309/7g53/7g72/eg11/efffff7g17/eg35/7g11/eg36/"]

/-- Packed bitset 64 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask64 : Nat := sunMask% [
  "g317/eg35/eg41/dg29/dg17/5fffffffffefffffdg29/efeg23/cg11/5g21/eg11/dfffffffdg317/eeff",
  "dfeg29/eg33/dffeg35/eg22/5g42/eg10/eg17/eg71/dg93/dg23/dg20/eg11/effeff7ff7g26/eg32/7f",
  "fffffffeg20/effffffff7fffffeg32/7f7fff5f7g63/7g11/dg23/dg41/dfdg29/efffffeg39/dfcg198/",
  "eff7fffff5g26/eg38/cg35/5f7eg34/7g65/7g75/7fffff5g29/7g71/5g32/effffefffdfdg27/eg37/de",
  "ffcfffffefeg474/eg20/6g71/effeffeffffffffeffeg44/efffffeffffcg54/effffeg209/7ffffff7ff",
  "ff7g39/efeg29/7efffffeffdg11/effffffff7ffdffeg416/eg191/7fffff7g71/7g65/7f6g63/7fffff7",
  "f7g48/"]

/-- Packed bitset 65 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask65 : Nat := sunMask% [
  "g317/eg35/cg41/cg29/dg17/dfffffffffefffffdg29/efeg23/eg33/eg332/6ff7feeffdfefffffffff7",
  "g13/e7ffffeg24/7fffff7ff5ffeg35/eg22/dfffffdg35/eeg29/7g70/dg53/dg84/eg11/effeff7ff5g2",
  "6/eg32/7ffffffff6ff5g17/effffffff7fffffeg38/df7g63/7g11/dg23/dg73/efffdg41/dfcg197/7ef",
  "f7fffff5g25/eeff7g25/eg45/5f7g29/7g71/7g71/5fff7fffff5g11/7g17/7g71/5g32/effffeg33/eg3",
  "2/efffffeffcffeg479/eg17/7ff6f6fffffffff7g43/eg12/7ff7ffeffef6ffffffeffeg43/defffffeff",
  "ffeg23/efffffeg246/7g34/e7ffefeg33/dff7fffff7ffdf7fffffffffeffffffff7ffdf7g363/eg41/eg",
  "11/eg191/7fffff7g71/7g67/eg15/7g19/eg33/7g11/7f6g36/"]

/-- Packed bitset 66 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask66 : Nat := sunMask% [
  "g311/eg41/cg41/cg29/dg17/dg47/eg23/eg365/76ffffeg29/e7ffffe7g23/7ffff7ffffffeg34/7cg17",
  "/dffffdfffffdg35/eeg100/dg53/dg84/eg11/eg35/eg41/6g29/7fffffeg17/dg82/7g17/eg95/eg47/c",
  "g197/7g12/eg22/eeg28/eg47/7g29/7g71/7g71/7g132/dg89/dg485/eg23/eg52/eg12/7g10/6ffffffe",
  "g46/deg11/6ffffeg17/efffffeg234/dg11/7g16/eg17/eg42/7fffff7ffff7g18/7ffff7g767/eg23/eg",
  "47/6g36/"]

/-- Packed bitset 67 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask67 : Nat := sunMask% [
  "5f1f155f1f315f1f99df9f9bff1f115f1f13ff1f1f5fff11ff9f995f5f117fffbf5f3f11g18/5f3f195f1f",
  "1d5f3f11ffffffdfff115f9f155f1f11dfff99ffffffdf1f80ffffffdf3f93cf5f4fcf1f01ef1ff2cf1f00",
  "ffff21ff1f00g10/80ff1f11ffffffff5ff4cfff44cf3ff9cf1faccf5f44g10/00cf1ff4cf1f0bcfff00ff",
  "ffff4f3f016f2fa35f3f9f4f2f0a6f2f234f3f434f2f004fff05ff2f004fff00efaf88df3f1g12/44fef44",
  "4fff0fffffffff2f0affffffdfff006f2f06ff2f01cfff88ffffffff8ff1fffff5ffffffff4ffeff0ff5ff",
  "ffffff0ff0fffff0ff0ff0ff0ff0fffff0ff0ff0ffffffff4ff4ffffffff2ff1ff8ffcff0ff0g11/0ff8ff",
  "cff0ffffffff0ffffff5f1f9f4f4fffffffffcf4f8f4f0f8f6f8f8fef2faf4fffcfff1f8fef9f8fff0fag1",
  "5/cfefcfff8f4fffcfcf8f8f4f0fcg15/0f8fcf4fcg13/6f6ff26f6fff7ffff3ffffff6f7ff3ff6ff26f6f",
  "f26ffff2ff6ff27f7ff36f6ff26f6ff2ffffffff6ff66feffeef6ff36f6ffe6ffff3g11/6ff6ff66f6ff36",
  "ffff2ffffff6f6fe66f6f6f7f7ff76f6f6e6f6f67ffffffffefee6fff66ff6f666f6f666f7fe76f7f66g12",
  "/7fff77ffffff6f6ffeef6f66ffffffefff6eff6f667f6f676fff6fffffff4f5ff44f6ff57f5ff54f4ffe6",
  "f4ffd5f5ff75f5ff5fffff4ff4ff44f6fff6fcff44fcff6g11/67feff64f6ff54f4ffcg12/cfffff4f4ff4",
  "4f4ff5g12/5f1f316f4fe5ffffff6f0ffaff4f21ffffff4f0f204fff20ff0f204f0f20ef1fa04f0f24ffff",
  "ffff6f644fff255f3f31ff0f2c4f4f20g12/4f0f256f6f674fff20ffffff6f6f6f6f6fffffffffefefef6f",
  "6f6f6fff6f6fefffefff6fff6f6f6f6f6fef6fef6f6f6fffffffff7f7fffef6fefff6f6f6f6f6f6f6fffff",
  "ffefff6f7fff6f6f6f6fefff6fffffff4f0f094f0fffdf1f916f0f0a4f2f015f0f476f0f00cfffccff0f00",
  "4f0f106f0f804f0ff0ffffffffcfec5fdf154fff01ffffff4f2ff0g12/cf0f444f0f094fff40ffffff4f0f",
  "0f4fff215f1f914f0f0a5f1f194f0f0fffffff4fff00ff4f445f5f116f0f80cf4f64ffffffff5f744fcf2c",
  "4f2f014f0f0c4f0ff0ffffffcfff00cf8f8d4f0f014fff4fffffff7f7ff77f3ff37f3fff7f3fffff7ff3ff",
  "3ff37f3ff37ffff3ff3ff37f3ff37f7ff77f3ff3g11/7ffffffff3ff37f3fffffbffbg11/37f3ff77f3ff3",
  "g12/6f0fa06f4fe57f1fd3ffffff6f0f816f0f8f6fff806fff80ff5f916f0f90ffffffef0f80ffffffffcf",
  "ec6fdff46f2fa1ff0f8e6f2fa2g10/806f6fe6ff0f816fffa2g12/4fffa15f1f914f0f0a5f0f014f0f826f",
  "2f2a4fff0fff4f004f2f206f0fa04f0f00ffffffff4fec4fef044faf0f4f2f1c4f0ff0ffffffcfff006f0f",
  "145f3f914fff20ffffffcf4fa0df3f31df1fd1cf8f0affffffcf0fffcf0f21cfff00ffffffff1f40ef8fc8",
  "ef2f22ffffffff4f74cfdf05ffffffcf8ffcff1ff1ffffffcfff08ff0f04cf0f0fffff88ffffffcf8f885f",
  "0f6fff3fb34f8f0a4f0f015f0f036f0f005fff00ff0f124f0f006fff894f0f00ffffffff4f654fcf04cf2f",
  "014f0f0c5f0ffcffffffcffff04f0f444f0f01ffff4fffffffff6f0fff7f3fffffffff6f2fff6fffff6f8f",
  "ff6f0fffff4fff6f0fffffffff6fcfff6f0fffffffff6fefffef4fffffffff6f2g21/6f0fffff0g13/4f1f",
  "024f1fa3ff1f934f9f0a6f3f8b4f1f066f1f226fff22ff1ff34f1f026f1f8f4f9f22ffffffff5f77ffffff",
  "4f3f034fff0eff3ff2g11/66f3f265f1f034fff02g150/4f0f024f0f615f1f914f0f0f4f0f814f0f024f2f",
  "016fff22ff8f00g10/806f0f0fffffffff6f645fef04cfaf894f0f0fcf0ff0ffffffcfff02ef0f044f2f19",
  "6fff23ffffff4f0f004f0f215f9f916f2f6b6f0ff14f0f0a4f0f044fff88ffaf88cfffa87f1f915f0f0fff",
  "ffffff5f644fcf044f6f01ffffff6f2f22g12/5f0f04ffff01ffff44ffffff5f1f73ff1f315fffb15fff3b",
  "5f1f315f5fffdf1ff95fff33ff9ff95f1f317f5ff57f3f33ffffffff5f755fdf355f3f315f1f3f5f1f31ff",
  "ffffdfff31ffffff5f3f31g12/5f1ff15f1f755f1f914f0f0a4f0f014f0f02cf8faf4fff44ff2f00ffffff",
  "6f0f80cf8f88g12/4fff0f4f2f016f2f2e4f1f00ffffffcfff004f0f444f0ff16fff0fffffff4f2f02cf2f",
  "ab7f7fd74f2f0a5fff134f2f924f2f024fff02ffaff64faf126f2f826f2f22ffffffffef765fef0fcf2f13",
  "6f2f2ecfbf8affffffdfff57ff2f264f2f074fff42ffffff7f3f3f6f3fa37f3fb36f6f6e6f2f236f3f22ff",
  "3f3fffffaaff7f666f2f22ff2fa66f2fa2ffffffff6f66efef266f2f23g18/efff326f6f266f6f2b7fff33",
  "ffffff4f0f4f5f0f6f5f1fdf4fff4f5f5f5f5f1f5fffffff6fff6fff8fff4f4f4fffffff4f0f4fffffffff",
  "4f6f6fff6f6f2fff6f0f4f4fff4fffffffcfff5f4f2f4f4f0f4f4fff4g151/4f0ff04f0ff17f5ff54f4ffa",
  "ff2ff14f0ff64f0ff04ffff4ff0ff0ffffff6f2ffa4f0g14/47ffff77f2ff14f0ffc6f0ff0ffffffdffff1",
  "4f2ff44f1ff14g13/1f00ff1fe1ff1f91ff4ffeffff31ffffffff0f00ffff0fff4f00ff8f88ffcfd4ff0f0",
  "4ffffffff4f6fffff3fff2ff3ffffffff0f04g10/00ff2f14ffafabffff00ffffff"]

/-- Packed bitset 68 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask68 : Nat := sunMask% [
  "5f1f115f1f315f1f91df9f9bff1f115f1f13ff1f1f5fff11ff9f995f1f117fffbf5f1f11g18/5f3f115f1f",
  "1d5f1f11ffffffdfff115f1f155f1f11dfff99ffffffcf1f00ffffffdf1f91cf5f4fcf1f01cf1ff2cf1f00",
  "ffff01ff1f00ffffffefff80df1f11ffffffff5ff4cfff04cf3ff1cf1f0ccf5f44g10/00cf1ff4cf1f01cf",
  "ff00ffffff4f2f016f2f235f3f9f4f2f0a6f2f234f2f034f2f004fff01ff2f004fff00efaf885f3f1g12/4",
  "4fef044fff0fffffffff2f00ffffffcfff004f2f04ff2f01cfff88ffffffff0ff1fffff1ffffffff4ffeff",
  "0ff1ffffffff0ff0fffff0ff0ff0ff0ff0fffff0ff0ff0ffffffff4ff4ffffffff2ff1ff8ffcff0ff0g11/",
  "0ff8ffcff0ffffffff0ffffff5f1f9f4f4fffffffff4f0f8f4f0f8f4f0f8f6f2faf4fffcfff0f8fcf8f8ff",
  "f0f8g15/cfef4fff8f4fffcfcf8f8f4f0f8g15/0f8f4f4fcg13/6f6ff26f6fff7f7ff3ffffff6f6ff3ff6f",
  "f26f6ff26ffff2ff6ff27f7ff36f6ff26f6ff2ffffffff6ff66feff66f6ff36f6ffe6ffff3ffffffeffff6",
  "ff6ff66f6ff36ffff2ffffff6f6f666f6f6f7f7ff76f6f6e6f6f67ffffffefefee6fff66ff6f666f6f666f",
  "6fe76f6f66g12/7fff77ffffff6f6ffe6f6f66ffffffefff66ff6f666f6f676fff6fffffff4f4ff44f4ff5",
  "5f5ff54f4ffe4f4ff55f5ff75f5ff5fffff4ff4ff44f4fff6f4ff44f4ff4g11/46feff64f6ff54f4ffcg12",
  "/cfffff4f4ff44f4ff5g12/5f1f314f4f65ffffff4f0ffaff0f21ffffff4f0f204fff20ff0f204f0f206f0",
  "fa04f0f20ffffffff4f644fff255f3f31ff0f2c4f0f20g12/4f0f256f6f674fff20ffffff6f6f6f6f6ffff",
  "fffffefefef6f6f6f6fff6f6f6fff6fff6fff6f6f6f6f6f6f6fef6f6f6fffffffff6f7fffef6f6fff6f6f6",
  "f6f6f6f6fffffffefff6f6fff6f6f6f6f6fff6fffffff4f0f014f0fff5f1f914f0f0a4f0f014f0f034f0f0",
  "0cfff88ff0f004f0f106f0f804f0ff0ffffffffcfec5fdf154fff01ffffff4f0ff0g12/4f0f044f0f014ff",
  "f00ffffff4f0f0f4fff215f1f914f0f0a5f1f114f0f0fffffff4fff00ff4f445f1f116f0f804f4f44fffff",
  "fff5f744fcf044f2f014f0f0c4f0ff0ffffffcfff00cf8f8d4f0f014fff0fffffff7f7ff77f3ff37f3ff37",
  "f3ffbff3ff37f3ff37f3ff37ffff3ff3ff37f3ff37f7ff77f3ff3g11/7ffffff7f3ff37f3fffffbffbg11/",
  "37f3ff77f3ff3g12/6f0f806f4fe57f1f91ffffff6f0f816f0f8f6fff806fff80ff1f916f0f90ffffff6f0",
  "f80ffffffffcfec6fdff46f2f81ff0f8c6f2fa2g10/806f2fa6ff0f816fffa2g12/4fff215f1f914f0f0a4",
  "f0f014f0f026f2f224fff0fff0f004f0f006f0f804f0f00ffffffff4f644fcf044f2f0f4f0f1c4f0ff0fff",
  "fffcfff004f0f145f1f114fff00ffffffcf0f00df1f31df1f91cf0f0affffffcf0fffcf0f01cfff00fffff",
  "fff0f00ef8f88ef2f22ffffffff4f74cfdf05ffffffcf0ffcff1ff1ffffffcfff00ff0f04cf0f0fffff88f",
  "fffffcf8f884f0f2f7f3fb34f0f0a4f0f014f0f034f0f004fff00ff0f104f0f006fff814f0f00ffffffff4",
  "f654fcf044f2f014f0f0c4f0ff0ffffffcffff04f0f044f0f01ffff4fffffffff6f0fff7f3fffffffff6f0",
  "fff6fffff6f0fff6f0fffff4fff6f0fffffffff6fcfff6f0fffffffff6f6fffef4fffffffff6f2g21/6f0f",
  "ffff0g13/4f1f024f1f23ff1f934f1f0a4f1f034f1f024f1f024fff02ff1ff34f1f026f1f8f4f1f02fffff",
  "fff5f77ffffff4f3f034fff0eff1ff2g11/66f3f264f1f034fff02g150/4f0f004f0f215f1f914f0f0f4f0",
  "f014f0f024f0f016fff22ff0f00g10/804f0f0fffffffff4f644fcf04cfaf894f0f0f4f0ff0ffffffcfff0",
  "04f0f044f0f116fff23ffffff4f0f004f0f215f1f916f2f2b4f0ff14f0f024f0f004fff00ff8f88cfff887",
  "f1f914f0f0fffffffff5f644fcf044f2f01ffffff6f2f22g12/4f0f04ffff01ffff44ffffff5f1f31ff1f3",
  "15fffb15fff3b5f1f315f1fff5f1ff15fff31ff9fb95f1f317f1ff17f3f33ffffffff5f755fdf355f3f315",
  "f1f3f5f1f31ffffffdfff31ffffff5f1f31g12/5f1ff15f1f315f1f914f0f0a4f0f014f0f02cf8f8f4fff0",
  "0ff0f00ffffff6f0f80cf8f88g12/4fff0f4f2f016f2f2e4f1f00ffffffcfff004f0f044f0ff14fff0ffff",
  "fff4f2f024f2f235f7fd74f2f0a5fff134f2f124f2f024fff02ff2ff24f2f126f2f826f2f22ffffffff6f7",
  "64fef0f4f2f136f2f2ecfbf8affffffdfff57ff2f264f2f034fff02ffffff7f3f3f6f2f237f3fb36f6f6e6",
  "f2f236f2f22ff3f3fffffaaff6f666f2f22ff2fa26f2f22ffffffff6f666fef266f2f23g18/efff326f2f2",
  "66f2f237fff33ffffff4f0f4f4f0f6f5f1fdf4fff4f5f5f5f5f1f5fffffff6fff6fff0fff4f4f4fffffff4",
  "f0f4fffffffff4f6f6fff6f6f2fff4f0f4f4fff4fffffffcfff5f4f0f4f4f0f4f4fff4g151/4f0ff04f0ff",
  "15f5ff54f0ffaff0ff14f0ff24f0ff04ffff0ff0ff0ffffff6f2ff24f0g14/47ffff74f2ff14f0ffc4f0ff",
  "0ffffffdffff14f0ff44f1ff14g13/0f00ff0f21ff1f91ff4ffeffff11ffffffff0f00ffff0fff0f00ff8f",
  "88ff4fd4ff0f00ffffffff4f6fffff3fff2ff3ffffffff0f00g10/00ff0f14ffafabffff00ffffff"]

/-- Packed bitset 69 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask69 : Nat := sunMask% [
  "g12/dfffddg22/dg11/d9dfffdfffffffdfffd9g18/dffff9dfffddg18/dfffdfffffffdfffdg23/bg13/e",
  "ffffaffff86ffffb7ffff9g12/3ffff93g11/6ffffffcfffffdg21/82ffffffefffafdfffb2g18/7fffdg1",
  "8/bffffcf6ffffdffffff6fffc0effff9g18/6fffff7fffdg11/eg11/c0ffffc7ffffefefffdag47/4ffff",
  "f4g17/3fffff8g29/cg17/4g58/bfffffbg11/9fffff9g41/dg199/7g27/efffffefffffff6fffeg11/eg1",
  "3/7g11/7fffffffffefffffffefffefffffefffffeg60/4fffff54fffffeffffdg18/7fffffcffff55ffff",
  "cg18/4ffff77g57/bg17/bbfffff9dfffbdg12/dfffbfdffff9fffffdffffbg25/dffffbg64/eg35/eg11/",
  "eg11/eg11/eg25/dfff91g22/85ffffccfffff57fff9ffffff15ffff0g10/ec5fff9f4fffcfffffff5g23/",
  "7fffbf4fffd2g18/dfff9g13/7g15/e6fffffd5fff91ffffffdfffecg11/e7fffff5fffc15fffccdg11/df",
  "ffd1dfff9fffffef5fffdg54/7ffffff7ffff7fffff7fffffbg11/7g36/7ffff7g65/7fffff1fffff4g11/",
  "0g11/eg17/eg17/5fffff7g11/2g23/7g17/bffffeeefffeffffff3efffe2effff3fffffbg10/efefffffe",
  "fffeg19/effff2g12/effff3g18/dfffd1g22/a5cfff84g10/c8effff9ffffe6g11/6dg11/dffffdg12/cf",
  "ff88g202/bfffff8fffffcfffff9g17/9g11/efffffdg11/eg23/9g35/9g25/7fffbfffffffdfff9f7ffff",
  "fdfffbg19/7fffff7g23/7fffbfffffbg169/dffff5g22/d5g11/1g16/dg12/5dfffffffffd9g18/dg41/5",
  "g17/7ffffeg17/9dffff97ffff7g24/5ffff1ffffff7g22/7g11/6g162/dg29/dfffdg19/dfff9g31/dfff",
  "bfffffffdfff9g17/9g23/d7g16/beffffffdfffc6fffff7effffefffff7ffffaeg12/dfffdfcffff7ffff",
  "ffdfffbg11/d7ffffe7ffffaffffff6g18/7ffff7g17/eg10/eefffff77ffff7fffff77fffe6g11/eeffff",
  "f7fffeg19/effff66fffe7efffff7g23/dfffdg29/efffffffdfffcg23/eg17/cfdg11/dfffffdfffdffff",
  "feg174/5g17/eg17/5g11/bg17/4g11/7g23/1fffff7g34/91g22/a4ffffaffffff7ffff88fffff5ffff84",
  "g10/efffffbffffff7g10/ag17/b7ffffafffff9fffffff"]

/-- Packed bitset 70 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask70 : Nat := sunMask% [
  "g16/dg35/d9ffffdg11/d9g23/dffffddg34/dg186/bg29/9g71/bg184/bfffffbg11/9fffffdg41/dg241",
  "/eg59/eg83/efffffeg59/eg327/dg23/ddffffddfffffdffffdg12/dg18/eg41/efffdg23/9g41/dg12/d",
  "g22/d9ffffddg16/ddg347/bffffffeg22/bfffffbg12/eg29/eg22/bg328/bg17/bg107/9g29/bg11/dg1",
  "1/bg59/bg635/dg59/bg11/9g17/9g23/dg17/bg35/bg17/dfeg15/bg11/dg11/bg97/eg29/efffffeg394",
  "/dg35/dg40/9g41/dg11/9g17/bg17/bg23/bfffff9fffffff"]

/-- Packed bitset 71 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask71 : Nat := sunMask% [
  "g16/ddg22/dg11/d9ffffdg11/d9g23/dffffddg22/dg11/dg23/bg18/bffffbfffffbg18/bg52/bbg10/b",
  "fffffbbg22/dg18/bg22/dffffff9g52/d0ffffdg12/bg47/7fffff7g17/3fffff9g29/dg17/5g366/eg59",
  "/eg76/4fffff5efffffeffffdg24/effff5fffffcg18/eg327/99g22/ddffffdcg10/9ffffff9fffff8g11",
  "/cffffdg41/bfefffdbg22/bg30/eg10/b3g11/eg11/eg11/3g23/3g71/7g17/7fffffbg11/7g107/7ffff",
  "f1fffff4g11/8g11/eg53/bg41/bfffffeeg16/2fffff3fffffbg12/eg29/effff2g12/effffbg23/1g22/",
  "b5efff9dg10/d9effff9fffffeg29/dg16/bag328/9g29/bg11/9g11/bg59/bg197/dg12/9g16/dg12/5g1",
  "0/d9g107/9fffff7g29/5g238/dg23/9g35/bg11/9g17/9g23/dg17/bg35/bg17/dfeg15/bg11/dg11/bg1",
  "73/dg41/dg41/dg23/dg180/5g35/5g11/bg17/5g35/9g40/bg23/bg17/9g11/9g35/bg23/bfffff9fffff",
  "ff"]

/-- Packed bitset 72 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask72 : Nat := sunMask% [
  "g12/dfffdg35/dddfffdg12/dg18/dfffffdfffddg18/dfffdfffffffdfffdg37/effffeffffc6fffff7g4",
  "2/cfffffdg35/dg51/cg24/dg40/eg11/ccffffcg60/6fffff6g17/7fffffcg29/dg17/dg324/7g41/7g29",
  "/7g106/4fffff55g10/dg24/cg10/cg18/4g261/eg23/eg37/dfffdg24/dfffffcg10/dffffffdfffffcg1",
  "0/ecdg17/dg29/cfffdg23/dg30/6g10/ddg11/eg22/cg23/ddffffdg216/dfffffdg11/cg11/eg35/dg64",
  "/eeeg10/7fffff7fffff7g16/efeg29/effffeg472/dg25/7g11/dg41/7g23/7g341/7g22/dfffffdg42/7",
  "g197/dg89/dg11/dg21/dg23/dg25/dg41/dfffdfdg11/dg15/dg181/dfffdg37/dfffdg41/dfdg11/dfff",
  "ffdfffdg198/eg47/4g35/dg65/dg11/7g11/5fffffcg10/eg23/eg29/dfffffff"]

/-- Packed bitset 73 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask73 : Nat := sunMask% [
  "g12/dfffdg37/dfffdg31/dfffffdfffddg30/dfffdg37/eg10/7fffff7g35/7g34/efffffffefffefffff",
  "f7g46/eg24/dg28/dg11/eg17/efffffefefffdg48/7fffff7g17/7g420/7g29/7g29/eg76/5ffffff5g10",
  "/dg18/7fffffdg10/dg18/efffff7g255/eg23/eg11/eg25/dfffdg24/5fffffdffffff7fffdffffff5fff",
  "ff7g10/ed5fffdfdfffcfffffff5g29/5fffd7g22/dg30/7fffffdffffd7g34/cg23/ddg10/eg341/efeg1",
  "0/7fffff7g24/efffffeg23/eg22/7g334/eg41/eg77/dg25/7g11/dg430/dg246/dg101/dg45/dg25/dg4",
  "1/dfffdfdg11/dg94/77g10/7fffff7g12/efffffffffeg19/efffffffffefffffff7g23/dfffdg37/dfff",
  "dg23/eg17/dfdg11/dg15/eg240/5g35/dg82/dg47/eg23/efffffdfffffff"]

/-- Packed bitset 74 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask74 : Nat := sunMask% [
  "g10/7f7g17/7fff7fffff7g13/7ffff77g29/7fffff7fff7fffff77g12/7fff777fff77g42/effffeffff4",
  "4g10/55g11/7g17/6effff4effffdefffecg16/66effffeffff7fefffddg29/eg10/7fffff44g10/55ffff",
  "66fffffdg40/7eg10/66ffff4ffffff7fffffdg29/eg17/6g23/5g35/dg17/6g17/dg300/efffff7fffff6",
  "g35/6fffff6g23/7g11/6g29/7fffffeg28/76g17/7g16/56fffffeffffdg24/6ffff56ffffeg12/efffff",
  "6ffff67g35/7g21/7g11/7f7fff77fffff5g23/5fffff5ffff7d7fff7g13/7fff777fff77fffffdg167/7f",
  "ffffeffffff7fff7f6fff44g12/6fffff6ffff5g16/ec7fff557g11/7ffff4g12/efff66ffffddefffddg2",
  "9/eg28/55ffff77effffdg16/7ffffffcefffc7efff6efffff4ffffffefff66eg15/dg157/efffeg25/6ff",
  "fc4g11/56ffff6g22/ee6ffff4effffdffffff7fffeeg12/6fffe6ffffd5g18/efffef7ffff56g11/7ffff",
  "f7fff6eg10/776fff666ffff5g16/eceffff4g12/7ffff4ffffffefffff6fff5e7fffddeffffdg23/5ffff",
  "feg17/5g16/66fffffdg23/5g11/cfffff5g10/7efffffeffff5fffffdg301/eg11/eg11/6fff7e6ffff6g",
  "11/76fff66g30/6fffe76fff4efffff6g12/6fff66ffffdfeg161/efff6f7ffff7g12/6fff7e6fff67g10/",
  "77g28/667fff66efffefffff7ffffff6ffffffefff66efff66g24/eg11/6g11/7ffffe6ffff4g11/deffff",
  "e7ffff5g18/6ffff4g12/7ffff6g17/6fffff5fffffdg160/7f7fffff7g11/6fff7g17/7fffffffeg23/6f",
  "ff5f7fffdf6fff7g13/efff7f6fff5fffffffefffdg17/eg71/7fffff4fffffdfffffefffffeg11/7fffff",
  "6fffff5g167/7fffffffeg15/7g47/6fefffefffffffefffcg17/7fefff4fffff5fffffdg163/7ffff57g1",
  "1/7g22/5ffffff7g22/5ffffff7ffff7fffffdfffffdg11/77ffff7fffffdg22/effffff5fffffeg16/44g",
  "11/5ffffeefffff5g16/6fffff7ffffff7g10/64g10/66ffff56g10/dfffffff"]

/-- Packed bitset 75 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask75 : Nat := sunMask% [
  "g184/77g10/dg12/7g17/7g34/77g10/7fffffdg30/eg16/5g17/77g58/76ffff5g12/dg47/7g23/7g53/7",
  "g324/7g41/6fffff6g23/7g77/6g34/d6fffffeg29/effff5g24/7ffff77g35/7g21/7g13/7fff77fffff7",
  "g29/5ffff7f7g17/7fff77g185/eg36/eg27/dg43/efffddg29/eg28/77ffffffeg34/7ffff7g17/77g221",
  "/56ffff6g23/e6fffffeg11/7g17/6ffff7g35/5g22/7g17/77fffff7g95/5fffffeg17/5g16/77g58/7g1",
  "1/7g319/eg39/7g41/7g19/6fff7fffffffeg172/7g16/7g17/77g29/7ffff7g36/7g53/eg17/dfffffeff",
  "fff7g59/7g11/dg202/7g65/7fffff5g11/dg95/5g29/7fffff7fffff7g239/7g17/dg17/7fffff5g180/5",
  "g35/5g29/7g11/7g29/7g35/5fffffeg16/ddg11/7fffffeg22/7fffff7ffffff7g22/7fffff77g10/dfff",
  "ffff"]

/-- Packed bitset 76 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask76 : Nat := sunMask% [
  "g10/7g19/7fff7fffff7g13/7ffff77g39/7g19/7fff7f7fff7g43/eg53/eg93/7fffff56g17/7g58/7fff",
  "ff5g12/dg47/6g23/7g372/efffff7fffff6g35/6fffff6g23/7g41/7fffffeg65/6fffffeg59/7ffff77g",
  "35/7g21/7g24/7g34/7f7g17/7fff777fff7g180/eg101/eg41/eg71/7ffff7g17/7g205/6ffff6g12/6ff",
  "ff7g24/6g10/dffffff7g17/6ffff6g58/7g17/77g64/7g36/dg23/7g76/7g11/7g319/eg11/6fff7f6fff",
  "f6g12/7fff77g35/7ffff5g19/6fff76ffffffeg161/eg23/6fff7e6fff7g43/7g15/7g13/efffffefff7e",
  "g24/eg11/7g11/7ffffe6g23/7g23/6g17/7g22/eg11/dg160/7fffffff7g11/6fff7g25/eg53/efff7f6f",
  "ff5fffffffefffdg95/dfffffdg23/7fffff7fffff7g175/eg15/7g65/dg17/7fffff5fffff7g175/7g11/",
  "7g64/7g24/7ffff7g35/dfffffeg16/dg18/eg76/dfffffff"]

/-- Packed bitset 77 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask77 : Nat := sunMask% [
  "g30/7g23/7g41/7g10/7g12/7ffff77ffff7g42/effffeffffd6g23/7g18/effff6fffffdeg35/effffdg2",
  "9/eg16/d6g65/eg23/7fffffdg47/6g396/efffff7fffff6g35/7fffff7g23/7g11/eg35/eg65/6g65/7ff",
  "ff7g36/7g46/7g23/7g12/7g17/7fffff7ffff7fffffdg167/7fffffeg30/7fffff7g23/7ffff7g12/7fff",
  "f6g12/effff6ffffdfeg105/d7g11/cg220/dg13/6g28/eg36/6ffff6ffffd7g29/77g35/7fffff7ffff7g",
  "23/7g12/7g17/7fffff7g142/eg347/7g12/7g40/77g10/7g12/7ffff7ffffdg163/eg23/6ffffefffff7g",
  "41/eg23/6ffffffefffffeffff6g36/7g11/7ffffefffffeg60/7ffffeg17/eg180/7g77/7g23/7g15/dg1",
  "37/dg257/dg23/dg11/dg163/7fffff7g11/7g52/dg23/dg23/dg35/eg16/d7g17/eg35/7g11/cg16/d6g1",
  "0/dfffffff"]

/-- Packed bitset 78 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask78 : Nat := sunMask% [
  "g174/effffeffffc6g23/7g24/eg93/cg17/e7fffffdg52/eeffffcg12/dg47/6g23/7g372/efffff7g41/",
  "7fffff7g23/7g112/56g10/dg24/6ffff5g24/6ffff7g83/5g29/7ffffff7g17/7g16/dg167/7g23/6g12/",
  "6fffff7ffff7g16/ee7fffff7g11/7g22/7ffffffeg64/5g40/c7ffffeg35/dg204/5fffff7g23/eg41/7g",
  "24/efffeffffff7g22/eeg11/7ffffe6fffff7g16/eeeg29/eg46/7g40/e6g426/efffeg31/7fffff7fffe",
  "g19/6fffefffffffeg161/efffff7ffff7g12/6fffffffffeg12/7g28/ee7fffffefffeg19/efffeeefffe",
  "7g24/eg23/7ffffefffff6g11/dffffff7g41/7g22/7g11/dg238/dg47/dg95/dg299/dg23/dg180/5g35/",
  "5g29/dg11/7g29/7g59/5g11/7ffffeefffff5g16/eg12/7g22/effffff7g10/dfffffff"]

/-- Packed bitset 79 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask79 : Nat := sunMask% [
  "g16/ddg12/7fffdfffffdg11/dd7ffff7g30/dfffdd5fffdddfffd5g12/5fffd55fffd5dfffddg18/dffff",
  "7eg11/effffeffffc4g11/eg11/6g18/dfffd5cffffdcffffedfffd5g18/dfffdfcfffedg22/dffffffeg1",
  "6/c4g10/cdffffe7fffffcg17/cg22/deg10/eg12/7fffffdg47/6g17/6g23/cg17/dg336/efffff7ffff7",
  "6ffffeg17/eg11/e7ffff67ffff7g18/7ffff7ffffffeffffefffff6g11/eg11/76g17/dfffff7ffffd6g3",
  "4/cefffff7ffff5g24/5ffff5fffffcg18/5g41/7g22/5g23/5g18/5ffff5dffff7fffffd5g17/dfffff7f",
  "fff75ffffdg12/eg11/eg11/6g21/efefffeg37/6fffff7g11/efffefffffff7fffffefffeg13/cg16/eg1",
  "0/dffffff6g10/df6fffff7ffff7g16/ee5ffff77g11/5ffff6g12/dfffd7dfffdf6fffeg41/dg17/ddg40",
  "/c7ffffeefffffcg10/eefffffdg10/cg167/d7g12/efffdfffffcg13/eg27/eeg16/eg24/7ffffd7g18/e",
  "fffeffffff7effffeffffffeg10/eg11/effffe6fffff6g16/eefffff7eg16/6g17/7fffff7efffeg24/7g",
  "41/7g29/7g60/dg27/dfffffddg10/dg12/dg24/dfffdddfffddg23/dffffddg162/dg47/7g35/5fffdf7g",
  "23/7g11/dg161/efffff7ffff7g12/6g10/7g10/eg29/eeg10/ef7g10/6ffffffeffffefffff77g23/efff",
  "efffffddeg11/6fffdefffffeg10/ccffffee7g41/7ffffeg186/dfffffdfffff7g16/eg17/effffff7fff",
  "f6g18/dfffff7ffff77fffee5ffff6g12/7ffff77ffff7ffffeg13/dfffffffffdg67/dfffdfdg11/dfffd",
  "g193/dfffdg83/dfdfffdg13/dfffdg11/dg157/efffff7fffff6ffffeffffff6ffffefffffeg11/cfffff",
  "f7ffffeg17/c7g10/dfffffc7ffffeg17/dfffffd7g21/eg12/eg17/5g16/eeg22/eg12/7g10/d4g16/d5g",
  "10/cfffffff"]

/-- Packed bitset 80 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask80 : Nat := sunMask% [
  "g17/dg22/dg11/ddg36/dfffffdfffdffffffdg12/dfffdfdffffddfffddg23/7g12/effffeffffc4g23/7",
  "g24/efffffeg35/effffdg29/eg16/cg11/ddg11/dg17/cg23/eg10/eg12/7fffffdg47/6g396/efffff7f",
  "ffff6g35/7fffff7g23/7g11/eg65/eg34/deg10/dg24/5g29/5g88/dg18/dfffffdg29/dg11/dffffdg24",
  "/eg11/6g27/eg37/7fffff7g11/efffefffffff7fffffeg17/cg16/eg17/6g12/6fffff7ffff7g16/ee5ff",
  "fff7g11/7ffff6g17/7ffffffeg64/dg40/c7g11/cg10/eeg251/eg41/7fffff7g18/efffeffffff7eg22/",
  "eg16/e6fffff7g16/eeg23/6g23/7g450/dg47/7g35/7fffff7g35/dg161/efffff7ffff7g12/6g10/7g40",
  "/eeg10/eg12/6ffffffeg10/7g24/eg11/eg11/7ffffefffffeg11/dffffff7g41/7g197/dfffff7g65/df",
  "ffff7fffff7g23/7g29/dg77/dfffdfdg209/dg87/dg19/dfffdg11/dg163/7fffff7g11/7g22/dffffff7",
  "g22/dg18/7g29/7g21/eg30/5g16/eeg22/eg12/7g11/6g17/7g10/dfffffff"]

/-- Packed bitset 81 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask81 : Nat := sunMask% [
  "g30/7g23/7g41/7g10/7g12/7ffff77ffff7g24/dg27/d6g23/6g23/7cfffffcg29/dfffdfcg34/eg17/4g",
  "23/eg17/cg22/deg23/7fffffdg47/6g396/eg10/76ffffeg17/eg12/7ffffe7g23/7ffff7ffffffeg34/7",
  "eg17/dg11/eg35/eg65/dg41/7g46/7g23/7g12/7g17/dg10/7dffffdg24/eg11/6g65/7g29/7fffffeg52",
  "/6g12/6fffff7g22/e7ffff77g11/7ffff6g12/dfffd7dfffdfeg105/d7g11/cg197/7g12/efffffffffdg",
  "13/eg28/eg41/7ffffd7g29/7g47/7g23/7g17/7g23/7g29/7g468/7g35/7fffff7g197/eg23/6g10/7g41",
  "/eg12/7g10/6ffffffeg10/7g36/eg11/6ffffefffffeg60/7ffffeg186/dg11/7g16/eg29/6g24/7ffff7",
  "7fffff7ffff6g12/7g10/7g18/dg83/dg209/dg107/dg185/7g11/7g52/dg18/7g28/dg35/eg17/5g17/eg",
  "35/7g10/deg16/d7g10/dfffffff"]

/-- Packed bitset 82 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask82 : Nat := sunMask% [
  "g156/dffff7eg34/eg11/6g24/cfffffcg29/dfffffcg34/eg17/7g23/cg17/eg23/eg23/7fffffdg47/7g",
  "17/eg378/eg10/76ffffeg29/e7ffffeg24/7ffff7ffffffeg34/7g18/dg10/deg34/eeg10/dg54/dg64/d",
  "g23/dg18/dffffdg47/dg12/eg11/eg11/6g65/6g29/7fffffeg17/cg34/7g12/eg28/edffff7g17/eg12/",
  "dffff7ffffffeg118/cg197/7g12/eg23/eg28/eg41/7fffff7g18/eg10/7effffeg29/eg11/6g17/effff",
  "f7g17/eg23/7g162/dg34/dg23/dg30/dg28/dfffffdg210/7g35/7fffff7g197/eg23/eg10/7g41/eg12/",
  "7g10/effffffeg46/deg11/6ffffeg17/efffffeg246/7g41/7ffff7g18/dg11/7g34/7g312/dg107/dg35",
  "2/5g17/eg35/7g11/cg17/5g18/"]

/-- Packed bitset 83 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask83 : Nat := sunMask% [
  "g161/7eg21/ccg23/6g30/eg35/effffdg29/eg16/eeg10/cdg11/cg17/cg23/eg10/eg12/7fffffdg47/6",
  "g59/dg336/eg10/76ffffeg17/eg12/7g10/7g18/7g11/effffeg29/7g30/eg34/dg11/dg24/dg10/dg18/",
  "dg64/dg23/dg18/dfffffdg10/dg35/dg24/eg11/6g65/eg21/efffffff7fffffeg52/6g12/7g10/7g16/e",
  "e5g22/eg12/dfffd7ffffff7g64/dg40/cg12/cg10/eg209/eg41/eg17/eg53/effffff7eg46/6g24/eg16",
  "/eg23/7g450/dg47/7g35/dfffdf7g35/dg161/eg10/7g12/6g10/7g10/eg29/eeg10/eg12/effffffeg11",
  "/7g23/eg11/eg11/6g10/eg11/dg53/eg192/dfffff7g41/7g23/dg11/7g53/dfffffffffdg67/dfffdfdg",
  "317/dfffdg11/dg157/eg11/6ffffeffffff6ffffefffffeg18/7ffffeg18/7g47/7g21/eg30/5g40/eg24",
  "/eg16/d5g10/dfffffff"]

/-- Packed bitset 84 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask84 : Nat := sunMask% [
  "ffffffffdfffdfdfdg25/dffffdffdfdddfdfddg11/dg18/dfffffdfffddfffffdffffffdfffdfdfdfdfdf",
  "dffddfffdg12/7ffffffff7fffef7fffffffffeffff7ffffc7fffff7g17/7g30/efdg23/5fffffffefeg31",
  "/6g14/7ffffcfffffffffefcdffffffffeffdg17/5g10/dfffffffff6feg11/cfff7fdfffefe7fffffdfff",
  "fffffeg17/7g20/7fffff7g17/7fffffdg29/dg17/dffdfffffdg159/6f7fffffefff7g29/6fffffff7fff",
  "7f7fff7feg17/7fffffffffefefffffffff7g19/7fffffffffeg11/efffffefefff7f7fff6f6g26/7ffeff",
  "f7f7ff7g11/7g12/7g11/efffffff6fffffffffefffffff7fffffeff7g12/6f7g11/5fffefeg26/dff4ffd",
  "df7fffffcffdg18/7fffffdfffffffdffdg18/5f5fffdfcffdg18/efcfffffffffefeg19/edfffffdffcfe",
  "fffdfffffdffdfffffdffffffffefefdfffffdg10/dg30/cffffdffffff7g17/efefffffffff6g11/eg47/",
  "efffef7fffff7fefffffffffefffefffffff7fffefeg15/efffefffdfdfdfffeg14/7fffff7ffffffffeff",
  "f7fdfdfffdff7fffff7ffffffffcfef5fffdfdfffcfffffff5ffff7g14/dfffdfdfff5fffdg21/dfdg30/7",
  "fffffdffffddffdg17/dfffffdfffffefcfffdfddff4ff5g10/cdffdfffffcfedg158/6fffffcfffffdg35",
  "/dfffff5g23/efffffdg11/dg23/7fffffcg21/eg11/ef7fffffffffeg11/efffffff7fffff7ffffffff7g",
  "24/eg13/7ff7g23/7g320/6g19/cfffffffff6fcg29/efffffdg33/7fdg19/7f7fffdfdfffffffff7g23/7",
  "fffffff5fff5f5fff7g29/dfffdf7g29/dfdfffdg305/dfffff5fffffef6fffffffff6g10/7ffffffffeff",
  "ddffffd7g31/efffffffff7ffff7g12/7f7g165/7f7fffffffffdfdfff7f7g29/7fffffffff7fdg21/5g11",
  "/7fffff5g11/dfffff7fffffffdfff7g17/dfffffff7fdg23/dfdg11/dg29/dfffdfdg11/dg23/dg31/7ff",
  "fff7g29/7ffffffff7fffff7fffff7g78/dg43/cfffdfffdg21/cg11/efffffdfdfdg11/dfffffdf7fdfff",
  "cfffffffdg151/6f6fffefefff7fffff6f6fffffffff6g10/dffffffff6fffffffff7g22/d7fffffffefff",
  "ffffff7f6ffdg11/dffffff7fffff6g19/dfffff7g26/5g10/efffdfffffcff5fffff5ffffffffcfefffff",
  "ffffeg11/4feg15/7fffffefefffffdfffffff"]

/-- Packed bitset 85 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask85 : Nat := sunMask% [
  "g12/dfffdg37/dfffdg31/dg41/dfffdg12/7g35/7fffff7g84/eg51/cg24/dg17/dg10/dg11/eg78/7fff",
  "ff7g17/7g366/efffffefffff7g41/7g29/7g29/eg29/6g53/dg29/7fffffdg197/7g29/7g63/ef7g21/eg",
  "29/efffffffdfffdg24/7g12/7fffdffffff7fffff7g10/ef5fffdfdfffcfffffff5g29/5fffdg23/dg30/",
  "7fffffdg40/cg23/ddg354/eg47/eg381/dg11/dg29/efffffdg55/7g41/7g11/dg389/5g28/7g11/ddg47",
  "/7g197/dg101/dg45/dg23/dfdg47/dg112/7fffff7fffff7g126/dfffdg41/dfdg11/dg256/dg35/dg160",
  "/dfffffff"]

/-- Packed bitset 86 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask86 : Nat := sunMask% [
  "g12/dfffdg35/dg37/dfffffdfffddg18/dfffdfffffffdfffdg37/efffffffffc7g23/7g118/cg24/dg17",
  "/dg34/cg66/7g23/7fffffdg29/dg17/dg318/efffff7g41/7g29/7g112/dg11/dg24/dg10/dg18/5g88/d",
  "fffffdg12/dfffffdg10/dg30/dg41/7g63/ef7g21/eg66/7g12/7g10/7fffff7g10/ef5g17/5g29/7g64/",
  "dg40/cg23/cg319/eg58/7g24/eg381/cg11/dg29/efffffdg35/dg115/7g35/dg329/7g10/7g11/dg48/7",
  "g197/dg89/dg11/dg45/dg67/dfffdfdg11/dg285/dfdg11/dfffffdfffdg246/dg101/5g23/5fffff5g10",
  "/eg53/dfffffff"]

/-- Packed bitset 87 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask87 : Nat := sunMask% [
  "g12/dfffdg35/dg37/dg23/dfffdfdfffdffffffddfffdg12/7g34/c7g23/7g30/eg35/eg51/cg11/cdg11",
  "/dg17/dg34/cg12/7fffffdg47/7g59/dg17/dg312/efffffefffff7g41/7g29/7g11/eg34/7g12/eg89/d",
  "g29/5g63/edg10/eg12/dg18/dfffffdg10/dg35/dffffff7g29/6g59/eg23/efffeg13/eg15/eg49/7g10",
  "/7g16/ef5g47/7g64/dg40/cg12/dg10/cg343/eg34/7g24/eg40/7g340/dg11/cg29/efffffdg35/dg19/",
  "7fffffdg47/7g35/dfffdf7g35/dg305/dg34/7g11/dg234/7g11/dg71/dg11/7g17/dfffff7g29/dfffff",
  "ffffdg67/dfffdfdg297/dg13/dfffffdfffdg11/dg151/7fffffefffff7g17/6g52/d7g100/5g10/eg29/",
  "eg53/dfffffff"]

/-- Packed bitset 88 in the quad geo8r02neg y certificate. -/
noncomputable def certificateQuadGeo8R02NegYMask88 : Nat := sunMask% [
  "g12/dfdfdg37/dfdfdg31/dg23/dfffdfffdfffffffffdfffdg12/7ffffffff7g20/7fffff7fffff7g17/7",
  "g30/efdg33/eg51/cg21/effdg17/dg20/eg17/7fffffeff7g14/eg38/7fffff7g17/7g222/efffffffeff",
  "f7g29/6g11/7fffffffeg27/efeg29/7g21/efffffefffff7f7g32/7ffffff7g16/7g12/7g11/efffffffe",
  "g17/7fffffeff7g12/eg53/dfffffffeg21/7fffffdg29/7fffffffeg23/eg31/edffffffffdg11/dffdg1",
  "4/efefdfffffdg10/dg42/7g29/7g73/eg13/eg29/efffffffdfffdg18/7g29/7fffff7g10/ef5fffdfdff",
  "fcg37/7g58/7fffffdffffffffdg17/dg11/efcfffffffffcffdg10/cdffdg167/6fffffefffffdg65/eff",
  "fffdg11/dg23/7g51/eg11/efffffff7g39/eg40/7g340/dfffffffff7fdg29/efffffdg57/7g39/7fffff",
  "ffdfffdg35/dfffdg33/dfffdg311/5g17/eg10/7g11/ddg65/7f7g165/7f7fffffffffdfdg47/dg51/dff",
  "fff7g11/7g27/dg23/dg13/dg35/dg67/7g35/7g14/7fffff7g122/dg29/cg11/efffffffdg13/dg13/dff",
  "fffffdg153/eg27/eg10/dg41/dffffffffeg26/dg80/dfffffcffffffff5g20/eg11/cg23/efffffffdff",
  "fffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R02NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R02NegYMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R02NegYMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R02NegYMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R02NegYMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R02NegYMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R02NegYMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R02NegYMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R02NegYMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R02NegYMask9
private noncomputable def m9 : Nat := certificateQuadGeo8R02NegYMask10
private noncomputable def m10 : Nat := certificateQuadGeo8R02NegYMask11
private noncomputable def m11 : Nat := certificateQuadGeo8R02NegYMask12
private noncomputable def m12 : Nat := certificateQuadGeo8R02NegYMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R02NegYMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R02NegYMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R02NegYMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R02NegYMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R02NegYMask18
private noncomputable def m18 : Nat := certificateQuadGeo8R02NegYMask19
private noncomputable def m19 : Nat := certificateQuadGeo8R02NegYMask20
private noncomputable def m20 : Nat := certificateQuadGeo8R02NegYMask21
private noncomputable def m21 : Nat := certificateQuadGeo8R02NegYMask22
private noncomputable def m22 : Nat := certificateQuadGeo8R02NegYMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo8R02NegYMask24
private noncomputable def m23 : Nat := certificateQuadGeo8R02NegYMask25
private noncomputable def m24 : Nat := certificateQuadGeo8R02NegYMask26
private noncomputable def m25 : Nat := certificateQuadGeo8R02NegYMask27
private noncomputable def m26 : Nat := certificateQuadGeo8R02NegYMask28
private noncomputable def m27 : Nat := certificateQuadGeo8R02NegYMask29
private noncomputable def m28 : Nat := certificateQuadGeo8R02NegYMask30
private noncomputable def m29 : Nat := certificateQuadGeo8R02NegYMask31
private noncomputable def m30 : Nat := certificateQuadGeo8R02NegYMask32
private noncomputable def m31 : Nat := certificateQuadGeo8R02NegYMask33
private noncomputable def m32 : Nat := certificateQuadGeo8R02NegYMask34
private noncomputable def m33 : Nat := certificateQuadGeo8R02NegYMask35
private noncomputable def m34 : Nat := certificateQuadGeo8R02NegYMask36
private noncomputable def m35 : Nat := certificateQuadGeo8R02NegYMask37
private noncomputable def m36 : Nat := certificateQuadGeo8R02NegYMask38
private noncomputable def m37 : Nat := certificateQuadGeo8R02NegYMask39
private noncomputable def m38 : Nat := certificateQuadGeo8R02NegYMask40
private noncomputable def m39 : Nat := certificateQuadGeo8R02NegYMask41
private noncomputable def m40 : Nat := certificateQuadGeo8R02NegYMask42
private noncomputable def m41 : Nat := certificateQuadGeo8R02NegYMask43
private noncomputable def m42 : Nat := certificateQuadGeo8R02NegYMask44
private noncomputable def m43 : Nat := certificateQuadGeo8R02NegYMask45
private noncomputable def m43c0 : Nat := certificateQuadGeo8R02NegYMask46
private noncomputable def m44 : Nat := certificateQuadGeo8R02NegYMask47
private noncomputable def m45 : Nat := certificateQuadGeo8R02NegYMask48
private noncomputable def m46 : Nat := certificateQuadGeo8R02NegYMask49
private noncomputable def m47 : Nat := certificateQuadGeo8R02NegYMask50
private noncomputable def m48 : Nat := certificateQuadGeo8R02NegYMask51
private noncomputable def m49 : Nat := certificateQuadGeo8R02NegYMask52
private noncomputable def m50 : Nat := certificateQuadGeo8R02NegYMask53
private noncomputable def m51 : Nat := certificateQuadGeo8R02NegYMask54
private noncomputable def m52 : Nat := certificateQuadGeo8R02NegYMask55
private noncomputable def m53 : Nat := certificateQuadGeo8R02NegYMask56
private noncomputable def m54 : Nat := certificateQuadGeo8R02NegYMask57
private noncomputable def m55 : Nat := certificateQuadGeo8R02NegYMask58
private noncomputable def m56 : Nat := certificateQuadGeo8R02NegYMask59
private noncomputable def m57 : Nat := certificateQuadGeo8R02NegYMask60
private noncomputable def m58 : Nat := certificateQuadGeo8R02NegYMask61
private noncomputable def m59 : Nat := certificateQuadGeo8R02NegYMask62
private noncomputable def m60 : Nat := certificateQuadGeo8R02NegYMask63
private noncomputable def m61 : Nat := certificateQuadGeo8R02NegYMask64
private noncomputable def m62 : Nat := certificateQuadGeo8R02NegYMask65
private noncomputable def m63 : Nat := certificateQuadGeo8R02NegYMask66
private noncomputable def m64 : Nat := certificateQuadGeo8R02NegYMask67
private noncomputable def m64c0 : Nat := certificateQuadGeo8R02NegYMask68
private noncomputable def m65 : Nat := certificateQuadGeo8R02NegYMask69
private noncomputable def m66 : Nat := certificateQuadGeo8R02NegYMask70
private noncomputable def m67 : Nat := certificateQuadGeo8R02NegYMask71
private noncomputable def m68 : Nat := certificateQuadGeo8R02NegYMask72
private noncomputable def m69 : Nat := certificateQuadGeo8R02NegYMask73
private noncomputable def m70 : Nat := certificateQuadGeo8R02NegYMask74
private noncomputable def m71 : Nat := certificateQuadGeo8R02NegYMask75
private noncomputable def m72 : Nat := certificateQuadGeo8R02NegYMask76
private noncomputable def m73 : Nat := certificateQuadGeo8R02NegYMask77
private noncomputable def m74 : Nat := certificateQuadGeo8R02NegYMask78
private noncomputable def m75 : Nat := certificateQuadGeo8R02NegYMask79
private noncomputable def m76 : Nat := certificateQuadGeo8R02NegYMask80
private noncomputable def m77 : Nat := certificateQuadGeo8R02NegYMask81
private noncomputable def m78 : Nat := certificateQuadGeo8R02NegYMask82
private noncomputable def m79 : Nat := certificateQuadGeo8R02NegYMask83
private noncomputable def m80 : Nat := certificateQuadGeo8R02NegYMask84
private noncomputable def m81 : Nat := certificateQuadGeo8R02NegYMask85
private noncomputable def m82 : Nat := certificateQuadGeo8R02NegYMask86
private noncomputable def m83 : Nat := certificateQuadGeo8R02NegYMask87
private noncomputable def m84 : Nat := certificateQuadGeo8R02NegYMask88

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [69604, 298900, 9955, 48213, 100780, 199400, 301584, 69673, 38839, 27056, 120, 310124, 114834,
    205377, 94071, 69819, 293770, 125487, 37604, 63162, 94375, 193322, 199420, 142076, 26752,
    266352, 27226, 279560, 123088, 139842, 10367, 44576, 34948, 63588, 69875, 64448, 128496,
    150299, 39278, 53452, 111322, 27717, 64613, 331584, 235442, 682, 70019, 79392, 109278, 233561,
    157899, 210743, 195219, 79467, 79485, 94849, 228031, 104248, 312148, 10563, 142111, 61642,
    63618, 266514, 115852, 104486, 388270, 39325, 64109, 125216, 280759, 104536, 53896, 784,
    70473, 63186, 158219, 28670, 28577, 150582, 161809, 299954, 377864, 79629, 299011, 43809,
    279294, 11719, 150442, 11044, 268142, 43907, 189309, 1608, 70879, 35976, 35123, 101012,
    115760, 72797, 104425, 267658, 1119, 38979, 28142, 49882, 48599, 128730, 158905, 125760,
    208251, 35264, 80224, 124523, 44767, 71014, 28596, 44665, 29277, 79634, 1744, 44606, 80361,
    129529, 260957, 284659, 299071, 136442, 12163, 176007, 266484, 180814, 13628, 159007, 206351,
    200122, 261343, 2707, 250287, 177269, 167063, 331619, 151318, 13913, 28948, 13014, 211838,
    196459, 241223, 101344, 221162, 294479, 151195, 104712, 255670, 255715, 223613, 4063, 158608,
    272642, 29800, 254937, 140610, 139419, 73097, 29864, 240976, 13421, 130086, 331692, 12643,
    375424, 80704, 1915, 211061, 149149, 55597, 142862, 136656, 142870, 325656, 364380, 300373,
    200934, 67348, 54833, 193562, 194055, 168901, 81964, 13834, 201636, 49752, 30864, 81298,
    212174, 108925, 63350, 12976, 285510, 294246, 331644, 304231, 127779, 4044, 112469, 164118,
    40090, 83011, 13188, 241131, 13277, 357223, 17777, 152163, 82447, 50120, 36364, 12525, 80879,
    123372, 312900, 242425, 239847, 243815, 97692, 218235, 170240, 181365, 317117, 304733, 30013,
    313096, 50988, 4655, 200522, 40423, 46634, 171229, 170542, 368896, 294929, 181713, 98308,
    144455, 206119, 29189, 171119, 325813, 62003, 299299, 113529, 143657, 30519, 131381, 285452,
    181643, 51240, 347860, 180507, 242840, 3778, 239612, 46750, 140221, 29453, 12695, 314956,
    112416, 236723, 54204, 45440, 180555, 180572, 96245, 379816, 128646, 36239, 81840, 327150,
    200950, 35335, 226563, 200997, 54140, 71707, 71759, 160831, 299207, 325737, 337981, 315712,
    164079, 82175, 103660, 343405, 177404, 2963, 261229, 136715, 96520, 142226, 286209, 206558,
    222643, 303187, 101921, 14282, 117466, 200386, 317828, 140378, 340967, 152263, 282519, 45517,
    123712, 241244, 102045, 151670, 16573, 104989, 282643, 31230, 212510, 164544, 315082, 248287,
    127629, 40862, 44274, 118049, 50850, 236838, 4275, 50884, 316718, 4435, 14489, 201296, 4516,
    196209, 335624, 15473, 4559, 316934, 31468, 261652, 84916, 36571, 209639, 73899, 46614,
    190267, 56115, 123798, 41222, 85272, 325062, 171040, 153458, 54688, 209372, 147848, 85324,
    293538, 288244, 228408, 164772, 132707, 55499, 63474, 322836, 212140, 149362, 50335, 195440,
    388279, 123468, 136914, 31912, 294401, 5117, 16230, 105232, 335681, 74122, 326501, 103872,
    50412, 123517, 98424, 3761, 116060, 149049, 140115, 142843, 46297, 286828, 255383, 310198,
    116248, 329647, 254502, 175916, 212184, 302320, 168592, 140673, 84517, 212222, 35708, 312972,
    31200, 116864, 97733, 73335, 97769, 83212, 107404, 152360, 153212, 304456, 302169, 388301,
    16677, 126145, 273101, 56348, 83420, 116941, 176152, 149212, 83449, 46935, 212001, 97956,
    5414, 112812, 218323, 50934, 310764, 29034, 188498, 229956, 16920, 5458, 201289, 117045,
    117071]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [315731, 43261, 151861, 364970, 212403, 294653, 171070, 200592, 196653, 62419, 47120, 164756,
    16019, 319374, 222696, 40463, 273623, 38523, 163264, 96076, 294380, 4976, 17645, 82782,
    206168, 123472, 5277, 316732, 98399, 13510, 17825, 84431, 95600, 284834, 17859, 85633, 189778,
    127307, 143308, 286985, 194172, 123410, 218030, 164609, 98005, 140777, 140792, 31340, 61967,
    137425, 212353, 227970, 244159, 97069, 331551, 117264, 163954, 196672, 144611, 362287, 348824,
    313192, 300754, 98500, 388306, 331734, 331747, 177532, 86091, 362370, 311224, 196755, 331765,
    330289, 18428, 292564, 352119, 388324, 331797, 267254, 341447, 310916, 18907, 5910, 312295,
    331814, 221645, 251098, 133327, 133338, 331839, 315194, 331853, 86558, 247319, 323055, 133411,
    6158, 368937, 331861, 256325, 355569, 323130, 375490, 87174, 57248, 263108, 320287, 145754,
    118577, 305651, 332031, 305674, 237767, 182552, 254570, 223883, 223924, 332047, 344738,
    330824, 149629, 228463, 388341, 388352, 191296, 41535, 323293, 274644, 44928, 126577, 189395,
    336035, 380212, 234240, 332163, 41543, 219076, 146193, 332211, 146252, 146269, 302747, 331476,
    388380, 388395, 332265, 57789, 359800, 57799, 69514, 57817, 172162, 249969, 332281, 325936,
    357280, 41615, 214158, 388401, 332316, 172212, 371636, 388430, 182912, 187225, 388439, 172302,
    332345, 74866, 74900, 292216, 332374, 323526, 227276, 327859, 234316, 256643, 98992, 323568,
    291806, 388451, 182997, 344868, 388479, 256663, 349197, 111483, 339730, 128080, 258735,
    188813, 341778, 183035, 301015, 388493, 106259, 119328, 289037, 346328, 388504, 275091,
    245385, 245397, 332410, 44973, 278363, 388523, 382029, 256826, 114353, 388541, 332504, 306384,
    325382, 271826, 335320, 283451, 326037, 245605, 388556, 325170, 179169, 172985, 271864,
    124181, 119928, 361761, 332736, 119958, 264173, 388574, 173186, 154931, 356164, 75672, 352875,
    352882, 166178, 159917, 338919, 347207, 75778, 183799, 7979, 220281, 89495, 303103, 332777,
    332794, 22400, 33382, 22469, 313921, 363201, 352916, 235180, 283751, 332812, 178532, 356791,
    76162, 328397, 198280, 297024, 375873, 332838, 99324, 245820, 324240, 242605, 366171, 186530,
    168011, 332905, 332940, 332949, 264370, 192593, 388586, 178635, 326155, 324361, 240121,
    330230, 23128, 388603, 388608, 388630, 388651, 8681, 120860, 240602, 342157, 386833, 264509,
    90553, 242627, 339998, 332960, 276180, 246053, 332988, 184277, 380854, 336539, 333002, 215624,
    215634, 249184, 203526, 270533, 207550, 369042, 184382, 322141, 375037, 69154, 51742, 326188,
    38690, 333119, 23931, 62722, 297475, 51790, 388669, 174338, 342402, 333136, 166693, 340289,
    106653, 388674, 342455, 297561, 280216, 121387, 381175, 333178, 342475, 232360, 333189,
    329012, 66090, 329033, 48403, 324453, 208427, 33757, 165922, 9600, 297667, 388703, 276718,
    259534, 265069, 388711, 333225, 310055, 388733, 210467, 166735, 204275, 310403, 179916,
    100046, 204390, 189432, 216380, 160173, 24611, 383240, 254231, 48746, 278749, 291288, 134279,
    357313, 238585, 276882, 146325, 219719, 366542, 265233, 134433, 276957, 280654, 315481,
    388751, 246582, 174907, 371238, 235860, 375764, 385465, 336888, 265387, 388753, 216629,
    216662, 388774, 92288, 78120, 336912, 25166, 129641, 225988, 141561, 368176, 319915, 388798,
    368203, 253488, 388813, 247608, 388816, 388844, 235935, 324659, 260516, 188069, 388855, 25347,
    375953, 165625, 271947, 185227, 25463, 298204, 333344, 122304, 315648, 204623, 122356, 258101,
    92735, 315515, 301469, 92826, 232985, 61065, 122510, 330986, 308625, 388878, 388894, 333542,
    333567, 388903]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -2, 1) (1, 0, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [146882, 319214, 139797, 175478, 100371, 388924, 93449, 298637, 343096, 63031, 161208, 235985,
    388937, 249456, 175563, 324933, 205214, 234993, 66294, 227965, 330266, 350829, 375591, 149884,
    205252, 100545, 78597, 122957, 388948, 34288]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -2, 1) (1, 0,
  1) c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -2, 1) (1, 0, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [111268, 48107, 35, 267835, 26617, 38763, 26648, 93981, 34400, 157744, 26692, 227, 105, 124488,
    270368, 127259, 115361, 169438, 34684, 38896, 115396, 94238, 103041, 310419, 389, 108707,
    260737, 42513, 94320, 115742, 79080, 27790, 70452, 249574, 80291, 375417, 109197, 136240,
    34707, 42587, 129455, 70445, 48883, 199602, 43855, 293743, 94127, 217, 46038, 115602, 104359,
    266506, 220089, 266350, 293756, 43867, 27144, 94087, 11126, 39124, 269631, 72783, 294016,
    268255, 310439, 70539, 112302, 142806, 36016, 142221, 270064, 316699, 16890, 310249, 153323,
    127129, 368568, 294000, 12114, 160790, 115757, 108762, 150788, 299316, 150950, 97321, 28520,
    1175, 43683, 48898, 151023, 70983, 272419, 79956, 160814, 158292, 28569, 39557, 208182, 39654,
    124616, 96152, 304124, 180771, 288068, 210969, 180348, 97399, 268112, 142133, 12774, 69410,
    148992, 158190, 147631, 176048, 201229, 72068, 108965, 97641, 13340, 130048, 301625, 107381,
    81574, 211910, 300630, 113112, 164515, 163187, 50704, 83354, 50729, 116510, 236658, 180978,
    162197, 181409, 186416, 292946, 181426, 73540, 223048, 41034, 301924, 66828, 291673, 15383,
    267071, 126023, 164640, 273170, 371581, 63392, 334630, 250904, 365637, 315171, 311733, 357938,
    234095, 344476, 309469, 375697, 126799, 375906, 78307, 134811, 326489, 375192, 241873, 333376,
    60976, 298267]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -4, 3) (1, 0, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [267995, 39433, 303758, 193358, 69788, 408, 100633, 94209, 128481, 314926, 125155, 13426, 66807,
    117752, 12273, 368551, 103512, 39530, 124592, 11696, 1238, 288062, 127026, 170115, 169805,
    201245, 130267, 110096, 14437, 48556, 15318, 74545, 5496, 35738, 375943, 134600, 324814]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -8, 7) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [38781, 69647, 39433, 303758, 100633, 375971, 94209, 408, 299007, 114947, 314926, 80554, 281643,
    13426, 299498, 66807, 117752, 12273, 368551, 1289, 103512, 39530, 125639, 11696, 28410, 37904,
    125155, 170115, 14437, 123391, 147720, 48556, 270177, 351927, 273444, 15318, 346770, 5496,
    158779, 41386, 375862, 372455, 134600, 269419, 25385]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -8, 5) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [38781, 267995, 39433, 303758, 69788, 193358, 94209, 293780, 114947, 314926, 48920, 281643,
    13426, 81473, 1289, 39530, 125639, 1507, 11696, 44090, 28410, 37904, 260931, 125155, 288062,
    127026, 40698, 206601, 110096, 123391, 48556, 362153, 15318, 74545, 388969, 270994, 372455,
    134600, 388977, 345884]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -8, 5) (1, 0, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [93891, 303758, 49278, 193358, 34739, 69788, 282314, 128481, 124449, 260931, 125639, 44090,
    48920, 281643, 39620, 288062, 127026, 81473, 71471, 110096, 48556, 362153, 388969, 388999,
    134600, 278888]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -8, 7) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [111268, 35, 66873, 26615, 38781, 69647, 157744, 34400, 105, 108707, 115380, 127259, 227,
    115396, 94209, 94238, 78840, 266350, 129693, 34490, 94404, 124488, 78888, 315970, 69371,
    115361, 169438, 46038, 27307, 103041, 272232, 220089, 282302, 217, 26747, 34620, 42513, 69737,
    408, 107810, 293172, 299007, 27144, 109197, 103036, 136240, 70452, 34505, 34965, 27790, 78951,
    123070, 69863, 104384, 235431, 28029, 94127, 103160, 272275, 104359, 43867, 35287, 44702,
    125155, 107781, 127345, 128621, 39530, 80156, 294000, 294016, 70930, 112283, 43683, 48898,
    299052, 198486, 80554, 268255, 1289, 270034, 11696, 68517, 28718, 368301, 35018, 12184, 72783,
    3702, 293904, 310439, 70539, 272337, 39557, 151053, 124616, 271380, 37904, 13426, 36069,
    72826, 389016, 13385, 15318, 115757, 108762, 2280, 64869, 150950, 140018, 70560, 151023,
    28410, 281643, 28569, 115829, 227842, 96152, 292431, 210969, 268112, 158961, 72846, 115966,
    222597, 300604, 96323, 55607, 29000, 371278, 299498, 130052, 140299, 181322, 152320, 116922,
    162197, 73540, 41034, 111652, 16884, 374447, 153323, 180732, 132017, 127112, 211012, 356718,
    160790, 128630, 28509, 95483, 1175, 125639, 38097, 150853, 196085, 123529, 95023, 66984,
    267674, 70857, 150638, 29329, 304124, 36095, 268485, 180771, 36112, 112932, 130403, 54214,
    36172, 116192, 294427, 151409, 12805, 81229, 104879, 269674, 109736, 335530, 40698, 147631,
    61910, 143099, 149152, 335576, 243304, 97641, 13340, 130227, 301625, 259193, 108981, 206601,
    244298, 300630, 113110, 164515, 31163, 73288, 14437, 123391, 137139, 163187, 294323, 239866,
    195314, 137182, 189795, 236648, 65366, 304757, 147720, 48556, 226913, 84594, 15187, 3151,
    15216, 270177, 139461, 351927, 196198, 292946, 243881, 244070, 84774, 162274, 151731, 180716,
    346770, 291673, 3239, 312204, 267071, 68728, 126023, 41100, 368568, 143636, 46684, 223459,
    261487, 102335, 31881, 233977, 138863, 348738, 18205, 41386, 86140, 331788, 305157, 110442,
    218742, 326705, 106007, 311733, 372455, 201883, 365727, 357938, 56897, 234095, 197891, 256591,
    389033, 87556, 333926, 182794, 20458, 329763, 353970, 182864, 389041, 32623, 330832, 296272,
    349260, 369833, 389060, 129277, 318247, 389072, 367653, 313710, 88529, 249827, 302275, 134600,
    388977, 232769, 269419, 126799, 122126, 78263, 134816, 232848, 375179, 122371, 60976, 345884,
    382630, 122822, 298789, 217336, 142657, 208629, 129099, 129653, 389090, 335401, 389108,
    123021]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -4, 1) (1, 0, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [48107, 267835, 160675, 93981, 249574, 310419, 26692, 78961, 26911, 38763, 293756, 10389,
    199602, 38896, 115602, 80291, 43855, 293743, 270368, 34684, 114947, 300358, 97321, 39433,
    142953, 261106, 66807, 310249, 260914, 12114, 44021, 269631, 11126, 368551, 11689, 142806,
    36016, 208182, 170115, 108965, 316699, 116510, 236658, 68716, 5496, 32052, 389134, 375697,
    78193, 92463, 374495, 169116]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -8, 3) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [48107, 160675, 48452, 26692, 34329, 63127, 293926, 78961, 293756, 27334, 10389, 26911, 42676,
    293850, 104331, 64060, 260931, 128537, 79251, 115531, 97321, 44554, 10545, 158938, 11271,
    375417, 109768, 310249, 36523, 34684, 260914, 123181, 44021, 269631, 196015, 368551, 64789,
    147227, 142184, 1164, 44090, 109998, 142806, 266545, 39620, 208182, 200787, 325690, 127029,
    147301, 188313, 30771, 170115, 73050, 250400, 31034, 73080, 116510, 98022, 161568, 105629,
    4508, 143394, 18133, 63807, 348153, 193825, 227885, 302708, 371927, 258946, 78193, 374495,
    169116, 359323, 122930, 142004]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -8, 1) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [48107, 267835, 160675, 34329, 48452, 249574, 310419, 78961, 63127, 26692, 52544, 10389, 104331,
    128537, 80291, 293780, 114947, 11271, 260931, 36523, 44021, 64789, 142184, 1164, 44090,
    142806, 158938, 294281, 325690, 147301, 30771, 39602, 195687, 15019, 117623, 175946, 161568,
    105629, 4508, 337628, 78193, 257936, 169116]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [48107, 267835, 93981, 249574, 310419, 63127, 260737, 26692, 293756, 42587, 199602, 293743,
    293780, 80291, 97321, 260931, 34684, 114947, 142806, 310249, 269631, 1164, 44090, 112302,
    208182, 39654, 375417, 170115, 270064, 200911, 108965, 35665, 316699, 107381, 131698, 389138,
    50729, 116510, 236658, 15383, 4508, 5496, 389164, 255052, 333376, 298267]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [111268, 52528, 66873, 38781, 157744, 26692, 127259, 63129, 115361, 78888, 124488, 169438,
    38931, 26883, 69371, 315968, 27144, 100798, 34552, 27307, 46038, 26747, 34620, 27790, 272232,
    70214, 107810, 43776, 260737, 310419, 115396, 100697, 260818, 109370, 281585, 333715, 70452,
    34490, 123070, 109209, 48264, 293780, 285673, 199204, 169537, 301789, 147197, 27400, 39110,
    80291, 37583, 79297, 272283, 293959, 260931, 282308, 369532, 27928, 129469, 79080, 114947,
    79250, 142731, 112283, 78951, 10659, 101558, 52811, 270032, 272337, 128621, 72783, 294030,
    79702, 49916, 43683, 142806, 35018, 35084, 95331, 1164, 44090, 48920, 28065, 1275, 268255,
    1289, 150844, 140018, 266475, 95517, 28718, 371278, 206601, 64865, 196085, 48898, 267674,
    115829, 37904, 369120, 14718, 205909, 36112, 302518, 327196, 379858, 299241, 110076, 13302,
    140299, 220816, 50628, 131698, 179419, 12122, 28520, 125639, 147227, 96120, 1438, 101571,
    1520, 71095, 199753, 35111, 101088, 281643, 124616, 380100, 268500, 62126, 14720, 12665,
    288148, 200911, 54214, 38221, 158961, 72826, 179306, 12805, 187069, 68583, 67092, 81932,
    284703, 187082, 104879, 248003, 158596, 82375, 389016, 147617, 83055, 29855, 81473, 143099,
    169937, 236636, 301625, 244298, 304081, 130616, 16449, 282543, 96739, 228243, 282575, 123391,
    111917, 351071, 195314, 212480, 74429, 226934, 162197, 153323, 15318, 281000, 4508, 143408,
    153427, 15884, 117850, 132418, 31701, 144341, 41236, 126036, 144399, 273591, 136900, 272968,
    171132, 356718, 128630, 150950, 1507, 299118, 129997, 63280, 62098, 112321, 1312, 80899,
    80987, 180771, 270778, 327168, 236487, 130403, 314973, 327241, 116192, 151425, 128774, 201617,
    43978, 294216, 288161, 269674, 83033, 109736, 40698, 176048, 143107, 54955, 226859, 300630,
    15019, 164515, 229673, 109825, 218265, 242352, 130702, 262350, 83170, 131783, 277986, 239866,
    300450, 170802, 236648, 304763, 109569, 83386, 249764, 236658, 96884, 50785, 15216, 270177,
    40966, 241358, 41019, 41034, 162274, 291675, 105629, 73798, 181022, 261412, 267071, 229583,
    389176, 65605, 194224, 262182, 36750, 179395, 132369, 15892, 166429, 132458, 31740, 110333,
    304612, 137539, 112835, 299999, 126340, 209395, 188562, 304996, 260634, 85459, 143682, 138863,
    131534, 50364, 55574, 117333, 310319, 348711, 18205, 244420, 287475, 389186, 295277, 331103,
    389164, 218742, 326705, 206919, 372455, 6175, 111714, 64427, 288744, 110569, 224025, 333894,
    355692, 305789, 389215, 237803, 389225, 221700, 197891, 256591, 333926, 57753, 382762, 20438,
    20458, 182864, 389041, 32623, 296209, 389244, 389250, 198412, 358209, 389279, 224665, 389293,
    159758, 369833, 154191, 164948, 389072, 21958, 334026, 292680, 348363, 183622, 257129, 356102,
    296749, 119912, 389311, 389313, 389328, 301274, 24864, 238598, 324586, 331269, 219776, 388977,
    232783, 234713, 25214, 122126, 265556, 156983, 375638, 389346, 345884, 389374, 210544, 298267,
    389377, 141822, 329426, 204878, 350205, 337068, 319254, 226237, 325125, 308754, 260556,
    325599, 129653, 303002, 359666, 314865, 42502]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [93891, 267835, 26615, 199374, 105, 26968, 69622, 94209, 129693, 220089, 193358, 34825, 266350,
    94320, 208131, 42513, 109197, 34505, 260719, 249574, 281553, 103130, 104191, 109300, 299052,
    104052, 293756, 69788, 282302, 43867, 280331, 39017, 125155, 79008, 115602, 10978, 288013,
    151392, 198486, 2280, 150768, 70539, 286832, 11696, 28544, 39557, 361620, 35496, 235538,
    190367, 116510, 294000, 160790, 108762, 95483, 79941, 70560, 123529, 112302, 151023, 150979,
    79956, 70857, 150638, 39654, 95556, 13426, 36069, 189988, 210969, 130379, 268112, 200921,
    250060, 126981, 368888, 13689, 299369, 300585, 348644, 71715, 315020, 72068, 123352, 97641,
    71471, 316699, 40136, 259193, 107381, 113112, 178963, 167121, 110096, 229891, 389138, 389394,
    137139, 163187, 244044, 261997, 137182, 152320, 65366, 50729, 48556, 362076, 65053, 40257,
    139461, 362153, 351927, 123769, 186606, 15963, 118157, 171073, 132516, 205781, 62433, 62476,
    237205, 86140, 331788, 305157, 182560, 389409, 353970, 330832, 154012, 256674, 389060, 318247,
    378482, 134600, 389438, 126799, 298154, 146879, 330761, 93293, 330866, 389444, 135734, 370620]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -8, 3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26615, 38764, 34386, 52544, 34379, 74, 160675, 34329, 94209, 34400, 48452, 105, 94238, 199374,
    266350, 310, 311012, 103108, 10434, 128537, 34505, 26808, 94320, 103036, 227, 42513, 103130,
    108707, 109197, 236390, 299007, 380, 37807, 39557, 285984, 43867, 280331, 299052, 107789,
    282302, 100961, 103160, 160790, 39530, 70857, 49974, 235431, 13426, 325690, 143039, 130048,
    79008, 198486, 70658, 35844, 108762, 2280, 129888, 299129, 205640, 125155, 36069, 268485,
    268112, 50014, 71571, 95730, 39602, 303177, 211564, 294000, 44021, 193495, 11696, 79657,
    150638, 11271, 344030, 288013, 28029, 304124, 36095, 115966, 35496, 42897, 299369, 71715,
    209085, 29000, 335530, 201229, 72068, 335580, 259193, 290181, 46865, 181322, 261997, 65366,
    147720, 3151, 292946, 40989, 144058, 334207, 326693, 205781, 62433, 209694, 389460, 110442,
    69093, 311733, 220199, 336006, 334496, 371927, 20723, 389486, 154012, 349260, 129277, 318247,
    318260, 302275, 175068, 360191, 330866, 226241, 298789, 129099]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -8, 1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [93891, 34311, 38764, 34386, 34379, 52544, 82, 34329, 68, 162, 94209, 69622, 266350, 42581,
    94247, 310, 48452, 311012, 11217, 37558, 220329, 42513, 282303, 193358, 26808, 285984, 109300,
    107004, 380, 280331, 199547, 260719, 198486, 10851, 140315, 12018, 70857, 124449, 39017,
    268232, 45292, 95261, 129888, 49974, 322597, 160790, 35844, 108762, 150768, 70716, 11696,
    95556, 222574, 205640, 325690, 143039, 50014, 35496, 81944, 95730, 40136, 259193, 26995,
    70658, 39530, 43931, 124924, 79657, 285703, 149132, 130156, 13605, 116257, 84360, 43083,
    244221, 211564, 271413, 43130, 131616, 290181, 105388, 113110, 110096, 160975, 83114, 152324,
    196550, 126132, 40257, 102166, 152461, 334207, 299580, 15962, 350900, 313213, 341220, 389460,
    190820, 207279, 389493, 7053, 318247, 318260, 389511, 245661, 51864, 24760, 24909, 389533,
    354957, 147090]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -8, 1) (1, 0, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [93891, 34311, 34379, 105, 78775, 279247, 68, 69622, 266350, 199374, 94320, 42581, 311012,
    293756, 48452, 44627, 26968, 193358, 34825, 49278, 112084, 34505, 26816, 282303, 208131,
    260719, 101246, 27015, 124449, 142063, 249574, 193442, 281553, 107789, 380, 236141, 129455,
    285701, 34739, 69788, 26808, 357142, 280331, 109300, 220329, 27494, 193371, 10851, 39017,
    1627, 124924, 11696, 39654, 205640, 10978, 288013, 250619, 108707, 115602, 294000, 70716,
    112302, 150987, 199770, 95556, 325690, 126981, 300585, 71471, 130039, 167121, 83114, 190367,
    229950, 37558, 26995, 35844, 108762, 80513, 209417, 150768, 286832, 79657, 193926, 270064,
    13605, 13689, 348644, 84360, 315020, 72068, 108965, 31009, 158659, 97641, 13340, 316699,
    40136, 291597, 116424, 107381, 131601, 303246, 113110, 273333, 280475, 229891, 389138, 273052,
    117623, 137182, 152320, 50729, 262047, 362076, 40257, 83502, 362153, 190474, 278220, 15962,
    181159, 62476, 330361, 250544, 302677, 74142, 182638, 191441, 154012, 129277, 318260, 378482,
    51864, 24996, 330761, 233482, 389090, 147090]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -8, 3) (1, 0, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [93891, 63950, 126913, 315669, 26617, 157744, 105, 108707, 26692, 63129, 34505, 26968, 78860,
    208647, 38924, 43855, 69332, 205395, 124488, 389, 10075, 94320, 193358, 52699, 34739, 157808,
    104052, 199374, 142063, 109187, 38931, 124449, 260719, 69788, 42513, 70214, 43589, 103011,
    266350, 35173, 44627, 293756, 26995, 107789, 260737, 79297, 279276, 79250, 249574, 293957,
    282344, 327126, 53929, 49278, 27790, 10659, 109486, 248849, 284615, 199204, 287317, 303795,
    39017, 129455, 290860, 115636, 211488, 109300, 288013, 79008, 293464, 287347, 53540, 115602,
    35084, 78951, 282314, 49916, 286832, 45984, 287973, 95325, 95121, 101558, 266473, 79941,
    48898, 272337, 28544, 208182, 260931, 64865, 270032, 150768, 294016, 158008, 299316, 150844,
    293037, 111849, 294000, 52811, 112283, 1289, 287235, 209417, 125639, 124924, 70560, 151023,
    70638, 260906, 193926, 38156, 286911, 211640, 68583, 52964, 341067, 110096, 110144, 40257,
    132516, 65713, 28065, 128630, 108762, 261019, 28520, 63280, 1140, 101088, 169226, 150987,
    142806, 48920, 281643, 10951, 266598, 2323, 14718, 330336, 127026, 36112, 180430, 30797,
    254922, 64983, 270064, 130379, 151392, 81183, 49730, 282725, 361620, 223158, 151427, 300585,
    348644, 303995, 299411, 63363, 220506, 53004, 180369, 284716, 241312, 117979, 38288, 299241,
    72068, 15019, 375278, 178961, 167121, 73286, 190367, 131758, 244044, 300450, 137182, 50729,
    273402, 15230, 362153, 40966, 41019, 46583, 190474, 110294, 132418, 31701, 171073, 144399,
    55439, 330361, 327359, 210791, 123444, 302677, 223060, 72734, 12122, 49568, 97321, 95331,
    1627, 140018, 1520, 35111, 112302, 70983, 199770, 272419, 150638, 39654, 80899, 380100,
    272703, 268500, 5314, 62126, 12665, 240480, 288148, 81769, 206266, 130171, 69410, 13605,
    111889, 45312, 103595, 250060, 126981, 322554, 185813, 209062, 81932, 177329, 84360, 201617,
    294216, 177046, 2148, 109701, 340648, 186912, 71359, 55670, 381629, 30927, 196065, 5335,
    54460, 268332, 180830, 128843, 151477, 43083, 389016, 315020, 108965, 81473, 53011, 169951,
    13302, 50139, 71471, 81541, 316699, 40136, 291597, 107381, 161961, 113112, 280475, 16449,
    131702, 136801, 127580, 126098, 262350, 322621, 131783, 112739, 72362, 389538, 228371, 268671,
    53071, 65364, 304757, 258470, 226913, 309017, 348674, 211977, 362076, 236658, 65053, 282686,
    73458, 282689, 185970, 112797, 128931, 97932, 139461, 108423, 56370, 389559, 223048, 186606,
    117850, 249785, 17287, 334597, 180000, 233938, 166461, 31740, 62476, 65275, 266842, 294984,
    272968, 158848, 18116, 110336, 102335, 72684, 67603, 171132, 281096, 74026, 260634, 85537,
    55574, 208306, 348738, 350935, 153597, 117333, 262423, 218544, 32043, 132827, 389194, 389574,
    230175, 334641, 87191, 188724, 389591, 334697, 318030, 295913, 141319, 327658, 224025, 389409,
    333892, 227895, 389615, 32407, 256591, 87556, 191441, 329757, 172158, 271146, 229164, 198266,
    330464, 338382, 346894, 263682, 154012, 256674, 164948, 129277, 389072, 389630, 203279,
    260342, 389643, 328309, 173387, 317387, 197056, 215154, 314003, 275942, 275963, 285150,
    389654, 198029, 375889, 120462, 99393, 326127, 90099, 364845, 382216, 173869, 389677, 328915,
    23868, 340567, 330598, 99762, 330639, 47758, 184827, 219776, 375697, 126799, 375906, 240287,
    78307, 389691, 242722, 252640, 330761, 207955, 210852, 319232, 226233, 373454, 389697]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [48107, 267835, 38763, 93981, 127259, 26648, 26883, 37652, 104191, 100633, 269867, 287960,
    169438, 220089, 303758, 217, 94809, 26816, 27255, 28002, 123070, 27015, 27144, 300179, 42587,
    27494, 205609, 129971, 248814, 48502, 46038, 160790, 150958, 109998, 61722, 79956, 35018,
    95483, 2280, 1438, 70539, 299085, 226554, 48618, 160814, 82013, 101198, 82944, 220167, 221394,
    181256, 116739, 143103, 250400, 143115, 97641, 164515, 83114, 116510, 83429, 162197, 73540,
    179393, 17306, 118157, 131292, 179951, 205781, 206075, 132583, 262210, 240435, 304980, 85384,
    250904, 123963, 120446, 155285, 382142, 76246, 186247, 297218, 23910, 388999, 232783, 62966,
    370587, 146879, 126886, 26066, 370620, 204977]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -8, 7) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [48107, 111268, 267835, 38781, 26648, 93981, 69622, 220089, 26883, 94809, 104191, 127259,
    169438, 129693, 123070, 217, 11696, 115361, 43867, 103130, 1438, 70539, 150788, 39124, 147227,
    196085, 71095, 79956, 160814, 288062, 14724, 269674, 221394, 147617, 181256, 143099, 170733,
    250400, 143115, 97641, 206601, 116510, 162197, 36750, 118157, 205781, 123851, 294677, 86030,
    250904, 388977, 232783, 25945, 62966, 370587, 146879, 141822, 330866, 204878, 370620, 389716]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -8, 5) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [111268, 34311, 66873, 68, 38781, 69622, 100633, 78775, 127259, 69371, 311012, 48452, 26816,
    69736, 34554, 169438, 285627, 42581, 38808, 27015, 123070, 38869, 27400, 49319, 37583, 112084,
    27144, 27494, 193371, 37558, 28543, 42640, 1438, 229950, 83502, 80513, 290984, 129971, 70716,
    108868, 1164, 79956, 48618, 80450, 208212, 205909, 292424, 270778, 38221, 368888, 187069,
    73032, 147617, 236636, 97641, 83114, 351071, 105425, 249764, 41236, 126036, 181159, 188562,
    389244, 198412, 277522, 207934, 141822]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -8, 5) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [267835, 69622, 26648, 78775, 100633, 38781, 10003, 48479, 48452, 27015, 157945, 287960, 269867,
    48502, 38808, 104191, 285627, 100752, 26816, 38869, 205609, 335474, 66939, 28002, 94934,
    12010, 252755, 101039, 38820, 27494, 290984, 28543, 112084, 80513, 109998, 79956, 272546,
    14823, 220167, 180024, 217797, 36342, 84625, 83502, 198712, 350392, 30700, 112513, 42640,
    279583, 158093, 70716, 28187, 62098, 39543, 226554, 48618, 39148, 160800, 158292, 44805,
    223128, 127510, 348624, 101198, 81371, 221394, 73032, 147617, 181256, 97639, 96615, 254953,
    247182, 153129, 143839, 14401, 83114, 65426, 128697, 50785, 113170, 179395, 281697, 279411,
    47111, 132583, 181159, 250904, 123963, 237751, 318033, 164875, 198412, 229182, 316320, 389735,
    183073, 383881, 353000, 360832, 382142, 328537, 375602, 328634, 8722, 193099, 277117, 379330,
    289751, 370587, 277522, 26066]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -8, 7) (1, 0, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [111268, 66873, 37509, 52544, 34329, 34386, 160675, 48452, 63127, 120, 94209, 26752, 299,
    129672, 69371, 63160, 78888, 94375, 27144, 100798, 279562, 108736, 125506, 208661, 43776,
    42513, 285984, 299007, 111322, 46038, 52619, 27175, 272232, 26808, 53448, 10383, 94441, 61672,
    107810, 26747, 10303, 34938, 94966, 27717, 109368, 208164, 293799, 320148, 27423, 373908,
    280331, 49377, 27928, 160774, 303768, 285673, 79338, 136312, 321380, 142111, 79297, 260731,
    42745, 140033, 266540, 107130, 271397, 70318, 284651, 179232, 158017, 44702, 783, 987, 104536,
    39530, 169537, 61640, 64010, 344030, 205640, 62098, 64694, 293959, 317563, 70388, 70452,
    44021, 108762, 193495, 142086, 39172, 52600, 125155, 268255, 260957, 124523, 260931, 39385,
    70658, 267674, 53894, 227842, 272093, 95325, 52811, 43683, 80238, 43931, 1164, 28718, 35018,
    28509, 35924, 147227, 142184, 111849, 44090, 281643, 71014, 1744, 1275, 1438, 129888, 267658,
    254351, 128730, 115829, 101068, 150904, 325690, 180401, 149049, 40603, 35487, 189994, 314956,
    268114, 55597, 30700, 267686, 3788, 180771, 81032, 304175, 236723, 209443, 335536, 2547,
    143055, 250203, 176855, 180814, 101733, 104818, 107993, 177269, 209085, 30864, 39602, 389016,
    40696, 261287, 335580, 239847, 63280, 242840, 170656, 303666, 54214, 1939, 71115, 325656,
    266916, 125723, 71571, 185795, 81229, 364391, 189288, 253965, 327192, 252839, 168901, 95730,
    187082, 97507, 49750, 243715, 136715, 335530, 222877, 12466, 96573, 303177, 211564, 48541,
    130227, 123372, 259193, 206254, 64983, 206266, 62205, 322542, 103434, 71621, 169610, 81981,
    13861, 96358, 164027, 272642, 83055, 331066, 248931, 140188, 17777, 338008, 226859, 277885,
    294521, 163429, 46865, 322741, 40791, 327362, 16573, 319462, 127311, 147720, 279374, 42926,
    177416, 287221, 41034, 272918, 343435, 153303, 334472, 153323, 125932, 4551, 319409, 113449,
    153427, 326693, 126313, 293691, 299999, 136900, 140115, 188424, 116192, 299369, 330287,
    177319, 81915, 12869, 272750, 65031, 164168, 30975, 109736, 167370, 300630, 228226, 162105,
    113110, 317828, 104961, 40184, 181322, 131672, 320701, 130627, 278079, 84467, 243838, 109825,
    16526, 282575, 111917, 239866, 212480, 138785, 126132, 304763, 73397, 316165, 65427, 273101,
    142354, 74429, 176152, 128931, 15230, 190128, 129211, 131963, 196198, 15237, 302650, 317777,
    147745, 175946, 84774, 161568, 5454, 15318, 31269, 113249, 250675, 151775, 105600, 105629,
    281000, 56401, 132035, 143394, 151826, 250487, 209637, 15565, 98048, 14551, 54658, 317469,
    83680, 189892, 50212, 193800, 335648, 83726, 56025, 68752, 151985, 237170, 85805, 162364,
    85127, 85137, 299580, 326864, 170534, 241019, 228288, 109046, 144399, 209694, 113479, 187830,
    38523, 209395, 171119, 63484, 18133, 50335, 131395, 131421, 294401, 138863, 262414, 131534,
    5148, 128974, 350900, 322681, 354973, 208310, 326501, 127685, 348711, 150139, 389751, 221179,
    290181, 282519, 218265, 212214, 95600, 44717, 83187, 107394, 83308, 286987, 16689, 50173,
    97896, 335610, 304475, 40913, 102174, 300510, 162230, 170893, 291675, 4508, 211012, 212350,
    255821, 4601, 31494, 41124, 220844, 206045, 268703, 271600, 176184, 267117, 195727, 321418,
    152022, 162342, 53172, 240510, 164371, 116559, 54688, 85350, 147867, 335667, 294968, 143636,
    153554, 31881, 118172, 322860, 3632, 241425, 152101, 295011, 237039, 85896, 290276, 290296,
    389762, 43350, 144598, 177880, 250814, 98500, 331734, 230114, 331757, 230130, 86140, 221560,
    18455, 381236]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [139585, 133048, 309319, 383076, 389790, 218673, 118419, 182064, 335772, 287497, 295389, 335808,
    268868, 312068, 223832, 191044, 335833, 251034, 373608, 344328, 315808, 5868, 341447, 341460,
    69093, 56808, 218742, 269725, 326705, 368371, 220199, 344407, 335426, 389805, 316041, 206919,
    201883, 315227, 237554, 19189, 379507, 389820, 220221, 57036, 222443, 57053, 145396, 6336,
    262973, 191127, 191138, 19404, 331930, 133577, 348993, 305566, 191261, 331962, 389838, 305602,
    249669, 387671, 389844, 138003, 389860, 57248, 230594, 337185, 145758, 64427, 389883, 19964,
    300009, 87320, 207038, 87377, 111754, 336006, 325149, 327699, 389892, 260185, 333914, 337230,
    189395, 118818, 66659, 32475, 182716, 302704, 336048, 237840, 57753, 365895, 371927, 302763,
    354795, 385224, 352514, 389906, 172178, 187852, 381946, 389244, 20723, 296238, 114274, 355794,
    74806, 389931, 389940, 119073, 371411, 291079, 163284, 198402, 119091, 153896, 323568, 88035,
    293560, 388479, 99011, 214323, 7053, 172397, 224665, 344882, 358330, 348086, 389958, 291820,
    349260, 183059, 102652, 119328, 7171, 374181, 343987, 318247, 301044, 253263, 249808, 335253,
    323712, 231168, 75417, 348407, 388523, 263796, 251758, 340123, 321315, 253648, 7420, 389970,
    323855, 251879, 183332, 21463, 346957, 263885, 389987, 287100, 283511, 287120, 245498, 88738,
    367064, 192066, 269207, 330048, 390013, 336159, 336166, 390020, 335338, 390036, 192111,
    253405, 183487, 210184, 183550, 258866, 333990, 202938, 390050, 177693, 264006, 390077,
    382088, 369864, 341833, 358515, 358542, 22066, 390091, 296749, 192262, 257154, 99197, 192275,
    328223, 390105, 214814, 192336, 183725, 369896, 186146, 390113, 275633, 154931, 366503, 42127,
    389328, 91780, 126759, 301274, 128392, 383456, 111094, 174810, 47877, 390134, 24909, 354282,
    329193, 92220, 390154, 302275, 336912, 284337, 176624, 225980, 232769, 314531, 368203, 52104,
    386140, 134816, 232848, 371799, 375924, 390164, 160288, 371817, 252463, 336979, 298176,
    319945, 142607, 315648, 122381, 252606, 321965, 233194, 371841, 175412, 93254, 354181, 329422,
    233294, 139773, 141822, 330866, 298586, 350205, 337068, 334457, 337075, 298637, 217276,
    175489, 390177, 343096, 141904, 382630, 325125, 63040, 334575, 247032, 372420, 372408, 141961,
    122906, 302940, 205252, 324972, 240363, 78593, 314858, 100578, 337152, 208096, 205372]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [69606, 126922, 298900, 38781, 69647, 108707, 127259, 266350, 94238, 217471, 38839, 129693,
    64529, 34684, 125487, 26911, 115380, 34505, 115361, 301584, 26883, 103108, 169438, 69836,
    34490, 142076, 107004, 69737, 109197, 44548, 34620, 193322, 44576, 27790, 408, 69863, 27307,
    79009, 70019, 104183, 10434, 79392, 335502, 10389, 282302, 128537, 43713, 103130, 104331,
    115499, 100961, 169408, 103160, 115531, 10571, 78961, 64060, 35818, 53929, 198486, 79467,
    268232, 43772, 28292, 845, 266514, 70473, 199400, 94127, 115757, 49882, 48598, 11271, 142736,
    80020, 37766, 49568, 1608, 79634, 299129, 79994, 64116, 52640, 259247, 150299, 103282, 128626,
    293904, 291505, 70857, 115711, 70342, 299052, 252755, 368301, 80156, 104384, 70690, 72783,
    64789, 1520, 11044, 79629, 96134, 11696, 104486, 235431, 168543, 35880, 11689, 101088, 158938,
    130084, 239612, 375424, 269674, 107372, 235736, 14944, 312848, 81511, 299498, 109768, 64760,
    299071, 189309, 64869, 150950, 35102, 70952, 70879, 35976, 140018, 101571, 29277, 107958,
    35123, 101012, 48898, 1675, 39557, 38979, 37982, 284673, 268485, 46750, 147301, 140221, 36112,
    170125, 222756, 229408, 72826, 72846, 13628, 28786, 96323, 253973, 61910, 38369, 80879,
    372239, 195314, 104989, 282643, 369138, 43208, 162274, 36523, 142375, 68457, 201289, 261652,
    167511, 187144, 110294, 212403, 56115, 209372, 205781, 84078, 348129, 160790, 35397, 95483,
    158219, 299118, 80361, 70539, 199753, 66984, 28261, 280392, 12163, 40549, 170627, 13426,
    142119, 294281, 304124, 272696, 14718, 223104, 316104, 127029, 292431, 188313, 2445, 355284,
    30771, 12695, 236741, 180555, 80812, 115966, 13771, 71707, 13834, 43978, 104879, 55681,
    301808, 254502, 54566, 371278, 142262, 130048, 284820, 131587, 152279, 72318, 84517, 284844,
    46925, 131782, 277986, 85633, 261601, 261997, 302625, 137231, 83354, 50741, 248287, 388301,
    3151, 50884, 17988, 116967, 40989, 113200, 273444, 248966, 180716, 132017, 31349, 181060,
    105769, 309061, 17387, 153458, 170548, 196653, 62419, 62433, 309243, 337396, 294355, 228408,
    55499, 170566, 85416, 96076, 17576, 63807, 195440, 17645, 220436, 136914, 206168, 40512, 5157,
    201522, 273649, 355346, 356718, 262294, 244387, 327398, 41386, 300748, 5910, 295530, 372455,
    218949, 368647, 305636, 334950, 182474, 390203, 330824, 320886, 323304, 197891, 267404,
    327744, 219076, 372280, 332203, 202713, 280851, 390215, 325936, 355756, 371636, 330832,
    296272, 254152, 296448, 98992, 302777, 323595, 258704, 389486, 111483, 390238, 346320, 254801,
    127155, 286091, 197412, 251859, 191993, 390255, 390256, 232606, 156729, 24760, 366542, 276957,
    299850, 371246, 126799, 169116, 188056, 60867, 78349, 359522, 308593, 371870, 126886, 135757,
    204878, 226241, 122732, 333648, 227965, 45139, 124350, 93816]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [35, 26615, 100643, 26648, 160763, 10103, 94404, 226450, 199420, 69875, 227, 94349, 115540,
    129529, 34400, 293743, 35248, 211520, 293926, 64448, 124488, 26983, 293781, 104359, 299954,
    107781, 161327, 547, 27480, 10545, 34965, 169506, 73540, 31912, 79251, 294000, 260914, 70930,
    44039, 35987, 109998, 44767, 269913, 28569, 266545, 39620, 1709, 150638, 28577, 200787, 80704,
    210969, 312946, 13749, 304677, 179439, 300604, 29000, 286209, 80855, 226613, 294323, 48556,
    16677, 162197, 181409, 107511, 36539, 326674, 30074, 368568, 4655, 29216, 113529, 302563,
    110442, 369620, 251098, 365727, 234095, 369790, 87556, 224224, 381916, 20767, 374824, 129277,
    119572, 33897, 216802, 314645, 142672]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [35, 26615, 100643, 26648, 74, 160763, 10103, 94245, 78818, 226450, 44563, 547, 69875, 115540,
    129529, 1547, 293743, 211520, 293926, 199547, 34400, 293781, 208116, 79251, 104359, 45216,
    71516, 103385, 269928, 310, 311012, 129738, 369533, 10545, 35248, 1645, 39620, 243517, 200787,
    80855, 15019, 26983, 53968, 260914, 70775, 12230, 12018, 188392, 199771, 44759, 28569, 266545,
    1709, 291316, 169506, 270066, 130384, 261150, 13749, 300604, 201229, 169937, 299274, 48556,
    198595, 346264, 73540, 107519, 326674, 30074, 30140, 105829, 112853, 3664, 110442, 369620,
    369790, 67722, 381916, 250077, 20767, 371678, 390276, 174950, 161163, 371834, 279159]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [26648, 74, 10103, 44563, 267984, 34379, 38919, 208502, 94245, 34552, 226450, 82, 69875, 547,
    64448, 115540, 123088, 129529, 71516, 34400, 211520, 199547, 338, 293781, 37583, 53968, 45216,
    11147, 12230, 96120, 103385, 293926, 310, 311012, 129738, 380, 369533, 27400, 35262, 1645,
    142806, 199771, 49974, 46007, 254477, 270066, 10545, 70892, 136320, 150836, 123244, 12018,
    188392, 48920, 266545, 1709, 291316, 169506, 170654, 64972, 244195, 80704, 312946, 299354,
    13749, 96520, 130463, 211888, 180840, 73187, 15019, 299274, 346264, 40966, 294597, 36539,
    36553, 3222, 30074, 30140, 319529, 29163, 211182, 188562, 105224, 112853, 3664, 331103,
    378945, 251174, 305651, 359923, 334496, 87535, 381916, 250077, 388430, 338596, 355955, 280843,
    91872, 174950, 175068, 333320, 373758, 279159]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [35, 26615, 74, 94404, 124488, 310419, 69875, 266352, 315970, 64448, 338, 227, 129529, 34400,
    26983, 236390, 270032, 80291, 299954, 129738, 37583, 199420, 27480, 27400, 104359, 10545,
    45216, 28577, 199547, 210743, 142806, 266545, 200787, 312946, 206351, 294597, 3218, 310,
    293781, 380, 199712, 136320, 294000, 260914, 70930, 287235, 96120, 12018, 188392, 48920,
    108379, 28569, 150638, 210969, 270066, 320473, 200122, 96520, 29855, 169937, 15019, 131698,
    65366, 48556, 222922, 16685, 237133, 162197, 112812, 40966, 107511, 36539, 30074, 4655,
    188562, 112853, 348738, 74122, 331103, 110442, 378945, 381916, 388430, 221288, 102604, 129277,
    338596, 175068, 314647]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [69604, 126922, 298900, 38781, 157729, 108707, 74, 94238, 10103, 112236, 34684, 82, 217471,
    64529, 107004, 34552, 26911, 26983, 208502, 38919, 94245, 301584, 115361, 44563, 103108, 310,
    94127, 150281, 142076, 34505, 38820, 69737, 408, 198424, 69836, 226450, 100753, 44548, 547,
    79392, 180223, 34620, 115540, 79009, 335502, 104183, 43713, 104331, 293781, 10434, 198486,
    109282, 208652, 208116, 115499, 240719, 217481, 100961, 27400, 298942, 150050, 169408, 69863,
    369533, 64060, 115531, 311012, 44615, 35818, 11271, 129738, 69875, 243517, 841, 66788, 266514,
    293926, 235431, 124888, 268232, 12018, 211520, 79994, 64116, 199547, 165980, 70342, 316024,
    269928, 11613, 11457, 37583, 70690, 123244, 35262, 104486, 272181, 79908, 150442, 43967,
    299034, 70423, 37766, 64760, 71516, 70775, 12230, 266632, 95271, 103385, 80020, 52640, 299052,
    380, 103282, 53968, 115747, 45216, 1547, 35880, 104444, 96120, 299129, 1709, 259247, 254477,
    71548, 13771, 168543, 299498, 70892, 61749, 38094, 128626, 299071, 49568, 70930, 158219,
    64789, 1092, 35102, 320587, 101571, 35123, 95263, 1645, 199771, 151036, 266545, 158938,
    291316, 272696, 268485, 292431, 239612, 112932, 270066, 261150, 114967, 243596, 310181, 42897,
    13707, 13749, 223556, 96323, 55681, 253973, 269674, 72004, 72028, 81441, 107372, 159137,
    61910, 211888, 109768, 372239, 237095, 147661, 299510, 198595, 143965, 222948, 55104, 69236,
    247128, 261787, 29130, 348129, 287259, 147235, 272042, 160790, 35397, 35043, 72783, 2280,
    64865, 199753, 11696, 188392, 66984, 28261, 280392, 40549, 1850, 147263, 170625, 105267,
    170654, 284673, 244195, 243314, 13426, 130084, 81633, 304124, 14718, 223104, 127029, 355284,
    30771, 236741, 222756, 229408, 206315, 97473, 115966, 111889, 13628, 187069, 126061, 104879,
    96507, 301808, 67429, 370667, 299487, 142262, 130048, 17839, 73187, 116830, 15019, 179076,
    170240, 322597, 152279, 46925, 277986, 261601, 83354, 48556, 346264, 109852, 179505, 300133,
    181426, 50910, 116967, 294597, 40331, 117780, 43208, 273444, 316553, 3222, 68457, 132017,
    31340, 150109, 30140, 31479, 181060, 319529, 105769, 369550, 262182, 15856, 188376, 190502,
    190299, 132541, 170548, 196643, 180040, 65275, 309243, 337396, 294355, 267170, 41272, 170566,
    17576, 338179, 195440, 105829, 40512, 5157, 16318, 201522, 193841, 3664, 102381, 244380,
    319562, 327449, 295530, 295539, 251174, 305644, 19783, 359923, 330824, 320886, 224009, 20052,
    334496, 67722, 202713, 390215, 291757, 254152, 296448, 98992, 302777, 358271, 349193, 154012,
    371688, 214439, 390299, 251859, 355955, 7509, 194813, 191993, 390256, 290592, 134281, 276865,
    91872, 185089, 276957, 259134, 299850, 371246, 174950, 216691, 298038, 390314, 326281, 188056,
    371959, 390324, 333320, 333355, 366667, 308288, 371870, 204878, 176924, 226376, 371348,
    279159, 136096]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [26615, 26648, 69647, 129693, 127259, 115380, 10024, 169438, 160763, 34490, 27788, 80313, 78961,
    279252, 125479, 1608, 1520, 53929, 109197, 123070, 103130, 103160, 10545, 291505, 1675,
    115711, 129848, 375424, 254675, 299274, 369138, 27307, 26872, 100899, 260914, 29277, 79634,
    79631, 101012, 48898, 293893, 272418, 12163, 39620, 169506, 303718, 48271, 2445, 163160,
    169656, 80855, 284820, 130644, 72318, 85633, 140812, 151735, 30074, 180716, 339896, 261652,
    56115, 190283, 211182, 105224, 14692, 206168, 112853, 273649, 295167, 369620, 372455, 218949,
    305892, 381916, 371636, 20767, 296272, 371678, 340139, 308593, 26054, 333648]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26581, 63060, 26648, 69647, 43566, 10024, 160763, 157875, 27790, 49283, 163819, 34490, 53653,
    27662, 80313, 125171, 79631, 299957, 124464, 37644, 78961, 34912, 217741, 123184, 79634,
    109197, 129715, 79035, 103130, 53826, 1608, 291505, 293893, 303718, 375424, 261383, 101428,
    72318, 111651, 369138, 180716, 64641, 26872, 103160, 10545, 95468, 100899, 29277, 101012,
    45391, 48271, 272535, 254675, 271490, 163160, 236758, 290825, 85633, 30074, 170899, 371599,
    85696, 241148, 190283, 230002, 211182, 206168, 212974, 305892, 20765, 296272, 390338, 353433,
    26054, 333648, 266155, 241941]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [26581, 38764, 63060, 69647, 195200, 10024, 45721, 208467, 161303, 34490, 267984, 10347, 37604,
    129715, 38892, 125171, 266354, 37644, 269872, 1608, 79631, 1689, 299957, 49283, 79035, 53826,
    293893, 27823, 260988, 27564, 80292, 236087, 303718, 54547, 130644, 170899, 27307, 34912,
    28073, 217741, 205705, 49974, 115711, 272535, 96160, 271490, 101428, 243311, 180840, 72318,
    304409, 181048, 85696, 241148, 201390, 190283, 230002, 211182, 390353, 372455, 334489, 305892,
    371888, 266155, 241941]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [38764, 26648, 34379, 127259, 161303, 267984, 34490, 27790, 109197, 338, 44584, 34912, 53826,
    1520, 79634, 260988, 27564, 103130, 28073, 11147, 1608, 291505, 49974, 109331, 303718, 375424,
    360300, 72318, 369138, 27307, 103160, 217741, 150836, 29277, 101012, 142806, 1675, 115711,
    272535, 337174, 80704, 271490, 312946, 304036, 258504, 180840, 284820, 181329, 127087, 85633,
    40966, 30074, 180716, 261652, 56115, 211182, 55499, 188562, 112853, 273649, 331103, 372455,
    218949, 388401, 358247, 183021, 58068, 306290, 338596, 340139, 238598, 373758, 333648, 266155,
    241941]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [26581, 69604, 126922, 38781, 63060, 38764, 74, 108707, 82, 34684, 267984, 10103, 161303,
    107004, 34552, 208652, 38919, 310, 38820, 34490, 37604, 64543, 142072, 44563, 129715, 150281,
    69836, 44548, 10701, 198424, 100753, 34912, 37583, 335502, 64060, 45868, 94245, 43713, 79009,
    198486, 217471, 104331, 38892, 100961, 269872, 301584, 35818, 298942, 109282, 217481, 27307,
    211520, 64116, 44615, 11271, 293926, 63190, 69875, 380, 243517, 272181, 199547, 299957, 12018,
    95271, 43967, 236087, 11457, 188392, 142806, 151036, 260988, 27564, 303718, 53826, 101206,
    150844, 95263, 103385, 53927, 312848, 311012, 147235, 70690, 70775, 48598, 1092, 96120, 1645,
    199771, 158938, 49974, 239612, 168543, 235736, 14958, 130463, 42571, 103282, 28073, 35397,
    217741, 70930, 140315, 72797, 39148, 266545, 284673, 272535, 337174, 130323, 316104, 209003,
    205920, 271490, 71548, 266725, 253973, 43083, 159137, 101428, 243311, 299490, 131582, 322597,
    147661, 152279, 299510, 304407, 83153, 83170, 113200, 316553, 140453, 105675, 181048, 151815,
    319529, 109922, 190544, 85871, 195440, 287259, 5157, 201522, 193867, 272042, 61749, 268214,
    45216, 35844, 2280, 35964, 79657, 105267, 170654, 221455, 130084, 169817, 96160, 223104,
    13520, 12665, 302504, 80704, 270066, 261315, 12844, 114967, 42897, 294239, 96507, 55681,
    383519, 108023, 107372, 360300, 130467, 267052, 61910, 299487, 80847, 130048, 109768, 258504,
    180840, 72227, 17839, 73187, 181329, 190025, 153129, 127087, 168592, 170259, 150094, 130888,
    248966, 3222, 170444, 197492, 337628, 167511, 72651, 241148, 262182, 29130, 188377, 131244,
    109905, 109937, 29163, 230002, 62433, 211182, 126342, 337392, 294355, 139156, 267180, 55499,
    73937, 85416, 188562, 5001, 17576, 382987, 262238, 281096, 338179, 55536, 38559, 16232, 85522,
    40526, 16326, 112853, 350917, 355346, 3664, 244380, 319562, 295130, 144632, 139563, 390382,
    181870, 144721, 390389, 212974, 331103, 378945, 6039, 390353, 372455, 206928, 251174, 368941,
    262867, 390412, 145728, 254041, 218949, 133654, 213623, 267750, 334489, 330824, 224009,
    334496, 67722, 194655, 87535, 263434, 390420, 390439, 20572, 355756, 182860, 234275, 388401,
    214215, 323766, 197412, 191940, 263819, 338596, 340139, 251842, 251859, 355955, 7509, 390256,
    232628, 390451, 290592, 385908, 238598, 259134, 134811, 258024, 188056, 252610, 254292,
    148552, 390464, 334443, 176924, 135985, 122800, 226376, 266155, 266161, 390481, 277787,
    241941]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [157729, 34379, 94238, 112236, 115361, 64448, 94127, 10434, 180223, 27790, 43661, 127259,
    208116, 34620, 115531, 35262, 44584, 293780, 103130, 266514, 38839, 104183, 408, 139983,
    268232, 80020, 52640, 67187, 38353, 338, 169408, 369533, 103160, 53968, 115747, 1608, 35102,
    1520, 79634, 299129, 841, 104486, 79908, 72318, 64752, 129962, 158219, 12230, 104444, 95331,
    101571, 29277, 11696, 1709, 1312, 244195, 272696, 127029, 236741, 13707, 301808, 13302,
    372239, 277986, 261615, 68457, 132017, 190502, 180040, 41272, 102381, 327449, 249039, 320886,
    309736, 301698, 333320, 333355, 282084, 371348, 280071]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [157729, 69647, 195204, 94238, 43566, 45721, 208467, 43570, 69723, 266352, 37644, 94125, 49283,
    10347, 34620, 1689, 115531, 104183, 26911, 408, 10432, 208116, 104352, 35262, 79908, 80292,
    38839, 53968, 268232, 266632, 320587, 299129, 40549, 226487, 27758, 272696, 127029, 112932,
    54547, 79035, 369533, 64664, 70892, 64752, 129962, 158219, 12230, 35225, 229068, 1709, 1312,
    841, 244195, 236741, 372484, 301808, 170216, 68457, 170899, 85696, 201390, 190502, 180040,
    63785, 65751, 41272, 102381, 351113, 141120, 249039, 114149, 320886, 371888, 191993, 134281,
    333320, 280071, 136096]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [157729, 69647, 9955, 195204, 45721, 43566, 208467, 26911, 10125, 69723, 43570, 266352, 10432,
    10347, 43661, 64448, 208116, 108285, 79908, 35292, 147190, 70008, 104352, 35262, 1689, 38839,
    49293, 226487, 27758, 272696, 54547, 272856, 96695, 181208, 408, 79027, 220329, 369533, 12201,
    12230, 35225, 158099, 299129, 270059, 209025, 236741, 372484, 294296, 288161, 38369, 125233,
    130603, 299265, 131995, 68457, 170899, 190502, 180040, 351113, 390500, 141120, 348860, 114149,
    255434, 357560, 146155, 381922, 134281, 333320]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [9955, 195204, 34379, 43566, 43570, 115361, 26911, 266352, 10347, 127259, 64448, 27790, 43661,
    79908, 123088, 34620, 104352, 1477, 1689, 35292, 38839, 79027, 44750, 95331, 266524, 67187,
    38353, 139335, 220329, 268232, 52861, 95199, 28670, 1520, 226487, 27758, 72318, 299265,
    369533, 158219, 12230, 35225, 40549, 1312, 841, 222574, 148973, 63336, 236741, 372484, 261531,
    128774, 288161, 379858, 13302, 130028, 125233, 130603, 160975, 132017, 170899, 18088, 83917,
    123501, 351113, 293294, 390500, 295277, 282962, 19794, 320886, 146155, 323484, 309736, 390514,
    156729, 333355]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [69604, 38781, 38764, 34379, 127259, 74, 82, 162, 208652, 310, 34552, 64448, 38839, 64543,
    125487, 193322, 44563, 115361, 100697, 26983, 260737, 293780, 311012, 235260, 338, 44584,
    123088, 27790, 79009, 34490, 34620, 107004, 10601, 79392, 27307, 70019, 287211, 100961,
    236390, 10701, 169408, 103130, 35818, 66357, 43661, 150050, 53583, 48598, 12018, 142806,
    52640, 69863, 272283, 11147, 841, 293926, 123070, 69875, 380, 139983, 198486, 104486, 199547,
    37583, 160790, 268232, 1608, 48920, 38979, 70342, 95331, 1520, 79634, 187738, 27400, 1358,
    28065, 377864, 96120, 80361, 95263, 11696, 266545, 49974, 189481, 199712, 136320, 189309,
    1645, 79657, 80704, 38353, 143131, 103282, 268214, 158219, 64865, 140315, 28670, 70879,
    140018, 29277, 35123, 101088, 48898, 208251, 1312, 28577, 380100, 81769, 45440, 50014, 284805,
    13628, 151425, 269674, 13188, 168543, 29800, 13302, 206601, 241358, 55104, 36553, 56115,
    304627, 28488, 35844, 101558, 150844, 244195, 13426, 268485, 205909, 13520, 62126, 270066,
    96241, 101286, 158961, 72826, 312946, 123318, 42897, 320473, 97530, 43978, 351043, 158590,
    67429, 108023, 107372, 96520, 267052, 236636, 136500, 109768, 130616, 322597, 83170, 104989,
    282643, 82579, 43160, 84594, 300133, 40966, 294597, 82666, 140792, 255788, 147480, 30053,
    255796, 315731, 262182, 15856, 15884, 109922, 29163, 226517, 190544, 211168, 126340, 337392,
    85871, 195440, 287259, 201522, 355346, 170654, 130084, 223104, 180555, 140089, 187069, 128774,
    248003, 180840, 40771, 15019, 147661, 127087, 72318, 168592, 284844, 277986, 270029, 196551,
    236648, 315082, 109569, 248273, 388301, 16685, 65413, 16722, 65074, 255748, 164583, 164595,
    311166, 116967, 40989, 285734, 365426, 43208, 316553, 132017, 61967, 316934, 261652, 319529,
    105769, 334207, 179395, 294649, 294915, 97069, 228408, 55499, 73937, 188562, 261487, 105224,
    338179, 261889, 123501, 112853, 38575, 45612, 262294, 310319, 319562, 327383, 327398, 144611,
    390389, 196755, 331103, 190965, 113816, 343509, 144917, 337445, 373944, 368609, 5910, 206874,
    378945, 18997, 390538, 295574, 390353, 372455, 390550, 323055, 113999, 368941, 254041, 218949,
    390571, 110569, 305674, 263155, 202282, 337200, 330826, 320886, 19975, 334496, 237803, 344843,
    213906, 263434, 146155, 323315, 323379, 207279, 38625, 274800, 381916, 250077, 41615, 234275,
    341585, 323484, 388401, 371988, 88015, 390579, 119124, 98992, 183021, 390603, 58068, 390609,
    318260, 254801, 251714, 323766, 390514, 338596, 251842, 275226, 390636, 251859, 355955,
    214578, 390641, 257067, 296779, 183671, 341879, 156729, 366542, 324586, 280654, 122174,
    175068, 156983, 271947, 185219, 325533, 373758, 308625, 390464, 176758, 207906, 175459,
    100545, 93845]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [126922, 298900, 26692, 34400, 108707, 48213, 94238, 266350, 217471, 34505, 124488, 301584,
    266352, 79080, 10434, 142076, 43713, 26883, 282302, 109197, 104331, 103108, 310419, 44548,
    109209, 129529, 11044, 28292, 266514, 235431, 115757, 270032, 259247, 80291, 27480, 103160,
    64789, 104444, 299052, 299954, 79467, 299071, 150950, 45292, 35102, 39557, 299129, 11271,
    129469, 375424, 235736, 312848, 130048, 301625, 50884, 337628, 49882, 72783, 43907, 1092,
    49916, 1119, 35976, 70716, 291505, 101571, 158905, 28261, 284659, 70857, 37982, 80156, 125216,
    292431, 12695, 170125, 72846, 206351, 200122, 105388, 85633, 261601, 83354, 3151, 30013,
    181060, 131201, 17387, 62419, 205781, 62433, 309243, 294355, 294979, 170566, 17576, 40512,
    348738, 74122, 295277, 221288, 102604, 296448, 154012, 390238, 346328, 286091, 197412, 390256,
    24760, 219719, 278761, 334425, 388903, 226241, 286642]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [126922, 108707, 94238, 266350, 217471, 34505, 301584, 104183, 226450, 38919, 53437, 129738,
    150281, 142076, 69836, 10434, 38820, 267984, 43713, 282302, 109197, 94245, 103108, 104331,
    44548, 45868, 42571, 34684, 408, 335502, 64060, 109282, 211520, 53633, 369533, 10836, 180223,
    28292, 235431, 10103, 94127, 34912, 103160, 70690, 95271, 266514, 80020, 259247, 14944,
    115747, 71516, 104444, 35102, 11271, 260988, 291316, 298942, 35397, 128626, 299071, 1092,
    188392, 70857, 94661, 64116, 299052, 303718, 209003, 266725, 114967, 235736, 312848, 258504,
    217741, 52861, 279591, 35964, 291505, 101571, 199771, 28261, 12163, 299129, 1709, 165980,
    284673, 272696, 193933, 316104, 292431, 239612, 375424, 170125, 112932, 236741, 72846, 72004,
    130463, 54566, 130048, 73187, 105388, 116826, 85633, 261615, 55718, 83354, 346264, 3151,
    50910, 17988, 117747, 68457, 337628, 17387, 180040, 62433, 309243, 294355, 85416, 17576,
    262238, 40512, 3664, 181870, 6039, 251174, 390412, 87535, 202713, 355756, 254152, 296448,
    154012, 197412, 390256, 290592, 301698, 276957, 238598, 188056, 60867, 266161]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [126922, 26692, 9955, 43570, 266352, 79080, 37558, 301584, 53437, 142072, 38919, 161303, 107098,
    69836, 267984, 208502, 43713, 44548, 279251, 94245, 104331, 220329, 42571, 34912, 301789,
    38892, 109282, 266524, 35292, 235431, 80291, 565, 199578, 70690, 95271, 80070, 27108, 139335,
    68377, 52861, 11271, 115800, 260988, 222574, 291316, 236087, 271490, 235736, 54057, 44750,
    45292, 72797, 189555, 94661, 129469, 205920, 302504, 71171, 71557, 114967, 243311, 258504,
    16449, 181329, 170041, 259409, 217741, 240976, 158393, 1092, 35980, 70716, 101571, 199771,
    70856, 37982, 165980, 193933, 96160, 316104, 63336, 12665, 200910, 322489, 178770, 30839,
    288161, 300603, 96373, 148993, 43083, 128684, 105388, 281017, 160975, 150094, 261996, 346264,
    83386, 243901, 187794, 248044, 288324, 337628, 18088, 278044, 312174, 17387, 62433, 294355,
    124908, 55536, 85522, 30634, 350917, 3664, 74219, 139563, 181870, 295277, 32063, 251174,
    267750, 316383, 390239, 214479, 24660, 138931, 390670, 290592, 385908, 238598, 265351, 390673,
    241941]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [298900, 26692, 9955, 26883, 48213, 301584, 38919, 43570, 266352, 79080, 142076, 27056, 42571,
    267984, 310419, 282303, 279251, 107098, 301789, 94245, 37558, 53437, 220329, 26995, 139335,
    79250, 109278, 129529, 270032, 95279, 266524, 53633, 199578, 10851, 150350, 107190, 68377,
    52861, 80291, 150299, 27108, 79467, 1119, 266475, 11271, 222574, 311575, 340877, 147197,
    123354, 299071, 44750, 45292, 70716, 284659, 38123, 129469, 125216, 375424, 13605, 200122,
    13706, 54140, 258504, 170041, 50884, 312174, 85522, 217741, 240976, 43911, 79702, 49916,
    35980, 158905, 199771, 70856, 80987, 12665, 12695, 322489, 71548, 294239, 288161, 379858,
    301625, 137069, 237113, 268621, 273026, 83114, 45517, 85633, 82593, 262047, 83386, 194162,
    116941, 105560, 250474, 188498, 30013, 67295, 41100, 181060, 132369, 131226, 278044, 15963,
    62419, 124908, 107553, 74122, 381668, 295277, 32063, 330289, 389460, 6085, 19991, 224025,
    381844, 221700, 87535, 380212, 87784, 283348, 256643, 390238, 21958, 326037, 124181, 323957,
    173112, 138931, 238598, 326403, 388903, 104046]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [111268, 69606, 9955, 38764, 34379, 127259, 82, 43570, 10025, 27038, 162, 208502, 199404, 94245,
    94319, 38839, 103045, 44563, 94375, 64448, 34655, 310, 266352, 311012, 303690, 279560, 53437,
    34552, 26960, 94155, 27108, 142072, 111326, 107098, 123070, 107826, 267984, 26786, 208661,
    107004, 42581, 27307, 26747, 139842, 39278, 37749, 198486, 125587, 259218, 376006, 53583,
    220329, 142111, 293172, 79406, 280755, 100961, 35818, 11109, 266524, 70388, 70229, 63190,
    303062, 115800, 35292, 199547, 187738, 39172, 52657, 228054, 11609, 284651, 322460, 260988,
    222574, 279295, 189529, 208752, 101206, 28670, 70856, 129469, 44021, 38097, 49713, 291316,
    95331, 68526, 199771, 12184, 268214, 111853, 53913, 70658, 28488, 158379, 377864, 115867,
    35225, 95261, 169590, 95023, 12163, 49974, 54057, 28073, 35410, 158393, 35980, 95513, 28585,
    11103, 35924, 68377, 52861, 1645, 70976, 44782, 101645, 28596, 35844, 300365, 101558, 150844,
    158039, 12018, 150904, 151053, 13520, 62126, 200875, 282429, 270873, 142866, 30839, 71557,
    46169, 379858, 267052, 71471, 123372, 167389, 254351, 271380, 282379, 242384, 12651, 180572,
    322489, 242026, 2547, 138768, 284805, 81139, 300393, 71188, 103614, 272750, 294216, 288161,
    300603, 96373, 351043, 304036, 148993, 168543, 254503, 96541, 153092, 168545, 211564, 48541,
    111439, 130028, 31009, 236440, 128684, 14313, 180507, 2371, 223104, 63336, 95708, 29420,
    188313, 206254, 81724, 196499, 110019, 71548, 128646, 179317, 12822, 272615, 206416, 81944,
    168901, 49750, 280452, 151477, 97606, 217695, 80847, 13302, 143115, 160852, 167370, 244028,
    206601, 244302, 290181, 130603, 304711, 143777, 322597, 147653, 341108, 116865, 50684, 290901,
    151670, 212480, 56331, 127482, 102174, 15237, 82666, 287221, 117747, 31280, 248044, 126023,
    288324, 371580, 309107, 390692, 181048, 294915, 109922, 152860, 228302, 211156, 255984,
    211168, 85350, 267152, 294389, 218166, 322681, 44355, 74211, 98424, 221441, 12665, 375451,
    82865, 166802, 28886, 271557, 110066, 44860, 161835, 131616, 105388, 163429, 317828, 322741,
    97688, 153129, 83088, 160975, 84509, 127087, 153158, 83114, 143904, 196597, 281666, 212270,
    104991, 261996, 97805, 152320, 72369, 97836, 268660, 73384, 73403, 40882, 16722, 65074,
    139446, 97881, 212525, 130778, 15216, 125283, 139470, 279649, 16780, 389559, 250474, 305030,
    255788, 147478, 126268, 83595, 118091, 158758, 31395, 143394, 250386, 200483, 255796, 159445,
    312647, 261786, 126313, 199930, 102285, 171040, 176975, 147848, 205805, 210807, 190544, 98308,
    237205, 322661, 17509, 55499, 272968, 209395, 73983, 188562, 152971, 194335, 281096, 62532,
    3628, 30534, 143682, 294992, 285452, 261889, 322860, 3632, 85506, 282622, 5148, 112853,
    108108, 237031, 72227, 43122, 17825, 84430, 130616, 371601, 167414, 72320, 102045, 143269,
    175935, 279372, 127465, 143325, 118034, 44278, 237130, 288199, 179505, 365426, 286240, 187794,
    16945, 267071, 152538, 273190, 200530, 334207, 188377, 131226, 177455, 18096, 123832, 56149,
    85302, 319374, 322812, 117900, 105224, 85459, 17743, 200733, 31958, 5277, 244370, 390500,
    45620, 390706, 132859, 36910, 390723, 118215, 295277, 331757, 32063, 371972, 390750, 171436,
    390759, 362431, 351124, 390782, 124818, 390788, 388325, 390806, 352135, 343486, 341281,
    218673, 197814, 253788, 357902, 322873, 390830, 322895, 322899, 295355, 18670, 335833, 133269,
    69093, 5910, 269725, 249014, 317303, 378945, 344378, 209775, 138899, 390353, 322979, 251137,
    267264, 86673, 309437]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [379892, 323097, 323114, 309466, 323158, 267750, 369181, 376332, 300009, 224025, 390838, 150012,
    295988, 390856, 344843, 138129, 379010, 323315, 365869, 220592, 323340, 373985, 253105,
    214055, 194715, 323379, 172103, 38609, 379905, 352514, 194734, 167667, 274800, 353954, 323439,
    390871, 323484, 388401, 323500, 285103, 224374, 214215, 379922, 198990, 377918, 339719,
    390887, 248400, 153861, 323526, 224580, 312476, 327883, 323557, 390905, 162526, 183035, 58047,
    313636, 323710, 167817, 335253, 323712, 323766, 323782, 172573, 275172, 191971, 172603,
    364599, 21373, 88580, 372904, 323855, 323868, 115280, 256892, 177693, 382088, 390926, 323930,
    264041, 245621, 369885, 323948, 323957, 382103, 390942, 192262, 390956, 296779, 390973,
    264107, 323979, 89273, 125385, 323993, 75672, 194837, 389630, 390977, 245709, 356767, 363137,
    51554, 228692, 22469, 285590, 192462, 390993, 391022, 275901, 178528, 391027, 324499, 300202,
    324534, 381329, 377784, 134237, 134279, 289725, 324544, 350724, 134388, 225795, 238598,
    324604, 234658, 391042, 227577, 324617, 47915, 243084, 391067, 134563, 228850, 286785, 391085,
    324645, 390673, 78302, 388844, 232841, 146551, 269440, 324659, 232848, 326487, 291179, 253861,
    324677, 134870, 324691, 269456, 336979, 298176, 391092, 134971, 134994, 346482, 92612, 269783,
    238925, 277241, 324742, 52202, 285399, 378648, 391105, 324793, 327032, 357415, 227658, 176768,
    350766, 391123, 290769, 240941, 324816, 217228, 122716, 329503, 391138, 324927, 298798,
    277707, 266130, 68185, 372408, 329532, 324933, 260556, 157501, 383432, 149884, 324954, 391165,
    78597, 279181, 139281, 391183, 104046, 93845, 325002, 337152, 353838, 160667]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [66873, 34386, 48213, 38781, 34329, 68, 26692, 63127, 64543, 260264, 48452, 34490, 43776,
    125487, 38919, 125506, 61575, 37558, 42571, 123088, 107810, 69371, 282303, 139335, 193322,
    26995, 79009, 69875, 285984, 27790, 249, 34780, 260737, 112098, 10505, 26808, 66357, 311054,
    94392, 43661, 150350, 279251, 380, 208164, 70019, 10618, 11846, 61640, 220362, 140018, 280399,
    301789, 104164, 80291, 37583, 280331, 128621, 142806, 79657, 208731, 27423, 107190, 70716,
    205640, 340877, 39385, 48598, 11971, 128730, 48898, 124924, 142086, 100798, 28208, 158905,
    124523, 36016, 104505, 359954, 27400, 10851, 267658, 193495, 43683, 35123, 48920, 260892,
    45230, 11147, 37883, 140315, 129888, 1312, 236487, 269674, 258504, 1275, 101571, 44090, 95279,
    208251, 266545, 124616, 28142, 242840, 325690, 40603, 302504, 80704, 50014, 13605, 250060,
    179300, 151425, 13734, 13188, 331066, 266754, 116922, 73668, 67295, 85816, 132418, 52811,
    44750, 45292, 96120, 43931, 1164, 28714, 63200, 314956, 81769, 247116, 45440, 180555, 42894,
    178770, 72826, 312946, 185795, 179356, 67348, 12805, 187069, 97507, 103621, 163869, 62293,
    389016, 150067, 147617, 243792, 72088, 50139, 109746, 271413, 72166, 162105, 15019, 237113,
    72318, 140673, 268621, 273024, 131783, 355315, 319470, 196551, 236648, 40209, 170041, 315082,
    83386, 40862, 129211, 140792, 294799, 15318, 113249, 315731, 15884, 17316, 144341, 152911,
    186035, 132572, 337392, 209694, 4974, 1438, 95556, 205909, 55597, 136650, 39693, 379416,
    103434, 193562, 43978, 294235, 248003, 109736, 83055, 38353, 48983, 101428, 206566, 236636,
    140297, 116475, 113110, 137069, 228365, 83170, 162174, 16646, 262047, 248273, 262050, 16685,
    65413, 348518, 176152, 40913, 255748, 164583, 164595, 311166, 252864, 85680, 151712, 14474,
    179545, 137383, 316553, 313096, 117011, 4508, 367310, 159401, 212336, 18088, 132369, 299580,
    56115, 153427, 83865, 117138, 361659, 278044, 278220, 179419, 271598, 15962, 126036, 126340,
    294380, 325813, 171132, 30519, 195440, 85522, 45612, 322700, 327385, 381668, 85999, 123931,
    391196, 288438, 18428, 196775, 331103, 190965, 5701, 123997, 244526, 113881, 391210, 220199,
    391217, 317127, 267308, 64427, 288744, 389883, 391233, 330826, 111752, 334496, 127945, 146155,
    6792, 331476, 202720, 354795, 38625, 250077, 234275, 389244, 296342, 198412, 188790, 119124,
    182997, 183059, 373773, 249808, 256784, 180063, 275226, 21958, 325168, 214769, 173112, 259889,
    89220, 232587, 24686, 138931, 156729, 45057, 121942, 331269, 329896, 235860, 52052, 232783,
    92434, 325514, 232824, 122174, 156983, 185227, 185252, 106723, 78462, 325533, 391262, 280273,
    277522, 26109, 321856, 226367, 168298, 372420, 359666]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -4, -1) (1, 0, 1)
  c44 = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [34311, 94209, 69622, 115361, 160675, 301584, 27144, 46038, 79080, 10303, 78888, 100697, 124449,
    78775, 310419, 299007, 49270, 79297, 94731, 260719, 109300, 260957, 221063, 10383, 10659,
    109278, 150861, 169537, 311575, 53864, 272283, 266475, 36046, 147197, 120, 287211, 53633,
    303768, 299071, 158219, 270032, 71014, 112200, 361598, 201222, 160792, 80625, 125639, 49916,
    1119, 284659, 68388, 236087, 292424, 346541, 128774, 13706, 95730, 107995, 43083, 123696,
    82593, 249764, 65427, 55104, 137340, 15892, 150326, 43911, 209417, 281643, 44767, 53896,
    14718, 149049, 268500, 64983, 270066, 130379, 180814, 28786, 302518, 40698, 73050, 261274,
    226859, 248271, 45517, 277986, 97769, 107404, 316165, 286985, 273101, 116941, 177416, 272918,
    310764, 108048, 294649, 15856, 355346, 139563, 182185, 326705, 189395, 302763, 327924, 119328,
    390636, 106368, 258934, 24905, 317244, 308100, 326403, 258045, 326617, 330745, 308625, 176758,
    391268]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -8, -1) (1, 0, 1)
  c45 = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [63060, 195204, 52544, 43566, 129672, 115361, 160675, 120, 27144, 38892, 10303, 100697, 78888,
    208652, 161303, 46038, 79297, 299007, 79027, 94731, 260957, 78939, 236311, 293959, 80070,
    268232, 125155, 27758, 42513, 10383, 27175, 287211, 565, 109282, 71014, 169537, 353851, 95208,
    361598, 235431, 259247, 180347, 271490, 335530, 201222, 109905, 34912, 298942, 321380, 104352,
    95482, 189555, 95057, 37890, 96160, 143023, 13539, 261531, 128774, 95730, 107995, 187082,
    147376, 43083, 169787, 177416, 272918, 36553, 83917, 303768, 35018, 43907, 80361, 281643,
    267674, 53896, 165980, 193933, 180401, 149049, 29483, 325009, 101286, 266903, 40696, 248931,
    226859, 181322, 147720, 286987, 65427, 273101, 317777, 30053, 197667, 241148, 312174, 228409,
    124908, 16160, 55536, 350917, 355346, 3664, 139563, 181870, 390389, 326709, 262867, 389860,
    207038, 381844, 87377, 213906, 189395, 32475, 302763, 381922, 390239, 119328, 390636, 222238,
    258934, 290592, 259126, 24909, 234699, 317244, 366708, 354181, 61485, 327013, 241941, 205310,
    359339]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -8, -3) (1, 0, 1)
  c46 = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [40, 26581, 63060, 195204, 43566, 34510, 38809, 45739, 38892, 69622, 161303, 299007, 107239,
    49270, 37812, 299957, 160675, 266345, 379757, 1477, 1496, 80622, 80527, 199419, 150326,
    266475, 36046, 27758, 147197, 43006, 268044, 94731, 68484, 80625, 1122, 95208, 311575, 107082,
    136361, 292424, 180347, 271500, 40708, 137296, 78939, 27175, 29281, 71014, 53894, 64946,
    189555, 180401, 304159, 12700, 29487, 325009, 261531, 125809, 201222, 97622, 243311, 261593,
    73279, 109825, 196609, 163638, 272918, 170422, 137367, 147503, 197667, 4635, 16174, 65764,
    3664, 47196, 139563, 391287, 182185, 326705, 230428, 262867, 244755, 296142, 391304, 302763,
    381922, 355876, 259134, 24905, 258045, 241941, 205310, 326421]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -8, -3) (1, 0, 1)
  c47 = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [40, 298906, 43566, 266345, 69622, 100697, 161303, 69790, 124449, 49278, 78775, 27494, 136345,
    784, 221063, 78939, 94731, 293464, 109486, 109278, 260957, 53864, 147197, 260719, 379757,
    49357, 80622, 80527, 311575, 107082, 27758, 49916, 1122, 266475, 36046, 112200, 81782, 150326,
    68484, 299071, 80625, 79967, 189555, 217553, 70282, 180347, 13539, 325009, 54253, 261531,
    235484, 153223, 85568, 235675, 104352, 160792, 12201, 28539, 125639, 1308, 1520, 80361, 29281,
    150619, 284659, 68388, 300260, 272674, 272703, 127014, 268500, 292424, 304159, 222728, 142915,
    29487, 178065, 346541, 200950, 13706, 270012, 226581, 43083, 201222, 243311, 229127, 248271,
    73279, 115056, 97769, 107404, 181365, 196609, 73453, 286985, 310764, 147503, 108048, 226732,
    139563, 313213, 391287, 212933, 362370, 19156, 262867, 20218, 256551, 296142, 391304, 146269,
    390239, 251656, 390636, 322114, 259134, 329242, 260500, 326413, 258045, 324711, 61485, 279190,
    326421]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -8, -1) (1, 0, 1)
  c48 = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [26581, 66873, 63060, 195204, 52544, 43566, 34386, 34329, 160675, 74, 34490, 26911, 125506,
    38919, 94087, 64543, 299, 48452, 129664, 38892, 161303, 107810, 78888, 208652, 69836, 49293,
    299007, 69875, 285984, 37812, 26808, 150281, 45888, 78939, 42571, 34938, 43661, 34912, 10347,
    69371, 311054, 193383, 150350, 1477, 34948, 79027, 299957, 783, 79295, 303768, 321380, 109282,
    27564, 380, 298942, 128730, 37583, 205640, 27758, 11457, 104352, 70775, 39385, 39530, 79657,
    151036, 267674, 353851, 361598, 193495, 43683, 95271, 71014, 1689, 12057, 63200, 189555,
    344030, 70318, 1122, 101068, 129888, 103385, 266545, 28714, 158017, 95057, 235736, 27175,
    140315, 95199, 124523, 53894, 84343, 205920, 302504, 180347, 67187, 147376, 43083, 14958,
    303177, 258504, 272918, 107489, 17407, 52811, 95482, 28222, 44090, 299012, 115829, 28142,
    270059, 180409, 40603, 209003, 239612, 80704, 13539, 42894, 379816, 271490, 261531, 151409,
    389016, 40696, 209221, 109825, 299265, 123730, 187183, 161568, 85680, 31269, 285751, 137367,
    41124, 84916, 18088, 41209, 326693, 17316, 83917, 262202, 54688, 222696, 16160, 30634, 35018,
    267658, 12201, 45230, 2281, 1275, 43931, 208183, 12092, 380100, 193933, 96160, 143023, 112415,
    112919, 12700, 189702, 29483, 266903, 39693, 3876, 69411, 29495, 178770, 280977, 288102,
    95730, 107995, 30864, 108023, 272640, 288281, 360300, 299486, 261287, 125233, 243311, 226859,
    269694, 96663, 281017, 131672, 340978, 222881, 152279, 140673, 282575, 110127, 290070, 181365,
    112764, 15318, 339703, 113249, 151775, 197667, 211012, 49195, 241148, 190502, 170534, 230002,
    153459, 144399, 126342, 228409, 123874, 62003, 262238, 195440, 55536, 85522, 16318, 201522,
    350917, 208310, 3664, 322700, 150139, 293294, 139563, 181870, 391314, 181966, 390389, 182185,
    133338, 391217, 372455, 201883, 262867, 244755, 230635, 330824, 87320, 207038, 242035, 325083,
    189395, 146155, 32475, 302763, 381922, 234275, 224542, 356990, 355876, 326033, 257122, 391341,
    173112, 192336, 99210, 154889, 390256, 24660, 258934, 390451, 126759, 290592, 111094, 146372,
    259134, 299854, 24905, 92086, 134811, 252463, 391344, 122438, 391360, 303582, 242766, 334457,
    207972, 122800, 327013, 354633, 136126, 34288, 241941, 391387, 271317]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -4, -3) (1, 0, 1)
  c49 = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [126922, 34510, 38773, 63127, 115361, 45739, 27790, 37558, 69723, 43776, 123088, 111564, 10618,
    120, 217481, 260957, 10125, 42513, 293959, 44615, 139335, 10451, 70008, 44750, 180291, 104331,
    208164, 107239, 70930, 72797, 359954, 35397, 1092, 80238, 61640, 316104, 266725, 331066,
    201222, 72318, 170925, 70690, 268232, 108762, 1438, 158099, 188392, 48920, 40549, 227842,
    260892, 169537, 42911, 193562, 13734, 325039, 116278, 62293, 335530, 248931, 101428, 290168,
    181322, 273024, 44717, 151815, 109937, 63484, 17638, 138863, 241425, 381668, 331734, 256244,
    389860, 67722, 202720, 354795, 377598, 187852, 389244, 74866, 214274, 91780, 222238, 138931,
    156729, 385908, 319945, 277520]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -8, -5) (1, 0, 1)
  c50 = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [126922, 69647, 34510, 38773, 63127, 10103, 69622, 69723, 43776, 161260, 111564, 10618, 120,
    217481, 10125, 64060, 80238, 303123, 79908, 45721, 44615, 43713, 49319, 107239, 260668, 70008,
    208164, 70930, 149900, 61839, 163366, 104331, 72797, 71053, 61640, 255613, 3788, 316104,
    266725, 54547, 278079, 137296, 35397, 70690, 108762, 158099, 80383, 188392, 226487, 372484,
    116278, 293605, 81441, 272856, 54566, 101428, 266783, 278060, 171136, 299510, 44717, 15468,
    179395, 109937, 291623, 138863, 181208, 331734, 348860, 389860, 67722, 316289, 354795, 377598,
    74866, 357187, 284252, 391406, 385908, 258024, 353561, 226376, 48446, 266161]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -8, -7) (1, 0, 1)
  c51 = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [126922, 69647, 34510, 38809, 266345, 69622, 160763, 69723, 37558, 45739, 123088, 243160, 10125,
    27135, 282303, 61575, 49319, 199419, 217481, 260668, 44615, 161260, 104331, 10451, 70008,
    44750, 255613, 111564, 94731, 303123, 53702, 359954, 61839, 292424, 247941, 35397, 260892,
    226487, 107082, 316104, 40708, 163366, 200325, 97622, 266783, 259256, 151603, 162174, 137296,
    147503, 170925, 48590, 195833, 70930, 3702, 53887, 158099, 80383, 48920, 72797, 1217, 158150,
    317746, 101655, 195284, 266725, 116278, 201222, 158338, 278060, 261593, 171136, 83241, 195903,
    291032, 15468, 151815, 109937, 291623, 302660, 138863, 201536, 381668, 348860, 67722, 240019,
    377598, 41655, 138931, 284252, 391406, 385908, 353561, 277520]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -8, -7) (1, 0, 1)
  c52 = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [40, 34510, 38809, 49270, 260264, 26692, 37558, 45739, 123088, 69622, 266345, 27135, 10618,
    61575, 199419, 260668, 282303, 161260, 104331, 70008, 107239, 26999, 111564, 61640, 208731,
    94731, 44750, 80527, 107082, 292424, 143055, 331066, 200325, 259256, 151603, 178977, 137296,
    313096, 170925, 3702, 158099, 48920, 247116, 180555, 136650, 193562, 13734, 62293, 40708,
    201222, 101428, 97622, 266783, 317649, 261593, 261920, 73279, 147503, 117822, 15468, 138859,
    47196, 381668, 391287, 221545, 348860, 18953, 256244, 202720, 187852, 389244, 138931, 353561,
    319945]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -8, -5) (1, 0, 1)
  c53 = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [40, 26581, 66873, 63060, 34386, 195204, 43566, 34329, 52544, 260646, 69804, 26911, 160675,
    34510, 129664, 260668, 45739, 69622, 78977, 38892, 303, 27135, 26999, 123088, 49293, 61575,
    107810, 282303, 70008, 266345, 161303, 49270, 150283, 104331, 10347, 150350, 270737, 10535,
    37558, 10242, 69836, 199419, 53702, 37579, 27564, 70245, 42571, 94731, 317561, 104352, 107082,
    27758, 299957, 129802, 208731, 784, 136361, 39530, 95199, 128730, 1308, 128738, 27175, 104115,
    39385, 1477, 1689, 63200, 1217, 303768, 195833, 44750, 1496, 80527, 45292, 80383, 1332, 42894,
    371560, 151603, 266848, 45230, 70775, 1289, 43683, 70716, 43931, 158099, 39536, 188392, 48920,
    115829, 53894, 185746, 12092, 158150, 260906, 292424, 302504, 29468, 3876, 271500, 261531,
    111416, 389016, 288281, 163366, 317601, 82445, 266783, 259256, 261593, 123730, 178977, 137296,
    137367, 65540, 197685, 170925, 84916, 48590, 267658, 3702, 80625, 28208, 101571, 196093,
    29281, 95271, 260892, 270059, 80915, 96160, 40603, 109640, 140221, 80704, 81758, 247116,
    29483, 325009, 379816, 13580, 29495, 258439, 179439, 36269, 197264, 158327, 269674, 43083,
    40708, 200325, 299486, 140188, 187768, 266764, 163423, 236636, 315607, 125746, 131601, 40147,
    73279, 143214, 140673, 110127, 14437, 181365, 196609, 112764, 244309, 16621, 195903, 291032,
    248966, 317700, 147503, 132035, 15468, 4635, 67050, 15542, 280427, 17556, 16174, 233827,
    138859, 85522, 47196, 139563, 123931, 348860, 182185, 18953, 262867, 240019, 87738, 381922,
    187852, 263558, 214196, 87961, 355876, 74952, 165595, 24660, 138935, 318891, 146340, 92086,
    326236, 353561, 62845, 314777, 93726, 391422, 66294, 241941, 271317]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -4, -3) (1, 0, 1)
  c54 = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [48213, 34490, 26692, 74, 48452, 94087, 285984, 107789, 260264, 380, 150326, 64543, 26808,
    124924, 147197, 125506, 299007, 68484, 71075, 61642, 103621, 72362, 284922, 35123, 266545,
    28142, 64946, 112382, 193905, 180555, 136650, 39693, 108386, 331066, 290168, 101914, 271413,
    282575, 49195, 62003, 221545, 256244, 202720, 296342, 232587, 376974, 350858]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -8, -5) (1, 0, 1)
  c55 = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [34490, 74, 94087, 48452, 285984, 79106, 160763, 380, 10125, 44615, 101237, 69723, 64529, 26808,
    71014, 267674, 125506, 299007, 321380, 71075, 293971, 205920, 14958, 83241, 187183, 285751,
    261043, 266545, 12057, 28142, 112382, 317746, 61839, 239612, 101655, 266903, 71152, 30820,
    266725, 136737, 271413, 282575, 272918, 49189, 151815, 17078, 62003, 284922, 16248, 350917,
    133338, 391434, 329720, 224542, 298774, 350858]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -8, -7) (1, 0, 1)
  c56 = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [34490, 26692, 39074, 94087, 285984, 10125, 107789, 79106, 45721, 64529, 44615, 101237, 26808,
    150326, 267674, 63684, 71075, 52641, 94906, 205920, 72130, 83241, 285751, 299007, 260954,
    1615, 70803, 196107, 11502, 317746, 61839, 2460, 136650, 71152, 30820, 108386, 236109, 136737,
    101914, 15075, 284851, 187183, 188481, 49189, 284922, 16248, 262457, 133332, 265317, 376974,
    378114]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -8, -7) (1, 0, 1)
  c57 = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [48213, 78775, 26692, 34490, 48452, 107789, 79106, 252726, 380, 268044, 64529, 150326, 124924,
    45721, 27057, 147197, 125506, 68484, 1423, 63684, 71075, 158958, 61642, 94906, 83241, 327212,
    97321, 35123, 11502, 266483, 64946, 193905, 180555, 30820, 108386, 236109, 136737, 15075,
    143231, 188481, 56511, 262457, 145184, 133332]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -8, -5) (1, 0, 1)
  c58 = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [40, 298906, 34386, 63060, 38781, 78775, 48213, 260646, 68, 26692, 34510, 69622, 26999, 125506,
    193335, 252726, 45739, 61575, 78939, 48452, 107810, 266345, 42571, 107789, 282303, 10155,
    49278, 161303, 249, 123088, 112098, 380, 94033, 139064, 37558, 124449, 150350, 311054, 169444,
    150326, 69790, 199419, 379757, 43661, 127376, 35432, 94392, 268044, 70282, 49357, 39530,
    61642, 784, 107082, 235431, 27494, 279876, 104352, 94731, 1496, 28539, 147197, 80622, 80527,
    1308, 284659, 27758, 94906, 10851, 97321, 124924, 136345, 311575, 136361, 28208, 70716, 35123,
    280399, 36016, 260892, 208710, 40708, 68484, 80625, 37883, 97330, 270032, 29281, 80383, 43006,
    344226, 200950, 108386, 13188, 39771, 97622, 315607, 45230, 101571, 1164, 79967, 150619,
    64946, 285478, 38152, 292424, 270066, 29487, 325009, 124624, 178780, 71171, 187069, 28875,
    193688, 261155, 84362, 269674, 62293, 272668, 331066, 201222, 299486, 48983, 50139, 72106,
    54588, 271413, 16638, 116922, 189832, 73668, 252864, 282199, 67295, 38527, 284922, 5211,
    322700, 12201, 52803, 3702, 140315, 70803, 79634, 48920, 127014, 170699, 222728, 304378,
    81769, 247116, 180555, 42894, 258439, 228094, 13835, 68600, 270012, 113027, 243647, 151310,
    325039, 43083, 83055, 151539, 266764, 236636, 72166, 125746, 140637, 40147, 237113, 73279,
    327264, 180876, 143214, 15075, 110125, 228365, 284844, 180883, 165871, 112737, 72362, 181365,
    196609, 112764, 170311, 270157, 178977, 16621, 236648, 262050, 273100, 40257, 83502, 241276,
    137296, 137383, 147503, 113249, 108033, 249531, 315731, 212336, 49195, 73937, 153554, 302555,
    56511, 85522, 259630, 391287, 221545, 391440, 230428, 19009, 220199, 317127, 262867, 274304,
    267308, 296142, 391464, 202720, 381922, 391480, 6959, 102636, 391488, 263780, 180061, 21211,
    338684, 256859, 322114, 367000, 264218, 284239, 318891, 259134, 391505, 235860, 257891,
    265487, 238796, 258045, 377015, 324711, 207855, 61485, 379405, 66294, 391522, 266233, 325606,
    266278, 326421]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -4, -1) (1, 0, 1)
  c59 = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [93891, 34346, 34329, 63127, 64543, 27057, 267639, 34490, 45820, 260719, 208472, 109276, 236141,
    193322, 10505, 150527, 48898, 79657, 260737, 294033, 140018, 80361, 105395, 40209, 96808,
    65426, 160792, 125639, 96120, 195344, 53799, 142806, 36046, 124616, 28142, 40603, 68570,
    268500, 379416, 54253, 151425, 13706, 97506, 163869, 243775, 147617, 140673, 268621, 143231,
    249595, 97769, 16685, 286985, 129211, 222406, 159593, 391196, 20218, 329733, 328367, 354515,
    232587, 24686, 355213]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -8, -1) (1, 0, 1)
  c60 = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [26581, 195204, 66873, 43566, 34329, 64543, 27135, 69804, 26911, 34490, 160675, 208472, 104331,
    285984, 48898, 71075, 26808, 128621, 39385, 43683, 43809, 193322, 128730, 142778, 104505,
    80068, 389016, 266783, 137367, 1477, 96120, 140018, 266475, 115829, 53894, 299957, 70245,
    40603, 304159, 302504, 12805, 193562, 179439, 288281, 125809, 261593, 140673, 244309, 195903,
    14474, 316553, 16174, 62011, 3664, 47196, 139563, 391196, 18953, 249688, 256784, 232587,
    391540, 106723, 355213]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -8, -3) (1, 0, 1)
  c61 = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [26581, 195204, 66873, 43566, 27135, 69804, 208472, 293736, 63594, 78977, 236141, 267639, 63151,
    45721, 659, 71075, 27057, 235675, 43683, 63684, 53799, 43813, 317561, 80068, 294033, 158103,
    39536, 208193, 199790, 142778, 70245, 68570, 266783, 143231, 69836, 160792, 1423, 115829,
    53894, 40603, 116097, 30820, 236109, 123658, 331085, 261593, 105395, 244309, 65229, 14474,
    180690, 130980, 47196, 262457, 284960, 379844, 18953, 145184, 20218, 329733, 256784, 308004,
    157010, 353561, 92776, 260620, 355213]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -8, -3) (1, 0, 1)
  c62 = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [93891, 26581, 34346, 27135, 94320, 48887, 267639, 260668, 208472, 78977, 236141, 63588, 45721,
    180179, 27057, 193322, 180175, 66918, 158103, 48898, 43813, 70245, 143231, 193371, 160792,
    42725, 96120, 63686, 53799, 1458, 36046, 68570, 280977, 379416, 244221, 261593, 105395, 97769,
    101446, 262262, 159593, 47196, 379844, 20218, 355213]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -8, -1) (1, 0, 1)
  c63 = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [93891, 40, 63950, 9955, 69622, 68, 78775, 48452, 27038, 52619, 111545, 26852, 205395, 26995,
    63588, 282303, 100753, 49278, 44584, 193358, 53452, 260737, 107826, 124449, 69736, 260719,
    303, 34739, 112084, 193322, 338, 69819, 37583, 61672, 142076, 26816, 52699, 35173, 10634,
    10910, 107190, 39110, 236141, 49374, 123161, 284613, 298982, 115553, 189458, 43733, 27494,
    293464, 268044, 115711, 150527, 291316, 129469, 279876, 327126, 39174, 260931, 49357, 10851,
    109486, 109278, 52823, 79884, 139873, 287453, 45933, 249964, 895, 208784, 199659, 49672,
    48898, 124924, 281643, 260906, 28539, 38097, 35123, 150904, 95517, 80450, 35084, 49916, 68526,
    261019, 79634, 44767, 36046, 68388, 52811, 43911, 209417, 270032, 62098, 95271, 35880, 79702,
    80513, 28520, 101647, 150768, 70716, 266475, 284659, 28490, 36016, 163777, 28065, 12114,
    95120, 129997, 45389, 227842, 28596, 35980, 158905, 316099, 38152, 292424, 189994, 12665,
    286911, 254922, 286943, 138782, 127736, 346541, 200950, 327196, 81964, 151310, 95892, 43083,
    379858, 244221, 50120, 50139, 299490, 40136, 200386, 131601, 152224, 294498, 40147, 143839,
    189750, 96739, 123712, 241244, 327212, 149191, 40209, 16646, 218302, 102115, 115079, 73453,
    96808, 42922, 46450, 262050, 16685, 286985, 116922, 40862, 65078, 50785, 83502, 241276,
    109013, 164595, 311166, 40290, 40966, 55228, 131063, 108330, 36650, 375458, 3486, 152008,
    237170, 36718, 261753, 15789, 30700, 70638, 13421, 294279, 14718, 136951, 13520, 62126, 97375,
    228148, 236723, 62159, 112969, 142915, 130379, 327168, 45440, 180547, 42894, 12390, 81119,
    222783, 266916, 379416, 180814, 284805, 28786, 206351, 178817, 68583, 158452, 253965, 101746,
    300585, 71707, 294216, 288161, 61877, 239573, 217797, 315726, 273298, 284716, 16415, 38316,
    268332, 14101, 82265, 170200, 63235, 151477, 201212, 48983, 206566, 266754, 209179, 31009,
    71471, 81537, 292501, 271413, 250334, 131630, 130603, 111384, 190025, 320701, 327264, 180876,
    130702, 268621, 83114, 212270, 131783, 50715, 97769, 83212, 152324, 178977, 284852, 83365,
    83386, 109852, 84641, 229950, 241358, 147745, 389559, 364445, 188529, 29079, 50212, 131117,
    136879, 212395, 300553, 190435, 115167, 113416, 147564, 67326, 85836, 163264, 96076, 363956,
    98365, 233827, 62532, 347860, 226732, 249610, 147227, 199738, 272535, 54108, 62205, 124624,
    250060, 67092, 111416, 261343, 81325, 108925, 63350, 285510, 81371, 30931, 185906, 112708,
    322565, 208928, 162076, 82375, 315020, 38353, 261274, 303187, 17839, 180862, 278079, 273026,
    278099, 83187, 170311, 279345, 117662, 236658, 189832, 212525, 190128, 108423, 300502, 137287,
    177944, 351650, 286863, 85768, 189892, 3381, 267117, 41180, 30234, 387371, 152777, 166408,
    51180, 73937, 181624, 294380, 161031, 29211, 16188, 4976, 252964, 284922, 16232, 252990,
    181643, 85537, 153581, 194346, 152101, 208306, 117333, 112872, 247116, 13605, 322554, 12822,
    12844, 272450, 209118, 101781, 151139, 317590, 186912, 71359, 381629, 112452, 196065, 176048,
    81460, 50642, 73279, 312749, 16638, 268357, 170485, 3408, 152665, 270972, 299299, 227885,
    5166, 356718, 273720, 327385, 327398, 284931, 313213, 295160, 390706, 221545, 391562, 390750,
    32086, 190756, 391568, 362370, 362407, 288438, 390759, 196775, 334641, 133048, 137853, 391591,
    391607, 391623, 315774, 182009, 18571, 5703, 123997, 373591, 244526, 327509, 223745, 56694,
    223763, 235750, 18670, 5802, 373944, 374713, 145396, 201984, 391636, 391649, 65898, 369713]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [108533, 274390, 295767, 391667, 145613, 47272, 57140, 114099, 327596, 6638, 391681, 267366,
    305586, 295856, 383500, 6660, 327718, 133872, 274644, 283154, 260184, 197891, 32448, 391710,
    380212, 146153, 327744, 138179, 327781, 194674, 323379, 245111, 20410, 352498, 172139, 379905,
    62673, 306002, 327807, 167682, 283363, 318087, 230924, 20765, 162473, 391714, 391741, 291761,
    219231, 327859, 198412, 313608, 349197, 110653, 231038, 258735, 7114, 338461, 348086, 391754,
    164948, 388493, 371688, 327924, 88240, 385170, 191868, 191882, 323702, 327955, 391768, 287696,
    283511, 235569, 287113, 7614, 330494, 7643, 7682, 347005, 390013, 391780, 291844, 275324,
    365338, 183487, 313826, 332652, 106342, 328095, 328096, 21896, 235833, 328124, 207400, 75672,
    389630, 391803, 89382, 186964, 203279, 259669, 303089, 328293, 41844, 328309, 377677, 391810,
    75991, 275867, 8209, 51584, 328348, 391838, 328367, 354515, 173347, 383154, 285120, 178532,
    106477, 347284, 188917, 89868, 306913, 377976, 173546, 391842, 227436, 173604, 365320, 238024,
    391868, 328537, 306958, 184050, 377400, 391880, 90099, 41893, 319814, 309949, 301129, 297089,
    364835, 8510, 391899, 8559, 328611, 240123, 348290, 347998, 99523, 328634, 328640, 173869,
    389677, 391918, 240606, 238364, 8722, 386862, 90553, 391920, 279952, 246013, 324397, 307262,
    276328, 385153, 380882, 203678, 161125, 391947, 328794, 276432, 379831, 349613, 195122,
    328876, 391960, 264757, 358804, 99746, 24607, 160173, 324499, 246490, 249306, 329160, 391969,
    45057, 141467, 51864, 219644, 240197, 391998, 276882, 221860, 376956, 301701, 238598, 139728,
    302250, 307993, 315481, 77810, 329896, 169099, 326236, 42166, 317206, 345713, 265433, 289751,
    146473, 25214, 329264, 319919, 308100, 292776, 232824, 129320, 146522, 279735, 122174, 78302,
    227639, 226075, 292068, 289779, 157129, 363640, 392003, 48010, 239120, 141757, 185472, 333461,
    233153, 265855, 316988, 165736, 392026, 34092, 265910, 163328, 301557, 308542, 52344, 157418,
    138661, 325121, 226367, 168298, 61485, 34286, 329532, 136021, 337121, 106913, 234993, 227965,
    266155, 240363, 217425, 26401, 329557, 78597, 392033, 139281, 354957, 42502, 205324, 136188,
    26545, 329606]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [69604, 53384, 38781, 34346, 100633, 108707, 63129, 114834, 48213, 26692, 279562, 100780,
    107789, 150299, 128496, 94454, 10159, 27015, 94320, 266352, 124492, 199420, 310124, 293756,
    301584, 157808, 193335, 38820, 45739, 355, 69875, 38808, 27790, 11888, 39325, 45911, 104248,
    158052, 63186, 79297, 287209, 27400, 267639, 177859, 45984, 101246, 42690, 228031, 784, 48264,
    280755, 279294, 147197, 44627, 11846, 287317, 70019, 279276, 282344, 299954, 66357, 210743,
    158008, 193371, 10659, 260814, 187495, 294030, 150987, 142806, 294000, 267658, 49882, 158219,
    109998, 169226, 80009, 284834, 240976, 1119, 128730, 163835, 1627, 80361, 63280, 54079,
    111853, 268469, 112302, 124517, 72797, 62142, 177329, 250287, 143152, 303246, 31179, 153129,
    143230, 102027, 150089, 304733, 143269, 104425, 44606, 49568, 112513, 112283, 136446, 290984,
    129971, 70879, 1520, 39543, 199770, 48618, 380100, 193926, 223128, 3802, 29453, 149149, 38223,
    127510, 300393, 151427, 206411, 125798, 71676, 71759, 180024, 55670, 169951, 13302, 280475,
    247185, 131702, 389138, 273052, 126115, 31230, 189778, 50729, 110144, 198712, 218030, 4275,
    294984, 4974, 161631, 53198, 363971, 294415, 3643, 30622, 55574, 299071, 125639, 279583,
    112321, 10951, 160800, 130086, 272674, 2323, 149049, 330336, 268500, 127026, 188303, 80662,
    130358, 80704, 241214, 55597, 185813, 200122, 81249, 13706, 2707, 167063, 13913, 316683,
    169672, 248210, 177046, 48290, 82175, 199252, 101396, 272790, 180830, 360442, 128843, 221394,
    73032, 61911, 72068, 108965, 53011, 36342, 36364, 130028, 209197, 137038, 304081, 312902,
    212463, 15006, 168587, 168592, 83170, 112739, 107404, 105425, 262047, 125901, 84625, 65426,
    189810, 44274, 73458, 128931, 262076, 236838, 127482, 50884, 56370, 55499, 273625, 38527,
    302679, 85871, 67613, 281096, 116590, 206168, 51258, 55558, 330393, 112853, 74171, 262423,
    287039, 389194, 126461, 392060, 391198, 230175, 86267, 198817, 331353, 118506, 365764, 221751,
    392068, 358161, 251537, 224263, 389244, 325967, 187225, 392092, 389250, 312476, 234316,
    256643, 351216, 256674, 7099, 159758, 341778, 389735, 129277, 389072, 254794, 392101, 259912,
    374990, 260342, 225088, 324130, 330575, 332838, 363274, 360858, 370924, 242605, 366171,
    309954, 285840, 330230, 245929, 59587, 386833, 225721, 389313, 330652, 156770, 383456, 234647,
    188012, 392127, 185129, 77803, 382625, 391138, 235985, 205214, 284550, 233482, 389090, 227771,
    377284, 43529]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [26617, 298900, 66873, 102999, 315669, 26636, 34505, 105, 10003, 161247, 157752, 42513, 109187,
    38869, 150442, 285627, 104052, 26648, 69673, 248849, 94849, 300184, 157945, 287347, 211463,
    1141, 167121, 262350, 101558, 125760, 108868, 101012, 49713, 226554, 287375, 266676, 188265,
    288062, 348624, 52964, 288109, 343405, 35610, 14401, 239693, 312972, 268671, 273101, 105232,
    335681, 392134, 183035, 183073, 275942]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [298900, 66873, 315669, 42513, 34379, 105, 69371, 123092, 127259, 27226, 43570, 94375, 63162,
    48502, 380, 285701, 243484, 220329, 229891, 69673, 38839, 279247, 64448, 103225, 140018,
    111889, 243815, 262350, 312972, 97733, 137182, 157899, 37883, 101558, 28670, 101012, 44805,
    272546, 205909, 112416, 187069, 284703, 13834, 56276, 331644, 343405, 64188, 158659, 73097,
    247182, 190350, 143904, 190367, 50700, 236648, 244072, 110336, 105232, 335681, 392158, 183035,
    390238, 275942, 367843, 343253, 254231, 307971]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [111268, 26636, 34379, 63111, 10003, 26741, 63162, 103087, 123088, 37558, 129690, 380, 107,
    127259, 82, 266345, 34707, 157945, 48502, 220329, 289944, 52579, 108735, 112098, 222456,
    43570, 136312, 254351, 285478, 279247, 293736, 101558, 79821, 272550, 205909, 222728, 179319,
    187069, 72334, 229889, 239693, 196193, 218166, 37883, 28670, 96120, 205839, 49713, 266676,
    72803, 284703, 56276, 71734, 272668, 29868, 84509, 325787, 221383, 143904, 50700, 236648,
    16689, 97881, 4161, 282622, 84261, 365563, 369590, 305892, 349123, 283383, 392134, 87937,
    323609, 349240, 75211, 183087, 100141, 298798]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [111268, 102999, 26636, 10003, 26741, 103087, 42513, 63111, 34707, 129690, 266345, 105, 48502,
    157945, 70214, 243484, 26775, 52579, 205588, 112098, 211463, 289944, 161795, 108735, 123092,
    222456, 303062, 43570, 293736, 287347, 42778, 10571, 150442, 123529, 49713, 199548, 198447,
    348624, 179319, 112660, 239693, 143904, 196193, 218166, 42721, 42640, 1599, 70803, 158093,
    226554, 266676, 188265, 127014, 272550, 288062, 243140, 293226, 72803, 193672, 1994, 250244,
    68601, 56276, 71734, 272668, 147471, 36468, 325787, 43149, 221383, 127870, 229889, 84601,
    16689, 97868, 255419, 63654, 282622, 153587, 218682, 349123, 75211, 183073, 281978, 147090]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [69604, 111268, 66873, 34386, 38764, 38781, 34346, 63129, 34379, 53437, 26692, 48213, 38839,
    43570, 266352, 150299, 100697, 310124, 37558, 279560, 128496, 162, 94247, 123088, 123070,
    127259, 82, 94392, 69875, 380, 311012, 64448, 27790, 112098, 94731, 287209, 42581, 193371,
    27400, 220329, 79297, 101246, 128577, 301584, 280755, 39017, 35292, 147197, 66357, 107810,
    11846, 70019, 125639, 70803, 136442, 35844, 28208, 101558, 140018, 35924, 80625, 37883, 96120,
    1627, 101571, 80361, 63280, 95261, 124523, 142806, 11103, 13188, 84509, 82593, 110144, 40257,
    116941, 377864, 158219, 1119, 28670, 150844, 150861, 1520, 268469, 205909, 149149, 54253,
    179319, 187069, 269674, 351043, 62293, 169746, 389016, 331066, 13302, 137038, 105388, 15019,
    237113, 284844, 45517, 143904, 126115, 83170, 304733, 143269, 262047, 388301, 44278, 212015,
    218030, 50890, 102174, 212140, 108108, 74142, 54057, 95331, 111853, 48920, 1312, 28142, 64946,
    243314, 369120, 272703, 270778, 81769, 96241, 136650, 312946, 151427, 13706, 272615, 308948,
    331656, 271557, 235484, 147617, 299241, 36364, 130028, 109746, 206601, 143152, 140637, 153129,
    244034, 164533, 189778, 357796, 196550, 236648, 16722, 237130, 170337, 73668, 140792, 123444,
    41267, 4974, 188562, 281096, 72711, 195440, 112853, 248244, 84261, 74171, 244420, 369590,
    331103, 311259, 341281, 190965, 253788, 20218, 138129, 234240, 392161, 6792, 146269, 331476,
    202720, 296209, 389244, 323500, 286298, 392185, 87937, 176248, 309762, 323557, 369833, 24611,
    389313, 91733, 389328, 138931, 324586, 331269, 235860, 216629, 52052, 232783, 388784, 260556,
    53369, 122930, 325599, 359666]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [298900, 114834, 27015, 38808, 63162, 100780, 310, 27226, 107789, 34490, 94320, 124492, 70214,
    303690, 63186, 267639, 48264, 108707, 199420, 45911, 10659, 69371, 293756, 169226, 279294,
    79467, 115602, 128621, 72797, 79657, 48618, 285701, 784, 299954, 102027, 150089, 268233,
    128730, 44090, 39654, 193926, 209197, 29864, 273333, 73420, 94454, 104425, 267658, 294030,
    112283, 129971, 108368, 10951, 124616, 2323, 325690, 208212, 314956, 112416, 80704, 222728,
    300393, 71676, 72068, 108965, 80847, 12525, 212184, 303246, 280475, 50628, 31179, 127087,
    312972, 97733, 315082, 249764, 84625, 65426, 362153, 222408, 294984, 38527, 331747, 6706,
    332281, 234316, 119328, 254231, 24866, 24996, 277058, 255392, 368176, 308754, 205214, 233482]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [298900, 34329, 114834, 27015, 63162, 107004, 100780, 310, 115361, 26808, 34490, 303690, 63186,
    10659, 198486, 94375, 293756, 128621, 199547, 120, 46038, 128730, 357142, 26747, 79467,
    115602, 129888, 12018, 95556, 357212, 187738, 69371, 280331, 140315, 44090, 79657, 49974,
    279294, 325690, 314956, 178780, 322597, 170802, 94454, 150326, 104425, 267658, 49882, 240976,
    112283, 193495, 43683, 43931, 28718, 124616, 37904, 35264, 242840, 272674, 222728, 211564,
    72166, 244298, 140297, 212184, 317828, 282575, 115056, 277986, 212480, 315082, 249764, 65427,
    140777, 82666, 85522, 350900, 124813, 392194, 331757, 190820, 221751, 354795, 332281, 392209,
    312476, 234316, 98992, 119328, 391085]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [53384, 298900, 34329, 193335, 310, 107004, 208502, 26808, 107781, 34490, 303690, 150350, 10155,
    198486, 267639, 187732, 66918, 26741, 35225, 784, 222574, 107082, 104505, 35818, 294033, 1308,
    79657, 150326, 80622, 140315, 49974, 44782, 260978, 325690, 244302, 322597, 102027, 218166,
    68484, 160792, 268214, 29281, 80383, 11044, 129888, 12018, 48618, 208183, 124616, 260892,
    80704, 222728, 322489, 242026, 178780, 71557, 300393, 243775, 272668, 39771, 80847, 211564,
    44860, 72166, 248271, 109787, 127087, 72320, 228365, 212480, 268660, 153223, 84625, 65426,
    38527, 73983, 363939, 85522, 159593, 166065, 391287, 391196, 331757, 296142, 354795, 248400,
    312476, 119091, 24686, 128374, 350724, 298798, 61440, 377284, 334237]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [53384, 114834, 27015, 100633, 100780, 107789, 38808, 303690, 45911, 355, 94320, 266345, 10659,
    63186, 94454, 35818, 48264, 293736, 10159, 199420, 267639, 66918, 293756, 79821, 222574,
    279294, 26741, 150326, 169226, 102027, 150089, 254351, 294033, 48618, 44782, 784, 13453,
    193926, 208212, 222728, 81516, 325787, 196193, 567, 42690, 104425, 160792, 268233, 240976,
    112283, 1423, 163835, 266676, 169817, 272600, 178780, 127510, 300393, 291635, 222637, 272668,
    209197, 248271, 273333, 72320, 143230, 97733, 249595, 112737, 31230, 125901, 84625, 65426,
    97881, 82666, 294984, 38527, 302679, 218166, 365563, 391198, 392194, 331757, 221751, 357384,
    62668, 296142, 38625, 285103, 224447, 228514, 312476, 234316, 341778, 129277, 100141, 298798,
    233482, 377284]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [69606, 111268, 53384, 34386, 38781, 38764, 34346, 285425, 34379, 48213, 43570, 26692, 107789,
    162, 94247, 180175, 27057, 26741, 94392, 10159, 37558, 279560, 53437, 293736, 193335, 266352,
    66918, 48887, 103045, 380, 82, 94033, 127376, 266345, 150326, 63190, 127259, 193371, 136312,
    280755, 222574, 101246, 168391, 376006, 260668, 567, 66357, 147197, 220329, 198447, 187732,
    94906, 123088, 94320, 35818, 284655, 107082, 112098, 28208, 784, 267639, 260978, 79821,
    259152, 294033, 68484, 54057, 35844, 2281, 80625, 1423, 158039, 70803, 80383, 44782, 285478,
    15075, 143231, 218166, 268214, 158010, 35924, 254351, 44673, 80622, 125639, 1308, 96120,
    111853, 268469, 199770, 48618, 260892, 68570, 205909, 170699, 222728, 178780, 261315, 71171,
    71548, 54253, 30839, 300393, 179317, 187069, 222637, 271557, 81516, 72166, 248271, 113112,
    109787, 237113, 162140, 160975, 84509, 72320, 228365, 284844, 102027, 143269, 236648, 223372,
    212015, 129210, 196193, 72711, 108108, 166065, 12184, 160792, 97321, 35225, 101571, 11044,
    48920, 108368, 79967, 208183, 11103, 64946, 105322, 288062, 81724, 304378, 136650, 127510,
    71557, 292297, 71188, 54842, 72892, 200997, 13835, 269674, 13188, 62293, 235476, 104943,
    272668, 378078, 39771, 236636, 206601, 105388, 287901, 40171, 357167, 280813, 153129, 261938,
    105395, 325787, 180883, 143904, 249595, 112737, 164533, 212480, 101446, 357796, 304456,
    131882, 125901, 84625, 65426, 97868, 97881, 55800, 198712, 170337, 222408, 278173, 292329,
    82666, 158836, 97141, 46684, 38527, 129519, 4974, 113512, 363939, 96086, 3628, 261889, 85522,
    159593, 112853, 84261, 74211, 167645, 365563, 85999, 369590, 282778, 331757, 371972, 379844,
    282810, 351124, 352135, 190929, 111709, 223694, 126499, 86458, 5763, 149540, 20218, 305892,
    329733, 62668, 296142, 263495, 167656, 283289, 119040, 323500, 285103, 41620, 219152, 224447,
    354010, 228514, 248400, 6959, 312476, 119091, 323557, 129277, 245319, 367000, 264218, 120041,
    297860, 128374, 100141, 324604, 176924, 284480, 298798, 234936, 26271, 260556, 355213, 377284,
    266278, 326421]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [63129, 27790, 64448, 45739, 128496, 38808, 310124, 303690, 94454, 287209, 169444, 27015, 70019,
    222246, 42581, 301584, 27400, 222456, 150299, 79297, 94959, 150089, 26636, 355, 136446, 80361,
    109998, 158071, 151427, 294984, 42725, 39511, 129971, 269888, 101558, 150844, 163835, 1458,
    1312, 127399, 266484, 11846, 266676, 268500, 149149, 72803, 163869, 143066, 351043, 389016,
    13302, 73131, 137038, 229889, 83170, 244034, 190394, 4161, 41267, 40495, 97191, 74171, 273804,
    149443, 391198, 146269, 248349, 367573, 176248, 234316, 256674, 341778, 392238, 76068, 389313,
    122930]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [298906, 311012, 63129, 310, 64448, 208502, 94319, 303690, 169444, 150350, 310124, 42581,
    301584, 38839, 107098, 49341, 97330, 279295, 34490, 107004, 27400, 208710, 39530, 136442,
    140315, 80361, 28142, 81782, 13302, 83170, 39511, 150844, 29281, 109998, 1312, 79537, 266484,
    268500, 325009, 242026, 151427, 166802, 163869, 351043, 226581, 243775, 96520, 211564, 73131,
    189778, 268660, 131846, 41267, 153554, 97191, 391196, 367573, 389244, 176248, 390239, 300202,
    389313, 318891, 350724, 146359, 61425, 239426, 122930]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [9980, 298906, 260646, 124416, 64448, 303690, 45739, 45820, 199419, 169444, 94319, 150350,
    279295, 70245, 26753, 252726, 97330, 78939, 107004, 49341, 208710, 26636, 45721, 1093, 163827,
    81782, 112986, 39602, 13302, 294984, 42725, 39511, 1496, 39530, 101558, 140315, 29281, 1458,
    79537, 127395, 376059, 325009, 242026, 68600, 166802, 351043, 129475, 226581, 54588, 73131,
    168587, 170260, 248016, 62509, 117271, 153554, 223080, 97191, 186747, 194744, 265194, 350724,
    146359, 356525, 78545]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [260646, 63129, 63111, 124416, 34707, 45739, 128496, 27015, 287209, 222246, 252726, 285647,
    150299, 70019, 169444, 150350, 34766, 49341, 169509, 107004, 301584, 268006, 222456, 269888,
    80361, 64940, 199548, 293226, 81782, 68600, 13302, 294984, 26636, 26753, 359, 42725, 39511,
    260954, 39530, 136446, 290984, 129971, 163835, 29281, 1458, 127399, 266484, 266676, 282385,
    272713, 325009, 72803, 228094, 223192, 71734, 101337, 39602, 129475, 226581, 73131, 168587,
    217989, 50700, 244034, 62509, 41267, 117271, 153554, 223080, 186747, 320413, 171360, 382748,
    381878, 194744, 367573, 167759, 176248, 341778, 76068, 383266, 356525, 377259, 357128]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [111268, 53384, 102999, 34346, 63129, 10003, 26636, 43570, 48213, 27057, 34436, 78860, 10159,
    34707, 285425, 34448, 52579, 161230, 26741, 293736, 63111, 45739, 107789, 82, 180175, 260668,
    26753, 48502, 103087, 38808, 380, 157945, 150299, 34766, 94454, 193335, 279562, 301584,
    128496, 52629, 129690, 359, 27015, 108285, 127376, 147215, 48200, 111326, 37953, 101246,
    63190, 123092, 94320, 222574, 279294, 147197, 53437, 287209, 193371, 94959, 266345, 109256,
    100961, 35818, 168391, 198447, 222246, 158071, 66357, 222456, 136312, 784, 259152, 107076,
    161438, 112098, 70019, 266541, 199548, 272368, 158161, 80625, 80361, 53913, 79821, 104547,
    108295, 66381, 136446, 109998, 268469, 205839, 150987, 64940, 158008, 290984, 1627, 147434,
    205739, 71676, 35386, 218430, 218166, 268214, 268233, 195835, 39511, 70916, 254351, 294033,
    290029, 150861, 39543, 49713, 1458, 127399, 266484, 266598, 380100, 81669, 268500, 288062,
    282385, 242017, 136650, 211640, 38223, 127510, 286201, 300393, 223192, 56276, 101337, 351895,
    108965, 46416, 73131, 72166, 269686, 52762, 273347, 325787, 143230, 229889, 150089, 196193,
    279923, 284896, 268703, 30222, 83739, 132247, 143541, 4881, 14584, 294984, 41267, 363939,
    117909, 170577, 304657, 282622, 55558, 31925, 160792, 44598, 35858, 39126, 48599, 1599,
    125639, 1093, 1423, 70803, 163835, 1164, 199770, 11432, 10951, 48618, 64946, 266676, 272550,
    3802, 293226, 95708, 30797, 81724, 170699, 222728, 96241, 130440, 29495, 325769, 29518, 72803,
    54253, 30839, 13706, 71621, 291635, 177329, 284703, 13835, 71734, 71759, 13188, 73032, 62293,
    299462, 104943, 272668, 163366, 294091, 36342, 66540, 13302, 261302, 137038, 312902, 180649,
    54976, 81613, 15006, 357167, 237113, 84509, 170260, 378833, 239693, 126115, 212313, 196550,
    236648, 190394, 105425, 262047, 16689, 125901, 84625, 97868, 3150, 262076, 4161, 362153,
    278173, 46515, 311192, 271611, 140478, 131085, 55945, 144170, 200569, 170502, 67559, 261434,
    31606, 18054, 69080, 333764, 50275, 5611, 97141, 38527, 40495, 105214, 54731, 281100, 3643,
    97191, 383025, 30622, 112853, 74142, 74171, 167645, 320759, 86458, 149540, 365757, 309474,
    202031, 315289, 213593, 57189, 138003, 382748, 194729, 167656, 248349, 20613, 349123, 283383,
    368455, 228514, 312476, 234316, 323557, 256674, 75211, 341778, 129277, 183087, 382045, 283532,
    58707, 367000, 225088, 76068, 252245, 383456, 281978, 100141, 77728, 240551, 287191, 383413,
    269523, 162948, 157368, 284480, 135984, 298798, 355213, 377284, 266278]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [69606, 107, 199420, 26692, 100633, 114834, 48264, 293756, 340024, 42513, 268008, 271397,
    107766, 69921, 211463, 310124, 205588, 27790, 287347, 42778, 280755, 27940, 108735, 10659,
    10571, 158219, 169226, 179319, 151427, 206363, 112660, 250287, 255419, 287317, 104425, 294000,
    199241, 42640, 128730, 158093, 44081, 124517, 80009, 193926, 149149, 348624, 193672, 206411,
    137018, 36468, 43149, 221383, 85452, 68806, 218682, 301678, 145055, 381878, 233482, 52516]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [69606, 34386, 199420, 94247, 100633, 38781, 114834, 26692, 293756, 340024, 48264, 37558,
    266352, 107766, 271397, 34379, 310124, 280755, 108735, 27790, 567, 10659, 287317, 158219,
    269888, 169226, 178780, 151427, 187069, 271557, 84261, 150326, 104425, 128730, 96120, 196139,
    142806, 205909, 149149, 71557, 72892, 124717, 83170, 97881, 4974, 221751, 305892, 146269,
    224351, 383132, 214331, 245319, 330314, 233482]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [69606, 34386, 94247, 100633, 124416, 38764, 26692, 340024, 37558, 108735, 69921, 169444,
    280755, 27940, 34379, 567, 108358, 269888, 178780, 187069, 271557, 15075, 62509, 84261,
    150326, 150350, 35840, 260954, 96120, 101571, 80383, 79650, 205909, 71557, 72892, 200997,
    39771, 31102, 273373, 124717, 97881, 4974, 68806, 74211, 223694, 145055, 305892, 146269,
    381878, 287568, 296195, 224351, 383132, 214331, 245319, 176924, 377259, 52516]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [100633, 124416, 310124, 107766, 248206, 340024, 10650, 42659, 210926, 78840, 205588, 268008,
    271397, 108735, 69921, 211463, 169446, 378795, 26958, 287347, 42770, 35840, 269888, 27940,
    158093, 112660, 567, 287317, 150350, 35834, 108762, 240976, 260954, 128730, 95261, 169226,
    226554, 176007, 104377, 178780, 206363, 71492, 15075, 255419, 62509, 208472, 150326, 108358,
    129529, 28208, 196139, 44081, 12025, 136611, 79650, 208816, 44782, 270053, 348624, 185813,
    176030, 72027, 261400, 97622, 31102, 273373, 193721, 43149, 40363, 273490, 147518, 83752,
    17259, 31631, 68806, 218682, 223694, 145055, 335918, 351710, 305892, 381878, 287568, 296195,
    214331, 245319, 374971, 265859, 265891, 233482, 52516, 227796]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (1,0,3) (0,-1,0) (1,0,1) R02.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (1,0,3) (0,-1,0) (1,0,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo8.R02.NegY

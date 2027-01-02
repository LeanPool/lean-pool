/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R08Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R08.PosX
/-- Packed bitset 0 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask0 : Nat := sunMask% [
  "fdccef62040f59955f00260f59f71f00240fcddcdf2226af0f840ff464ff00041f8c8cff888c9f00060f60",
  "0f2ff13f1fffffff02f60f32a62f04240f04544ffd9f9f5d446fc554cfddccff10140f58044f10060f1955",
  "1f98ac8f557f5f7777ff1f840f74444f10545f988c8f19042f32263f700f0f118f1fffffff1f440f10044f",
  "142f0ffffffffefeaf18f42fffffffadccbf27263f56045f440e1f1d55ff44645f4c545f6666ff0f841f74",
  "445f24041f444c5f0d041f04161fcc8fbf9d8f9fffffff06441fffffff2ff61f241c5fecec9f1d0f3f454f",
  "5fffffff00860f409e4f888e8ffdd77f80a68f45d65f2fa6af11860f7ec64fffffff3fa63ff9f60f898f9f",
  "408f0f33ef2fffffff02cfff1f860f04a60f26b66fffffff08866f45c64fbd9dbf244f0fffffff24060f3d",
  "751f35355ffcd67f2626af25840ff557df24041f660c0f6c640fadac9f64cf4fbd8f8fffffff6f440fb404",
  "1f2425ff64545feccc8f3c242f65444ff99faff0864ff08f4ff0870fffd79ff8af9ff4f65ffbffbfff86ff",
  "f5d75ffffffff1f73ffaae2ff08e0ffffffff1af0ffffffff2d61ff0c60ff4a60ff4974ffc8e8ff8862ff7",
  "e66fffffff36262ff6266f32262f3ff73f32266f76f67f3636af33a66f76666f3226ff33373f3a266ff226",
  "2f722f2ff32fffffffff72662f32262f36272f36367ffeaeef3b3f3ff76e6fafaeaf2f262f6fff6fafaeaf",
  "3ff73f2f262f6f7f7f3f26af2fa62fffeeef2fff3f2f262f6f262f3f373f6f2fafffff2g13/3f373f2f2e2",
  "f6f7e6fefaeff2f262f6f666f9bacaf1b340ffaacdff3371f1b771f92264f56745f3626af1ff40ffeeccf1",
  "23c1f3266ff1a242ff2340f5f6f0f132f0fffffff16644f122c8f162f0f1735dffeeccf5f757f77667fddc",
  "cffcccccf664c4f444eff5d5d5f44ec4f555d5f666eef55cc6f7c4c6f4f4c5ff44c4f4c4f4f444c4f444f4",
  "f55cf4fffffff4f6c4f546c6fcceccf445c4ffccccf4c6c6f554c4f8decaf91551fc8444f91571fb9fd3f8",
  "0740fcc545fe266afc5d45fffffff80463fc0440faa662ff4444fc04f0g13/864c0f944f0f9c642f84564f",
  "eeeeaf88442fc7454fedfcef0416ff48144f00170f19751f02340fffffff22ffaf23f67f74544f22f63f0f",
  "1c0ff81c0f33373f401f0f511f0g13/18140fffffff8e9ecfecfc8f081c6g13/20f40f4ff45f22f6ff19f5",
  "1f60fc0fcffcff22f6af01f4cfffffff00f41ff1f51f8ff44f20f40f61ff2f9fff0fffffff02f50f10ff2f",
  "0ff40f04f44fecfccf1bf53f45f4ffefffef445fff44ffff767f6fffdf5f447f4fffffff66ffef45ff5fff",
  "ffff667f7f4e5f4f4c5f4f4f5f4f465f4ff55f4fffffffff5f4f547f4f447f4f445f6fffffff5c5f6f455f",
  "4ffd8eaf100f8f5016ffbabeafd9df9f10266f5456ff3266af55c64ff4464ff2263f10060f98af8f10060f",
  "50cf0f110f4fffffff9f460f10161f14264f1c164ffececf180e7f5547ff898caf00040f62266f00061fff",
  "ffff44644f54545f2226af01840ff4446f00063f01040f48040f55555f400f4f110f0fffffff12440f140f",
  "0ff4340f0634ffffaeaf28042f55f55f898fff0486ff400eff100fff3957ff01a6ff6676ffffffff0f86ff",
  "7446ff0086ff4006ff2a26ff0006ff481fff510fffffffff0646ff5446ff0426ff041efffcaeff08f6ff4f",
  "46fff98faff89e8fffffff888e8fffffffaaaeafcfdedfaaaeff8dfe8ffcdecf888edg13/888f8fc88f8f9",
  "98f8fffffff8ace8fbabebf8caeaffc9ecfec8f8fc88eafedcecf8d8cafffffff44944f15971f3fffff0ca",
  "40f44f45f66e6ef25a40ffcd5ff0f841f04940ffc840f15951f448f4f558f0fffffff8ececf15c4ff24f40",
  "fffffffeccccf1cff2f45c45fafaeffffaeaffffeefefeeefbfffbfafaeafffffffefaeffafaeafffeeefa",
  "faeffaffeafafaeafafaeafefafafbfafbfffffffaffeafffffffefeeefafbfefefaeag13/898dff0204ff",
  "cf044f08060fffffff402c0f64555f777fff09840f744f6ff0047fc0040fffffff0f040f400f0f554f5fff",
  "fffff254ffb0048f04240f44144fecae8f2c0f2f4f44ffffffff14041ff89cdf10061ff9551f10a41f7454",
  "5f3226ff11841ffffffff0f41f10041f38049f14061fd10f1f138f1fffffff12441f1044ff56645f3636ff",
  "fc8d9f380f3f55445fffffff22262f6a266f22262f3f773f22262fffffff222fef67f66fffffff22267f22",
  "263f2a26af2f262f622f6f7f2f2fffffffa666ff36262f26263f363feffeeeaf2a262f77f66g145/abbeaf",
  "22762f62366f22362g13/66f67f2236af2bfe2f7f766f233e3ffbbfbf6af6af2ab72f623f2ffbbfaffffff",
  "fb3773fb2362f26b6ff2e366feebeaf3b373fffffff9dfeaf10262f52176f90062f19577f1036ffffffff3",
  "3b7ff19866ffdfeef10063f10062f1a06af18062f704f2f11ff2fffffff125f6f10162f1426ff14966ffc8",
  "eaf988eaf55466fabeeff22263f62fe7fffffff3b773ff2663fe67f7f6666ff33b73ff6677g13/6e667f22",
  "263fe22f3f3fff3fffffff22667f32263f26f63f26367fefaebfaf263f77767f89ccaff0442f55557f0046",
  "2f19557f04f42fccdcff2266af11df2f74546f22663f00f62f08fc3f00442f484f2f114fafffffff024f2f",
  "31442f44656f55557ffcccaff8462f4746ef8facaf55555f41444f81f60f19551f05ac0f55d55f6766ef45",
  "c44f75644f01041f01040f09040f33040f511f1f998f8ffffffff3551f73a72f07260f673f6fed8e8f0904",
  "3f4544fffbceaff3262ffffffff00f4ff9551ff0248ff4f45ff236aff3850ff4444ff88c9ff0f40ff9060f",
  "f8040fff8f8ffbffaffffffff3f51ffffffff5775ffc144ffffdcff8043ff7777f"]

/-- Packed bitset 1 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask1 : Nat := sunMask% [
  "cdccef00040f51155f00060f19f51f00240fccdcdf2226af0f840f7444ff00041f888cff888c8f00040f40",
  "0f0ff11f1fffffff02f40f32262f04240f04144ffd9d9f4c446f45444fddccef10040f50044f10060f1955",
  "1f98ac8f545f5f7777ff1f840f74444f10041f988c8f18040f32262f500f0f110f0fffffff1f440f10040f",
  "142f0ffffffffefeaf18f42fffffff8d8cbf26263f44045f04061f1d55ff44645f44545f6666ff05841f74",
  "445f04041f44445f0c041f04041fcc8f9f9d8f9fffffff06441fffffff0ff41f04145fec8c9f0c0f3f454f",
  "5fffffff00860f40864f888e8f5dd75f00a60f44d65f2fa6af01860f74c64fffffff2fa62ff8f60f888e8f",
  "408f0f33af2fffffff02cfff1f860f04a60f26b66fffffff08862f45c64fbd9dbf240f0fffffff24060f3d",
  "551f35351f64545f2626af25840f75555f24041f24040f2c040fac8c8f644f4fbd8f8fffffff26440f3404",
  "0f2424ff64544fec8c8f2c042f65444ff98eaff0860ff08f4ff0860ff9d71ff8ae8ff4d65ffbbfbfff86ff",
  "f5d75ffffffff1f71ffaa62ff0860ffffffff18f0ffffffff2c60ff0860ff4a60ff4964ffc8e8ff8862ff7",
  "e66fffffff32262f72266f32262f3b773f32262f76767f3226af33a62f76666f3226ff33373f3a262f3226",
  "2f722f2f332fffffffff32662f32262f36262f36366ffeaeaf3b373f77666fafaeaf2f262f6fff6fafaeaf",
  "3f773f2f262f6f7f7f2f26af2fa62fffeeef2fff3f2f262f2f262f3f373f6f2f2f3fff2g13/3f373f2f262",
  "f6f766fefaeff2f262f6f666f9bacaf12240fdaaccff3371f1b751f12240f56745f3226af13f40ffeeccf1",
  "2241f3226ff1a240ff2240f5f2f0f132f0fffffff12640f12240f162f0f17355ffeeccf5f757f77666fcdc",
  "cefcccccf444c4f444eff5d5d5f446c4f555d5f666eef45cc4f744c4f4f4c5ff44c4f4c4f4f444c4f444f4",
  "f554f4fffffff464c4f544c4fcceccf445c4feccccf4c4c6f454c4f89ccaf91551fc0444f91571f99f51f8",
  "0640fc4545fa266afc5c44fffffff80441f80440faa662fc4444fc04f0g13/82440f904f0f84640f84544f",
  "eeeeaf88442fc5444fcddcef0014ff40144f00160f19551f00340fffffff22ffaf23b62f74544f22f63f0f",
  "140ff8140f33373f401f0f111f0g13/10140fffffff8c9ccfecfc8f08142g13/00f40f4ff44f22f6ff19f5",
  "1f00f40fccfcdf22f6af01f40fffffff00f41ff1f51f0ff40f00f40f40ff0f1fff0fffffff02f40f10ff0f",
  "0ff40f04f44fecfc8f19f53f45f4ffefffef445fff44ffff667f6f5d5f5f447f4fffffff667fef45df4fff",
  "ffff667f7f445f4f4c5f4f4f5f4f445f4f555f4ffffffff65f4f545f4f447f4f445f4fffffff4c5f6f455f",
  "4f998eaf100f0f5006ffbaaeaf99df9f10260f5456ff3226af55c64f74464f32263f10060f988e8f10060f",
  "500f0f110f0fffffff1f460f10060f14260f14164ffccecf18062f5546ff898caf00040f62266f00060fff",
  "ffff44644f44545f2226af01840f74444f00041f00040f08040f55555f400f0f110f0fffffff02440f100f",
  "0ff4240f0414ffeeaeaf08042f55f55f898eff0006ff4006ff000fff1957ff0026ff6676ffffffff0f86ff",
  "7446ff0006ff0006ff2a26ff0006ff400fff110fffffffff0246ff5446ff0426ff0416ffec8eff08f6ff4f",
  "46fff98eaff88e8fffffff888e8fffffffaaaeafccdedfaaaeff89fe8ffccecf888e9g13/888e8fc88f8f9",
  "98f8fffffff8ace8fbaaeaf8cae8ffc9ecfec8e8f888eafcdcecf8d8cafffffff44844f15971f3ff7ff04a",
  "40f44d45f66e6ef05840f74c4ff0f841f04840ffc840f15951f448f0f158f0fffffff8ecc8f1484ff04f40",
  "fffffffeccccf0cff2f45c44fafaeffafaeafeffeefefeeefbfffbfafaeafeffeffafaeffafaeafffeeefa",
  "faebfaffeafafaeafafaeafefafafbfafafffffffafeeafffffffefeeefafbeefefaeag13/898cff0004ff",
  "4f044f00060fffffff00240f44545f7777ff01840f744f4ff0041f00040fffffff0f040f400f0f554f4fff",
  "fffff244ff10040f04240f04144fec8c8f080f2f4f44ffffffff10041fd88cdf10061ff9551f10241f5454",
  "5f3226bf11841ffffffff0f41f10041f18041f10041f500f1f110f1fffffff12441f1004ff54645f36367f",
  "fc8c9f180f3f55445fffffff22262f62266f22262f3b773f22262fffffff222faf67e66fffffff22263f22",
  "262f2a262f2f262f622f2f332f2fffffff2266ff32262f26262f263f6feeaeaf2a262f67f66g145/abbeaf",
  "22362f62366f22362g13/66767f2236af23b62f76766f22363fbbbfbf2af62f22362f623f2fbbbfaffffff",
  "f33773f32362f2636ff26366feebeaf3b373fffffff99feaf10062f50066f10062f19573f1026ffffffff3",
  "337bf11862ffcfeef10063f10062f18062f10062f500f2f11ff2fffffff124f2f10062f1426ff14166ffc8",
  "eaf988eaf55466fabaebf22263f62f67fffffff3b773ff2263f667f7f6666ff33b73f76667g13/6e667f22",
  "263f622f3f33ff3fffffff22663f32263f26f63f26367feeaebf2a263f67667f89ccaff0442f51557f0046",
  "2f19553f00f42fccdcff2266af01cf2f74446f22663f00f42f08f42f00442f404f2f114f2fffffff024f2f",
  "10442f44646f15557fecccaff8442f45446f898caf55555f41044f01f60f19551f01240f55555f6766ef45",
  "c44f75444f01041f01040f09040f01040f511f1f998f8ffffffff3551f33262f05240f273f6fed8c8f0904",
  "2f4544fff98caff2262ffffffff00f0ff9551ff0240ff4f45ff226aff1840ff4444ff88c9ff0f40ff8040f",
  "f0040fff8f8ffbffaffffffff3f51ffffffff5755ff4144ffcfc8ff8042ff7777f"]

/-- Packed bitset 2 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask2 : Nat := sunMask% [
  "fdccef62040f51155f00260f59f71f00240fcddcdf2226af0f840ff464ff00041f8c8cff888c9f00060f60",
  "0f2ff13f1fffffff02f60f32262f04240f04544ffd9f9f5d446f4554cfddccff10140f50044f10060f1955",
  "1f98ac8f557f5f7777ff1f840f74444f10545f988c8f19042f32263f700f0f110f1fffffff1f440f10044f",
  "142f0ffffffffefeaf18f42fffffffadccbf27263f56045f44061f1d55ff44645f44545f6666ff0f841f74",
  "445f24041f44445f0d041f04161fcc8fbf9d8f9fffffff06441fffffff2ff61f24145fecec9f1d0f3f454f",
  "5fffffff00860f40964f888e8ffdd77f00a68f45d65f2fa6af11860f76c64fffffff3fa63ff9f60f898f9f",
  "408f0f33ef2fffffff02cfff1f860f04a60f26b66fffffff08866f45c64fbd9dbf244f0fffffff24060f3d",
  "751f35355ff4567f2626af25840f7557df24041f66040f6c640fadac9f644f4fbd8f8fffffff6f440f3404",
  "1f2425ff64545feccc8f3c242f65444ff99faff0864ff08f4ff0870fffd79ff8af9ff4f65ffbffbfff86ff",
  "f5d75ffffffff1f73ffaa62ff0860ffffffff1af0ffffffff2d61ff0c60ff4a60ff4974ffc8e8ff8862ff7",
  "e66fffffff36262ff6266f32262f3f773f32266f76767f3636af33a66f76666f3226ff33373f3a266ff226",
  "2f722f2ff32fffffffff72662f32262f36272f36367ffeaeef3b373f77666fafaeaf2f262f6fff6fafaeaf",
  "3f773f2f262f6f7f7f3f26af2fa62fffeeef2fff3f2f262f6f262f3f373f6f2fafffff2g13/3f373f2f262",
  "f6f766fefaeff2f262f6f666f9bacaf13340ffaacdff3371f1b771f12264f56745f3626af1ff40ffeeccf1",
  "2341f3266ff1a242ff2340f5f6f0f132f0fffffff16644f12248f162f0f1735dffeeccf5f757f77667fddc",
  "cffcccccf664c4f444eff5d5d5f446c4f555d5f666eef55cc6f744c6f4f4c5ff44c4f4c4f4f444c4f444f4",
  "f554f4fffffff4f6c4f546c6fcceccf445c4ffccccf4c6c6f554c4f8decaf91551fc0444f91571fb9f53f8",
  "0740fc4545fe266afc5d45fffffff80463fc0440faa662ff4444fc04f0g13/86440f944f0f94642f84564f",
  "eeeeaf88442fc7454fedfcef0416ff40144f00170f19751f02340fffffff22ffaf23f67f74544f22f63f0f",
  "140ff8140f33373f401f0f511f0g13/10140fffffff8e9ecfecfc8f08146g13/20f40f4ff45f22f6ff19f5",
  "1f60f40fcffcff22f6af01f4cfffffff00f41ff1f51f0ff44f20f40f61ff2f1fff0fffffff02f50f10ff2f",
  "0ff40f04f44fecfccf1bf53f45f4ffefffef445fff44ffff767f6fff5f5f447f4fffffff667fef45ff5fff",
  "ffff667f7f465f4f4c5f4f4f5f4f465f4ff55f4fffffffff5f4f547f4f447f4f445f6fffffff5c5f6f455f",
  "4ffd8eaf100f0f5016ffbabeafd9df9f10266f5456ff3266af55c64f74464ff2263f10060f98af8f10060f",
  "504f0f110f4fffffff1f460f10161f14264f14164ffececf18067f5547ff898caf00040f62266f00061fff",
  "ffff44644f54545f2226af01840ff4446f00063f01040f48040f55555f400f4f110f0fffffff12440f140f",
  "0ff4340f0634ffffaeaf28042f55f55f898fff0406ff4006ff100fff3957ff0126ff6676ffffffff0f86ff",
  "7446ff0006ff4006ff2a26ff0006ff401fff510fffffffff0646ff5446ff0426ff0416fffcaeff08f6ff4f",
  "46fff98faff89e8fffffff888e8fffffffaaaeafcfdedfaaaeff8dfe8ffcdecf888edg13/888f8fc88f8f9",
  "98f8fffffff8ace8fbabebf8caeaffc9ecfec8f8fc88eafedcecf8d8cafffffff44944f15971f3ff7ff04a",
  "40f44f45f66e6ef25a40ff4d5ff0f841f04940ffc840f15951f448f4f558f0fffffff8ececf15c4ff24f40",
  "fffffffeccccf1cff2f45c45fafaeffffaeaffffeefefeeefbfffbfafaeafffffffefaeffafaeafffeeefa",
  "faeffaffeafafaeafafaeafefafafbfafbfffffffaffeafffffffefeeefafbfefefaeag13/898dff0204ff",
  "4f044f00060fffffff40240f64555f777fff01840f744f6ff0047f40040fffffff0f040f400f0f554f5fff",
  "fffff254ff30048f04240f44144fecae8f2c0f2f4f44ffffffff14041ff89cdf10061ff9551f10241f7454",
  "5f3226ff11841ffffffff0f41f10041f38049f14061f510f1f130f1fffffff12441f1044ff56645f3636ff",
  "fc8d9f380f3f55445fffffff22262f62266f22262f3f773f22262fffffff222fef67f66fffffff22267f22",
  "263f2a26af2f262f622f6f7f2f2fffffff2666ff36262f26263f363feffeeeaf2a262f77f66g145/abbeaf",
  "22762f62366f22362g13/66f67f2236af23f62f7f766f23363ffbbfbf6af6af22372f623f2ffbbfaffffff",
  "f33773f32362f2636ff26366feebeaf3b373fffffff9dfeaf10262f52176f10062f19577f1036ffffffff3",
  "337ff11866ffdfeef10063f10062f1a06af10062f704f2f11ff2fffffff125f6f10162f1426ff14166ffc8",
  "eaf988eaf55466fabeeff22263f62f67fffffff3b773ff2663f667f7f6666ff33b73ff6677g13/6e667f22",
  "263f622f3f3fff3fffffff22667f32263f26f63f26367fefaebf2f263f77767f89ccaff0442f55557f0046",
  "2f19557f04f42fccdcff2266af11df2f74546f22663f00f62f08f43f00442f404f2f114fafffffff024f2f",
  "31442f44656f55557ffcccaff8462f4746ef8facaf55555f41444f01f60f19551f05240f55555f6766ef45",
  "c44f75644f01041f01040f09040f33040f511f1f998f8ffffffff3551f73272f07260f673f6fed8e8f0904",
  "3f4544fffbceaff3262ffffffff00f4ff9551ff0248ff4f45ff236aff3850ff4444ff88c9ff0f40ff9060f",
  "f0040fff8f8ffbffaffffffff3f51ffffffff5775ff4144ffffdcff8043ff7777f"]

/-- Packed bitset 3 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask3 : Nat := sunMask% [
  "ffdg12/7ff1fffbg37/5dd7ff9ddffffbffbf7bb7fffffffffbbfbfffffffdbffff3bf7ff5db7bf7ff7fff",
  "d9fbffdd7fffdffffffeeg11/7ffff26affff7g10/7g16/e6fefff7fffffbfbfffffffffa6g10/ag16/ef7",
  "fffe6g16/ef6eg158/bf7ffdfffffdfdffffff7ffffffff5ff7g14/7ff7ffffffff7ffffff9f7fffbbffff",
  "fffffbbg10/dbffff5ff7ffbfb7ff7ff7fffffffff99g16/dg12/57ffff77g39/e5fdffeffdfffeeg10/ef",
  "eg14/eeefffff7ffff56fffcdfeffc66fffdfedfff9faffdg12/afafffffbg38/dffbfffffbg32/ceefffc",
  "feffffffcffd8eeffcceeg16/7fffff6fffff6g17/7g27/b37fffff7fffb37g27/ab7fffe37fffff6fffff",
  "ffffb3ffffffeffbffeeg11/efffffffbg31/efeg35/eg19/bffefffffeeg10/effffefffffffffbbf7bg1",
  "4/b77bg26/eefff3f3fffbaeffffaffbg13/3b2fag13/baaeffffffff7f7ffffefeefff77ffff6g10/dfdf",
  "ffffdef5g18/dfddg13/7fffef5ffffffcfdcg37/5dfdffddffdg10/deffcffefddffff8ffcff9bfd9ffff",
  "fff9fdfbg13/dffdg21/effffcfdddffeffbffeg22/dffdfffefffffefeffeffeefeffeaffadeafcfdfdfe",
  "ffceffff7ffcfffcf4f57eg31/7e77ffffffff5f5dffffffdf7f77g10/7g27/effeefecffefff5eg152/ef",
  "ffffddg10/7f7g45/cedfdffcffff6f7g11/7g15/5fffffecffdfeg12/d5g153/afefefbfffbfffffffafa",
  "ebg15/7g16/e6eef3f2eff2f2faffeffffff7fffffffff3f2fag13/3fafffffffffeffefffffefffffeaff",
  "fffffffaffffff7g10/2g17/7g17/66ffffe6ffff3g47/26fffffeffffaefffff6g152/bfcdag10/ccg19/",
  "7ffddg19/3faeffef9d8fffff9f7fbfffffffff7feg21/2ffc9fffffffefeeefffffafffdcffafeeffffff",
  "bfffffffefefefbg31/efefbfaeffafffag23/bg19/efeeg10/bfbg13/9fbfff9ff5fffff7ffbg20/5g15/",
  "effffffbefff835ffffffff7f77ffffffff7f7g10/bfffffcffffddbdff6ff4ffeebeffff1g453/effeff3",
  "f3eag37/bbbefffbbfbfffffbffabg11/bfag14/efeff2ebeffffffffeffeeffb3fbg11/affff7fffff7ef",
  "bf3fbfff7g33/3f77fffffffffeffbffe76ffffffff3g17/3eb6g11/eeffebeaffebeefff7effafffffbbf",
  "7bfeg42/ef7g17/7g27/bfffffea6ffaef6bfffffffefeebfff2fbfff7effffeefffbg12/eefffbg29/efe",
  "ffbaeeffbffffffbfffffaefffffffffbbeg15/bbeefffeg17/aeeffffffff8fefffdff5dfffffff8ffeff",
  "ff7fffffffffdff5dg13/7f76ff1f15ff3f2ffffff7dg28/dffffafffffffff6fffffefeeffff97g152/"]

/-- Packed bitset 4 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask4 : Nat := sunMask% [
  "ffdffffff7fffff7ff1fffbg37/5dd7ff9ddffffbffbf7bb7fffffffffbbfbfffffffdbffff3bf7ff1db7b",
  "f7ff7fffd9fbffdd7fffdffffffeefffff7fffff7ffff26affff7g10/7g16/e6fefff7fffffbfbffffffff",
  "f26g10/ag16/ef7fffe6g16/ef6eg157/bbf7ffdfffffdfdffffff7ffffffff5ff7g14/7ff7ffffffff3ff",
  "ffff9f7fffbbfffffffff3bg10/dbffff5ff7ff3fb7ff7ff7fffffffff997g15/dg12/57ffff77g39/e5fd",
  "ffeffdfffeeg10/efeg14/ee6ffff77ffff56fffcdfeffc66fffdfedfff9faffdg12/afafffffbg38/dffb",
  "fffffbg32/ceefffcfeffffffcffd8eeffcceeg16/7fffff6fffff6g17/7g27/b37fffff7fffb37g27/ab7",
  "fffe37fffff6fffffffffb3ffffffeffbffeeg11/efffffffbg31/efeg35/eg19/bffefffffeeg10/effff",
  "efffffffffbbf7bg14/b77bg26/eefff3f3fffbaeffffaffbg13/3b2fag13/baaeffffffff7f7ffffefeef",
  "ff77ffff6g10/dfdfffffdef5g18/dfddg13/7fffef5ffffffcfdcfffffff7g29/5dfdffddffdg10/deffc",
  "ffefddffff8ffcff9bfd9fffffff9fdfbg13/dffdg20/baffffcfdddffaffbffeg22/dffdfffefffffefef",
  "feffeefeffeaffadeafcfdfdfeffceffff7ffcfffcf4f57eg31/7e77ffffffff5f5dffffffdf7f77ffffff",
  "ff7f7g27/effeefecffefff5eg152/efffffddg10/7f7g45/4e5fdffcffff6f7g11/7g15/5fffffecffdfe",
  "g12/d5g153/afafefbfffbfffffffafaebg13/7f7g16/e6eef3f2eff2f2faffeffffff7fffffffff3f2fag",
  "13/3fafffffffffeffefffffefffffeafffffffffaffffff7g10/2fffff77g10/7g17/66ffffe6ffff37g4",
  "6/26fffffeffffaefffff6ffff7g147/bf8dag10/ccg19/7ffddg19/3faeffaf9d8fffff9f7fbfffffffff",
  "7feg21/2ffc9fffffffefeeefffffafffdcffafaeffffffbfffffffefefefbg31/efefbfaeffafffag23/b",
  "g19/efeeg10/bfbg13/9fbfff9ff5fffff7ff3g17/7ff5g14/7effffff36fff835ffffffff7f77ffffffff",
  "7f7g10/bfffffcffff9dbdff6ff4ffeebeffff1g453/effeff3f3eag13/7g23/bbbefffbbfbfffffbffabg",
  "10/bbfag14/efeff2ebeffffffffeffeeffb3fbfffffffbfffaffff7fffff7efbf3fbfff7g33/3f77fffff",
  "ffffeffbffe76ffffffff3g17/3eb6g11/6effebeaffebeefff7effafffffbbf7bfeg42/ef7g17/7g27/bf",
  "ffffaa6ffaef6bfffffffefeebfff2fbfff7effffeefffbg10/bfeefffbg29/efeffbaeeffbffffffbffff",
  "faefffffffffbbeg15/bbeefffeg17/aeeffffffff8fefffdff5dfffffff8ffeffff7fffffffff5ff5dg13",
  "/7f76ff1f15ff3f27fffff7dg28/dffffafffffffff6f7fffefeeffff17g152/"]

/-- Packed bitset 5 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask5 : Nat := sunMask% [
  "ffdg15/1fffbg37/7fffff9ddg10/bbg22/bfffffbffffddffff7fffffffdffffddffffdffffffeg19/ag1",
  "5/7g17/6fefff7g17/ag35/6g178/bg10/dg17/5g17/7g11/7g12/bbfffffffffbbg16/5fffffffbfff7g1",
  "3/dg35/7g41/5fdfffffffffeg41/5fffffdfefffefffffffdfffffaffdg14/afffffbg38/dffbg53/cffd",
  "cfeffdcfeg74/b3g10/b3g28/bg23/bg10/bfffeg19/bg31/efeg65/eg15/efffffffffbg21/bg61/bg39/",
  "eg20/dg29/dg29/dg47/dg17/dfffffdffff8fffff9fff9fffffff9fffbg43/cfdfdg49/efffefefffffff",
  "dfffdfdfdg296/dg10/7g47/dfdfffffffff7g13/7g15/5ffffffdffdg14/ddg153/afefefbfffbg27/7g1",
  "7/6fef7f2fff2f2fafffffffff7g27/7g11/eg15/afffffffffag35/7g17/eg11/3g47/6g11/eg159/bfcf",
  "ag11/cg19/7fffdg19/7feg15/7g11/7g23/efff9fffffffefefefffffafffdfffffefffffffbg11/efbg3",
  "1/efefffffffbfffag23/bg21/eg615/efffff3fffag71/bg19/eg11/efffeffbffbg11/eg85/bg33/efff",
  "ffeg13/afffffbfffffeg90/bg10/eg11/eg19/eg59/efffbg13/eg53/efffffffff8fefffffffdfffffff",
  "8g17/dfffdg13/7fffff5f5fff7f6g51/6fffffffefffffdg153/"]

/-- Packed bitset 6 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask6 : Nat := sunMask% [
  "ffdg15/9g41/ddffff9dfffffbffbffbbg22/bfffffbffffdfffbfffffffff9fbffffffffdg19/7fffff6f",
  "ffff7g10/7g16/e6fefff7g17/eg11/eg16/effffffeg16/ef6g159/bf7ffffffffdffffffff7g11/7g17/",
  "7g15/9f7fffbbfffffffffbg20/7fffff7fffff7g168/ag62/dffffffffbg32/ceeg12/cffd8eeffeefeg1",
  "51/bffeeg11/efffffffbg31/efeg58/eg17/effffefffffffffbff7bg15/77g32/bf7fffbfffffffffbg3",
  "4/eg10/7ffffffeefff77ffff7g10/dfdfffffdg21/dffdg26/effeg47/dg11/effeffeffdffff8ffcffbf",
  "fdbfffffff9g17/dg29/cfdfdfffffbg43/efffefefffbffffeefdfdg12/7ffcfffffcff7g34/77fffffff",
  "fdf5fffffffdfff7g42/eefffffffff7eg152/efffffddg58/cedffffdffffef7g11/7g21/efffdg15/7g1",
  "55/efeg16/eg16/7g16/e6eefff6effffafefffffffff7g11/2fag15/bg12/eg12/afffffffffag35/7g17",
  "/e6g58/e6fffffeg11/6g296/efeeffffffbfffffffefffffbg31/efefbffeffafffeg667/bg41/bbg17/a",
  "g14/ag19/eg11/efffeffbffbg11/ag55/bg15/bg33/bg12/eeffebeaffffefffffeffffffffbfffffeg42",
  "/ef7g17/7g27/bfffffef6g14/effeg11/effffeeg17/efffbg29/efeg15/bfffffbeg11/eg16/beeg21/a",
  "feffffffff8feffffffdffffffff8g17/dff7g16/77ff9f7fffbf2ffffff7g34/afffffffffefffffefeff",
  "fffb7g152/"]

/-- Packed bitset 7 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask7 : Nat := sunMask% [
  "ffdfefeaffafdffffff5ffafffffffecffefffffff23ffef0fbfaff67fff447fff9c9fff9a9fbfc0bfafe0",
  "9ffffb3fbfffffffc2ffff72bfbff47fff267feffddfffdddfefd55g10/effbg11/affffffffebfaff77ff",
  "ff7ffffffbfaff67feff77ffffebg10/63fbff6bffff7bg13/bff6ffeff63fbg14/effafffffffafdfffaf",
  "ffffdfffffddffff3f7fff647fdffdffdf77ffff0fff9fffffff66ffffff5fdfffbfbfc43f9fcc9fffbfbf",
  "bfffffffc6g16/241fdfecffff9d9fbfd5ffdg13/efffefcdffefffffffaebf8f55ffdf2fffaf159f8f7ef",
  "fefffffff7ffffff9ffbfcdbf9fc99f8fb3ffafffffffc6ffff5fbf9ff4bffff6ffefffffffa89fef55dfd",
  "fbfffbfafff8fffffff2fffaf3f7fff3fffdfffffff6fffefafffffff7fffffffff6f1f8fefff9fefbf9ff",
  "fdfcfbfbfag15/3f9fffbfff6f5fdfffdfefffffeg11/affdffcfffffcffdffafffffbffcbf9ffdffdg26/",
  "dffbffeffafffbfdg20/effdffeffeffcbf9ffc9fcffcdfeffc9fag17/affffffff7ffafffffbff23fefff",
  "fffff6ffaff3bfefff7g10/33fbffabfeff23feff3bfag14/6fffff27faff63fbff73ffffefffffbbfbff7",
  "7fffbfffffbfffefffffefbfffef3fffff3fffef7fffff3fffff7fffefffffeg27/bfeg19/7f7fffff3fff",
  "7f7feg13/7f7fffffffff9bg16/3b7fffba3fcf577fdf36ffef1fffcfffffef573fffffffff9fbffff2ffc",
  "fffffefbbbfeffffffffeffcff33feffebfdf173fdffeffefdfffff777fffdffffffdg11/7g10/75ffff55",
  "ffff77ffff55ffff7fffff5ffffff5ffffdffffff5fffffdg16/dfffff77fffffdfffff7fffffdffffddff",
  "ff55g10/9fffffefffff9fffffbfffffag11/efffffcg11/cfffffcfdfffag11/cfdg15/cfffffdg11/8ff",
  "fffefffff8fdfffdfdfffefffffaeg10/2fffaf3fffbf2f3fafffffff22ffaf23g16/2f3ffffabfaf7b3fb",
  "fffffff73bfag13/7affafffffffaebfffffffffaabg299/9fbffbff9fffffffbg11/37ffff577fff77fff",
  "f57dfdff77ffff73fffbbbfbf9bbf9fd33f9fdfdfdf333g16/3ff9ff7bfdf3f1fdfffdfffdfdfffffffff9",
  "fdfff99ffdfffffff17g10/757fff557fdf77fffff19fdff7ffff5f1fff111fdfdbbfdf557fdfd1dfff33b",
  "g10/bfffffdbfffffffff173g10/9g12/9ffffdg11/5fffffbfffff1bffff7g12/bffff6g11/09ffffabff",
  "ff5fffff8bffff3g17/4fffffcfffff49g10/9ffffffdfffffffaff8ff8fffffff9dffbfffffffaaffafff",
  "ffffaaffff8dff8fffffeffcg16/c8ff8fc8ff8g13/caff9ffaffbfffffbffeffcfeeffefc8ffafffffdf8",
  "fffafffffffdfffcf97g10/2ebfaf55ffdff6ffef27bfafffffff6g12/c9f8f55bf9fef9fcf77bfaffffff",
  "fceffcf55ffffffff9ffffffffcdfeffcffaf55dg13/ag11/efbfffffbfbfag13/bfbfafffffefffffffbf",
  "ffafffffafffbfafffbfbfffbfbg11/bg13/bg23/bfbfffbaffffefffffbfffbfffffffeabfbg13/bbbfbf",
  "feg10/eabfbfffffffffbfbfeabg22/abfbffebfbfeefffffeffffaebfbg14/cff9fffffdff5ffffff7fbf",
  "feff9ff57fdffffffff59fdg14/45fdffc9f9ff43f9fff9f9ff7bfbffffffff6ff9ff47ffff67ffff63fff",
  "fcdffffc9fffff5fdfffffffeeffefefffef27ffaf3f7fbf223fafffffff77ffeff7ffeffffffffebfff62",
  "3fbfaabfafffffafe2bfff7fbfafffffffe6ffff7f3feff63fbf37bfefffffffefffef7g153/bfaaffafef",
  "ffffa7g17/7ffffa2ffafabffafffffffeffffffbffbfeag10/e2ffaffbffaffffffff3ffbff2fffff6fff",
  "faeffefefffffbfffbg11/effcffeg14/b7ffff03g10/3fffff99fefffffeff73g11/9fbff83faff1ffag1",
  "4/3fffff03fafff3ffff6bfeffcdfeff99ffff55fffafffffbfffbfeg15/bfff7fbg13/3fbfbg19/efffff",
  "6fbfbfefbfbg13/efffff7f3fbfffffbf3fbfffefffffafbfbf7f7fffaffffffag10/affffffbffffag11/",
  "bfffffbbfffffeffffeeffffeeffffaaffffebfffffbffffbbg10/eefffffbg17/efffffeg10/8fbffffdf",
  "fdfcfffff8dffff3f7ffff5bfdf55ffdf67ffff45ffff77ffff4d5fff455fdfcddfdfffffffd19fdffbbg1",
  "0/3ffdf73bffff73fff6fbffffddfff999fff555g147/"]

/-- Packed bitset 8 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask8 : Nat := sunMask% [
  "ffdfefeaffafdffffff5ffafffffffecffefffffff23ffef0fbfaff67fff447fff9c9fff9a9fbf403fafe0",
  "9ffff33fbfffffffc2ffff72bfbff47fff267feffddfffdddfefd55g10/effbg11/affffffffebfaff77ff",
  "ff7ffffffbfaff67feff77ffffebg10/63fbff6bffff7bg13/bff6ffeff63fbg14/effafffffffafdfffaf",
  "ffffdfffffddffff3f7fff647fdffdffdf77ffff0fff9fffffff66ffffff5fdfffbfbf443f9fcc9fffbfbf",
  "bfffffffc6g16/241fdfecffff9d9fbf55ffdg13/efffefcdffefffffffaabf8f55ffdf2fffaf159f8f7ef",
  "fefffffff7ffffff9ffbfcdbf9fc99f8f33ffafffffffc6ffff5fbf9ff4bffff6ffefffffffa89fef55dfd",
  "fbfffbfafff8fffffff2fffaf3f7fff3fffdfffffff6fffef2fffffff7fffffffff6f1f8fefff9fefbf9ff",
  "fdfcfbfbfag15/3f9fff3fff6f5fdfffdfefffffef7fffffffffaffdffcfffffcffdffafffffbffcbf9ffd",
  "ffdg26/dffbffeffafffbfdg20/effdffeffeffcbf9ffc9fcffcdfeffc9fag17/affffffff7ffafffffbff",
  "23feffffffff6ffaff3bfefff7g10/33fbffabfeff23feff3bfag14/6fffff27faff63fbff73ffffefffff",
  "bbfbff77fffbfffffbfffefffffefbfffef3fffff3fffef7f7fff3fffff7fffefffffeg27/bfeg19/7f7ff",
  "fff3fff7f7feg13/7f7fffffffff9bg16/3b7fffb23fcf577fdf36ffef1fffcfffffef573fffffffff9fbf",
  "fff2ffcfffffefbbbfeffffffff6ffcf733feffebfdf173fdffeffefdfffff777fffdffffffdg11/7g10/7",
  "5ffff55ffff77ffff55ffff7fffff5ffffff5ffffdffffff5fffffdg16/dfffff77fffffdfffff7fffffdf",
  "fffddffff55g10/9fffffefffff9fffffbfffffag11/efffffcg11/cfffffcfdfffag11/cfdg15/cfffffd",
  "g11/8fffffefffff8fdfffdfdfffefffffaeg10/27ffaf3fffbf2f3fafffffff22ffaf23g16/2f3ffffabf",
  "af733fbfffffff733fag13/7affafffffffaebfffffffffaabg299/9fbffbff9fffffffbg11/37ffff577f",
  "ff77ffff57dfdff77ffff73fffbbbfbf9bbf9f533f9fdfdfdf333g15/73ff9ff73fdf3f1fdfffdfffdfdff",
  "fffffff9fdfff99ffdfffffff17g10/757fff557fdf77fffff19fdff7ffff5f1fff111fdfdbbfdf557fdfd",
  "1dfff333g10/bfffffdbfffffffff173g10/9g12/9ffffdg11/5fffffbfffff1bffff7g12/bffff6g11/09",
  "ffffabffff5fffff8bffff3g17/4fffffcfffff49g10/9ffffffdfffffffaff8ff8fffffff9dffbfffffff",
  "aaffafffffffaaffff8dff8fffffeffcg16/c8ff8fc8ff8g13/caff9ffaffbfffffbffeffcfeeffefc8ffa",
  "fffffdf8fffafffffffdfffcf17g10/2ebfaf55ffdff6ffef27bfafffffff6g12/c9f8f55bf9fef9fcf77b",
  "fafffffffceffcf55ffffffff9ffffffffcdfeffcffaf55dg13/ag11/efbfffffbfbfag13/bfbfafffffef",
  "ffffffbfffafffffafffbfafffbfbfffbfbg11/bg13/bg23/bfbfffbaffffefffffbfffbfffffffeabfbg1",
  "3/bbbfbffeg10/eabfbfffffffffbfbfeabg22/abfbffebfbfeefffffeffffaebfbg14/cff9fffffdff5ff",
  "ffff7fbffeff9ff57fdffffffff59fdg14/45fdffc9f9ff43f9fff9f9ff7bfbffffffff6ff9ff47ffff67f",
  "fff63ffffcdffffc9fffff5fdfffffffeeffefefffef27ffaf3f7fbf223fafffffff77ffeff7ffefffffff",
  "febfff223fbfaabfafffffafe2bfff7f3fafffffffe6ffff7f3feff63fbf373fefffffffefffef77g152/b",
  "faaffafefffffa7g17/7ffffa2ffafabffafffffffeffffffbffbfeag10/e2ffaffbffaffffffff3ffbff2",
  "fffff6ffffaeffefefffffbfffbg11/effcffeg14/b7ffff03g10/3fffff99fefffffeff73g11/9fbff83f",
  "aff1ffag14/3fffff03fafff3ffff6bfeffcdfeff99ffff55fffafffffbfffbfeg13/7fbfff7fbg13/3fbf",
  "bg19/efffff6f3fbfefbfbg13/efffff7f3fbfffffbf3f3fffefffffafbfbf7f7fffaffffffag10/afffff",
  "fbffffag11/bfffffbbfffffeffffeeffffeeffffaaffffebfffffbffffbbg10/eefffffbg17/efffffeg1",
  "0/8fbffffdffdfcfffff8dffff3f7ffff5bfdf55ffdf67ffff45ffff77ffff455fff455fdfcddfdfffffff",
  "d19fdffbbg10/3ffdf73bffff73fff6f3ffffddfff999fff555g147/"]

/-- Packed bitset 9 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask9 : Nat := sunMask% [
  "ffdfeffbg14/bg20/bffffffffafffffff6fffff9d9g10/bbfeg19/ebffff7bg10/6fffeffddffffddfeff",
  "ddg13/bg11/ag15/7g11/bfffff7fefff7fffffbg11/3g25/bfffffffff7g189/dg17/5dg12/bfff7g11/7",
  "g13/bfffffffffbbg16/5fffffffbg16/99g13/bfffffdg11/efff7g19/efffffffff7g11/1f9fffffffff",
  "bg11/bfbg21/bfffff5fffffdfefffffeg11/affdffdfffffcfffffafffffbffffffffdffdg26/dffbg45/",
  "bf9fffffcffddfeffddfeg56/bbg16/b3g10/b3g28/bg23/bbfffff7fffbg17/bfffef3g27/efffffeg57/",
  "3fffff7feg15/7fffffffffbbg17/bg26/efffffefffbg27/bbbg13/effbffffffbg27/dffffffdg29/dg1",
  "6/7fffff5ffffffdg40/7g18/dfffffdffffddg10/9g11/9fffffbg41/dfdg51/dg13/dfffdfdg579/bg17",
  "/bg19/7g11/bfffffffff7f3fff3f3g11/7fffffffff3g55/9g47/bg17/9g71/dg10/dff9fffffffbfffbg",
  "29/afffffeffdg16/efffeg19/efffbg17/cfefffefffffbfffffdf9fffafffffffdfffcg29/efffbfefff",
  "ffff6g17/7fbfffffffff7fbfffffffffefffeffdffffffff9ffffffffddfeffdffafdfdg13/bg11/efbg2",
  "5/bfafffffefffffffbfffag21/bfbg11/bg619/bbffbfefffffag24/bffaffbg10/effffffbffbg23/bg1",
  "1/bffbg16/efffffffffbg11/eg57/bg19/eg33/bfffffffefffdfefff9fffffdfffffffffbfffbfeg37/b",
  "g51/eg23/efffffffbfbfff7g147/8fffffffffdfdfffff8g17/5g17/7fffff4f7fff5f5fdg45/3fff7g13",
  "/9g153/"]

/-- Packed bitset 10 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask10 : Nat := sunMask% [
  "ffffefffffffdg29/bfffff9fffeg13/9fffff9fffbg47/eg13/dg42/7fffff7g11/6ffeg20/6ffbff6g20",
  "/bff6fffff7g17/eg172/dg17/5dffff7fffff55g16/7ffffffdg29/7g34/d5g152/ag11/cg20/dffdg35/",
  "bg26/efffffeffffffff9fffffcffcffeffcffeg151/bg15/efbfffff3g17/3fffff7fffffffffeg29/eg3",
  "1/7fffeg44/bg10/77ffff76ffef3fffefffffeg29/eg14/effeffbg10/7ffffffeg11/7ffffdg36/5g11/",
  "7ffff7g30/dg23/7g17/dfffffdffffddg22/9g23/efffffdg17/efffffbg47/cfffffeg11/dfffffeg17/",
  "afffffbfffbg13/22ffaf23g16/3fffffffffbf7bffbg26/ag10/eg12/eg442/bg17/1g17/55ffdf77ffff",
  "f1ffdff7g10/9fffdfffffff77fffff3g17/bfffffdg10/5g12/9g35/bg11/7g17/6g23/7fffffbg23/6g2",
  "3/bg28/bg23/aaffffedffcfffffeg19/eaffbff8ff8g14/bfffffag14/cfefffeff8ffafffffdfffffeff",
  "fffffdfffffbg24/effefafffag20/dff9fffffbfffffeg14/effeffdffffffff9g14/cffafdg29/bg23/b",
  "fffafffffeg11/ag35/bg617/bfffffffefffffeg18/7ffffafffafffffeg17/bg35/bff2fffff7g20/bg1",
  "1/eg71/bffeffafffffag35/effeffeg13/eg11/eg35/bfffbg35/bg37/efffffffffbfffffffbg24/bg16",
  "/bfffffbbg22/bg12/bg58/8g11/cfffff8fffff7g11/55ffff67ffffcdffff77g10/4fffdffdffdffffff",
  "ff1ffdg14/3fffff3g10/6ffffffdfffff9ffffd5g148/"]

/-- Packed bitset 11 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask11 : Nat := sunMask% [
  "ffdfffffffffd9ffff9g41/ddffff9dffff9fdfbffbbg22/bffbffbffffdfbfbffffffffd9fbffddfffddd",
  "fffffeg10/effeg20/77g16/66fefff7ffffeefffffffbff72fbff7fffff7ag13/aff66ffff6eg16/eg167",
  "/7ffffdg17/55g16/7fdfffffffff3fbffffdffffffbffff5ffffb3g11/7ffffffbfff5fbfff7g171/afff",
  "fffffaffcg11/bffffffffdffdg15/dfdffffffff9ffbfffffbffbbfbg20/affbffaeffffeaf9fffffcffc",
  "8fcff8cfag151/afafefffffffefffefafffff3fffbg27/efefffffbg11/bg11/eg25/efffbf6f7feg15/6",
  "fffbfffbffffffffag11/b7fbfffffff777g19/ef7f7fbfb36fffbfffbg11/ef336feffffffffeffeffbef",
  "fff6efbf7f7ffffeeg10/76fffdg12/7g23/5ffdg13/7fffef4fffdffcffcfddffdf6fffeffcffcg20/5ff",
  "ffdfffdfffffefffffcffcffefddffff8fefffffffffefffff9g41/efffffcfcfffbfffffffeg21/efffff",
  "ffcfffffffffcfffffefefffffcfffdfdfffefffefffffffeaffff4fffff7b7fbg25/7f5fdf6fffff5f1ff",
  "fffdf9f7b3fbff5ffdf739g16/8g10/efffeffffffffc9feg151/eg11/ceffff7g47/cedfffddffdf6f7ff",
  "ff6fffff77g21/ceffdfdg12/ddg153/bg12/7ffff1g17/557fdg14/75fff5f1fff131fdfffffffff7ffff",
  "7fffff33g16/d9ffff7bfff5f7g10/9ffffd5ffffffag35/7g17/eg11/2g23/ag17/6fffffafffff7g39/a",
  "g37/dfcfcccfdg13/eaafbffcffcff98fafffffffeaffaffabfffceefffffdfcfef8feff88fafffffdfff8",
  "fafffffffddffcg39/dfffefafbf8eff8ffddf9fffbfbffffffffd8fffffffffeeffeffdcfffeeff9fffff",
  "ffedcfcffcffafdfdfdfefeg15/efffffbg31/efefefffffafffag17/efbfafbg11/bfffffffefefffeg61",
  "1/eaffef3g18/7g16/7fffffeg17/6affaff6ffeffbffag11/bffeffff66g14/affbffbfffffffbfffefff",
  "fffffbg11/bg35/ebfbfbbffafbfffbffabfaffeffefbg12/bfffffbbg13/effebfaffbg10/efeg10/eg24",
  "/7g16/eg34/bfffbffffffffafffffe2g11/7fffefafffffafbfff7g28/bg29/effffeeefffaaffffbffff",
  "feaeffffeffffffeg16/befffeeg11/eeffffag10/8feg15/8fffff3bg10/55g16/777fdf4d2fdf454fdff",
  "dffdf733fffffffffb9g11/3ffffffafffffffff7fffffedcfdff99fffd54g147/"]

/-- Packed bitset 12 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask12 : Nat := sunMask% [
  "ffdg15/9g41/dfffff9fffffffffbg37/dfffbfffffffff9fbfffffffffdfffffeg35/7g16/e6fefff7g46",
  "/eeg22/eg172/dg17/7g17/7g18/dg16/bg19/bfffdfffff7g171/eg32/dg38/bg32/eeg13/cffc9fefffe",
  "feg151/afffefffffffefffefffffff3g31/efeg55/efffff6f7feg15/6g29/7fbg29/ef7f7fffbfffffff",
  "ffbg15/6feg15/efffffffff7g19/6g57/7fffeg11/dg47/dg11/effeffeffdffff8g17/9g49/dg41/dfff",
  "ffffffcfffffeg11/dfdg21/4fffffff7g27/7f7fffffffff5f5fffffdfdg13/7g18/cg10/eg167/eg11/d",
  "fffff7g47/dfdffffdffdg15/7g21/cfffdg187/7g19/7g17/7fff7f3fff7f3g23/7g17/bfffffffff7f7g",
  "10/bg12/ag35/7g17/eg375/efeg15/efffffbg31/efefffffffbg23/bfefbg19/eg753/eg20/bg36/bg13",
  "/bg32/bbg13/effebfaffbg65/eg47/bfffffeag15/efffffffafbfff7g58/eg36/eg16/befffeg12/eeff",
  "ffag10/8feg15/8g17/dg17/7f7fff5f3fff7f7g41/afffffffff7fffffefefffffbfffdf4g147/"]

/-- Packed bitset 13 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask13 : Nat := sunMask% [
  "g12/dfffff9g41/dfffffdfffff9fffbg29/bg31/dg21/eg20/77g16/67feg20/77ffff7fffff7g17/67ff",
  "ff7g17/eg172/dg17/75g16/7g11/7ffffffdg17/3g11/7g188/eg11/cg20/dffdg29/bfffffbg26/effbf",
  "feffffffff9ffffffffcffeffeffeg151/bfffeg11/efbfffff3g33/eg29/eg51/7g28/b7fffffffff777g",
  "19/ef7f7fffffffffbg17/3fffeffffffffefffffbfffff7g11/eg11/77fffdg36/5g16/7fffffcg17/eff",
  "ffffcg23/7g23/effffddg22/9g41/efffffefdfffbg29/efffffffdg15/eg11/dfdfffefffefffffffeff",
  "fffefffff7fffbg37/7f7fffffffbffb7fbfffffff73g17/ag23/eg154/eg17/7g47/cfdfffdfffdf6f7ff",
  "ff6fffff77g25/dg187/5g17/557fdg14/7ffff5f5fff5f5fdfffffffff7ffff7fffffbg17/ddg22/bffff",
  "d5g42/7g393/eg17/efffffbg33/efefffffafffag19/bfffbg11/bg625/efffff7g18/7g16/7fffffeg18",
  "/affaff6ffeffbffag11/bffefffff7g17/bffbg11/eg20/bg35/eg14/bffaffafffffeg14/bfffffbg17/",
  "effeffbg209/effffeeffffeg11/eeg47/efffffeg10/cg17/cfffff7g11/55g16/77ffff6f7fff6f7ffff",
  "dffdf737g10/bg11/3g23/ddffffbffffd55g147/"]

/-- Packed bitset 14 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask14 : Nat := sunMask% [
  "ffdg15/9g41/ddffff9dg11/bbg22/bfffffbg17/ddffffddffffddg41/7g16/e7fefff7ffffeg12/3g11/",
  "bg13/bffefffffeg17/eg172/dg17/5dg16/7g11/7g13/bfffffffffbbg18/bfffffbfff7g171/ag11/cg1",
  "1/bffffffffdg29/dffbg35/bffeg14/cffddfeffcdfeg151/bfffeg11/efbfffff3g33/eg61/7f7feg15/",
  "7g29/7fbg29/ef7f7g27/3f7feg23/bf7g19/7fffdg36/dg16/7fffff5ffffffcg10/eg54/cffffddffff8",
  "g11/efffff9g47/cfdg51/cfffffefffffffdfffdfdfffefffefffffffefffff6fffff7g41/7f5g11/7fff",
  "ffffff7g29/eg13/dg153/eg11/cfffff7g47/cedfffffffff6f7g11/7g22/effdg14/ddg191/7g17/7fff",
  "7f3fff7f3g11/7g11/bg17/bg35/bg35/7g29/3g387/bg33/efffffffbfffag21/bfbg637/efffff3g60/a",
  "g14/ag11/bffefffffeg14/effbffbfffffffbfffeg57/bg16/eg10/bg19/bg13/effeffeg123/3g15/eff",
  "fffffbfbfff7g28/bg29/efffffeffffag11/ebg29/bfffffeg11/efffffeg10/8g17/8g17/5g17/7fffff",
  "5f3fff6f7g41/bfffffffff7g13/9g153/"]

/-- Packed bitset 15 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask15 : Nat := sunMask% [
  "ffdfffffffffdfffff9g41/dfffffdfffff9fffbg37/dfffbfffffffffdg11/dg19/eg21/7g16/e7feg50/",
  "e7ffffeg190/dg17/7g17/7g18/dg17/bg22/5g177/effffffffbffcg23/dg15/dfdg17/bg26/afffffag1",
  "7/cffcg157/afffefffffffefffefafffff3fffbg29/eg55/efffbg21/7g201/7fffefefffdfffffdffdff",
  "dffffffffdg32/dg11/cffffffffdg72/dg41/dg29/dg16/bffffeffffffbffbg31/eg15/bg14/bg17/ag1",
  "90/dfffff7g47/dfdfffdfffdffffffffeffffff7g21/ceffdg187/5g17/5fffdg19/dfffff5fffdg38/dg",
  "72/7g393/eg17/efffffbg33/efffffffbg23/bfffbg19/eg774/bg35/eg14/bffffffffeg23/bg17/eg21",
  "5/eg29/eg29/eg11/eg72/7fdfff7g77/5g147/"]

/-- Packed bitset 16 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask16 : Nat := sunMask% [
  "f4f101ffffff14ff0804f110bffbag13/24f18f8cf9c864f18044ff420dff001df111f4f10226f32204f15",
  "504f10477f3f304f90025f11026f32a64f545ddfdfd55ff5d80f90fffffff10f1088cf98a7fff6610f1155",
  "3f13575f19100f90022f3624fff4c09ff801ff1f9f0f10232f3f200f14089f1007ff3b300f90865f55600f",
  "10865fd4f88f9a873f37794f119ffffff94ff0884f328bff33bd4f57cddf9d9f5f5dd8ff10ca4f188c4ff0",
  "8f5ff09bff33bf4f10f8cf9f984f34ce4f10ce6f3aacffd4caff37a86f918e4fd4d9cf9a895f15df1f319f",
  "fffff33f33b15f3993ff33311f31555f31131f39911f31131ff1155ff1311ff113df39155f3931ff311f1f",
  "35133f33377f3f311fbf199f31111f31b75f75599fbb955f7558df989ffffff9cfd888cf988bffbba9cf9d",
  "cdffb99ecffcc8ff988acf998cffff88dff889df999ccf99accfdcc8cf9f89cf988ffffff8cf9889ff9988",
  "cf998fcfdcf9cf9ac9df9dg14/8fb88fcfdccfbfbfaf9fb9df9f999f8f988fcfdccf9f988ffff8ff9ffa8f",
  "ffbbbf8f98af8f988f8ffcff8f988fafbaafafbaaf9ff9ff8f988fcfdcffcf9a8f9ffddf9f101ffffff18f",
  "5f81ef1403bf32319f15559f1113cf1887af36a39f1097eff2219ff135ffd7558f10299f30018f14018ff0",
  "17ef7e618f900ffffff5cf55c7cf54d98f9a83ff9d78ff947ffffff1ff90a0ff9033ffb221ffd16dff99b2",
  "ff9820ffb02affb8a4fff0affffff5ffd57fff9f24ffdcfffffff0ff9126fffa60ffd020fff122fff6afff",
  "d67efffef1ff95f90f141fffffff8f94fffffff3bf36b18f35451ff5174ffc010f94470f14076ff6233ffe",
  "21df151f0f14211f35118f140d8f9c87af3e311fb4095f15011f15974f5f599f9f931f15580fff3ffffff1",
  "0f90af4f902ffffff98f99e51f91320f99262ff626ff90fccff8b01ff02bdf91344f902fcf9caffffff00f",
  "902ffffff22fb2201fb1602f92a7ffdd7f8f9aa51f95790f9f1ffffff10f9f815f9f13ffbfa10fbf4f1f9f",
  "120f9ff00f9f0a8f9f845fff021fff41df9f1f0f9f201f9f000f9f210f9f262fff204fff001fbf040f9fa6",
  "cfdf5ffffff99f9fda2fb23ffffff32fbaaaefbee3bff223ffb367bfb3323fba222ff22ffffff66ff2223f",
  "f223ffb3772fb2fffffff22fb722ffb266fffa222fb22ffffffaafbaaffffffaafbfaf3fb77f6f901fffff",
  "f14f91804f944bffb3334f91455fdf124fbd004f90026ff2a44ff1005ff031ff91155f91304f9008ff9c80",
  "4ff207ffba2aefbae05f9f404f99867ff678cf9a915f9f584f101ffffff1ff10c14ff00fffbaa90f1fc55f",
  "55f28f18055f55521f10044ff0001ff101ff19140f10240f10000f9c000f10062f3a200f94089f99811f11",
  "9ffffff88f9a815f15580f50ffffffff0f10f04ff8f3bf33f10f11f51f1ffe4f5cf08f10ff2f11ff6ff0f4",
  "9ff8fffffff40f13f4ff54f00f14f08f10fffffff88f9fff1f15f09f30f64f54f88f9aff3f3ffffff15fff",
  "fff11ff1d15ff1dffffff11ff9551ff1535ff95f1ff1531ff155fff1591ff15ffffff51ff5fb1ff1599ffd",
  "d11fff5fbffbf9dff9d11ffff11ff1dffff5799ffbfffffff92f301ffffff36f18916ff01bbfbab12f915d",
  "3f51122f1811ff111aaf989ffffff03ff01ffffff53f15703f10102f9c146f54572f3ab46fd4523f11102f",
  "10d6ef7cf8bf9a933f155g18/24f1043bf32fb2fb36ffffff20f394ccfdcc2ff30445ff0401ff041df115c",
  "8f9dff0f30488f9cf10f9f47bf3bf00fd0421f11480f10c64f54d88ffafffffffcefdcdffffff98f9fe8ef",
  "98cbbfbaeb8f99cffffffecfdcca8fd8ea9f9afefffae89ff8cfdf99de8fb8fefffeec8fbcc88f98deafba",
  "e88f98c89f99cg12/88f9ac99f9df84ff95ffffff14f9f804f9843ffba214f99655f99126fba224f980a4f",
  "9a044ff8f0dff817ffbbf64f99204f98004f9c004f98876fbaf06f98085fd9404f9fc64fdd5ccfdfefffff",
  "f9af9f9ffffff98f9c89cf988bffbab9cffbcddf99fa8f988f8f988a8f9a8fdff8889ff98ffffffd9f99f8",
  "8f9c888f9d888f988ffffff88f988a9f99888f988fcfdcd88ffb8g150/8ff1f5ffffff10f1080ef1203bfb",
  "2a11f114f1f1f138ff80f0f100ffffff55ff5101ff001dff9160f10203f1000ff1d080f1f062f7f220f900",
  "f3f11001f308ffffffddfffd19f55584f141ffffff95f15904f1f13ff7629cf9fc55f1512cffc014f9402c",
  "f160c4ff4247ff40ffffff44f14204f1400ff14f14f140ffffff04f9402ff37604f14a6ff5458cf9f81df1",
  "55b2fb33ffffff18f10f54f1f33bf333ffffff51f15334ff8f54f5463ff10255ff0211ff123ff5f758f10a",
  "10f106f0f142ffffff72f3a254fd4611f11630f10afcffff99f9bb11f15ffafbaffffffffbfbbbfffffffb",
  "fbaafaffbeg13/afbaafafbaafeffeafbffaafffbbbfafbaafafbaffafbfafffbaafafbfafbfbbbfffbbff",
  "afbaafeffeffbfbfaffffffcff54fffffff5ffd5dfffffffff73f3ff114dffddd2ff1c02ff1006ff900eff",
  "fafffff221ff111cff5020ff10f2ff362cff988effba30fff10ffffff0ff1286ff5458ff9ac1ff15f80ff8",
  "1ffffff11f5994cf1813ff3a355f5d5d1f9b12ff98100f18120f3cf44ffa121ff811df19544ff8700f98f8",
  "8f9c90ff18162f3a300f98155f5d510f18f64f5d588f9a933f3f7cff545ffffffd0f908cdfd8a7bfb22d9f",
  "f9c51f1f160f1c0ccf10060f10066ff2245ff445df11951f11340f10040f14055f555f2f3aa42f90f41f11",
  "150f30a64f545d9f9b955f55788f9d9ffffff98f9cf8cf9c8fbfbea98f9dcddf9ddfaf9c888f9c8b9f9d9f",
  "cffcf8bffc89ffdd9ccfdceg12/88f9c8eafbfbffffff89fbdf8ff9c9ecfdcd99f9f99bffdd"]

/-- Packed bitset 17 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask17 : Nat := sunMask% [
  "f4f101ffffff14ff0804f100bffbag13/24f18f8cf98824f10044ff0005ff001df111f4f10226f32204f14",
  "004f10077f3b304f90005f11026f32a64f545ddfdfd15ff5580f10fffffff10f1088cf9887ff76610f1145",
  "1f11131f19100f10022f3224fff4401ff001df1f1f0f10222f3f200f14000f10073f3b300f90045f55400f",
  "10864f54f88f9a833f37784f109ffffff94ff0884f108bff33bd4f55cddf999f5f5dd8ff108a4f108c4ff0",
  "8f5ff08bff33bc4f10f8cf9f884f14884f108e6f3aacffd4ca7f33a84f108e4f54d8cf9a895f15d91f311f",
  "fffff33f33b15f3113bf33311f31551f31131f39111f31131ff1155ff1111ff111df31151f3131ff311f1f",
  "35133f33373f3b311fbf111f31111f31975f75599fbb955f7558cf989ffffff9cf9888cf988bffbaa9cf99",
  "cddf999ecfdcc8cf988acf988ccfff88dff889df999ccf98accfdcc8cf9f88cf988ffffff8cf9888df9988",
  "cf988ecfdcd8cf9a89df9ddg13/8f988fcfdccfbfbfaf9f99df9f999f8f988fcfdccf8f988fcff8ff9ff88",
  "fffbbbf8f98af8f988f8ffcff8f988fafbaafafbaaf9ff9ff8f988fcfdcdf8f9a8f9ffdd98f101ffffff18",
  "f1f81cf1003bf32219f11559f11138f1803af32238f1007eff2219ff115df55558f10218f10018f14018ff",
  "007ef7e618f900ffffff5cf54c7cf54598f9a81ff1558ff903ffffff1ff90a0ff9023ffb221ff916dff99b",
  "2ff9820ff902aff98a4fff02ffffff5ffd57fff9f24ffd4fffffff0ff9026ffba20ff9020fff122ffb2a6f",
  "fd47efffee1ff95790f141fffffff0f14fffffff3bf36210f15451ff5130ffc010f14030f14076ff6233ff",
  "621df15150f14211f15110f14098f9c872f3e210f94011f15011f15974f5f599f9f911f15580fff3ffffff",
  "10f90af4f902ffffff98f99e51f91320f98222fb222ff90fccff8a01ff021df91340f902f8f98affffff00",
  "f902ffffff22fb2201f91200f90a75fd57f8f9aa11f95780f9f1ffffff10f9f815f9f13bfbf210f9f451f9",
  "f120f9ff00f9f0a8f9f844fff001fff01df9f1f0f9f200f9f000f9f000f9f062fbf200fff001f9f000f9f8",
  "64fdf5ffffff99f9fda2fb23ffffff32fb2aaefbaa3bfb223ffb3673fb3322fba222fb22ffffff66ff2223",
  "ff223ffb3362fb2fffffff22fb622ffb226ffba222fb22ffffffaafbaaffffffaafbfa33fb77f4f901ffff",
  "ff14f90804f9003ffb3314f91455f9f124f98004f90026fb2244ff0005ff001df91155f91304f9008cf9c8",
  "04ff0066fba2aefbaa05f9f004f90866ff678cf9a815f9f580f101ffffff1ff10804ff00bbfbaa10f1f455",
  "f55f20f18055f55520f10044ff0001ff001df11140f10200f10000f14000f10062f3a200f90089f99811f1",
  "19ffffff88f9a811f15580f10ffffffff0f10f04ff0f3bf32f10f11f51f1ff64f5cf00f10ff0f10ff4ff0f",
  "01ff0fffffff40f10f4ff54f00f14f00f10fffffff88f9fff1f11f00f10f64f54f88f9af33f37f9fff15ff",
  "ffff11ff1d15ff15ffffff11ff1551ff1531ff95f1ff1531ff1555ff1511ff15ffffff51ff1711ff1599ff",
  "dd11fff5fbffbf99ff9d11ffff11ff1d7fff5599ffbdffffff82f101ffffff12f10906ff01bbfbab12f115",
  "53f11122f18113f111aaf989ffffff03ff01ffffff53f11302f10102f14146f54562f3a346fd4503f11102",
  "f10966f54f8af9a913f155g18/04f1043bf32f32f336ffffff20f184ccfdcc2ff10444ff0401ff041df115",
  "c8f98ef0f10488f9cf00f1f473f3b700f90401f11400f10c64f54588ffafffffffccfdcdffffff98f9fc8c",
  "f98cbbfbae98f99cffffffecfdcc88f98ca8f98feeffae89ff8c9df99dc8f98eeeffee88f9cc88f98ceafb",
  "ae88f98c89f99cg12/88f9ac99f9dd84ff81ffffff14f9f804f9803ffba214f99455f99126fba204f98024",
  "f98044ff8f05ff803ffbbf44f98204f98004f9c004f98066fbaf04f98005f99004f9f864fdc5ccfdecffff",
  "ff88f9f9ffffff98f9888cf988bbfbaa98ff9cd9f99fa8f988f8f988a8f988ccff8889ff88ffffffd9f99b",
  "88f98888f9c888f988ffffff88f98889f99888f988ecfdcd88ffa8g150/8ff1f1ffffff10f10804f1003bf",
  "32210f11451f1f120ff80f0f100ffffff55ff1101ff001dff1140f10200f1000ff14000f1f062f3f200f90",
  "0f1f11000f108ffffffddfdfd11f15584f141ffffff15f15904f1f03ff3629cf9dc55f15124ffc004f1402",
  "4f14044ff4005ff40ffffff44f14204f1400ff14f04f140ffffff04f94027f37204f1486ff5458cf9e815f",
  "155b2f323ffffff10f10f14f1f23bf333ffffff51f11330ff8f54f5463ff10254ff0211ff021df1f350f10",
  "210f102f0f142ffffff72f3a254fd4611f11210f10afcfdff99f9bb11f157fafbabfffffffbfbbbfffffff",
  "bfbaafafbbeg13/afbaafafbaafeffaafbffaafffbbbfafbaafafbaffafbeafafbaafafbfafbfbbbfbfbbf",
  "fafbaafeffeffafbfafbfbffcff54fffffff5ff55dffffff3ff32f1ff114dffddd2ff1800ff1002ff100ef",
  "ffafffff221ff1114ff1020ff10f2ff3628ff9886ff3a20fff00ffffff0ff1086ff5458ff9a81ff15f80ff",
  "81ffffff11f19904f1813bf3a354f5d551f1912ff18100f18120f18f44ff8101ff811df19140ff8300f18f",
  "88f9c90ff18162f3a300f98145f5d500f18f64f5c588f9a933f3f7cff545ffffff50f108ccf9887bf322d8",
  "ff9c51f1f160f18040f10060f10066ff2245ff445df11151f11340f10040f14055f55562f3a240f90f41f1",
  "1040f10864f545d9f9b955f55588f9c9ffffff98f9cf8cf9c8bbfbea98f9dcd9f9d9a8f9c888f9c8b9f9d9",
  "ccffcf89ffc89df9d9ccfdceg12/88f9c8eafbeaffffff89f9df8ff9c8ecfdcd99f9f999ffdd"]

/-- Packed bitset 18 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask18 : Nat := sunMask% [
  "f4f101ffffff14ff0804f110bffbag13/24f18f8cf9c864f10044ff4205ff001df111f4f10226f32204f15",
  "504f10477f3f304f90025f11026f32a64f545ddfdfd55ff5d80f10fffffff10f1088cf98a7ff76610f1155",
  "3f13575f19100f10022f3624fff4c01ff001ff1f9f0f10232f3f200f14001f1007ff3b300f90865f55600f",
  "10865f54f88f9a873f37794f119ffffff94ff0884f328bff33bd4f57cddf9d9f5f5dd8ff10ca4f108c4ff0",
  "8f5ff09bff33bf4f10f8cf9f984f34ce4f10ce6f3aacffd4ca7f37a86f118e4f54d9cf9a895f15df1f311f",
  "fffff33f33b15f3113ff33311f31555f31131f39911f31131ff1155ff1311ff113df31155f3131ff311f1f",
  "35133f33377f3f311fbf111f31111f31b75f75599fbb955f7558df989ffffff9cfd888cf988bffbba9cf9d",
  "cdffb99ecffcc8ff988acf998cffff88dff889df999ccf99accfdcc8cf9f89cf988ffffff8cf9889ff9988",
  "cf998fcfdcf9cf9ac9df9dg14/8fb88fcfdccfbfbfaf9fb9df9f999f8f988fcfdccf9f988ffff8ff9ffa8f",
  "ffbbbf8f98af8f988f8ffcff8f988fafbaafafbaaf9ff9ff8f988fcfdcffcf9a8f9ffddf9f101ffffff18f",
  "5f81ef1403bf32319f15559f1113cf1887af36a39f1097eff2219ff135ff57558f10219f30018f14018ff0",
  "17ef7e618f900ffffff5cf55c7cf54d98f9a83ff1578ff947ffffff1ff90a0ff9033ffb221ffd16dff99b2",
  "ff9820ffb02affb8a4fff0affffff5ffd57fff9f24ffd4fffffff0ff9126fffa60ffd020fff122fff6afff",
  "d67efffef1ff95f90f141fffffff0f14fffffff3bf36310f35451ff5174ffc010f14470f14076ff6233ff6",
  "21df151f0f14211f35110f140d8f9c872f3e311fb4015f15011f15974f5f599f9f931f15580fff3ffffff1",
  "0f90af4f902ffffff98f99e51f91320f99262ff626ff90fccff8b01ff023df91344f902fcf9caffffff00f",
  "902ffffff22fb2201fb1602f92a7ffd57f8f9aa51f95790f9f1ffffff10f9f815f9f13ffbf210fbf4f1f9f",
  "120f9ff00f9f0a8f9f845fff021fff41df9f1f0f9f201f9f000f9f210f9f262fff204fff001fbf040f9fa6",
  "4fdf5ffffff99f9fda2fb23ffffff32fb2aaefbee3bff223ffb3673fb3323fba222ff22ffffff66ff2223f",
  "f223ffb3772fb2fffffff22fb722ffb266fffa222fb22ffffffaafbaaffffffaafbfaf3fb77f6f901fffff",
  "f14f91804f9443ffb3334f91455fdf124fbd004f90026ff2a44ff1005ff031ff91155f91304f9008ff9c80",
  "4ff207ffba2aefbae05f9f404f91867ff678cf9a915f9f584f101ffffff1ff10c14ff00fffbaa10f1fc55f",
  "55f20f18055f55521f10044ff0001ff101ff11140f10240f10000f14000f10062f3a200f94089f99811f11",
  "9ffffff88f9a815f15580f50ffffffff0f10f04ff0f3bf33f10f11f51f1ff64f5cf00f10ff2f11ff6ff0f4",
  "1ff0fffffff40f13f4ff54f00f14f00f10fffffff88f9fff1f15f01f30f64f54f88f9aff3f3ffffff15fff",
  "fff11ff1d15ff15ffffff11ff1551ff1535ff95f1ff1531ff155fff1511ff15ffffff51ff5f31ff1599ffd",
  "d11fff5fbffbf9dff9d11ffff11ff1dffff5799ffbfffffff92f301ffffff36f10916ff01bbfbab12f1155",
  "3f51122f1811ff111aaf989ffffff03ff01ffffff53f15703f10102f14146f54572f3ab46fd4523f11102f",
  "10d66f74f8bf9a933f155g18/24f1043bf32f32f336ffffff20f394ccfdcc2ff30445ff0401ff041df115c",
  "8f9dff0f30488f9cf10f1f473f3bf00fd0421f11400f10c64f54d88ffafffffffcefdcdffffff98f9fe8ef",
  "98cbbfbaeb8f99cffffffecfdcca8fd8ea9f9afefffae89ff8cfdf99de8fb8fefffeec8fbcc88f98deafba",
  "e88f98c89f99cg12/88f9ac99f9df84ff95ffffff14f9f804f9843ffba214f99655f99126fba224f98024f",
  "9a044ff8f05ff817ffbbf64f99204f98004f9c004f98876fbaf06f98005fd9404f9fc64fdd5ccfdfefffff",
  "f9af9f9ffffff98f9c89cf988bffbab9cffbcddf99fa8f988f8f988a8f9a8fdff8889ff98ffffffd9f99f8",
  "8f9c888f9d888f988ffffff88f988a9f99888f988fcfdcd88ffb8g150/8ff1f5ffffff10f10806f1203bf3",
  "2a11f114f1f1f130ff80f0f100ffffff55ff5101ff001dff1160f10203f1000ff15000f1f062f7f220f900",
  "f3f11001f308ffffffddfffd11f55584f141ffffff15f15904f1f13ff7629cf9fc55f15124ffc014f14024",
  "f16044ff4247ff40ffffff44f14204f1400ff14f14f140ffffff04f9402ff37604f14a6ff5458cf9f815f1",
  "55b2f333ffffff10f10f54f1f33bf333ffffff51f15334ff8f54f5463ff10255ff0211ff123ff5f750f10a",
  "10f106f0f142ffffff72f3a254fd4611f11630f10afcffff99f9bb11f15ffafbaffffffffbfbbbfffffffb",
  "fbaafaffbeg13/afbaafafbaafeffeafbffaafffbbbfafbaafafbaffafbfafffbaafafbfafbfbbbfffbbff",
  "afbaafeffeffbfbfaffffffcff54fffffff5ff55dfffffffff73f3ff114dffddd2ff1c02ff1006ff100eff",
  "fafffff221ff1114ff5020ff10f2ff362cff9886ff3a30fff10ffffff0ff1286ff5458ff9ac1ff15f80ff8",
  "1ffffff11f59944f1813ff3a355f5d551f1b12ff18100f18120f3cf44ffa121ff811df19544ff8700f18f8",
  "8f9c90ff18162f3a300f98155f5d510f18f64f5d588f9a933f3f7cff545ffffff50f108cdfd8a7bf322d9f",
  "f9c51f1f160f1c044f10060f10066ff2245ff445df11951f11340f10040f14055f555f2f3aa42f90f41f11",
  "150f30a64f545d9f9b955f55788f9d9ffffff98f9cf8cf9c8fbfbea98f9dcddf9ddfaf9c888f9c8b9f9d9f",
  "cffcf8bffc89ffdd9ccfdceg12/88f9c8eafbfbffffff89fbdf8ff9c9ecfdcd99f9f99bffdd"]

/-- Packed bitset 19 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask19 : Nat := sunMask% [
  "ffffafffffff9ffffb9ffff9g18/bfffffdfffe8ffffefdffffadfffff9fffb9ffffffbffffbfffffdg11/",
  "bffffffbfffbg19/dffffdefffeffffffff7ffeeefffff7fffe6ffffff77fff77ffff7effffef6ffe7g24/",
  "76ffff77g15/7f6ffff67g28/bfffbfffffff9fffebeffffbbffffbfdfffddffff9g13/effefccffb9ffff",
  "bfffffbfffffffcefff9fdffedfffffffeffefffffffag11/efffedffffffddfffdg13/7ff7f5fffffffff",
  "3fffffbf77ffff3fffbff9ffbf77ff7fffffff3fff3ffdffbfffffff3fff3ff1ff7ffffffff7g10/dg23/5",
  "fff7g158/bffeg14/9ffbdfffff9g16/eg11/bfffffbbg16/effffffffaffbafafffffbffbffffffffcffe",
  "g157/afffefffffffbfff6aaffffb3fff32ffff3fffffff2fffa3efffeeffffeg17/77ffffff6fffeg17/a",
  "fffffffafff3g11/efffffff7fff7g145/dg12/5fffefffffefffffffdg21/e7fffffceffff5ffffffdfff",
  "7fffffffcfffeg19/7ffffdg23/55g21/afffff9g11/dg29/ag11/bg11/8g17/ag35/dabffafffffffb3ff",
  "fbaffffefbffb2ffff37ffff7f2fffa2abffeaffffff6fffa23fff3fffff37g12/33ff73g13/ag190/dfff",
  "fe7ffff6fffffff5fffd57ffff6g10/dffffffcffffcdfffffdffff5ffffffc4ff74f5fff4fffffffeffff",
  "f4ffffdg23/55ff7dg156/b3ff7g14/7g10/7ffff7f9fffd77ff7fdffffd9g17/b3fff7g13/bfffffdffff",
  "b3g29/bg21/3fbfffbf3fffff7fff7fffff3fffffbfeg29/3fff3fbg11/2fffbf6fffffbg46/2g12/bffbf",
  "ffffff3fffb6edffecffff67cdfff65fff7ffdff75fffffff5fff4f9g11/bffbff1ffffabg10/edffedg16",
  "/efffffff99ffffbfffffffffag13/efffefa9ffafffffffefffaf9fffbffdg17/bg17/cffffabffbg19/d",
  "fffffeg17/effffebfffaeffffbfffffffefffffafffaefeffeffeffffbfffbg13/eeffafbfffeefffffff",
  "effbfffffffeg11/eg593/bbffbfffffffbbff6f7ffff37bff33fffffff7ff773fffafffffee7fff677fff",
  "f2g11/7ffffffb2ff2ffbffeag10/a2ffffff77ff3g29/effffffffbfffbg13/bg29/effeaffffbfffffbb",
  "fffffffaffaffbg11/bfffbfbg17/eg172/bbffffeffffbbffffbg12/afffffabfffbfefffffffffbbffff",
  "fbg11/aaffffbbfffbg30/eg17/cg22/a7bff73fdffff57fff16ffff6cdfffc7fff7f6eg10/ddff7dfffff",
  "f51ff7171ff78fffffff2fffbf2g16/ecg10/55ffffag17/bffff8fbfffafffffdfffffdffffeag13/effe",
  "fffffffbg30/bfffbffffffbg28/d"]

/-- Packed bitset 20 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask20 : Nat := sunMask% [
  "g12/bfffffbffffdg48/bfffbdg40/bg24/dg13/7ffeg12/7g11/7g13/6ffeg26/7fffff7g15/7f6fffff7",
  "g188/7g11/3fffffff7g17/7fff7fffffff7ffffffdffbg11/7ffbff7g206/bffeg24/dg34/bg26/affbff",
  "afffffbffbffffffffcffeg157/ag17/afffff3fff3g29/eg17/77g28/bfffffffefff3g23/7g158/5g40/",
  "7fffffeg12/dg35/7g29/dg147/dg306/7g66/5ff7ff7g17/5g29/5ff7g157/b3ff7g38/7ff7ffffffdbg1",
  "8/7fff7g19/dfffff7g51/7g17/7g47/7g72/ag39/efeg30/bg17/bffffeg11/efffeg175/efffffbg33/e",
  "fffffffbg23/bg35/eg750/bg47/effeg11/bffffffffeg17/bfffffbg17/eg172/bg11/bg41/bfffffbg1",
  "12/5g34/7dg17/dg192/"]

/-- Packed bitset 21 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask21 : Nat := sunMask% [
  "ffffefffffffbfffffbg23/bg10/cg11/effffffbfffbdffffffbg10/dg47/deg17/efffff7ffff7ffffff",
  "7ffff77ffff7effffeg30/76ffff77g15/7f6g50/eg14/dfffffffffdg19/cffbdg10/bg14/dfffdg34/ed",
  "g48/77ffff3ffffffbg23/dg10/3ffffff5g11/7g34/7g180/dffbdfffffdg34/bg26/effbffeffffffffb",
  "ffffffffcg164/eg13/bfffff7fffb7ffff3fffffff3fffb7g36/7fffeg17/ag11/3g11/efffffff7g166/",
  "efffffefffffffdg21/effffffeeg11/dg11/dg23/7g28/75g93/cg17/eg35/dg311/eg29/dg11/eg11/df",
  "ffffffdfffcfdfffcg47/dg156/bfff7g25/7ffff7f9fffdg11/dg18/b3fff7g13/bfffffdfffff3g53/bf",
  "ffff3fffff7fff7fffff7g37/3fff7g13/2fffff6fffffbg59/bg15/7fffffdfffffffdg23/dfff5g13/bf",
  "fbff9fffffbg11/dg20/efffffffbfffffbfffffffffbg13/efffefag15/ag44/cfffffbg51/ebfffbffff",
  "fbg13/bg12/eg33/efffffffeffbg821/eeg10/bffffffffeffag38/eg172/bfffffefffffbg17/bfffffe",
  "bg22/bg12/affffbg35/eg40/efffffffdg15/6g25/dg11/9fffdf5fffcfffffff2fffff2g29/5g27/cfbg",
  "15/dffffeeg96/"]

/-- Packed bitset 22 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask22 : Nat := sunMask% [
  "g12/dfffff9ffffdg18/bfffffdffffdffffffdfffffdfffff9fffbdg40/bg19/dffffdffffeg32/7g17/6",
  "ffeg26/7fffff7g17/6fffff7g28/bg11/dfffffefffffbg11/dffffdg13/efffffcffbg11/bg14/dfffdg",
  "30/effffdffffffddfffdg18/dg17/77ffffbffffffbg16/3ffffffdg17/3g11/7g34/5g190/dg28/bffff",
  "fbg26/effbffeffffffffbffffffffcg160/bfffeg11/6fbfffff3fffbg13/bfffbg11/eg29/eg17/bg11/",
  "3g19/7fff7g145/dg53/7fffffcg12/dg11/dg23/7g28/5dg147/dg306/7ffff7g12/57ffffeg10/dfffff",
  "fefffffdfffffdg12/5ff75f5fff5g13/5g28/55ff7dg160/7g32/9fffdf7ff7fdffffd9g18/3fff7g13/b",
  "fffffdg35/bg21/7fbg11/7fff7g13/eg29/bfff7fbg17/6g52/ag23/bfffffefffedffffefcdg23/dfffd",
  "g13/bffbffbfffffbg11/dffeg17/efffffffdfffffbg23/efffefafffafffffffefffaf9fffbffdg17/bg",
  "17/dfffffbg22/dfffffeg17/efffffbfffbg13/efffffafffafffffeg11/bg19/bg15/bg19/eg741/eg56",
  "/effeg11/bffffffffaffaffbg11/bfffffbg17/eg184/bg17/bfffffbbg22/bg12/bffffbbg52/cg23/7f",
  "fff7ffffff57fff5efffffcdfffd7fff7feg11/ddg11/9fffdf9fffdfffffff3fffff3g17/dg10/55g148/"]

/-- Packed bitset 23 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask23 : Nat := sunMask% [
  "g18/bffffbg18/bg29/bfffb9g17/dg11/bg35/dg13/7ffeg11/e6g11/7g16/eg26/6fffff7g15/7f6g57/",
  "bfffffffdfffffffff9g16/efffffb9g10/bffffffffefffffdfffdg34/edg28/7g11/bfffffff7fffffbf",
  "ffbg26/dffbg11/7g212/bg17/9ffbdfffff9g34/bbg25/affbffffffffbffbffffffffcg178/bffffb3ff",
  "fb6ffff3g11/bbg10/eg47/bg31/7g162/7fffffffffefffffffdg22/7ffffffeg11/dg35/7g29/dg81/bg",
  "29/ag35/dg311/efffffffdfffdffffffeg22/dg11/dfffffffdfffcfdfffcg13/dg33/dg157/3ff7g37/7",
  "fff7ffffffdg19/7fff7g13/bfffffdfffff7g51/7fbfffff3fffff7fff7g47/7g13/2fffff6g52/3g12/b",
  "g26/77fdg11/dfffdfffffff5fff5g19/1g21/dg174/effffebfffaeffffbfffffffeg15/eg36/eg10/bg1",
  "9/eg750/bg47/effebg10/bbfffffffeg17/bfffbfbg17/eg173/bffffeffffbbffffbg12/ag22/bffffff",
  "bg94/afbfffbfdfffff7fff1fffffeg25/dfffdfffffffdfffdf5fffcfffffff2fffbf2g29/7ffffeg17/b",
  "ffffafbg15/dffffeag24/bg71/"]

/-- Packed bitset 24 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask24 : Nat := sunMask% [
  "ffffefffffff9fffec9fffbg19/bfffaf9fffecffffffdffffe9ffffe9fffbdffffaebffffedffffdbfffe",
  "g11/afffffffbfffaeffffffdfffffdffffd83g10/1ffffd8dffee7ffff798ffbd57fff577ffb703ffaea6",
  "ffe6efffec0bfff69ffffdf0ffae36fff611fffdabffafffffb75fffaff7ffff3bffbfffffffc8ffbfffff",
  "ffbfff3fffffffbfff7ecfffbcbfffbfd4ff7cddfffdf7ffff8fff3ff6fffeeeffbeffffbfffffbff4ff3f",
  "ffffffd5fffce6g22/aeff3cecfffd9cffbfd5ff7df7g10/7fffffddffff7fffffdfffff55ffff77ffff5f",
  "fffff7g10/7ffffffdffff55ffff5ffffff5ffff7ffffff7ffffdg11/5dg10/ddffff55ffff9g11/9fffec",
  "8fffadbfffffdffffcdffffdefffee8fffbcafffbeffffffcfffaefffffdcfffbecfffecg10/afffffffdf",
  "ffafffffff8fffbcffffef9fffag24/cfdfffdfffffffdffbdfdfffdg28/beffffbffdffbg14/effbffeff",
  "fffeffbfffffbffcffbffcfffffcfffffdg21/effff6cffffb7f9ff75g10/bffbff6efbff6ffeffaeffff3",
  "7fffffdfafffff9ff24fffffffaff2ffeffeff8ffaffffffffcff7ffcfffdf9ffbfffffffbfff7fffffff3",
  "fff6ebfffbf3fffb73fff36ffffff3fffa6ffff7ebfffag25/7fffefffffff7fff3fffffaf7fffafffff3f",
  "3fff6effffefffffff7fff7f93g22/3bffff18ff7457ff7f76ffe613ff6cffffeefeffee33fff6fffffff0",
  "ff6fffff7599fffffafffffafff777fffff7ffff19ff7dfcfffdddffff7fff7f93g10/1ffffef5ff6effff",
  "ff9fffbf55ff772affb673ff6e6fffefceffaf63ff26bdffbf54ff26fdg22/73ffbffbffbfbaff2effffff",
  "f8ffaf55ff7g13/3fffff1g11/1ffff6fffff76fffff5fffffaffffecfffff2ffffe9g10/e0ffff6ffffff",
  "7g10/65g11/4ffffeeg11/dfffffa3ff6g11/efafffefbbffbfbfff3fffff7f23ffaf23ff2g13/23ff2fff",
  "ffbf72ff2fffffff3fffff2fff2fffffaf76ffefffffffaaffafffffffaag22/dfff7ecfff6ffffff7fcff",
  "74fffffff7fff7c7ff6ce6ff6eccfffcf7ff77dffffdd5ff77eeffeedffffcefff6fffffe6feg10/dcg10/",
  "ddffffd5fffdeg17/7ffffeffffffd4fffcffffff6fffff55ff7de7ff7eccfffe47fff7dfffff4fff7644f",
  "f74f5fff466ff7ff6fff7d4g10/5dfffdffffffddffff55ff7dg289/3g17/7fffffbfffff2fffff7fff7f2",
  "fff7fffffffag11/3fff7fffffff3fffff3fff7f3fffff6g11/6fffffbfffffafffffefffffbg28/adffaf",
  "ffffffbafffeffffffaafffeedffecafffaecdffaeg12/c8fffff8fffcffffffbafffffbfffff8ffafffff",
  "fff8ffacfcffef88ffafffffffcfffefffffff9fffff8ffffffbffffbaffbffffffffeffefffffffabffff",
  "efffaf8bffafffffffeaffafefffeffbffffaaffafffffefdafffffbg16/8affafdfffffcg16/c0fffac3f",
  "ffb79fffbe5ffff56ffff62fffacffffe6ffffff4fffafffffbf6fffb6ffffffdffffc3fffbfffffbg13/0",
  "ffffceffffdcg11/9bg10/9fffecfdffbcffffffdcffbefdfffffbffbfffffafaaffaefdffae8bfffeffff",
  "ffdfffbf89ffecbffffebbffbfffffffd8ffaffbffbf88ffacfcffedddffbg163/bfffeeafffeebfffffbb",
  "g10/baffeeffffeeg12/abfffebfffffeeffeeabffeeffffffaefffffefffefeffeffbffffabffeeg18/9f",
  "ff6fffffff9ffffd1ffffd3ffff79ffffcffff753ffff61fff6c3fff66dfffeeffff66ffffff5fff761fff",
  "75ffffff3fff6fffffff5fffffffff7fbfff6fffffedffffff5fff7db3ff3g11/6f55ffff3fffb7ffffff5",
  "5fff73fffaf55ff6e3fff26ddffaefbff36ffffffd8ffaefffffff9g11/2ffafd6fffff7ff3fb8ffaeffff",
  "ff9fffbf55ff7fffffeg26/eg20/aeffffafffffeeffffeeffffbffeffaefeffag11/ag11/bffffffffeff",
  "aefeg160/bbg16/efffffbg17/bfffffebffffaaffffeeffffefffffbfffffeeffffbbffffbbffffafffff",
  "fafffffag11/affffeffffffeg10/cfff7fffffffdffffccdfffe7ffff7f9fffe55fff566fff6ffffff73f",
  "f77effffe47ff76ddffff51ffff51ff7571fff57fff7ff2fffe72fffff3ffff5fff7efcfffdd9ffff55ff7",
  "ffbg14/effdffecfbfffffcfffefdfffdfaffeef9ffeefbg11/bffeefffffffcffeeg13/effeffag11/bff",
  "ffffffedffffeg13/"]

/-- Packed bitset 25 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask25 : Nat := sunMask% [
  "ffffefffffff9fffec9fffbg19/bfffaf9fffecffffffdffffe9ffffe9fffbdffffaebffffedffffdbfffe",
  "g11/afffffffbfffaeffffffdfffffdffffd83g10/1ffffd8dffee7ffff798ffbd57fff577ffb703ffae26",
  "ffe6efffec0bfff69ffffdf0ffa636fff611fff5abffafffffb75fffaff7ffff3bffbfffffffc8ffbfffff",
  "ffbfff3fffffffbfff7e8fffbcbfffbfd4ff7cddfffdf7ffff8fff3ff6fffeeeffbeffffbfffffbff4ff3f",
  "ffffffd5fffce6g22/aeff3cecfffd9cffbfd5ff7df7g10/7fffffddffff7fffffdfffff55ffff77ffff5f",
  "fffff7g10/7ffffffdffff55ffff5ffffff5ffff7ffffff7ffffdg11/5dg10/ddffff55ffff9g11/9fffec",
  "8fffadbfffff9ffffcdffffdefffee8fffbcafffbeffffffcfffaefffffdcfffbecfffecg10/afffffffdf",
  "ffafffffff8fffbcffffef9fffag24/cfdfffdfffffffdffbdfdfffdg28/beffffbffdffbg14/effbffeff",
  "fffeffbfffffbffcffbffcfffffcfffffdg21/effff6cffffb7f9ff75g10/bffbff6efbff6ffeffaeffff3",
  "7fffffdfafffff9ff24fffffffaff2ffeffeff8ffaffffffffcff7ffcfffdf9ffbfffffffbfff7fffffff3",
  "fff6ebfffbf3fffb73fff36ffffff3fffa6ffff7ebfffag25/7fffefffffff7fff3fffffaf7fffafffff3f",
  "3fff6effffefffffff7fff7f93ff7g19/3bffff18ff7457ff7f76ffe613ff6cffffeefeffee33fff6fffff",
  "ff0ff6fffff7599fffffafffffafff777fffff7ff7f19ff7dfcfffdddffff7fff7f93g10/1ffffef5ff6ef",
  "fffff9fffbf55ff7722ffb673ff6e6fff6fceffaf63ff26bdffbf54ff26fdg22/73ffbffbffbf3aff2efff",
  "ffff8ffaf55ff7g13/3fffff1g11/1ffff6fffff72fffff5fffffaffffecfffff2ffff69g10/60ffff6fff",
  "fff7g10/65g11/4ffffeeg11/dfffffa3ff6g11/efafffefbbffbf3fff3fffff7f23ffaf23ff2g13/23ff2",
  "fffffbf72ff2fffffff3fffff2fff2fffffaf76ffefffffffaaffafffffffaag22/dfff7ec7ff6ffffff7f",
  "4ff74fffffff7fff7c7ff6ce6ff6eccfffcf7ff77dffffdd5ff77eeffeedffffcefff6fffffe6feg10/dcg",
  "10/ddffffd5fffdeg17/77ff7effffffd4fffcffffff6fffff55ff7d67ff76ccfffe47fff7dfffff4fff76",
  "44ff74f5fff466ff7ff6fff754g10/5dff7dffffffddffff55ff7dg289/3g17/7fffffbfffff2fffff7fff",
  "7f2fff7fffffffag11/3fff7fffffff3fff7f3fff7f3fffff6g11/6fffffbfffffafffffefffffbg28/adf",
  "fafffffffbafffeffffffaafffeedffecafffaecdffaeg12/c8fffff8fffcffffffbafffffbfffff8ffaff",
  "ffffff8ffacfcffef88ffafffffffcfffefffffff9fffff8ffffffbffffbaffbffffffffeffefffffffabf",
  "fffefffaf8bffafffffffeaffafefffeffbffffaaffafffffefdafffffbg16/8affafdfffffcg16/c0fffa",
  "c3fffb79fffbe5ffff52ffff62fffacffffe6ffffff4fffafffffbf6fffb6ffffffdffffc3fffbfffffbg1",
  "3/0ffffceffffdcg11/9bg10/9fffecfdffbcffffff9cffbefdffffbbffbfffffafaaffaefdffae8bfffef",
  "fffffdfffbf89ffecbffffebbffbfffffffd8ffaffbffbf88ffacfcffedddffbg163/bfffeeafffeebffff",
  "fbbg10/baffeeffffeeg12/abfffebfffffeeffeeabffeeffffffaefffffefffefeffeffbffffabffeeg18",
  "/9fff6fffffff9ffffd1ffffd3ffff79ffffcffff753ffff61fff6c3fff66dfffeeffff66ffffff5fff761",
  "fff75ffffff3fff6fffffff5fffffffff7f3fff6fffffedffffff5fff7db3ff3g11/6f55ffff3fffb7ffff",
  "ff55fff73fffaf55ff6e3fff26ddffaef3ff36ffffffd8ffaefffffff9g11/2ffaf56fffff7ff3fb8ffaef",
  "fffff9fffbf55ff7fffffeg26/eg20/aeffffafffffeeffffeeffffbffeffaefeffag11/ag11/bffffffff",
  "effaefeg160/bbg10/bfffffefffffbg17/bfffffabffffaaffffeeffffefffffbfffffeeffffbbffffbbf",
  "fffaffffffafffffag11/affffeffffffeg10/cfff7fffffffdffffccdfffe7ffff7f9fffe55fff566fff6",
  "ffffff73ff77effffe47ff76ddffff51ffff51ff7571fff57fff7ff2fffe72fffff3ffff5fff7efcfffdd9",
  "ffff55ff7ffbg14/effdffecfbfffffcfffefdfffdfaffeef9ffeefbg11/bffeefffffffcffeeg13/effef",
  "fag11/bffffffffedffffeg13/"]

/-- Packed bitset 26 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask26 : Nat := sunMask% [
  "ffffefffffffdfffff9g23/bfffff9fffeg13/9fffff9fffbg55/dfffffdg39/bff7g17/6ffeg20/6ffbff",
  "6g20/bffffffff7g17/eg10/bfffbg13/efffffbffffffdffffdg33/bfffffbffcffbg43/efffff9dffbfd",
  "dg22/dfffff7g11/77ffff7g23/7ffffffdffffdg24/7g34/5g180/dffbg35/bfffffbffdg23/efffffeff",
  "ffffffbffffffffcfffffcg154/bg15/6fbfffff3fffbfffff3fffffff3fffbg11/eg47/ag11/3g19/7fff",
  "7g145/dg35/57g16/7g23/55fffffdg23/7g23/dffff75g22/9g23/efffffdg17/efffff9g53/eg11/dfff",
  "ffeg17/affffffbffbfffff3fffff7f2fffafabffeg13/2fff2fffffbf7bff3g26/eg22/aag154/eg17/7g",
  "12/5g10/6fffffddg16/cfffffdfffff4fff7ff6ff7g14/efffff4g22/ddffff55ff7g314/bfffff3fffff",
  "7g17/eg23/7fffffbg23/6g23/bg28/ag12/bg10/bfffffedffefffffeg19/c8fffffcg17/bfffffag17/e",
  "ffef88ffag11/efffffffdfffff8g27/eg35/bfffffeg17/effbfffffbg17/affafdg29/bfffbfffffbg13",
  "/bfffafffffeg11/ag35/bg613/bfffbg11/6f7g18/7ffff3fffafffffef7fff6g11/bffffffffaffag23/",
  "bffefffff7g16/bfffbg11/eg71/bffeffafffffag38/eg215/eg10/eg11/eeg23/eg22/effffffeg10/cg",
  "17/cfffff7ffffff9ffff57ffff6g11/7fff7fffffff4fff7fddffff73fffff1ff7g14/2fffff2fffff3g1",
  "1/dffffd9ffff55g29/bg20/eg23/effffffffeffeg20/bg11/bg28/"]

/-- Packed bitset 27 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask27 : Nat := sunMask% [
  "ffffeg12/dg35/cg22/bdfffffefffffefffffdffffeg11/ag30/debg16/edffff7ffff7f9ffbf7ffff77f",
  "ffb7efffbeg28/af76fff6f9ffffefffffffffb7ffffeg19/eg15/bg12/eeg41/eefffeg10/bfffffbg12/",
  "eeeg28/eg36/dffff7g11/77ffff7g30/dg10/7ffffff5ffff7ffffff7g34/7g23/eg22/deffffeeffffcg",
  "24/effffeeffffcg71/cg16/bdfffffdg34/bfffffbg20/efffffeffbg14/cg33/eg10/b7fffff5g10/bff",
  "ffffeg10/eeg11/dg10/64g10/7fffffefffffbg18/dffffbg23/6effffff7fffb7ffff3fffffff7fffb7g",
  "36/7fffefffffff7fff7fffffafffffafffff3g11/efffffff7fff7g162/ef5g22/6ffff6fffffeffffffe",
  "eg11/dfffffffffefdg23/7g28/75g45/7g41/efffff6g17/6g37/bffeg20/bffbfffff3fffff7fffffeff",
  "bffbg23/bfffffafffffff7fffff7fff6ffffffffeffeg228/dfffffffcg21/efcfffcfdfffcfffffffeff",
  "fffeg33/dg319/7fffff7fff7fffff7g37/7fff7fffffff6g11/6g17/eg164/eg13/effffffbg20/eg17/e",
  "g13/efffffefffeffbffffeeffeffffffffafffffbg16/efffag24/eg10/b7ffffbffffff7fffff6ffffbg",
  "42/eg10/bg614/bffbg11/6f7fffff7fffb7fffffff7fff77fffaffdfffefffffffdfffeg16/befffffff9",
  "g11/6ffaffffffff7ff3g17/bg11/eg59/eeg10/bfffffaefeffag11/eg11/bg14/eg321/cg13/dg15/6g2",
  "5/dg11/5ff75f1fffdffff7ff2fffff2fffff7g23/5fffffbg23/bg15/dffffeeg35/eg13/effeg14/bg28",
  "/"]

/-- Packed bitset 28 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask28 : Nat := sunMask% [
  "g12/bffff9bffdg20/bff9bffff9fag11/affffffbfffb9g10/eefffffdfffffffffbfbfff9a8fffdg11/d",
  "g13/de7g10/75fdeeecfdff7fffe6fdfdff7fffff7ffdf7edfdfeefffefefffeeg18/76fff775fdf7g11/7",
  "f4ffeffffdg44/aefbfabffbbffdfffdfffff9fffdfdffffffafffefecffa8ffffffbffffbffffffaefffb",
  "fcfffceefdeg25/effdedg24/77ff7f75f7fffff7bfffffff77ffff3fffbg26/dffbfffffff3ff73ff5fff",
  "f7ff7fffffffff5fffffff7bg19/7ff77g13/bffdfcaffdfefffffffff9fffffbffeffffceffdfcfffdg26",
  "/effdfcfffffffffdg11/9fffff9g23/dg15/efbg17/bbffffffbfffbg18/bg11/bbg25/efbbg11/bfffff",
  "fffeg31/dffbffbfb3fffb7fff9f57ffb7f3ff9f9fffbfbbfff7fffffbbg18/bfff75ffffff7g14/df5g15",
  "/dfdg24/3ffbff3ffbfb7ffbb2ffff3fffffff3ffbb3g10/eg25/7fffefffffff7fffffffffa6ffffaag16",
  "/eg157/e7g11/efdfef5fdfffffffffdfdffffffff6ffff6effffe6ffdffeeg11/dfdfffffffffdg10/eff",
  "dfffffffff7fff7f7g13/dfffffffff5fdg17/9f8fffffffffbfafffbg11/9g29/9f9g11/cfff9fbfffdff",
  "fffffafffff8g29/dg307/cfffafffbfffbfbg11/baffffffdbffffffcffa8ffffffbffbb9fffffff8ffa8",
  "fcfbf8feffeffaffbbfafbeag29/dg156/3bff7ff5g11/bg10/7ffff5f9fffd3g10/dg18/b3ff77ffffff7",
  "7fffffbfffffdfffdg31/7f7ffffffffbffbffbffffffbfbaffbfbbff3ff77affba7bfffffbfffeg26/3f7",
  "77bfffffe6f76ff2f3fff6ffe7g25/7f7g26/3bffbffbfbbg10/bf5fdfdfdffff7ffffffdffffffbdfdfdf",
  "ffffff5f7f5fffffffffdfffbf3bff1fdb5f3ff3g37/b8fbfebffbfffbfbbg13/efffecaffffeffffeffff",
  "faeg18/efffeeeefbfeg13/cfbacfbfbg44/bcf9febffbaefffbbffffbfdbffbbebff9fdbfffeffcg29/cf",
  "dfdfffdffffffaffeffecfffdbg12/dg300/eg11/77f7fe3fffffbbfbfef9f1g13/4fdfdfdfffffffdfffd",
  "ffffffbg11/2ff5fcfffbfef6f5fff6fffefefffffffdg23/5g159/8f36ffffffffbfbbbfffffffff3f7ff",
  "ffaffdfffeffff6ffdfffbg19/bf726fcfbfafffffffef7a3fffffffff33g20/df77g14/bfbfbg10/eeg34",
  "/eg11/bbfffffffaffaffefbfaffffeffafbfbfbffbbg13/eg172/bfffffeefbfbg18/affbfbaffffbefff",
  "ffeefffbffffffbffbfffffffffeffffaefbfbeffffffffbfbfffbfbg12/eg20/7g19/afbfbfbf9g13/df6",
  "fffffffffd7g14/df9fdfffffffcfff8f4f5f4f7f57ff2fffbf2fbg19/dfffffff7f57feg11/baf9efbff9",
  "fafbfbebfffffffffbfdffffe8fffffffffdg14/bffdg20/eefdeffag11/bg28/"]

/-- Packed bitset 29 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask29 : Nat := sunMask% [
  "g12/bffff9bff9g20/bff9bfbff9fag11/affffffbfffb9g10/eefffffdfffffffffbfbfff9a8fffdg11/d",
  "g13/de7g10/75fdeeecfdff7fffe6fdfdff7fffff7ffdf7edfdfe6fffefefffeeg18/76fff775fdf7g11/7",
  "f4ffeffffdg44/aefbfabffbbffdfffdfffff9fffdfdffffffafffefecffa8ffffffbffffbffffffaefffb",
  "fcfffceefdeg25/effdedg24/77f77f75f7fffff7bfffffff77f77f3fffbg11/7g14/dffbfffffff3ff73f",
  "f5f7ff7ff7fffffffff5fffffff73g19/7ff77g13/bffdfcaff9fefffffffff9fffffbffeffffceffdfcbf",
  "fdg26/effdfcfffffffffdg11/9fffff9g23/dg15/efbg11/bfffffbbffffbfbfffbg18/bg11/bbg25/efb",
  "bg11/bffffffffeg28/7ffdff3ffbfb3fffb7fff9f57ffb7f3ff9f9fffbfb3fff7fffffbbg18/bfff75fff",
  "fff7g14/df5g15/dfdffffff7g17/3ffbff3ffbfb3ffbb2ffff3fffffff3ffbb3ffffffbfffeg25/7fffef",
  "ffffff7fffffffffa6ffffa2g16/eg11/7g145/e7g11/efdfef5fdfffffffffdfdffffffff6ffff6effffe",
  "6ffdffeeg11/dfdfffffffffdg10/effdfffffffff7fff7f7g13/dfffffffff5fdg17/9f8fffffffffbfaf",
  "ffbg11/9g29/9f9g11/cfff9fbfffdfffffffafffff8g29/dg307/cfffafffbfffbfbg11/baffffffdbfff",
  "fffcffa8ffffffbffbb9fffffff8ffa8fcfbf8feffeffaffbbfafbeag29/dg156/33ff7ff5g11/bg10/7ff",
  "ff5f9fffd3g10/dg18/b3ff77ffffff77fffffbfffffdfffdg31/7f7ffffffffbff3ffbffffffbfbaffbfb",
  "bff3ff77affba7bffbffbfffeg25/b3f777bfffffe6f76ff2f3fff6ffe7g25/7f7g26/3bffbffbfbbg10/b",
  "f5fdfdfd3fff7ffffffdffffffbdfdfdfffffff1f7f5fffffff7fdfffbf3bff1fdb5f3ff3g37/b8fbfebff",
  "bfffbfbbg13/efffecaffffeffffefffffaeg18/efffeeeefbfeg13/8fbacfbfbg44/bcf9febffbaefffbb",
  "ffffbfdbffbbebff9fdbfffeffcg29/cfdfdfffdffffffaffeffecfffdbg12/dg300/eff7ffffffff77f7f",
  "e3fffffbbfbfef1f1g13/4fdfdfdfffffffdfffdffffffbg11/2ff5f4fffbfef6f5fff6f7f6fafffffffdg",
  "23/5g159/8f36ffff7fffbfbbbfffffffff3f7ffffaffdfffeffff6ffdfffbg19/bf726fcfbfafffffffaf",
  "7a3fffffffbf33g20/df77g14/bfbfbg10/eeg34/eg11/bbfffffffaffaffefbfaffffeffafbfbfbffbbg1",
  "3/eg172/bfffffeefbfbg18/affbfbaffffbafffffeefffbffffffbffbfffffffffeffffaefbfbefffffff",
  "fbfbfffbfbg12/eg20/7g19/afbfbfbf9g13/df6fffffffff57g14/df9fdfffffff8fff8f4f5f4f7f57ff2",
  "fffbf2fbg19/dfffffff7f57feg11/baf9efbff9fafbfbebfffffffffbfdffffe8ffffffbffdg14/bffdg2",
  "0/eefdeffag11/bg28/"]

/-- Packed bitset 30 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask30 : Nat := sunMask% [
  "g17/bbg23/bff9fffffffbg11/bffffffbfffb9g17/dg15/9fffffdg11/dg13/deg12/7ffefefffffffffe",
  "6ffffff7g11/effffeefffeg25/76ffff77g15/7f6g55/bfffffbbffffffdfffffdfffdfdg10/eg26/efff",
  "ffefffdfefdeg28/dfdg28/7g11/bfffffff7fffffbfffbg37/bfffbfffffff7ff7g17/7g20/7fff7g160/",
  "bg25/bfffbg30/bbg25/efbbg11/bffffffffeg178/3ffbfb7ffbb2ffff3fffffffbfffbbg10/eg25/7g21",
  "/ag196/dfffffdg11/dg14/effffe6ffdfffeg13/dg20/effdfffffffff7g19/dg11/dg17/9fbg15/bg11/",
  "9g29/9fbg29/ag35/dg311/efffffffffbg12/affffffdg10/a8ffffffbffbb9g10/bafffbf9g10/bbfffb",
  "g31/dg157/bff7g30/dfbfffd7g10/dg18/b3fff7ffffff77fffffbg65/bffeffbffbff7fff7fffbbg11/e",
  "g26/3ff77fffffffef7eff2f3fff6g29/7g37/bbg10/bfdfffffdffff7g16/dfdfffffff7fff5fffffffff",
  "dfffffffff3fdfff3g41/bg11/bffbg13/efffefag15/ag25/eeg17/eg57/ebffbaefffbbffffbfffffbg1",
  "2/eg32/eg14/ag833/bbfffffffaffbffefbffffffeffbfbfbfbg17/eg178/effbfbg18/affbffeffffbeg",
  "10/bffffffbffbg29/bfbfffbg14/eg40/afbfffbfbg13/dfefffffffffdg17/dfdfffffffefff8f6fffdf",
  "ff7fff2fffbf2g29/7fdffeg17/bff9fffbfbg11/bg17/dg14/bffdg21/eg17/bg28/"]

/-- Packed bitset 31 in the quad geo8r08pos x certificate. -/
noncomputable def certificateQuadGeo8R08PosXMask31 : Nat := sunMask% [
  "g17/9g35/ag22/b9g17/dg11/bffffag30/deg11/77ffffeg10/7fdffff7fffff7ffff7effffeg30/76fff",
  "7fdg15/7f4ffeg59/bg32/eg35/eg32/eg25/7g23/7fffff7g41/7g11/7g41/7g23/eg23/efffffeffffcg",
  "30/effffcg88/bffffffbg34/bbg25/effbg20/eg44/b7fffff5ffff7ffffffbfffffbg34/75g41/dg36/7",
  "fffb3ffff3fffffff7fffb3g36/7fffefffffff7fffffffffafffffag17/eg174/ef5g11/dg15/7effffef",
  "fffffeeg11/dg11/dg10/eg12/7g29/5g21/9g11/bg47/bg11/cg17/ag35/dg307/dg11/bg14/affffffdg",
  "22/b9fffffff8ffa8fdfff8feffeffaffbbg35/dg156/7fff7ff5g22/7ffff7fdg15/dg19/7fff7ffffff7",
  "g12/dg59/bfffffbffbff7ff77fffff7g37/3ff77fffffff6ff6ff2fffff6ffeg188/bg11/bffbg13/efff",
  "eg17/eg44/cffaffbg56/bfffffbg26/eg44/bg626/bff6ffffffffbffbbg11/7ffffaffdg11/dg29/dfff",
  "bfffffffeffa3g10/3g20/dff7g18/bg46/eg11/bbfffffffeffag11/effffffbffffbg14/eg207/bfffff",
  "bg31/efffffffffbg11/bg65/bf9g15/7g25/dg11/dfff9f5fff5ffff7ff2fffbf2g29/7ff7feg12/bg11/",
  "bg71/efffffag11/bg28/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R08PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R08PosXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R08PosXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R08PosXMask3
private noncomputable def m2c0 : Nat := certificateQuadGeo8R08PosXMask4
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R08PosXMask5
private noncomputable def m5 : Nat := (sunMask% ["g4320/"])
private noncomputable def m6 : Nat := certificateQuadGeo8R08PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R08PosXMask7
private noncomputable def m7c0 : Nat := certificateQuadGeo8R08PosXMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R08PosXMask9
private noncomputable def m9 : Nat := (sunMask% ["g4320/"])
private noncomputable def m10 : Nat := (sunMask% ["g4320/"])
private noncomputable def m11 : Nat := certificateQuadGeo8R08PosXMask10
private noncomputable def m12 : Nat := (sunMask% ["g4320/"])
private noncomputable def m13 : Nat := certificateQuadGeo8R08PosXMask11
private noncomputable def m14 : Nat := certificateQuadGeo8R08PosXMask12
private noncomputable def m15 : Nat := certificateQuadGeo8R08PosXMask13
private noncomputable def m16 : Nat := certificateQuadGeo8R08PosXMask14
private noncomputable def m17 : Nat := certificateQuadGeo8R08PosXMask15
private noncomputable def m18 : Nat := (sunMask% ["g4320/"])
private noncomputable def m19 : Nat := (sunMask% ["g4320/"])
private noncomputable def m20 : Nat := certificateQuadGeo8R08PosXMask16
private noncomputable def m20c0 : Nat := certificateQuadGeo8R08PosXMask17
private noncomputable def m20c450 : Nat := certificateQuadGeo8R08PosXMask18
private noncomputable def m21 : Nat := certificateQuadGeo8R08PosXMask19
private noncomputable def m22 : Nat := certificateQuadGeo8R08PosXMask20
private noncomputable def m23 : Nat := certificateQuadGeo8R08PosXMask21
private noncomputable def m24 : Nat := certificateQuadGeo8R08PosXMask22
private noncomputable def m25 : Nat := certificateQuadGeo8R08PosXMask23
private noncomputable def m26 : Nat := (sunMask% ["g4320/"])
private noncomputable def m27 : Nat := certificateQuadGeo8R08PosXMask24
private noncomputable def m27c0 : Nat := certificateQuadGeo8R08PosXMask25
private noncomputable def m28 : Nat := certificateQuadGeo8R08PosXMask26
private noncomputable def m29 : Nat := (sunMask% ["g4320/"])
private noncomputable def m30 : Nat := (sunMask% ["g4320/"])
private noncomputable def m31 : Nat := certificateQuadGeo8R08PosXMask27
private noncomputable def m32 : Nat := certificateQuadGeo8R08PosXMask28
private noncomputable def m32c0 : Nat := certificateQuadGeo8R08PosXMask29
private noncomputable def m33 : Nat := certificateQuadGeo8R08PosXMask30
private noncomputable def m34 : Nat := (sunMask% ["g4320/"])
private noncomputable def m35 : Nat := certificateQuadGeo8R08PosXMask31
private noncomputable def m36 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 43541, 52553, 78790, 78805, 78835, 78876, 314900, 66910, 100706, 43585, 252743, 78940, 332,
    78944, 104062, 260708, 260683, 37607, 127357, 266461, 37582, 551, 78902, 52698, 79087, 38904,
    79039, 107847, 79120, 79201, 79216, 199480, 79324, 79347, 37797, 79373, 331044, 79253, 79269,
    103166, 150317, 43885, 317000, 79526, 236296, 94541, 49386, 10811, 208130, 312139, 44006,
    79785, 271362, 312813, 370648, 186664, 79388, 220370, 43662, 266388, 79494, 198326, 199698,
    70240, 79418, 27427, 79814, 79834, 1062, 11282, 243572, 39044, 165973, 80117, 199682, 63714,
    79753, 79769, 95047, 80015, 27831, 80026, 11338, 147143, 80249, 43962, 35145, 312843, 189134,
    80152, 11394, 70502, 35274, 79993, 12098, 300295, 80563, 287970, 80101, 80581, 80380, 27691,
    299138, 39518, 240987, 64871, 163780, 44781, 142820, 80345, 12326, 54068, 125761, 266472,
    281634, 79958, 79983, 10940, 95377, 101601, 43950, 104622, 80461, 136414, 95016, 70625,
    158955, 11124, 80522, 115764, 11412, 61815, 53918, 44065, 268136, 147240, 80431, 163761,
    161490, 28561, 80447, 187054, 35833, 80550, 322468, 54107, 81017, 116140, 268116, 38008,
    325018, 46762, 80764, 80778, 81808, 30840, 81162, 81190, 81882, 217949, 49182, 320631, 188327,
    84367, 50035, 81322, 95889, 81459, 80821, 116769, 208276, 302538, 81497, 81519, 13372, 80890,
    82473, 107377, 239640, 220824, 80480, 2308, 36050, 80906, 243330, 82804, 36071, 80918, 116056,
    299163, 330338, 96215, 81689, 195378, 217655, 81711, 80675, 197469, 236722, 81065, 81087,
    101137, 303905, 242001, 81094, 81110, 80799, 123560, 266945, 82857, 81136, 81174, 109515,
    253905, 71654, 255620, 222806, 81984, 113048, 46168, 82911, 82005, 82956, 67393, 14899, 82163,
    81388, 82187, 103665, 82201, 164455, 71404, 233649, 319454, 82287, 83020, 236609, 312884,
    128663, 82409, 110062, 83040, 140145, 268563, 243803, 48358, 81475, 17819, 80844, 81530,
    80867, 301617, 73130, 211908, 81589, 83360, 309015, 73450, 118041, 84684, 82633, 73616, 82661,
    259270, 82684, 218367, 221415, 152604, 65617, 82710, 3507, 126334, 85263, 83936, 85292,
    254657, 82767, 16115, 110340, 67615, 82796, 244189, 84181, 252987, 116607, 1854, 81638, 81663,
    97374, 81728, 81753, 80803, 71132, 96317, 104658, 116244, 72901, 187100, 371387, 82042, 96402,
    82159, 201092, 261186, 84394, 71386, 82240, 198577, 340891, 169956, 239705, 82581, 241070,
    143281, 82595, 55752, 84592, 178299, 84613, 83418, 181405, 82611, 181417, 83525, 152478,
    84739, 278187, 40999, 137272, 144007, 16875, 105565, 36491, 84773, 187801, 84812, 273442,
    113236, 107154, 309073, 294622, 312202, 55156, 50193, 83651, 84975, 304891, 160999, 83685,
    189884, 286235, 259753, 85017, 252902, 31559, 236926, 83808, 14596, 181121, 83840, 322642,
    83887, 83900, 131262, 230011, 83925, 55400, 40435, 17453, 190317, 123821, 17470, 84005,
    212417, 226530, 85328, 41284, 84147, 260099, 144555, 85482, 31918, 200715, 17700, 193851,
    350923, 262296, 67618, 97291, 85605, 82825, 12825, 116231, 243729, 82924, 82026, 61874,
    308962, 82943, 68664, 13938, 160839, 136738, 49803, 82460, 348075, 222996, 4235, 83513, 85669,
    40934, 55057, 55073, 185996, 5442, 164281, 36558, 201282, 74547, 84857, 84880, 255799, 83625,
    41128, 49194, 177281, 83637, 369358, 209255, 4729, 278029, 46514, 261671, 181080, 83706,
    198174, 85786, 47010, 300691, 132315, 190453, 83760, 200583, 85093, 85119, 321451, 164702,
    83824, 55308]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [85161, 85178, 325199, 153441, 152866, 56475, 85235, 291624, 85305, 85318, 65279, 293547, 84064,
    206155, 110360, 84170, 250596, 47158, 85493, 105236, 30651, 85577, 267208, 84300, 186071,
    84330, 39978, 112434, 169278, 84716, 84734, 262093, 72496, 16880, 31339, 84847, 367388, 84934,
    85743, 280536, 220184, 83744, 218425, 179608, 68767, 85034, 85059, 55330, 181709, 85369,
    199960, 40456, 46683, 273629, 98347, 3609, 131447, 56225, 84208, 85536, 181209, 279437, 84260,
    334610, 164807, 86220, 250957, 262626, 86230, 86250, 86294, 197802, 288466, 198846, 322046,
    86339, 237253, 419721, 182037, 237305, 133108, 322919, 127150, 417028, 171585, 410049, 327541,
    86442, 310574, 86463, 268891, 432045, 248081, 396779, 201773, 230350, 295485, 396605, 319627,
    421603, 244621, 182182, 86499, 105997, 133320, 423106, 240830, 86576, 86607, 86633, 86704,
    133409, 86720, 401067, 295634, 86751, 415963, 19208, 148136, 86803, 218833, 397845, 331899,
    309512, 274363, 337483, 404200, 413133, 86965, 86998, 87014, 295768, 367476, 305492, 133563,
    348980, 357983, 213576, 87059, 182385, 413166, 327597, 87088, 305582, 145700, 87109, 57208,
    19710, 87129, 87151, 87161, 349032, 138008, 332008, 188706, 126527, 295898, 202281, 19895,
    87253, 295961, 87289, 295981, 333856, 223969, 344765, 213745, 408808, 398791, 87372, 87379,
    87395, 139694, 87413, 251385, 87449, 87466, 309636, 221698, 20211, 350515, 335101, 87498,
    429851, 171915, 57579, 230779, 111464, 395944, 358130, 87626, 87644, 194699, 20395, 354867,
    242570, 383305, 87737, 88016, 88044, 88053, 88095, 88102, 88134, 88153, 343965, 88170, 293709,
    119206, 88186, 108561, 88195, 88211, 110679, 389959, 338465, 58071, 88271, 433132, 412099,
    409702, 401255, 88323, 58157, 88346, 178463, 187893, 75305, 75321, 88374, 41710, 183205,
    398884, 88435, 32776, 88454, 7390, 88505, 21214, 432167, 88547, 119641, 345091, 422210,
    178495, 58318, 88681, 58332, 391761, 231400, 263912, 21502, 88736, 88783, 254424, 345179,
    58487, 289111, 427556, 361287, 254835, 313814, 361710, 382053, 179718, 431873, 207390, 359431,
    7913, 67982, 7926, 361722, 186792, 88954, 406829, 88998, 89022, 89045, 312513, 99115, 271865,
    231649, 214699, 345331, 372959, 382804, 154766, 58985, 89194, 89215, 89226, 89276, 154897,
    183714, 89308, 395367, 165226, 214852, 89385, 124230, 89398, 59106, 222142, 89443, 89471,
    89491, 395818, 89504, 89529, 283702, 245741, 421762, 89551, 257219, 33396, 89578, 89590,
    162644, 89619, 89642, 120248, 432178, 357040, 336340, 297102, 173721, 215419, 90213, 382202,
    90230, 90245, 418939, 90259, 429825, 399122, 90281, 90293, 120780, 316638, 90339, 76532,
    90361, 276056, 243052, 419822, 369986, 76608, 90432, 347462, 402334, 120865, 90518, 302238,
    394881, 428280, 427053, 307074, 90591, 23607, 90675, 174150, 90709, 99691, 427319, 90764,
    249942, 219517, 385394, 184466, 90825, 90860, 328768, 264723, 90911, 90953, 373176, 91020,
    91027, 91055, 276493, 91087, 371768, 400738, 232235, 91119, 91130, 91146, 178694, 60312,
    91200, 91260, 121383, 399227, 184824, 187980, 91292, 225533, 425229, 156450, 99854, 232397,
    246377, 227543, 91328, 91352, 91376, 364951, 249242, 169078, 99915, 367053, 364051, 314338,
    91461, 276740, 386231, 91497, 184898, 77173, 297741, 91516, 216210, 91532, 314370, 77299,
    403004, 77349, 91573, 276830, 91632, 24546, 91683, 404626, 238648, 278785, 92225, 326251,
    403793, 397689, 420196, 286590, 92303, 277128, 403097, 92307, 398459, 92358, 92435, 255512,
    403883]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [122173, 360267, 308184, 366580, 252415, 260512, 432021, 388861, 160332, 165630, 292098, 139757,
    142592, 25478, 255311, 92576, 92592, 279760, 265608, 92611, 333380, 92720, 315509, 92736,
    301453, 92781, 185341, 400109, 92812, 249425, 92864, 169120, 92905, 92924, 359128, 388116,
    366869, 162934, 322177, 48011, 420854, 422482, 381326, 291229, 157284, 34077, 93008, 383221,
    93030, 111198, 320551, 93061, 350870, 314738, 157384, 93158, 93177, 93200, 93241, 400244,
    417390, 319199, 427697, 93295, 122622, 412702, 122677, 93337, 93353, 93365, 93385, 308664,
    248186, 93445, 217219, 239332, 93514, 135908, 26145, 93558, 93571, 326350, 373437, 150229,
    387081, 93637, 93686, 93706, 372154, 372429, 93717, 26245, 337128, 66295, 239412, 220068,
    61492, 127246, 185639, 26497, 93776, 93793, 93820, 93834, 298872]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2c0 : List Nat :=
  [53385, 100613, 195201, 34326, 100649, 34387, 157771, 93973, 34414, 83, 48217, 127250, 93930,
    129, 66919, 243480, 43609, 161387, 94006, 10274, 34751, 100656, 275, 45726, 34796, 94288,
    38937, 125475, 100789, 94060, 111508, 94076, 108344, 10465, 69731, 10164, 37650, 38787, 94230,
    34959, 104076, 46035, 94240, 63166, 69676, 26716, 10263, 391, 199368, 69950, 70009, 199197,
    66346, 44639, 104124, 217533, 94154, 259173, 279563, 79010, 375415, 124452, 94406, 112101,
    52679, 150801, 109450, 112184, 70395, 35809, 94560, 94505, 49338, 94730, 368297, 104393,
    236080, 103249, 79341, 94613, 70052, 316913, 53872, 104374, 112255, 94828, 208705, 388267,
    100928, 48857, 229284, 34872, 104528, 94655, 95201, 64743, 103307, 104271, 63614, 79693,
    79697, 44032, 101094, 35160, 205665, 103094, 94947, 70046, 37736, 70591, 64663, 70960, 101580,
    39545, 70861, 95557, 52906, 161361, 95436, 1001, 104555, 147159, 196013, 35860, 95481, 1761,
    49971, 271396, 104282, 97304, 95196, 1504, 101065, 95142, 79937, 101018, 28391, 95522, 104107,
    95686, 320072, 64753, 44026, 35187, 40538, 95338, 44048, 35130, 199778, 272173, 104586,
    228159, 46286, 314964, 43008, 312945, 101729, 104860, 104892, 377886, 2270, 67015, 108030,
    95916, 65347, 105030, 163241, 239729, 142408, 385186, 348695, 272091, 104748, 52856, 101203,
    321880, 95365, 79621, 151037, 198636, 11524, 260861, 271387, 112377, 101244, 105292, 105317,
    12619, 205895, 116608, 104633, 180516, 112592, 243621, 392638, 61870, 71176, 284814, 30861,
    180490, 209060, 101321, 151119, 293611, 185860, 38024, 372194, 279320, 185913, 95856, 235485,
    40111, 28981, 148996, 39785, 303185, 81552, 50735, 111632, 83400, 40868, 300338, 212536,
    170388, 255764, 3250, 170946, 372519, 181491, 102195, 105081, 98088, 317470, 17149, 177973,
    169291, 83736, 309184, 85796, 261761, 262177, 186598, 110300, 17313, 102291, 83957, 166455,
    125005, 29222, 325812, 102323, 105827, 137669, 350481, 226725, 295018, 249604, 262281, 44741,
    39525, 310433, 101592, 43750, 167021, 30748, 96163, 254893, 28756, 143053, 271495, 125726,
    104681, 95771, 109689, 226795, 163122, 104905, 200221, 104940, 168536, 124664, 53017, 304071,
    96630, 169984, 268669, 96793, 338119, 105007, 317681, 65079, 73473, 196205, 105513, 164618,
    292328, 137292, 278206, 15254, 116976, 110167, 262116, 143986, 113209, 260303, 180706, 105606,
    15389, 105628, 41076, 229557, 31422, 110191, 175966, 209243, 249524, 4568, 105653, 4653,
    159420, 17046, 255946, 250489, 64224, 111615, 113349, 113365, 178319, 244337, 84981, 105699,
    105100, 38414, 105107, 108452, 152738, 282248, 17240, 62371, 149303, 56101, 187131, 271661,
    178202, 102256, 351021, 98284, 261821, 123843, 190551, 294728, 211179, 105804, 317815, 132657,
    123899, 69256, 63657, 84141, 96089, 85456, 97174, 113541, 131495, 43341, 240522, 153604,
    166068, 97232, 97251, 273294, 396766, 242468, 182080, 196821, 86400, 105865, 392723, 230358,
    148066, 113900, 288587, 206882, 268954, 106048, 106086, 254736, 242963, 237555, 432606,
    271032, 106122, 149597, 38580, 87024, 244895, 234183, 102478, 305739, 207000, 106195, 148824,
    373634, 106217, 303365, 296079, 383824, 432192, 6876, 283226, 87727, 416407, 154126, 106256,
    106309, 75269, 67768, 88357, 355888, 414225, 110741, 387345, 183343, 347015, 428013, 183578,
    368734, 99094, 186809, 214718, 99130, 99185, 389623, 249850, 231854, 106556, 426662, 106575,
    108653, 99599, 393966, 99672, 102823, 184416, 297373, 360120, 156143, 397226, 203757, 423393]
private theorem eq2c0 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, 3, 3) (0, 1, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [186574, 321815, 99749, 111084, 102851, 99766, 102879, 166712, 412935, 430587, 235203, 77229,
    77399, 193305, 333309, 325644, 371960, 373742, 382497, 279744, 413373, 405245, 122413, 122423,
    359099, 298289, 234728, 100249, 402473, 382522, 375822, 106854, 185552, 106905, 111253,
    383441, 240362, 401965, 106934, 122981, 279197, 337139, 106947]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, 3, 3) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, 3, 3) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [9938]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [93896, 34306, 48161, 10013, 94272, 65, 260702, 112234, 269857, 45740, 69876, 123058, 10773,
    157796, 147105, 34920, 300286, 106975, 66335, 107109, 10740, 124500, 10333, 743, 139956,
    78816, 107091, 94576, 107187, 49967, 107123, 101749, 95782, 139342, 80496, 158942, 348596,
    107142, 97567, 116340, 151160, 97846, 218392, 273229, 17277, 218129, 68778, 68363, 45953,
    70776, 12237, 300562, 107976, 124619, 97420, 166018, 164015, 40009, 40041, 108933, 95884,
    335533, 97811, 299294, 3114, 117702, 162012, 179582, 370733, 109958, 124776, 103861, 49848,
    118297, 113791, 260602, 106460, 384002, 107653, 107669, 99626, 410439, 398126, 121197, 91152,
    107756]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [9938]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [43565, 10013, 315677, 43573, 93953, 94272, 217460, 53425, 66335, 107811, 157796, 139342, 38812,
    340525, 106975, 147105, 104324, 103133, 140318, 78816, 70136, 101001, 11066, 69807, 69876,
    11234, 317028, 35855, 27967, 107123, 100826, 242099, 115390, 107091, 656, 45366, 107109,
    35417, 101537, 107976, 136290, 95782, 208123, 109274, 107795, 109312, 266849, 12237, 150878,
    266606, 325685, 80963, 325770, 223563, 73634, 17277, 68363, 104353, 80087, 43913, 70776,
    299326, 95355, 97329, 12000, 71011, 44792, 107142, 101125, 286909, 210973, 97410, 104842,
    164015, 107331, 40041, 16413, 81420, 95884, 142263, 170010, 97811, 130779, 299294, 188477,
    107475, 105017, 111648, 4413, 15539, 48938, 110211, 247212, 63450, 273229, 218129, 164399,
    56487, 109958, 109063, 118297, 113791, 18900, 221259, 374285, 422139, 230649, 372023, 58240,
    245534, 378317, 260602, 411478, 110895, 106460, 249889, 276018, 121197, 400220, 398593,
    324782, 424745, 107756]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [93900, 53385, 93919, 83, 157745, 93930, 94170, 94006, 243480, 94076, 27070, 94399, 111508,
    94272, 139342, 108276, 161387, 125475, 10114, 275, 94042, 69953, 10333, 69375, 94024, 70212,
    69950, 94102, 108344, 38843, 305, 94288, 269857, 94240, 10263, 26855, 49508, 26716, 70009,
    279563, 94230, 10465, 94133, 94467, 94154, 277857, 45953, 10740, 94505, 147105, 208160, 10773,
    94655, 388267, 94560, 10625, 123058, 160703, 49338, 94793, 139956, 95201, 94828, 95066, 64743,
    150360, 300286, 54013, 11742, 94406, 94556, 103249, 70042, 34872, 376010, 103307, 48857,
    95289, 63166, 94947, 37736, 94613, 1758, 63614, 147186, 71061, 70960, 300562, 68475, 103284,
    95481, 95225, 95142, 107976, 101092, 44094, 95108, 95354, 95125, 44048, 79937, 39545, 70545,
    158942, 95436, 286951, 343368, 95855, 206212, 35847, 95338, 95196, 1522, 95365, 95532, 30861,
    123599, 95750, 71805, 201057, 116340, 2229, 177394, 292369, 109740, 96575, 36344, 142280,
    12590, 113168, 83721, 98234, 190483, 118143, 279408, 380274, 98324, 55508, 36835, 16284,
    287007, 330004, 70694, 97304, 95493, 95642, 1648, 151037, 101630, 2408, 223141, 95705, 112934,
    272567, 220473, 96259, 200926, 101729, 95712, 250218, 166018, 261520, 71212, 97493, 209060,
    67132, 97513, 74305, 164015, 95765, 97567, 46846, 82111, 161896, 199873, 95804, 101389, 82217,
    95818, 112462, 185913, 95856, 95884, 376125, 161826, 97811, 248283, 73424, 262049, 194164,
    116937, 176146, 130779, 300338, 3114, 97999, 117702, 201342, 142408, 96950, 45567, 17149,
    188548, 255846, 144213, 158826, 63458, 98169, 98182, 198756, 17277, 149303, 319411, 96031,
    29128, 96998, 175840, 15955, 303211, 166424, 98284, 218479, 220861, 4955, 115181, 338199,
    44339, 273269, 362196, 56247, 30664, 193858, 45603, 98405, 97270, 97333, 95664, 104107,
    142115, 95686, 189635, 116069, 2430, 104632, 96202, 29431, 112594, 243621, 139073, 206289,
    97420, 13559, 96246, 201592, 143053, 97459, 13595, 97487, 67111, 271556, 97583, 178954,
    198683, 239780, 96458, 108933, 2270, 72032, 13256, 116741, 66504, 39785, 335578, 139423,
    304071, 40139, 294103, 110085, 96630, 82492, 169986, 97829, 268669, 147726, 48546, 407617,
    74384, 65079, 139454, 110150, 282684, 96890, 72438, 270183, 105513, 163578, 164618, 170360,
    98028, 300514, 243875, 105548, 73634, 82644, 73654, 4334, 239729, 96928, 85745, 385186, 55960,
    144178, 294875, 273229, 44334, 179582, 108091, 304571, 197712, 83799, 365478, 282248, 261761,
    98192, 222687, 187131, 299575, 97024, 117170, 153486, 83957, 47097, 244139, 176968, 211026,
    97109, 261840, 51172, 370700, 97167, 98378, 54734, 96089, 85456, 3627, 284921, 147573, 18175,
    131495, 49848, 43341, 97206, 84276, 165900, 97231, 97232, 396766, 311252, 392935, 420481,
    274002, 392257, 288481, 409634, 300814, 56695, 392723, 248995, 98675, 372589, 422139, 352325,
    213656, 358001, 373953, 188725, 118618, 98773, 133722, 400196, 230649, 114202, 211247, 299629,
    224107, 98800, 331106, 332134, 98826, 230758, 327719, 98858, 392297, 404285, 431174, 391470,
    191411, 194671, 191431, 6868, 283226, 98890, 88074, 429423, 423880, 99045, 344002, 395290,
    390039, 378319, 165091, 363058, 88877, 99062, 416135, 99130, 154820, 196987, 165182, 390097,
    89334, 391796, 99247, 347213, 203310, 372447, 278521, 99477, 372057, 283966, 241649, 99558,
    184205, 99599, 90568, 99626, 9083, 375373, 168120, 90740, 347639, 99705, 107708, 99717, 99749,
    187387, 121197, 204082, 368079, 156339]
private theorem eq7c0 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, 1, 1) (0, 1, 1) c7c0
  = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat :=
  [342484, 340339, 234728, 406350, 432363, 100236, 100249, 308407, 386008, 424745, 287192, 48022,
    100319, 407508, 253515, 233284, 226113, 401874, 204898, 210605, 100447, 314765, 205162,
    100483, 26235, 111253, 396670, 351524, 100515, 386702, 100604]
private theorem eq7c450 : m7c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, 1, 1) (0, 1, 1)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, 1, 1) (0, 1, 1) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat :=
  [100613, 34306, 195201, 100649, 65, 93973, 157771, 48161, 48217, 34414, 63597, 10013, 66919,
    79102, 124452, 45726, 69676, 100656, 260702, 112101, 44639, 66346, 78816, 34945, 129, 45740,
    100789, 94316, 79449, 10164, 100928, 260269, 103069, 34920, 79341, 101036, 205665, 229284,
    157796, 94737, 112234, 34796, 38937, 11234, 115916, 79693, 53872, 180467, 95782, 35860, 80496,
    1504, 101580, 147425, 101244, 101749, 185860, 38024, 235485, 83497, 126197, 325812, 350481,
    226725, 262281, 66629, 199368, 101001, 52856, 101065, 79621, 28391, 70861, 124619, 161361,
    35462, 103537, 180538, 69014, 101699, 127718, 101321, 40041, 226795, 273309, 112476, 148996,
    101900, 81552, 102102, 338119, 102120, 40868, 229949, 102150, 188477, 110167, 105100, 105107,
    177973, 218392, 370733, 102256, 69256, 102323, 113541, 103861, 249604, 166068, 124568, 97251,
    273294, 118297, 274146, 296079, 87719, 340004, 245534, 289153, 21981, 106416, 426662, 342077,
    242629, 410439, 430458, 423393, 102851, 77399, 233016, 205169, 337139]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [9946]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9946]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [69600, 195201, 108717, 93973, 48217, 34414, 157771, 93953, 43573, 48152, 69633, 10013, 63077,
    34796, 45726, 100656, 100826, 123084, 199368, 180184, 100789, 34418, 53425, 94184, 78922,
    340525, 10164, 38937, 69676, 260269, 100928, 69731, 79341, 157796, 103132, 103190, 35094,
    78816, 103094, 124458, 101580, 236333, 38812, 11234, 115749, 53872, 115916, 103347, 84019,
    208324, 35860, 101077, 147425, 101244, 223214, 71375, 116513, 126197, 278164, 102256, 350481,
    249612, 101001, 28225, 310433, 70517, 79621, 70861, 282376, 80963, 109673, 69014, 101676,
    101270, 206369, 81201, 185861, 164046, 38024, 209166, 166261, 101398, 201131, 116732, 83002,
    168536, 101900, 101939, 302622, 102102, 102122, 188477, 116963, 218129, 123792, 116547,
    351021, 126401, 241445, 206839, 102352, 118297, 110420, 18678, 102457, 394573, 399704, 133864,
    383824, 274692, 289153, 125065, 340205, 33319, 22458, 352938, 106416, 418904, 76441, 76654,
    166640, 345623, 121258, 403633, 77399, 184962, 402399, 111216, 370612, 239310, 26143, 136093,
    78613, 227745]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9938]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [93896, 53385, 108717, 195201, 34326, 34387, 157771, 10013, 93973, 34414, 43573, 48217, 93953,
    83, 93930, 42934, 38937, 100826, 94006, 243480, 94272, 34945, 45726, 100656, 275, 94184,
    53425, 139342, 161387, 340525, 94046, 34747, 69731, 125475, 10465, 34796, 100789, 157796,
    69961, 78816, 38812, 109171, 108344, 69676, 199368, 69950, 26716, 180184, 10263, 10164, 94154,
    147105, 94230, 10769, 124452, 199467, 94560, 94505, 103190, 107109, 64743, 63166, 94406,
    103249, 45953, 53483, 94597, 49338, 64663, 53872, 54013, 103094, 11234, 109363, 10587, 150801,
    95142, 94655, 1001, 94828, 109433, 38843, 109283, 79341, 101580, 104555, 48857, 68363, 37736,
    259227, 109312, 35855, 95196, 95557, 104271, 63614, 266849, 70861, 147425, 107142, 64755,
    101001, 321880, 1522, 101077, 35130, 161361, 97304, 35860, 44741, 150843, 115916, 101114,
    109673, 95709, 43008, 209060, 193570, 95782, 116340, 300338, 45567, 177973, 17313, 97167,
    97206, 208324, 35417, 104528, 43913, 52854, 101203, 97333, 310433, 107976, 1648, 151037,
    95532, 101244, 96163, 2408, 109647, 109651, 286909, 97410, 2546, 127728, 30861, 166018,
    112998, 206369, 81201, 101321, 164015, 49685, 95765, 38024, 40041, 209166, 151160, 2270,
    95884, 40111, 28987, 109740, 168536, 101900, 97811, 83400, 40868, 317681, 3114, 107475,
    344145, 142408, 247212, 102195, 98088, 65641, 63450, 273229, 83736, 17277, 218129, 111666,
    110300, 401985, 102256, 109936, 351021, 68778, 131495, 350481, 249612, 262281, 272091, 104748,
    80087, 79621, 198636, 272173, 95664, 158942, 11524, 308922, 105317, 30738, 103539, 101125,
    80963, 254893, 198651, 96202, 243621, 392638, 123285, 109500, 101729, 71237, 271556, 109689,
    104892, 201057, 186923, 189161, 185913, 379774, 14075, 116732, 28996, 29821, 116741, 170725,
    39785, 101925, 137031, 4120, 65372, 102102, 407617, 102122, 109583, 65079, 123749, 116513,
    130779, 299294, 188352, 188477, 105513, 164618, 73634, 48938, 110211, 110239, 108432, 96928,
    105107, 105715, 187622, 44332, 370733, 282248, 98192, 187131, 208532, 102282, 209358, 118143,
    98284, 117863, 47097, 123841, 170564, 105174, 109615, 49848, 43333, 273294, 396766, 118297,
    274002, 110416, 285039, 171720, 106122, 38580, 145645, 422139, 414099, 118618, 305739, 237784,
    305750, 299629, 57409, 62591, 146072, 133864, 20344, 98871, 383824, 389503, 432192, 102550,
    283226, 107626, 416407, 111988, 411384, 44448, 306425, 365988, 245534, 378319, 289153, 407223,
    380680, 186809, 99130, 383940, 374339, 173160, 292342, 125065, 106416, 426662, 110959, 108653,
    107669, 99626, 128353, 366315, 334122, 276397, 102823, 106601, 276427, 398126, 423393, 99749,
    166640, 111084, 121197, 204082, 264916, 355257, 77399, 359099, 424745, 374114, 382522, 107756,
    402399, 111216, 233284, 93297, 401874, 406610, 383358, 308738, 429230, 111253, 228978, 240362,
    26399, 122981]
private theorem eq13 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, 1, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [127250, 43565, 34366, 100613, 48809, 61563, 66919, 100649, 217460, 94076, 66346, 111551, 37650,
    123084, 94060, 43609, 94240, 35809, 279563, 199387, 48144, 199197, 66335, 205499, 104374,
    222510, 108276, 94947, 70136, 52679, 1021, 388267, 103307, 112053, 320076, 277846, 70776,
    95338, 150878, 125787, 71011, 49971, 271387, 266606, 2461, 2235, 65347, 63438, 261761, 111508,
    242099, 40538, 12237, 79937, 27967, 95436, 247837, 12619, 243142, 112594, 46780, 62173,
    271495, 284814, 104842, 185860, 101352, 95916, 111427, 304071, 96793, 279371, 116963, 292328,
    105699, 105100, 385186, 105754, 186598, 14630, 164399, 83957, 211179, 117212, 69256, 96089,
    35797, 223508, 166068, 408746, 244895, 422262, 6884, 154126, 106256, 110895, 384099, 406350,
    363612, 185552, 260555, 359868, 106934, 337139]
private theorem eq14 : m13 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, 3, 7) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [93919, 127250, 43565, 48137, 63061, 94076, 123084, 217460, 123058, 26642, 69375, 94170, 48152,
    103132, 94240, 11742, 108276, 11357, 388267, 103307, 166013, 269857, 242099, 95203, 112053,
    320076, 111414, 330004, 574, 94947, 94613, 300562, 79937, 44094, 260861, 247837, 267054,
    178208, 105827, 111508, 279563, 277846, 12200, 95481, 40538, 28225, 71061, 150878, 95436,
    223141, 111392, 62173, 95712, 364385, 97567, 2229, 50075, 66504, 111427, 302622, 268669,
    116963, 178348, 212385, 179582, 108091, 365478, 236948, 83957, 211026, 117212, 97109, 124778,
    144521, 74065, 392723, 98773, 340205, 33319, 110887, 328594, 283966, 187387, 345623, 121258,
    184962, 424569, 383441]
private theorem eq15 : m13 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, 1, 5) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [93919, 127250, 43565, 100613, 65, 100649, 66919, 94076, 66346, 94170, 123058, 37650, 269857,
    66335, 35809, 94240, 46035, 100928, 43609, 103307, 279563, 70776, 139956, 95201, 94102, 79693,
    70960, 94613, 205665, 112053, 320076, 94947, 44032, 95338, 300562, 44094, 95436, 49413,
    388267, 97567, 2229, 235485, 65347, 186598, 166455, 105827, 226725, 111508, 34872, 95481,
    40538, 101065, 79937, 101018, 266606, 142115, 112594, 284814, 95712, 185860, 40009, 96443,
    226795, 304071, 81552, 268669, 105456, 194164, 292328, 105100, 17149, 179582, 365478, 261761,
    69256, 96089, 85456, 74065, 166068, 311252, 392723, 102478, 230649, 106256, 340004, 187387,
    102851, 406350, 363612, 386008, 383441, 337139]
private theorem eq16 : m13 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, 3, 5) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [93919, 127250, 43565, 34366, 100613, 166779, 97, 48137, 63061, 48809, 199410, 64149, 26642,
    123084, 69375, 44572, 68275, 66346, 48144, 61563, 199197, 222510, 108276, 42700, 260145,
    125577, 70136, 70776, 123187, 112053, 269857, 68479, 27953, 247837, 2461, 271495, 242099,
    277846, 40538, 150878, 158104, 125787, 53716, 148723, 46780, 95712, 364385, 104842, 111414,
    201041, 96458, 2235, 50075, 30945, 261278, 111427, 304765, 96858, 116963, 159332, 178348,
    105754, 212385, 236948, 117212, 69257, 144521, 285440, 170612, 118793, 6884, 110895, 99505,
    345623, 384099, 359868]
private theorem eq17 : m13 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, 1, 7) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 24 30 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [9938]
private theorem eq18 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (2, -1, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9946]
private theorem eq19 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (2, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20c0 : List Nat :=
  [69600, 26593, 108717, 34414, 78816, 108344, 269857, 38843, 94133, 100826, 94230, 115375,
    157796, 94024, 180184, 94406, 205440, 69731, 69375, 79113, 69961, 94102, 79039, 94046, 34786,
    115388, 129703, 551, 115423, 108276, 186648, 104300, 302468, 260805, 103190, 45953, 277857,
    94560, 94505, 10769, 100891, 43742, 115580, 103257, 66361, 79465, 79388, 79418, 27427, 346674,
    103132, 115497, 115514, 27710, 115523, 195229, 94524, 272254, 38992, 115610, 236296, 150054,
    37838, 112212, 303066, 10811, 208130, 115706, 128557, 286029, 79738, 107040, 94672, 280974,
    150594, 11742, 136362, 129825, 221041, 80154, 150551, 115647, 115663, 287970, 299138, 103151,
    104237, 70435, 160706, 221069, 11404, 70454, 12146, 96142, 115738, 94639, 166013, 104107,
    11338, 321880, 70625, 147425, 35283, 80026, 80496, 79958, 103315, 79983, 101001, 103498,
    39518, 64871, 142172, 34880, 71061, 44094, 1648, 151037, 70694, 35833, 97333, 115877, 101590,
    107976, 43900, 80101, 101203, 95142, 80480, 68479, 115926, 70832, 95664, 150930, 103516,
    101077, 70591, 95493, 115916, 115749, 35847, 95110, 95658, 80461, 158942, 178248, 409986,
    30861, 115964, 348636, 116197, 206369, 71216, 71237, 389757, 405394, 286951, 158491, 72901,
    343368, 312176, 13938, 38024, 104892, 96410, 222834, 103347, 62285, 116384, 247751, 28987,
    129330, 222879, 103711, 116406, 151554, 71465, 54964, 116428, 96626, 82494, 11412, 38141,
    105317, 149119, 282376, 101125, 130327, 116069, 124552, 116086, 198651, 104632, 116123,
    112616, 302507, 62149, 272567, 303905, 104811, 266933, 95712, 166018, 221121, 12840, 104658,
    116227, 111414, 209060, 189195, 255381, 346251, 46803, 223214, 115968, 164015, 325213, 169639,
    95765, 82005, 189237, 46846, 177358, 116330, 82111, 14891, 160839, 116713, 96458, 200221,
    71375, 235725, 84394, 177394, 112448, 71386, 116368, 117439, 379774, 115987, 116732, 83002,
    109740, 167108, 71436, 360302, 267054, 147312, 116741, 111427, 304071, 330788, 101925, 116444,
    258509, 302622, 130619, 168942, 83093, 117999, 29928, 16536, 163191, 125844, 319377, 294782,
    282680, 223389, 97999, 73652, 73698, 262093, 55383, 85235, 291624, 47097, 123841, 218475,
    117232, 212119, 74005, 105207, 17624, 348135, 362196, 97206, 36050, 243330, 103525, 81636,
    80963, 111392, 96202, 140599, 325018, 97410, 116147, 72832, 248893, 128788, 116342, 109526,
    82254, 16423, 136464, 95889, 13256, 97625, 81530, 101896, 335595, 273332, 103776, 31141,
    185951, 137102, 84502, 15080, 117587, 178269, 15101, 50683, 83223, 83267, 118015, 137201,
    102102, 407617, 109583, 116899, 143947, 116924, 116937, 130779, 304477, 66546, 188477, 190129,
    85669, 84726, 343419, 294595, 105548, 278164, 55057, 74512, 180693, 180706, 72550, 117043,
    117059, 84857, 229569, 108063, 49194, 105680, 85706, 243181, 273192, 117077, 116531, 117123,
    47052, 117155, 15914, 240768, 117174, 116547, 64243, 85314, 98320, 206155, 325259, 218148,
    3609, 144521, 284921, 47158, 140561, 117322, 103861, 36835, 105238, 335691, 270833, 16284,
    84276, 103882, 180759, 84328, 81711, 304183, 101722, 45448, 12738, 267706, 46762, 117388,
    259736, 117395, 81914, 360413, 46353, 247685, 243807, 270813, 103460, 36417, 108993, 84423,
    116831, 95955, 50630, 261914, 117510, 84466, 140675, 159211, 29938, 97743, 102029, 187161,
    84570, 107423, 118028, 143281, 97811, 268669, 147726, 102133, 84613, 83424, 116963, 117727,
    250365, 105565, 316708, 346753, 117765, 117788, 107162, 73734, 201259, 53130, 212344, 117834,
    201325, 73910, 395571, 181709]
private theorem eq20c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1)
  c20c0 = m20c0 := by decide +kernel
private noncomputable def c20c450 : List Nat :=
  [110300, 51103, 83890, 290232, 131248, 98284, 180034, 237184, 17470, 199937, 241075, 211047,
    170564, 84147, 85486, 315133, 82796, 117923, 252987, 50349, 340100, 49848, 193858, 228135,
    150138, 117349, 327170, 117962, 130562, 372231, 180843, 116812, 117532, 300109, 147668,
    117660, 241070, 127608, 83318, 118041, 194164, 140808, 137326, 130903, 200439, 72611, 273172,
    103801, 98234, 117840, 96047, 118143, 118149, 102292, 236948, 317629, 190317, 117212, 85369,
    101491, 117219, 273629, 370700, 84250, 85577, 317883, 418647, 368333, 144647, 85979, 250825,
    295148, 141096, 415316, 45624, 287273, 86026, 300762, 188606, 348861, 426033, 118239, 409822,
    302699, 420479, 351123, 389160, 337726, 147973, 110412, 118342, 86294, 197806, 190917, 118361,
    301671, 118410, 285533, 322864, 419723, 422556, 362520, 118438, 110420, 98650, 133108, 274061,
    118458, 253793, 319605, 191016, 182102, 171654, 18704, 331357, 242483, 274146, 248081, 315822,
    98675, 145089, 344347, 422139, 213656, 271734, 244900, 358001, 358017, 118618, 133675, 319720,
    399704, 429690, 133722, 213745, 114202, 224015, 407984, 299629, 98794, 327673, 110577, 355684,
    118735, 331106, 20046, 296003, 427675, 263337, 350515, 335103, 230760, 374300, 202616, 118793,
    224185, 98879, 32460, 267396, 118842, 118857, 146118, 355709, 432244, 115272, 118908, 191431,
    6876, 354867, 242570, 428199, 283266, 271138, 419758, 118953, 362729, 74592, 74618, 118982,
    119007, 338289, 20574, 229156, 278277, 325950, 283286, 74714, 119036, 421678, 420670, 291749,
    119068, 392080, 331121, 306067, 198996, 303405, 274952, 380484, 320915, 75067, 119148, 119177,
    128094, 154131, 119206, 119232, 418795, 88221, 176279, 75212, 119322, 119340, 119365, 119381,
    251651, 235317, 154253, 119465, 119481, 383892, 177649, 404948, 75305, 67768, 88357, 119529,
    45660, 263835, 400452, 164980, 313700, 119568, 75508, 401310, 51351, 267433, 75536, 417180,
    67863, 88547, 256852, 119641, 253345, 325398, 21416, 119658, 119685, 99077, 89028, 119756,
    119768, 231586, 119808, 119846, 245647, 119871, 119872, 110812, 119920, 380689, 99185, 390957,
    398962, 165182, 173106, 387441, 119993, 399809, 411026, 316443, 183761, 75744, 188864, 120053,
    192382, 120070, 120091, 120114, 296921, 120134, 75836, 75841, 395389, 426833, 340205, 249997,
    120166, 33319, 75941, 8103, 421766, 211310, 411053, 33396, 106416, 421165, 120309, 406502,
    120329, 339076, 120348, 410289, 120352, 89734, 120381, 120390, 22716, 406631, 339133, 309900,
    378508, 275936, 398046, 237927, 106524, 89819, 120432, 76211, 120448, 99353, 76286, 409089,
    120556, 324283, 220705, 391884, 168019, 120597, 120611, 120643, 120668, 90195, 90213, 287859,
    120713, 99477, 23105, 23142, 376759, 418946, 99505, 90349, 238269, 120800, 120821, 76639,
    90432, 76654, 99550, 120842, 264402, 363336, 292921, 90514, 302238, 358646, 289318, 168075,
    367898, 128353, 120901, 276148, 414436, 417575, 120995, 121018, 433139, 276188, 121037,
    380852, 289399, 121066, 76918, 358742, 417625, 431371, 269273, 184361, 76963, 215689, 77001,
    37243, 381422, 121148, 121155, 307443, 346157, 400738, 232235, 121197, 121228, 121258, 184712,
    204082, 121356, 121370, 378379, 121385, 399227, 307538, 297581, 421426, 121392, 121411,
    121427, 121443, 121491, 264975, 340619, 392776, 60523, 412326, 220317, 340321, 91461, 265065,
    121612, 366461, 9743, 284157, 257705, 232516, 121685, 365053, 329105, 121708, 121722, 77399,
    184962, 318849, 411166, 269349, 396550, 238557, 400006, 391982, 121807, 121830, 413643,
    225790, 111107, 121887, 354112, 185119, 331471, 149688, 227565, 91974, 100165]
private theorem eq20c450 : m20c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1,
  1) c20c450 = m20c450 := by decide +kernel
private noncomputable def c20c900 : List Nat :=
  [100188, 121948, 276996, 185175, 92172, 77983, 429000, 78011, 174935, 431970, 410603, 225941,
    286590, 134693, 403099, 122063, 122079, 405230, 397357, 336905, 391074, 232777, 257908, 92455,
    298142, 246705, 134776, 360267, 271243, 122218, 388861, 298166, 375783, 248534, 33869, 122294,
    235247, 204606, 60960, 333403, 241900, 426719, 412462, 25591, 428961, 399467, 232953, 277282,
    426509, 400109, 204686, 33942, 61073, 410887, 253515, 277486, 330722, 93200, 111216, 233211,
    122554, 233284, 279058, 122588, 266009, 122618, 204859, 408359, 62978, 204891, 52462, 370612,
    359293, 122703, 351506, 93424, 333576, 210605, 228010, 252678, 383358, 404014, 122845, 247042,
    308738, 185559, 100506, 302904, 122869, 350827, 208631, 407558, 227728, 136093, 122931,
    122947, 78613, 68194, 314850, 157580, 78646, 410798, 123001, 78721, 123013]
private theorem eq20c900 : m20c450 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1,
  1) c20c900 = m20 := by decide +kernel
private theorem eq20 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1)
  ((c20c0 ++ c20c450) ++ c20c900) = m20 := (fastChain (fastChain eq20c0 eq20c450) eq20c900)
private noncomputable def c21 : List Nat :=
  [93900, 9981, 52553, 63061, 34366, 166779, 83, 48217, 97, 78790, 93953, 10013, 43573, 157771,
    26642, 69998, 340525, 100706, 139342, 38812, 268020, 64149, 123046, 26964, 107003, 123084,
    100789, 94006, 125475, 38937, 78902, 161387, 242099, 260683, 109189, 52696, 53425, 78944,
    127357, 314900, 243480, 61563, 42616, 78876, 64044, 69950, 48152, 78940, 94095, 78880, 34418,
    94325, 66910, 37797, 123056, 111299, 79373, 331044, 260145, 103166, 94655, 103094, 104062,
    79269, 43877, 287345, 11234, 123155, 115940, 53759, 1001, 63166, 109363, 10587, 49338, 136414,
    95557, 361613, 64743, 54013, 126952, 78835, 125577, 259227, 169224, 236333, 259571, 303108,
    79923, 103372, 109283, 150801, 158104, 80439, 125542, 302487, 123177, 80581, 104597, 44654,
    48597, 49906, 80380, 44065, 95642, 125787, 44781, 147240, 123187, 48608, 95532, 49585, 139362,
    97360, 392638, 273309, 101385, 82394, 83040, 123668, 186401, 16567, 123418, 126334, 102256,
    16023, 350933, 142820, 80345, 97304, 10940, 95381, 79621, 272173, 227854, 11524, 167021,
    158955, 330904, 2408, 243142, 123276, 2461, 69014, 101137, 80764, 71128, 223223, 113048,
    250300, 50035, 82042, 178954, 239780, 178057, 201079, 50075, 14075, 95884, 128663, 299217,
    29821, 80821, 116757, 261278, 82473, 73130, 123705, 152265, 278077, 222882, 151628, 102012,
    123384, 102037, 17899, 102060, 248283, 176146, 188352, 65148, 248229, 4235, 123781, 330376,
    361661, 185887, 65250, 131545, 241445, 223514, 267208, 107573, 208324, 170612, 12200, 35417,
    11124, 104528, 80550, 310433, 188387, 199768, 71039, 80918, 96163, 254893, 116056, 44829,
    143011, 123285, 195677, 38008, 266945, 111903, 151437, 364385, 253905, 101321, 300592, 113057,
    95782, 201057, 151336, 82163, 261186, 103665, 95818, 399618, 72987, 233649, 340891, 185913,
    72032, 116769, 110085, 195401, 96668, 368840, 181662, 116866, 129195, 268647, 97748, 50708,
    261611, 151707, 239705, 304765, 56306, 102122, 40868, 110150, 299537, 126191, 82611, 126197,
    382700, 83525, 159288, 152478, 40999, 73634, 55308, 405265, 180006, 117863, 337406, 84064,
    109615, 110360, 244189, 84181, 123462, 131447, 285440, 338210, 5172, 45603, 111445, 288369,
    110371, 110390, 364173, 123955, 383071, 312265, 18482, 274002, 237253, 274081, 431934, 191047,
    251017, 396077, 126527, 124112, 87626, 172036, 255160, 87737, 172226, 364488, 346877, 182938,
    129235, 289153, 231618, 173015, 110817, 275514, 292342, 89226, 124230, 124266, 22458, 59253,
    110895, 162644, 357040, 419785, 186210, 76364, 314071, 120560, 76612, 99558, 184205, 99626,
    307470, 382306, 337266, 345623, 418500, 333140, 361164, 401628, 227551, 358887, 412316, 69308,
    184894, 91497, 404581, 307811, 77299, 399323, 24546, 349910, 141463, 411709, 188000, 354276,
    259948, 124303, 409328, 400244, 334445, 411196, 429230, 330256, 45147, 93772, 124367, 427661,
    333682, 122981]
private theorem eq21 : m20 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, -1, 3) (0, 1, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [26663, 48170, 48809, 34326, 66865, 34387, 93973, 103005, 195201, 43565, 66346, 34945, 93930,
    94184, 37607, 157848, 34763, 199410, 26708, 109171, 125497, 125222, 79120, 70136, 107109,
    79341, 42700, 150843, 124620, 228049, 78805, 44661, 61815, 64025, 40041, 101919, 34747, 574,
    64755, 95196, 43686, 12050, 79856, 2357, 148723, 109651, 64133, 236722, 112998, 109515, 54392,
    2235, 110062, 170725, 72082, 211908, 40805, 229682, 339672, 348075, 105456, 143970, 105513,
    109936, 208532, 123821, 126349, 40456, 85536, 182037, 389503, 57819, 390088, 425200, 225533,
    402399]
private theorem eq22 : m21 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, -1, 7) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 24 30 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [26663, 48170, 48809, 66865, 37525, 38765, 69855, 94168, 199410, 94066, 124458, 124474, 78805,
    375, 63989, 49508, 53419, 139956, 10077, 95203, 235267, 124620, 100928, 103301, 37582, 28225,
    193876, 124521, 228049, 124501, 65340, 375979, 293912, 70810, 12326, 28242, 303700, 104451,
    94881, 148721, 13559, 112651, 170169, 143585, 152939, 48591, 334926, 124432, 236140, 39382,
    95125, 28370, 123533, 12050, 260861, 81715, 12355, 139072, 62173, 80799, 13620, 322714,
    201131, 142294, 211908, 73182, 84453, 127446, 239864, 16585, 129356, 83513, 159332, 72496,
    282128, 206781, 153508, 244149, 126348, 146219, 191411, 74812, 128006, 296328, 409915, 340165,
    336395, 128320, 68141, 363382, 431392, 384308]
private theorem eq23 : m21 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, -3, 5) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [26663, 48170, 48809, 103005, 195201, 94168, 94184, 64496, 124458, 93930, 37607, 94066, 26716,
    370648, 49508, 1062, 79120, 104451, 79993, 95203, 109353, 78805, 34747, 228049, 103307,
    110062, 65336, 175840, 277846, 375979, 95481, 95125, 28225, 70810, 12326, 64025, 222806,
    152939, 30564, 124432, 235267, 574, 293912, 43686, 94613, 125761, 198636, 12050, 260861,
    148721, 109651, 13559, 81174, 109515, 223564, 40009, 199873, 201092, 170725, 211908, 73182,
    40805, 127446, 84515, 339672, 348075, 83513, 123821, 244149, 211026, 124778, 40456, 36817,
    85536, 126401, 18678, 295450, 295898, 358130, 191411, 389503, 172285, 340165, 336395, 403633,
    402399, 319199, 93353]
private theorem eq24 : m21 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, -1, 5) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [48170, 48809, 34326, 66869, 43565, 109171, 69855, 38765, 64496, 94168, 199410, 157943, 124474,
    103112, 94184, 10077, 49508, 63989, 235267, 26787, 26708, 125497, 375, 79299, 299102, 125222,
    79120, 42700, 10863, 375979, 104451, 228049, 95203, 177929, 65340, 574, 64755, 70683, 112275,
    12251, 39382, 43686, 28242, 124620, 148723, 112651, 40041, 84453, 242438, 124432, 34747,
    44663, 293912, 95125, 12050, 37977, 64025, 239772, 139072, 80799, 109515, 200120, 40009,
    54392, 322714, 2270, 166275, 72082, 142294, 101919, 127578, 229682, 239864, 228267, 348075,
    129356, 48573, 170371, 111664, 282128, 164401, 206781, 126348, 132691, 40456, 322862, 17735,
    126401, 334926, 57819, 128006, 296328, 186126, 409915, 390088, 267507, 89204, 330567, 173618,
    425200, 165534, 384308, 241862, 402399]
private theorem eq25 : m21 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, -3, 7) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [9946]
private theorem eq26 : m20 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, -3, 1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [93900, 9981, 26663, 157771, 26629, 26642, 94066, 139342, 38812, 94168, 127366, 39079, 124432,
    268020, 94006, 79120, 125475, 161387, 78922, 107003, 78898, 127349, 70009, 332, 37607, 247936,
    69942, 37582, 78835, 78876, 45189, 303684, 78805, 49508, 78975, 94095, 94240, 48152, 10333,
    235267, 66910, 109189, 43585, 44619, 34418, 79253, 79373, 208160, 79269, 94325, 37797, 10740,
    104451, 64743, 331044, 49429, 124458, 11234, 34823, 94655, 39069, 100928, 103301, 126952,
    210722, 127388, 35094, 1001, 1062, 104062, 267640, 43877, 236140, 136242, 37698, 95203,
    236333, 222573, 103094, 103372, 375979, 70790, 28225, 125542, 34906, 125761, 70810, 193876,
    10940, 44048, 136414, 12326, 27533, 61811, 112320, 260861, 80550, 293912, 95125, 279581,
    70517, 35106, 79937, 101092, 187040, 272519, 116140, 81519, 312160, 97304, 28242, 158104,
    43745, 95642, 80447, 80906, 68565, 97360, 148721, 123285, 288158, 1913, 103430, 368892,
    127756, 67111, 113048, 13271, 82473, 16509, 65444, 299575, 175840, 230011, 55400, 209680,
    41284, 56506, 195444, 131447, 315067, 334610, 142820, 80345, 115782, 1522, 104622, 95532,
    163761, 407613, 30738, 82806, 254893, 2408, 229316, 223141, 116104, 95705, 217655, 101676,
    101137, 13559, 81110, 250218, 71737, 82911, 196461, 17774, 199873, 101389, 95884, 71997,
    128663, 270085, 83040, 229345, 72072, 291576, 40139, 49702, 110085, 73130, 211908, 161826,
    151604, 127850, 287902, 73229, 73232, 123705, 74367, 168594, 143201, 180880, 31214, 102012,
    83174, 16567, 284782, 16585, 309015, 56334, 123418, 176146, 3114, 181405, 82611, 4235, 107475,
    82644, 73717, 72496, 187820, 222687, 85178, 187131, 152862, 290241, 271585, 83936, 244139,
    132617, 205807, 84019, 16119, 16137, 110360, 302571, 84195, 85564, 67339, 206839, 108110,
    165900, 330004, 11124, 80563, 95377, 177377, 243142, 236722, 300311, 2546, 127728, 97459,
    80799, 96259, 158439, 127519, 101729, 81166, 81192, 151437, 226754, 223564, 253905, 271556,
    187100, 185861, 82040, 97567, 241221, 96425, 198683, 201038, 72956, 322714, 113057, 2214,
    127567, 81388, 261186, 201131, 268542, 261227, 236609, 72032, 96575, 101939, 130519, 137044,
    73182, 96668, 116479, 84453, 152265, 368838, 109827, 127446, 84515, 235020, 127578, 127866,
    83107, 180901, 97748, 85637, 304765, 48546, 56306, 176139, 55752, 102122, 83374, 73424,
    127628, 384840, 125866, 127878, 127647, 74438, 299294, 84680, 126191, 162222, 4162, 72481,
    83513, 74490, 83525, 40934, 163578, 55844, 55308, 405273, 29128, 83840, 126334, 55367, 177460,
    185887, 15969, 17453, 206781, 153508, 255987, 152919, 98288, 16023, 199960, 64402, 210790,
    124778, 36817, 3588, 244189, 16220, 44339, 31914, 376100, 126401, 74086, 56247, 5172, 287007,
    45603, 288369, 313169, 290936, 295245, 369369, 273923, 357712, 18463, 311244, 396766, 118297,
    392935, 274002, 320764, 409461, 410049, 18678, 145021, 282925, 320791, 359931, 410139, 283152,
    313479, 87626, 191411, 87737, 230855, 153664, 87871, 346877, 74812, 224444, 398830, 128006,
    128028, 128035, 20952, 196909, 390920, 323958, 110817, 234374, 227360, 203131, 106370, 356121,
    326795, 343891, 89389, 371495, 259674, 75893, 22458, 257219, 357040, 336395, 418939, 76441,
    421195, 128287, 90378, 59558, 99558, 128320, 99599, 76725, 99626, 128341, 192661, 432855,
    187387, 91087, 382306, 371760, 399202, 406254, 121241, 321558, 393357, 371906, 430338, 99823,
    91294, 99875, 276676, 249242, 265054, 314338, 276759, 91497, 403633, 366464, 314370]
private theorem eq27c0 : m20 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, -1, 1) (0, 1, 1)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [68141, 395457, 77299, 403004, 77349, 315429, 24546, 259553, 141463, 301290, 330667, 219673,
    396290, 104015, 375761, 336890, 78172, 257970, 433159, 210566, 239310, 135840, 343079, 343097,
    128432, 163011, 93686, 106869, 124399, 333682, 61534]
private theorem eq27c450 : m27c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, -1, 1) (0, 1,
  1) c27c450 = m27 := by decide +kernel
private theorem eq27 : m20 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, -1, 1) (0, 1, 1)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [20, 63061, 52553, 97, 10013, 78790, 83, 43573, 93953, 26716, 63077, 48217, 69633, 52696,
    123046, 26964, 100706, 94184, 64044, 78940, 53425, 94154, 100789, 123084, 10114, 38937, 78880,
    340525, 42616, 239545, 139956, 260683, 125577, 78944, 103166, 370648, 300286, 314900, 63166,
    123058, 169224, 48857, 243480, 49338, 147240, 115940, 28561, 54107, 102256, 4955, 80581,
    44065, 48608, 330904, 96215, 48358, 84592, 116513, 126197, 123781, 330376, 208324, 123177,
    310433, 94613, 79621, 70545, 44781, 29326, 142115, 116056, 330338, 12641, 69014, 139073,
    101270, 80764, 71132, 13595, 81174, 250300, 164046, 209166, 161896, 273309, 71404, 340891,
    80821, 116757, 239705, 348075, 152478, 73634, 218129, 96031, 325796, 83957, 200715, 131545,
    241445, 194356, 127150, 372589, 126527, 295898, 98773, 358130, 172036, 389503, 271865, 231649,
    391333, 348215, 89334, 89504, 110895, 162644, 283966, 76608, 184205, 333140, 227488, 361164,
    91532, 199181, 165577, 402354, 400244, 426908, 319199, 401874, 334445, 93353, 122981]
private theorem eq28 : m27 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, -1, 3) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 24 30 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [9938]
private theorem eq29 : m27 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, -3, 1) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [9938]
private theorem eq30 : m27 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, -1, 1) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [66865, 63946, 63061, 38765, 37525, 97, 127253, 83, 10013, 78790, 125129, 48217, 69855, 64646,
    123056, 123046, 42616, 26964, 69750, 94257, 79143, 199410, 314900, 64149, 48821, 10184, 53425,
    160728, 94925, 78880, 139956, 239545, 26921, 208124, 125577, 124501, 177864, 279280, 78944,
    53813, 27074, 52696, 340525, 49338, 147240, 115940, 124521, 392638, 130075, 80581, 268100,
    169224, 48608, 163780, 330904, 139072, 80764, 170169, 136753, 212733, 116513, 123781, 143585,
    361661, 17345, 250736, 64044, 123177, 70771, 48597, 310433, 30735, 123533, 227852, 44781,
    337176, 109673, 2461, 12355, 71128, 13620, 97536, 400379, 3998, 82130, 209166, 166334, 72981,
    29821, 195401, 186401, 131740, 239864, 261611, 239705, 126142, 125903, 126169, 188356, 15247,
    152478, 73644, 330368, 282128, 180006, 177452, 403227, 181585, 212417, 126348, 30395, 208324,
    111445, 250850, 431679, 383537, 123993, 431934, 126527, 146219, 371420, 409915, 398949,
    382202, 184205, 184655, 215991, 349910, 431392, 400244, 314841, 122981]
private theorem eq31 : m27 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, -3, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32c0 : List Nat :=
  [9981, 66869, 63061, 34366, 38765, 166779, 83, 97, 78790, 157771, 10013, 48170, 26642, 48821,
    69855, 38812, 10077, 125475, 139342, 125530, 242103, 26964, 107003, 123046, 52696, 303684,
    340525, 161387, 53425, 103112, 124432, 94168, 78876, 109189, 260683, 124474, 27243, 78880,
    66910, 64151, 344, 53419, 49508, 103094, 42616, 48152, 94095, 94367, 64044, 69950, 10333,
    125497, 79143, 199410, 331592, 300185, 34418, 46085, 235267, 42682, 80271, 123056, 104062,
    94257, 10863, 95557, 125667, 150412, 69378, 79373, 331044, 11234, 175730, 63989, 255588,
    39437, 279853, 125577, 43877, 28225, 656, 125589, 115940, 104451, 139956, 236333, 279280,
    299102, 229047, 126952, 123141, 236140, 11524, 94655, 95203, 64743, 103301, 125542, 302487,
    44062, 124521, 303700, 61765, 124501, 188172, 63166, 103372, 136246, 375979, 123177, 150801,
    3698, 48597, 293912, 279581, 193876, 169224, 80423, 53759, 259571, 54013, 205551, 12251,
    64901, 44761, 48608, 260861, 208512, 293842, 97306, 80571, 95125, 136414, 28370, 30735,
    158104, 268100, 123533, 95532, 268542, 65340, 44602, 35417, 49906, 28242, 101092, 125781,
    267666, 39563, 12050, 117375, 243142, 252806, 38008, 112651, 200120, 292390, 248208, 198518,
    235703, 5346, 200312, 123668, 142149, 110085, 116847, 127578, 102012, 180901, 153309, 280510,
    80345, 12200, 104528, 95481, 112275, 80637, 310433, 80380, 43745, 188387, 199768, 227852,
    158955, 330904, 254893, 229316, 45420, 139072, 197578, 80764, 13620, 151437, 113013, 223223,
    170169, 97536, 50033, 294310, 322708, 113057, 95782, 81389, 267008, 103665, 64184, 166275,
    4036, 241007, 67431, 125811, 83040, 29821, 142294, 82473, 143148, 117458, 322740, 36432,
    84453, 151628, 186401, 136803, 83197, 181371, 17899, 16585, 31222, 102060, 46460, 123418,
    188352, 65148, 40951, 113188, 43210, 137311, 281002, 126272, 188516, 123781, 143585, 360530,
    330368, 361661, 290833, 152939, 250736, 30395, 31790, 137641, 48591, 84219, 126401, 137685,
    334926, 267208, 350933, 43913, 95374, 79621, 43948, 49585, 28433, 189677, 81065, 12355,
    136554, 101139, 195677, 80799, 81166, 206365, 250252, 82888, 250300, 96425, 158544, 95816,
    185913, 14075, 169213, 101919, 73110, 127818, 96668, 109804, 273355, 74367, 186704, 82519,
    96773, 239864, 261611, 82566, 85649, 228267, 107449, 304765, 56306, 129356, 125878, 236670,
    131896, 125903, 5380, 248229, 126191, 125285, 83513, 74484, 15247, 48573, 140759, 262116,
    65500, 194193, 66809, 113208, 212548, 30007, 334466, 140830, 4413, 351937, 291025, 282198,
    30055, 151729, 105606, 197651, 126009, 175966, 200424, 250384, 312202, 249520, 149258, 43255,
    159421, 405273, 85218, 244112, 282128, 180006, 403227, 177460, 185887, 206781, 153508, 144430,
    181585, 256003, 126348, 344205, 253561, 126383, 132691, 72668, 139192, 250591, 126389, 110360,
    144537, 84187, 131545, 178401, 45603, 259625, 74114, 208324, 111445, 126422, 188591, 288369,
    348802, 250841, 126476, 409863, 36868, 368921, 380092, 383071, 392935, 274022, 56728, 431934,
    274119, 251017, 126527, 118633, 150205, 145881, 126531, 335979, 126556, 126575, 229143,
    146219, 373998, 255160, 110622, 182886, 172226, 162493, 368453, 129235, 128028, 196909,
    126649, 75471, 316393, 323801, 88389, 7332, 191976, 281516, 75622, 186126, 119705, 289153,
    409915, 47515, 231618, 421721, 275501, 110817, 340165, 89204, 330567, 421780, 237967, 186210,
    129052, 401481, 120560, 336395, 168868, 393185, 369492, 297245, 292704, 99558, 33428, 334523,
    347515, 421414, 397170, 356308, 215598]
private theorem eq32c0 : m20 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, -3, 3) (0, 1, 1)
  c32c0 = m32c0 := by decide +kernel
private noncomputable def c32c450 : List Nat :=
  [247514, 318606, 412602, 415192, 346227, 382306, 371768, 418500, 184647, 215991, 333140, 281425,
    246427, 340796, 404604, 204333, 315626, 307811, 363382, 138217, 24658, 126767, 384308, 265361,
    241862, 124303, 134855, 324709, 391345, 381569, 232964, 92812, 249425, 126837, 430054, 126911,
    233346, 150229, 427661, 235638, 333682, 253582, 147094]
private theorem eq32c450 : m32c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, -3, 3) (0, 1,
  1) c32c450 = m32 := by decide +kernel
private theorem eq32 : m20 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (4, -3, 3) (0, 1, 1)
  (c32c0 ++ c32c450) = m32 := (fastChain eq32c0 eq32c450)
private noncomputable def c33 : List Nat :=
  [48809, 48217, 126921, 93953, 43573, 268020, 64496, 100789, 277819, 375, 78944, 94006, 243480,
    38937, 42519, 94325, 126928, 370649, 112550, 314900, 42700, 45282, 44781, 139063, 34768,
    27488, 49338, 44663, 80439, 361419, 100706, 34747, 38902, 286011, 282318, 260145, 70052,
    10940, 272173, 54021, 180282, 392638, 34915, 138731, 303108, 280770, 39382, 43686, 104597,
    37977, 164050, 117441, 340891, 66499, 123705, 102122, 180213, 79923, 70683, 377868, 270036,
    35107, 95381, 71039, 39638, 167021, 124620, 44654, 260217, 2408, 126972, 2461, 116683, 175871,
    82042, 178057, 367337, 233649, 128663, 72082, 152265, 222882, 116866, 129195, 123384, 239705,
    248283, 110150, 82611, 4235, 117682, 381019, 233917, 164644, 250489, 56175, 322846, 17735,
    141071, 241445, 56666, 6696, 87737, 364488, 346877, 32726, 127189, 299753, 184205, 53239,
    249203, 281840, 68141, 77299, 349910, 141465, 377012, 269807, 402391, 122568, 149829, 302926,
    236034]
private theorem eq33 : m32 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, -5, 7) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 24 30 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat := [9946]
private theorem eq34 : m32 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, -7, 5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [93900, 63946, 127253, 48217, 268020, 37525, 69750, 27074, 78805, 10184, 34768, 124458, 37797,
    78944, 94325, 208124, 35094, 42519, 375, 208160, 260145, 205664, 70009, 125631, 100928,
    314900, 286011, 70180, 381643, 35943, 361419, 392638, 136753, 94006, 80550, 163780, 43760,
    44654, 97360, 123276, 13559, 123705, 152265, 131740, 50862, 65250, 241445, 79269, 79923,
    70771, 10940, 70810, 37977, 124620, 2408, 177377, 2461, 62173, 54329, 82040, 128663, 73130,
    195401, 127446, 378856, 56334, 110150, 176146, 4235, 55308, 212417, 211036, 322846, 110390,
    431679, 274002, 171617, 274081, 305940, 87737, 364488, 184205, 53239, 122568, 388874, 236034]
private theorem eq35 : m32 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, -5, 5) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat := [9946]
private theorem eq36 : m32 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (8, -7, 7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,7,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,5,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,7,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,5,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (4,0,4) (4,3,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,3,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,1,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,3,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,1,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (4,0,4) (4,1,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done12 : Certified 23 29 dirs23 dirs29 (4,0,4) (4,3,1) (0,1,1) R08.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done14 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,3,7) (0,1,1) R08.union m13 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,1,5) (0,1,1) R08.union m13 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,3,5) (0,1,1) R08.union m13 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done17 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,1,7) (0,1,1) R08.union m13 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done13 : Certified 23 29 dirs23 dirs29 (4,0,4) (4,1,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done1 : Certified 23 29 dirs23 dirs29 (4,0,4) (2,1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done13
private theorem done18 : Certified 23 29 dirs23 dirs29 (4,0,4) (2,-1,-1) (0,1,1) R08.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (4,0,4) (2,1,-1) (0,1,1) R08.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done22 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,-1,7) (0,1,1) R08.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,-3,5) (0,1,1) R08.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,-1,5) (0,1,1) R08.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,-3,7) (0,1,1) R08.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 23 29 dirs23 dirs29 (4,0,4) (4,-1,3) (0,1,1) R08.union m20 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done26 : Certified 23 29 dirs23 dirs29 (4,0,4) (4,-3,1) (0,1,1) R08.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done28 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,-1,3) (0,1,1) R08.union m27 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,-3,1) (0,1,1) R08.union m27 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,-1,1) (0,1,1) R08.union m27 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,-3,3) (0,1,1) R08.union m27 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done27 : Certified 23 29 dirs23 dirs29 (4,0,4) (4,-1,1) (0,1,1) R08.union m20 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done30 done31
private theorem done33 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,-5,7) (0,1,1) R08.union m32 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,-7,5) (0,1,1) R08.union m32 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,-5,5) (0,1,1) R08.union m32 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (4,0,4) (8,-7,7) (0,1,1) R08.union m32 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done32 : Certified 23 29 dirs23 dirs29 (4,0,4) (4,-3,3) (0,1,1) R08.union m20 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq32 done33 done34
    done35 done36
private theorem done20 : Certified 23 29 dirs23 dirs29 (4,0,4) (2,-1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done26
    done27 done32
private theorem done0 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,0,0) (0,1,1) R08.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done20

theorem complete : Certified 23 29 dirs23 dirs29 (4,0,4) (1,0,0) (0,1,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo8.R08.PosX

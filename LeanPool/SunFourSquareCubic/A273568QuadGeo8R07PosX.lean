/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R07Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R07.PosX
/-- Packed bitset 0 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask0 : Nat := sunMask% [
  "fddcff2284ff6af66f20a64ff8865f20844fffffff22afef2fa66ffcfccf20847faaaeffffffffa98ecf60",
  "af6ff4e44fb197ffe6c44f20844f22a66f20d4fff5957f21845f64c4cg145/cddcff0406ff44066f5f0f2f",
  "2c46ff75557fffffff8ccfaf07c42fdcfcef24847f44457fffffff04242fcc8faf04042fc444ffc6546f1f",
  "042f4ff46f055cffd4242f9d046f444f6fffffff0406ff623e6f888e8ffc465f80068fffffff02ffaf0386",
  "ff56f64f00263f3f26ffffffff00871f400f0f23262faf262fe66f6f0f060ff0268f8057ffffffff000f0f",
  "44464f8d9dbf040fffffffff04078f6c269f1535dfffffff840faff7cc8fd4f6cfffffff44048fffffff16",
  "249fc4dfcfcc8c8fffffffcf44cf9c8e8f0c24ff0454ffe626af04048f4444cffd9ebffffffff8064ff907",
  "0ff8069ff88e9ffffffff9ffbffb860ffdf75ffffffff8060ffffffff88e8ffffffff8260ffffffffe564f",
  "fa2f2ff8a68ffc56ffff062ff8060ffc464ffffffff226fff6366ff2fe2fff37bfff262ffffffff63faff7",
  "a62ff6fe6ff226fff22f2ffffffff226affffffff2f6fff2a62ff6666ff2a62ff2262ff276fff6266ff337",
  "3ff66e6fabfeff2327ff66g11/a26ff2226ffffffff732fff2fa7ff77f7ff22f6ff2226ffffffff2a26ff6",
  "22fff22fefff337ffef66ff2326ff2226ff6676ffe626ff2226ff6e66ffffffff2a24ffebecdff3371f2a2",
  "75f22244fffffff262faf23f40f76f44fafbc9f22262fffffff22240f6f6f0f222c2fe6644fe6644f222c0",
  "f22240f2374ffe6646f33351f66645f9d9cff000cff601c4f444e4f280e5f008c4ffffffff02fef23cc6f5",
  "4fc6f0f0cfff88ccfffffff208c4f400f4f008e4f880f4fffffff000ccf88accf227efff40c6fffffff544",
  "c4f8fdcff88ccffc8cccf99df9facce9f88cc8fffffff88cfafcfcccfffffff88ce9feccfcfffffff8fcc8",
  "fc8cf9f89cc8f88ccffffffff8ccf8f99fd9f89dcffeeeeaf88ce8fcecdcfa9bcbf26f6ff48144f0217ff2",
  "8161f02140fffffff101fafffffff54f44f22f63f0f140fffffff11151fc89f8f40140f80140fc6f44f081",
  "60f00340f9afcffffffff001c4g13/18f4ff48f4dffaf62f6cf67f39f51fffffff88ffef1bf55fffffff08",
  "f43g13/88fc8f49ff0f8ff40f8ff40fcef54f08ff0f08f40f08f4ffccf46f08f43f4cf6ff899fbf001ffff",
  "fffff223f3fa89fbf00ff0fffffff009faf23bf2g13/88ff8fffffff0f1fff401f0ff01f0f811f0fc65f4f",
  "889f8f003f0f80dffff41fff401f0f445f4fffffff580fff5816ff999f8ff88f9f18064fffffff180fff5f",
  "c6cfdcf64ffaaebf1a060fffffff18060f585f0f180e4fffffffde46ff1c961f18ff0f1856fffe062f180e",
  "4f5c47ff8fffbfffffff44f46f44f65fffffff44f44fffffff00ffaf03f4ff7ff66f88fcbf01f60fffffff",
  "44f44f48ff0f00f4ffffffffd6f44f04ff2ff0ff0ff0f4ffffffffa0f40fd5f55f899cff0cf4ff480fff09",
  "0fff6c46ff0804g14/0f84ff5cfcff0a04ff4804ffffffff0804ffc81fff4e44ff8824fffe46ff4cc6ffff",
  "ffff0854fffc24ff0f04ff4c44fff9bdbg13/dddfdfbbbfbf999d9fffffff999fbf9bfd9fddfddf99fddg1",
  "3/999f9fd99f9f999d9fd9fddfffdddf999d9f99bdbff9ddffffffff999f9fdddddfcdfcff54c4ff46d44f",
  "f5df5ffccf5f5dd55fffffff44cfef6fefcf54f4cfffc45f44c4cfffffff55d55f44cf5f54c46fcccdcfc6",
  "c64f44c4ff44f44fffffffc4c4ef54cf4f44c54f8f9cff8a8cfff8fccfcccecfecceff888c9fffffffabaf",
  "ffcb8c8fffffff888cdfaafeafffffff898c8fc88f8f898c9fd99d9fdffddf8a8c8f88acff88dcffcc8caf",
  "ffffffddfddf899dff0004ffcf04cf00068fffffff0004cffffffff44fef0b858f54ffcff004df80448fff",
  "ffff000c8f400f8f2c2cff80258fc654cf20048f0f248f005fffc4f6af000f8f44f4cfffffff140cfff88d",
  "cf0f065ffc475f00844fffffff002fef8b8ceffffffff0045f00054fffffff26266fc08f4f0284cfc4444f",
  "c656ff0044ff466f4f2276ffc40f6f200f4f45444fffffff82f4ff48044f11171f28063f08840fffffff01",
  "0fff0f940f5ff75f00041f00045fffffff00040f420f4f40040f80140fc6444f24040f00241f105fffd444",
  "2f00040f6cf44f89fdbf00fcff60fcffffffff28fe1f51fc0fffffff8affff23fe2f54fc4f00fc1g13/00f",
  "c8f59ff1f00fc0f80fc0fc6ff5f04fc0f08fc0f80fcffc4fc6f00fc0f4dff4f8f9fbf0055ff40144f00160",
  "fffffff01150fffffff001faf8ffc8f5ff5ff031c1ff11d1fffffff08950f403f0f08142f8054ffdf555f0",
  "0140f84340ff054fff63f2f11171ffffffffdfcbff024fff4544ff0060ff8065ff0140g15/8f4ff5f44ff0",
  "061ff98c8ffffffff00c8ff04f0ff0060ff0240ff6544g14/054fff404aff88c8ff6cc4fbbbebf2226ff62",
  "2e6ff2263f2a263ff2a62fffffff222faf23a62ff6f66g19/22262ff33f3f2f262faaaeafe6f66f2a263ff",
  "fffff2376ffefaeaf22262f66766f89dcbf0064ff44444ff0460f2a667f10f40fffffff004faf93c40ffcf",
  "ccf00441f01460fffffff00540f484f0f115d9fcf650fc65fcf20448f44f56f1155fff4442f00468f4446c",
  "f8f9cbf5555ff40144f81070f29461f04040fffffff444fef17840f54f44f0004ff00040fffffff12040fd",
  "99fff889c8fcf444fff777f44454f00a40f5155fff4842f100c0f44444ffb9ebff3a6g15/9061ff0040fff",
  "fffff01fafff840ff4f44ff2045ff2f62ffffffff8048ff88f8ff8fc9ff0040ff7f75ffffffff4644ff454",
  "fff4052ff0041ff55f5f"]

/-- Packed bitset 1 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask1 : Nat := sunMask% [
  "eddcff2084ff62f66f20864ff8865f20844fffffff22afef23a66ffcfccf20845faaaeefffffffa88ccf60",
  "8f4f64c44fb195ffe6c44f20844f22a66f20d4fff5957f20844f64c44g145/cddcff0404ff44046f0f062f",
  "2c06ff55557fffffff8c8faf07842fdcfcef04043f44446fffffff04042fcc8faf04042fc444ffc6446f0f",
  "042f4ff46f0454ffc4042f04042f444f6fffffff0006ff62266f888e8f6c465f00060fffffff00ffaf0386",
  "ff54f64f00061f2f26ffffffff00060f400f0f22262faf262fe66f6f0f060ff0260f0056ffffffff000f0f",
  "44464f8d9cbf040fffffffff04068f2c069f15159fffffff040faff7848f54f4cfffffff04048fffffff04",
  "048f444fcf8c8c8fffffffcf44cf8c8c8f0424ff0454ffe626af04048f4444cff99ebffffffff8064ff806",
  "0ff8061ff88e8ffffffff9ffbffb860ffdf75ffffffff8060ffffffff88e8ffffffff8060ffffffffe464f",
  "fa2f2ff8260ff856ffff062ff8060ffc464ffffffff226fff2266ff2f62ffb373fff262ffffffff22faff3",
  "a62ff6f66ff226fff22f2ffffffff2262ffffffff2f6fff2262ff6666ff2262ff2262ff276fff6262ff337",
  "3ff6666fabbeff2226ff62g11/a26ff2226ffffffff222fff2fa6ff77f7ff22f6ff2226ffffffff2226ff6",
  "22fff22f6ffb337ffef66ff2226ff2226ff6676ffe626ff2226ff6666ffffffff2224ffeaaccf33371f2a2",
  "61f22240fffffff222faf23f40f76f44fafac9f22262fffffff22240f6f2f0f22240fe6644fe6644f22240",
  "f22240f2274ffe6646f33351f66644f899cff000cff400c4f444e4f280e5f000c4ffffffff00fef038c4f5",
  "4fc4f0f0cfff88ccfffffff000c4f400f4f000c4f800f4fffffff000c4f88accf227effc40c6fffffff444",
  "c4f89dcbf88ccffc8cccf99df9fa8ce9f88cc8fffffff88cfafcfcccfffffff88cc9fcccfcfffffff8fcc8",
  "fc8cf8f88cc8f88ccffffffff88cf8f99fd9f88dcffeeeeaf88cc8fcccccf899cbf22f6ff40144f0016ff2",
  "8161f00140fffffff001fafffffff54f44f22f63f0f140fffffff11151fc89f8f00140f80140fc6f44f001",
  "40f00340f88dcffffffff00140g13/08f4ff48f44ffaf62f6cf65f19f51fffffff08ffaf1bf51fffffff08",
  "f41g13/88fc8f48ff0f0ff40f8ff40fcef44f08ff0f08f40f08f4ffccf42f08f40f4cf4ff899fbf001ffff",
  "fffff223f2fa89f9f00ff0fffffff001faf23bf2g13/88ff8fffffff0f1fff401f0ff01f0f801f0fc65f4f",
  "889f8f003f0f005fffc41fff001f0f445f4fffffff180fff5806ff988e8fb88e9f18060fffffff180fff5f",
  "c64f5cf64fbaaebf18060fffffff18060f580f0f18060fffffffde46ff18060f18ff0f1856ffdc062f1806",
  "0f5c46ff89ffbfffffff40f44f44f64fffffff44f44fffffff00ffaf03f4ff7ff66f88fc9f00f40fffffff",
  "44f44f40ff0f00f4ffffffffc6f44f00ff0ff0ff0ff0f4ffffffff00f40f55f55f899cff08f4ff480fff08",
  "0fff6c46ff0804g14/0b84ff5cf4ff0804ff0804ffffffff0804ff480fff4c44ff8804ffce44ff4c44ffff",
  "ffff0854ffcc04ff0f04ff4c44ff999dbg13/dddfdfbbbfbf999d9fffffff999fbf9bfd9fddfddf99fd9g1",
  "3/999d9fd99f9f999d9f99fd9fdfdddf999d9f99bd9f99ddffffffff999d9fdddddfcddcff44c4ff44c44f",
  "55d75f6ccf5f55d55fffffff44cfef47cf4f54f44fffc45f44c44fffffff55d55f44cf4f44c44fcccccfc6",
  "c44f44c4ff44e44fffffffc4c46f44cf4f44c44f899cbf888cffc8fccfcccecfeccedf888c8fffffffaaaf",
  "ff8b8c8fffffff888c9faafeafffffff888c8fc88f8f888c8f999d9fdfdddf888c8f88acff88dcffcc8caf",
  "ffffffdddddf899cbf0004ff4f04cf00068fffffff00048ffffffff44fef03848f54ffcff0049f00048fff",
  "ffff00048f400f8f0004ff80048fc644cf00048f0f248f005fffc4f4af000f8f44f4cfffffff0004ffc88c",
  "cf0f064f6c465f00044fffffff000fef8b8ccffffffff0045f00044fffffff22266f400f4f00044fc4444f",
  "c644ff0004ff446f4f2276ffc40f6f000f4f44444fffffff00f4ff40044f11171f28061f00040fffffff00",
  "0fff0f840f5ff55f00041f00040fffffff00040f400f0f00040f80040fc6444f00040f00240f005fffc404",
  "2f00040f44f44f89fcbf00fcff40fcffffffff28fe1f00fc0fffffff88ffff23fe2f54fc4f00fc1g13/00f",
  "c0f51ff1f00fc0f80fc0fc6ff4f00fc0f00fc0f00fcffc4fc2f00fc0f44ff4f899fbf0014ff40144f00160",
  "fffffff00140fffffff001faf8bfc8f5ff4ff00141ff1151fffffff00140f401f0f00140f8014ffd7555f0",
  "0140f00340ff054ffe63f2f11151ffffffff9fcbff004fff4444ff0060ff8061ff0040g15/8f0ff4f44ff0",
  "041ff88c8ffffffff0040ff00f0ff0040ff0040ff6444g14/054fff4042ff88c8ff4444fabbebf2226ff62",
  "266ff2262f2a263ff2262fffffff222faf23a62f76f66g19/22262f733f3f2f262faaaeafe6f66f22262ff",
  "fffff2276ffeeaeaf22262f66666f89dcbf0044ff40444ff0460f2a663f00f40fffffff004faf03c40fdcf",
  "ccf00441f00440fffffff00440f404f0f11551f8f440fc64f4f00440f44f44f1155ffc4442f00440f44444",
  "f899cbf5555ff40044f00060f28061f00040fffffff444fef03840f54f44f0004ff00040fffffff00040fd",
  "99fff888c8fcf444ff7777f44444f00240f1155ffc4042f00040f44444ff99cbff226g15/8061ff0040fff",
  "fffff00fafff840ff4f44ff0041ff2f62ffffffff0040ff88f8ff8fc8ff0040ff7f55ffffffff4644ff054",
  "fff4042ff0040ff55f5f"]

/-- Packed bitset 2 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask2 : Nat := sunMask% [
  "fddcff2284ff62f66f20a64ff8865f20844fffffff22afef2fa66ffcfccf20847faaaeffffffffa98ecf60",
  "af6ff4e44fb197ffe6c44f20844f22a66f20d4fff5957f21845f64c4cg145/cddcff0406ff44066f5f0f2f",
  "2c46ff75557fffffff8ccfaf07c42fdcfcef24047f44457fffffff04242fcc8faf04042fc444ffc6546f1f",
  "042f4ff46f055cffd4242f15046f444f6fffffff0406ff623e6f888e8ffc465f00068fffffff02ffaf0386",
  "ff56f64f00263f3f26ffffffff00071f400f0f23262faf262fe66f6f0f060ff0268f0057ffffffff000f0f",
  "44464f8d9dbf040fffffffff04078f6c269f1535dfffffff040faff7cc8f54f6cfffffff44048fffffff16",
  "249f445fcfcc8c8fffffffcf44cf9c8e8f0424ff0454ffe626af04048f4444cffd9ebffffffff8064ff907",
  "0ff8069ff88e9ffffffff9ffbffb860ffdf75ffffffff8060ffffffff88e8ffffffff8260ffffffffe564f",
  "fa2f2ff8a68ffc56ffff062ff8060ffc464ffffffff226fff6366ff2fe2fff37bfff262ffffffff63faff7",
  "a62ff6fe6ff226fff22f2ffffffff226affffffff2f6fff2a62ff6666ff2a62ff2262ff276fff6266ff337",
  "3ff66e6fabfeff2327ff66g11/a26ff2226ffffffff732fff2fa7ff77f7ff22f6ff2226ffffffff2226ff6",
  "22fff22fefff337ffef66ff2326ff2226ff6676ffe626ff2226ff6666ffffffff2224ffebecdff3371f2a2",
  "75f22244fffffff262faf23f40f76f44fafbc9f22262fffffff22240f6f6f0f222c2fe6644fe6644f222c0",
  "f22240f2374ffe6646f33351f66645f9d9cff000cff601c4f444e4f280e5f000c4ffffffff02fef23cc6f5",
  "4fc6f0f0cfff88ccfffffff200c4f400f4f000e4f800f4fffffff000ccf88accf227efff40c6fffffff544",
  "c4f8fdcff88ccffc8cccf99df9facce9f88cc8fffffff88cfafcfcccfffffff88ce9feccfcfffffff8fcc8",
  "fc8cf9f89cc8f88ccffffffff8ccf8f99fd9f89dcffeeeeaf88ce8fcecdcfa9bcbf26f6ff40144f0217ff2",
  "8161f02140fffffff101fafffffff54f44f22f63f0f140fffffff11151fc89f8f40140f80140fc6f44f001",
  "60f00340f9afcffffffff001c4g13/18f4ff48f4dffaf62f6cf67f39f51fffffff88ffef1bf55fffffff08",
  "f43g13/88fc8f49ff0f0ff40f8ff40fcef54f08ff0f08f40f08f4ffccf46f08f43f4cf6ff899fbf001ffff",
  "fffff223f3fa89fbf00ff0fffffff001faf23bf2g13/88ff8fffffff0f1fff401f0ff01f0f811f0fc65f4f",
  "889f8f003f0f00dffff41fff401f0f445f4fffffff580fff5816ff999f8ff88f9f18064fffffff180fff5f",
  "c6cf5cf64ffaaebf1a060fffffff18060f585f0f180e4fffffffde46ff1c961f18ff0f1856fffe062f180e",
  "4f5c47ff8fffbfffffff44f46f44f65fffffff44f44fffffff00ffaf03f4ff7ff66f88fcbf01f60fffffff",
  "44f44f40ff0f00f4ffffffffd6f44f04ff2ff0ff0ff0f4ffffffff20f40f55f55f899cff0cf4ff480fff09",
  "0fff6c46ff0804g14/0f84ff5cfcff0a04ff4804ffffffff0804ff481fff4e44ff8824fffe46ff4cc6ffff",
  "ffff0854fffc24ff0f04ff4c44fff9bdbg13/dddfdfbbbfbf999d9fffffff999fbf9bfd9fddfddf99fddg1",
  "3/999f9fd99f9f999d9fd9fddfffdddf999d9f99bdbff9ddffffffff999f9fdddddfcdfcff54c4ff46d44f",
  "f5df5ffccf5f55d55fffffff44cfef6fefcf54f4cfffc45f44c4cfffffff55d55f44cf5f54c46fcccdcfc6",
  "c64f44c4ff44f44fffffffc4c4ef54cf4f44c54f8f9cff8a8cfff8fccfcccecfecceff888c9fffffffabaf",
  "ffcb8c8fffffff888cdfaafeafffffff898c8fc88f8f898c9fd99d9fdffddf8a8c8f88acff88dcffcc8caf",
  "ffffffddfddf899dff0004ff4f04cf00068fffffff0004cffffffff44fef03858f54ffcff004df00448fff",
  "ffff000c8f400f8f242cff80258fc654cf20048f0f248f005fffc4f6af000f8f44f4cfffffff140cfff88d",
  "cf0f065ffc475f00044fffffff002fef8b8ceffffffff0045f00054fffffff26266f400f4f0204cfc4444f",
  "c656ff0044ff466f4f2276ffc40f6f200f4f45444fffffff02f4ff40044f11171f28063f00040fffffff01",
  "0fff0f940f5ff75f00041f00045fffffff00040f420f4f40040f80140fc6444f24040f00241f105fffd444",
  "2f00040f64f44f89fdbf00fcff60fcffffffff28fe1f51fc0fffffff8affff23fe2f54fc4f00fc1g13/00f",
  "c8f51ff1f00fc0f80fc0fc6ff5f04fc0f00fc0f00fcffc4fc6f00fc0f45ff4f8f9fbf0055ff40144f00160",
  "fffffff01150fffffff001faf8ffc8f5ff5ff031c1ff11d1fffffff00150f403f0f00142f8054ffd7555f0",
  "0140f04340ff054fff63f2f11171ffffffffdfcbff024fff4544ff0060ff8065ff0140g15/8f4ff5f44ff0",
  "061ff98c8ffffffff00c8ff04f0ff0060ff0240ff6544g14/054fff404aff88c8ff6cc4fbbbebf2226ff62",
  "2e6ff2263f2a263ff2262fffffff222faf23a62ff6f66g19/22262f733f3f2f262faaaeafe6f66f22263ff",
  "fffff2376ffefaeaf22262f66766f89dcbf0064ff44444ff0460f2a667f10f40fffffff004faf13c40ffcf",
  "ccf00441f01460fffffff00540f404f0f115d9fcf650fc65fcf20448f44f56f1155fff4442f00468f4446c",
  "f8f9cbf5555ff40144f01070f29461f04040fffffff444fef17840f54f44f0004ff00040fffffff12040fd",
  "99fff889c8fcf444ff7777f44454f00a40f5155fff4842f100c0f44444ffb9ebff326g15/9061ff0040fff",
  "fffff01fafff840ff4f44ff2045ff2f62ffffffff0048ff88f8ff8fc9ff0040ff7f75ffffffff4644ff454",
  "fff4052ff0041ff55f5f"]

/-- Packed bitset 3 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask3 : Nat := sunMask% [
  "ffddg18/7g27/bffffdfddffdddffffbg17/bg41/df7fffbf7g154/dfffffffffeeefffffffffeg24/efbf",
  "fcfceffeeeg15/e6e6fffbfafff7feffcfffffefffffffe3fffffffff7eg10/3g21/7eg11/eeg23/8fff7e",
  "ffff7eefffffeg21/3fag10/effff7fefffffafffbfdfffffffff7fag12/dbf9ddfffffffff3f3fbffe6eg",
  "22/cf9fdffecffffffffc8f8fffffff7e6fffffffefefafafffffffcffffffceedf9fbfff9fffffeefeaf6",
  "e7eg12/bg17/7g29/dffdff5g11/bg41/3fffffbg11/7fffff7g20/e7e7ffefe2fff3fbg21/efbg14/e2fa",
  "g26/efffffeffffffae3ffe2f3ffffefffffe6fff3f7g19/7eg12/2eg26/7ffffffefefffe2g10/eeeg38/",
  "7f7efffeeffffe6eg22/eefffffffffeef7g26/eff6ffffeg15/eee6fffffffffbg16/eafeg10/efffeeee",
  "fffbf7g10/dffbffdff7ffcffffffff3fff7g25/7efc6f7ffefffefdcg10/eg14/beffefffffff3fffffbe",
  "fcdf3ffffffefd6g15/ddffbfddffeeeeeg33/efdg15/dg11/efefffefffefefefaeg10/afffefffffdfef",
  "feffefeeffeefeeg19/5cff4f7e7g34/cfd4fffffffff7fffffffff7f7f7fffffef7fffffdcffcffeffff7",
  "fff4f5e7dffdg12/e7g15/9dfdff4ffddffeff2feeg35/dfdg24/bfag11/deffff2cff0f1ffd1f4fffffee",
  "ffef6eff3g11/bg13/aebfbfaebfbg38/cff9fffffffefffffffffefffffbf8dff8fceg10/9eff9fafffff",
  "fcfffffebfag163/7fff7f6ffe7g31/7ffe6g11/efffffff6ffe7fffffefag17/2fff3g10/effffffffeff",
  "e2fffffffffbfffbg11/2f2fff6f6eg22/afff7ffeg10/7g17/bg21/6feeffffffff2f7effffeeff6faeg1",
  "55/dg10/ddg34/efffffffeg10/dcfffffff7fff7fffff7f7fefffefffefffffffffecff7ffc5fffffffff",
  "eeefffef6fffffffffddff9fddfffffffffeeeeg27/8f9fffffffdcccffffffafffffffeffeefffefffaff",
  "fbg17/dfdeecff9fdfffeeeeag15/ddff9dfdffffdg35/9fffddffffffdffffcfdfffffffffefeffffbfff",
  "ffffff9fffffdffffffefeffdfbcffffdffffefeffffbg159/dffdffff7g11/bg23/9f9fffff5fddddfffd",
  "fddg15/bf7f7fffbf9fff9fdffdff3dbd9f1ffd1fffffffdddd3fff7g12/dffffffff7g11/7fff7g25/5df",
  "dff5dfdg24/7fffffffddffffdfffff7fff7fdg12/dff7fffff7g14/dddfffffccfbefeag29/9ffffdffff",
  "fcfffd9d9fffffffeeffefffbfbfafbfaffcg10/bebeafffbd9g15/bfbg11/bg11/4fffbf3ffebf7g21/df",
  "dfffffdfffdfffffdfaffffffffeffefffff2fffbfffffffdg55/6e7eeffffeg28/bffffefe6g21/7f7fff",
  "bf3f6f7fefbfffaffffffffebf3g19/6f3f2g13/bfffff7f7ffffe6efffeeeg22/eg11/eeffff6g10/efff",
  "fffefff3g12/effff3fffff7fffff3f7ffffeeeff7e6eg10/dfffddddffcefccfffffff3f7e7g21/dffffc",
  "fe4f5cdffffeag21/afbfffcfffcg19/7ffffffeeffffeeeeg57/effffcfcefff7cffffffeg17/efffffff",
  "fcg17/efcdfff7efffeffeffe7effffffff"]

/-- Packed bitset 4 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask4 : Nat := sunMask% [
  "ffddg18/7g27/bffffdfddffdddffffbg17/bg18/dg22/df7fffbf7g154/dfffffffffeeefffffffffeg24",
  "/efbffcfceffeeeg15/e6e6fffbfafff7feffcfffffefffffffc3fffffffff7eg10/3f7g19/7eg11/eeg23",
  "/8fff7effff7cefffffag21/3fag10/effff7fefffffafffbfdfffffffff7eag12/dbf9ddfffffffff3f3f",
  "bffe6eg22/cf9fdffecffffffffc8f8fffffff7e6fffffffefefafafffffffcffffffceedf9fbfff9fdfff",
  "eefeaf6e7eg12/bg17/3fffffbg23/9ffdff5g11/bg23/bg17/3fffffbg11/3fffff7g20/e7e7ffefe2fff",
  "3fbg21/afbg14/e2fag26/efffffeffffffae3ffe2f3ffffefffefe6fff3f3g13/bfffff7eg12/2eg26/7f",
  "fffffefefffe2g10/eeeg38/7f7efffeeffffe6eg22/eefffffffffeef7g26/eff6ffffeffffbg10/eee6f",
  "ffffffffbg16/eafeg10/efffeee6fffbf7g10/dffbffdff7efcffffffff3fff7g25/7efc6f7ffcfffefdc",
  "fffffff7ffeg14/beffefffffff3fffffbefcdf3ffffffefd6g15/ddffbfddffeeeeeg33/cfdg15/dg11/e",
  "fefffefffafefefaeg10/aeffcfbffddfaffeffefeeffeefeeg19/5cfd4f7e7g34/cfd4fffffffff7fffff",
  "ffff7f7f7fffffef7fffffdcffcffeffff7fff4f5e7dffdg11/7e7g15/9dfdff4cfddffeff2feeg26/dfff",
  "fffffdfdg24/3fag11/ceffff2cff0f1ffd1f0fffffeeff6f6eff3g11/bg13/aebfbfaebfbg38/cff9ffff",
  "fffefffffffffefffbfbf8dff8fceg10/9eff9faffffffcffffeebfag163/7fff7f6ffe7g31/7ffe6g11/a",
  "fffffff6ffe7fffff6fag17/2fff3g10/effffffffeffe2fffffffffbfffbg11/2f2fff6f6eg22/afff7ff",
  "eg10/3g17/bg21/6feeffffffff2f7effffeeff6f2eg155/dg10/ddg34/efffffffeg10/dcfffffff7fff7",
  "fffff7f7fefffefffefffffffffecff7ffc5fffffffffeeefffef6fffffffff9dff9fddfffffffffeeeeg2",
  "7/8f9fffffffdcccfffeffafffffffeffeefffafffafffbg17/dfdeecff9fdfffeeeeag15/ddff9dddffff",
  "dg35/9fffddffffffdffffcddfffffffffefeffffbfffffffff9fffffdffdfffefeff9fbcffffdffffefef",
  "fffbg159/dffdffff7f7fffffffffbg23/9f9fffff5fddddfffdfddg15/bf7f7fffbf9fff9fdffdff3dbd1",
  "f1ffd1fffffffdddd3fff7g12/dffffffff7g11/7fff7g25/5dfdff5dfdg24/7fffffffddffdfdfffff7ff",
  "f7fdffdffffffffddff7f7fff7g14/dddfffffccfaefeag29/9ffffdffffdcfffd9d9fffffffeeffefffbf",
  "bfafbfaffcfffffffdffaebeafbfbd9g15/bfbg11/bffffffffeff4fffbf3ffebf7g21/dfdfffffdfffdff",
  "fff9f8ffffffffeffefffff2fffbffffeffdg55/6e7e6ffffeg28/bffffefe6g21/7f7fffbf3f6f7fefaff",
  "faffffffffebf3g19/6e3f2g13/bfffff7f7ffffe6efffe6eg22/eg10/eeeffff6g10/effffffefff3f7g1",
  "0/effff3fffff7fffff3f7ffffeeeff7e6eg10/9fffddddffccdccfffffff2f7e7g21/dfdffcfc4f5c5fff",
  "feag21/afbfffcfffcg19/7f7ffffeeffffeaeeg57/effffcfccfff7cfffeffeg17/effffffffcg17/efcd",
  "fff7efffeffeffe7effffffff"]

/-- Packed bitset 5 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask5 : Nat := sunMask% [
  "g50/bg35/bg43/7fffff7g165/eg35/efbfffffefffeg23/bfafff7feg17/bfffffffff7g11/7g21/7g37/",
  "bfff7fffff7g29/7g17/7fffffffbfffbg11/7g15/bf9g11/bfbfbfff7g23/efffdg13/af8g17/efefafaf",
  "ffffffcfffffffffdf9fffff9fffffffffef6f7g13/bg53/dg11/bg41/bg53/efff3fbg21/efbg15/2fag4",
  "1/bfff2g17/7f7g165/eg77/bg35/eg165/bfffffefefeg33/eg35/efffefefefag11/efffefffffdfffff",
  "ffefefffeg161/bfffff6fffdfffffffeg63/bfag17/efff8f3fffff7fffffefffef7fff7g11/bg13/bfbf",
  "bfbfbfbg59/efffffbfbfff8g13/bfff9g181/7fff7g37/7fffeg11/eg19/ag17/6fffbg19/efff6ffffff",
  "fffbfffbg11/afafff6f6g23/afff7g13/7g17/bg21/6g11/2f7fffffefff6feg203/efffffffeg31/7fef",
  "ffefffeg13/7fffdfffffffffefffffefeg445/dfffffff7g35/bfbfffffffdfffffffffdg15/bf7fffffb",
  "f9fff9fdfffff7fff9f1fff1fffffffdfff7fff7g21/7g11/7fff7g25/dg33/7fffffffdfffffdfffff7ff",
  "fffdg21/7g23/efbfffag65/bfafffag53/bg11/cg53/ag17/afffbfffffffdg55/7f7feg41/eg27/bffff",
  "f7fefffffag31/7f7f6g13/bfffff7fffffffefffffeg35/efffff6g17/efff3g17/7fffff7fffff3f7fff",
  "ffffff7f6g15/dfffffefffcfffffff3g33/df5g35/cfffcg19/7fffffffefffffefeg57/efffffffefff7",
  "fffffffeg17/eg33/7fffffffeg13/"]

/-- Packed bitset 6 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask6 : Nat := sunMask% [
  "g50/bg10/dg24/bg43/7fffbg178/eg24/eg10/eeg23/bg10/efffffeg18/7g11/3g34/eg24/bg10/eg54/",
  "bfffbg13/bg13/bf9g11/bf3fffff7g23/efffdfffcfffffffffefdg17/eg13/cfffffffffdf9fbfff9fff",
  "ffefffafff7g13/bg47/dg59/bg201/6g34/eg60/7ffffeefffff7g34/eeg100/eefffffbg76/eg32/eg26",
  "/eff6g19/bg43/efdg33/efffffffffbg15/efffffdfffffffefefffffffeg26/e7g67/efffffffdeffeff",
  "eg10/df7g16/e7g15/bg17/eeg76/dffffffeff8f9fff1fcfffffeeffefffff3g11/bg13/aebfffaebfbg3",
  "8/dg20/efffffff8fff8fceg10/9fff9faffffffcffffffbfbg209/eg29/eg43/efff2fffffffffbfffbg1",
  "1/bf7fffff7g93/bg749/dg19/bg23/bf9fffffffddfffffdffdg15/bf7fffffff9fff9fdfffffffff9f9f",
  "ff1fffffffddff3fff7g37/7g25/dfffffddg26/7fffffffdfffffdfffffffff7g14/dffffffff7g25/beg",
  "47/dg20/bffffffffeg20/bg17/bg11/bg20/ebg25/dg35/ag11/dg129/bfbg20/eff7g21/3f3g27/6ffff",
  "feg35/efffff6g17/eg47/6g15/ddg16/bg35/dcfffffeeg27/cfffcg26/eeg133/dg15/7fffffffff"]

/-- Packed bitset 7 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask7 : Nat := sunMask% [
  "ffdfffffeg11/bfcfffffffffcfcg11/efffaf7fffffffffdfffffag17/afffffefffff9g13/7g15/df7ff",
  "f8fdfffcfcg145/dfdfffafcfff4f0f7fdfbfff2fffff7f5f7fffffffbfffbf6fef3fffffffefafff4f4f7",
  "g13/cf8faf2f2fafcf4fffcfff6f5fff3f4fff7f2f7fffffefff9f8fef5fff6g13/6f7f7f8f9f8fff7f7fc",
  "f5fcfffffff2fffaf6fbfff5fff6f4f3fff3f3g21/6f7fefafbfafefff7f5fff0fff7g15/8f9fcfdfdfcfd",
  "fffbf9fcfffffffff8fff8f6f6fbf5f7fdfffffffefffefffefbfdg11/4f4f8g13/cfdfcfefefag17/8f4f",
  "6fff1f5fffefefefcfcfcfdfffcfffffbg11/5fffffafffffbfffffdg17/7fffff5g11/8g23/eg11/5ffff",
  "f2fffffdg11/6fffffefffff5fffffffffefffff3f7fffffafff3fbfff6f6g11/afffafbfffffffff2ffff",
  "f2f2g27/af2fffff7fffff2fff6f7fff7g11/bfffff6f6fffffffbfffff7g13/3fff7f7fffffffff7g11/7",
  "g11/bg17/7fbfff3fffffff3fffffffff7g11/7f7fffffffffbg23/eg11/2fffff7fff5fffffff2fffeg11",
  "/5feg23/7fff4f2fffefefff4fffff4fefff4fefffdf3g15/df7fff5fbg11/7g11/3fffff7g17/7fffff7f",
  "ffff7g23/7g11/bg23/3g25/dfffafffffefefffffdfffafefffefcfffffffffefffffefeg15/efcg15/ef",
  "dfffefefffafcfffffffffeg11/bfdfffefefffafdg11/bfbfffffff6fffffcf9fff6f3f3fcfdfcg11/ag3",
  "7/df9f8f6f7fefcf1f0fcfff4f4fff1f4f7f5fdg11/cf9g15/9fffff4fffdfffffaf6fffff7fffdfffffff",
  "bfffff7fff7fffffff6g27/0fafffafefff4fcfffcfcfff8g13/efff6f9fffff7g155/dfffffff1fff9f9f",
  "9fffffffdfff5fffffff7g19/bfff9fbf9g13/5fdf1g13/dfffff7fff1f5fff5f3f5fffffdfff9f9fdg19/",
  "6fff7fdfffdg11/4g11/efffffff7fff6fcg23/4fff5f2g11/dfffdf4fff6fffff5g17/cfffffffbfbfffb",
  "g11/afbfff6fffff6f6g15/6fafff7g11/7f3g15/efbfff6g17/6g11/2f7fffffefffafafff7f7fffffbfb",
  "g13/dfffffffbfffdfdfffffffffbfffbfffffbfdfffdfdg23/df9f9fbfbfbfdfffffffffdfffff9fdffff",
  "fffdfffffffff9fbfdfffdfffdfffffdfcfff4fdfdfffdfdfffefff5fdg13/ef6fefffffffcfffeg21/efc",
  "fdf7fefefcfcfcg13/4fffdfffffffdfcfefffcfcf5fcfff9f9fff9fcfffffffdg13/dfcfdfffffffbffff",
  "fffafbfffffffdfffffbfffag13/df9fffbfafbfdf9f9fdfffdfdfff9fdfffff9fdfffdfcfefffffffdfff",
  "dfdfffff9fefffdfffdf9fbf8fffffffdg15/efffafbfdfffdfffafff9fef8g13/dfaf8fbfafff9fafcfdf",
  "ffcfffff8fdfefdfdg11/9fafefdg13/cfffffcfdfffffffff7f7fffffcg15/eg17/4f4g15/df4fffefeg2",
  "1/6f5fff7fffffcf6fffcfcfff6f6fffffffcfffffcf8fff9fdf9fefefffffcfefffffffbfffffffffbfff",
  "ffffcf8fff8f8fdg13/cf8fffefafaf8f9f9fcfffcfffff9fcfffdf9fdfffffefefcfcfdfffffcfffffbf9",
  "fffff7g11/3fff7fffff5fffffffbfffff7fff3f5g29/5fff1fffffbf9fff3fdfffff5fff1f7fffff9g15/",
  "df5fff5fffffffafffffefff7fafffafffffffefff6fffffffafffag13/efffffffff3g13/efff2fafffaf",
  "eg11/efff3fffff7g29/bfffffffffdf5fffffffffef7fffdf4g27/9fffffafag21/afbfffaf0fffff5g21",
  "/efefffcfcfffcf4fbfbfbfafffff6f3f7fffbfffffbf3fffff7fffffff2fffff6fbf3fffff6g27/bfffef",
  "7fefffbfafefff6f6fff3fffffff2g11/afbfefff7f6fffffffffeg17/6g35/efffff6g17/eg11/6g23/7f",
  "ffffefffffeg15/dfdfffcf9fff8fdfcf2f6f7fcfff4fffffff6fffef7fffff5fff5f4f0g21/df9fffffff",
  "ffcf4f4fffff7f6fff6fcfefff7fffffffcf6f9f8fcfffff4fffffffffeg23/4feg11/efffeg19/eg15/cf",
  "cfffffffff4fcfffffdg15/7fffffcfefffcfffff5fdf"]

/-- Packed bitset 8 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask8 : Nat := sunMask% [
  "g50/ag11/dfffffag17/ag11/9g29/df7fff9fffffdfcg151/bfffff4fefffdfffff2g25/efbfffffffefa",
  "fffff6g17/bfaf6f7fefcfffffefff6f5fff3fffffff2f7fffffffffdfbfffdfff6g13/7g37/bfff7fffff",
  "7fbg27/7g17/7g25/9fffffdfffffffbf9fdfffffffff8fffaf6f6g23/efbfdg31/dfcfefefag17/9fffff",
  "ff1f5fffefefefefffefdfffcfffffbg11/5g77/eg11/dfffff3g17/6fffffefffff5g23/efff3fbg21/ef",
  "bfffffffff2fffff2fag29/ag11/3fff6f7g15/bfffff6f6fffffffbg231/efffffefffff7fffffeg29/7g",
  "13/7g11/7g29/7fffff7g59/7g25/dfffbg13/dg47/dg17/dfffffffffbg25/dg11/dg159/bfffff6fffdf",
  "ffffffeg63/bfafffbg11/cfefff8g13/efffeg313/7fff7g37/7g33/7fbg17/7fff7fffff7g27/bfffbg1",
  "1/afbfff6g25/afff7g13/3g17/bg21/6g11/2f7fffffefffefag27/dfffffffbg25/bfdg31/9f9fbfffbg",
  "11/dg15/dfffffffffdfbg21/dfdfdfffdfffffeg23/efffffffcg27/dfdf7fefffffefeg13/7g13/cffff",
  "fcfefdfdfffff9fff9fdg41/bfbg17/ag15/dfffbfafbfdfdf9fffffffdfffdfffffff9fffffffefefffff",
  "ffdfffdg445/7g11/7fff7g25/5g33/5fffffffdfffffdfffff7fff7fffffffdg29/bfffffefff7fafffag",
  "37/efffffffffbg17/2fafffafeg15/3g35/bg11/dfffffffffeg35/9fffffafag21/afffffffcfffffdg2",
  "7/cfefffcfcfffbfbfffffff6f7f7g33/bfffffffeg27/bfffef7fefffbfag11/3fffffff2g11/efbfefff",
  "7feg69/7g29/7g23/7g33/cfffff8fdfef3fff7g25/5fffff4f3g23/9fffffffffcf4fcfffffffefffefff",
  "ffff7fffffffefefffcfeg57/eg19/eg17/cfffffffffefcfffffdg15/7fffffefefffffffff7fdf"]

/-- Packed bitset 9 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask9 : Nat := sunMask% [
  "g22/dfffffffffefdg15/ef7g77/7fffefdfffeg149/dfffffdfffff5fffdfffff6fffff7f5f7g17/7g13/",
  "5f5f7g13/eg11/cf4g19/7f6g11/dfcg25/7fcfffdfffff7fcfffdfffffff6fffff7g17/7g29/effffffff",
  "f7f5fffdg19/cfffffdfffffdfffffdfdfffffffffcfffdf6fffff5f7fdfffffffeg11/dg11/7f7g15/cff",
  "fdg23/dfff7fff5g17/dg21/dg17/dg17/7g53/7g11/dg11/7g27/7g11/7fffffff7g15/eg11/7g43/7fff",
  "ffffff6f7g51/7fff7f7fffffffff7g11/7g43/7fffffffff7g11/7g47/7fffff7fff5fffffff6g15/dg37",
  "/efffdfffff5fffffdfffffdg17/dg463/7fffff7g17/7fff7g35/7g11/7fffffffeg21/7g171/5fffdfdf",
  "dg61/dg23/7fffffffff7f7fffffffdfffdfdfdg23/7fffffdg11/dg19/7g33/5g17/df7fffffffff5g17/",
  "dg25/efffff6fffff6f6g15/7fffff7g11/7f7g15/eg23/6g23/efefffff7g147/dg13/dfdfffdfffffeff",
  "f7g17/6fefffffffdg37/cfcfdg17/dfffffffdfdfffffcfffdfcfffdfdg13/dg13/dfcfdg61/dfdfdffff",
  "fdfdfffdfffffffdfffffdfdg15/dfffffdg23/dg19/efffdg29/dg31/efffdg11/dg305/dg17/7fffffff",
  "ff7g13/7fff7f5g29/dfff5fffffffdfff7g19/dg29/eg11/eg11/efff7g35/7g13/efff7g19/eg49/dg11",
  "/efffffdfdg33/eg29/efdfffffdg27/cfdg177/7g41/7g29/7g63/cfdfdf6fef7g13/6g11/5fffff5g23/",
  "dg11/efff7fffff7f6fffffffefff7fffffffdf7fffeg41/6g17/eg37/dfffffffff4fdfffffdg21/dffff",
  "fefffffffff"]

/-- Packed bitset 10 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask10 : Nat := sunMask% [
  "g22/dg27/ef7g77/7g159/dfffefdfff4f4fffdg33/7fffffffefefff7f4f7g13/cg11/cf4fffffffff5g1",
  "1/6fffffffefffdg23/efff7g37/7fff7fffffff7g35/efffff5fffdg19/dfffffdfffdfdfffffdfdg13/d",
  "g31/dg29/cfffdg23/df7f7fff5fffffeg11/dfffdg17/5g35/7g53/7g23/7g11/dfffffffffeg41/eg49/",
  "7fffff7fffffffffef7g21/eg205/5g41/7g11/dg29/dg445/6fffdg35/7g35/dg17/dfefffdg13/efff7g",
  "179/dg65/dg67/7fff7g37/7g29/7fff7g19/7fffffffff7g43/eg35/7g11/7f7g15/eg23/6g23/eg29/dg",
  "41/dg27/dfffffffdfffffffffdfffffdg27/dfffdfffffffefff4fdfdg33/eg11/eg25/dfffffffefeg15",
  "/7g11/dfcfffffffffdfdfffffdfffdfcg41/eg45/dfdfdfdfffdfdfffdfffffffdfffffdfcg21/dfffffd",
  "g37/efffdfffffffeg21/dg17/dg13/efffdg11/dfffffdg93/5g29/7g221/7f5g29/5fff5fffffffdfff7",
  "fdfffffffffdfffffffdg29/efffffefff7feg41/efffffffff7g13/efff7fffffffeg61/dg47/dfffffeg",
  "31/5fffff5g21/eg227/7g29/7g51/dfdfffcfffffcfffdg31/5fff5f4f5g21/dg11/cf5f5fffff7f6g11/",
  "7fffffffeg65/eg37/dfffffffff4fdfffffdg21/eg13/df"]

/-- Packed bitset 11 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask11 : Nat := sunMask% [
  "g50/ag17/bg17/eg11/bg31/7fffbfdfffefdg157/4f8f7fdfffff2g23/7fffbfffffffffbfff4f5f7g15/",
  "bfffffffffcg15/bfffffff2f7fffffffff9f9fffdfff7g13/7f7f7fffffffff7f7g19/7fbfffffffefff3",
  "fff7f3g37/7fffffffff7g15/bfbfefffffdg19/8fffffff7g23/eg15/dfdg17/dg27/5f6fff1f5fffefef",
  "ffffffffdfffffffffbg11/dg11/bg77/7fffffafffffdg11/6fffffefffff7g157/7g13/3g27/7g43/7g2",
  "1/7f7g109/6g11/efffff6fffffeg29/7g13/7g11/7g29/7fffff7g59/7g25/dg17/dg47/dg17/dfffffff",
  "ffbg25/dfffffffffbg13/bfffffffff6fffffcfdfffff3f7g57/dfffffffffcf1fcfffff4fffffdf4f7ff",
  "fdg11/cf9g21/6g35/7g11/7g27/3g17/efffffag13/efffeg313/7fff7g37/7g33/7g17/dg11/5g17/dff",
  "fffffffbg15/afbfff6g29/7g11/7f3g17/bg33/2fffffffefffafag165/dfdfffffdfffffeg21/efeffff",
  "fffeg27/efffffffffdfcfcg13/cfffdfffffffdfcfffffcfcfdfdg447/df9g45/dfbfffdf9g17/9ffffff",
  "fffbfbfffffffdfffffdfdfffdfbg21/dg13/7g11/7g23/7fffff7g33/5fffffffdg23/dg17/dg21/7feg5",
  "1/3g17/2g23/bfffff7g29/bfffffffffdg11/eg35/bfffffafag29/cfffffdg21/efefffcfcfffcfdg171",
  "/7g41/7g87/cfbfff8fdfff7fff7g19/7fffff7fffff5fbg23/9fffffffffefffefffff7fffffefcfffff7",
  "fffffffffef9f9fffffff5g51/eg19/eg15/cfcg11/cfffffdg15/7fffffcfefffffffff5fdf"]

/-- Packed bitset 12 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask12 : Nat := sunMask% [
  "fddg16/dg30/bg10/5ff7fffbg17/bffff5ffffff9ffff7ffdffddfdg14/5df7fffbffff5dfdg146/dg10/",
  "4dcf6fdfffff6e6g21/4fcfbfdfffeffc8f7f4c4f7g14/d9faf6e7fefceffffeeff6fffff3fffffff6f7g1",
  "1/bfffdc4f6g13/767g10/e7g22/79fff7fffff74bfff7f3g16/59fff373g10/6ffffff1fffff7fffbg11/",
  "bfbffff45fffff9fbg13/8fafffff3fbg21/cf9fdfffcfffffffcf8f8g15/dfcfef8fag15/9f9f9fffff1f",
  "5fffefffafafbfafdfdfcfffffbffffffffcffdffdg32/dfffffdg32/cffaffffffffeffcffeffaffeffbg",
  "11/effeffag163/66g12/6g23/bfff7ffffff6ffffeg30/73g10/73fffffffff6f7ffff6effffeeg35/7g4",
  "0/ebfeg17/7ff63feffffffffeff6ffebfeff6ff7ffffffff6ffefffbffff67f7g13/67ff6fffffff6fff7",
  "g19/e7ffff7fffef6ffffffeffeg17/efffffffeeffeg19/6ffffff6ff6ffffffffeffefffdfffffffffef",
  "efffbfdg27/efdfdfffffffefcfdfefcfcg15/cfdfafcfefbfdg13/efbfffdfffdfffefefefafffefffdfc",
  "ffdbfbfffffff6e7fffceffffff3f3g25/7fffff6fff3f4g18/dbfcf6fffffce3f8fceff4ffc3f1f5e7fff",
  "dg11/eebg21/4effdfffffffeeg22/5fffdfffffff4cff3g23/3fag11/ceff4ffcff8f1eff1f6fffffeeff",
  "efffffbffcffffff9fbg13/aebfffaebfbg19/6g17/ecg17/dff2ffc5faf8f1f8fceff4fffffff9eff9f8f",
  "dffffcffffffbfbg163/7fff7fdg29/dfffff7g11/5g21/7f3g11/dfffdg31/dfffffff9g15/af8fff6f6g",
  "27/7g11/7f1g17/9fffffcfffff7g21/2fffffffefffafafffffeg21/dddg27/dfff9fdfffdffdffdg20/d",
  "9f9fbfffbg11/dffd9fff9fffbfffdfffffffffbfbfbffffffffdg10/dfdffffddffffeeg21/efefdfffff",
  "cfffffffceg18/effffceffffeffeffffffffcdfffdeffdfffffffcecfefffefefdedg447/5f5f5fffffff",
  "bf3g21/dfbf9fffffff551f5f551f5g15/9f5f75ffbf9f1f9fd7ff5ffd9f9f17ff1fffffffd5df7fffffff",
  "fdff5ffdg10/76g10/7fff7g19/77ffff5fffcfd4ff5g20/dff5ffcffefd7ffffd7fffff6ff6ffeffffdff",
  "fffd5g10/ddg16/7fff6faeg34/7fffff67ff3ff7g17/7ff2faeffafb6g11/effbff6ff3g17/bg11/bffff",
  "fffffdfdffffffffebg25/dffffffffe9f9fffffag21/9fffffffcfffffdg20/edfefffffaffedfcg13/66",
  "6f6fffag27/6fefffffffeg27/bfbf6f6fefffbfaff6ff6ffe3f7fffffff2f7fffefefafafafafff7f6g13",
  "/676fffffefff3f6g22/7g10/efefff676g17/efffbfffffff7ffff7fffff77fff7g12/7ffffbfeg11/dg1",
  "0/47f4fcd9fff3fff7g19/5fffff5fffff443fffcddfdg20/ebfffcfffcfffff7fff7fefffffff7f7ffffc",
  "dfeffffffff45f4g51/eg16/7ffeg14/defcffcfffff6fffff7ffdffffffff77fdfff7ffff4efeffefffff",
  "57fdf"]

/-- Packed bitset 13 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask13 : Nat := sunMask% [
  "g50/bg10/dg24/bg43/7fffbg178/e7g34/ceg23/bfffff7ffffefffffeg18/7g11/bfffff6g53/bfff7ff",
  "fff7g29/7g19/bfffffffffbg13/bg13/bg13/bfbfffff3fbg21/ef9fffffeg11/dg17/cfefefeg17/df9f",
  "ffff9f7fffefffafffbfbg11/bg47/dg59/bg201/6g23/bfff7g65/6f7ffffeeg142/effffffbffffeg58/",
  "7fffef7g35/efffeg19/6ffffffeff6ffffffffeffeg19/bg33/dg35/dfffffffbg17/bfffdg51/7f7g59/",
  "df7fffffdfffdfdg11/5f7fffdg84/cg28/eg11/cefffffeff8f1fff1f6fffffeeffefffffbffeffffffbf",
  "bg13/aebfffaebfbg38/dg20/efffffff8fff8fceg10/9fff9faffffffcffffffbfbg205/7g91/bg15/bfa",
  "fff7f6g27/7g65/3fffffffefffffeg755/3g23/bf9fffffffddfffffd7f5g15/bf5fffffff9fff9fdffff",
  "fffbf9f1fff1fffffffddff7g11/7g25/7fff7g31/dg27/5fffffffdfffffdg59/beg68/bfefffeg23/bg1",
  "7/bg11/bg20/ebg25/dg47/dg38/effeg87/bfbfefffffffffbffefffffebfffffffffag11/efbfbg27/ef",
  "ffff6g41/7g45/7g19/eg27/efbfff3fff7g31/5cg34/cfffcg11/efffffff7f7ffffeffeffffffffeff7g",
  "89/dg29/dg21/7fff"]

/-- Packed bitset 14 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask14 : Nat := sunMask% [
  "g50/bg35/bg11/bfffffffdg23/7g11/dg157/cfcfffdfffff6f6g31/efffbfff4f4f7g15/9fffef7fefcg",
  "23/6f7g11/bfffdfff7g51/bfff7fffff7fbfff7g43/bfffffffffbg11/bfbg27/8fffffff7g23/eg15/df",
  "dg17/dg23/dfff9fffff1f5fffefffffafffffdfffffffffbg11/dg77/eg17/afffffbg11/efffffeg163/",
  "eg13/7g23/bfff7g11/eg31/7g21/6f7g177/eg35/efffff7fffff7g35/eg23/6g25/dg15/bfdg47/dg17/",
  "dfdfbfffffbfdg15/bfffdfffdfffffffffbfffffffffdfffbfbfffffffefffffcfffffff3f3g57/bfffef",
  "ffffcf3f9fcfff5fff3fff5f7fffdg11/efbg21/cfffdg43/5g27/3fag11/cfff5fffff8f5fff5f6fffffe",
  "fffeg15/9fbg15/bfffafbfbg19/6g17/eg21/2fff7fef8f1f8fdfff5fffffff9fff9f8fdg219/7g33/7fb",
  "g15/dg39/bg15/afbfff6g29/7g31/bg33/2fffffffefffafafffffeg735/dfdg11/7g23/bfbfffffffdfb",
  "fff5f1f7g15/9f5fffffbf9f1f9fdfff5fff9f9f1fff1fffffffdfdf7g11/5g25/7fff7g19/7fffff7fffe",
  "g29/5fffffefdfffffdfffffffffefffffffdg17/dg23/eg35/7fffff7g27/2fafffag17/bfffff3g29/bf",
  "ffffffffdfdfffffffffbg35/bfffffffag29/cfffffdg33/dfdg171/6g39/ef6g41/7fff7g19/eg11/dg1",
  "5/cf9fff7fff7g19/7fffff7fffff5f3g33/efffefffff7fff7fefffffff7fffffffdfeg11/5g89/dg17/d",
  "fffffffff7fdfff7g17/7fdf"]

/-- Packed bitset 15 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask15 : Nat := sunMask% [
  "ffdg47/bg17/bg17/bg11/9g29/df7fffbg167/eg35/efbfffffeg27/bfafff7feg11/6fffff3fffffffff",
  "7g11/bfffff6f6g13/7g37/bfff7fffff7fffffffbg21/7g29/bg13/bg13/bg13/afffffff7g23/efbg15/",
  "cf8g15/dfcfefefag17/df9fffff1f7fffefffefefffefffffefffffbg11/dg41/dg35/eg11/cfffffag17",
  "/efffffeg163/7g41/7g65/7g179/6g11/7g29/7fffff7g35/eg23/6g25/dfffffffffefeg53/dg17/dfdf",
  "efefefbfdg13/efffffdfffdfffefefffefffffffffeg13/7g13/7f7g59/cf7fffffdfffcfdfff4fffffff",
  "5f7fffdg35/4fffdfffffffeg63/bfag11/cfff4fffff8f1fff1f7fffffefffeg17/bg13/afbfffafbfbg5",
  "9/afffffaf8f9f8fdfffdfffffff9fff9g15/bg165/7fff7g37/7g35/bg55/bg15/afbfff6f6g27/7g13/3",
  "g17/bg33/2fffffffefffefag743/5g11/7g23/bfbfffffffdfdfffff1f5g15/9f5f7fffbf9f1f9fdfff5f",
  "ffff9f1fff1fffffffdfdf7g11/7g13/7g11/7fff7g25/7g33/5fffffffdfffffdg17/dg41/bg69/afafff",
  "ag17/bfffffbg29/bg11/dg45/dfffffffag21/bfffffffdfffffdg29/efffffeg13/6f7f7g69/bfff6f7f",
  "efffbfag11/7fffffff2g11/efbfefff7feg13/7g13/eg41/6g17/efffbfffffff7g15/7g19/eg25/dfeff",
  "fff3fff7g25/7fffff5g35/cfffcg11/efffffff7fffffffffeg63/eg19/eg17/cg17/dfffffffff7fdfff",
  "7fffffefefffffffff7fff"]

/-- Packed bitset 16 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask16 : Nat := sunMask% [
  "g50/bg13/7g21/bffff7g11/7ffffffffdg14/7ff7ffffffff7g173/e6g34/dg24/bffffe7ffffefffffeg",
  "18/7g16/eg53/7bfff7fffff7dg29/7g11/7ffffffbg28/7g22/bfffffff7g23/eg63/9fffff1f7fffeg21",
  "/bg86/dg20/bg201/6g27/7g42/7g11/77fffffffff6ffffff6g208/e7ffff7fffff7g27/efffffffefffe",
  "g19/6ffffff6ffeffffffffeg68/dg23/dg29/dg51/7f7g31/7fff7g31/dfffdfdfffffff7fff5f7fffdg8",
  "3/5dg28/eg11/cefffffeff8f1fff1f6fffffeeffeffffffffeffffffbfbg14/ebg27/eg36/dffaffcffef",
  "9fff9fdg11/9eff9fag221/7g33/7g57/bg15/afbfffef6g27/7g37/eg27/2fffffffeg761/bg33/dd7g23",
  "/bf5ff5ffff9fff9fd7ffffffbf9f17ff1fffffffd5ff7g11/7g29/7g19/77ffff7fffefdfff5g23/5ffef",
  "fefd7ffffd7fffff6ffefffffffdg42/eg68/bfeeffeg23/bg50/ebg73/dg38/eg172/7f6g76/7fffff77f",
  "ff7g49/bfffffff7g32/d7g28/effffffffcg11/efffffffff7ffffeffeffffffffeff7g89/dffffffff7f",
  "ffff7g11/77fdffffffff7g11/7ffff"]

/-- Packed bitset 17 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask17 : Nat := sunMask% [
  "ffc44f4f5c6fff666ffff44fffffff4f444fffffff6f666f4f4f4f4ff56fefdedfffeeef4f4f4fff5f5f4f",
  "ff4f4f45ff6f677f4f4cff4ff4ff4f544f4ff4ffcf454fffdf5fcfcccffffcfffffcfffffdfffffcg11/cg",
  "11/cg17/efffffcfffffcg17/cfffffefffffdfffffcfffffcfffffdfffffdg11/effcfc4cf6f4c6f4f44c",
  "fdfff5fffffff4f554fffffff4f446f6f4f4fffffffcfcedf5f444f5f444fffdfffcfff5f4f444f6f667f4",
  "f5c4f4ff4cf4ff44f6ff6ffcf45cfcfcdcffffdcfcfff4f6fff6fefff6fcfff4g11/cfffffff4fff6f4fff",
  "7f6fff6fffff7f5fff6f4fff6fffff5f4fffcf4fff4f6fff7f6fff6f4fffcf6fff4fffffffcfffcfcfff4f",
  "cfffdfcffc4f5f546fff544ffff44fffffff5f555fffffff4f56ef4f5f5f4ff46fffffff5f5fff4f544fff",
  "5f5f4fff4f4f544fffffffff5c5ffffccf4f54ff5ffdffcf574fcfd44fcffdcfcfc64f4fc66fcfcecfcff6",
  "6fffffffcfcecfffffff4f476fcf4f4f7ff77f4f4f5f5f465f4f464fffdfdf4fff4fdf5f5f6f66ff4f4e6f",
  "6ff6efcfeecf4ff6ffef475fcfceefcfcfdffff65fff467fff575fffff5fffffffff4e5fffffffff577fff",
  "4fdffff65fffd6g10/465fffff5fffff5fff667ffff67fff5f5ffff6dfff467ffffeffff47dfffd65fffce",
  "dfcfc44f4f4c6fffffffcff44fffffff4f444fffffff5ffc6f6f4f4f4ff44f4f465f5f444fcf444f7f5f5f",
  "6fff4f4f4c4f6f667f6f6e6f4ff4cfffffff4ff4ffffffffcfcc4fcfcecfcfff4fcffdef4ff5fffff54fff",
  "ffff4ff54fffffff4ff56fffffff5ff55f4ff75fffffff4ff54f7fff5g10/56f6ff77fffffff4ff5dfcffd",
  "cf4ff5ffcfff4fdff55fcfffcfdffdffdfddffffdg15/dfddffffffffdfddffdfdfffffffffdfdffffffff",
  "fdfdfffffdfffdfffffdfddffffffffdfddffdffdffdfddffffffffdffdg16/cccfcfceefefeeeffffdcff",
  "fffffcfcfcfffffffdffdffcfcfcfcffdcfffffffdfcfcfcfcccfffdfdfcfffcfcfccffeffeffdfcccfdff",
  "dffcfcccfcffcffcfcdcfcfcccfffdccfcfc45f4f446f4f544fdffc4fffffffcf464fffffff4ff46f5f5f5",
  "f4ff44fcffe5fffffff4f544fffffdf5fff4f4f444f6f677f4ffc6f4fffdf4f444f5ff5ffcf454fcfd64ff",
  "fcccfffc64f4ff66f4ffecffff66fffffff4f4f4fffffff4f466f6f4f4fffffff4f465f5f475f4f4e4f7fd",
  "f5f4fff4f4ff64f6ff67fcfcfcf4ff6cg10/6ffcf475ffff77fffeeeg147/d7dfffffff4f465fcff74ffff",
  "fff4f474fffffff4f466fcfcfcf4ff64f4f465f5f464f4f464fff5fdfcfff4fffffff6f667f4f4eff4ff6f",
  "f4f664f4ffeffcf474fcfc64fffceefcfc44fcfccef4f4c4fcff45fffffff4f444fffffffffccff5f5f5f6",
  "ff6ffefcedf5ff44f6f676f7f5f5f4fff4f4fc44f6f667f4f4c4f4ff4ef5f444f4ff4ffffffffcfc44g13/",
  "7ff7ff7f77ffeff6ffffffff7f77ffffffff6f76ff6f7fff6fffff7f77ff7f76ff6f76ffff7fffefffff6f",
  "76ffffffff6f7eff6ff6ff6f76fffff6ffffffffeff6fffffeffefe67f4f4c7fcf445fdff47fffffff4f44",
  "ffffffffcfccff4f4f5ffff45f4f465ffff65f6f445fff5f5fffff5f4f445f6f667f6f4c5f5ff5df4f445f",
  "5ff4fffff77fefe6ffcfccffcffe4f4f4e6f4f4e4fcffeffffffff6f6e6g13/6f6f6fffffff4f4e5ffffff",
  "f6f6e6f7f5f5f5fff5f4fce4f6f6fff5fdf5fffffffcffe4ffffeffcf4fffcfce4fcfcfffdfcdcfdfcceff",
  "fcccffffeefffffffdfcccfffffffdfccffdfcfffdg11/dfdccfdfcccfffdfdfdfffffdfdccfffeeffdfce",
  "cfdffcdfdfcccfdffcffdfcdcfdfcccfdfccffcfec4fcfecef4f6fcfcffc6fffffff5f7cffffffff4f6c6f",
  "ff6f4f4ffe4f4f6e5f5f6c4f5f6c4f7f7fdfffff4f4f6cfffffe7f5f7d5f6ffccf4f6c4f4ffcffef6f6fdf",
  "ecffcfeccfcfc44f5f466fdfcceg13/cfcccfffffff4f446f4fcf6f5ff44fffffff5f444fff444f7f7f7f4",
  "fff4f6f666f6f667f4f4eff4ff5cf4f444f4ffcffcf4f4fefcf4fdfdddg145/dfd55f5f557f5f57ffdff55",
  "fffffff5f5d7fffffff5f757f7f5f5f5ff55fff575f5f5f5f7ff77f7fdf5f5fff5f5f575f7f777f5f5dfff",
  "ffddf5f555fdffdffdfdddfffd55fffffffcfc44fcf446fcf444fcff44fffffffcff44fffffffef666ffff",
  "fffcff4cfcf4e5fff445fcf444fffffffcfff4fcf444fef66ffcf4c4fcff4cfcf44ffcff4ffdf454fefe66",
  "fefcfcfffccefffc4efffc44ffff44fffffffffcf4fffffffffcceg10/46fffd75fffc54fffc4cfffdf5ff",
  "fff4fffc44fffe77fffcc4ffffcg11/5g10/c44fffffffcfc4ff4f44ff4f4cffdg11/4f44ffffffffcf44f",
  "f4f4fff4ff4ff4f4ffffff4ffff44ffffdfff4fffff4f44ff6fe6ffffffff6ff4ff4f64ff5ff4ffffffffc",
  "fc4fffffcffffc4fffffceg21/4f4fffffffffccefffcf6fffffffff465fff444fff6e6fff5f5fffff4fff",
  "cccfff66ffffcc6fffffcffff54ffff4fffff75ffff44fffcccffffc4f5f456fcfff4fcff44fffffffcf45",
  "4fffffff4f446f4f4f4f4ff54f4f465f7f5f5f6f66ef7f5f5f4fffff4f444f6f667f4f4c4f4ff4cfcfccef",
  "5ff5ffff454fefeeefcfcccfffc4ffff666fff444fffff4fffffffff64cfffffffff446fffcf4ffffecfff",
  "465fff666fff444fff7f5fffffcfff445fff667g11/cg10/4ffffcdfffff6fffffcdf"]

/-- Packed bitset 18 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask18 : Nat := sunMask% [
  "ffc44f4f546fff666ffff44fffffff4f444fffffff6f666f4f4f4f4ff54fcfdedfffeeef4f4f4f7f5f5f4f",
  "ff4f4f45ff6f677f4f4cff4ff4ff4f544f4ff4ffcf454fdfdf5fcfcccffffcfffffcfffffdfffffcg11/cg",
  "11/cg17/efffffcfffffcg17/cfffffefffffdfffffcfffffcfffffdfffffdg11/cffcfc44f4f446f4f444",
  "fdfff5fffffff4f554fffffff4f446f4f4f4fffffffcfcedf5f444f4f444fffdfff4fff5f4f444f6f667f4",
  "f5c4f4ff4cf4ff44f6ff6ffcf454fcfcdcffffdcfcfff4f4fff6f6fff6fcfff4g11/cfffffff4fff6f4fff",
  "5f6fff6fffff7f5fff4f4fff4f7fff5f4fff4f4fff4f6fff7f6fff6f4fffcf4fff4fffffffcfffcfcfff4f",
  "cfffdfcff44f4f546fff544ffff44fffffff5f555fffffff4f546f4f5f5f4ff44fffffff5f5fff4f544fff",
  "5f5f4fff4f4f544fffffffff5c5ffffccf4f54ff5ff5ffcf554fcfd44fcffdcfcfc64f4f466fcfcecfcff6",
  "4fffffffcfcecfffffff4f476f4f4f4f5ff75f4f4f5f5f465f4f464fffdfdf4fff4f5f5f5f6f66ff4f4e4f",
  "6ff6efcfcecf4ff6ffcf475fcfcecfcfcfdffff65fff467fff575fffff5fffffffff465fffffffff577fff",
  "4f5ffff65fff56g10/465fffff5fffff5fff667ffff67fff5f5ffff6dfff465ffff6ffff475fffd65fffce",
  "dfcfc44f4f446fffffffcff44fffffff4f444fffffff4ff46f4f4f4f4ff44f4f465f5f444f4f444f7f5f5f",
  "4fff4f4f444f6f667f6f6e6f4ff4cfffffff4ff4ffffffffcfc44fcfcccfcfff4fcffdef4ff5fffff54fff",
  "ffff4ff54fffffff4ff56fffffff5ff55f4ff75fffffff4ff54f7fff5g10/54f6ff77fffffff4ff5dfcffd",
  "cf4ff5ffcfff4fdff55fcfffcfdfddffdfddffdfddg14/dfddffffffffdfddffdfdfffffffffdfdfffffff",
  "ffdfdfffffdfffdfffffdfddffffffffdfddffdffdffdfddffffffffdfddg16/cccfcfccefefeeeffffdcf",
  "ffffffcfcdcfffffffdfddffcfcfcfcffdcfffffffdfcfcfcfcccfffdfdfcfffcfcfccffeffeffdfcccfdf",
  "fddfcfcccfcffcffcfcdcfcfcccfffdccfcfc45f4f446f4f544fcff44fffffff4f444fffffff4ff46f5f5f",
  "5f4ff44f4ff65fffffff4f544fffdfdf4fff4f4f444f6f677f4ffc4f4fffdf4f444f5ff5ffcf454fcfd44f",
  "ffcccfffc64f4ff66f4ff64ffff64fffffff4f4f4fffffff4f466f4f4f4fffffff4f465f5f475f4f464f7f",
  "5f5f4fff4f4ff64f6ff67fcfcfcf4ff6cg10/6ffcf475ffff77fffeeeg147/d75fffffff4f465fcff74fff",
  "ffff4f474fffffff4f466fcfcfcf4ff64f4f465f5f464f4f464f7f5f5f4fff4fffffff6f667f4f4eff4ff6",
  "ff4f464f4ff6ffcf474fcfc64fffcecfcfc44fcfccef4f444fcff45fffffff4f444fffffffffccff5f5f5f",
  "6ff6ffcfcedf5ff44f6f676f7f5f5f4fff4f4f444f6f667f4f4c4f4ff4cf5f444f4ff4ffffffffcfc44fff",
  "ffffefffff7ff7ff7f77ffeff6ffffffff7f77ffffffff6f76ff6f7fff6fffff7f77ff7f76ff6f76ff7f7f",
  "ffefffff6f76ffffffff6f7eff6ff6ff6f76fffff6ffffffffeff6fffffeffefe67f4f447f4f445fcff45f",
  "ffffff4f44ffffffffcfccff4f4f5ffff45f4f465ffff45f4f445f7f5f5fffff5f4f445f6f667f4f4c5f5f",
  "f5df4f445f5ff4fffff77fefe67fcfccdfcffe4f4f4e6f4f4e4fcffeffffffff6f6e6g13/6f6f6fffffff4",
  "f4e5fffffff6f6e6f7f5f5f5fff5f4f4e4f6f6f7f5f5f5fffffff4ffe4ffffeffcf4fffcfce4fcfcfffdfc",
  "dcfdfccefdfcccffffeefffffffdfcccfffffffdfccffdfcfffdg11/dfdccfdfcccfffdfdfdfffffdfdccf",
  "ffeeffdfcccfdffcdfdfcccfdffcffdfcdcfdfcccfdfccffcfec4fcfecef4f6f4fcffc4fffffff4f7cffff",
  "ffff4f6c6fff6f4f4ffc4f4f6e5f5f6c4f4f6c4f7f7f5fffff4f4f6cfffffe7f5f7d5f4ffccf4f6c4f4ffc",
  "ffef6f6fdfecffcfeccfcfc44f4f446fcfcccg13/cfcccfffffff4f446f4f4f4f4ff44fffffff5f444fff4",
  "44f7f7f7f4fff4f6f666f6f667f4f4cff4ff5cf4f444f4ff4ffcf4f4fcfcf4fdfdddg145/dfd55f5f557f5",
  "f55ffdff55fffffff5f555fffffff5f557f5f5f5f5ff55f5f575f5f5f5f7ff77f7f5f5f5fff5f5f555f7f7",
  "77f5f5dfffff5df5f555fdffdffdfdddfffd55fffffffcfc44fcf446fcf444fcff44fffffffcff44ffffff",
  "fef666fffffffcff44fcf465fff445fcf444fffffffcfff4fcf444fef66ffcf4c4fcff4cfcf44ffcff4ffd",
  "f454fefe66fcfcfcfffcccfffc46fffc44ffff44fffffffffcf4fffffffffcceg10/44fffd75fffc54fffc",
  "44fffdf5fffff4fffc44fffe77fffcc4ffffcg11/5g10/c44fffffffcfc4ff4f44ff4f44ffcg11/4f44fff",
  "fffff4f44ff4f4fff4ff4ff4f4ffffff4ffff44ffffdfff4fffff4f44ff6f66ffffffff4ff4ff4f44ff5ff",
  "4ffffffffcfc4fffffcffffc4fffffceg21/4f4fffffffffccefff4f4fffffffff465fff444fff666fff5f",
  "5fffff4fffcccfff66ffff4c4fffffcffff54ffff4fffff55fffd44fffcccffff44f4f456f4fff4fcff44f",
  "ffffff4f454fffffff4f446f4f4f4f4ff54f4f465f5f5f5f6f666f7f5f5f4fffff4f444f6f667f4f4c4f4f",
  "f4cfcfcccf5ff5ffff454fefeeefcfcccfffc4ffff666fff444fffff4fffffffff444fffffffff446fff4f",
  "4ffffccfff465fff666fff444fff5f5fffffcfff445fff667g11/cg10/4ffffcdfffff6fffffcdf"]

/-- Packed bitset 19 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask19 : Nat := sunMask% [
  "f0431ffffffff00f14fc9b9cfafbaef00b44fffffff1f3cff2a366f88b8cfffffff807f5fc4f44f00304f0",
  "0324f44755ff3327f557f5f2030ff2fb26f2672ef44f65f99f9df0035f001b9fffffff1013549fdb8e2a3b",
  "66509b05c2130435f3f522bf26101384ffffff0a1f250f17fc6013041033a48f5304a37f377f5f4402130f",
  "445f4400530c4df76fccdfcc7233761c031fffffff1c0f148f9bac2e63275c4f44cc8b8e3df3953fb3269c",
  "cb8c5d3f150d07252e6f66ffffff0c03f58c4304ee2f27ccdfcc0e030f0c5b040e4b2efc4ff58c8b8c5c03",
  "5415335fffffff1533559dbbddff3b77fdbbdddd335fffffff37b3f71533d5553f555537753d335575b355",
  "1573559d7355b7337f7777771f33ff957b5515f35dffffff9dbbfd55775504431fffffff1447158ddbcc2e",
  "7326544b44d6474cf4f7c43fe327144384557fff0457250c435c666b144447448ccb8cfffffff5775f0653",
  "0f044f0414433ceeefef8ccb8cdccfdcg13/89b9cfcdfccfaa326f08b1cf08304f0f384f7f777f19384fff",
  "f9dfffffffaf3f6f89b8cf08304f0cf44fffffff6f766f2a32ff8cb8ef1c70cf4e767f8ab8cf88f5409031",
  "fffffff1837f48e9bcc3a23a7599b55d80344acfb8c6aa3a6180b85dd3f150907254c4744680304880304f",
  "fffffaa23274c4f540a030f484b2f08f30c4d676588cb8c78fb5402f35fffffff3603968f9b9faf232f520",
  "f06ca8b8e22f386f2a326120386573f178affaf1f1357f20bf64647cfa26326e22f27766f6602630f024f0",
  "602470ef6476faaabaeg18/5d5f5cffffff3b3377589b44c0934422ffcff2bbf65113d5ffffff0017e50a1",
  "344f0134c005344805364eabbef4c574452174ff4db5411535d4657e5ffffff745754222bffffffff322b3",
  "6ffffff2bab26fbabaee22b2666fff662eb263f2baf773f37222fa72a2bf6662b26222b76ffffffa22b276",
  "66f66aaabaf32eb26226b2e66ffe7fabbfe322b761f1b9fffffff501bfc8c9b8c2a3bae501b8df01b8c20f",
  "b8f22bfae125b8c553fdd201fad081bcc6f1b8c081f8c845b8ea23bff445fcc061f8f005bcc405b8e4c5fe",
  "d88fb8c103bdc6a2b3fffffff7a2bb6ccdbeeea2b26d88b8ee88b8e69fb866aab26ffffff5dff1748ff274",
  "88b46791b26480ff6cfeb46ea2b274c4f464a0b0f494b46d9db9fffffffc88bfef80b56g12/1003148c9b8",
  "c3b3337700b04c0031420f3c422a326f2ffa655bf1dffffff4e4f44f19395111335a84305f3333754f7468",
  "a8baf444f4422438c444765b99b9d3333f7111f1fffffff3223fffc9b8e2a2326d00bf7c0930f20f38666e",
  "76610038657bf170007bf1f8346600326000306815b06a223274c474612034f88cb8e01430ffffffff88ba",
  "e5003560f1g11/13148f9b8c6f67f6ffffffdf1315fff7c42fa326ff8b9fff3f158f07e50f03c46f03240f",
  "43f48f4304af27274f67440f83ffffffff0f434dcfcfed8fcb8d3f63ffff5f5fffffff3f3b77ff9bddffff",
  "ffff1bd5ff5b553ffbd5ffffff3ffbd57f3f55bf1ff53f1b557f5b5fbf1b55bfdbddbf3b77ffdfdd3f1f5f",
  "3f5f553f7b5dffffffbf9bdd3f1b551a235fffffff3a3f948ebb8c2a63275a2b24ea2304aaf3c4ffffff1a",
  "2384ffffff1b3f350a27446a23448bab8c8aeb84ee67777e67ff4e674f6a6b040af38c5e67ef8fabac3a23",
  "54g144/cccfdfffffffdccffecedfcceeefeefccfcccecfccfcffccefefeeddcfcfffffffcccffdeccfecf",
  "fcfcceeefeeccefcceeefefcccfcdcecfcfcccfccffffffcecfedcccfccdecfff1f1f9fffffff100b94fff",
  "fff2a2baf504b86c40b8422fba622bba6100ba455ff9f080fa5fafbef622ba6400b84804bc4a22ba7444fc",
  "4020b8f825f8f004bfc444fe5cccfcc10fbd4baabffffffffbafbfeaebbffabebfefaabfeeefbfeabfbfef",
  "aabfebabbffffffffaaafffafbbfefbbbffaaabfeaaebfeaaabffeeeffeaaafffaaebfeaafffefeefffeee",
  "ffeg150/0f07ffffffff1107148edf8c2ab726512f04f44ff439f7f4f2a72fffffff553ff5000f250807c4",
  "6017f401070480c7a4a227f744674422870f00ff1401478c454765ccdfec18075406235fffffff36237eff",
  "bfdd2f23f6562b64df234426f3c426a3661e23e677bf554627652e23f666234406234686636fa6236f5e67",
  "4c0663cfffffff0663ce4667e5cefffc1f3355g12/391335ec9bac3b33377f1b2ce0136521f3af2fb33f3f",
  "33a4753f353117352f17f4f0132428132fa05324ffffff6cf774aa9baf205b24a0532ffcdffdfbbbbf34f3",
  "7ff88b9ffffffff99b9dfffffffaafeef88f8cfffffff8fffcfffffff9bb9ffdbfddf98fafff8bccfc8b8c",
  "fffffff8cb9cffefeffecfccffabfff8fb8df8cb8cfccfeff9cb8cf8cbdcg144/0f039fffffff3223becc9",
  "b8c2a23a651ff84c00b84fff3f422f3a6f4038f553f950007a50883c4620f8400038f89cb8daf23a76447c",
  "6020b8f66ffe6f0538dffffff88ab8c3223f66f831fffffffd08b3ccc9b8e6fab2effffffc083fc60f3cd6",
  "ae32e5083fc55bf9d408f2d48934cf99bdd40c3fcf0c34ce6f76f44c74c42c34fc8cbad51d31f44c76dd88",
  "bac54df5cf4235ffffffffccbdcffffffff337ff60b4cff0f4cf6f3ccf6a36ef513ddf53f5ff5f76dfc874",
  "cf6676ef4434cfccbccf6636ff4575dfffffff44b4ff4434df4476dfd9bfdf4035d"]

/-- Packed bitset 20 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask20 : Nat := sunMask% [
  "f0031ffffffff00f14fc9b8cfaabaef00b04fffffff0f38ff2a326f88b8cfffffff007f5fc4744f00304f0",
  "0304f44744ff2327f557f5f2030ff26b26f2632ef44765f99b9df0035f00131fffffff1013148c9b8c2a33",
  "26501b04c0130431f3f522bf26101384ffffff0017250f13f46013040013048f5304a23f274f574402130f",
  "445f4400530c44f76fccdfcc3233760c031fffffff1c0f148c9b8c2e23265c4f44cc8b8c3df3952ea3269c",
  "8b8c5d3f150c07252e2f66ffffff0c03f48c4304ae2f27cccfcc0e030f0c4b040c430cfc47f58c8b8c1c03",
  "5415335fffffff1533559dbbdd3f3377ddbbddd5335fffffff37b3771533d5553f551537751d3355753355",
  "153355957355b733777777771733ff157b5515735dffffff9dbbdd55775504431fffffff1443148cdb8c2e",
  "6326544b04c4474464f7c426e326144384557fff0447250c43446443044447448ccb8cffffff55575f0643",
  "0f044b0404430ceeefef8ccb8cdccfdcg13/88b9cfcdfccfaa326f08b04f08304f0f384f7f777f08384fdb",
  "f9dfffffffaa3f6f88b8cf08304f0cf04fffffff6e766f2a32ff8cb8cf0c30cf4c765f88b8cf08f5408031",
  "fffffff1803f48c9b8c2a2326591b15c80304a8fb8c2aa3261803845d3f150807254c4744680304080304f",
  "fffffaa23274c47440a030f084b0f08f30c4c4765888b8c18f35402f31fffffff1203168e9b8e2a232f520",
  "b06ca8b8e22f386f2a326120386573f178affaf1b13576203f646474fa26326a22f2766676602030f024b0",
  "602430ef64767aaabaeg18/545754ffffff3b3377501b44c0134420ffcff2b3f61113d5ffbfff001765081",
  "344601344001344805344aabbef44574402134ff05b4411535d445765ffffff545754222bffffffff322b3",
  "6ffffff2a2b26faabaee22b2666ffe622ab263f2baf773f37222f272a2bf6622b26222b26ffffffa22b276",
  "66f66aaabaf226b26226b2e66ff67aaabfe322b760f1b9fffffff101bfc8c9b8c2a3bae501b8cc01b8c20f",
  "b8f22bbae101b8c553f9d001fad081bcc6f1b8c001b8c805b8ca23bff445fcc021b8f005b8c005b8c445fe",
  "d88fb8c101bdc6a2b3fffffff7a2b36cc9b8e6a2b26d88b8ec88b8e68fb866aab26ffffff5d3f1748ff274",
  "80b46680b06480bf6cf4b06ea2b274c4f464a0b0f484b06d9db9fffffffc88bfe580b56g12/1003148c9b8",
  "c3b3337500b04c0030420f38422a32632ffa6553f15ffffff4c4744711315111315804304b3333744f7448",
  "a8b8f444f4400430c444765999b9d333377111f1fffffff3223fffc9b8e2a2326500bf6c0030f20f38666e",
  "766100386553f170007270f0346600306000306804306a2232744474602030f88cb8e00430efffffff88b8",
  "e1003560f0g11/03148f9b8c6f67f6ffffffdf13156ff7c42fa3269f8b8f5f3f150f07250f03446f03040f",
  "03f48f4304af23274f47440f03ffffffff0f430ccfcfed8f8b8c3f237f7f5f5fffffff3f3b77bf9bddffff",
  "ff7f1b55ff1b553ffbd5ffffff3ffbd57f3f553f1f753f1b557f1b5f3f1b55bfdbddbf3b77ffdfdd3f1b5f",
  "3f5b553f5b5dffffffbf9bdd3f1b550a231fffffff1a2f148ebb8c2a23265a2b04ca23042af384ffffff1a",
  "2384ffffff1b37350a23446a23048aab8c8a6304ee67676e67f64e674f0a6b040af30c4e676f8aab8c1a23",
  "54g144/cccfdfffffffdccfdcccdfcceeefeedccfcccccfccecffcceeefeedccfcfffffffcccfedcccfcce",
  "ccfcceeefeecccfcceeefefcccfcccecfcfcccfccffffffcccfedcccfccdccfdf1f1b9fffffff100b94fff",
  "fff2a2baf500b84c00b8422fba622aba6100b84553f9f000fa5fafbef622ba6000b84804b84a22ba7444fc",
  "4020b8f004b8f004bfc444fe5cccfcc10fbd4aaabffffffffbaabfeaebbfeaaabfefaabfeeaabfeaafbfea",
  "aabfebaabfeffbfffaaafffaaabfefbbbffaaabfeaaebfeaaabffeeeffeaaabffaaebfeaaebfeeeefffeee",
  "ffeg150/0f07ffffffff1007148c9f8c2a2726500f04c447f420f7f4f2a72fffffff553ff5000725080744",
  "6007f4000704804704a227f744474402070f00ff0400470c444765cccfcc10075406235fffffff3623769f",
  "bbdd2e23f6562b44c6234426f3c426a3661623c4573f550627652e23f666234406234486634fa623674667",
  "4406234fffffff06634c466765ceeffc173355g12/311335ac9bac3b33377f1b24e0132420f3af2fb32f3f",
  "13a4753f353117352f13f460132420132fa05324ffffff645764aa9baf205b2420532fecdfedbbbbbf30f3",
  "7ff88b9ffffffff99b9dfffffffaabaef88b8cfffffff8fbfcfffffff99b9dfdbf9df88fadff8bccf88b8c",
  "fffffff8cb8cfeefeffccfccfa8bfff8cb8cf8cb8cfccfedf88b8cf88bdcg144/0f039fffffff3223b68c9",
  "b8c2a23a650fb84c00384fff3f422a3a6f0038f553f950007a50803c4600f8400038f88cb8caf23a74447c",
  "402038f666fe6f0438cffffff888b8c3223f64f831fffffff50831ccc9b8c6aa32effffffc083fc60f38c6",
  "2a32e5083fc55bf1d40872d48834cf99b9d4083fcc0c30ce6e76f44c74c42830fc8cb8c51d31d44c76dc88",
  "b8c54c75cf4035ffffffffc8bdcffffffff337ff40b4cff034cf4f3ccf6a36ef513ddf53f5df4f76dfc034",
  "cf6676ef4034cfccbccf6236ff4474cfffffff44b4ff4434cf4476dfd9bddf4035c"]

/-- Packed bitset 21 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask21 : Nat := sunMask% [
  "f0431ffffffff00f14fc9b9cfafbaef00b44fffffff1f3cff2a366f88b8cfffffff007f5fc4f44f00304f0",
  "0324f44755ff3327f557f5f2030ff2fb26f2672ef44765f99f9df0035f00131fffffff1013549fdb8e2a33",
  "66501b05c2130435f3f522bf26101384ffffff0217250f17f46013041033248f5304a37f377f5f4402130f",
  "445f4400530c45f76fccdfcc7233761c031fffffff1c0f148f9bac2e63275c4f44cc8b8e3df3953fb3269c",
  "cb8c5d3f150d07252e6f66ffffff0c03f58c4304ee2f27ccdfcc0e030f0c5b040e432efc47f58c8b8c5c03",
  "5415335fffffff1533559dbbddff3377fdbbddd5335fffffff37b3771533d5553f555537753d3355753355",
  "157355957355b733777777771f33ff157b5515f35dffffff9dbbfd55775504431fffffff1447158ddbcc2e",
  "7326544b44d64744f4f7c43fe327144384557fff0457250c43546663144447448ccb8cfffffff5775f0653",
  "0f044f0414433ceeefef8ccb8cdccfdcg13/89b9cfcdfccfaa326f08b14f08304f0f384f7f777f19384fff",
  "f9dfffffffaf3f6f89b8cf08304f0cf44fffffff6f766f2a32ff8cb8ef1c70cf4e767f8ab8cf08f5409031",
  "fffffff1837f48e9bcc3a2327591b55d80344acfb8c2aa3261803855d3f150907254c4744680304080304f",
  "fffffaa23274c4f540a030f484b2f08f30c4d676588cb8c78f35402f35fffffff3603168f9b9f2f232f520",
  "f06ca8b8e22f386f2a326120386573f178affaf1f1357f203f646474fa26326e22f27766f6602630f024f0",
  "602470ef64767aaabaeg18/555754ffffff3b3377501b44c0134422ffcff2b3f65113d5ffffff0017650a1",
  "344f01344005344805364eabbef44574452174ff45b5411535d465765ffffff745754222bffffffff322b3",
  "6ffffff2b2b26fbabaee22b2666fff622eb263f2baf773f37222f272a2bf6662b26222b76ffffffa22b276",
  "66f66aaabaf326b26226b2e66ff67fabbfe322b761f1b9fffffff101bfc8c9b8c2a3bae501b8df01b8c20f",
  "b8f22bfae125b8c553fdd201fad081bcc6f1b8c001f8c845b8ea23bff445fcc061f8f005bcc405b8e445fe",
  "d88fb8c103bdc6a2b3fffffff7a2b36ccdbee6a2b26d88b8ee88b8e69fb866aab26ffffff5dff1748ff274",
  "80b46791b26480ff6cf6b46ea2b274c4f464a0b0f494b46d9db9fffffffc88bfef80b56g12/1003148c9b8",
  "c3b3337700b04c0031420f3c422a326f2ffa6553f15ffffff4e4744f11315111335a04305f3333754f7468",
  "a8baf444f4422430c444765b99b9d3333f7111f1fffffff3223fffc9b8e2a2326500bf7c0130f20f38666e",
  "766100386573f170007371f0346600326000306815306a2232744474612034f88cb8e01430ffffffff88ba",
  "e5003560f1g11/13148f9b8c6f67f6ffffffdf1315fff7c42fa326ff8b9fff3f150f07650f03446f03240f",
  "43f48f4304af27274f67440f03ffffffff0f434dcfcfed8fcb8d3f63ffff5f5fffffff3f3b77bf9bddffff",
  "ffff1b55ff5b553ffbd5ffffff3ffbd57f3f553f1ff53f1b557f5b5f3f1b55bfdbddbf3b77ffdfdd3f1f5f",
  "3f5f553f7b5dffffffbf9bdd3f1b551a235fffffff3a3f148ebb8c2a63275a2b24ea23042af3c4ffffff1a",
  "2384ffffff1b37350a27446a23448bab8c8a6304ee67777e67f74e674f6a6b040af30c5e676f8fabac3a23",
  "54g144/cccfdfffffffdccffecedfcceeefeefccfcccecfccfcffccefefeeddcfcfffffffcccffdeccfecf",
  "fcfcceeefeeccefcceeefefcccfcdcecfcfcccfccffffffcecfedcccfccdecfff1f1f9fffffff100b94fff",
  "fff2a2baf504b86c40b8422fba622bba6100ba455ff9f000fa5fafbef622ba6400b84804bc4a22ba7444fc",
  "4020b8f025f8f004bfc444fe5cccfcc10fbd4baabffffffffbafbfeaebbffabebfefaabfeeefbfeabfbfef",
  "aabfebabbffffffffaaafffafbbfefbbbffaaabfeaaebfeaaabffeeeffeaaafffaaebfeaafffefeefffeee",
  "ffeg150/0f07ffffffff1107148edf8c2a3726512f04f44ff431f7f4f2a72fffffff553ff5000725080744",
  "6017f4010704804724a227f744674422070f00ff1401470c454765ccdfec10075406235fffffff362376ff",
  "bfdd2f23f6562b64df234426f3c426a3661623e6773f554627652e23f666234406234686636fa6236f5667",
  "4406634fffffff06634e466765cefffc173355g12/311335ac9bac3b33377f1b24e0136521f3af2fb33f3f",
  "33a4753f353117352f17f4f0132420132fa05324ffffff64f774aa9baf205b2420532ffcdffdfbbbbf34f3",
  "7ff88b9ffffffff99b9dfffffffaafeef88f8cfffffff8fffcfffffff9bb9ffdbfddf98fafff8bccfc8b8c",
  "fffffff8cb9cffefeffecfccffabfff8fb8df8cb8cfccfeff9cb8cf8cbdcg144/0f039fffffff3223b68c9",
  "b8c2a23a651ff84c00384fff3f422f3a6f4038f553f950007a50803c4620f8400038f89cb8daf23a76447c",
  "602038f66ffe6f0538dffffff88ab8c3223f66f831fffffff50833ccc9b8e6fa32effffffc083fc60f3cd6",
  "2e32e5083fc55bf1d40872d48934cf99bdd40c3fcf0c34ce6f76f44c74c42c34fc8cbad51d31f44c76dd88",
  "bac54d75cf4235ffffffffccbdcffffffff337ff60b4cff074cf6f3ccf6a36ef513ddf53f5ff5f76dfc074",
  "cf6676ef4434cfccbccf6636ff4575dfffffff44b4ff4434df4476dfd9bfdf4035d"]

/-- Packed bitset 22 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask22 : Nat := sunMask% [
  "fffbbfffffffffbffefffbfcffffffffbb7dg14/afffffeffeg26/affcfffffdfffbfffff7ffffbf2g11/2",
  "efffffdffffffffeg159/9f8fbfdffbfd2f67ff5f5f7defabeg15/efff5ffffd9f9fbg13/4f97fdef77efe",
  "fffffffffefffffff2f7b3f2f5f3g13/5f4f7dg13/dg12/3f77ffbffdfd377fffffff77bff77f77f775bf7",
  "f7f3f7g13/37f777bd77f5fffffff7f777ff37ffb77fffffff7g13/777f7fffdg15/8ffbfeff73f6ffffff",
  "ffe7feffffffffeff7ffeffeg24/cfdffeg21/3ff1f4fff1f5fffeg11/dfcffeg13/9fbbefffffffaffaff",
  "dfbbdf0fff5fffffff7fff7g37/0ffe4fffffff6ffe6f2ffaffefbffffffafffffe7g173/eefffffff67ff",
  "777g17/eff67f77f7g37/7fffff6fff6f777ffe6ffff6f7ffef6e7g175/eg30/67fff67fffff77fff7g18/",
  "effffeffffffefffeg19/6fff6ef6ffeffffffff6ffffffdg11/dfffffdg47/dg17/dfffffdg17/dg11/dg",
  "39/cedffeff7f76dfdfffffffeeg18/7fffff5fff7g13/4ddffeefffe6eefffffcff6ffe5fff4f5f7fdg35",
  "/99fbbg19/d8g10/ebg10/5dg28/affbfffbf3bffcf76ffaffaf4fff7f3fffafccf76fffffff7fffffff9f",
  "bfffffffbbfbfffebbfeaabffff13bf7d1fbg26/1g17/81ff26f15be6aff3affffffff2136f9fdbbf8fdfb",
  "g13/545f7eg156/bg27/77g12/7ffff7ffffffbg17/bfff77ffffffbg23/7fff7g20/bbbg14/afbffcee67",
  "f77f3bffee7ff6g12/7f67f6g24/ebaffcfeeffffef7fffef7fffe77ffffffff3ffffdfee7ffffffff7e6f",
  "feg145/dg10/dddfffffdffdfffffffddffdceefeeffffffefeffeffefefffffffddg16/efeffffeeffefe",
  "ffeffdffedfedfffceg10/cecfedffffffdecg447/99cfbeffffffafffae5f7f37g13/3efbfffffffdd7ff",
  "51f5f7g13/0fd7a6e0c7a4aff7fff7f77fffdfbf02ff3f1f5fbdd5c765ffffff5c4f7cg29/6ffff75dfffe",
  "dfffffff7fff6ffffe6f7ff7dg18/dfff77ffffeff6ffeffffffcf6ffefffffffdg17/dfff7dg12/b9ffbf",
  "ecfffc7ff737ffffffe4f765g12/7ff7e6f7ff35f5g16/2bf72fa0f7a4fffffffcf7f6ffffbf66ff3g28/b",
  "bffffffffb9bbffffffffaaffefb9fbg27/bffdffffbg29/effffffdg14/dfacfecg10/ecffdg162/effbf",
  "f2f63f677fff7ebeffeffffff63ffffffefff777ff7377g21/bbfbfffffffff7f7f6f77bff67g30/9g11/b",
  "bffcf9bfe7fff7fffffffdfb3fcffffff6ffffe7fffff7fffffdf9g15/cfdffcffd7eceff7effff76efff7",
  "efffffff7fff7fcfdfedffffff5fdf7cg27/7ffff5ffdff6feeg19/7fffff7g17/7cfeeffffeef6f7eff7f",
  "7fffffffff64fffffffedf6e7edfffffff75ffd"]

/-- Packed bitset 23 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask23 : Nat := sunMask% [
  "fffbbfffffffffbffefffbfcffffffffbb7dg14/afffffeffeg26/affcfffffdfffbfffff7ffffbf2g11/2",
  "efffffdffffffffef7g157/9f8fbf9ffbfd2f67ff5f5f7defabeg15/efff5f7ffd9f9fbg13/0f97fdef77e",
  "fefffffffffefffffff2f7b3f2f5f3g13/5f4f7dg13/dg12/3f77ffbffdfd377fffffff77bff77f77f7753",
  "f7f773f7g13/37f777bd77f5fffffff7f777ff37ffb77fff7fff7g13/777f7fffdg15/8ffbfeff73f6ffff",
  "ffff67feffffff7feff7ffeffeg24/cfdffeg21/3ff1f4fff1f5fffeg11/dfcffeg13/9fbbefffffffaffa",
  "ffdfbbdf0fff5fffffff7fff7g37/0ffe4fffffff6ffe6f2ffaffefbffffffafffffe7g173/eefffffff67",
  "ff777g17/eff67f77f7g37/7fffff6fff6f777ff66ffff6f7ffef6e7g175/eg30/67fff67fffff77fff7g1",
  "8/effffeffffffefffeg19/6fff6ef6ffeffffffff6ff7fffdg11/dfffffdg47/dg17/dfffffdg17/dg11/",
  "dg39/cedffeff7f76dfdfffffffeeg18/7fff7f5fff7g13/4ddff6efffe6eefffffcff6ffe5fff4f5f7fdg",
  "35/99fbbg19/d8g10/ebg10/5dg28/aff3fffbf3bffcf76ffaffaf4fff7f3fffafccf76fffffff7fffffff",
  "9fbfffffffbbfbfffebbfeaabffff13bf7d1f37g25/1g17/01ff26f15be6aff3affffffff2136f9fdbbf8f",
  "dfbg13/545f7eg156/bg27/77g12/7ffff7ffffffbg17/bfff77ffffffbg23/3fff7g20/bbbg14/afbffc6",
  "e67f77f3bffee7ff6g12/7f67f6g24/abaffcfeeffffef7fffef7fffe77ffffffff3ffffdfee7ffffffff7",
  "e6ffeg145/dg10/dddfffffdffdfffffffddffdceefeeffffffefeffeffefefffffffddg16/efeffffeeff",
  "efeffeffdffedfedfffceg10/cecfedffffffdecg447/99cfbeffffffafffae5f7f37g13/3efbfffffff55",
  "7ff51f5f7g13/0fd726a0c7a4aff7fff7f77fffdfbf02ff3f1f5fbdd5c765ffffff5c4f7cg29/6f7ff75df",
  "ffedfffffff7fff6ffffe6f7ff75g18/d7ff77ffffeff6ffeffffffcf6ffefffffffdg17/dfff7dg12/b9f",
  "fbfecfffc3ff737ffffffe4f765g12/7ff7e6f7ff35f5g16/2bf72fa0f7a4fffffffcf7f6ffffbf26ff3g2",
  "6/bfbbffffffffb9bbffffffffaaffefb9fbg27/bffdffffbg29/effffffdg14/dfacfecg10/ecffdg162/",
  "effbff2f63f677fff7ebeffeffffff63ffffffefff777ff7377g21/bbfbfffffffff7f7f6f77bff67g30/9",
  "g11/bbffcf9bfe7fff7fffffffdfb3fcffffff6ffffe7ff7ff7fffffdf9g15/cfdffcffd7eceff7effff76",
  "efff76fffffff7fff7fcfdfedffffff5fdf7cg27/7ffff5ffdff6feeg19/7fffff7g17/7cfeeffffeef6f7",
  "eff7f7fffffffff64fffffffedf6e7edfffffff75ffd"]

/-- Packed bitset 24 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask24 : Nat := sunMask% [
  "g89/dfffffdg16/bg11/7ffffffdg337/dff7fffffff77fff77ffff77dff7g20/7ff77fffff7fffffff7ff",
  "77fffffff7ffffffff7g14/7ff7g19/ag101/3fffffeg42/affbffffffff1fff5g11/7g37/0ffe5fffffff",
  "6fff7f2ffaffeg15/7g174/eg34/77g42/7fffffefffff7ffffe6ffff6ffffff6g208/67fff77fffff7g35",
  "/efffeg19/6fff7ff6ffeffffffffeg166/eeffffffff7g31/7g29/eg12/eff7ffeffff6fff7g74/bg10/7",
  "dg28/afffffffffbffeff7ffeffaf6fff7f7fffffecffeg17/bg80/1ff2fffffefbfffbffffffff7ffefff",
  "ffbfag18/5ff7g185/77g12/7ffff7g28/77g30/7fff7g37/affffdeg29/7g65/3ffffdg762/bfffbg32/d",
  "fff7g37/7ff7fffffff77ff3ffffffff5ff7ffffffffdff7g42/dfffffff7ffffffffe7ffff7dg28/eff7f",
  "ffffffffdf6ffeg29/7dg18/ecfffdg13/5ff75g12/7fffe7ffff35g22/3ff6ffa7g11/7ffffffeeff3g50",
  "/ag39/dg34/effffffdg19/eg11/efffdg162/efffff2g12/bg10/e7g15/7g24/bbg11/7fff7f7ffff6g57",
  "/7g12/dg53/dffffefffff7g17/7fffffedg10/7dg97/7fffff7g11/7g11/7fffdfffffff7fffd"]

/-- Packed bitset 25 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask25 : Nat := sunMask% [
  "g17/eg16/7g15/ag35/eg23/bfag11/2eg14/eg173/6fffff5f7fffafeg15/eg29/bfffff7g23/7f7fff7f",
  "7g15/7g29/3ff7fffffffdbfffffffff7fbff7fffff7f5bf7g19/37ff7ffd7ff7fffffff7ff77ff3ffff77",
  "fffffff7g13/777fffffdg15/ag19/effeffffffffeff7ffeffeg24/eg35/3fdg17/cffeg16/befffffffe",
  "ffbffdffbff4fff5fffffff7fff7g37/6fff4fffffff6ffe6ffffag11/afffffe7g173/effffffff7fff77",
  "g24/7ff7g37/7fffff6fff6f7fffff7ffff6f7ffef6g177/eg30/67fff6ffffff77g34/efffeg26/6g11/6",
  "ffffffdg89/dg17/dg51/eedg11/dfffffffeg19/7g23/7g21/6ffe5fffffdf7g37/bfffbg31/ebg50/bff",
  "fff6ffbg10/bfffag50/7fff7f7g47/7ff7ff75ff7g13/77fffffdfffffdg15/777g159/bg28/7g12/7fff",
  "f7g28/7g73/afbffdeffff77f7fffee7ff7g12/7f7ff6g24/ebag10/efffffefffffe7fffffffff3ffffdf",
  "eg10/7e7ffeg145/dg29/ddfffefeffeffffffefeffeffefeg25/efeffffeeffefeffffffffedfefffffeg",
  "11/ecfeffffffffeeg447/bffffeffffffeg24/bg11/dfffdg18/afffeg26/effffbffffdg13/dfffdg29/",
  "6ffff77ffffedfffffff7fff7ffffe6f7ff7g32/6ffeffffffcf6ffeg30/dg16/bfecfffd7ffff7ffffffe",
  "4ffe5g12/7fffeff7ff37g18/abff2ff0ffb5g11/7ffffbff6ff7g50/eeffeg35/dg41/dg14/dffcffcg10",
  "/ecffdg168/3f6ff6f7fff7g12/73g41/bg11/7fff6f77ffff7g30/dg17/9g17/bffcg50/dffcg10/6eg20",
  "/dfedffffffffdffcg38/6feeg43/7efeffffffef6ffeff7g11/e4fffffffeff7effdfffffff75ffd"]

/-- Packed bitset 26 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask26 : Nat := sunMask% [
  "g23/dg26/bg38/dfffffdg16/bg11/7ffffffdg168/df9fffdfffff2f6g11/bg27/dfdg17/bfffef7fefeg",
  "21/7f2f5f7g13/5f5g29/7ff7fffffffd3f7fffffff7fbff7fffff7f5bf7f7f3f7g14/7ff77bf7g10/7ff7",
  "7ff3ffff77fffffff7g13/777fffffdg15/8fffffff7ff7g20/eff7g32/dg33/1f5fffeg11/dfdg28/effb",
  "ffffffff5fff5fffffff7fff7g37/6ffe5fffffff6fff7ffffaffeg14/e7g174/efffffff6g23/eff77g42",
  "/7fffffffff7f77fffffffff6ffffff6eg207/67fff77fffff7g35/eg23/6ffffff6g11/6ffffffdg65/dg",
  "17/dfffffdg17/dg11/dg39/cedfffff7g33/7fffff5fff7g14/ddfffeg15/7ffe5fffff7f7fdg35/dg36/",
  "bg10/5dg28/afffffffffbffeff7ffaffffffff7f3fffffeeffeg15/dg21/eg11/d7g28/5g18/7ff67f75f",
  "f7efffeffffffff75fefffffffcfdg15/575g187/77g12/7ffff7g28/77g30/7fff7g20/bbg15/afbffdee",
  "fff7ffffffff7ff7g12/7ffff7g25/bbffffeeffffefffffefffffeg10/3ffffdfeg10/7eg160/dfdfffff",
  "dffdg12/dg11/efefffffffefffffffdg19/effffeeffffeffeffffffffefffffeg10/decfedffffffdedg",
  "447/dfdg37/bfffffffdd7ff55f5f7g15/dffff5ffb5bffffff7ff7fffdfbff7ff3f3g17/7ddffdg29/7g1",
  "1/dfffffff7fff7ffffe7f7ff7g29/eff7fffffffffdf6ffefffffffdg17/dffffdg18/eeg17/7fff7g12/",
  "7fffeff7ff37f7g17/bff2ffaffa7g11/7ffffbff6ff3g29/bfffffffffdg10/aag35/bffdffffbg29/eff",
  "ffffdg19/ecg10/ecg165/efffff2f6ff7fffffffbg11/3g16/777g21/bbg11/7fff7f77ffff7g30/dg11/",
  "bfffcf9fff7g11/dffffdffffff7fffff7fffff7g25/dffdffdfedefffefffff7fffffefffffff7fff7fcf",
  "dfedg11/dg38/7g28/7g17/7efefffffeff6ffeg14/77g10/7efedfffffff77ffd"]

/-- Packed bitset 27 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask27 : Nat := sunMask% [
  "g34/7dg59/dg16/bg18/dg329/7fffffffdg10/77fff7fffff7ffff7g20/7ff7ffffff7fffffff7ff77fff",
  "ffff7ffffffff7g13/77g22/affffeg17/eg11/7fffffeg60/3fffffeg42/affbffdffbdf0fff5fffffff7",
  "fff7g37/2fff4fffffff6fff6g16/bffffff7g186/77g21/6g43/7fffffefffef7fffff7ffff6ffffef6g2",
  "09/7fff7g11/7g30/efffeg26/6g11/eg166/eefffefffff6g11/eg18/7g48/eg83/bg10/7g36/bffbffdf",
  "f7ffbffffffff7f3fffbg50/1fff7g49/1ff3ffffff7bfffbffffffff7g10/bfffbg14/7g189/7g12/7fff",
  "f7g28/7fffffffbg27/7g37/affffdeg11/eefffeg12/7ffffeg37/efffffefffffeg10/3ffffdfeg10/7e",
  "fffeg744/bfffbf7ffff7g25/dfffdg22/bfffffbg20/7ff3fbfffbdf5ff75ffffff7dfffdg29/7ffff75f",
  "fffedfffffff7ffffffffe6ffff7g32/6ffeffffffefeffeg30/dg18/ecfffc7ffff7ffffffe4ffe5g12/7",
  "fffefffff35g19/bff3ff0ffb4g11/7ffffbff6ff3g50/afffeg35/dg41/dg31/efffdg168/3ffff6f7fff",
  "7fbg10/77g15/7g25/bg11/7fff6f7fffff7g51/eg17/cg11/eg41/cg10/7eg35/cg35/dffffeg44/7ffef",
  "fffffff6ffeff7g11/eg11/7fffdfffffff7fffd"]

/-- Packed bitset 28 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask28 : Nat := sunMask% [
  "ffff7g11/3fffbbg11/b7g15/a37eg20/efefffaff7ffeff7fffffffff33ffff7f7ffafeg10/72effeff7f",
  "fffffffefff7b3bffffffff3ff7f7bffbfffbfbe7ffffffe777f73ffff7f3bfbf3f33ag19/ebbfff3f37f7",
  "ffffaff3ffbfffffe7f3b7aff77fff7773bf6ff7ffffffff7b7bff7f7f3g11/3fffbbffff63bf7f7f7fefe",
  "fff3fffbfffffffbfebg14/efefefffffff6f67fffff32feg19/7f7f2fff2fff7fffffffff7f7bff7f7f7f",
  "ffffff7fff77ffffffff7ff7g18/7ff7fff7f7f7ff7f77g12/77fff77f7777fff7f7f7g12/77fff77ff777",
  "ff7g13/777g15/3ff7bfag28/67ffb3fbfebbeg12/efeffffeeff76fe777g15/77ffffffffeff763ee33eg",
  "13/eeg18/bbefffffffefffef7fbfffefffeffffbef7fffff7fbfeg28/3fffff7eg11/eg11/ef7ff3ff6ff",
  "7ffffffffefffeg12/bff7f7afffffffffe7fffbffffffffbfffff6ffffe3ffbffffff77ffffffefffef6f",
  "fff7eff767ffffffbff36fffff76fff7ffffff7f2ff36f7ffff7ffffff7fffff7ff7g11/bffbfbbffff73b",
  "f7b7f3feeffff2fffafffffffb733bg16/bffffbfff6f77effffb2fe2ff2ff7ff6fa3fffff77f7f2677aff",
  "6776g30/efffffffb3ff7fffffffefffefffffff2bffefb3ff7g19/23fffff7ff7fffffffafffffffff6f6",
  "7g10/7g22/7b3bg11/bbfffffffffafa7fbffbffeefff6ffff762ff3fbf2baff77f7fffffffaffbff762ff",
  "7bf3f77ffffffa3ff2ffeefefbbbfbff7ff77ffffff77ffe7ffffff366bffff3bbfffffff7ffbfeffbbfff",
  "fbbbf7f7bbfff7ffe3fffef3fbfbe3ffbae7f7fffffffffbfffef7f3fff3f3faffffbfebffbffffffeebf3",
  "fafff7ffe7ffbae7f7fefffffffff7bff7f7f7fffffff7ffff6feffffffffe6g12/7fffe67eef7eg20/eff",
  "f7ffff77f7ff7ffff6fffff7fffeffffe6fefffef76g20/eg15/bffbbeaffbg14/e76ff6bffff7a3a33ef3",
  "ffa6g12/efefeg17/27f3f33ff7f7e6ebaffff7ffffb763beg13/37g22/ebbfffeabfffbfbffeeffffffff",
  "eefffffffaabeeg12/bfebffefafffffaffffffbfeaafbeffeffeefffffffeeffeafebg22/bg12/bbfafbb",
  "g24/eeafebbeg18/afebffefffffafeffffffbg10/efeeafag27/bfebg14/3ffb77g23/7g15/bf7g18/7ff",
  "fffbfff77fffbfffffbffffffffbfffffffff77bffbg17/bfffb3fffffffff3ffff6afbffffbf3e77b7fff",
  "ee77f6affff6ffffff7e77e6g20/efffefafeffffbaffef77ffee7ffee67efffffff3ff7bf7e77efffffff",
  "3a7bfeg288/7fbfbfffffffbffff7fffffffffbef7ffff7ff6ff63ffff63ffbbe3f3ba6g20/2ff7g10/e7b",
  "fffbfffeff6bfafafffffff3f6bfe7f6ff7g13/bg10/bffffffeg11/bffffeefffefffffefaaffebabg29/",
  "affffffffeg12/aabffffeeffebffffffeeg161/bfffffffffbfffffaeffffffbfeg13/bffffffaag21/ef",
  "ffefeeffffffafefffffefaefffffeefefaaafeffeffffag17/baffffff777g21/e7f6ff7f77ff6fffffff",
  "f6fffffffeffe6f7ff7g14/77ff7fffffffff76ff6ffffffe76ef6f7efffffffff67fffeffefffffffff7g",
  "18/bbfffbffffbbbfffffbbfeeffffbfffbfbfbbbfbfbbag13/effffffabfffafbfafffffaffffffffefff",
  "eafbfaffeffffaefbag13/befbffffbfbg11/bffffffffeffeefbffbg44/eag19/effeffeeffaffffeffff",
  "feefaefeeg10/aeffeg156/7ff3fefefbfffff3f7f3fff7f7fff7fffff772f3feffffff77g10/bffbfff6f",
  "ff7fffffffffbffbg11/b6fffff6fff6g27/77g11/7efeffffffefeefffffff6e7feffffeffffffffeeffe",
  "g16/efffffffffefffffff7ff6f76ff6e76ef6e7fffeeffff7f7ffffef6ffffffffefffeff777g33/6g10/",
  "6ff7fff7g22/66fffff676fffffeff6ff6ffff77g14/6e76ff76g10/77fff"]

/-- Packed bitset 29 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask29 : Nat := sunMask% [
  "ffff7g11/37ffbbg11/b7g15/a37eg20/efefffaff7ffeff7fffffffff33ffff7f7ffafag10/72effeff7f",
  "fffffffebff7b3bbfffffff3ff3f7bffbfffbfbe7ffffffe777f73ffff7f3bfbf3333a7g18/ebbfff3f37f",
  "7ffffaff3ffbfffffe7f337aff77fff3773bf6ff7ffffffff737bff7f3f3g11/3fafbbffff63bf7f7f7fef",
  "efff3fffbfffffffbfebg14/efefefffffff6f67fffff32feg19/7f7f2fff2fff7fffffffff7f7bff7f777",
  "fffffff7ff777ffffffff7ff7ffffffff77ffffffff77f7fff7f7f7ff7f77g12/77fff77f7777fff7f7f7g",
  "12/77fff77ff777ff7g13/777g15/3ff737affbg25/63ff33fbfebbe7g11/efeffffeeff76fe777g15/77f",
  "fffffffeff763ee33eg13/eeg18/bbefffffffefffef7fbfffefffeffffbef7ff7ff7fbfeg15/bg12/3fff",
  "ff7eg11/eg11/ef7ff3ff6ff7ffffffffefffeg12/3ff7f7affbffffffe7fffbffffffffbfffff6ffffe3f",
  "fbf7ffff77ffffffefffef6ffff7eff767ffffffaff36fffff76fff7ffffff7f2ff36f6ff7f7ffffff7fff",
  "ff7ff77g10/bffbfbbffff33bf737f3feeffff2fffafffffff3333bg13/bffbffff3fff6f77effff32fe2f",
  "f2ff7ff6fa3fffff77f7f26772ff6776g30/efffffffb3ff7fffffffefffefffffff2bffef33ff7g19/23f",
  "ffff7ff7fffffffafffffffff6f67g10/7g22/7b3bffffffffbffbbfffffffffaba7fbfbbffeefff6ffff7",
  "62ff3f3f2baff77f77ffffffaffbff662ff73f3f77ffffffa3fb2ffeefefbbbfbff7ff77ffffff67ffe7ff",
  "ffff326bffff3bbfffffff7ffbfebfbbffffbbbf7f7bbfff7ffe3fffaf3fbfbe3ffbae7f7fffffffffbffb",
  "ef7f3fff3f3faffffbfebffbffffffeebf3fafff7ffe7ffbae7f7fefffffffff7bff7f7f7fffffff7ffff6",
  "feffffffffe6g12/7fffe67eef7eg20/efff7ffff77f7ff7ffff6fffff7fffeffffe6fefff6f76g20/eg15",
  "/bffbbeaffbg14/e767f6bffff7a3a33ef3ffa6g12/efefeg17/27f3f33ff7f766abaffff7ff77a763beg1",
  "2/b37bg21/ebbfffaabfffbfbffeeffffffffeeffffffbaabeeg12/bfebffefafffffaffffffbfeaafbeff",
  "effeefffffffeeffeafebg22/bg12/bbfafbbg24/eeafabbeg18/afebffefffffafeffffffbg10/efeeafa",
  "g27/bfebffffff7fffffff3ffb77g23/7g15/bf7g18/7fffffbfff77fffbffbffbffffffffbfffffffff77",
  "bffbg17/bfffb3fffffffff3ffff6afbbfffbf3a77b7ff7ee77f6affff6ffffff7e77e6g20/6fffafafaff",
  "ffbaffef77ffee7ffee67efffffff3ff3bf7e77efffffff3a7bfeg288/7f3fbfffffff3ffbb7fffffffffb",
  "af7f7ff7ff6ff63ffff63ffbbe3f3ba6g20/2ff7g10/e7bfffbfffeff6bfafafff7fff3f6bfe7f6ff7g13/",
  "bbfffffffffbffffffeg11/bffffeefffefffffefaaffebabg22/bbfffffaffffffffeg12/aabffffeeffe",
  "bffffffeeg161/bfffffffffbfffffaeffffffbfeg13/bffffffaag21/efffefeeffffffafefffffefaaff",
  "fffeefefaaafeffeffffag17/baffffff777g21/67f6f77f77ff67f7fffff6fffffffeffe6f7ff77g13/77",
  "ff7fffffffff76ff6f7ffffe76ef6f7efffffffff67fffeffefffffffff7g18/bbfffbffffbbbfffffbbfe",
  "effffbfffbfafbbbfbfbbag13/affffffabfffafbfafffffaffffffffefffeabbfaffeffffaefbag13/bef",
  "bfffbbfbg11/bffffffffeffeefbffbg44/eag19/effeffeeffaffffefffffeefaefeeg10/aeffeg156/3f",
  "f3fefefbfffff3f773fff7f7fff7fffff732f3feffffff77g10/bffbfff2fff7fffffffffbffbg11/b2fff",
  "ff6fff6g27/77g11/7efeffffffefeefffffff6e7feffffeffffffff6e7feg16/efffffffffefffffff7ff",
  "6f76ff6e76ef6e7fffeeffff7f7ffffef6ffffffff6fffeff777g33/6g10/6ff7ff77g22/66fffff676fff",
  "ffeff6f76ffff77g14/6676ff76g10/77fff"]

/-- Packed bitset 30 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask30 : Nat := sunMask% [
  "g50/eg23/efefffffffffeg25/eg27/eg163/bffffbffffeg15/bfffbfffffffbfeg15/efffefffffffeg1",
  "1/eg203/bg41/bfeffeg20/eg34/eg23/eeg18/bbefffffffefffffffbg12/bg10/bfeg35/eg60/bfffffa",
  "fffffffffeffffbffffffffbfffffeffffebffbg14/efffefefffffefffeg10/bg128/eg11/eg23/eg72/b",
  "g47/eg11/eg49/bbfffffffffefaffbffbg13/ebg22/bffbffffefffbg11/eg15/bg26/eeg18/bg17/bg23",
  "/bg35/bg67/efefffffffffeg20/eg58/effffffeg23/eg15/bfffbfag23/bffffffbg22/efefeg17/bffb",
  "ffbg21/eg46/eeffffbg42/efffefefffffeffffffffeaag17/eefffefeg177/bffbg68/bg549/bg21/eg1",
  "9/bg11/ag43/bffffffeg29/beffebg31/effffffffeg13/efffffeeg10/eg202/bffffffbg22/efffefef",
  "ffffffffefffffffaeg11/effeffeffffeg18/eg30/effeg28/eeg37/eg11/effefffffffffeg37/bg25/b",
  "fffbfffffffbfffag13/eg11/afffefffffbg17/bfffffffefffeg48/eg50/eg41/efffffeg11/effeg165",
  "/bg27/bg22/bffbg127/eg16/eg66/eg80/efffffeg10/eg30/eg15/"]

/-- Packed bitset 31 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask31 : Nat := sunMask% [
  "g14/bfbeffbfbfffffffffef6eg10/efffaf7eg14/afffffeffeffffffffeffeffff7fffbg11/bfaffffff",
  "fffef2effffffffbfffffeg147/dd5f7fffffff1f1f3fdfbfbf2e6fbf5c4f6feeefef3dffbfffff3f9ccff",
  "fffbfbf8f8fafafefefffffff6ebfffffff6fee2g11/1fbffe7f7f2e4f3ffcefff9c8fef5c5fffbf3f7fff",
  "ffff5f7f759dbffdff3ff7fffffffdff7fffffff7fbff7f73ff7f53f7f7f3f77ffbffdffffff15ff75fdff",
  "7dbf3ffff7ff775f3ffff77fffbfff7fffffff9dbffd557ff5df5f3fffffff1fff358fffedff7fb6ffffff",
  "dfcf6cffffe67fff371f4fa6ffffff4f5f35effffcffffff4fffe4g18/5f5fafff6fff1f4f3cefefef8fff",
  "ecdfcffcg16/bcfffffdfeffbef4ff3cfcffedf5ffb7f7ff77f5fff7g17/eg13/7ff64fffffff6ff66ffff",
  "affffffffdff2fffff67fcffecfcfff6g14/3ff7eebfef7f2fb77fff77feefeeffffbf6bafb6faafbfff3f",
  "3f6faf27efefeefffffffbbf37ffffffeaaf2ffeff766abfafff6f7f6aff2fefffffeaffef7effffffff7f",
  "ffffffff3fb6bfbfffff3fbf727f26eefffe66ffe6f7ff77363fa7ffffffabffafbfbfffffffff66ffefff",
  "fffff33f3fffff66637fafffffff2b7f2ef6ff6faabg21/5ffffcffffff3bfff758ff64c6ff6426g15/7ff",
  "ffff02fff58fffeg11/64f1ff6feaffeffeff6652ffeff6ff7f19fffdg12/76ffffbbg10/3f2f36ffffff2",
  "fafb7fbefaff66f666efff663ef363f2faf773fbfaaafafafaffeffffffbbbfffffffffa22f2ffffffffbb",
  "fbffeefff2a6f2ef6ffe7fafffef66ff6ff5fffffffff7f7ffebfdfffff7fff7f5fefff5feeafffef6ffff",
  "fbfdfee7fffff6f5fffbfdffeffffffafffefffffeebfffffffffee6f5fefff7fff7f5feeefdfefafffee7",
  "f7ffefb3f7fffffff7f2fffcedfffefffffdfcfefffcfeff9ffeg19/5bff7fff8fffffffff58bfffffff6f",
  "ea2f7fffff6f4e5fffff6f7fd9g10/c89g21/9fffb6beffaffffff7fcff64ccff74b9fff7ebff3ffaffe6f",
  "dff3dffffffcfffecfffffff9ffbdfbff25ffff3ffeff66cafffffeffffbaffaceeff67b9fffdffffffdfd",
  "g16/effefeefffed6fff7c6ff6f66ffe7g12/57fff7cfffffffdfeeffffff56ff66f7ff76ef7f6fffff775",
  "65fefffffff4f5fefffffffffdfff565ff6g156/3fff77g17/7ffff75g12/3ffff7ffff75g22/77fffffdg",
  "11/d7fffffffff7f3fff7g12/d7ffffdfbbf7fffffffbfbffcaebfed6efff77e6f6fee7f65aafff6ffffff",
  "7affe6ffffff3b3f7g13/abafeeffffe4ee6f7ffeffff7e7fefff6f7f2affecfeefefafafec7e7ff4g144/",
  "ddg10/dfdffededffdeeeffefddffdcecfecfcffefffffffddcfffffffffcecffdffefefffffffeeeffeff",
  "fffeeeefefffffedcefffffeg10/dfcfefcccfeedecfff9f9fbg11/bcffffffaeffffdfcfeeffcfedaefff",
  "eefffbeg12/ce8fadffffeg18/cbfbfbffefffcce9faffeffff8ccffccccfefdddffddcfffcbbbffffffff",
  "fbffffefebg10/eeffefefffefbfffeffaffebabfffffffffbaeg15/bbaffeffffffbaaffffefffefaffff",
  "ffefffbafffefeg172/9f8ffeafffefefffffd9ffeefcefffb9fffefbg10/ddbfff8f8fff8f8feeffffff8",
  "9affefdffefaeaffffeffeefb9ffffeffff89cfeeffffffccdfeefccffebfff7fffffff3ffffefffffd3ff",
  "ff6ffff64ffffe4bffffeffffff5fffe6f7ff77g11/effffff1fff77ffff6fb7ff6ffffffc57ffefffffff",
  "1fffeef7ffe5fffffc5ffff5g16/37eeffef3bfff77fff2feeffe723ffafffffff3fffa6f7ff37f3ff37ef",
  "fffeffffff2aff2ff3ff2ffffffffefff6eaffbff6ff7faaffaffffffffbffff76fffffdffbfffffffffbf",
  "bdfffffffeeffef8cfaefffffff8fffeg14/bffdffafafff8ffcg20/efeffffffdg13/8cfacfccffff9cfe",
  "cfccffcg144/bf7fffffffff7f6ffeffffff3b6ff673fff7f77ff7fffff773fff6ffffff777fff776ff7bf",
  "eg16/bffffbf6ffff7fff6737ffff7fffffbg12/eg11/9fffffffffdf8ffecd9fff7g11/c4cffc66ffefff",
  "ffff508ffe5fbffdffffffcf9fecffffffc9effcf5ff7defff6ff6ff6e66ffeffeefff5fdf7fcccf6dd99f",
  "fd54fffcff7g11/cffcffffffff7ffff64fecff4ffcf6ffeef7effefddg10/7ffefffeffefffffff5efecf",
  "dffecf66feffefffdg13/c4feff5cfedfffffff55ffd"]

/-- Packed bitset 32 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask32 : Nat := sunMask% [
  "ffff7fffffffffbfbeffbfbfffffffffef6eg10/efffaf7eg14/afffffeffeffffffffaffeffff7fffbfbf",
  "ffffffffbfafffffffffef2effffffffbfffffeg147/dd5f7fffffff1f1f3f9f9fbf2e6fbf5c4f6feeefef",
  "3dffbfffbf3f9ccfffffbfbf8f8fafafefefffffff2ebfffffff6fee2g11/1fbffe7f7f0e4f3ffccfff8c8",
  "fef5c5fffbf3f7fffffff5f7f759dbffdff3ff7fffffdfd7f7fffffff77bff7f53ff7f53f7f7f3f77ffbff",
  "dffffff15ff75fdff75bf3f7ff7ff775f3ffff77fff3fff7fffffff9dbffd557ff59f5f3fffffff1fff358",
  "fdfedff7fb6ffffffdf4f6cffffe67fff371f4fa6ffffff0f5f35cffffcffffff4fff64g18/4f5fafff6ff",
  "f1f4f3cefefef8fffecdfcffcg16/bcfffffdfeffb6f4ff3cfcffedf5ffb7f7ff77f5fff7g17/eg13/5ff6",
  "4fffffff6ff66ffffaffffffffdff2fffff67fcffecfcfff4g14/3ff7eebfef7f2fb77fff77feefeeffffb",
  "f6bafb6faafbfff3f376f2f27efefeefffffffbbf37ffffffea2f2ffeff766a3fafff6f7f6aff2feffff7e",
  "affef7effffffff7fffffffff3fb6bfbfffff3fbf727f26eefffe66ffe6f7ff77323fa7ffffffaaffafbfb",
  "fffffffff66ffeffffffff33f3fffff66637fafffffff2b7f2ef6ff6faabg21/5ffffcffffff3bfff758ff",
  "64c4ff6422g15/7ffffff02fff58fffeg11/64f1ff6feaffeffeff6452ffeff6ff7f19fffdg12/74ffffbb",
  "g10/3f2f36ffffff2fafb7fbefaff66f6666fff663ef363f2faf773f37aaafafafaffeffffffbbbfffffff",
  "ffa22f2ffffffffbbfbffeefff2a6f2ef6ffe7fafffef66ff6ff5fffffffff7f7ffebfdfffff7fff7f5fef",
  "ff5fee2fffef6fffffbfdfee7fffff6f5fffafdffeffffff2fffefffffeeaf7fffffffee6f5fefff7fff6f",
  "5feeefdfefafffee7f7ffefb3f7fffffff7f2fffccdfffefffffdfcfefffcfeff9ffeg19/5bff7fff8ffff",
  "fffff48bfffffff6fea2f7fffff6f4e5fffff6f7fd9dfffffffffc89g21/9fff34aeffaffffff7fcff64cc",
  "ff74b9fff7ebff3ffaffa6fdff3dffffffcfffecfffffff9ffbdf9ff25ffff3ffeff66cafffffeff7faaff",
  "aceeff67b9fffdfffff7dfdg16/effefeefffed6fff7c6ff6f66ffe7g12/57fff7cfdfffffdfeeffffff46",
  "ff66f7ff76ef7f6fffff77565fefffffff4f5f6fffffffffdfff565ff6g156/3fff77g17/5ffff75g12/3f",
  "fff7ffff75ffffffbg15/77fffffdbg10/d7fffffffff7f3fff7g12/d7ffff5fb3f7fffffffbfbffcaebfe",
  "d6efff77a6f6fee7f65aafff6ffffff3affe6ffffff3b3f75g12/abafecffffe4ee6f7ffeffff6e7fefff6",
  "f7f2affecfeefefafafec7e7ff4g144/ddg10/dfdffecedffdeeeffefddffdcecfecfcffefffffffddcfff",
  "ffffffcecffdefefefffffffeeeffefffffeeeefefffffedcefffffeg10/cfcfefcccfecdecfff9f9fbg11",
  "/bcffffffaeffffdfcfeeffcfedaefffeefffbeg12/8e8fadffffeg14/dfffcbfbfbffefffcce9faffefff",
  "f8ccffccccfefdddffddcfffcbbbfffffffffbffffefebg10/aeffefefffefbfffefbaffebabfffffffffb",
  "aag15/baaffefbffffbaaffffefffefabfffffefffbafffefeg172/9f8ffeaeffefefffffd9ffeefccfffb",
  "9fffefbg10/ddbfff8f8fff8f8feeffffff89affefdffefaaaffffeffeefb9ffffeffff89cfeeffffffccd",
  "feedccffe9fff7fffffff3ffffefffffd3ffff6f7ff64ffff64bffffeffffff1fffe677ff75g11/effffff",
  "17ff77f7ff6fb7ff6ffffffc57ffefffffff1fffeef7ffe5dffffc5ffff5g16/37eeffaf3bffb77fff2fe6",
  "ff6723ffafffffff3fffa6f7ff37f3ff37affffeffffff2aff2ff3ff2ffffffffefff6eaffbff6ff7faaff",
  "affffffffbffff76fffff9ffbfffffffff9fbdfffffffeeffef8cfacfffffff8fffeg14/bffdffafafff8f",
  "fcg20/efeffffffdg13/8cfacfccffff9cfecfccffcg144/bf7fffffffff3f6ffeffffff3b6ff673fff7f7",
  "7ff7fffff773fff6ffffff777fff776ff7bfeg16/bffffbf6ffff7fff6737ffff7fffffbg11/beg11/9f7f",
  "ffffffdf8ffccc9fff7g11/c4cffc62ffefffffff508ffe5fbffdffffffcf9fecffffffc9effcf5ff7deff",
  "f6ff6ff6e66ffeffeefff5fdf7fc4cf6dd99ffd54fffcfd7g11/cffcffffffff7ffff64fecff4ffcf6ffee",
  "f7effefddg10/7ffefffeffefffffff5efecfdffecf66feff6fffdg13/c4feff5cfedfffffff55ffd"]

/-- Packed bitset 33 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask33 : Nat := sunMask% [
  "g20/bg29/af7g15/ag17/eg11/bg13/afffffffffef2g15/eg147/ddg10/5f1f7fdfffff2effff7d5f7g31",
  "/8f9fag25/eeg20/7f2f4f3g13/5cg16/7f7f7fffffffff7g13/7fffffff7fbffff7fffff53fff7f3f7g14",
  "/7ff7g14/7ff7ffffffff77fffbfff7g13/777fffdfdg15/8fffffff7g29/efffffffff5fdg47/6fff1f4f",
  "ffefefffffffffdg30/effbffdffbg14/7ff7ff7g47/6ff7fffffag11/2fffff6ffffffffeg174/7fff777",
  "g21/77g41/77g10/7g10/7f7ffff6g172/7g11/7g23/77ffff7fffff7g59/7ffffff7g11/7ffffffdg15/b",
  "fdg47/dg27/bg25/dg22/bbfffffffff7f7fffcedfffffffffdfdg52/dbfffffffffea3fffffff6ffeffff",
  "ff7f7fdg35/dg18/dff7fdg12/bg11/dg38/bffeffeffag10/bfffafeeff6g13/dfdg16/effffeefffff7f",
  "fffdg29/cg18/7ff6fffffffef7fefffff7ff6ffefffffffffdg15/56g160/7fff7g23/7g13/7g33/7g29/",
  "7f7fff7g20/bbg15/afbfff6effff7f7fffff7g15/7g11/7b3g16/bbg16/efffffeg10/3ffffffeg10/7g1",
  "50/dg10/dfdffffedg10/ddfffdg19/eg29/eg10/effeg14/eg10/dfcfefffffffdecg447/dfcfffffffff",
  "efffffdg18/bg10/ddffff8fcg17/efffffffffag18/effff9fcfeg14/ccg37/7g23/eff7g26/7ffffffff",
  "7ffeffffffff7ffefffffffdfffeff7ffefffffffdg21/7feeg10/7fffbg19/7fffeff7fffff3ff3g14/bf",
  "f2g20/effbff6ff7g29/bg20/eeffffbdfbg27/bfffffefag29/eg21/cfaffecg10/ecg159/7g11/3f6fff",
  "77g17/3g16/776g34/7fffff7fffff7g30/9g11/bfffcd9fff7g11/dg17/7effff5fbg22/9g10/efffeffe",
  "ff6ff6ffefffffff7fff7ffcdf6ffffffff4g36/5fffff7g28/7ffeg15/efeffffffff6ffeg21/cfeff7cf",
  "effffffff75fff"]

/-- Packed bitset 34 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask34 : Nat := sunMask% [
  "g16/beg16/7g15/af7eg20/eg35/bfag11/2eg14/eg163/3fffffff2f6fff7f7f7fefefeg15/eg15/efefe",
  "fffffff6fffffffffefeg19/7f7f2f6f3g13/7f7g15/7fff7fffffffff3ff7fffffffdg10/7fbffff7fff7",
  "f57f7fffffffffbfffffffff3fff7ffdfffdbffffff7ff7fff3ffff77fffbfff7g13/777fffffdg15/afff",
  "fdfffff6g18/7fffffffeffeg24/eg31/efff3fcg17/cffcg16/bcfffffffeffbffdfffffcffedfffffff7",
  "ff7ff7g35/7ffecfffffff6ff6effffag11/2fffff6ffffffffefffeg17/7efffff7ffff77ffff7g12/6ff",
  "ffeg10/7fffffffefffeg23/7ffffff6g12/6fff6g13/7g22/6ffffffff7fff7f7f7g20/77ff7g37/7ff7f",
  "ffff66f7ffefffffff6f7feef6ff6g174/effffff6feff7g18/67ff7effefff77g10/eg23/e6ff6g26/7ff",
  "e7fffffff6efffffdg29/7fffff7feg65/efff5feg11/efffffefffffffff7g15/7ffffffedg11/dfffffc",
  "feg33/cfffffffff7fffffffffeffeff7ffffffffe5fffffef7g37/bfffbg19/eg11/ebffbg19/efffeg17",
  "/afffff3fffff6ffbg10/bfffbg38/effffeefffff7fff7f7g22/77g12/dg16/7fff6efff6ffffffff77fe",
  "fffffffefdg15/767ffeg156/3fff77g23/7g12/7ffff7g28/7g56/bbg15/afbffdeefff77f7f7fee7fe7g",
  "12/7fffe6g24/efffefffffeffefffffefffffe7fffffffff3ffffdfeffefffffff7e7ffeg145/dg15/efe",
  "fffdfffffffddfffeecfeeg14/eg27/eg10/efeffefffffedfefffffeg12/cfeffffffffecg447/bffffef",
  "fffffeg24/bg11/dg10/efffefffffffafffffffffefaeg12/dffffeffffafdffeg13/ccffeg29/6ffff77",
  "ffffedg16/e6f7ff7g29/eff7fffffffffcf7ffeg17/edg11/dg16/37eefffffffff7ffffbfeeffe7g12/7",
  "fffeff7fff7ffffffeg11/2fff2ff3ffaffffffffefff6ffffbff6ff7g29/bg11/bdfffffffefffefbffbg",
  "30/dffffffffag25/effffffdg14/cfacfecg10/ecg171/3f6ff6f7fff7g12/73g22/bg18/bg11/7fff6f7",
  "7ffff7g30/dg17/dg17/dffcg53/dffff6fffff6eg14/dfffffdf6dg11/cg38/4ffcg46/efffffeef6ffeg",
  "23/eff7effdfffffff75ffd"]

/-- Packed bitset 35 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask35 : Nat := sunMask% [
  "g16/3dg15/b7g16/7g24/eg11/6ffffff5fff3fffff7f7ffffag18/dfffffffff7ff7dg10/7ffff5g12/75",
  "fff7f7fff5fffffff7fff7g41/5f7fffffffff5f7fffff7fffffffffdfdg16/7g15/3fbffbff2ff7ffffff",
  "ffeffbg14/bg17/efffefffffff2ff7fffff7ffefff2g17/3f2fff2g13/7ff7g14/7fff7fbdfffdfffff7f",
  "ffffffdg19/7fff7ff77g18/3ff77ffdf7f7bg14/7fff7ffffffff7g13/77f7g14/bffffdaffffcg15/7ff",
  "ffffff7ffff7bffffeg15/bffffffffeg26/3ffffffff3ffffcg17/cg15/bbefffffffaffbff7fb3ff6fff",
  "6fffffff7fff7fffffeffffbg26/6fff6fffffffeffeefffffffbfbffffff2effff77g12/7fff7fffffffb",
  "ffff7bfffff7fffb7fffbfffffbf5ffffff7ffff7bfffbfffff35g22/7g18/5fffffffffbff3fff3dfffff",
  "dffffff7fffff6ff7ffffffff7ff7f6ffffffeff7ff77g52/eg11/e6fffff6fff6f6fffff7ffff6ffffef6",
  "f7g158/6g23/efffeg19/67fff7fffffff7ff77ffffffeg11/eg11/efff6fffff6ffffffff7ff7ffffffff",
  "7fff7fffffff6g19/bg17/bg41/bg17/bfffffbg17/bg26/6g11/7ffff6ecfffefefff6g18/6g11/7ffff7",
  "ffffffeg11/7g24/eg33/eg12/bffbg20/ebfbffffffffebg22/efffeg17/bff3f33ff7f7effbfffff7fff",
  "fbfffag16/7g23/bff3ff3fff9fbf7g18/7ff7bfffffbg10/bg12/3ffffbf7bffb3ffffffffbf3ffffffff",
  "bfffbg13/7ff7g158/3fff77g23/5g23/dg18/bfff7fffffffbfff7ffffffdg10/7g28/77fffffff3ffff6",
  "affffdeff7e77ffb37eff7f6g12/7ff7aeg12/efffefffffffefffeffffbbffff7fffff7fffff7ffffffff",
  "3fffbdfff7efffffff7ff7feg720/6ff7ffffffff7ff776fffffcafffae7g18/7f7fffffffffdfffdfffff",
  "fefffefffffff2ff7afffffbff2f7fffdfffffefffffaffbf3fffbdf5f775ffffff7cf7fcfff7g23/7f6ff",
  "ff77g13/7f7f7ffffeef7ff7g32/6ff6ffffffefeffeg28/7g17/735ecfffc7ffff7ffffffe0f7f5g12/3f",
  "f7affdffbdffffffeg11/aff72ff4f7b4fffffffef7f6ffffbff6ff3g19/74f7g17/bfdfffffffefffeg35",
  "/dg37/efffcfffffffafbfffffffcg13/efffcg165/bfffffffff7g16/73f7ffffffff77g31/bfffffffff",
  "7f7f6f7fbfff7g31/7g11/b7ffffbfeg15/3fcg33/beg18/cfffffffff76efff3g18/6dg11/cg57/7g30/e",
  "ffffffff6ffeff6f7fffffffffeffffffffeff7g11/6ffff"]

/-- Packed bitset 36 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask36 : Nat := sunMask% [
  "g33/bg65/bfffff7g25/dg177/bfffff7g11/bg36/eg16/7g24/7fffff6g48/7fffffffdg19/7fff7ff7g1",
  "9/7ff77ffdf7f7g15/7fff7ffffffff7g13/77g22/affffcg15/7g19/eg15/bffffffffeg26/bffffffff3",
  "ffffcg17/dg25/affbffffffff6fff6g22/bg26/6fff6fffffffeffeefffffffffbffffffaffffff7g183/",
  "7ff77g64/e6fffffefffef6fffff7ffff6ffffef6f7g219/7fff7g18/eg11/efffeg26/7g11/eg37/bg41/",
  "bg17/bg23/bg44/ecfffefffff7g18/eg11/7g23/7g95/effbffffffffebg22/efffeg20/3f3bff7f7effb",
  "fffff7ffffbfffbg348/7g42/bfff7fffffffbg65/affffdeff7f7fffbb7effff6g16/eeg24/efffeg10/7",
  "fffff7fffff7ffffffff3fffbdfff7ffffffff7ffffeg744/afffbg32/dfffdffffffefffefffffffafffa",
  "fffffbg20/affbfbfffbdfdfffdg41/7fffff7g22/eef7ff7g32/6ffeffffffefeg52/ecfffd7ffff7ffff",
  "ffe0f7f5g12/7ff7efffffbdffffffeg11/bff77ff4f7b4fffffffef7f6ffffbff6ff3g50/eg39/dg41/dg",
  "31/efffdg165/bfffffffff7g29/7g41/7f7f6f7fffff7g49/bfeg15/3fcg33/bg19/cfffffffff76efff3",
  "g31/cg97/6fffff7f7fffffffffeg11/7g11/6ffff"]

/-- Packed bitset 37 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask37 : Nat := sunMask% [
  "g76/eg68/dg39/dg83/dg39/bffeg11/eg17/bg17/efffeg19/efffeg62/dfffdg132/bffffdaffffdg30/",
  "bffffeg15/bffffffffeg35/bffffcg17/cg15/bbefffffffefffffffbfffefffeg17/eg35/eg28/ag31/b",
  "fffffbg14/bg20/bg10/dg54/bg47/eg59/eg11/eg23/eg191/efffeg19/eg47/eg42/eg19/bg17/bg41/b",
  "g17/bg67/efefffffeg130/bg35/ebg22/efffeg17/bffbffbffffffffbg10/bfffbg43/bffffff9g88/bg",
  "179/bg28/dg23/dg18/bg71/bffffeaffffdefffefffffffeffffeg16/eeg24/efffeffffbbg25/bfffbdg",
  "17/eg744/bg36/dfffdffffffefffefffffffafffeffffffffeg11/efffffeffffbffffdg13/eg62/eeg37",
  "/eg11/eg51/dfdfffdg12/ebg16/bfffaffdfffdffffffeg11/afffefffffbeg16/bg26/dg21/dg47/dg77",
  "/cg165/bg27/bg61/bg73/cg34/eg18/dg47/cg97/eg17/eg28/"]

/-- Packed bitset 38 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask38 : Nat := sunMask% [
  "g33/b7g41/eg22/bfffff7ffffffag191/7ffffbfffff7g11/bg36/eg10/7fffff7g24/7fffff6g31/7fff",
  "7g12/7fffffffdg19/7fff7ff7g19/3ff77ffdf7f7g15/7fff7ffffffff7g13/77g22/affffdg15/7g14/b",
  "ffffeg24/eg26/3ffffffff3ffffcg17/cg15/bbefffffffaffbffffbfff6fff6g49/7fff6fffffffefffe",
  "g16/affffff7g29/7ffffff7ffff7fffbfffffbfdg22/7dg41/5g12/7fff7ffffffdffffff7g20/7f6ffff",
  "ffeff7ff77g65/7fffff7fff6f7fffff7ffff6ffffef7f7g182/efffeg19/eg12/7g34/efff6g26/7fff7f",
  "ffffff6g19/bg17/bg41/bg17/bg62/7ffff7ecfffffffff6g54/7g24/eg46/bg23/eg11/ebg22/efffeg1",
  "7/bff3f73ff7f7effbfffff7ffffbfffbg43/3ffffff9fff7g59/7bg23/bg17/7g161/3fff77g23/7g46/7",
  "g11/7g61/affffdeff7e77fff3feffff6g12/7ff7aeg24/efffeg10/7fffff7fffff7ffffffff3fffbdfff",
  "7efffffff7ffffeg744/efffeg32/dfffdffffffefffefffffffafffeffffffffag17/effffbffffdg13/e",
  "g33/6ffff77g22/eef7ff7g32/6fffffffffefeffeg46/735ecfffd7ffff7ffffffe4f7f5g12/3ff7ag13/",
  "eg11/aff72ff5ffb6fffffffef7f6ffffbff6ff7g19/74g21/dfffffffefffeg35/dg41/dg17/cg13/efff",
  "cg165/bfffffffff7g17/bg10/77g31/bfffffffff7f7f6f7fbfff7g43/b7ffffbg17/3fcg33/bg19/dfff",
  "ffffff76efff7g18/6dg11/cg97/6fffff6f7fffffffffeg11/7g11/7ffff"]

/-- Packed bitset 39 in the quad geo8r07pos x certificate. -/
noncomputable def certificateQuadGeo8R07PosXMask39 : Nat := sunMask% [
  "g33/bg54/7g10/3g81/7fff5g55/7g11/7fffff7fffffffffdg39/bg17/bg36/eg16/7ffffff6g17/7g54/",
  "7fffffffdg19/7ffffff77g18/7ff77ffdf7f7g19/7ffffffff7g13/77f7g20/affffeg15/7g19/eg24/eg",
  "35/3ffffcg17/dg25/eg11/6fff6g17/effffbg26/6fff6g28/aefffff7g159/7g26/7g65/e7g11/7fffff",
  "7g11/7f7g182/eg36/7ff77g18/eg11/efff6g14/7ff7ffffffff7fff7fffffffeg37/bg41/bg17/bg68/e",
  "efffefefff7g18/eg11/7ffff7g18/7g95/eg11/ebg22/efffeg17/bff3f73ffffffffbfffff7ffffbfffb",
  "g16/7g331/5g23/dg18/bfff7g11/7g61/afffffeffffffffbffeff7g18/ag13/efffefffffffefffeffff",
  "bbffff7g11/7ffffffff3fffbffff7ffffffff7ff7g746/ag36/dfffdffffffefffefffffffafffeg26/ef",
  "fffbffffdg47/7fffff7g22/eef7ff7g32/6ff6ffffffffeg53/dffff7ffff7ffffffe1f7f5g12/3ff7aff",
  "dffbdffffffeg11/aff76ff5f7b4g16/bff7ff7g19/75f7g27/eg39/dg49/eg23/efffdg165/bfffffffff",
  "7g28/77g47/7fbfff7g49/bfeg15/3fcg33/bg35/3g31/cg57/7g39/6g17/eg11/7g11/6ffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R07PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R07PosXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R07PosXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R07PosXMask3
private noncomputable def m2c0 : Nat := certificateQuadGeo8R07PosXMask4
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R07PosXMask5
private noncomputable def m5 : Nat := (sunMask% ["g4320/"])
private noncomputable def m6 : Nat := certificateQuadGeo8R07PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R07PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R07PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R07PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R07PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R07PosXMask11
private noncomputable def m12 : Nat := (sunMask% ["g4320/"])
private noncomputable def m13 : Nat := certificateQuadGeo8R07PosXMask12
private noncomputable def m14 : Nat := certificateQuadGeo8R07PosXMask13
private noncomputable def m15 : Nat := certificateQuadGeo8R07PosXMask14
private noncomputable def m16 : Nat := certificateQuadGeo8R07PosXMask15
private noncomputable def m17 : Nat := certificateQuadGeo8R07PosXMask16
private noncomputable def m18 : Nat := (sunMask% ["g4320/"])
private noncomputable def m19 : Nat := certificateQuadGeo8R07PosXMask17
private noncomputable def m19c0 : Nat := certificateQuadGeo8R07PosXMask18
private noncomputable def m20 : Nat := (sunMask% ["g4320/"])
private noncomputable def m21 : Nat := (sunMask% ["g4320/"])
private noncomputable def m22 : Nat := (sunMask% ["g4320/"])
private noncomputable def m23 : Nat := (sunMask% ["g4320/"])
private noncomputable def m24 : Nat := certificateQuadGeo8R07PosXMask19
private noncomputable def m24c0 : Nat := certificateQuadGeo8R07PosXMask20
private noncomputable def m24c450 : Nat := certificateQuadGeo8R07PosXMask21
private noncomputable def m25 : Nat := certificateQuadGeo8R07PosXMask22
private noncomputable def m25c0 : Nat := certificateQuadGeo8R07PosXMask23
private noncomputable def m26 : Nat := certificateQuadGeo8R07PosXMask24
private noncomputable def m27 : Nat := certificateQuadGeo8R07PosXMask25
private noncomputable def m28 : Nat := certificateQuadGeo8R07PosXMask26
private noncomputable def m29 : Nat := certificateQuadGeo8R07PosXMask27
private noncomputable def m30 : Nat := certificateQuadGeo8R07PosXMask28
private noncomputable def m30c0 : Nat := certificateQuadGeo8R07PosXMask29
private noncomputable def m31 : Nat := (sunMask% ["g4320/"])
private noncomputable def m32 : Nat := (sunMask% ["g4320/"])
private noncomputable def m33 : Nat := (sunMask% ["g4320/"])
private noncomputable def m34 : Nat := certificateQuadGeo8R07PosXMask30
private noncomputable def m35 : Nat := certificateQuadGeo8R07PosXMask31
private noncomputable def m35c0 : Nat := certificateQuadGeo8R07PosXMask32
private noncomputable def m36 : Nat := certificateQuadGeo8R07PosXMask33
private noncomputable def m37 : Nat := (sunMask% ["g4320/"])
private noncomputable def m38 : Nat := (sunMask% ["g4320/"])
private noncomputable def m39 : Nat := certificateQuadGeo8R07PosXMask34
private noncomputable def m40 : Nat := certificateQuadGeo8R07PosXMask35
private noncomputable def m41 : Nat := certificateQuadGeo8R07PosXMask36
private noncomputable def m42 : Nat := certificateQuadGeo8R07PosXMask37
private noncomputable def m43 : Nat := certificateQuadGeo8R07PosXMask38
private noncomputable def m44 : Nat := certificateQuadGeo8R07PosXMask39

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 43547, 67, 45167, 34501, 314900, 66910, 233539, 100710, 100800, 515, 124470, 252743,
    104062, 260708, 260683, 37607, 63164, 260732, 68277, 266461, 37582, 108278, 551, 38904, 64470,
    127357, 197, 26931, 70015, 107847, 260745, 79373, 331044, 312139, 79201, 193416, 260758,
    186664, 260819, 43885, 208130, 199480, 260774, 94949, 373545, 220370, 43647, 43662, 198448,
    103166, 271362, 312813, 370648, 236296, 266388, 260794, 94541, 10559, 63600, 128613, 27831,
    108883, 80211, 199682, 199698, 11957, 208746, 39482, 260969, 260924, 11282, 243572, 39044,
    27757, 63714, 229292, 34863, 101100, 312843, 189134, 80152, 12098, 300295, 299138, 235430,
    11394, 163780, 197551, 176844, 39324, 64871, 53791, 125646, 151001, 180267, 287970, 260938,
    147240, 142820, 161490, 35845, 11124, 101007, 104540, 125699, 54068, 1148, 52889, 35132,
    28561, 104622, 1461, 44781, 3699, 260870, 266472, 39622, 260853, 101209, 95377, 80085, 136414,
    101601, 95016, 80461, 49977, 49654, 39518, 115764, 95654, 163761, 28325, 35232, 125761, 3737,
    53918, 158955, 44065, 260911, 268136, 11836, 43950, 70625, 11077, 95430, 44601, 136627,
    243338, 322468, 2368, 299163, 261066, 229316, 242393, 209002, 54107, 40645, 268116, 55590,
    252812, 38008, 325010, 242001, 54277, 37947, 320631, 110062, 243673, 211908, 239640, 220824,
    187054, 1854, 2308, 36050, 82804, 116056, 330338, 407889, 97374, 261087, 96215, 195378,
    140069, 81100, 261312, 266945, 261146, 30840, 101737, 292300, 221121, 109515, 127529, 253905,
    252844, 255620, 12892, 113048, 164009, 28905, 218213, 247100, 177358, 169712, 82187, 103665,
    164455, 261203, 198577, 340891, 107942, 312884, 381003, 95889, 128663, 261381, 136714, 71430,
    136738, 140153, 65328, 29852, 243803, 376076, 13295, 116761, 170723, 208276, 261279, 151536,
    261295, 228105, 242943, 261116, 31008, 301617, 107377, 279377, 4143, 65088, 97980, 138815,
    255926, 250522, 179608, 194300, 53164, 36691, 261781, 126334, 55383, 55400, 85294, 123821,
    239920, 254657, 96073, 181619, 110340, 55532, 110360, 17700, 252987, 261491, 241443, 206192,
    282707, 103541, 36071, 116104, 197469, 236722, 148762, 169876, 243973, 166028, 14777, 308955,
    261539, 112659, 115978, 261555, 222823, 46168, 68664, 13938, 371387, 36281, 96402, 340049,
    344286, 96441, 95788, 67393, 279322, 201092, 261196, 233649, 82254, 261360, 71887, 40067,
    3007, 261219, 319454, 261232, 236609, 140131, 49803, 66521, 261395, 206588, 169956, 116442,
    241070, 143281, 73389, 128896, 83374, 178299, 309015, 147728, 262051, 362078, 262357, 83408,
    143978, 96912, 262064, 55844, 278187, 144007, 16875, 105565, 36491, 147766, 5442, 117740,
    153286, 255791, 273442, 113236, 309073, 294622, 5484, 206650, 118108, 50193, 209255, 55215,
    162298, 221413, 286235, 261708, 65617, 31559, 200581, 181510, 85798, 321451, 14596, 55315,
    322642, 47050, 55367, 290241, 177460, 56475, 131262, 230011, 30348, 17453, 190317, 291624,
    147868, 206819, 131447, 200715, 261888, 153046, 193851, 322825, 208314, 16372, 170121, 101137,
    116231, 250275, 243729, 61874, 308962, 160839, 30959, 130499, 56334, 5380, 170048, 229084,
    222996, 72495, 56367, 4235, 4249, 152478, 117717, 130852, 67500, 250469, 200406, 107154,
    111584, 36529, 36558, 137347, 73791, 14483, 151797, 49186, 177281, 369358, 73875, 113375,
    206041, 160999, 181080, 131068, 261692, 218378, 198174, 282576, 262144, 47010, 220184, 236926,
    132315, 43280, 261756, 181121, 212415, 344190, 152866, 261817, 369268, 200608, 261829, 113468,
    132592, 171247]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [226530, 206155, 261871, 16083, 325251, 124768, 40456, 46681, 73949, 98347, 41284, 62010,
    144555, 350923, 45605, 267208, 262287, 262296, 84260, 334610, 97291, 112434, 129503, 181405,
    105519, 55057, 55073, 212528, 31339, 171169, 105690, 68746, 261669, 280536, 198758, 261775,
    55330, 262220, 152933, 17470, 199960, 55488, 250575, 105244, 143699, 56225, 250957, 262624,
    118287, 171551, 288466, 118367, 322046, 182021, 5695, 182043, 262640, 213125, 133108, 322919,
    410049, 253815, 262691, 268891, 262709, 213245, 432045, 262730, 248081, 396779, 262742,
    201773, 230350, 295485, 322944, 244621, 105997, 133320, 230414, 322973, 6005, 423106, 240830,
    149578, 287530, 262805, 262826, 86661, 6161, 209848, 262860, 258604, 401067, 295634, 244780,
    213408, 262911, 256323, 141212, 6231, 415963, 6247, 148136, 309512, 201980, 274363, 262956,
    337483, 404200, 262976, 19359, 171763, 413133, 145493, 263018, 263030, 295768, 213576, 182385,
    413166, 327597, 305582, 396851, 145700, 57208, 19710, 263094, 195568, 87131, 138032, 394513,
    332008, 188714, 106175, 330800, 47310, 64416, 394531, 263184, 334930, 422077, 415784, 19895,
    305703, 87274, 399712, 237776, 344765, 213745, 408808, 224099, 263244, 305778, 263279, 330924,
    263290, 208590, 296007, 57488, 263311, 263317, 118742, 139694, 20165, 309636, 98816, 221698,
    335101, 429851, 263347, 171915, 20297, 263385, 263402, 230779, 148844, 111464, 263450, 395944,
    102524, 358130, 263461, 194699, 6819, 263484, 214069, 150022, 38634, 323402, 263510, 87739,
    309726, 311326, 389482, 88034, 88076, 349172, 172355, 99023, 343965, 108561, 179664, 420046,
    380517, 389959, 418384, 338465, 380542, 352714, 245269, 383887, 409698, 263715, 401255,
    376527, 20995, 7295, 58157, 263747, 21061, 41686, 253270, 186476, 41710, 263766, 316385,
    67799, 263791, 32776, 7390, 417436, 381524, 21214, 346103, 432167, 263865, 7582, 58318,
    231400, 263912, 192031, 254817, 397640, 7673, 51397, 192074, 345179, 58487, 345191, 58501,
    289111, 68896, 202862, 361710, 58633, 263946, 162600, 431873, 207390, 347050, 359431, 361967,
    67982, 219276, 186792, 406829, 89022, 312513, 231586, 99115, 264051, 119814, 231649, 289231,
    423743, 264076, 207484, 99155, 382804, 417249, 332743, 58983, 186959, 264137, 429592, 165196,
    154901, 183714, 264181, 59072, 395367, 214852, 264227, 59106, 120114, 222142, 260336, 162620,
    33327, 245741, 421762, 264303, 33396, 76021, 8287, 162644, 432178, 336340, 297102, 264378,
    66727, 215419, 287598, 429825, 399122, 292245, 160025, 76532, 90363, 276056, 76563, 419822,
    369986, 264412, 264444, 402334, 120865, 302238, 394881, 428280, 264470, 23607, 99691, 307330,
    219517, 385394, 184466, 9269, 264668, 90883, 264700, 9388, 393592, 33568, 264815, 373176,
    386345, 121181, 382306, 62733, 371768, 400738, 246298, 232235, 406254, 60312, 121354, 264876,
    121383, 399227, 184824, 264889, 225533, 264918, 342507, 425229, 156450, 99854, 232397, 42012,
    227541, 91352, 208424, 289692, 265001, 364951, 265036, 314322, 257662, 265054, 314338, 386231,
    354586, 216210, 314370, 232533, 165526, 371512, 276830, 77381, 24546, 91679, 404626, 238648,
    257817, 428849, 280667, 235110, 265365, 232751, 221877, 174969, 420196, 278812, 92282, 265407,
    265414, 265450, 174995, 238769, 129647, 265461, 255512, 265516, 403883, 410613, 353507,
    360267, 265542, 308184, 366580, 388861, 165630, 134884, 265568, 308221, 146608, 269476,
    298198, 319946, 278914, 265608, 92634, 265641, 265657, 92789, 238966, 185341, 400109, 249425,
    111136, 265702, 265718, 258134, 258175, 265734, 135290, 277385, 33983, 371079]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [359128, 388116, 265792, 322177, 48011, 109164, 265811, 265830, 381326, 141765, 168278, 383217,
    111198, 139007, 410887, 253513, 148551, 265957, 377185, 265984, 175398, 400244, 277504, 93273,
    146875, 176771, 139766, 417390, 325545, 176794, 427697, 122622, 266037, 308664, 126906,
    239332, 135908, 26153, 326350, 373437, 246982, 266096, 266124, 128438, 353658, 157466, 266131,
    337128, 66295, 239412, 53350, 266154, 61492, 127246, 185639, 266214, 142005, 93793, 93812,
    298872, 210719]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2c0 : List Nat :=
  [195201, 66310, 100609, 266310, 9964, 34393, 34414, 157771, 45726, 217456, 111508, 208511, 129,
    260659, 63597, 205402, 288, 34747, 178913, 127250, 199197, 52582, 26754, 108344, 161387,
    10131, 27081, 10409, 10465, 383, 37635, 103098, 69950, 199368, 10263, 94184, 391, 124452,
    27062, 139063, 205384, 37650, 94832, 139296, 129718, 79010, 94028, 79081, 69850, 279563,
    27261, 241177, 205605, 66919, 10164, 208649, 34608, 94917, 259169, 11235, 34872, 179227,
    247074, 150801, 63977, 35809, 303055, 266368, 157994, 39023, 103249, 254643, 79247, 115548,
    112184, 272025, 125538, 280780, 53833, 70861, 104555, 317550, 111331, 79761, 269596, 147182,
    52625, 266502, 125652, 80538, 35948, 266550, 266515, 111529, 104492, 177871, 271396, 95201,
    11923, 11728, 100953, 112284, 247811, 147159, 208791, 94737, 266668, 45259, 208705, 64743,
    52679, 38971, 40550, 11524, 35160, 104473, 10627, 196013, 35887, 79697, 52856, 45238, 1761,
    180330, 272173, 150624, 208778, 222508, 70277, 260209, 292398, 61754, 64169, 269619, 11027,
    107974, 39539, 28391, 266645, 199778, 53897, 37973, 167021, 260889, 220124, 266693, 198651,
    112404, 180516, 46286, 39928, 320072, 12198, 266589, 321880, 11506, 271387, 161369, 29326,
    205895, 268486, 254893, 116123, 189660, 81040, 81721, 46766, 269660, 314964, 271495, 266931,
    326661, 45326, 235529, 299391, 271556, 43992, 294311, 2800, 206496, 73008, 201219, 200332,
    73111, 130519, 300514, 107487, 295060, 244275, 84141, 35860, 95477, 158223, 1290, 46124,
    97337, 124604, 96115, 35983, 79937, 210944, 198630, 95522, 104107, 189552, 266602, 12619,
    36085, 14709, 149040, 136956, 376056, 180569, 61870, 266927, 125726, 71176, 81810, 284814,
    2560, 95724, 211792, 67111, 67391, 166809, 252857, 293611, 343368, 71805, 82040, 377886,
    372194, 82948, 113057, 38280, 62285, 29759, 201180, 35659, 322502, 29821, 101427, 61921,
    142280, 326513, 201247, 12600, 268669, 273672, 268679, 236670, 83400, 15201, 170064, 237135,
    128693, 3158, 73574, 83612, 72576, 268421, 14552, 209292, 319497, 267088, 169291, 65635,
    266822, 237169, 31620, 241412, 149311, 29141, 252918, 125005, 226521, 341051, 84108, 325812,
    127893, 229101, 17719, 131507, 85507, 84227, 43341, 354968, 48601, 115868, 150843, 53804,
    158153, 27955, 220400, 2408, 198344, 81664, 348774, 123274, 266883, 28756, 112594, 198291,
    111571, 200926, 127514, 312945, 30861, 281654, 266730, 300386, 254691, 71677, 67124, 71743,
    81320, 95771, 185860, 2115, 71343, 266981, 82169, 273309, 101389, 97596, 67015, 292369,
    178006, 226828, 269673, 168536, 169788, 267055, 254928, 54931, 348656, 302530, 206598, 262021,
    55766, 96828, 40876, 317681, 176146, 300338, 50793, 229949, 159310, 278172, 170372, 418595,
    170388, 67029, 310758, 158751, 117786, 140830, 15339, 248969, 66819, 180706, 140460, 55149,
    72600, 209243, 372519, 170966, 164309, 38414, 189369, 4816, 385186, 266805, 267118, 15612,
    143535, 309149, 44334, 167606, 17240, 309048, 17255, 262177, 271661, 181146, 267136, 190511,
    229855, 132427, 290103, 179412, 351021, 15984, 320728, 206102, 17542, 4955, 3579, 85849,
    127672, 256020, 143679, 5075, 193837, 47154, 159564, 131495, 84218, 196251, 267219, 74143,
    315068, 309261, 153604, 74208, 242468, 427765, 113779, 171581, 177582, 86349, 144860, 213086,
    237283, 373590, 213175, 253793, 362531, 379479, 213295, 381709, 148066, 341474, 182186,
    425408, 206882, 267293, 64263, 369668, 189381, 32136, 149597, 230532, 268998, 350406, 41492,
    244891, 374155, 114084, 182421]
private theorem eq2c0 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, 3, 3) (0, 1, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [389864, 213678, 271753, 145776, 263180, 182580, 19919, 330457, 251370, 133826, 146072, 20221,
    57610, 267395, 213946, 274743, 432194, 344850, 420517, 57986, 349236, 188815, 318236, 258773,
    67768, 432214, 191932, 414225, 183213, 387345, 154336, 283441, 21507, 347015, 386680, 363058,
    172801, 7869, 58883, 176420, 271893, 264223, 8453, 108653, 329849, 380796, 242268, 8688,
    264485, 349488, 414484, 321064, 276427, 418266, 90858, 360120, 392668, 423393, 186574, 378551,
    60523, 358885, 166712, 197428, 62826, 384293, 404669, 42179, 421476, 399422, 325449, 325457,
    122125, 388102, 429063, 234728, 269824, 329290, 269849, 176927, 61404, 383441]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, 3, 3) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, 3, 3) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [9938]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [93896, 47, 93941, 34367, 48458, 48161, 10111, 69876, 10013, 260688, 34700, 123058, 743, 136242,
    11558, 94304, 161317, 10740, 70117, 115625, 124500, 49111, 147105, 78938, 157796, 793, 52828,
    127266, 116908, 269857, 299326, 123190, 300286, 158942, 12045, 44111, 136420, 109699, 272495,
    48550, 346257, 96838, 299294, 5403, 70776, 96142, 35260, 61724, 1823, 124619, 30738, 80908,
    250618, 151160, 67177, 268528, 268314, 167108, 325280, 84598, 372240, 181423, 113176, 46507,
    143441, 51050, 63446, 370733, 221428, 300711, 40467, 96095, 137639, 113756, 288501, 5740,
    267351, 327740, 410138, 237814, 57783, 33347, 173344, 257364, 168079, 412322, 265353, 270356,
    205169, 26338, 122941, 136123]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [9938]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [93897, 315677, 160684, 69638, 48458, 93953, 34367, 93941, 10013, 43565, 103104, 53425, 48895,
    27155, 340525, 199439, 10333, 115625, 260688, 38879, 175728, 11558, 52696, 161317, 64031,
    53612, 147105, 103133, 299326, 79810, 136420, 105315, 211971, 193318, 157796, 139342, 208123,
    281599, 1823, 30742, 80908, 142995, 311543, 348684, 179507, 113176, 320090, 35042, 150796,
    70776, 158044, 150878, 49642, 28243, 140108, 1644, 61724, 2288, 95670, 49962, 12045, 1714,
    793, 260095, 189312, 170675, 286909, 210973, 286205, 115958, 321999, 67177, 16413, 167108,
    337634, 40897, 299537, 299294, 372240, 300131, 181423, 143443, 105088, 370733, 144323, 236996,
    109063, 267351, 150197, 19958, 350521, 237814, 146116, 224643, 257364, 420546, 366302, 373167,
    23837, 412322, 265353, 408005, 270356]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 93896, 34367, 157745, 260688, 26863, 27050, 208112, 38843, 69950, 111508, 10465, 70212,
    69689, 94304, 39075, 94832, 10263, 34608, 123058, 78938, 10111, 279563, 27070, 108344, 45791,
    269857, 26754, 69953, 305, 94024, 147105, 10740, 241177, 111331, 94917, 95100, 10769, 95201,
    103249, 70117, 272330, 139956, 35308, 104473, 10114, 39023, 11558, 346674, 157994, 123190,
    193318, 42957, 68357, 49642, 161387, 52625, 35983, 109420, 259369, 210908, 70277, 63977,
    111529, 123210, 114892, 101110, 100953, 147186, 300286, 11742, 127266, 28528, 163817, 268095,
    10625, 112518, 129922, 300562, 107976, 44094, 158942, 167021, 185747, 103284, 48601, 95108,
    101567, 95541, 1758, 64743, 54013, 47148, 68475, 268234, 158003, 268243, 29290, 268106, 61792,
    95522, 193570, 206496, 272495, 268314, 54890, 36344, 12566, 130519, 194164, 170064, 372240,
    186025, 239733, 201342, 241393, 273229, 268453, 55508, 51231, 153059, 147587, 193858, 272091,
    100901, 64169, 112284, 158223, 79937, 96142, 70545, 1823, 68527, 101630, 74278, 161369,
    158153, 97347, 28752, 81721, 288158, 272567, 209045, 108899, 165846, 81810, 71552, 81166,
    250228, 81925, 343368, 220497, 109699, 112462, 226828, 101849, 376125, 167110, 176054, 301831,
    82577, 169986, 268669, 147726, 48550, 197644, 55766, 40847, 96838, 139454, 176146, 3158, 5403,
    181423, 221209, 124764, 300514, 85745, 385186, 304571, 83799, 63458, 152001, 294903, 266822,
    300711, 56079, 31620, 144267, 261465, 16139, 51172, 56496, 3627, 84218, 56247, 159584, 84276,
    168966, 104107, 11094, 80908, 81636, 36085, 211591, 2408, 2430, 112594, 302507, 111571,
    103555, 170158, 201592, 250192, 125726, 266931, 200926, 30861, 81192, 209068, 67111, 50033,
    271556, 68646, 13873, 96399, 71805, 217789, 2270, 101389, 235725, 177394, 178799, 198540,
    268528, 14075, 292369, 128859, 82262, 82291, 13256, 201207, 360302, 164207, 61921, 125242,
    254982, 181299, 294103, 12590, 242424, 240583, 43155, 176133, 248283, 131843, 294782, 96828,
    270183, 84712, 280825, 189859, 250454, 73574, 73634, 82644, 4758, 164311, 209292, 320082,
    44334, 151969, 30280, 15772, 36715, 149303, 137601, 132703, 4955, 163276, 181178, 54720,
    96095, 131495, 362196, 74080, 51263, 74143, 330004, 137857, 362469, 391590, 392935, 221571,
    56582, 420481, 421038, 288481, 237261, 144869, 268863, 285533, 362520, 288501, 5740, 385372,
    268879, 285027, 171720, 369668, 196260, 145480, 19386, 383666, 357979, 253849, 327719, 237814,
    408087, 118806, 213946, 234248, 251483, 191431, 87648, 57783, 287573, 283251, 429093, 253167,
    364525, 420517, 349236, 291808, 7183, 343973, 376484, 191863, 154239, 224764, 194789, 183353,
    37112, 283516, 278410, 258878, 183561, 345249, 203251, 264223, 391796, 155000, 371495, 347213,
    211294, 203310, 33347, 286124, 192472, 348254, 120742, 392346, 329849, 238321, 393414, 9215,
    264762, 9466, 9530, 281275, 169084, 412322, 62826, 333251, 60720, 265353, 269423, 373698,
    234732, 406350, 407508, 428575, 314765, 298805, 26235, 26338, 48086, 122941, 398262, 371370,
    371886, 279215]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [195201, 48220, 10013, 48161, 157771, 34414, 34393, 94184, 124452, 103069, 63597, 139296, 129,
    52582, 165, 27261, 79382, 179227, 10409, 260269, 94046, 66919, 125652, 208791, 10164, 34700,
    280770, 247074, 62101, 220124, 79761, 115625, 79341, 208778, 49111, 269596, 157796, 79247,
    70046, 52696, 147182, 79693, 139035, 38971, 158117, 70861, 37973, 300386, 113057, 269619,
    266589, 1290, 115868, 97337, 12045, 44111, 176005, 147425, 29326, 149040, 325651, 39928,
    45326, 252857, 2115, 322502, 148996, 402658, 237135, 167482, 206062, 401970, 370733, 84141,
    256020, 17719, 80538, 52856, 45238, 1584, 11027, 35260, 11524, 124619, 282380, 205895, 81664,
    85611, 123274, 266883, 269660, 3914, 266730, 169917, 43992, 294311, 29759, 269673, 35659,
    168536, 326513, 201243, 325280, 84598, 105446, 48639, 83400, 40876, 179507, 229949, 170372,
    382929, 212761, 28652, 65663, 237169, 244275, 17240, 309048, 178159, 267181, 85849, 113520,
    273273, 206837, 74208, 177582, 335729, 86349, 343493, 274156, 271032, 86807, 64263, 189381,
    362653, 230532, 268998, 350406, 244891, 191175, 57610, 352421, 274743, 88138, 191799, 253220,
    340004, 58380, 245534, 172801, 8688, 168079, 349488, 365292, 321064, 392668, 60523, 240647,
    42179, 299874, 386929, 325471, 359099, 233016, 359116, 269849, 321666, 205169, 271276]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [111265, 298898, 48220, 48161, 69633, 26794, 26640, 456, 103069, 226454, 94168, 127251, 42935,
    94416, 42545, 37567, 150303, 136242, 34418, 27215, 387, 28458, 26687, 11357, 79343, 70358,
    42662, 157796, 115625, 12116, 260269, 150758, 196423, 104400, 193450, 11989, 28674, 269919,
    49111, 53772, 178066, 179365, 94046, 210742, 27798, 66472, 147422, 109986, 176005, 140607,
    45326, 35523, 97515, 402248, 252857, 40256, 218053, 178312, 113517, 31887, 376100, 206179,
    139035, 70583, 70913, 293912, 12146, 28225, 96115, 35106, 193876, 44787, 1737, 407613, 200047,
    123274, 28772, 54202, 304183, 12738, 229386, 158439, 151411, 206369, 200120, 123595, 129330,
    49815, 272883, 127608, 153210, 84598, 125844, 236661, 179507, 162222, 181440, 73587, 376094,
    73652, 170372, 143474, 206062, 261439, 67569, 281081, 17580, 212135, 181225, 108110, 357495,
    237035, 171752, 230559, 380391, 191183, 418728, 251303, 237825, 6958, 411317, 119369, 252139,
    257908, 52321, 401824, 258365, 350827, 53365]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [111265, 298898, 195215, 48220, 48161, 34341, 69633, 52612, 26640, 235253, 42935, 165, 103069,
    42545, 456, 63597, 79382, 69860, 136242, 34393, 66919, 299054, 139296, 62101, 27215, 260269,
    270373, 11357, 49111, 94046, 94280, 79247, 196423, 270393, 136220, 66472, 293912, 38971,
    37973, 42662, 300386, 376100, 100833, 139035, 95003, 12116, 266589, 150744, 11989, 150973,
    147422, 28674, 114910, 252857, 162222, 376094, 113517, 17580, 17719, 326509, 34700, 210742,
    79693, 95323, 52856, 115868, 96115, 52877, 35106, 205701, 35260, 53897, 39633, 11524, 124619,
    44111, 123274, 272607, 266902, 178066, 266927, 151411, 258459, 211792, 117423, 43992, 269673,
    35659, 343681, 65390, 84598, 125844, 125291, 170372, 218053, 382929, 143474, 206062, 261439,
    144282, 67569, 281081, 113520, 212135, 41305, 17616, 72733, 271032, 362653, 171750, 380391,
    244891, 391670, 418728, 249675, 41518, 57610, 191799, 106279, 340004, 361353, 8371, 120256,
    357048, 430918, 325471, 205169, 123017, 407588]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [195201, 69633, 10013, 26640, 157771, 93953, 48458, 34414, 34393, 108717, 127251, 340525, 53425,
    94184, 302, 94257, 103071, 94416, 34418, 136242, 139296, 94252, 27261, 10164, 260269, 280770,
    11357, 10409, 104265, 115625, 247074, 79341, 115868, 37973, 270565, 70358, 11907, 94046,
    157796, 12116, 266579, 2288, 52696, 180184, 27798, 10757, 158117, 40550, 125652, 220124,
    39069, 53774, 179365, 71589, 143947, 38063, 401970, 293912, 42877, 53716, 104400, 49111,
    29326, 200047, 180532, 170131, 377561, 206369, 2115, 348656, 3053, 278147, 273674, 44280,
    282680, 223516, 354969, 193450, 80538, 150796, 49900, 11167, 12146, 96115, 38141, 282376,
    266883, 195677, 112351, 269660, 71128, 158439, 45326, 151411, 81201, 200120, 95771, 201131,
    269673, 272883, 127608, 325280, 181440, 278164, 55903, 186938, 105088, 382931, 212761, 244275,
    17240, 61969, 17542, 376100, 126401, 206837, 271032, 350406, 230559, 380391, 267349, 224177,
    352421, 432237, 6981, 183089, 340004, 172801, 9182, 203706, 361811, 260442, 366420, 60523,
    184962, 42179, 359099, 321666, 227745]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9938]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [93896, 66310, 34367, 195201, 34393, 108717, 10013, 34414, 157771, 48458, 93953, 217456, 340525,
    38843, 53425, 199368, 161387, 288, 10465, 94184, 108344, 34747, 94832, 103104, 10409, 10111,
    78938, 124452, 69950, 139296, 157796, 193318, 10263, 142051, 180184, 10333, 147105, 34945,
    139342, 27261, 241177, 94046, 10769, 272330, 94917, 79341, 68357, 53483, 150801, 259227,
    39023, 247074, 11558, 34608, 103249, 205605, 79247, 104555, 10164, 292412, 11234, 175728,
    115625, 80538, 64031, 267641, 37959, 45363, 280770, 64663, 70861, 125652, 35308, 266368,
    10757, 52625, 10627, 270565, 107126, 208778, 94737, 104473, 11923, 11728, 27765, 269596,
    35948, 266618, 64743, 54013, 70277, 129772, 112284, 38971, 321880, 158117, 107976, 37973,
    101110, 12198, 35887, 48601, 97329, 2288, 40550, 167021, 220124, 136420, 288009, 52696, 95108,
    46124, 163817, 199553, 3914, 54931, 300338, 272091, 100901, 150796, 266579, 115868, 150843,
    96115, 11027, 80439, 272173, 158942, 147425, 30742, 269660, 81166, 300386, 206369, 193570,
    343368, 206496, 28987, 169213, 168536, 360302, 95904, 301831, 61921, 3053, 273674, 299294,
    319497, 267088, 244275, 194356, 95477, 158223, 1584, 1823, 95522, 150624, 266602, 303959,
    105315, 80908, 29326, 42984, 80924, 254893, 2408, 269980, 28752, 97410, 71128, 266931, 81810,
    71554, 115958, 45326, 271513, 200979, 127752, 250228, 321999, 271556, 95771, 2115, 222834,
    113057, 67177, 62285, 269673, 35659, 322502, 28996, 335533, 29821, 116747, 348656, 326513,
    4120, 402658, 40847, 268679, 83400, 15215, 317681, 299537, 74454, 97904, 179507, 372240,
    159310, 73634, 105088, 85745, 143458, 401970, 28652, 266805, 270588, 65635, 288121, 320090,
    241393, 387375, 304571, 152001, 110287, 190511, 401985, 271593, 45570, 15984, 96095, 131495,
    30564, 85507, 74080, 223516, 354969, 53804, 61792, 12045, 104107, 161369, 96165, 205895,
    211591, 266883, 302507, 286909, 103555, 229386, 200093, 200926, 30861, 281654, 266730, 81201,
    71677, 166809, 50041, 38256, 116340, 273309, 97596, 167108, 136490, 13256, 256061, 127608,
    268661, 348680, 131843, 96828, 40876, 176146, 84700, 300131, 181423, 270183, 250454, 278172,
    149222, 418595, 186938, 143443, 170966, 322217, 209292, 4816, 38063, 132280, 370733, 17240,
    61969, 46600, 218129, 267136, 132427, 290234, 290099, 208532, 209358, 290833, 117865, 380301,
    97107, 320728, 206102, 17514, 261887, 132676, 261465, 113503, 267181, 51172, 3579, 170564,
    267184, 56496, 256020, 273273, 84218, 86216, 392935, 56582, 86349, 343775, 213175, 313263,
    271032, 171720, 57029, 64263, 189381, 149597, 230532, 350406, 87057, 114084, 267351, 389864,
    422139, 19754, 394552, 182580, 394398, 19958, 327697, 344834, 271792, 146072, 202565, 213872,
    237814, 392906, 20344, 350298, 6696, 213946, 146100, 352421, 352436, 146116, 274743, 20418,
    148373, 288934, 344850, 420519, 411384, 349236, 416104, 269209, 245534, 328031, 358499,
    183561, 172801, 289153, 289171, 33113, 383940, 271893, 177717, 407299, 349411, 108653, 257364,
    347422, 90341, 242268, 8688, 349488, 90620, 102823, 414484, 276427, 430223, 373167, 260442,
    423393, 9530, 366420, 378551, 60523, 358887, 412322, 349898, 234675, 265353, 42179, 421476,
    247595, 47934, 408005, 359099, 291300, 234795, 298371, 321666, 402391, 233284, 350166, 370612,
    175474, 383358, 329535, 122941, 138686, 226415, 227745, 252706, 359569]
private theorem eq13 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, 1, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [160684, 93941, 100609, 43565, 199197, 127250, 61563, 111818, 208480, 63597, 279563, 37593,
    208649, 103071, 52582, 178913, 383, 38879, 37650, 27155, 199439, 10131, 208464, 260659,
    247938, 94252, 161317, 179227, 79810, 79761, 27081, 35809, 79595, 111529, 34786, 37635,
    199387, 281599, 52679, 68329, 26754, 125538, 95670, 272025, 69850, 61754, 269619, 299326,
    180330, 42877, 142995, 46286, 320072, 2800, 142280, 211971, 40897, 17719, 43341, 66919,
    129531, 35042, 70776, 52856, 1610, 158044, 124604, 35983, 150878, 79937, 158104, 169224,
    330904, 303980, 260095, 81664, 348774, 2461, 112594, 271495, 127514, 284814, 81196, 185860,
    104691, 241231, 38280, 267055, 317775, 50793, 170838, 186025, 14552, 385186, 237169, 149311,
    319359, 181146, 290038, 127893, 137639, 131507, 84227, 196251, 171514, 242468, 213086, 237283,
    285027, 360228, 274536, 350521, 432194, 58883, 366302, 43493, 325449, 329290, 387267, 136123]
private theorem eq14 : m13 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, 3, 7) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [47, 26640, 43565, 127251, 52563, 94257, 103071, 279563, 94304, 123058, 161317, 94416, 45791,
    268095, 94252, 199439, 79761, 111508, 574, 70117, 136275, 11357, 27798, 123190, 150878,
    169224, 104400, 104265, 95100, 42957, 205499, 49642, 109420, 210908, 53716, 247837, 211971,
    201342, 193450, 52856, 80571, 279581, 95670, 151055, 180532, 179365, 209126, 268314, 142280,
    44280, 282680, 186025, 294903, 74112, 38090, 217732, 11167, 12146, 129922, 1610, 35983,
    123210, 79937, 44094, 42877, 166013, 267855, 250192, 81192, 151411, 272495, 2235, 50075,
    241129, 350449, 239733, 385186, 149303, 41277, 233836, 43341, 430299, 86265, 129385, 224764,
    194789, 183353, 33347, 238186, 329849, 9182, 184962, 43493, 234728, 37451]
private theorem eq15 : m13 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, 1, 5) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [47, 43565, 127250, 52582, 111818, 260688, 383, 279563, 94304, 94416, 123058, 37650, 63597,
    161317, 34700, 260659, 70117, 37635, 45791, 179227, 111529, 177871, 268095, 79761, 111508,
    27081, 69850, 95100, 180330, 26754, 103098, 42957, 27425, 79693, 64169, 208791, 40467, 66919,
    269619, 35983, 123190, 95201, 267855, 189660, 272495, 268314, 142280, 130519, 211971, 5403,
    266822, 300711, 241412, 17719, 43341, 309261, 269857, 70776, 129922, 79937, 44094, 185747,
    149040, 180569, 284814, 81196, 2800, 109699, 268528, 29759, 40737, 267055, 105446, 194164,
    96838, 50793, 198618, 3158, 170372, 385186, 44334, 237169, 309048, 31620, 149311, 127893,
    74143, 113756, 113779, 213086, 285027, 268998, 19386, 410138, 432194, 399766, 194788, 340004,
    21507, 264223, 33347, 329849, 264762, 197428, 62826, 240647, 43493, 299878, 325449, 325471,
    388102, 234728, 406350, 329290, 269849]
private theorem eq16 : m13 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, 3, 5) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [160684, 38757, 93941, 166773, 26640, 43565, 97, 127251, 199197, 111818, 94416, 208480, 94257,
    383, 199410, 37593, 178913, 103071, 38879, 27081, 37635, 94304, 199439, 37648, 10131, 260659,
    272134, 109281, 71037, 27849, 37718, 94252, 136275, 268095, 79761, 34786, 69850, 104265,
    42957, 281599, 35983, 95670, 330904, 63220, 35177, 125548, 269619, 129531, 35835, 299326,
    12146, 279581, 147223, 42877, 267855, 126968, 81389, 211971, 268367, 74112, 44025, 35042,
    49900, 70776, 1610, 158044, 44094, 61724, 169224, 104400, 247837, 125178, 14709, 348774,
    46286, 271495, 284814, 237059, 350449, 73104, 44280, 3135, 255911, 111932, 159332, 102197,
    320188, 290038, 196251, 213086, 371617, 432194, 203000, 173015, 184962, 78011, 43493, 92901,
    350837, 78684, 355181]
private theorem eq17 : m13 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, 1, 7) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 24 30 m17 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [9938]
private theorem eq18 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (2, -1, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [111265, 20, 47, 45167, 34341, 48220, 157745, 124, 127370, 235253, 26754, 10114, 103098, 260683,
    63164, 270373, 94374, 100808, 38906, 139063, 42545, 260688, 42935, 26931, 94280, 37568,
    208112, 108276, 70015, 107094, 150275, 69797, 45791, 27215, 26708, 127357, 78995, 79059,
    267951, 136380, 373545, 109279, 578, 79201, 316917, 282335, 136242, 94584, 64635, 210740,
    147186, 139956, 161268, 10559, 53593, 94526, 123058, 235129, 211473, 64015, 125672, 312843,
    115895, 166965, 189134, 80298, 236086, 114910, 196423, 259369, 100953, 112284, 124619, 112518,
    101567, 49642, 80087, 150730, 29290, 1737, 158003, 300286, 101100, 70545, 66996, 151048,
    68475, 104540, 39381, 1478, 115764, 1823, 74278, 64169, 269619, 150744, 300562, 28674, 205701,
    66472, 268243, 34859, 11989, 108877, 210944, 61792, 1690, 129922, 35106, 268106, 139035,
    136457, 80908, 282380, 198344, 282400, 130339, 65286, 212155, 178066, 38220, 357351, 13587,
    2587, 114975, 104845, 14796, 272723, 252844, 271556, 28905, 177033, 101849, 272816, 208276,
    261279, 206565, 169662, 130204, 147395, 294103, 169956, 239644, 272883, 105362, 100984,
    260924, 150886, 255658, 81036, 236732, 169827, 170700, 268116, 206289, 180457, 158439, 312052,
    125726, 46329, 277935, 127529, 12892, 67124, 28862, 250275, 97515, 249715, 151476, 236182,
    376125, 201207, 360302, 108970, 261399, 137019, 181299, 322588, 14975, 125751, 200382, 102069,
    325280, 84598, 83374, 147728, 262049, 194164, 262357, 311592, 170048, 338241, 124764, 73587,
    82644, 16803, 152511, 16875, 16906, 15302, 273128, 281004, 55146, 255813, 273174, 41128,
    194220, 243958, 143441, 206041, 261669, 160997, 261692, 153338, 300686, 132206, 304529, 47010,
    190463, 304600, 271627, 261439, 38460, 259086, 223469, 47148, 55508, 181178, 72691, 16207,
    158359, 17624, 143689, 131415, 376100, 72733, 270847, 38568, 50407, 129960, 49934, 150909,
    243330, 103541, 2326, 36085, 123537, 123274, 112594, 209015, 103555, 1905, 282426, 80744,
    180586, 201592, 101737, 71552, 166018, 14777, 42901, 13690, 54279, 117423, 74305, 164009,
    46168, 73008, 211878, 170207, 143084, 39613, 123623, 72072, 266761, 81546, 180646, 343681,
    169986, 240583, 55716, 282661, 125844, 279904, 40847, 273099, 170064, 222996, 55023, 125291,
    241249, 280825, 55844, 268380, 167488, 147766, 131993, 137417, 130959, 73791, 72563, 197689,
    175966, 201311, 243946, 55185, 198376, 268421, 166380, 218053, 212577, 201342, 177951, 143474,
    31549, 206062, 17196, 18067, 55276, 198756, 50280, 335668, 241078, 211047, 236981, 281081,
    124776, 113517, 17580, 212135, 348135, 305022, 153059, 282707, 74143, 262296, 326509, 206212,
    166068, 112896, 180757, 330004, 84328, 136524, 68551, 116079, 13559, 291636, 248001, 282441,
    136714, 49803, 29833, 110083, 200395, 348525, 279377, 126158, 189839, 152442, 83583, 143986,
    15339, 151727, 201259, 201282, 239733, 212761, 212373, 36691, 149303, 113496, 16139, 36819,
    340069, 131447, 186071, 239944, 137857, 56548, 113767, 111958, 221571, 56582, 213070, 282895,
    5695, 327500, 274051, 431572, 118492, 145021, 145038, 56728, 432045, 105899, 372589, 256221,
    269697, 415922, 267253, 201785, 244621, 424814, 415070, 6007, 370741, 251110, 282963, 413761,
    69493, 331849, 283020, 182234, 365725, 320843, 56970, 201930, 63830, 427253, 251203, 341553,
    283071, 141220, 323105, 171720, 64262, 249655, 378980, 369682, 256363, 268972, 262976, 57059,
    283109, 202158, 391670, 383666, 253849, 6633, 331975, 311300, 245033, 271084, 133865, 196289,
    98856, 210827, 195592, 256580]
private theorem eq19c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [234248, 213981, 41557, 357389, 194691, 57767, 302759, 332264, 359803, 374308, 283238, 150022,
    283251, 283267, 429093, 75018, 364525, 258718, 315329, 88076, 344850, 162525, 274970, 404329,
    99023, 423880, 362907, 231056, 253220, 318196, 364550, 161098, 418384, 362938, 119369, 172465,
    191863, 258764, 154239, 106279, 430513, 263742, 75281, 88298, 313675, 275113, 186476, 269154,
    256802, 321313, 296561, 172587, 67859, 88566, 256852, 296654, 253366, 114381, 256896, 37093,
    283498, 355974, 387803, 381067, 183424, 283557, 58614, 51425, 252139, 252177, 283648, 395367,
    283669, 214893, 155023, 338926, 222142, 75793, 210252, 124270, 128099, 33347, 338974, 59201,
    75930, 22433, 283715, 283734, 363194, 283772, 162644, 89649, 348254, 281305, 238664, 235863,
    284309, 404718, 255395, 265430, 246626, 92297, 284341, 269423, 342768, 92445, 277157, 410613,
    219891, 129325, 25275, 353492, 287885, 284374, 165607, 37312, 156964, 371826, 269482, 142606,
    284390, 265608, 78406, 366677, 243424, 284413, 61030, 400109, 375794, 232984, 111162, 162893,
    269493, 122423, 122446, 265692, 370461, 403970, 138459, 33991, 386008, 284432, 284458, 146776,
    370510, 269510, 165726, 359239, 396359, 234996, 53365, 284505, 217422, 220060, 396670, 239469,
    100527, 284527, 122941, 409942, 175631, 302957, 371886, 61534, 78721, 93857, 407588]
private theorem eq19c450 : m19c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat := [9938]
private theorem eq20 : m19 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [9938]
private theorem eq21 : m19 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, 1, -3) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [9938]
private theorem eq22 : m19 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, 3, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 24 30 m22 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [9938]
private theorem eq23 : m19 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, 1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24c0 : List Nat :=
  [108717, 26593, 52540, 26659, 26640, 34414, 127251, 38847, 10111, 94416, 127370, 94304, 108344,
    269857, 233539, 157796, 94024, 180184, 94046, 34786, 197, 26855, 94387, 193318, 272006, 37568,
    551, 34608, 268016, 94089, 108276, 142051, 129703, 387, 272395, 198448, 45363, 205499, 43742,
    217510, 27391, 42957, 94949, 193450, 27798, 302468, 169475, 104265, 95100, 260758, 45953,
    277865, 272254, 115625, 236296, 37685, 28044, 94541, 281599, 94507, 10769, 100891, 716, 10811,
    208130, 68363, 103162, 27710, 195229, 282335, 346684, 128613, 136275, 222518, 11290, 104373,
    107126, 45927, 49900, 44058, 63292, 96142, 44094, 112212, 317528, 280974, 54003, 11742,
    288022, 11791, 287974, 208522, 129825, 221041, 39256, 53774, 79747, 11957, 52889, 260979,
    286029, 70348, 210908, 53716, 27849, 45248, 104400, 150594, 268048, 150551, 299138, 48487,
    107077, 46058, 104237, 375415, 221069, 11394, 288009, 37838, 27765, 151037, 268138, 43803,
    258389, 268095, 166013, 160706, 100901, 150758, 101110, 2272, 95430, 2288, 269919, 161369,
    12314, 44025, 35835, 12146, 321880, 158117, 95541, 34863, 163817, 11412, 104107, 150930,
    35847, 64871, 260870, 163887, 39518, 158942, 11130, 107976, 11052, 28406, 1461, 268106,
    150624, 70583, 80461, 80085, 68527, 383515, 247751, 14157, 301831, 80908, 103541, 2326,
    149131, 266883, 198651, 116123, 147299, 12738, 178248, 180457, 409986, 151404, 206369, 405394,
    286951, 346251, 3939, 169639, 164042, 96402, 222834, 14891, 62285, 50111, 28987, 28992,
    167108, 241129, 129330, 140153, 29833, 243673, 101896, 330788, 110083, 11027, 38141, 36050,
    282376, 81636, 124552, 200047, 104632, 28752, 302507, 62128, 136556, 272567, 303905, 272716,
    304183, 247109, 45448, 229386, 229404, 104811, 261146, 30861, 243973, 151411, 14777, 81242,
    116220, 104658, 189195, 28890, 193570, 268260, 211097, 343368, 167061, 13938, 209126, 38024,
    177358, 2115, 44841, 200221, 235725, 288176, 50528, 14928, 136490, 13256, 136738, 360302,
    201219, 261395, 125242, 228105, 242943, 335595, 12566, 258509, 130248, 272883, 125844, 170048,
    40256, 44280, 282680, 136847, 223389, 188477, 190129, 343419, 68746, 178312, 65617, 288121,
    200581, 261761, 288128, 30348, 291624, 218475, 288259, 206155, 61990, 212119, 16083, 187548,
    209407, 117290, 220458, 180392, 195388, 103555, 97410, 3894, 38220, 259736, 344238, 2587,
    50428, 14796, 115978, 166809, 50041, 360413, 248893, 266966, 95788, 160839, 52992, 177394,
    112462, 82254, 16423, 272639, 95889, 101849, 272820, 267054, 50594, 270101, 223660, 130562,
    131590, 343334, 40201, 168942, 137102, 278069, 178269, 50683, 261978, 163191, 268669, 407617,
    282661, 319377, 304477, 181397, 268367, 66550, 179507, 392787, 169278, 56367, 73652, 73698,
    218304, 268446, 38414, 209292, 142416, 144178, 320082, 108091, 144194, 83890, 55383, 179413,
    271593, 303211, 102292, 236948, 317629, 123841, 262220, 46652, 31868, 170564, 163276, 18169,
    143699, 362196, 103487, 74080, 50362, 74112, 84276, 112351, 97446, 166018, 199849, 128788,
    226800, 54442, 372231, 310882, 108993, 84423, 83061, 273332, 73250, 84466, 147668, 159211,
    29928, 72346, 29938, 170263, 15101, 163440, 153180, 16536, 102029, 143247, 167167, 339676,
    124730, 127608, 131830, 197644, 143947, 46448, 194164, 362078, 130777, 149200, 112793, 279638,
    212019, 223030, 181440, 17996, 40995, 149222, 262093, 250365, 288310, 273142, 239900, 201259,
    180706, 197657, 200439, 65584, 229569, 118108, 243181, 273192, 126293, 73891, 186938, 170986,
    46514, 105088]
private theorem eq24c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1, 1)
  c24c0 = m24c0 := by decide +kernel
private noncomputable def c24c450 : List Nat :=
  [206041, 4771, 288361, 229605, 294875, 273229, 47010, 132280, 152748, 85105, 56079, 55315,
    132409, 171056, 253997, 199937, 41253, 211030, 320728, 206819, 212095, 211047, 218148, 72691,
    96095, 105839, 85486, 140561, 105244, 335691, 262412, 270833, 181225, 228118, 340108, 49848,
    267210, 348748, 111855, 95940, 116853, 15080, 127856, 241070, 143289, 240579, 153210, 147726,
    74454, 97904, 278172, 117740, 346753, 158751, 273442, 107154, 130903, 151727, 65532, 161610,
    237139, 281004, 16998, 73833, 288332, 273172, 190192, 201325, 105080, 85745, 143458, 109024,
    15616, 126326, 290232, 180034, 152933, 85314, 380301, 116591, 82768, 220444, 56255, 147587,
    228135, 149411, 262419, 418647, 244397, 367421, 31998, 368333, 329665, 144647, 41359, 262460,
    353877, 288393, 415316, 45624, 348832, 348861, 132934, 270236, 230138, 262550, 288442, 426033,
    327470, 302699, 44369, 426585, 389160, 288457, 197806, 288476, 56562, 301671, 329952, 288495,
    118394, 239958, 285533, 362520, 118425, 133108, 300814, 253793, 191016, 288538, 331357,
    148043, 268891, 223846, 274146, 288634, 6311, 191077, 108517, 242508, 196260, 395079, 237604,
    141232, 404202, 262976, 288659, 267343, 133527, 369716, 86990, 423156, 357506, 87036, 107609,
    133592, 191183, 418728, 191218, 270661, 267349, 269068, 19710, 195568, 429668, 32260, 422139,
    320498, 271753, 244900, 358001, 401119, 393839, 389877, 133675, 259813, 288777, 319720,
    399704, 288799, 182580, 237776, 202340, 32302, 299629, 110577, 288844, 224099, 401130, 355684,
    98812, 331106, 20046, 288853, 421646, 327697, 32360, 209983, 126550, 118742, 427675, 98816,
    133864, 230760, 196303, 392906, 251443, 419993, 237825, 427999, 32452, 267396, 350298, 66663,
    432244, 115272, 395743, 191402, 379040, 191431, 311773, 323381, 207272, 336078, 221769,
    428199, 283266, 271138, 419758, 338289, 229156, 278273, 325950, 327798, 405328, 355744,
    269086, 421678, 263603, 420254, 43398, 419664, 198996, 303405, 274952, 380484, 288934, 432265,
    432237, 306146, 188791, 432287, 418767, 258714, 315337, 88091, 374860, 288950, 99023, 88138,
    288960, 343965, 128094, 288981, 224693, 289001, 418795, 176279, 119371, 289018, 312493,
    154253, 224764, 183353, 37093, 88689, 426973, 339914, 21502, 154436, 416523, 154467, 334715,
    231453, 269209, 270313, 338749, 289119, 423622, 21763, 289132, 159874, 270700, 289155, 289171,
    88991, 187273, 89028, 395327, 289193, 231674, 289231, 119840, 281759, 210192, 282156, 41814,
    380689, 250000, 403336, 99185, 390957, 183658, 398962, 165182, 173106, 411026, 316443, 183761,
    264195, 177717, 192382, 120114, 432300, 306730, 173232, 275760, 249997, 33319, 33347, 391808,
    430193, 411053, 33396, 287717, 421165, 285132, 8332, 8540, 285850, 166900, 283935, 120715,
    176460, 276021, 392346, 329849, 23105, 289292, 376759, 90332, 99505, 369972, 76654, 99550,
    114560, 264402, 184207, 363336, 23226, 90514, 302238, 421379, 428282, 343239, 289324, 168079,
    192640, 386879, 430335, 128353, 370009, 414436, 285187, 404543, 417575, 289359, 289360,
    240156, 284067, 380852, 289407, 286444, 76867, 207536, 203582, 431369, 289507, 37243, 381422,
    99636, 289520, 90620, 345508, 114600, 289539, 23652, 90736, 289555, 282277, 431196, 414894,
    385394, 184466, 192978, 379650, 278614, 339285, 349558, 365393, 264668, 108670, 425583,
    311947, 281872, 33572, 9466, 260442, 222167, 160083, 197390, 184595, 346157, 232235, 204031,
    121267, 184712, 370249, 33664, 399227, 307538, 421426, 337332, 342507, 287941, 403612, 340604,
    340619, 9530, 60523, 350982, 44524, 372364, 220317, 265046, 340321, 69302, 366461, 235212,
    232516]
private theorem eq24c450 : m24c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1,
  1) c24c450 = m24c450 := by decide +kernel
private noncomputable def c24c900 : List Nat :=
  [365053, 329105, 77399, 184962, 366485, 77443, 252208, 432305, 391982, 24697, 289718, 401720,
    225790, 91859, 134358, 314462, 51925, 160210, 228839, 241981, 397324, 265353, 429000, 78011,
    421482, 300163, 278799, 358921, 174935, 43493, 431970, 410603, 286590, 429608, 371471, 403099,
    432327, 405230, 92335, 289769, 397357, 249475, 269423, 225984, 257908, 265516, 246705, 134776,
    308138, 289791, 249702, 360267, 271243, 400037, 388861, 371819, 248528, 33869, 401762, 324722,
    284390, 382497, 138325, 279748, 78382, 265641, 333403, 135108, 412462, 399467, 269795, 277282,
    426509, 204686, 61073, 379713, 234795, 138425, 277385, 308407, 321639, 424737, 284458, 265811,
    92953, 363655, 279808, 188090, 356576, 414900, 48040, 108224, 289878, 387992, 52321, 350158,
    165748, 146827, 410887, 253513, 370541, 330722, 122464, 93273, 330858, 426902, 233284, 389381,
    350761, 277529, 122601, 204859, 62978, 204891, 52462, 370612, 351506, 26131, 210605, 383358,
    404014, 430073, 247052, 185557, 350827, 208631, 136093, 400773, 37481, 285977, 410798, 353779,
    205308, 78721]
private theorem eq24c900 : m24c450 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1,
  1) c24c900 = m24 := by decide +kernel
private theorem eq24 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1, 1)
  ((c24c0 ++ c24c450) ++ c24c900) = m24 := (fastChain (fastChain eq24c0 eq24c450) eq24c900)
private noncomputable def c25c0 : List Nat :=
  [67, 34366, 9981, 93953, 48458, 34501, 166773, 97, 34393, 157771, 10013, 52563, 100706, 42616,
    314900, 52696, 103071, 199368, 340525, 37648, 35177, 66348, 48152, 61563, 94252, 66910, 63166,
    107003, 266461, 260732, 161387, 63977, 10263, 178913, 147105, 34418, 10333, 94257, 69983,
    127357, 128541, 69936, 68277, 69998, 139063, 94832, 38944, 260745, 139342, 10409, 53425,
    10465, 104062, 27261, 241177, 103104, 70277, 103249, 303108, 136414, 94917, 292412, 260145,
    103370, 247074, 70052, 1610, 69378, 300295, 11234, 259227, 39108, 280770, 39023, 147223,
    11357, 11923, 27757, 48270, 38885, 79373, 37736, 10627, 95356, 44654, 270565, 107891, 330904,
    104473, 220124, 157968, 290000, 39482, 115390, 27315, 199480, 205605, 80571, 97329, 80423,
    39044, 64743, 12098, 63220, 136420, 129531, 3699, 279581, 35132, 44065, 125787, 63315, 42877,
    40550, 64031, 94737, 928, 136352, 229292, 293869, 272330, 142820, 101209, 63711, 160812,
    95670, 12045, 267641, 35308, 180296, 205631, 46081, 52625, 10559, 272091, 147240, 35860,
    96115, 62110, 198630, 151055, 243572, 150543, 116442, 302487, 104736, 150801, 104540, 11167,
    150878, 158104, 151001, 199768, 79952, 95522, 227854, 37973, 167021, 163780, 116747, 303185,
    73104, 12200, 80538, 95477, 158223, 115868, 1148, 101100, 115940, 1823, 169224, 44781, 200774,
    2408, 196572, 267855, 38180, 195677, 38008, 96441, 113057, 208906, 71887, 261232, 40105,
    128663, 169213, 299217, 14217, 291576, 261278, 13364, 368840, 176146, 152478, 282576, 212415,
    290099, 177446, 131262, 290833, 212442, 354969, 53791, 95377, 158955, 1854, 322470, 44117,
    200807, 97347, 254893, 407889, 209002, 116104, 170121, 236732, 269660, 180470, 81810, 348634,
    151437, 200979, 364385, 111412, 320631, 113048, 14075, 269673, 65328, 54931, 170723, 266761,
    261295, 299497, 80865, 73229, 31129, 14344, 292486, 137123, 97748, 17899, 211971, 40847,
    56320, 5380, 15215, 299537, 255911, 130799, 40951, 65513, 40353, 261671, 98088, 41153, 221413,
    270588, 244275, 181121, 361661, 290038, 240774, 132505, 170556, 98305, 252928, 261887, 110360,
    131447, 150796, 95108, 49906, 115764, 280384, 39622, 49585, 163775, 96165, 116056, 85611,
    206291, 200093, 266945, 81166, 292300, 28796, 266730, 13635, 206365, 250228, 253905, 116244,
    68607, 44149, 237059, 247100, 50075, 108928, 399618, 256061, 350449, 169956, 400919, 290188,
    31118, 273359, 143228, 181662, 101998, 124713, 261605, 222906, 130728, 4120, 304765, 56306,
    248283, 309015, 348680, 131843, 40876, 299294, 229084, 111932, 181423, 170838, 73520, 153279,
    418595, 113236, 111584, 30055, 290201, 3221, 54646, 249532, 140848, 49184, 151883, 152584,
    65635, 241393, 3473, 152001, 370733, 17240, 164702, 198758, 61969, 137525, 85294, 171247,
    337406, 98324, 16023, 117208, 226963, 97107, 30395, 54713, 132703, 229103, 256020, 16249,
    5172, 30651, 159585, 223516, 322825, 262287, 194356, 290267, 41369, 348884, 113700, 18433,
    389458, 18482, 367455, 190919, 392935, 129385, 262640, 352213, 191047, 149597, 230532, 19361,
    263018, 350406, 195565, 290447, 182460, 19842, 371617, 394531, 394552, 303332, 429851, 255440,
    410139, 124124, 224177, 352421, 148844, 350559, 210068, 283294, 43391, 159634, 290460, 219149,
    332341, 357309, 361684, 372774, 159797, 192031, 281408, 183561, 172801, 404439, 207484,
    186959, 89389, 387178, 103961, 238186, 292245, 397170, 203542, 318606, 199107, 343628, 412604,
    269292, 353302, 276427, 23756, 382306, 246269, 337263, 345623, 371768, 187968, 422224, 319868]
private theorem eq25c0 : m24 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, -1, 3) (0, 1, 1)
  c25c0 = m25c0 := by decide +kernel
private noncomputable def c25c450 : List Nat :=
  [227541, 339558, 358887, 314338, 281425, 184894, 399323, 24546, 219647, 43478, 234675, 238648,
    247595, 138256, 411720, 386174, 410638, 391345, 359070, 298371, 265832, 34077, 325545, 359730,
    350780, 205030, 157466, 429230, 45147, 350837, 386702, 355181]
private theorem eq25c450 : m25c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, -1, 3) (0, 1,
  1) c25c450 = m25 := by decide +kernel
private theorem eq25 : m24 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, -1, 3) (0, 1, 1)
  (c25c0 ++ c25c450) = m25 := (fastChain eq25c0 eq25c450)
private noncomputable def c26 : List Nat :=
  [69612, 93897, 103005, 66865, 195201, 160684, 43565, 38757, 94184, 375, 94236, 302, 199410,
    34945, 199439, 38879, 107232, 150317, 109281, 168449, 10607, 79341, 574, 107111, 71037, 52642,
    186664, 61815, 28561, 228049, 98250, 34763, 35887, 128728, 112324, 290857, 37777, 104153,
    269980, 126968, 272552, 35499, 109515, 272202, 3601, 34747, 53419, 44619, 193416, 35042,
    299326, 125699, 150843, 158044, 1021, 64716, 189605, 330338, 348774, 148762, 112651, 200926,
    200112, 159050, 61898, 290867, 236609, 322502, 335533, 49795, 143186, 290895, 270171, 140716,
    96828, 254704, 267136, 290245, 132592, 139192, 144525, 172285, 219210, 203000, 399122, 60233,
    378551, 165592, 292006, 366529, 160187, 42179, 280241, 402391, 356641, 226163, 266131, 432348,
    266214]
private theorem eq26 : m25 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -1, 7) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [93896, 66865, 38765, 39079, 78898, 94168, 27013, 129676, 375, 26735, 94067, 199410, 287, 39069,
    26812, 95308, 49359, 44619, 66383, 291502, 226454, 27606, 115790, 299061, 108771, 10077,
    271468, 375979, 147152, 103307, 61921, 69689, 112080, 79157, 129158, 70700, 123533, 39563,
    210755, 44700, 210722, 51051, 85241, 193416, 136242, 43745, 109420, 45996, 130279, 330338,
    272552, 290800, 190005, 268542, 235482, 194117, 304413, 384840, 131155, 294903, 126309,
    117153, 139192, 35030, 293912, 290976, 128728, 28242, 210944, 193876, 112324, 12050, 12258,
    142784, 148721, 200850, 300311, 71113, 229418, 112651, 71554, 13620, 151262, 253642, 266981,
    166281, 268314, 168447, 273317, 290902, 290918, 55716, 258466, 170043, 270175, 116508, 50888,
    244048, 96942, 29058, 194284, 152716, 181510, 365476, 152862, 290241, 376100, 126401, 315067,
    313169, 181961, 285027, 397730, 19270, 182375, 182476, 87189, 331365, 292655, 150013, 32341,
    327719, 234248, 291061, 74785, 119060, 291125, 368755, 203000, 361811, 397219, 291162, 225573,
    292006, 78049, 52295, 157296, 319102, 42439, 277612, 330264, 266186, 355206, 391181]
private theorem eq27 : m25 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -3, 5) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [93896, 103005, 195201, 94184, 94168, 94236, 78898, 302, 94066, 78938, 26931, 70700, 226454,
    10607, 574, 150317, 43885, 370648, 34747, 79157, 266388, 10757, 375979, 228049, 108771,
    103307, 61921, 123058, 186664, 123190, 112324, 28561, 37777, 377561, 44619, 136242, 128728,
    112544, 208778, 45996, 80924, 269980, 272552, 266931, 200926, 109515, 268314, 384840, 294903,
    126309, 344190, 261465, 3601, 193416, 34819, 125548, 48601, 125699, 12050, 205895, 330338,
    148762, 81121, 200120, 271556, 201092, 198577, 30959, 236609, 14163, 322502, 360510, 143190,
    304413, 317681, 186025, 320188, 160999, 29058, 43280, 117153, 290241, 15984, 123821, 132592,
    113503, 376100, 126401, 67339, 237284, 271032, 285027, 57029, 397730, 19270, 413133, 251303,
    182476, 331365, 327719, 102524, 358130, 176226, 119060, 162570, 368755, 59072, 399122, 102823,
    361811, 259494, 423393, 232645, 292006, 366529, 42179, 48762, 317491, 359099, 432363, 135290,
    427966, 176769, 277612, 266214]
private theorem eq28 : m25 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -1, 5) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 24 30 m28 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [69612, 93897, 66865, 160684, 43565, 38765, 94168, 94184, 27013, 129676, 302, 375, 199410,
    38879, 26812, 45346, 10607, 109281, 226454, 95308, 115790, 12251, 10077, 34747, 79157, 299061,
    147152, 66383, 574, 129158, 375979, 61815, 112324, 37777, 104153, 98250, 136242, 70683,
    161416, 71037, 39563, 303120, 210755, 330338, 272552, 109515, 350474, 272202, 200312, 81534,
    294525, 341094, 304413, 384840, 300500, 117153, 102342, 53419, 193418, 35042, 290976, 128728,
    158044, 28581, 289977, 3750, 189605, 290800, 348774, 200850, 148762, 300311, 151262, 193664,
    82888, 248214, 61898, 290867, 166281, 158186, 142275, 194117, 142344, 55716, 258466, 170043,
    270175, 140716, 244048, 85241, 132592, 67592, 113503, 139192, 17735, 376100, 126401, 152092,
    391441, 273958, 182476, 87189, 331365, 292655, 32341, 119060, 409915, 368755, 203000, 291436,
    58882, 160187, 402391, 42439, 412717, 175534, 432348, 266186, 391181]
private theorem eq29 : m25 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -3, 7) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30c0 : List Nat :=
  [48103, 38765, 166773, 49508, 69841, 39079, 43564, 42616, 43585, 37636, 69689, 136215, 279,
    63964, 178913, 94066, 100731, 37648, 46044, 26964, 79132, 27261, 63977, 78912, 208642, 195235,
    26812, 48231, 139343, 447, 48152, 64489, 64470, 94168, 34418, 53425, 69797, 34475, 27074,
    79157, 79143, 69936, 128564, 10245, 69928, 208656, 63146, 199410, 139303, 79281, 241177,
    161323, 330325, 103249, 94925, 68277, 94832, 27606, 27883, 46081, 338043, 226454, 271468,
    44001, 103370, 127384, 235406, 199467, 375979, 34994, 299061, 136242, 109420, 142784, 303684,
    160767, 38944, 115790, 357210, 199543, 303725, 186579, 70052, 129791, 104453, 369014, 139956,
    163068, 126952, 205631, 80571, 147223, 123533, 160812, 289977, 210755, 147152, 177864, 39069,
    282357, 49527, 229292, 129713, 272091, 28225, 169224, 42877, 39563, 64073, 3698, 35943,
    150946, 128728, 43745, 136608, 38127, 103307, 210722, 42521, 64668, 158003, 44738, 193876,
    28433, 1051, 291541, 80482, 53980, 268234, 150796, 80637, 129973, 63271, 101584, 158104,
    210944, 11704, 63711, 272422, 63315, 95522, 187054, 200807, 254893, 236182, 46417, 70700,
    45224, 35030, 158223, 12251, 95503, 279581, 1120, 1610, 28242, 79937, 112544, 79619, 272336,
    281641, 104622, 158416, 49585, 101253, 29339, 288158, 1905, 96524, 261278, 303185, 130075,
    55703, 151583, 304091, 117456, 56334, 176146, 30280, 211152, 62044, 95356, 140318, 70826,
    70498, 310433, 101087, 95374, 140109, 80419, 280384, 11513, 260861, 12258, 1854, 272527,
    220407, 96165, 337176, 255542, 177377, 148721, 293205, 288088, 170121, 54202, 190005, 117954,
    29472, 2543, 35583, 241231, 211852, 35350, 115012, 161896, 17774, 72997, 268528, 109727,
    82291, 236609, 235482, 376125, 14946, 136753, 65352, 40139, 270924, 14344, 368840, 341094,
    55724, 48550, 56306, 384840, 50759, 16675, 249772, 97863, 273099, 116939, 4162, 4235, 166039,
    166303, 240763, 130939, 200470, 159421, 84931, 369560, 338175, 248647, 144163, 151967, 294903,
    365476, 282248, 143585, 294641, 17345, 55400, 117208, 252928, 54713, 236981, 194318, 126387,
    159536, 158359, 338191, 388277, 340069, 85551, 153046, 178401, 108110, 74200, 12200, 293912,
    101062, 35106, 208766, 148976, 229316, 242393, 378829, 112930, 269989, 54815, 195295, 300311,
    285498, 320602, 46303, 180586, 80758, 211539, 198512, 322708, 82140, 235703, 52837, 279305,
    82350, 151513, 169767, 65328, 136510, 123682, 221199, 104956, 116477, 287902, 73229, 17849,
    193702, 131674, 190023, 261942, 179478, 304413, 107396, 181371, 137174, 304765, 107459, 73395,
    170043, 153228, 248277, 270171, 131896, 40252, 84650, 112482, 162222, 72481, 50854, 244048,
    40951, 140767, 113188, 16858, 72520, 194197, 310251, 236868, 159353, 65513, 43228, 239882,
    152522, 147482, 273161, 54646, 117818, 144075, 132062, 291605, 4580, 41151, 151809, 36604,
    209257, 15581, 201728, 96942, 322217, 229728, 211128, 51051, 194284, 268698, 132161, 167537,
    291706, 132266, 152716, 143547, 403208, 132293, 348695, 189931, 201378, 117153, 233804, 15918,
    206781, 255985, 226521, 55446, 97107, 206795, 30395, 229103, 143668, 141038, 17733, 376100,
    126401, 350483, 315067, 74165, 113569, 330004, 421508, 290284, 423076, 273786, 348802, 144693,
    397895, 348884, 410930, 213004, 367455, 118348, 274002, 129385, 237284, 274037, 258542,
    431934, 251013, 270243, 285027, 397730, 19270, 213476, 274367, 269018, 6499, 182375, 195565,
    394507, 182476, 182481, 274502, 331365, 292655, 124026, 394531, 394552, 251329, 393864,
    150197, 235025, 32341]
private theorem eq30c0 : m24 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, -3, 1) (0, 1, 1)
  c30c0 = m30c0 := by decide +kernel
private noncomputable def c30c450 : List Nat :=
  [255440, 133882, 410139, 146134, 313479, 274692, 214069, 22978, 168868, 389665, 238341, 53239,
    173874, 363917, 211313, 353110, 285864, 400857, 238452, 215596, 342272, 192910, 431445,
    411594, 415192, 215710, 278598, 297369, 379827, 373167, 405182, 276483, 290543, 345623,
    290553, 399202, 121256, 227486, 33704, 393357, 156361, 227543, 336759, 60540, 339581, 225573,
    281425, 91503, 77177, 310409, 68141, 372097, 9851, 24546, 259553, 9883, 48744, 43478, 292006,
    185109, 399344, 47879, 329181, 342615, 329898, 25009, 78049, 404697, 219820, 78265, 226072,
    122191, 324665, 291183, 324683, 269482, 391345, 265656, 391110, 135150, 381569, 249425,
    252598, 386993, 234778, 52295, 431514, 374124, 308439, 157296, 146802, 373357, 34103, 387029,
    138560, 292170, 334445, 370606, 210585, 277612, 205030, 389726, 136038, 390484, 266186,
    355206, 391181, 284560, 147100]
private theorem eq30c450 : m30c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, -3, 1) (0, 1,
  1) c30c450 = m30 := by decide +kernel
private theorem eq30 : m24 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, -3, 1) (0, 1, 1)
  (c30c0 ++ c30c450) = m30 := (fastChain eq30c0 eq30c450)
private noncomputable def c31 : List Nat := [9938]
private theorem eq31 : m30 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -5, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [9938]
private theorem eq32 : m30 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -7, 1) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat := [9938]
private theorem eq33 : m30 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -5, 1) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 24 30 m33 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [12, 48131, 63135, 157734, 69675, 45156, 157771, 242103, 35177, 284598, 340525, 103071, 66910,
    125121, 95308, 10077, 103112, 107840, 292412, 79373, 280291, 107003, 53419, 64151, 27228,
    115402, 199368, 66383, 66348, 64681, 161407, 270565, 11923, 128541, 260745, 178763, 64692,
    286011, 64031, 157968, 269964, 189677, 50056, 127557, 45346, 94257, 26735, 49442, 272330,
    104736, 129531, 1360, 49580, 242850, 161416, 28666, 70875, 115764, 151055, 199646, 272178,
    130133, 104649, 210973, 148765, 195677, 348761, 326509, 94448, 290976, 11167, 38111, 45286,
    49906, 136414, 79952, 158141, 266645, 12050, 922, 189605, 235152, 292459, 40669, 338086,
    166281, 5350, 294517, 96687, 137123, 278083, 126123, 222906, 83356, 258467, 152479, 250522,
    40353, 370685, 167574, 331410, 30368, 228400, 141020, 248064, 329690, 404058, 195489, 141139,
    392935, 344304, 182257, 348914, 432069, 350414, 344502, 330238, 422683, 413580, 284087,
    324406]
private theorem eq34 : m30 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -7, 3) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35c0 : List Nat :=
  [93896, 9981, 34367, 34501, 157771, 39079, 139342, 49508, 260710, 260675, 78898, 48152, 94066,
    94168, 260732, 266451, 161387, 107003, 26812, 10333, 34418, 10263, 34475, 79157, 43585, 63977,
    78938, 68277, 69936, 66910, 208656, 45791, 94832, 69689, 44619, 147105, 104062, 103249, 94917,
    193416, 226454, 292412, 37793, 10740, 52642, 79373, 375979, 123190, 108771, 27606, 94526,
    243572, 222573, 104473, 11923, 39482, 271468, 136242, 10627, 28225, 11836, 109420, 64031,
    11357, 12098, 70277, 11234, 70117, 37702, 353855, 267640, 111331, 44700, 35308, 11907, 300295,
    330156, 70180, 136414, 63315, 147152, 39069, 210722, 303684, 266388, 186664, 34823, 272330,
    44079, 260999, 115637, 229292, 287345, 291502, 268234, 103307, 180296, 241177, 97329, 101584,
    1148, 158104, 193876, 52625, 64073, 10559, 272091, 70700, 101209, 63711, 151001, 64743,
    142820, 95356, 1610, 43745, 136608, 187054, 107308, 292419, 158003, 279581, 79937, 79619,
    1823, 61792, 104622, 163761, 105315, 229316, 148721, 288158, 1905, 40645, 116747, 170723,
    230011, 195444, 70498, 123210, 28242, 35106, 101092, 210944, 27533, 272336, 407613, 30738,
    97347, 254893, 211591, 2408, 267855, 407889, 255861, 101137, 195677, 158439, 266931, 81146,
    68607, 243743, 101389, 161904, 268314, 40067, 261232, 14163, 116761, 291576, 206565, 254982,
    130499, 40139, 136508, 116442, 14286, 137044, 16509, 97748, 56320, 176146, 131144, 365476,
    321451, 261731, 212415, 244139, 98324, 126401, 206839, 354969, 293912, 95377, 95522, 260861,
    1854, 177377, 116104, 236732, 190005, 325010, 206291, 81166, 151437, 200120, 226754, 277935,
    253905, 67111, 294292, 35556, 196461, 199877, 12455, 268528, 71887, 14075, 82291, 128663,
    65328, 13271, 266761, 97629, 151604, 147643, 73229, 131674, 117556, 292486, 273043, 48550,
    56306, 384840, 40847, 4162, 4235, 62343, 335422, 151969, 181510, 30280, 294903, 181121,
    153383, 299575, 126309, 344190, 55367, 177446, 132505, 206781, 223447, 98305, 344205, 97107,
    199960, 222700, 31887, 51231, 244189, 131447, 376100, 383038, 51263, 279427, 159584, 322825,
    315067, 334610, 74165, 104540, 158223, 53791, 95108, 158153, 242393, 269989, 143033, 29472,
    300311, 180586, 292300, 200979, 81215, 272723, 127529, 250228, 2678, 113048, 271556, 247100,
    109699, 2832, 96441, 113057, 266981, 375666, 17774, 279322, 72997, 201131, 236609, 71997,
    256061, 130519, 242424, 116810, 272902, 168447, 273317, 229126, 287902, 229679, 96713, 178138,
    177080, 179478, 170295, 292515, 290902, 151707, 304765, 116489, 83374, 248277, 309015, 131843,
    116914, 40876, 273392, 96869, 50791, 84680, 179491, 162222, 72481, 50862, 105519, 73564,
    255926, 98042, 167482, 55844, 82644, 186025, 218346, 17103, 250522, 164311, 272959, 261671,
    29058, 44320, 403208, 3473, 273530, 198756, 187131, 144303, 261781, 152862, 117153, 290241,
    177460, 190291, 170556, 15969, 17453, 153508, 147868, 16023, 252928, 206795, 132703, 16119,
    51172, 41277, 98347, 248064, 84187, 16249, 295080, 17718, 206179, 153046, 67339, 5172, 350483,
    168953, 108110, 164807, 113569, 330004, 432155, 149430, 290936, 352070, 364173, 268723,
    144693, 18400, 414058, 86126, 181961, 113700, 292550, 400958, 396766, 190919, 392935, 56582,
    274002, 129385, 182043, 237284, 213114, 262640, 258542, 105850, 171585, 410049, 196816,
    362556, 385372, 237398, 335822, 362579, 320791, 285027, 397730, 378980, 348914, 269018,
    263018, 350406, 195565, 57208, 251303, 182460, 182476, 295872, 309613, 19842, 331365, 331383,
    292655, 394531, 334493, 373976]
private theorem eq35c0 : m24 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, -1, 1) (0, 1, 1)
  c35c0 = m35c0 := by decide +kernel
private noncomputable def c35c450 : List Nat :=
  [359931, 19958, 296007, 274623, 335101, 327719, 410139, 237814, 146082, 263385, 146116, 399738,
    234248, 333924, 219078, 329765, 422300, 230855, 74627, 263555, 176226, 420257, 119060, 361684,
    292668, 296315, 248409, 20952, 263912, 192031, 291862, 328055, 183561, 345249, 275401, 179277,
    428237, 89089, 368755, 382800, 106370, 186945, 183714, 59072, 75668, 89389, 183839, 385699,
    421195, 23185, 269241, 326823, 276380, 361811, 9269, 264700, 187387, 399202, 406254, 33704,
    60358, 371906, 121383, 121417, 422224, 227543, 225573, 184894, 91503, 184898, 403633, 314370,
    204304, 178742, 24546, 259553, 60720, 378606, 410566, 269359, 232645, 293401, 292006, 146366,
    403714, 375761, 78049, 238702, 146435, 259002, 48762, 350038, 410613, 228912, 78309, 33983,
    175236, 371075, 25767, 34077, 157296, 37380, 66207, 427966, 350167, 325545, 277612, 239310,
    226198, 205030, 157466, 325706, 122941, 175653]
private theorem eq35c450 : m35c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, -1, 1) (0, 1,
  1) c35c450 = m35 := by decide +kernel
private theorem eq35 : m24 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, -1, 1) (0, 1, 1)
  (c35c0 ++ c35c450) = m35 := (fastChain eq35c0 eq35c450)
private noncomputable def c36 : List Nat :=
  [20, 93953, 166773, 34393, 97, 48458, 67, 94236, 10013, 52696, 69633, 94184, 42616, 10114,
    340525, 35177, 260688, 94257, 199368, 94252, 63164, 260745, 127357, 100710, 314900, 103071,
    107884, 279563, 37959, 53425, 10465, 370648, 205605, 37736, 43885, 280770, 300286, 270565,
    290000, 48270, 27261, 123058, 35860, 49642, 37973, 94737, 10649, 147240, 80538, 129922,
    115868, 147223, 35132, 28561, 198630, 330904, 61921, 40467, 3699, 11167, 115764, 70545,
    115940, 169224, 40550, 12045, 44781, 163780, 158955, 39044, 95201, 220124, 196572, 81810,
    169956, 3302, 239733, 201342, 401970, 266822, 300711, 290847, 212442, 261465, 124768, 68475,
    268243, 80571, 48601, 96115, 112544, 167021, 49585, 200807, 116056, 330338, 180532, 170121,
    148762, 71128, 180470, 266945, 364385, 44149, 198577, 30959, 194097, 40105, 201207, 49803,
    303185, 350449, 13364, 12590, 84734, 152478, 160999, 38063, 152001, 244275, 14596, 43280,
    61969, 55310, 322642, 290099, 123821, 56147, 171247, 337406, 117208, 30395, 261491, 30651,
    223516, 262287, 194356, 208324, 367455, 237261, 19270, 413133, 230559, 393843, 371617, 171915,
    352421, 172801, 387178, 76021, 369986, 397200, 276427, 345623, 290553, 371768, 279467, 187968,
    339558, 216210, 386174, 25208, 359099, 386993, 301507, 277504, 146875, 334445, 266214]
private theorem eq36 : m35 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -1, 3) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [9938]
private theorem eq37 : m35 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -3, 1) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [9938]
private theorem eq38 : m35 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -1, 1) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 24 30 m38 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [38765, 166773, 34393, 66865, 97, 48458, 10013, 42616, 52696, 287, 178913, 63964, 199368,
    128541, 340525, 66348, 35177, 27013, 94257, 10245, 48231, 64151, 314900, 38944, 128564,
    100706, 199410, 42931, 79143, 39023, 94252, 27074, 53425, 27315, 127384, 299061, 210755,
    103370, 129158, 163068, 10184, 107891, 142784, 37648, 49359, 35860, 272422, 198630, 37973,
    163780, 270565, 94737, 49527, 108299, 81757, 112080, 195235, 147240, 115790, 80571, 96115,
    115940, 80423, 199768, 167021, 177864, 330904, 200807, 196572, 38180, 61921, 13364, 117458,
    368840, 40353, 167537, 35030, 28370, 123533, 169224, 44781, 151055, 158955, 44117, 96165,
    235152, 170121, 180470, 236182, 235482, 40105, 72036, 299217, 261278, 303185, 130075, 291599,
    169956, 360510, 31118, 304413, 130751, 16675, 249772, 84648, 96942, 131155, 361661, 212442,
    273653, 348761, 74200, 80538, 95477, 11167, 128728, 147223, 35232, 140109, 115764, 43950,
    280384, 160812, 11513, 272163, 39622, 12045, 12050, 227854, 158416, 49585, 12258, 290000,
    28745, 337176, 116056, 288088, 354384, 130133, 200093, 229418, 71128, 266945, 13620, 115004,
    49168, 111412, 116244, 253642, 44149, 52837, 279305, 14217, 350449, 400919, 273359, 411223,
    181662, 137123, 261605, 17899, 222906, 55724, 170043, 346257, 270171, 48639, 143350, 273099,
    188356, 111932, 292950, 166303, 152478, 229728, 152584, 194284, 41153, 259757, 291706, 152716,
    132293, 244275, 17240, 85241, 131262, 56147, 337406, 117208, 226963, 30395, 54713, 229103,
    338191, 348884, 352105, 18433, 213004, 367455, 118348, 195504, 213125, 274037, 19270, 309500,
    394507, 182481, 293129, 133882, 352421, 159634, 357309, 159797, 283574, 255252, 291125,
    345623, 371768, 187968, 339558, 281425, 43478, 411709, 47879, 25009, 232785, 52295, 389718,
    266186, 355206, 391181, 355181]
private theorem eq39 : m35 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -3, 3) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [69612, 9981, 66865, 34366, 34393, 38765, 48458, 166773, 97, 157771, 10013, 43564, 49508,
    199368, 63964, 94067, 103071, 10077, 27228, 103112, 52696, 129676, 27243, 340525, 42616,
    53419, 107003, 27013, 242103, 35177, 66348, 66910, 64489, 69983, 94168, 48152, 10245, 128564,
    79157, 139342, 37648, 128541, 10333, 94257, 69936, 34418, 260745, 208656, 26812, 38944,
    199410, 64151, 53425, 344, 226454, 34944, 331592, 45346, 79143, 49359, 46081, 66383, 42521,
    103370, 375979, 161387, 303684, 161407, 150344, 94252, 136242, 39023, 69378, 103249, 95308,
    11234, 249494, 267666, 70277, 39437, 129767, 210722, 27261, 79373, 157968, 205631, 279853,
    112080, 27315, 63991, 39563, 289977, 210755, 147152, 11923, 928, 126952, 68991, 331044,
    272330, 64073, 12251, 80423, 64031, 330904, 94737, 235423, 10559, 129531, 115790, 35860,
    97329, 160812, 42877, 151055, 64743, 272083, 299061, 161416, 80571, 80637, 39855, 95356,
    147223, 123533, 61815, 281641, 125787, 95522, 260861, 158955, 350474, 39790, 13332, 12200,
    3698, 158223, 290976, 11167, 279581, 1610, 128728, 136414, 140109, 158104, 112544, 43745,
    1823, 63711, 199768, 79952, 63315, 28581, 158416, 12258, 28433, 200774, 200807, 196572,
    248214, 71887, 299217, 14956, 200312, 142275, 261278, 272867, 151583, 73104, 117458, 138760,
    368840, 5380, 212442, 104736, 115764, 115940, 193876, 169224, 227854, 49585, 149032, 189605,
    44117, 254893, 272552, 195677, 180470, 151262, 291637, 198512, 113057, 82140, 200270, 5346,
    282116, 235482, 40105, 67431, 158186, 169213, 116745, 163552, 14217, 81534, 303185, 350449,
    13364, 80865, 158675, 226851, 217708, 304091, 14344, 194117, 341094, 137123, 278083, 124713,
    82519, 17899, 222906, 130751, 56306, 346257, 140716, 384840, 40847, 162222, 300500, 152479,
    65513, 152522, 130939, 201378, 361661, 117153, 153441, 290038, 240774, 85241, 252928, 139192,
    338191, 126401, 348761, 315067, 74200, 35030, 150801, 95108, 293912, 49906, 70826, 28242,
    101100, 150902, 280384, 11513, 272163, 12050, 158153, 96165, 130133, 170121, 200850, 190005,
    300311, 206291, 80758, 200093, 229418, 292300, 28796, 13635, 111412, 82888, 46348, 237059,
    235703, 338086, 81389, 208906, 64184, 166281, 268542, 14075, 254982, 55703, 97673, 147643,
    31129, 239674, 179478, 181662, 304413, 83197, 261605, 107396, 181371, 151701, 55724, 258466,
    48550, 170043, 111647, 270175, 48639, 143350, 131896, 273392, 111932, 244048, 40951, 140767,
    389554, 117717, 72520, 194197, 30007, 334466, 113236, 159353, 36529, 239882, 30055, 290201,
    3221, 54646, 144075, 151781, 159421, 49184, 209641, 369560, 36604, 212415, 177446, 177460,
    137525, 98250, 117863, 98324, 226963, 30368, 228400, 54713, 132703, 229103, 55551, 17733,
    376100, 223516, 113569, 348884, 389458, 273958, 392935, 195504, 352213, 251032, 182476, 87189,
    182481, 331365, 292655, 394552, 255440, 410139, 234248, 422300, 429261, 283294, 291061,
    352572, 228540, 191632, 196909, 238186, 168868, 385779, 280864, 192848, 215596, 203542,
    318606, 199107, 412604, 269292, 411594, 415192, 382306, 345623, 371768, 291162, 378250,
    187968, 319868, 156361, 339558, 281425, 178742, 310409, 399321, 44538, 269359, 284194, 43478,
    47879, 423450, 329898, 78049, 265361, 302273, 404697, 138256, 228912, 353503, 78309, 291183,
    324683, 122260, 204482, 293427, 391345, 252512, 391110, 381569, 92765, 249425, 399488, 42439,
    205030, 157466, 356668, 330264, 233500, 266186, 412721, 391181, 355181, 147100]
private theorem eq40 : m24 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (4, -3, 3) (0, 1, 1) c40
  = m40 := by decide +kernel
private noncomputable def c41 : List Nat :=
  [160684, 157750, 93953, 34501, 123052, 375, 39079, 314900, 70052, 280770, 63977, 100706, 293466,
    129449, 147240, 34747, 78912, 286011, 193418, 70683, 104540, 107891, 45996, 1120, 101584,
    40550, 37973, 136420, 130279, 2408, 348774, 340040, 96441, 117441, 128663, 272202, 116408,
    294525, 16698, 290099, 138731, 129758, 142820, 95477, 38111, 45282, 96115, 70815, 95670,
    180296, 27757, 3750, 331684, 130306, 116056, 354384, 292459, 236732, 261344, 290867, 136705,
    256061, 266761, 169956, 290188, 73229, 143228, 292486, 56320, 15215, 176146, 229084, 249524,
    293548, 97107, 244189, 102342, 152092, 290259, 420469, 87237, 224283, 404439, 207484, 22978,
    330238, 337263, 402391, 432348]
private theorem eq41 : m40 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -5, 7) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [12, 157734, 69689, 107840, 100776, 195235, 94448, 27606, 199646, 63977, 280291, 293466, 242850,
    39069, 163068, 78912, 26907, 208642, 286011, 64692, 272178, 177864, 27074, 69928, 138731,
    129758, 125569, 199533, 70815, 101584, 129791, 44700, 45996, 269964, 40669, 340040, 294525,
    129713, 107798, 49442, 35943, 150946, 38111, 45282, 28337, 95617, 38127, 49407, 1854, 331684,
    130306, 177377, 148721, 40636, 2543, 54136, 294292, 291541, 104956, 287898, 73229, 281674,
    189788, 249772, 176146, 166039, 166303, 4580, 293548, 344304, 153721, 330238, 312097, 399202,
    424236, 24546]
private theorem eq42 : m40 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -7, 5) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [34501, 39079, 123052, 375, 107840, 69689, 314900, 94448, 70052, 27606, 63977, 167021, 272178,
    39069, 163068, 330156, 286011, 37973, 129791, 107891, 44700, 45996, 269964, 136420, 27074,
    37793, 70700, 101209, 101584, 79937, 163780, 180296, 2408, 340040, 96441, 128663, 249772,
    56320, 176146, 418605, 129713, 142820, 104540, 95477, 35943, 38111, 115868, 96115, 35232,
    44065, 27757, 1854, 407889, 177377, 148721, 354384, 292459, 236732, 294292, 247100, 266981,
    17774, 399618, 268314, 256061, 169956, 287898, 73229, 292486, 97748, 288300, 166303, 147482,
    117818, 4580, 293548, 97107, 244189, 74165, 18482, 118348, 87237, 102543, 153721, 74785,
    404439, 207484, 225573, 292006, 146366, 409316, 259002, 258110]
private theorem eq43 : m40 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -5, 5) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 24 30 m43 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [160684, 157734, 157750, 93953, 123052, 375, 39079, 69689, 10409, 10361, 100776, 199646, 115402,
    293466, 10849, 129449, 38127, 39069, 34747, 78912, 286011, 193418, 150706, 242850, 272178,
    138731, 150946, 1120, 49989, 129791, 269964, 136420, 27757, 2543, 340040, 117441, 109727,
    116408, 294525, 247172, 290099, 129758, 125548, 199533, 70683, 95477, 38111, 45282, 96115,
    70815, 95617, 37973, 49407, 45996, 130279, 3750, 331684, 130306, 354384, 209463, 290867,
    253975, 136753, 169956, 72202, 104956, 166035, 144007, 36513, 41075, 255985, 293548, 244189,
    131532, 102342, 152092, 290259, 87237, 224283, 22978, 330238, 402391, 389726]
private theorem eq44 : m40 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (8, -7, 7) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,7,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,5,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,7,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,5,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (3,3,5) (4,3,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,3,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,1,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,3,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,1,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (3,3,5) (4,1,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done12 : Certified 23 29 dirs23 dirs29 (3,3,5) (4,3,1) (0,1,1) R07.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done14 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,3,7) (0,1,1) R07.union m13 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,1,5) (0,1,1) R07.union m13 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,3,5) (0,1,1) R07.union m13 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done17 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,1,7) (0,1,1) R07.union m13 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq17
    sp17
private theorem done13 : Certified 23 29 dirs23 dirs29 (3,3,5) (4,1,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done1 : Certified 23 29 dirs23 dirs29 (3,3,5) (2,1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done13
private theorem done18 : Certified 23 29 dirs23 dirs29 (3,3,5) (2,-1,-1) (0,1,1) R07.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done20 : Certified 23 29 dirs23 dirs29 (3,3,5) (4,3,-1) (0,1,1) R07.union m19 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (3,3,5) (4,1,-3) (0,1,1) R07.union m19 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done22 : Certified 23 29 dirs23 dirs29 (3,3,5) (4,3,-3) (0,1,1) R07.union m19 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq22
    sp22
private theorem done23 : Certified 23 29 dirs23 dirs29 (3,3,5) (4,1,-1) (0,1,1) R07.union m19 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done19 : Certified 23 29 dirs23 dirs29 (3,3,5) (2,1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done21
    done22 done23
private theorem done26 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-1,7) (0,1,1) R07.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-3,5) (0,1,1) R07.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done28 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-1,5) (0,1,1) R07.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq28
    sp28
private theorem done29 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-3,7) (0,1,1) R07.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done25 : Certified 23 29 dirs23 dirs29 (3,3,5) (4,-1,3) (0,1,1) R07.union m24 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-5,3) (0,1,1) R07.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-7,1) (0,1,1) R07.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done33 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-5,1) (0,1,1) R07.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq33
    sp33
private theorem done34 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-7,3) (0,1,1) R07.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done30 : Certified 23 29 dirs23 dirs29 (3,3,5) (4,-3,1) (0,1,1) R07.union m24 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-1,3) (0,1,1) R07.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-3,1) (0,1,1) R07.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done38 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-1,1) (0,1,1) R07.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq38
    sp38
private theorem done39 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-3,3) (0,1,1) R07.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done35 : Certified 23 29 dirs23 dirs29 (3,3,5) (4,-1,1) (0,1,1) R07.union m24 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-5,7) (0,1,1) R07.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-7,5) (0,1,1) R07.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done43 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-5,5) (0,1,1) R07.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq43
    sp43
private theorem done44 : Certified 23 29 dirs23 dirs29 (3,3,5) (8,-7,7) (0,1,1) R07.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done40 : Certified 23 29 dirs23 dirs29 (3,3,5) (4,-3,3) (0,1,1) R07.union m24 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done24 : Certified 23 29 dirs23 dirs29 (3,3,5) (2,-1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq24 done25 done30
    done35 done40
private theorem done0 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,0,0) (0,1,1) R07.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done24

theorem complete : Certified 23 29 dirs23 dirs29 (3,3,5) (1,0,0) (0,1,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo8.R07.PosX

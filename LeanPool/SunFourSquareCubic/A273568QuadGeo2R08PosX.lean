/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R08Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R08.PosX
/-- Packed bitset 0 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask0 : Nat := sunMask% [
  "bf9dbf8facefffacafabaeff898cff89ccaf999dbf8bacbfc9acaf8f8fbf89ccefbbbfbfab8cafcddcff8d",
  "8fbfffffffebefaff98caf8f8c8f00f44f4f340f23262fc5645f1195ff001c0f8abc9f41cc0f0fa7af0004",
  "fff2a62f20c40f1115ff26262f00650fe6bfaff32e3f4f044fe88fcf4f654f63266f733fff444fcf401c4f",
  "daadff438cff4fc7ef44046feaeeeff2267f511fff4c0ccf40854fe22f6ff91d5f1f060f00064fcfae8f23",
  "262f11171f00f61f815e0f9bbf9f418e0f1f97bf02464f22af2f2f061f0f06fff4060f1117ffe22f2ff45e",
  "4f3f773fffffff5ff51f3b7f3f19551f1975bf1dddff9bfd9f59dd1f1fd5bfffffff3bf73f39551f3b77ff",
  "1d551ff9d51ffbff3ff95d1f2f240f00244f4f240f2326ff23263f85240f003e0f8eac9f45ac0fffa7ef00",
  "240f33b73faf2f0f4564ff0f244f00250ffffffff83c0fcffcdf44dc7fff747f67767f4d545f4f54ff447c",
  "5feefeff55dc5f6ff7ffe4f4ffffffff645fdf447fffecdcdf66777feefffff45c5f2f26af2226efef26af",
  "abaeaf2326bf22f6af223faffaaebf63aeafffa7af2226ffa2a6af6236af2a26ff2626af33b7ffe22fafff",
  "ffff4fc64f038c4f5ff45f2ba62f818e3f11850f01bd0fbbfeffffffff0f85af01841f23f6ff21940f4fd4",
  "ffffffff01950febaf2ff1fc0f7f445f75464f7f66ff776f6ffdfcdf754c6g13/75fc4f7fc7ef7c446f77f",
  "66f74444f7ff4ff7c444f74454ff66f6ff44c4f9f151f00245f4f241f2b263f01041f01041f851c1f8aad9",
  "f4f8c1f0f85bf10041faaa63f20141f2236ff4404ff80059fe23ffff00c1f0ff40f444f4f4f240f67666f0",
  "1041f04060ff23e2f8aac9f418c0f0f85ff26262f26a62f20050fffffff04064f004f0fe22fafff4ccf4f0",
  "48f0804cf4f645f2b2e2f09061ffaafff083e0f8aaf9ff98c0fffffff28044f2aa62f28048f4c44fffffff",
  "f18051fea2f2ff88c8f8f241f00f6ffcfac8f63262f01145f080c0f623e3fcefcdf45cc4f2f85ffffffff2",
  "2a62f20840f0004ff04040f00050fe22f2ff40c1f4f0f0f444f4f6faf2f632f3ff18f1f400f2f403f0fcaa",
  "f9f418f0f5f8faf500f0f62af2fe88f8f400ffff40f1f400f0fe26ffff88f8f1f0f0f1f1f4fff2f0fbbafa",
  "f510f1f130f0f111f0f9baf9ff5cf6f1f8faf110f0fffffff754fcf158fff150f0f33ff2fff2f2ff10f2g1",
  "09/0f44ff46444f4f644fffffff0b441f4a440f025f2f8aec9f53dfff0fc5af0a440ff3f73f224f0f0266f",
  "f4f44cfffffffe26f2ff24f0f3f263f10144f5f744f33262f33263f564f4f149c4f9aaedg14/1151ffffff",
  "f3f151fffffff94041f544f4ff22f2ff24c0f8f260f0424cfffffff2fa6afcd6f5f04348f143cff8eac9f4",
  "5bc1f0ff5afffffff2ea63f74f44f04a4ff04240f8cad8ff62f2fffac8fffffff14147f4f344fafbeef051",
  "45f1414ff841ccf8ebcdf67be6f1f95ef04154f26b76f25f64fffffff04544f24154fe63f6ff41cffef8ca",
  "fec8ecfefac8fefaeaffdfc9ffc8c8fee9c8fffffffed8f8fffffffeeeeefeeaeafec8c8fecccffeffc8fe",
  "d8d8fefafeffeaeaf3f15ff080fefcfbcef2b662f29043f9ff53f081cff8aefff49fc2f8f85af080c2f2ff",
  "6afa8f42f0a04ff0f042f0ff52fef6f6ff80caf6ff66f45444f4ff54f67666fd5555f55444f455effcfecd",
  "fffffffcfddef4544ff67e76f6d644fffffff45ff4f5d5d5fe76f6ff76e6f"]

/-- Packed bitset 1 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask1 : Nat := sunMask% [
  "9f9dbf8f8cefffacafabaeff898cff898caf999dbf8bacbfc98caf8f8fbf898cafbbbfbfa98cafcddcff8d",
  "8fbfffffffebafaff98caf8f8c8f00f44f4f340f23262f45445f1115ff001c0f8abc9f418c0f0f87af0004",
  "fff2a62f20040f1115ff26262f00050fe23f2ff32e3f4f044fc88fcf4f654f63266f733fff444f4f401c4f",
  "daadff418cff4f87ef40046feaaeeff2267f511fff44044f40054fe22f6ff11d5f1f060f00064fcfae8f23",
  "262f11171f00f61f011e0f9bbf9f418e0f1f97bf00060f22af2f2f061f0f06fff4060f1117ffe22f2ff45e",
  "4f3f773fffffff5f751f3b773f19551f19553f195dff9bfd9f59dd1f1fd5bfffffff3bf73f39551f3b77ff",
  "1d551ff9551ffbff3ff95d1f0f240f00244f4f240f2326ff23263f01240f003e0f8aac9f41ac0fffa7af00",
  "240f33b73f2f2f0f4564ff0f240f00250ffffffff03c0fcffcdf44547fff747f67767f45545f4f54ff445c",
  "5feefeff55dc5f6ff7ff44f4ffffffff645f5f445fffccdcdf66777feefffff45c5f2f26af2226ef6f26af",
  "abaeaf2326bf22f6af223faffaaebf63aeafffa7af2226ff22a6af2236af2226ff2626af3337bfe22fafff",
  "ffff4fc44f01844f5ff45f23a62f01863f11850f019d0fbbfeffffffff0f85af01841f23f6ff21940f4fd4",
  "ffffffff01950fe3af2ff1fc0f7f445f75444f7f66ff77676ffdfcdf75446g13/75fc4f7fc7ef74446f77f",
  "66f74444f7ff4ff74444f74454ff66f6ff44c4f1f151f00045f4f241f23263f01041f01041f011c1f8aad9",
  "f4f8c1f0f85bf10041f22a63f20141f2236ff0404ff00051fe23ffff00c1f0ff40f444f4f4f240f67666f0",
  "1041f00060ff23e2f8aac9f418c0f0f85ff22262f22a62f20050fffffff04060f000f0fe22f2fff4c4f0f0",
  "40f08044f4f645f2b262f09061ffa2fff081e0f8aaf9ff98c0fffffff08040f2aa62f28040f4c44fffffff",
  "f18051fea2f2ff88c8f0f041f00f6ffcfac8f23262f01141f00040f223e3fcefcdf45cc4f0f85ffffffff2",
  "2a62f20040f0004ff04040f00050fe22f2ff00c1f4f0f0f444f4f6f2f2f632f3ff10f1f400f2f401f0fcaa",
  "f9f418f0f5f8faf500f0f62af2fe88f8f400ffff40f1f400f0fe22ffff88f8f1f0f0f1f1f4fff2f0fbbafa",
  "f110f1f110f0f111f0f9baf9ff5cf6f1f8faf110f0fffffff754f4f110fff150f0f33ff2fff2f2ff10f2g1",
  "09/0f44ff46444f4f640fffffff03441f02440f025f2f8aec9f53dfff0fc5af02440ff3f73f224f0f0246f",
  "f4f444fffffffe26f2ff24f0f3f263f10144f5f744f33262f33263f544f4f101c0f9aae9g14/1151ffffff",
  "f3f151fffffff14041f544f4ff22f2ff00c0f0f240f04244fffffff2f262f456f5f04340f143cff8eac9f4",
  "5bc1f0ff5afffffff26a63f34f40f0424ff04240f8cad8ff62f2fffac8fffffff14147f4f344fafbeef051",
  "45f1414ff041c4f8ebcdf67be6f1f95ef04154f26b76f25f64fffffff04144f04154fe63f6ff41cffef8ca",
  "fec8ecfefac8fefaeaffdfc9ffc8c8fec9c8fffffffed8f8fffffffeeeeefeeaeafec8c8fecccffeffc8fe",
  "d8d8fefafaffeaeaf1f15ff080f6fcfbcaf2b262f09043f1ff53f081cff8aafff49fc2f0f85af08042f2ff",
  "62f28f42f0804ff0f042f0ff52fef6f6ff80c2f6ff66f45444f4ff54f67666f55555f55444f455effcfecd",
  "fffffffcfddef4544ff67e76f65444fffffff45ff4f55555fe76f6ff76e6f"]

/-- Packed bitset 2 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask2 : Nat := sunMask% [
  "ffddffffbdffffaeffaffeffef8fffffffffbffffffffdffcfecg28/dcff8f8fbg37/bbffffdff7dfddf5g",
  "11/dfff9fdg20/bff59ff9f5g26/efffcg10/dg18/dfffffffdffdg11/7efffffffeffeg14/cfffffffffc",
  "g13/1f06afffbfffffaeff3fb7bf1f37bf1ff7bfff7eff9fffbfdfafbfff9fbfffffff2fafffaf0fbfff0f",
  "ffff0fffff3g15/7f77bg10/7ffbbffff3b77bf7ff7bfbfffffbg23/bbf7ff3ff7bf3b7fffbfffbfffffbg",
  "121/dffddfffffffff75ff7ff7ff7f77g20/5dfddg19/7f7fdffd7ffffdffffff7g231/7f7ffffff7ffff6",
  "6ffffefeg33/e7ffffffff7ff7g14/7e67fffeefeg13/9f95fff8adffffffffbba6ff3b2fff1f15fffffff",
  "f9fffffffaeffffadffffffffbaa6ff3ff7ffffffff5d17fffe9g15/0ff58fffefffffefff6fe7ff4f47df",
  "1d17dfffffffdffd9f49ad9ffffdg14/2f0fffffffffae67fffcg19/59ffcfdfffff5fffffffffbf7bg17/",
  "9ff9g17/afffffff5dffdf5g40/aeff6bafff7f77ff7f3ffffafeffffffffefeefffff7ffffffffeebeff7",
  "fb7ff6f36fffeeffffeg143/bafaf7b3fbfbfffbffb3fffbfffbfffffffffefeg19/bfafff3fafbg127/dg",
  "24/bffffdffdfffbg29/bg10/dg29/3fa6ffffbcfffff5ffbfeeff7bffff7ffffffeffff9g29/7ffdfffff",
  "fff9ca7fffceg17/36g14/2fa6bfff7fff1d359ffefeffffffff7fbfbffffdffffffff2ea6ff7ff5df6da4",
  "ffff6ffffcaf9g22/5ffff77ffffffff5f7fffdfddfffffefffffddg19/eff7ff6g13/dg29/aeffffacffe",
  "fafefffffbfff9dbffebeg27/eeeffef8dffeddcffefffbffddg23/bfffffbffffff7ffff1fbffffffffb3",
  "g10/9ffffffb7bg10/effffffaffbg14/bg20/dfcfffffdffffffffdf5fdfdd5ddfff7g17/ddffffffffef",
  "efffeffddfffffffcdfffffd5fdg13/"]

/-- Packed bitset 3 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask3 : Nat := sunMask% [
  "ffffffffbfffffffffafffffef8fffffffffbg11/cfeg29/dfff8fffbg37/bbffffdg24/9g26/9ffbg28/e",
  "fffcg29/dfffffffdg15/efffffffeg17/dfffffffffcg13/1fffeg25/1fffbfffffff9fffffdfffbfffff",
  "bfffffff6fffffffffbg31/7fffbg13/bbffff3bffbf7fffbfffffffbg23/bg11/bbffffbfffbg127/dfff",
  "dfffffffff7fff7g29/5dffdg21/7fdffdfffffdffffff7g245/7fffffefeg33/efffffffff7g17/7f6fff",
  "ffefeg13/dffffffdag11/afff7f6fff5f5fffffffffdfffffffag33/5f1fffff9g15/0fff8fffeg15/6f6",
  "fff1f5fdfffffffdfff9f69af9g21/0fffffffffaf6g147/7bbfffffffff7f7ffffbg28/eg11/efbg154/b",
  "bfbffb3fbfbfffbffb7fffbfffbg31/bfbfffbfbfbg152/bg11/bg94/7bffff7g11/dg42/dfffffdg38/bf",
  "ff7fffff7g17/bfbg13/efffffffffdfedafffff6ffffdefdg43/dfdg13/dg69/eg23/dg45/eddg53/dg10",
  "/bg11/9ffffffffbg17/affbg14/bg20/dg16/df5fdfdd5fdfff7g45/ddfffffd5g15/"]

/-- Packed bitset 4 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask4 : Nat := sunMask% [
  "fffdffffbdffffafffafffffefafffffffffbg11/cfecg28/dfff9fdfbg37/bbffffdffffffff7g15/9fdg",
  "24/bff9g28/efffcg10/dg41/7efffffffeffeg14/dfffffffffcg16/6g11/effbff7ffffffffbffffffff",
  "effffffffdg17/eg44/7g14/bbffffbbf7fffff7ffbg29/bff7ffffffffbb7fffbg131/dfffdfffffffff7",
  "7fffff7ffff77g20/ddffdg21/7fdffd7ffffdffffff7g240/7ffff67g40/e7g11/7g16/7ffffeefeg20/8",
  "edfffffffffbg10/bf7g17/eefffffdffffffffbbfeg14/dd5ffffeg16/cfffcfffefffffefffffffffcf6",
  "fffbf3g16/9afdg21/0fffffffffbf7g24/5dffdfdfffff7g33/9g17/bffffffffdg57/7fffff3ffffag28",
  "/eeffffffbfffefbg10/eg143/bffeffb3fffbfffbfff7g17/efeg19/bfbfffffbfbg152/bg41/bg43/6ff",
  "ffbdfffff7fffffefffbg59/dbffffceg36/ebg10/7g18/bg13/eff6ffffffdfefeg11/efdg22/5ffff77g",
  "23/eg26/eff7g46/aeffffacffefffeg11/bffffeg27/eg20/bg27/bfffffbffffff7ffff3g11/7g10/bff",
  "ffffb7bg10/effffffaffbg52/df7g11/7g45/ddfffffdffdg13/"]

/-- Packed bitset 5 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask5 : Nat := sunMask% [
  "ffdfffcfbfefffffffffbfffcf9fffffffafbfbfff8fffbfefffffefbfbfafffefffffffafffafefdfff8f",
  "ffbg11/efffffef8fffbfcaffffcfff8ffbffefcdffffbbffffaaffffcfff9ff9ff9fffffff8cfffffefff",
  "facff9fbfffffbfffbffcffefffffaffbffbfcfffffefffdfcfffcfffffefffffffcfffcfeg11/efffffff",
  "ffefcfffffeg21/cfffffeg11/df1fffbfcfffefcffffff7ffff15ffff27ffbfe7ffff9fffff45ffafffff",
  "bf9fffef2fffff6fffbffffffff5ffaffdg11/5ffef7f7fbg11/bfffffffbbffff3b7fbfffffffbfffbg19",
  "/bffffffb7fffbfffffbfffbffbffbfffffbfff7fbf6fffdf667fcfefff8ff3ffffff3fffa77fafaebfffe",
  "eff9f65bfbfffffefe8bf8fffffffaf7f8fefffff2f3fcff03f8ffffffff8bfcfdfffdf55ffffff7ffff7g",
  "10/5fffff7f7fffffffff55ffdg19/757fdffffffffdffdff77g10/57fdf2fffbfffffffefffaffbffbf23",
  "ffff22ffffaag10/ebffafffffff3affffaefffffbffbfffffff66ffag19/4fdfff43bfdf5fffdfffffff8",
  "f9fff15ff8fffffffbbg10/cfbfafffdfffffffffabdfffefdg11/9f8fffbfeff1ffafffffff777fff7f7g",
  "15/777feg13/77g10/7effef7fffff767fefffffff7f7feff67feffffffff67fffdf5fff443fff4f3fffff",
  "ffff451fff455fffe73fffceffff7fbfffefffffff1fffefbfff64g10/4f1ffffd9fffff3ffff71fff8fff",
  "9f44ffcf4fbf8fffffff333fff0f5f8ff23fff8aff9f61bf8fcfffffaebfaf2fffff245fffffffffa67fef",
  "f05fcfff3fafff5fcfcfdf9fccffcfcfffdffbbfbg13/eabfffcaff9ff9dfffffffffb99fdffeffffa8ff8",
  "fefdg10/89f9fffbfbff89f8fcf7f9f51g11/3ffafffffff687ffffbg10/55ffdfffbfffffffff6ebfffff",
  "ffffefbfff4c3f8ff67fcfff3fafffffffcfff9fc4ffcfefbfafffffffff9fffc4ffefe6bffffaffffc19f",
  "8fffffffd8bf9fffffffe9df8fefbffff59fbff09g10/a9f9f3f7fbf7fffefffbfaffbbfaff33fff337faf",
  "337ffffbffbff7ffefffffef3f3fag15/bfffb73faff3ffafff3faff33fag109/cfffffd7ffdg13/cbffff",
  "dbff9ff2ffffeaffbfffffffdfffafcaff8fffffffefff9fefffffdfffcg14/7ffcfff7fbf503fcf7f7fcf",
  "ffffaf733fff7effff76bfffdfffdg14/93f9fffffff7fffdfffffffd43f9ff47fcfff3fafff7f8fffffff",
  "f43g11/bfbffd7fffff7fbff67ffffefffff7bfbg14/ebffff4ffffffbfffff7ffffdbf9fffffffffbfbff",
  "fffff5d3g11/bfff1f1fff375fffaebfff8effdf67bfefdfbfef5c1fcf3fbg15/267g11/7feff43g10/dff",
  "efffffeg14/cdfefeeg10/eddfeg14/eg10/efdg10/ddfffffffeg13/eeffefdfbfffffffffa9g10/aabff",
  "f9bffffcbffafefbfefccdfefafffffa8ffafafbg22/c9faf7fffff557fdf5fffdfffffffd55fff555fdf7",
  "77g15/dfffff5ddfff7fffff7d7fffffffff5dffdffd5fdfff7fffff7fff"]

/-- Packed bitset 6 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask6 : Nat := sunMask% [
  "ffffffffbfeg13/ef9fffffffffbfffffffffbfeg31/dfff8fffbg35/9ffbffffdfffffbg11/dffffff9g1",
  "0/dg11/bdff9g26/bffbfcg15/dg41/efdfffffeg27/eg13/1g23/1fffff7g11/9fffffdfffbfffffbffff",
  "fef2fffffefffbg31/7fffbg11/bfffffffbbffff7g35/bffffffb7fffbg15/bg121/dfffdg43/5dffdg19",
  "/7d7fdg15/7g19/bg14/bffbffbg23/bffbg20/bffbg11/bg26/bbg47/bfag44/bffbfffffffff7fffff7g",
  "15/7f7g15/7g11/7fffef7g17/7fffffffffeg13/dffffffdbfffff3fffffffff6f3fff7f7fffff3fffcff",
  "fffffbg17/bfff6dg10/4f9fffff9g11/bfff8fff9fffffcg13/3b3fff3f7fffffffffcfff9ff9bf9fffff",
  "ffefffefffffff2f7fffffffffaffffffdg143/bg28/7g17/efbfffffffffefbfffefbfffffffeg135/bfb",
  "ffbbfbfff3fffbf7fff7b7fffffffbg13/7f7g17/bfffbfbfbfffffbg11/bg109/eg24/bg11/bffffefffb",
  "g11/bfffffefffffffefffbfeg36/9g16/7bffff7g11/dg29/7g11/dffffffdg38/bfff7fffff7g17/bfbg",
  "15/bg11/bg13/dfffffffffbfbfffffffff7g15/5f5g15/cfffdg15/7fcg53/eg67/efdg37/efffbg22/bb",
  "g10/bffffffbfffffdfeffffffffbffbg27/bfbfffffffff7fdg13/df5g11/7g21/dfdg10/dg10/dffffff",
  "d5fdg13/"]

/-- Packed bitset 7 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask7 : Nat := sunMask% [
  "g24/efffffffffefbfffffffffbg37/8fffbg127/cg11/cfffcfffffefffffffefffeg23/efcfffffeg27/",
  "eg11/df1g29/efffffefffff9g29/eg35/7fffbg11/bfffffffbbg16/bfffbg19/bg11/bg137/dfffdg14/",
  "7g29/5ffdg19/75ffdg14/7g11/7ffdfafffbfffffffeffffffbffbfabffffa2g28/3affffaefffffbffbf",
  "ffffff6fffbg19/5ffffff7ffdf5fffdfffffffbffffff7g10/bg11/cfffag35/cffffffff3ffaffffffff",
  "7ffff7g18/7g17/7g10/7effef7g17/7ffffffeffeg121/9fff9fffffcf6fffafffffffbfffffag11/9fff",
  "9fffff8fffffffefffafffffff2g11/ag21/cfdfffdffdffdfdfffdfffffbg19/dfffdffdg22/bdff9g14/",
  "dff9g11/9fefffbg14/3ffafffffffeeg17/7g34/6fffbff6ffeg17/9fffffcfffffag14/6ffeff6g11/1f",
  "f8ffffffffaff9ffffffffbffag11/bff4g11/aff9g224/7g23/bfffffbffffffffbg14/affag38/7ffeff",
  "ffffff5g17/bfffffeg29/bg29/4g23/7g14/bg14/7g11/7ffbg20/7g20/9g11/bg25/dg17/cfffdfffffe",
  "fdfffffffffeg50/dffefffffeg14/effefeeg14/eg14/eg47/effeg14/bg11/ag11/bffafffffefffffeg",
  "38/effaffffffff7ffdfdg24/7g16/dfffffdg12/dg10/dffffffdffdg13/"]

/-- Packed bitset 8 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask8 : Nat := sunMask% [
  "ffffffffbfffffafffafafffaf8fffbfffffbfbfffffffbfcfag29/dfff8fffbg127/cfffcffaffefffffc",
  "ff3ffeff3ffffe6fffff3ffffdg11/dfffefe6ffefeeg11/9ffffdffffff4ffeg13/1g29/6fffffefffff9",
  "fffffdg17/2fffffefffffbg29/3fffbg11/bfffffff3bffff7b7fffffffffbfffbg19/bfffff3bffbfbbg",
  "136/dfffdg13/77ffff5f7g10/77fffffffff55ffdffffffff7g10/7d7fdffdg11/77g231/7fffdff77fdf",
  "ff6g15/776feg21/cfef7e7fff7g17/7fcffffecfcg13/dfffdffc2fdfffffffffafbf4f4fff6f2fffef3f",
  "ffcfff9f4f8f9fcfffbfffffbffeafff6cff9fffffff5f9ffffc9f9g13/0fff8ff4ffcfff6fefffffff130",
  "fff2f2ffff23fffcfff9ff9af9fcfffffaebfafffffff2c2fffffffffafaffff4g16/dfffdffdffdfffffd",
  "fbfffbg13/bfffffdfff9ffddg21/bdff9ffddg46/3bfaf737fffeebffffeffffefffff77ffffeg11/6eaf",
  "ff7bbfffeaafffffbfbff6ffag17/dfffffcfffffeff7g11/effeff6ffffffffdff5ffdffffffff6g14/eg",
  "14/4ffcg17/afffffffffafeffbafaf731fffb32feff37fffbfffbff5cfffffcfaf733feffffffffd6fefb",
  "dafffffafbff7ffag121/effffff7g16/ebfffffbffffeaffffefffbfffffffefffbfeaffag11/bfeeffff",
  "eg31/3fffff7fffffeffff33ffffe6g28/33g11/3g11/8ffff44g22/7bfdfffffff7fffbfcfefff66fffff",
  "6ffffdfffff57bf9fcfffbfffffff6eafff7fffdfefafff6feffffeaf9g27/7g15/7f7fffffffffdfffdg1",
  "5/7fefefffff6fffcfffffffffdfffff5fcg20/cafcfffaf8fefafaffffffffeffefeeg22/eeffeffeefff",
  "ffffffecdfffefffbg26/aafefffbfffffefeffbg11/bbg10/9ffffffbfbffbbfaffffffffaffaffag35/7",
  "6fdfffffdfffffffd75g10/77g15/dfdfffff7fffffeffffdefffffffffdffffffd5fdg13/"]

/-- Packed bitset 9 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask9 : Nat := sunMask% [
  "ffffffffbfffffafffafffffaf8fffffffffbg11/cfeg29/dg135/efffcg17/eg35/efffffffeg27/eg61/",
  "dg17/6g41/3fffbg19/bbffff7g35/bffffffbffbfbbg154/7g29/5dffdg23/dffdg12/7g231/7fffffff7",
  "fffff6g41/efffffffff7g24/eefeg21/ag15/5f4fff7f3fffff7g11/bfffdg12/eag22/ebg19/dg19/5f1",
  "fff3f3g17/bfdg59/dffdg41/dg23/dffdffddg262/bffef7b7fffbfffffff7g17/efeg19/bfeg172/bg78",
  "/bg16/bg65/ceg33/7fffbfffffff7g17/7fff9fcg11/6fffffffffdfeg15/9g27/7g51/eg27/cg21/afff",
  "ffafffefffeg44/eeg46/bbfffffbg23/bg17/bfbg14/bffaffag52/dfdg27/dfdg11/effffdg17/dffdg1",
  "3/"]

/-- Packed bitset 10 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask10 : Nat := sunMask% [
  "g18/afffffafdfffffffffbg11/cg31/dfff8g131/cg15/cfffffefffffffeg27/efefffffeg27/eg49/ef",
  "ffff9fffffdg23/eg35/7fffbg11/bfffffffbbffff7f7fffffffffbfffbg19/bffffffbffffbg137/dfff",
  "dg13/77g18/7fffffffff55ffdg20/dffdffdg11/77g238/77fffff7g15/777feg25/7e7fff7g24/effeg2",
  "1/7g15/cfdfff6f7fffefffffcfffff6fffffeg17/edg10/dfdffffddg19/9fffffcfffffefffffff9fdff",
  "f2f7fffff7fffefffbfffff9fcfffffefffafffffffag11/ag23/dfffdffdffdfffffdfbfffbg19/dfff9f",
  "fddg21/bdff9ffddg46/3ffafffffffeefffffeg10/77g28/eag11/6ffag17/dfffffcfffffeff7g11/eff",
  "eff6g11/dffdffffffffeg14/eg14/4g20/bg11/effbffaffbffffb3ffefff7fffffffbff7ffffffffef7b",
  "7feg11/eg14/7ffag128/7g16/eg11/eaffffefffbg13/eaffbg13/eeg36/7fffff7g10/bfffffe7g28/b7",
  "g28/45g22/7g14/bg14/7g11/7ffbg23/dg17/9g128/dffefffffeg14/effefeeg29/eg10/eedfffeg30/b",
  "g17/bg23/bffffffffbfffffeffffffffbfffffag44/dfffffffdfdg10/7g16/dg29/dffffffd5fdg13/"]

/-- Packed bitset 11 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask11 : Nat := sunMask% [
  "ffffffffbfffffbfffafffffef9fffffffffbfffffffffbfcg31/dfff8fffbg127/efffcg11/dfffffeg19",
  "/dg15/efffffffeg27/eg13/1g29/7g11/9fffffdg17/6g41/7fffbg11/bfffffff3bffff7g11/bg23/bff",
  "ffffbffffbbg136/dfffdg13/7g29/5dffdg20/d7fdffdg12/7g239/7fffff7g51/7g17/7ffffffeffeg13",
  "/dffffffcbg11/bfff7f7fff7f7fffff3fffdfffffffbfffdg13/bffffcg10/5f9ffffd9g15/0fff8ffeff",
  "eg13/5b1fff3f7ffffeffffcfff9ff9bf9fcg18/c7fffffffffaffffffcg143/bg17/eg10/7fffffeg11/e",
  "ebfffffffffefbfffffbffffeg138/bffffbbfaffb3fffbf7ffffb7fffffffbg11/eg19/bfbfffffbfbfff",
  "ffag146/bg11/bffffffffbg11/bg17/bg39/3fffff7g10/b7g59/bffffc7g37/bg14/eg12/bfbg14/ebff",
  "fffffdg15/bf9g27/7g27/dfffdg71/eg26/eg29/eg10/eddg34/bbfffffbg22/bbg10/bffffffbfbg14/a",
  "ffaffbg44/dfffffffdf5g11/7g15/dg18/dg10/dffffffd5fdg13/"]

/-- Packed bitset 12 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask12 : Nat := sunMask% [
  "g24/afdfffffffffbg11/eg31/dg139/cffbffffffffdffbffeg14/bg16/dfffefffffffeg27/eg61/dg59",
  "/3fffbg19/bbg40/bffffffbffbfbg161/dg13/7g13/dg23/dg15/7g231/7g55/dfefffffff7g63/bfffdg",
  "21/4fdf9fefffbffffffffefffffdff9g17/bg17/dfffffffff7g23/7g13/dfdg53/dfffdffdg14/bg13/b",
  "g12/ddg22/dffdffddg139/dg44/dffdg59/ag14/bffeffbdg11/7g17/dfag19/bdg14/ag145/eg12/ag16",
  "/eg23/eeg42/7g10/bg66/7g37/bfcg23/7fff9fcfffbfffffff6effffffffdfeg15/9g128/dffefffffdf",
  "ffffeg14/eg29/eg11/eg152/dfffffffdfdg27/dfdg37/dg13/"]

/-- Packed bitset 13 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask13 : Nat := sunMask% [
  "91f111f0f1f1c5fff7f0f5a380ff85a2f36be0f141a1f101f1f119ffffff88ff0180f9f9a0f101cffdcf8f",
  "ff01ffffff8bff89f1f131g108/10f138f2f90851f34ef0f5af14f3fcb2f36a73ff5910f12cfffffff8f9a",
  "a1df11f10f1faffffffb8f9cafff32a32f72a9fff8810f10804f114fcf9c8g12/14f316a6fb7accf9c895f",
  "f11f5f11dccf988fcf544ffffff4ff544ffffff8ff30115ff118fff8816f1403bfb32fbf3a27bff22fffff",
  "fbbf326ffffff7ff36f3ff322fbf32afbfbaa3bf3223bf3f3bbfbbbbbfbaabffbaa7bf722fbffbafbf32f1",
  "4f1d4ffffffd9fb9ef4f5b612f334b2f37e50f15414f1f4f1f11cfafbbe58f91fffffff10f51498fd9e1ff",
  "3f418f5149bff9c10f11551f111f9f99ffffffff3f7b751fbf5f3f37b57f55555f111f1f51fd9f99979f11",
  "9ffffff51f1f1d9fd9bdffb9975f755dbff9951ff1f20ffb0fcf5f461f38ff2f5a220f3f4a2fffb68f1c0f",
  "6f5cff3f3bee8f9892af18fa0f1f020f380f8f9af2ff3a0f0f58ffbff99f0f18000f9fff2f14851f313f8f",
  "5f289fbccb3f37f40f15420f300f3f32ac9f98808f10200f1f0ffffff88f98a1ff34000f5008bff8810f10",
  "020f130f1f1206ff302ffffff20fb0ca2ff6a60f940affffaf1f159e8fb8828f12031f1f128f110a8f98a2",
  "ff32224f540abff88fffffff4ff14f4ff005fff93f4ffa244ff04e6ff6a45ff40c4ff00ffff08eeffaa5df",
  "f3154fff244ff00ffffff4fff80ccff8fffff8854ff0011ff11f1ff0041ff02f5ffa201ff0ca3ff6a4fff4",
  "201ff80f9ff8ac9ffc82bff2201fff005ff0089ff8a2fff2201ff008bfff91fff405df911fdf1515df31ff",
  "dfdb3g12/7ff37f5df391fdf9f9ddff991df111fdf1ff3df191ddf99f1ff3111df5119fff993df111c0f31",
  "2f1f913fffffff0f5a240f70eeefbff42fbc244f502f5f15fe8f98a48f106f1f1f740f142c8f9ff4ff30f4",
  "0f506ebff8affffff11ff11f0f10f41f302f0f5f28ffb8ca2f36a40f14010f900f1f108d9f99908f500fff",
  "fff98f98898f98afff33100ff018bffa810f91000f158f6f544f1f342f0f5e252f344a2f76a40f14040f14",
  "0f1f148e8f9c808f14488f9fc04f140aaf9ca0ff34002f5608bfffc11f1f000f11ff2f32241f303f0fdaa0",
  "0f304a2f36e53f15944f5f6f1f10cc8f98808f10344f5f400f1f08ff98acffbc800f5099bffae98f988f2f",
  "3bafef7e663f3aaf2ffe266f7e6e2f3ea62f3f262f3a3fff3aaeafbfaeaf3a273f3f762f3b3eeffee6ff3a",
  "2ffffffebffab72ffe200f910f4f90041fb02f4fde642fb05e6ff6e44fd4400f94ff3fb2ac8f988f8f940f",
  "0f9f080f91188ff8a1ffb1544fdf48bff881ff9002bff32f1f110c1f3f2f1fdb301f314a7f7facdfffc11f",
  "f31f1f519c9f9988ff9d845fff411f190abfbbb6ff75401f5128bff9831f33000f118f8f10851f30afffdb",
  "a00fb0cb2f36ac8f9c852f108f1f108c8f9f8faff0851f1f900f108ccfdce2ff30c00f508fffffff0f118f",
  "ffffffcfdcd65f747f4f5e774f7f7e6f76f64f54564f5edf5f54fecffcd6cf545ecfdfdffffffecfdcf6ff",
  "7456ff547efffcf74f54588f9b8f8f9a8c9fbaafffdaa88ffacaffbeac8f9e888f9affbf9a8eafbaa89f9a",
  "ca8f9f888f9f88af9aaffffffccfdfe8bffa898f9a811f3d7f3f37f55f357f9fdff11f35dbbfbff71f155f",
  "1f1f5fff1ddd9f9dd19ff7511fffd1bf1ffffffff1ff35599fdddbbffff3bf377"]

/-- Packed bitset 14 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask14 : Nat := sunMask% [
  "91f111f0f1f1c5fff7f0f5a380ff05a2f36bc0f14181f101f1f119ffffff88ff0180f1f180f101cffdcf8f",
  "ff01ffffff8bff89f1f131g108/10f138f0f10851f30af0f5af10f3fcb2f36a53ff5910f128fffffff8f9a",
  "a19f11f10f1faffffff98f98afff32a32f72a9bff8810f10804f110fcf988g12/14f316a6f37accf9c815f",
  "f11f5f119ccf988fcf544ffffff4ff544ffffff0ff30115ff118fff8816f1003bf332fbf3227bff22fffff",
  "f3bf326ffffff7bf36f3ff322fbf32afbfbaa3bf3223bf3f3bbfbbbbbfbaabffbaa3bf722bbffbafbf32f1",
  "0f114ffffffd9fb9ef0f5b612f334b2f37e50f15410f1f4f1f11cfafbbe18f11fffffff10f11498f99e1ff",
  "3f410f5149bff9c10f11551f111f9f99ffffffff3f7b351f3f5f3f37b57f55551f111f1f11fd9f99959f11",
  "1ffffff51f1f1d9f99bdffb9955f755dbff9951ff1f20ffb0f4f5f461f38ff2f5a220f3f4a2fffb60f1c0f",
  "6f5cff3f3bae8f9892af18f20f1f020f380f8f9af2ff3a0f0f58fbbff99f0f18000f1fff0f10051f313f0f",
  "5f289fb8cb3f37b40f15000f300f3f32ac9f98808f10200f1f0ffffff88f98a1ff30000f5008bff8810f10",
  "020f130f1f1206ff302ffffff20f304a2ff6a60f140affffaf1f119e8fb8828f12031f1f120f110a8f98a2",
  "ff32220f500abff88fffffff4ff10f4ff005fff13f4ffa244ff04e6ff6a45ff4044ff00ffff08eeffaa5df",
  "f3154fff244ff00ffffff4fff00ccff8fffff8854ff0011ff11f1ff0041ff02f1ffa201ff04a3ff6a4fff4",
  "201ff00f9ff8ac9ff882bff2201fff001ff0089ff8a2fff2201ff008bfff91fff001df111fdf1115df31ff",
  "df5b3g12/7ff37f1df311fdf1f9ddfb991df111fdf1ff1df1119df99b1ff3111df5119fff991df11140f31",
  "2f1f113fffffff0f5a240f306eafbff42f34240f102f1f11bc8f98a48f102f1f1f340f102c8f9ff4ff30f4",
  "0f502cbff8affffff11ff11f0f10f41f302f0f5f28ffb8ca2f36a40f14010f100f1f108d9f99908f100fff",
  "fff98f98898f98afff33100ff018bffa810f11000f150f4f544f1f342f0f5e212f344a2f36a40f14000f14",
  "0f1f148c8f9c808f14088f9f800f1408af9ca0ff34002f5608bfff811f1f000f11ff2f32241f303f0f5a20",
  "0f304a2f36a53f15144f5f6f1f108c8f98808f10344f5f400f1f08ff98a8ffb8800f5019bffaa98f988f2f",
  "3b2f6f7e663f3a2f2ffa266f7e6e2f3ea62f3f262f3a3fff3aaeafbfa6af3a273f3f362f3b3eeffee6ff3a",
  "2ffffffebffab72ffa200f910f0f90041fb02f4fde602fb05e6ff6e44fd4400f90ff3fb2ac8f988f8f900f",
  "0f9f000f91188ff8a1ffb1144fdf48bff881ff90023ff32f1f11041f3f2f1f5b301f314a3f37acdfffc11f",
  "f31f1f119c9f9988ff99845fff411f110abfbbb4ff75401f5128bff9811f33000f118f0f10851f30afffdb",
  "a00f30cb2f36ac8f9c812f108f1f108c8f9f8faff0811f1f900f108ccfdce0ff30800f508fffffff0f118f",
  "ffffffcfdcd65f747f4f5e774f7f7e6f76f64f54564f565f5f54fecffcd6cf545ecfdfdffffffecfdcf6ff",
  "7456ff547efffcf74f54588f9b8f8f9a8c9fbaafffdaa88ffacaffbeac8f9e888f9affbf9a8eafbaa89f9a",
  "888f9f888f9f88af9aaffffffccfdfe8bffa898f9a811f357f3f37f51f357f9fdff11f355bbfbff51f155f",
  "1f1f5fff15dd9f9dd19ff7511fff513f1ffffffff1ff35599fdddbbffff33f377"]

/-- Packed bitset 15 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask15 : Nat := sunMask% [
  "dffffffbg11/bffefabfffffbffefebffffeg21/efbbffffabffag26/bg112/dfff7effffffd5ff6ef3ffe",
  "f9ffffff7fffff3fffb99g11/dffeffdff7ffbfffaffffffb9fffaffffffbfff6afffffff9fffbfffffcg3",
  "0/cffffcbffff9fffffdfffffbfffffcffffffcffffcg12/1ffff1g11/23fff3ag18/bbg16/bfffbfffff2",
  "afbffaaffffff3bfff7bbffbfbffffbg19/bffeg32/7ff7ffffffffdfffdfffffdfffffff9ff3g11/bdfbg",
  "14/35g11/7dfff79g13/7fff7dffffdffffffd7fff5g10/7fffffff7ffffbg11/dfffffbffffff7fff75ff",
  "fffff7ffffafffbaffffff6fffffffffeeeffffeffffffeg16/effffbbafffafafffffefffaeg42/ddffff",
  "fbffffbffffffbffffcdfffdbbfffeffffffcfffaeedfffeabfffaffffffb9fffaffffff9fffag11/ee7ff",
  "f7ff7ff7f7ffff7fffffffefffff7ff6g17/7ffeffef7eff6f7ffff7g46/af5ffff3ffffa3cffffdfeffef",
  "cdfff4ceffb8ffffbaefffaa7fffb97efffacdffbcg12/dfffag11/eaffff3fffff7f5fff7fffffff9ffff",
  "fffff7fffffffbfffbfffffbfdfffffffffbfffffff9g17/1fff3g13/dfff7dfdff7g11/b3g18/ddffb9ff",
  "fff9g18/bdfffdfdg10/bfff33fffffffdfff3g108/1fff3ff0ff2f6fff6af3ffff8ffffcf3ff6fc4fff0f",
  "8fff8ffffb9ffffff38fff8ffffffbaffaeg12/1g12/afffa3fff78f7ff7ff1ff62f3ffeffbfffcf3ff6ff",
  "1fff1f9fff8g10/ea39ff6g11/efbffffaffffff3fff66fffffff5fff6g113/efffffff3fffafffffffeff",
  "feffffeffafff2fefffffffffafafffag11/7g31/2ffeffffffff4fffff7g11/bfffff6g11/9g17/bfffff",
  "eg11/8g28/afffbff3ff3ffffffff7ffbfcffffff7ffffcfffff9bffffffff3fcfffbfffffff6fffff9bff",
  "bfbbg10/1fffbffffffff7g119/cffeg20/effefecffffedfffdffffefffffffecffefeeg11/eg143/7ff7",
  "f55ff7fffffffdffffdfffffff5fffdg12/ddffff7dff7d7fffffdg17/dffffdg12/"]

/-- Packed bitset 16 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask16 : Nat := sunMask% [
  "g19/bffffag12/bg28/bbg161/dff6ff3ffeg14/3g20/efffff7ffbg10/b9g14/6g49/eg16/dg41/dg12/7",
  "fffbg19/bg27/7fffffbfffffffbg11/bg156/7fff7g13/7fff7g10/7g41/7g229/7ffffff7ff7f7ffff7f",
  "ffffffeg32/ef7fff7f7ffff7g46/ag11/a7fffffdffffffeffff7g12/efffbfffffff7eg26/ag23/7f7ff",
  "f7g98/dg14/b7g55/dg146/7fffff7ff7fffffffffdg23/dg67/1ff67fbffeg18/7g16/ef7fff6g13/bg15",
  "/eg134/bg11/eg11/afff7g29/7g49/7g94/efffffffff3ffffffff7ffbfeg27/7fefffbg20/bg14/bg128",
  "/cffeg25/eeg22/efffeffeg11/eg152/7g12/dfffffff7g26/7g30/dg12/"]

/-- Packed bitset 17 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask17 : Nat := sunMask% [
  "g22/efefffffffffefeg27/eg167/eeffffffbg33/efffff7g13/bffffeg10/6eg17/cg30/effffdg11/dg",
  "36/3ffffdg11/effffbg19/bg41/7bfff7ffffffbg60/7ff7g18/dg73/7fffffffffdfffffff7fff5g10/7",
  "fffffff7g29/7fff75fffffff7ffffeffffeffffffefffffffffeeeffffeg23/effffffafffafeg54/dfff",
  "ffbffffbg29/eg12/bfffeffffffbbfffeffffffbg16/eg130/bfeffffdffffefeffffcfefffdfffffeeff",
  "faefffffffefffeg22/ag11/eeg113/dg47/dg25/dg10/bfffbffffffffdg112/bfffbff0ff2f6fff6ef3f",
  "fffbffffff3ff6fe5fff4fcfffdg12/3ffffdg24/3g12/affff3ffffef7fffffffffef7fffffffffcf7fff",
  "ffdfffdfdfffdg11/e3g22/effffff7ffff6fffffff5fff6g113/efffffff3g11/effffffffeffbfff6g11",
  "/efag15/7g31/2ffeffffffff4fffff7g17/6g11/dg35/9g35/bff3g11/bffffffff7g20/7fffffbg20/bg",
  "14/bg128/dffeg20/effffecfffffdffffffffefffffffefffffeeg11/eg143/7ff7f75ff7g38/dffff7ff",
  "f7d7g28/dg12/"]

/-- Packed bitset 18 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask18 : Nat := sunMask% [
  "dg23/abfffffbffeffbg28/bbffffabffeg139/dg11/dfffefffffffdg33/efffff7g29/6g18/dg30/efff",
  "ffbffffdfffffdg18/effffdg12/1ffff5g12/7fffbg19/bbg16/bfffbfffffbg13/bbfff7ffffffbg24/b",
  "g131/7ffffdg12/7fff7g10/7g37/7fff75fffffff7ffffeg11/efffffffffeg13/eg23/efffffafffffff",
  "ffbg43/ddg10/bg17/bbg10/cfffafffffffabg22/9fffag13/7fff7ff7ff7f7ffff7g13/7ff6g17/7ffef",
  "fef7eff6f7ffff7g46/efdfffffffffbffffffdffffefefffffceffbfffffbfefffafffffbfffffffedffb",
  "dg12/dfffag17/3fffff7f7fff7fffffff9g17/bfffbfffffbfdfffffffffbfffffffbg17/1g17/dffffdg",
  "36/ddffbdfffffdg18/bdfffdfdg10/bfffbg125/3fffff6fffff6ff3fffffffffdfbffeff6fff7f8fffdf",
  "fffbffffffffag11/bffag26/afffffffffdfffffff9fffffbfffffbfffff3fffff3fff7f9fffdg12/7bg2",
  "8/7ffff7fffffff7fff7g121/3g11/eg11/afff7g13/ag15/7g31/2g17/7g11/bfffff6g29/bg53/3g14/b",
  "g20/bffffffff3fffffbg14/bfffffbg14/bg128/dffeg20/effefeefffffdfffdffffefffffffeffffffe",
  "g11/eg143/7ff7f55ff7g12/dg24/ddffff7fff7f7g23/dffffdg12/"]

/-- Packed bitset 19 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask19 : Nat := sunMask% [
  "g24/eg204/dff6ff3g23/dg11/dffefffff7ffbg11/9g14/6g18/eg30/eg53/3ffffbg17/ag47/afbffbg1",
  "9/bffffbg77/dg25/bg14/3g32/7fff7g13/7fff7g18/7g22/bffffff7fff7g13/effffeg16/eefffffeg2",
  "3/effffffefffafag149/7fffffffff7f7g47/7fff7f7ffff7g58/bbfffffdffffffedfffdfeg10/efffbf",
  "fffffffefffbg149/dfdg15/bg29/9g25/dg10/bfffbbg130/7fffff7eg19/5fff4fcfffcg65/ag11/ef7f",
  "ffffffffdfffffff5fff1fdfffcg30/bffffaffffffbffffeg125/efffffff3fffbfffffffeg11/afff2g1",
  "1/afag15/7g49/7g65/9g35/bff3g11/bg35/bg20/bg14/bg128/cffeg25/eefffffdg16/efffefeeg11/e",
  "g148/75ff7g38/dffffffff7f7g28/dg12/"]

/-- Packed bitset 20 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask20 : Nat := sunMask% [
  "d7ff7ff3g11/7ffaf8fffffabffefe3ffffe7ff6g14/bff6ffbffffa3ff2fffffffdfff3g14/7ff3g109/1",
  "ffffcffffffdfffeeffffff9ffffdbfffff7ffffdffffedg10/ee1g10/effffffbffffeffffee7fff6eg11",
  "/d05ff3cffffedg12/9dfffef7ff7fcdfffcbdfffffdff3dffffaffdff7fffffff6fff6cg10/2d1fff3dff",
  "ffac17ff6c7fffbfffffff7bffb7ffffffbbg16/3fffb7ffffbg14/bfff7ffffffbg11/7ffff7ffffbffff",
  "fff75fffcffffffd9ffbef7ffbebafffeb2ff7ff4fff4dcfff5g11/eg12/35ff34fcfffe1ffffcg10/bd98",
  "fffd55ff7dfdg11/7ffffddfffdffffff57fff555ff75f5ff7fffffff7dfffdffffff75fff7fdfffffffff",
  "d7fff75fffffd75ff7fbbffbfffffffe3ffaffbffbeaafffee6ffff6ag11/7fffeffffff2affaffafffe33",
  "ffb7faffff3fffa6g18/45fffff3ff6d55ff7ffffffeeg17/29fffdffffffcfffaffffffffbfffeffffffb",
  "9fffeffffff9fff3dffffac31ff2c33ff3ff3ff676ffff7ffffffabfffea3ff6g14/3ff7fefffee2aff2ff",
  "bfff76eff76bfffff2fff262fff66ffffeefffffffdffbffcffeddfffbfffffbfccfffdefffefcffffcccf",
  "fadffffaeefffaeg11/efcffacffffffcfffaccfffafffffacdeffac13ff3ff3ff6f43ff26ffffff9bfffe",
  "ag10/613ffbffbffaeffffff6bff27fbfffe27ff6effffffafff660ffff6ffffff5fffe6ddfffdffffffdd",
  "g28/ddffbdfdfffdffffff9dffbdffffffbdffbffdffff9ffffd9fffbdfffffffdffbdc1ff7ef1fff7ffff",
  "fff3ffaeffffffeefffff2fff654ff2ff5ff7fffffffeafff7fbfff7fffff7ffffff4fffafffff26ffffbe",
  "ffffff11ff3ff2ff6f49ff2ef3ffff8ffffca2ff6fccfffcf0ff25f1ff2effffff18fff5ffffffbaffaef8",
  "ffffffff350fff35ffffac9affbd11fffcf7fff5fdfffefbffffdbfffcb3ffff51fff451fff5f1fffcffff",
  "ff19g15/4fbfffedffff47ffff6fffffcf1fff4a3fffff2ffef6fff6fffffffaafffff3ff6f73ffffeefff",
  "ff3ff2fefffbf3aff6ffeffff32ffffbfffffefffef3fffbfffffaffeffeff3ffbefffff7fbfffffbffeef",
  "efffef2ffeff3fff6ffffag12/efaffaffbfff7faffbg11/bg11/bff2ffeff3ffbff4ffef51ffafffffefd",
  "bfffff6ffff54ffffd8ffeff3ffffdffffff9ffeffffffff6ffbff8ffff5fffbf7g11/5fffaffbff7ff3ff",
  "fffbffffffffbffbg17/3ff3ff3ff3fffffbg14/3fffffbffffffff7fffffbg11/3f99ff3df9ff7f59ffee",
  "ffffbfbafffebbff6ffffffcdaffadfbff2fcffffffaff2dfbffff2bff2effffff2fff3e0fff2cfffffff8",
  "ff3cfffffffdffedg19/effefeeffffecffedffffefffffffeffffdfeg11/effffffffedefffefffffeffe",
  "ffeffffffff8ffefebffafffffffaag10/c8ffff88fffffbffafefffefefffefffffffacffffbag22/99ff",
  "af55fffff7ff7f55ff7ffffffffdfffdg13/5fffffffffddfffff5dff7dg18/5fff7ddffffdffffff7fff7",
  "f"]

/-- Packed bitset 21 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask21 : Nat := sunMask% [
  "dg23/efffffffffefffffffeg29/afffafffffffdfffbg127/dg11/dfffefffffffdg33/efdg27/efffff6",
  "g13/5g35/efffffbg29/eg17/1g17/7fffbg11/bfffffffbbg16/bfffbfffffbg25/bg45/bff7g11/3ff7f",
  "f7g38/bg31/dfff7g14/7ffffdg24/7g10/7g12/7g16/7fff7ffffffff7ffffbfffbfffffffefffafffffb",
  "fag11/eg39/bfffffffbfffag26/bffefdg29/bbg10/cfffag31/9fffbffffffff9ffef7fff7ff7ff7f7g1",
  "8/7ff7g14/7ff7fffffef7eff6g23/6f7fff6g125/3fffff6f4fff2fffffff9g17/9fffbfffffafffffffe",
  "fffafffffffafff6fffffffafff6f1g15/efdg11/dg29/dffffffdg22/bdffbffdg10/bfffbffffffffdff",
  "ffdfff7ff5g11/3ffaffffffffefffffeffffdffffff5ff7g31/cfffafffff3g17/3ff6ff6fffff2g14/6f",
  "f6ffefffffafffff9ffaffffffff8g11/bffag11/3g14/ag245/effffffffeffbffffffffbg56/2ffeffff",
  "ffff4g17/bfffff6g11/bg17/bg53/3g14/bg20/bffbff3ff3fffffbg14/3fffffbffffffff7fffffbg128",
  "/dffeg20/effefeeg14/eg14/eg11/eg35/affeg25/eaffff8afffffbffffefffefefffefffffffacffffb",
  "ag23/9ffeffffffff7ff7f5fff7g37/dfffff5dff7g19/dfff7fdg17/"]

/-- Packed bitset 22 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask22 : Nat := sunMask% [
  "fffffffbg14/efeffffffbffefeg24/bffeffbffffffffbg155/eeg23/dfffffdg10/eg12/eg11/effffee",
  "ffff7g13/6g30/7ffffedfffffdg17/dg28/7g12/7ffffffffbg62/bfff7g41/dg25/3ff7ff5fff5g34/3d",
  "g34/7dg23/dfffffff7fff5g18/7g12/7fff7g12/7fff75fffffff7ffffffffbfffffffeg10/eeffffeg23",
  "/effffffefffeg11/b7g10/eeg31/dg40/eg12/bfffefffffffbfffeg10/bffffffffbfffeg132/edfffdf",
  "fffeffffffcfefffdffffeeefffeeg11/efdfffdg10/efffffeffffffffeffeeg113/dfffffffdg29/dfff",
  "dfffffdg19/dffbffdg14/bffffffffdffffeffffeg16/aeg60/efffeg23/3ff2ff6f6fff6eg13/3ff6fec",
  "fffcfcfffdg13/8fffdfffffffbffbg13/7g12/affff7ffffef7fffffffffeg11/cf3fffff9fffcfdfffdf",
  "ffffcffffff79g21/efffffefffff6fffffff1fff6g12/6g18/7fffff7fffffeffffffff6fefffff7eff6f",
  "fffffff7g10/efffeg23/befffffffbg11/effffffffeffbfff6g29/7g31/2ffeffffffff4fffff7ffefff",
  "ffeffffffff6fffff4fffffdg17/bffeg11/bff8g35/3g14/bg29/7g20/7fffffbg14/bg128/dffeg25/ee",
  "fffffdffffffffefffffffeffffdfeg11/eg14/eg23/efefffeg19/eg17/efffefefffeg41/effffffff7f",
  "f7f75ff7g43/7dff7dg29/dg12/"]

/-- Packed bitset 23 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask23 : Nat := sunMask% [
  "fffffff7g16/eg11/effffff7f7g21/7g10/eg146/9fcfdffeefff7ffbffbg13/d74f56cfffffff8f9eafd",
  "f57f79f1faffffffb8f9faffffff3fff6ag11/9fff3fefcf9fag12/bffffff6ffffedfffffdfffffff5fff",
  "efbfbfdf7g26/3ffffbffffff36fdfafffbfag18/bffbfeg10/effff7e6fff3fafbffbafbf7f27bf3f7fff",
  "fffbffbfbffffff7ffff7fffffffbffeffff5g23/bfffff77ff5fffdf7f7f7fffdfdfffffff9g17/bfdg25",
  "/77ff3g17/7f7fffffdfffffff7ff7577f775fff7fffffffffbf77g14/bfffbffffff7fff75ffffff73fff",
  "ffffffeffffff6ffffffffdeeeffffcg10/e4g11/efffdffffffafeg14/bg12/eg26/bfbfbfffdffaffbff",
  "fffffffdfdfdfdfffcfffbfae9fffafdfdfef9f9fcffffffbbfbfeffffffbg11/bffffb3ff7fffff56f6g2",
  "1/6feffdeg10/5g11/57f7ff5ffffffffag51/bbeffffcfeffefedffecfeffefffffffefffaafffffffeff",
  "fag31/cffeag111/dfffdfffdfffffffffdfbg27/9f9ffffbbg19/dfdffffffffbfffbbffffffbdfdf9g11",
  "3/bf0f52f61f76afff7fffffffff7f76ff1fd7174fd74fffffbf9fdfbf8fff0g24/3g11/bafdf92ff7faf6",
  "f5f6fffbfafff7fafffffff6ffffecfff8f4f5f4ffffffeef9fafcfdg14/aef9faffffffbffff6ffffff75",
  "fdf4g12/6ff7g17/7fff7fd7f77f5ffffffffeefffffef56f6ff5g41/7fefff7f7f3f3fbfffffffeffffff",
  "f7fffbfff2fffffffffbfafafbg11/3f7g31/2ffe2fffffef4f9a0f7ffeaffffe6fffbfdf6ffeff4fdecf4",
  "fdeffffbfafcfdeefaffe0fffff0fffffff8fffag11/cg11/0fffffffbff3g10/dbffffffff7f7g12/7fff",
  "f7g27/bfbg12/3ffffffff3g119/dfdedg13/efffffeffffecfdedfdfdeffffdffeefffffcfdefecfffdff",
  "ffffeefdg12/effffffffeffeg116/7f77f75f77g20/dfdfdfffffffff5fdfdfdfffdff7d7ffffdg23/dff",
  "ffff7fffff"]

/-- Packed bitset 24 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask24 : Nat := sunMask% [
  "g36/eg41/eg153/eg28/dg11/befffff7ffbfffbfffffffbf9g12/7bg15/7fefff9g26/eg14/dfffffbg32",
  "/3ffffbffffff7ffffefffbfag21/bg18/effff3fafbffbg19/bg27/effff5g23/bg23/dfdg25/bfdg55/d",
  "fffffff7fffdg48/7fff7fffffff77fffffffffeffffffeffffffffdeefffffdg11/cg11/efffdffffffaf",
  "eg14/bg50/ag16/dfffffcg17/efbfffeffffffbbg10/bg17/7ff7fffff57f6g38/dg12/7g13/eg51/bbff",
  "fffdffffffeffffcfeffefffffffefffbffffffffefffeg34/eeg111/dg17/dfbg27/df9g27/dffffffffb",
  "fffbbg11/dg113/bf3ff3f6fff7ag19/3fff9fefffcfffffbg11/0g37/efffd2ff7fbfffffffffbfbfff7g",
  "21/efffdffffffeg23/eefbffffffffbg11/77fff5g12/6ff7g21/7fffffffdffffffffeeffffffffef6g4",
  "4/7fefff7fff3f3fbfffffffeg11/bfffag11/afag15/7g31/6ffe7fffffffff9fff7g13/bg15/efffffff",
  "bfffefdg21/bg35/bff3g10/dbg28/7g27/bfbg12/3ffffffff7g121/dg15/eg10/eefdfffffdffffffffe",
  "eg10/eefffdfffffffefdg21/eg119/7ff7f77ff7g22/dfdfffffffffdfdfffdffffff7d7ffffdg23/dfff",
  "fff7fffff"]

/-- Packed bitset 25 in the quad geo2r08pos x certificate. -/
noncomputable def certificateQuadGeo2R08PosXMask25 : Nat := sunMask% [
  "g24/eg11/eg195/eeg23/dfffffdg10/efffff7f7bfffafffffffbg10/7fff7bg11/9g31/7ffffedfffffd",
  "g46/7g11/7g10/bg41/7g18/7bfff7g70/7ffffffff7fff7g60/7g28/dfffffff7ff7577ff75g42/7ffff5",
  "ffffff77g16/6fffffffffefeg16/7g22/afeg27/eg37/eg18/dfffdffffffedfffefffffffbfffeffffff",
  "fbg160/effffdfeffefefffecfeffefffffffefffeefffffffefffeg31/effeeg131/bg29/dffffbbg19/d",
  "g14/bbfffffffdfff9g113/bf0ff2f69ff6ag13/7ff6ff9fff9f4ff75g17/0g37/afff97ffffaf7fffffff",
  "ffag13/7fffffdfff9f5fff5g11/ag35/6fffffff5fff4g12/6g24/7g16/eeffffffff6feg46/efffffff3",
  "fffbfffffffeg11/bfff2g13/ag15/7g31/2ffeffffffff4ffbff7ffefffffeffffffff6g11/4ffeg17/eg",
  "14/9g35/bff3g11/bffffffff7g14/7g32/bg14/3ffffffff7g119/dffeg20/effffecffeffdffefffffff",
  "eeg10/eeg11/eg23/effeg116/7ff7f75ff7g36/dfdffffffff7d7g28/dffffff7fffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R08PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R08PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R08PosXMask2
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R08PosXMask3
private noncomputable def m5 : Nat := (sunMask% ["g2592/"])
private noncomputable def m6 : Nat := certificateQuadGeo2R08PosXMask4
private noncomputable def m7 : Nat := certificateQuadGeo2R08PosXMask5
private noncomputable def m8 : Nat := certificateQuadGeo2R08PosXMask6
private noncomputable def m9 : Nat := (sunMask% ["g2592/"])
private noncomputable def m10 : Nat := (sunMask% ["g2592/"])
private noncomputable def m11 : Nat := certificateQuadGeo2R08PosXMask7
private noncomputable def m12 : Nat := (sunMask% ["g2592/"])
private noncomputable def m13 : Nat := certificateQuadGeo2R08PosXMask8
private noncomputable def m14 : Nat := certificateQuadGeo2R08PosXMask9
private noncomputable def m15 : Nat := certificateQuadGeo2R08PosXMask10
private noncomputable def m16 : Nat := certificateQuadGeo2R08PosXMask11
private noncomputable def m17 : Nat := certificateQuadGeo2R08PosXMask12
private noncomputable def m18 : Nat := (sunMask% ["g2592/"])
private noncomputable def m19 : Nat := (sunMask% ["g2592/"])
private noncomputable def m20 : Nat := certificateQuadGeo2R08PosXMask13
private noncomputable def m20c0 : Nat := certificateQuadGeo2R08PosXMask14
private noncomputable def m21 : Nat := certificateQuadGeo2R08PosXMask15
private noncomputable def m22 : Nat := certificateQuadGeo2R08PosXMask16
private noncomputable def m23 : Nat := certificateQuadGeo2R08PosXMask17
private noncomputable def m24 : Nat := certificateQuadGeo2R08PosXMask18
private noncomputable def m25 : Nat := certificateQuadGeo2R08PosXMask19
private noncomputable def m26 : Nat := (sunMask% ["g2592/"])
private noncomputable def m27 : Nat := certificateQuadGeo2R08PosXMask20
private noncomputable def m28 : Nat := certificateQuadGeo2R08PosXMask21
private noncomputable def m29 : Nat := (sunMask% ["g2592/"])
private noncomputable def m30 : Nat := (sunMask% ["g2592/"])
private noncomputable def m31 : Nat := certificateQuadGeo2R08PosXMask22
private noncomputable def m32 : Nat := certificateQuadGeo2R08PosXMask23
private noncomputable def m33 : Nat := certificateQuadGeo2R08PosXMask24
private noncomputable def m34 : Nat := (sunMask% ["g2592/"])
private noncomputable def m35 : Nat := certificateQuadGeo2R08PosXMask25
private noncomputable def m36 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 28373, 33545, 50291, 50326, 22305, 95821, 41987, 155307, 163657, 7004, 225598, 50341,
    50364, 196868, 50403, 42334, 63986, 28497, 50495, 25192, 50502, 134219, 184263, 34069, 50741,
    64084, 208754, 189757, 172753, 692, 51008, 50787, 44611, 50713, 50755, 50845, 203949, 70913,
    81396, 50604, 22879, 29408, 28088, 229761, 7793, 81435, 25414, 164052, 127353, 60189, 26383,
    1784, 51046, 120728, 50988, 51269, 51029, 65198, 198264, 91757, 59901, 1004, 18344, 51233,
    51248, 28718, 147528, 50969, 18319, 17734, 194715, 169394, 195341, 230376, 31962, 126834,
    72753, 174436, 50992, 51420, 51174, 51450, 18275, 28726, 51321, 59741, 8091, 60215, 38590,
    18032, 42403, 23197, 24245, 136066, 167220, 50559, 45143, 91704, 51347, 51149, 207076, 51091,
    40996, 113048, 51487, 192263, 50857, 59985, 66141, 45205, 26407, 214769, 51654, 51519, 45666,
    28752, 9146, 188795, 113865, 24220, 51530, 51545, 51552, 52179, 23382, 73360, 51859, 51616,
    51638, 114340, 119354, 51920, 18950, 218671, 19651, 61355, 51978, 125191, 71245, 71163, 60414,
    77181, 46401, 52444, 184480, 52009, 25770, 78845, 115208, 107250, 92033, 52467, 79922, 206027,
    47296, 52111, 8884, 51820, 39906, 51840, 52549, 61070, 163765, 128950, 156622, 51898, 225652,
    86091, 107777, 52800, 87944, 28997, 2542, 87985, 52341, 19455, 54111, 53148, 190280, 60605,
    29749, 127518, 1416, 164369, 86308, 2763, 164288, 209249, 218360, 113828, 52463, 23305,
    180866, 150503, 52089, 34746, 46476, 71185, 19160, 8867, 26027, 46597, 102274, 52137, 78930,
    218376, 3048, 54369, 53727, 54406, 102548, 52250, 53731, 71496, 138497, 109292, 114572, 35464,
    53770, 141332, 52268, 2414, 211288, 66941, 89995, 151049, 52828, 52832, 52867, 53926, 3842,
    52915, 53945, 52273, 99637, 53001, 66574, 52316, 18667, 182292, 53040, 53082, 53098, 85112,
    114253, 54149, 18705, 192634, 19475, 53292, 53317, 53382, 54245, 53435, 53449, 232866, 136370,
    176905, 80078, 88292, 77475, 77065, 53503, 52070, 51731, 51791, 147743, 26045, 79792, 52115,
    216894, 52147, 52522, 54389, 93208, 47474, 35773, 159584, 52736, 136654, 47571, 119750,
    174050, 41461, 53830, 53845, 46253, 53900, 164972, 74285, 195540, 193275, 96845, 53989, 85037,
    196978, 66577, 122001, 43837, 10414, 229288, 88167, 54092, 54133, 54524, 198919, 142013,
    194785, 210993, 54207, 53337, 53395, 115447, 54572, 121687, 43883, 246336, 155371, 45411,
    163731, 195520, 101207, 52757, 52777, 54451, 28980, 109379, 35544, 54502, 90113, 23579, 54326,
    185522, 106835, 54826, 54837, 248157, 246418, 231889, 82813, 54857, 4237, 180301, 54940,
    119424, 210953, 69719, 245609, 138797, 262106, 55015, 55039, 138808, 85250, 256165, 142615,
    130685, 55150, 55158, 169575, 181179, 228890, 230728, 177155, 27138, 119443, 88603, 169586,
    120459, 91094, 55301, 90279, 55321, 42814, 36239, 90334, 152482, 4721, 55349, 221553, 231403,
    55370, 88665, 245262, 142881, 228288, 55395, 103583, 55462, 203026, 152539, 110099, 243906,
    13161, 160144, 130917, 162453, 237656, 55539, 215163, 55577, 217708, 242322, 128658, 264376,
    260210, 55610, 202331, 55641, 194381, 55663, 116371, 244876, 55664, 62530, 27274, 77695,
    227658, 240473, 5110, 55862, 55877, 55897, 67320, 202429, 55925, 55951, 250549, 55958, 162800,
    153079, 263342, 36836, 160901, 99830, 233449, 56079, 67368, 56080, 56118, 156866, 75221,
    143644, 143662, 101357, 56154, 143719, 56163, 56181]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [48339, 260537, 169715, 56255, 234503, 56266, 56277, 191101, 222193, 217166, 223017, 252017,
    116832, 56336, 14165, 56389, 93992, 56410, 227070, 56442, 161124, 56464, 116932, 176341,
    210413, 62711, 111076, 153355, 23734, 247671, 27465, 56566, 56607, 264478, 48668, 14590,
    221748, 191314, 5796, 264973, 196283, 56876, 191335, 264845, 242999, 56953, 56979, 241324,
    228639, 197655, 174857, 63127, 108734, 57082, 244894, 171969, 259581, 57136, 57178, 186497,
    252786, 57194, 24920, 227816, 170014, 174353, 57276, 113005, 249784, 57321, 241362, 243965,
    57370, 57397, 244084, 75931, 214356, 94882, 144616, 57430, 257734, 57529, 49214, 111683,
    243378, 263457, 49356, 29341, 238560, 254606, 148859, 57839, 57840, 33335, 57861, 57888,
    80638, 57932, 57946, 144943, 76260, 173521, 57999, 58009, 58022, 197691, 87204, 105375, 58073,
    260620, 58108, 97416, 58138, 133554, 58159, 76466, 146264, 105511, 58176, 58250, 58286,
    166817, 58298, 58308, 172494, 58367, 206190, 21911, 163590, 58425, 58437, 218259, 248062,
    259103, 264977, 58469, 231016, 159394, 58545, 58576, 58639, 207300, 172557, 166957, 16591,
    259480, 187640, 58694, 58741, 89448, 38302, 192123, 90580, 106372, 223518, 174350, 38393,
    58879, 58883, 58911, 158890, 263377, 58956, 234774, 30818, 163098, 76809, 58981, 218995,
    58998, 220327, 242231, 238515, 59043, 59056, 59078]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [22275, 33945, 22232, 118209, 63801, 22387, 22326, 63749, 63760, 102059, 25056, 70569, 193,
    135885, 29390, 59140, 355, 7090, 28457, 70664, 63840, 172733, 65781, 137412, 59376, 70580,
    59292, 59254, 44327, 27947, 59408, 29369, 65797, 44204, 44316, 59244, 7079, 25369, 173947,
    22432, 64053, 609, 29571, 59466, 40931, 120333, 120504, 7551, 70645, 72861, 42181, 214734,
    170045, 44831, 29196, 197518, 63897, 198193, 71048, 22837, 60028, 108795, 65861, 65884, 22977,
    44740, 136734, 25920, 89693, 29905, 65974, 34185, 106614, 65994, 40471, 40302, 31850, 66007,
    38909, 25904, 31375, 223582, 44894, 60128, 59929, 51229, 59754, 31513, 98164, 25712, 40895,
    65057, 162773, 59971, 65946, 964, 193598, 72921, 25552, 108778, 1256, 66026, 1390, 65963,
    60334, 17360, 60227, 23208, 102485, 60441, 9768, 105985, 3601, 41592, 38564, 68084, 1010,
    72443, 27972, 69019, 7244, 41008, 134173, 24136, 223831, 71147, 162314, 61452, 107765, 32223,
    137864, 60489, 201990, 78105, 170674, 66502, 66127, 52978, 66246, 39133, 106810, 52369, 67114,
    120834, 44948, 45096, 141745, 60256, 22956, 24534, 98973, 25208, 66047, 183768, 125426, 60791,
    155442, 8699, 108876, 119201, 2788, 151595, 84556, 1538, 51725, 121227, 70872, 101055, 38947,
    98254, 185003, 66787, 60976, 42465, 125124, 73525, 73814, 71260, 31582, 68861, 193698, 69539,
    61158, 26714, 134739, 81261, 42509, 41308, 92799, 74011, 183579, 91005, 4004, 159099, 35100,
    97686, 156635, 87466, 73675, 32692, 127954, 41573, 138593, 71690, 65923, 66277, 65852, 163693,
    119360, 51674, 60808, 180119, 64352, 190024, 180551, 180856, 180242, 51680, 216110, 134301,
    45318, 107938, 164430, 71174, 156793, 146817, 108597, 66364, 60956, 149340, 134320, 71452,
    61034, 64460, 19853, 24661, 164498, 190065, 8615, 45561, 32473, 173789, 229803, 46731, 117857,
    114527, 66922, 176868, 115543, 69221, 66944, 147799, 113434, 40102, 125709, 159631, 66995,
    67023, 112526, 3361, 141947, 74298, 197621, 71536, 10267, 164821, 26282, 109434, 201917,
    103055, 85742, 113466, 88146, 107352, 113240, 164651, 93405, 198836, 67071, 67084, 29027,
    47662, 118365, 11785, 93105, 195444, 62256, 160502, 214918, 185649, 109958, 71900, 261949,
    67206, 67222, 55414, 88733, 85806, 13448, 62547, 240579, 32850, 165746, 110771, 67418, 21282,
    21316, 169988, 5592, 67471, 186321, 67497, 94179, 99134, 111359, 189160, 248462, 98077,
    194567, 80545, 68942, 63151, 191470, 98619, 15339, 263324, 224980, 33122, 100106, 201111,
    67676, 15474, 191655, 117486, 105069, 49301, 95006, 70177, 198699, 238610, 63415, 154407,
    155668, 67781, 111932, 124335, 41852, 261824, 70681, 258191, 49982, 27830, 166771, 261094,
    106350, 166884, 133929, 67908, 124658, 159560, 67925, 226279, 154547, 59021]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [6786]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [59096, 59392, 22242, 167144, 65, 168385, 25168, 16974, 22574, 71002, 8421, 164014, 180723, 855,
    160016, 135906, 29697, 8404, 68051, 50384, 69066, 7202, 60294, 68000, 68133, 45682, 34727,
    61174, 137392, 164189, 97547, 59690, 59507, 43515, 59936, 64196, 150027, 35300, 11370, 61881,
    10424, 108803, 18217, 68813, 31490, 128636, 59802, 239186, 64184, 203862, 2808, 19169, 194756,
    51799, 46906, 2363, 64501, 69571, 69642, 167352, 74082, 68192, 62101, 55294, 62475, 145896,
    244318, 254002, 80266, 104210, 178886, 72179, 176377, 254091, 167671, 187282]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [6786]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [197485, 59392, 64957, 25014, 28409, 16918, 22662, 67972, 167144, 217304, 25168, 72654, 198276,
    34001, 16974, 44367, 68451, 65905, 212797, 1352, 98938, 32022, 22927, 23172, 160016, 120827,
    43918, 31446, 65085, 768, 68133, 68624, 63882, 50384, 253, 108803, 69066, 59663, 60003, 45180,
    34259, 8162, 44712, 64196, 68367, 52030, 68185, 32362, 134052, 164189, 102180, 44990, 60294,
    65335, 43515, 69098, 91624, 8479, 119860, 203862, 195211, 26478, 92186, 194756, 64432, 73226,
    69475, 46906, 82366, 73980, 195063, 86757, 141976, 74320, 61881, 87967, 69642, 11606, 113670,
    40174, 147840, 31589, 209654, 156000, 36393, 20752, 145896, 230800, 14961, 114905, 107561,
    176377, 263948, 113683, 254091, 105470, 76460, 182097]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [59100, 59119, 33945, 102059, 59142, 59155, 31434, 22574, 70580, 59392, 59370, 355, 59244,
    70664, 17070, 27947, 44316, 217304, 40252, 59376, 17143, 59301, 168385, 173947, 7079, 59254,
    59408, 31892, 25147, 59466, 16882, 59189, 141263, 31490, 134088, 59852, 44506, 78571, 59507,
    31832, 97547, 65861, 59605, 135906, 29600, 42189, 44890, 40302, 239186, 65057, 29697, 172785,
    8421, 59788, 59971, 599, 7937, 97535, 31850, 66007, 59637, 59663, 128636, 60227, 233194,
    60128, 45155, 45180, 141204, 126816, 23208, 24136, 8404, 23172, 91816, 59929, 964, 1214,
    141745, 86465, 59690, 60278, 203862, 162306, 60963, 136107, 70744, 25901, 7461, 60256, 27972,
    45220, 61280, 18376, 1140, 115288, 81691, 61375, 78363, 164337, 34727, 100843, 168984, 182397,
    8625, 117852, 170674, 194231, 61158, 61759, 180993, 71624, 156633, 167352, 203153, 195054,
    74082, 73453, 10573, 53413, 4069, 134402, 71696, 24291, 76999, 60047, 68813, 44831, 7622,
    44948, 45052, 90705, 60294, 60313, 60320, 60028, 59802, 60345, 64184, 64196, 115326, 190024,
    85684, 71098, 113203, 60441, 51725, 121227, 112385, 107938, 61459, 60889, 9171, 164436, 99415,
    98254, 66787, 60976, 106551, 102231, 71210, 46623, 138564, 107765, 61034, 60489, 41278, 8601,
    175762, 9282, 102309, 46716, 183565, 89859, 151733, 61695, 130276, 47542, 134762, 52784,
    81261, 92888, 61174, 66244, 170752, 92944, 60627, 60644, 61231, 60693, 61244, 93432, 73717,
    65307, 74133, 212941, 62083, 47658, 64116, 45096, 7212, 25959, 79900, 60361, 71147, 60399,
    121805, 51680, 2788, 195470, 157420, 66717, 192310, 45326, 1633, 61433, 98195, 61452, 45682,
    221348, 43547, 185003, 42465, 73525, 19169, 149340, 158990, 217323, 60527, 60538, 47312,
    68861, 235513, 23447, 61660, 61667, 61706, 46906, 65517, 2363, 201774, 80045, 47494, 114527,
    211266, 66454, 73881, 77402, 100481, 47004, 47013, 61813, 61840, 3501, 256244, 39133, 61881,
    54038, 91021, 69642, 61989, 62009, 157470, 167894, 39206, 60613, 61184, 99710, 212430, 256350,
    11641, 71669, 66634, 195594, 32742, 77465, 62101, 32371, 71713, 202073, 114643, 190411,
    147020, 109694, 67127, 264300, 27087, 199019, 262953, 62306, 178543, 260190, 62325, 151323,
    265246, 62355, 13019, 183863, 152546, 69831, 204289, 36393, 231933, 199213, 88733, 177293,
    85806, 248863, 136436, 230468, 62508, 159507, 36669, 62547, 55685, 210296, 216759, 158677,
    47967, 47980, 163510, 62613, 143491, 226375, 21202, 196131, 43767, 56332, 110940, 245347,
    62655, 68732, 246616, 209003, 62688, 254002, 131709, 161215, 123444, 80266, 257790, 240644,
    62755, 104210, 81132, 216553, 75562, 107512, 149646, 188270, 100926, 62995, 252145, 174830,
    178886, 80545, 63151, 63238, 176377, 233654, 15343, 43272, 107016, 107894, 117419, 108514,
    264604, 63321, 139666, 219937, 189419, 220478, 201111, 111625, 246829, 63376, 27645, 197459,
    240780, 57579, 253945, 117486, 211092, 198699, 63417, 183116, 58389, 231657, 182143, 106350,
    218900, 231832, 231006, 133726, 150251, 150263, 63711, 214278, 167671, 133931, 76833, 235831]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [63749, 22242, 118209, 63801, 65, 25064, 63760, 64953, 137412, 63779, 64053, 63840, 50478,
    44204, 40237, 70569, 136254, 164014, 29390, 71002, 193, 50384, 59500, 65347, 63952, 7551,
    227381, 51229, 25168, 135885, 164040, 29186, 63897, 106614, 29369, 223582, 140280, 149846,
    71050, 149230, 31515, 22839, 136734, 25920, 89693, 25712, 108795, 34185, 51193, 118365, 25369,
    164189, 68084, 84595, 72921, 72443, 24534, 8162, 70874, 35300, 64431, 99437, 134320, 8615,
    201990, 80903, 78105, 26714, 134739, 52978, 69354, 159099, 127954, 61260, 32362, 120504,
    38564, 38611, 193598, 25552, 102180, 114281, 44990, 38909, 66026, 1390, 25460, 65955, 157030,
    155442, 84641, 150027, 61376, 219127, 146817, 108597, 2973, 112849, 64460, 31582, 9329, 46731,
    66922, 46979, 11885, 102878, 66127, 105985, 183579, 91005, 103055, 113466, 172996, 10424,
    97686, 102923, 147809, 53157, 138593, 71690, 43858, 29027, 145757, 64636, 109715, 103484,
    42845, 255966, 204339, 13448, 173794, 244358, 116971, 94179, 181669, 189160, 72179, 113816,
    184388, 100106, 225421, 191655, 21684, 105069, 49301, 172163, 172520, 252982, 67908, 124658,
    67925, 226279]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [6794]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [6794]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [44096, 118209, 68781, 44129, 39813, 25064, 76908, 16909, 64053, 64953, 63882, 63840, 149846,
    34001, 22418, 220836, 63760, 120504, 25369, 64963, 29390, 29369, 59272, 65142, 51229, 44204,
    7551, 65347, 50384, 212797, 140280, 31515, 71050, 114281, 235531, 7276, 65084, 8162, 38611,
    22837, 1191, 84595, 108795, 26306, 118365, 18887, 18217, 65315, 51118, 72921, 102180, 160016,
    1182, 1390, 25460, 63897, 77954, 61402, 146817, 99437, 79948, 127854, 78105, 65500, 66902,
    11885, 127954, 61260, 43858, 65161, 164189, 167259, 45105, 44990, 34185, 170045, 126910,
    78413, 136591, 73313, 164404, 73478, 64393, 219127, 24589, 145497, 2973, 64431, 65114, 65232,
    151210, 64432, 64460, 31582, 32171, 136120, 2420, 65606, 77590, 180050, 263437, 230870,
    229523, 255390, 222861, 64716, 80186, 80218, 244358, 94179, 177802, 186608, 113816, 70105,
    212925, 191631, 172163, 251387, 67908, 124658]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [6786]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [59096, 33945, 68781, 118209, 22232, 22387, 22326, 63760, 64953, 25064, 102059, 28054, 63840,
    25168, 68965, 63882, 59140, 59392, 355, 149846, 137408, 34001, 22574, 29390, 25369, 68979,
    7079, 70664, 44204, 59272, 217304, 29369, 27947, 120504, 59254, 64053, 44316, 22432, 212797,
    59189, 50384, 63897, 7551, 8417, 59466, 108795, 65861, 65347, 227381, 42189, 120699, 65142,
    23172, 31515, 29196, 170045, 43515, 29697, 68133, 155720, 40432, 60128, 59929, 164189, 71050,
    22837, 72921, 136734, 59852, 66047, 65057, 60165, 51229, 40302, 31850, 157030, 69203, 7899,
    69066, 60294, 25904, 34185, 31836, 34443, 8162, 162939, 25147, 65946, 66007, 22956, 25552,
    65343, 60313, 45180, 59507, 44506, 68624, 60787, 52369, 44831, 84595, 193598, 102180, 44990,
    59663, 160016, 68000, 1390, 60028, 24136, 69165, 78363, 201147, 175762, 78105, 170674, 66127,
    52978, 61174, 105985, 39133, 61881, 170754, 26306, 127954, 43858, 32362, 118365, 76999, 86033,
    66277, 44948, 72443, 69017, 38909, 25460, 29905, 69171, 125426, 155442, 64196, 73315, 71147,
    179971, 164337, 2788, 84556, 162314, 61402, 2973, 98254, 99437, 214382, 73814, 134320, 107765,
    64460, 26577, 182397, 80903, 61158, 136907, 81261, 66246, 91005, 87967, 10424, 157470, 32180,
    74082, 40174, 67084, 61260, 69376, 67114, 216859, 18217, 70744, 1214, 45096, 2728, 8699,
    160007, 66695, 108876, 60808, 64356, 190024, 180551, 160385, 219127, 45318, 146817, 9171,
    60956, 92186, 73525, 19169, 149340, 194756, 51795, 71452, 64432, 61032, 60489, 213149, 46716,
    172818, 160408, 9329, 25796, 46906, 52710, 211266, 77402, 26282, 69354, 4004, 69642, 64534,
    203153, 60627, 256350, 71690, 35691, 155426, 3659, 77465, 47680, 262953, 138711, 109715,
    69700, 77590, 204219, 82878, 71900, 55294, 261949, 142804, 242929, 69811, 110112, 69829,
    230870, 62475, 83448, 85806, 42845, 247092, 13470, 222861, 55685, 145896, 116420, 158677,
    218839, 239336, 110825, 262448, 43763, 244358, 262474, 67483, 94179, 112699, 189160, 67587,
    5962, 70022, 236300, 176377, 98619, 15343, 94849, 264604, 113816, 70105, 201111, 63376,
    154080, 70154, 57579, 191655, 105069, 49301, 172163, 238610, 85496, 237334, 179421, 58673,
    251387, 63711, 154483, 133931, 67908, 124658, 159560, 67925, 226279, 154547]
private theorem eq13 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (4, 1, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [63749, 22275, 63740, 22350, 25014, 70569, 38539, 63801, 167144, 44327, 22662, 59244, 172733,
    173947, 70639, 42005, 28457, 76908, 70580, 43918, 40471, 22927, 22977, 125019, 59376, 120523,
    59292, 59690, 106614, 88314, 31589, 120333, 120834, 989, 120827, 89693, 22851, 223582, 17360,
    44712, 180242, 201990, 137911, 69539, 88227, 29027, 195444, 134052, 964, 173988, 98164,
    227112, 60866, 134301, 155383, 108597, 52030, 66364, 66787, 60976, 150559, 65232, 71260,
    73226, 8615, 46731, 114527, 68655, 113466, 35100, 121550, 65527, 31084, 113670, 41592, 251788,
    46336, 12885, 263437, 122642, 20752, 88733, 217901, 99134, 111359, 98077, 14961, 191470,
    100106, 254091, 263477, 209528, 176184, 172520, 174333, 106350, 76835]
private theorem eq14 : m13 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, 3, 7) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [30873, 59119, 64963, 39781, 59244, 59370, 76908, 173947, 44161, 70580, 59376, 668, 78571,
    65084, 88314, 1191, 7461, 7212, 134088, 31589, 68440, 60227, 77954, 180242, 51725, 225210,
    60963, 86461, 117853, 65500, 113670, 88227, 46336, 134052, 168385, 107679, 7622, 167259,
    86465, 97547, 59690, 18376, 59802, 239186, 718, 168406, 79900, 91965, 1633, 60441, 112385,
    46434, 66787, 127854, 65232, 160085, 2363, 80045, 47494, 66902, 114527, 100481, 147689, 47013,
    30168, 35102, 64545, 31084, 212430, 195054, 70473, 65307, 46309, 62083, 32742, 134402, 108221,
    152546, 263437, 122642, 36393, 88733, 177293, 62508, 165916, 70517, 161418, 15398, 246829,
    191617, 240780, 211092, 63417, 58389, 176184, 106350]
private theorem eq15 : m13 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, 1, 5) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [59119, 63749, 22275, 65, 70569, 59370, 63801, 167144, 173947, 59244, 28457, 70580, 59376,
    168385, 29571, 22977, 59971, 149230, 97844, 135906, 97547, 59690, 40895, 599, 106614, 964,
    7212, 89693, 223582, 23208, 180242, 51725, 70874, 201990, 137911, 69539, 159099, 68813, 7622,
    31490, 86465, 98164, 25920, 59802, 239186, 60227, 64184, 223831, 203862, 91965, 155383, 60441,
    108597, 2996, 66787, 60976, 31582, 8615, 86461, 46731, 2363, 47494, 114527, 66922, 113466,
    175899, 97686, 29027, 62101, 265246, 183863, 152546, 36393, 88733, 209003, 116971, 99134,
    63151, 191470, 43272, 263324, 184388, 100106, 254091, 240780, 263477, 198699, 63415, 183116,
    172520, 106350]
private theorem eq16 : m13 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, 3, 5) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [30873, 59119, 63749, 6830, 22275, 25014, 63740, 22350, 100715, 16928, 167144, 64963, 76908,
    39781, 97844, 59155, 38539, 44161, 149230, 223582, 43918, 214734, 1191, 28108, 78761, 88314,
    31589, 168385, 120333, 19570, 65923, 964, 173988, 22851, 70721, 44712, 52016, 88227, 127981,
    35726, 164910, 47707, 7622, 33768, 76918, 60866, 1633, 157289, 66364, 65232, 73226, 117853,
    147689, 30168, 159834, 159169, 113670, 109494, 10718, 108221, 122642, 88733, 70832, 104042,
    165916, 70517, 217901, 14961, 15398, 132827, 176184, 84000]
private theorem eq17 : m13 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, 1, 7) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [6786]
private theorem eq18 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (2, -1, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [6794]
private theorem eq19 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (2, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20c0 : List Nat :=
  [44096, 16849, 68781, 64953, 77915, 22574, 59189, 27947, 149846, 16909, 59155, 25064, 168385,
    50384, 70664, 25147, 59301, 63882, 59254, 72652, 81335, 50510, 179937, 72687, 65347, 44506,
    72688, 229761, 50928, 72709, 72745, 78571, 220836, 79709, 173963, 72797, 72459, 22521, 134088,
    158900, 50741, 72812, 28647, 72821, 44576, 38611, 66277, 197518, 72861, 72864, 59788, 18887,
    72761, 28670, 73020, 113032, 66076, 65142, 29697, 172785, 65065, 42089, 70744, 45180, 51420,
    188756, 164165, 91414, 25901, 1191, 1182, 65084, 72937, 72954, 72963, 51450, 216242, 60181,
    25552, 81492, 17870, 118253, 51289, 18275, 170174, 147528, 8091, 126834, 7622, 23172, 59999,
    72921, 129259, 8417, 25232, 73066, 59663, 65335, 60028, 60128, 59929, 64107, 96203, 68000,
    59772, 66007, 44831, 91853, 60213, 60313, 90705, 60414, 99339, 155371, 113332, 61476, 73189,
    71199, 193671, 61006, 160260, 73226, 39906, 149250, 208788, 223597, 160408, 121405, 89859,
    119354, 25971, 121144, 125191, 73296, 164404, 163700, 9146, 45318, 1633, 73174, 8782, 100977,
    46434, 46448, 69440, 79922, 98254, 192347, 45811, 31700, 134270, 9207, 52111, 163106, 52115,
    120425, 61032, 167941, 23382, 60489, 70777, 219101, 52500, 126946, 46716, 96187, 84586,
    151733, 73404, 61585, 90758, 81847, 82257, 10005, 35363, 52757, 2420, 180993, 113942, 54247,
    54280, 61260, 53449, 73279, 118458, 64184, 26405, 77954, 163693, 73315, 204044, 127787, 71098,
    160385, 73756, 162314, 91965, 45772, 73525, 188676, 73795, 65232, 65445, 71452, 34829, 80903,
    46064, 46749, 46102, 212321, 66421, 119896, 52195, 65456, 20050, 71474, 46140, 185300, 87854,
    47445, 115399, 100428, 86688, 81234, 136120, 61158, 73616, 179746, 73868, 26728, 86728, 69317,
    73900, 136907, 47004, 93257, 35043, 47128, 96756, 82381, 92830, 31739, 74298, 93293, 71579,
    54097, 149470, 73659, 60605, 159163, 260806, 73664, 73453, 71226, 28602, 47169, 73465, 74133,
    43858, 66632, 43883, 84785, 126910, 25959, 207371, 64196, 60361, 160007, 66695, 73478, 71163,
    10875, 66098, 213149, 86633, 60545, 69290, 46828, 73606, 69513, 73829, 142293, 9455, 32513,
    46906, 65500, 66902, 66452, 178372, 73881, 96667, 119758, 73921, 46234, 53838, 42521, 30081,
    192435, 69609, 190104, 73984, 141976, 68185, 74047, 102939, 32180, 19475, 54207, 152120,
    88024, 3551, 53369, 47201, 93432, 73717, 46309, 121687, 108221, 164283, 8699, 51859, 92382,
    114997, 107777, 74253, 61759, 130276, 73980, 3387, 39067, 74320, 99710, 62083, 74377, 218690,
    62118, 74389, 74406, 263855, 170802, 74437, 54666, 85156, 257880, 62197, 74508, 74534, 152210,
    248284, 160483, 202073, 74618, 62256, 74649, 27087, 62303, 190456, 64671, 71805, 192695,
    210955, 142552, 238925, 251662, 230870, 181341, 130904, 74810, 130917, 83307, 55577, 74876,
    116361, 13370, 128658, 74905, 42845, 13470, 74940, 55664, 27274, 122816, 39475, 254529,
    140658, 74974, 74981, 221618, 173238, 27328, 75014, 192839, 113990, 20933, 20951, 110465,
    229181, 226443, 194958, 119615, 253393, 116609, 75119, 79271, 75123, 114756, 163510, 197044,
    193170, 80168, 239012, 55862, 153069, 218821, 218839, 67312, 101287, 222935, 70832, 186126,
    214691, 227672, 56045, 251448, 186172, 48266, 56071, 209842, 231100, 75210, 180372, 110799,
    202461, 115014, 56434, 256231, 70517, 65691, 14311, 209003, 247953, 257581, 75311, 75327,
    140811, 14350, 186290, 256410, 139358, 199448]
private theorem eq20c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1)
  c20c0 = m20c0 := by decide +kernel
private noncomputable def c20c450 : List Nat :=
  [27454, 111076, 214555, 161248, 32967, 75349, 77732, 48428, 262474, 146732, 179063, 253166,
    75420, 259049, 27465, 62736, 56566, 249596, 128209, 224816, 161350, 230515, 194138, 227043,
    48707, 62810, 201067, 202534, 62847, 147374, 186401, 245367, 239997, 62886, 146068, 75493,
    140861, 131958, 62947, 202546, 144261, 220385, 75514, 75525, 244407, 253931, 75562, 75577,
    166097, 256946, 182699, 48874, 41645, 75609, 56921, 75621, 204959, 48921, 161501, 56989,
    104532, 75657, 5992, 163244, 196327, 202623, 258722, 256673, 15119, 211785, 75706, 123698,
    97195, 214348, 230563, 237950, 171950, 75775, 225368, 75850, 264586, 264604, 57370, 201607,
    75914, 208392, 244084, 94882, 161703, 70105, 132827, 33155, 94930, 75981, 212925, 200530,
    76010, 256499, 248027, 216990, 191588, 216730, 197469, 76051, 240780, 57579, 70177, 263457,
    29341, 233783, 254098, 15711, 172193, 33268, 88977, 136692, 76133, 76150, 226109, 76169,
    188197, 140034, 63516, 236161, 162654, 133329, 80638, 238116, 49713, 77847, 221185, 215566,
    76268, 76297, 263645, 196640, 76310, 76335, 230977, 264718, 105421, 159727, 76390, 230274,
    76409, 105470, 101912, 49953, 191930, 76460, 259940, 58159, 128523, 252957, 235803, 253969,
    253659, 231006, 128547, 166957, 76559, 187159, 223518, 214278, 58784, 124568, 76678, 141174,
    91476, 158882, 63712, 76783, 218937, 76833, 16784, 59056]
private theorem eq20c450 : m20c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1)
  c20c450 = m20 := by decide +kernel
private theorem eq20 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1) (c20c0
  ++ c20c450) = m20 := (fastChain eq20c0 eq20c450)
private noncomputable def c21 : List Nat :=
  [59100, 6861, 33545, 39781, 63740, 100715, 22350, 63764, 95821, 7004, 64963, 33598, 17332,
    44276, 44161, 63986, 16928, 67995, 167812, 225598, 78196, 64053, 50326, 76886, 212797, 38539,
    59343, 28168, 50364, 76908, 44316, 167165, 41987, 42044, 42334, 34001, 98116, 217304, 25369,
    22305, 196868, 170045, 179111, 24245, 22418, 134219, 95857, 59593, 69025, 25283, 70339, 65198,
    65315, 18032, 63897, 42024, 70721, 51029, 51203, 112836, 69004, 51149, 207076, 18217, 86033,
    70322, 23197, 76918, 31836, 180193, 8162, 78761, 78774, 188743, 59893, 31982, 69171, 162939,
    1214, 173988, 119682, 210797, 59852, 76931, 69203, 31850, 50403, 51487, 19570, 66141, 50559,
    18344, 174436, 33768, 208754, 235531, 189188, 136107, 31589, 167259, 192263, 40996, 60758,
    102180, 45143, 160016, 1286, 91704, 78886, 65372, 61402, 45833, 1747, 125123, 19902, 87802,
    129639, 53637, 77290, 205565, 53657, 117853, 46922, 54122, 192634, 70473, 121618, 88314,
    60047, 79712, 22837, 7793, 69017, 38909, 77123, 84805, 41008, 7899, 60345, 51638, 189902,
    125172, 76950, 164337, 157432, 157253, 52463, 145497, 107274, 47283, 26027, 147722, 79792,
    35000, 64432, 23371, 107765, 78938, 175762, 42665, 114494, 61628, 192535, 77305, 53686, 53731,
    2414, 147689, 20390, 198760, 190280, 134804, 88227, 119026, 195594, 246336, 164189, 1004,
    7212, 60294, 18456, 69408, 157227, 60373, 60808, 190002, 209249, 2788, 218360, 77181, 52444,
    81173, 225210, 24220, 115208, 77065, 52016, 189868, 79948, 156767, 164548, 149340, 51791,
    142136, 147743, 163731, 46597, 77103, 160085, 61070, 32171, 19954, 176850, 155502, 194738,
    61104, 201774, 47474, 211266, 77402, 26906, 32322, 60627, 67044, 10573, 183587, 35691, 35221,
    38870, 246391, 241971, 82733, 235720, 265459, 35970, 204219, 77612, 82878, 141460, 122642,
    209364, 71962, 110161, 236779, 77663, 55539, 217673, 157797, 264376, 246527, 194381, 64716,
    247612, 176014, 55801, 245347, 165916, 14266, 79360, 56491, 251551, 217169, 212853, 67483,
    219719, 94179, 80326, 256664, 62873, 232779, 205856, 154885, 63039, 56893, 67587, 174830,
    111364, 233051, 70022, 144547, 57321, 15398, 57356, 57376, 70092, 219937, 57430, 262265,
    33136, 49214, 225028, 191617, 218061, 70548, 89019, 168257, 156236, 57999, 159394, 251387,
    154483, 151518]
private theorem eq21 : m20 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (4, -1, 3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [64941, 16871, 42305, 25014, 27931, 6830, 22232, 22326, 22387, 16956, 59140, 102059, 59272,
    118209, 77920, 155307, 68979, 68965, 17494, 28486, 7862, 84326, 18319, 44712, 51229, 52369,
    26314, 50341, 78665, 65946, 17579, 44960, 25904, 120827, 28108, 68133, 25796, 113670, 109494,
    102601, 108147, 216859, 38590, 136734, 22956, 114312, 86308, 45666, 84842, 52549, 162765,
    138418, 119740, 78105, 81261, 18742, 53337, 35726, 164910, 47669, 155509, 85806, 116371,
    93508, 81084, 70154, 63417, 147234, 87204, 159737, 159560, 263377]
private theorem eq22 : m21 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, -1, 7) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [16871, 42305, 27931, 24005, 126893, 59234, 25037, 16956, 146643, 59368, 7053, 50341, 31892,
    78304, 33995, 41077, 64267, 81370, 28486, 77920, 34562, 45155, 59583, 31374, 7591, 44960,
    45096, 81449, 7862, 207244, 172879, 1678, 207402, 87762, 235513, 78067, 11147, 65161, 38590,
    7978, 168800, 44917, 96226, 72900, 59546, 233163, 41200, 149291, 85684, 175046, 174607, 23315,
    70361, 46476, 125295, 52137, 158990, 45551, 173789, 184817, 68398, 30035, 185362, 35395,
    129666, 66471, 134590, 93361, 152107, 88327, 114636, 190390, 254787, 229523, 83233, 237656,
    88735, 260920, 110290, 39456, 106936, 80134, 171388, 226806, 70138, 57487, 246829, 63417,
    158358, 238515, 87379]
private theorem eq23 : m21 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, -3, 5) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [64941, 16871, 102059, 118209, 59368, 59234, 59272, 146643, 68965, 31892, 78304, 164040, 50787,
    230376, 26306, 18319, 45105, 45096, 50604, 52369, 7276, 233163, 81691, 70361, 34746, 207402,
    172818, 235513, 78105, 93208, 60644, 164910, 216859, 50341, 40848, 51335, 38590, 84595, 45052,
    34562, 45155, 44917, 96226, 59546, 718, 168406, 115334, 86308, 149291, 146817, 168984, 52137,
    79957, 52549, 173789, 51898, 52630, 119740, 65513, 35395, 66471, 134590, 136654, 100481,
    81261, 47013, 194785, 214755, 60666, 195054, 23579, 53337, 4069, 32742, 118365, 65606, 101864,
    69829, 36393, 237656, 79200, 88733, 85806, 171313, 80134, 81084, 194985, 240744, 70138,
    246829, 70154, 265417, 63417, 162114, 159560, 263377]
private theorem eq24 : m21 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, -1, 5) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [42309, 27931, 22232, 22326, 6830, 126893, 68979, 25037, 16956, 189694, 31247, 59368, 78281,
    95943, 146643, 44257, 7053, 59272, 78304, 84326, 7887, 45015, 51123, 41077, 31892, 65016,
    17043, 34562, 31374, 52369, 26314, 78665, 38602, 81481, 120827, 81449, 22851, 7862, 156580,
    28108, 172879, 1678, 207402, 11147, 30224, 152107, 216859, 40848, 44960, 168800, 25904, 78188,
    114312, 51944, 86308, 180119, 149291, 85684, 45666, 174607, 23315, 84842, 86425, 45551, 25798,
    184817, 167990, 52632, 185362, 35783, 66471, 182476, 60644, 119064, 54303, 164910, 101864,
    190390, 155509, 152345, 146471, 254787, 83233, 110290, 178652, 80134, 171388, 47865, 81084,
    176347, 137201, 70154, 265417, 223300, 63417, 159737, 158358]
private theorem eq25 : m21 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, -3, 7) (0, 1, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [6794]
private theorem eq26 : m20 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (4, -3, 1) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [59100, 16871, 6861, 64963, 16942, 155307, 16882, 50326, 78304, 167812, 59234, 67995, 59368,
    79686, 50364, 41987, 44316, 217304, 167688, 31892, 50447, 50341, 28497, 59343, 146643, 42334,
    189636, 59376, 50403, 22418, 31434, 22305, 134183, 7978, 208754, 50787, 50604, 31832, 235531,
    59852, 45155, 81370, 182929, 213124, 59593, 69025, 78774, 84418, 59546, 24245, 51269, 51029,
    59893, 64267, 1784, 59583, 31941, 8162, 22999, 51487, 25393, 25544, 45143, 207076, 233163,
    24194, 18344, 97547, 60320, 126816, 8404, 65372, 207244, 18032, 51149, 79756, 44960, 51118,
    34562, 44917, 7221, 60294, 60787, 81691, 78938, 158990, 50969, 1004, 45105, 45052, 60256,
    45220, 61280, 78624, 1140, 79875, 79900, 79765, 145497, 45740, 194215, 60963, 125123, 107765,
    208815, 78104, 46922, 46223, 101207, 2414, 24737, 64545, 60666, 176260, 138284, 54221, 47628,
    29749, 35221, 195594, 32742, 77465, 176905, 65161, 184699, 76999, 60047, 79712, 38590, 192263,
    66141, 1214, 45205, 18376, 96226, 141204, 91704, 51638, 79871, 31536, 136591, 149291, 85684,
    51680, 164337, 1527, 1538, 137999, 77181, 52434, 70858, 61402, 172861, 1622, 188795, 45337,
    115208, 170305, 92033, 99437, 46476, 79948, 60976, 45894, 79792, 102274, 60507, 99259, 18637,
    170490, 79957, 45523, 235513, 173789, 32171, 19902, 61564, 114480, 77284, 164756, 11111,
    150062, 3746, 195520, 147689, 160420, 54092, 18705, 90777, 210993, 214755, 23579, 158594,
    35691, 102968, 112449, 39271, 46336, 68400, 45096, 7212, 89875, 125443, 51493, 60373, 60808,
    209249, 77187, 203862, 51991, 19042, 61433, 51725, 221348, 25791, 53503, 73785, 46535, 47283,
    168984, 26045, 64432, 138564, 51832, 45478, 46041, 189278, 46698, 47312, 81640, 68861, 52549,
    61070, 189995, 80009, 29812, 46784, 64465, 134381, 115681, 54345, 194738, 137630, 205565,
    53657, 101166, 53686, 53698, 216072, 84955, 65517, 52710, 35395, 47474, 80041, 35773, 211266,
    52750, 66471, 134590, 77402, 100481, 211288, 47013, 93361, 195054, 74082, 53282, 10573, 71669,
    138251, 78126, 157492, 2609, 81117, 38870, 54326, 65606, 71713, 88327, 114636, 246391, 228220,
    82733, 20558, 217566, 109670, 229078, 79126, 88411, 264300, 246418, 242005, 260190, 77590,
    62325, 185757, 13163, 65641, 36393, 209364, 229523, 199213, 203238, 237656, 55539, 79200,
    88733, 23658, 126174, 209379, 126186, 4909, 264376, 246527, 74950, 62547, 55685, 171313,
    106936, 80134, 139143, 131133, 230892, 209424, 245347, 62655, 183423, 176341, 212975, 48387,
    80230, 23734, 219719, 14590, 107512, 189624, 246038, 33027, 67535, 243739, 264973, 56893,
    80515, 242999, 252145, 178886, 80570, 163223, 226806, 80595, 194985, 15398, 186608, 75856,
    246775, 57420, 219937, 189419, 233721, 240744, 104939, 70138, 57487, 39539, 113723, 246829,
    128421, 191631, 253945, 191689, 63417, 151471, 177947, 80618, 218088, 15752, 89023, 254606,
    159352, 168257, 173863, 245519, 15985, 87195, 208648, 23933, 172602, 16619, 58704, 58768,
    210774, 173922, 89512, 167671, 133931, 58940, 198650, 33508, 238515, 162713, 238327]
private theorem eq27 : m20 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (4, -1, 1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private noncomputable def c28 : List Nat :=
  [20, 39781, 33545, 39813, 44129, 7004, 59272, 163657, 34001, 95821, 63986, 17332, 225598, 64053,
    59466, 51008, 63764, 212797, 42044, 102059, 76886, 167165, 76908, 65198, 78761, 28168, 134219,
    179111, 196868, 25369, 80732, 70322, 65315, 188669, 59507, 68440, 230376, 31850, 18319, 86033,
    167259, 81435, 25283, 70473, 88314, 164189, 26383, 31515, 17734, 102180, 160016, 23197, 60278,
    41008, 78886, 170045, 60345, 115334, 190024, 34746, 175762, 160085, 117853, 93212, 77385,
    136654, 54122, 192634, 190280, 18217, 68813, 7461, 84595, 60758, 210797, 63897, 103015,
    151970, 86308, 2788, 61378, 157432, 175046, 9171, 52070, 47296, 106551, 26021, 73353, 216894,
    66189, 77103, 182397, 170393, 42665, 52268, 52800, 212430, 180050, 69831, 236779, 136436,
    194381, 64716, 240473, 14266, 79360, 94179, 174830, 177802, 113816, 262265, 49214, 265417,
    198699, 169366, 186866, 162674, 251387, 151518]
private theorem eq28 : m27 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, -1, 3) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [6786]
private theorem eq29 : m27 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, -3, 1) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [6786]
private theorem eq30 : m27 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, -1, 1) (0, 1, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [42305, 40410, 39781, 25037, 24005, 7004, 63764, 95821, 78196, 72379, 34001, 40982, 17332,
    28168, 78329, 126893, 149830, 44374, 76886, 31413, 17218, 97624, 196868, 134219, 141796,
    95857, 179111, 78761, 44276, 40281, 31374, 668, 42026, 170045, 167165, 7862, 80732, 225598,
    70322, 28486, 86047, 65315, 76918, 120868, 81449, 72900, 210797, 25283, 59821, 70473, 212797,
    78740, 18217, 167259, 29486, 23197, 77123, 31850, 60345, 103015, 66656, 125172, 52463, 1678,
    174607, 87762, 87802, 19954, 78067, 117853, 46955, 134594, 54122, 190280, 121618, 42044,
    40528, 81435, 120850, 69017, 60758, 188669, 160016, 1286, 174436, 41008, 22763, 78886, 31982,
    184453, 157432, 175046, 81173, 23315, 136083, 219157, 147722, 151204, 77103, 160085, 42665,
    184817, 129639, 217430, 53637, 78051, 68398, 61628, 77264, 185362, 46839, 77305, 77385, 25867,
    129666, 192634, 32322, 78869, 152107, 142037, 82083, 173217, 4145, 77612, 148107, 110161,
    236779, 194912, 77663, 217673, 263001, 110290, 39456, 64716, 171388, 206622, 14266, 79364,
    251551, 217169, 261721, 117192, 233051, 189336, 57321, 157019, 211974, 153948, 85370, 251387,
    87379, 151518]
private theorem eq31 : m27 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, -3, 3) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [27931, 6861, 63740, 39781, 25037, 100715, 22350, 42309, 63764, 64963, 6996, 126893, 31413,
    40281, 76886, 16928, 67995, 78554, 7053, 50364, 17332, 78281, 63921, 78196, 31892, 78304,
    65016, 42334, 31247, 41987, 189636, 167165, 65793, 28168, 217304, 59368, 59343, 212797,
    146643, 98116, 34001, 124885, 33995, 22418, 102107, 78665, 42044, 59585, 17494, 63897, 179111,
    561, 127353, 192263, 42024, 25414, 170045, 78901, 86033, 70332, 91704, 69025, 25283, 768,
    207352, 41077, 76918, 81449, 84805, 72900, 210797, 31374, 141774, 7887, 8162, 78774, 184722,
    51487, 173988, 69017, 106615, 7862, 51149, 207076, 105874, 78761, 84422, 65325, 168800,
    120868, 7591, 59893, 29541, 19570, 64267, 44960, 120850, 65852, 81650, 23197, 1286, 174436,
    141206, 22763, 78886, 156580, 207244, 233163, 43612, 38801, 173789, 53637, 11525, 182476,
    78736, 40528, 44906, 24520, 38899, 78624, 77123, 25460, 187689, 65372, 164337, 77181, 158524,
    176695, 1678, 125295, 47283, 78938, 81640, 87802, 129639, 114494, 53657, 117853, 46922,
    213294, 119026, 96946, 31589, 38602, 79712, 45132, 87417, 29486, 7212, 7221, 33768, 1140,
    188743, 51638, 117707, 125443, 51944, 189902, 78352, 51493, 209249, 149291, 85684, 175046,
    61433, 107274, 80844, 136111, 19717, 142136, 147722, 163731, 71210, 52483, 35000, 64432,
    180823, 87772, 45523, 235513, 78051, 68398, 52632, 78067, 61104, 77305, 11147, 3194, 46955,
    134594, 2414, 147689, 174712, 145593, 90007, 46259, 54122, 74049, 32322, 78869, 54211, 88291,
    108082, 87488, 17579, 7793, 1256, 18456, 114312, 125172, 60808, 218360, 52434, 157432, 187818,
    175289, 32081, 158541, 170285, 60441, 174607, 192325, 23315, 78915, 52089, 79948, 156767,
    164540, 150559, 164548, 107730, 149340, 45444, 207402, 138564, 168038, 86425, 160085, 137485,
    170490, 197454, 40070, 61070, 184817, 176850, 88074, 185362, 89897, 10982, 46839, 149410,
    78988, 78853, 35440, 11167, 2369, 129666, 66471, 226628, 88105, 82367, 115566, 179538, 162353,
    164980, 87910, 3842, 145669, 26771, 119915, 195063, 29271, 234849, 152067, 198760, 18757,
    30224, 70473, 99741, 158598, 152107, 86124, 2649, 126995, 74176, 129799, 88327, 79094, 246387,
    241971, 190390, 88463, 242005, 152345, 77574, 146471, 77612, 79178, 71962, 110161, 255894,
    229523, 162453, 203238, 77663, 217673, 88735, 91178, 90416, 260920, 246527, 110290, 13576,
    116462, 80134, 201376, 177423, 233425, 228384, 157974, 260516, 196039, 251501, 160984, 5351,
    186248, 262075, 48382, 245357, 165916, 14266, 79364, 153321, 56491, 251551, 217169, 256664,
    220446, 62862, 62873, 101390, 5796, 260302, 114885, 75790, 166334, 15398, 189419, 153948,
    63417, 222384, 77786, 28338, 31162, 21787, 90555, 50010, 79436, 24967, 251387, 156285, 89461,
    158358, 84096]
private theorem eq32 : m20 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (4, -3, 3) (0, 1, 1) c32 =
  m32 := by decide +kernel
private noncomputable def c33 : List Nat :=
  [79449, 167812, 95817, 6830, 6877, 189694, 31230, 6960, 16956, 44276, 44316, 25190, 18080,
    64053, 30886, 85831, 85675, 108837, 25369, 84620, 91570, 176638, 45015, 18032, 102180, 22851,
    207342, 84326, 70721, 189188, 230377, 44740, 63986, 196868, 65833, 60203, 120763, 18344,
    45143, 119682, 90875, 28108, 31850, 79792, 101079, 25798, 96845, 121618, 40848, 18217, 1214,
    50559, 60758, 160016, 51203, 175026, 30908, 69408, 190002, 2788, 45666, 184955, 120951, 9776,
    158990, 84851, 158998, 192535, 194738, 205565, 47474, 147798, 159631, 53900, 28980, 3345,
    35544, 20390, 195076, 52369, 164910, 130158, 70797, 82733, 245197, 155509, 254787, 83416,
    116411, 139093, 67368, 56118, 166302, 221780, 70092, 246829, 223300, 95428]
private theorem eq33 : m32 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, -5, 7) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat := [6794]
private theorem eq34 : m32 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, -7, 5) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [59100, 167812, 40410, 16956, 24005, 50341, 44276, 30886, 50326, 17218, 24245, 44374, 187755,
    78623, 102180, 81370, 126816, 51029, 236651, 196868, 40996, 1214, 45098, 119682, 70721, 46698,
    208815, 19902, 184548, 18217, 34562, 45155, 235531, 44804, 51203, 66656, 136083, 79792,
    100450, 61628, 205565, 65161, 164189, 60203, 7978, 25544, 96226, 59546, 69408, 157231, 60373,
    46476, 158990, 79596, 194738, 35395, 47474, 246363, 92689, 159604, 93361, 138284, 195594,
    82733, 260190, 148107, 254787, 62655, 207146, 80326, 144547, 70092, 161798, 172602, 173922,
    198650]
private theorem eq35 : m32 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, -5, 5) (0, 1, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat := [6794]
private theorem eq36 : m32 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (8, -7, 7) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,7,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,5,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,7,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,5,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (4,0,4) (4,3,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,3,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,1,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,3,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,1,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (4,0,4) (4,1,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 17 23 dirs17 dirs23 (4,0,4) (4,3,1) (0,1,1) R08.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done14 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,3,7) (0,1,1) R08.union m13 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,1,5) (0,1,1) R08.union m13 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,3,5) (0,1,1) R08.union m13 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,1,7) (0,1,1) R08.union m13 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done13 : Certified 17 23 dirs17 dirs23 (4,0,4) (4,1,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done1 : Certified 17 23 dirs17 dirs23 (4,0,4) (2,1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done13
private theorem done18 : Certified 17 23 dirs17 dirs23 (4,0,4) (2,-1,-1) (0,1,1) R08.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (4,0,4) (2,1,-1) (0,1,1) R08.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done22 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,-1,7) (0,1,1) R08.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,-3,5) (0,1,1) R08.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,-1,5) (0,1,1) R08.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,-3,7) (0,1,1) R08.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 23 dirs17 dirs23 (4,0,4) (4,-1,3) (0,1,1) R08.union m20 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done26 : Certified 17 23 dirs17 dirs23 (4,0,4) (4,-3,1) (0,1,1) R08.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done28 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,-1,3) (0,1,1) R08.union m27 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,-3,1) (0,1,1) R08.union m27 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,-1,1) (0,1,1) R08.union m27 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,-3,3) (0,1,1) R08.union m27 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done27 : Certified 17 23 dirs17 dirs23 (4,0,4) (4,-1,1) (0,1,1) R08.union m20 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done30 done31
private theorem done33 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,-5,7) (0,1,1) R08.union m32 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,-7,5) (0,1,1) R08.union m32 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,-5,5) (0,1,1) R08.union m32 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (4,0,4) (8,-7,7) (0,1,1) R08.union m32 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done32 : Certified 17 23 dirs17 dirs23 (4,0,4) (4,-3,3) (0,1,1) R08.union m20 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq32 done33 done34
    done35 done36
private theorem done20 : Certified 17 23 dirs17 dirs23 (4,0,4) (2,-1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done26
    done27 done32
private theorem done0 : Certified 17 23 dirs17 dirs23 (4,0,4) (1,0,0) (0,1,1) R08.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done20

theorem complete : Certified 17 23 dirs17 dirs23 (4,0,4) (1,0,0) (0,1,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo2.R08.PosX

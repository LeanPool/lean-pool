/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R08Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R08.NegX
/-- Packed bitset 0 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask0 : Nat := sunMask% [
  "ffffffcf1010409f00445444485040ffffff7f1191d53111501060ffffff5153f946f006ef7667c030f2ff",
  "ffff481cf548f000767e66g12/44dfff545f5f08ff5fffffff5d5fdfffffff005f5fffffff115f9f46ff5f",
  "667f7f807fffffffff001fff08ff1fccdfffffffff66f22f0ffe0f44f44f0af0ffffffff91f9ff01ff8f80",
  "f04fffffff11f19f02f10fffffffd5f55fffffff00fa0f08f00f66f66g115/22b000639c02665444aad8f8",
  "ffffff7755f5675445aa9fc8ffffff3315d122f083f6f66fa2b000ffffff2218012af0006fd445g114/263",
  "223869c014f54471df351ffffff5555d70f1001259061ffffff1d1191f6f223e67f67847001ffffff04384",
  "50df021445445g116/baba7fbe326f767e2f73f2ffffffbfbbfb6f72322f3272ffffffff33b36ff676ef76",
  "f6bf3333ffffff6f3ab32ff2326f7f77ffffff5ff55f19ff195df55d1df159ffffff59f19919f91ff9fd59",
  "ffffff19f19dffffff7ff77f99f119ffffff1ff91919f3f95df55dffffff40542c0f9ce0fd557d085f73ff",
  "ffff999db9911531081460ffffff1115f502f4f2677f6689bca8g18/465665ffffffa6332226bf226677e6",
  "3e7362fffffff73fb7a73f22263362g12/66f322667766a63322ffffffa63baf2efff2667766ffffff1010",
  "00109c00745446195151ffffff11119f1f13111f5040fffffff115ff32f002767f66b23222ffffff901a1f",
  "9fff1054d444ffffff66f6764ffc5164f45448f054ffffffd1f1f343f09050f050ffffff51f191ffffff66",
  "f676c0f010ffffff40f911ffffffccfcfcffffff4c744446dc44445464g12/5555f5455444g12/5d55d5ff",
  "fe46667766e4f444ffffff575d754efc44465444ffffff00500f04be0f44544f08f04fffffff11199f0110",
  "8f11115fffffff11f1g14/80300fffffff0038ff08f00fcfddcfffffff08300f08bc0f6c744f08704fffff",
  "ffddffdf5d755g19/aaf22f7f777f88b00fffffff6c7ccg19/003f0055dd554c5564g12/151191011f0000",
  "1850g12/8aff8e667666803020g12/08f00066f666ffffff041f40009c805555d52e72f2ffffff1719d103",
  "10008898c8ffffff3333b3caff8a6f7666803400ffffff00180908ff10445c44ffffff201088a09c0ff454",
  "4c28504fffffffbf999963100820584fffffff3511b926f00aeefeeea87008ffffff28180928f0086f5ccd",
  "ffffff44564444dc44ccdfcc4c544g13/4554444f5444ffffff5d55d546f44e677666c474c4ffffff44df4",
  "5cdf444447444ffffff019120f1bd20cdddec19d168ffffff11b1b10191208999f8fffffff191f103f1a2f",
  "7f76f81f120ffffff219b212bf32255dd64ffffffccd8882afea2fc5664085440ffffff195991495080195",
  "159ffffff5d55d78afc8a6e766688704fffffff885805f8f0006c564fffffffc29f10469f526eff76ffdf5",
  "8ffffff539f91fffffff29f78ffffff5b9ff342fff266ff76e6bf10ffffffcabf99cfff10g13/0103022fe",
  "32465454085050ffffff1511d10110120f9050ffffff11119102f012effefe803814ffffff041819aafaba",
  "777777ffffff2f14854fdc054f544c0f7044ffffff9f9d9d4f100c1f1464ffffff3f11b51ff0076f76668f",
  "3004ffffff0f18854ff00c4f5446ffffff2f332affff004f74442f78c1ffffff9fb9f94f38480f30f0ffff",
  "ff1f3191fff0237f76668f30f0ffffff2f3af30ff0404f7444ffffff13971722be2246d4442af6f2ffffff",
  "139591ffffff029c48ffffff7ff7ff02f4226fff6682b480ffffff8afc8f1fff1146f444g114/04302004b",
  "c20445f644c54f4ffffff1511b1451030g12/1533b5ffffff677666ef7464ffffff449aa1fef22f445464"]

/-- Packed bitset 1 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask1 : Nat := sunMask% [
  "ffffff4f1010409f00445444485040ffffff5f1191513111501060ffffff5113f142f0026f7667c030f2ff",
  "ffff4018f148f000767666g12/44dfff545f5f08ff5fffffff555fdfffffff001f5fffffff111f9f46ff5f",
  "667f7f803fffffffff001fff08ff1fccdfffffffff22f22f0ffe0f44f44f0af0ffffffff11f1ff01ff0f00",
  "f04fffffff11f19f02f10fffffffd5f55fffffff00fa0f08f00f66f66g115/223000239c02665444aad8f8",
  "ffffff7755f5675445aa9fc8ffffff33119122f003f6766fa23000ffffff2218012af0006f5445g114/263",
  "223049c014f54471df351ffffff5555d70f1001051061ffffff151191f6f223667f67843001ffffff04380",
  "10df021445445g116/baba3fbe326f76762f73f2ffffffbfbbfb2f32322f3272ffffffff33b36ff6766f76",
  "f6bf3333ffffff2f3a332ff2326f7f77ffffff5df55f19ff195df55d19f159ffffff19f19919f11ff9f159",
  "ffffff19f199ffffff7ff77f99f119ffffff1ff91919f3f95df55dffffff0014200f9c20f55575085f73ff",
  "ffff999db9111531001460ffffff1115f102f4f2677f6689bca8g18/465665ffffff26332226bf22667766",
  "3e7362fffffff733b3273f22263362g12/26f322667766a63322ffffff263b2f2efff2667766ffffff1010",
  "00109c00545446195151ffffff11119f1f13111f1040fffffff111ff12f002767766b23222ffffff101a1f",
  "1fff10545444ffffff66f6764ffc1144f45448f050ffffff51f1f343f01050f050ffffff51f191ffffff66",
  "f676c0f010ffffff40f911ffffffccfcfcffffff44744444dc44445464g12/5555f5455444g12/5555d5ff",
  "f646667766c47444ffffff575d754ef444465444ffffff00100f00be0f44544f08f04fffffff11119f0110",
  "0f11115fffffff11f1g14/80300fffffff0038ff08f00fcfddcfffffff08300f08bc0f4c744f08704fffff",
  "ffddffdf5d755g19/2af22f7f777f88300fffffff4c7c4g19/003f0055dd55445564g12/111191011f0000",
  "1050g12/8aff8a667666803020g12/08f00066f666ffffff001f00009c005555552a72f2ffffff13119103",
  "10008898c8ffffff3333b38aff8a677666803000ffffff00180108ff10445444ffffff201008209c0ff454",
  "4c28504fffffffbf999923100820104fffffff3111b922f00aeefeeea03008ffffff20180928f0086f544d",
  "ffffff44564444dc44ccdfcc4c544g13/4554444f5444ffffff5555d546f446677666c47444ffffff445f4",
  "54df444447444ffffff019120f1bd20cdddec19d160ffffff11b1b10191208999f8fffffff191f103f122f",
  "7f76f81b120ffffff019b212bf32255d564ffffff88d8882afe22fc5664085040ffffff195191095000195",
  "151ffffff5d55d78af88a6e766688700fffffff085801f8f0004c564fffffff429f10429f1266ff76ffdf5",
  "0ffffff539f91fffffff29f70ffffff539ff342fff266ff76c2bf10ffffffcabf994fff10g13/0103022be",
  "32465454085050ffffff1111910110120f1050ffffff11119102f012effefe803010ffffff001811aafaba",
  "777777ffffff0f10050f9c054f54440f7044ffffff9f999d0f10041f1064ffffff1f11b51ff0076f76668f",
  "3004ffffff0f18050ff0044f5446ffffff2f3322ffbf004f74440f7041ffffff9fb9f90f30000f30f0ffff",
  "ff1f3191fff0237f76668f30f0ffffff2f3af30ff0004f7444ffffff13971322be2246d4442af6f2ffffff",
  "139591ffffff029440ffffff77f7ff02f4226fff6682b400ffffff8afc8f1fff1146f444g114/04302004b",
  "c20445f644c54f4ffffff1511b1051030g12/1533b1ffffff677666cf7464ffffff041a21fef22f445464"]

/-- Packed bitset 2 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask2 : Nat := sunMask% [
  "ffffffffddf9g15/dfdg20/bffbg15/bbg26/dfdfdg132/efffffcffdg20/bg11/dfffffag11/dg11/cfff",
  "ffdffdffeg134/eefeeg22/efffeg44/efffffffeg116/bfbbffffffffeffeeffdg22/affaefffffffffbf",
  "9ffffbbg19/edffcg10/eg377/efbg24/cfffedg18/effeg10/bbfbffffffeeffeffeffeg49/afffebffff",
  "fffefffffeffffeg16/dg12/dddg40/eg22/dedfdfffffffdfffddg24/effdg37/dg28/dfffffffeffcfdf",
  "fffffdg12/effeg56/effdfffffffdfdfffdeffffffdfdfffffffbfdg51/9g17/cfffcfffffffdfffffddf",
  "ddg16/9g11/eefefffeg37/effaffffffffcfbfcfffffffeg239/bf99g38/bg13/9g15/bffffbg20/ddfdg",
  "114/bffffbg10/efffffeg33/dfffffffabffffff8fffebg18/dfdfffffffffdfd9g15/cddg38/aafeefff",
  "ffff8g11/cfdfcffcfcdfecdedfffffffdffff9g37/ebffbffffffdf9ffbeffffbffffffffbfddffffffce",
  "ffffffffdg15/b9fdffffffeffeffeffdg23/bg12/b9g14/bfddffffffefffdg235/bg11/efffeg25/bg17",
  "/effeffffffff8fbfffffffffcfffcg11/dg133/ccddfdg34/bdg12/efffedffffffcefffffefffffcddfd"]

/-- Packed bitset 3 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask3 : Nat := sunMask% [
  "g27/dfdg213/dg20/bg17/eg29/dffdg357/dg38/9g26/dffcg439/eg107/eg29/ddg41/eg23/eg10/dfff",
  "ddg24/effdg66/dfffffffeffcfdg96/deffffffdg63/bg21/dg49/eg41/effeg12/dg289/bg13/dg41/df",
  "fdg130/efffffeg104/dfdg69/dfffffddg52/eg32/ddg45/efffffdg54/ddg10/dg251/eg25/bg17/effe",
  "g24/dg11/dg133/eeg65/eg16/"]

/-- Packed bitset 4 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask4 : Nat := sunMask% [
  "g29/dg285/dg141/eg26/eg44/eg139/efffdg25/aeg11/9ffffbg21/dffcg388/eg84/eg146/eg23/effd",
  "g11/ddg65/dg28/dg12/dg19/eg62/dg14/effffffdfdg178/bg10/bg305/9g44/dg136/eg146/efeg24/c",
  "ffefcdffddfdg50/ebg11/9g17/bfdg17/dg28/eg29/bg28/bfddg10/dg298/eg10/bg13/cg11/dg134/eg",
  "38/bg26/eg11/effff"]

/-- Packed bitset 5 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask5 : Nat := sunMask% [
  "g50/bg48/dg134/eg29/bg11/dfffffag29/dffdg350/effffffdg36/bf9g26/dg466/eg83/eg72/eg23/e",
  "g10/dfffdg103/eg87/dg13/deffffffdfdg61/bg21/dg91/effeg12/dg289/bg13/9g41/dg133/efffffe",
  "g145/bbg89/ebfffffffffdf9g17/bfdffffffffeg37/eg58/bfdg289/bg31/bg25/dg134/eg38/bg26/eg",
  "11/effff"]

/-- Packed bitset 6 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask6 : Nat := sunMask% [
  "g53/bg180/eg29/bg17/ag11/dg20/dffeg134/eeffeg71/eg136/effefffdg43/bg20/edffcg388/eg26/",
  "efffedg18/eg33/eg49/afffeg19/eg72/eg22/deffdg11/ddg94/dfffffffeffffdg79/eg10/dg13/dg93",
  "/dg86/affffffffcfffcfffffffeg337/dg133/efffffeg42/bffffff9fffeg19/dfdg102/dfffddg52/ef",
  "ffbg12/eg15/ddffffffcg38/eg29/bg30/ddg10/dg247/efffeg25/bg20/effffffff8g11/cfffcg11/dg",
  "134/eg56/efffffffeefffffefffffeffff"]

/-- Packed bitset 7 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask7 : Nat := sunMask% [
  "g13/8ff0eff5ff7f95f77g19/8fff6fffffff95ffffeffffff7f67f9fff7fffffffcfff7f8ff56fe7f66g1",
  "4/dfffffdffffbff7g20/bff7ffffffffbffbg14/bg17/bffffffdg232/bff8efffff7fefffeg19/affcef",
  "ffffffbf5dffaf0fffef66fffff47g13/af2f6ffff47g121/e9f2fff55fffdg23/dbf6ffffffffd119ffef",
  "2fffe7f6ffcff6fffffffff7e4ffdf07fff7f6g341/effff7fff9g23/9ff7ffffffffdf7fffbf5g12/eg23",
  "/6g21/77f7fe7f66g20/3f66g13/ef7fefe7f6ffeff67fffffffeg11/e7f66g13/dfff7ff7ff7ffff77g20",
  "/7f57g20/7f77ffff77fffffffdff5fffff57ffdf57g17/7fff7f7fafffeg19/afffefffffffff7g27/eff",
  "f7g26/df57fd7ff7g49/e7f77fcff57ffffffff5f7ffeff57fe5f57g14/bf2ffff5fffbff6g20/93f7ffff",
  "ffff9f1g15/9bfeffffffffd7g11/dfeg14/8ff0ffdf5g45/bf3fffffffff8g13/eg27/ddf57fd55f7g25/",
  "cffdeg13/efffefffff6fffff7g19/effe6g13/c9f87fffffffe7ff7g19/cbfcfffffffff33bffefffeff7",
  "666fcff47fffffffc7e4ffcffd6fc5f46g13/c9fffff5dfff85g22/8g11/d11fffef0fefefefeg13/efeff",
  "fff0feg19/cdf47fddffffe5f7g23/eg14/ef4fffffe77feffeffffffffeff47fdf4f7ff7f77g13/9bfa6f",
  "ddffffbffeeg19/9bg10/99ffffbffffffff6ff9fff7fffffffdff77fbff76ffdf76g13/bffe6fd57fff87",
  "f66g31/d55dffafcfffe7666f8g11/c5e47f8f0d6fc5g17/dfd7fffff7ffdg23/bg16/bfffffffff7fffff",
  "7g16/d7g19/bff36fffffff97ff7g22/76fffffff9ff9ffaf8fefffefef9bf77fffffffdff5ffbfffeff7f",
  "77g14/dff7ffddffff7ff6g23/6ffffffff15fffff4ffff76f6ffbg11/defffff4feff5ff7g21/5f7fffff",
  "7g33/3fffff0fffffeg17/ef7fff0f6g19/bbf3ffff5fffag23/aff4g14/af4fffffffffebg10/efeeffff",
  "f7g128/dbfaefffff7fd7ffeg32/7bbfffffffff7e66ffffe7fffffffddef7fff27ffd5f6f"]

/-- Packed bitset 8 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask8 : Nat := sunMask% [
  "g13/9ff9g428/bffbffffffffeg26/eg20/efeeg20/eg134/bffffffffdg26/eg16/bffffffeg20/dfcg41",
  "4/eg53/eg47/efffffeg38/dg80/dfffffdg129/dfdg56/efffffeffdfffffffffdffffeffdg21/bg10/bf",
  "feg95/dg52/bg23/eg243/d9g10/bg73/dg60/eg14/eg11/effeg41/bg11/eg38/bg107/afefffefeeg14/",
  "efeeffefeg22/dg11/dg73/dg23/bg58/effffbg13/dg196/eg17/eg28/bg37/eg16/eg10/bg12/eeg134/",
  "dbfbffffffffdg82/"]

/-- Packed bitset 9 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask9 : Nat := sunMask% [
  "g13/cffdeg35/7fffffffdg14/eg14/dfff7fefff6g20/dg37/7g11/bg275/9eg34/ceg10/dffefffffef6",
  "6g20/efff6g128/bf3g35/6g10/d9ffeffffffff7ffeg17/df8g381/dff7ffffffffdg206/57g22/77g13/",
  "dffdfffff5g24/7g31/efffeg68/df57g74/df7fffff57g20/bg34/dg11/dg59/cff1g62/eg77/cffdg14/",
  "efffeg50/9fd7g34/dg22/67g16/e5fffffd7g19/c9g34/dg12/9dfffefffffeg25/1g60/eg24/7feg15/7",
  "fff4g25/6g43/dg38/76g68/ddg28/dffffff1f6g106/dg23/36g34/76fffffffdff9ffefffffffefeffbg",
  "10/dff5ffffffeg23/7g35/7g21/7g23/5g83/eg17/ef7fff2f6g20/bf7g32/effcg14/eg12/bg13/effff",
  "f7g179/bg10/e66g13/ddeg14/"]

/-- Packed bitset 10 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask10 : Nat := sunMask% [
  "g13/9fffefffff7fbdf77g23/6fffffff9dg13/67fffff7g13/9ff76feff66g337/bg38/eg10/7fffbfeff",
  "fff6g161/7fffdg26/6fffffffffb59ffffeffffff7g16/e4ffdf87fffff6g346/7g27/dg13/7fffff7g36",
  "/7g24/7ffff76g41/eg35/eg13/dfff7fffff7ffff7g23/57g22/77g16/5fffff5fffff57g17/7fff7f7g2",
  "5/eg13/7g58/dff7fffff7g52/77ffff57ffffffffdf7fffff57ffdf57g14/bg10/bffeg20/9g11/9g44/e",
  "g14/cfffffdf7g45/bf7fffffffffbg13/eg139/7g11/7g33/7g11/777fffff7g10/7ffffff7g19/cdg10/",
  "bg23/8g12/97fffff7fffefefeg21/0feg83/7g19/dfffffffff7g13/bfff6fffffffbffeeg37/bfffffff",
  "f6g17/7ffbff7effff7eg29/6g47/6g23/eg20/dg85/dg60/6g15/efffffefeffbg20/efffff7g129/7f7g",
  "39/7fffff7fffffeg17/efffff5f7g19/bbg34/aff4g14/af6g10/bg13/eg146/dg38/bg18/7fffffffdg1",
  "1/dff6f"]

/-- Packed bitset 11 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask11 : Nat := sunMask% [
  "g13/9ffbg32/bfff7g25/9g11/dfff7fbfff7g20/dg322/bff9g32/affeg14/ag29/afag129/effbg33/bf",
  "6g14/eg11/dg19/ag381/bff7g14/bg14/eg146/dg38/77g40/dfffff77g55/ag72/dfdg62/cffdfffffff",
  "ffdf7ffeffdg21/bg34/bff7g38/dg29/cffdg50/bg11/8g149/ebg34/ebfeg40/e6ffefffeg19/d9g84/1",
  "g60/eg14/eg33/7g23/eg76/77ffff76g23/eg49/ag11/8g14/6ffaf4f6g20/dg35/bg16/bg32/dg23/beg",
  "35/eg26/bg13/dffffffeg207/ef7fff8feg20/bfbg35/eg27/bg13/eg203/eg10/efffff27fffffff"]

/-- Packed bitset 12 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask12 : Nat := sunMask% [
  "ffffffff59b7fbfffeffffffff5f6eg21/af6fffffffb5ffffffag23/efffbf826ff7f66g118/3ffffffff",
  "ef77ffeg23/9ffcffffffff9fd9ffbf7g21/cff5ffaf50fffff6g118/b3ffbbefffef66ffeg26/eg26/bbg",
  "16/eff2g123/7f3g11/6ffdff5g33/3f9g17/dfffffffff7f4g11/6g227/5ffdffffffff7ffdff5g20/dg1",
  "4/dg14/bg14/5ffff7fffdff5g22/77ffcg23/cf6fffffffffdfffffff7g33/eff6g11/77g10/e7ff7f66g",
  "21/36eg15/bfeg22/efffffffff7f67g10/77fcfff6fefff7ffff5g23/56g13/eg23/e5f5fffff5fffff56",
  "g11/7fffff7fef7f7fffff7g61/eg11/eg12/7f57fffff7ffff77g45/ef7g10/dfffffffff5f7ffefe46fe",
  "5f46ffffffff5f5ffebefffffefffeff6g20/9f35ffffffffdfdg15/bbfdg14/9f11g15/791g10/66fff7f",
  "5g40/2g10/bfdfffffffff7ecg237/7ffffddg11/7g22/9g11/d9g58/ddff7g34/47g13/efffeg25/dffff",
  "fd7fc6g10/b7fffff6ffffefffff6eg23/eg17/7g29/effff6efffffffffbbffafff6fffffffe7f66g19/b",
  "fb7g14/afeg21/efeeffefaaeff7f7g15/9g34/bg11/b9ffffbg12/bfdg17/9g15/5937fffef6g33/377g1",
  "5/afeffffffffbfdfffffffffdedffffbfeff7f77g129/6g47/7g23/efffff5g18/3ffabefffefe6g26/af",
  "f4g14/af6g10/bg10/effcffffffffeff4g122/dbdfefeffeffc5ff6g32/3fbg26/cg11/c7f67"]

/-- Packed bitset 13 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask13 : Nat := sunMask% [
  "g61/bfffffffbg383/eeffeg71/eg140/effdffdg33/bf9g17/dg266/dffdg50/bg26/dg236/effffffffd",
  "g38/eg23/edg13/dg191/dfffffffffdffffeffffffdfdg80/bg49/eefffffdg40/ag12/dg10/eg292/9g1",
  "12/eg29/dffffffffdg29/eg248/b9ffffbg14/dg17/dg58/bg185/eg71/eg120/dg134/eg38/bg26/eg11",
  "/effff"]

/-- Packed bitset 14 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask14 : Nat := sunMask% [
  "g13/bfffeffffffff5f7g24/6fffffffb5g34/bff66ff7f6g338/bg38/eg44/effeg140/dffdg33/3f9g17",
  "/dg11/4g11/6g230/dg11/dff5g20/dg14/dg14/bg14/5ffffffffdff5g22/7g29/7g54/6g24/7fffffeg9",
  "1/dfff7g10/5g23/d7g40/5fffff5fffff57g17/7feg71/eg33/7fffff7g58/dfffffffff5f7fffff47ff7",
  "f67g13/ebg13/7g50/bg49/7g71/eeg242/ddg11/7g22/9g12/9g58/ddff7g34/d7g43/dfffffd7fc6g17/",
  "6g10/eeg76/6eg122/dg46/bg38/dg58/3f7g47/efffff7g129/7g71/efffff7g21/bbffffeg29/affcg38",
  "/effeg146/d5ff7g32/3fbg26/dg11/d7f7f"]

/-- Packed bitset 15 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask15 : Nat := sunMask% [
  "ffffffff5bb7fbfffeffffffff5f6g24/6fffffffb5g30/effffff66ff7f6g334/b3ffbffffffff7g56/bg",
  "20/7g137/6ffdffdg33/3f9g17/dg23/6g227/5ffdffffffff7ffdff5g20/dg29/bg26/5g22/7g29/7g51/",
  "eff6g12/7g109/dg14/5g23/dg39/5fffffffdfffff5g12/7g79/eg11/eg14/dg11/7g59/dfffffffff5ff",
  "fffff7fffff7fffffffff7f7g68/bg50/efff7g65/7g239/7ffffddg11/7g22/9g11/d9g58/ddff7g34/d7",
  "g43/dfffffd7fc6g11/7fffff6g10/6eg23/eg52/6g123/dg46/b9g19/dg17/dg15/5g42/bg40/deg240/3",
  "ffbbfffffff7g26/bffdg53/5g217/"]

/-- Packed bitset 16 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask16 : Nat := sunMask% [
  "g61/bg383/bg11/eg26/eg26/bg17/eg143/dg36/bf9g29/cg473/eg22/beg68/dg80/dfffffdfffffdg19",
  "1/dfffffffffdffffeffffffdfdg15/bg162/bg10/bg12/eg243/ddg47/9g58/ddg52/eg35/dffdg29/eg1",
  "04/effeg38/afeg21/efeeffefeg22/dg46/b9ffffbg12/bg19/dg58/bg28/bfdg11/dg142/eg71/eg28/b",
  "ffffffeg30/eg16/eg10/bg13/eg134/dbg10/cg38/bg26/eg11/cffff"]

/-- Packed bitset 17 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask17 : Nat := sunMask% [
  "g13/9ffbffffffffdg14/9g29/bffffffffdg11/9g28/cfdg21/dfffdfffffffeg17/eg11/dg11/eg29/8f",
  "fecffffffffeg10/b9f9ffffffffbffaeg13/aaffefffffffddffdffffffff8faeffffcdg127/eb9c8ffff",
  "ffffedg11/ddfffffeffaebfeg13/bfffafffffffaabfffffffffbbfb9ffefcdg127/aebeaffffffffdfff",
  "dg15/affefbaeg26/dfffdffffffccfecfddfcfdg129/ebg19/bffbfffffeffaffag14/eg11/bg11/effab",
  "ffffeg128/affcedg19/9fdbdffffffaffeeg13/eg11/efffedg52/eg49/afbfeg38/89ffdg11/dfffffff",
  "99f9fffffffbfffeg13/baffag19/deffdg25/cffcddg18/dff9fffffefffffag38/dfffdg26/edfcdg18/",
  "dddffdg36/ecffcdffffffdg29/8dfeeg19/bbbg12/bg38/8ffag26/efffcg11/efffffffdfffdg37/cfbf",
  "ffffffffeg246/d9dg22/9dfffffbg33/bg11/bfbfffffdg131/dedg10/edfffffffdfdbdg25/bffafffff",
  "ff89g11/bfbag25/efffeg19/ddfdfdg24/eeffefffffffccffdfffffffeefeeffefcdg19/dedg11/dffff",
  "fffffdfbfbdfffffffebg15/eag12/bffdffffffcfff9fffffddg21/ebg12/dg10/ddfffefffffag28/bfd",
  "dfffffffffb9g157/9ffffdffffffbffeg38/affeg28/bebg19/9f9fffffffffbfbfeg13/eg11/8fbfffff",
  "ffffaffeag133/dcbcfdfffffffcg10/dddffdfffag36/edffffffcefefffefeffffffff"]

/-- Packed bitset 18 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask18 : Nat := sunMask% [
  "g70/bg20/bg172/bg17/ag174/eg23/eg20/bg193/effag38/efffeg415/efffeg53/eg49/afffeg92/eg2",
  "3/eg67/ag135/eg118/bg45/eg61/eg477/eg49/bg12/bffag170/eg16/eg23/eg68/bg350/eg11/efffag",
  "146/eg56/efffffffeeg16/"]

/-- Packed bitset 19 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask19 : Nat := sunMask% [
  "g13/bg77/bg353/bffbffffffffeg22/beffeg25/bg18/efeg128/bfffbg31/efffeg46/eg414/eg185/eg",
  "14/eg23/eg203/eg40/bg77/affag42/eg374/bg11/bfbg150/eg49/abg11/bffeg187/eag22/eg33/bg76",
  "/bbg169/bg41/bffeg30/bg31/bfffeg25/ag11/afffag146/eg65/efefffefeffffffff"]

/-- Packed bitset 20 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask20 : Nat := sunMask% [
  "g241/eg26/eg14/ag14/dffffffffcffeffffddg140/eg24/bfeg26/bbg16/effdg140/dg24/bfeg461/eg",
  "53/eg53/eg54/dg22/eg14/eg23/effdg107/dg92/effdg213/bg487/eg65/eg80/eg23/efeeffefcdg56/",
  "ebg29/bffdg16/dg87/bfddg10/dg281/eg27/bg12/eeg146/cg56/edfffffffefefffefeffffffff"]

/-- Packed bitset 21 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask21 : Nat := sunMask% [
  "g91/bg64/eg17/eg23/eg42/eg25/aeg14/eg23/bffeg146/eg23/effeg211/effaeg37/efffeg157/bffb",
  "ffffffffaffag14/eg11/bg11/efffbg161/bg41/eg181/bg17/bbffbg76/bg11/ag134/eeg118/eg45/eg",
  "374/bg11/bg152/eg49/bg12/bffeg170/eg16/eg23/efffbg389/eg41/ag229/"]

/-- Packed bitset 22 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask22 : Nat := sunMask% [
  "g108/3f8801ffff08ff89ff3fbbf3ffcc44ff8cf01f8f001f88801f8f08ffec04bf88b81fcc001fe900fff",
  "fff9f8f887f880f1f8c0f9f8888fff88fffff8ffff99g10/eeffff8fffffdg12/9ffffc8ffff8fffffc8ff",
  "ffb8g11/8ffff8ffffffaffff88f7fdf555fff5d7fcdff5fddf5ffcc4fdfcffc5fcd44ffffff5fcf445fcc",
  "44dfccdc5fec44dffd44ffffff5fcf44ffcc44ffffff5fcc44ffffff5ffff8bff98g10/c5c5ffffc1ffd28",
  "1ff8899fff0ffffc0c9ff8981ffc08fff908ffffff1fff08fff80f5ffe0b1fff0affffff3fff2a3fabefff",
  "ffffffee663faaf23fff223faaa23faf62bfee26ffffffffee223ffb22ffffffbfaf227fab22bfaf233faa",
  "22bfaeaf9fff8fbf898f9f99ffffdcff9f88ffffafaf9f8f8fffafafffffff9f98ffffcc8f9ff9dg19/9f8",
  "f8fbf88af3f98111fff083fbbff1f99f1fffc445fdcf41f9df01f98801f9f011fdc44df98df1fdc00g12/3",
  "fbf227f99151f9cf19f9800g108/3f8f091fff487fcf4f1f9ff1ffff441ffff13fff2a1f9f809f8ff85fcf",
  "44bf8fb81fcf003fef22ffffff3f8f80ffdf55ffcff53fbf223fff0fdfffcf7f8d0f1f9fffffcc4f1f8cg1",
  "0/9c8f9f8f8f7fee6fdfccdfffcd0g13/1f8f0fff9c0fffffff1f8c0fbf88999fff9fbfabbfdfdffdffccd",
  "dff98f9dfedfd9fa89ddfcfdd9fcc9d9f8ff99fcc99dfe99fffffff9f8f99df8cddffffff9f8899ff8c09f",
  "fff08g14/eef6ff8cf0ff8d04ff9995ff8f00ffcc04ff9898ffcc00ffeb22ffffffff8f00fffc44ffff01f",
  "f88f07fcc551fff0c3fcf4f1f9ff3ffee669f88f01f8d00ffc88f1f8f081fce049f8f983fee221fe900fff",
  "fff1f9f00df88881f8e013fea22ffdd557fff7f7fdd5fffddf5ffdd5f7fddf5fffddf7ffdd57fdf5fffddd",
  "dffdddd7fdd55g14/df557fdd55ffdd557fdd55bf8cf9dfff99bfbfafbfbffbffeefe9ffcf8ffffff9f8cf",
  "89fff999fccafbfaebe9fcc8fbfed88ffffff9f8f88ff8f889facc99f8c883ffb011fff18fffffffff9f1f",
  "ffd64fff9f41ffdf01ff98fffff081ffd04fffffffffd109ff9f1ffffff1fff007fff001ffdf13ffb627f9",
  "9555fff48ffffff5ff9f1ffccf67ffaf25f9d515f99d1ffffff5fdf44dfa8d8ffffffdfe9c8ffffff7faf6",
  "35fa8427fbf635ff8403fa8f11ffff83f89ff1f99ffffccf41f88f09f8df81f88f0ffffffffccf49f88fa1",
  "ffcf65fefffffffff1f8fff5f88f0ff8cff1f88f03f8c011fff993f8d2f3fbffbffcc441f8cf01f8d681f8",
  "c801f8f009fcc8c9f8c981fccf05fed44ffffffdfcfccffffff3f8c013f8c00bfaafb9ffff8ffcdff9f99f",
  "1ffcef4bffbf3ff8ff09f88f1dfcff6ffccf4bf8ff8ffeefe9fe9f0ffffff9fcff0dfccf49f8cf9bfaef2f",
  "ffc47dfff4ffffd4fdffdf7fffcc6g12/dffcf7dfffd7dffc4effffffdffe46dffd46g16/6efffc47fffc4",
  "f3f99ff9fff993f991f1f99f9ffdd553f99f1ffbf331f999f5fdfd59fdf159f99f99fdd91g12/1f9f115f9",
  "9151f9d915fdd557f8c211fff193faf2f1fddf5ffcc451f8cf13faf231f8c9f1f8f215fec4d9f9c9bdfccc",
  "d1ffd11ffffff1f8f01df8cc99f8c8bffffff3ff9593fff483fc94f1fdff1ffed469fc8f09fcdc89fc8c81",
  "fcf409fccfe9fc8d81fcc4f9fe9f1g12/5fc8481fcc411fe8407ffcf59ffffc3ff9g10/eef69fa8fc5ffdf",
  "c1faaf41faff41fecf4bfbbffffecf45fe9f6ffffff9faffcffa9f41facff1fa8f4ffffff5fff4cffff4f5",
  "fdff5fffc445fccf55fcdf45fccccffffff5fcc44dfcedc5fcdf5dffdccffffff5fcf445fccc4g12/bfff8",
  "d1fff0c3fff0f3ffff5ffff441ffff45fff441ffff4dffffc1fff85fffffe5ffff41fff9cffffff1fff04d",
  "fff061fff053ffff6bfffabffff2a3fff6f3ffffbfffffefffffa3fff2a3fffaa7fff6e3fff2ebfffba3ff",
  "f2a3fff2bffffff3fff3b7fff2a3fff2bffff2a3fea239fff0a3fc90fffffffffcc461ff8f65ffd469ff8d",
  "affffffffcc069fca9f3fcc021fe962g12/dfc88a1fcc031fc803"]

/-- Packed bitset 23 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask23 : Nat := sunMask% [
  "g108/3f8801ffff08ff89ff3fbbf3ffcc44ff88f01f8d001f88801f8f00ffcc049f88981fcc001fe900fff",
  "fff9f8f885f880f1f8c0f9f8888fff88fffff8ffff99g10/eeffff8fffffdg12/9ffffc8ffff8fffffc8ff",
  "ff98g11/8ffff8ffffff8ffff88f7fdf555fff5d7fcdff5fddf5ffcc4fdfcffc5fcd44ffffff5fcf445fcc",
  "44dfccdc5fcc445ffd44ffffff5fcf44ffcc44ffffff5fcc44ffffff1ffff8bff98g10/c5c5ffffc1ffd08",
  "1ff8891fff0ffffc0c9ff8981ffc08fff908ffffff1fff08fff80f1ffc091fff0affffff3fff2a3fab2fff",
  "ffffffee663faaf23fff223faaa23faf223fee26ffffffffee223ffb22ffffff3faf227fab223faf233faa",
  "22bfaaaf9fff8fbf898f9f99ffffdcff9f88ffffafaf9f8f8fbfafafffffff9f98ffffcc8f9ff99g19/9f8",
  "f8f9f888f3f98111fff083fbbff1f99f1fffc445fdcf41f9df01f98801f9f011fdc049f989f1fdc00g12/3",
  "fbf225f99111f9cf11f9800g108/3f8f011fff087fcf4f1f9ff1ffff441ffff13fff221f9f809f8ff85fcf",
  "449f8f981fcf003fef22ffffff1f8f00ffdf55ffcff53fbf223fff0fdfffcf3f8d0f1f9fffffcc4f1f8cg1",
  "0/9c8f9f8f8f7fee6fdfccdfffcd0g13/1f8f0fff9c0fffffff1f8c0fbf88999fff9fbfabbfdfdffdffccd",
  "dff98f9dfcdfd9f8899dfcfdd9fcc9d9f8ff99fcc999fe99fffffff9f8f99df8899ffffff9f8899ff8801f",
  "fff08g14/eef6ff88f0ff8d00ff9991ff8f00ffcc04ff9898ffcc00ffeb22ffffffff8f00fffc44ffff01f",
  "f88f07fcc551fff083f8f0f1f9ff1ffee661f88f01f8d00ff888f1f8f001fcc049f8f983fee221fe900fff",
  "fff1f9f00df88881f8c013faa22ffdd557fff7f7fdd5f7fddf5ffdd5f7fddf5fffddd7ffdd57fdf5fffddd",
  "dffdddd7fdd55g14/df557fdd55ffdd557fdd55bf8cf99fff99bfbfafbfbffbffeefe9ffcf8ffffff9f8cf",
  "89f9f999fcc8fbfaeba9fcc8f9fed88ffffff9f8f88df8f889f8c899f8c883ff9011fff18fffffffff9f1f",
  "ffd44fff9f01ffdf01ff98fffff001ffd04fffffffffd101ff9f1ffffff1fff005fff001ffdf13ffb227f9",
  "9515fff48ffffff5ff9f1ffccf47ffaf25f9d515f99d1ffffff5fdf44df88d8ffffffdfe9c8ffffff7faf6",
  "35f88407fbf635ff8403f88f11ffff83f89ff1f99ffffccf41f88f09f8df81f88f0ffffffffccf49f88f81",
  "ffcf05fefffffffff1f8fff5f88f0ff8cff1f88f03f8c011fff193f8d0f3fbff3ffcc441f8cf01f8d001f8",
  "c801f8f009fcc8c9f8c981fccf05fed44ffffffdfcfccffffff1f8c011f8c00bfaaf39ffff8ffcdff9f99f",
  "1ffccf4bffbf3ff8ff09f88f1dfcff4ffccf49f8ff8ffeef29fe9f0ffffff9f8ff0dfccf49f8cf9bfaaf2f",
  "ffc47dfff4ffffd4fdffdf7fffc46g12/dffcf7dfff57dffc46ffffffdffc46dffd46g16/66dffc47dffc4",
  "f3f99ff9fff993f991f1f99f1ffdd551f99f1ffbf331f999f5fdf551fdd159f99f91fdd11g12/1f9f115f9",
  "9111f9d115fdd553f8c011fff193faf2f1f9df1ffcc451f8cf13faf231f8c9f1f8f015fcc459f9c99dfccc",
  "d1ffd11ffffff1f8f01df8c899f8c89ffffff3fd9511fff483fc94f1fdff1ffcd441fc8f09fcdc89fc8c81",
  "fcf409fccfc9fc8d81fcc4f1fe9f1g12/5fc8401fcc411fc8407ffcf51ffffc3ff9g10/eef69fa8fc1ffdf",
  "41fa8f41faff41fecf4bfbbffffecf41fe9f4ffffff1faff4ffa9f41facff1fa8f4ffffff5fff4cffff4f5",
  "fddf5fffc445fccf55fcdf45fccc4ffffff5fcc44dfccdc5fcdf5dffdccffffff5fcf445fcc44g12/bfff8",
  "d1fff0c3fff0f1ffff5ffff441ffff45fff441ffff49ffffc1fff05fffffe5ffff41fff14ffffff1fff045",
  "fff041fff053ffff6bfffabffff2a3fff2f3ffffbfffffefffffa3fff2a3fffaa7fff6e3fff2ebfffba3ff",
  "f2a3fff2bffffff3fff3b7fff2a3fff2bffff2a3fea231fff0a3fc90fffffffffcc461ff8f25ffd469ff89",
  "affffffffcc069fc89f1fcc021fe902g12/dfc88a1fcc031fc803"]

/-- Packed bitset 24 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask24 : Nat := sunMask% [
  "g438/dfffffbfff9g31/9fff0ffffefedffddfdffc4ffffd6effffff9fff8efffb9f7ffe7g19/3g39/e6bf",
  "fef6fffffffffe6e3fff77ffffffbfff2effff77bfff77fffb26ffbfbfdfff9fff9f9fdf99g28/bfafffff",
  "ffdff9ffffdccfdffdg22/9fdfffffeg329/4fdfffdfffbf9fbg29/9f9f8f7ffeffdfdedfffdd4g15/9fff",
  "ff9f1fffffffdf9d1fff9b9f9fff9fbfffffdfdg27/dfdfdfbfdfffbfbfffffddfffffdffffffff9fffbfd",
  "f9fdfffffffdfd99g11/dg39/dfd7ffdg11/dddffffff7ffffffffdfd7ffffd7ffffd7ffd9f7ffff7fffff",
  "fe7fff7g35/aefffff6ffbfbfffff6e7fff66ffffffffbf26ffbfbfffbg11/df5fffffff7fdf5fffddg26/",
  "7fdf5fffdfffffdfdfffdfdg15/df577fff5fffdf57ffdf57ff9fffdfffbfbfbfbfbfbg27/bfffbfbfffff",
  "bfbebfffdcffbffdfeg14/bfbfbffeffdfddbefffbff9fff9g10/9g30/2g16/d5f9ffdffffffff9fffdf7f",
  "ff5f3g13/df5ffffffeffffffdffdg32/7fdff7dffcdfffffffdffdfeffffff7fff675fff57ffffffdfff4",
  "fffbaff9ffffeff9fff9fdg41/baffdffefe5g11/9fdfff7fbbf7ff9cffdf99ffff9fffdfffffff9g33/1f",
  "9fffbfdefe9f9cffdffdff5ffdf6ffffffdfdffeffffff3f9cf7ffbdffffbg11/dfffff9g32/7ffdff7g17",
  "/7g11/7ffdff7ffbfffffbff7ffffffdg11/dg40/eg10/eg29/7fffff7g13/bf9f1f9f99g26/5fdfd7bfff",
  "f7df99ffdffdg14/9f9f9f5f9b173f9df7dfddf7ffbfafffff9fffffffbfdg27/3f9faf7fffffbfff9fffd",
  "fff3g11/bf9f8fff9fdfbf9fdg11/5fffffdeffdf5g33/df66ffffffffd8dfffdd4ffffdg16/db5fffdc57",
  "fffb66ffffff9ffffe3g35/1fbff63ffef6bfbffffffcfffffdf6ffffffbg11/3fbcffdffff6ffffffdfff",
  "deffffffdfdg39/dfdfdfdfddffdffdeeffffff5fff465fdff7g16/8fffff9e3fffffbg29/dffffe3ffff7",
  "ffffffdffffebg21/bfffffd7g117/aag51/defebffabfffdc4e1ffd6eg12/dfdb9fbfdcdfffdf0f"]

/-- Packed bitset 25 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask25 : Nat := sunMask% [
  "g448/9g35/0ffffefeffffdffffcfffffdfeg21/eg126/dfffbfbg35/ag10/9fffffccffffdg22/bg337/4",
  "g52/eg11/dg40/9fdfffff9g51/bffffffdfffffdg16/9g25/dg41/d7g15/ddg23/d7ffffd7g17/eg40/ee",
  "ffffffffbfffffffeg39/df7fffffffffdf7g45/dg31/7fffdf7fffffffff9g11/bg60/dfeg40/9g41/3g1",
  "6/d5ffffdg43/eg98/bg11/9g47/bbg28/bbf7ff9cg10/dg11/dg47/ddfffffdg29/cg10/bg11/dg44/7g1",
  "7/7g14/dff7ffbg68/eg10/eg29/7g60/7fffff7ffd9fffffdg22/dffffffdf7g16/9g41/bg11/9g27/bfd",
  "fffbfdg11/5ffffffeg40/76fffffffff9dffffd5ffffdg16/db5fffdf77g17/eg41/6fffff7fffffffffc",
  "fffffdf6g21/cg70/dfdffffdffffffeeg17/7g16/cfffff9eg41/efffff7g34/bfffffd7g118/eg54/eff",
  "fbbg11/6eg14/dbfffffcffffffff"]

/-- Packed bitset 26 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask26 : Nat := sunMask% [
  "g484/affffffefffdg24/bg11/7g60/7g22/77g10/bg33/bfbg35/bg10/9g34/9fdfffffeg377/8fffffff",
  "ffdg23/bg17/9d5g63/bg25/bg72/7ffdg29/dfdg11/dfffddg18/7g35/eefffff6ffbg13/66g46/7g45/d",
  "g23/dff7ffffffffdf7fffffffffdg74/eg82/bg35/dg125/effffag58/bg23/dg11/bdfffff9g318/7fff",
  "ff7g15/dg47/99g22/9g17/ddg54/ag11/9g21/9f9fffffffff9fdg11/dfffffffffdg38/6g44/ddffffff",
  "6g60/eg110/dfdg11/eeg10/dg23/8g48/efffff7g40/dg118/bbg51/dffffffbg12/7g16/bg10/df5f"]

/-- Packed bitset 27 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask27 : Nat := sunMask% [
  "g484/affffffeg17/eg10/bg11/7g129/bfbfffbg31/bg47/dfffffeg341/bg89/5g11/bfffffffffdg67/",
  "bfffbg13/bg54/7g23/7ffffffffdfdg11/dfffdff7g11/eg41/efffff6ffbg14/eg14/bg31/7fffdg41/d",
  "g23/dff7ffffffffdf7fffff77ff9g11/bfffffbg56/eg14/bg67/ag35/dg78/7g28/67g16/6fffbg83/df",
  "ffffbfffffdg11/9g11/9g71/dg11/dfffffbfffffbg11/dfffff9g32/7fffff7g17/7g11/7g14/bff7g10",
  "0/7fffff7g15/dg47/dg23/dffffffbg10/dg67/9g23/9g11/dg18/effdg38/6g53/7g11/eg41/6fffff6g",
  "47/7g20/dg41/dfdg11/eg11/5g23/8fffffbeg41/efffff7g40/dg119/bg59/bg11/7g16/bg10/df5f"]

/-- Packed bitset 28 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask28 : Nat := sunMask% [
  "g448/bg35/8ffffffeffffdfffff7fffff6eg10/9fffffbf7g133/bfbg33/bfbg10/9ffffdcdffffdg22/9",
  "g337/6g43/bfff8f7fffffffffdffffdg24/3g15/dbg52/dfffbfbfffffddg14/bfffbg69/dfd7ffdg11/d",
  "dg16/dfdffffff7ffffdg19/7g39/eeffffffffbfbffffffe7g13/bfbg23/5fffffff7fdf7g31/7fdfffff",
  "dfffffdfdfffdfdg15/df577fff7fffdf5fffffffffdfffffffffbg41/bfffffbg14/dfeg82/bg16/ddfff",
  "fdg12/dg21/dg53/dg54/ag58/bbfffffefeg14/dffffffbf7ffbeg324/7g21/df7g31/7fdfd7ffffffff9",
  "bfffffdg14/bf9f9f7fff3f7g59/bf9fafffffffbfff9fffdg15/bf9f9fffffffbfbfdg11/5g47/e6g14/d",
  "dfffffdg18/7fffdg21/3g37/bff73ffff6bfbg14/6g92/dfdfffddffffffeeffffff7fffdf7g21/cfffff",
  "ffbg40/ebg16/eg22/bfffffdg118/eg52/dffffffbbfffdc5ffffd7g16/bffffdcdfffffff"]

/-- Packed bitset 29 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask29 : Nat := sunMask% [
  "g111/9b9g39/aabffff8dffffefffffbbfffdddffffeg16/bfffffccffff88ffff8eg23/eg23/dg10/9fff",
  "ffddfffffeg11/dffffbffffffeffffbcg144/dfffdffffffafffffafffffecfff9b9ffff7g17/bdffffff",
  "fffeeg21/bg13/efffbafbffffb3ffbab3fffff7ffff77g16/77ffffffffbfbfffffffffbg12/eg28/dg13",
  "/eg15/dfffffdfdg27/dfcfffdfeg29/dfffddfdfffdf5ffbbb3ffdfd7ffffdfffdfdg21/bf37fffbf7ffb",
  "ffffff91g137/dg15/bfbfffbfffffffdg11/dg17/bg15/bfbg17/3fffffffffdfffff9g13/afffbf8ffff",
  "f6fffdfffffff5g15/9fbg15/9g19/bfffffffffdfdfff99g11/affffdfddffffffffdfffffddg18/bdg16",
  "/bfffdcag27/bcf8fffddg17/e6fffbbafffdg16/9f9ffffff7ffffcfffdg19/7g29/efffffefffff77fff",
  "ffbffff7fffff67g35/dg10/7g15/dffdg11/7ffdffffffffdffdffdffdf7dg14/df77fffff7ffdfffffff",
  "7g114/bg27/dfcfffffbfffbafffffaeffffccfffffffffdddg16/9dfffffbfffdffffffefffdg23/dffff",
  "ffffag23/5g29/7fffff3fffffffffdfffffdf9g27/df9ffddf9fffef7g11/cffdffeg20/dffffffff3ffb",
  "cffff9cg16/bg17/bg19/efffffeg17/eg21/bfefffbeg138/cg16/effffffdfffffcg40/ceffffe6g15/d",
  "f7g16/bffffffbbffbbbfffdfddffff5dfff9fdffddddg14/9f1ffffbg10/dd7g15/bfbg11/cg11/bfffbe",
  "ffffbfafffffffffdd9ffffddg15/df9g22/dg28/dcfcffddddfffeffffffdcg14/dd7ffffff7g20/dcfff",
  "ffcdffffffdg29/cfffffdffbg14/cg29/dg34/7g11/dffffdffffddf5g16/77ffdfddfffdg25/7g17/dg2",
  "2/cg18/7g10/e7g11/dfffffeg10/ddg10/cg143/effffcfefffdd7g17/6ffdfdfffdd5fffff66g21/efff",
  "fdf4f"]

/-- Packed bitset 30 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask30 : Nat := sunMask% [
  "g484/affffffefffbbbg22/bg10/eg53/ef7fffff7g22/7g11/bg65/eg53/dfffffeg48/7ffffd7ffffdff",
  "fdfdg21/bf37fffbg11/b1g263/efffff8fffffffffdg23/bfbg15/9g19/bg45/dg25/bg82/bfbg20/dg17",
  "/dg49/efffffeg23/eg47/7g45/dg23/df77ffffffffdg169/bfffffdg29/dg17/efffdg56/7g29/7g23/b",
  "g39/ef7g38/dffffffffbffbeffff9g264/eg53/effffff7g15/dg48/bg22/9g17/dg17/bfbg35/ag11/9g",
  "141/dg68/eg110/dfdg90/7g11/7g17/eg22/dg223/"]

/-- Packed bitset 31 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask31 : Nat := sunMask% [
  "g111/bfbg40/efffff8fffffeg34/bfffffeeffffe8ffffbg59/bg12/eg11/dffffbffffffeffffbcg161/",
  "efffffeefffbfbg75/ag13/7fffff7g22/7g77/eg53/efffffeg33/dg19/dfffffdfffffdg21/bfbffffbg",
  "11/b9g167/dg29/bg35/7g15/dg13/efffff8fffffeg27/bfbg15/dg19/bg15/bbg54/bg21/dg29/beg25/",
  "efffbfag371/bg29/eg16/bfffffcg36/bg10/efffdg32/eg53/7g23/bg53/eg26/dffffffffbffffffff9",
  "g277/eg40/eefffff7g87/bg35/bg125/deg65/efffffedg36/eg23/eg64/7g47/dg90/7g10/eg29/dg11/",
  "eg223/"]

/-- Packed bitset 32 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask32 : Nat := sunMask% [
  "g268/dg23/eg11/dg17/cg155/efffffeffffffefffbfbg75/ag11/bb3fffff7ffff77g16/7g131/dfffff",
  "eg33/dg19/dfffffdfffffdg28/bg11/b1g233/3g29/efffff8fffff7fffdg23/bfbg15/9g19/bg16/bg11",
  "/bg42/bg17/bfffdfag54/7fffbbbg20/9f9g11/dfffdg127/7g69/df77g16/7g114/bg29/efffffffffba",
  "fffffafffffdg36/bg10/efffdg32/eg23/7g29/7g23/bg41/7g14/dg23/dffffffffbffffffff9g17/bg3",
  "7/eg23/eg245/7g34/bg29/bg22/bffffffbg28/bg125/dg44/7g28/dg36/eg23/eg64/7g41/7fffdfdg10",
  "2/7g40/dg223/"]

/-- Packed bitset 33 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask33 : Nat := sunMask% [
  "g111/bfbg47/dffffeg34/bfffffeeffffeg276/ecg28/bdg32/bg26/7fffef7fffff7g22/7fffffffffbf",
  "bfffffffffbg12/eg42/eg53/efffffeg42/5ffffffffdff7g32/bfbffffbf7fffffffff93g197/bg35/7g",
  "29/efffbfffffffeg27/bfbg15/dg19/bg33/dffdg34/bdg20/ddg150/eg29/eg36/dg53/dg214/eg29/bg",
  "10/dffffffefffdg56/dg29/7fffff3g15/df9g39/eg13/cg26/dffffffff3ffbfffff9dg263/eg12/eg40",
  "/ceg21/df7g23/bbffffffffdffdfffffdg26/9f3g15/dd7g15/bfbg23/bfffffffffbg37/bg22/dg34/dg",
  "60/dfffffcfffffffdg35/dg17/cg86/dff5g113/7g10/eg30/dg234/"]

/-- Packed bitset 34 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask34 : Nat := sunMask% [
  "g220/8fffffbfffffbg35/dg23/eg11/9g17/8g120/affffeg28/aabffffafffff7eg17/eg10/beg10/7g1",
  "7/7bffeg17/eag11/ab3fffff3ffff77g16/7bg10/ag21/ag11/afafffbg11/eag10/bfffffffbffffffff",
  "fbbg36/dfffefefffff9fffffffffbfffff9g11/deg10/baa3ffff83ffffffffdfdg21/bf27ffbbg10/bf0",
  "7g230/afag15/dg11/beefffff8fffef7fffcg23/9f9fffbeg10/8f5g11/bfffffbfffdg11/dbg11/bbg41",
  "/9fffbg11/df9g57/dff7g26/dfdg11/dfffdff7ffeffffffffeffef6ffffffbffffffffeffeg10/efffff",
  "eeffff76ffaffbffffffffef66g14/bffeffff7g23/7fffdff7g38/dfdg21/dff7g10/5fffff57ff9fffff",
  "fffbffbfffffbffbg20/bffbfffffbffefffffag11/effbg14/affag35/bg11/efffffffffbafffffaafff",
  "fdg29/defffffag10/eeffdg30/efeg20/dff7g28/67fffffeg10/6fffaffffffffbffffffffbg24/ef7g1",
  "4/cffbg20/9fffffbffbg11/7ffafffffffbfffafafffbg11/eeg18/eg35/eg15/bg115/efffff7g12/7g2",
  "1/ef7g10/7g47/6g12/bffdffffffffbffffffffdbg22/dfffff9bfbg20/9fffffbbg10/dg17/afafffdg1",
  "1/cg19/afffefdfffff9g21/bf8fffeg19/dfffff7effffeg15/dg12/eeffffffeg20/eff7g14/effeg10/",
  "56g11/eg23/eg17/efffffeg68/dff7ffffffffeeg11/eeg15/cfdg11/eg11/5fffeg19/9fffff7eg11/7g",
  "29/efffff7g17/eg17/effff5g119/bg28/bg11/bg10/dff7ffdbdg11/77g26/df5f"]

/-- Packed bitset 35 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask35 : Nat := sunMask% [
  "g448/eg28/afbffffaffffffeg17/eg10/bg11/7g17/7g22/ag11/bf3fffffbfffff7g16/7bg44/bfafffb",
  "g12/bg10/bfffffffbfffffffffbg37/dfffffefffffdg15/9g11/dg11/bbfffffffbffffffffdfdg28/bg",
  "244/bfag27/beg40/bfbg15/bf7g11/bfffffffffdg24/bg42/bg17/bg57/dff7g26/dfdg11/dfffdff7g1",
  "1/eg11/bg11/eg17/efffffeffbffbg11/eg46/7fffdg65/dff7g10/7fffff77ff9ffffffffbffbfffffbg",
  "23/bffbfffffbffffffffbg14/bg53/bg11/efffffffffbffffffaag34/dffffffbg10/eeg33/eg25/7g28",
  "/67g16/6fffbg17/bg26/7g14/dg23/9g20/7ffbg11/bfffffbg205/7g34/ef7g58/6g15/dffffffffbfff",
  "fffffdg23/dfffff9ffbg20/9g17/dg35/dg31/9g23/9g30/eg20/dg20/eg23/7g29/6g11/eg23/eg17/ef",
  "ffffeg68/dg12/eg11/eg16/dfdg11/eg11/5g23/dfffff7g89/dg148/bg11/bg10/dff7g16/77g26/df5f"]

/-- Packed bitset 36 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask36 : Nat := sunMask% [
  "g220/eg47/dg23/eg11/dg17/dg155/efffffeffffffeg40/7g21/eg17/eag11/bf3fffff7ffff77g16/7b",
  "g32/eg29/eeg66/dg27/dg11/dg31/dg28/bg246/bg27/bfeg11/7fffcg23/9fbg15/8g19/bg16/bg11/bg",
  "42/bg17/bg60/7g26/dfdg11/dfffdg127/7fffdff7g62/dff7g10/7fffff7g144/efffffffffbefffffae",
  "ffffdg29/dffffffbg10/efffdg56/7g28/67g16/6fffbg44/7g14/dg23/dffffffffbg14/ag11/afbfffb",
  "g11/eg19/eg35/eg150/7g82/6g34/bg29/bg22/bffffffbg28/afffffdg11/cg107/dg20/eg20/eff7g28",
  "/dg36/eg23/eg110/dfdg23/5g23/dg18/7g35/7g17/eg22/dg174/7ffffdg11/77g28/5f"]

/-- Packed bitset 37 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask37 : Nat := sunMask% [
  "g443/affffeg35/efffff7eg17/eg22/7g17/7fffeg17/eag11/af3g10/77g16/7bg32/eg29/eeg66/dg11",
  "/dg15/dg11/deg11/afbfffffbg10/dg28/bg246/ag27/bg11/ef7fffeg25/bfffbg11/bf7g11/bg34/bg4",
  "2/bg15/df9g57/dff7g26/dfdg11/dfffdff7g128/dff7g62/dff7g10/7fffff77g131/bg11/efffffffff",
  "bffffffaaffffdg29/defffffag10/eg60/7g28/67g16/6fffbg44/7g14/dffbg20/9fffffbffbg11/7ffa",
  "g11/afffffbg11/eg206/7g21/ef7g182/bg17/dg86/eg20/dg20/eg20/eff7g14/effeg11/eg11/eg23/e",
  "g17/efffffeg68/dg12/eg11/eg16/dfdg23/5g23/dfffff7g89/5g148/bg11/bg13/7g16/77g28/5f"]

/-- Packed bitset 38 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask38 : Nat := sunMask% [
  "g220/eg47/dg23/eg11/dg17/dg161/affffffeg28/beg10/7g40/ag11/af3fffff7fffff7g16/7g11/ag1",
  "19/dfffffeg33/dg11/bbf3ffff97ffffffffdfdg21/bf37fffbg12/1g233/bg27/bfffffff8fffffffffd",
  "g23/bfbg15/9g36/bg11/bg42/bg17/bg57/dg29/dfdg11/dfffdg19/7g18/eg16/eefffff6g16/66g22/7",
  "g23/7g45/dg23/dff7g10/7fffff7g144/efffffffffbffffffaeg34/dffffffbg10/eg36/eg23/7g28/67",
  "g16/6fffbg42/ef7g14/dg23/dffffffffbg14/bg11/bg246/eg60/7g15/dg18/bg22/dffffffbg22/9fff",
  "fffbg10/dg17/bfbg35/bg11/9g47/dg27/dg20/eg23/7g65/eg23/eg81/eg11/eg16/dfdg11/eg11/5g23",
  "/dg48/efffff7g17/eg22/dg119/bg54/7fffbg12/77g28/5f"]

/-- Packed bitset 39 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask39 : Nat := sunMask% [
  "g110/dae5ffffffff9bg24/91ffffffffbf8dffffa7ffffffffdfddfffff5g10/9dfffbffff9e8fff9a8g1",
  "13/5g35/5g11/cg16/ceg17/5ffffdg11/c4g41/3g11/afffffacg10/6ffffffdg10/bg11/2fffff2g15/b",
  "bg25/2fffee6fffff7g16/6effff76ffffffffbfbffffff7ffbf2fffbf2ffffeg42/eg22/ccffffdg24/cf",
  "ffffeg257/bfffffeg11/cg11/eg17/bg17/ag46/eefff9f8fffffefffffffffdd4g22/dg10/9cffffd9bd",
  "fffffffffbg34/dfddfffd9dffffffffddfdg14/9fbdfffdfdg14/dd99g44/dfddffff9dfffffffffdg16/",
  "df9dfffff5ffff9fffd9ffffdcddffffffffdg23/dfdffffeefffdfcdffff8g11/effffdfdg21/ecffffaa",
  "fffff5dffffffffdf7g23/dffffff7ffdfdffffffdffffffffdfddg14/df55fffff5ffdf5fffffdfffddfd",
  "g47/dg21/dfcffffffffdffdfffffbffffffffdcg54/bffffd8g10/ddffffdg12/9g17/efffdg56/cg26/b",
  "ffffffdfbfffffffffefffff8f1fffffffff9g29/ef6g21/efeg14/dffffffbf3ffbeffff98g270/d7fffd",
  "cg10/e4efffff6g21/c6ffffefffff9g10/dd7g21/bf33ffffffffdfd5ffff9fffffffffddddg14/9f1dg1",
  "4/ddffffdffbffffffffbfbg21/bfbfffffffff9fag17/dg15/9f9g11/cg11/5fffffffffddg22/dg13/eg",
  "15/ddg28/dffffffe6ffffff5g35/cg11/5fffffcg17/6g68/dff5fffeeg21/ddfdfffdecg10/ddfffdg18",
  "/cdg10/3g30/7fffffcffff8g12/cfffffeg10/1dfffff7ffff8g118/abg35/5ffffeg11/dg11/c7ffffd7",
  "g16/9fffffe1fffff1f"]

/-- Packed bitset 40 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask40 : Nat := sunMask% [
  "g472/7g18/cg10/7ffffffdg10/bg17/3g112/eg65/cdffffdg24/dg400/d5g34/dg52/dffffffffdfffff",
  "fffddfdg16/bg23/bg45/dffffffffdfffffffffdg16/df9dfffff7ffffdfffdffffffeg95/eg22/df7g33",
  "/dffffffffdffffffffdffdg14/df7g11/7fffffffffdg72/dfcg26/ddg71/ddffffdg12/9g21/dg56/dg2",
  "6/bg24/ag65/efeg14/dffffffbf7ffbeg277/7g46/7g21/df7g33/dff7g17/dg14/9f3dg14/dg17/bg23/",
  "bfbfffffffff9g35/df9g11/dg11/5g33/dg29/ddg28/dfffffff7g42/dg11/7fffffcg17/6g68/dff5g26",
  "/ddfdffffecg10/ddg22/cg48/eg17/cg147/eg65/cfffffdg17/bfffffeffffffff"]

/-- Packed bitset 41 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask41 : Nat := sunMask% [
  "g110/dbfdffffffff9bg24/b9ffffffffbffdffffafffffffffdffdg17/dfffbffff9eefffdg259/bg17/a",
  "cg10/7g17/bg33/bg30/ee7fffff7g22/77g10/bfffffffffbg12/eg42/eg53/eg269/eg11/eg29/bg17/b",
  "g47/efffbfffffffeg11/7g52/bg34/dffdg14/ddg16/bfbdfffdfdg14/ddf9g89/5g14/dcfdffffffffdg",
  "23/dfffffffefffdffdg21/dfdg35/dg53/dg11/dg17/dfffffdg14/ddfdg69/dg10/dffdfffffbfffffff",
  "fdg61/ag10/dfffffdg12/bg21/dg56/dg26/bffffffffbg15/9f1fffffffff9g29/eg40/dffffffbf7ffb",
  "g324/ceg21/df7g33/dffdg14/dffdg14/9f3g15/dfffffdffbffffffffbfbg23/bfffffffffbg37/bg23/",
  "7g10/dg22/dg29/ddg43/dg35/dg11/7fffffcg89/7g71/dg41/7g10/eg12/dg17/dg234/"]

/-- Packed bitset 42 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask42 : Nat := sunMask% [
  "g484/affffffeg28/bg72/7g16/7fffff77g10/bg22/eg66/dg29/dfffffeg375/bf8g17/5g33/9g53/dfd",
  "g15/ddg18/bg23/bg64/dg16/df9ffffff7ffffdfffddg54/eg71/7g33/dg17/dg17/df77fffff7ffdg11/",
  "dg72/dfeg17/bffffffffdg55/bg16/ddffffdg12/dg17/efffdg108/ag82/dg11/beffff99g317/cg22/d",
  "f7g33/dfdg15/ddg16/9f9g15/ddg16/bfbg33/bfag33/df9g23/dg63/ddg28/dg62/7fffffeg116/ddfff",
  "ffdeeg10/dg23/cg48/eg23/eg22/dg223/"]

/-- Packed bitset 43 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask43 : Nat := sunMask% [
  "g110/dae5ffffffff9bg24/95ffffffffbg17/dffdfffff5g10/9dfffbffff9f8fffdfdg113/5g35/5g28/",
  "dg18/5ffffdg11/ddg41/3g17/ag11/7ffffffdg10/bg17/bg209/cg281/cg29/bg17/bg59/eg11/5g147/",
  "df99g44/dfffffffdg29/9ffffff5ffff9g11/ddg52/eg18/dg21/ecg12/dg10/7g23/dg29/ddg16/5ffff",
  "ff5g14/dffdg89/bffffffffddg59/dcg10/ddg17/9g21/dg83/bffffffdfbg15/bf5fffffffff9g70/dff",
  "ffffbf7fffeg277/7g16/5ffffff6g22/eg21/df7g33/dff7g14/dffdg14/9f3g15/dfffffdffbffffffff",
  "bg25/bfffffffff9g19/dg17/9g23/7fffffffffddg22/dg29/ddg43/dg35/dg11/7g23/6g71/7g34/eeg3",
  "4/cg11/3g36/effff8g12/dg16/1dfffff7g228/"]

/-- Packed bitset 44 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask44 : Nat := sunMask% [
  "ff2f0ffc4202f42f02ff130bf40f02f40222ff1313ff03f2fff6f2fccefef4060bfffffffe22e2f40303f6",
  "2222fdf202f4f302f62f22g217/42f1ffc6f02f62ff2f51f13fcaf8ff40f26ff1f1ff44ffffdff13f44ff6",
  "fc8f8bfffffffe2fe2f40f03fc8f8eff5f57ff5ff3fc0f22f6ff2ffefbaaffffaag10/aaf6ff22fff3f7f6",
  "f2f2fef622f6f6f6f6f67ffffffff6f2f6fff323fef2a2fffffff6ff22fffffff42f0ffc4246f44f06f413",
  "17f407f6f40226ff131ff513f7fcfefef446f6g13/7f276f40307f60206fd5646f443f6fc8f8ef52g10/6f",
  "f0fff330ff4278ff4622fff335ff53ffffef62fffffffff260ffffffff6226ff4230ff4af0ffff20ff5eb0",
  "ff42f0ffcaf8ffffffffc8f9afe9b8bfc8f8ffc8aaaff9b9bfc8afafcfebafffffffc8e8g15/8b8bfc8a8a",
  "fd8e8afecf8afe8f8affff2ffff22fffff6ffff32ffff7g11/bbffff2fffff66g10/e2g10/2fffff32ffff",
  "22ffff2ffffffafffff2ff57f5ffd5f57f51f13f51313f51713fffffffff313f73ff3fdf7f3f557f7f7171",
  "ffffffff73373f5131bf51313ff1313fffffff51f13f42f4ffc4e0fff2f0ff4170ff407fff4f62fff179ff",
  "f16g10/46fff646g16/074ffc8e9ffd0f0ff447fff40f0ff52f1ffd5656fffffff51f17f54756f54676ff9",
  "3f3fd8afffffffff546fff7263bfffffff7227afffffff5021ff5821afdcf9efdcf9afdffdfff5757fdff5",
  "7ff7777fff77ffd577ffff757fd57f7fdf757ff57f7g14/7777fd5757fd5757fd5757ff5757ff5f57f76f6",
  "ffe63f2f66f6ff6f3a3fffffff623f2ffbbfbf623fffeffaefeeffefe272bfffffffebbeaf6f323f62322f",
  "f2f22f6633af62f22ff2f0fff6302ff0f02ff1303ff1702ff5666ff9bfbff03f2g14/8e8bffffffff2266f",
  "f0303ff02f2ff131fff4f0fff0f02f43f0ffd5353f42f02f41b03f40702fff223ff9b9bf602f2fcff13f4c",
  "ff6f4060bfffffff62f62fc8b8bfc8a8bf72222f44b02f40f06f7ff3ffcff0ff6ff22fdfb9bfffffffff32",
  "6fff313f4f3f2fdf702f4fff6g13/7f373fff703f4f302fff306fffffff4ff02f6ff6ffe6262f77f73f673",
  "63f777fbf6726aff7373ff62f6fefeeaf77ff7f7f66bfffffff66ff2f66363f66262f77372fffffff66f62",
  "fc2f1ffc665ff40f13f6b3f3f62733f62233ff971bf602f3fcf613f44ff7f646fbfffffff62273f4f313f4",
  "021bf52213f44313fffffff63ffffd53fff41ffaf413fbf537fff41afaff9bfbf632fafcf6fffffffff596",
  "fbfffffffefefeff13fbf412faff16faf4f3faf63ffaf66f6ffcf6f6f55f77f65f47ffcfcef4f666ff5757",
  "fc46f6fcf646f466f6g13/666f6f64767f55757f55646f44766f44f46f46f4ffd4382f44f82f5731bfccf8",
  "af4f362ff5313f443f2fcff8af457f7f4474ffffffff6e366f77333fffffff76332f6e322f44f02f62ffff",
  "eeafaf79ff3ff13f3ff0ff2f642f2ff1bf3fecefffff7f3f646f6f606fbfffffffe2ff2ffbbfbfe8bfaf71",
  "3f3f663f2f60ff3f7ff1fffd31ff7df7ff7b31ffffffff7d3ffff933g10/71ff7d7fff7971g14/79b1ffff",
  "31fffbf9fffd31ffffffff42ffffc42faffffffff13f3f627f2f402f2ff13f3f402f2fcf6f2f4f6f6f5fff",
  "bfffffff6a2f2f493fff402f2f502f2fff3f2f4fff2f46f6ffc4302f40f02f63323f42792f40322ff1313f",
  "403f2fcf782fceffef5171bfffffff62362f403f3fc0302fffffffc4302f73f33f6af0ffcca8bffffffff9",
  "303f5971ff6a27fff9313f492fffcf603fffffff4869bfffffff6fa63fc8303f4c203f7a223f4c303fffff",
  "ff43f0ffe7f2ff73ffff45f2ff51f1ff41fffff1f1ff41ffffcff0ffc5ffff43f6fffffffffbffff51ffff",
  "c9ffff79f0ff45f0ff41f0fffaf8ffeefaffdbf9ffcbf8ffcaf8ffcafafffbfffffaffffcff9ffceffffce",
  "f8ffffffffeafeffcaf8fffaf8ffdaf8ffcef8ffcefcff53f1g14/51313f517f3f53333ff131ff553f3fff",
  "f1ff55ff7f7373ffffffff73b73f557f3fffffff51333fffffff51f13"]

/-- Packed bitset 45 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask45 : Nat := sunMask% [
  "ff2f0ffc4202f40f02ff1303f40702f40222ff1313ff03f2fff6f2fccefef4060bfffffff62262f40303f6",
  "2222f5f202f4f302f62f22g217/42f1ffc4f02f62ff2f51f13fc8f8ff40f22ff1f1ff44ffffdff13f44ff6",
  "fc8f8bfffffff62f62f40f03fc8f8aff5f57ff5ff3f40f02f6ff2ffefbaafeffaag10/aaf6ff22fff3f3f6",
  "f2f2fef622f6f6f6f6f67ffffffff6f2f2fff323f6f222fffffff6ff22fffffff42f0ffc4206f40f06f413",
  "17f407f6f40226ff131ff513f7fcfefef446f6g13/6f276f40307f40206f55646f443f6fc8f8ef42g10/4f",
  "f0fff330ff4270ff4222fff331ff53ffffef62fffffffff260ffffffff6226ff4230ff42f0ffff20ff5630",
  "ff42f0ffcaf8ffffffffc8f9afc9b8bfc8f8ffc8aaaff9b9bfc8afafcfe9afffffffc8e8g15/8b8bfc8a8a",
  "fd8a8afccf8afc8f8affff2ffff22fffff2ffff32ffff7g11/bbffff2fffff62g10/62g10/2fffff32ffff",
  "22ffff2ffffff2fffff2ff57f5ffd5f57f51f13f51313f51713fffffffff313f73ff3fdf7f3f557f7f5171",
  "ffffffff73373f51313f51313ff1313fffffff51f13f42f0ffc460fff0f0ff4170ff407fff4f62fff171ff",
  "f16g10/46fff406g16/070ffc8e9ff50f0ff447fff40f0ff52f1ffd5656fffffff51f13f54756f54676ff1",
  "3f3fd8afffffffff546fff7263bfffffff72272fffffff5021ff50212fdcf9afd8f9afdffdfff5757fdff5",
  "7ff7777ff777ffd577ffff757fd57f7fdf757fd57f7g14/7777fd5757fd5757fd5757ff5757ff5f57f66f6",
  "ffe63f2f66f67f6f323fffffff623f2ffbbfbf623fffeffaafeeffef6272bfffffffebbeaf6f323f62322f",
  "72f22f66332f62f22ff2f0fff4302ff0f02ff1303ff1702ff5666ff9bfbff03f2g14/8e8bffffffff2262f",
  "f0303ff02f2ff131fff4f0fff0f02f43f0ffd5313f40f02f41303f40702fff223ff9b9bf402f2fcff13f44",
  "ff6f4060bfffffff62f62fc8b8bfc8a8bf72222f44302f40f02f7ff3ffcff0ff6ff22fdfb9bfffffffff32",
  "2fff313f4f3f2fcf702f4fff6g13/7f373fff303f4f302fff302fffffff4ff02f6ff6ffe6262f77f73f673",
  "63f777f3f67262ff7373ff62f2fefeeaf77ff7f6f66bfffffff66ff2f66363f66262f77372fffffff66f62",
  "f42f1ffc4657f40f13f633f3f62733f62233ff1313f402f3fcf613f44ff7f406fbfffffff62273f4f313f4",
  "0213f50213f44313fffffff43ffffd53fff41ffaf413fbf417fff412faff9bfbf632fafcf6fffffffff416",
  "fbfffffffefefeff13fbf412faff12faf4f3faf41ffaf66f6ffcf6f6f55f57f45747ffcfcef4f666ff5757",
  "f446f6fcf646f446f6g13/666f6f44747f55757f55646f44746f44f46f46f4ffc4302f44f02f55313fccf8",
  "af4f322ff5313f443f2fcff8af457f7f4474ffffffff66362f77333fffffff76332f66322f44f02f62ffff",
  "ecafaf71ff3ff13f3ff0ff2f602f2ff13f3fecefffff7f3f646f6f606fbfffffff62ff2ff9bfbfe8bfaf71",
  "3f3f663f2f60ff3f7ff1fffd31ff7df5ff7931ffffffff793ffff931g10/71ff7d7fff7971g14/7931ff7f",
  "31fff9b9ff7d31ffffffff42ffffc42f2ffffffff13f3f627f2f402f2ff13f3f402f2fcf6f2f4f6f6f5fff",
  "bfffffff622f2f413fff402f2f502f2fff3f2f4fff2f46f4ffc4302f40f02f63323f40712f40322ff1313f",
  "403f2fcf702fccffef5171bfffffff62362f403f3f40302fffffff44302f73f33f4af0ffcca8bffffffff9",
  "303f5971ff6a23fff9313f492fffcf603fffffff4861bfffffff6f263f48303f48203f7a223f4c303fffff",
  "ff43f0ffe7f2ff63ffff41f0ff51f1ff41fffff1f1ff41ffffcff0ff45ffff41f0fffffffffbffff51ffff",
  "c9ffff51f0ff45f0ff41f0fffaf8ffeefaffdbf9ffcbf8ffcaf8ffcafafffbfffffaffffcff9ffceffffca",
  "f8ffffffffeafeffcaf8fffaf8ffdaf8ffcef8ffcefcff53f1g14/51313f517f3f51333ff131ff513f3fff",
  "f1ff557f7f7373ffffffff73373f513f3fffffff51313fffffff51f13"]

/-- Packed bitset 46 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask46 : Nat := sunMask% [
  "ffffffff5ab7ff7f2effdfafff4f6g22/ef6ffffffff5g17/7f77fffa26fffefffffb26ff7f6g239/3ffff",
  "fefffffbg47/bfffffag17/eg10/bg24/bg28/7g17/33fffffbg11/3g131/afff3fafffffcg33/7g19/9ff",
  "fff8g11/8fffffeg15/dg11/8fffff9bbg16/efeffffffff9fdg15/bf9fffff8effdfffffff8effffeeg11",
  "8/5fffff3g11/5g52/3bffff31ffff7g12/5g17/effff72g40/7g17/77fffffbg17/6g12/7ffffffff3g66",
  "/bffffe7g13/effffffff7f5fffff77ff7fffffff7fffdg19/d7g26/7f77ffff7fff5fffffff57ff5f57ff",
  "ffffff77f7ff7g47/37g23/3f7ffeg11/7ff7ffffffff6767ff7f77ff7f6g58/7fffff6f7ff5fffffff6ff",
  "f7f67ffffffff7377ff7f37ffff2fffff77fffbbg18/7ffffffff77g18/bffffaag10/b3g23/26ffffbg10",
  "/bbg46/717fff3f6fff7g22/76e7ff7f77ff776g28/eg28/77f7ffffffff77g10/7fe6g10/5fffffbg12/7",
  "g21/7f7g27/7f7fffb9g12/7g14/5fffff5fffff3fffff3g35/9g54/6ffff5f77ffff6fffcfceg21/7d7g2",
  "6/7777fff7f7g14/7f46ffffffffeff7ffffa6g10/eeg22/eeg28/7g17/3fffff66g122/df7ffff73g39/9",
  "g17/bb1ffffbg11/39g15/42g22/9bg17/6g28/bbfffff2f6ffcefffffbfefffff7g117/aeg10/7ffffff5",
  "ffffbg29/7dg16/3dfffff4ffff6fffffb4g15/7f3fff3fffffff2fffffffffdg19/cfffffffffbg17/3g1",
  "1/dfffffff2fff7f4g135/5ff7fffbbg27/37bg15/77f7fffffffff7g10/7f7f"]

/-- Packed bitset 47 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask47 : Nat := sunMask% [
  "ffffffff5ab7fffffeffffffff5f6g22/ef6ffffffff5g17/7ff7ffff77fffeffffff26ff7f6g239/3g65/",
  "eg17/eg101/3g137/afffffcg33/7g19/dfffffeg17/eg227/5g17/5g52/7fffff77ffff7g12/5g22/73g5",
  "8/77g23/6g12/7g80/e7g13/effffffff7g19/7g23/dg27/7f7fffffffff5g13/5fffffffff7ff7g75/7f7",
  "ffeg23/6f67fffff7ffff7g69/5fffffff6fffff6fffffffff7f7g11/bg39/7g36/b3g29/bg59/5g143/dg",
  "18/7g21/7f7g27/7f7g32/7fffffdg11/7g35/9g59/dff7g34/d7g26/7ff7fffff7g16/c6ffffffffeff7f",
  "ffff6g10/eg24/eg28/7g23/6g123/dg47/9g19/5g17/bg15/5eg41/6g40/defffffbfffffff7g226/3fff",
  "bfffffff2g29/cg27/7g11/dg11/7f4g135/dg35/bfbg43/"]

/-- Packed bitset 48 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask48 : Nat := sunMask% [
  "g441/bg72/7fffffbg11/7g131/afffbg85/eg15/dg47/dfdg17/dg23/eg233/eg46/7g17/77fffffbg17/",
  "7g12/7g113/7g34/dg30/7ffffffffdffffffff7ffdfd7g11/7g50/b7g25/7ffeg25/eg70/7fffff7f7ffd",
  "fffffff7fffff67g16/bg107/2eg64/5ffffff6g34/77g63/7f7g22/eg11/7g70/7f7g17/7g20/dfffffbg",
  "103/77g34/d7g27/7f7fff7f7g16/66g16/aeg34/eeg52/67g207/3g17/ag77/6f6fffffffffbfefffff7g",
  "226/3fffbg47/bg37/7g177/b7bg16/7f7g22/7f"]

/-- Packed bitset 49 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask49 : Nat := sunMask% [
  "ffffffff7ef7ff7ffeffffafff6feg22/ef6g26/7ff7fffff7fffefffffbb6ff7g241/bg11/bg53/eg17/e",
  "g10/bg24/bg65/bg135/3fafffffeg53/dg23/eg15/dg17/dbbg18/effffffffdfdg36/effffeg239/ag40",
  "/7g17/7g24/eg12/7ffffffff7g71/eg14/effffffff7g11/7g59/7g11/7g11/7g11/77f7g51/7g25/7ffe",
  "g11/7ff7ffffffff67f7g80/5g23/73f7ff7ff7g11/7ffffbg18/7ffffffff77g61/effffbg11/bg47/dg3",
  "9/7ff7g33/eg29/7f7ffffffff77g10/7feeg10/dg18/7g21/7g29/7f7g32/7fffffdfffff3fffff7g95/7",
  "ff7g34/d7g26/7ff7fffff7g16/c6ffffffffeff7fffffeg10/eg23/eeg52/eg208/3bg15/46g23/bg17/6",
  "g40/defffffffefffff7g224/7g13/bfffffffffdg47/7g23/7g137/dg81/"]

/-- Packed bitset 50 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask50 : Nat := sunMask% [
  "g441/bg53/7g17/37g17/7g135/3fffffffdg33/7g19/dfffffcg17/eg388/7g17/77g23/6g12/7fffffff",
  "f7g86/eg17/7ff7g31/d7g26/7ff7g16/dfffffd7g11/7g50/37g23/7f7g28/effffff7ff7g60/7fffffff",
  "7ffdfffffff7fff7f67fffffffffbg89/bg89/75ffff7g37/7ff7g59/77f7g22/eg11/5g18/7g51/7f7fff",
  "fdg12/7g20/dfffff3fffff7g35/9g59/dff7g34/d7g26/7ffffffff7g14/7fc6g17/6g10/eeg23/eg46/7",
  "fffff67g122/dg85/dg16/ag70/bbg10/defffffbfefffff7g117/bg53/7g17/3g11/efffffbg18/3fffbg",
  "65/3g161/5ff7g32/3fbg15/77f7g20/7f7f"]

/-- Packed bitset 51 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask51 : Nat := sunMask% [
  "g443/affffeg18/efffffffffafbffffaafffffeg15/efeg10/bbg10/7g17/6fffcf2g15/caaefffffffff",
  "bf7fffffefffff6g16/77ffffffffdf0efffefeffffffffdf8effag13/afffbfdfffffffffeaag17/bffff",
  "fffffbg37/dfffbfefffefdfffffffffcfffffdfdfffffffffcaeg10/afbfffffbffffffffefdg41/affff",
  "fefffff2fffff7g35/eg11/bg23/2g17/6g123/afafffff7g10/eafffffffffbg11/eg29/bfbfffag11/bf",
  "7g12/7ffffffffdff7g20/bbg42/9fffbg11/df9g53/dfffdff7g16/77ffffffffdf5g11/5fffdff7ffeff",
  "ffffff6ffeffffffffbffffffffeffeg17/effeffeffeffbg11/ag14/affag32/dff7g62/dff7g10/7ffff",
  "f77ffbffffffffbffbfbfff9fdg11/bfffffffffbffbffff9bffefffff9f9bffffffffeffag14/bffeffff",
  "dg23/2fffffdbfffffffffbbeg11/7ffffaag23/3g10/52fffbfeg10/66ffffeg28/eeg10/ef7ffffeffff",
  "ff7g28/67fffffeg10/6fffbfdfffff7fffbg18/bbg12/7ffffbfffffffffdffbg20/9f5fffbffbg14/bg1",
  "1/bfffffbg23/bg65/eg20/7g21/ef7fffff7ffeg17/eef6g11/7fffefeg11/6g16/afffff7bg23/3ffffa",
  "afffff7g16/6g18/bg10/2eg112/dfffffbg11/dfffffffffdbg22/dg31/9g21/effffffffag20/dbg25/e",
  "g14/eff3ffffffffdfffffeffeg11/6ffffeffffffaffffbg28/bfbffffaafffffeg29/eg16/bg11/effff",
  "fffffdff7fffffffffeg11/eg16/dfdg10/e77g10/57g20/bfdfffff6fffbfffffdg35/dfffffbg29/bfff",
  "ffff5g148/bbg10/bfbffffffffdff7ffffbg11/73g17/bg10/5f"]

/-- Packed bitset 52 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask52 : Nat := sunMask% [
  "g520/bg11/7g21/df6g15/cefeg11/7g28/77g10/4ffffeg10/dfceg16/afffbg79/dfffbfeg15/dfffffd",
  "g11/cag11/ag18/dg41/ag11/bfffff7g47/bg23/7g17/7g123/bfag16/eg10/bg43/bfffeg13/7g21/dg2",
  "3/bg43/9g15/df9g53/dg24/7g10/dg11/dfffdff7g131/7g65/7g10/7fffff77g14/bfbfff9g23/bfffff",
  "ffdfffffffff9f9g35/dg23/2g18/eg16/eg24/7g11/6g16/eeg33/eg11/eg42/eg17/eg11/7fffbg32/7g",
  "14/dg65/bg23/bg86/7g21/efffffff7g21/eg13/7fffeg13/6g16/eg35/eeg22/6g172/bg54/dg30/eg20",
  "/dbg43/7g14/eg14/7g11/eg41/eg64/efffffffffdg41/dfdg10/eg12/5g29/7fffbfffffdg41/bg37/7g",
  "148/bg11/bg18/bg11/77g28/5f"]

/-- Packed bitset 53 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask53 : Nat := sunMask% [
  "g443/bg33/bfbg52/7g17/7fffeg17/eag11/bf7g11/7g16/7g16/eg16/ag13/bfffbfdg29/bfffffffffb",
  "g37/dg11/dg15/dfdfffffffffcag11/afbfffffbffffffffefdg273/afafffff7g10/eg10/bg11/eg31/b",
  "fffag11/bf7g21/dg67/9g15/df9g57/dff7g26/dfdg11/dfffdff7g128/dff7g62/dff7g10/7fffff77g1",
  "30/dbg11/eg16/ag24/bg10/defffffeg10/efffffeg28/eg54/67g16/efffbg11/bg32/7g14/dffbg20/b",
  "fffffbffbg14/bg11/bfffffbg23/bg218/7fffffeg194/dbg22/dg62/eg20/dg41/eff7ffffffffdfffff",
  "effeg11/6g11/ag35/bfffffafffffeg68/dg12/eg11/eg16/dfdg23/5g23/dfffff7g89/5g148/bg11/bg",
  "13/7g16/77g28/5f"]

/-- Packed bitset 54 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask54 : Nat := sunMask% [
  "g443/bg33/bfbg52/7g54/7g11/7g16/7g16/eg30/bfffbg13/bg65/dg21/dfffffdfdfffffffffceg11/a",
  "fbfffffbffffffffefdg53/bfffff7g47/bg23/7g17/7g123/bfafffff7g10/ebfffffffffbg43/bfffeg1",
  "3/7g12/7ffffffffdg67/9g15/df9g53/dfffdff7g28/dg11/dfffdff7g128/dg68/7g10/7fffff77g130/",
  "dg11/beg16/eg24/3g11/2g16/e6g33/eg11/effffffeg35/eg17/eg15/bg32/7g14/dffbg22/7g39/bg23",
  "/bg108/eg29/eg17/eg13/eg47/3fffffafffff7g212/dg31/9g30/eg20/dg44/7g14/eg14/7g11/affffb",
  "g30/bffffeafffffeg46/bg21/dg41/dfdg11/7g11/5g29/7fffffffffdg35/dfffffbg37/7g191/77g28/",
  "5f"]

/-- Packed bitset 55 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask55 : Nat := sunMask% [
  "g448/eg18/efffffffffeffffffaefffffeg17/eg10/bg11/7g17/7fffeg18/efeg11/7g11/6g16/77g15/",
  "eg30/afffbg11/eag18/bfffffffffbg37/dfffffefffffdfffffffffefffffdg11/ceg11/ag16/efdg273",
  "/afag16/eg10/bg11/eg29/bfbfffeg13/7g21/dg24/bg42/9g15/df9g53/dffffff7g26/dfdg11/dfffdf",
  "f7ffeffffffff6ffeg17/effeg17/efffffeffeg14/eg50/dff7g62/dff7g10/7fffff77ffbg11/bfffffb",
  "g23/bg11/efffffbg11/effeg63/bfeg16/aeg34/deg16/eeffffeg28/eg25/7g28/eg17/efffbg11/bg32",
  "/7g14/dg23/9g23/bg11/bfffffbg23/bg86/7g23/7fffff7ffeg17/eff6g11/7g17/6g47/7g28/6g29/6g",
  "113/dg27/dbg54/9g30/eg20/dg26/eg17/7ffffffffdg20/6g11/eg41/efffffeg68/dff7fffffffffeg1",
  "1/eg16/dfdg23/57g22/dfffff7g89/7g148/bg11/bg13/7ffffbg11/77g28/5f"]

/-- Packed bitset 56 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask56 : Nat := sunMask% [
  "ffffffff66efff7f2fffffbfffffffffeaag29/bfffffffffefefff777ffff22ffffefffff33g240/effff",
  "7g11/eeffff7g41/7fffffeeg16/eg10/bg24/bg12/7g29/7ffff77ffffb7g10/37g20/df77ffff7fff57f",
  "fffceeeffff7fff77f7g28/77fffffffff64fffdefffffffeffdfceg16/afff3fbffff7ffffffaffffffff",
  "f7g29/66efffffdg16/bbfff7feg15/dfffffdfdfffcfefffcaeeffffbfffeafefffffeffffffffdfdg36/",
  "effffeefffffffff2bfffff7g23/bg23/bg10/6fffff77ffffe3ffffeffffffbfffff7g117/efffffbfaff",
  "f3f3fffeffffffeafffffffff37g34/777fffffbfffeffffff7ffff7f6g12/7ffffffff5g20/7ffag42/7f",
  "fffcg11/dg11/7ffffffff7ff7g11/dg11/7ff7ffffdg21/7ff7ff7fd7ffffdfffdffffffff7ffdfd7g117",
  "/3a7ffffffff9fbffff77g15/23feg26/aeeffff7fffffff7ffdfffffff3fffff66g16/bfffdfdg11/bg17",
  "/dfffffffffdf9fffffffffefffffffdg41/2effff9g11/affffff7fffff6ffffcg24/7ffff5ffffff6g16",
  "/e6g14/7f77g15/affffff77fff6f6ffffeg24/7fff7f7ffffeg15/7feg10/7ffff3f7fffffffff7777fff",
  "bg10/33f7g14/dg18/7d7fff37g10/3f7g14/7g11/3fffff7ffffffffeffffffff3g59/7g17/7f77ff7f5f",
  "ffefeffffeeefffffffffeffffffd7g20/76ffff7777fff7d7fffeg12/46g16/aeg10/effffbfeffff3g11",
  "/eeg21/767fff77g23/67g124/7fffff3g10/bffffff3g46/b9g10/3bg15/67g10/3fffff67f7ffdbg10/6",
  "7g28/bff7fffffffff3f6ffcffffff3fefffff7g16/bfffffbg24/efffffeg10/bg22/bfeg10/beg26/9ff",
  "fffd77g11/bfffb3g16/9f9g11/77fff757ffff17fffffffffbg16/7g11/dfbfffffffffdfffffff3g21/b",
  "g17/7g19/3fff7f7g129/dfdfff57f7g10/7ffff7ffffffdg21/7f77fff7g10/dg15/"]

/-- Packed bitset 57 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask57 : Nat := sunMask% [
  "ffffffffeeffff7fffffffbg64/bfffffefffffbbg329/eg10/bg24/bg53/bg11/bg21/dff7ffffffff5g6",
  "0/6cfffdeg12/eeg20/3fbg81/7feg15/dg11/dfffffdbg19/eg10/dg36/effffeeg238/bg65/bg10/7fff",
  "fffeg12/7ffffffff7g71/cg11/dg11/7g11/7g204/7f7g130/bg29/bg60/effffbg11/bg17/dg36/7g16/",
  "eeg14/7ff7g34/eg51/7feg10/7g19/7g57/3g11/7g16/7g11/3fffff7g95/7ff7ff7fffffefeg23/d7g33",
  "/7d7g16/c6g17/eg10/eg23/eeg52/eg131/bg10/bg65/3bg15/67g10/3g12/bg53/7f6ffcffffffffefff",
  "ff7g238/bfffffffffdg71/7g137/5ff7g78/"]

/-- Packed bitset 58 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask58 : Nat := sunMask% [
  "g520/bg11/7g23/7fffff7g24/7g28/7g10/e4ffffeg30/bfffbg13/bg39/eeg46/dfffffdfdfffffffffc",
  "eeg10/ag18/dg59/7g47/bg23/3g17/7g117/efffffffafffff7g10/eafffffffffbg43/bfffeg26/7ffff",
  "ffffdg23/bg59/dg55/dg35/dg15/dfd7g118/a7ffffffffdg53/eeeg12/7g10/7fffff66g124/2fffffdg",
  "11/bg17/cg24/7g11/6g16/eeg33/eg11/effffffeg35/eg17/eg48/7g14/dg25/7g39/bg23/bg108/eg29",
  "/eg17/eg13/eg53/eg250/dg27/eg23/dg44/7g11/6ffeg14/7g16/bg36/eg10/bg171/dg79/7g137/dg29",
  "/dg23/77g30/"]

/-- Packed bitset 59 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask59 : Nat := sunMask% [
  "ffffffffeeffffff2fffffbg11/bg52/b2ffffefffffbbg245/7g83/eg35/bg53/bg11/bg23/7fffff7g24",
  "/7g28/7g10/e6ffffeg12/eeg16/bfffbfbg51/eeg46/dg17/dg12/ag18/dg52/eg54/bg10/eg11/e3ffff",
  "effffffbfffff7g117/efffffffefffff3g21/bg43/bfffeg26/7g32/bg59/dg230/7ffffffffbg24/bfeg",
  "26/aeg156/2fffffbg11/bg12/7ffffdg36/7g16/eeg45/efeffffeg53/eg46/bf7g39/b7g10/bg28/bg23",
  "/bg170/eg53/eg184/bg65/dg10/bbg15/eg11/bg68/6ffeg14/7g238/bfffffffffdg67/bfffff7g161/d",
  "g23/7g31/"]

/-- Packed bitset 60 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask60 : Nat := sunMask% [
  "g466/bg53/bg11/7g21/df7fffff7fffffffffdg43/77fffffffffe4ffffeg10/dfceg16/afffbg53/eeeg",
  "22/bffffffeg15/dg17/dbg30/dg41/eg233/efffff7g65/bg17/7g12/7ffffffffdg83/dg55/dg24/7g23",
  "/7ffdfd7g182/eeg13/7g17/7g16/bg17/bg29/bg59/2g17/bg42/7g11/6g16/eeg52/eg24/7g28/eg102/",
  "7g26/bg140/7g21/eg13/7g17/6g16/ag35/eeg22/6g172/bg54/dg10/bg16/eg23/dbg55/6ffeffffffbf",
  "efffff7g236/dg11/dg29/bg37/7g191/77g30/"]

/-- Packed bitset 61 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask61 : Nat := sunMask% [
  "g433/7ff6fffffeeffffaeg34/66f7f6f6f7f7fffffffff7f6fffff337ffffbg11/76g115/7g11/6ff0fff",
  "bbg27/eff6fffffffffb79ffffffff7f77ff7f31g10/e6ffdfbdff6bf2g15/9fbffe9bg27/cg11/cdfdg15",
  "/bb9fff9e8fffdfdffedfdffebf8g218/6ff6ffffeffffff8g40/6fff6f7g17/75ffffffffdff5ffcfffff",
  "6ff7fffbfffffff57fffffffddff7g31/7f7fff7b7fffffffff7f37ffffffff7ff1ff5df5ffffffffddf9g",
  "11/57fdff57fffff7g25/dff57fff7f7g16/77ffff77ffdf57fdff5fffdf57ffdf57f7ffeffffff6feffef",
  "feg29/effeefefffefeb7fffffffffefbeefff3f7f7b7e7ffffeefefbg12/7fffffffffdf77fffff7g38/d",
  "g18/777ffd6f7ffdf7fffdf7fffdf77ffbfffffffdfffbfafff9g28/dffdffffffffd9f9g11/eeffbf9g11",
  "/eefffffeff9f8ef7ff7fffff1ff6ff26fdfbg30/6efeg17/7fb77fff717f7f746ffff46g11/6f6ff6ffff",
  "e66f7ff77fefff7g25/efffff7fff7fff7fffffffffefffefff7f7f7f667f7ff76fffffff6ffefffbf7fff",
  "ff5fff9f97g34/57fffffffff7g11/277fff717ff9e9ffffe57ffd357fffffff6bg10/49ffefc9bg27/cg1",
  "2/97fffffffffefffefff3fff79g10/cf3fefeg17/5df77fedg28/eff46f6f6f6g13/7f6f6f7f7fff7d7f7",
  "f5de46fcd7f6f6ff66ffff6fffffaefcffa6fdg35/efff7fcg11/eff6ffffff7g10/76feff76feff26g11/",
  "effdfffffdff7g29/7fffff6ffdg23/dffeffdff7fffffeffdffff7g18/bg34/7g26/bfffffdg11/dfffff",
  "fff6bffffffafeg41/6f6fff7f5g13/afef7bbfff7f6f6fddefefff3f6f6fff7f7fffffffff6f4fff6febb",
  "f7g29/6fffffff597fffffffff6f3f6f7f7fffff7fefffffffcd3f6f7bff7fffffffffaafffffffffbbf7g",
  "37/4b79ffffffffefaefffb317ffff07f7fe67fef377ffffffffbf6fffff2ff7bffffcdg28/cfffffeffff",
  "feg17/7bg13/efffdf7g116/7bf7g50/7fff7f7b7bffffffff7ff77f7f7f7fffffff5dff7fffffff59f1f"]

/-- Packed bitset 62 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask62 : Nat := sunMask% [
  "g448/eeg34/eefffffffff7g11/6fffff377g17/6g130/2fffbg31/efffffffffbf9g11/7fffffdg11/eff",
  "dffffffff6g341/eg46/7g17/77g23/7g12/7g11/7g94/5ffdfff7fffff7g25/dffd7g22/77ffff77fffff",
  "ffdffdfffff57ffdf57g11/7fffffffeg29/eg12/b7fffffffffeg48/df77fffff7g57/7f7ffffffffdfff",
  "ffff7fffff77g14/bfbg32/dg11/dg14/eeffbg25/eeg10/9ffeff2ffdg56/7ffff7g12/cg22/ef7g11/7g",
  "49/efffefff7f7g19/effeg11/5fff9fbg46/7g17/7f7g10/dffffff7g20/dffefc9g28/cg12/9g10/efff",
  "eg43/ddf77g34/d7g21/ef6fff7fffffffffdffcffdfffffeff66g13/effa6g55/eff6ffffff7g13/eff7e",
  "feff66g208/dg16/ag65/efeffbbg10/defffffbfefffff7g117/bg13/7g39/7dg10/eeffff357ffffffff",
  "fefffff377g16/3fffbffffeg29/eg30/bg13/efffff7g177/bfbg11/77fff7f7fffffffdg11/dff7f"]

/-- Packed bitset 63 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask63 : Nat := sunMask% [
  "g448/eg35/eefffffeg28/bg11/7g131/afffbg41/bg37/dfffffeg341/ag89/7g21/dg67/9g15/df9g53/",
  "dffffff7g17/7ffffffffdfdg11/d7ffdff7g11/6g41/efffffeffbg32/eg26/dg47/dg23/dff7g10/7fff",
  "ff77ffbg11/bfffff9g41/bg14/eg17/eg64/eg35/5g23/eg54/7g28/effffffeg10/efffbg11/9g38/7g3",
  "2/dg23/bg11/9fffff9g65/dg74/7g23/7g11/7fffeg13/7g76/6g23/7fffff6g12/effdfffffdg32/7fff",
  "ff6ffdg23/dffeg14/dg91/dg11/dg18/eg83/efffff7fffff7g11/6g41/6g35/eg11/7fffff7g10/eg53/",
  "dg11/eg11/57fffeg16/bfefffff2fffbfffffdg79/7g174/7ffffbg11/77g28/5f"]

/-- Packed bitset 64 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask64 : Nat := sunMask% [
  "g448/eg35/eeg21/6g12/bg11/76g130/afffbg54/7g24/dfffffeg15/dg47/dfdg41/eg233/eg89/7g89/",
  "bg71/dg24/7g22/d7ffdff7g11/7g50/bg59/dffffffff7g63/7f7g10/7fffff77g14/bfbfff9g31/dffff",
  "fffff9f9g12/eg46/2g60/7fffffffff756g17/eg77/eg28/eg11/7fff9g38/7g34/9g10/7f7g26/bg140/",
  "7g21/6f6fffffffff7f7g17/6g16/ag59/6g23/76ffff66g196/dg11/dg16/ag67/efffffffff6g11/7fef",
  "ffff7g117/eeg12/7g40/dg10/eg12/57fffeg24/2fffbfffffdg79/7g177/bfbg11/77g28/7f"]

/-- Packed bitset 65 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask65 : Nat := sunMask% [
  "g436/7g11/ag35/eefffffffff7g11/6fffff33g18/eg130/0fffbbg30/6fffffffffb7g12/7ffff3g17/b",
  "g336/6g11/cg46/7g17/75g27/bg115/d7g40/d7g23/7g16/dfffffd7g17/6g41/effffffffb7g48/7ffff",
  "fffffdf7g64/77fffffffffdf7fffdf7fffffffffbg11/bfbg60/effffbg35/1g10/bg59/7g30/6fffff76",
  "g51/7g13/efff7g13/6g14/bfffffff5fff9fdg46/7g11/67ffff75g10/e57ffdfd7ffffffffbg11/9ffff",
  "fdg41/97g17/3g17/3g22/dfffffdg54/6f7fff7g13/7ffd7g12/6g11/eg59/6g17/7effff7eg17/efffff",
  "fffdg32/7ffffffffdg29/dff7fffffeg26/bg61/bg17/dg18/eg41/6g21/efeg14/defefff3f6g17/7g41",
  "/7g21/7f7fff7g17/3g18/bfffffffffbg41/bf9g10/eeg16/ef7fff3g10/bf6fffff3fffbfffffdg73/ef",
  "ffdf7g177/bfbg11/77fff7g10/dg15/"]

/-- Packed bitset 66 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask66 : Nat := sunMask% [
  "g12/00ff55ffffff75ff75ffffff20ff5fffffff11fff715ff5599ffdd02fffd44ff6591ff5f33fff700ff",
  "f420ff4ffffffff30044ffffff050094fffffffd446457444c210015ffffff010f06111115fbd99d0380fc",
  "456cf591900f9d9b9d2153f421000fffffffffaaeefffffff888dcfffffffeeefef988cdf88cfdfffffffd",
  "8bcef9b9ddfb99fdfeccccffccecf999dff9dfddf9caecf888cffffffff5f55fffffff6f675fffffff6564",
  "6f64f64f74645fffffff646f4f75755ffdfddf66644f64746fffffff75755ff4664f646cffffffff98c88c",
  "ffffff584096ffffff55d575f04004744c5fffffff924306f1d1159bdf9d12400d7444649fc88f11511510",
  "521c70408g115/88000effffffaa2f36ffffffdd55f5d95115aa22f7ffffffc983069911159ff99f8a000e",
  "cc457488c02ff95117884204a8000g115/99f88fffffff02f01fffffff46f6ff40ff2fa0f0fffffffff0fb",
  "0f11f11fffffff57f55f44f46f80f40f99f99f00fa0f20f00g115/20f00cg18/77ff7f75f55d20f01dffff",
  "ff20f30e39f11dfdfddd22f00effffffaaf88fffffff39f33dg12/000f0cffffff000254ffffff54446440",
  "0f04g12/55575731159599999d02008cffffffa2bf2f99999fffffff20000fffffff31111dg18/5555f551",
  "1115g12/911317111195999d9d1b111f755575ff9b1f911115d557d5b1131fffffff00f005ffffff44f454",
  "ffffff44f66440f02420f01fffffff10fb0e11f115ffffff02f00c44f4fffffffff3f73700f2fc20f00fff",
  "ffff040004fffffff40015ffffff44f464f44c44644455ffffff0403061d91159d9f9d8e888c4ff5f48c80",
  "0f15111706fa44f60f4fffffff9999dfffffff05005fffffff47c4ffc1006f21105ffffffff1435f19115f",
  "9999df03004f45446fffffff3333ff01464g13/013185ffffff200194ffffff6667e64645c420cfd5fffff",
  "ff003b67f75d5d99f9d6223ae4455f48081ff915995g18/9a8c8cffffff988c9cffffffdfdfecda8f8cbc8",
  "c9dffffff988f8e999dbd999d9d9a8c8cffffff998c8f999d9d9afeacb88fffffffff0f00c4fffffff0005",
  "6ffffff544474408044200055ffffff888bcf911155fbbbff02124c44446480804fdddddd106244aaaaeff",
  "ffffff85124fffffff41194fffffff67766f13004f0101dfffffff15307f13115f9999df2100cfc54e4f4d",
  "00ff19115f05224f1300fffffff332227ffffff646455ffffff644665610025200115ffffffa88baf3f199",
  "5b9999d22f01d75d575a2a32f39f9152252052f000fffffff830f46ffffff8f2fd6ffffffc54f66fffffff",
  "f2f57ffffff918f56b99fdf999fdf9b0f4ee5cff6818fffffffffa36f6ef30f4fffffff111915fffffff11",
  "115g12/51111531f115ffffff111317333f37d9999d13113d75557591b11f11111d115f1773111fffffff4",
  "00486ffffff6226f6ffffff4444ee400486642497ffffff4f078e7337b7dffd9f42048f4f44f6c084af551",
  "797484e86e88c8fffffff100f14ffffff222236ffffffd44674c00004b888fdffffff000326555575f9999",
  "d02010ccccceca3af2f111315006204200f4fffffff082024ffffff08f215fffffffe6666c9200428f015f",
  "fffff0af3061f3115bbbbbf2a200d5c64e498a00ff9733528620428200fffffff10008cg18/5444e45100c",
  "43111f5ffffff10038e111f95d9999dfb119d545cecffffff111195114aa6bff88fffffffc4dd46ffffff8",
  "02316ffffffc44566ffffffa889ffffffff888b8e911117f99f9f82012efdfdff80818f91111fa2f32ff44",
  "f4g116/8ac8cfffffff000fcfffffff666fef1221cf8423dffffffff0f0ff1111dfd999df200fcf4446cff",
  "c08ff1111df8cafcf0001fffffff"]

/-- Packed bitset 67 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask67 : Nat := sunMask% [
  "g12/00ff55ffffff55ff75ffffff20ff5fffffff11fff711ff5599ffdd02fffd44ff6591ff5f33ff7700ff",
  "f420ff4ffffffff10004ffffff010014fffffff54464554444210015ffffff010f06111115f9999d0300fc",
  "4544f591900f999b9d0153f421000fffffffffaaeefffffff888dcfffffffeeefef988cdf888fdfffffff9",
  "8bcef999ddf999fdfeccccffccecf999dff99fddf9caecf888cfffffff75f55fffffff6f655fffffff6564",
  "6f64f44f74645fffffff646f4f75755ffdfddf66644f64746fffffff75755ff4664f6464ffffffff98c88c",
  "ffffff104016ffffff555575f0400474445fffffff104306f1511599df9d12400d5444649fc88f11511510",
  "521430400g115/880006ffffffaa2f36ffffffdd55f5d91115aa22f7ffffff8903069911159ff99f8a000e",
  "cc457488802ff91117884204a8000g115/99f88fffffff00f01fffffff44f4ff40ff2f20f0fffffffff0f3",
  "0f11f11fffffff57f55f44f46f80f00f99f99f00f20f20f00g115/20f00cg18/77f77f75f55d20f01dffff",
  "ff20f30e31f11dfdfddd22f00effffffa8f88fffffff31f33dg12/000f04ffffff000014ffffff54446440",
  "0f04g12/55575711111599999d02000cffffffa2bf2f99999fffffff20000fffffff111115g18/55557551",
  "1115g12/11131711111599999d13111f555575ff931f11111555575531131fffffff00f005ffffff44f454",
  "ffffff44f46440f02420f01fffffff10f30611f115ffffff02f00c44f4fffffffff3f33700f2f420f00fff",
  "ffff040004fffffff40015ffffff44f464f44444644455ffffff0403061511159d999d8e888c4ff5f48480",
  "0f15111704f204f40f0fffffff9999dfffffff01005fffffff4544ff41006f21105ffffffff1035f11115f",
  "9999df03004f45446fffffff3333ff01424g13/011185ffffff000194ffffff6667e64445c4200f95fffff",
  "ff003b65f55d5999f9d2223ae4455f48081ff111195g18/988c8cffffff988c9cffffffdfddecd88f8cb88",
  "c9dffffff988f8e999dbd999d9d9a8c8cffffff998c8f999d9d98feacb88fffffffff0f0044fffffff0005",
  "6ffffff544474400044200055ffffff888bcf111155bbbbff02124c44446480804fdddddd104244aaaaeff",
  "ffffff01124fffffff01114fffffff67766f11004f01015fffffff11307f11115f9999df2100cf45464f09",
  "00ff11115f05224f1100fffffff332227ffffff644455ffffff644465610025200115ffffffa88baf3f111",
  "5b9999d22f01d755575a2a32f31f1152052052f000fffffff810f46ffffff8f0f56ffffffc54f66fffffff",
  "f0f57ffffff910f56999fdf999fdf930f4ec54ff6818fffffffffa36f66f10f4fffffff111115fffffff11",
  "115g12/51111531f115ffffff111317333f3799999d13113d55557591911f111115115f1731111fffffff4",
  "00486ffffff6226f6ffffff4444e6400486600497ffffff4f07867337b7dffd9f42048f4f44f6c084af511",
  "797404686e88c8fffffff100f14ffffff222236ffffff544474400004b888fdffffff00032655557599999",
  "d02010ccccceca3af2f111315004204200f0fffffff082024ffffff08f015fffffffe666649200428f015f",
  "fffff08f3061f3115bbbbbf0a200d5c646498a00ff9333508620428200fffffff100084g18/5444e451008",
  "43111f5ffffff100386111f9599999df3119d5454e4ffffff1111951142a6bff88fffffffc45546ffffff8",
  "00116ffffffc44566ffffffa889ffffffff888b8e911117f99f9f82012eddfdff80810f911117a2f32ff44",
  "f4g116/8888cfffffff000fcfffffff666fef1001cf0003dffffffff0f0ff1111df9999df200fcf4446cff",
  "800ff1111df8cafcf0001fffffff"]

/-- Packed bitset 68 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask68 : Nat := sunMask% [
  "g13/bg11/7ff7g20/3fff7g13/7g11/bg11/bg44/6fffffff7g11/6fffeg13/7g15/efffffff6g30/afaff",
  "fffffffefefffffbg17/beg14/eg11/bg11/bfaeffffbg129/bfabeg15/aff7f7fffffffffbafbaeg12/7f",
  "7g21/33fb3f7773g128/baffbefffffffff7f7fffbffbffff7ffffffebf326g12/aafffefffffffeffafff",
  "ffffeefe6fbff37g128/efabfffffff6ef6ffffffffbg12/2fb3g13/77ff7fffffffaaffbfffffff2ffabf",
  "fff37g140/7ff7g11/bffffffffbff3g14/3fffeg19/bg148/777ff7g18/bf7f37g12/3b7f3g20/7g31/ef",
  "fffffffeefffeg18/72fbbg38/2fag27/effbfffffff6fff66ffffffff7fffffffff2f7ff6g24/aeffafff",
  "ffffb7ff7g28/afffffffff7f6fffffbg15/3737g38/7ff7g26/afbbfffffff6f77eg20/a73bg14/b7fbff",
  "ffffffbg68/bg26/affbeg51/ag10/7f7ffffbffff7g12/beg15/7f7eg21/e6g145/7777g21/bffbg13/33",
  "ff7fffffffbbffbfffffffbbfbbfbff37g19/bffffefffffff77feeg11/7ffffffb7fff7g14/7ffeffffff",
  "abg11/3ff6fff7f7g139/7f77efffffffff7fbfffffffff77bg13/62g10/efffafffffffeffeag148/7f6f",
  "ffeg14/7ff7f6g12/eg23/effefffff7g32/777ff7fffaff3g11/3773feg14/7fbg19/b3fbffbffbg21/ef",
  "fbefffffff6fff6g21/beeg13/2fffefffffffbg11/afbag134/efbfffffffff67g64/afbg14/"]

/-- Packed bitset 69 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask69 : Nat := sunMask% [
  "g13/bg65/bg11/bg106/eg30/afafffffffffefeg39/eg11/bg11/bffeg134/bfabg74/bffbg133/bfffbg",
  "19/bg194/abg19/bg41/bg11/efffbg161/bg241/bbg131/bg29/eg64/eeffeg40/ag11/eg108/eg41/bg4",
  "81/bg66/bg11/bffeg161/bg26/eg22/efffbg187/eg23/eg141/bg77/ag229/"]

/-- Packed bitset 70 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask70 : Nat := sunMask% [
  "g448/beg18/7g195/beg18/bg29/effffeg24/bfff7g131/bg19/bg33/7fffffffag11/3fffbffff77g186",
  "/eg210/bfff7g161/bg21/7g39/bg11/bfff7g107/7g83/bg77/bg29/bg105/7f7eg22/7g199/bg11/bffb",
  "bfbff37g19/bffffeg50/7ffeg28/7g155/bg53/bg265/3g31/7fbg19/bffbffbffbg24/bg54/eg21/bbg2",
  "29/"]

/-- Packed bitset 71 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask71 : Nat := sunMask% [
  "g156/eg41/eg246/bffbg32/effeg46/bg128/beffbg19/bg11/efffeg14/eg28/bffbg372/bg241/bg90/",
  "eg41/afag30/bg61/bg11/bg195/bg197/eg40/eeg307/abg11/bg164/bg25/eag22/efffbg187/eg23/ef",
  "feg50/bg53/bffbffbffbg21/effbg35/eg14/ag23/affag134/eg77/efbg14/"]

/-- Packed bitset 72 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask72 : Nat := sunMask% [
  "g190/efffffffeg246/bfag75/bffbg133/bg23/bg45/eg146/eg65/ag176/bg50/bg190/bg132/eg94/bg",
  "11/bg32/ag159/bffbg77/bg26/affbg52/eg320/bg66/bg11/bg164/bg26/eg22/efffag265/bg33/bg19",
  "/bbg83/bg23/bffag229/"]

/-- Packed bitset 73 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask73 : Nat := sunMask% [
  "g110/d6e5ffffffff9ag22/bf95ffffffefbg21/effff5fffaffff9f9dfffbffef928g119/5fffffff7g23",
  "/7fff5fffffff7fffffffffdfffffffefffffffff7fffffff7fff5fffff5ffffdg12/cdg30/7fff5g17/9g",
  "11/7fffff6cg10/9fffff1dg123/ecg11/bg19/bg11/effbfebff99fffffffeffffeg24/bfff8g119/cfff",
  "ffff6fff3g19/bg17/bffddg13/6ff76feffdffffff9f3fff5faff50g118/64dg34/5dg15/99g11/7effff",
  "fffff8g11/b3dg122/df5dg44/dfffffdfdg11/7fffffffffdbffbf9f15ffffd5bf9b1g11/55ffffff6ffc",
  "5g19/bfff9fffffffbffbfefffbffffffffefff7e7ff7g20/6ff44fffffffffdfdfffffffff9f5g23/5fff",
  "ffff3f9fffbfdg21/bfffffff9f5fbfff55ffff5fffffffffdg35/dg11/dfffbfddg26/bfffffbg29/3ff9",
  "g20/3g20/ddg13/7ffffffffdffbfff9g21/dfdfffffffffbc9g21/9f9dg14/dfbg21/beffffdf9dffffbg",
  "15/d6c5ffffffffdcdg33/9bg18/7effffffffbaffffdfddfffb77ffbeg119/eefffffffeffedg19/bf9f9",
  "dffffffaf9g27/affbffffffddbffbbfbfbaag19/eg40/6g16/7eeffff6eg21/6g21/df1g31/7fdff7g24/",
  "bfbfff7f9f3dffffff7g13/dfefffffffffbg23/bf9fffffffff9fffffffbg21/dfffffbf9fffffffffbg1",
  "22/dffffff6g28/dffffff7ffff7g18/7ffff6g66/3f9ff5ffffff7fb7febfffbg17/ecffffff3fdf9d3g2",
  "1/cfffffffafff1g31/affbfebffb9g12/effffffaff9ffbfff1fbfff3g178/9g23/dg11/bfffff5ffffff",
  "ff"]

/-- Packed bitset 74 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask74 : Nat := sunMask% [
  "g180/eg287/7g39/6eg16/3g137/bg19/bg11/eg17/eg29/bg406/efffffffffeg11/bg192/7g17/77ffff",
  "f7bg64/eg102/7g39/7fffff7fffff7g238/ebg23/bg82/eg54/7eg22/7g157/bfffbg37/affbffffffffb",
  "ffbbfbffbg61/7g17/eeffff6eg21/7g55/7ffff7g24/bfffff7fff7g59/bg223/7ffff7g23/6g66/3g11/",
  "7ffffeg22/efffffff3fffffbg33/bg36/efffbg13/efffffffffbg12/bg178/bg35/bg14/"]

/-- Packed bitset 75 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask75 : Nat := sunMask% [
  "g110/dee5ffffffff9g25/95ffffffefbg21/effff5g10/9dfffbffff9f9g119/5fffffff7g23/7fff5fff",
  "ffff7fffffffffdfffffffeg21/5g55/7fff7g17/9g11/7fffff6cg10/9g130/ecg43/efffffffffdfffff",
  "ffeg33/dg372/dg16/bg36/dg124/7g53/dg11/7g17/dffffff5ffffdg11/ddg60/eg57/7g23/5fffffff7",
  "g39/5ffffff5ffff7fffffffffdg81/bfffffbg32/dg41/dg26/bfff9g21/dg110/5fffffffffeg77/bf7g",
  "281/7g16/7feffff6g22/7g21/df7g31/7fdff7g30/7f9f3dffffff7g13/dg11/bg23/bf9fffffffff9g37",
  "/9g132/dffffff6g28/dffffff7ffff7g18/7ffff6g142/cfffffffefff7g31/effffeffffdg29/5g235/"]

/-- Packed bitset 76 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask76 : Nat := sunMask% [
  "g122/9g25/d5ffffffefbg21/effff5g10/9dffffffef9f9g127/7g23/7fff5fffffff7g17/efffffffff7",
  "fffffff7fff5fffff5g49/7fff7g29/7fffff6cg10/9fffff1g137/bg31/eg47/bfffbg388/dg35/bbg171",
  "/dfffffdg13/7g15/df9dffffd5ffdf1g47/dfffffffbffffeg12/eg55/df7g23/5fffffff7fdg35/df5ff",
  "fff5fffff5g57/dfffbg35/bg32/dg41/dg30/9g57/bg17/dg65/dcg70/dg11/bg278/7g18/eg27/7g21/d",
  "f7g31/7fdff7g30/7f9f3dffffff7g49/bfbfffffffff9g35/bf9g139/6g28/dffffff7ffff7g23/6g66/7",
  "fdff5g34/ecffffff7fffdd7g29/afff3g31/effffebg35/bfffbg178/dg35/bfffffdffffffff"]

/-- Packed bitset 77 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask77 : Nat := sunMask% [
  "g180/effffffffeg170/7fff7g25/eg21/7g55/7fff7g17/bg11/7fffff6eg174/bg20/bbg37/bg375/7g1",
  "6/bbg11/7g10/ag11/bg192/7g17/77fffff7bg77/eg81/7g13/bg23/bfffffffff7fbffff7g351/eg378/",
  "7feffff6eg21/7g85/bfffffffff7fffffff7g51/bg252/6g66/bg39/efffffffbfffffbg105/7g184/bg3",
  "5/bg14/"]

/-- Packed bitset 78 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask78 : Nat := sunMask% [
  "g12/efffdg19/efffdg12/7fffff7ffffffefffffefffeg12/7ffffffeg23/2f9g21/6fdfd5ffffff2fbf0",
  "fffdff5ffdf9d6fdfff6ffff5bfffffbf9f9d3fdfff2f9f5g235/7fff9eg18/7g11/bfff86fff5f5bfff9d",
  "3fff9f7ff464bff8ffffff9dfffb1d7ff0dg127/afbf3g19/bfbfffffffffefbf2fffdfffbff99fffdf1fe",
  "ff57faff0ffffdf1fffffffaf98g380/2fff0f7ff5ffffffff2g11/effcg11/bg26/3fbf7g31/7fdf577fd",
  "5f5ff9fffffdfffffffffbfbfffbf9fbg69/df577fdffdbfdfdd3fdf5g13/bfdf55ffffd5bfdf5g19/6fff",
  "dcg18/efff9g11/8efff5ffffffff6fffbe6ff4g12/b77ffffdg26/df5dg20/dfdfffffff7fdfffffdffdf",
  "fdfddffdfdg15/df577fff5fffdf5g19/afbg21/afbg11/dfffffddg17/dg14/bfdg27/6fffdg19/6g15/b",
  "ffffdg12/bf7ffdffeff5ffffff9g33/9f9cg18/bf9f9dg14/ddfdbfff9dbfdf9fffffffbfbdffbf9f9dbg",
  "31/9fdg19/6fdffdffffffef9fcfffffffffbbff6fdfde6fff6fafb2ffffdfdd7fff5fefbg23/9g23/9ffd",
  "ffffffffdff7fff7f7ff99fdfffffefff5f4fff1ffffdff5fffbf7ffb1g44/2f9f9dffffffef9fbf7ffdf5",
  "bf999d2fffff7ff575aff3ff3ffff53fdb152f907g24/eg23/7ffffffffdf77ffdfffffdfffffdffffffff",
  "feg19/df7g23/bg19/bfffd5ffffff3fdf177ffff7ffdbdfbfffbfffffffbff1ffffdfddbfdf1f7fd1g20/",
  "6ffffeg18/efbfbfffffff6f9fae7ffff7ffff9f6fdfff6ffff6efffffff9fd77fdfdfef9fdg19/3fff3eg",
  "18/bfdffdffffff3fdf26ffffffff999d3fdf1ffffcecbfbfff3f9f153ffb1d3f9f7g19/2g23/2ffff5fff",
  "fff3ffff6fff7f5bfbbffffffff7ff4f4bfb0ffffffffbffbffffb0g44/7fbffdffffff7fbfaeffdfffff9",
  "b9dffdfbffffeedffffff7fff957fdbf7fff8dg19/afff1g19/ag11/efffcefff5ffffffffbffffeffffff",
  "aff1ffffffffbffbbfffffdg153/dg17/d5fffffbg11/cfffff0g10/dbffff90ffffffff"]

/-- Packed bitset 79 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask79 : Nat := sunMask% [
  "g53/7g66/efdg33/6fffeg13/6g23/7fdfffefdg241/9eg30/bfffeg13/7g11/bg20/ag128/afffbg31/ef",
  "ff6g25/ag17/affag380/3fff7g13/2g11/eg189/77g12/3fff7g23/d7bfff7g19/efffdg36/eg36/7g31/",
  "dfdg31/7g45/7fffdfdg19/ag107/efffdg53/bfffffffeg151/bg35/bfeg18/eg22/7fffbg167/bg15/2g",
  "11/ag15/9faf91g25/eg35/7g24/eg21/7g23/bg61/bg19/dg59/bg41/dfdfff9fdg19/bfffbeg30/bffff",
  "eg39/b9fbfbg57/7ffff6g45/4g78/bg22/bfffff8dg23/bg35/eeg17/eg22/bg213/dbffffb2ffffffff"]

/-- Packed bitset 80 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask80 : Nat := sunMask% [
  "g122/9g21/efdfd7ffffff6fbfffffdfffffdf9fffdfff6ffff7ffffffbf9f9fffffff6f9fdg239/9g19/7",
  "g20/dffffffdg10/56efffbffffff9ffffb1f7ff2dg131/bg31/eg14/9g11/dffeffbg398/3fffff7ffdff",
  "ffffffeg11/effdg11/bg172/dff7ffdfffffdfdfffdf5g15/df57ffffd7ffdf5g19/6g23/efffbg12/eg1",
  "8/6g15/bg33/df5g23/dfffffff7fdfffffdfffffdfdg21/df5fffff5fffff5g19/bg37/dfffffddg17/dg",
  "44/7g44/dg17/dfffffdffffffdg57/9fdg15/dg23/bfffffbg35/9g47/bbfffffffefffffffffbffffdg1",
  "1/bg155/9g23/9g35/bg62/7g46/7g69/dg23/dfffffffff7g47/efbfbfffffffef9g13/9g13/efffffffb",
  "fdfffffdfefbfdg45/dg11/dg11/dddfffdffffffdg18/dfffdg21/2g23/eg11/3ffff7ffffffbfbbg11/d",
  "f6fffdg16/b0g44/7g31/dfffffffefffffff7fff9f7g29/afff1g31/effffeg17/effffffaff9g12/bg17",
  "7/ddfffffbg11/dfffffdg11/bffffd5ffffffff"]

/-- Packed bitset 81 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask81 : Nat := sunMask% [
  "g16/dg36/7g22/eg45/dg33/3fbf7g11/bfffffff7g17/7fdfffbf9g241/9g35/ceg10/dfbffffffff76fb",
  "g17/7ff2g130/bf3g33/bf6fffffffbff99g11/7fbg17/bf9g381/3fff4g13/bg53/3fff7g61/bfbg77/df",
  "57g40/d7ffdf5g19/7g40/eg18/7g49/df5g45/dfdg25/7fff7fffff5g19/bfbg35/dg69/7fffdg55/7g15",
  "7/9fdg33/9fcfffffffffbbfffffffe7fff6fbg11/7fff5fffbg23/dg35/dg12/dg35/5g83/7f7g17/7ff9",
  "4g108/7g23/bg45/dfffbg25/dffffff1g58/9g21/7g25/9fdg23/7g33/df76fffffffff9dg28/b5fffdf7",
  "g19/7g35/3ffff6ffffffbg14/7f6bg20/4g70/9b9g11/eg13/7ffbf7g24/bfff3g35/deg17/effffffbg1",
  "5/bfffffdg178/bg28/dbffff98ffffffff"]

/-- Packed bitset 82 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask82 : Nat := sunMask% [
  "g156/6fff6g287/bg19/7g15/eg11/bg16/eg14/7ff3g132/bg19/bg11/efffefffffffbffbbg31/bg387/",
  "7g28/eg11/bg174/77ffffffbfffffbfff7g24/7bfff7g43/efffbg12/eg102/7g45/7fffff7g185/bg77/",
  "bg23/bfffffbg89/eg10/bfffffffeg22/7g181/bffbbg13/affbffffffffbffbbfbffbg49/7g11/7g46/7",
  "g23/bg49/bfffbfffffffbg69/bg11/eg25/eg173/eg11/7ffff6g45/7g44/7g11/7fffeeg70/bg36/eg17",
  "/efffffffffbg11/bbg184/bg29/bg14/"]

/-- Packed bitset 83 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask83 : Nat := sunMask% [
  "g110/67f7ffffffffeffeg20/77g41/eeg13/7f77g225/efefefffffffafabg19/7g18/bfbbg17/6efffee",
  "ffffbff7bff3g134/bffbg19/bbg19/bbg28/bffffffffbg132/eg23/3f7g15/bg11/7fffff7fffffaffff",
  "fbfffff3fffff7f7g119/6g33/bffbg16/bbffffffff3ff3efffffffbfafffffffffbg125/7g52/bfffbff",
  "fffffbfff7g17/77f7fff7b7g11/efff7g61/3ff3ff6g17/7ffff77f77fffffffff7g33/77fff7g36/bfff",
  "fff77f7fb7ff77g49/bf7g34/7g10/b73ffffff7g27/ebg51/37fbg14/bfbg22/eefeg30/bfffbg13/bbff",
  "bffffffffaefbg14/bffffbfffffbg13/76fefffffffffeg21/bf7g15/bfbg10/7f7eff6feg14/bff7g122",
  "/7f6f7g30/3ff7f7g25/2g10/aafbbf3bfb77f3ff373ff37ffffffff76fffffffffbfeffeg50/7f7ef7eff",
  "6fbefffffffffb3ffffffff7g116/eeg37/bg17/bffffffff2efbffffff7ffefaff7fff7g127/ef6f6ffff",
  "fffeg53/eeffffffff6ffffffff77f7g54/3377f7g25/b7fbfff7fefffffff3f77f7b3ffffbg12/eg11/eg",
  "41/bffbffffffff2fffefffffffbfbffffff7ff3ff3g229/"]

/-- Packed bitset 84 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask84 : Nat := sunMask% [
  "g122/eg345/7g18/bfbg23/effffffff7bff3g157/bg20/bbg37/bg132/eg41/bg11/7g11/afffffbg13/7",
  "g183/3ff3g10/afffffffffbg190/bg22/7f7g107/7g94/bfffffff7f7fb7ff7g98/b7fffffff7g28/bg51",
  "/b7fbg14/bg62/bg26/affbg14/bg37/eg41/bg10/7f7g23/7g205/7ffff7fffffffff7g20/bfeg53/7f7f",
  "fffffffbg11/3g164/bg17/bffffffff6ffbfffffffffeffff7fff7g215/7g54/bg33/bg13/bfffffbbfff",
  "fbg24/eg41/bffbffffffff2g13/bffffff7ff3ff3g229/"]

/-- Packed bitset 85 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask85 : Nat := sunMask% [
  "g125/eg81/7g260/7g18/bg20/6eg12/7g354/eg41/bg17/7fffffag17/7f7g186/7ffffffffbfbg204/7g",
  "17/77ffffffb7g80/7ffeg112/bffffff7ff7fbg102/bg185/bg29/bg79/bg12/7eg222/eeg40/bffffeg5",
  "2/7ef7fff6g12/bg165/bg17/bg170/eg63/6g11/7g54/bg39/efffffffbfffffbg30/eg57/eg16/7g235/"]

/-- Packed bitset 86 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask86 : Nat := sunMask% [
  "g146/7g300/abg19/7g20/bg18/6ffffeffffffff7fff3g137/bg19/bg59/bg218/7g187/efffffffffeg1",
  "88/bg15/7g17/77ffffffbg197/bfffffff7f7fbfff7g87/7g11/7fffffff7g28/bg132/bg82/eg41/bg10",
  "/7f7eg22/7g199/bffbff7fff77ffff3fbff37g19/bffffeg52/7efffff6g22/7g155/bg252/6ffffffff7",
  "g57/bg39/efffffffbfffffbg88/efffffffffbffffff7fffff3g229/"]

/-- Packed bitset 87 in the quad geo3r08neg x certificate. -/
noncomputable def certificateQuadGeo3R08NegXMask87 : Nat := sunMask% [
  "g146/77g320/7g39/6g13/7fff3g350/eg25/7g39/bg17/7f7g153/bg32/7ffffffffbfbg223/7ffffffb7",
  "g80/7ffeg70/77g40/bffffff77f7fbg54/bf7g45/b73ffffff7g98/bg107/bg61/7g17/bg10/7f7g23/7g",
  "157/7ff7g44/7ffff7ffffff7g23/bg55/7f7g185/bg17/bg170/eg63/7ffffffff7ff7g54/bbg52/bg30/",
  "eg44/bg20/bfbffffff7fffff7g229/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R08NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R08NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R08NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R08NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R08NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R08NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R08NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R08NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R08NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R08NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R08NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R08NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R08NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R08NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R08NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R08NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R08NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R08NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R08NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R08NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R08NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R08NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R08NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R08NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R08NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R08NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R08NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R08NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R08NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R08NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R08NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R08NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R08NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R08NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R08NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R08NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R08NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R08NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R08NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R08NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R08NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R08NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R08NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R08NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R08NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R08NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R08NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R08NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R08NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R08NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R08NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R08NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R08NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R08NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R08NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R08NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R08NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R08NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R08NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R08NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R08NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R08NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R08NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R08NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R08NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R08NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R08NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R08NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R08NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R08NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R08NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R08NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R08NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R08NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R08NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R08NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R08NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R08NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R08NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R08NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R08NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R08NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R08NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R08NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R08NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R08NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R08NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R08NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [74523, 8096, 8124, 207106, 69892, 8153, 27266, 20200, 51554, 136958, 8182, 8223, 32289, 74695,
    27341, 8250, 20318, 51444, 8323, 95473, 143022, 8277, 8407, 228196, 59250, 8428, 51864, 8524,
    70161, 8473, 49502, 8448, 8544, 82782, 8581, 190551, 8624, 32385, 240072, 8592, 8617, 8656,
    8879, 173463, 1318, 223812, 207938, 9510, 80260, 1155, 154008, 109950, 70237, 52088, 8959,
    108779, 104596, 60004, 59767, 21128, 145399, 8986, 33240, 192715, 38866, 9296, 9071, 253533,
    110290, 21332, 1523, 234903, 28641, 60312, 229247, 110081, 144321, 166500, 28692, 9328, 9715,
    203383, 9260, 137925, 9468, 224125, 91341, 9708, 59858, 52539, 128237, 9786, 9427, 120338,
    10044, 103105, 9478, 9401, 786, 235885, 60088, 21310, 36705, 10026, 194199, 36680, 10006,
    9881, 47985, 9930, 138189, 221531, 156663, 10911, 10912, 11679, 231809, 116859, 26530, 10410,
    11135, 10480, 207421, 10629, 26232, 10682, 40602, 165816, 60823, 207832, 29495, 11653, 206609,
    11692, 21812, 54285, 26503, 26514, 11728, 110677, 11146, 2304, 10444, 10476, 129867, 110776,
    53053, 138244, 194253, 241933, 10604, 10150, 10160, 10201, 10208, 10230, 10255, 61592, 10777,
    240242, 104702, 151803, 46241, 224520, 168456, 49995, 218701, 2005, 289003, 1735, 31998,
    96105, 116373, 10947, 10969, 95310, 53409, 11119, 110418, 10121, 11164, 219163, 156952, 54503,
    11231, 116264, 11811, 231486, 10182, 11836, 86257, 10704, 175284, 10256, 71489, 61620, 41322,
    12080, 12108, 224744, 11462, 120750, 12319, 54078, 143633, 207449, 156804, 12723, 33959,
    12741, 182236, 12771, 12837, 4568, 5139, 12931, 12970, 100740, 151400, 223400, 158168, 11801,
    276712, 11292, 11865, 265566, 216343, 11984, 289035, 53716, 307456, 12041, 54852, 54882,
    13225, 144527, 2530, 213693, 97195, 78061, 62226, 12218, 13324, 12281, 219112, 147096, 12320,
    11472, 13529, 12549, 147201, 111903, 112493, 130023, 188523, 232178, 224978, 232322, 13669,
    29981, 12870, 41147, 14044, 261560, 13043, 11935, 13093, 13120, 97038, 230754, 228983, 97218,
    297988, 158312, 124717, 3827, 12188, 101799, 30375, 287112, 13286, 104785, 22577, 12240,
    192893, 136808, 3956, 191277, 79410, 77611, 166785, 4141, 120763, 12437, 224882, 33927, 62673,
    137352, 12533, 13988, 14009, 13564, 35742, 131986, 96732, 145886, 74993, 22868, 41553, 11600,
    13721, 172654, 228363, 11952, 83608, 13205, 224625, 13834, 199860, 13846, 103250, 249873,
    245147, 108974, 4192, 248333, 14073, 236202, 188543, 214535, 257029, 14118, 23771, 272440,
    286430, 14166, 175909, 269427, 87535, 159028, 14249, 14262, 125168, 41970, 5247, 14377,
    166848, 14543, 280545, 219934, 291842, 249527, 238094, 14655, 296984, 87848, 286100, 14931,
    14966, 73323, 73342, 312494, 308594, 15013, 188636, 106407, 142744, 200718, 15142, 240296,
    15225, 240676, 15279, 42658, 148450, 15301, 15347, 325453, 94830, 160235, 222267, 15498,
    289967, 310258, 56311, 170379, 181261, 15562, 15571, 250411, 240848, 139958, 139970, 306904,
    144827, 306949, 129027, 113026, 226177, 306969, 133320, 278388, 228575, 248456, 76385, 298143,
    15644, 317569, 15679, 51291, 15721, 56539, 308774, 229857, 274818, 303953, 15781, 328072,
    328933, 15855, 191114, 276896, 113270, 193053, 15903, 233539, 130714, 238406, 194006, 15951,
    277361, 50498, 148739, 153156, 16007, 16038, 16058, 16070, 308165, 16086, 285539, 322029,
    43608, 43643, 307069, 317632, 16150, 16186, 297161, 201396]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [264519, 16207, 16213, 247028, 88888, 6983, 16284, 16291, 293404, 16329, 155789, 16373, 16435,
    67375, 289408, 260015, 272030, 16474, 271108, 267411, 308863, 277634, 16521, 16534, 288650,
    236497, 307694, 195421, 170897, 277022, 67682, 16693, 314970, 267453, 16793, 16810, 136911,
    114133, 314459, 7383, 247259, 114204, 126807, 293525, 7494, 44182, 114373, 7536, 7567, 89681,
    270221, 167652, 321630, 177569, 313069, 17084, 17100, 44369, 308973, 190939, 17158, 177608,
    17189, 17327, 17333, 326981, 325671, 311995, 164933, 46683, 49278, 212029, 229146, 17610,
    136534, 262651, 134612, 277742, 301414, 17631, 305165, 141021, 258462, 17651, 267575, 122942,
    46784, 266037, 266266, 17717, 168632, 17740, 17749, 44823, 17772, 17811, 24801, 234263,
    301729, 17900, 17916, 17935, 184354, 165025, 18015, 106663, 18054, 290608, 269211, 18070,
    18101, 210459, 18186, 202411, 18249, 18266, 18282, 18288, 18335, 329208, 325184, 171463,
    293758, 264887, 258555, 18428, 289722, 18437, 18486, 210625, 106802, 262909, 243602, 18582,
    18617, 18649, 18677, 127576, 18700, 327083, 18710, 245879, 24836, 18761, 118872, 121284,
    205825, 18783, 18810, 285148, 24903, 18847, 241556, 150075, 119702, 227558, 18905, 18918,
    18938, 150104, 58615, 19023, 162653, 19029, 127762, 275602, 299630, 19103, 19116, 19225,
    24994, 241191, 247725, 19468, 127881, 19539, 90920, 19577, 82170, 19593, 292675, 19606, 25128,
    227953, 188911, 180199, 19731, 123563, 292787, 19804, 228031, 19821, 115639, 183492, 19852,
    25138, 19865, 19907, 19926, 120247, 19946, 25186, 183542, 19978, 20028, 58907, 240555, 249691]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [7, 58935, 28296, 25246, 75789, 32237, 25334, 25370, 25354, 8196, 8173, 145128, 20169, 94354,
    28307, 135, 31659, 20276, 25462, 20218, 25494, 64, 25519, 59015, 51687, 20268, 75035, 28419,
    76661, 8224, 219211, 33218, 28499, 211195, 29103, 20951, 8539, 198552, 36502, 25827, 26017,
    39263, 59032, 82221, 679, 121701, 20707, 207915, 25419, 59282, 280072, 110376, 36484, 20531,
    28463, 29087, 20812, 26047, 144456, 232065, 151208, 28793, 36544, 36560, 21119, 243860,
    131020, 217976, 9145, 287522, 84828, 20908, 224220, 191000, 33259, 38926, 35689, 110449,
    224146, 198651, 1033, 168834, 21660, 110050, 70685, 74848, 25967, 1636, 240811, 77165, 145592,
    110122, 888, 224500, 137230, 29204, 304932, 2270, 2300, 182019, 30095, 29423, 120357, 213355,
    110007, 21693, 26361, 45777, 229307, 83436, 22960, 124211, 248343, 29478, 216306, 29194,
    53384, 116400, 129119, 26576, 30119, 30287, 29734, 117023, 62180, 34163, 158047, 29372, 30453,
    12345, 144585, 158102, 260530, 156707, 96686, 147351, 12764, 29951, 29397, 73069, 26325,
    35249, 22954, 52653, 26379, 28956, 131344, 249780, 29459, 27606, 29251, 163362, 232216, 37382,
    30307, 199243, 131639, 185195, 211368, 48923, 75521, 23484, 276750, 30495, 37575, 188360,
    129015, 131708, 21977, 23581, 191394, 180983, 72948, 81124, 12496, 120778, 83268, 30570,
    62728, 12614, 297724, 62836, 151303, 208376, 77765, 71600, 34393, 29966, 95406, 30613, 5123,
    27002, 14049, 37855, 37164, 83976, 37856, 245652, 172710, 323811, 220160, 320287, 268628,
    132892, 15155, 31044, 272242, 233252, 296146, 226041, 133240, 278366, 317143, 42837, 6612,
    194982, 192282, 187189, 133656, 38061, 34684, 31190, 67377, 149144, 187289, 126572, 89101,
    290023, 255281, 220897, 244993, 268929, 187755, 130236, 7940]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [20106, 25401, 69974, 286, 31680, 20144, 35115, 32245, 85100, 32213, 230875, 31664, 39520,
    36593, 60162, 45724, 79223, 70415, 32330, 135780, 116827, 51617, 345, 28467, 32438, 118171,
    222715, 138879, 79313, 198520, 31706, 45796, 95256, 85508, 31916, 32784, 151080, 91212,
    124576, 60949, 77059, 13249, 96497, 244034, 32106, 33363, 64580, 189781, 261238]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [204276, 20106, 20144, 31680, 85100, 320, 76738, 31664, 20300, 60162, 45724, 39520, 33977,
    116827, 79223, 31916, 31738, 95127, 20870, 82264, 45796, 39570, 85358, 118171, 79943, 137163,
    22214, 34185, 62420, 244034, 304702, 38005, 173003, 24505, 32186]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [20106, 25401, 69974, 81901, 286, 253, 20144, 364, 32245, 85100, 8499, 76738, 32213, 20300,
    31664, 197997, 31680, 39520, 36593, 60162, 79223, 45724, 33269, 118171, 32784, 28467, 32438,
    45796, 95256, 31916, 27409, 77825, 77663, 32106, 33371, 64580, 176507, 189781, 125510, 38005,
    24505]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [20106, 25267, 286, 31680, 364, 35115, 76738, 20300, 36593, 31664, 39520, 39570, 60162, 45724,
    31738, 70415, 32330, 245617, 116827, 31706, 48493, 32771, 33977, 118171, 151080, 175591,
    102564, 32767, 33298, 95256, 32784, 32911, 77378, 21451, 204997, 35925, 32026, 244034, 83330,
    138462, 147698, 235608, 33363, 64580, 109292, 33071, 38005, 173003, 24505, 275095]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [204276, 20106, 28296, 25246, 81901, 74529, 20144, 20278, 69956, 105, 20300, 8196, 51784, 31664,
    64, 76738, 20218, 320, 20460, 49543, 29087, 20470, 20607, 20720, 118948, 79299, 82264, 25419,
    20700, 20531, 48346, 36502, 36441, 471, 20371, 163158, 33294, 93284, 33218, 20812, 79247,
    39263, 39520, 20581, 20870, 20959, 21062, 20707, 59282, 21414, 207915, 462, 21660, 100347,
    237037, 92995, 21180, 95927, 29125, 109778, 110007, 85358, 21273, 21004, 33648, 181511,
    245976, 70685, 33202, 77165, 20908, 221537, 1110, 21119, 22954, 110234, 184488, 79943, 10083,
    110449, 30119, 189938, 23193, 119188, 158047, 34185, 2749, 23581, 22780, 12614, 59816, 52884,
    91483, 252125, 22214, 10860, 230428, 22268, 21781, 3304, 206721, 21894, 23151, 179080, 22486,
    23251, 36923, 94574, 62033, 212596, 23331, 93132, 62180, 34163, 40611, 97172, 82627, 62207,
    34224, 34309, 23484, 30475, 62420, 22696, 143169, 13440, 232481, 40864, 207438, 117399,
    246289, 306350, 199681, 22812, 263820, 48075, 145945, 280413, 3140, 22960, 216276, 86808,
    204987, 22316, 276482, 3353, 3360, 124615, 1836, 34032, 30146, 46067, 241358, 22441, 108836,
    241412, 23219, 10746, 185397, 23349, 22540, 131639, 185195, 211368, 2560, 41664, 117160, 3845,
    3914, 29879, 41420, 208589, 152325, 211281, 21977, 21994, 191394, 23590, 72948, 185965,
    236984, 182335, 158100, 40997, 33019, 158745, 22842, 93157, 73112, 317473, 23781, 269445,
    271318, 248858, 278243, 82126, 281691, 250031, 185538, 237206, 248030, 249463, 42449, 23952,
    23987, 325432, 159852, 194691, 209213, 112912, 240718, 112977, 278366, 236316, 194897, 160493,
    6495, 211458, 304702, 24361, 24373, 24458, 254861, 39049, 38005, 250609, 297788, 245847,
    272814, 323458, 24505, 282056, 67224, 114168, 238900, 220897, 268929, 283319, 121170, 44700,
    98998, 213243, 308440, 313122, 299185, 318712, 298273, 101307, 58379, 300148, 101315, 222106,
    38533, 294951, 282370, 31546, 24863, 284140, 46872, 24950, 115370, 45203, 19277, 178468]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [7, 25267, 75789, 32237, 25251, 25334, 20328, 145128, 25370, 25354, 25494, 253, 25827, 8539,
    280072, 59015, 26031, 94354, 25529, 25519, 121701, 60162, 118188, 211195, 25632, 25462, 50891,
    9528, 39570, 33977, 50143, 45777, 224220, 79223, 75035, 1003, 144456, 59642, 120322, 116827,
    29204, 111185, 156707, 115896, 203330, 110376, 39882, 83436, 91403, 124211, 53384, 71367,
    182019, 80598, 26618, 154715, 266088, 34192, 29855, 103278, 276750, 131708, 128381, 221787,
    155313, 296867, 96686, 62836, 105396, 41065, 101824, 81321, 187189, 133656, 38061, 27126]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [25251, 27254, 92292, 49439, 35550, 27241, 49444, 35128, 59171, 183637, 39190, 25917, 27434,
    70408, 121701, 25529, 123733, 150862, 50143, 20416, 59419, 25757, 45796, 9528, 3091, 27728,
    8379, 95127, 102564, 207699, 25984, 31929, 46236, 168802, 77283, 276750, 49936, 27673, 70658,
    110377, 39795, 102675, 26379, 9808, 131799, 116827, 199166, 26632, 112206, 2554, 72276,
    212481, 115932, 447, 115896, 39664, 203330, 39570, 52472, 39882, 96287, 167176, 50191, 40018,
    256622, 2115, 23126, 110938, 27834, 40570, 138557, 231449, 100791, 158234, 217700, 100851,
    228430, 34211, 41433, 104820, 221787, 63508, 145866, 41472, 62836, 41065, 314223, 42501,
    155565, 274839, 148947, 275289, 155900, 270590, 321122, 90346, 272078]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [27241, 211149, 25354, 94354, 141172, 25917, 85100, 144391, 116015, 25462, 8539, 79223, 70408,
    32731, 59015, 59032, 31878, 25529, 118188, 59419, 79644, 138155, 150862, 25542, 75035, 95127,
    207699, 137151, 49936, 121701, 45796, 110377, 50143, 60160, 253, 59642, 70817, 27728, 812,
    224220, 120322, 91403, 60783, 77283, 276750, 72276, 25814, 192721, 39570, 26325, 52803, 1292,
    52653, 168350, 26379, 72388, 155251, 26214, 112206, 137342, 167307, 29423, 120357, 203330,
    52472, 52418, 21693, 1642, 118246, 283219, 45777, 71037, 131799, 190615, 2115, 53384, 2300,
    152055, 123903, 282847, 248605, 154715, 118293, 10623, 138557, 119177, 158234, 54809, 37382,
    208503, 34192, 228430, 34211, 3717, 75521, 2734, 26850, 129015, 131708, 128381, 111185,
    155313, 296867, 63508, 145866, 41472, 62836, 101106, 249971, 81321, 65492, 173620, 164404,
    283758, 274839, 189416, 259883, 37994, 133656, 275041, 283127, 38053, 184889, 302663, 227066,
    127289, 318658, 115043, 171234, 299027, 47927, 27139, 239117, 221264, 241576]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [25251, 31659, 27254, 25267, 92292, 35550, 25578, 25775, 25362, 183637, 25354, 144391, 27241,
    25494, 25519, 8379, 94354, 27434, 25827, 8531, 32731, 59419, 9528, 39570, 27728, 50143, 79223,
    184935, 27455, 118188, 110376, 204997, 77283, 77395, 10067, 83436, 278049, 116827, 154715,
    146187, 51205, 26632, 34192, 111185, 29423, 39664, 144456, 39820, 9808, 39882, 204631, 28812,
    172177, 85677, 26645, 23126, 79377, 40570, 231449, 54743, 103208, 103278, 40633, 131708,
    221785, 27919, 27932, 105396, 87444, 196647, 173003, 187189, 133656, 7751, 308414, 183183,
    272078, 190367]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [204276, 28296, 25246, 81901, 74529, 20144, 31658, 32237, 25354, 94354, 211149, 20278, 28307,
    25334, 20300, 64, 8196, 31664, 85100, 25775, 76738, 25462, 25529, 253, 79313, 29087, 32438,
    219211, 75035, 207915, 79223, 8539, 206980, 118948, 8762, 224081, 25542, 79299, 26031, 36502,
    36512, 20531, 32731, 118188, 25419, 135, 95127, 20959, 25494, 33218, 20870, 121701, 150862,
    181669, 20569, 25967, 60160, 185625, 59032, 79247, 93284, 36441, 45796, 59642, 59015, 20812,
    36544, 50891, 31916, 52418, 240811, 36484, 27409, 20371, 21660, 25632, 70685, 218183, 84828,
    79199, 1033, 203330, 100347, 21273, 28586, 144993, 224220, 145592, 120322, 29125, 36560,
    29415, 120357, 22954, 36607, 21693, 21416, 287522, 71037, 237472, 26379, 185057, 131344,
    218726, 86808, 86465, 93132, 276750, 224146, 1108, 168834, 52884, 118246, 283219, 45777,
    48075, 80802, 9637, 137163, 22960, 248343, 3217, 110449, 3353, 116400, 94513, 2300, 30119,
    152072, 123903, 248605, 37258, 120495, 146194, 108836, 30217, 123428, 138557, 31861, 22540,
    137342, 75521, 37017, 34238, 224647, 119896, 13358, 107892, 12345, 13448, 182335, 223099,
    83268, 158100, 62836, 21111, 22156, 110050, 1292, 52653, 26361, 72388, 253938, 166620, 246043,
    3304, 77206, 22316, 3360, 197066, 240423, 37212, 154715, 30156, 118293, 23251, 37382, 131639,
    185195, 34163, 29801, 117160, 2734, 263684, 13917, 112337, 129015, 30522, 131708, 30534,
    128381, 236984, 111185, 224922, 306350, 156707, 12614, 41472, 146557, 64020, 139099, 296913,
    73112, 32601, 239539, 139347, 33371, 169796, 218806, 286595, 81321, 132525, 237206, 306395,
    24047, 296994, 236316, 125855, 6495, 211458, 189416, 304702, 37994, 38005, 201293, 133656,
    311359, 283127, 24505, 217789, 230590, 187798, 302663, 283319, 127056, 255552, 31301, 280180,
    127289, 318658, 115043, 38399, 299508, 38436, 249115, 318712, 304147, 299027, 128816, 101311,
    38505, 38527, 127595, 196792, 27139, 241576, 45150, 90807, 115370, 38624, 178468, 38646]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7, 58935, 20106, 75789, 35166, 145128, 8499, 25370, 197997, 29103, 198552, 38697, 25519,
    222365, 28499, 31680, 49925, 280072, 33269, 211195, 20908, 20707, 33308, 171811, 144456,
    151208, 1636, 28419, 31878, 28467, 25827, 198651, 232065, 71666, 74848, 128309, 9145, 33205,
    26409, 23515, 37575, 22696, 81124, 30570, 151303, 324374, 109634, 226132, 192282, 88642,
    94027, 220897]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [20106, 69956, 35166, 79155, 320, 49925, 145158, 33269, 20470, 82264, 222365, 20460, 217560,
    240464, 39520, 245976, 31878, 48346, 74848, 110377, 85358, 20908, 26409, 207699, 27728,
    168350, 21004, 145975, 10083, 269358, 155251, 152209, 119030, 116946, 143169, 232481, 38697,
    462, 471, 156687, 59816, 1015, 70817, 154381, 252125, 216276, 190615, 35300, 204987, 34036,
    23219, 94566, 34185, 23484, 62420, 266708, 22696, 121543, 263820, 145866, 33019, 146532,
    151302, 159852, 176716, 112977, 90484, 300148, 173370]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [69956, 35166, 79155, 69930, 8499, 197997, 49925, 145128, 28405, 33269, 20470, 222365, 109981,
    20169, 31878, 38732, 240464, 38697, 74614, 74848, 110377, 151208, 91346, 168350, 104211,
    26409, 205954, 207699, 156687, 217560, 33205, 35300, 91255, 269358, 155251, 86295, 112085,
    116946, 219602, 32072, 37575, 471, 1015, 109999, 70817, 128309, 110042, 52171, 80210, 154381,
    190615, 29478, 34036, 217508, 212129, 111333, 163362, 303752, 34185, 37433, 63230, 62420,
    266708, 147584, 121543, 73100, 269539, 106375, 226132, 94027, 118459, 202431, 306538, 259275,
    243563, 173370, 127558, 171575, 134894]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [7, 75789, 20106, 69956, 145128, 20218, 25827, 198552, 20328, 25370, 320, 82264, 59282, 280072,
    20470, 211195, 39263, 171811, 39520, 39570, 20908, 20707, 471, 144456, 151208, 62180, 8224,
    20460, 25519, 39482, 1003, 232065, 110007, 74848, 9145, 252125, 22214, 190615, 147430, 192798,
    204987, 53384, 34032, 211368, 34185, 62420, 22696, 143169, 81124, 30570, 221787, 158745,
    151302, 185968, 226132, 112977, 278366, 192282, 24458, 187189, 220897, 17639]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 20106, 25251, 25267, 75789, 20144, 32237, 25334, 36327, 25370, 25354, 94354, 105, 8173,
    145128, 20276, 31659, 135, 20218, 35550, 25494, 364, 20300, 45724, 70014, 51822, 31738, 25519,
    59015, 31706, 8531, 36502, 26031, 211195, 25827, 39263, 59032, 25376, 679, 93284, 29087,
    207915, 59282, 280072, 39570, 79299, 25423, 115896, 60162, 283144, 20707, 48493, 39520, 21062,
    33433, 184935, 82264, 39759, 26325, 110376, 33977, 21414, 230434, 2140, 154674, 32731, 33546,
    26047, 1003, 32771, 21119, 217976, 32911, 1220, 46265, 173843, 102564, 29423, 198651, 232065,
    77165, 20908, 77378, 33988, 888, 83436, 204997, 41221, 34309, 175591, 39541, 1081, 33583,
    191000, 39882, 204576, 229307, 22214, 124211, 116827, 204987, 29204, 48123, 2221, 2270, 26576,
    30095, 136601, 2405, 154715, 131639, 62180, 211368, 34163, 34185, 34192, 41711, 34298, 63930,
    244034, 62728, 62749, 41065, 62858, 208376, 34393, 41798, 34405, 30655, 32576, 12944, 144456,
    35249, 20991, 91483, 221537, 26419, 252125, 40022, 21781, 27606, 53384, 77235, 34031, 34032,
    83575, 54809, 110992, 40611, 48923, 29368, 97204, 158333, 103278, 23484, 62340, 22614, 290740,
    261649, 22633, 185823, 13358, 103460, 179028, 72948, 128381, 108031, 22780, 22812, 105396,
    138462, 224683, 34486, 81273, 185538, 132525, 191681, 24047, 132884, 65864, 42617, 15155,
    34563, 307937, 268360, 31044, 95687, 284738, 317899, 226026, 226041, 235351, 42739, 112977,
    278366, 245724, 196647, 249345, 24435, 28064, 24458, 38005, 173003, 187189, 133656, 272800,
    244474, 24505, 34684, 267254, 92168, 144001, 174414, 296321, 114245, 44070, 126832, 47870,
    305672, 126848, 268929, 7759, 27126, 323015, 255596, 44700, 7940, 236872, 177982]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [35103, 58935, 25246, 76661, 35113, 35161, 64, 28296, 35596, 32767, 33298, 29103, 20169, 33218,
    217070, 25462, 188973, 21660, 102907, 35299, 48771, 96686, 32330, 28499, 120357, 74848, 84828,
    224220, 145592, 47236, 249780, 83095, 22960, 248343, 75491, 185195, 12614, 71600, 109292,
    33071, 114677]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [35103, 20328, 25246, 69956, 35113, 64, 35161, 51784, 28296, 33218, 48039, 35178, 9528, 21660,
    20581, 217070, 27530, 128989, 28921, 174872, 263820, 217467, 20812, 27365, 39664, 33202,
    39820, 910, 21020, 83095, 35299, 48771, 185195, 33019, 33071]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [204276, 58935, 25246, 8196, 51784, 28296, 31664, 121701, 9528, 1033, 64, 20959, 84828, 276750,
    96686, 20169, 79223, 33218, 20870, 224146, 21660, 21693, 85358, 131020, 21036, 249780, 224500,
    75261, 48771, 232216, 185195, 158047, 75521, 21977, 191394, 156707, 12614, 62836, 245652,
    296146, 38061, 114677]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35103, 58935, 35113, 76661, 35161, 28296, 35596, 153979, 32767, 20169, 69933, 35178, 91128,
    20470, 48039, 390, 35865, 217070, 128989, 21660, 28921, 82677, 35299, 263820, 96686, 32330,
    59271, 39664, 74848, 83095, 48771, 174872, 40480, 124677, 305972, 109292, 16819, 185478,
    114677]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [32, 28283, 217015, 203133, 27241, 64, 198462, 137, 105, 107453, 150, 39190, 320, 170, 51784,
    197, 233, 192654, 262, 79198, 8379, 143022, 59073, 20868, 20959, 59250, 277, 298, 49543, 412,
    95822, 364, 32747, 390, 425, 448, 479, 82782, 49936, 32877, 115928, 36631, 447, 70183, 48371,
    483, 629, 640, 32285, 82804, 31764, 598, 196971, 618, 229181, 659, 35583, 190989, 52103,
    218103, 138155, 189196, 569, 700, 150871, 39442, 110290, 120363, 229214, 243861, 198779,
    80475, 9415, 21508, 228867, 1381, 50926, 812, 60253, 231972, 9427, 131024, 33619, 59051, 1507,
    1434, 1155, 20882, 947, 29444, 52795, 60004, 1349, 230397, 129688, 992, 1108, 1055, 3091, 985,
    1190, 1651, 107563, 165476, 9528, 205883, 1523, 52884, 1542, 1488, 965, 217213, 25757, 39795,
    1081, 1091, 154791, 228226, 1642, 1583, 1599, 203291, 1237, 138189, 1481, 26086, 1673, 70658,
    1449, 3119, 1292, 207714, 231998, 3293, 2102, 110497, 286539, 155193, 2191, 3580, 3199,
    223400, 230420, 2016, 235713, 135355, 2037, 158155, 1807, 131208, 2140, 3327, 203537, 3353,
    268740, 29526, 265506, 72606, 168161, 94513, 41221, 61389, 2341, 231457, 2405, 219362, 2426,
    93620, 118720, 100791, 158234, 241393, 62114, 2464, 137313, 2522, 3609, 2560, 48923, 208520,
    111511, 37019, 2652, 143809, 3859, 13284, 3880, 124168, 75159, 1711, 2005, 3203, 232194,
    10894, 175410, 1760, 40018, 277434, 86182, 54285, 256622, 2115, 199166, 3360, 156941, 2144,
    3402, 22356, 3408, 2207, 205047, 152055, 1836, 2323, 2367, 173843, 4854, 2463, 1866, 51479,
    11231, 85677, 23126, 231482, 110938, 147509, 253991, 179080, 72670, 180934, 131430, 172319,
    184341, 208163, 184078, 123988, 119153, 172369, 104719, 219625, 11393, 172455, 199529, 23418,
    23424, 86438, 157987, 13217, 175460, 314194, 204801, 3692, 278044, 3795, 158310, 3827, 237656,
    248317, 4927, 253540, 2697, 205092, 2752, 3971, 2803, 4192, 48164, 2890, 132066, 2902, 5061,
    22868, 22894, 235608, 4556, 56039, 175826, 4589, 47810, 4607, 50346, 2986, 4660, 146658, 5123,
    3072, 1686, 218685, 102859, 131799, 216276, 156875, 4824, 96364, 192798, 3328, 40470, 171990,
    3379, 168971, 2304, 47651, 189982, 157646, 131335, 3546, 40570, 27854, 229314, 47485, 71965,
    181958, 124084, 146980, 36923, 240242, 30251, 74968, 111330, 22508, 214414, 23331, 23374,
    213568, 296892, 219045, 228967, 4870, 86939, 2611, 3733, 3747, 2633, 100914, 33850, 3845,
    11462, 48134, 199249, 3898, 3914, 166586, 119235, 107878, 111636, 51387, 4127, 4154, 143169,
    63405, 4303, 102125, 235757, 175684, 4320, 232263, 205117, 191497, 151672, 5050, 152481, 4387,
    61822, 158461, 4437, 4453, 111204, 4470, 4480, 4560, 287547, 206701, 87369, 3004, 3039, 3062,
    4704, 83074, 172171, 3245, 26583, 118292, 245452, 4908, 212633, 22596, 240446, 4937, 175495,
    26850, 257179, 166785, 4965, 103444, 269061, 4985, 5034, 97422, 97426, 100969, 61751, 51041,
    2940, 4496, 101035, 4624, 5139, 71661, 64020, 319764, 273898, 312424, 205126, 14120, 97841,
    257060, 208730, 223534, 286430, 281377, 225294, 290140, 263843, 5247, 244619, 98134, 263866,
    307919, 327750, 241448, 5315, 109105, 165905, 81320, 166868, 5434, 145044, 5504, 311723, 5577,
    322898, 144379, 5584, 5626, 5654, 65245, 287627, 256467, 296557, 73498]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [296146, 200822, 88184, 310242, 170212, 213173, 94830, 231744, 197577, 56246, 225968, 142457,
    302027, 242731, 125730, 6032, 6128, 133293, 94324, 220317, 226177, 269757, 259778, 6236,
    267195, 6307, 236342, 6399, 299172, 6447, 274818, 6495, 317795, 6543, 6604, 294043, 257118,
    6624, 6716, 130094, 6745, 197982, 238434, 130539, 215310, 6793, 220455, 140283, 211502,
    254861, 274996, 327266, 292768, 6905, 6912, 6943, 126376, 6985, 295389, 7002, 92168, 295819,
    7027, 266148, 285591, 318260, 233732, 226536, 255015, 201512, 271104, 197341, 226632, 126605,
    161106, 113850, 113874, 123309, 209906, 255086, 235470, 183926, 284477, 291157, 126734, 7173,
    134123, 7203, 226737, 7251, 327067, 233890, 7359, 201611, 7360, 114148, 7381, 7401, 184978,
    137714, 44072, 44240, 319925, 307253, 206481, 268413, 44320, 7759, 7782, 7830, 7842, 7888,
    313117, 202165, 7971, 177960, 236872, 8000, 270545, 8021, 8048, 267704, 165025, 321126,
    270598, 106655, 106665, 183102, 68701, 289679, 215886, 328560, 18101, 300114, 90475, 18160,
    299185, 184793, 179979, 313166, 271153, 178053, 101307, 90567, 18383, 31475, 99226, 241807,
    326163, 300167, 39081, 247553, 18710, 320056, 328807, 271804, 267960, 325785, 319451, 104117,
    306247, 100063, 273396, 315997, 231399, 211092, 279092, 69835, 294327, 153956]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [28296, 81901, 69892, 20144, 25246, 8124, 27254, 25462, 27276, 20218, 51554, 70132, 8157, 69956,
    47152, 118948, 31707, 29087, 76649, 20460, 27283, 20470, 129776, 198471, 94158, 8403, 50761,
    244573, 93284, 123756, 248215, 183637, 59346, 184445, 163166, 59282, 288616, 109778, 51864,
    70296, 231186, 25805, 118183, 109921, 52023, 48346, 21676, 9881, 20812, 116016, 25921, 50028,
    118257, 92995, 229247, 163209, 59816, 110367, 22954, 27728, 221537, 36699, 252455, 48450,
    95927, 46205, 198661, 48075, 28906, 32456, 35676, 13795, 72829, 27434, 95127, 33294, 49977,
    96069, 22188, 768, 184486, 22316, 231809, 216890, 123903, 34032, 30187, 154952, 29855, 206808,
    245976, 100347, 91483, 71698, 3157, 60781, 242114, 10911, 110449, 204987, 294007, 142894,
    21894, 36844, 22346, 280431, 40165, 30167, 11811, 48821, 241412, 23286, 230266, 30269, 13093,
    289035, 119188, 189259, 2554, 97195, 30427, 105123, 26823, 147129, 232481, 104820, 41097,
    22066, 118647, 4700, 30669, 122670, 36816, 21273, 156509, 3140, 41628, 39999, 128323, 86819,
    22268, 10994, 13002, 21880, 53342, 174895, 173961, 30146, 217267, 168999, 22441, 10629, 22448,
    45886, 10230, 61143, 11911, 185397, 163554, 23349, 184963, 103208, 144527, 100851, 82627,
    29776, 124336, 141569, 216441, 86958, 224658, 87022, 13430, 12364, 145017, 239443, 40847,
    50086, 2845, 158422, 116678, 301844, 240582, 111728, 199751, 50316, 129621, 63994, 323976,
    14065, 300471, 272440, 296964, 284292, 271318, 249971, 254241, 108657, 236454, 152772, 51493,
    42773, 220274, 236316, 242877, 84365, 43317, 229857, 211458, 304702, 239626, 310060, 179667,
    220417, 220471, 319378, 320562, 261404, 16309, 177373, 238605, 187464, 220747, 44026, 328199,
    293562, 177536, 201757, 17061, 68017, 260197, 24735, 44774, 129267, 115041, 58199, 296389,
    167796, 58436, 18437, 210621, 38533, 268488, 45481, 185514, 100076, 217947, 150749]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [204276, 25251, 74523, 92292, 20202, 25529, 20316, 74695, 165455, 70408, 163229, 28353, 115913,
    59767, 8730, 80260, 39882, 8385, 27456, 102570, 221531, 29125, 35137, 21660, 26071, 25983,
    214164, 78061, 219379, 20371, 20418, 39664, 9063, 28688, 52539, 26379, 263713, 26540, 212596,
    137007, 167307, 23484, 25423, 39520, 104596, 47402, 116230, 27673, 47337, 165495, 192715,
    110377, 25984, 95310, 21827, 10410, 154674, 11119, 29029, 189938, 23277, 219600, 231449,
    131639, 211368, 32959, 199860, 119897, 40633, 13324, 41433, 111651, 23583, 295608, 123259,
    266811, 41987, 5360, 226115, 240848, 298143, 81512, 187029, 302053, 130102, 43464, 130718,
    235510, 300148]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [204276, 79155, 35554, 8499, 20106, 92292, 45724, 8166, 25529, 32270, 136958, 192661, 145158,
    163219, 82238, 91138, 115913, 70408, 74695, 109763, 156687, 33489, 59992, 234893, 27456,
    231901, 198020, 240464, 154780, 198708, 31916, 145693, 60207, 241333, 10952, 8352, 20418,
    36560, 71102, 25983, 25865, 145649, 214164, 110043, 102618, 102044, 146713, 110480, 86040,
    224843, 12490, 95829, 21652, 145613, 27673, 47337, 145550, 110377, 91187, 199145, 185832,
    30035, 158195, 85764, 154674, 85833, 151567, 281363, 154966, 96127, 23277, 299148, 141565,
    231301, 167307, 199860, 32092, 40633, 53921, 117231, 107685, 147584, 193845, 129733, 204948,
    91832, 41987, 318214, 226729, 329124, 16759, 228714, 44309, 197852]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [204276, 79155, 38697, 8499, 20202, 25529, 31878, 70329, 145158, 154534, 123595, 130473, 165455,
    25419, 163229, 82238, 91138, 70408, 156687, 39465, 28353, 231901, 150862, 221531, 76738,
    234893, 115913, 75035, 102570, 145693, 109763, 47961, 20371, 277990, 240464, 198708, 26071,
    144993, 26379, 102618, 198020, 45796, 145613, 52713, 25865, 145657, 173794, 21746, 167307,
    224843, 26874, 12490, 8366, 20418, 36560, 21660, 27673, 31916, 224125, 110377, 109981, 104211,
    25984, 110480, 85764, 146830, 130553, 204164, 256540, 154966, 190725, 299148, 231301, 199860,
    144660, 32092, 53921, 124437, 12473, 129733, 204948, 123259, 269162, 257789, 269474, 250538,
    302053, 24489, 226729, 228714, 155900, 235510, 197852]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [25251, 49893, 35554, 20202, 92292, 20106, 154534, 8166, 27456, 32270, 25423, 224078, 217070,
    74695, 45724, 95829, 198020, 8223, 91138, 8730, 33489, 29125, 231901, 240464, 31916, 47135,
    31751, 27365, 32675, 9071, 36200, 151567, 234893, 76721, 9296, 39520, 39664, 27673, 212094,
    110377, 95953, 110043, 108786, 110481, 40012, 287088, 212596, 137007, 86040, 35727, 78061,
    23484, 12490, 147405, 8352, 104596, 47402, 47337, 1276, 25983, 888, 91187, 216265, 199145,
    185832, 124071, 26540, 154674, 180415, 282847, 169015, 154966, 23273, 224456, 231449, 103161,
    299148, 131639, 32959, 32053, 237814, 40633, 93759, 107685, 111697, 204948, 121837, 224683,
    41987, 240848, 266106, 321744, 81512, 286714, 302059, 36060, 44309, 44716, 156038, 90299,
    197852, 300148, 51398]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [204276, 69892, 20106, 51554, 20187, 8166, 92292, 36323, 154534, 192661, 8157, 25784, 95, 59115,
    47152, 91138, 8223, 20300, 136958, 234893, 36372, 118948, 32270, 27341, 109763, 129784, 8507,
    20460, 59138, 51713, 95127, 102570, 75809, 95829, 184392, 45691, 145177, 76721, 163166, 8352,
    183637, 39465, 198020, 51991, 125, 92357, 102554, 49966, 240464, 190544, 45724, 39212, 245072,
    48346, 75911, 33489, 27691, 163219, 145189, 60207, 70223, 28468, 95869, 145693, 237472,
    277480, 8277, 154780, 95263, 102736, 214164, 9975, 135327, 229195, 138216, 102407, 31916,
    198810, 151185, 25865, 283218, 48075, 33988, 241333, 102618, 38798, 145664, 102603, 47337,
    1056, 145414, 145450, 45967, 230701, 168365, 122342, 95927, 281590, 124328, 59816, 110367,
    52397, 198708, 47218, 102362, 21146, 35945, 116064, 22188, 71698, 283454, 166522, 163209,
    21746, 10952, 147477, 244458, 29710, 158079, 155017, 104607, 47402, 54254, 94607, 20835,
    107502, 33977, 211209, 27732, 145657, 76984, 163257, 145434, 60890, 32942, 107627, 118979,
    146743, 124069, 276482, 175268, 146046, 236125, 158205, 157766, 53342, 248255, 41205, 94531,
    145852, 54452, 151567, 96127, 248293, 214308, 304472, 105009, 102090, 222645, 169603, 86040,
    117160, 63256, 72829, 105123, 124926, 80948, 83738, 61633, 147129, 253391, 12490, 225074,
    47210, 145613, 27673, 151150, 52713, 49977, 103073, 8961, 48523, 212519, 145625, 1607, 76849,
    141331, 3157, 41624, 83150, 3177, 199145, 185832, 146713, 109430, 60909, 72545, 246042, 48608,
    146022, 146074, 146086, 260759, 180654, 116859, 158496, 13025, 85833, 131559, 152079, 282847,
    151510, 172010, 104591, 11811, 30196, 151573, 155266, 163510, 10230, 33564, 23273, 222422,
    29682, 11953, 299148, 205085, 199545, 97046, 96423, 163444, 107788, 105116, 188464, 34240,
    158348, 249873, 102950, 32092, 216441, 26793, 55150, 117231, 93759, 23535, 12360, 22650,
    107685, 145017, 147584, 239512, 104254, 152368, 40864, 111697, 2852, 119935, 186097, 109007,
    146425, 129733, 111728, 204948, 296964, 278232, 87621, 225317, 91836, 98048, 75649, 14431,
    327188, 64673, 240632, 236234, 273911, 170266, 15446, 15484, 24250, 276804, 122712, 230558,
    265223, 139924, 42773, 6081, 6104, 306926, 266106, 306937, 277381, 262156, 122754, 318214,
    148570, 153114, 129553, 148608, 207568, 274100, 286792, 153178, 270022, 16824, 243127, 47870,
    282169, 177536, 17061, 210126, 68017, 149439, 119526, 18023, 300376, 287402, 18472, 294823]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [38697, 81901, 8124, 25462, 79155, 154035, 25246, 27254, 69933, 69956, 35554, 70408, 39218,
    25529, 82238, 51761, 59307, 20218, 8403, 59282, 20470, 244573, 52072, 163323, 26373, 36699,
    91166, 163265, 229247, 27434, 109778, 51864, 47192, 59992, 21676, 48450, 46205, 71102, 110377,
    39685, 91483, 32456, 10911, 30035, 22346, 182096, 281363, 23286, 40633, 96569, 232481, 271318,
    41987, 42003, 286595, 310918, 236316, 289481, 220747, 18040, 296389, 313408]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [38697, 81901, 154035, 79155, 69933, 25246, 27254, 70046, 35554, 81917, 39218, 115795, 25529,
    120418, 70408, 76781, 82238, 8250, 100215, 52125, 253, 91166, 51896, 47192, 39232, 52145,
    204631, 36699, 151123, 108893, 52604, 229247, 191160, 26373, 225025, 109778, 28659, 59992,
    163323, 9688, 163265, 39685, 206714, 10936, 151926, 30035, 155168, 123949, 40540, 182096,
    55850, 138574, 104985, 169314, 30343, 55104, 112322, 224745, 271318, 41987, 42003, 236892,
    220747, 119409, 266244, 300923, 222831, 18040, 293730, 297657]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38697, 81901, 25462, 69933, 79155, 25246, 27254, 115795, 70408, 20218, 8250, 120418, 59282,
    59307, 82238, 25529, 76781, 165433, 1174, 244573, 156687, 52125, 109960, 52145, 145592, 253,
    47192, 26373, 36699, 70296, 28659, 229247, 157728, 40106, 109778, 51896, 20418, 21676, 163323,
    118211, 70685, 224125, 46205, 110377, 1318, 181675, 141502, 151926, 30035, 123949, 236562,
    191063, 55850, 138574, 169314, 30343, 55104, 232481, 97445, 290340, 271318, 282884, 120940,
    220747, 317664, 114586, 18040, 313408]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [8141, 8124, 25266, 79155, 154035, 69933, 92985, 70046, 69956, 27254, 35554, 8403, 51704,
    100215, 20470, 91166, 51761, 27578, 231957, 191160, 39218, 8544, 108893, 234903, 26373,
    261078, 224745, 225025, 27434, 51864, 59992, 151123, 29423, 9688, 1174, 39685, 204631, 91187,
    206714, 10936, 13000, 30035, 173916, 182096, 55850, 104985, 208296, 112322, 96569, 26865,
    271318, 166816, 42003, 286595, 310918, 242793, 242877, 258948, 170886, 266244, 222831, 58114,
    161952, 308418, 18040, 106772, 297657]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [204276, 81901, 38697, 79155, 27254, 25246, 25462, 20218, 8166, 51554, 8507, 8157, 8250, 36323,
    76738, 25529, 145158, 20470, 33218, 91138, 109763, 109778, 102570, 231901, 28353, 123595,
    118948, 8352, 70408, 234893, 59115, 45691, 20418, 59307, 27434, 95127, 39465, 154534, 82238,
    59282, 231186, 20460, 75911, 156687, 198020, 136958, 125, 8697, 59550, 48346, 184445, 165433,
    240464, 230701, 70296, 47302, 245074, 95869, 116016, 25805, 95829, 52125, 59816, 154780,
    21676, 198708, 48450, 60207, 47961, 52855, 110389, 25865, 229247, 26379, 241333, 95927,
    163209, 36560, 110367, 46205, 1056, 77131, 145693, 144995, 110195, 9580, 214164, 36699,
    102618, 166522, 50028, 27673, 31916, 52713, 224125, 49977, 8986, 27728, 48523, 109981, 145657,
    25998, 96003, 48075, 9975, 145592, 157728, 123903, 72829, 224843, 12490, 245976, 45796, 21660,
    116230, 22954, 145548, 27691, 21273, 91483, 212519, 36486, 22188, 80541, 204968, 158195,
    22346, 216890, 280431, 122097, 40106, 54452, 96127, 111249, 30269, 169603, 86040, 231301,
    167307, 158079, 30343, 63256, 32092, 147129, 232481, 12473, 240582, 229460, 139023, 33280,
    52355, 145613, 21368, 47337, 165495, 192715, 110377, 1318, 21146, 145414, 107502, 116064,
    104211, 145945, 46012, 10800, 155103, 3157, 185832, 151234, 141502, 60909, 39999, 54259,
    53342, 154905, 146830, 204164, 110731, 116419, 94531, 282847, 244458, 151567, 37291, 154966,
    30196, 48821, 163510, 10230, 82011, 119030, 23273, 23286, 151284, 54679, 205954, 94574, 13093,
    55858, 299148, 138574, 141565, 199860, 166767, 63179, 219403, 92610, 144660, 124336, 163935,
    144543, 123205, 53921, 224658, 266708, 147584, 50094, 272357, 2852, 97445, 301844, 129733,
    111728, 204948, 319357, 296964, 125102, 269162, 278232, 249971, 257789, 159072, 141812,
    185220, 159089, 101824, 98048, 14423, 164238, 181116, 320935, 298696, 282870, 324118, 193864,
    328817, 280636, 148056, 262156, 113295, 148506, 220417, 274100, 220471, 187316, 177468,
    226729, 329124, 220747, 16759, 260072, 317664, 122867, 228714, 117759, 117772, 47870, 282161,
    177536, 155900, 197852, 18040, 313408, 273677, 162339]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [69892, 69956, 70014, 47152, 70132, 45724, 109823, 76702, 70329, 145177, 20541, 31878, 29087,
    198471, 20371, 116015, 8730, 77371, 163229, 59933, 115913, 150862, 109964, 118211, 26071,
    21746, 22316, 34032, 184963, 12122, 141174, 70685, 109999, 96033, 21414, 198661, 71698,
    156509, 173794, 168090, 109430, 123949, 191063, 259143, 190725, 41254, 243966, 157952, 224599,
    26874, 123259, 240632, 42773, 24489, 113765, 283025, 238698, 236021, 167796]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [115795, 20187, 20106, 120418, 51713, 47152, 76781, 102554, 51896, 110105, 39212, 145177, 253,
    183637, 39351, 45724, 184392, 92473, 33988, 77371, 26071, 163229, 141174, 277990, 229195,
    8730, 109960, 118211, 154643, 52145, 21746, 124328, 225074, 49966, 163323, 102362, 70685,
    8931, 96033, 1174, 237037, 151075, 71698, 102736, 157621, 76984, 181675, 207162, 156509,
    173794, 199145, 124062, 261582, 123949, 236562, 33344, 191063, 131559, 145852, 76270, 104591,
    151573, 199545, 97046, 157952, 83738, 144570, 240632, 5475, 42773, 6081, 6352, 120940, 270022,
    251125, 68017, 167796, 294823]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [115795, 20187, 35166, 69956, 70014, 120418, 51713, 109823, 76702, 20541, 110105, 31878, 109882,
    29087, 20371, 141174, 8730, 77371, 82280, 163229, 154643, 12122, 115913, 28468, 142170,
    109964, 118211, 26071, 59725, 204610, 157621, 52145, 83738, 225074, 150862, 163323, 70685,
    96033, 237037, 151075, 154803, 21414, 76984, 181675, 157683, 173794, 124062, 22316, 191063,
    136091, 116470, 104591, 163550, 157952, 224599, 78198, 159119, 240632, 42775, 120940, 24489,
    123327]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [69892, 92292, 20106, 70014, 20187, 51713, 70132, 183637, 47152, 45724, 145177, 92473, 163323,
    33988, 29087, 229195, 163219, 154643, 115913, 277990, 49966, 102736, 21746, 30035, 124328,
    83738, 8223, 20371, 28468, 45967, 145625, 71698, 76984, 283454, 207162, 156509, 102044,
    199145, 109430, 10911, 22316, 147477, 123949, 191063, 131559, 104591, 199545, 97046, 23535,
    175504, 61633, 117365, 225074, 271318, 310918, 240632, 42773, 6352, 129553, 270022, 289481,
    44026, 68017, 296389, 167796]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [204276, 69892, 27254, 8124, 25266, 20106, 27276, 35554, 92292, 36327, 8507, 192661, 8166,
    154035, 69956, 8157, 8223, 91138, 47152, 32270, 45724, 8403, 36380, 129784, 80404, 95829,
    231901, 20470, 51761, 91166, 76721, 51713, 95903, 102554, 52072, 51704, 31751, 183637, 198020,
    47135, 39388, 51864, 224078, 8544, 109921, 245072, 163158, 33489, 240464, 231957, 20707,
    59992, 21162, 216245, 27456, 20488, 229195, 48450, 71698, 168365, 95953, 60207, 38798, 198708,
    25936, 35945, 27578, 27732, 25983, 283218, 163209, 94185, 8352, 47402, 46205, 71102, 198810,
    145649, 26373, 110043, 216265, 124328, 27434, 27673, 47290, 9071, 39842, 234903, 154641,
    135327, 32456, 110481, 188319, 151567, 102090, 86040, 35727, 72829, 72142, 105123, 39520,
    94607, 39541, 212519, 91187, 102044, 138508, 146713, 10911, 118979, 40012, 294007, 157766,
    48745, 120452, 280431, 282847, 96127, 11911, 231449, 103161, 97014, 119188, 2554, 208296,
    237814, 105147, 23484, 40633, 50874, 4348, 12490, 33280, 47337, 1276, 1143, 49977, 145414,
    39685, 1607, 163257, 199145, 185832, 96299, 39977, 39999, 128323, 10994, 13000, 221714,
    146022, 27770, 11045, 124071, 196382, 207000, 154674, 287088, 204164, 23068, 3557, 281363,
    154966, 48821, 22448, 116482, 23273, 61143, 11330, 31861, 299148, 108639, 199545, 104992,
    105009, 103208, 41664, 29776, 105116, 259599, 32092, 216441, 123205, 55255, 13430, 22650,
    107685, 145017, 147584, 193845, 50094, 104254, 40864, 111697, 204948, 23769, 272440, 199958,
    271318, 64444, 214707, 324080, 41987, 42003, 327188, 254241, 229654, 310918, 322096, 198184,
    309917, 310726, 230558, 139924, 42773, 6104, 309544, 266106, 264235, 321586, 140039, 236316,
    239608, 321744, 271260, 242877, 133410, 186903, 56539, 15757, 293318, 43424, 302059, 153114,
    50492, 130827, 260477, 247177, 226806, 44026, 266244, 44309, 17069, 68017, 149439, 195755,
    58114, 18023, 197852, 161995, 99033, 210434, 296389, 99173, 106772, 167796, 305837, 99241]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [25462, 20202, 70132, 92985, 51554, 28296, 192613, 25805, 118948, 217467, 154534, 59282, 217070,
    217092, 163219, 20460, 25423, 59344, 198674, 234893, 192720, 21676, 20144, 20218, 116008,
    20812, 48346, 145693, 59816, 50028, 22346, 96959, 13093, 29855, 155017, 147129, 20761, 29423,
    108893, 229247, 3140, 72498, 26540, 207421, 11811, 185397, 23349, 97195, 103278, 51001,
    212658, 268907, 220274, 81512, 310060, 319378, 36060, 210126, 18437, 251559]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [8141, 69933, 192613, 95, 92985, 192636, 51554, 100215, 116008, 48346, 198674, 145693, 191160,
    39212, 70223, 28468, 192720, 92357, 234893, 39218, 154776, 230701, 31831, 283454, 261078,
    59816, 110367, 104607, 145605, 102603, 52836, 27691, 122342, 107627, 10936, 97002, 304472,
    104985, 96410, 26865, 27341, 145189, 190544, 29423, 95263, 108893, 52397, 102362, 54254,
    212094, 48523, 214164, 102618, 141331, 3140, 72498, 48608, 51185, 61933, 236125, 146074,
    146086, 85833, 104591, 11811, 10230, 48863, 222422, 214308, 29682, 118737, 63783, 158348,
    224745, 55266, 225025, 225317, 14431, 214854, 289326, 258948, 6762, 286792, 161041, 57109,
    315548, 222831, 277213, 300376, 18472]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [81901, 25462, 25246, 70132, 69933, 28296, 95, 51554, 118948, 59282, 244573, 20460, 163219,
    25805, 59346, 154534, 92357, 48346, 154780, 20218, 234893, 59816, 110367, 21676, 145693,
    36699, 109763, 109778, 28468, 145605, 54254, 27691, 48523, 48075, 122342, 22346, 13093,
    147129, 95263, 52397, 50028, 25632, 25865, 22188, 230701, 229247, 59933, 102618, 146086,
    85833, 104591, 11811, 184557, 154952, 10230, 97195, 53921, 152368, 129733, 296964, 278232,
    91836, 220274, 289326, 148608, 286792, 220747, 210126]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [20202, 35178, 69933, 92985, 192613, 28296, 192636, 231886, 217070, 217092, 116008, 25423,
    198674, 191160, 20812, 8448, 93301, 59344, 192720, 92357, 28468, 95849, 95881, 28515, 29423,
    261078, 95263, 108893, 212094, 48479, 59933, 214164, 10936, 40041, 96959, 97002, 63783, 26865,
    27343, 145189, 47356, 100447, 122342, 236929, 3140, 48608, 203424, 85833, 174895, 54446,
    48863, 222422, 214308, 86452, 97204, 109544, 158348, 103278, 55266, 179325, 225025, 326181,
    196600, 226131, 268907, 220274, 43091, 73631, 258948, 297236, 325816, 251559]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [204276, 79155, 81901, 38697, 49439, 69956, 25462, 27341, 125, 70014, 25529, 136958, 25805,
    70132, 76738, 20460, 28353, 189158, 76702, 145158, 20371, 20470, 8277, 448, 33546, 471, 95473,
    33218, 31878, 70408, 29087, 91128, 207699, 49502, 20541, 20868, 70150, 20951, 115913, 118948,
    115932, 109839, 95127, 51887, 75035, 491, 253505, 248228, 8921, 116016, 150862, 38754, 150931,
    130473, 36512, 59419, 51975, 156687, 50787, 82221, 217560, 8719, 36441, 20607, 70296, 8762,
    9674, 123139, 207318, 47985, 52803, 21296, 21051, 9443, 28655, 192721, 21414, 123792, 217579,
    207988, 26379, 129688, 29145, 8323, 52795, 228226, 91483, 31931, 60160, 145434, 9296, 1507,
    70817, 812, 84905, 45796, 33280, 1015, 100347, 59741, 85358, 77131, 104211, 25984, 21660,
    205883, 1523, 27728, 168350, 36484, 144993, 192715, 110377, 1673, 48075, 138189, 110367, 1434,
    48450, 165495, 26071, 49825, 9715, 1081, 145550, 217213, 21693, 22954, 52855, 70957, 1128,
    8986, 157703, 4824, 157833, 119014, 241358, 190725, 23219, 116509, 145945, 102709, 46241,
    72498, 168090, 4801, 3217, 11653, 40140, 259143, 155251, 37265, 154944, 30196, 11237, 96131,
    224250, 41254, 288789, 96167, 23205, 157664, 184078, 224397, 61592, 23244, 86295, 117090,
    141565, 184852, 231301, 34163, 111500, 199860, 219403, 34224, 117164, 53877, 29855, 248307,
    32092, 266708, 13440, 108866, 23583, 2890, 117365, 83396, 248775, 1951, 168456, 1711, 60823,
    199026, 141502, 92555, 218971, 171959, 156879, 291297, 11679, 10969, 95310, 40018, 10994,
    269287, 60974, 22316, 142886, 116859, 29526, 211223, 146830, 206721, 116400, 280431, 2236,
    205047, 40106, 223387, 29569, 116470, 37258, 138244, 231482, 22441, 10150, 85922, 96382,
    10230, 23193, 241412, 36923, 151284, 240242, 116192, 219600, 26756, 62114, 219642, 124302,
    144650, 117109, 303760, 266088, 3717, 37017, 4908, 169096, 249419, 12190, 245147, 224647,
    124336, 55165, 147072, 30475, 111572, 119243, 124437, 51221, 121543, 112381, 269061, 4270,
    175684, 61725, 97426, 111199, 223099, 169409, 12614, 12632, 22812, 41472, 223467, 22032,
    249850, 169458, 155346, 157023, 76346, 188521, 22842, 33959, 219524, 59694, 3140, 142531,
    26463, 151419, 147430, 147446, 33778, 2115, 141376, 245680, 154905, 128297, 180654, 26514,
    110630, 168106, 129724, 3402, 13027, 129833, 229115, 123903, 34032, 51475, 3580, 85912, 34054,
    243966, 175284, 10270, 85963, 185397, 119177, 166738, 116533, 289035, 108639, 36153, 100829,
    112188, 96423, 54809, 12041, 63124, 23424, 228430, 82627, 224625, 167307, 136970, 34258,
    249873, 158365, 30395, 86958, 47781, 276750, 224658, 86978, 151600, 80979, 189959, 62382,
    2811, 26850, 29890, 143590, 50248, 26874, 103446, 152395, 186097, 301844, 236984, 26943,
    132105, 147185, 246289, 13988, 306350, 13536, 120582, 21619, 263812, 72276, 143511, 11550,
    211960, 211933, 112649, 40378, 96287, 110480, 151267, 62009, 23360, 63757, 11393, 23418,
    96413, 169314, 37382, 117023, 124717, 237656, 12240, 37558, 2749, 166586, 245475, 40693,
    54063, 152273, 295608, 242088, 158100, 12549, 156707, 174955, 146532, 203465, 271540, 64089,
    139198, 307850, 125102, 87527, 87649, 278243, 174043, 141814, 214707, 237973, 143275, 218784,
    186289, 310893, 274355, 191572, 182410, 242407, 14474, 181116, 98186, 219940, 327809, 14673,
    182453, 225540, 304553, 280636, 194618, 147929, 78418, 296142, 322998, 5654, 5705, 236698,
    200442, 289201, 276409, 286100]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [304987, 174121, 254465, 24021, 173620, 159852, 188636, 15084, 49681, 108340, 139895, 92003,
    193295, 294898, 88491, 122245, 245725, 170471, 6255, 192091, 281950, 304702, 130718, 24373,
    43485, 295031, 309597, 50453, 193393, 148739, 37994, 233588, 24489, 43574, 16038, 220471,
    155620, 38038, 148819, 308165, 155633, 280108, 195165, 271359, 326024, 305468, 325463, 16123,
    275041, 311359, 292163, 317632, 201328, 246896, 149017, 16207, 126335, 126336, 190157, 299428,
    305523, 123264, 321274, 283299, 283844, 255065, 161187, 300347, 235470, 318553, 262434,
    211544, 117734, 222034, 16846, 195527, 327907, 228699, 230590, 117772, 328199, 46629, 201643,
    126789, 317724, 149200, 177490, 177536, 7648, 206908, 255346, 155900, 205678, 251221, 190946,
    119526, 44438, 155909, 161664, 253341, 289654, 119958, 119658, 243475, 321161, 252595, 58310,
    222854, 328717, 202431, 306538, 227328, 162244, 287402, 309369, 185280, 210516, 231139,
    247544, 181401, 173370, 296633, 38533, 127595, 134894, 47927, 234423, 294951, 45034, 272128,
    227492, 227558, 178264, 118483, 197195, 181767, 263032, 49306, 320414, 269228, 115370, 39090,
    213985, 207636, 24966, 38624, 99683, 234589, 267875, 178468, 180125, 115550, 165331, 245372,
    183399, 247737, 45373, 286210, 19468, 303469, 213908, 263044, 150304, 247759, 180160, 99856,
    127899, 321199, 288188, 128012]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [32, 20144, 25246, 28296, 31658, 207106, 20200, 25354, 8096, 45695, 8499, 184417, 35166, 82187,
    64, 8153, 74695, 8250, 8196, 8182, 59032, 25419, 20488, 85100, 8544, 79313, 70329, 49925,
    143022, 33269, 25814, 28405, 52007, 74610, 84812, 20300, 79247, 32385, 240464, 79223, 240072,
    80404, 20812, 32438, 142164, 109950, 8581, 261477, 198020, 185057, 207915, 9228, 38866,
    103105, 51444, 36380, 219219, 1642, 28586, 110214, 249765, 79945, 184951, 21332, 36560, 52884,
    145399, 52653, 52418, 163229, 71037, 110042, 141172, 203330, 91346, 21273, 22166, 109973,
    283219, 128237, 33617, 112252, 109778, 21111, 224125, 71666, 39615, 141226, 21004, 203383,
    181669, 190615, 145975, 118293, 117084, 208503, 119897, 37046, 78091, 224882, 104596, 109999,
    82417, 128311, 52539, 154381, 131344, 75159, 91255, 154087, 2300, 32520, 301005, 116264,
    120495, 181739, 168999, 26718, 116946, 163362, 303752, 197216, 230754, 37468, 63230, 224744,
    192893, 128435, 208589, 131951, 111134, 185965, 1108, 33240, 70685, 21535, 36607, 92494,
    131105, 237037, 80541, 141316, 10800, 86808, 206609, 269358, 110449, 252763, 21812, 179229,
    197066, 11119, 119107, 129149, 248605, 27820, 54503, 30156, 166539, 110938, 71458, 121486,
    10623, 263185, 29642, 10682, 288700, 119030, 94566, 120705, 272397, 214308, 34086, 54852,
    128997, 36976, 93132, 97172, 297988, 208536, 30375, 3880, 53921, 155037, 103359, 54078, 54082,
    112337, 30522, 34321, 232263, 130589, 72948, 12437, 117384, 142325, 14073, 296913, 129635,
    87543, 41970, 208894, 166848, 125369, 280733, 112912, 119328, 229821, 42857, 189416, 15903,
    233539, 192202, 254890, 302429, 250609, 195137, 286878, 315508, 322376, 327067, 211563,
    247259, 114304, 293525, 255198, 275422, 313069, 17084, 291806, 115043, 171234, 318712, 304147,
    298273, 18348, 128816, 181388, 127426, 103923, 326794, 38527, 127576, 18700, 309284, 196792,
    162527, 44915, 188121, 115258, 119689, 241556, 45150, 19028, 19180, 307417, 121390, 38646]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [27266, 94354, 20169, 211149, 154017, 8124, 85112, 25542, 36502, 8656, 8407, 118188, 59642,
    38732, 228196, 51864, 224081, 206980, 1380, 58977, 31776, 130987, 142189, 222365, 29415, 1918,
    100407, 1033, 118246, 218183, 768, 9561, 241933, 190604, 111333, 185391, 129015, 81058, 135,
    93009, 151208, 123813, 33591, 52254, 219325, 218726, 29495, 240423, 2304, 217508, 123428,
    112085, 34192, 12108, 13846, 191352, 3946, 12345, 224830, 147584, 12496, 73100, 293120,
    125855, 118433, 101216, 299027, 243563, 38492, 289722, 185307, 171575]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [27241, 198462, 27254, 320, 20169, 8124, 33415, 20218, 49936, 48346, 145257, 51784, 163211, 233,
    206986, 58977, 82238, 59282, 109964, 51554, 47961, 245976, 50028, 154791, 116361, 96003,
    123595, 27434, 31776, 101686, 52705, 8931, 154803, 1091, 52254, 205954, 30269, 232481, 59816,
    100407, 100729, 203252, 204141, 76760, 9561, 197202, 110105, 95927, 219325, 230428, 204987,
    110553, 119847, 199166, 147022, 112132, 142705, 40611, 123205, 291878, 249971, 140716, 95100,
    264688, 115116, 106756, 289722, 119974]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [39161, 20169, 154017, 33415, 211149, 85112, 20218, 82751, 118188, 59282, 59642, 116361, 38732,
    236039, 184392, 31776, 1380, 58977, 47961, 32330, 109964, 138166, 110105, 76911, 1918, 39527,
    50028, 154791, 31715, 52705, 38880, 154803, 52254, 122371, 190604, 111333, 81058, 232525,
    100962, 111164, 137, 93009, 39252, 29415, 100407, 1033, 100729, 101686, 142674, 8931, 118246,
    768, 197202, 219325, 204987, 119847, 199166, 240423, 61947, 2304, 2426, 217508, 121461,
    278073, 111305, 147022, 128274, 112085, 191352, 185391, 23485, 3946, 224830, 147584, 117306,
    111173, 75593, 83991, 87601, 200296, 109173, 117500, 120876, 161505, 117751, 44238, 171202,
    101216, 115116, 119974]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [198462, 27266, 320, 211149, 20218, 8124, 154017, 233, 49936, 79299, 82238, 48346, 36502, 8656,
    163211, 51784, 8407, 206980, 59642, 47961, 245976, 1380, 69892, 51554, 51864, 118188, 59282,
    116361, 59816, 50028, 205954, 30269, 111511, 63293, 129015, 232481, 70237, 29415, 1033, 95927,
    96105, 204987, 2304, 2426, 26232, 138557, 40611, 13846, 143169, 211281, 291878, 296984,
    112977, 125855, 308440, 327674, 299027, 289722, 284140, 299594]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 27241, 203133, 28283, 25246, 27254, 198462, 51554, 35166, 20218, 8507, 8153, 91138, 45691,
    107453, 170, 298, 79198, 143022, 8250, 123595, 27434, 20418, 70329, 197, 109763, 141172,
    49940, 412, 47961, 115859, 36323, 102570, 48403, 109778, 447, 184445, 154534, 82238, 48346,
    8730, 51784, 109823, 218103, 240464, 105, 39190, 95869, 59282, 39465, 47302, 198020, 52125,
    110105, 142170, 59550, 700, 31764, 165433, 233, 79313, 8697, 245976, 36560, 50028, 109964,
    1642, 184951, 234893, 96033, 3119, 204141, 229247, 163229, 130385, 33619, 95927, 198708,
    154791, 76004, 21273, 116361, 1651, 96003, 768, 82280, 60402, 197202, 971, 52459, 59816,
    145613, 21368, 27673, 224125, 8931, 52884, 207714, 237037, 109981, 145657, 145487, 48588,
    1091, 165478, 36699, 131799, 54452, 22515, 163362, 119897, 992, 9528, 21676, 70658, 91310,
    46205, 1155, 109999, 26088, 154803, 76760, 1502, 163257, 75159, 173794, 3157, 157728, 232194,
    154087, 141365, 10476, 82011, 205954, 30269, 13093, 214429, 138574, 163584, 224599, 137313,
    117084, 83643, 2611, 41383, 13279, 2668, 3880, 147129, 1108, 47323, 31916, 52713, 70685, 1318,
    145460, 107502, 92494, 204610, 1583, 25757, 39795, 107563, 10800, 137123, 142251, 190615,
    151234, 151883, 91255, 2016, 269358, 110449, 54259, 196382, 158195, 179229, 53342, 199166,
    29246, 2144, 22346, 38975, 191063, 204164, 61960, 61389, 122097, 36857, 244458, 4854, 27820,
    54503, 37291, 131430, 47485, 23286, 94574, 118720, 214308, 213568, 217700, 142705, 62129,
    157952, 291649, 36976, 3609, 2560, 12122, 122119, 199651, 3859, 62279, 128352, 253540, 167335,
    123205, 53921, 3914, 50086, 232481, 111674, 117384, 240582, 319764, 312424, 249971, 257789,
    159072, 159119, 269474, 64516, 276123, 159276, 14423, 241448, 155413, 282870, 159536, 148056,
    324779, 189416, 120940, 193081, 274100, 89052, 113765, 226632, 180862, 177468, 226729, 126720,
    329124, 136165, 161280, 140716, 220747, 7268, 323236, 117759, 135686, 44072, 121087, 164908,
    47870, 273065, 7782, 264688, 27106, 127282, 58199, 289679, 313408, 188037, 213512]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [20144, 8096, 207106, 150, 115795, 28405, 320, 32385, 8196, 59032, 224045, 8909, 9203, 9328,
    49543, 219219, 181675, 163211, 32877, 8742, 118574, 96068, 271515, 237530, 112252, 232242,
    74695, 8379, 31776, 59725, 20983, 28586, 138166, 9852, 155103, 249279, 119847, 130553, 199042,
    32520, 10494, 248605, 168999, 179080, 100321, 77545, 78005, 111418, 241393, 62340, 208199,
    130589, 104846, 142325, 41970, 239598, 220013, 112912, 250609, 286878, 122892, 275422, 162037,
    298273, 103972]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [20187, 115795, 8166, 64, 150, 109882, 28405, 75911, 262, 425, 230701, 49543, 120418, 95822,
    8379, 8366, 231186, 118211, 9580, 181675, 163209, 92610, 32877, 31776, 245074, 77371, 154780,
    21146, 1599, 145625, 157621, 52145, 111418, 232242, 598, 9203, 47337, 49977, 74827, 50926,
    27691, 110389, 154643, 9852, 157683, 155103, 10894, 119847, 216890, 136091, 116438, 179080,
    163550, 78198, 2852, 139023, 237415, 16759, 122892, 18040, 68701, 298287]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [20187, 115795, 207106, 109882, 28405, 8196, 175161, 74610, 70540, 230701, 184392, 224045,
    70073, 173663, 32385, 59032, 39212, 8909, 9328, 118211, 1599, 163209, 8366, 231186, 219219,
    118574, 77371, 154780, 157621, 181675, 237530, 111418, 112252, 8742, 9203, 47337, 142674,
    49977, 74827, 110389, 76030, 48523, 28586, 96068, 154643, 52145, 9852, 155103, 249279, 131270,
    165832, 119847, 53409, 130553, 216890, 199042, 116438, 248605, 77545, 35322, 147542, 104676,
    163842, 232242, 2852, 130589, 104846, 142325, 239598, 322657, 112912, 181295, 140619, 122892,
    18040, 298273, 262805, 103972]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [20144, 64, 150, 8196, 59032, 320, 75911, 262, 231901, 224045, 49543, 95822, 425, 165455, 8379,
    118183, 231186, 118211, 9561, 163209, 32877, 598, 77371, 154780, 1599, 216276, 237530, 179080,
    92610, 123259, 8366, 47337, 50926, 110389, 212519, 28586, 74737, 155103, 3199, 110501, 72606,
    171990, 130553, 216890, 10494, 219362, 77545, 111330, 184963, 2852, 139023, 272449, 328817,
    84162, 98517, 112912, 122892, 68701, 298273]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [32, 20144, 207106, 20218, 115795, 35166, 8096, 45691, 82238, 184417, 8153, 109804, 33415,
    115859, 8196, 8250, 74695, 51704, 39190, 47961, 20480, 49940, 123595, 8182, 137, 85100, 8507,
    51784, 118602, 28405, 447, 20418, 123717, 79313, 39212, 36323, 224045, 33269, 109942, 141172,
    32385, 184445, 240464, 100239, 105, 58977, 74610, 8742, 39252, 198020, 59032, 184392, 59282,
    142164, 109823, 261477, 154803, 163211, 93009, 184951, 236039, 31776, 165433, 116361, 32924,
    52212, 59073, 100407, 109964, 96068, 768, 145487, 203383, 219219, 110284, 116319, 21368,
    116789, 91346, 204141, 9328, 110214, 197202, 130385, 1091, 110042, 93380, 31715, 70685, 20983,
    76004, 92494, 123106, 229247, 110105, 79945, 52254, 29054, 112252, 36560, 151050, 100729,
    50028, 154791, 142674, 145460, 204610, 52653, 28586, 76760, 138166, 60402, 163229, 151234,
    146188, 237530, 100321, 41383, 63293, 116662, 39527, 203330, 101686, 52884, 1318, 91341,
    85389, 8955, 128311, 109981, 20882, 80541, 9852, 190615, 157728, 151883, 165832, 154087,
    52993, 77234, 169286, 122371, 110927, 181739, 10609, 27834, 86257, 54615, 116934, 121488,
    82009, 111305, 26718, 23286, 30269, 78005, 163362, 111418, 23399, 117084, 83643, 2652, 2668,
    119897, 78091, 124406, 105184, 232242, 147584, 12437, 224882, 111164, 105313, 224146, 1398,
    145613, 52713, 224125, 8931, 109999, 36607, 59725, 137813, 110309, 237037, 1621, 219325,
    249279, 1959, 172146, 74910, 91255, 2016, 204987, 119847, 179229, 158504, 50074, 53409,
    199166, 29246, 61947, 237068, 122097, 36857, 10494, 243938, 207397, 110797, 122358, 248605,
    301005, 27820, 217508, 121486, 208163, 181958, 33556, 110991, 147022, 128274, 30245, 11884,
    272397, 214308, 112132, 34086, 217700, 142705, 182279, 235053, 157952, 111447, 219045, 54852,
    128997, 36976, 75518, 124100, 208536, 212532, 3845, 191352, 3880, 21965, 122630, 155037,
    232423, 29879, 208199, 111084, 54082, 112337, 224830, 117306, 111109, 4303, 138432, 167352,
    130589, 104846, 117384, 225065, 142325, 291878, 14065, 319764, 223534, 87543, 200204, 280591,
    155421, 282870, 239598, 117500, 125730, 120876, 181295, 15903, 16689, 140716, 114133, 323236,
    161505, 95100, 117759, 114293, 114304, 122892, 189074, 264688, 306142, 324066, 171234, 162037,
    115116, 304418, 313408, 18212, 106756, 298273, 262805, 18348, 128816, 188063, 127422, 162301,
    127426, 178129, 213512, 262970, 19023, 290114, 299630, 289772, 115520, 107122, 178556, 38646]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [39161, 28296, 31658, 28283, 82187, 20169, 211149, 25334, 64, 25246, 25354, 25419, 20300, 82751,
    143022, 25814, 49925, 52418, 38732, 185057, 80404, 32330, 1033, 39615, 33617, 1918, 112085,
    23485, 109778, 20812, 29415, 9228, 60379, 116348, 131105, 76030, 104479, 52539, 206004, 71122,
    30156, 271515, 190604, 173976, 111333, 141517, 37468, 117194, 22706, 232525, 83991, 166848,
    14846, 252141, 119328, 78554, 192202, 66820, 120940, 286878, 195492, 211563, 118427, 275422,
    101216, 188121, 135149]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [203133, 27241, 198462, 20169, 28283, 25246, 27254, 20187, 412, 51554, 91138, 109882, 48346,
    48403, 154534, 107453, 175161, 95869, 76030, 8697, 218103, 145257, 154780, 157621, 48588,
    70073, 142828, 96003, 33617, 700, 20827, 95927, 232194, 54452, 27434, 102570, 70540, 245976,
    9203, 77371, 27673, 47337, 107502, 21273, 25757, 154643, 155103, 4854, 271515, 86254, 77545,
    35322, 13093, 62129, 13279, 228996, 22706, 5034, 240582, 312434, 249971, 64516, 120940,
    274100, 286878, 38256, 17296, 18040]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [203133, 27241, 82187, 28283, 20169, 25246, 27254, 25334, 25354, 70025, 32330, 20187, 107453,
    109882, 412, 175161, 154534, 91138, 82751, 8697, 70073, 25814, 70540, 142828, 36356, 96003,
    157621, 104479, 1033, 60379, 244792, 38732, 33617, 95927, 112085, 27434, 20827, 9203, 9228,
    77813, 116348, 131105, 206004, 151400, 71122, 271515, 86254, 190604, 77545, 102804, 13279,
    228996, 23485, 117194, 22706, 5034, 232525, 240582, 83991, 249971, 139333, 166848, 168531,
    252141, 120122, 120940, 286878, 211563, 247259, 58552]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [203133, 27241, 28296, 198462, 28283, 82187, 27254, 25246, 20169, 64, 25354, 412, 32330, 107453,
    154534, 49925, 48403, 51554, 25419, 48346, 143022, 84812, 145257, 9203, 96003, 33617, 25814,
    77813, 95927, 27434, 109778, 20812, 142828, 245976, 9228, 1155, 131105, 1642, 21273, 22166,
    25757, 21004, 206004, 252763, 53342, 271515, 168999, 205954, 141517, 13093, 192893, 249971,
    220013, 120940, 274100, 250609, 286878, 211563, 247259, 118427, 275422, 127576]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [8124, 27241, 20144, 69892, 27254, 28296, 25246, 198462, 20200, 51554, 20218, 320, 8153, 64,
    8196, 49936, 59171, 49543, 203149, 51784, 219211, 143022, 85092, 165455, 28550, 25419, 25917,
    145257, 8592, 245960, 9055, 39465, 109950, 32385, 206986, 48346, 8892, 27434, 20812, 8730,
    700, 233, 116015, 59282, 8581, 8879, 245976, 77165, 51864, 31764, 121701, 59816, 21573,
    163229, 221531, 95927, 50028, 154791, 70658, 52884, 96003, 137151, 29125, 1642, 229247, 21273,
    74737, 21004, 33202, 60088, 1091, 189259, 119897, 109778, 447, 1110, 237037, 76760, 102737,
    46238, 214164, 173794, 131799, 216276, 230428, 86819, 179080, 10629, 111511, 13980, 21676,
    3091, 1155, 28586, 75159, 263713, 110449, 50191, 204987, 53342, 3360, 207849, 122097, 10522,
    11811, 120495, 168999, 48821, 72662, 45886, 205954, 80648, 30269, 13093, 13120, 197216, 13795,
    40611, 230754, 230707, 78091, 107679, 13938, 147129, 232481, 4387, 248333, 145866, 83848,
    207449, 22063, 86100, 184614, 46205, 29495, 268541, 10911, 244587, 13002, 21812, 54285,
    231809, 21894, 199166, 11119, 130553, 237068, 2304, 54503, 30146, 30187, 166539, 26632,
    110938, 157852, 23286, 94574, 11865, 86315, 216343, 272397, 138574, 213568, 217700, 234974,
    112206, 93132, 131639, 185195, 97172, 86939, 253540, 11462, 3914, 129445, 155037, 242166,
    111080, 54078, 131951, 143169, 211281, 168186, 123259, 252751, 199681, 263160, 152594, 96844,
    142325, 14065, 14089, 319764, 64098, 237879, 283553, 249971, 142940, 41970, 307919, 73323,
    73342, 186800, 112912, 112977, 226177, 180505, 113295, 302053, 250609, 297788, 250642, 322029,
    148947, 261305, 67224, 286878, 220747, 293525, 117781, 314110, 7584, 319265, 80351, 17061,
    17084, 264688, 17360, 318658, 270598, 213243, 308440, 289679, 188037, 327674, 298273, 289722,
    127576, 120201, 188121, 205825, 45013, 31546, 162778, 90920, 19569, 69481, 282521]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [74523, 74529, 25354, 27266, 8096, 207106, 82238, 35166, 51444, 8182, 8407, 32438, 36502, 8223,
    59032, 79313, 240464, 74695, 8250, 261477, 231186, 221537, 70329, 198020, 21368, 79223, 79247,
    70161, 8539, 21119, 224220, 190615, 47961, 33269, 104596, 60004, 80260, 224125, 118246, 25757,
    283219, 9786, 249765, 141316, 116264, 118293, 163362, 117084, 208503, 34185, 224744, 11472,
    117399, 152617, 141172, 39520, 203330, 33240, 70685, 145399, 20908, 52539, 128237, 91255,
    141359, 269358, 179229, 248605, 27820, 10623, 26232, 10682, 217159, 128997, 36976, 144527,
    228983, 34309, 63230, 192893, 29879, 112337, 131708, 208589, 185965, 117384, 13529, 12723,
    296913, 296984, 87848, 164387, 65726, 240848, 189416, 179710, 247259, 115043, 300148, 127426,
    309284, 282370, 284140]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [32, 28283, 203133, 8507, 27266, 107453, 95822, 231901, 79198, 82238, 109763, 32285, 198471,
    8403, 163209, 154534, 8250, 412, 218103, 184445, 197, 70329, 598, 92995, 170, 47961, 32877,
    48371, 20418, 116361, 123595, 234893, 8379, 198020, 118574, 36560, 1599, 197202, 965, 33619,
    240464, 992, 145613, 52713, 204141, 109981, 216890, 237530, 111330, 22515, 163362, 2611,
    141174, 102570, 9528, 198708, 21368, 27673, 224125, 25757, 145657, 107563, 165476, 10800,
    156509, 180392, 269358, 110497, 118292, 131430, 212128, 119153, 214429, 142705, 36976, 184963,
    137313, 2560, 3880, 128352, 123205, 117384, 312424, 64190, 257789, 269474, 189416, 226729,
    228714, 27106, 115041, 162002, 68701]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [32, 28283, 25354, 8507, 207106, 8096, 59032, 35166, 107453, 8182, 39190, 184417, 79198, 163211,
    154534, 8250, 32877, 412, 123595, 8223, 261477, 218103, 9228, 47961, 51444, 70329, 198020,
    240464, 36560, 109964, 21368, 116361, 130385, 184951, 146188, 141172, 102570, 198708, 145399,
    22166, 204141, 109973, 283219, 768, 197202, 32520, 301005, 118292, 22515, 163362, 117084,
    79313, 9520, 52713, 70685, 224125, 26086, 25757, 52539, 219325, 190615, 269358, 154087,
    252763, 179229, 248605, 27820, 271515, 10682, 82011, 212128, 120705, 214308, 142705, 36976,
    137313, 3609, 2560, 2611, 3880, 123205, 192893, 232423, 112337, 117384, 296913, 257789,
    159072, 159119, 269474, 189416, 95100, 247259, 306142]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [32, 74523, 25251, 8096, 27266, 107453, 35128, 8223, 198471, 412, 163209, 197, 32877, 39759,
    231186, 39664, 786, 123733, 51444, 20418, 92995, 221537, 213, 9528, 145399, 1599, 768, 34185,
    100875, 8379, 102570, 80260, 21119, 9812, 33619, 91187, 40165, 26232, 2611, 224744, 11472,
    117399, 8407, 39520, 104596, 203330, 91310, 70685, 224125, 1583, 25757, 39795, 165476, 100641,
    179225, 10410, 23126, 91579, 189938, 10682, 61143, 95339, 100791, 245452, 184963, 144527,
    181020, 2560, 228983, 72829, 192893, 208552, 191277, 48164, 208589, 64190, 240848, 247259,
    140868, 38307, 234289, 184364, 115041, 270590, 321126, 58379, 300148, 95783, 284140]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [25251, 28296, 92292, 20106, 20144, 8157, 20218, 27276, 20202, 32270, 74695, 39173, 39190, 8223,
    137, 91138, 35126, 27456, 59051, 277, 20470, 59073, 20812, 82264, 8448, 25423, 33546, 115896,
    27365, 48493, 390, 228196, 70150, 80404, 109921, 39263, 223812, 39388, 183637, 93284, 20573,
    217092, 52023, 39295, 107502, 39482, 8624, 39664, 59838, 91483, 20761, 39420, 163158, 20700,
    20839, 39427, 9296, 39520, 39759, 39580, 207714, 25983, 1276, 39795, 21162, 60004, 21111,
    20857, 9674, 25936, 205883, 39615, 9413, 39644, 95927, 39733, 27493, 27552, 60440, 9808,
    33988, 203291, 135327, 33320, 27749, 27673, 33977, 217579, 283144, 27530, 216245, 165470,
    204600, 10026, 91187, 216265, 108786, 59858, 917, 33583, 128989, 39882, 28921, 35676, 21510,
    39820, 77165, 910, 243861, 77378, 92995, 1081, 33679, 109428, 96105, 231809, 189282, 26540,
    154674, 168999, 10548, 253991, 10629, 189938, 26234, 208163, 29303, 124145, 3140, 167176,
    74882, 40409, 204968, 29459, 41196, 1760, 40041, 23001, 21805, 2068, 158168, 256622, 218212,
    53309, 2140, 245111, 199166, 3402, 40086, 39932, 40524, 174895, 231457, 2463, 3557, 47768,
    22441, 22448, 40570, 27871, 108612, 224520, 138493, 40428, 10083, 39999, 40012, 204987, 40022,
    269287, 3304, 213486, 41205, 3328, 29204, 40468, 41221, 291315, 11164, 30115, 1836, 40505,
    2390, 207421, 219347, 3535, 29569, 146187, 85677, 23126, 10561, 151573, 61143, 41274, 41296,
    2530, 48900, 109544, 23484, 86958, 40742, 111623, 13430, 23557, 40309, 221787, 147201, 263820,
    174955, 33019, 103522, 4607, 224683, 179329, 30669, 32576, 269080, 280413, 168924, 53384,
    40480, 40140, 40540, 10604, 212596, 41290, 117117, 131639, 41322, 40611, 34185, 3705, 103250,
    34298, 208552, 204701, 80964, 41772, 40780, 40806, 40847, 2845, 83236, 40864, 235757, 103460,
    12448, 4387, 40954, 40970, 23642, 83825, 172616, 41011, 41065, 93806, 51041, 121837, 12837,
    4579, 41593, 41167, 23719, 41644, 13043, 105009, 102090, 34159, 2554, 3674, 32959, 41664,
    34238, 41711, 158312, 259599, 97244, 12188, 212633, 245147, 22581, 22596, 40633, 40277, 41420,
    41744, 41433, 40675, 40693, 40713, 191370, 120763, 62487, 232481, 104820, 40902, 41461, 40997,
    41472, 41501, 41782, 71588, 41507, 121649, 4484, 12821, 27644, 41526, 22093, 257704, 41798,
    41834, 120856, 26756, 173889, 13810, 2560, 3733, 3827, 3845, 12218, 103278, 27894, 111108,
    13516, 41097, 87433, 257029, 23769, 30725, 272440, 75608, 181079, 125041, 317473, 303729,
    269427, 223854, 186236, 132243, 23807, 87617, 314642, 64461, 41945, 87731, 41987, 186303,
    293058, 75649, 321479, 263272, 42127, 225438, 219934, 64753, 254241, 5408, 42133, 152841,
    282788, 106007, 42150, 225536, 256459, 194599, 34541, 159566, 245186, 23813, 42246, 42266,
    316101, 42345, 42358, 42378, 42399, 184678, 305972, 42449, 132738, 42501, 15013, 24047,
    109244, 182545, 42543, 76353, 285384, 209160, 87915, 93944, 322072, 319687, 95665, 42598,
    42617, 319058, 15155, 321343, 15225, 321006, 174222, 92642, 289251, 139758, 42656, 98918,
    42681, 125563, 322097, 261994, 273911, 34601, 15446, 31082, 33079, 225912, 209405, 15562,
    312543, 308740, 42703, 42719, 42726, 42739, 42764, 112977, 278366, 306904, 220274, 192061,
    81485, 236316, 194897, 239608, 267166, 42965, 43001, 43018, 43034, 281950, 43107, 128528,
    43200, 129757, 43231, 43276, 318018, 43317]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [325847, 186975, 313811, 288846, 308813, 257118, 328866, 176958, 43404, 15864, 43423, 197799,
    43424, 43466, 160503, 24373, 43487, 220398, 203869, 50466, 206466, 24435, 50498, 193393,
    43555, 193412, 16003, 265758, 258148, 295335, 173003, 43587, 43608, 245847, 43631, 43641,
    67053, 291340, 43696, 43722, 291394, 309928, 191086, 43759, 220690, 244474, 126254, 252907,
    43795, 43811, 164707, 43849, 92168, 261404, 56802, 16317, 28173, 288443, 7053, 325515, 319237,
    43951, 78647, 43980, 174414, 201547, 217789, 322718, 212724, 238765, 195527, 44026, 266244,
    44053, 190183, 44143, 44170, 44182, 293543, 185478, 36060, 17069, 326914, 24623, 258391,
    206910, 313059, 17084, 44373, 190939, 7751, 201854, 251233, 44438, 122912, 44511, 44524,
    156622, 256406, 44586, 307297, 323015, 134618, 44700, 305165, 24784, 44716, 7888, 161883,
    68478, 44758, 44774, 129267, 90234, 236872, 301729, 321122, 308414, 58174, 18023, 161995,
    262695, 309696, 269215, 215886, 90475, 289685, 18186, 162178, 271153, 90526, 202446, 300148,
    272078, 99187, 101315, 18428, 215899, 248465, 285738, 282327, 243589, 298460, 234400, 38533,
    188090, 223357, 210652, 95783, 46823, 44899, 257565, 44915, 90686, 99432, 44965, 45013, 45034,
    45045, 227511, 234450, 80180, 24913, 239809, 45116, 300222, 45177, 123547, 24966, 45203,
    45241, 45263, 45267, 45289, 24994, 45322, 230179, 82402, 210791, 302555, 45356, 45375, 45376,
    319677, 45417, 69464, 318411, 273352, 247815, 184822, 190452, 185015, 304235, 308497, 188258,
    19804, 19811, 45481, 58699, 45536, 35087, 231399, 196317, 45577, 211092, 247918, 107410,
    135281]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [35103, 207106, 74523, 31659, 35113, 69892, 35865, 70046, 45695, 25578, 35554, 35178, 125,
    35161, 35596, 35536, 25267, 27343, 51554, 20278, 115838, 91128, 59032, 51704, 150, 45702,
    92322, 184935, 25775, 59170, 32683, 217070, 79843, 48039, 153979, 190551, 118932, 45724,
    168703, 8592, 49543, 20707, 92796, 48346, 21130, 8407, 8428, 217467, 29450, 10044, 207915,
    8473, 104596, 181870, 203181, 25519, 8524, 59767, 35253, 50926, 91341, 25756, 10682, 10746,
    61592, 59250, 35203, 223959, 45795, 198651, 9071, 45980, 45776, 181511, 92555, 2221, 20416,
    29423, 32771, 27397, 9328, 20908, 888, 9881, 9930, 46241, 174872, 79377, 32053, 124975, 82417,
    231428, 786, 138189, 28812, 194199, 249779, 46265, 96276, 83095, 22214, 35299, 60925, 4801,
    2270, 241915, 48771, 46067, 11811, 10704, 144527, 181020, 72064, 48923, 78061, 97204, 62226,
    101799, 244034, 80012, 62749, 111879, 63524, 156804, 145886, 76321, 55474, 62858, 46172,
    34393, 29981, 45932, 26325, 1155, 45967, 157595, 29125, 216276, 60891, 107607, 122505, 23137,
    231486, 146942, 11292, 35337, 54743, 104992, 110992, 307456, 34163, 48876, 34192, 97195,
    13846, 197945, 224744, 2774, 175504, 117262, 46357, 46368, 118781, 4055, 36031, 102125,
    179028, 63478, 12723, 169496, 235608, 190624, 269445, 87527, 188549, 248001, 181118, 282870,
    292708, 5452, 179428, 35360, 46566, 188636, 272606, 240296, 143704, 15279, 205550, 188714,
    277085, 50565, 35385, 291616, 46683, 307291, 46700, 212029, 17551, 227066, 297356, 46709,
    34832, 234263, 306514, 227313, 202411, 38436, 183183, 258555, 18437, 18486, 190367, 39080,
    202709, 307635, 245346, 288157, 245384, 323486, 19468, 19606, 273445, 292787, 298993, 47004,
    178852, 92285, 25186]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [7, 47087, 75789, 76657, 8173, 8124, 145128, 25827, 59271, 69933, 20169, 94354, 364, 143022,
    26031, 49502, 32237, 36502, 9401, 9528, 235885, 173681, 154715, 49110, 4568, 39218, 32767,
    80260, 168772, 229307, 100740, 83436, 30095, 72097, 200203, 238094, 94801, 277256, 46784]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [32, 47087, 27254, 47152, 20460, 8124, 49444, 25921, 21660, 108893, 69956, 479, 122040, 48134,
    49110, 69933, 298, 47135, 462, 47210, 9528, 1481, 1190, 241864, 102760, 229307, 48112, 48784,
    104649, 163581, 277946, 100851, 62215, 213589, 96668, 22894, 101035, 152736, 94801, 328448,
    49306, 47577]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [7, 48300, 27254, 64, 75789, 69956, 8173, 20460, 8124, 298, 26031, 94354, 9528, 21660, 212481,
    36502, 9401, 235885, 120338, 83436, 4568, 79299, 51864, 70161, 80260, 28906, 36680, 10006,
    85496, 229307, 30095, 154715, 100851, 12931, 283319]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [7, 47087, 27254, 76657, 75789, 8173, 69956, 8124, 145128, 59271, 49514, 102343, 69933, 298,
    36502, 198462, 48089, 9528, 48051, 229307, 154715, 49110, 39218, 118539, 123137, 168772,
    48588, 241872, 122040, 36200, 48112, 118692, 30095, 146159, 100851, 71563, 146468, 22894,
    94801, 283319, 277256]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32, 8124, 27254, 27241, 49893, 69892, 25266, 35865, 35554, 35178, 92985, 35550, 228171, 70046,
    51704, 69956, 47152, 49444, 129784, 59015, 170, 198462, 107453, 70073, 95829, 49543, 224078,
    27283, 48371, 20707, 47135, 32675, 59344, 49936, 93301, 39442, 231886, 217467, 48039, 82804,
    217070, 8403, 116008, 427, 35203, 27343, 447, 479, 298, 115838, 462, 598, 25921, 154641, 8621,
    168071, 29444, 168445, 45724, 31751, 190989, 8592, 992, 198674, 25775, 51864, 95140, 96179,
    21368, 91315, 27578, 1488, 102629, 8379, 9528, 203252, 47337, 48479, 122040, 145159, 108893,
    47402, 3091, 46205, 71698, 48588, 50826, 221537, 965, 36200, 29423, 123137, 198708, 70658,
    50924, 1481, 1607, 231957, 9834, 33619, 94185, 52212, 120452, 54446, 23068, 184565, 103208,
    48134, 47210, 33280, 48554, 212094, 27728, 138225, 1221, 1091, 110043, 59850, 102709, 49999,
    131799, 1964, 138504, 199145, 175410, 93578, 294007, 2048, 203424, 198061, 305203, 118692,
    2341, 146159, 48821, 224397, 123988, 93628, 269143, 157987, 29328, 97158, 213589, 248317,
    13286, 4927, 72828, 51360, 2774, 179325, 51001, 34325, 120568, 4496, 152736, 1128, 92538,
    9071, 92456, 39901, 35945, 32488, 35299, 110481, 13000, 72587, 50944, 2250, 165512, 243939,
    179080, 11836, 10670, 241412, 116482, 48863, 224456, 96959, 11330, 32862, 35337, 296892,
    172453, 144527, 100851, 48923, 2652, 86589, 2726, 3984, 193817, 107685, 97422, 174002, 4470,
    22868, 22894, 101035, 79737, 14249, 327750, 320302, 98847, 285204, 33071, 258928, 209300,
    91985, 310242, 170212, 225968, 230558, 139924, 92007, 268907, 82365, 140039, 6307, 271260,
    120907, 140172, 258063, 293318, 302059, 239626, 148509, 213015, 51107, 50492, 28064, 279216,
    130827, 195483, 182864, 89390, 309651, 118427, 317725, 35385, 44309, 7648, 187667, 50604,
    255309, 296347, 324590, 36083, 7994, 234263, 197852, 270598, 300114, 227313, 127576, 251559,
    294951, 31546, 74445, 47004, 306247, 228111, 92285]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [35103, 35113, 207106, 64, 35596, 51554, 153979, 540, 48300, 25570, 70132, 8524, 92796, 48346,
    143022, 79843, 190551, 95163, 104596, 21130, 888, 20959, 207915, 45932, 47356, 72064, 79172,
    51784, 184935, 207938, 45795, 27397, 173773, 50143, 168772, 216276, 122505, 2270, 189982,
    151567, 11811, 34054, 11292, 121516, 185397, 191328, 181020, 78061, 47488, 12771, 118370,
    174029, 97726, 63668, 93157, 190111, 262706, 306514, 243552, 18437, 18486, 298993]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [64, 8166, 28283, 20162, 8507, 183657, 51761, 35596, 51713, 76721, 143022, 95849, 145657, 69933,
    95822, 191160, 198020, 203133, 102558, 1542, 198810, 47356, 25757, 168772, 107563, 137053,
    22346, 32747, 218103, 189196, 28897, 135355, 1807, 282847, 154704, 154966, 182172, 96559,
    48170, 225025, 50874, 20959, 1055, 94593, 1349, 212519, 283218, 93411, 77002, 216276, 48608,
    85765, 48745, 206782, 151567, 104719, 118720, 214308, 163661, 78061, 237814, 47488, 26865,
    4348, 12490, 226131, 296739, 164590, 259778, 73631, 236342, 153091, 220455, 327266, 323083,
    325816, 156063, 243552, 100003]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [207106, 64, 8166, 28283, 70132, 51761, 79198, 76721, 143022, 8524, 95849, 51784, 198020,
    189196, 104596, 21676, 95822, 59282, 1190, 25757, 168772, 888, 137053, 32747, 52884, 1542,
    32456, 135355, 196382, 86197, 188319, 219163, 154966, 185397, 13093, 50874, 203133, 20870,
    20959, 218103, 1055, 50028, 1349, 216276, 286539, 48745, 122505, 34032, 151567, 154704, 11811,
    121516, 104719, 118720, 78061, 224744, 47488, 50094, 22066, 4568, 97726, 4624, 12931, 240848,
    259778, 303968, 177960, 127368, 18437]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [35103, 47087, 207106, 35113, 8166, 35596, 8507, 25570, 183657, 102343, 540, 203133, 184935,
    95849, 118539, 154324, 51761, 92796, 76721, 79843, 888, 207915, 49512, 95163, 45932, 48448,
    47356, 20635, 95822, 31787, 153979, 32771, 27397, 47290, 94593, 173773, 168772, 28897, 137053,
    121516, 191328, 194323, 96559, 118370, 97727, 93157, 275230, 114282, 262706, 243552, 99978,
    100003]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32, 207106, 8124, 27254, 27241, 49893, 69892, 35550, 64, 125, 51704, 47152, 20460, 49444,
    69956, 170, 51554, 70132, 51784, 49543, 29087, 143022, 150871, 190692, 49936, 217467, 8524,
    8403, 52088, 427, 59282, 217070, 190989, 20959, 8379, 109950, 1110, 8592, 298, 31751, 51864,
    190551, 104596, 212481, 462, 479, 181870, 207915, 48346, 50926, 20870, 20707, 9528, 3091,
    49977, 26104, 229247, 221537, 221531, 27434, 46205, 1190, 50143, 32911, 32456, 279988, 21676,
    47337, 28906, 888, 9881, 29125, 33294, 70658, 9063, 168367, 46236, 168802, 49999, 10410,
    156941, 219163, 48821, 100793, 197216, 62215, 78061, 4937, 169496, 22894, 50028, 1155, 27728,
    21783, 22316, 272350, 72587, 2115, 122505, 2270, 271720, 26632, 23137, 154952, 11836, 45886,
    184341, 121516, 185397, 93620, 13093, 191446, 137007, 54852, 103208, 72064, 48923, 97195,
    29776, 229287, 86939, 32053, 13284, 224744, 3971, 47488, 12405, 50086, 152395, 11472, 4453,
    4470, 235608, 129621, 4568, 1091, 4783, 168456, 216276, 116827, 13002, 2048, 2102, 54285,
    286539, 230434, 3360, 61389, 118692, 11801, 2304, 23068, 34032, 11811, 179080, 27834, 241412,
    224397, 231449, 95537, 23349, 163581, 29714, 103161, 296892, 269143, 104992, 277946, 86894,
    144527, 100851, 181020, 199860, 297988, 2652, 249873, 224658, 136808, 93759, 143169, 211281,
    120568, 4496, 74993, 174029, 47810, 12931, 93157, 14128, 269445, 318812, 33071, 240296,
    251962, 310718, 310242, 160235, 225968, 303929, 226115, 92003, 240848, 42773, 144827, 226177,
    271570, 81512, 6495, 286714, 274839, 211458, 50412, 300830, 310060, 179667, 50453, 50492,
    250586, 134123, 286878, 38178, 229958, 188714, 134199, 226899, 50604, 220897, 268929, 290593,
    326981, 90191, 324590, 28214, 266037, 177947, 164980, 177960, 114921, 165003, 50668, 165025,
    17981, 270598, 296389, 306514, 305805, 321161, 227313, 167796, 18437, 239014, 18486, 271881,
    18677, 127576, 294951, 31546, 228031, 268488, 47020, 100076, 178854, 268026, 92285]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [74523, 25267, 25246, 31659, 8096, 20278, 25362, 59015, 25578, 32385, 35554, 27455, 81901,
    20371, 115838, 184935, 35178, 109778, 153979, 32683, 35203, 659, 21660, 21130, 52884, 110007,
    25519, 144391, 47135, 116008, 25756, 79377, 180299, 35299, 10947, 172177, 22268, 74779,
    222715, 174872, 26645, 46067, 172453, 97204, 29423, 80260, 45932, 28692, 786, 104479, 191000,
    36680, 10969, 278049, 95310, 204997, 26514, 51205, 224456, 93132, 13846, 192893, 208589,
    108031, 12781, 77767, 190624, 158840, 87535, 235351, 139958, 196647, 238406, 205632, 190367,
    292787, 298993, 47004]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [81901, 92985, 35554, 35178, 8352, 50761, 129784, 27455, 118183, 198462, 32675, 47135, 412,
    35203, 25775, 45724, 95822, 107453, 116008, 50787, 598, 659, 193976, 231886, 48371, 447,
    32747, 252455, 118948, 25921, 992, 110007, 25757, 29444, 70073, 52884, 198674, 1349, 50826,
    129688, 36200, 207847, 229091, 180299, 48134, 4704, 91166, 1381, 1128, 198779, 35249, 21130,
    1542, 35945, 33619, 135355, 61278, 50944, 97158, 2611, 116678, 29415, 123137, 47402, 50908,
    48450, 212094, 1481, 27578, 1221, 110043, 94185, 1951, 131799, 138504, 199145, 35299, 91255,
    110481, 124071, 123903, 151567, 11292, 36923, 224456, 96959, 35337, 172453, 204801, 35727,
    97204, 4870, 158283, 213589, 2726, 166586, 51001, 108866, 63405, 102125, 97422, 93813, 246176,
    22066, 22868, 32107, 152736, 42077, 98847, 284738, 268907, 6399, 120907, 66596, 325257,
    140172, 302059, 239626, 148509, 153114, 220747, 317725, 264682, 46768, 235520, 8000, 197852,
    98963, 300114, 46838, 24863, 47004, 104117, 228111, 47569]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [74523, 25246, 8096, 217015, 20278, 81901, 31664, 20316, 31707, 32385, 136958, 50761, 109778,
    412, 25921, 107453, 8385, 598, 110007, 102564, 659, 110377, 992, 21660, 100347, 52884, 20371,
    20416, 447, 32747, 110234, 957, 184488, 165476, 180299, 48134, 118948, 22954, 224125, 192715,
    25757, 28692, 116107, 33619, 22268, 123903, 46067, 10230, 230754, 116678, 4704, 20581, 95127,
    8428, 115928, 47402, 80260, 50908, 21130, 786, 95310, 10994, 276482, 26514, 26583, 10444,
    30167, 231482, 10150, 36923, 13120, 185195, 4870, 158283, 191277, 51001, 208589, 108866,
    23583, 111728, 12771, 246176, 22066, 22868, 29981, 152736, 312424, 265309, 139958, 130102,
    130714, 277698, 17359, 292377, 24801, 24863, 217947]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [35103, 31659, 35113, 35865, 74523, 70046, 48300, 35596, 25570, 35554, 115838, 70073, 153979,
    32675, 92796, 25775, 48039, 35178, 107453, 184935, 25921, 29450, 116008, 79843, 203252,
    198462, 96179, 21660, 21130, 110007, 91341, 1221, 36200, 47135, 48371, 45795, 45932, 198674,
    50826, 46067, 10704, 172453, 101035, 8428, 47402, 25756, 786, 46287, 1931, 35299, 144094,
    246210, 241915, 174872, 229091, 11292, 224456, 35337, 3692, 97204, 111511, 13846, 48134,
    12771, 93813, 49110, 32107, 29981, 190624, 152736, 272606, 7268, 317725, 298993, 47004, 47577]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [35103, 47087, 8124, 27254, 35113, 35865, 70046, 25578, 35554, 47152, 35161, 35596, 69933,
    35178, 228171, 27343, 25267, 35536, 198462, 51554, 115838, 69956, 184935, 25775, 35535,
    203160, 20635, 48371, 76657, 79172, 27283, 298, 118539, 79843, 102343, 479, 32675, 217070,
    540, 153979, 48037, 190551, 45724, 569, 168703, 25921, 8403, 20707, 207915, 92796, 48346,
    25756, 1488, 49543, 51864, 427, 50743, 223959, 45932, 27397, 47356, 231805, 95140, 198708,
    9071, 47984, 102760, 173773, 45980, 9834, 122040, 888, 36200, 28812, 48099, 145286, 206765,
    48821, 47210, 32771, 108893, 48554, 9528, 92538, 47337, 48448, 91315, 168071, 168772, 48588,
    85474, 20908, 9881, 1931, 83095, 22214, 10288, 138504, 48784, 182086, 10704, 29423, 123137,
    10051, 39901, 1481, 50143, 1221, 96276, 49999, 118692, 241915, 48771, 174872, 206782, 146159,
    46314, 21938, 11292, 123988, 35991, 102941, 72064, 48876, 48923, 62215, 147041, 179325,
    158407, 213710, 61751, 146456, 46431, 12583, 49025, 12697, 192906, 4510, 49110, 101035, 26325,
    70658, 35253, 35945, 70840, 33619, 60763, 120452, 48112, 129867, 146942, 224456, 96959,
    100793, 163581, 104992, 191328, 277946, 211263, 86452, 223682, 29328, 54867, 144527, 100851,
    181020, 34163, 213589, 224744, 48134, 46332, 55399, 96559, 96668, 97422, 12490, 117419, 80012,
    76310, 97510, 97521, 27905, 146468, 62749, 237010, 223467, 49077, 48700, 295236, 199736,
    93511, 46172, 118370, 22894, 30600, 97727, 152736, 93157, 101061, 269445, 73187, 304520,
    159525, 98429, 49164, 200479, 35360, 328448, 295422, 291624, 49232, 187815, 46683, 49280,
    253018, 34832, 210283, 215780, 262706, 90556, 183215, 259281, 18486, 184288, 322270, 49306,
    288157, 245384, 28245, 222590, 183452, 203037, 298993, 47004, 47577]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [207106, 31659, 95478, 154324, 91128, 75779, 170, 51704, 1605, 49444, 104596, 21130, 29450,
    59032, 92322, 407, 39218, 8677, 46067, 8473, 59170, 198651, 74828, 47427, 91341, 124975,
    20416, 59271, 49514, 100412, 165700, 49571, 181511, 9930, 189729, 79377, 62546, 63478, 47690,
    22812, 260794, 62858, 182880, 309659, 283319, 277256, 227313, 271199, 292787, 92285]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [207106, 28397, 20350, 27241, 95478, 70073, 69892, 91128, 69937, 129784, 8507, 170, 20129,
    51704, 49444, 183657, 154324, 104596, 1605, 29450, 47135, 59032, 76721, 165700, 47427, 31787,
    224078, 992, 100412, 21368, 96021, 102629, 71511, 296866, 182880, 309659, 149603, 46657,
    247374, 227313, 92285]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [32, 207106, 69892, 154324, 129784, 70132, 170, 49444, 51704, 29450, 59032, 104596, 91341,
    46067, 47135, 21368, 92322, 8524, 447, 462, 992, 21130, 47427, 1190, 168367, 305203, 2270,
    78061, 47488, 62858, 64194, 270598, 227313, 292787, 92285]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [207106, 28397, 20350, 95478, 154324, 69892, 75779, 69937, 129784, 20129, 185651, 49444, 104596,
    1605, 29450, 59032, 47135, 407, 39218, 47968, 46067, 213933, 49461, 31787, 224078, 47427,
    77395, 111927, 70060, 95829, 59170, 992, 100412, 9232, 21368, 74828, 165700, 120404, 50984,
    240993, 26683, 41733, 193477, 296866, 62858, 14958, 182880, 309659, 46657]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,7,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,5,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,7,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,5,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,3,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,3,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,1,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,3,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,1,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,1,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,7,3) (0,1,1) R08.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,5,1) (0,1,1) R08.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,7,1) (0,1,1) R08.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,5,3) (0,1,1) R08.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,3,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,3,7) (0,1,1) R08.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,1,5) (0,1,1) R08.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,3,5) (0,1,1) R08.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,1,7) (0,1,1) R08.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,1,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (4,0,4) (-2,1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-1,-1) (0,1,1) R08.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-3,-3) (0,1,1) R08.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-1,-3) (0,1,1) R08.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-3,-1) (0,1,1) R08.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,-1,-1) (0,1,1) R08.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-5,-5) (0,1,1) R08.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-7,-7) (0,1,1) R08.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-5,-7) (0,1,1) R08.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-7,-5) (0,1,1) R08.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,-3,-3) (0,1,1) R08.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-1,-5) (0,1,1) R08.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-3,-7) (0,1,1) R08.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-1,-7) (0,1,1) R08.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-3,-5) (0,1,1) R08.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,-1,-3) (0,1,1) R08.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-5,-1) (0,1,1) R08.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-7,-3) (0,1,1) R08.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-5,-3) (0,1,1) R08.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-7,-1) (0,1,1) R08.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,-3,-1) (0,1,1) R08.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (4,0,4) (-2,-1,-1) (0,1,1) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,7,-1) (0,1,1) R08.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,5,-3) (0,1,1) R08.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,7,-3) (0,1,1) R08.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,5,-1) (0,1,1) R08.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,3,-1) (0,1,1) R08.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,3,-5) (0,1,1) R08.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,1,-7) (0,1,1) R08.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,3,-7) (0,1,1) R08.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,1,-5) (0,1,1) R08.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,1,-3) (0,1,1) R08.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,7,-5) (0,1,1) R08.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,5,-7) (0,1,1) R08.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,7,-7) (0,1,1) R08.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,5,-5) (0,1,1) R08.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,3,-3) (0,1,1) R08.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,3,-1) (0,1,1) R08.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,1,-3) (0,1,1) R08.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,3,-3) (0,1,1) R08.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,1,-1) (0,1,1) R08.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,1,-1) (0,1,1) R08.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (4,0,4) (-2,1,-1) (0,1,1) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-1,7) (0,1,1) R08.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-3,5) (0,1,1) R08.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-1,5) (0,1,1) R08.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-3,7) (0,1,1) R08.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,-1,3) (0,1,1) R08.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-5,3) (0,1,1) R08.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-7,1) (0,1,1) R08.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-5,1) (0,1,1) R08.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-7,3) (0,1,1) R08.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,-3,1) (0,1,1) R08.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-1,3) (0,1,1) R08.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-3,1) (0,1,1) R08.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-1,1) (0,1,1) R08.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-3,3) (0,1,1) R08.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,-1,1) (0,1,1) R08.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-5,7) (0,1,1) R08.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-7,5) (0,1,1) R08.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-5,5) (0,1,1) R08.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (4,0,4) (-8,-7,7) (0,1,1) R08.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (4,0,4) (-4,-3,3) (0,1,1) R08.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (4,0,4) (-2,-1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,0,0) (0,1,1) R08.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,0,0) (0,1,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo3.R08.NegX
